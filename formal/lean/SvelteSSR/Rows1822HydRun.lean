/-
  Annex D.7 (SvelteSSR): the calls of `hydratable` of a render that fails at a clobbering call
  (sec-annex-d-ssr-rows1822-store, sec-annex-d-ssr-hydser-table).

  `srvRun` (`HydTable.lean`) continues after a call whose outcome is clobbering. In development
  mode a clobbering call makes the render fail (api.hydratable.server.clobbering), so the run of a
  render is `srvRunR`: it stops at the first clobbering call with no table, and otherwise runs as
  `srvRun` (a call that throws for another reason, api.hydratable.server.unserializable and
  api.hydratable.server.context, throws into the component, which may catch it, so the run goes
  on; when the exception is not caught, the render fails anyway and its table is not used).

  * `srvRunR_none_iff`, `render_fails_iff`: a render fails exactly in development mode and when a
    call returns a value that serializes differently from the value of the first call with its key
    that serializes (api.hydratable.server.clobbering, api.hydratable.server.clobbering-equal),
    stated over the calls and their values, not over the outcomes of `hydratableSrv`.
  * `srvRunR_some`: a run of a render that does not fail is `srvRun`.
  * `srvRunR_isSome`, `srvRunR_prod`: `srvRunR` against the clobbering flag of `srvRun`, and in
    production mode `srvRunR` is `srvRun` (lemmas about the definition).
  * `render_hydrate_ref`: for a render that does not fail, a hydrating client that makes calls
    with the same keys gets, for every call of the render that returned `v`, the value
    `settled v`, through the HTML of the script element (`render_hydrate_hser` for the runs of
    renders that do not fail).

  The calls are any list: the core language of `SvelteRender` has no `hydratable` call, so no
  render of a fragment produces them (sec-annex-d-ssr-rows1822-store-not-proved).
-/
import SvelteSSR.HydTableSer

namespace SvelteSSR.HSer

open SvelteSSR SvelteSSR.Hydratable

set_option linter.unusedSectionVars false

section run
variable {V S E : Type} [DecidableEq S] (Z : Ser V S) (dev : Bool)

/-- **The calls of `hydratable` of a render** (sec-hydratable-server,
    api.hydratable.server.clobbering, api.hydratable.server.clobbering-equal,
    api.hydratable.server.value, api.hydratable.server.same-key;
    sec-annex-d-ssr-rows1822-store): as `srvRun`, but a clobbering call makes the render fail
    (`none`); the outcomes and the final table otherwise. -/
def srvRunR : Table V S → List (Call V E) → Option (List (SOut V S E) × Table V S)
  | t, [] => some ([], t)
  | t, c :: cs =>
    match hydratableSrv Z dev (some t) c.key c.fn with
    | .ok v t' cl => if cl then none else (srvRunR t' cs).map (fun r => (.ok v t' false :: r.1, r.2))
    | o => (srvRunR t cs).map (fun r => (o :: r.1, r.2))

/-- Whether an outcome is a clobbering one (api.hydratable.server.clobbering;
    sec-annex-d-ssr-rows1822-store). -/
def clobbers : SOut V S E → Bool
  | .ok _ _ cl => cl
  | _ => false

/-- **A render that does not fail runs its calls as `srvRun`** (sec-hydratable-server;
    sec-annex-d-ssr-rows1822-store). -/
theorem srvRunR_some : ∀ (t : Table V S) (cs : List (Call V E)) (r : List (SOut V S E) × Table V S),
    srvRunR Z dev t cs = some r → srvRun Z dev t cs = r
  | t, [], r, h => by simp [srvRunR] at h; subst h; rfl
  | t, c :: cs, r, h => by
    cases hh : hydratableSrv Z dev (some t) c.key c.fn with
    | ok v t' cl =>
      cases cl with
      | true => simp [srvRunR, hh] at h
      | false =>
        simp only [srvRunR, hh, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
        obtain ⟨r', h1, rfl⟩ := h
        simp [srvRun, hh, srvRunR_some t' cs r' h1]
    | contextRequired =>
      simp only [srvRunR, hh, Option.map_eq_some_iff] at h
      obtain ⟨r', h1, rfl⟩ := h
      simp [srvRun, hh, srvRunR_some t cs r' h1]
    | threw e =>
      simp only [srvRunR, hh, Option.map_eq_some_iff] at h
      obtain ⟨r', h1, rfl⟩ := h
      simp [srvRun, hh, srvRunR_some t cs r' h1]
    | unserializable =>
      simp only [srvRunR, hh, Option.map_eq_some_iff] at h
      obtain ⟨r', h1, rfl⟩ := h
      simp [srvRun, hh, srvRunR_some t cs r' h1]

/-- **A render fails exactly at a clobbering call** (api.hydratable.server.clobbering,
    api.hydratable.server.clobbering-equal; sec-annex-d-ssr-rows1822-store): `srvRunR` succeeds
    exactly when no outcome of `srvRun` is clobbering. -/
theorem srvRunR_isSome : ∀ (t : Table V S) (cs : List (Call V E)),
    (srvRunR Z dev t cs).isSome = (srvRun Z dev t cs).1.all (fun o => !clobbers o)
  | t, [] => rfl
  | t, c :: cs => by
    cases hh : hydratableSrv Z dev (some t) c.key c.fn with
    | ok v t' cl =>
      cases cl with
      | true => simp [srvRunR, srvRun, hh, clobbers]
      | false => simp [srvRunR, srvRun, hh, clobbers, srvRunR_isSome t' cs]
    | contextRequired => simp [srvRunR, srvRun, hh, clobbers, srvRunR_isSome t cs]
    | threw e => simp [srvRunR, srvRun, hh, clobbers, srvRunR_isSome t cs]
    | unserializable => simp [srvRunR, srvRun, hh, clobbers, srvRunR_isSome t cs]

/-- **In production mode no call clobbers** (sec-hydratable-server: api.hydratable.server.clobbering
    applies in development mode; sec-annex-d-ssr-rows1822-store): `srvRunR` is `srvRun`. -/
theorem srvRunR_prod : ∀ (t : Table V S) (cs : List (Call V E)),
    srvRunR Z false t cs = some (srvRun Z false t cs)
  | t, [] => rfl
  | t, c :: cs => by
    have hcl : ∀ v t' cl, hydratableSrv (E := E) Z false (some t) c.key c.fn = .ok v t' cl → cl = false := by
      intro v t' cl h
      simp only [hydratableSrv] at h
      split at h
      · simp at h; exact h.2.2
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp at h; exact h.2.2
    cases hh : hydratableSrv Z false (some t) c.key c.fn with
    | ok v t' cl =>
      have := hcl v t' cl hh; subst this
      simp [srvRunR, srvRun, hh, srvRunR_prod t' cs]
    | contextRequired => simp [srvRunR, srvRun, hh, srvRunR_prod t cs]
    | threw e => simp [srvRunR, srvRun, hh, srvRunR_prod t cs]
    | unserializable => simp [srvRunR, srvRun, hh, srvRunR_prod t cs]

/-- The serialization that the first call with key `k` among `cs` registers: that of the value of
    the first call with this key whose `fn` returns a value that serializes
    (sec-hydratable-server steps 5 and 6, api.hydratable.server.clobbering: "that of the first
    call"; sec-annex-d-ssr-rows1822-store). -/
def firstSer : List (Call V E) → String → Option S
  | [], _ => none
  | c :: cs, k =>
    if c.key = k then
      match c.fn with
      | .ok v => match Z.ser v with
        | some s => some s
        | none => firstSer cs k
      | .error _ => firstSer cs k
    else firstSer cs k

/-- The serialization registered for `k` by the table `t` and then the calls `pre`
    (sec-hydratable-server; sec-annex-d-ssr-rows1822-store). -/
def regSer (t : Table V S) (pre : List (Call V E)) (k : String) : Option S :=
  match t.find k with
  | some e => some e.ser
  | none => firstSer Z pre k

theorem find_append_ne (t : Table V S) (k k' : String) (e : Entry V S) (h : k' ≠ k) :
    Table.find (t ++ [(k', e)]) k = Table.find t k := by
  simp only [Table.find, List.find?_append]
  cases hf : t.find? (fun e => e.1 == k) with
  | some _ => rfl
  | none =>
    have hk : (k' == k) = false := by simpa using h
    simp [List.find?, hk]

theorem regSer_skip (t : Table V S) (c : Call V E) (pre : List (Call V E)) (k : String)
    (h : (∀ v s, c.fn = .ok v → Z.ser v = some s → t.find c.key ≠ none)) :
    regSer Z t (c :: pre) k = regSer Z t pre k := by
  simp only [regSer]
  cases hk : t.find k with
  | some e => rfl
  | none =>
    simp only [firstSer]
    by_cases hc : c.key = k
    · subst hc
      simp only [ite_true]
      cases hfn : c.fn with
      | error _ => rfl
      | ok v =>
        simp only
        cases hs : Z.ser v with
        | none => rfl
        | some s => exact absurd hk (h v s hfn hs)
    · simp [hc]

theorem regSer_reg (t : Table V S) (c : Call V E) (pre : List (Call V E)) (k : String) (v : V) (s : S)
    (hn : t.find c.key = none) (hfn : c.fn = .ok v) (hs : Z.ser v = some s) :
    regSer Z t (c :: pre) k = regSer Z (t ++ [(c.key, ⟨v, s⟩)]) pre k := by
  by_cases hc : c.key = k
  · subst hc
    simp [regSer, hn, find_append_self t c.key ⟨v, s⟩ hn, firstSer, hfn, hs]
  · simp only [regSer, find_append_ne t k c.key _ hc]
    cases t.find k with
    | some e => rfl
    | none => simp [firstSer, hc]

/-- The condition of `srvRunR_none_iff` at the calls `c :: cs`: at `c`, or at a later call with
    the registrations of `c` (sec-annex-d-ssr-rows1822-store). -/
theorem exists_shift (t t' : Table V S) (c : Call V E) (cs : List (Call V E))
    (ht : ∀ j' k, regSer Z t (c :: cs.take j') k = regSer Z t' (cs.take j') k) :
    (∃ (j : Nat) (cj : Call V E) (w : V) (sw sv : S), (c :: cs)[j]? = some cj ∧ cj.fn = .ok w ∧
      Z.ser w = some sw ∧ regSer Z t ((c :: cs).take j) cj.key = some sv ∧ sw ≠ sv) ↔
    ((∃ (w : V) (sw sv : S), c.fn = .ok w ∧ Z.ser w = some sw ∧
        regSer Z t ([] : List (Call V E)) c.key = some sv ∧ sw ≠ sv) ∨
      ∃ (j : Nat) (cj : Call V E) (w : V) (sw sv : S), cs[j]? = some cj ∧ cj.fn = .ok w ∧
        Z.ser w = some sw ∧ regSer Z t' (cs.take j) cj.key = some sv ∧ sw ≠ sv) := by
  constructor
  · rintro ⟨j, cj, w, sw, sv, h1, h2, h3, h4, h5⟩
    cases j with
    | zero =>
      simp at h1; subst h1
      exact .inl ⟨w, sw, sv, h2, h3, by simpa using h4, h5⟩
    | succ j' =>
      simp only [List.getElem?_cons_succ, List.take_succ_cons] at h1 h4
      exact .inr ⟨j', cj, w, sw, sv, h1, h2, h3, by rw [← ht]; exact h4, h5⟩
  · rintro (⟨w, sw, sv, h2, h3, h4, h5⟩ | ⟨j', cj, w, sw, sv, h1, h2, h3, h4, h5⟩)
    · exact ⟨0, c, w, sw, sv, by simp, h2, h3, by simpa using h4, h5⟩
    · refine ⟨j' + 1, cj, w, sw, sv, by simpa using h1, h2, h3, ?_, h5⟩
      simp only [List.take_succ_cons]; rw [ht]; exact h4

/-- **A render fails exactly at a call whose value does not serialize as that of the first call
    with its key, in development mode** (api.hydratable.server.clobbering,
    api.hydratable.server.clobbering-equal, sec-hydratable-server steps 3.a, 5 and 6;
    sec-annex-d-ssr-rows1822-store): from a table `t`, the run of the calls `cs` fails exactly in
    development mode and when some call `cs[j]` returns a value that serializes, as `sw`,
    differently from the serialization `sv` registered for its key by `t` and the calls before it.
    Calls that throw, or whose value does not serialize (api.hydratable.server.unserializable),
    neither register nor fail the render. -/
theorem srvRunR_none_iff : ∀ (t : Table V S) (cs : List (Call V E)),
    srvRunR Z dev t cs = none ↔ dev = true ∧
      ∃ (j : Nat) (cj : Call V E) (w : V) (sw sv : S), cs[j]? = some cj ∧ cj.fn = .ok w ∧
        Z.ser w = some sw ∧ regSer Z t (cs.take j) cj.key = some sv ∧ sw ≠ sv
  | t, [] => by simp [srvRunR]
  | t, c :: cs => by
    have ih := srvRunR_none_iff t cs
    -- a call that neither fails the render nor registers
    have skip : (srvRunR Z dev t (c :: cs) = none ↔ srvRunR Z dev t cs = none) →
        (∀ v s, c.fn = .ok v → Z.ser v = some s → t.find c.key ≠ none) →
        ¬ (∃ (w : V) (sw sv : S), c.fn = .ok w ∧ Z.ser w = some sw ∧
          regSer Z t ([] : List (Call V E)) c.key = some sv ∧ sw ≠ sv) →
        (srvRunR Z dev t (c :: cs) = none ↔ dev = true ∧
          ∃ (j : Nat) (cj : Call V E) (w : V) (sw sv : S), (c :: cs)[j]? = some cj ∧ cj.fn = .ok w ∧
            Z.ser w = some sw ∧ regSer Z t ((c :: cs).take j) cj.key = some sv ∧ sw ≠ sv) := by
      intro hsr hreg h0
      rw [hsr, ih, exists_shift Z t t c cs (fun j' k => regSer_skip Z t c _ k hreg)]
      simp only [h0, false_or]
    cases hf : t.find c.key with
    | some ent =>
      have hreg : ∀ v s, c.fn = .ok v → Z.ser v = some s → t.find c.key ≠ none := by
        intro _ _ _ _; rw [hf]; simp
      by_cases hd : dev = true
      · subst hd
        cases hfn : c.fn with
        | error e =>
          refine skip (by simp [srvRunR, hydratableSrv, hf, hfn]) hreg ?_
          rintro ⟨w, sw, sv, h2, -⟩; rw [hfn] at h2; cases h2
        | ok other =>
          cases hs : Z.ser other with
          | none =>
            refine skip (by simp [srvRunR, hydratableSrv, hf, hfn, hs]) hreg ?_
            rintro ⟨w, sw, sv, h2, h3, -⟩; rw [hfn] at h2; cases h2; rw [hs] at h3; cases h3
          | some so =>
            by_cases hne : so = ent.ser
            · subst hne
              refine skip (by simp [srvRunR, hydratableSrv, hf, hfn, hs]) hreg ?_
              rintro ⟨w, sw, sv, h2, h3, h4, h5⟩
              rw [hfn] at h2; cases h2; rw [hs] at h3; cases h3
              simp [regSer, hf] at h4; exact h5 h4
            · have h0 : ∃ (w : V) (sw sv : S), c.fn = .ok w ∧ Z.ser w = some sw ∧
                  regSer Z t ([] : List (Call V E)) c.key = some sv ∧ sw ≠ sv :=
                ⟨other, so, ent.ser, hfn, hs, by simp [regSer, hf], hne⟩
              have hl : srvRunR Z true t (c :: cs) = none := by
                simp [srvRunR, hydratableSrv, hf, hfn, hs, hne]
              rw [exists_shift Z t t c cs (fun j' k => regSer_skip Z t c _ k hreg)]
              simp only [hl, true_and, true_iff]
              exact .inl h0
      · have hd' : dev = false := by simpa using hd
        have hl : srvRunR Z dev t (c :: cs) = none ↔ srvRunR Z dev t cs = none := by
          simp [srvRunR, hydratableSrv, hf, hd']
        rw [hl, ih]
        simp [hd']
    | none =>
      have h0 : ¬ ∃ (w : V) (sw sv : S), c.fn = .ok w ∧ Z.ser w = some sw ∧
          regSer Z t ([] : List (Call V E)) c.key = some sv ∧ sw ≠ sv := by
        rintro ⟨w, sw, sv, -, -, h4, -⟩
        simp [regSer, hf, firstSer] at h4
      cases hfn : c.fn with
      | error e =>
        refine skip (by simp [srvRunR, hydratableSrv, hf, hfn]) ?_ h0
        intro v s hv; rw [hfn] at hv; cases hv
      | ok v0 =>
        cases hs : Z.ser v0 with
        | none =>
          refine skip (by simp [srvRunR, hydratableSrv, hf, hfn, hs]) ?_ h0
          intro v s hv hs'; rw [hfn] at hv; cases hv; rw [hs] at hs'; cases hs'
        | some s0 =>
          have ih' := srvRunR_none_iff (t ++ [(c.key, ⟨v0, s0⟩)]) cs
          have hl : srvRunR Z dev t (c :: cs) = none ↔ srvRunR Z dev (t ++ [(c.key, ⟨v0, s0⟩)]) cs = none := by
            simp [srvRunR, hydratableSrv, hf, hfn, hs]
          rw [hl, ih', exists_shift Z t (t ++ [(c.key, ⟨v0, s0⟩)]) c cs
            (fun j' k => regSer_reg Z t c _ k v0 s0 hf hfn hs)]
          simp only [h0, false_or]

/-- **A render of a component fails exactly at a clobbering call** (api.hydratable.server.clobbering,
    api.hydratable.server.clobbering-equal; sec-annex-d-ssr-rows1822-store): `srvRunR_none_iff`
    for the empty table that a render starts with: the render fails exactly in development mode
    and when a call returns a value that serializes differently from the value of the first call
    with its key whose value serializes. -/
theorem render_fails_iff (cs : List (Call V E)) :
    srvRunR Z dev [] cs = none ↔ dev = true ∧
      ∃ (j : Nat) (cj : Call V E) (w : V) (sw sv : S), cs[j]? = some cj ∧ cj.fn = .ok w ∧
        Z.ser w = some sw ∧ firstSer Z (cs.take j) cj.key = some sv ∧ sw ≠ sv := by
  rw [srvRunR_none_iff]
  simp [regSer, Table.find]

end run

section hser
variable {N B : Type} [DecidableEq N] [DecidableEq (SV N B)] (O : NumO N) (BO : BigO B) {E : Type}

/-- **The client's calls receive the values of a render that does not fail**
    (api.hydratable.server.value, api.hydratable.server.same-key, api.hydratable.server.clobbering,
    api.hydratable.server.promise, api.hydratable.client.transferred, sec-serializehydratables
    step 5; sec-annex-d-ssr-rows1822-store): when the calls of a render run without a clobbering
    call (`srvRunR` gives the outcomes and the table `t`), a hydrating client that makes calls with
    the same keys, with the script element of `t` serialized, parsed and executed, gets
    `settled v` at the position of every call that returned `v`, without calling `fn`. -/
theorem render_hydrate_ref (hO : O.Lawful) (hB : BO.Lawful) (dev : Bool) (nonce : Str) (hash : Bool)
    (hn : ∀ c ∈ nonce, c ≠ '\x00') (cs cs' : List (Call (JV N B) E))
    (hkeys : cs'.map Call.key = cs.map Call.key) (outs : List (SOut (JV N B) (SV N B) E))
    (t : Table (JV N B) (SV N B)) (hr : srvRunR (hser O BO) dev [] cs = some (outs, t))
    (i : Nat) (v : JV N B) (t' : Table (JV N B) (SV N B)) (cl : Bool)
    (ho : outs[i]? = some (.ok v t' cl)) :
    (cliRun (hser O BO) dev ((hser O BO).run (scriptOfParsed (parseHtml (serList
        [scriptElem (L := Unit) (hser O BO) nonce hash t]) : List (DNode Unit)))) cs')[i]? =
      some (.ok (settled v) false []) := by
  have hs := srvRunR_some (hser O BO) dev [] cs (outs, t) hr
  have hlen : i < cs.length := by
    have h1 : outs.length = cs.length := by
      have := srvRun_length (hser O BO) dev [] cs
      rw [hs] at this
      exact this
    have : i < outs.length := (List.getElem?_eq_some_iff.mp ho).1
    omega
  have hc : cs[i]? = some cs[i] := List.getElem?_eq_getElem hlen
  have ho' : (srvRun (hser O BO) dev [] cs).1[i]? = some (.ok v t' cl) := by rw [hs]; exact ho
  have := render_hydrate_hser O BO hO hB dev nonce hash hn cs cs' hkeys i cs[i] v t' cl hc ho'
  rw [hs] at this
  exact this

end hser

end SvelteSSR.HSer
