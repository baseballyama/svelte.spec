/-
  Annex D.7 (SvelteSSR): the hydratable table of a render and the hydrating client
  (sec-annex-d-ssr-hydser-table).

  `FullHydratable.lean` models one call of `hydratable` on the server (`hydratableSrv`) and one
  on the client (`hydratableCli`). This file runs the calls of a whole render: `srvRun` performs
  the calls of the render in order on the hydratable table of the render, starting from the empty
  table (sec-hydratable-server: "initially empty"); an exception of a call leaves the table as it
  was (the caller or a boundary catches it, sec-hydratable-server, step 5). `cliRun` performs the
  calls of the hydrating client with the entries that the script of the head made available.

  * `srvRun_tableOK`: every reachable table holds the serialization of each of its values.
  * `srvRun_entry`: the value that a call returned on the server is the value of the entry of its
    key in the final table (api.hydratable.server.value, api.hydratable.server.same-key).
  * `srvRun_missing`: a key none of whose calls returned has no entry.
  * `render_hydrate_calls`: during hydration, calls with the keys of the server's calls receive,
    for each server call that returned, a value that serializes as the value the server call
    returned, without calling `fn` (api.hydratable.client.transferred); for a key none of whose
    server calls returned, the client throws `hydratable_missing_but_required` in development mode
    and warns `hydratable_missing_but_expected` otherwise (api.hydratable.client.missing-dev,
    api.hydratable.client.missing-prod).

  The calls of a render are given as a list in the order in which the render performs them: the
  core language of SvelteRender has no `hydratable` call (sec-annex-d-ssr-hydser-not-proved).
-/
import SvelteSSR.HydSerProps

namespace SvelteSSR.HSer

open SvelteSSR SvelteSSR.Hydratable

set_option linter.unusedSectionVars false

/-- A call of `hydratable` (sec-hydratable): its key and the completion of its `fn`. -/
structure Call (V E : Type) where
  key : String
  fn : Except E V

section run
variable {V S E : Type} [DecidableEq S] (Z : Ser V S) (dev : Bool)

/-- The calls of `hydratable` of a render on the server, in order (sec-hydratable-server): the
    outcome of each call and the final table. A call that throws leaves the table unchanged. -/
def srvRun : Table V S → List (Call V E) → List (SOut V S E) × Table V S
  | t, [] => ([], t)
  | t, c :: cs =>
    match hydratableSrv Z dev (some t) c.key c.fn with
    | .ok v t' cl => let r := srvRun t' cs; (.ok v t' cl :: r.1, r.2)
    | o => let r := srvRun t cs; (o :: r.1, r.2)

/-- The calls of `hydratable` of the hydrating client, in order (sec-hydratable-client). -/
def cliRun (tr : List (String × S)) (cs : List (Call V E)) : List (COut V E) :=
  cs.map fun c => hydratableCli Z dev true tr c.key c.fn

theorem srvRun_length : ∀ (t : Table V S) (cs : List (Call V E)), (srvRun Z dev t cs).1.length = cs.length
  | t, [] => rfl
  | t, c :: cs => by
    simp only [srvRun]
    split <;> simp [srvRun_length]

/-- **Reachable tables hold the serializations of their values** (sec-hydratable-server steps 5
    and 6): the final table of the calls of a render, from a table with this property (the empty
    table of a render has it), has it. -/
theorem srvRun_tableOK : ∀ (t : Table V S) (cs : List (Call V E)), TableOK Z t →
    TableOK Z (srvRun Z dev t cs).2
  | t, [], h => h
  | t, c :: cs, h => by
    simp only [srvRun]
    split
    · rename_i v t' cl hc
      exact srvRun_tableOK t' cs (srv_tableOK Z dev t h c.key c.fn v t' cl hc)
    · exact srvRun_tableOK t cs h

theorem find_append_of_some (t : Table V S) (k : String) (e : Entry V S) (x : String × Entry V S)
    (h : Table.find t k = some e) : Table.find (t ++ [x]) k = some e := by
  simp only [Table.find, Option.map_eq_some_iff] at h ⊢
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, by rw [List.find?_append, ha]; rfl, rfl⟩

theorem find_append_self (t : Table V S) (k : String) (e : Entry V S) (h : Table.find t k = none) :
    Table.find (t ++ [(k, e)]) k = some e := by
  simp only [Table.find, Option.map_eq_none_iff] at h
  simp [Table.find, List.find?_append, h]

/-- An entry stays: a call keeps the entries of the table (sec-hydratable-server step 6 only adds
    an entry for a key that has none). -/
theorem srv_keeps (t : Table V S) (key : String) (fn : Except E V) (v : V) (t' : Table V S)
    (cl : Bool) (h : hydratableSrv Z dev (some t) key fn = .ok v t' cl) (k : String) (e : Entry V S)
    (hk : Table.find t k = some e) : Table.find t' k = some e := by
  simp only [hydratableSrv] at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact hk
    · cases h; exact hk
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact find_append_of_some _ _ _ _ hk

/-- A call that returns `v` leaves an entry for its key whose value is `v`
    (api.hydratable.server.value, api.hydratable.server.same-key). -/
theorem srv_entry (t : Table V S) (key : String) (fn : Except E V) (v : V) (t' : Table V S)
    (cl : Bool) (h : hydratableSrv Z dev (some t) key fn = .ok v t' cl) :
    ∃ e, Table.find t' key = some e ∧ e.value = v := by
  simp only [hydratableSrv] at h
  split at h
  · rename_i ent hf
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact ⟨ent, hf, rfl⟩
    · cases h; exact ⟨ent, hf, rfl⟩
  · rename_i hf
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i v' s _
        cases h
        exact ⟨⟨v, s⟩, find_append_self _ _ _ hf, rfl⟩

theorem srvRun_keeps : ∀ (t : Table V S) (cs : List (Call V E)) (k : String) (e : Entry V S),
    Table.find t k = some e → Table.find (srvRun Z dev t cs).2 k = some e
  | t, [], k, e, h => h
  | t, c :: cs, k, e, h => by
    simp only [srvRun]
    split
    · rename_i v t' cl hc
      exact srvRun_keeps t' cs k e (srv_keeps Z dev t c.key c.fn v t' cl hc k e h)
    · exact srvRun_keeps t cs k e h

/-- **The value a server call returned is the value of the final entry of its key**
    (api.hydratable.server.value, api.hydratable.server.same-key; an invariant of the runs of a
    render): for the i-th call of a render, if it returned `v`, the final table has an entry for
    its key whose value is `v`. -/
theorem srvRun_entry : ∀ (t : Table V S) (cs : List (Call V E)) (i : Nat) (c : Call V E)
    (v : V) (t' : Table V S) (cl : Bool),
    cs[i]? = some c → (srvRun Z dev t cs).1[i]? = some (.ok v t' cl) →
    ∃ e, Table.find (srvRun Z dev t cs).2 c.key = some e ∧ e.value = v
  | t, [], i, c, v, t', cl, hc, _ => by simp at hc
  | t, d :: cs, 0, c, v, t', cl, hc, ho => by
    simp at hc; subst hc
    simp only [srvRun] at ho ⊢
    split at ho
    · rename_i v0 t0 cl0 hd
      simp at ho
      obtain ⟨rfl, rfl, rfl⟩ := ho
      obtain ⟨e, he, hv⟩ := srv_entry Z dev t d.key d.fn v0 t0 cl0 hd
      exact ⟨e, srvRun_keeps Z dev t0 cs d.key e he, hv⟩
    · rename_i hn
      simp at ho
      exact absurd ho (hn v t' cl)
  | t, d :: cs, i + 1, c, v, t', cl, hc, ho => by
    simp at hc
    simp only [srvRun] at ho ⊢
    split at ho
    · rename_i v0 t0 cl0 _
      simp at ho
      exact srvRun_entry t0 cs i c v t' cl hc ho
    · simp at ho
      exact srvRun_entry t cs i c v t' cl hc ho

/-- **A key none of whose calls returned has no entry** (sec-hydratable-server step 6, and the
    paragraph after the algorithm: when the exception of a call is caught, "the key has no
    entry"). -/
theorem srvRun_missing : ∀ (t : Table V S) (cs : List (Call V E)) (k : String),
    Table.find t k = none →
    (∀ (i : Nat) (c : Call V E), cs[i]? = some c → c.key = k → ∀ (v : V) (t' : Table V S) (cl : Bool),
      (srvRun Z dev t cs).1[i]? ≠ some (SOut.ok v t' cl)) →
    Table.find (srvRun Z dev t cs).2 k = none
  | t, [], k, h, _ => h
  | t, d :: cs, k, h, hn => by
    simp only [srvRun] at hn ⊢
    split
    · rename_i v0 t0 cl0 hd
      have h0 := hn 0 d rfl
      by_cases hk : d.key = k
      · subst hk
        exact absurd (by simp only [hd]; rfl) (h0 rfl v0 t0 cl0)
      · have ht0 : Table.find t0 k = none := by
          simp only [hydratableSrv] at hd
          split at hd
          · split at hd
            · split at hd
              · cases hd
              · split at hd
                · cases hd
                · cases hd; exact h
            · cases hd; exact h
          · split at hd
            · cases hd
            · split at hd
              · cases hd
              · cases hd
                simp only [Table.find, Option.map_eq_none_iff] at h ⊢
                rw [List.find?_append, h]
                simp [hk]
        refine srvRun_missing t0 cs k ht0 (fun i c hc hck v t' cl => ?_)
        have := hn (i + 1) c (by simpa using hc) hck v t' cl
        simp only [hd] at this
        simpa using this
    · refine srvRun_missing t cs k h (fun i c hc hck v t' cl => ?_)
      have := hn (i + 1) c (by simpa using hc) hck v t' cl
      split at this <;> simp_all

end run

/-! ## The render and the hydrating client -/

section render
variable {V S E : Type} [DecidableEq S] (Z : Ser V S) (dev : Bool)

/-- **The client's calls receive the server's values** (api.hydratable.server.value,
    api.hydratable.client.transferred, sec-serializehydratables step 5): take the calls of a render
    from the empty table and the entries made available by executing the text of the script of
    the final table; let the hydrating client make calls with the same keys in the same order
    (with any `fn`). Then for every server call that returned `v`, the client call at the same
    position returns, without calling `fn` and without a warning, a value that serializes as
    `v`. -/
theorem render_hydrate_calls (hZ : Z.Lawful) (cs cs' : List (Call V E))
    (hkeys : cs'.map Call.key = cs.map Call.key) (i : Nat) (c : Call V E) (v : V) (t' : Table V S)
    (cl : Bool) (hc : cs[i]? = some c) (ho : (srvRun Z dev [] cs).1[i]? = some (.ok v t' cl)) :
    ∃ v', (cliRun Z dev (Z.run (scriptText Z (srvRun Z dev [] cs).2)) cs')[i]? = some (.ok v' false []) ∧
      Z.ser v' = Z.ser v := by
  obtain ⟨e, he, hv⟩ := srvRun_entry Z dev [] cs i c v t' cl hc ho
  have hok := srvRun_tableOK Z dev [] cs (fun _ h => by simp at h)
  obtain ⟨c', hc'⟩ : ∃ c', cs'[i]? = some c' := by
    have hl : i < cs'.length := by
      have := congrArg List.length hkeys
      simp at this
      have : i < cs.length := (List.getElem?_eq_some_iff.mp hc).1
      omega
    exact ⟨cs'[i], List.getElem?_eq_getElem hl⟩
  have hkey : c'.key = c.key := by
    have := congrArg (fun l => l[i]?) hkeys
    simp [hc, hc'] at this
    exact this
  refine ⟨Z.deser e.ser, ?_, ?_⟩
  · simp only [cliRun, List.getElem?_map, hc', Option.map_some, scriptText, hZ.run_enc]
    rw [hkey, cli_transferred Z dev _ c.key e.ser (lookup_of_find _ c.key e he) c'.fn]
  · obtain ⟨k, hk⟩ := find_mem _ c.key e he
    rw [hZ.ser_deser, ← hv]
    exact (hok (k, e) hk).symm

/-- **A key that the server did not transfer** (api.hydratable.client.missing-dev,
    api.hydratable.client.missing-prod): when none of the server calls with a key returned, a
    client call with that key during hydration throws `hydratable_missing_but_required` in
    development mode; in production mode it warns `hydratable_missing_but_expected` and calls
    `fn`. -/
theorem render_hydrate_missing (hZ : Z.Lawful) (cs : List (Call V E)) (k : String)
    (hn : ∀ (i : Nat) (c : Call V E), cs[i]? = some c → c.key = k → ∀ (v : V) (t' : Table V S) (cl : Bool),
      (srvRun Z dev [] cs).1[i]? ≠ some (SOut.ok v t' cl))
    (fn : Except E V) :
    hydratableCli Z dev true (Z.run (scriptText Z (srvRun Z dev [] cs).2)) k fn =
      (if dev then .missingRequired else
        match fn with
        | .ok v => .ok v true ["hydratable_missing_but_expected"]
        | .error e => .threw e) := by
  have hm := srvRun_missing Z dev [] cs k (by simp [Table.find]) hn
  have hl : ((srvRun Z dev [] cs).2.map (fun e => (e.1, e.2.ser))).lookup k = none := by
    generalize (srvRun Z dev [] cs).2 = t at hm
    induction t with
    | nil => rfl
    | cons x t ih =>
      by_cases hx : x.1 = k
      · simp [Table.find, hx] at hm
      · have hx' : (k == x.1) = false := beq_eq_false_iff_ne.mpr (fun e => hx e.symm)
        have hm' : Table.find t k = none := by
          simp only [Table.find, List.find?_cons] at hm ⊢
          have : (x.1 == k) = false := by simpa using hx
          simpa [this] using hm
        simp [List.lookup, hx', ih hm']
  simp only [scriptText, hZ.run_enc, hydratableCli, hl]
  cases dev <;> cases fn <;> rfl

end render

end SvelteSSR.HSer
