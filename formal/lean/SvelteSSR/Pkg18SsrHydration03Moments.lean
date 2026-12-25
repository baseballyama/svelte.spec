/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: what the fields of a result and the table of a
  render are, in terms of the steps of the program (sec-hydratable-server, sec-rendercomponent,
  sec-serializehydratables).

  The theorems of `Pkg18SsrHydration03Proofs.lean` speak about the time `contentAt`, the calls
  `contentCalls` and the exception `err` of a result, and about earlier calls that returned a value.
  Here these are tied to the run:

  * `entry_iff`, `first_call_table`, `throwing_call_keeps`: api.hydratable.server.value with the
    hydratable table itself: a key has an entry exactly when an earlier call with it returned a value;
    a call with a key without one calls its function; a call that throws leaves every table as it is.
  * `content_moment`, `content_fixed`: a result appears in the step in which the last piece of work
    awaited by the content ends, with the time, the number of calls and the table of that step, which
    no later step changes (api.hydratable.server.unresolved).
  * `content_error`: a render has an exception exactly when, in some step of the run, an uncaught
    exception left a piece of work awaited by its content (`Clean`).
  * `clobbering_code`: a clobbering call fails the render with `hydratable_clobbering` when the promises
    of the values made up to that call are fulfilled, whatever the other values of the render contain
    (api.hydratable.server.clobbering).
-/
import SvelteSSR.Pkg18SsrHydration03Proofs

namespace SvelteSSR.Pkg18SsrHydration03

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.HSer

set_option linter.unusedSectionVars false

section
variable {W V S E : Type} [DecidableEq S] (Z : TSer V S) (dev : Bool)

/-! ## The hydratable table -/

/-- **The entries of the table** (sec-hydratable-server steps 3 and 6): a key has no entry in the
    table of a render exactly when no call of this render with the key has returned a value. -/
theorem entry_iff (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (key : String) :
    x.data.table.find key = none ↔ ∀ e ∈ s.log, e.cur = some r → e.key = key → ∀ v, e.out ≠ .ok v := by
  obtain ⟨h1, h2⟩ := (reach_inv Z dev prog w s h).data r x hx
  rw [h1]
  constructor
  · intro hn e he hcur hk v hv
    obtain ⟨i, hi⟩ : ∃ i : Nat, (s.log.filter (·.cur == some r))[i]? = some e :=
      List.mem_iff_getElem?.mp (List.mem_filter.mpr ⟨he, by simpa using hcur⟩)
    obtain ⟨ent, hf, -⟩ := returned_entry Z dev (callsOf r s.log) i ⟨e.key, (e.f e.now e.before.1).1⟩ v
      (by simp only [callsOf, List.getElem?_map, hi]; rfl)
      (by rw [← h2]; simp only [outsOf, List.getElem?_map, hi, Option.map_some, hv])
    simp only [hk, hn] at hf
    cases hf
  · intro hno
    refine replay_find_none Z dev _ key fun i c hci hk v ho => ?_
    rw [← h2] at ho
    obtain ⟨e, he, hcur, hkey, hout⟩ := calls_outs r s.log i c _ hci ho
    exact hno e he hcur (hkey.trans hk) v hout

/-- **A call with a key that has no entry in the hydratable table** (api.hydratable.server.value): it
    calls `fn` once and has its result, or throws the exception of `fn` or that of the
    serialization. -/
theorem first_call_table (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (n : Nat) (fr : Frame W V E) (fs : List (Frame W V E)) (key : String) (f : Fn W V E) (caught : Bool)
    (rest : List (Stm W V E)) (hs : s.stack = fr :: fs) (hc : fr.code = .call key f caught :: rest)
    (r : RId) (hr : owner fr.path = some r) (x : Render V S E) (hx : s.renders[r]? = some x)
    (hno : x.data.table.find key = none) :
    ∃ e, (step Z dev n s).log = s.log ++ [e] ∧ e.cur = some r ∧ e.key = key ∧
      (step Z dev n s).heap = ((f s.now s.heap.1).2, s.heap.2 + 1) ∧
      e.out = match (f s.now s.heap.1).1 with
        | .error x => .error (.user (some x))
        | .ok v => if (Z.ser v).isSome then .ok v else .error (.user none) :=
  first_call Z dev prog w s h n fr fs key f caught rest hs hc r hr
    ((entry_iff Z dev prog w s h r x hx key).mp hno)

/-- **A call that throws changes no table** (api.hydratable.server.value, "adds no entry"): after the
    step in which a call throws, whoever catches the exception, every render has the hydratable
    data that it had. -/
theorem throwing_call_keeps (prog : List (Stm W V E)) (w : W) (s : St W V S E)
    (h : Reach Z dev (init prog w) s) (n : Nat) (fr : Frame W V E) (fs : List (Frame W V E)) (key : String)
    (f : Fn W V E) (caught : Bool) (rest : List (Stm W V E)) (_hs : s.stack = fr :: fs)
    (_hc : fr.code = .call key f caught :: rest) (e : Event W V E) (hl : (step Z dev n s).log = s.log ++ [e])
    (x : Err E) (hx : e.out = .error x) (r : RId) (y : Render V S E) (hy : s.renders[r]? = some y) :
    ∃ y', (step Z dev n s).renders[r]? = some y' ∧ y'.data = y.data := by
  obtain ⟨y', hy', -⟩ := step_later Z dev n s r y hy
  refine ⟨y', hy', ?_⟩
  rw [((reach_inv Z dev prog w _ (.step n h)).data r y' hy').1, hl,
    ((reach_inv Z dev prog w s h).data r y hy).1]
  exact throwing_call Z dev s.log prog w _ (.step n h) e [] hl x hx r

/-! ## Uncaught exceptions -/

/-- The exception that the next statement of the running code throws and does not catch, if any
    (sec-hydratable-server; `await` in a synchronous render, sec-async-server). -/
def thrown (s : St W V S E) : Option (Err E) :=
  match s.stack with
  | [] => none
  | fr :: _ =>
    match fr.code with
    | .call key f false :: _ =>
      match (callEvent Z dev s fr key f).out with
      | .error e => some e
      | .ok _ => none
    | .await _ :: _ => if fr.sync then some (.svelte "await_invalid") else none
    | .join _ :: _ => if fr.sync then some (.svelte "await_invalid") else none
    | .invoke g :: _ => if (s.globals.find? (·.name == g)).isSome then none else some (.user none)
    | .throw e :: _ => some (.user (some e))
    | _ => none

/-- The frames that an exception ends: those that called each other synchronously, and the first one
    that was not called by the frame below it. -/
def unwound : List (Frame W V E) → List (Frame W V E)
  | [] => []
  | fr :: fs => if fr.kind = .inner then fr :: unwound fs else [fr]

/-- In the next step, an uncaught exception ends a piece of work that the content of `r` awaits. -/
def Leaves (s : St W V S E) (r : RId) (e : Err E) : Prop :=
  thrown Z dev s = some e ∧ ∃ g ∈ unwound s.stack, g.awaitedBy = some r

/-- The run so far had no step in which an uncaught exception ended a piece of work that the content of
    `r` awaits. -/
inductive Clean (s₀ : St W V S E) (r : RId) : St W V S E → Prop
  | refl : Clean s₀ r s₀
  | step (n : Nat) {s : St W V S E} : Clean s₀ r s → (∀ e, ¬ Leaves Z dev s r e) →
      Clean s₀ r (step Z dev n s)

/-- A result made at the time `now`, after `n` calls, for the render `x`. -/
structure Fresh (now n : Nat) (x : Render V S E) (y : Result V S E) : Prop where
  at_ : y.contentAt = now
  calls : y.contentCalls = n
  table : y.contentTable = x.data.table
  err : y.err = x.err

/-- The result `y'` is about the same content as `y`. -/
structure SameContent (y y' : Result V S E) : Prop where
  at_ : y'.contentAt = y.contentAt
  calls : y'.contentCalls = y.contentCalls
  table : y'.contentTable = y.contentTable
  err : y'.err = y.err

theorem release_ne (now calls : Nat) (o : Option RId) (e : Option (Err E)) (rs : List (Render V S E)) (r : RId)
    (h : o ≠ some r) : (release Z now calls o e rs)[r]? = rs[r]? := by
  cases o with
  | none => rfl
  | some i =>
    have : i ≠ r := fun h' => h (by rw [h'])
    simp [release, this]

theorem release_eq (now calls : Nat) (e : Option (Err E)) (rs : List (Render V S E)) (r : RId) (x : Render V S E)
    (hx : rs[r]? = some x) : ∃ x', (release Z now calls (some r) e rs)[r]? = some x' ∧ x'.data = x.data ∧
      x'.err = x.err.or e ∧ (x'.result = x.result ∧ x.live ≠ 1 ∨ ∃ y, x'.result = some y ∧ Fresh now calls x' y) := by
  have h0 : (release Z now calls (some r) e rs)[r]? = some { x with
      live := x.live - 1, err := x.err.or e,
      result := if x.live = 1 then some (complete Z now calls x.data.table calls (x.err.or e) x.data) else x.result } := by
    simp [release, hx]
  refine ⟨_, h0, rfl, rfl, ?_⟩
  by_cases h : x.live = 1
  · exact .inr ⟨_, by simp only [h, ite_true]; rfl, rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨by simp [h], h⟩

/-- The frames that an exception ends change only the renders whose content awaits them. -/
theorem raise_ne (e : Err E) (r : RId) : ∀ (fs : List (Frame W V E)) (s : St W V S E),
    (∀ g ∈ unwound fs, g.awaitedBy ≠ some r) → (raise Z e fs s).renders[r]? = s.renders[r]?
  | [], _, _ => rfl
  | fr :: fs, s, h => by
    unfold unwound at h
    unfold raise
    simp only
    split
    · rename_i hk
      simp only [hk, ite_true, List.mem_cons, forall_eq_or_imp] at h
      rw [raise_ne e r fs _ h.2]
      exact release_ne Z _ _ _ _ _ r h.1
    · rename_i hk
      simp only [hk, ite_false, List.mem_singleton, forall_eq] at h
      exact release_ne Z _ _ _ _ _ r h

theorem raise_effect (e : Err E) (r : RId) : ∀ (fs : List (Frame W V E)) (s : St W V S E) (x : Render V S E),
    s.renders[r]? = some x → ∃ x', (raise Z e fs s).renders[r]? = some x' ∧ x'.data = x.data ∧
      ((∃ g ∈ unwound fs, g.awaitedBy = some r) → x'.err = x.err.or (some e)) ∧
      (x'.result = x.result ∨ ∃ y, x'.result = some y ∧ Fresh s.now s.log.length x' y)
  | [], _, x, hx => ⟨x, hx, rfl, by simp [unwound], .inl rfl⟩
  | fr :: fs, s, x, hx => by
    have or_or : ∀ o : Option (Err E), (o.or (some e)).or (some e) = o.or (some e) := by
      intro o; cases o <;> rfl
    unfold raise unwound
    simp only
    by_cases h : fr.awaitedBy = some r
    · obtain ⟨x1, hx1, hd1, he1, hr1⟩ := release_eq Z s.now s.log.length (some e) s.renders r x hx
      rw [← h] at hx1
      split
      · by_cases hrest : ∃ g ∈ unwound fs, g.awaitedBy = some r
        · obtain ⟨x2, hx2, hd2, he2, hr2⟩ := raise_effect e r fs { s with
            ctx := leave fr.kind s.ctx, stack := fs,
            renders := release Z s.now s.log.length fr.awaitedBy (some e) s.renders } x1 hx1
          have herr : x2.err = x1.err := by rw [he2 hrest, he1, or_or]
          refine ⟨x2, hx2, hd2.trans hd1, fun _ => herr.trans he1, ?_⟩
          rcases hr2 with hr2 | hr2
          · rcases hr1 with ⟨hr1, -⟩ | ⟨y, hy, hf⟩
            · exact .inl (hr2.trans hr1)
            · exact .inr ⟨y, hr2.trans hy, hf.at_, hf.calls, by rw [hf.table, hd2], by rw [hf.err, herr]⟩
          · exact .inr hr2
        · have hne := raise_ne Z e r fs { s with
            ctx := leave fr.kind s.ctx, stack := fs,
            renders := release Z s.now s.log.length fr.awaitedBy (some e) s.renders }
            (fun g hg ha => hrest ⟨g, hg, ha⟩)
          exact ⟨x1, hne.trans hx1, hd1, fun _ => he1, hr1.imp And.left id⟩
      · exact ⟨x1, hx1, hd1, fun _ => he1, hr1.imp And.left id⟩
    · have hx1 : (release Z s.now s.log.length fr.awaitedBy (some e) s.renders)[r]? = some x := by
        rw [release_ne Z _ _ _ _ _ r h, hx]
      split
      · obtain ⟨x2, hx2, hd2, he2, hr2⟩ := raise_effect e r fs { s with
          ctx := leave fr.kind s.ctx, stack := fs,
          renders := release Z s.now s.log.length fr.awaitedBy (some e) s.renders } x hx1
        refine ⟨x2, hx2, hd2, ?_, hr2⟩
        rintro ⟨g, hg, ha⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd ha h
        · exact he2 ⟨g, hg, ha⟩
      · refine ⟨x, hx1, rfl, ?_, .inl rfl⟩
        rintro ⟨g, hg, ha⟩
        simp only [List.mem_singleton] at hg
        subst hg
        exact absurd ha h

/-- What a step does to one render `x`, apart from its hydratable data: its exception, and its
    result, which stays about the same content, or is made in this step. -/
def Effect (s s' : St W V S E) (r : RId) (x x' : Render V S E) : Prop :=
  ((∀ e, Leaves Z dev s r e → x'.err = x.err.or (some e)) ∧
    ((∀ e, ¬ Leaves Z dev s r e) → x'.err = x.err)) ∧
  ((x.result = none ∧ x'.result = none ∨ ∃ y y', x.result = some y ∧ x'.result = some y' ∧ SameContent y y') ∨
    (∃ g ∈ s.stack, g.awaitedBy = some r) ∧ ∃ y, x'.result = some y ∧ Fresh s.now s'.log.length x' y)

theorem same_kept (x x' : Render V S E) (h : x'.result = x.result) :
    x.result = none ∧ x'.result = none ∨ ∃ y y', x.result = some y ∧ x'.result = some y' ∧ SameContent y y' := by
  cases hr : x.result with
  | none => exact .inl ⟨rfl, h.trans hr⟩
  | some y => exact .inr ⟨y, y, rfl, h.trans hr, rfl, rfl, rfl, rfl⟩

/-- The data of the call that the machine makes are those of `callEvent`. -/
theorem call_out {prog : List (Stm W V E)} {w : W} {s : St W V S E} (h : Reach Z dev (init prog w) s)
    {fr : Frame W V E} {fs : List (Frame W V E)} (hs : s.stack = fr :: fs) (key : String) (f : Fn W V E) :
    (hydratable Z dev (((getRenderContext s fr).bind (s.renders[·]?)).map (·.data)) key f s.now s.heap).1 =
      (callEvent Z dev s fr key f).out := by
  have hi := reach_inv Z dev prog w s h
  rw [hi.curData Z dev hs, hi.context Z dev hs]; rfl

theorem unwound_sub : ∀ (fs : List (Frame W V E)), ∀ g ∈ unwound fs, g ∈ fs
  | [], g, hg => by simp [unwound] at hg
  | fr :: fs, g, hg => by
    unfold unwound at hg
    split at hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · simp
      · exact List.mem_cons_of_mem _ (unwound_sub fs g hg)
    · rw [List.mem_singleton.mp hg]; simp

/-- What an uncaught exception of the next statement does, from a state `s1` that differs from `s` only
    in the hydratable data. -/
theorem raise_step (s s1 : St W V S E) (r : RId) (x x1 : Render V S E) (e : Err E)
    (ht : thrown Z dev s = some e) (hx1 : s1.renders[r]? = some x1) (hn : s1.now = s.now) (herr : x1.err = x.err)
    (hres : x.result = none ∧ x1.result = none ∨
      ∃ y y', x.result = some y ∧ x1.result = some y' ∧ SameContent y y') :
    ∃ x', (raise Z e s.stack s1).renders[r]? = some x' ∧ Effect Z dev s (raise Z e s.stack s1) r x x' := by
  by_cases hw : ∃ g ∈ unwound s.stack, g.awaitedBy = some r
  · obtain ⟨x', hx', -, he, hr⟩ := raise_effect Z e r s.stack s1 x1 hx1
    refine ⟨x', hx', ⟨fun e' hl => ?_, fun hl => absurd ⟨ht, hw⟩ (hl e)⟩, ?_⟩
    · have : e' = e := by have := hl.1; rw [ht] at this; cases this; rfl
      rw [he hw, herr, this]
    · rcases hr with hr | ⟨y, hy, hf⟩
      · rw [hr]; exact .inl hres
      · obtain ⟨g, hg, ha⟩ := hw
        exact .inr ⟨⟨g, unwound_sub _ g hg, ha⟩, y, hy, hf.at_.trans hn, by rw [hf.calls, (raise_log Z _ _ _).1], hf.table, hf.err⟩
  · refine ⟨x1, (raise_ne Z e r s.stack s1 fun g hg ha => hw ⟨g, hg, ha⟩).trans hx1,
      ⟨fun e' hl => absurd hl.2 hw, fun _ => herr⟩, .inl hres⟩

/-- **The effect of a step on a render.** -/
theorem step_effect (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s) (n : Nat)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) :
    ∃ x', (step Z dev n s).renders[r]? = some x' ∧ Effect Z dev s (step Z dev n s) r x x' := by
  -- a step that throws nothing and keeps the exception and the result
  have quiet : ∀ (s' : St W V S E) (x' : Render V S E), thrown Z dev s = none → s'.renders[r]? = some x' →
      x'.err = x.err → (x.result = none ∧ x'.result = none ∨
        ∃ y y', x.result = some y ∧ x'.result = some y' ∧ SameContent y y') →
      ∃ x', s'.renders[r]? = some x' ∧ Effect Z dev s s' r x x' := fun s' x' ht hx' he hr =>
    ⟨x', hx', ⟨fun e hl => (by have := hl.1; rw [ht] at this; cases this), fun _ => he⟩, .inl hr⟩
  have same := same_kept x x rfl
  cases hs : s.stack with
  | nil =>
    have ht : thrown Z dev s = none := by simp [thrown, hs]
    refine quiet _ x ht ?_ rfl same
    unfold step
    rw [hs]
    simp only
    split
    · exact hx
    · split <;> exact hx
  | cons fr fs =>
    cases hc : fr.code with
    | nil =>
      have ht : thrown Z dev s = none := by simp [thrown, hs, hc]
      have hstep : step Z dev n s = { s with
          ctx := leave fr.kind s.ctx, stack := fs,
          renders := release Z s.now s.log.length fr.awaitedBy none s.renders } := by simp [step, hs, hc]
      rw [hstep]
      by_cases ha : fr.awaitedBy = some r
      · obtain ⟨x', hx', -, he, hr⟩ := release_eq Z s.now s.log.length none s.renders r x hx
        rw [ha]
        refine ⟨x', hx', ⟨fun e hl => (by have := hl.1; rw [ht] at this; cases this), fun _ => ?_⟩, ?_⟩
        · rw [he]; cases x.err <;> rfl
        · rcases hr with ⟨hr, -⟩ | hr
          · exact .inl (same_kept x x' hr)
          · exact .inr ⟨⟨fr, by simp [hs], ha⟩, hr⟩
      · exact quiet _ x ht (by rw [release_ne Z _ _ _ _ _ r ha, hx]) rfl same
    | cons c rest =>
      have hstep : step Z dev n s = exec Z dev s fr fs rest c := by simp [step, hs, hc]
      rw [hstep]
      cases c with
      | call key f caught =>
        -- the call itself
        have h1 : ∃ x1, (called Z dev s fr key f).renders[r]? = some x1 ∧ x1.err = x.err ∧
            (x.result = none ∧ x1.result = none ∨
              ∃ y y', x.result = some y ∧ x1.result = some y' ∧ SameContent y y') := by
          simp only [called]
          split
          · rename_i i d _ _
            by_cases hir : i = r
            · have h0 : (s.renders.modify i fun x =>
                  { x with data := d, result := x.result.map (extend Z s.now (s.log.length + 1) d) })[r]? =
                  some { x with data := d, result := x.result.map (extend Z s.now (s.log.length + 1) d) } := by
                simp [hir, hx]
              refine ⟨_, h0, rfl, ?_⟩
              cases hr : x.result with
              | none => exact .inl ⟨rfl, rfl⟩
              | some y =>
                refine .inr ⟨y, _, rfl, rfl, ?_⟩
                unfold extend
                split <;> exact ⟨rfl, rfl, rfl, rfl⟩
            · exact ⟨x, by simp [hir, hx], rfl, same⟩
          · exact ⟨x, hx, rfl, same⟩
        obtain ⟨x1, hx1, he1, hr1⟩ := h1
        have ho := call_out Z dev h hs key f
        simp only [exec, doCall_eq]
        generalize (hydratable Z dev (((getRenderContext s fr).bind (s.renders[·]?)).map (·.data)) key f s.now
          s.heap).1 = q at ho ⊢
        cases caught with
        | true => cases q <;> exact quiet _ x1 (by simp [thrown, hs, hc]) hx1 he1 hr1
        | false =>
          cases q with
          | ok v => exact quiet _ x1 (by simp only [thrown, hs, hc]; rw [← ho]) hx1 he1 hr1
          | error e =>
            have ht : thrown Z dev s = some e := by simp only [thrown, hs, hc]; rw [← ho]
            have := raise_step Z dev s (called Z dev s fr key f) r x x1 e ht hx1 rfl he1 hr1
            rwa [hs] at this
      | await d =>
        simp only [exec]
        split
        · rename_i hsy
          have ht : thrown Z dev s = some (.svelte "await_invalid") := by simp [thrown, hs, hc, hsy]
          have := raise_step Z dev s s r x x _ ht hx rfl rfl same
          rwa [hs] at this
        · rename_i hsy
          exact quiet _ x (by simp [thrown, hs, hc, hsy]) hx rfl same
      | join d =>
        simp only [exec]
        split
        · rename_i hsy
          have ht : thrown Z dev s = some (.svelte "await_invalid") := by simp [thrown, hs, hc, hsy]
          have := raise_step Z dev s s r x x _ ht hx rfl rfl same
          rwa [hs] at this
        · rename_i hsy
          exact quiet _ x (by simp [thrown, hs, hc, hsy]) hx rfl same
      | invoke g =>
        simp only [exec]
        split
        · rename_i c' hf
          exact quiet _ x (by simp [thrown, hs, hc, hf]) hx rfl same
        · rename_i hf
          have ht : thrown Z dev s = some (.user none) := by simp only [thrown, hs, hc, hf]; rfl
          have := raise_step Z dev s s r x x _ ht hx rfl rfl same
          rwa [hs] at this
      | throw e =>
        have ht : thrown Z dev s = some (.user (some e)) := by simp [thrown, hs, hc]
        have := raise_step Z dev s s r x x _ ht hx rfl rfl same
        rwa [hs] at this
      | comp b =>
        have ht : thrown Z dev s = none := by simp [thrown, hs, hc]
        cases ha : fr.awaitedBy with
        | none => exact quiet _ x ht (by simp only [exec, retain, ha]; exact hx) rfl same
        | some i =>
          by_cases hir : i = r
          · exact quiet _ { x with live := x.live + 1 } ht (by simp [exec, retain, ha, hx, hir]) rfl same
          · exact quiet _ x ht (by simp [exec, retain, ha, hx, hir]) rfl same
      | render b =>
        refine quiet _ x (by simp [thrown, hs, hc]) ?_ rfl same
        simp only [exec]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
      | fork b => exact quiet _ x (by simp [thrown, hs, hc]) hx rfl same
      | react d b => exact quiet _ x (by simp [thrown, hs, hc]) hx rfl same
      | syncRender b => exact quiet _ x (by simp [thrown, hs, hc]) hx rfl same
      | define g b => exact quiet _ x (by simp [thrown, hs, hc]) hx rfl same

/-- When the content of a render has been produced, no exception reaches it any more. -/
theorem no_leaves (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (hr : x.result.isSome = true) (e : Err E) :
    ¬ Leaves Z dev s r e := by
  rintro ⟨-, g, hg, ha⟩
  exact (content_produced Z dev prog w s h r x hx).mp hr g (.inl (unwound_sub _ g hg)) ha

/-! ## The moment at which the content is produced -/

/-- **The content is produced at the end of the last awaited work** (api.hydratable.server.unresolved,
    "once the content of the render has been produced"): when a step gives a render its result, the
    result has the time of this step, the number of all calls made until its end, and the table of
    the render at its end; by `content_produced` it is the step in which the last piece of work that
    the content awaits ends. -/
theorem content_moment (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s) (n : Nat)
    (r : RId) (x x' : Render V S E) (hx : s.renders[r]? = some x) (hn : x.result = none)
    (hx' : (step Z dev n s).renders[r]? = some x') (y : Result V S E) (hy : x'.result = some y) :
    y.contentAt = s.now ∧ y.contentCalls = (step Z dev n s).log.length ∧ y.contentTable = x'.data.table := by
  obtain ⟨x1, hx1, -, hr⟩ := step_effect Z dev prog w s h n r x hx
  rw [hx'] at hx1; cases hx1
  rcases hr with (⟨-, h1⟩ | ⟨y0, _, h1, -⟩) | ⟨-, y1, h1, hf⟩
  · rw [h1] at hy; cases hy
  · rw [hn] at h1; cases h1
  · rw [h1] at hy; cases hy; exact ⟨hf.at_, hf.calls, hf.table⟩

/-- **And only once** (api.hydratable.server.unresolved): later steps do not change the time, the calls
    and the table with which the content was produced, nor whether it threw. -/
theorem content_fixed (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y)
    (s' : St W V S E) (h' : Reach Z dev s s') :
    ∃ x' y', s'.renders[r]? = some x' ∧ x'.result = some y' ∧ SameContent y y' := by
  induction h' with
  | refl => exact ⟨x, y, hx, hy, rfl, rfl, rfl, rfl⟩
  | step n h1 ih =>
    rename_i s1
    obtain ⟨x1, y1, hx1, hy1, hs1⟩ := ih
    have hr1 : Reach Z dev (init prog w) s1 := h.trans Z dev h1
    obtain ⟨x2, hx2, -, hr⟩ := step_effect Z dev prog w s1 hr1 n r x1 hx1
    rcases hr with (⟨h2, -⟩ | ⟨y0, y2, h2, hy2, hs2⟩) | ⟨⟨g, hg, ha⟩, -⟩
    · rw [hy1] at h2; cases h2
    · rw [hy1] at h2; cases h2
      exact ⟨x2, y2, hx2, hy2, hs2.at_.trans hs1.at_, hs2.calls.trans hs1.calls, hs2.table.trans hs1.table,
        hs2.err.trans hs1.err⟩
    · exact absurd ha ((content_produced Z dev prog w s1 hr1 r x1 hx1).mp (by simp [hy1]) g (.inl hg))

/-! ## The exception of a render -/

theorem raise_length (e : Err E) : ∀ (fs : List (Frame W V E)) (s : St W V S E),
    (raise Z e fs s).renders.length = s.renders.length
  | [], _ => rfl
  | fr :: fs, s => by
    unfold raise
    simp only
    split
    · rw [raise_length e fs]; exact release_length Z ..
    · exact release_length Z ..

/-- A render that a step adds is new. -/
theorem step_new (n : Nat) (s : St W V S E) (r : RId) (hx : s.renders[r]? = none) (x' : Render V S E)
    (hx' : (step Z dev n s).renders[r]? = some x') : x' = {} := by
  have hlen := List.getElem?_eq_none_iff.mp hx
  have hlt := (List.getElem?_eq_some_iff.mp hx').1
  have no : (step Z dev n s).renders.length = s.renders.length → x' = {} := fun h => by omega
  cases hs : s.stack with
  | nil =>
    refine no ?_
    unfold step
    rw [hs]
    simp only
    split
    · rfl
    · split <;> rfl
  | cons fr fs =>
    cases hc : fr.code with
    | nil => refine no ?_; simp only [step, hs, hc]; exact release_length Z ..
    | cons c rest =>
      have hstep : step Z dev n s = exec Z dev s fr fs rest c := by simp [step, hs, hc]
      rw [hstep] at no hx'
      cases c with
      | call key f caught =>
        have h1 : (called Z dev s fr key f).renders.length = s.renders.length := by
          simp only [called]; split <;> simp
        refine no ?_
        simp only [exec, doCall_eq]
        split
        · rw [raise_length]; exact h1
        · exact h1
      | await d => refine no ?_; simp only [exec]; split <;> first | exact raise_length Z .. | rfl
      | join d => refine no ?_; simp only [exec]; split <;> first | exact raise_length Z .. | rfl
      | invoke g => refine no ?_; simp only [exec]; split <;> first | exact raise_length Z .. | rfl
      | throw e => exact no (raise_length Z ..)
      | comp b => exact no (retain_length ..)
      | render b =>
        simp only [exec] at hx'
        rw [List.getElem?_append_right hlen] at hx'
        cases hk : r - s.renders.length with
        | zero => rw [hk] at hx'; simpa using hx'.symm
        | succ k => rw [hk] at hx'; simp at hx'
      | _ => exact no rfl

/-- The exception of a result is that of its render. -/
theorem result_err (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y) :
    y.err = x.err := by
  induction h generalizing x y with
  | refl => simp [init] at hx
  | step n h1 ih =>
    rename_i s1
    cases hx1 : s1.renders[r]? with
    | none => rw [step_new Z dev n s1 r hx1 x hx] at hy; cases hy
    | some x1 =>
      obtain ⟨x2, hx2, ⟨-, hquiet⟩, hr⟩ := step_effect Z dev prog w s1 h1 n r x1 hx1
      rw [hx] at hx2; cases hx2
      rcases hr with (⟨-, h2⟩ | ⟨y1, y2, h2, hy2, hs2⟩) | ⟨-, y2, hy2, hf⟩
      · rw [hy] at h2; cases h2
      · rw [hy] at hy2; cases hy2
        rw [hs2.err, ih x1 hx1 y1 h2, hquiet (no_leaves Z dev prog w s1 h1 r x1 hx1 (by simp [h2]))]
      · rw [hy] at hy2; cases hy2; exact hf.err

/-- A render has no exception exactly when no uncaught exception left a piece of work that its content
    awaits. -/
theorem render_clean (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s) (r : RId) :
    (∀ x : Render V S E, s.renders[r]? = some x → x.err = none) ↔ Clean Z dev (init prog w) r s := by
  constructor
  · intro hno
    induction h with
    | refl => exact .refl
    | step n h1 ih =>
      rename_i s1
      cases hx1 : s1.renders[r]? with
      | none =>
        refine .step n (ih fun x hx => by rw [hx1] at hx; cases hx) ?_
        rintro e ⟨-, g, hg, ha⟩
        have hf := (reach_inv Z dev prog w s1 h1).frames g (unwound_sub _ g hg)
        have hlt := hf.lt r (by rcases hf.awaited with h2 | h2 <;> rw [ha] at h2 <;> first | cases h2 | exact h2.symm)
        exact absurd (List.getElem?_eq_none_iff.mp hx1) (Nat.not_le.mpr hlt)
      | some x1 =>
        obtain ⟨x2, hx2, ⟨hthrow, hquiet⟩, -⟩ := step_effect Z dev prog w s1 h1 n r x1 hx1
        have h2 := hno x2 hx2
        have hl : ∀ e, ¬ Leaves Z dev s1 r e := by
          intro e hl
          rw [hthrow e hl] at h2
          cases hx : x1.err <;> rw [hx] at h2 <;> cases h2
        refine .step n (ih fun x hx => ?_) hl
        rw [hx1] at hx; cases hx
        rw [← hquiet hl]; exact h2
  · intro hc
    clear h
    suffices h : Reach Z dev (init prog w) s ∧ ∀ x : Render V S E, s.renders[r]? = some x → x.err = none from h.2
    induction hc with
    | refl => exact ⟨.refl, fun x hx => by simp [init] at hx⟩
    | step n _ hl ih =>
      rename_i s1 _
      refine ⟨.step n ih.1, fun x hx => ?_⟩
      cases hx1 : s1.renders[r]? with
      | none => rw [step_new Z dev n s1 r hx1 x hx]
      | some x1 =>
        obtain ⟨x2, hx2, ⟨-, hquiet⟩, -⟩ := step_effect Z dev prog w s1 ih.1 n r x1 hx1
        rw [hx] at hx2; cases hx2
        rw [hquiet hl]; exact ih.2 x1 hx1

/-- **When the content of a render throws** (sec-rendercomponent, api.hydratable.server.unresolved,
    api.hydratable.server.clobbering): the result of a render has no exception exactly when, in the whole
    run, no uncaught exception ended a piece of work that its content awaits. This is the hypothesis
    `y.err = none` of the theorems about results. -/
theorem content_error (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y) :
    y.err = none ↔ Clean Z dev (init prog w) r s := by
  rw [result_err Z dev prog w s h r x hx y hy, ← render_clean Z dev prog w s h r]
  exact ⟨fun he x' hx' => by rw [hx] at hx'; cases hx'; exact he, fun ha => ha x hx⟩

/-! ## The code of a clobbered render -/

theorem compareAll_append (a b : List (V × V)) (code : String) (h : compareAll Z a = some code) :
    compareAll Z (a ++ b) = some code := by
  induction a with
  | nil => cases h
  | cons c a ih =>
    obtain ⟨u, v⟩ := c
    simp only [List.cons_append, compareAll] at h ⊢
    split
    · rename_i h1; rw [ite_eq_left h1] at h; exact h
    · rename_i h1
      rw [ite_eq_right h1] at h
      split
      · rename_i h2; rw [ite_eq_left h2] at h; exact h
      · rename_i h2; rw [ite_eq_right h2] at h; exact ih h

theorem cmps_grow (a b : List (Call V E)) : ∃ m, (replay Z dev (a ++ b)).1.cmps = (replay Z dev a).1.cmps ++ m := by
  have : ∀ (cs : List (Call V E)) (p : HData V S × List (Except (Err E) V)),
      ∃ m, (replayFrom Z dev p cs).1.cmps = p.1.cmps ++ m := by
    intro cs
    induction cs with
    | nil => intro p; exact ⟨[], by simp [replayFrom]⟩
    | cons c cs ih =>
      intro p
      obtain ⟨m, hm⟩ := ih ((callD Z dev p.1 c).2, p.2 ++ [(callD Z dev p.1 c).1])
      have h1 : ∃ m', (callD Z dev p.1 c).2.cmps = p.1.cmps ++ m' := by
        simp only [callD]
        split
        · split
          · split
            · exact ⟨[], by simp⟩
            · split
              · exact ⟨[], by simp⟩
              · exact ⟨_, rfl⟩
          · exact ⟨[], by simp⟩
        · split
          · exact ⟨[], by simp⟩
          · split <;> exact ⟨[], by simp⟩
      obtain ⟨m', hm'⟩ := h1
      refine ⟨m' ++ m, ?_⟩
      rw [← List.append_assoc, ← hm']; exact hm
  obtain ⟨m, hm⟩ := this b (replay Z dev a)
  refine ⟨m, ?_⟩
  rw [← hm]; simp [replay, replayFrom, List.foldl_append]

/-- **Clobbering, with its code** (api.hydratable.server.clobbering): in development mode, when the
    content did not throw, a call that made a value which serializes differently from the first value
    registered for its key makes the render fail with `hydratable_clobbering`. The promises of the values
    made by the calls up to this one are fulfilled; those of the later calls, whatever their keys, may be
    rejected, or fulfilled with values that are not serializable. -/
theorem clobbering_code (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z true (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y)
    (hok : y.err = none) (j : Nat) (cj : Call V E) (v : V) (sw sv : S)
    (h1 : (callsOf r (s.log.take y.calls))[j]? = some cj) (h2 : cj.fn = .ok v) (h3 : Z.ser v = some sw)
    (h4 : firstSer (Z.at 0) ((callsOf r (s.log.take y.calls)).take j) cj.key = some sv) (h5 : sw ≠ sv)
    (hf : ∀ c ∈ (callsOf r (s.log.take y.calls)).take (j + 1), ∀ v, c.fn = .ok v → Fulfilled Z v) :
    y.out = .error (.svelte "hydratable_clobbering") := by
  have hyc := ((reach_inv Z true prog w s h).result r x y hx hy).2.2.2
  rw [hok] at hyc
  have ho := congrArg Result.out hyc
  rw [ho, out_none]
  generalize callsOf r (s.log.take y.calls) = cs at *
  have hjl : j < cs.length := (List.getElem?_eq_some_iff.mp h1).1
  have hn : srvRunR (Z.at 0) true [] (cs.take (j + 1)) = none := by
    refine (render_fails_iff (Z.at 0) true _).mpr ⟨rfl, j, cj, v, sw, sv, ?_, h2, h3, ?_, h5⟩
    · rw [List.getElem?_take]; simp [h1]
    · rw [List.take_take]; simpa using h4
  have hc : compareAll Z (replay Z true (cs.take (j + 1))).1.cmps = some "hydratable_clobbering" := by
    rcases compareAll_fulfilled Z _ (allFulfilled_cmps Z true _ hf) with ⟨-, h6⟩ | ⟨h6, -⟩
    · exact absurd hn ((cmps_agree Z true _).mp h6)
    · exact h6
  obtain ⟨m, hm⟩ := cmps_grow Z true (cs.take (j + 1)) (cs.drop (j + 1))
  rw [List.take_append_drop] at hm
  rw [hm, compareAll_append Z _ _ _ hc]

end

end SvelteSSR.Pkg18SsrHydration03
