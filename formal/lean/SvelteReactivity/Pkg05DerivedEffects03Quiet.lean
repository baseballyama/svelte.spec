/-
  Annex D.1, package 05-derived-effects-03: while the dependencies of a derived are being checked, the
  derived is neither evaluated nor reported as inert (sec-isdirty, sec-executederived), and a derived
  is silent only if it warned and no write has marked it since (`muted_steps`, `write_unmutes`). With the theorems
  of the module `Reqs`, a read of an inert derived emits `derived_inert` for it exactly once if a
  dependency has changed, and not at all otherwise (req derived.inert).

  Clause references: sec-updatederived, sec-isdirty, sec-get, sec-updatereaction.
-/
import SvelteReactivity.Pkg05DerivedEffects03Steps

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects03

open SvelteReactivity

variable {V X : Type}

/-- Between the two states, the function of `d` was not called, no `derived_inert` was emitted for `d` and
  whether `d` is silent did not change. -/
def Quiet (d : Nat) (st st' : St V X) : Prop :=
  st'.muted d = st.muted d ∧ ∃ L, st'.log = st.log ++ L ∧ Ev.eval d ∉ L ∧ Ev.warn d ∉ L

theorem Quiet.refl (d : Nat) (st : St V X) : Quiet d st st := ⟨rfl, [], by simp, by simp, by simp⟩

theorem Quiet.trans {d : Nat} {a b e : St V X} (h1 : Quiet d a b) (h2 : Quiet d b e) : Quiet d a e := by
  obtain ⟨m1, L1, e1, a1, b1⟩ := h1
  obtain ⟨m2, L2, e2, a2, b2⟩ := h2
  exact ⟨m2.trans m1, L1 ++ L2, by rw [e2, e1, List.append_assoc], by simp [a1, a2], by simp [b1, b2]⟩

theorem Quiet.emit {d : Nat} (st : St V X) (ev : Ev V X) (h1 : ev ≠ .eval d) (h2 : ev ≠ .warn d) :
    Quiet d st (st.emit ev) :=
  ⟨rfl, [ev], rfl, fun h => h1 (List.mem_singleton.1 h).symm, fun h => h2 (List.mem_singleton.1 h).symm⟩

theorem quiet_run (c : Cfg V X) (d : Nat) {rd : Reader V X} (hr : ∀ s st, Quiet d st (rd s st).1) (trk : Bool)
    (ae : Option Nat) : ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X),
    Quiet d st (runP c rd trk ae p acc own st).st := by
  intro p
  induction p with
  | ret v => intro _ _ st; exact .refl _ st
  | throw x => intro _ _ st; exact .refl _ st
  | read s k ih =>
    intro acc own st
    exact ((hr s st).trans (.emit _ _ (by simp) (by simp))).trans (ih _ _ own _)
  | readU s k ih =>
    intro acc own st
    exact ((hr s st).trans (.emit _ _ (by simp) (by simp))).trans (ih _ acc own _)
  | create fn k _ ih =>
    intro acc own st
    exact (show Quiet d st (createD fn ae st) from ⟨rfl, [.create st.nd ae], rfl, by simp, by simp⟩).trans
      (ih _ acc _ _)
  | say v next ih =>
    intro acc own st
    exact (Quiet.emit st _ (by simp) (by simp)).trans (ih acc own _)

theorem quiet_get (c : Cfg V X) (d : Nat) {upd : Nat → St V X → St V X × Option X}
    (h : ∀ m st, Quiet d st (upd m st).1) (s : Sig) (st : St V X) : Quiet d st (getM c upd s st).1 := by
  cases s with
  | src i => exact .refl _ st
  | der m =>
    simp only [getM]
    split
    · have := h m st
      split <;> next e => rw [e] at this; exact this
    · exact .refl _ st

theorem quiet_check (d : Nat) {upd : Nat → St V X → St V X × Option X} (h : ∀ m st, Quiet d st (upd m st).1) :
    ∀ (deps : List Dp) (st : St V X), Quiet d st (checkDeps upd deps st).1 := by
  intro deps
  induction deps with
  | nil => intro st; exact .refl _ st
  | cons p rest ih =>
    intro st
    unfold checkDeps
    split
    · split
      · exact ih st
      · exact .refl _ st
    · next e _ =>
      have := h e st
      split
      · next heq => rw [heq] at this; exact this
      · next heq =>
        rw [heq] at this
        split
        · exact this.trans (ih _)
        · exact this

theorem quiet_handle (d : Nat) (ae : Option Nat) (x : X) (st : St V X) : Quiet d st (handleErr ae x st).1 := by
  unfold handleErr
  cases ae with
  | none => exact .refl _ st
  | some e =>
    dsimp only
    split
    · exact .refl _ st
    · split
      · exact .refl _ st
      · split
        · exact ⟨rfl, [_], rfl, by simp, by simp⟩
        · exact .refl _ st

theorem quiet_finish (c : Cfg V X) (d m : Nat) (o : Option Nat) (r : Res V X) :
    Quiet d r.st (finishD c m o r).1 := by
  have hc : ∀ acc v (st : St V X), Quiet d st (commit c m acc v st) := fun acc v st =>
    ⟨by unfold commit; dsimp only; split <;> rfl, [], by rw [(commit_rest c m acc v st).2.2.2.2.1]; simp, by simp, by simp⟩
  unfold finishD
  split
  · exact hc _ _ _
  · next x _ =>
    have h := quiet_handle d o x r.st
    split <;> next e => rw [e] at h; exact h.trans (hc _ _ _)

/-- While the dependencies of `d` are being checked (`d ∈ chk`), no update of any derived, nested as deep
  as the programs want, evaluates `d` or emits `derived_inert` for it (sec-updatederived). -/
theorem quiet_upd (c : Cfg V X) (d : Nat) : ∀ (n : Nat) (stk chk : List Nat), d ∈ chk →
    ∀ (m : Nat) (st : St V X), Quiet d st (updD c n stk chk m st).1 := by
  intro n
  induction n with
  | zero => intro stk chk _ m st; exact .emit st _ (by simp) (by simp)
  | succ n ih =>
    intro stk chk hd m st
    show Quiet d st (updStep c (updD c n) stk chk m st).1
    unfold updStep
    split
    · exact .emit st _ (by simp) (by simp)
    · next hm =>
      have hne : m ≠ d := fun h => hm (h ▸ hd)
      have hq : Quiet d st (isDirty (updD c n stk (m :: chk)) m st).1 := by
        unfold isDirty
        split
        · exact .refl _ st
        · exact quiet_check d (ih stk (m :: chk) (List.mem_cons_of_mem _ hd)) _ st
      split
      · next e => rw [e] at hq; exact hq.trans (.emit _ _ (by simp) (by simp))
      · next e => rw [e] at hq; exact hq.trans (.emit _ _ (by simp) (by simp))
      · next st' e =>
        rw [e] at hq
        refine hq.trans ?_
        unfold exec
        dsimp only
        split
        · rcases warnS_cases c m st' with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
          · exact .emit _ _ (by simp) (by simp)
          · exact ⟨by simp [St.emit, fset, Ne.symm hne], [.warn m], rfl, by simp, by simpa using Ne.symm hne⟩
        · split
          · exact .emit _ _ (by simp) (by simp)
          · refine Quiet.trans (Quiet.trans (Quiet.trans (Quiet.trans (.emit st' (.eval m) (by simpa using hne) (by simp))
              (quiet_run c d (quiet_get c d (ih (m :: stk) chk hd)) true _ _ [] [] _))
              (quiet_finish c d m _ _)) (.emit _ _ (by simp) (by simp))) (.emit _ _ (by simp) (by simp))

/-! ### When a derived is silent -/

/-- Between the two states, `d` became silent only if `derived_inert` was emitted for it. -/
def Mu (d : Nat) (st st' : St V X) : Prop :=
  ∃ L, st'.log = st.log ++ L ∧ (st'.muted d = true → st.muted d = true ∨ Ev.warn d ∈ L)

theorem Mu.same {d : Nat} {st st' : St V X} (L : List (Ev V X)) (hl : st'.log = st.log ++ L)
    (hm : st'.muted d = true → st.muted d = true) : Mu d st st' := ⟨L, hl, fun h => .inl (hm h)⟩

theorem Mu.refl (d : Nat) (st : St V X) : Mu d st st := .same [] (by simp) id

theorem Mu.emit (d : Nat) (st : St V X) (ev : Ev V X) : Mu d st (st.emit ev) := .same [ev] rfl id

theorem Mu.trans {d : Nat} {a b e : St V X} (h1 : Mu d a b) (h2 : Mu d b e) : Mu d a e := by
  obtain ⟨L1, e1, m1⟩ := h1
  obtain ⟨L2, e2, m2⟩ := h2
  refine ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], fun h => ?_⟩
  rcases m2 h with h | h
  · exact (m1 h).imp id (List.mem_append_left _)
  · exact .inr (List.mem_append_right _ h)

theorem mu_run (c : Cfg V X) (d : Nat) {rd : Reader V X} (hr : ∀ s st, Mu d st (rd s st).1) (trk : Bool)
    (ae : Option Nat) : ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X),
    Mu d st (runP c rd trk ae p acc own st).st := by
  intro p
  induction p with
  | ret v => intro _ _ st; exact .refl _ st
  | throw x => intro _ _ st; exact .refl _ st
  | read s k ih => intro acc own st; exact ((hr s st).trans (.emit _ _ _)).trans (ih _ _ own _)
  | readU s k ih => intro acc own st; exact ((hr s st).trans (.emit _ _ _)).trans (ih _ acc own _)
  | create fn k _ ih => 
    intro acc own st
    exact (show Mu d st (createD fn ae st) from .same [.create st.nd ae] rfl id).trans (ih _ acc _ _)
  | say v next ih => intro acc own st; exact (Mu.emit d st _).trans (ih acc own _)

theorem mu_handle (d : Nat) (ae : Option Nat) (x : X) (st : St V X) : Mu d st (handleErr ae x st).1 := by
  unfold handleErr
  cases ae with
  | none => exact .refl _ st
  | some e =>
    dsimp only
    split
    · exact .refl _ st
    · split
      · exact .refl _ st
      · split
        · exact .same [_] rfl id
        · exact .refl _ st

theorem mu_get (c : Cfg V X) (d : Nat) {upd : Nat → St V X → St V X × Option X}
    (h : ∀ m st, Mu d st (upd m st).1) (s : Sig) (st : St V X) :
    Mu d st (getM c upd s st).1 ∧ Mu d st (getT c upd s st).1 := by
  cases s with
  | src i => exact ⟨.refl _ st, .refl _ st⟩
  | der m =>
    have := h m st
    constructor
    · simp only [getM]
      split
      · split <;> next e => rw [e] at this; exact this
      · exact .refl _ st
    · simp only [getT]
      split
      · split
        · next e => rw [e] at this; exact this
        · next e => rw [e] at this; split <;> exact this
      · exact .refl _ st

theorem mu_check (d : Nat) {upd : Nat → St V X → St V X × Option X} (h : ∀ m st, Mu d st (upd m st).1) :
    ∀ (deps : List Dp) (st : St V X),
      Mu d st (checkDeps upd deps st).1 ∧ Mu d st (checkT upd deps st).1 := by
  intro deps
  induction deps with
  | nil => intro st; exact ⟨.refl _ st, .refl _ st⟩
  | cons p rest ih =>
    intro st
    constructor
    · unfold checkDeps
      split
      · split
        · exact (ih st).1
        · exact .refl _ st
      · next e _ =>
        have := h e st
        split
        · next heq => rw [heq] at this; exact this
        · next heq =>
          rw [heq] at this
          split
          · exact this.trans (ih _).1
          · exact this
    · unfold checkT
      split
      · split
        · exact (ih st).2
        · exact .refl _ st
      · next e _ =>
        have := h e st
        split
        · next heq => rw [heq] at this; exact this
        · next heq =>
          rw [heq] at this
          split
          · exact this.trans (ih _).2
          · exact this

theorem mu_finish (c : Cfg V X) (d m : Nat) (o : Option Nat) (r : Res V X) : Mu d r.st (finishD c m o r).1 := by
  have hc : ∀ acc v (st : St V X), Mu d st (commit c m acc v st) := fun acc v st =>
    .same [] (by rw [(commit_rest c m acc v st).2.2.2.2.1]; simp) (by unfold commit; dsimp only; split <;> exact id)
  unfold finishD
  split
  · exact hc _ _ _
  · next x _ =>
    have h := mu_handle d o x r.st
    split <;> next e => rw [e] at h; exact h.trans (hc _ _ _)

theorem mu_upd (c : Cfg V X) (d : Nat) : ∀ (n : Nat) (stk chk : List Nat) (m : Nat) (st : St V X),
    Mu d st (updD c n stk chk m st).1 := by
  intro n
  induction n with
  | zero => intro stk chk m st; exact .emit _ st _
  | succ n ih =>
    intro stk chk m st
    show Mu d st (updStep c (updD c n) stk chk m st).1
    unfold updStep
    split
    · exact .emit _ st _
    · have hq : Mu d st (isDirty (updD c n stk (m :: chk)) m st).1 := by
        unfold isDirty
        split
        · exact .refl _ st
        · exact (mu_check d (ih stk (m :: chk)) _ st).1
      split
      · next e => rw [e] at hq; exact hq.trans (.emit _ _ _)
      · next e => rw [e] at hq; exact hq.trans (.emit _ _ _)
      · next st' e =>
        rw [e] at hq
        refine hq.trans ?_
        unfold exec
        dsimp only
        split
        · rcases warnS_cases c m st' with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
          · exact .emit _ _ _
          · by_cases hm : d = m
            · subst hm; exact ⟨[.warn d], rfl, fun _ => .inr (by simp)⟩
            · exact .same [.warn m] rfl (by simp [St.emit, fset, hm])
        · split
          · exact .emit _ _ _
          · exact Mu.trans (Mu.trans (Mu.trans (Mu.trans (.emit _ st' (.eval m))
              (mu_run c d (fun s st => (mu_get c d (ih (m :: stk) chk) s st).1) true _ _ [] [] _))
              (mu_finish c d m _ _)) (.emit _ _ _)) (.emit _ _ _)

theorem mu_updT (c : Cfg V X) (d : Nat) : ∀ (n : Nat) (stk chk : List Nat) (m : Nat) (st : St V X),
    Mu d st (updT c n stk chk m st).1 := by
  intro n
  induction n with
  | zero => intro stk chk m st; exact .emit _ st _
  | succ n ih =>
    intro stk chk m st
    show Mu d st (updTStep c (updT c n) stk chk m st).1
    have hh : ∀ (h : Except X V × Nat) (s : St V X), Mu d s (hold m h s) := fun h s => .same [] (by simp [hold]) id
    unfold updTStep
    split
    · exact .refl _ st
    · split
      · exact .emit _ st _
      · have hq : Mu d st (if (st.ders m).val.isNone then (st, Chk.dirty)
            else checkT (updT c n stk (m :: chk)) (st.ders m).deps st).1 := by
          split
          · exact .refl _ st
          · exact (mu_check d (ih stk (m :: chk)) _ st).2
        split
        · next e => rw [e] at hq; exact hq.trans (.emit _ _ _)
        · next e => rw [e] at hq; exact hq.trans ((hh _ _).trans (.emit _ _ _))
        · next st' e =>
          rw [e] at hq
          refine hq.trans ?_
          unfold execT
          dsimp only
          split
          · exact .emit _ _ _
          · have q := (Mu.emit d st' (.eval m)).trans
              (mu_run c d (fun s st => (mu_get c d (ih (m :: stk) chk) s st).2) true (st'.ders m).owner
                (st'.ders m).fn [] [] _)
            split
            · exact ((q.trans (hh _ _)).trans (.emit _ _ _)).trans (.emit _ _ _)
            · next x _ =>
              have q' := q.trans (mu_handle d (st'.ders m).owner x _)
              split <;> next e =>
                rw [e] at q'
                first
                | exact ((q'.trans (hh _ _)).trans (.emit _ _ _)).trans (.emit _ _ _)
                | exact (q'.trans (.emit _ _ _)).trans (.emit _ _ _)

theorem mu_runTd (c : Cfg V X) (d n e : Nat) (p : Prog V X) (st : St V X) : Mu d st (runTd c n e p st).1 := by
  have h0 : Mu d st ({ st with cache := fun _ => none }.emit (.td e)) := .same [.td e] rfl id
  have h1 := mu_run c d (fun s st => (mu_get c d (mu_updT c d n [] []) s st).2) false none p [] []
    ({ st with cache := fun _ => none }.emit (.td e))
  exact (h0.trans h1).trans (.same [] (by simp [runTd]) id)

theorem mu_runTds (c : Cfg V X) (d n : Nat) : ∀ (l : List (Nat × Prog V X)) (st : St V X),
    Mu d st (runTds c n l st) := by
  intro l
  induction l with
  | nil => intro st; exact .refl _ st
  | cons a rest ih =>
    obtain ⟨e, p⟩ := a
    intro st
    unfold runTds
    dsimp only
    split
    · exact (mu_runTd c d n e p st).trans (ih _)
    · exact ((mu_runTd c d n e p st).trans (.emit _ _ _)).trans (ih _)

theorem mu_drop (c : Cfg V X) (d : Nat) (st : St V X) : Mu d st (dropMuted c st) :=
  .same [] (by simp [dropMuted]) (by simp only [dropMuted, Bool.and_eq_true]; exact fun h => h.1)

theorem mu_runE (c : Cfg V X) (d n e : Nat) (st : St V X) : Mu d st (runE c n e st).1 := by
  unfold runE
  dsimp only
  have h1 : Mu d st (tdAgain c n e st) := by
    unfold tdAgain
    split
    · exact mu_runTd c d n e _ st
    · exact .refl _ st
  have h2 : Mu d (tdAgain c n e st) ({ tdAgain c n e st with running := true }.emit (.run e)) :=
    .same [.run e] rfl id
  have h3 := (h1.trans h2).trans (mu_run c d (rd := get c n) (fun s st => (mu_get c d (mu_upd c d n [] []) s st).1)
    true (some e) (st.effs e).fn [] [] _)
  generalize runP c (get c n) true (some e) (st.effs e).fn [] []
    ({ tdAgain c n e st with running := true }.emit (.run e)) = r at h3 ⊢
  have hf : ∀ (s : St V X) (f : Nat → ER V X), Mu d s (dropMuted c { s with effs := f, running := false }) :=
    fun s f => Mu.trans (.same [] (by simp) id) (mu_drop c d _)
  split
  · exact h3.trans (hf _ _)
  · next x _ =>
    have h4 := h3.trans (mu_handle d (some e) x _)
    split <;> next e => rw [e] at h4; exact h4.trans (hf _ _)

theorem mu_visit (c : Cfg V X) (d n e : Nat) (st : St V X) : Mu d st (visit c n e st).1 := by
  unfold visit
  dsimp only
  split
  · exact .refl _ st
  · split
    · exact mu_runE c d n e st
    · have q := (mu_check d (mu_upd c d n [] []) (st.effs e).deps st).1
      split <;> next heq =>
        rw [heq] at q
        first
        | exact q
        | (split
           · exact q
           · exact q.trans (mu_runE c d n e _))

theorem mu_visits (c : Cfg V X) (d n : Nat) : ∀ (l : List Nat) (st : St V X), Mu d st (visits c n l st) := by
  intro l
  induction l with
  | nil => intro st; exact .refl _ st
  | cons e rest ih =>
    intro st
    have h1 := mu_visit c d n e st
    unfold visits
    split <;> next heq =>
      rw [heq] at h1
      first
      | exact h1.trans (ih _)
      | exact h1.trans (.emit _ _ _)

/-- **A derived is silent only after a warning** (req derived.inert, step 2.b of sec-executederived): if `d`
  is silent after any sequence of operations, it was silent before it, or the operations emitted
  `derived_inert` for `d`. Initially nothing is silent. -/
theorem muted_steps (c : Cfg V X) (d n : Nat) : ∀ (ops : List (Op V X)) (st : St V X),
    ∃ L, (steps c n ops st).log = st.log ++ L ∧
      ((steps c n ops st).muted d = true → st.muted d = true ∨ Ev.warn d ∈ L) := by
  have h : ∀ (o : Op V X) (st : St V X), Mu d st (step c n o st) := by
    intro o st
    cases o with
    | eff parent kind fn td => exact .same [] (by simp [step]) id
    | scope e p =>
      exact (mu_run c d (fun s st => (mu_get c d (mu_upd c d n [] []) s st).1) false e p [] [] st).trans (.emit _ _ _)
    | finish e => exact .same [] (by simp [step]) id
    | write i v =>
      show Mu d st (write c i v st)
      unfold write
      split
      · exact .refl _ st
      · exact .same [] (by simp) (by simp only [Bool.and_eq_true]; exact fun h => h.1)
    | flush => exact (mu_visits c d n _ st).trans (.same [] (by simp [step]) id)
    | destroy e =>
      show Mu d st (destroy c n e st)
      unfold destroy
      dsimp only
      have h0 : Mu d st (markUnder (fun r => { r with dead := true }) e { st with old := fun _ => none }) :=
        .same [] (by simp [markUnder]) id
      have h1 := h0.trans (mu_runTds c d n (tds e st) _)
      have h2 : ∀ s : St V X, Mu d s { s with old := st.old } := fun s => .same [] (by simp) id
      exact (h1.trans (h2 _)).trans (mu_drop c d _)
    | pause e => exact .same [] (by simp [step, pause, markUnder]) id
  intro ops
  induction ops with
  | nil => intro st; exact Mu.refl d st
  | cons o rest ih => intro st; exact (h o st).trans (ih _)

/-- The signal `s` depends on source `i`, directly or through deriveds (their recorded dependencies). -/
inductive DependsOn (st : St V X) (i : Nat) : Sig → Prop where
  | src : DependsOn st i (.src i)
  | der {d : Nat} {p : Dp} (hp : p ∈ (st.ders d).deps) (h : DependsOn st i p.sig) : DependsOn st i (.der d)

/-- A path of recorded dependencies of the given length. -/
inductive PathTo (st : St V X) (i : Nat) : List Nat → Sig → Prop where
  | src : PathTo st i [] (.src i)
  | der {d : Nat} {l : List Nat} {p : Dp} (hp : p ∈ (st.ders d).deps) (h : PathTo st i l p.sig) :
      PathTo st i (d :: l) (.der d)

theorem PathTo.reaches {st : St V X} {i : Nat} {l : List Nat} {s : Sig} (h : PathTo st i l s) :
    ∀ n, l.length ≤ n → reaches st i n s = true := by
  induction h with
  | src => intro n _; cases n <;> simp [SvelteReactivity.Pkg05DerivedEffects03.reaches]
  | der hp _ ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [SvelteReactivity.Pkg05DerivedEffects03.reaches, List.any_eq_true]
      exact ⟨_, hp, ih n (by simpa using hn)⟩

/-- The rest of a path from one of its deriveds is a path. -/
theorem PathTo.drop {st : St V X} {i : Nat} {l : List Nat} {s : Sig} (h : PathTo st i l s) :
    ∀ d ∈ l, ∃ l', PathTo st i l' (.der d) ∧ l'.length ≤ l.length ∧ l'.Sublist l := by
  induction h with
  | src => intro d hd; cases hd
  | der hp hr ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, .der hp hr, Nat.le_refl _, .refl _⟩
    · obtain ⟨l', h1, h2, h3⟩ := ih d hd
      exact ⟨l', h1, Nat.le_succ_of_le h2, .cons _ h3⟩

/-- A signal that depends on `i` does so by a path that visits no derived twice. -/
theorem DependsOn.path {st : St V X} {i : Nat} {s : Sig} (h : DependsOn st i s) :
    ∃ l, PathTo st i l s ∧ l.Nodup := by
  induction h with
  | src => exact ⟨[], .src, .nil⟩
  | @der d p hp _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    by_cases hd : d ∈ l
    · obtain ⟨l', h3, -, h4⟩ := h1.drop d hd
      exact ⟨l', h3, h2.sublist h4⟩
    · exact ⟨d :: l, .der hp h1, List.nodup_cons.2 ⟨hd, h2⟩⟩

theorem PathTo.lt {st : St V X} (hi : Inv st) {i : Nat} {l : List Nat} {s : Sig} (h : PathTo st i l s) :
    ∀ d ∈ l, d < st.nd := by
  induction h with
  | src => intro d hd; cases hd
  | der hp _ ih =>
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · rcases Nat.lt_or_ge m st.nd with h | h
      · exact h
      · rw [(hi.new m h).2.2] at hp; cases hp
    · exact ih m hm

theorem nodup_bound : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ d ∈ l, d < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ h
    cases l with
    | nil => simp
    | cons a l => exact absurd (h a List.mem_cons_self) (Nat.not_lt_zero _)
  | succ n ih =>
    intro l hn h
    have h1 := ih (l.erase n) (hn.erase n) (fun d hd => by
      have h2 := h d (List.mem_of_mem_erase hd)
      have h3 : d ≠ n := fun e => by subst e; exact hn.not_mem_erase hd
      omega)
    have h2 := List.length_erase (a := n) (l := l)
    split at h2 <;> omega

/-- **A write ends the silence** (req derived.inert, sec-markreactions): after a write that changes source
  `i`, no derived that depends on `i` is silent, so that the next read that finds a changed dependency
  emits `derived_inert` again (`inert_warns_once`). -/
theorem write_unmutes (c : Cfg V X) {i : Nat} {v : V} {st : St V X} (hi : Inv st) (h : c.eqv v (st.sval i) = false)
    {d : Nat} (hd : DependsOn st i (.der d)) : (write c i v st).muted d = false := by
  obtain ⟨l, h1, h2⟩ := hd.path
  have h3 := h1.reaches (st.nd + 1) (Nat.le_succ_of_le (nodup_bound st.nd l h2 (h1.lt hi)))
  unfold write
  simp [h, h3]

end SvelteReactivity.Pkg05DerivedEffects03
