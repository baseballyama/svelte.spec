/-
  Annex D.1: the lifecycle events of the effects. Every reachable state has a trace of events
  that the lifecycle automaton `Aut` accepts: teardowns are called exactly once, before the next
  run or on destruction, destroyed effects do not run, and children are destroyed before their
  parents.
-/
import SvelteReactivity.LifecycleProofs

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-- The children of `e` that the operation calling the teardown of `e` destroys before it calls
  it: DestroyEffect (`d` true) destroys the children that are not root effects (step 2 of
  sec-destroyeffect, sec-destroyeffectchildren, reactivity.effect.teardown-on-destroy); RunEffect
  (`d` false) destroys those of step 3 of sec-runeffect (`destroyable`: for a block effect the
  children that are not branch effects, otherwise those that are not root effects;
  reactivity.effect.children-destroyed-first). -/
def tdKid (d : Bool) (e c : Nat) : Bool :=
  if d then decide (g.kind c ≠ .root) else destroyable g e c

/-- The state of the lifecycle automaton: which effects exist (created and not destroyed:
  [[Destroyed]] of sec-reactivity-effect-records), and which have a teardown that has not been
  called yet ([[Teardown]], sec-runteardown). -/
structure Aut where
  alive : Nat → Bool
  pending : Nat → Bool

/-- The condition under which the automaton accepts an event.
  * `create e`: `e` does not exist, and its parent, if any, exists (sec-createeffect).
  * `run e td`: `e` exists (reactivity.effect.destroyed-not-run), the teardown of its previous run
    has been called (reactivity.effect.teardown-before-rerun), and the children that the run
    destroys are destroyed (reactivity.effect.children-destroyed-first).
  * `teardown e d`: `e` exists and has a teardown that has not been called
    (reactivity.inv.teardown-once), and the children that the caller destroys first (`tdKid d`:
    DestroyEffect if `d`, RunEffect otherwise) are destroyed (reactivity.effect.children-destroyed-first,
    reactivity.effect.teardown-on-destroy).
  * `destroy e`: `e` exists, its teardown has been called (reactivity.effect.teardown-on-destroy),
    and its children that are not root effects are destroyed (reactivity.effect.root-independent).
  * `suspend e`: `e` exists and has a teardown, which the suspension calls
    (sec-suspendownedeffects). -/
def Aut.ok (A : Aut) : Event → Bool
  | .create e => !A.alive e && (match g.parent e with | none => true | some p => A.alive p)
  | .run e _ => A.alive e && !A.pending e &&
      (children g e).all (fun c => !destroyable g e c || !A.alive c)
  | .teardown e d => A.alive e && A.pending e && (children g e).all (fun c => !tdKid g d e c || !A.alive c)
  | .destroy e => A.alive e && !A.pending e &&
      (children g e).all (fun c => decide (g.kind c = .root) || !A.alive c)
  | .suspend e => A.alive e && A.pending e

/-- The state of the automaton after an event: CreateEffect makes the effect exist with no
  teardown (sec-createeffect), a run stores the teardown it returns (step 8 of sec-runeffect),
  RunTeardown and SuspendOwnedEffects call it (sec-runteardown, step 1.b of
  sec-suspendownedeffects), DestroyEffect ends the effect (sec-destroyeffect). -/
def Aut.next (A : Aut) : Event → Aut
  | .create e => ⟨fset A.alive e true, fset A.pending e false⟩
  | .run e td => ⟨A.alive, fset A.pending e td⟩
  | .teardown e _ => ⟨A.alive, fset A.pending e false⟩
  | .destroy e => ⟨fset A.alive e false, A.pending⟩
  | .suspend e => ⟨A.alive, fset A.pending e false⟩

/-- Run the automaton on a list of events; `none` if an event is not accepted (the lifecycle
  requirements of sec-reactivity-effect-lifecycle, listed at `Aut.ok`). -/
def Aut.run (A : Aut) : List Event → Option Aut
  | [] => some A
  | ev :: evs => if A.ok g ev = true then (A.next ev).run evs else none

/-- The initial state of the automaton: no effect exists (before any CreateEffect,
  sec-createeffect). -/
def Aut.init : Aut := ⟨fun _ => false, fun _ => false⟩

/-- The state of the automaton that a state of the machine determines: [[Destroyed]] and
  [[Teardown]] (sec-reactivity-effect-records). -/
def aut (st : St V) : Aut := ⟨fun e => !st.dead e, fun e => (st.td e).isSome⟩

/-- The teardown that an effect holds is one that a run of it returned (step 8 of
  sec-runeffect). -/
def TdOK (st : St V) : Prop := ∀ e p, st.td e = some p → ∃ acc, g.teardown e acc = some p

/-- The lifecycle invariant: the automaton accepts the events recorded so far and ends in the
  state that the machine is in, and the teardowns held are ones that runs returned
  (reactivity.inv.teardown-once, reactivity.effect.teardown-before-rerun,
  reactivity.effect.teardown-on-destroy, reactivity.effect.destroyed-not-run). -/
def Life (st : St V) : Prop := Aut.init.run g st.ev = some (aut st) ∧ TdOK g st

/-- A step of the machine whose events the automaton accepts (the requirements listed at
  `Aut.ok`: sec-createeffect, sec-runeffect, sec-runteardown, sec-destroyeffect,
  sec-suspendownedeffects), and which keeps the teardowns held to ones that runs returned (step 8
  of sec-runeffect). -/
def Tr (st st' : St V) : Prop :=
  (∃ L, st'.ev = st.ev ++ L ∧ (aut st).run g L = some (aut st')) ∧ (TdOK g st → TdOK g st')

theorem Aut.ext' {A B : Aut} (h1 : A.alive = B.alive) (h2 : A.pending = B.pending) : A = B := by
  cases A; cases B; simp only at h1 h2; subst h1; subst h2; rfl

theorem Aut.run_append (A : Aut) : ∀ (l1 l2 : List Event),
    A.run g (l1 ++ l2) = (A.run g l1).bind (fun B => B.run g l2)
  | [], _ => rfl
  | ev :: l1, l2 => by
    simp only [List.cons_append, Aut.run]
    split
    · exact Aut.run_append _ l1 l2
    · rfl

theorem Tr.refl (st : St V) : Tr g st st := ⟨⟨[], by simp, rfl⟩, id⟩

theorem Tr.trans {st₁ st₂ st₃ : St V} (h₁ : Tr g st₁ st₂) (h₂ : Tr g st₂ st₃) : Tr g st₁ st₃ := by
  obtain ⟨⟨L1, e1, r1⟩, t1⟩ := h₁
  obtain ⟨⟨L2, e2, r2⟩, t2⟩ := h₂
  refine ⟨⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], ?_⟩, fun h => t2 (t1 h)⟩
  rw [Aut.run_append, r1]; exact r2

theorem Tr.same {st st' : St V} (h1 : st'.ev = st.ev) (h2 : st'.dead = st.dead) (h3 : st'.td = st.td) :
    Tr g st st' := by
  refine ⟨⟨[], by simp [h1], ?_⟩, fun h e p hp => h e p (by rw [← h3]; exact hp)⟩
  simp only [Aut.run]
  congr 1
  exact Aut.ext' (by funext e; simp [aut, h2]) (by funext e; simp [aut, h3])

theorem Life.tr {st st' : St V} (h : Life g st) (t : Tr g st st') : Life g st' := by
  obtain ⟨⟨L, e1, r1⟩, t1⟩ := t
  refine ⟨?_, t1 h.2⟩
  rw [e1, Aut.run_append, h.1]
  exact r1

/-- One event: the automaton accepts it and moves to the state of the machine afterwards. -/
theorem tr_one {st st' : St V} (ev : Event) (he : st'.ev = st.ev ++ [ev])
    (hok : (aut st).ok g ev = true) (hn : (aut st).next ev = aut st') (htd : TdOK g st → TdOK g st') :
    Tr g st st' :=
  ⟨⟨[ev], he, by simp [Aut.run, hok, hn]⟩, htd⟩

/-! ### Unconditional frames -/

theorem runTd_rec : ∀ (p : Eff V) (st : St V),
    (runTd g p st).dead = st.dead ∧ (runTd g p st).td = st.td ∧ (runTd g p st).ev = st.ev
  | .done, _ => ⟨rfl, rfl, rfl⟩
  | .read _ _, st => by simp only [runTd]; exact runTd_rec _ st
  | .readU _ _, st => by simp only [runTd]; exact runTd_rec _ st
  | .throw, _ => ⟨rfl, rfl, rfl⟩
  | .write i v next, st => by
    simp only [runTd]
    obtain ⟨a, b, c⟩ := runTd_rec next _
    obtain ⟨l1, _, _, _, l5, _, l10, _⟩ := set_life g st i v
    exact ⟨a.trans l1, b.trans l5, c.trans l10⟩

theorem destroy_dead_self (e : Nat) (st : St V) : (destroy g e st).dead e = true := by
  rw [destroy_eq]
  unfold destroyTail
  show (runTeardown g true e _).dead e = true
  rw [runTeardown_dead]; simp

theorem destroy_below : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    ∀ x, x < e → (destroy g e st).dead x = st.dead x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn x hx
  rw [destroy_eq]
  have hk : (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st).dead x = st.dead x := by
    unfold destroyKids
    exact foldl_induct (I := fun (a : St V) => a.dead x = st.dead x) _ _ rfl (by
      intro b c hc hb
      split
      · have := (mem_children g).mp hc
        rw [ih (g.nEff - c) (by omega) c b rfl x (by omega)]; exact hb
      · exact hb)
  unfold destroyTail
  show (runTeardown g true e _).dead x = _
  rw [runTeardown_dead]
  show fset _ e true x = _
  rw [fset_ne _ _ (Nat.ne_of_lt hx)]; exact hk

theorem destroyKids_below (P : Nat → Bool) (e : Nat) (st : St V) (x : Nat) (hx : x ≤ e) :
    (destroyKids g P e st).dead x = st.dead x := by
  unfold destroyKids
  exact foldl_induct (I := fun (a : St V) => a.dead x = st.dead x) _ _ rfl (by
    intro b c hc hb
    split
    · have := (mem_children g).mp hc
      rw [destroy_below g _ c b rfl x (by omega)]; exact hb
    · exact hb)

theorem destroyKids_kills (P : Nat → Bool) (e : Nat) (st : St V) :
    ∀ c ∈ children g e, P c = true → (destroyKids g P e st).dead c = true := by
  unfold destroyKids
  have := foldl_facts (I := fun (_ : St V) => True)
    (F := fun a c => P c = true → a.dead c = true)
    (f := fun a c => if a.dead c = false ∧ P c = true then destroy g c a else a)
    (fun b a a' _ hF hP => by
      split
      · exact destroy_mono g _ a b rfl a' (hF hP)
      · exact hF hP)
    (children g e) st trivial (fun b c _ _ => ⟨trivial, fun hP => by
      split
      · exact destroy_dead_self g c b
      · rename_i hcd
        cases hb : b.dead c
        · exact absurd ⟨hb, hP⟩ hcd
        · rfl⟩)
  exact this.2

theorem runBody_below (e : Nat) (st : St V) (x : Nat) (hx : x ≤ e) :
    (runBody g e st).dead x = st.dead x := by
  unfold runBody
  show (runEff g e (runTeardown g false e _)).dead x = _
  rw [St.life_dead (runEff_life g e _), runTeardown_dead, destroyKids_below g _ e st x hx]

/-! ### The lifecycle operations follow the automaton -/

theorem runTeardown_tr (d : Bool) (e : Nat) (st : St V) (ha : st.dead e = false)
    (hk : ∀ c ∈ children g e, tdKid g d e c = true → st.dead c = true) :
    Tr g st (runTeardown g d e st) := by
  unfold runTeardown
  split
  · exact Tr.refl g st
  · rename_i p hp
    obtain ⟨r1, r2, r3⟩ := runTd_rec g p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }
    refine tr_one g (.teardown e d) r3 ?_ ?_ ?_
    · simp only [Aut.ok, aut, ha, hp, Option.isSome_some, Bool.not_false, Bool.and_true,
        Bool.true_and, List.all_eq_true]
      intro c hc
      cases hkc : tdKid g d e c
      · rfl
      · simp [hk c hc hkc]
    · exact Aut.ext' (by funext x; simp [aut, Aut.next, r1]) (by
        funext x; simp only [aut, Aut.next, r2]
        by_cases hxe : x = e
        · subst hxe; simp [fset]
        · simp [fset_ne _ _ hxe])
    · intro h x q hq
      rw [r2] at hq; simp only at hq
      by_cases hxe : x = e
      · subst hxe; simp at hq
      · rw [fset_ne _ _ hxe] at hq; exact h x q hq


theorem Tr.life {st st' : St V} (h : st'.life = st.life) : Tr g st st' :=
  Tr.same g (congrArg (fun x => x.2.2.2.2.2.2) h) (St.life_dead h) (congrArg (fun x => x.2.2.2.2.1) h)

theorem runTeardown_rec (d : Bool) (e : Nat) (st : St V) :
    (runTeardown g d e st).td e = none ∧ ∀ x, x ≠ e → (runTeardown g d e st).td x = st.td x := by
  unfold runTeardown
  split
  · rename_i hp; exact ⟨hp, fun _ _ => rfl⟩
  · rename_i p hp
    obtain ⟨_, r2, _⟩ := runTd_rec g p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }
    rw [r2]
    exact ⟨by simp, fun x hx => by simp only; rw [fset_ne _ _ hx]⟩

theorem destroyTail_tr_aux (e : Nat) (st st2 : St V) (ha : st.dead e = false)
    (hk : ∀ c ∈ children g e, g.kind c ≠ .root → st.dead c = true)
    (hd2 : st2.dead = fset st.dead e true) (ht2 : st2.td = st.td) (he2 : st2.ev = st.ev) :
    Tr g st { runTeardown g true e st2 with ev := (runTeardown g true e st2).ev ++ [.destroy e] } := by
  have hk' : ∀ c ∈ children g e, tdKid g true e c = true → st.dead c = true := fun c hc ht =>
    hk c hc (by simpa [tdKid] using ht)
  have hdestroy : ∀ (A : Aut), A.alive e = true → A.pending e = false →
      (∀ c ∈ children g e, g.kind c ≠ .root → A.alive c = false) →
      A.ok g (.destroy e) = true := by
    intro A h1 h2 h3
    simp only [Aut.ok, h1, h2, Bool.not_false, Bool.and_true, Bool.true_and, List.all_eq_true]
    intro c hc
    by_cases hr : g.kind c = .root
    · simp [hr]
    · simp [h3 c hc hr]
  unfold runTeardown
  split
  · rename_i hp
    refine ⟨⟨[.destroy e], by simp [he2], ?_⟩, fun h x q hq => h x q (by simp only at hq; rw [← ht2]; exact hq)⟩
    have hok : (aut st).ok g (.destroy e) = true :=
      hdestroy _ (by simp [aut, ha]) (by simp [aut, ← ht2, hp]) (fun c hc hr => by simp [aut, hk c hc hr])
    simp only [Aut.run, hok, ite_true]
    congr 1
    apply Aut.ext'
    · funext x; simp only [aut, Aut.next, hd2]
      by_cases hx : x = e
      · subst hx; simp
      · simp [fset_ne _ _ hx]
    · funext x; simp [aut, Aut.next, ht2]
  · rename_i p hp
    obtain ⟨r1, r2, r3⟩ := runTd_rec g p { st2 with td := fset st2.td e none, ev := st2.ev ++ [.teardown e true] }
    refine ⟨⟨[.teardown e true, .destroy e], by simp only; rw [r3]; simp [he2], ?_⟩, ?_⟩
    · have hp' : st.td e = some p := by rw [← ht2]; exact hp
      have hok1 : (aut st).ok g (.teardown e true) = true := by
        simp only [Aut.ok, aut, ha, hp', Option.isSome_some, Bool.not_false, Bool.and_true,
          Bool.true_and, List.all_eq_true]
        intro c hc
        cases hkc : tdKid g true e c
        · rfl
        · simp [hk' c hc hkc]
      have hok2 : ((aut st).next (.teardown e true)).ok g (.destroy e) = true :=
        hdestroy _ (by simp [aut, Aut.next, ha]) (by simp [aut, Aut.next])
          (fun c hc hr => by simp [aut, Aut.next, hk c hc hr])
      simp only [Aut.run, hok1, hok2, ite_true]
      congr 1
      apply Aut.ext'
      · funext x; simp only [aut, Aut.next]; rw [r1]; simp only [hd2]
        by_cases hx : x = e
        · subst hx; simp
        · simp [fset_ne _ _ hx]
      · funext x; simp only [aut, Aut.next]; rw [r2]; simp only [ht2]
        by_cases hx : x = e
        · subst hx; simp
        · simp [fset_ne _ _ hx]
    · intro h x q hq
      simp only [r2] at hq
      by_cases hx : x = e
      · subst hx; simp at hq
      · rw [fset_ne _ _ hx, ht2] at hq; exact h x q hq

theorem destroyTail_tr (e : Nat) (st : St V) (ha : st.dead e = false)
    (hk : ∀ c ∈ children g e, g.kind c ≠ .root → st.dead c = true) :
    Tr g st (destroyTail g e st) :=
  destroyTail_tr_aux g e st _ ha hk (by rfl) (by rfl) (by rfl)

theorem destroy_tr : ∀ (n e : Nat) (st : St V), g.nEff - e = n → st.dead e = false →
    Tr g st (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn ha
  rw [destroy_eq]
  have hfold : Tr g st (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st) := by
    unfold destroyKids
    exact foldl_induct (I := fun (a : St V) => Tr g st a) _ _ (Tr.refl g st) (by
      intro b c hc hb
      split
      · rename_i hcd
        have := (mem_children g).mp hc
        exact hb.trans g (ih (g.nEff - c) (by omega) c b rfl hcd.1)
      · exact hb)
  refine hfold.trans g (destroyTail_tr g e _ ?_ ?_)
  · rw [destroyKids_below g _ e st e (Nat.le_refl e)]; exact ha
  · intro c hc hr
    exact destroyKids_kills g _ e st c hc (by simp [hr])

theorem destroyKids_tr (P : Nat → Bool) (e : Nat) (st : St V) : Tr g st (destroyKids g P e st) := by
  unfold destroyKids
  exact foldl_induct (I := fun (a : St V) => Tr g st a) _ _ (Tr.refl g st) (by
    intro b c _ hb
    split
    · rename_i hcd
      exact hb.trans g (destroy_tr g _ c b rfl hcd.1)
    · exact hb)

theorem runBody_tr (e : Nat) (st : St V) (ha : st.dead e = false) : Tr g st (runBody g e st) := by
  have h1 := destroyKids_tr g (destroyable g e) e st
  have ha1 : (destroyKids g (destroyable g e) e st).dead e = false := by
    rw [destroyKids_below g _ e st e (Nat.le_refl e)]; exact ha
  have hk1 : ∀ c ∈ children g e, destroyable g e c = true →
      (destroyKids g (destroyable g e) e st).dead c = true :=
    destroyKids_kills g _ e st
  have h2 := runTeardown_tr g false e _ ha1 (fun c hc ht => hk1 c hc (by simpa [tdKid] using ht))
  have hd2 := runTeardown_dead g false e (destroyKids g (destroyable g e) e st)
  have ht2 := runTeardown_rec g false e (destroyKids g (destroyable g e) e st)
  have hl3 := runEff_life g e (runTeardown g false e (destroyKids g (destroyable g e) e st))
  have h3 := Tr.life g hl3
  have hd3 := (St.life_dead hl3).trans hd2
  have ht3 : (runEff g e (runTeardown g false e (destroyKids g (destroyable g e) e st))).td =
      (runTeardown g false e (destroyKids g (destroyable g e) e st)).td := congrArg (fun x => x.2.2.2.2.1) hl3
  refine h1.trans g (h2.trans g (h3.trans g (tr_one g (.run e _) (by rfl) ?_ ?_ ?_)))
  · simp only [Aut.ok, aut, hd3, ha1, ht3, ht2.1, Option.isSome_none, Bool.not_false, Bool.and_true,
      Bool.true_and, List.all_eq_true]
    intro c hc
    cases hdc : destroyable g e c
    · rfl
    · simp [hk1 c hc hdc]
  · apply Aut.ext'
    · rfl
    · funext x; simp only [aut, Aut.next, runBody]
      by_cases hx : x = e
      · subst hx; simp
      · simp [fset_ne _ _ hx]
  · intro h x q hq
    simp only [runBody] at hq
    by_cases hx : x = e
    · subst hx; simp at hq; exact ⟨_, hq.2⟩
    · rw [fset_ne _ _ hx] at hq; exact h x q hq

theorem fresh_tr (c : Nat) (st : St V) (hd : st.dead c = true) (hp : ∀ p, g.parent c = some p → st.dead p = false) :
    Tr g st (fresh c st) := by
  refine tr_one g (.create c) rfl ?_ ?_ ?_
  · simp only [Aut.ok, aut, hd, Bool.not_true, Bool.not_false, Bool.true_and]
    cases hpc : g.parent c with
    | none => rfl
    | some p => simp [hp p hpc]
  · apply Aut.ext'
    · funext x; simp only [aut, Aut.next, fresh]
      by_cases hx : x = c
      · subst hx; simp
      · simp [fset_ne _ _ hx]
    · funext x; simp only [aut, Aut.next, fresh]
      by_cases hx : x = c
      · subst hx; simp
      · simp [fset_ne _ _ hx]
  · intro h x q hq
    simp only [fresh] at hq
    by_cases hx : x = c
    · subst hx; simp at hq
    · rw [fset_ne _ _ hx] at hq; exact h x q hq

theorem boundaryUp_tr : ∀ (a : Nat) (st : St V), Tr g st (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st
  unfold boundaryUp
  split
  · split
    · exact (Tr.same g (by rfl) (by rfl) (by rfl)).trans g (destroyKids_tr g _ a _)
    · exact Tr.refl g st
  · split
    · exact Tr.refl g st
    · split
      · split
        · exact Tr.refl g st
        · exact ih _ (by assumption) st
      · exact Tr.refl g st

theorem invokeBoundary_tr (a : Nat) (st : St V) : Tr g st (invokeBoundary g a st) := by
  unfold invokeBoundary
  split
  · exact Tr.same g (by rfl) (by rfl) (by rfl)
  · exact boundaryUp_tr g a st

theorem handleError_tr (e : Nat) (st : St V) (ha : st.dead e = false) :
    Tr g st (handleError g e st) := by
  unfold handleError
  split
  · have hd := (Tr.same g (st := st) (st' := { st with exc := false }) (by rfl) (by rfl) (by rfl)).trans g
      (destroy_tr g _ e _ rfl ha)
    dsimp only
    split
    · exact hd.trans g (Tr.same g (by rfl) (by rfl) (by rfl))
    · exact (hd.trans g (Tr.same g (by rfl) (by rfl) (by rfl))).trans g (invokeBoundary_tr g _ _)
  · exact invokeBoundary_tr g e st

theorem runEffect_tr : ∀ (n e : Nat) (st : St V), g.nEff - e = n → Tr g st (runEffect g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [runEffect_eq]
  split
  · exact Tr.refl g st
  · rename_i hd
    have ha : st.dead e = false := by simpa using hd
    have hb := runBody_tr g e st ha
    have hbd : (runBody g e st).dead e = false := by rw [runBody_below g e st e (Nat.le_refl e)]; exact ha
    split
    · exact hb.trans g (handleError_tr g e _ hbd)
    exact foldl_induct (I := fun (a : St V) => Tr g st a)
      (f := fun a c => if a.exc = false ∧ a.dead e = false then createStep g (runEffect g c) c a else a)
      (children g e) _ hb (by
      intro a c hc ht
      have hm := (mem_children g).mp hc
      split
      · rename_i hg
        have hae : a.dead e = false := hg.2
        unfold createStep
        split
        · rename_i hcd
          have hf := fresh_tr g c a hcd (fun p hp => by rw [hm.2.2] at hp; cases hp; exact hae)
          split
          · exact ht.trans g (hf.trans g (Tr.same g (by rfl) (by rfl) (by rfl)))
          · exact ht.trans g (hf.trans g (ih (g.nEff - c) (by omega) c _ rfl))
        · exact ht
      · exact ht)

theorem visit_tr (st : St V) (e : Nat) : Tr g st (visit g st e) := by
  unfold visit
  split
  · exact Tr.refl g st
  split
  · dsimp only
    have h := Tr.life g (isDirtyEff_life g st e)
    split
    · exact h.trans g (runEffect_tr g _ e _ rfl)
    · exact h
  · exact Tr.refl g st

theorem foldl_visit_tr (l : List Nat) (st : St V) : Tr g st (l.foldl (visit g) st) :=
  foldl_induct (I := fun (a : St V) => Tr g st a) _ _ (Tr.refl g st)
    (fun b c _ hb => hb.trans g (visit_tr g b c))

theorem step_tr (st : St V) : Tr g st (step g st) := by
  have h1 := foldl_visit_tr g (travList g) { st with sched := [], again := false }
  have h0 : Tr g st (pass g st) := (Tr.same g (by rfl) (by rfl) (by rfl)).trans g h1
  show Tr g st (if (pass g st).exc = true then pass g st else
    if (pass g st).again = true then { pass g st with mid := true } else commit g (pass g st))
  split
  · exact h0
  cases (pass g st).again
  · have h2 := foldl_visit_tr g (userRun g (pass g st))
      { pass g st with prev := fun _ => none }
    exact h0.trans g ((Tr.same g (by rfl) (by rfl) (by rfl)).trans g
      (h2.trans g (Tr.same g (by rfl) (by rfl) (by rfl))))
  · exact h0.trans g (Tr.same g (by rfl) (by rfl) (by rfl))

theorem flush_life (n : Nat) (st st' : St V) (h : Life g st)
    (hf : flush g n st = .ok st' ∨ flush g n st = .depthExceeded st' ∨ flush g n st = .error st') :
    Life g st' := by
  have hl : ∀ (st : St V), Life g st → Life g (step g st) := fun st h => h.tr g (step_tr g st)
  have hv : ∀ (st : St V) (b : Bool) (t p : Nat → Option (V × Nat)), Life g st →
      Life g { st with flushing := b, tview := t, prev := p } :=
    fun st b t p h => h.tr g (Tr.same g (by rfl) (by rfl) (by rfl))
  have h0 : Life g { st with flushing := true, tview := st.prev, mid := false, exc := false } :=
    h.tr g (Tr.same g (by rfl) (by rfl) (by rfl))
  rcases hf with hf | hf | hf
  · exact (flush_ok_props g (Life g) hl hv n st st' h0 hf).1
  · exact flush_depth_props g (Life g) hl (Life g)
      (fun st h => h.tr g (Tr.same g (by rfl) (by rfl) (by rfl))) hv n st st' h0 hf
  · exact flush_error_props g (Life g) hl (Life g)
      (fun st h => h.tr g (Tr.same g (by rfl) (by rfl) (by rfl))) hv n st st' h0 hf

theorem destroyTop_tr (e : Nat) (st : St V) : Tr g st (destroyTop g e st) := by
  unfold destroyTop
  split
  · exact Tr.refl g st
  · rename_i hd
    exact destroy_tr g _ e st rfl (by simpa using hd)

theorem createTop_tr (e : Nat) (st : St V) : Tr g st (createTop g e st) := by
  unfold createTop
  split
  · rename_i hc
    exact (fresh_tr g e st hc.1 (fun p hp => by rw [hc.2.1] at hp; cases hp)).trans g
      (Tr.same g (by rfl) (by rfl) (by rfl))
  · exact Tr.refl g st

theorem pause_tr (e : Nat) (st : St V) : Tr g st (pause g e st) := by
  unfold pause
  split
  · exact Tr.refl g st
  · obtain ⟨I, h, _⟩ := pauseRec_shape g _ e { st with paused := fset st.paused e true } rfl
    rw [h]; exact Tr.same g (by rfl) (by rfl) (by rfl)

theorem resumeRec_rec (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    (resumeRec g top e st).dead = st.dead ∧ (resumeRec g top e st).td = st.td ∧
    (resumeRec g top e st).ev = st.ev := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [resumeRec_eq]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · refine foldl_induct (I := fun (a : St V) => a.dead = st.dead ∧ a.td = st.td ∧ a.ev = st.ev) _ _ ?_ ?_
    · split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    · intro a c hc ⟨h1, h2, h3⟩
      have := (mem_children g).mp hc
      obtain ⟨r1, r2, r3⟩ := ih (g.nEff - c) (by omega) c a rfl
      exact ⟨r1.trans h1, r2.trans h2, r3.trans h3⟩

theorem resume_tr (e : Nat) (st : St V) : Tr g st (resume g e st) := by
  unfold resume
  obtain ⟨r1, r2, r3⟩ := resumeRec_rec g e _ e { st with paused := fset st.paused e false } rfl
  exact Tr.same g r3 r1 r2

theorem suspend_tr (e : Nat) (st : St V) : Tr g st (suspend g e st) := by
  unfold suspend
  split
  · exact Tr.refl g st
  · rename_i hd
    have ha : st.dead e = false := by simpa using hd
    split
    · exact Tr.refl g st
    · rename_i p hp
      dsimp only
      obtain ⟨r1, r2, r3⟩ := runTd_rec g p { st with td := fset st.td e none, ev := st.ev ++ [.suspend e] }
      refine Tr.trans g ?_ (destroyKids_tr g _ e _)
      refine tr_one g (.suspend e) (by simp only; exact r3) ?_ ?_ ?_
      · simp [Aut.ok, aut, ha, hp]
      · apply Aut.ext'
        · funext x; simp [aut, Aut.next, r1]
        · funext x; simp only [aut, Aut.next, r2]
          by_cases hx : x = e
          · subst hx; simp
          · simp [fset_ne _ _ hx]
      · intro h x q hq
        simp only [r2] at hq
        by_cases hx : x = e
        · subst hx; simp at hq
        · rw [fset_ne _ _ hx] at hq; exact h x q hq

theorem resumeOwned_tr (e : Nat) (st : St V) : Tr g st (resumeOwned g e st) := by
  unfold resumeOwned
  split
  · dsimp only
    exact (runEffect_tr g _ e st rfl).trans g (Tr.same g (by rfl) (by rfl) (by rfl))
  · exact Tr.refl g st

theorem run_creates (l : List Nat) (hn : l.Nodup) (hp : ∀ x ∈ l, g.parent x = none) (A : Aut)
    (ha : ∀ x ∈ l, A.alive x = false) :
    A.run g (l.map Event.create) =
      some ⟨fun x => A.alive x || decide (x ∈ l), fun x => if x ∈ l then false else A.pending x⟩ := by
  induction l generalizing A with
  | nil => simp [Aut.run]
  | cons y l ih =>
    simp only [List.map_cons, Aut.run]
    have hok : A.ok g (.create y) = true := by
      simp [Aut.ok, ha y (by simp), hp y (by simp)]
    simp only [hok, ite_true]
    have hn' := List.nodup_cons.mp hn
    rw [ih hn'.2 (fun x hx => hp x (by simp [hx])) _ (fun x hx => by
      simp only [Aut.next]
      rw [fset_ne _ _ (fun h => hn'.1 (by rw [← h]; exact hx))]; exact ha x (by simp [hx]))]
    congr 1
    apply Aut.ext'
    · funext x; simp only [Aut.next, List.mem_cons]
      by_cases hx : x = y
      · subst hx; simp
      · simp [fset_ne _ _ hx, hx]
    · funext x; simp only [Aut.next, List.mem_cons]
      by_cases hx : x = y
      · subst hx; simp
      · simp [fset_ne _ _ hx, hx]

theorem init_life (vals : Nat → V) : Life g (init g vals) := by
  refine ⟨?_, fun x q hq => by simp [init] at hq⟩
  have hn : ((List.range g.nEff).filter (fun e => decide (g.parent e = none))).Nodup :=
    List.Nodup.sublist (List.filter_sublist) List.nodup_range
  simp only [init]
  rw [run_creates g _ hn (fun x hx => by simpa using (List.mem_filter.mp hx).2) Aut.init
    (fun _ _ => rfl)]
  congr 1
  apply Aut.ext'
  · funext x; simp [aut, Aut.init, List.mem_filter, List.mem_range]
  · funext x; simp [aut, Aut.init]

/-- **Every reachable state satisfies the lifecycle invariant.** -/
theorem reachable_life {st : St V} (h : Reachable g st) : Life g st := by
  induction h with
  | init vals => exact init_life g vals
  | set i v _ ih =>
    exact ih.tr g (Tr.life g (set_life' g _ i v))
  | get s _ ih => exact ih.tr g (Tr.same g (by rfl) (by rfl) (by rfl))
  | flushOk n _ hf ih => exact flush_life g n _ _ ih (Or.inl hf)
  | flushDepth n _ hf ih => exact flush_life g n _ _ ih (Or.inr (Or.inl hf))
  | flushError n _ hf ih => exact flush_life g n _ _ ih (Or.inr (Or.inr hf))
  | destroy e _ ih => exact ih.tr g (destroyTop_tr g e _)
  | createTop e _ ih => exact ih.tr g (createTop_tr g e _)
  | pause e _ ih => exact ih.tr g (pause_tr g e _)
  | resume e _ ih => exact ih.tr g (resume_tr g e _)
  | suspend e _ ih => exact ih.tr g (suspend_tr g e _)
  | resumeOwned e _ ih => exact ih.tr g (resumeOwned_tr g e _)

/-! ### Consequences of the automaton -/

/-- Two facts that every state of the automaton reached from `Aut.init` satisfies: an effect
  that does not exist has no teardown to call (reactivity.effect.teardown-on-destroy), and when an
  effect does not exist, neither do its children that are not root effects (sec-destroyeffect,
  reactivity.effect.root-independent). -/
def AutWF (A : Aut) : Prop :=
  (∀ x, A.alive x = false → A.pending x = false) ∧
  (∀ x c, c ∈ children g x → g.kind c ≠ .root → A.alive x = false → A.alive c = false)

theorem AutWF.next {A : Aut} (h : AutWF g A) (ev : Event) (hok : A.ok g ev = true) :
    AutWF g (A.next ev) := by
  obtain ⟨h1, h2⟩ := h
  cases ev with
  | create e =>
    simp only [Aut.ok, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    refine ⟨fun x hx => ?_, fun x c hc hk hx => ?_⟩
    · simp only [Aut.next] at hx ⊢
      by_cases hxe : x = e
      · subst hxe; simp at hx
      · rw [fset_ne _ _ hxe] at hx ⊢; exact h1 x hx
    · simp only [Aut.next] at hx ⊢
      have hxe : x ≠ e := fun h => by subst h; simp at hx
      rw [fset_ne _ _ hxe] at hx
      by_cases hce : c = e
      · subst hce
        have hp := ((mem_children g).mp hc).2.2
        rw [hp] at hok
        simp [hx] at hok
      · rw [fset_ne _ _ hce]; exact h2 x c hc hk hx
  | run e td =>
    simp only [Aut.ok, Bool.and_eq_true] at hok
    refine ⟨fun x hx => ?_, fun x c hc hk hx => h2 x c hc hk hx⟩
    simp only [Aut.next] at hx ⊢
    by_cases hxe : x = e
    · subst hxe; rw [hok.1.1] at hx; cases hx
    · rw [fset_ne _ _ hxe]; exact h1 x hx
  | teardown e _ =>
    refine ⟨fun x hx => ?_, fun x c hc hk hx => h2 x c hc hk hx⟩
    simp only [Aut.next] at hx ⊢
    by_cases hxe : x = e
    · subst hxe; simp
    · rw [fset_ne _ _ hxe]; exact h1 x hx
  | destroy e =>
    simp only [Aut.ok, Bool.and_eq_true, List.all_eq_true] at hok
    refine ⟨fun x hx => ?_, fun x c hc hk hx => ?_⟩
    · simp only [Aut.next] at hx ⊢
      by_cases hxe : x = e
      · subst hxe; simpa using hok.1.2
      · rw [fset_ne _ _ hxe] at hx; exact h1 x hx
    · simp only [Aut.next] at hx ⊢
      by_cases hce : c = e
      · subst hce; simp
      · rw [fset_ne _ _ hce]
        by_cases hxe : x = e
        · subst hxe
          have := hok.2 c hc
          simpa [hk] using this
        · rw [fset_ne _ _ hxe] at hx; exact h2 x c hc hk hx
  | suspend e =>
    refine ⟨fun x hx => ?_, fun x c hc hk hx => h2 x c hc hk hx⟩
    simp only [Aut.next] at hx ⊢
    by_cases hxe : x = e
    · subst hxe; simp
    · rw [fset_ne _ _ hxe]; exact h1 x hx

theorem AutWF.run : ∀ (L : List Event) (A B : Aut), AutWF g A → A.run g L = some B → AutWF g B
  | [], A, B, h, hr => by simp only [Aut.run, Option.some.injEq] at hr; subst hr; exact h
  | ev :: L, A, B, h, hr => by
    simp only [Aut.run] at hr
    split at hr
    · rename_i hok; exact AutWF.run L _ B (h.next g ev hok) hr
    · cases hr

theorem Life.wf {st : St V} (h : Life g st) : AutWF g (aut st) :=
  AutWF.run g st.ev Aut.init (aut st) ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩ h.1

end

end SvelteReactivity
