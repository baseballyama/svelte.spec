/-
  Annex D.1, package 07-reactivity-03: the life of an effect.

  The events of one effect are read by an automaton (`Ph.step`) that accepts them only if every
  teardown that a run returned is called before the next run of the effect and before its
  destruction, at once if the effect was destroyed while the run was in progress, never without a run
  that returned it, and if a destroyed effect does not run (req reactivity.inv.teardown-once). An effect
  that is re-entered (a run starts while a run of it has not ended) is left out from then on, as the
  requirement says.

  `life`: the events of every reachable state are accepted, for every effect, and the automaton ends in
  the phase that the effect record shows. `no_bad`: in the specification (`OG.Std`), no effect ever has
  a [[Teardown]] that is not callable (req reactivity.effect.non-function-return).

  Clause references: sec-runeffect, sec-runteardown, sec-destroyeffect, sec-updatereaction,
  sec-createeffect.
-/
import SvelteReactivity.Pkg07Reactivity03Base

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type}

/-- The phases of the life of an effect (sec-reactivity-effect-lifecycle): not created; no teardown to
  call (created, or its last run returned none, or it has been called); a run in progress; a run returned a
  teardown that has not been called; destroyed; destroyed while its run is in progress; that run
  returned a teardown, which has to be called at once (step 8.b of sec-runeffect); re-entered. -/
inductive Ph where
  | none
  | idle
  | run
  | held
  | gone
  | goneRun
  | owed
  | re
  deriving DecidableEq, Repr

/-- What an event of effect `e` does to its phase; `none`: the event is not allowed there. -/
def Ph.step (e : Nat) (p : Ph) : MEv R → Option Ph
  | .create x _ _ => if x = e then (match p with | .none => some .idle | _ => Option.none) else some p
  | .start x _ => if x = e then (match p with
      | .idle => some .run
      | .run => some .re
      | .re => some .re
      | _ => Option.none) else some p
  | .stop x td _ => if x = e then (match p with
      | .run => some (if td then .held else .idle)
      | .goneRun => some (if td then .owed else .gone)
      | .re => some .re
      | _ => Option.none) else some p
  | .teardown x => if x = e then (match p with
      | .held => some .idle
      | .owed => some .gone
      | .re => some .re
      | _ => Option.none) else some p
  | .destroy x => if x = e then (match p with
      | .idle => some .gone
      | .run => some .goneRun
      | .re => some .re
      | _ => Option.none) else some p
  | .abort _ => some p

/-- The phase after a list of events; `none` if one of them is not allowed. -/
def Ph.go (e : Nat) : Ph → List (MEv R) → Option Ph
  | p, [] => some p
  | p, a :: l => match p.step e a with
    | some q => Ph.go e q l
    | Option.none => Option.none

theorem Ph.go_append (e : Nat) (p : Ph) (a b : List (MEv R)) :
    Ph.go e p (a ++ b) = (Ph.go e p a).bind (fun q => Ph.go e q b) := by
  induction a generalizing p with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append, Ph.go]
    cases p.step e x with
    | none => rfl
    | some q => exact ih q

/-- The number of runs of `e` in progress. -/
def runsOf (st : MS V X R) (e : Nat) : Nat := (st.stk.map Fr.e).count e

/-- The phase that the record of an effect and the runs in progress show. (A run that ran out of fuel
  leaves the phase `run` with no run in progress.) -/
def Shows (st : MS V X R) (e : Nat) : Ph → Prop
  | .none => st.effs e = Option.none ∧ runsOf st e = 0
  | .idle => (∃ r, st.effs e = some r ∧ r.dead = false ∧ r.td = Option.none) ∧ runsOf st e = 0
  | .run => (∃ r, st.effs e = some r ∧ r.dead = false ∧ r.td = Option.none) ∧ runsOf st e ≤ 1
  | .held => (∃ r, st.effs e = some r ∧ r.dead = false ∧ r.td.isSome = true) ∧ runsOf st e = 0
  | .gone => (∃ r, st.effs e = some r ∧ r.dead = true ∧ r.td = Option.none) ∧ runsOf st e = 0
  | .goneRun => (∃ r, st.effs e = some r ∧ r.dead = true ∧ r.td = Option.none) ∧ runsOf st e ≤ 1
  | .owed => False
  | .re => ∃ r, st.effs e = some r

/-- The events so far are accepted for `e`, and the phase is the one that the state shows. -/
def LI (e : Nat) (st : MS V X R) : Prop := ∃ p, Ph.go e .none st.ev = some p ∧ Shows st e p

/-- `Shows` depends only on what the phases name: the record's [[Destroyed]] and [[Teardown]]. -/
theorem Shows.congr {a b : MS V X R} {e : Nat} {p : Ph} (h : Shows a e p) (hr : runsOf b e = runsOf a e)
    (he : ∀ r, a.effs e = some r → ∃ r', b.effs e = some r' ∧ r'.dead = r.dead ∧ r'.td = r.td)
    (hn : a.effs e = Option.none → b.effs e = Option.none) : Shows b e p := by
  cases p with
  | none => exact ⟨hn h.1, hr.trans h.2⟩
  | owed => exact h
  | re => obtain ⟨r, h⟩ := h; obtain ⟨r', h', _⟩ := he r h; exact ⟨r', h'⟩
  | run | goneRun =>
    obtain ⟨⟨r, h1, h2, h3⟩, h4⟩ := h
    obtain ⟨r', h1', h2', h3'⟩ := he r h1
    exact ⟨⟨r', h1', h2'.trans h2, by rw [h3']; exact h3⟩, by omega⟩
  | idle | held | gone =>
    obtain ⟨⟨r, h1, h2, h3⟩, h4⟩ := h
    obtain ⟨r', h1', h2', h3'⟩ := he r h1
    exact ⟨⟨r', h1', h2'.trans h2, by rw [h3']; exact h3⟩, by omega⟩

/-- The record of `e` after replacing the record of effect `a`. -/
theorem oset_rec {f : Nat → Option (ER V X)} {a : Nat} {r r' : ER V X} (ha : f a = some r) (hd : r'.dead = r.dead)
    (ht : r'.td = r.td) (e : Nat) (q : ER V X) (hq : f e = some q) :
    ∃ q', oset f a r' e = some q' ∧ q'.dead = q.dead ∧ q'.td = q.td := by
  by_cases h : e = a
  · subst h; rw [ha] at hq; cases hq; exact ⟨r', by simp [oset], hd, ht⟩
  · exact ⟨q, by simp [oset, h, hq], rfl, rfl⟩

theorem oset_same (f : Nat → Option (ER V X)) (a : Nat) (r : ER V X) : oset f a r a = some r := by simp [oset]

theorem oset_none {f : Nat → Option (ER V X)} {a : Nat} {r r' : ER V X} (ha : f a = some r) (e : Nat)
    (hq : f e = Option.none) : oset f a r' e = Option.none := by
  have : e ≠ a := fun h => by subst h; rw [ha] at hq; cases hq
  simp [oset, this, hq]

theorem Q.li {a b : MS V X R} {e : Nat} (k : Q a b) (h : LI e a) : LI e b := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, by rw [k.ev]; exact h1, h2.congr (by unfold runsOf; rw [k.stk])
    (fun r hr => ⟨r, by rw [k.effs]; exact hr, rfl, rfl⟩) (fun hr => by rw [k.effs]; exact hr)⟩
/-- An operation that keeps [[Destroyed]], [[Teardown]] and the runs in progress, and whose events do not
  concern `e`. -/
theorem LI.same {a b : MS V X R} {e x : Nat} {r r' : ER V X} (h : LI e a) (hx : a.effs x = some r)
    (hb : b.effs = oset a.effs x r') (hd : r'.dead = r.dead) (ht : r'.td = r.td) (hs : b.stk = a.stk)
    (l : List (MEv R)) (hl : b.ev = a.ev ++ l) (hp : ∀ p : Ph, Ph.go e p l = some p) : LI e b := by
  obtain ⟨p, h1, h2⟩ := h
  refine ⟨p, by rw [hl, Ph.go_append, h1]; exact hp p, h2.congr (by unfold runsOf; rw [hs])
    (fun q hq => by rw [hb]; exact oset_rec hx hd ht e q hq) (fun hq => by rw [hb]; exact oset_none hx e hq)⟩

/-- Replacing the record of another effect, with events that do not concern `e`. -/
theorem Shows.other {a b : MS V X R} {e x : Nat} {r' : ER V X} {p : Ph} (h : Shows a e p) (hne : e ≠ x)
    (hb : b.effs = oset a.effs x r') (hs : runsOf b e = runsOf a e) : Shows b e p :=
  h.congr hs (fun q hq => ⟨q, by simp [hb, oset, hne, hq], rfl, rfl⟩) (fun hq => by simp [hb, oset, hne, hq])

section
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

theorem LI.abortE {a : MS V X R} {e : Nat} (h : LI e a) (why : Why) (x : Nat) : LI e (abortE g why x a) := by
  rcases abortE_form g why x a with ⟨h', _⟩ | ⟨r, hr, _, h'⟩
  · rw [h']; exact h
  · exact h'.li (LI.same (r' := { r with req := false }) h hr rfl rfl rfl rfl [MEv.abort ⟨.eff x, r.runs - 1, why, g.x.stale⟩] rfl (fun p => rfl))

/-- After RunTeardown of `x`, `x` has no teardown, and the phase of every effect is right. -/
theorem LI.teardownE {a : MS V X R} {e : Nat} (h : LI e a) (x : Nat) : LI e (teardownE g x a) ∧
    ∀ r, (teardownE g x a).effs x = some r → r.td = none := by
  rcases teardownE_form g x a with ⟨h', hn⟩ | ⟨r, hr, hs, h'⟩
  · rw [h']; exact ⟨h, hn⟩
  · refine ⟨h'.li ?_, fun q hq => ?_⟩
    · obtain ⟨p, h1, h2⟩ := h
      by_cases hx : e = x
      · subst hx
        have hgo : ∀ q, p.step e (MEv.teardown e : MEv R) = some q →
            Ph.go e .none (a.ev ++ [MEv.teardown e]) = some q := by
          intro q hq; rw [Ph.go_append, h1]; simp [Ph.go, hq]
        have hro : ∀ q, oset a.effs e { r with td := none } e = some q → q = { r with td := none } := by
          intro q hq; simp [oset] at hq; exact hq.symm
        cases p with
        | none => rw [h2.1] at hr; cases hr
        | idle | run | gone | goneRun =>
          obtain ⟨⟨q, h3, _, h5⟩, _⟩ := h2; rw [hr] at h3; cases h3; rw [h5] at hs; cases hs
        | held =>
          obtain ⟨⟨q, h3, h4, _⟩, h6⟩ := h2; rw [hr] at h3; cases h3
          exact ⟨.idle, hgo _ (by simp [Ph.step]), ⟨_, oset_same _ _ _, h4, rfl⟩, h6⟩
        | owed => exact h2.elim
        | re => exact ⟨.re, hgo _ (by simp [Ph.step]), _, oset_same _ _ _⟩
      · exact ⟨p, by rw [Ph.go_append, h1]; simp [Ph.go, Ph.step, Ne.symm hx], h2.other hx rfl rfl⟩
    · rw [h'.effs] at hq; simp [oset] at hq; subst hq; rfl

theorem runsOf_cons (a : MS V X R) (f : Fr V X) (fs : List (Fr V X)) (h : a.stk = f :: fs) (e : Nat) :
    runsOf a e = (fs.map Fr.e).count e + if f.e = e then 1 else 0 := by
  unfold runsOf; rw [h]; simp [List.count_cons]

/-- A run of an effect that has no teardown to call and is not destroyed starts. -/
theorem LI.startRun {a : MS V X R} {e x : Nat} (h : LI e a) (hl : a.live x = true)
    (ht : ∀ r, a.effs x = some r → r.td = none) : LI e (startRun g x a) := by
  have h1 := LI.abortE g h .rerun x
  have hrec : ∃ r, (XM.abortE g .rerun x a).effs x = some r ∧ r.dead = false ∧ r.td = none := by
    obtain ⟨r, hr, hd⟩ : ∃ r, a.effs x = some r ∧ r.dead = false := by
      unfold MS.live at hl
      cases hr : a.effs x with
      | none => rw [hr] at hl; cases hl
      | some r => rw [hr] at hl; exact ⟨r, rfl, by simpa using hl⟩
    rcases abortE_form g .rerun x a with ⟨h', _⟩ | ⟨r', hr', _, h'⟩
    · rw [h']; exact ⟨r, hr, hd, ht r hr⟩
    · rw [hr] at hr'; cases hr'
      exact ⟨{ r with req := false }, by rw [h'.effs]; simp [oset], hd, ht r hr⟩
  obtain ⟨r, hr, hd, htd⟩ := hrec
  unfold XM.startRun
  dsimp only
  rw [hr]
  obtain ⟨p, h2, h3⟩ := h1
  by_cases hx : e = x
  · subst hx
    have hgo : ∀ q, p.step e (MEv.start e r.runs : MEv R) = some q →
        Ph.go e .none ((XM.abortE g .rerun e a).ev ++ [MEv.start e r.runs]) = some q := by
      intro q hq; rw [Ph.go_append, h2]; simp [Ph.go, hq]
    cases p with
    | none => rw [h3.1] at hr; cases hr
    | idle =>
      refine ⟨.run, hgo _ (by simp [Ph.step]), ⟨_, oset_same _ _ _, hd, htd⟩, ?_⟩
      have := h3.2
      rw [runsOf_cons _ _ _ rfl]
      show ((XM.abortE g .rerun e a).stk.map Fr.e).count e + _ ≤ 1
      unfold runsOf at this; rw [this]; simp
    | run => exact ⟨.re, hgo _ (by simp [Ph.step]), _, oset_same _ _ _⟩
    | held =>
      obtain ⟨⟨q, h4, _, h5⟩, _⟩ := h3; rw [hr] at h4; cases h4; rw [htd] at h5; cases h5
    | gone | goneRun =>
      obtain ⟨⟨q, h4, h5, _⟩, _⟩ := h3; rw [hr] at h4; cases h4; rw [hd] at h5; cases h5
    | owed => exact h3.elim
    | re => exact ⟨.re, hgo _ (by simp [Ph.step]), _, oset_same _ _ _⟩
  · refine ⟨p, by rw [Ph.go_append, h2]; simp [Ph.go, Ph.step, Ne.symm hx], h3.other hx rfl ?_⟩
    rw [runsOf_cons _ _ _ rfl]; simp [Ne.symm hx]; rfl

/-- Step 6 of DestroyEffect, for an effect with no teardown to call and not destroyed yet. -/
theorem LI.markDead {a : MS V X R} {e x : Nat} (h : LI e a) (hl : ∀ r, a.effs x = some r → r.dead = false)
    (ht : ∀ r, a.effs x = some r → r.td = none) : LI e (markDead x a) := by
  have h1 : LI e (unlink x a) ∧ (∀ r, (unlink x a).effs x = some r → r.dead = false ∧ r.td = none) := by
    unfold unlink
    split
    · split
      · split
        · rename_i p _ _ rp hp
          refine ⟨LI.same (r' := { rp with kids := rp.kids.filter (fun y => y ≠ x) }) h hp rfl rfl rfl rfl [] (by simp)
            (fun p => rfl), fun q hq => ?_⟩
          by_cases hxp : x = p
          · rw [← hxp] at hp; simp [oset, hxp] at hq; subst hq; exact ⟨hl rp hp, ht rp hp⟩
          · simp [oset, hxp] at hq; exact ⟨hl q hq, ht q hq⟩
        · exact ⟨h, fun r hr => ⟨hl r hr, ht r hr⟩⟩
      · exact ⟨h, fun r hr => ⟨hl r hr, ht r hr⟩⟩
    · exact ⟨h, fun r hr => ⟨hl r hr, ht r hr⟩⟩
  obtain ⟨⟨p, h2, h3⟩, h4⟩ := h1
  unfold XM.markDead kill
  split
  · rename_i r hr
    obtain ⟨hd, htd⟩ := h4 r hr
    by_cases hx : e = x
    · subst hx
      have hgo : ∀ q, p.step e (MEv.destroy e : MEv R) = some q →
          Ph.go e .none ((unlink e a).ev ++ [MEv.destroy e]) = some q := by
        intro q hq; rw [Ph.go_append, h2]; simp [Ph.go, hq]
      cases p with
      | none => rw [h3.1] at hr; cases hr
      | idle => exact ⟨.gone, hgo _ (by simp [Ph.step]), ⟨_, oset_same _ _ _, rfl, htd⟩, h3.2⟩
      | run => exact ⟨.goneRun, hgo _ (by simp [Ph.step]), ⟨_, oset_same _ _ _, rfl, htd⟩, h3.2⟩
      | held =>
        obtain ⟨⟨q, h4, _, h5⟩, _⟩ := h3; rw [hr] at h4; cases h4; rw [htd] at h5; cases h5
      | gone | goneRun =>
        obtain ⟨⟨q, h4, h5, _⟩, _⟩ := h3; rw [hr] at h4; cases h4; rw [hd] at h5; cases h5
      | owed => exact h3.elim
      | re => exact ⟨.re, hgo _ (by simp [Ph.step]), _, oset_same _ _ _⟩
    · exact ⟨p, by rw [Ph.go_append, h2]; simp [Ph.go, Ph.step, Ne.symm hx], h3.other hx rfl rfl⟩
  · exact ⟨p, h2, h3⟩

/-- The end of a run that returns (steps 7 and 8 of sec-runeffect). -/
theorem LI.commitRun {a : MS V X R} {e : Nat} (h : LI e a) (td : Option (List (Nat × V))) : LI e (commitRun g td a) := by
  unfold XM.commitRun
  split
  · exact h
  · rename_i f fs hstk
    obtain ⟨p, h1, h2⟩ := h
    have hro := runsOf_cons a f fs hstk e
    have hstk' : ∀ (b : MS V X R), b.stk = passW g f a fs → runsOf b e = (fs.map Fr.e).count e := by
      intro b hb; unfold runsOf; rw [hb, passW_e]
    dsimp only
    split
    · rename_i hr
      refine ⟨p, h1, h2.congr ?_ (fun q hq => ⟨q, hq, rfl, rfl⟩) id⟩
      rw [hstk' _ rfl, hro]
      by_cases hf : f.e = e
      · exfalso
        subst hf
        have hr' : a.effs f.e = Option.none := hr
        simp only [↓reduceIte] at hro
        cases p with
        | none => have := h2.2; omega
        | idle | run | held | gone | goneRun => obtain ⟨⟨q, h3, _⟩, _⟩ := h2; rw [hr'] at h3; cases h3
        | owed => exact h2
        | re => obtain ⟨q, h3⟩ := h2; rw [hr'] at h3; cases h3
      · simp [hf]
    · rename_i r hr
      have hr' : a.effs f.e = some r := hr
      by_cases hf : f.e = e
      · subst hf
        simp only [↓reduceIte] at hro
        have hgo : ∀ q l, Ph.go f.e p l = some q → Ph.go f.e .none (a.ev ++ l) = some q := by
          intro q l hq; rw [Ph.go_append, h1]; exact hq
        split
        · rename_i hd
          -- destroyed during the run
          have key : ∀ (l : List (MEv R)), l = MEv.stop f.e td.isSome f.rq :: (if td.isSome then [MEv.teardown f.e] else []) →
              ∀ b : MS V X R, b.ev = a.ev ++ l → b.effs = a.effs → runsOf b f.e = (fs.map Fr.e).count f.e → LI f.e b := by
            intro l hl b hb he hrb
            cases p with
            | none => rw [h2.1] at hr'; cases hr'
            | idle => have := h2.2; omega
            | held => have := h2.2; omega
            | gone => have := h2.2; omega
            | run => obtain ⟨⟨q, h3, h4, _⟩, _⟩ := h2; rw [hr'] at h3; cases h3; rw [hd] at h4; cases h4
            | goneRun =>
              refine ⟨.gone, ?_, ?_⟩
              · rw [hb]; apply hgo; subst hl; cases td <;> simp [Ph.go, Ph.step]
              · obtain ⟨h3, h4⟩ := h2; exact ⟨by rw [he]; exact h3, by omega⟩
            | owed => exact h2.elim
            | re =>
              refine ⟨.re, ?_, by unfold Shows; rw [he]; exact h2⟩
              rw [hb]; apply hgo; subst hl; cases td <;> simp [Ph.go, Ph.step]
          split
          · exact (wrList_q g _ _).li (key _ rfl _ (by simp) rfl (hstk' _ rfl))
          · exact key _ rfl _ (by simp) rfl (hstk' _ rfl)
        · rename_i hd
          simp only [Bool.not_eq_true] at hd
          have key : ∀ b : MS V X R, b.ev = a.ev ++ [MEv.stop f.e td.isSome f.rq] →
              (∃ r', b.effs f.e = some r' ∧ r'.dead = false ∧ r'.td = td) → runsOf b f.e = (fs.map Fr.e).count f.e → LI f.e b := by
            intro b hb ⟨r', h5, h6, h7⟩ hrb
            cases p with
            | none => rw [h2.1] at hr'; cases hr'
            | idle => have := h2.2; omega
            | held => have := h2.2; omega
            | gone => have := h2.2; omega
            | goneRun => obtain ⟨⟨q, h3, h4, _⟩, _⟩ := h2; rw [hr'] at h3; cases h3; rw [hd] at h4; cases h4
            | run =>
              have h8 := h2.2
              cases td with
              | none => exact ⟨.idle, by rw [hb]; exact hgo _ _ (by simp [Ph.go, Ph.step]), ⟨r', h5, h6, h7⟩, by omega⟩
              | some ws => exact ⟨.held, by rw [hb]; exact hgo _ _ (by simp [Ph.go, Ph.step]), ⟨r', h5, h6, by rw [h7]; rfl⟩, by omega⟩
            | owed => exact h2.elim
            | re => exact ⟨.re, by rw [hb]; exact hgo _ _ (by simp [Ph.go, Ph.step]), r', h5⟩
          split
          · exact (schedule_q _ _).li (key _ rfl ⟨_, oset_same _ _ _, hd, rfl⟩ (hstk' _ rfl))
          · exact key _ rfl ⟨_, oset_same _ _ _, hd, rfl⟩ (hstk' _ rfl)
      · simp only [hf, ↓reduceIte, Nat.add_zero] at hro
        have key : ∀ (l : List (MEv R)), (∀ q : Ph, Ph.go e q l = some q) → ∀ b : MS V X R, b.ev = a.ev ++ l →
            (b.effs = a.effs ∨ ∃ r', b.effs = oset a.effs f.e r') → runsOf b e = (fs.map Fr.e).count e → LI e b := by
          intro l hl b hb he hrb
          refine ⟨p, by rw [hb, Ph.go_append, h1]; exact hl p, ?_⟩
          rcases he with he | ⟨r', he⟩
          · exact h2.congr (by omega) (fun q hq => ⟨q, by rw [he]; exact hq, rfl, rfl⟩) (fun hq => by rw [he]; exact hq)
          · exact h2.other (Ne.symm hf) he (by omega)
        split
        · split
          · exact (wrList_q g _ _).li (key [MEv.stop f.e true f.rq, MEv.teardown f.e] (by simp [Ph.go, Ph.step, hf]) _ (by simp) (.inl rfl) (hstk' _ rfl))
          · exact key [MEv.stop f.e _ f.rq] (by simp [Ph.go, Ph.step, hf]) _ rfl (.inl rfl) (hstk' _ rfl)
        · split
          · exact (schedule_q _ _).li (key [MEv.stop f.e td.isSome f.rq] (by simp [Ph.go, Ph.step, hf]) _ rfl (.inr ⟨_, rfl⟩) (hstk' _ rfl))
          · exact key [MEv.stop f.e td.isSome f.rq] (by simp [Ph.go, Ph.step, hf]) _ rfl (.inr ⟨_, rfl⟩) (hstk' _ rfl)

/-- The end of a run that throws (step 8 of sec-updatereaction). -/
theorem LI.abruptRun {a : MS V X R} {e : Nat} (h : LI e a) : LI e (abruptRun a) := by
  unfold XM.abruptRun
  split
  · exact h
  · rename_i f fs hstk
    obtain ⟨p, h1, h2⟩ := h
    have hro := runsOf_cons a f fs hstk e
    have key : ∀ b : MS V X R, b.ev = a.ev ++ [MEv.stop f.e false f.rq] → b.stk = fs →
        (∀ q, a.effs e = some q → ∃ q', b.effs e = some q' ∧ q'.dead = q.dead ∧ q'.td = q.td) →
        (a.effs e = none → b.effs e = none) → LI e b := by
      intro b hb hs he hn
      have hrb : runsOf b e = (fs.map Fr.e).count e := by unfold runsOf; rw [hs]
      by_cases hf : f.e = e
      · simp only [hf, ↓reduceIte] at hro
        have hgo : ∀ q, p.step e (MEv.stop f.e false f.rq : MEv R) = some q → Ph.go e .none b.ev = some q := by
          intro q hq; rw [hb, Ph.go_append, h1]; simp [Ph.go, hq]
        cases p with
        | none => have := h2.2; omega
        | idle => have := h2.2; omega
        | held => have := h2.2; omega
        | gone => have := h2.2; omega
        | run =>
          obtain ⟨⟨r, h3, h4, h5⟩, h6⟩ := h2
          obtain ⟨r', h3', h4', h5'⟩ := he r h3
          exact ⟨.idle, hgo _ (by simp [Ph.step, hf]), ⟨r', h3', h4'.trans h4, h5'.trans h5⟩, by omega⟩
        | goneRun =>
          obtain ⟨⟨r, h3, h4, h5⟩, h6⟩ := h2
          obtain ⟨r', h3', h4', h5'⟩ := he r h3
          exact ⟨.gone, hgo _ (by simp [Ph.step, hf]), ⟨r', h3', h4'.trans h4, h5'.trans h5⟩, by omega⟩
        | owed => exact h2.elim
        | re => obtain ⟨r, h3⟩ := h2; obtain ⟨r', h3', _⟩ := he r h3; exact ⟨.re, hgo _ (by simp [Ph.step, hf]), r', h3'⟩
      · simp only [hf, ↓reduceIte, Nat.add_zero] at hro
        exact ⟨p, by rw [hb, Ph.go_append, h1]; simp [Ph.go, Ph.step, hf], h2.congr (by omega) he hn⟩
    dsimp only
    split
    · exact key _ rfl rfl (fun q hq => ⟨q, hq, rfl, rfl⟩) id
    · rename_i r hr
      split
      · exact key _ rfl rfl (fun q hq => ⟨q, hq, rfl, rfl⟩) id
      · exact key _ rfl rfl (fun q hq => oset_rec (r' := { r with deps := f.acc, ran := true, req := f.rq }) hr rfl rfl e q hq)
          (fun hq => oset_none hr e hq)

/-- CreateEffect (steps 1 to 3 of sec-createeffect). -/
theorem LI.createP {a : MS V X R} {e : Nat} (hw : WF a) (h : LI e a) (par : Option Nat) (t : Nat) :
    LI e (createP par t a) := by
  obtain ⟨p, h1, h2⟩ := h
  by_cases hx : e = a.next
  · have hn : a.effs e = none := hw.none e (by omega)
    cases p with
    | none =>
      exact ⟨.idle, by simp only [Pkg07Reactivity03.createP]; rw [Ph.go_append, h1]; simp [Ph.go, Ph.step, hx],
        ⟨_, by simp only [Pkg07Reactivity03.createP]; rw [hx]; exact oset_same _ _ _, rfl, rfl⟩, h2.2⟩
    | idle | run | held | gone | goneRun => obtain ⟨⟨q, h3, _⟩, _⟩ := h2; rw [hn] at h3; cases h3
    | owed => exact h2.elim
    | re => obtain ⟨q, h3⟩ := h2; rw [hn] at h3; cases h3
  · exact ⟨p, by simp only [Pkg07Reactivity03.createP]; rw [Ph.go_append, h1]; simp [Ph.go, Ph.step, Ne.symm hx],
      h2.other hx rfl rfl⟩

end

section
variable [Inhabited V] [DecidableEq V] {g : OG V X R}

/-- No effect has a [[Teardown]] that is not callable. -/
def NB (st : OS V X R) : Prop := ∀ e, st.bad e = false

theorem tearO_nb {st : OS V X R} (h : NB st) (e : Nat) : tearO g e st = st.up (teardownE g.mg e) := by
  unfold tearO; simp [h e]

theorem commitO_nb (hg : g.Std) (v : Rv V) (st : OS V X R) : commitO g v st = st.up (commitR g.mg v.callee) := by
  unfold commitO
  split
  · rename_i h; unfold OS.up commitR; rw [h]; unfold commitRun; rw [h]
  · rename_i h; simp [hg v]

theorem LI.setReq {a : MS V X R} {e : Nat} (h : LI e a) (x : Nat) (b : Bool) : LI e (setReq x b a) := by
  rcases setReq_form x b a with h' | ⟨r, hr, h'⟩ <;> rw [h']
  · exact h
  · exact LI.same (r' := { r with req := b }) h hr rfl rfl rfl rfl [] (by simp) (fun _ => rfl)

/-- The property that `goO_inv` carries through the tasks for one effect: its events are accepted, no
  value that is not callable is stored. -/
theorem life_stable (hg : g.Std) (e : Nat) :
    Stable g (fun st => NB st ∧ LI e st.m) (fun _ => True) (fun _ => True) := by
  have e1live : ∀ {st : OS V X R} {x : Nat}, NB st → LI e st.m →
      LI e (tearO g x st).m ∧ NB (tearO g x st) ∧ ∀ r, (tearO g x st).m.effs x = some r → r.td = none := by
    intro st x hb h
    rw [tearO_nb hb]
    exact ⟨(LI.teardownE g.mg h x).1, hb, (LI.teardownE g.mg h x).2⟩
  constructor
  · intro st m' hq h; exact ⟨h.1, hq.li h.2⟩
  · intro st h; exact h
  · intro st x h
    refine ⟨h.1, ?_⟩
    show LI e (clearKids x st.m)
    unfold clearKids; split
    · rename_i r hr; exact LI.same (r' := { r with kids := [] }) h.2 hr rfl rfl rfl rfl [] (by simp) (fun _ => rfl)
    · exact h.2
  · intro st p c h
    refine ⟨h.1, ?_⟩
    show LI e (attach p c st.m)
    unfold attach; split
    · split
      · rename_i r hr; exact LI.same (r' := { r with kids := r.kids ++ [c] }) h.2 hr rfl rfl rfl rfl [] (by simp) (fun _ => rfl)
      · exact h.2
    · exact h.2
  · intro st c h
    refine ⟨h.1, ?_⟩
    show LI e (detach c st.m)
    unfold detach; split
    · rename_i r hr; exact LI.same (r' := { r with parent := none }) h.2 hr rfl rfl rfl rfl [] (by simp) (fun _ => rfl)
    · exact h.2
  · intro st c h; exact ⟨h.1, h.2.abortE g.mg _ c⟩
  · intro st x _ h; obtain ⟨h1, h2, _⟩ := e1live (x := x) h.1 h.2; exact ⟨h2, h1⟩
  · intro st x _ h _ hl
    obtain ⟨h1, h2, h3⟩ := e1live (x := x) h.1 h.2
    exact ⟨h2, h1.startRun g.mg hl h3⟩
  · intro st x _ h hd
    obtain ⟨h1, h2, h3⟩ := e1live (x := x) h.1 h.2
    exact ⟨h2, h1.markDead hd h3⟩
  · intro st h
    refine ⟨h.1, ?_⟩
    show LI e (markReq st.m)
    unfold markReq; split
    · exact h.2
    · exact h.2.setReq _ _
  · intro st v h; rw [commitO_nb hg]; refine ⟨h.1, ?_⟩; show LI e (commitR g.mg _ st.m); unfold commitR; split; exact h.2.commitRun g.mg _; exact (h.2.commitRun g.mg _).setReq _ _
  · intro st h; refine ⟨h.1, ?_⟩; show LI e (abruptR st.m); unfold abruptR; split; exact h.2.abruptRun; exact h.2.abruptRun.setReq _ _
  · intro st p t hw _ h; exact ⟨h.1, h.2.createP hw p t⟩
  · intro st p t hw _ h
    refine ⟨h.1, LI.startRun g.mg (h.2.createP hw p t) ?_ ?_⟩
    · simp [MS.live, createP, oset]
    · intro r hr; simp [createP, oset] at hr; subst hr; rfl
  · intro st k h; exact h
  · intro st k c r _ _ h; exact h
  all_goals intros; trivial

theorem settle_ev (a : MS V X R) : (settle a).ev = a.ev ∧ (settle a).effs = a.effs ∧ (settle a).next = a.next ∧
    (settle a).exc = false ∧ ((settle a).stk = [] ∨ (settle a).stk = a.stk) := by
  unfold settle; split
  · exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  · rename_i h; exact ⟨rfl, rfl, rfl, by simpa using h, .inr rfl⟩

theorem LI.settle {a : MS V X R} {e : Nat} (h : LI e a) : LI e (settle a) := by
  obtain ⟨h1, h2, _, _, h4⟩ := settle_ev a
  obtain ⟨p, h5, h6⟩ := h
  refine ⟨p, by rw [h1]; exact h5, ?_⟩
  rcases h4 with h4 | h4
  · have h0 : runsOf (XM.settle a) e = 0 := by unfold runsOf; rw [h4]; rfl
    cases p with
    | none | idle | held | gone => exact ⟨by rw [h2]; exact h6.1, h0⟩
    | run | goneRun => exact ⟨by rw [h2]; exact h6.1, by omega⟩
    | owed => exact h6.elim
    | re => unfold Shows; rw [h2]; exact h6
  · exact h6.congr (by unfold runsOf; rw [h4]) (fun r hr => ⟨r, by rw [h2]; exact hr, rfl, rfl⟩)
      (fun hn => by rw [h2]; exact hn)

/-- **The life of every effect** (req reactivity.inv.teardown-once): in every reachable state, the events of
  every effect are accepted by the automaton, whose phase is the one that the effect record shows, and
  no effect has a [[Teardown]] that is not callable. -/
theorem life (hg : g.Std) {st : OS V X R} (hr : OReach g st) (e : Nat) :
    NB st ∧ ∃ p, Ph.go e .none st.m.ev = some p ∧ Shows st.m e p :=
  oreach_inv (life_stable hg e) (fun _ h => ⟨h.1, h.2.settle⟩)
    (fun _ => ⟨fun _ => rfl, .none, rfl, rfl, rfl⟩) hr

end

end SvelteReactivity.Pkg07Reactivity03
