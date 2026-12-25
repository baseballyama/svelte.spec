/-
  Annex D.1, package 05-derived-effects-03: deriveds on the server (sec-derived-runtime-server), for the part
  of req derived.self-reference that is about the server.

  There are no effects, no flushes and no dependency tracking. A read of a derived calls its function; the
  value is kept if the derived was created during a render (req derived.server.memo). A read of a
  derived that is being evaluated throws an implementation-defined exception (`hostError`), in every
  mode. The programs, the states and the log are those of `Pkg05DerivedEffects03Machine.lean`; the owner
  of a derived records only whether it was created during a render.

  * `server_self_reference`: in the log of every sequence of operations, no derived is evaluated while it is
    being evaluated, and no read of such a derived returns a value;
  * `server_read_on_stack`: such a read throws the implementation-defined exception, in both modes.

  Not modelled: assignments to deriveds (req derived.server.override).

  Clause references: sec-derived-runtime-server, sec-annex-e-05-derived-effects.
-/
import SvelteReactivity.Pkg05DerivedEffects03Steps

namespace SvelteReactivity.Pkg05DerivedEffects03

open SvelteReactivity

variable {V X : Type}

/-- Keeps the value of a derived created during a render, after an evaluation that completed normally
  (req derived.server.memo). -/
def keepS (d : Nat) (r : Except X V) (st : St V X) : St V X :=
  match r with
  | .error _ => st
  | .ok v =>
    if (st.ders d).owner.isSome then
      { st with ders := fset st.ders d { st.ders d with val := some (.ok v) } }
    else st

/-- A read of a variable on the server (sec-derived-runtime-server), with a free call depth of `n`; `stk`:
  the deriveds being evaluated. -/
def getS (c : Cfg V X) : Nat → List Nat → Reader V X
  | n, stk, s, st =>
    match s with
    | .src i => (st, .ok (st.sval i), none)
    | .der d =>
      if d < st.nd then
        match (st.ders d).val with
        | some v => (st, v, none)
        | none =>
          if d ∈ stk then (st, .error c.hostError, none)
          else
            match n with
            | 0 => (st, .error c.overflow, none)
            | m + 1 =>
              let r := runP c (getS c m (d :: stk)) false (st.ders d).owner (st.ders d).fn [] [] (st.emit (.eval d))
              ((keepS d r.res r.st).emit (.done d), r.res, none)
      else (st, .error c.noSignal, none)

/-- The operations on the server: code that runs during a render or outside, and writes. -/
inductive SOp (V X : Type) where
  | run (render : Bool) (p : Prog V X)
  | write (i : Nat) (v : V)

def stepS (c : Cfg V X) (n : Nat) : SOp V X → St V X → St V X
  | .run render p, st =>
    let r := runP c (getS c n []) false (if render then some 0 else none) p [] [] st
    r.st.emit (.out r.res)
  | .write i v, st => { st with sval := fset st.sval i v }

def stepsS (c : Cfg V X) (n : Nat) : List (SOp V X) → St V X → St V X
  | [], st => st
  | o :: rest, st => stepsS c n rest (stepS c n o st)

/-! ### What a read keeps -/

/-- The deriveds being evaluated exist and have no value. -/
def OpenS (stk : List Nat) (st : St V X) : Prop := ∀ d ∈ stk, d < st.nd ∧ (st.ders d).val = none

/-- What a step on the server keeps while the deriveds `stk` are being evaluated. -/
structure FrS (stk : List Nat) (st st' : St V X) : Prop where
  nd : st.nd ≤ st'.nd
  keep : ∀ d ∈ stk, d < st.nd → st'.ders d = st.ders d
  log : ∃ L, st'.log = st.log ++ L ∧ ScanOk stk L ∧ ∀ d, Ev.warn d ∉ L

theorem FrS.refl (stk : List Nat) (st : St V X) : FrS stk st st :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, [], by simp, .nil _, by simp⟩

theorem FrS.trans {stk : List Nat} {a b d : St V X} (h1 : FrS stk a b) (h2 : FrS stk b d) : FrS stk a d := by
  obtain ⟨L1, e1, s1, w1⟩ := h1.log
  obtain ⟨L2, e2, s2, w2⟩ := h2.log
  exact ⟨Nat.le_trans h1.nd h2.nd,
    fun m hm hl => (h2.keep m hm (Nat.lt_of_lt_of_le hl h1.nd)).trans (h1.keep m hm hl),
    L1 ++ L2, by rw [e2, e1, List.append_assoc], s1.append s2, by simp [w1, w2]⟩

theorem FrS.emit (stk : List Nat) (st : St V X) (ev : Ev V X) (h : ScanOk stk [ev]) (hw : ∀ d, ev ≠ .warn d) :
    FrS stk st (st.emit ev) :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, [ev], rfl, h, fun d hm => hw d (List.mem_singleton.1 hm).symm⟩

theorem OpenS.fr {stk : List Nat} {st st' : St V X} (ho : OpenS stk st) (h : FrS stk st st') : OpenS stk st' :=
  fun d hd => ⟨Nat.lt_of_lt_of_le (ho d hd).1 h.nd, by rw [h.keep d hd (ho d hd).1]; exact (ho d hd).2⟩

/-- A read keeps the evaluations in progress, and one of a derived being evaluated throws. -/
def ReaderOkS (stk : List Nat) (rd : Reader V X) : Prop :=
  ∀ s st, OpenS stk st → FrS stk st (rd s st).1 ∧ ∀ d, s = .der d → d ∈ stk → ∃ x, (rd s st).2.1 = .error x

theorem runS_ok (c : Cfg V X) {stk : List Nat} {rd : Reader V X} (hr : ReaderOkS stk rd) (trk : Bool)
    (ae : Option Nat) : ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X), OpenS stk st →
    FrS stk st (runP c rd trk ae p acc own st).st := by
  have hrd : ∀ s st, OpenS stk st → FrS stk st ((rd s st).1.emit (.rd s (rd s st).2.1)) := by
    intro s st ho
    obtain ⟨hf, hn⟩ := hr s st ho
    refine hf.trans (.emit stk _ _ (fun w => ⟨none, ?_⟩) (by simp))
    cases s with
    | src i => rfl
    | der d =>
      cases hx : (rd (.der d) st).2.1 with
      | error x => rfl
      | ok v =>
        have : d ∉ stk := fun h => by obtain ⟨x, h'⟩ := hn d rfl h; rw [hx] at h'; cases h'
        simp [scan, this]
  intro p
  induction p with
  | ret v => intro _ _ st _; exact .refl _ st
  | throw x => intro _ _ st _; exact .refl _ st
  | read s k ih => intro acc own st ho; exact (hrd s st ho).trans (ih _ _ own _ (ho.fr (hrd s st ho)))
  | readU s k ih => intro acc own st ho; exact (hrd s st ho).trans (ih _ acc own _ (ho.fr (hrd s st ho)))
  | create fn k _ ih =>
    intro acc own st ho
    have hf : FrS stk st (createD fn ae st) :=
      ⟨Nat.le_succ _, fun d _ hl => by simp only [createD, fset]; rw [ite_eq_right (by omega)],
        [.create st.nd ae], rfl, fun w => ⟨none, rfl⟩, by simp⟩
    exact hf.trans (ih _ acc _ _ (ho.fr hf))
  | say v next ih =>
    intro acc own st ho
    have hf := FrS.emit stk st (.say v) (fun w => ⟨none, rfl⟩) (by simp)
    exact hf.trans (ih acc own _ (ho.fr hf))

theorem getS_ok (c : Cfg V X) : ∀ (n : Nat) (stk : List Nat), ReaderOkS stk (getS c n stk) := by
  intro n
  induction n with
  | zero =>
    intro stk s st ho
    cases s with
    | src i => exact ⟨.refl _ st, fun _ h => by cases h⟩
    | der d =>
      unfold getS
      dsimp only
      split
      · split
        · next v hv =>
          exact ⟨.refl _ st, fun m hm hs => by cases hm; have := (ho d hs).2; rw [hv] at this; cases this⟩
        · split <;> exact ⟨.refl _ st, fun _ _ _ => ⟨_, rfl⟩⟩
      · exact ⟨.refl _ st, fun _ _ _ => ⟨_, rfl⟩⟩
  | succ n ih =>
    intro stk s st ho
    cases s with
    | src i => exact ⟨.refl _ st, fun _ h => by cases h⟩
    | der d =>
      unfold getS
      dsimp only
      split
      · next hd =>
        split
        · next v hv =>
          exact ⟨.refl _ st, fun m hm hs => by cases hm; have := (ho d hs).2; rw [hv] at this; cases this⟩
        · next hv =>
          split
          · exact ⟨.refl _ st, fun _ _ _ => ⟨_, rfl⟩⟩
          · next hs =>
            refine ⟨?_, fun m hm h => by cases hm; exact absurd h hs⟩
            have ho' : OpenS (d :: stk) (st.emit (.eval d)) := fun m hm => by
              rcases List.mem_cons.1 hm with rfl | hm
              · exact ⟨hd, hv⟩
              · exact ho m hm
            have q := runS_ok c (ih (d :: stk)) false (st.ders d).owner (st.ders d).fn [] [] _ ho'
            generalize runP c (getS c n (d :: stk)) false (st.ders d).owner (st.ders d).fn [] []
              (st.emit (.eval d)) = r at q ⊢
            have hk : (keepS d r.res r.st).nd = r.st.nd ∧ (keepS d r.res r.st).log = r.st.log ∧
                ∀ m, m ≠ d → (keepS d r.res r.st).ders m = r.st.ders m := by
              unfold keepS
              split
              · exact ⟨rfl, rfl, fun _ _ => rfl⟩
              · split
                · exact ⟨rfl, rfl, fun m hm => by simp [fset, hm]⟩
                · exact ⟨rfl, rfl, fun _ _ => rfl⟩
            obtain ⟨L, e, s1, w1⟩ := q.log
            refine ⟨Nat.le_trans q.nd (Nat.le_of_eq hk.1.symm), fun m hm hl => ?_, .eval d :: (L ++ [.done d]),
              by simp [St.emit, hk.2.1, e], fun w => ⟨none, ?_⟩, by simp [w1]⟩
            · exact (hk.2.2 m (fun h => hs (h ▸ hm))).trans (q.keep m (List.mem_cons_of_mem _ hm) hl)
            · obtain ⟨w', hw⟩ := s1 none
              simp only [scan, ite_eq_right hs]
              rw [scan_append, hw]; simp [scan]
      · exact ⟨.refl _ st, fun _ _ _ => ⟨_, rfl⟩⟩

/-! ### The requirement -/

/-- **A derived never observes itself on the server** (req derived.self-reference). In the log of every
  sequence of renders, code outside renders and writes, for every graph (cyclic or not), every program
  (whether or not it catches exceptions), every call depth and both modes: an evaluation of a derived
  never starts while the same derived is being evaluated, and no read of a derived that is being
  evaluated returns a value. (`scan` allows such a read only after `derived_inert`, which is never
  emitted on the server.) -/
theorem server_self_reference (c : Cfg V X) (n : Nat) (ops : List (SOp V X)) (vals : Nat → V) :
    (∃ w, scan [] none (stepsS c n ops (init c vals)).log = some ([], w)) ∧
    ∀ d, Ev.warn d ∉ (stepsS c n ops (init c vals)).log := by
  have h : ∀ (ops : List (SOp V X)) (st : St V X), FrS [] st (stepsS c n ops st) := by
    intro ops
    induction ops with
    | nil => intro st; exact .refl _ st
    | cons o rest ih =>
      intro st
      refine FrS.trans ?_ (ih _)
      cases o with
      | run render p =>
        exact (runS_ok c (getS_ok c n []) false _ p [] [] st (by simp [OpenS])).trans
          (.emit [] _ _ (fun w => ⟨none, rfl⟩) (by simp))
      | write i v => exact ⟨Nat.le_refl _, fun _ _ _ => rfl, [], by simp [stepS], .nil _, by simp⟩
  obtain ⟨L, e, s, w⟩ := (h ops (init c vals)).log
  have e : (stepsS c n ops (init c vals)).log = L := by rw [e]; rfl
  rw [e]
  exact ⟨s none, w⟩

/-- **The read that closes the cycle** (req derived.self-reference): on the server it throws the
  implementation-defined exception, in development mode as well as outside. A derived that is being
  evaluated has no value (`OpenS`, kept by `getS_ok`). -/
theorem server_read_on_stack (c : Cfg V X) (n : Nat) {stk : List Nat} {d : Nat} {st : St V X}
    (ho : OpenS stk st) (hs : d ∈ stk) : getS c n stk (.der d) st = (st, .error c.hostError, none) := by
  unfold getS
  simp [(ho d hs).1, (ho d hs).2, hs]

end SvelteReactivity.Pkg05DerivedEffects03
