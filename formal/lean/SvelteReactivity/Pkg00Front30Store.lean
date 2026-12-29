/-
  Annex D.1, package 00-front-30: the signals of a component, for any values (conformance.runtime.client).

  This is `SvelteSSR/Pkg00Front22Store.lean` with the values as a parameter (`Vals`). The differences:

  * a signal has a number, not a closed expression, so no equality of expressions is needed. What a derived computes is a
    program that the world has for its number (`Vals.der`);
  * an evaluation is a program that decides from the values what it reads next, so the deriveds that it brings up to date are not known
    in advance. `bring` has a bound on the depth and a list of the deriveds that are running; when the bound is reached, or a derived reads
    itself (derived.self-reference), `stuck` is set, and the theorems are about states where it is not set;
  * `Hist` has the evaluation that a derived ran (`Says`), not the value that a new evaluation would have. That a new evaluation
    gives an equal value is a property of the program and of the host, and is a theorem about each instance.

  * `ev_ok`: an evaluation gives what the program says for the values of the signals after it, and has recorded exactly its reads.
  * `bring_ok`: a derived is brought up to date, and nothing that was up to date changes.
  * `derived_current`: a derived that is up to date has the value (up to [[Equals]]) of an evaluation for the present values.
  * `hit_ok`: MarkReactions misses no reaction whose dependencies change (reactivity.inv.no-lost-updates).

  Clause references: sec-get, sec-internalset, sec-updatederived, sec-isdirty, sec-executederived, sec-setderivedvalue,
  sec-commitdependencies, sec-markreactions, sec-newversion.
-/
import SvelteReactivity.Pkg00Front30

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt (Prg)

variable {C : Type}

/-- Dependencies with the versions that were read (sec-reactivity-reactions, [[Deps]]). -/
abbrev Deps := List (Nat × Nat)

/-- The signals: what each holds, its version, and for a derived the dependencies of its last evaluation (none if it has not run);
    WriteVersion (sec-newversion); the deriveds that are running; and whether an evaluation could not be finished. The last three are about an exception that
    ended a check (step 4.a.i of sec-isdirty, derived.read.current). -/
structure Sto (C : Type) where
  val : Nat → C
  ver : Nat → Nat
  dd : Nat → Option Deps
  /-- The value of the derived was assigned (step 6 of sec-internalset), and its function has not run since. -/
  over : Nat → Bool
  now : Nat
  busy : List Nat
  stuck : Bool
  /-- The exception of a dependency that a check has just evaluated: what the read that asked for the check throws. -/
  fail : Option C := none
  /-- The present evaluation got such an exception, or read a derived that is `lost`. -/
  trip : Bool := false
  /-- The last evaluation of the derived, or the last check of it, was such an evaluation: its value can come from an exception that no evaluation gives now. -/
  lost : Nat → Bool := fun _ => false
  /-- An effect depends on the derived, itself or through deriveds (sec-reactivity-connection). The machine that has the effects says so; the values do not depend on it. -/
  conn : Nat → Bool := fun _ => false
  /-- No write has reached the derived since its last evaluation or check, so that it is clean if it is connected (sec-setderivedvalue; step 5 of sec-isdirty). This only
      matters for a derived that is `lost`: a check of another one finds no change. -/
  clean : Nat → Bool := fun _ => false

/-- The world. -/
def Sto.world (S : Sto C) : C := S.val 0

/-- A new world: no signal has a new version. -/
def Sto.move (S : Sto C) (w : C) : Sto C := { S with val := fun y => if y = 0 then w else S.val y }

/-- A new content and a new version (step 5 of sec-internalset). -/
def Sto.put (S : Sto C) (s : Nat) (v : C) : Sto C :=
  { S with val := fun y => if y = s then v else S.val y, ver := fun y => if y = s then S.now + 1 else S.ver y, now := S.now + 1 }

/-- Whether a change of `ws` reaches a signal through the dependencies of deriveds (sec-markreactions), at most `n` deep. At the bound the
    answer is yes: the reaction becomes `maybe-dirty`, and the check of its dependencies finds that nothing has changed. -/
def hit (S : Sto C) (ws : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, s => ws.contains s || (match S.dd s with
    | none => false
    | some ds => ds.any fun d => hit S ws n d.1)

/-- A write by a program: a new content that a program gave and no function (sec-assignderived; steps 5 and 6 of sec-internalset). -/
def Sto.asg (S : Sto C) (s : Nat) (v : C) : Sto C := { S.put s v with
    over := fun y => if y = s then true else S.over y
    clean := fun y => S.clean y && !hit S [s] 200 y }

/-- The state of a finished run: nothing was left out, and no exception of a check reached the run. -/
structure Sto.Done (S : Sto C) : Prop where
  stuck : S.stuck = false
  trip : S.trip = false

variable (K : Vals C)

/-- InternalSet (sec-internalset): an equal value is no change. The last component is whether the signal has a new version. -/
def Sto.set (S : Sto C) (s : Nat) (v : C) : Sto C × Bool := if K.same s (S.val s) v then (S, false) else (S.asg s v, true)

/-- The dependencies with the versions that they have at the end of the run (step 3 of sec-commitdependencies). -/
def ends (S : Sto C) (ds : Deps) : Deps := (ds.map fun d => (d.1, S.ver d.1)).eraseDups

/-- SetDerivedValue and CommitDependencies (sec-setderivedvalue, sec-commitdependencies): each dependency once. The value is no assigned one any more. -/
def commit (s : Nat) (r : Sto C × C × Deps) : Sto C :=
  let S := r.1
  let S' := if (S.dd s).isSome && K.same s (S.val s) r.2.1 then S else S.put s r.2.1
  { S' with
    dd := fun y => if y = s then some (ends S r.2.2) else S.dd y, over := fun y => if y = s then false else S.over y, lost := fun y => if y = s then S.trip else S.lost y
    clean := fun y => if y = s then true else S.clean y }

/-- What brings a signal up to date before it is read. -/
abbrev Br (C : Type) := Nat → Sto C → Sto C

/-- A read brings the signal up to date (sec-get, step 3.d): the state after it, and what the program gets. If the check of the signal ended with an exception,
    that is the exception, and the last component is true: the signal itself was not evaluated (derived.read.current). -/
def got (br : Br C) (s : Nat) (S : Sto C) : Sto C × C × Bool :=
  let S' := br s S
  match S'.fail with
  | some v => ({ S' with fail := none, trip := true }, v, true)
  | none => ({ S' with trip := S'.trip || S'.lost s }, S'.val s, false)

/-- Brings the derived up to date for an assignment (step 2 of sec-assignderived): a check that ends with an exception is made again, since the assignment needs
    the dependencies that an evaluation has. -/
def force (br : Br C) (s : Nat) : Nat → Sto C → Sto C
  | 0, S => { S with stuck := true }
  | n + 1, S => let S' := br s S; if S'.fail.isSome then force br s n { S' with fail := none } else S'

/-- The version of a signal whose read ended with the exception of a check: that of a later read in the run, or that at its end (step 3 of sec-commitdependencies). -/
def late (s : Nat) (S : Sto C) (ds : Deps) : Nat := (ds.lookup s).getD (S.ver s)

/-- The run of a program: the state, the result, the dependencies (sec-get, sec-adddependency), and the signals that it wrote. A derived
    is brought up to date before a program assigns it, so that its dependencies are those that end the assigned value (step 2 of sec-assignderived). -/
def ev {α : Type} (br : Br C) : Prg C α → Sto C → Sto C × α × Deps × List Nat
  | .ret a, S => (S, a, [], [])
  | .get s k, S =>
    let q := got br s S
    let r := ev br (k q.2.1) q.1
    (r.1, r.2.1, (s, if q.2.2 then late s r.1 r.2.2.1 else q.1.ver s) :: r.2.2.1, r.2.2.2)
  | .peek s k, S => if s = 0 then ev br (k (S.val 0)) S else let q := got br s S; ev br (k q.2.1) q.1
  | .set s v k, S =>
    if s = 0 then ev br k (S.move v) else
      let q := (force br s 1000 S).set K s v
      let r := ev br k q.1
      (r.1, r.2.1, r.2.2.1, if q.2 then s :: r.2.2.2 else r.2.2.2)

/-- Step 4 of IsDirty (sec-isdirty): the dependencies in order, each brought up to date, until one has another version. If a dependency is evaluated for this and ends
    with an exception that goes to the code that needs its value, or its own check ends with one, the check ends with it (`fail`). -/
def chk (br : Br C) : Deps → Sto C → Sto C × Bool
  | [], S => (S, false)
  | d :: ds, S =>
    let S' := br d.1 S
    if S'.fail.isSome then (S', false)
    else if S'.ver d.1 ≠ S.ver d.1 ∧ K.raises S'.world d.1 (S'.val d.1) = true then ({ S' with fail := some (S'.val d.1) }, false)
    else if S'.ver d.1 = d.2 then chk br ds { S' with trip := S'.trip || S'.lost d.1 }
    else (S', true)

/-- IsDirty (sec-isdirty) for a reaction with the dependencies `ds`: a write of a source marks the reactions that depend on it and are connected (`c`) as dirty, so for
    them the function runs at once (step 3); otherwise the dependencies are checked in order (step 4). -/
def chkQ (br : Br C) (c : Bool) (ds : Deps) (S : Sto C) : Sto C × Bool :=
  if c && ds.any fun d => (K.der S.world d.1).isNone && decide (S.ver d.1 ≠ d.2) then (S, true) else chk K br ds S

/-- UpdateDerived (sec-updatederived), at most `n` deriveds deep. A source is up to date. If the check ends with an exception, the function does not run. -/
def bring : Nat → Br C
  | 0, s, S => match K.der (S.val 0) s with
    | none => S
    | some _ => { S with stuck := true }
  | n + 1, s, S => match K.der (S.val 0) s with
    | none => S
    | some p =>
      -- step 1 of IsDirty: a connected derived that nothing has reached is clean, also if its value comes from an exception that the evaluation caught
      if S.lost s && (S.clean s && S.conn s) then S else
      if S.busy.contains s then { S with stuck := true } else
        let S0 := { S with busy := s :: S.busy, trip := false }
        let q := match S.dd s with
          | none => (S0, true)
          | some ds => chkQ K (bring n) (S.conn s) ds S0
        let S2 := if q.1.fail.isSome then q.1
          else if q.2 then (let r := ev K (bring n) p { q.1 with trip := false }; commit K s (r.1, r.2.1, r.2.2.1))
          else { q.1 with lost := fun y => if y = s then q.1.lost s || q.1.trip else q.1.lost y, clean := fun y => if y = s then true else q.1.clean y }
        { S2 with busy := S.busy, trip := S.trip }

/-! ## Up to date -/

variable {K}

/-- The signal exists and is up to date: a source, or a derived that has run and whose dependencies are up to date and have the versions
    that it read (sec-isdirty), and whose function got no exception of a check (`Sto.lost`). -/
inductive Fresh (K : Vals C) (S : Sto C) : Nat → Prop
  | src {s : Nat} : K.known S.world s → K.der S.world s = none → S.lost s = false → Fresh K S s
  | der {s : Nat} {p : Prg C C} {ds : Deps} : K.known S.world s → K.der S.world s = some p → S.dd s = some ds → S.lost s = false →
      (∀ d ∈ ds, S.ver d.1 = d.2) → (∀ d ∈ ds, Fresh K S d.1) → Fresh K S s

/-- A change of `w` invalidates `s` (sec-markreactions). -/
inductive Reach (S : Sto C) (w : Nat) : Nat → Prop
  | self : Reach S w w
  | der {s : Nat} {ds : Deps} {d : Nat × Nat} : S.dd s = some ds → d ∈ ds → Reach S w d.1 → Reach S w s

/-- A change of one of `ws` invalidates `s`. -/
def Hit (S : Sto C) (ws : List Nat) (s : Nat) : Prop := ∃ w ∈ ws, Reach S w s

/-- How evaluations of deriveds change the world. -/
def Vals.Next (K : Vals C) (a b : C) : Prop := K.later a b ∧ K.good b

/-- **The last evaluation of a derived** (sec-executederived) with the program `p`: from some world `c0`, for values `σ` of the signals, it
    read `ds`, gave a value that the signal holds up to [[Equals]] (if no program has assigned another one), and left the world `c1`. A signal that still has the version that was
    read holds the value of `σ`. -/
def Hist (K : Vals C) (S : Sto C) (p : Prg C C) (s : Nat) (ds : Deps) : Prop :=
  ∃ (σ : Nat → C) (c0 c1 x : C) (rs : Reads), Says K.At σ p c0 rs x c1 ∧ (∀ y, y ∈ rs.tracked ↔ y ∈ ds.map (·.1)) ∧ (S.over s = false → K.Near s (S.val s) x) ∧ K.good c0 ∧
    K.grow c1 S.world ∧ ∀ d ∈ ds, d.1 ≠ 0 ∧ K.known S.world d.1 ∧ d.2 ≤ S.ver d.1 ∧ (S.ver d.1 = d.2 → σ d.1 = S.val d.1)

/-- The state is one that the operations make. The last evaluation of a derived is one for values of the signals, unless an exception of a check reached it. -/
structure Wf (K : Vals C) (S : Sto C) : Prop where
  good : K.good S.world
  le : ∀ s, S.ver s ≤ S.now
  der : ∀ s ds, S.dd s = some ds → s ≠ 0 ∧ K.known S.world s ∧ ∃ p, K.der S.world s = some p ∧ (∀ d ∈ ds, K.known S.world d.1 ∧ d.2 ≤ S.ver d.1) ∧
    (S.lost s = false → Hist K S p s ds)

/-- Later states: versions grow, a version stands for one value, and the world grows. -/
structure Grow (K : Vals C) (S S' : Sto C) : Prop where
  ver : ∀ s, S.ver s ≤ S'.ver s
  val : ∀ s, s ≠ 0 → S'.ver s = S.ver s → S'.val s = S.val s
  now : S.now ≤ S'.now
  world : K.grow S.world S'.world

theorem Grow.refl (S : Sto C) : Grow K S S := ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, K.grow_refl _⟩

theorem Grow.trans {S S1 S2 : Sto C} (h : Grow K S S1) (k : Grow K S1 S2) : Grow K S S2 :=
  ⟨fun s => Nat.le_trans (h.ver s) (k.ver s), fun s h0 e => by
    have a := h.ver s; have b := k.ver s
    rw [k.val s h0 (by omega), h.val s h0 (by omega)], Nat.le_trans h.now k.now, K.grow_trans h.world k.world⟩

theorem Hist.grow {S S' : Sto C} {p : Prg C C} {s : Nat} {ds : Deps} (h : Hist K S p s ds) (g : Grow K S S') (hv : S'.val s = S.val s) (ho : S'.over s = S.over s) :
    Hist K S' p s ds := by
  obtain ⟨σ, c0, c1, x, rs, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨σ, c0, c1, x, rs, h1, h2, by rw [hv, ho]; exact h3, h4, K.grow_trans h5 g.world, fun d hd => ?_⟩
  obtain ⟨a, b, c, e⟩ := h6 d hd
  have := g.ver d.1
  exact ⟨a, K.known_grow g.world b, by omega, fun hq => by rw [g.val _ a (by omega)]; exact e (by omega)⟩

/-- An operation that writes the signals `ws` and evaluates deriveds: what is up to date and not reached by `ws` stays as it is. -/
structure Step (K : Vals C) (ws : List Nat) (S S' : Sto C) : Prop where
  grow : Grow K S S'
  keep : ∀ s, Fresh K S s → ¬ Hit S ws s → S'.ver s = S.ver s ∧ S'.dd s = S.dd s ∧ Fresh K S' s
  wf : Wf K S → Wf K S'

theorem Step.refl (S : Sto C) : Step K [] S S := ⟨.refl S, fun _ h _ => ⟨rfl, rfl, h⟩, id⟩

theorem Fresh.lost {S : Sto C} {s : Nat} (h : Fresh K S s) : S.lost s = false := by cases h <;> assumption

theorem Fresh.known {S : Sto C} {s : Nat} (h : Fresh K S s) : K.known S.world s := by cases h <;> assumption

theorem Fresh.deps {S : Sto C} (hw : Wf K S) {s : Nat} {ds : Deps} (h : Fresh K S s) (hd : S.dd s = some ds) :
    ∀ d ∈ ds, S.ver d.1 = d.2 ∧ Fresh K S d.1 := by
  cases h with
  | src _ h _ => obtain ⟨-, -, p, hp, -⟩ := hw.der s ds hd; rw [h] at hp; cases hp
  | der _ _ h1 _ h2 h3 => rw [hd] at h1; cases h1; exact fun d hd => ⟨h2 d hd, h3 d hd⟩

/-- What reaches an untouched signal after the operation reached it before. -/
theorem Step.reach {ws : List Nat} {S S' : Sto C} (hw : Wf K S) (h : Step K ws S S') {w : Nat} : ∀ {s : Nat}, Reach S' w s → Fresh K S s →
    ¬ Hit S ws s → Reach S w s := by
  intro s hr
  induction hr with
  | self => exact fun _ _ => .self
  | der hd hm _ ih =>
    intro hf hn
    rw [(h.keep _ hf hn).2.1] at hd
    exact .der hd hm (ih (hf.deps hw hd _ hm).2 fun ⟨w', hw', hr'⟩ => hn ⟨w', hw', .der hd hm hr'⟩)

theorem Step.trans {w1 w2 : List Nat} {S S1 S2 : Sto C} (hw : Wf K S) (h : Step K w1 S S1) (k : Step K w2 S1 S2) : Step K (w1 ++ w2) S S2 := by
  refine ⟨h.grow.trans k.grow, fun c hf hn => ?_, fun hw => k.wf (h.wf hw)⟩
  have hn1 : ¬ Hit S w1 c := fun ⟨w, hw, hr⟩ => hn ⟨w, List.mem_append_left _ hw, hr⟩
  obtain ⟨a1, a2, a3⟩ := h.keep c hf hn1
  have hn2 : ¬ Hit S1 w2 c := fun ⟨w, hm, hr⟩ => hn ⟨w, List.mem_append_right _ hm, h.reach hw hr hf hn1⟩
  obtain ⟨b1, b2, b3⟩ := k.keep c a3 hn2
  exact ⟨b1.trans a1, b2.trans a2, b3⟩

theorem no_hit (S : Sto C) (s : Nat) : ¬ Hit S [] s := fun ⟨_, h, _⟩ => by cases h

/-- An evaluation keeps what is up to date. -/
theorem Step.same {S S' : Sto C} (h : Step K [] S S') {s : Nat} (hf : Fresh K S s) :
    S'.ver s = S.ver s ∧ (s ≠ 0 → S'.val s = S.val s) ∧ S'.dd s = S.dd s ∧ Fresh K S' s := by
  obtain ⟨h1, h2, h3⟩ := h.keep s hf (no_hit S s)
  exact ⟨h1, fun h0 => h.grow.val s h0 h1, h2, h3⟩

/-! ## Changes of the world, and writes -/

/-- What is up to date in a state is so in one with the same versions, dependencies and definitions. -/
theorem Fresh.move {S S' : Sto C} (hg : K.grow S.world S'.world) (hv : ∀ s, S'.ver s = S.ver s) (hd : ∀ s, S'.dd s = S.dd s) (hl : ∀ s, S'.lost s = S.lost s) {s : Nat}
    (h : Fresh K S s) : Fresh K S' s := by
  induction h with
  | src hk hn h0 => exact .src (K.known_grow hg hk) (by rw [K.der_grow hg hk]; exact hn) (by rw [hl]; exact h0)
  | der hk hn h1 h0 h2 _ ih =>
    exact .der (K.known_grow hg hk) (by rw [K.der_grow hg hk]; exact hn) (by rw [hd]; exact h1) (by rw [hl]; exact h0) (fun d hm => by rw [hv]; exact h2 d hm) ih

theorem Wf.move' {S S' : Sto C} (hw : Wf K S) (hg : Grow K S S') (hw' : K.good S'.world) (hl : ∀ s, S'.ver s ≤ S'.now) (hd : ∀ s, S'.dd s = S.dd s)
    (ho : ∀ s, S'.over s = S.over s) (hs : ∀ s, S'.lost s = S.lost s) (hv : ∀ s ds, S.dd s = some ds → S'.val s = S.val s) : Wf K S' := by
  refine ⟨hw', hl, fun s ds h => ?_⟩
  rw [hd] at h
  obtain ⟨h0, hk, p, hp, hq, hh⟩ := hw.der s ds h
  exact ⟨h0, K.known_grow hg.world hk, p, by rw [K.der_grow hg.world hk]; exact hp, fun d hm => ⟨K.known_grow hg.world (hq d hm).1, Nat.le_trans (hq d hm).2 (hg.ver d.1)⟩,
    fun e => (hh (by rw [← hs]; exact e)).grow hg (hv s ds h) (ho s)⟩

theorem move_step {S : Sto C} {w : C} (hg : K.grow S.world w) (hw : K.good w) : Step K [] S (S.move w) := by
  have g : Grow K S (S.move w) := ⟨fun _ => Nat.le_refl _, fun s h0 _ => by simp [Sto.move, h0], Nat.le_refl _, by simpa [Sto.move, Sto.world] using hg⟩
  exact ⟨g, fun s hf _ => ⟨rfl, rfl, hf.move g.world (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩, fun h => h.move' g (by simpa [Sto.move, Sto.world] using hw) h.le (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun s ds hd => by simp [Sto.move, (h.der s ds hd).1]⟩

/-- The marks of the running evaluations are no part of the signals. -/
theorem flags_step (S : Sto C) (b : List Nat) (u : Bool) (f : Option C) (t : Bool) : Step K [] S { S with busy := b, stuck := u, fail := f, trip := t } := by
  have g : Grow K S { S with busy := b, stuck := u, fail := f, trip := t } := ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, K.grow_refl _⟩
  exact ⟨g, fun s hf _ => ⟨rfl, rfl, hf.move g.world (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩, fun h => h.move' g h.good h.le (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ _ => rfl⟩

theorem put_grow {S : Sto C} (hw : ∀ s, S.ver s ≤ S.now) {s : Nat} (h0 : s ≠ 0) (v : C) : Grow K S (S.put s v) := by
  refine ⟨fun y => ?_, fun y _ h => ?_, Nat.le_succ _, ?_⟩
  · have := hw y; simp only [Sto.put]; split <;> omega
  · have := hw y
    simp only [Sto.put] at h ⊢
    split at h
    · omega
    · rename_i hy; simp [hy]
  · simp only [Sto.put, Sto.world, h0.symm, ite_false]; exact K.grow_refl _

/-- A write changes only what depends on the signal (sec-internalset, sec-markreactions). The signal is a source, or a derived that is up to date. -/
theorem put_step {S : Sto C} (hw : Wf K S) {s : Nat} (h0 : s ≠ 0) (v : C) : Step K [s] S (S.asg s v) := by
  have hg : Grow K S (S.asg s v) := have g := put_grow (K := K) hw.le h0 v; ⟨g.ver, g.val, g.now, g.world⟩
  have hwd : (S.asg s v).world = S.world := by simp [Sto.asg, Sto.put, Sto.world, h0.symm]
  refine ⟨hg, fun y hf => ?_, fun _ => ⟨by rw [hwd]; exact hw.good, fun y => ?_, fun y ds hd => ?_⟩⟩
  · induction hf with
    | @src y hk hn hl =>
      intro hh
      have hy : y ≠ s := fun e => hh ⟨s, List.mem_singleton_self _, e ▸ .self⟩
      exact ⟨by simp [Sto.asg, Sto.put, hy], rfl, .src (by rw [hwd]; exact hk) (by rw [hwd]; exact hn) hl⟩
    | @der y p ds hk hn hd hl h1 h2 ih =>
      intro hh
      have hy : y ≠ s := fun e => hh ⟨s, List.mem_singleton_self _, e ▸ .self⟩
      have hn' : ∀ d ∈ ds, ¬ Hit S [s] d.1 := fun d hm ⟨w, hw, hr⟩ => hh ⟨w, hw, .der hd hm hr⟩
      exact ⟨by simp [Sto.asg, Sto.put, hy], rfl, .der (by rw [hwd]; exact hk) (by rw [hwd]; exact hn) hd hl (fun d hm => (ih d hm (hn' d hm)).1.trans (h1 d hm))
        fun d hm => (ih d hm (hn' d hm)).2.2⟩
  · have := hw.le y; simp only [Sto.asg, Sto.put]; split <;> omega
  · obtain ⟨g0, hk, p, hp, hq, hh⟩ := hw.der y ds hd
    refine ⟨g0, by rw [hwd]; exact hk, p, by rw [hwd]; exact hp, fun d hm => ⟨by rw [hwd]; exact (hq d hm).1, Nat.le_trans (hq d hm).2 (hg.ver d.1)⟩, fun hl => ?_⟩
    have hh := hh hl
    by_cases hy : y = s
    · -- the assigned value is not that of the function
      subst hy
      obtain ⟨σ, c0, c1, x, rs, h1, h2, -, h4, h5, h6⟩ := hh
      refine ⟨σ, c0, c1, x, rs, h1, h2, fun e => ?_, h4, by rw [hwd]; exact h5, fun d hm => ?_⟩
      · simp [Sto.asg] at e
      · obtain ⟨a, b, c, e⟩ := h6 d hm
        have := hg.ver d.1
        exact ⟨a, by rw [hwd]; exact b, by omega, fun hq => by rw [hg.val _ a (by omega)]; exact e (by omega)⟩
    · exact hh.grow hg (by simp [Sto.asg, Sto.put, hy]) (by simp [Sto.asg, hy])

theorem set_step {S : Sto C} (hw : Wf K S) {s : Nat} (h0 : s ≠ 0) (v : C) : Step K (if (S.set K s v).2 then [s] else []) S (S.set K s v).1 := by
  unfold Sto.set
  split
  · exact .refl S
  · exact put_step hw h0 v

theorem set_flags (S : Sto C) (s : Nat) (v : C) : (S.set K s v).1.stuck = S.stuck ∧ (S.set K s v).1.busy = S.busy ∧ (S.set K s v).1.fail = S.fail ∧ (S.set K s v).1.trip = S.trip := by
  unfold Sto.set; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Evaluations -/

/-- What an evaluation that was finished does to the state: nothing that was up to date changes, no running derived is touched, and the
    objects that existed stay as they are. -/
structure Ev (K : Vals C) (S S' : Sto C) : Prop where
  step : Step K [] S S'
  busy : S'.busy = S.busy
  kept : ∀ s ∈ S.busy, S'.dd s = S.dd s ∧ S'.ver s = S.ver s ∧ S'.lost s = S.lost s
  fine : S.stuck = false

theorem Ev.trans {S S1 S2 : Sto C} (hw : Wf K S) (h : Ev K S S1) (k : Ev K S1 S2) : Ev K S S2 :=
  ⟨h.step.trans hw k.step, k.busy.trans h.busy, fun s hs => by
    obtain ⟨a, b, e⟩ := k.kept s (by rw [h.busy]; exact hs); obtain ⟨c, d, f⟩ := h.kept s hs; exact ⟨a.trans c, b.trans d, e.trans f⟩, h.fine⟩

theorem Ev.flags {S S1 : Sto C} (hw : Wf K S) (h : Ev K S S1) (f : Option C) (t : Bool) : Ev K S { S1 with fail := f, trip := t } :=
  ⟨h.step.trans hw (flags_step S1 S1.busy S1.stuck f t), h.busy, h.kept, h.fine⟩

theorem Ev.refl {S : Sto C} (h : S.stuck = false) : Ev K S S := ⟨.refl S, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, h⟩

theorem at_trans {s : Nat} {a b c : C} (hk : K.known a s) (h : K.At s a b) (k : K.At s b c) : K.At s a c :=
  ⟨K.later_trans h.1 k.1, k.2.1, fun e => (k.2.2 (by rw [K.der_grow (K.later_grow h.1) hk]; exact e)).trans (h.2.2 e)⟩

/-- What brings a signal up to date does so, if it finishes: with an exception, or with the signal up to date, unless its function got an exception of a check. A signal
    that is up to date has no exception. -/
structure BrOk (K : Vals C) (br : Br C) : Prop where
  stick : ∀ s S, S.stuck = true → (br s S).stuck = true
  trip : ∀ s S, (br s S).trip = S.trip
  ok : ∀ s S, Wf K S → K.known S.world s → S.fail = none → (br s S).stuck = false → Ev K S (br s S) ∧ K.At s S.world (br s S).world ∧
    ((br s S).fail = none → (br s S).lost s = false → Fresh K (br s S) s)
  calm : ∀ s S, Wf K S → Fresh K S s → S.fail = none → (br s S).stuck = false → (br s S).fail = none

theorem not_true {b : Bool} (h : b = true → False) : b = false := by cases b; rfl; exact (h rfl).elim

theorem got_stuck {br : Br C} (hb : BrOk K br) {s : Nat} {S : Sto C} (h : S.stuck = true) : (got br s S).1.stuck = true := by
  unfold got; dsimp only; split <;> exact hb.stick s S h

theorem got_trip {br : Br C} (hb : BrOk K br) {s : Nat} {S : Sto C} (h : S.trip = true) : (got br s S).1.trip = true := by
  unfold got; dsimp only; split
  · rfl
  · show ((br s S).trip || _) = true
    rw [hb.trip, h]; rfl

/-- **What a read gives** (sec-get): the content of the signal, which is up to date; if not, the run is marked (`trip`). -/
theorem got_ok {br : Br C} (hb : BrOk K br) {s : Nat} {S : Sto C} (hw : Wf K S) (hk : K.known S.world s) (hf : S.fail = none) (hs : (got br s S).1.stuck = false) :
    Ev K S (got br s S).1 ∧ K.At s S.world (got br s S).1.world ∧ (got br s S).1.fail = none ∧
      ((got br s S).1.trip = false → S.trip = false ∧ (got br s S).2.1 = (got br s S).1.val s ∧ (got br s S).2.2 = false ∧ Fresh K (got br s S).1 s) := by
  unfold got at hs ⊢
  dsimp only at hs ⊢
  split at hs <;> rename_i h
  · obtain ⟨a1, a2, -⟩ := hb.ok s S hw hk hf hs
    exact ⟨a1.flags hw _ _, a2, rfl, fun e => by cases e⟩
  · obtain ⟨a1, a2, a3⟩ := hb.ok s S hw hk hf hs
    refine ⟨a1.flags hw _ _, a2, h, fun e => ?_⟩
    obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp (show ((br s S).trip || (br s S).lost s) = false from e)
    exact ⟨(hb.trip s S).symm.trans e1, rfl, rfl, ((flags_step _ (br s S).busy (br s S).stuck _ _).same (a3 h e2)).2.2.2⟩

theorem force_stuck {br : Br C} (hb : BrOk K br) {s : Nat} : ∀ {n : Nat} {S : Sto C}, S.stuck = true → (force br s n S).stuck = true
  | 0, _, _ => rfl
  | n + 1, S, h => by
    simp only [force]
    split
    · exact force_stuck hb (n := n) (S := { br s S with fail := none }) (hb.stick s S h)
    · exact hb.stick s S h

theorem force_trip {br : Br C} (hb : BrOk K br) {s : Nat} : ∀ {n : Nat} {S : Sto C}, (force br s n S).trip = S.trip
  | 0, _ => rfl
  | n + 1, S => by
    simp only [force]
    split
    · exact (force_trip hb (n := n) (S := { br s S with fail := none })).trans (hb.trip s S)
    · exact hb.trip s S

/-- **An assignment to a derived finds it up to date** (step 2 of sec-assignderived), whatever its checks threw. -/
theorem force_ok {br : Br C} (hb : BrOk K br) {s : Nat} : ∀ {n : Nat} {S : Sto C}, Wf K S → K.known S.world s → S.fail = none → (force br s n S).stuck = false →
    Ev K S (force br s n S) ∧ K.At s S.world (force br s n S).world ∧ (force br s n S).fail = none ∧ ((force br s n S).lost s = false → Fresh K (force br s n S) s)
  | 0, _, _, _, _, hs => by cases hs
  | n + 1, S, hw, hk, hf, hs => by
    simp only [force] at hs ⊢
    split at hs <;> rename_i h
    · rw [ite_eq_left h]
      have h1 : (br s S).stuck = false := not_true fun e => by rw [force_stuck hb (n := n) (S := { br s S with fail := none }) e] at hs; cases hs
      obtain ⟨a1, a2, -⟩ := hb.ok s S hw hk hf h1
      have a1' := a1.flags hw none (br s S).trip
      obtain ⟨b1, b2, b3⟩ := force_ok hb (n := n) (S := { br s S with fail := none }) (a1'.step.wf hw) (K.known_grow a1.step.grow.world hk) rfl hs
      exact ⟨a1'.trans hw b1, at_trans hk a2 b2, b3⟩
    · rw [ite_eq_right h]
      have h : (br s S).fail = none := by simpa using h
      obtain ⟨a1, a2, a3⟩ := hb.ok s S hw hk hf hs
      exact ⟨a1, a2, h, a3 h⟩

theorem ev_stuck {α : Type} {br : Br C} (hb : BrOk K br) : ∀ {p : Prg C α} {S : Sto C}, S.stuck = true → (ev K br p S).1.stuck = true
  | .ret _, _, h => h
  | .get s k, S, h => ev_stuck hb (p := k _) (got_stuck hb h)
  | .peek s k, S, h => by
    simp only [ev]
    split
    · exact ev_stuck hb (p := k _) h
    · exact ev_stuck hb (p := k _) (got_stuck hb h)
  | .set s v k, S, h => by
    simp only [ev]
    split
    · exact ev_stuck hb (p := k) h
    · exact ev_stuck hb (p := k) ((set_flags _ s v).1.trans (force_stuck hb h))

/-- The mark of a run stays. -/
theorem ev_trip {α : Type} {br : Br C} (hb : BrOk K br) : ∀ {p : Prg C α} {S : Sto C}, S.trip = true → (ev K br p S).1.trip = true
  | .ret _, _, h => h
  | .get s k, S, h => ev_trip hb (p := k _) (got_trip hb h)
  | .peek s k, S, h => by
    simp only [ev]
    split
    · exact ev_trip hb (p := k _) h
    · exact ev_trip hb (p := k _) (got_trip hb h)
  | .set s v k, S, h => by
    simp only [ev]
    split
    · exact ev_trip hb (p := k) h
    · exact ev_trip hb (p := k) ((set_flags _ s v).2.2.2.trans ((force_trip hb).trans h))

/-- The dependencies are up to date and have the versions that were read. -/
def Held (K : Vals C) (S : Sto C) (ds : Deps) : Prop := ∀ d ∈ ds, S.ver d.1 = d.2 ∧ Fresh K S d.1

theorem Held.step {S S' : Sto C} {ds : Deps} (h : Held K S ds) (k : Step K [] S S') : Held K S' ds := fun d hd => by
  obtain ⟨h1, h2⟩ := h d hd
  obtain ⟨g1, -, -, g3⟩ := k.same h2
  exact ⟨g1.trans h1, g3⟩

/-- What every run of a program leaves, also one that got the exception of a check. -/
structure EvLe {α : Type} (K : Vals C) (c0 : C) (S : Sto C) (r : Sto C × α × Deps × List Nat) : Prop where
  ev : Ev K S r.1
  next : K.Next c0 r.1.world
  fail : r.1.fail = none
  known : ∀ d ∈ r.2.2.1, K.known r.1.world d.1 ∧ d.2 ≤ r.1.ver d.1
  writes : r.2.2.2 = []

theorem late_le {s : Nat} {S : Sto C} : ∀ {ds : Deps}, (∀ d ∈ ds, d.2 ≤ S.ver d.1) → late s S ds ≤ S.ver s
  | [], _ => Nat.le_refl _
  | (x, v) :: ds, h => by
    unfold late
    rw [List.lookup_cons]
    split
    · rename_i e; rw [eq_of_beq e]; exact h _ List.mem_cons_self
    · exact late_le fun d hd => h d (List.mem_cons_of_mem _ hd)

/-- **An evaluation only evaluates**, whatever exceptions it gets (sec-get, sec-updatereaction). -/
theorem ev_le {α : Type} {br : Br C} (hb : BrOk K br) {c0 : C} : ∀ {p : Prg C α} {S : Sto C}, Calm K.toWorlds c0 S.world p → Wf K S → S.fail = none →
    (ev K br p S).1.stuck = false → EvLe K c0 S (ev K br p S)
  | .ret a, S, hc, _, hf, hs => ⟨.refl hs, hc, hf, by simp [ev], rfl⟩
  | .get s k, S, hc, hw, hf, hs => by
    obtain ⟨h0, hk, hc⟩ := hc
    simp only [ev] at hs ⊢
    have h1 : (got br s S).1.stuck = false := not_true fun e => by rw [ev_stuck hb e] at hs; cases hs
    obtain ⟨a1, a2, a3, -⟩ := got_ok hb hw hk hf h1
    have ih := ev_le hb (p := k (got br s S).2.1) (hc _ _ a2) (a1.step.wf hw) a3 hs
    have hv := ih.ev.step.grow.ver s
    refine ⟨a1.trans hw ih.ev, ih.next, ih.fail, fun d hd => ?_, ih.writes⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨K.known_grow (K.grow_trans a1.step.grow.world ih.ev.step.grow.world) hk, ?_⟩
      dsimp only
      split
      · exact late_le fun d hd => (ih.known d hd).2
      · exact hv
    · exact ih.known d hd
  | .peek s k, S, hc, hw, hf, hs => by
    by_cases h0 : s = 0
    · subst h0
      simp only [ev, ite_true] at hs ⊢
      exact ev_le hb (p := k (S.val 0)) (hc.1 rfl) hw hf hs
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      have h1 : (got br s S).1.stuck = false := not_true fun e => by rw [ev_stuck hb e] at hs; cases hs
      obtain ⟨a1, a2, a3, -⟩ := got_ok hb hw hk hf h1
      have ih := ev_le hb (p := k (got br s S).2.1) (hc _ _ a2) (a1.step.wf hw) a3 hs
      exact ⟨a1.trans hw ih.ev, ih.next, ih.fail, ih.known, ih.writes⟩
  | .set s v k, S, hc, hw, hf, hs => by
    obtain ⟨rfl, hg, hv, -, hc⟩ := hc
    simp only [ev, ite_true] at hs ⊢
    have hm := move_step (S := S) hg hv
    have ih := ev_le hb (p := k) (S := S.move v) (by simpa [Sto.move, Sto.world] using hc) (hm.wf hw) hf hs
    exact ⟨Ev.trans hw ⟨hm, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, ih.ev.fine⟩ ih.ev, ih.next, ih.fail, ih.known, ih.writes⟩

/-- What the run of a program gives, if no exception of a check reached it. -/
structure EvOk {α : Type} (K : Vals C) (p : Prg C α) (c0 : C) (S : Sto C) (r : Sto C × α × Deps × List Nat) : Prop where
  ev : Ev K S r.1
  next : K.Next c0 r.1.world
  held : Held K r.1 r.2.2.1
  known : ∀ d ∈ r.2.2.1, d.1 ≠ 0
  says : ∃ rs, Says K.At r.1.val p S.world rs r.2.1 r.1.world ∧ rs.tracked = r.2.2.1.map (·.1)
  writes : r.2.2.2 = []

/-- **An evaluation reads exactly what it records, and gives the value for the present signals** (sec-get, sec-updatereaction). For every
    program that only evaluates (`Calm`): if the run finishes and no exception of a check reached it, then for the values that the signals have at its end the program says the same
    result and the same reads; the tracked reads are the dependencies, in order; each of them is up to date and has the recorded version. -/
theorem ev_ok {α : Type} {br : Br C} (hb : BrOk K br) {c0 : C} : ∀ {p : Prg C α} {S : Sto C}, Calm K.toWorlds c0 S.world p → Wf K S → S.fail = none →
    (ev K br p S).1.Done → EvOk K p c0 S (ev K br p S)
  | .ret a, S, hc, _, _, hs => ⟨.refl hs.1, hc, by simp [ev, Held], by simp [ev], ⟨[], .ret a _, rfl⟩, rfl⟩
  | .get s k, S, hc, hw, hf, hs => by
    obtain ⟨h0, hk, hc⟩ := hc
    simp only [ev] at hs ⊢
    -- the signal is brought up to date; that did not set `stuck` or `trip`, since these stay set
    have h1 : (got br s S).1.stuck = false := not_true fun e => by have := hs.1; rw [ev_stuck hb e] at this; cases this
    have h2 : (got br s S).1.trip = false := not_true fun e => by have := hs.2; rw [ev_trip hb e] at this; cases this
    obtain ⟨a1, a2, a3, a4⟩ := got_ok hb hw hk hf h1
    obtain ⟨-, a5, a6, a7⟩ := a4 h2
    have ih := ev_ok hb (p := k (got br s S).2.1) (hc _ _ a2) (a1.step.wf hw) a3 hs
    generalize ev K br (k (got br s S).2.1) (got br s S).1 = r at ih
    obtain ⟨b1, b2, b3, b4⟩ := ih.ev.step.same a7
    refine ⟨a1.trans hw ih.ev, ih.next, fun d hd => ?_, fun d hd => ?_, ?_, ih.writes⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · simp only [a6, Bool.false_eq_true, ite_false]; exact ⟨b1, b4⟩
      · exact ih.held d hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact h0
      · exact ih.known d hd
    · obtain ⟨rs, e1, e2⟩ := ih.says
      exact ⟨_, .get h0 a2 (by rw [b2 h0, ← a5]; exact e1), by simp only [Reads.tracked] at e2 ⊢; simp [e2]⟩
  | .peek s k, S, hc, hw, hf, hs => by
    by_cases h0 : s = 0
    · subst h0
      simp only [ev, ite_true] at hs ⊢
      have ih := ev_ok hb (p := k (S.val 0)) (hc.1 rfl) hw hf hs
      obtain ⟨rs, e1, e2⟩ := ih.says
      exact ⟨ih.ev, ih.next, ih.held, ih.known, ⟨rs, .world e1, e2⟩, ih.writes⟩
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      have h1 : (got br s S).1.stuck = false := not_true fun e => by have := hs.1; rw [ev_stuck hb e] at this; cases this
      have h2 : (got br s S).1.trip = false := not_true fun e => by have := hs.2; rw [ev_trip hb e] at this; cases this
      obtain ⟨a1, a2, a3, a4⟩ := got_ok hb hw hk hf h1
      obtain ⟨-, a5, a6, a7⟩ := a4 h2
      have ih := ev_ok hb (p := k (got br s S).2.1) (hc _ _ a2) (a1.step.wf hw) a3 hs
      generalize ev K br (k (got br s S).2.1) (got br s S).1 = r at ih
      obtain ⟨b1, b2, b3, b4⟩ := ih.ev.step.same a7
      obtain ⟨rs, e1, e2⟩ := ih.says
      exact ⟨a1.trans hw ih.ev, ih.next, ih.held, ih.known, ⟨_, .look h0 a2 (by rw [b2 h0, ← a5]; exact e1), by simp only [Reads.tracked] at e2 ⊢; simp [e2]⟩, ih.writes⟩
  | .set s v k, S, hc, hw, hf, hs => by
    obtain ⟨rfl, hg, hv, -, hc⟩ := hc
    simp only [ev, ite_true] at hs ⊢
    have hm := move_step (S := S) hg hv
    have ih := ev_ok hb (p := k) (S := S.move v) (by simpa [Sto.move, Sto.world] using hc) (hm.wf hw) hf hs
    obtain ⟨rs, e1, e2⟩ := ih.says
    exact ⟨Ev.trans hw ⟨hm, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, ih.ev.fine⟩ ih.ev, ih.next, ih.held, ih.known, ⟨rs, .put (by simpa [Sto.move, Sto.world] using e1), e2⟩, ih.writes⟩

theorem chk_stuck {br : Br C} (hb : BrOk K br) : ∀ (ds : Deps) {S : Sto C}, S.stuck = true → (chk K br ds S).1.stuck = true
  | [], _, h => h
  | d :: ds, S, h => by
    simp only [chk]
    split
    · exact hb.stick _ _ h
    · split
      · exact hb.stick _ _ h
      · split
        · exact chk_stuck hb ds (S := { br d.1 S with trip := _ }) (hb.stick _ _ h)
        · exact hb.stick _ _ h

theorem chk_trip {br : Br C} (hb : BrOk K br) : ∀ (ds : Deps) {S : Sto C}, S.trip = true → (chk K br ds S).1.trip = true
  | [], _, h => h
  | d :: ds, S, h => by
    have hd : (br d.1 S).trip = true := (hb.trip _ _).trans h
    simp only [chk]
    split
    · exact hd
    · split
      · exact hd
      · split
        · exact chk_trip hb ds (S := { br d.1 S with trip := _ }) (by simp [hd])
        · exact hd

/-- What the check of dependencies gives (step 4 of sec-isdirty). If it ends without an exception and finds no change, the dependencies are up to date, unless one of
    them is lost; and if they are up to date, that is what it finds. -/
theorem chk_ok {br : Br C} (hb : BrOk K br) : ∀ {ds : Deps} {S : Sto C}, Wf K S → (∀ d ∈ ds, K.known S.world d.1) → S.fail = none → (chk K br ds S).1.stuck = false →
    Ev K S (chk K br ds S).1 ∧ K.Next S.world (chk K br ds S).1.world ∧
      ((chk K br ds S).1.fail = none → (chk K br ds S).2 = false → (chk K br ds S).1.trip = false → Held K (chk K br ds S).1 ds) ∧
      ((chk K br ds S).2 = true → (chk K br ds S).1.fail = none ∧ ∃ d ∈ ds, (chk K br ds S).1.ver d.1 ≠ d.2) ∧
      (Held K S ds → (chk K br ds S).1.fail = none ∧ (chk K br ds S).2 = false ∧ (chk K br ds S).1.trip = S.trip)
  | [], S, hw, _, hf, hs => ⟨.refl hs, ⟨K.later_refl _, hw.good⟩, fun _ _ _ _ h => (by cases h), by simp [chk], fun _ => ⟨hf, rfl, rfl⟩⟩
  | d :: ds, S, hw, hk, hf, hs => by
    have hkd := hk d List.mem_cons_self
    simp only [chk] at hs ⊢
    have h1 : (br d.1 S).stuck = false := not_true fun e => by
      split at hs
      · rw [e] at hs; cases hs
      · split at hs
        · rw [show (br d.1 S).stuck = false from hs] at e; cases e
        · split at hs
          · rw [chk_stuck hb ds (S := { br d.1 S with trip := (br d.1 S).trip || (br d.1 S).lost d.1 }) e] at hs; cases hs
          · rw [e] at hs; cases hs
    obtain ⟨a1, a2, a3⟩ := hb.ok d.1 S hw hkd hf h1
    -- a dependency that is up to date has no exception and keeps its version
    have hup : Held K S (d :: ds) → (br d.1 S).fail = none ∧ (br d.1 S).ver d.1 = S.ver d.1 ∧ (br d.1 S).ver d.1 = d.2 ∧ (br d.1 S).lost d.1 = false := fun h => by
      obtain ⟨e1, e2⟩ := h d List.mem_cons_self
      obtain ⟨g1, -, -, g4⟩ := a1.step.same e2
      exact ⟨hb.calm d.1 S hw e2 hf h1, g1, g1.trans e1, g4.lost⟩
    split
    · rename_i hfa
      refine ⟨a1, ⟨a2.1, a2.2.1⟩, fun h => (by rw [h] at hfa; cases hfa), fun h => (by cases h), fun h => ?_⟩
      rw [(hup h).1] at hfa; cases hfa
    · rename_i hfa
      have hfa : (br d.1 S).fail = none := by simpa using hfa
      rw [ite_eq_right (by rw [hfa]; exact Bool.false_ne_true)] at hs
      split
      · rename_i hr
        exact ⟨a1.flags hw _ (br d.1 S).trip, ⟨a2.1, a2.2.1⟩, fun h => (by cases h), fun h => (by cases h), fun h => absurd (hup h).2.1 hr.1⟩
      · rename_i hr
        rw [ite_eq_right hr] at hs
        split
        · rename_i hv
          rw [ite_eq_left hv] at hs
          have a1' := a1.flags hw (br d.1 S).fail ((br d.1 S).trip || (br d.1 S).lost d.1)
          obtain ⟨b1, b2, b3, b4, b5⟩ := chk_ok hb (S := { br d.1 S with trip := (br d.1 S).trip || (br d.1 S).lost d.1 }) (a1'.step.wf hw)
            (fun x hx => K.known_grow a1.step.grow.world (hk x (List.mem_cons_of_mem _ hx))) hfa hs
          refine ⟨a1'.trans hw b1, ⟨K.later_trans a2.1 b2.1, b2.2⟩, fun h1 h2 h3 x hx => ?_, fun ht => ?_, fun h => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · have h4 : ((br x.1 S).trip || (br x.1 S).lost x.1) = false := not_true fun e => by
                rw [chk_trip hb ds (S := { br x.1 S with trip := (br x.1 S).trip || (br x.1 S).lost x.1 }) e] at h3; cases h3
              have h5 := a3 hfa (Bool.or_eq_false_iff.mp h4).2
              obtain ⟨c1, -, -, c4⟩ := b1.step.same (((flags_step _ (br x.1 S).busy (br x.1 S).stuck (br x.1 S).fail _).same h5).2.2.2)
              exact ⟨c1.trans hv, c4⟩
            · exact b3 h1 h2 h3 x hx
          · obtain ⟨h1, x, hx, h⟩ := b4 ht; exact ⟨h1, x, List.mem_cons_of_mem _ hx, h⟩
          · obtain ⟨e1, e2, e3⟩ := b5 (Held.step (fun x hx => h x (List.mem_cons_of_mem _ hx)) a1'.step)
            exact ⟨e1, e2, e3.trans (by show ((br d.1 S).trip || (br d.1 S).lost d.1) = S.trip; rw [(hup h).2.2.2, Bool.or_false]; exact hb.trip _ _)⟩
        · rename_i hv
          exact ⟨a1, ⟨a2.1, a2.2.1⟩, fun _ h => (by cases h), fun _ => ⟨hfa, d, List.mem_cons_self, hv⟩, fun h => absurd (hup h).2.2.1 hv⟩

theorem chkQ_ok {br : Br C} (hb : BrOk K br) {c : Bool} {ds : Deps} {S : Sto C} (hw : Wf K S) (hk : ∀ d ∈ ds, K.known S.world d.1) (hf : S.fail = none)
    (hs : (chkQ K br c ds S).1.stuck = false) : Ev K S (chkQ K br c ds S).1 ∧ K.Next S.world (chkQ K br c ds S).1.world ∧
      ((chkQ K br c ds S).1.fail = none → (chkQ K br c ds S).2 = false → (chkQ K br c ds S).1.trip = false → Held K (chkQ K br c ds S).1 ds) ∧
      ((chkQ K br c ds S).2 = true → (chkQ K br c ds S).1.fail = none ∧ ∃ d ∈ ds, (chkQ K br c ds S).1.ver d.1 ≠ d.2) ∧
      (Held K S ds → (chkQ K br c ds S).1.fail = none ∧ (chkQ K br c ds S).2 = false ∧ (chkQ K br c ds S).1.trip = S.trip) := by
  unfold chkQ at hs ⊢
  by_cases h : (c && ds.any fun d => (K.der S.world d.1).isNone && decide (S.ver d.1 ≠ d.2)) = true
  · rw [ite_eq_left h] at hs ⊢
    obtain ⟨d, hd, hv⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    have hv : S.ver d.1 ≠ d.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2
    exact ⟨.refl hs, ⟨K.later_refl _, hw.good⟩, fun _ h => (by cases h), fun _ => ⟨hf, d, hd, hv⟩, fun hh => absurd (hh d hd).1 hv⟩
  · rw [ite_eq_right h] at hs ⊢
    exact chk_ok hb hw hk hf hs

theorem chkQ_stuck {br : Br C} (hb : BrOk K br) (c : Bool) (ds : Deps) {S : Sto C} (h : S.stuck = true) : (chkQ K br c ds S).1.stuck = true := by
  unfold chkQ; split
  · exact h
  · exact chk_stuck hb ds h

theorem commit_other {s : Nat} {r : Sto C × C × Deps} {y : Nat} (h : y ≠ s) :
    (commit K s r).val y = r.1.val y ∧ (commit K s r).ver y = r.1.ver y ∧ (commit K s r).dd y = r.1.dd y ∧ (commit K s r).over y = r.1.over y ∧ (commit K s r).lost y = r.1.lost y := by
  unfold commit; dsimp only; split <;> simp [Sto.put, h]

theorem commit_flags (s : Nat) (r : Sto C × C × Deps) :
    (commit K s r).stuck = r.1.stuck ∧ (commit K s r).busy = r.1.busy ∧ (commit K s r).fail = r.1.fail ∧ (commit K s r).trip = r.1.trip ∧ (commit K s r).lost s = r.1.trip := by
  unfold commit; dsimp only; split <;> simp [Sto.put]

theorem mem_ends {S : Sto C} {ds : Deps} {d : Nat × Nat} : d ∈ ends S ds ↔ ∃ e ∈ ds, d = (e.1, S.ver e.1) := by
  unfold ends
  rw [List.mem_eraseDups, List.mem_map]
  exact ⟨fun ⟨e, h, k⟩ => ⟨e, h, k.symm⟩, fun ⟨e, h, k⟩ => ⟨e, h, k.symm⟩⟩

/-- The derived that a run of its function commits. -/
theorem commit_ok {s : Nat} (h0 : s ≠ 0) {p : Prg C C} {S : Sto C} {c0 : C} {q : Sto C × C × Deps × List Nat} (hw : Wf K q.1) (hS : K.good c0)
    (hsw : S.world = c0) (hb : EvLe K c0 S q) (h : q.1.trip = false → EvOk K p c0 S q) (hk : K.known q.1.world s) (hp : K.der q.1.world s = some p) (hn : ¬ Fresh K q.1 s) :
    let S2 := commit K s (q.1, q.2.1, q.2.2.1)
    S2.world = q.1.world ∧ Wf K S2 ∧ Grow K q.1 S2 ∧ (q.1.trip = false → Fresh K S2 s) ∧
      ∀ y, Fresh K q.1 y → S2.ver y = q.1.ver y ∧ S2.dd y = q.1.dd y ∧ Fresh K S2 y := by
  intro S2
  have co : ∀ {y}, y ≠ s → S2.val y = q.1.val y ∧ S2.ver y = q.1.ver y ∧ S2.dd y = q.1.dd y := fun h => ⟨(commit_other h).1, (commit_other h).2.1, (commit_other h).2.2.1⟩
  have cl : ∀ {y}, y ≠ s → S2.lost y = q.1.lost y := fun h => (commit_other h).2.2.2.2
  have hls : S2.lost s = q.1.trip := (commit_flags s _).2.2.2.2
  have hdd : S2.dd s = some (ends q.1 q.2.2.1) := by simp [S2, commit]
  have hwd : S2.world = q.1.world := (co (y := 0) h0.symm).1
  have hv : (S2.ver s = q.1.ver s ∧ S2.val s = q.1.val s ∧ K.same s (q.1.val s) q.2.1 = true ∧ S2.now = q.1.now) ∨
      (S2.ver s = q.1.now + 1 ∧ S2.val s = q.2.1 ∧ S2.now = q.1.now + 1) := by
    simp only [S2, commit]
    split
    · rename_i hh; exact .inl ⟨rfl, rfl, (Bool.and_eq_true_iff.mp hh).2, rfl⟩
    · exact .inr ⟨by simp [Sto.put], by simp [Sto.put], rfl⟩
  have hnow : q.1.now ≤ S2.now := by rcases hv with ⟨-, -, -, h⟩ | ⟨-, -, h⟩ <;> omega
  have hle := hw.le s
  have hg : Grow K q.1 S2 := by
    refine ⟨fun y => ?_, fun y _ he => ?_, hnow, by rw [hwd]; exact K.grow_refl _⟩
    · by_cases hy : y = s
      · subst hy; rcases hv with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      · exact Nat.le_of_eq (co hy).2.1.symm
    · by_cases hy : y = s
      · subst hy; rcases hv with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact h
        · omega
      · exact (co hy).1
  have hf : ∀ y, Fresh K q.1 y → S2.ver y = q.1.ver y ∧ S2.dd y = q.1.dd y ∧ Fresh K S2 y := by
    intro y hy
    induction hy with
    | @src y a b c =>
      have hne : y ≠ s := by rintro rfl; exact hn (.src a b c)
      exact ⟨(co hne).2.1, (co hne).2.2, .src (by rw [hwd]; exact a) (by rw [hwd]; exact b) (by rw [cl hne]; exact c)⟩
    | @der y p ds a b h1 hl h2 h3 ih =>
      have hne : y ≠ s := by rintro rfl; exact hn (.der a b h1 hl h2 h3)
      exact ⟨(co hne).2.1, (co hne).2.2, .der (by rw [hwd]; exact a) (by rw [hwd]; exact b) ((co hne).2.2.trans h1) (by rw [cl hne]; exact hl)
        (fun d hd => (ih d hd).1.trans (h2 d hd)) fun d hd => (ih d hd).2.2⟩
  refine ⟨hwd, ⟨by rw [hwd]; exact hw.good, fun y => ?_, fun y ds hy => ?_⟩, hg, fun ht => ?_, hf⟩
  · by_cases hy : y = s
    · subst hy; rcases hv with ⟨h, -, -, k⟩ | ⟨h, -, k⟩ <;> omega
    · rw [(co hy).2.1]; exact Nat.le_trans (hw.le y) hnow
  · by_cases hys : y = s
    · subst hys
      rw [hdd] at hy; cases hy
      refine ⟨h0, by rw [hwd]; exact hk, p, by rw [hwd]; exact hp, fun d hm => ?_, fun hl => ?_⟩
      · obtain ⟨e, he, rfl⟩ := mem_ends.mp hm
        exact ⟨by rw [hwd]; exact (hb.known e he).1, hg.ver e.1⟩
      · have h := h (hls.symm.trans hl)
        obtain ⟨rs, e1, e2⟩ := h.says
        refine ⟨q.1.val, S.world, q.1.world, q.2.1, rs, e1, fun y => ?_, ?_, by rw [hsw]; exact hS, by rw [hwd]; exact K.grow_refl _, fun d hm => ?_⟩
        · rw [e2, List.mem_map, List.mem_map]
          constructor
          · rintro ⟨e, he, rfl⟩; exact ⟨_, mem_ends.mpr ⟨e, he, rfl⟩, rfl⟩
          · rintro ⟨d, hd, rfl⟩; obtain ⟨e, he, rfl⟩ := mem_ends.mp hd; exact ⟨e, he, rfl⟩
        · refine fun _ => ?_
          rcases hv with ⟨-, a, b, -⟩ | ⟨-, a, -⟩
          · rw [a]; exact .inr b
          · exact .inl a
        · obtain ⟨e, he, rfl⟩ := mem_ends.mp hm
          have hne : e.1 ≠ y := fun k => hn (k ▸ (h.held e he).2)
          exact ⟨h.known e he, by rw [hwd]; exact (hb.known e he).1, hg.ver e.1, fun _ => (co hne).1.symm⟩
    · rw [(co hys).2.2] at hy
      obtain ⟨a, b, p', c, k, e⟩ := hw.der y ds hy
      exact ⟨a, by rw [hwd]; exact b, p', by rw [hwd]; exact c, fun d hm => ⟨by rw [hwd]; exact (k d hm).1, Nat.le_trans (k d hm).2 (hg.ver d.1)⟩,
        fun hl => (e (by rw [← cl hys]; exact hl)).grow hg (co hys).1 (commit_other hys).2.2.2.1⟩
  · have h := h ht
    have hd : ∀ d ∈ q.2.2.1, d.1 ≠ s := fun d hd e => hn (e ▸ (h.held d hd).2)
    refine .der (by rw [hwd]; exact hk) (by rw [hwd]; exact hp) hdd (hls.trans ht) (fun d hm => ?_) fun d hm => ?_
    · obtain ⟨e, he, rfl⟩ := mem_ends.mp hm; exact (co (hd e he)).2.1
    · obtain ⟨e, he, rfl⟩ := mem_ends.mp hm; exact (hf _ (h.held e he).2).2.2

/-- A check that finds no change marks the derived if one of its dependencies is lost. Then the derived was not up to date before. -/
theorem relax_step {S S1 : Sto C} (h : Step K [] S S1) {s : Nat} {b : Bool} {c : Nat → Bool} (hb : Fresh K S s → b = false) (hl : b = false → S1.lost s = false) :
    Step K [] S { S1 with lost := fun y => if y = s then b else S1.lost y, clean := c } := by
  refine ⟨⟨h.grow.ver, h.grow.val, h.grow.now, h.grow.world⟩, fun y hf _ => ?_, fun hw => ?_⟩
  · have key : ∀ y, Fresh K S y → Fresh K { S1 with lost := fun y => if y = s then b else S1.lost y, clean := c } y := by
      intro y hf
      have hn : ∀ {y}, Fresh K S y → (if y = s then b else S1.lost y) = false := fun {y} k => by
        split
        · rename_i e; subst e; exact hb k
        · exact (h.same k).2.2.2.lost
      induction hf with
      | @src y hk hd h0 => exact .src (K.known_grow h.grow.world hk) (by show K.der S1.world y = none; rw [K.der_grow h.grow.world hk]; exact hd) (hn (.src hk hd h0))
      | @der y p ds hk hd h1 h0 h2 h3 ih =>
        have k := Fresh.der hk hd h1 h0 h2 h3
        exact .der (K.known_grow h.grow.world hk) (by show K.der S1.world y = some p; rw [K.der_grow h.grow.world hk]; exact hd) ((h.same k).2.2.1.trans h1) (hn k)
          (fun d hm => (h.same (h3 d hm)).1.trans (h2 d hm)) ih
    exact ⟨(h.same hf).1, (h.same hf).2.2.1, key y hf⟩
  · have hw := h.wf hw
    refine ⟨hw.good, hw.le, fun y ds hy => ?_⟩
    obtain ⟨a, c, p, d, e, f⟩ := hw.der y ds hy
    refine ⟨a, c, p, d, e, fun k => f ?_⟩
    have k : (if y = s then b else S1.lost y) = false := k
    split at k
    · rename_i e; rw [e]; exact hl k
    · exact k

theorem known_nd {S : Sto C} (hw : Wf K S) {s : Nat} {ds : Deps} (h : S.dd s = some ds) : ∀ d ∈ ds, K.known S.world d.1 ∧ d.2 ≤ S.ver d.1 := by
  obtain ⟨-, -, -, -, h, -⟩ := hw.der s ds h; exact h

/-- **A derived is brought up to date** (sec-updatederived), if this finishes: it is up to date afterwards, or the check ended with an exception, or its function got one;
    what was up to date stays as it is, and no object that existed changes. -/
theorem bring_ok : ∀ n, BrOk K (bring K n)
  | 0 => by
    have key : ∀ (s : Nat) (S : Sto C), bring K 0 s S = match K.der S.world s with | none => S | some _ => { S with stuck := true } := fun _ _ => rfl
    refine ⟨fun s S h => ?_, fun s S => ?_, fun s S hw hk hf hs => ?_, fun s S hw hfr hf hs => ?_⟩
    · rw [key]; split
      · exact h
      · rfl
    · rw [key]; split <;> rfl
    · rw [key] at hs ⊢
      split at hs
      · rename_i hd
        exact ⟨.refl hs, ⟨K.later_refl _, hw.good, fun _ => rfl⟩, fun _ h => .src hk hd h⟩
      · cases hs
    · rw [key]; split <;> exact hf
  | n + 1 => by
    have ih := bring_ok n
    -- the four ways: a source, a derived that runs already, and one whose check ends with an exception, finds nothing, or finds a change
    have key : ∀ (s : Nat) (S : Sto C), bring K (n + 1) s S = match K.der S.world s with
        | none => S
        | some p => if S.lost s && (S.clean s && S.conn s) then S else if S.busy.contains s then { S with stuck := true } else
          let q := match S.dd s with
            | none => ({ S with busy := s :: S.busy, trip := false }, true)
            | some ds => chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }
          let S2 := if q.1.fail.isSome then q.1
            else if q.2 then (let r := ev K (bring K n) p { q.1 with trip := false }; commit K s (r.1, r.2.1, r.2.2.1))
            else { q.1 with lost := fun y => if y = s then q.1.lost s || q.1.trip else q.1.lost y, clean := fun y => if y = s then true else q.1.clean y }
          { S2 with busy := S.busy, trip := S.trip } := fun _ _ => rfl
    have stk : ∀ {s : Nat} {S : Sto C}, S.stuck = true → (bring K (n + 1) s S).stuck = true := by
      intro s S h
      rw [key]
      split
      · exact h
      · split
        · exact h
        split
        · rfl
        · have h1 : ∀ q : Sto C × Bool, q.1.stuck = true → ∀ p b t, ({ (if q.1.fail.isSome then q.1 else if q.2 then (let r := ev K (bring K n) p { q.1 with trip := false }; commit K s (r.1, r.2.1, r.2.2.1))
              else { q.1 with lost := fun y => if y = s then q.1.lost s || q.1.trip else q.1.lost y, clean := fun y => if y = s then true else q.1.clean y }) with busy := b, trip := t } : Sto C).stuck = true := by
            intro q hq p b t
            dsimp only
            split
            · exact hq
            · split
              · rw [(commit_flags s _).1]; exact ev_stuck ih (S := { q.1 with trip := false }) hq
              · exact hq
          apply h1
          split
          · exact h
          · exact chkQ_stuck ih _ _ h
    -- all that a derived which is evaluated needs
    have main : ∀ (s : Nat) (S : Sto C), Wf K S → K.known S.world s → S.fail = none → (bring K (n + 1) s S).stuck = false → Ev K S (bring K (n + 1) s S) ∧
        K.At s S.world (bring K (n + 1) s S).world ∧ ((bring K (n + 1) s S).fail = none → (bring K (n + 1) s S).lost s = false → Fresh K (bring K (n + 1) s S) s) ∧
          (Fresh K S s → (bring K (n + 1) s S).fail = none) := by
      intro s S hw hk hf hs
      rw [key] at hs ⊢
      cases hd : K.der S.world s with
      | none =>
        rw [hd] at hs
        exact ⟨.refl hs, ⟨K.later_refl _, hw.good, fun _ => rfl⟩, fun _ h => .src hk hd h, fun _ => hf⟩
      | some p =>
        rw [hd] at hs
        dsimp only at hs ⊢
        by_cases hcl : (S.lost s && (S.clean s && S.conn s)) = true
        · rw [ite_eq_left hcl] at hs ⊢
          have hl : S.lost s = true := (Bool.and_eq_true_iff.mp hcl).1
          exact ⟨.refl hs, ⟨K.later_refl _, hw.good, fun _ => rfl⟩, fun _ h => (by rw [hl] at h; cases h), fun _ => hf⟩
        rw [ite_eq_right hcl] at hs ⊢
        by_cases hb : S.busy.contains s = true
        · rw [ite_eq_left hb] at hs; cases hs
        · rw [ite_eq_right hb] at hs ⊢
          have h0 := K.known_ne hk
          have hbs : s ∉ S.busy := by simpa using hb
          -- the state in which `s` runs, and the check of its dependencies
          have hS0 := flags_step (K := K) S (s :: S.busy) S.stuck S.fail false
          have hw0 := hS0.wf hw
          have h1 : ∀ q : Sto C × Bool, (q = match S.dd s with
              | none => ({ S with busy := s :: S.busy, trip := false }, true)
              | some ds => chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }) → q.1.stuck = false →
              Ev K { S with busy := s :: S.busy, trip := false } q.1 ∧ K.Next S.world q.1.world ∧ (q.1.fail = none → q.2 = false → q.1.trip = false → q.1.lost s = false → Fresh K q.1 s) ∧
                (q.2 = true → q.1.fail = none ∧ (S.dd s = none ∨ ∃ ds, S.dd s = some ds ∧ ∃ d ∈ ds, d.2 < q.1.ver d.1)) ∧
                (Fresh K S s → q.1.fail = none ∧ q.2 = false ∧ q.1.trip = false) := by
            intro q e hs
            cases hds : S.dd s with
            | none =>
              rw [hds] at e; subst e
              refine ⟨.refl hs, ⟨K.later_refl _, hw.good⟩, by simp, fun _ => ⟨hf, .inl rfl⟩, fun h => ?_⟩
              cases h with
              | src _ h => rw [hd] at h; cases h
              | der _ _ h => rw [hds] at h; cases h
            | some ds =>
              rw [hds] at e; subst e
              have hh := known_nd hw hds
              obtain ⟨a1, a2, a3, a4, a5⟩ := chkQ_ok ih hw0 (fun d hm => (hh d hm).1) hf hs
              refine ⟨a1, a2, fun e1 e2 e3 e4 => ?_, fun ht => ⟨(a4 ht).1, .inr ⟨ds, rfl, ?_⟩⟩, fun h => a5 (Held.step (fun d hm => h.deps hw hds d hm) hS0)⟩
              · have hh := a3 e1 e2 e3
                exact .der (K.known_grow a1.step.grow.world hk) (by rw [K.der_grow a1.step.grow.world hk]; exact hd) ((a1.kept s List.mem_cons_self).1.trans hds) e4 (fun d hm => (hh d hm).1)
                  fun d hm => (hh d hm).2
              · obtain ⟨-, d, hm, hne⟩ := a4 ht
                have : S.ver d.1 ≤ _ := a1.step.grow.ver d.1
                exact ⟨d, hm, Nat.lt_of_le_of_ne (Nat.le_trans (hh d hm).2 this) fun k => hne k.symm⟩
          generalize (match S.dd s with
              | none => ({ S with busy := s :: S.busy, trip := false }, true)
              | some ds => chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }) = q at hs h1 ⊢
          replace h1 := h1 q rfl
          -- back to the running deriveds of before
          have fin : ∀ S2 : Sto C, Step K [] S S2 → (∀ y ∈ S.busy, S2.dd y = S.dd y ∧ S2.ver y = S.ver y ∧ S2.lost y = S.lost y) → S.stuck = false → K.Next S.world S2.world →
              Ev K S { S2 with busy := S.busy, trip := S.trip } ∧ K.At s S.world ({ S2 with busy := S.busy, trip := S.trip } : Sto C).world ∧
                (Fresh K S2 s → Fresh K { S2 with busy := S.busy, trip := S.trip } s) := by
            intro S2 hst hkp hfi hnx
            have hb := flags_step (K := K) S2 S.busy S2.stuck S2.fail S.trip
            exact ⟨⟨hst.trans hw hb, rfl, hkp, hfi⟩, ⟨hnx.1, hnx.2, fun h => by rw [hd] at h; cases h⟩, fun hfr => (hb.same hfr).2.2.2⟩
          by_cases hqf : q.1.fail.isSome = true
          · -- the check ended with an exception
            simp only [hqf, ite_true] at hs ⊢
            obtain ⟨b1, b2, -, -, b5⟩ := h1 hs
            obtain ⟨c1, c2, -⟩ := fin q.1 (hS0.trans hw b1.step) (fun y hy => b1.kept y (List.mem_cons_of_mem _ hy)) b1.fine b2
            exact ⟨c1, c2, fun h => (by rw [show q.1.fail = none from h] at hqf; cases hqf), fun h => (b5 h).1⟩
          · have hqf' : q.1.fail = none := by simpa using hqf
            simp only [hqf, ite_false, Bool.false_eq_true] at hs ⊢
            cases hq2 : q.2 with
            | false =>
              simp only [hq2, Bool.false_eq_true, ite_false] at hs ⊢
              obtain ⟨b1, b2, b3, -, b5⟩ := h1 hs
              have hst : Step K [] S { q.1 with lost := fun y => if y = s then q.1.lost s || q.1.trip else q.1.lost y, clean := fun y => if y = s then true else q.1.clean y } :=
                relax_step (hS0.trans hw b1.step) (fun h => by rw [(b5 h).2.2, (b1.kept s List.mem_cons_self).2.2, show S.lost s = false from h.lost]; rfl) fun h => (Bool.or_eq_false_iff.mp h).1
              obtain ⟨c1, c2, c3⟩ := fin _ hst (fun y hy => by
                obtain ⟨g1, g2, g3⟩ := b1.kept y (List.mem_cons_of_mem _ hy)
                have hne : y ≠ s := by rintro rfl; exact hbs hy
                exact ⟨g1, g2, by simp only [hne, ite_false]; exact g3⟩) b1.fine b2
              refine ⟨c1, c2, fun _ hl => c3 ?_, fun _ => hqf'⟩
              have hl : (q.1.lost s || q.1.trip) = false := by simpa using hl
              obtain ⟨l1, l2⟩ := Bool.or_eq_false_iff.mp hl
              exact ((relax_step (S := q.1) (.refl _) (s := s) (b := q.1.lost s || q.1.trip) (fun _ => hl) fun _ => l1).same (b3 hqf' hq2 l2 l1)).2.2.2
            | true =>
              simp only [hq2, ite_true] at hs ⊢
              rw [(commit_flags s _).1] at hs
              have hqs : q.1.stuck = false := not_true fun e => by rw [ev_stuck ih (S := { q.1 with trip := false }) e] at hs; cases hs
              obtain ⟨b1, b2, -, b4, -⟩ := h1 hqs
              have b1' := b1.flags hw0 q.1.fail false
              have hw1 := b1'.step.wf hw0
              have hk1 : K.known q.1.world s := K.known_grow b1.step.grow.world hk
              have hd1 : K.der q.1.world s = some p := by rw [K.der_grow b1.step.grow.world hk]; exact hd
              have hc := K.der_calm hw1.good hd1
              have hle := ev_le ih (S := { q.1 with trip := false }) hc hw1 hqf' hs
              have h := fun ht => ev_ok ih (S := { q.1 with trip := false }) hc hw1 hqf' ⟨hs, ht⟩
              generalize ev K (bring K n) p { q.1 with trip := false } = r at h hle hs
              have hsb : s ∈ q.1.busy := by rw [b1.busy]; exact List.mem_cons_self
              have hdr : r.1.dd s = S.dd s := (hle.ev.kept s hsb).1.trans (b1.kept s List.mem_cons_self).1
              have hn : ¬ Fresh K r.1 s := by
                intro hf
                cases hf with
                | src hk' hn => exact nomatch hd1.symm.trans ((K.der_grow (a := q.1.world) hle.ev.step.grow.world hk1).symm.trans hn)
                | der _ _ h1 _ h2 _ =>
                  rw [hdr] at h1
                  rcases (b4 hq2).2 with hx | ⟨ds, hx, d, hm, hl⟩
                  · rw [hx] at h1; cases h1
                  · rw [hx] at h1; cases h1
                    have := h2 d hm; have : q.1.ver d.1 ≤ r.1.ver d.1 := hle.ev.step.grow.ver d.1; omega
              have hw2 := hle.ev.step.wf hw1
              obtain ⟨c1, c4, c5, c6, c7⟩ := commit_ok (K := K) (S := { q.1 with trip := false }) h0 hw2 hw1.good rfl hle h (K.known_grow hle.ev.step.grow.world hk1)
                ((K.der_grow (a := q.1.world) hle.ev.step.grow.world hk1).trans hd1) hn
              have hSr : Step K [] S r.1 := (hS0.trans hw b1'.step).trans hw hle.ev.step
              obtain ⟨e1, e2, e3⟩ := fin (commit K s (r.1, r.2.1, r.2.2.1)) ⟨hSr.grow.trans c5, fun y hf _ => by
                  obtain ⟨g1, -, g3, g4⟩ := hSr.same hf
                  obtain ⟨k1, k2, k3⟩ := c7 y g4
                  exact ⟨k1.trans g1, k2.trans g3, k3⟩, fun _ => c4⟩ (fun y hy => by
                have hne : y ≠ s := by rintro rfl; exact hbs hy
                obtain ⟨g1, g2, g5⟩ := hle.ev.kept y (by show y ∈ q.1.busy; rw [b1.busy]; exact List.mem_cons_of_mem _ hy)
                obtain ⟨g3, g4, g6⟩ := b1.kept y (List.mem_cons_of_mem _ hy)
                have := commit_other (K := K) (r := (r.1, r.2.1, r.2.2.1)) hne
                exact ⟨this.2.2.1.trans (g1.trans g3), this.2.1.trans (g2.trans g4), this.2.2.2.2.trans (g5.trans g6)⟩) b1.fine (by
                  rw [c1]; exact ⟨K.later_trans b2.1 hle.next.1, hle.next.2⟩)
              exact ⟨e1, e2, fun _ hl => e3 (c6 ((commit_flags s _).2.2.2.2.symm.trans hl)), fun _ => (commit_flags s _).2.2.1.trans hle.fail⟩
    refine ⟨fun s S h => stk h, fun s S => ?_, fun s S hw hk hf hs => ?_, fun s S hw hfr hf hs => (main s S hw hfr.known hf hs).2.2.2 hfr⟩
    · rw [key]; split
      · rfl
      · split
        · rfl
        split <;> rfl
    · obtain ⟨a, b, c, -⟩ := main s S hw hk hf hs
      exact ⟨a, b, c⟩

/-- **A derived has the value of its expression** (sec-updatederived): one that is up to date holds, up to [[Equals]], the result of an
    evaluation of its function whose tracked reads have the values that the signals have now, and are up to date. If a program has assigned its value, the evaluation is the one
    before the assignment, and its reads are what the assigned value lasts for (step 2 of sec-isdirty). A derived whose function got the exception of a check is not up
    to date in this sense (`Sto.lost`; derived.read.current). -/
theorem derived_current {S : Sto C} (hw : Wf K S) {s : Nat} {p : Prg C C} (hp : K.der S.world s = some p) (hf : Fresh K S s) :
    ∃ (σ : Nat → C) (c0 c1 x : C) (rs : Reads), Says K.At σ p c0 rs x c1 ∧ (S.over s = false → K.Near s (S.val s) x) ∧ K.good c0 ∧ K.grow c1 S.world ∧
      ∀ r ∈ rs.tracked, σ r = S.val r ∧ Fresh K S r := by
  cases hf with
  | src _ h => rw [hp] at h; cases h
  | der _ hp' hd hl h1 h2 =>
    rw [hp] at hp'; cases hp'
    obtain ⟨-, -, p', hp', -, hh⟩ := hw.der _ _ hd
    obtain ⟨σ, c0, c1, x, rs, e1, e2, e3, e4, e5, e6⟩ := hh hl
    rw [hp] at hp'; cases hp'
    refine ⟨σ, c0, c1, x, rs, e1, e3, e4, e5, fun r hr => ?_⟩
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp ((e2 r).mp hr)
    exact ⟨(e6 d hm).2.2.2 (h1 d hm), h2 d hm⟩

/-- **A read of a derived brings it up to date** (derived.read.current, reactivity.derived.pull), if no exception ends its check and none has reached its function: what the
    read gives is the content of the signal, which `derived_current` describes. -/
theorem read_current {n : Nat} {s : Nat} {S : Sto C} (hw : Wf K S) (hk : K.known S.world s) (hf : S.fail = none) (hs : (got (bring K n) s S).1.Done) :
    (got (bring K n) s S).2.1 = (got (bring K n) s S).1.val s ∧ Fresh K (got (bring K n) s S).1 s ∧ Wf K (got (bring K n) s S).1 := by
  obtain ⟨a, -, -, d⟩ := got_ok (bring_ok n) hw hk hf hs.1
  obtain ⟨-, d2, -, d4⟩ := d hs.2
  exact ⟨d2, d4, a.step.wf hw⟩

/-! ## An exception that ends a check (step 4.a.i of sec-isdirty) -/

/-- The derived `e` was evaluated from `S` to `S'`, and this ended with the exception `v` that goes to the code that needs its value (sec-handleerror). -/
def Raised (K : Vals C) (S S' : Sto C) (e : Nat) (v : C) : Prop := S.ver e < S'.ver e ∧ S'.val e = v ∧ ∃ w, K.raises w e v = true

theorem Raised.mono {S T U : Sto C} {e : Nat} {v : C} (h : Raised K T U e v) (g : Grow K S T) : Raised K S U e v := ⟨Nat.lt_of_le_of_lt (g.ver e) h.1, h.2⟩

/-- **Where the exception of a check comes from**: the check has evaluated a derived, which now holds it. -/
theorem chk_raised {br : Br C} (hb : BrOk K br)
    (hr : ∀ s S v, Wf K S → K.known S.world s → S.fail = none → (br s S).stuck = false → (br s S).fail = some v → ∃ e, Raised K S (br s S) e v) :
    ∀ {ds : Deps} {S : Sto C} {v : C}, Wf K S → (∀ d ∈ ds, K.known S.world d.1) → S.fail = none → (chk K br ds S).1.stuck = false → (chk K br ds S).1.fail = some v →
      ∃ e, Raised K S (chk K br ds S).1 e v
  | [], S, v, _, _, hf, _, h => by rw [show (chk K br [] S).1.fail = none from hf] at h; cases h
  | d :: ds, S, v, hw, hk, hf, hs, h => by
    simp only [chk] at hs h ⊢
    split
    · rename_i hfa
      rw [ite_eq_left hfa] at hs h
      exact hr _ _ _ hw (hk d List.mem_cons_self) hf hs h
    · rename_i hfa
      rw [ite_eq_right hfa] at hs h
      have hfa : (br d.1 S).fail = none := by simpa using hfa
      split
      · rename_i hx
        rw [ite_eq_left hx] at hs h
        cases h
        obtain ⟨a1, -, -⟩ := hb.ok d.1 S hw (hk d List.mem_cons_self) hf hs
        exact ⟨d.1, Nat.lt_of_le_of_ne (a1.step.grow.ver d.1) fun e => hx.1 e.symm, rfl, _, hx.2⟩
      · rename_i hx
        rw [ite_eq_right hx] at hs h
        split
        · rename_i hv
          rw [ite_eq_left hv] at hs h
          have h1 : (br d.1 S).stuck = false := not_true fun e => by
            rw [chk_stuck hb ds (S := { br d.1 S with trip := (br d.1 S).trip || (br d.1 S).lost d.1 }) e] at hs; cases hs
          obtain ⟨a1, -, -⟩ := hb.ok d.1 S hw (hk d List.mem_cons_self) hf h1
          have a1' := a1.flags hw (br d.1 S).fail ((br d.1 S).trip || (br d.1 S).lost d.1)
          obtain ⟨e, he⟩ := chk_raised hb hr (S := { br d.1 S with trip := (br d.1 S).trip || (br d.1 S).lost d.1 }) (a1'.step.wf hw)
            (fun x hx => K.known_grow a1.step.grow.world (hk x (List.mem_cons_of_mem _ hx))) hfa hs h
          exact ⟨e, he.mono a1'.step.grow⟩
        · rename_i hv
          rw [ite_eq_right hv] at h
          rw [hfa] at h; cases h

theorem chkQ_raised {br : Br C} (hb : BrOk K br) {c : Bool}
    (hr : ∀ s S v, Wf K S → K.known S.world s → S.fail = none → (br s S).stuck = false → (br s S).fail = some v → ∃ e, Raised K S (br s S) e v)
    {ds : Deps} {S : Sto C} {v : C} (hw : Wf K S) (hk : ∀ d ∈ ds, K.known S.world d.1) (hf : S.fail = none) (hs : (chkQ K br c ds S).1.stuck = false) (h : (chkQ K br c ds S).1.fail = some v) :
    ∃ e, Raised K S (chkQ K br c ds S).1 e v := by
  unfold chkQ at hs h ⊢
  split at h <;> rename_i e
  · rw [hf] at h; cases h
  · rw [ite_eq_right e] at hs ⊢
    exact chk_raised hb hr hw hk hf hs h

/-- **A read throws the exception of a dependency, and does not evaluate the function** (derived.read.current, step 4.a.i of sec-isdirty): if bringing `s` up to date ends with
    an exception, another derived was evaluated and holds it, and `s` has the value, the version and the dependencies that it had. -/
theorem bring_raised : ∀ {n s : Nat} {S : Sto C} {v : C}, Wf K S → K.known S.world s → S.fail = none → (bring K n s S).stuck = false → (bring K n s S).fail = some v →
    (∃ e, Raised K S (bring K n s S) e v) ∧ (bring K n s S).dd s = S.dd s ∧ (bring K n s S).ver s = S.ver s ∧ (bring K n s S).val s = S.val s
  | 0, s, S, v, _, _, hf, hs, h => by
    simp only [bring] at hs h
    split at h
    · rw [hf] at h; cases h
    · rw [hf] at h; cases h
  | n + 1, s, S, v, hw, hk, hf, hs, h => by
    obtain ⟨a1, -, -⟩ := (bring_ok (n + 1)).ok s S hw hk hf hs
    simp only [bring] at hs h ⊢
    have hS0 := flags_step (K := K) S (s :: S.busy) S.stuck S.fail false
    split
    · rename_i hd; rw [hd] at h; dsimp only at h; rw [hf] at h; cases h
    · rename_i p hd
      rw [hd] at hs h
      dsimp only at hs h
      by_cases hcl : (S.lost s && (S.clean s && S.conn s)) = true
      · rw [ite_eq_left hcl, hf] at h; cases h
      rw [ite_eq_right hcl] at hs h ⊢
      by_cases hb : S.busy.contains s = true
      · rw [ite_eq_left hb] at hs; cases hs
      · rw [ite_eq_right hb] at hs h ⊢
        cases hds : S.dd s with
        | none =>
          -- there is nothing to check
          simp only [hds, hf, Option.isSome_none, Bool.false_eq_true, ite_false, ite_true] at h hs
          rw [(commit_flags s _).2.2.1] at h
          rw [(commit_flags s _).1] at hs
          have := ev_le (bring_ok n) (S := { S with busy := s :: S.busy, fail := none, trip := false }) (K.der_calm hw.good hd) ((flags_step S (s :: S.busy) S.stuck none false).wf hw) rfl hs
          have e := this.fail.symm.trans h; cases e
        | some ds =>
          simp only [hds] at h hs ⊢
          have hh := known_nd hw hds
          have ih := fun s S v => bring_raised (n := n) (s := s) (S := S) (v := v)
          by_cases hq : (chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }).1.fail.isSome = true
          · simp only [hq, ite_true] at h hs ⊢
            obtain ⟨b1, -⟩ := chkQ_ok (bring_ok n) (hS0.wf hw) (fun d hm => (hh d hm).1) hf hs
            obtain ⟨e, he⟩ := chkQ_raised (bring_ok n) (fun s S v a b c d e => (ih s S v a b c d e).1) (hS0.wf hw) (fun d hm => (hh d hm).1) hf hs h
            obtain ⟨k1, k2, -⟩ := b1.kept s List.mem_cons_self
            exact ⟨⟨e, he⟩, k1.trans hds, k2, b1.step.grow.val s (K.known_ne hk) k2⟩
          · simp only [hq, Bool.false_eq_true, ite_false] at h hs
            have hq : (chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }).1.fail = none := by simpa using hq
            split at h <;> rename_i hq2
            · rw [ite_eq_left hq2] at hs
              rw [(commit_flags s _).2.2.1] at h
              rw [(commit_flags s _).1] at hs
              have hqs : (chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }).1.stuck = false := not_true fun e => by
                rw [ev_stuck (bring_ok n) (S := { (chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }).1 with trip := false }) e] at hs; cases hs
              obtain ⟨b1, -⟩ := chkQ_ok (bring_ok n) (hS0.wf hw) (fun d hm => (hh d hm).1) hf hqs
              have b1' := b1.flags (hS0.wf hw) (chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }).1.fail false
              have hw1 := b1'.step.wf (hS0.wf hw)
              have := ev_le (bring_ok n) (S := { (chkQ K (bring K n) (S.conn s) ds { S with busy := s :: S.busy, trip := false }).1 with trip := false })
                (K.der_calm hw1.good ((K.der_grow b1.step.grow.world hk).trans hd)) hw1 hq hs
              have e := this.fail.symm.trans h; cases e
            · have e := hq.symm.trans h; cases e

/-- **The program gets the exception at the read**, and goes on with it: a function that catches it gives the value of its handler (derived.read.current). The run depends
    on the signal, with the version that it has at the end. -/
theorem get_raises {α : Type} {n s : Nat} {S : Sto C} {v : C} (k : C → Prg C α) (h : (bring K n s S).fail = some v) :
    ev K (bring K n) (.get s k) S = (let r := ev K (bring K n) (k v) { bring K n s S with fail := none, trip := true }; (r.1, r.2.1, (s, late s r.1 r.2.2.1) :: r.2.2.1, r.2.2.2)) := by
  simp only [ev, got, h, ite_true]

theorem chk_append {br : Br C} {l : Deps} : ∀ {pre : Deps} {S : Sto C}, (chk K br pre S).1.fail = none → (chk K br pre S).2 = false → chk K br (pre ++ l) S = chk K br l (chk K br pre S).1
  | [], _, _, _ => rfl
  | d :: pre, S, hf, h2 => by
    simp only [List.cons_append, chk] at hf h2 ⊢
    split at hf <;> rename_i h
    · rw [hf] at h; cases h
    · rw [ite_eq_right h] at h2 ⊢
      split at hf <;> rename_i h'
      · cases hf
      · rw [ite_eq_right h'] at h2 ⊢
        split at hf <;> rename_i h''
        · rw [ite_eq_left h''] at h2 ⊢
          rw [ite_eq_right h, ite_eq_right h', ite_eq_left h'']
          exact chk_append hf h2
        · rw [ite_eq_right h''] at h2; cases h2

/-- **The next read evaluates the function** (derived.read.current; step 4 of sec-isdirty): the dependencies `pre` have not changed, and `d` is evaluated for the check and throws. Then this check ends with
    the exception, and one that is made after it finds that `d` has another version. -/
theorem next_evaluates {br : Br C} (hb : BrOk K br) {pre post : Deps} {d : Nat × Nat} {S : Sto C} (hw : Wf K S) (hk : ∀ x ∈ pre ++ d :: post, K.known S.world x.1)
    (hf : S.fail = none) (hd : d.2 ≤ S.ver d.1) (h1 : (chk K br pre S).1.fail = none) (h2 : (chk K br pre S).2 = false) (h3 : (chk K br pre S).1.trip = false)
    (h4 : (br d.1 (chk K br pre S).1).fail = none) (h5 : (br d.1 (chk K br pre S).1).lost d.1 = false)
    (h6 : (br d.1 (chk K br pre S).1).ver d.1 ≠ (chk K br pre S).1.ver d.1)
    (h7 : K.raises (br d.1 (chk K br pre S).1).world d.1 ((br d.1 (chk K br pre S).1).val d.1) = true) (hs : (br d.1 (chk K br pre S).1).stuck = false) :
    chk K br (pre ++ d :: post) S = ({ br d.1 (chk K br pre S).1 with fail := some ((br d.1 (chk K br pre S).1).val d.1) }, false) ∧
      ((chk K br (pre ++ d :: post) { br d.1 (chk K br pre S).1 with fail := none, trip := false }).1.stuck = false →
        (chk K br (pre ++ d :: post) { br d.1 (chk K br pre S).1 with fail := none, trip := false }).2 = true ∧
        (chk K br (pre ++ d :: post) { br d.1 (chk K br pre S).1 with fail := none, trip := false }).1.fail = none) := by
  constructor
  · rw [chk_append h1 h2]
    simp only [chk, h4, Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [ite_eq_left ⟨h6, h7⟩]
  · intro hs2
    have hs1 : (chk K br pre S).1.stuck = false := not_true fun e => by rw [hb.stick _ _ e] at hs; cases hs
    have hkp := fun x hx => hk x (List.mem_append_left _ hx)
    obtain ⟨a1, -, a3, -⟩ := chk_ok hb hw hkp hf hs1
    have hw1 := a1.step.wf hw
    have hkd := K.known_grow a1.step.grow.world (hk d (List.mem_append_right _ List.mem_cons_self))
    obtain ⟨b1, -, b3⟩ := hb.ok d.1 _ hw1 hkd h1 hs
    -- the state after the exception
    have b1' := b1.flags hw1 none false
    have hw2 := b1'.step.wf hw1
    have hp := (a3 h1 h2 h3).step b1'.step
    have hfr := ((flags_step (K := K) _ (br d.1 (chk K br pre S).1).busy (br d.1 (chk K br pre S).1).stuck none false).same (b3 h4 h5)).2.2.2
    generalize hT : ({ br d.1 (chk K br pre S).1 with fail := none, trip := false } : Sto C) = T at hs2 hp hw2 hfr ⊢
    have hTf : T.fail = none := by rw [← hT]
    have hTv : T.ver d.1 = (br d.1 (chk K br pre S).1).ver d.1 := by rw [← hT]
    have hs3 : (chk K br pre T).1.stuck = false := by
      -- a stuck check stays stuck
      cases e : (chk K br pre T).1.stuck with
      | false => rfl
      | true =>
        exfalso
        have key : ∀ {l : Deps} {S : Sto C}, (chk K br l S).1.stuck = true → (chk K br (l ++ d :: post) S).1.stuck = true := by
          intro l
          induction l with
          | nil => exact fun h => chk_stuck hb (d :: post) h
          | cons x l ih =>
            intro S h
            simp only [List.cons_append, chk] at h ⊢
            split at h <;> rename_i e1
            · rw [ite_eq_left e1]; exact h
            · rw [ite_eq_right e1]
              split at h <;> rename_i e2
              · rw [ite_eq_left e2]; exact h
              · rw [ite_eq_right e2]
                split at h <;> rename_i e3
                · rw [ite_eq_left e3]; exact ih h
                · rw [ite_eq_right e3]; exact h
        rw [key e] at hs2; cases hs2
    obtain ⟨c1, -, -, -, c5⟩ := chk_ok hb hw2 (fun x hx => (hp x hx).2.known) hTf hs3
    obtain ⟨c6, c7, -⟩ := c5 hp
    rw [chk_append c6 c7] at hs2 ⊢
    obtain ⟨d1, -, -, d4⟩ := c1.step.same hfr
    have hw3 := c1.step.wf hw2
    have hlt : d.2 < T.ver d.1 := by
      have := a1.step.grow.ver d.1; have := b1.step.grow.ver d.1; omega
    simp only [chk] at hs2 ⊢
    have hs4 : (br d.1 (chk K br pre T).1).stuck = false := not_true fun e => by
      split at hs2
      · rw [e] at hs2; cases hs2
      · split at hs2
        · rw [show (br d.1 (chk K br pre T).1).stuck = false from hs2] at e; cases e
        · split at hs2
          · rw [chk_stuck hb post (S := { br d.1 (chk K br pre T).1 with trip := (br d.1 (chk K br pre T).1).trip || (br d.1 (chk K br pre T).1).lost d.1 }) e] at hs2; cases hs2
          · rw [e] at hs2; cases hs2
    have e1 := hb.calm d.1 _ hw3 d4 c6 hs4
    obtain ⟨e2, -, -⟩ := hb.ok d.1 _ hw3 d4.known c6 hs4
    obtain ⟨e3, -, -, -⟩ := e2.step.same d4
    rw [e1]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (fun h => h.1 e3), ite_eq_right (by omega)]
    exact ⟨rfl, e1⟩

/-! ## MarkReactions -/

theorem hit_ok {S : Sto C} {ws : List Nat} : ∀ (n : Nat) {s : Nat}, Hit S ws s → hit S ws n s = true
  | 0, _, _ => rfl
  | n + 1, s, ⟨w, hw, hr⟩ => by
    cases hr with
    | self => simp [hit, hw]
    | der hd hm hr =>
      simp only [hit, hd, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hm, hit_ok n ⟨w, hw, hr⟩⟩

/-- **No invalidated reaction is missed** (reactivity.inv.no-lost-updates): if the test finds none of the dependencies of a reaction, they
    are still up to date after the writes. -/
theorem hits_ok {S S' : Sto C} {ws : List Nat} {ds : Deps} (n : Nat) (h : ds.any (fun d => hit S ws n d.1) = false) (k : Step K ws S S') (hh : Held K S ds) :
    Held K S' ds := fun d hd => by
  obtain ⟨a, b⟩ := hh d hd
  obtain ⟨g1, -, g3⟩ := k.keep _ b fun hh => by have := List.any_eq_false.mp h d hd; exact this (hit_ok n hh)
  exact ⟨g1.trans a, g3⟩

/-- The run of an effect or of an expression of the template, `n` deriveds deep. -/
def run {α : Type} (K : Vals C) (n : Nat) (p : Prg C α) (S : Sto C) : Sto C × α × Deps × List Nat := ev K (bring K n) p { S with fail := none, trip := false }

/-- The state in which a run starts. -/
theorem start_step (S : Sto C) : Step K [] S { S with fail := none, trip := false } := flags_step S S.busy S.stuck none false

theorem run_ok {α : Type} {n : Nat} {p : Prg C α} {S : Sto C} (hc : Calm K.toWorlds S.world S.world p) (hw : Wf K S) (hs : (run K n p S).1.Done) :
    EvOk K p S.world S (run K n p S) := by
  have h := ev_ok (bring_ok n) (S := { S with fail := none, trip := false }) hc ((start_step S).wf hw) rfl hs
  exact ⟨⟨(start_step S).trans hw h.ev.step, h.ev.busy, h.ev.kept, h.ev.fine⟩, h.next, h.held, h.known, h.says, h.writes⟩

/-- A run that got an exception of a check changes nothing that was up to date either. -/
theorem run_le {α : Type} {n : Nat} {p : Prg C α} {S : Sto C} (hc : Calm K.toWorlds S.world S.world p) (hw : Wf K S) (hs : (run K n p S).1.stuck = false) :
    EvLe K S.world S (run K n p S) := by
  have h := ev_le (bring_ok n) (S := { S with fail := none, trip := false }) hc ((start_step S).wf hw) rfl hs
  exact ⟨⟨(start_step S).trans hw h.ev.step, h.ev.busy, h.ev.kept, h.ev.fine⟩, h.next, h.fail, h.known, h.writes⟩

/-! ## Event handlers and effects -/

/-- What an event handler and an effect do besides: they write sources and assign deriveds (sec-set), and change objects. -/
def Acts {C α : Type} (W : Worlds C) : C → Prg C α → Prop
  | c, .ret _ => W.good c
  | c, .get s k => s ≠ 0 ∧ W.known c s ∧ ∀ v c', W.At s c c' → Acts W c' (k v)
  | c, .peek s k => (s = 0 → Acts W c (k c)) ∧ (s ≠ 0 → W.known c s ∧ ∀ v c', W.At s c c' → Acts W c' (k v))
  | c, .set s v k => (s = 0 → W.grow c v ∧ W.good v ∧ Acts W v k) ∧ (s ≠ 0 → W.known c s ∧ ∀ c', W.At s c c' → Acts W c' k)

/-- **A program that writes state invalidates nothing but what depends on its writes** (sec-set, sec-markreactions): the signals that it
    reports as written are all that MarkReactions needs, and the state stays one that the operations make. This holds also if a read gives the exception of a check. -/
theorem acts_ok {α : Type} {br : Br C} (hb : BrOk K br) : ∀ {p : Prg C α} {S : Sto C}, Acts K.toWorlds S.world p → Wf K S → S.fail = none →
    (ev K br p S).1.stuck = false → Step K (ev K br p S).2.2.2 S (ev K br p S).1 ∧ (ev K br p S).1.busy = S.busy ∧ (ev K br p S).1.fail = none
  | .ret a, S, _, _, hf, _ => ⟨.refl S, rfl, hf⟩
  | .get s k, S, hc, hw, hf, hs => by
    obtain ⟨h0, hk, hc⟩ := hc
    simp only [ev] at hs ⊢
    have h1 : (got br s S).1.stuck = false := not_true fun e => by rw [ev_stuck hb e] at hs; cases hs
    obtain ⟨a1, a2, a3, -⟩ := got_ok hb hw hk hf h1
    have ih := acts_ok hb (p := k (got br s S).2.1) (hc _ _ a2) (a1.step.wf hw) a3 hs
    exact ⟨by simpa using a1.step.trans hw ih.1, ih.2.1.trans a1.busy, ih.2.2⟩
  | .peek s k, S, hc, hw, hf, hs => by
    by_cases h0 : s = 0
    · subst h0
      simp only [ev, ite_true] at hs ⊢
      exact acts_ok hb (p := k (S.val 0)) (hc.1 rfl) hw hf hs
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      have h1 : (got br s S).1.stuck = false := not_true fun e => by rw [ev_stuck hb e] at hs; cases hs
      obtain ⟨a1, a2, a3, -⟩ := got_ok hb hw hk hf h1
      have ih := acts_ok hb (p := k (got br s S).2.1) (hc _ _ a2) (a1.step.wf hw) a3 hs
      exact ⟨by simpa using a1.step.trans hw ih.1, ih.2.1.trans a1.busy, ih.2.2⟩
  | .set s v k, S, hc, hw, hf, hs => by
    by_cases h0 : s = 0
    · subst h0
      obtain ⟨hg, hv, hc⟩ := hc.1 rfl
      simp only [ev, ite_true] at hs ⊢
      have hm := move_step (S := S) hg hv
      have ih := acts_ok hb (p := k) (S := S.move v) (by simpa [Sto.move, Sto.world] using hc) (hm.wf hw) hf hs
      exact ⟨by simpa using hm.trans hw ih.1, ih.2⟩
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      obtain ⟨f1, f2, f3, -⟩ := set_flags (K := K) (force br s 1000 S) s v
      have h1 : (force br s 1000 S).stuck = false := not_true fun e => by rw [ev_stuck hb (f1.trans e)] at hs; cases hs
      obtain ⟨a1, a2, a3, -⟩ := force_ok hb hw hk hf h1
      have hw1 := a1.step.wf hw
      have hm := set_step hw1 h0 v
      have hwd : ((force br s 1000 S).set K s v).1.world = (force br s 1000 S).world := by
        unfold Sto.set; split
        · rfl
        · simp [Sto.asg, Sto.put, Sto.world, Ne.symm h0]
      have ih := acts_ok hb (p := k) (S := ((force br s 1000 S).set K s v).1) (by rw [hwd]; exact hc _ a2) (hm.wf hw1) (f3.trans a3) hs
      refine ⟨?_, ih.2.1.trans (f2.trans a1.busy), ih.2.2⟩
      have := a1.step.trans hw (hm.trans hw1 ih.1)
      split
      · rename_i h; simpa [h] using this
      · rename_i h; simpa [h] using this

end SvelteReactivity.Pkg00Front30
