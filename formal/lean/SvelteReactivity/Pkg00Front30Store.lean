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
    WriteVersion (sec-newversion); the deriveds that are running; and whether an evaluation could not be finished. -/
structure Sto (C : Type) where
  val : Nat → C
  ver : Nat → Nat
  dd : Nat → Option Deps
  /-- The value of the derived was assigned (step 6 of sec-internalset), and its function has not run since. -/
  over : Nat → Bool
  now : Nat
  busy : List Nat
  stuck : Bool

/-- The world. -/
def Sto.world (S : Sto C) : C := S.val 0

/-- A new world: no signal has a new version. -/
def Sto.move (S : Sto C) (w : C) : Sto C := { S with val := fun y => if y = 0 then w else S.val y }

/-- A new content and a new version (step 5 of sec-internalset). -/
def Sto.put (S : Sto C) (s : Nat) (v : C) : Sto C :=
  { S with val := fun y => if y = s then v else S.val y, ver := fun y => if y = s then S.now + 1 else S.ver y, now := S.now + 1 }

/-- A write by a program: a new content that a program gave and no function (sec-assignderived; steps 5 and 6 of sec-internalset). -/
def Sto.asg (S : Sto C) (s : Nat) (v : C) : Sto C := { S.put s v with over := fun y => if y = s then true else S.over y }

variable (K : Vals C)

/-- InternalSet (sec-internalset): an equal value is no change. The last component is whether the signal has a new version. -/
def Sto.set (S : Sto C) (s : Nat) (v : C) : Sto C × Bool := if K.same s (S.val s) v then (S, false) else (S.asg s v, true)

/-- SetDerivedValue and CommitDependencies (sec-setderivedvalue, sec-commitdependencies): each dependency once. The value is no assigned one any more. -/
def commit (s : Nat) (r : Sto C × C × Deps) : Sto C :=
  let S := r.1
  let S' := if (S.dd s).isSome && K.same s (S.val s) r.2.1 then S else S.put s r.2.1
  { S' with dd := fun y => if y = s then some r.2.2.eraseDups else S.dd y, over := fun y => if y = s then false else S.over y }

/-- What brings a signal up to date before it is read. -/
abbrev Br (C : Type) := Nat → Sto C → Sto C

/-- The run of a program: the state, the result, the dependencies (sec-get, sec-adddependency), and the signals that it wrote. A derived
    is brought up to date before a program assigns it, so that its dependencies are those that end the assigned value (step 2 of sec-assignderived). -/
def ev {α : Type} (br : Br C) : Prg C α → Sto C → Sto C × α × Deps × List Nat
  | .ret a, S => (S, a, [], [])
  | .get s k, S =>
    let S' := br s S
    let r := ev br (k (S'.val s)) S'
    (r.1, r.2.1, (s, S'.ver s) :: r.2.2.1, r.2.2.2)
  | .peek s k, S => if s = 0 then ev br (k (S.val 0)) S else let S' := br s S; ev br (k (S'.val s)) S'
  | .set s v k, S =>
    if s = 0 then ev br k (S.move v) else
      let q := (br s S).set K s v
      let r := ev br k q.1
      (r.1, r.2.1, r.2.2.1, if q.2 then s :: r.2.2.2 else r.2.2.2)

/-- Step 4 of IsDirty (sec-isdirty): the dependencies in order, each brought up to date, until one has another version. -/
def chk (br : Br C) : Deps → Sto C → Sto C × Bool
  | [], S => (S, false)
  | d :: ds, S => let S' := br d.1 S; if S'.ver d.1 = d.2 then chk br ds S' else (S', true)

/-- UpdateDerived (sec-updatederived), at most `n` deriveds deep. A source is up to date. -/
def bring : Nat → Br C
  | 0, s, S => match K.der (S.val 0) s with
    | none => S
    | some _ => { S with stuck := true }
  | n + 1, s, S => match K.der (S.val 0) s with
    | none => S
    | some p =>
      if S.busy.contains s then { S with stuck := true } else
        let S0 := { S with busy := s :: S.busy }
        let q := match S.dd s with
          | none => (S0, true)
          | some ds => chk (bring n) ds S0
        let S2 := if q.2 then (let r := ev K (bring n) p q.1; commit K s (r.1, r.2.1, r.2.2.1)) else q.1
        { S2 with busy := S.busy }

/-! ## Up to date -/

variable {K}

/-- The signal exists and is up to date: a source, or a derived that has run and whose dependencies are up to date and have the versions
    that it read (sec-isdirty). -/
inductive Fresh (K : Vals C) (S : Sto C) : Nat → Prop
  | src {s : Nat} : K.known S.world s → K.der S.world s = none → Fresh K S s
  | der {s : Nat} {p : Prg C C} {ds : Deps} : K.known S.world s → K.der S.world s = some p → S.dd s = some ds → (∀ d ∈ ds, S.ver d.1 = d.2) →
      (∀ d ∈ ds, Fresh K S d.1) → Fresh K S s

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

/-- The state is one that the operations make. -/
structure Wf (K : Vals C) (S : Sto C) : Prop where
  good : K.good S.world
  le : ∀ s, S.ver s ≤ S.now
  der : ∀ s ds, S.dd s = some ds → s ≠ 0 ∧ K.known S.world s ∧ ∃ p, K.der S.world s = some p ∧ Hist K S p s ds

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

theorem Fresh.known {S : Sto C} {s : Nat} (h : Fresh K S s) : K.known S.world s := by cases h <;> assumption

theorem Fresh.deps {S : Sto C} (hw : Wf K S) {s : Nat} {ds : Deps} (h : Fresh K S s) (hd : S.dd s = some ds) :
    ∀ d ∈ ds, S.ver d.1 = d.2 ∧ Fresh K S d.1 := by
  cases h with
  | src _ h => obtain ⟨-, -, p, hp, -⟩ := hw.der s ds hd; rw [h] at hp; cases hp
  | der _ _ h1 h2 h3 => rw [hd] at h1; cases h1; exact fun d hd => ⟨h2 d hd, h3 d hd⟩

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
theorem Fresh.move {S S' : Sto C} (hg : K.grow S.world S'.world) (hv : ∀ s, S'.ver s = S.ver s) (hd : ∀ s, S'.dd s = S.dd s) {s : Nat} (h : Fresh K S s) :
    Fresh K S' s := by
  induction h with
  | src hk hn => exact .src (K.known_grow hg hk) (by rw [K.der_grow hg hk]; exact hn)
  | der hk hn h1 h2 _ ih => exact .der (K.known_grow hg hk) (by rw [K.der_grow hg hk]; exact hn) (by rw [hd]; exact h1) (fun d hm => by rw [hv]; exact h2 d hm) ih

theorem Wf.move' {S S' : Sto C} (hw : Wf K S) (hg : Grow K S S') (hw' : K.good S'.world) (hl : ∀ s, S'.ver s ≤ S'.now) (hd : ∀ s, S'.dd s = S.dd s)
    (ho : ∀ s, S'.over s = S.over s) (hv : ∀ s ds, S.dd s = some ds → S'.val s = S.val s) : Wf K S' := by
  refine ⟨hw', hl, fun s ds h => ?_⟩
  rw [hd] at h
  obtain ⟨h0, hk, p, hp, hh⟩ := hw.der s ds h
  exact ⟨h0, K.known_grow hg.world hk, p, by rw [K.der_grow hg.world hk]; exact hp, hh.grow hg (hv s ds h) (ho s)⟩

theorem move_step {S : Sto C} {w : C} (hg : K.grow S.world w) (hw : K.good w) : Step K [] S (S.move w) := by
  have g : Grow K S (S.move w) := ⟨fun _ => Nat.le_refl _, fun s h0 _ => by simp [Sto.move, h0], Nat.le_refl _, by simpa [Sto.move, Sto.world] using hg⟩
  exact ⟨g, fun s hf _ => ⟨rfl, rfl, hf.move g.world (fun _ => rfl) fun _ => rfl⟩, fun h => h.move' g (by simpa [Sto.move, Sto.world] using hw) h.le (fun _ => rfl) (fun _ => rfl)
    fun s ds hd => by simp [Sto.move, (h.der s ds hd).1]⟩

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
    | @src y hk hn =>
      intro hh
      have hy : y ≠ s := fun e => hh ⟨s, List.mem_singleton_self _, e ▸ .self⟩
      exact ⟨by simp [Sto.asg, Sto.put, hy], rfl, .src (by rw [hwd]; exact hk) (by rw [hwd]; exact hn)⟩
    | @der y p ds hk hn hd h1 h2 ih =>
      intro hh
      have hy : y ≠ s := fun e => hh ⟨s, List.mem_singleton_self _, e ▸ .self⟩
      have hn' : ∀ d ∈ ds, ¬ Hit S [s] d.1 := fun d hm ⟨w, hw, hr⟩ => hh ⟨w, hw, .der hd hm hr⟩
      exact ⟨by simp [Sto.asg, Sto.put, hy], rfl, .der (by rw [hwd]; exact hk) (by rw [hwd]; exact hn) hd (fun d hm => (ih d hm (hn' d hm)).1.trans (h1 d hm))
        fun d hm => (ih d hm (hn' d hm)).2.2⟩
  · have := hw.le y; simp only [Sto.asg, Sto.put]; split <;> omega
  · obtain ⟨g0, hk, p, hp, hh⟩ := hw.der y ds hd
    refine ⟨g0, by rw [hwd]; exact hk, p, by rw [hwd]; exact hp, ?_⟩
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

/-! ## Evaluations -/

/-- What an evaluation that was finished does to the state: nothing that was up to date changes, no running derived is touched, and the
    objects that existed stay as they are. -/
structure Ev (K : Vals C) (S S' : Sto C) : Prop where
  step : Step K [] S S'
  busy : S'.busy = S.busy
  kept : ∀ s ∈ S.busy, S'.dd s = S.dd s ∧ S'.ver s = S.ver s
  fine : S.stuck = false

theorem Ev.trans {S S1 S2 : Sto C} (hw : Wf K S) (h : Ev K S S1) (k : Ev K S1 S2) : Ev K S S2 :=
  ⟨h.step.trans hw k.step, k.busy.trans h.busy, fun s hs => by
    obtain ⟨a, b⟩ := k.kept s (by rw [h.busy]; exact hs); obtain ⟨c, d⟩ := h.kept s hs; exact ⟨a.trans c, b.trans d⟩, h.fine⟩

/-- What brings a signal up to date does so, if it finishes. -/
structure BrOk (K : Vals C) (br : Br C) : Prop where
  stick : ∀ s S, S.stuck = true → (br s S).stuck = true
  ok : ∀ s S, Wf K S → K.known S.world s → (br s S).stuck = false → Ev K S (br s S) ∧ K.At s S.world (br s S).world ∧ Fresh K (br s S) s

theorem ev_stuck {α : Type} {br : Br C} (hb : BrOk K br) : ∀ {p : Prg C α} {S : Sto C}, S.stuck = true → (ev K br p S).1.stuck = true
  | .ret _, _, h => h
  | .get s k, S, h => ev_stuck hb (p := k _) (hb.stick s S h)
  | .peek s k, S, h => by
    simp only [ev]
    split
    · exact ev_stuck hb (p := k _) h
    · exact ev_stuck hb (p := k _) (hb.stick s S h)
  | .set s v k, S, h => by
    simp only [ev]
    split
    · exact ev_stuck hb (p := k) h
    · refine ev_stuck hb (p := k) ?_
      have := hb.stick s S h
      unfold Sto.set; split <;> exact this

/-- The dependencies are up to date and have the versions that were read. -/
def Held (K : Vals C) (S : Sto C) (ds : Deps) : Prop := ∀ d ∈ ds, S.ver d.1 = d.2 ∧ Fresh K S d.1

theorem Held.step {S S' : Sto C} {ds : Deps} (h : Held K S ds) (k : Step K [] S S') : Held K S' ds := fun d hd => by
  obtain ⟨h1, h2⟩ := h d hd
  obtain ⟨g1, -, -, g3⟩ := k.same h2
  exact ⟨g1.trans h1, g3⟩

/-- What the run of a program gives. -/
structure EvOk {α : Type} (K : Vals C) (p : Prg C α) (c0 : C) (S : Sto C) (r : Sto C × α × Deps × List Nat) : Prop where
  ev : Ev K S r.1
  next : K.Next c0 r.1.world
  held : Held K r.1 r.2.2.1
  known : ∀ d ∈ r.2.2.1, d.1 ≠ 0
  says : ∃ rs, Says K.At r.1.val p S.world rs r.2.1 r.1.world ∧ rs.tracked = r.2.2.1.map (·.1)
  writes : r.2.2.2 = []

/-- **An evaluation reads exactly what it records, and gives the value for the present signals** (sec-get, sec-updatereaction). For every
    program that only evaluates (`Calm`): if the run finishes, then for the values that the signals have at its end the program says the same
    result and the same reads; the tracked reads are the dependencies, in order; each of them is up to date and has the recorded version. -/
theorem ev_ok {α : Type} {br : Br C} (hb : BrOk K br) {c0 : C} : ∀ {p : Prg C α} {S : Sto C}, Calm K.toWorlds c0 S.world p → Wf K S →
    (ev K br p S).1.stuck = false → EvOk K p c0 S (ev K br p S)
  | .ret a, S, hc, _, hs => ⟨⟨.refl S, rfl, fun _ _ => ⟨rfl, rfl⟩, hs⟩, hc, by simp [ev, Held], by simp [ev], ⟨[], .ret a _, rfl⟩, rfl⟩
  | .get s k, S, hc, hw, hs => by
    obtain ⟨h0, hk, hc⟩ := hc
    simp only [ev] at hs ⊢
    -- the signal is brought up to date; that did not set `stuck`, since `stuck` stays set
    have h1 : (br s S).stuck = false := by
      cases h : (br s S).stuck with
      | false => rfl
      | true => rw [ev_stuck hb h] at hs; cases hs
    obtain ⟨a1, a2, a3⟩ := hb.ok s S hw hk h1
    have ih := ev_ok hb (p := k ((br s S).val s)) (hc _ _ a2) (a1.step.wf hw) hs
    generalize ev K br (k ((br s S).val s)) (br s S) = r at ih
    obtain ⟨b1, b2, b3, b4⟩ := ih.ev.step.same a3
    refine ⟨a1.trans hw ih.ev, ih.next, fun d hd => ?_, fun d hd => ?_, ?_, ih.writes⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨b1, b4⟩
      · exact ih.held d hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact h0
      · exact ih.known d hd
    · obtain ⟨rs, e1, e2⟩ := ih.says
      exact ⟨_, .get h0 a2 (by rw [b2 h0]; exact e1), by simp only [Reads.tracked] at e2 ⊢; simp [e2]⟩
  | .peek s k, S, hc, hw, hs => by
    by_cases h0 : s = 0
    · subst h0
      simp only [ev, ite_true] at hs ⊢
      have ih := ev_ok hb (p := k (S.val 0)) (hc.1 rfl) hw hs
      obtain ⟨rs, e1, e2⟩ := ih.says
      exact ⟨ih.ev, ih.next, ih.held, ih.known, ⟨rs, .world e1, e2⟩, ih.writes⟩
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      have h1 : (br s S).stuck = false := by
        cases h : (br s S).stuck with
        | false => rfl
        | true => rw [ev_stuck hb h] at hs; cases hs
      obtain ⟨a1, a2, a3⟩ := hb.ok s S hw hk h1
      have ih := ev_ok hb (p := k ((br s S).val s)) (hc _ _ a2) (a1.step.wf hw) hs
      generalize ev K br (k ((br s S).val s)) (br s S) = r at ih
      obtain ⟨b1, b2, b3, b4⟩ := ih.ev.step.same a3
      obtain ⟨rs, e1, e2⟩ := ih.says
      exact ⟨a1.trans hw ih.ev, ih.next, ih.held, ih.known, ⟨_, .look h0 a2 (by rw [b2 h0]; exact e1), by simp only [Reads.tracked] at e2 ⊢; simp [e2]⟩, ih.writes⟩
  | .set s v k, S, hc, hw, hs => by
    obtain ⟨rfl, hg, hv, -, hc⟩ := hc
    simp only [ev, ite_true] at hs ⊢
    have hm := move_step (S := S) hg hv
    have ih := ev_ok hb (p := k) (S := S.move v) (by simpa [Sto.move, Sto.world] using hc) (hm.wf hw) hs
    obtain ⟨rs, e1, e2⟩ := ih.says
    exact ⟨Ev.trans hw ⟨hm, rfl, fun _ _ => ⟨rfl, rfl⟩, ih.ev.fine⟩ ih.ev, ih.next, ih.held, ih.known, ⟨rs, .put (by simpa [Sto.move, Sto.world] using e1), e2⟩, ih.writes⟩

theorem Calm.bring_world {S : Sto C} {b : List Nat} : ({ S with busy := b } : Sto C).world = S.world := rfl

theorem busy_step (S : Sto C) (b : List Nat) : Step K [] S { S with busy := b } := by
  have g : Grow K S { S with busy := b } := ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, K.grow_refl _⟩
  exact ⟨g, fun s hf _ => ⟨rfl, rfl, hf.move g.world (fun _ => rfl) fun _ => rfl⟩, fun h => h.move' g h.good h.le (fun _ => rfl) (fun _ => rfl) fun _ _ _ => rfl⟩

theorem chk_stuck {br : Br C} (hb : BrOk K br) : ∀ (ds : Deps) {S : Sto C}, S.stuck = true → (chk br ds S).1.stuck = true
  | [], _, h => h
  | d :: ds, S, h => by
    simp only [chk]
    split
    · exact chk_stuck hb ds (hb.stick _ _ h)
    · exact hb.stick _ _ h

/-- What the check of dependencies gives (step 4 of sec-isdirty). -/
theorem chk_ok {br : Br C} (hb : BrOk K br) : ∀ {ds : Deps} {S : Sto C}, Wf K S → (∀ d ∈ ds, K.known S.world d.1) → (chk br ds S).1.stuck = false →
    Ev K S (chk br ds S).1 ∧ K.Next S.world (chk br ds S).1.world ∧ ((chk br ds S).2 = false → Held K (chk br ds S).1 ds) ∧
      ((chk br ds S).2 = true → ∃ d ∈ ds, (chk br ds S).1.ver d.1 ≠ d.2)
  | [], S, hw, _, hs => ⟨⟨.refl S, rfl, fun _ _ => ⟨rfl, rfl⟩, hs⟩, ⟨K.later_refl _, hw.good⟩, fun _ _ h => (by cases h), by simp [chk]⟩
  | d :: ds, S, hw, hk, hs => by
    simp only [chk] at hs ⊢
    have h1 : (br d.1 S).stuck = false := by
      cases h : (br d.1 S).stuck with
      | false => rfl
      | true => split at hs
                · rw [chk_stuck hb ds h] at hs; cases hs
                · rw [h] at hs; cases hs
    obtain ⟨a1, a2, a3⟩ := hb.ok d.1 S hw (hk d List.mem_cons_self) h1
    split
    · rename_i hv
      rw [ite_eq_left hv] at hs
      obtain ⟨b1, b2, b3, b4⟩ := chk_ok hb (a1.step.wf hw) (fun x hx => K.known_grow a1.step.grow.world (hk x (List.mem_cons_of_mem _ hx))) hs
      refine ⟨a1.trans hw b1, ⟨K.later_trans a2.1 b2.1, b2.2⟩, fun hf x hx => ?_, fun ht => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨c1, -, -, c4⟩ := b1.step.same a3; exact ⟨c1.trans hv, c4⟩
        · exact b3 hf x hx
      · obtain ⟨x, hx, h⟩ := b4 ht; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · rename_i hv
      exact ⟨a1, ⟨a2.1, a2.2.1⟩, by simp, fun _ => ⟨d, List.mem_cons_self, hv⟩⟩

theorem commit_other {s : Nat} {r : Sto C × C × Deps} {y : Nat} (h : y ≠ s) :
    (commit K s r).val y = r.1.val y ∧ (commit K s r).ver y = r.1.ver y ∧ (commit K s r).dd y = r.1.dd y ∧ (commit K s r).over y = r.1.over y := by
  unfold commit; dsimp only; split <;> simp [Sto.put, h]

/-- The derived that a run of its function commits. -/
theorem commit_ok {s : Nat} (h0 : s ≠ 0) {p : Prg C C} {S : Sto C} {c0 : C} {q : Sto C × C × Deps × List Nat} (hw : Wf K q.1) (hS : K.good c0)
    (hsw : S.world = c0) (h : EvOk K p c0 S q) (hk : K.known q.1.world s) (hp : K.der q.1.world s = some p) (hn : ¬ Fresh K q.1 s) :
    let S2 := commit K s (q.1, q.2.1, q.2.2.1)
    S2.world = q.1.world ∧ S2.stuck = q.1.stuck ∧ S2.busy = q.1.busy ∧ Wf K S2 ∧ Grow K q.1 S2 ∧ Fresh K S2 s ∧
      ∀ y, Fresh K q.1 y → S2.ver y = q.1.ver y ∧ S2.dd y = q.1.dd y ∧ Fresh K S2 y := by
  intro S2
  have co : ∀ {y}, y ≠ s → S2.val y = q.1.val y ∧ S2.ver y = q.1.ver y ∧ S2.dd y = q.1.dd y := fun h => ⟨(commit_other h).1, (commit_other h).2.1, (commit_other h).2.2.1⟩
  have hdd : S2.dd s = some q.2.2.1.eraseDups := by simp [S2, commit]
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
    | @src y a b =>
      have hne : y ≠ s := by rintro rfl; exact hn (.src a b)
      exact ⟨(co hne).2.1, (co hne).2.2, .src (by rw [hwd]; exact a) (by rw [hwd]; exact b)⟩
    | @der y p ds a b h1 h2 h3 ih =>
      have hne : y ≠ s := by rintro rfl; exact hn (.der a b h1 h2 h3)
      exact ⟨(co hne).2.1, (co hne).2.2, .der (by rw [hwd]; exact a) (by rw [hwd]; exact b) ((co hne).2.2.trans h1)
        (fun d hd => (ih d hd).1.trans (h2 d hd)) fun d hd => (ih d hd).2.2⟩
  have hdup : ∀ {d}, d ∈ q.2.2.1.eraseDups → d ∈ q.2.2.1 := fun h => List.mem_eraseDups.mp h
  have hd : ∀ d ∈ q.2.2.1, d.1 ≠ s := fun d hd e => hn (e ▸ (h.held d hd).2)
  refine ⟨hwd, by simp only [S2, commit]; split <;> rfl, by simp only [S2, commit]; split <;> rfl, ⟨by rw [hwd]; exact hw.good, fun y => ?_, fun y ds hy => ?_⟩, hg,
    .der (by rw [hwd]; exact hk) (by rw [hwd]; exact hp) hdd (fun d hm => (co (hd d (hdup hm))).2.1.trans (h.held d (hdup hm)).1) fun d hm => (hf _ (h.held d (hdup hm)).2).2.2, hf⟩
  · by_cases hy : y = s
    · subst hy; rcases hv with ⟨h, -, -, k⟩ | ⟨h, -, k⟩ <;> omega
    · rw [(co hy).2.1]; exact Nat.le_trans (hw.le y) hnow
  · by_cases hys : y = s
    · subst hys
      rw [hdd] at hy; cases hy
      refine ⟨h0, by rw [hwd]; exact hk, p, by rw [hwd]; exact hp, ?_⟩
      obtain ⟨rs, e1, e2⟩ := h.says
      refine ⟨q.1.val, S.world, q.1.world, q.2.1, rs, e1, fun y => by rw [e2]; simp [List.mem_eraseDups], ?_, by rw [hsw]; exact hS, by rw [hwd]; exact K.grow_refl _, fun d hm => ?_⟩
      · refine fun _ => ?_
        rcases hv with ⟨-, a, b, -⟩ | ⟨-, a, -⟩
        · rw [a]; exact .inr b
        · exact .inl a
      · have hm := hdup hm
        obtain ⟨a, b⟩ := h.held d hm
        have := co (hd d hm)
        exact ⟨h.known d hm, by rw [hwd]; exact b.known, by rw [this.2.1]; omega, fun _ => this.1.symm⟩
    · rw [(co hys).2.2] at hy
      obtain ⟨a, b, p', c, e⟩ := hw.der y ds hy
      exact ⟨a, by rw [hwd]; exact b, p', by rw [hwd]; exact c, e.grow hg (co hys).1 (commit_other hys).2.2.2⟩

/-- **A derived is brought up to date** (sec-updatederived), if this finishes: it is up to date afterwards, what was up to date stays as
    it is, and no object that existed changes. -/
theorem bring_ok : ∀ n, BrOk K (bring K n)
  | 0 => by
    refine ⟨fun s S h => ?_, fun s S hw hk hs => ?_⟩
    · simp only [bring]; split
      · exact h
      · rfl
    · cases hd : K.der S.world s with
      | none =>
        have e : bring K 0 s S = S := by simp only [bring]; rw [show K.der (S.val 0) s = none from hd]
        rw [e] at hs ⊢
        exact ⟨⟨.refl S, rfl, fun _ _ => ⟨rfl, rfl⟩, hs⟩, ⟨K.later_refl _, hw.good, fun _ => rfl⟩, .src hk hd⟩
      | some p =>
        have e : (bring K 0 s S).stuck = true := by simp only [bring]; rw [show K.der (S.val 0) s = some p from hd]
        rw [e] at hs; cases hs
  | n + 1 => by
    have ih := bring_ok n
    refine ⟨fun s S h => ?_, fun s S hw hk hs => ?_⟩
    · simp only [bring]
      split
      · exact h
      · split
        · rfl
        · have h1 : ∀ q : Sto C × Bool, q.1.stuck = true → ∀ p b, ({ (if q.2 = true then (let r := ev K (bring K n) p q.1; commit K s (r.1, r.2.1, r.2.2.1)) else q.1) with busy := b } : Sto C).stuck = true := by
            intro q hq p b
            dsimp only
            split
            · have : (commit K s ((ev K (bring K n) p q.1).1, (ev K (bring K n) p q.1).2.1, (ev K (bring K n) p q.1).2.2.1)).stuck = (ev K (bring K n) p q.1).1.stuck := by
                simp only [commit]; split <;> rfl
              rw [this]; exact ev_stuck ih hq
            · exact hq
          apply h1
          split
          · exact h
          · exact chk_stuck ih _ h
    · cases hd : K.der S.world s with
      | none =>
        have e : bring K (n + 1) s S = S := by simp only [bring]; rw [show K.der (S.val 0) s = none from hd]
        rw [e] at hs ⊢
        exact ⟨⟨.refl S, rfl, fun _ _ => ⟨rfl, rfl⟩, hs⟩, ⟨K.later_refl _, hw.good, fun _ => rfl⟩, .src hk hd⟩
      | some p =>
        by_cases hb : S.busy.contains s = true
        · have e : (bring K (n + 1) s S).stuck = true := by simp only [bring]; rw [show K.der (S.val 0) s = some p from hd]; simp only [hb, ite_true]
          rw [e] at hs; cases hs
        · have h0 := K.known_ne hk
          have hbs : s ∉ S.busy := by simpa using hb
          have hb' : S.busy.contains s = false := by simpa using hb
          -- the state in which `s` runs, and the check of its dependencies
          have hS0 := busy_step (K := K) S (s :: S.busy)
          have hw0 := hS0.wf hw
          have h1 : ∃ q : Sto C × Bool, bring K (n + 1) s S = { (if q.2 = true then (let r := ev K (bring K n) p q.1; commit K s (r.1, r.2.1, r.2.2.1)) else q.1) with busy := S.busy } ∧
              (q.1.stuck = false → Ev K { S with busy := s :: S.busy } q.1 ∧ K.Next S.world q.1.world ∧ (q.2 = false → Fresh K q.1 s) ∧
                (q.2 = true → S.dd s = none ∨ ∃ ds, S.dd s = some ds ∧ ∃ d ∈ ds, d.2 < q.1.ver d.1)) := by
            cases hds : S.dd s with
            | none =>
              refine ⟨({ S with busy := s :: S.busy }, true), ?_, fun hs => ?_⟩
              · simp only [bring]; rw [show K.der (S.val 0) s = some p from hd]; simp only [hb', hds]; rfl
              · exact ⟨⟨.refl _, rfl, fun _ _ => ⟨rfl, rfl⟩, hs⟩, ⟨K.later_refl _, hw.good⟩, by simp, fun _ => .inl rfl⟩
            | some ds =>
              refine ⟨chk (bring K n) ds { S with busy := s :: S.busy }, ?_, fun hs => ?_⟩
              · simp only [bring]; rw [show K.der (S.val 0) s = some p from hd]; simp only [hb', hds]; rfl
              · obtain ⟨-, -, p', -, σ, _, _, _, _, -, -, -, -, -, hh⟩ := hw.der s ds hds
                obtain ⟨a1, a2, a3, a4⟩ := chk_ok ih hw0 (fun d hm => (hh d hm).2.1) hs
                refine ⟨a1, a2, fun hf => ?_, fun ht => .inr ⟨ds, rfl, ?_⟩⟩
                · have hh := a3 hf
                  refine .der (K.known_grow a1.step.grow.world hk) (by rw [K.der_grow a1.step.grow.world hk]; exact hd) ((a1.kept s List.mem_cons_self).1.trans hds) (fun d hm => (hh d hm).1) fun d hm => (hh d hm).2
                · obtain ⟨d, hm, hne⟩ := a4 ht
                  have : S.ver d.1 ≤ _ := a1.step.grow.ver d.1
                  exact ⟨d, hm, by have := (hh d hm).2.2.1; omega⟩
          obtain ⟨q, e, hq⟩ := h1
          rw [e] at hs ⊢
          -- back to the running deriveds of before
          have fin : ∀ S2 : Sto C, S2.stuck = false → Step K [] S S2 → (∀ y ∈ S.busy, S2.dd y = S.dd y ∧ S2.ver y = S.ver y) → S.stuck = false → K.Next S.world S2.world → Fresh K S2 s →
              Ev K S { S2 with busy := S.busy } ∧ K.At s S.world ({ S2 with busy := S.busy } : Sto C).world ∧ Fresh K { S2 with busy := S.busy } s := by
            intro S2 _ hst hkp hfi hnx hfr
            exact ⟨⟨hst.trans hw (busy_step S2 S.busy), rfl, hkp, hfi⟩, ⟨hnx.1, hnx.2, fun h => by rw [hd] at h; cases h⟩, ((busy_step S2 S.busy).same hfr).2.2.2⟩
          cases hq2 : q.2 with
          | false =>
            simp only [hq2, Bool.false_eq_true, ite_false] at hs ⊢
            obtain ⟨b1, b2, b3, -⟩ := hq hs
            exact fin _ hs (hS0.trans hw b1.step) (fun y hy => b1.kept y (List.mem_cons_of_mem _ hy)) b1.fine b2 (b3 hq2)
          | true =>
            simp only [hq2, ite_true] at hs ⊢
            have hs' : (ev K (bring K n) p q.1).1.stuck = false := by
              have : ∀ r : Sto C × C × Deps, (commit K s r).stuck = r.1.stuck := fun r => by simp only [commit]; split <;> rfl
              rw [this] at hs; exact hs
            have hqs : q.1.stuck = false := by
              cases h : q.1.stuck with
              | false => rfl
              | true => rw [ev_stuck ih h] at hs'; cases hs'
            obtain ⟨b1, b2, -, b4⟩ := hq hqs
            have hw1 := b1.step.wf hw0
            have hk1 : K.known q.1.world s := K.known_grow b1.step.grow.world hk
            have hd1 : K.der q.1.world s = some p := by rw [K.der_grow b1.step.grow.world hk]; exact hd
            have h := ev_ok ih (K.der_calm hw1.good hd1) hw1 hs'
            generalize ev K (bring K n) p q.1 = r at h hs' hs
            have hdr : r.1.dd s = S.dd s := (h.ev.kept s (by rw [b1.busy]; exact List.mem_cons_self)).1.trans (b1.kept s List.mem_cons_self).1
            have hn : ¬ Fresh K r.1 s := by
              intro hf
              cases hf with
              | src hk' hn => rw [K.der_grow h.ev.step.grow.world hk1, hd1] at hn; cases hn
              | der _ _ h1 h2 _ =>
                rw [hdr] at h1
                rcases b4 hq2 with hx | ⟨ds, hx, d, hm, hl⟩
                · rw [hx] at h1; cases h1
                · rw [hx] at h1; cases h1
                  have := h2 d hm; have := h.ev.step.grow.ver d.1; omega
            have hw2 := h.ev.step.wf hw1
            obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := commit_ok (K := K) (S := q.1) h0 hw2 hw1.good rfl h (K.known_grow h.ev.step.grow.world hk1)
              (by rw [K.der_grow h.ev.step.grow.world hk1]; exact hd1) hn
            have hSr : Step K [] S r.1 := (hS0.trans hw b1.step).trans hw h.ev.step
            refine fin _ hs ⟨hSr.grow.trans c5, fun y hf _ => ?_, fun _ => c4⟩ (fun y hy => ?_) b1.fine (by rw [c1]; exact ⟨K.later_trans b2.1 h.next.1, h.next.2⟩) c6
            · obtain ⟨g1, -, g3, g4⟩ := hSr.same hf
              obtain ⟨k1, k2, k3⟩ := c7 y g4
              exact ⟨k1.trans g1, k2.trans g3, k3⟩
            · have hne : y ≠ s := by rintro rfl; exact hbs hy
              obtain ⟨g1, g2⟩ := h.ev.kept y (by rw [b1.busy]; exact List.mem_cons_of_mem _ hy)
              obtain ⟨g3, g4⟩ := b1.kept y (List.mem_cons_of_mem _ hy)
              have := commit_other (K := K) (r := (r.1, r.2.1, r.2.2.1)) hne
              exact ⟨this.2.2.1.trans (g1.trans g3), this.2.1.trans (g2.trans g4)⟩

/-- **A derived has the value of its expression** (sec-updatederived): one that is up to date holds, up to [[Equals]], the result of an
    evaluation of its function whose tracked reads have the values that the signals have now, and are up to date. If a program has assigned its value, the evaluation is the one
    before the assignment, and its reads are what the assigned value lasts for (step 2 of sec-isdirty). -/
theorem derived_current {S : Sto C} (hw : Wf K S) {s : Nat} {p : Prg C C} (hp : K.der S.world s = some p) (hf : Fresh K S s) :
    ∃ (σ : Nat → C) (c0 c1 x : C) (rs : Reads), Says K.At σ p c0 rs x c1 ∧ (S.over s = false → K.Near s (S.val s) x) ∧ K.good c0 ∧ K.grow c1 S.world ∧
      ∀ r ∈ rs.tracked, σ r = S.val r ∧ Fresh K S r := by
  cases hf with
  | src _ h => rw [hp] at h; cases h
  | der _ hp' hd h1 h2 =>
    rw [hp] at hp'; cases hp'
    obtain ⟨-, -, p', hp', σ, c0, c1, x, rs, e1, e2, e3, e4, e5, e6⟩ := hw.der _ _ hd
    rw [hp] at hp'; cases hp'
    refine ⟨σ, c0, c1, x, rs, e1, e3, e4, e5, fun r hr => ?_⟩
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp ((e2 r).mp hr)
    exact ⟨(e6 d hm).2.2.2 (h1 d hm), h2 d hm⟩

/-! ## MarkReactions -/

/-- Whether a change of `ws` reaches a signal through the dependencies of deriveds (sec-markreactions), at most `n` deep. At the bound the
    answer is yes: the reaction becomes `maybe-dirty`, and the check of its dependencies finds that nothing has changed. -/
def hit (S : Sto C) (ws : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, s => ws.contains s || (match S.dd s with
    | none => false
    | some ds => ds.any fun d => hit S ws n d.1)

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
def run {α : Type} (K : Vals C) (n : Nat) (p : Prg C α) (S : Sto C) : Sto C × α × Deps × List Nat := ev K (bring K n) p S

theorem run_ok {α : Type} {n : Nat} {p : Prg C α} {S : Sto C} (hc : Calm K.toWorlds S.world S.world p) (hw : Wf K S) (hs : (run K n p S).1.stuck = false) :
    EvOk K p S.world S (run K n p S) := ev_ok (bring_ok n) hc hw hs

/-! ## Event handlers and effects -/

/-- What an event handler and an effect do besides: they write sources and assign deriveds (sec-set), and change objects. -/
def Acts {C α : Type} (W : Worlds C) : C → Prg C α → Prop
  | c, .ret _ => W.good c
  | c, .get s k => s ≠ 0 ∧ W.known c s ∧ ∀ v c', W.At s c c' → Acts W c' (k v)
  | c, .peek s k => (s = 0 → Acts W c (k c)) ∧ (s ≠ 0 → W.known c s ∧ ∀ v c', W.At s c c' → Acts W c' (k v))
  | c, .set s v k => (s = 0 → W.grow c v ∧ W.good v ∧ Acts W v k) ∧ (s ≠ 0 → W.known c s ∧ ∀ c', W.At s c c' → Acts W c' k)

/-- **A program that writes state invalidates nothing but what depends on its writes** (sec-set, sec-markreactions): the signals that it
    reports as written are all that MarkReactions needs, and the state stays one that the operations make. -/
theorem acts_ok {α : Type} {br : Br C} (hb : BrOk K br) : ∀ {p : Prg C α} {S : Sto C}, Acts K.toWorlds S.world p → Wf K S →
    (ev K br p S).1.stuck = false → Step K (ev K br p S).2.2.2 S (ev K br p S).1 ∧ (ev K br p S).1.busy = S.busy
  | .ret a, S, _, _, _ => ⟨.refl S, rfl⟩
  | .get s k, S, hc, hw, hs => by
    obtain ⟨h0, hk, hc⟩ := hc
    simp only [ev] at hs ⊢
    have h1 : (br s S).stuck = false := by
      cases h : (br s S).stuck with
      | false => rfl
      | true => rw [ev_stuck hb h] at hs; cases hs
    obtain ⟨a1, a2, a3⟩ := hb.ok s S hw hk h1
    have ih := acts_ok hb (p := k ((br s S).val s)) (hc _ _ a2) (a1.step.wf hw) hs
    exact ⟨by simpa using a1.step.trans hw ih.1, ih.2.trans a1.busy⟩
  | .peek s k, S, hc, hw, hs => by
    by_cases h0 : s = 0
    · subst h0
      simp only [ev, ite_true] at hs ⊢
      exact acts_ok hb (p := k (S.val 0)) (hc.1 rfl) hw hs
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      have h1 : (br s S).stuck = false := by
        cases h : (br s S).stuck with
        | false => rfl
        | true => rw [ev_stuck hb h] at hs; cases hs
      obtain ⟨a1, a2, a3⟩ := hb.ok s S hw hk h1
      have ih := acts_ok hb (p := k ((br s S).val s)) (hc _ _ a2) (a1.step.wf hw) hs
      exact ⟨by simpa using a1.step.trans hw ih.1, ih.2.trans a1.busy⟩
  | .set s v k, S, hc, hw, hs => by
    by_cases h0 : s = 0
    · subst h0
      obtain ⟨hg, hv, hc⟩ := hc.1 rfl
      simp only [ev, ite_true] at hs ⊢
      have hm := move_step (S := S) hg hv
      have ih := acts_ok hb (p := k) (S := S.move v) (by simpa [Sto.move, Sto.world] using hc) (hm.wf hw) hs
      exact ⟨by simpa using hm.trans hw ih.1, ih.2⟩
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      have hsk : ((br s S).set K s v).1.stuck = (br s S).stuck := by unfold Sto.set; split <;> rfl
      have h1 : (br s S).stuck = false := by
        cases h : (br s S).stuck with
        | false => rfl
        | true => rw [ev_stuck hb (hsk.trans h)] at hs; cases hs
      obtain ⟨a1, a2, -⟩ := hb.ok s S hw hk h1
      have hw1 := a1.step.wf hw
      have hm := set_step hw1 h0 v
      have hwd : ((br s S).set K s v).1.world = (br s S).world := by
        unfold Sto.set; split
        · rfl
        · simp [Sto.asg, Sto.put, Sto.world, Ne.symm h0]
      have ih := acts_ok hb (p := k) (S := ((br s S).set K s v).1) (by rw [hwd]; exact hc _ a2) (hm.wf hw1) hs
      refine ⟨?_, ih.2.trans ((show _ = (br s S).busy by unfold Sto.set; split <;> rfl).trans a1.busy)⟩
      have := a1.step.trans hw (hm.trans hw1 ih.1)
      split
      · rename_i h; simpa [h] using this
      · rename_i h; simpa [h] using this

end SvelteReactivity.Pkg00Front30
