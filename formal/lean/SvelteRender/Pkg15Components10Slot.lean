/-
  Annex D.6 (SvelteRender), work package 15-components-10: what UpdateBranchSlot (`MotionU.slotUpd`) does to each unit of a
  slot whose units have different keys. `slot_other`: a unit with another key than the selected one is paused if it was
  shown, and does not change if it is being removed. `slot_kept`: the unit with the selected key is shown, with its content
  updated, whether it was shown or being removed. `slot_new`: if there is none, one unit is created, with that key.
-/
import SvelteRender.Pkg15Components10Inv

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- A step over the units of a slot, in order. -/
def foldS (f : UState F → IUnit → UState F × IUnit) (S : UState F) : List IUnit → UState F × List IUnit
  | [] => (S, [])
  | u :: us => ((foldS f (f S u).1 us).1, (f S u).2 :: (foldS f (f S u).1 us).2)

theorem foldl_foldS (g : UState F × List IUnit → IUnit → UState F × List IUnit) (f : UState F → IUnit → UState F × IUnit)
    (h : ∀ a u, g a u = ((f a.1 u).1, a.2 ++ [(f a.1 u).2])) :
    ∀ (us : List IUnit) (a : UState F × List IUnit), us.foldl g a = ((foldS f a.1 us).1, a.2 ++ (foldS f a.1 us).2)
  | [], a => by simp [foldS]
  | u :: us, a => by
    rw [List.foldl_cons, h, foldl_foldS g f h us]
    simp [foldS]

variable (C : UCtx F)

/-- Step 2: the unit with the key `k` is resumed if it is being removed. -/
def pick (k : Val) (S : UState F) (u : IUnit) : UState F × IUnit := if u.key == k then resumeUnit C S u else (S, u)

/-- Step 4 and the update of the selected content. -/
def settleU (want : Option Val) (upd : UState F → List INode → UState F × List INode) (S : UState F) (u : IUnit) :
    UState F × IUnit :=
  match u.st with
  | .leaving _ => (S, u)
  | .on => if some u.key == want then ((upd S u.kids).1, u.withKids (upd S u.kids).2) else pauseUnit C S none u

/-- The units after steps 2 and 3. -/
def picked (S : UState F) (want : Option Val) (create : UState F → Val → UState F × List INode) (us : List IUnit) :
    UState F × List IUnit :=
  match want with
  | none => (S, us)
  | some k => if us.any (fun u => u.key == k) then foldS (pick C k) S us
    else ((create S k).1, us ++ [.mk k .on none (create S k).2])

theorem slotUpd_eq (S : UState F) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (us : List IUnit) :
    slotUpd C S want create upd us =
      foldS (settleU C want upd) (picked C S want create us).1 (picked C S want create us).2 := by
  unfold slotUpd
  dsimp only
  rw [foldl_foldS _ (settleU C want upd)]
  · rw [List.nil_append]
    have e : (match want with
        | none => (S, us)
        | some k =>
          if us.any (fun u => u.key == k) then
            us.foldl (fun (acc : UState F × List IUnit) (u : IUnit) =>
              if u.key == k then
                match u.st with
                | .leaving _ => ((resumeUnit C acc.1 u).1, acc.2 ++ [(resumeUnit C acc.1 u).2])
                | .on => (acc.1, acc.2 ++ [u])
              else (acc.1, acc.2 ++ [u])) (S, [])
          else ((create S k).1, us ++ [IUnit.mk k .on none (create S k).2])) = picked C S want create us := by
      unfold picked
      split
      · rfl
      · rename_i k
        split
        · rw [foldl_foldS _ (pick C k)]
          · simp
          · rintro ⟨S1, out⟩ ⟨k', st, g, kids⟩
            unfold pick
            simp only [IUnit.key, IUnit.st]
            by_cases hk : (k' == k) = true
            · simp only [hk, ↓reduceIte]
              cases st <;> rfl
            · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        · rfl
    exact congrArg (fun x => foldS (settleU C want upd) x.1 x.2) e
  · rintro ⟨S1, out⟩ ⟨k', st, g, kids⟩
    unfold settleU
    simp only [IUnit.key, IUnit.st]
    by_cases hk : (some k' == want) = true
    · simp only [hk, ↓reduceIte]
      cases st <;> rfl
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases st <;> rfl

variable {C} {T : Nat → Prop}

theorem settleU_on (want : Option Val) (upd : UState F → List INode → UState F × List INode) (S : UState F) (k : Val)
    (g : Option Nat) (kids : List INode) : settleU C want upd S (.mk k .on g kids) =
      if (some k == want) = true then ((upd S kids).1, .mk k .on g (upd S kids).2) else pauseUnit C S none (.mk k .on g kids) := rfl

/-- Every unit is visited, in a state between the first and the last one. -/
theorem foldS_at (f : UState F → IUnit → UState F × IUnit) (Q : IUnit → Prop)
    (hf : ∀ S u, S.failed = false → Q u → Via T S (f S u).1) :
    ∀ (us : List IUnit) (S : UState F), S.failed = false → (∀ u ∈ us, Q u) → Via T S (foldS f S us).1 ∧
      (∀ u ∈ us, ∃ S1, Via T S S1 ∧ (f S1 u).2 ∈ (foldS f S us).2 ∧ Via T (f S1 u).1 (foldS f S us).1) ∧
      (∀ u' ∈ (foldS f S us).2, ∃ u ∈ us, ∃ S1, Via T S S1 ∧ u' = (f S1 u).2 ∧ Via T (f S1 u).1 (foldS f S us).1)
  | [], S, h, _ => ⟨.refl h, by simp, by simp [foldS]⟩
  | u :: us, S, h, hQ => by
    have h1 := hf S u h (hQ u (by simp))
    obtain ⟨a, b, c⟩ := foldS_at f Q hf us (f S u).1 h1.f1 (fun v hv => hQ v (by simp [hv]))
    simp only [foldS]
    refine ⟨h1.trans a, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨S, .refl h, by simp, a⟩
      · obtain ⟨S1, x, y, z⟩ := b v hv
        exact ⟨S1, h1.trans x, by simp [y], z⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨u, by simp, S, .refl h, rfl, a⟩
      · obtain ⟨w, hw, S1, x, y, z⟩ := c v hv
        exact ⟨w, by simp [hw], S1, h1.trans x, y, z⟩

theorem foldS_keys (f : UState F → IUnit → UState F × IUnit) (hf : ∀ S u, (f S u).2.key = u.key) :
    ∀ (us : List IUnit) (S : UState F), (foldS f S us).2.map IUnit.key = us.map IUnit.key
  | [], S => rfl
  | u :: us, S => by simp only [foldS, List.map_cons, hf, foldS_keys f hf us]

theorem pick_key (k : Val) (S : UState F) : ∀ u : IUnit, (pick C k S u).2.key = u.key
  | .mk _ (.leaving _) _ _ => by unfold pick; split <;> rfl
  | .mk _ .on _ _ => by unfold pick; split <;> rfl

theorem settleU_key (want : Option Val) (upd : UState F → List INode → UState F × List INode) (S : UState F) :
    ∀ u : IUnit, (settleU C want upd S u).2.key = u.key
  | .mk _ (.leaving _) _ _ => rfl
  | .mk _ .on _ _ => by unfold settleU; simp only [IUnit.st]; split <;> rfl

/-- The key of the unit that an update creates. -/
def newKeys (want : Option Val) (ks : List Val) : List Val :=
  match want with
  | none => []
  | some k => if k ∈ ks then [] else [k]

/-- Where a unit of the slot after an update comes from. -/
inductive Back (C : UCtx F) (S : UState F) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (us : List IUnit) (S' : UState F) (u' : IUnit) : Prop where
  | old (h : u' ∈ us) (hs : u'.st ≠ .on) (hk : some u'.key ≠ want)
  | paused (k g kids S1) (h : .mk k .on g kids ∈ us) (hk : some k ≠ want) (v : Via (fun _ => True) S S1)
      (v' : Via (fun _ => True) S1 S') (e : u' = .mk k (.leaving S1.pends.length) none kids)
  | kept (k st g kids S1 g') (h : .mk k st g kids ∈ us) (hk : some k = want) (v : Via (fun _ => True) S S1)
      (v' : Via (fun _ => True) (upd S1 kids).1 S') (hg : g = none → g' = none) (e : u' = .mk k .on g' (upd S1 kids).2)
  | new (k S1) (hk : want = some k) (hn : k ∉ us.map IUnit.key) (v : Via (fun _ => True) (create S k).1 S1)
      (v' : Via (fun _ => True) (upd S1 (create S k).2).1 S') (e : u' = .mk k .on none (upd S1 (create S k).2).2)

/-- What an update of a slot does. Outside the creation of a unit, elements and instances with ids in `T` are created. -/
structure SlotSpec (C : UCtx F) (T : Nat → Prop) (S : UState F) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (us : List IUnit) (S' : UState F) (us' : List IUnit) : Prop where
  via : Via (fun _ => True) S S'
  viaT : (∀ k, want = some k → k ∈ us.map IUnit.key) → Via T S S'
  keys : us'.map IUnit.key = us.map IUnit.key ++ newKeys want (us.map IUnit.key)
  back : ∀ u' ∈ us', Back C S want create upd us S' u'
  /-- a unit that is being removed and is not selected -/
  stays : ∀ k p g kids, .mk k (.leaving p) g kids ∈ us → some k ≠ want → .mk k (.leaving p) g kids ∈ us'
  /-- a shown unit that is not selected any more -/
  paused : ∀ k g kids, .mk k .on g kids ∈ us → some k ≠ want → ∃ S1, Via (fun _ => True) S S1 ∧
    .mk k (.leaving S1.pends.length) none kids ∈ us' ∧ Via T (pauseUnit C S1 none (.mk k .on g kids)).1 S'
  /-- the selected unit -/
  kept : ∀ k st g kids, .mk k st g kids ∈ us → some k = want → ∃ S1 g', Via T S S1 ∧ (g = none → g' = none) ∧
    .mk k .on g' (upd S1 kids).2 ∈ us' ∧ Via T (upd S1 kids).1 S'
  /-- a new unit -/
  new : ∀ k, want = some k → k ∉ us.map IUnit.key → ∃ S1, Via T (create S k).1 S1 ∧
    .mk k .on none (upd S1 (create S k).2).2 ∈ us' ∧ Via T (upd S1 (create S k).2).1 S'

theorem pick_other (k : Val) (S : UState F) (u : IUnit) (h : u.key ≠ k) : pick C k S u = (S, u) := by
  unfold pick; rw [ite_eq_right (by intro e; exact h (eq_of_beq e))]

theorem Via.true {S S' : UState F} (h : Via T S S') : Via (fun _ => True) S S' := h.weak (fun _ _ => trivial)

theorem slotUpd_spec (hC : NoThrow C) (S : UState F) (hf : S.failed = false) (want : Option Val)
    (create : UState F → Val → UState F × List INode) (upd : UState F → List INode → UState F × List INode)
    (hc : ∀ k, want = some k → Via (fun _ => True) S (create S k).1) (hu : ∀ S ks, S.failed = false → Via T S (upd S ks).1)
    (us : List IUnit) :
    SlotSpec C T S want create upd us (slotUpd C S want create upd us).1 (slotUpd C S want create upd us).2 := by
  have g1 : ∀ k S u, S.failed = false → True → Via T S (pick C k S u).1 := by
    intro k S u h _
    unfold pick
    split
    · exact .resume hC S h u
    · exact .refl h
  have g2 : ∀ S u, S.failed = false → True → Via T S (settleU C want upd S u).1 := by
    rintro S ⟨k, st, g, kids⟩ h -
    unfold settleU
    cases st with
    | leaving p => exact .refl h
    | on =>
      simp only [IUnit.st]
      split
      · exact hu S _ h
      · exact .pause hC S h k g kids
  rw [slotUpd_eq]
  -- the state and the units after steps 2 and 3
  have hp : Via (fun _ => True) S (picked C S want create us).1 ∧
      ((∀ k, want = some k → k ∈ us.map IUnit.key) → Via T S (picked C S want create us).1) ∧
      (picked C S want create us).2.map IUnit.key = us.map IUnit.key ++ newKeys want (us.map IUnit.key) ∧
      (∀ u' ∈ (picked C S want create us).2, (u' ∈ us ∧ some u'.key ≠ want) ∨
        (∃ k st g kids g', .mk k st g kids ∈ us ∧ some k = want ∧ (g = none → g' = none) ∧ u' = .mk k .on g' kids) ∨
        (∃ k, want = some k ∧ k ∉ us.map IUnit.key ∧ u' = .mk k .on none (create S k).2 ∧
          (picked C S want create us).1 = (create S k).1)) := by
    unfold picked
    split
    · exact ⟨.refl hf, fun _ => .refl hf, by simp [newKeys], fun u' h => Or.inl ⟨h, by simp⟩⟩
    · rename_i k
      by_cases hk : (us.any fun u => u.key == k) = true
      · rw [ite_eq_left hk]
        have : k ∈ us.map IUnit.key := by
          obtain ⟨u, hu, e⟩ := List.any_eq_true.mp hk
          exact List.mem_map.mpr ⟨u, hu, eq_of_beq e⟩
        obtain ⟨a, -, c⟩ := foldS_at (T := T) (pick C k) (fun _ => True) (g1 k) us S hf (by simp)
        refine ⟨a.true, fun _ => a, by rw [foldS_keys _ (pick_key k)]; simp [this, newKeys], fun u' h => ?_⟩
        obtain ⟨u, hu, S1, -, e, -⟩ := c u' h
        by_cases hk' : u.key = k
        · obtain ⟨k', st, g, kids⟩ := u
          have hk' : k' = k := hk'
          subst hk'
          refine Or.inr (Or.inl ⟨k', st, g, kids, ?_⟩)
          unfold pick at e
          rw [ite_eq_left (by simp [IUnit.key])] at e
          cases st with
          | on => exact ⟨g, hu, rfl, fun e => e, e⟩
          | leaving p => exact ⟨none, hu, rfl, fun _ => rfl, e⟩
        · rw [pick_other k S1 u hk'] at e
          subst e
          exact Or.inl ⟨hu, fun e => hk' (Option.some.inj e)⟩
      · rw [ite_eq_right hk]
        have hn : k ∉ us.map IUnit.key := by
          intro h
          obtain ⟨u, hu, e⟩ := List.mem_map.mp h
          exact hk (List.any_eq_true.mpr ⟨u, hu, by simp [e]⟩)
        refine ⟨hc k rfl, fun h => absurd (h k rfl) hn, by simp [hn, newKeys, IUnit.key], fun u' h => ?_⟩
        rcases List.mem_append.mp h with h | h
        · exact Or.inl ⟨h, fun e => hn (List.mem_map.mpr ⟨u', h, Option.some.inj e⟩)⟩
        · rw [List.mem_singleton] at h
          exact Or.inr (Or.inr ⟨k, rfl, hn, h, rfl⟩)
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨a, b, c⟩ := foldS_at (T := T) (settleU C want upd) (fun _ => True) g2 (picked C S want create us).2 (picked C S want create us).1 p1.f1 (by simp)
  -- a unit that is not selected is in the list after steps 2 and 3
  have other : ∀ u ∈ us, some u.key ≠ want → u ∈ (picked C S want create us).2 := by
    intro u hu hk
    unfold picked
    split
    · exact hu
    · rename_i k
      split
      · obtain ⟨S1, -, h, -⟩ := (foldS_at (T := T) (pick C k) (fun _ => True) (g1 k) us S hf (by simp)).2.1 u hu
        rw [pick_other k S1 u (fun e => hk (by rw [e]))] at h
        exact h
      · exact List.mem_append_left _ hu
  refine ⟨p1.trans a.true, fun h => (p2 h).trans a, by rw [foldS_keys _ (settleU_key want upd)]; exact p3, ?_, ?_, ?_, ?_, ?_⟩
  · intro u' hu'
    obtain ⟨u, hu, S1, x, e, y⟩ := c u' hu'
    rcases p4 u hu with ⟨h, hk⟩ | ⟨k, st, g, kids, g', h, hk, hg, eu⟩ | ⟨k, hk, hn, eu, eS⟩
    · obtain ⟨k, st, g, kids⟩ := u
      cases st with
      | leaving p =>
        have e : u' = .mk k (.leaving p) g kids := e
        subst e; exact .old h (by simp [IUnit.st]) hk
      | on =>
        rw [settleU_on, ite_eq_right (by intro e; exact hk (eq_of_beq e))] at e
        have v2 : Via T S1 (pauseUnit C S1 none (.mk k .on g kids)).1 := .pause hC S1 x.f1 k g kids
        rw [settleU_on, ite_eq_right (by intro e; exact hk (eq_of_beq e))] at y
        exact .paused k g kids S1 h hk (p1.trans x.true) (v2.trans y).true (by rw [e, pauseUnit_snd])
    · subst eu
      rw [settleU_on, ite_eq_left (by simp [hk])] at e y
      exact .kept k st g kids S1 g' h hk (p1.trans x.true) y.true hg e
    · subst eu
      rw [settleU_on, ite_eq_left (by simp [hk])] at e y
      rw [eS] at x
      exact .new k S1 hk hn x.true y.true e
  · intro k p g kids hu hk
    obtain ⟨S1, x, h, -⟩ := b _ (other _ hu hk)
    exact h
  · intro k g kids hu hk
    obtain ⟨S1, x, h, y⟩ := b _ (other _ hu hk)
    have e : settleU C want upd S1 (.mk k .on g kids) = pauseUnit C S1 none (.mk k .on g kids) := by
      rw [settleU_on, ite_eq_right (by intro e; exact hk (eq_of_beq e))]
    rw [e] at h y
    exact ⟨S1, p1.trans x.true, by rw [pauseUnit_snd] at h; exact h, y⟩
  · intro k st g kids hu hk
    have h1 : ∃ g', (g = none → g' = none) ∧ .mk k .on g' kids ∈ (picked C S want create us).2 := by
      unfold picked
      rw [← hk]
      simp only
      rw [ite_eq_left (List.any_eq_true.mpr ⟨_, hu, by simp [IUnit.key]⟩)]
      obtain ⟨S1, -, h, -⟩ := (foldS_at (T := T) (pick C k) (fun _ => True) (g1 k) us S hf (by simp)).2.1 _ hu
      unfold pick at h
      rw [ite_eq_left (by simp [IUnit.key])] at h
      cases st with
      | on => exact ⟨g, fun e => e, h⟩
      | leaving p => exact ⟨none, fun _ => rfl, h⟩
    have h2 := p2 (fun k' e => by
      rw [← hk] at e; cases e; exact List.mem_map.mpr ⟨_, hu, rfl⟩)
    obtain ⟨g', hg, h1⟩ := h1
    obtain ⟨S1, x, h, y⟩ := b _ h1
    have e : settleU C want upd S1 (.mk k .on g' kids) = ((upd S1 kids).1, .mk k .on g' (upd S1 kids).2) := by
      rw [settleU_on, ite_eq_left (by simp [hk])]
    rw [e] at h y
    exact ⟨S1, g', h2.trans x, hg, h, y⟩
  · intro k hk hn
    have e0 : picked C S want create us = ((create S k).1, us ++ [.mk k .on none (create S k).2]) := by
      unfold picked
      rw [hk]
      simp only
      rw [ite_eq_right (by
        intro h
        obtain ⟨u, hu, e⟩ := List.any_eq_true.mp h
        exact hn (List.mem_map.mpr ⟨u, hu, eq_of_beq e⟩))]
    rw [e0] at b ⊢
    obtain ⟨S1, x, h, y⟩ := b (.mk k .on none (create S k).2) (by simp)
    have e : settleU C want upd S1 (.mk k .on none (create S k).2) = ((upd S1 (create S k).2).1, .mk k .on none (upd S1 (create S k).2).2) := by
      rw [settleU_on, ite_eq_left (by simp [hk])]
    rw [e] at h y
    exact ⟨S1, x, h, y⟩

theorem foldS_append (f : UState F → IUnit → UState F × IUnit) : ∀ (A B : List IUnit) (S : UState F),
    foldS f S (A ++ B) = ((foldS f (foldS f S A).1 B).1, (foldS f S A).2 ++ (foldS f (foldS f S A).1 B).2)
  | [], B, S => by simp [foldS]
  | a :: A, B, S => by simp [foldS, foldS_append f A B]

theorem foldS_id (f : UState F → IUnit → UState F × IUnit) : ∀ (A : List IUnit) (S : UState F), (∀ S, ∀ u ∈ A, f S u = (S, u)) →
    foldS f S A = (S, A)
  | [], S, _ => rfl
  | a :: A, S, h => by
    simp only [foldS]
    rw [h S a (by simp), foldS_id f A S (fun S u hu => h S u (by simp [hu]))]

/-- The update of a slot whose unit with the selected key exists: besides the update of the content of that unit, nothing is
    created. -/
theorem slotUpd_one (hC : NoThrow C) (T : Nat → Prop) (S : UState F) (hf : S.failed = false) (k : Val)
    (create : UState F → Val → UState F × List INode) (upd : UState F → List INode → UState F × List INode)
    (A B : List IUnit) (st : USt) (g : Option Nat) (kids : List INode) (hA : ∀ u ∈ A, u.key ≠ k) (hB : ∀ u ∈ B, u.key ≠ k) :
    ∃ S1 g', Via T S S1 ∧ (g = none → g' = none) ∧
      .mk k .on g' (upd S1 kids).2 ∈ (slotUpd C S (some k) create upd (A ++ .mk k st g kids :: B)).2 ∧
      (slotUpd C S (some k) create upd (A ++ .mk k st g kids :: B)).2.map IUnit.key = (A ++ .mk k st g kids :: B).map IUnit.key ∧
      ((upd S1 kids).1.failed = false → Via T (upd S1 kids).1 (slotUpd C S (some k) create upd (A ++ .mk k st g kids :: B)).1) := by
  have g2 : ∀ S u, S.failed = false → u.key ≠ k → Via T S (settleU C (some k) upd S u).1 := by
    rintro S ⟨k', st, g, kids⟩ h hk
    unfold settleU
    cases st with
    | leaving p => exact .refl h
    | on =>
      simp only [IUnit.st]
      rw [ite_eq_right (by intro e; exact hk (Option.some.inj (eq_of_beq e)))]
      exact .pause hC S h k' g kids
  rw [slotUpd_eq]
  have ep : ∃ g', (g = none → g' = none) ∧ Via T S (pick C k S (.mk k st g kids)).1 ∧
      picked C S (some k) create (A ++ .mk k st g kids :: B) =
        ((pick C k S (.mk k st g kids)).1, A ++ .mk k .on g' kids :: B) := by
    have e1 : picked C S (some k) create (A ++ .mk k st g kids :: B) =
        ((pick C k S (.mk k st g kids)).1, A ++ (pick C k S (.mk k st g kids)).2 :: B) := by
      unfold picked
      simp only
      rw [ite_eq_left (List.any_eq_true.mpr ⟨.mk k st g kids, by simp, by simp [IUnit.key]⟩), foldS_append,
        foldS_id _ A S (fun S u hu => pick_other k S u (hA u hu))]
      simp only [foldS]
      rw [foldS_id _ B _ (fun S u hu => pick_other k S u (hB u hu))]
    rw [e1]
    unfold pick
    rw [ite_eq_left (by simp [IUnit.key])]
    cases st with
    | on => exact ⟨g, fun e => e, .refl hf, rfl⟩
    | leaving p => exact ⟨none, fun _ => rfl, .resume hC S hf _, rfl⟩
  obtain ⟨g', hg, v1, e1⟩ := ep
  rw [e1]
  dsimp only
  have v2 := (foldS_at (T := T) (settleU C (some k) upd) (fun u => u.key ≠ k) g2 A _ v1.f1 hA).1
  rw [foldS_append]
  simp only [foldS]
  rw [settleU_on, ite_eq_left (by simp)]
  refine ⟨_, g', v1.trans v2, hg, by simp, ?_, fun h => ?_⟩
  · simp only [List.map_append, List.map_cons, foldS_keys _ (settleU_key (some k) upd), IUnit.key]
  · exact (foldS_at (T := T) (settleU C (some k) upd) (fun u => u.key ≠ k) g2 B _ h hB).1

end SvelteRender.Pkg15Components10
