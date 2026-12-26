/-
  Annex D.6 (SvelteRender), work package 15-components-10: the invariant of the states of a page, and what the end of a
  step does to the units of a dynamic component element.

  `Fit t S`: the invariants of the document (`Doc`), and the tree conforms to the template `t` with the current values (`Cf`).
  It holds after `mountC`, `flushC` and `frame`. `fin_at` and `frame_at` follow the units of one element (`At`) through the destruction
  of finished units: shown units stay, a unit that is being removed stays as long as its removal is pending, and the element
  instances of an instance that are outside of nested blocks (`own`) are the same.
-/
import SvelteRender.Pkg15Components10At

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

/-- The element instances of content that are in none of its blocks, in document order. -/
def own : List INode → List Nat
  | [] => []
  | .el iid _ kids :: rest => iid :: (own kids ++ own rest)
  | .slot _ _ :: rest => own rest

/-- The units of a slot after the destruction of the finished ones. -/
theorem sweepU_spec (all : List IUnit) : ∀ (us : List IUnit) (S : UState F),
    (∀ u ∈ us, ∃ S1, Keeps S S1 ∧ ((u.withKids (sweepL S1 u.kids).2 ∈ (sweepU S all us).2 ∧ Keeps (sweepL S1 u.kids).1 (sweepU S all us).1) ∨
      (unitDone S1 u = true ∧ Keeps S1 (sweepU S all us).1))) ∧
    (∀ u' ∈ (sweepU S all us).2, ∃ u ∈ us, ∃ S1 : UState F, u' = u.withKids (sweepL S1 u.kids).2) ∧
    ((sweepU S all us).2.map IUnit.key).Sublist (us.map IUnit.key)
  | [], S => by simp [sweepU]
  | .mk k st g kids :: rest, S => by
    simp only [sweepU]
    by_cases hr : removable S all (.mk k st g kids) = true
    · rw [ite_eq_left hr]
      obtain ⟨a, b, c⟩ := sweepU_spec all rest (destroyL S (viewOf S (.mk k st g kids)) kids)
      have kd := Keeps.destroyL (viewOf S (.mk k st g kids)) kids S
      refine ⟨?_, fun u' h => ?_, c.trans (List.sublist_cons_self _ _)⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · refine ⟨S, .refl S, Or.inr ⟨?_, kd.trans (.sweepU all rest _)⟩⟩
          unfold removable at hr; exact (Bool.and_eq_true_iff.mp hr).1
        · obtain ⟨S1, x, y⟩ := a u hu
          exact ⟨S1, kd.trans x, y⟩
      · obtain ⟨u, hu, x⟩ := b u' h
        exact ⟨u, List.mem_cons_of_mem _ hu, x⟩
    · rw [ite_eq_right hr]
      obtain ⟨a, b, c⟩ := sweepU_spec all rest (sweepL S kids).1
      have kd := Keeps.sweepL kids S
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨S, .refl S, Or.inl ⟨List.mem_cons_self .., .sweepU all rest _⟩⟩
        · obtain ⟨S1, x, y⟩ := a u hu
          exact ⟨S1, kd.trans x, y.imp (fun y => ⟨List.mem_cons_of_mem _ y.1, y.2⟩) (fun y => y)⟩
      · intro u' h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, List.mem_cons_self .., S, rfl⟩
        · obtain ⟨u, hu, x⟩ := b u' h
          exact ⟨u, List.mem_cons_of_mem _ hu, x⟩
      · simp only [List.map_cons, IUnit.key]; exact c.cons_cons _

theorem withKids_key (u : IUnit) (ks : List INode) : (u.withKids ks).key = u.key := by cases u; rfl
theorem withKids_st (u : IUnit) (ks : List INode) : (u.withKids ks).st = u.st := by cases u; rfl
theorem withKids_grp (u : IUnit) (ks : List INode) : (u.withKids ks).grp = u.grp := by cases u; rfl
theorem withKids_kids (u : IUnit) (ks : List INode) : (u.withKids ks).kids = ks := by cases u; rfl

theorem units_sweep {e : Option (Nat → Val)} {w : (Nat → Val) → Option Val} {us : List IUnit} (S : UState F) (all : List IUnit)
    (h : Units e w us) : Units e w (sweepU S all us).2 := by
  obtain ⟨a, b, c⟩ := sweepU_spec all us S
  refine ⟨h.nd.sublist c, fun u' hu' => ?_, fun E e u' hu' hs => ?_, fun E e k hk => ?_⟩
  · obtain ⟨u, hu, S1, rfl⟩ := b u' hu'
    rw [withKids_grp]; exact h.grp u hu
  · obtain ⟨u, hu, S1, rfl⟩ := b u' hu'
    rw [withKids_key]; rw [withKids_st] at hs; exact h.only E e u hu hs
  · obtain ⟨u, hu, ek, hs⟩ := h.sel E e k hk
    obtain ⟨S1, -, x⟩ := a u hu
    rcases x with x | x
    · exact ⟨_, x.1, by rw [withKids_key]; exact ek, by rw [withKids_st]; exact hs⟩
    · have := x.1; unfold unitDone at this; rw [hs] at this; cases this

variable {R : Bool → Nat → List Nat → InfoRec → List UDir → Prop}

mutual
/-- The destruction of finished units leaves content that conforms to the template. -/
theorem sweep_cf : ∀ (t : List CNode) (ns : List INode) (S : UState F) (e : Option (Nat → Val)) (ps : List Nat),
    Cf R e ps t ns → Cf R e ps t (sweepL S ns).2
  | [], [], _, _, _, _ => by simp only [sweepL, Cf]
  | [], _ :: _, _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, .slot _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, .el _ _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, .el _ _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, S, e, ps, h => by
    simp only [Cf] at h
    simp only [sweepL, Cf]
    exact ⟨h.1, sweep_cf kT kids S e _ h.2.1, sweep_cf rT rest _ e ps h.2.2⟩
  | .ifb c kT :: rT, .slot sc us :: rest, S, e, ps, h => by
    simp only [Cf] at h
    simp only [sweepL, Cf]
    refine ⟨h.1, units_sweep S us h.2.1, fun u' hu' => ?_, sweep_cf rT rest _ e ps h.2.2.2⟩
    obtain ⟨u, hu, S1, rfl⟩ := (sweepU_spec us us S).2.1 u' hu'
    rw [withKids_key, withKids_st, withKids_kids]
    exact ⟨(h.2.2.1 u hu).1, sweep_cf kT u.kids S1 _ ps (h.2.2.1 u hu).2⟩
  | .dyn n v args cands :: rT, .slot sc us :: rest, S, e, ps, h => by
    simp only [Cf] at h
    simp only [sweepL, Cf]
    refine ⟨h.1, units_sweep S us h.2.1, fun u' hu' => ?_, sweep_cf rT rest _ e ps h.2.2.2⟩
    obtain ⟨u, hu, S1, rfl⟩ := (sweepU_spec us us S).2.1 u' hu'
    obtain ⟨a, iid, kids, ek, b, d⟩ := h.2.2.1 u hu
    rw [withKids_key, withKids_st, withKids_kids]
    exact ⟨a, iid, _, by rw [ek]; simp only [sweepL], b, sweepA_cf cands _ kids S1 _ _ d⟩
theorem sweepA_cf : ∀ (cs : List (List CNode)) (i : Nat) (ns : List INode) (S : UState F) (e : Option (Nat → Val)) (ps : List Nat),
    CfA R e ps cs i ns → CfA R e ps cs i (sweepL S ns).2
  | [], _, ns, S, e, ps, h => by simp only [CfA] at h ⊢; subst h; simp only [sweepL]
  | c :: _, 0, ns, S, e, ps, h => by simp only [CfA] at h ⊢; exact sweep_cf c ns S e ps h
  | _ :: cs, i + 1, ns, S, e, ps, h => by simp only [CfA] at h ⊢; exact sweepA_cf cs i ns S e ps h
end

theorem own_sweep : ∀ (ns : List INode) (S : UState F), own (sweepL S ns).2 = own ns
  | [], S => by simp only [sweepL]
  | .el iid ms kids :: rest, S => by simp only [sweepL, own, own_sweep kids, own_sweep rest]
  | .slot sc us :: rest, S => by simp only [sweepL, own, own_sweep rest]

theorem own_upd (C : UCtx F) : ∀ (t : List CNode) (ns : List INode) (S : UState F) (ps : List Nat), own (updC C S ps t ns).2 = own ns
  | [], ns, S, ps => by simp only [updC]
  | c :: _, [], S, ps => by cases c <;> simp only [updC]
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, S, ps => by simp only [updC, own, own_upd C kT kids, own_upd C rT rest]
  | .node id dirs x args kT :: rT, .slot sc us :: rest, S, ps => by simp only [updC, own, own_upd C rT rest]
  | .ifb c kT :: rT, .slot sc us :: rest, S, ps => by simp only [updC, own, own_upd C rT rest]
  | .ifb c kT :: rT, .el iid ms kids :: rest, S, ps => by simp only [updC, own, own_upd C rT rest]
  | .dyn n v args cands :: rT, .slot sc us :: rest, S, ps => by simp only [updC, own, own_upd C rT rest]
  | .dyn n v args cands :: rT, .el iid ms kids :: rest, S, ps => by simp only [updC, own, own_upd C rT rest]

theorem own_updA (C : UCtx F) : ∀ (cs : List (List CNode)) (i : Nat) (ns : List INode) (S : UState F) (ps : List Nat), own (updA C S ps cs i ns).2 = own ns
  | [], _, ns, S, ps => by simp only [updA]
  | c :: _, 0, ns, S, ps => by simp only [updA]; exact own_upd C c ns S ps
  | _ :: cs, i + 1, ns, S, ps => by simp only [updA]; exact own_updA C cs i ns S ps

/-! ## Units through the end of a step -/

/-- The elements that are shown in content. -/
def Shown (L : List Nat) (ks : List INode) : Prop := ∀ i ∈ L, i ∈ liveL ks

mutual
theorem live_sweepL {i : Nat} : ∀ (ns : List INode) (S : UState F), i ∈ liveL ns → i ∈ liveL (sweepL S ns).2
  | [], _, h => by simp [liveL] at h
  | .el iid ms kids :: rest, S, h => by
    simp only [sweepL]
    simp only [liveL, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp (fun h => h.imp (fun h => h) (live_sweepL kids S)) (live_sweepL rest _)
  | .slot sc us :: rest, S, h => by
    simp only [sweepL]
    simp only [liveL, List.mem_append] at h ⊢
    exact h.imp (live_sweepU us us S) (live_sweepL rest _)
theorem live_sweepU {i : Nat} (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), i ∈ liveU us → i ∈ liveU (sweepU S all us).2
  | [], _, h => by simp [liveU] at h
  | .mk k st g kids :: rest, S, h => by
    simp only [sweepU]
    simp only [liveU, List.mem_append] at h
    by_cases hs : st = .on
    · subst hs
      rw [ite_eq_right (by simp [removable, unitDone, IUnit.st])]
      simp only [↓reduceIte] at h
      simp only [liveU, ↓reduceIte, List.mem_append]
      exact h.imp (live_sweepL kids S) (live_sweepU all rest _)
    · rw [ite_eq_right hs] at h
      have h := h.resolve_left (by simp)
      split
      · exact live_sweepU all rest _ h
      · simp only [liveU, List.mem_append]; exact Or.inr (live_sweepU all rest _ h)
end

/-- The units `us'` are what is left of `us` after finished units were destroyed. -/
structure Left (S S' : UState F) (us us' : List IUnit) : Prop where
  keeps : Keeps S S'
  on : ∀ k g kids, .mk k .on g kids ∈ us → ∃ kids', .mk k .on g kids' ∈ us' ∧ own kids' = own kids ∧ Shown (liveL kids) kids'
  leaving : ∀ k p g kids, .mk k (.leaving p) g kids ∈ us → p < S.pends.length → pendb S' p = true →
    ∃ kids', .mk k (.leaving p) g kids' ∈ us' ∧ own kids' = own kids ∧ Shown (liveL kids) kids'
  back : ∀ u' ∈ us', ∃ u ∈ us, u'.key = u.key ∧ u'.st = u.st
  keys : (us'.map IUnit.key).Sublist (us.map IUnit.key)

theorem Left.refl (S : UState F) (us : List IUnit) : Left S S us us :=
  ⟨.refl S, fun _ _ kids h => ⟨kids, h, rfl, fun _ h => h⟩, fun _ _ _ kids h _ _ => ⟨kids, h, rfl, fun _ h => h⟩,
    fun u h => ⟨u, h, rfl, rfl⟩, List.Sublist.refl _⟩

theorem Left.trans {A B D : UState F} {us vs ws : List IUnit} (h1 : Left A B us vs) (h2 : Left B D vs ws) : Left A D us ws := by
  refine ⟨h1.keeps.trans h2.keeps, fun k g kids h => ?_, fun k p g kids h hl hp => ?_, fun u' h => ?_, h2.keys.trans h1.keys⟩
  · obtain ⟨k1, a, b, c⟩ := h1.on k g kids h
    obtain ⟨k2, a', b', c'⟩ := h2.on k g k1 a
    exact ⟨k2, a', b'.trans b, fun i hi => c' i (c i hi)⟩
  · have hl' := Nat.lt_of_lt_of_le hl h1.keeps.pl
    obtain ⟨k1, a, b, c⟩ := h1.leaving k p g kids h hl (h2.keeps.pend p hl' hp)
    obtain ⟨k2, a', b', c'⟩ := h2.leaving k p g k1 a hl' hp
    exact ⟨k2, a', b'.trans b, fun i hi => c' i (c i hi)⟩
  · obtain ⟨u1, a, b, c⟩ := h2.back u' h
    obtain ⟨u2, a', b', c'⟩ := h1.back u1 a
    exact ⟨u2, a', b.trans b', c.trans c'⟩

theorem unitDone_pend {S : UState F} {k : Val} {p : Nat} {g : Option Nat} {kids : List INode}
    (h : unitDone S (.mk k (.leaving p) g kids) = true) : pendb S p = false := by
  unfold unitDone at h; unfold pendb
  simp only [IUnit.st] at h
  cases hx : S.pends[p]? with
  | none => rfl
  | some x => rw [hx] at h; simp only [Bool.and_eq_true] at h ⊢; simp [h.2]

theorem left_sweepU (us : List IUnit) (S : UState F) : Left S (sweepU S us us).1 us (sweepU S us us).2 := by
  obtain ⟨a, b, c⟩ := sweepU_spec us us S
  refine ⟨.sweepU us us S, fun k g kids h => ?_, fun k p g kids h hl hp => ?_, fun u' h => ?_, c⟩
  · obtain ⟨S1, k1, x⟩ := a _ h
    rcases x with x | x
    · exact ⟨_, x.1, own_sweep kids S1, fun i hi => live_sweepL kids S1 hi⟩
    · have := x.1; simp [unitDone, IUnit.st] at this
  · obtain ⟨S1, k1, x⟩ := a _ h
    rcases x with x | x
    · exact ⟨_, x.1, own_sweep kids S1, fun i hi => live_sweepL kids S1 hi⟩
    · have := x.2.pend p (Nat.lt_of_lt_of_le hl k1.pl) hp
      rw [unitDone_pend x.1] at this; cases this
  · obtain ⟨u, hu, S1, rfl⟩ := b u' h
    exact ⟨u, hu, withKids_key _ _, withKids_st _ _⟩

variable {n : Nat} {v : Ref} {args : List Ref} {cands : List (List CNode)}

/-- The destruction of the finished units leaves the position in place. -/
theorem at_sweep {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) :
    ∀ S : UState F, ∃ us', At n v args cands t ps (sweepL S ns).2 gs qs us' ∧ Left S (sweepL S ns).1 us us' := by
  have ext : ∀ {S0 S1 S2 S3 : UState F} {us us' : List IUnit}, Keeps S0 S1 → Left S1 S2 us us' → Keeps S2 S3 → Left S0 S3 us us' := by
    intro S0 S1 S2 S3 us us' k1 l k2
    refine ⟨(k1.trans l.keeps).trans k2, l.on, fun k p g kids h hl hp => ?_, l.back, l.keys⟩
    have hl' := Nat.lt_of_lt_of_le hl k1.pl
    exact l.leaving k p g kids h hl' (k2.pend p (Nat.lt_of_lt_of_le hl' l.keeps.pl) hp)
  induction h with
  | @here rT ps sc us rest =>
    intro S
    simp only [sweepL]
    exact ⟨_, .here, ext (.refl S) (left_sweepU us S) (.sweepL rest _)⟩
  | @next c rT ps i rest gs qs us h ih =>
    intro S
    cases i with
    | el iid ms kids =>
      simp only [sweepL]
      obtain ⟨us', a, l⟩ := ih (sweepL S kids).1
      exact ⟨us', .next a, ext (.sweepL kids S) l (.refl _)⟩
    | slot sc ws =>
      simp only [sweepL]
      obtain ⟨us', a, l⟩ := ih (sweepU S ws ws).1
      exact ⟨us', .next a, ext (.sweepU ws ws S) l (.refl _)⟩
  | @elem id dirs x as kT rT ps iid ms kids rest gs qs us h ih =>
    intro S
    simp only [sweepL]
    obtain ⟨us', a, l⟩ := ih S
    exact ⟨us', .elem a, ext (.refl S) l (.sweepL rest _)⟩
  | @ifb c kT rT ps sc ws g kids rest gs qs us hu h ih =>
    intro S
    simp only [sweepL]
    obtain ⟨S1, k1, x⟩ := (sweepU_spec ws ws S).1 _ hu
    rcases x with x | x
    · obtain ⟨us', a, l⟩ := ih S1
      exact ⟨us', .ifb x.1 a, ext k1 l (x.2.trans (.sweepL rest _))⟩
    · have := x.1; simp [unitDone, IUnit.st] at this
  | @dynb m w as cs t rT ps sc ws k g iid ms kids rest gs qs us hu ht h ih =>
    intro S
    simp only [sweepL]
    obtain ⟨S1, k1, x⟩ := (sweepU_spec ws ws S).1 _ hu
    rcases x with x | x
    · obtain ⟨us', a, l⟩ := ih S1
      have x1 := x.1
      have x2 := x.2
      simp only [IUnit.withKids, IUnit.kids, sweepL] at x1 x2
      exact ⟨us', .dynb x1 ht a, ext k1 l (x2.trans (.sweepL rest _))⟩
    · have := x.1; simp [unitDone, IUnit.st] at this

/-- The position of the element and its units after steps that destroy finished units. -/
def Trk (n : Nat) (v : Ref) (args : List Ref) (cands : List (List CNode)) (t : List CNode) (gs : List Guard) (qs : List Nat) (S0 : UState F)
    (us : List IUnit) (S : UState F) : Prop :=
  ∃ us', At n v args cands t [] S.tree gs qs us' ∧ Left S0 S us us'

theorem trk_calm {t gs qs us} {S0 S S' : UState F} (c : Calm S S') (h : Trk n v args cands t gs qs S0 us S) : Trk n v args cands t gs qs S0 us S' := by
  obtain ⟨us', a, l⟩ := h
  refine ⟨us', by rw [c.tree]; exact a, ?_⟩
  have k := c.adds.keeps0
  exact ⟨l.keeps.trans k, l.on, fun k1 p g kids h hl hp => l.leaving k1 p g kids h hl (k.pend p (Nat.lt_of_lt_of_le hl l.keeps.pl) hp), l.back, l.keys⟩

theorem trk_sweep {t gs qs us} {S0 S : UState F} (h : Trk n v args cands t gs qs S0 us S) : Trk n v args cands t gs qs S0 us (sweep S) := by
  obtain ⟨us', a, l⟩ := h
  obtain ⟨us2, a2, l2⟩ := at_sweep a S
  refine ⟨us2, a2, l.trans ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := l2
  exact ⟨.sweep S, h2, h3, h4, h5⟩

theorem fin_at {t gs qs us} {S : UState F} (hf : S.failed = false) (h : At n v args cands t [] S.tree gs qs us) :
    Trk n v args cands t gs qs S us (finish C S) :=
  finish_ind (P := Trk n v args cands t gs qs S us) (fun _ _ => trk_calm) (fun _ => trk_sweep) S hf ⟨us, h, .refl S us⟩

theorem frame_at {t gs qs us} {S : UState F} (T : F) (h : At n v args cands t [] S.tree gs qs us) :
    Trk n v args cands t gs qs S us (frame C S T) :=
  frame_ind (P := Trk n v args cands t gs qs S us) (fun _ _ => trk_calm) (fun _ => trk_sweep) S T ⟨us, h, .refl S us⟩

/-! ## The invariant -/

/-- The invariant of the states of a page. -/
structure Fit (t : List CNode) (S : UState F) : Prop where
  doc : Doc S
  cf : Cf (Rec S) (some S.var) [] t S.tree

/-- What the end of a step keeps: the tree conforms to the template, and nothing appears in it. -/
def Shr (t : List CNode) (S0 S : UState F) : Prop :=
  Cf (Rec S) (some S.var) [] t S.tree ∧ Keeps S0 S ∧ S.info = S0.info ∧ ∀ x ∈ itL S.tree, x ∈ itL S0.tree

mutual
theorem it_sweepL {x : Nat × Option Nat} : ∀ (ns : List INode) (S : UState F), x ∈ itL (sweepL S ns).2 → x ∈ itL ns
  | [], S, h => by simp only [sweepL] at h; exact h
  | .el iid ms kids :: rest, S, h => by
    simp only [sweepL] at h
    simp only [itL, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp (fun h => h) (fun h => h.imp (it_sweepL kids S) (it_sweepL rest _))
  | .slot sc us :: rest, S, h => by
    simp only [sweepL] at h
    simp only [itL, List.mem_append] at h ⊢
    exact h.imp (it_sweepU us us S) (it_sweepL rest _)
theorem it_sweepU {x : Nat × Option Nat} (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), x ∈ itU (sweepU S all us).2 → x ∈ itU us
  | [], S, h => by simp only [sweepU] at h; exact h
  | .mk k st g kids :: rest, S, h => by
    simp only [sweepU] at h
    simp only [itU, List.mem_append]
    split at h
    · exact Or.inr (it_sweepU all rest _ h)
    · simp only [itU, List.mem_append] at h
      refine h.imp (fun h => ?_) (it_sweepU all rest _)
      unfold liftC at h ⊢
      rw [List.mem_map] at h ⊢
      obtain ⟨y, hy, e⟩ := h
      exact ⟨y, it_sweepL kids S hy, e⟩
end

theorem shr_calm {t} {S0 S S' : UState F} (c : Calm S S') (h : Shr t S0 S) : Shr t S0 S' := by
  have k := c.adds.keeps0
  refine ⟨?_, h.2.1.trans k, c.adds.info.trans h.2.2.1, by rw [c.tree]; exact h.2.2.2⟩
  rw [c.tree, var_env k.env]; exact cf_keep k.info k.mgrs h.1

theorem shr_sweep {t} {S0 S : UState F} (h : Shr t S0 S) (e : (sweep S).info = S.info) : Shr t S0 (sweep S) := by
  have k := Keeps.sweep S
  refine ⟨?_, h.2.1.trans k, e.trans h.2.2.1, fun x hx => h.2.2.2 x (it_sweepL S.tree S hx)⟩
  rw [var_env k.env]; exact cf_keep k.info k.mgrs (sweep_cf t S.tree S _ [] h.1)

mutual
theorem info_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F), (destroyL S v ns).info = S.info
  | [], S => by simp only [destroyL]
  | .el iid ms kids :: rest, S => by
    simp only [destroyL]; rw [info_destroyL v rest, info_destroyL v kids]; exact (destroyEl_spec S v iid ms).2.1
  | .slot sc us :: rest, S => by simp only [destroyL]; rw [info_destroyL v rest, info_destroyU v us]
theorem info_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F), (destroyU S v us).info = S.info
  | [], S => by simp only [destroyU]
  | .mk k st g kids :: rest, S => by
    cases st <;> (simp only [destroyU]; rw [info_destroyU v rest, info_destroyL v kids]) <;> rfl
end

mutual
theorem info_sweepL : ∀ (ns : List INode) (S : UState F), (sweepL S ns).1.info = S.info
  | [], S => by simp only [sweepL]
  | .el iid ms kids :: rest, S => by simp only [sweepL]; rw [info_sweepL rest, info_sweepL kids]
  | .slot sc us :: rest, S => by simp only [sweepL]; rw [info_sweepL rest, info_sweepU us us]
theorem info_sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), (sweepU S all us).1.info = S.info
  | [], S => by simp only [sweepU]
  | .mk k st g kids :: rest, S => by
    simp only [sweepU]; split
    · rw [info_sweepU all rest, info_destroyL]
    · simp only; rw [info_sweepU all rest, info_sweepL kids]
end

theorem fin_shr {t} {S : UState F} (hf : S.failed = false) (h : Cf (Rec S) (some S.var) [] t S.tree) : Shr t S (finish C S) :=
  finish_ind (P := Shr t S) (fun _ _ => shr_calm) (fun S h => shr_sweep h (info_sweepL S.tree S)) S hf ⟨h, .refl S, rfl, fun _ h => h⟩

theorem frame_shr {t} {S : UState F} (T : F) (h : Cf (Rec S) (some S.var) [] t S.tree) : Shr t S (frame C S T) :=
  frame_ind (P := Shr t S) (fun _ _ => shr_calm) (fun S h => shr_sweep h (info_sweepL S.tree S)) S T ⟨h, .refl S, rfl, fun _ h => h⟩

theorem Fit.frame {t} {S : UState F} (h : Fit t S) (T : F) : Fit t (frame C S T) := ⟨h.doc.frame T, (frame_shr T h.cf).1⟩

/-- The state after the update of the blocks, before the end of the flush. -/
def updated (C : UCtx F) (t : List CNode) (S : UState F) (ws : List (Nat × Val)) : UState F :=
  { (updC C (begun S ws) [] t S.tree).1 with tree := (updC C (begun S ws) [] t S.tree).2 }

theorem flushC_eq {t} {S : UState F} (h : S.failed = false) (ws : List (Nat × Val)) : flushC C t S ws = finish C (updated C t S ws) := by
  unfold flushC; rw [h]; rfl

theorem updated_ok (hC : NoThrow C) {t} {S : UState F} (h : Fit t S) (ws : List (Nat × Val)) :
    Doc0 (updated C t S ws) ∧ Cf (Rec (updated C t S ws)) (some (updated C t S ws).var) [] t (updated C t S ws).tree ∧
      Via (fun _ => True) (begun S ws) (updated C t S ws) := by
  have hf : (begun S ws).failed = false := h.doc.fl
  have hv := Via.upd hC (T := fun _ => True) hf [] S.tree (idsIn_true t)
  have i1 := (threadInv (C := C)).upd t S.tree (begun S ws) [] [] (idsIn_true t) (by
    have := h.doc.inv.1; unfold TInv at this; exact this.of_eq rfl rfl rfl rfl rfl)
  have i2 := (threadRI (C := C)).upd t S.tree (begun S ws) [] [] (idsIn_true t) (by
    have := h.doc.ri; unfold TRI at this; exact this.of_pends rfl)
  have i3 := (threadG (C := C)).upd t S.tree (begun S ws) [] [] (idsIn_true t) ⟨h.doc.li.1, by rw [List.nil_append]; exact (gL_grp _).mp h.doc.li.2⟩
  have i4 := (threadE hC).upd t S.tree (begun S ws) [] [] (idsIn_true t) ⟨h.doc.els.same rfl rfl rfl rfl, hf⟩
  have c1 := updC_cf hC t S.tree (begun S ws) [] hf (cf_none rec_none t _ _ [] (cf_keep (S := S) (S' := begun S ws) (List.prefix_refl _) (List.prefix_refl _) h.cf))
  simp only [List.nil_append] at i1 i2 i3 i4
  refine ⟨⟨hv.f1, ?_, ?_, ⟨i3.1, (gL_grp _).mpr i3.2⟩, ?_⟩, ?_, hv.f0, hv.f1, ?_, hv.ids⟩
  · show Inv _ (ownL (updC C (begun S ws) [] t S.tree).2)
    exact i1.of_eq rfl rfl rfl rfl rfl
  · show RI _ (remsL (updC C (begun S ws) [] t S.tree).2)
    exact i2.of_pends rfl
  · exact i4.1.same rfl rfl rfl rfl
  · rw [show (updated C t S ws).var = (begun S ws).var from var_env hv.keeps.env]
    exact cf_keep (S := (updC C (begun S ws) [] t S.tree).1) (List.prefix_refl _) (List.prefix_refl _) c1
  · obtain ⟨a, b, c, d, e, f, g, h, i⟩ := hv.keeps
    exact ⟨a, b, c, d, e, f, g, h, i⟩

theorem Fit.flush (hC : NoThrow C) {t} {S : UState F} (h : Fit t S) (ws : List (Nat × Val)) : Fit t (flushC C t S ws) := by
  obtain ⟨a, b, _⟩ := updated_ok hC h ws
  rw [flushC_eq h.doc.fl]
  exact ⟨a.finish, (fin_shr a.fl b).1⟩

/-- The state of `mountC` before the end of the flush. -/
def mounting (C : UCtx F) (t : List CNode) (env : List (Nat × Val)) (intro : Bool) : UState F :=
  let r := instC (start0 env intro) none [] t
  intros C { r.1 with tree := r.2.1, ie := true } r.2.2

theorem mountC_eq (t : List CNode) (env : List (Nat × Val)) (intro : Bool) : mountC C t env intro = finish C (mounting C t env intro) := rfl

theorem mounting_ok (hC : NoThrow C) (t : List CNode) (env : List (Nat × Val)) (intro : Bool) :
    Doc0 (mounting C t env intro) ∧ Cf (Rec (mounting C t env intro)) (some (mounting C t env intro).var) [] t (mounting C t env intro).tree := by
  have hf : (start0 env intro : UState F).failed = false := rfl
  have hv := Via.inst hC (T := fun _ => True) hf none [] (idsIn_true t)
  obtain ⟨i1, m1⟩ := (threadInv (C := C)).inst t (start0 env intro) none [] [] (idsIn_true t) (Inv.empty rfl rfl rfl rfl)
  have i2 := ((threadRI (C := C)).inst t (start0 env intro) none [] [] (idsIn_true t) ⟨by simp, by simp, fun q h => by simp [pendb, start0] at h⟩).1
  have i3 := ((threadG (C := C)).inst t (start0 env intro) none [] [] (idsIn_true t) ⟨by intro x hx; simp [start0] at hx, rfl⟩).1
  have i4 := ((threadE hC).inst t (start0 env intro) none [] [] (idsIn_true t) ⟨⟨by simp [start0], by simp, by simp, by simp [start0], by simp [tds, start0], by simp [start0]⟩, hf⟩).1
  have c1 := instC_cf hC t (start0 env intro) none [] hf
  unfold mounting
  dsimp only
  generalize instC (start0 env intro : UState F) none [] t = r at hv i1 m1 i2 i3 i4 c1 ⊢
  simp only [List.nil_append] at i1 i2 i3 i4
  let S1 : UState F := { r.1 with tree := r.2.1, ie := true }
  have I1 : Inv S1 (ownL r.2.1) := i1.of_eq rfl rfl rfl rfl rfl
  have a := Adds.intros hC r.2.2 S1 hv.f1
  have et : (intros C S1 r.2.2).tree = r.2.1 := intros_tree C r.2.2 S1
  have k := a.keeps (fun x hx q hq => by
    obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hx
    rw [inSig_pend hm] at hq; cases hq)
  refine ⟨⟨a.fl.trans hv.f1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold TInv; rw [et]; exact inv_intros C r.2.2 S1 I1 m1
  · unfold TRI; rw [et]; exact (RI.of_pends (S' := S1) i2 rfl).of_dec a.dec
  · unfold LInv; rw [et]; exact ⟨pk_intros (C := C) S1 r.2.2 i3.1, (gL_grp _).mpr i3.2⟩
  · rw [et]; exact (ElsOK.same (S' := S1) i4.1 rfl rfl rfl rfl).same a.els a.info a.tds rfl
  · rw [et, var_env k.env, show S1.var = (start0 env intro : UState F).var from var_env hv.keeps.env]
    exact cf_keep k.info k.mgrs (cf_keep (S := r.1) (S' := S1) (List.prefix_refl _) (List.prefix_refl _) c1)

theorem Fit.mount (hC : NoThrow C) (t : List CNode) (env : List (Nat × Val)) (intro : Bool) : Fit t (mountC C t env intro) := by
  obtain ⟨a, b⟩ := mounting_ok hC t env intro
  rw [mountC_eq]
  exact ⟨a.finish, (fin_shr a.fl b).1⟩

end SvelteRender.Pkg15Components10
