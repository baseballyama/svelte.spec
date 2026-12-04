/-
  Annex D.6 (SvelteRender), area rows-09-13-21: a unit that the update selects again is kept, not
  created again (sec-updatebranchslot steps 2 and 4, sec-createeachblock step 3.d.v,
  each.keyed.reuse, transition.outro.resume).

  * `slotUpd_reuse`: UpdateBranchSlot for the key of an existing unit keeps that unit: after the
    update the shown unit of that key is the old unit, resumed if it was being removed, whose
    content is the update of its old content (not a creation).
  * `eachUpd_reuse`: the update of a keyed each block keeps every item whose key is in the new
    list: after the update it is shown, with its old content (resumed, step 3.d.v.2) or the update
    of its old content (kept, step 3.d.v.1); no item is created for its key.
  * `updL_flat`, `eachUpd_reuse_flat`: the machine's update of content made of elements only
    returns that content unchanged, so in the each blocks of the theorems of
    `Rows091321Doc.lean` (`DocT`) a kept or resumed item keeps its element instances.

  These are properties of the update operations for every state; they are not lifted to the
  position of a block in the tree of a reachable state. The identity of DOM nodes is observed by
  the generated tests of this area.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-doc-reuse.
-/
import SvelteRender.Rows091321Doc

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Doc

open Lean.Grind
open Rows091321 Live Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]
variable (C : UCtx F)

/-- The fold of the creation step of an each block keeps the items it starts with
    (sec-createeachblock step 3.d.vi creates items only for new keys). -/
theorem cStep_keep (create : UState F → Nat → UState F × List INode) :
    ∀ (l : List Nat) (acc : UState F × List IUnit), ∀ u ∈ acc.2, u ∈ (l.foldl (cStep create) acc).2
  | [], _, u, hu => hu
  | k :: l, (S1, out), u, hu => by
    simp only [List.foldl_cons]
    apply cStep_keep create l
    simp only [cStep]
    split
    · exact hu
    · simp [hu]

/-- A unit processed by a fold that appends one related unit per unit (`fold_out`) has its
    related unit in the result. -/
theorem exists_of_fold {β : Type} {f : β → IUnit → β} {o : β → List IUnit} {R : IUnit → IUnit → Prop}
    {P : IUnit → Prop} (hf : ∀ b u, ∃ u', o (f b u) = o b ++ [u'] ∧ R u u') (us : List IUnit) (b : β)
    (hb : o b = []) (u : IUnit) (hu : u ∈ us) (hP : ∀ u', R u u' → P u') : ∃ u1 ∈ o (us.foldl f b), P u1 := by
  obtain ⟨outs, e1, -, r1⟩ := fold_out f o (fun _ => True) (fun _ => True) R
    (fun b u _ _ => by obtain ⟨u', h1, h2⟩ := hf b u; exact ⟨u', h1, trivial, h2⟩) us b (fun _ _ => trivial) trivial
  rw [e1, hb, List.nil_append]
  obtain ⟨u1, hu1, r⟩ := forall2_exists r1 u hu
  exact ⟨u1, hu1, hP u1 r⟩

/-- **UpdateBranchSlot keeps the unit of the selected key** (sec-updatebranchslot steps 1, 2 and
    4; if.select, key.change, transition.outro.resume: "its DOM nodes MUST be kept"): when the
    slot has a unit `u` with the selected key `k`, shown or being removed, the units after the
    update include a shown unit with key `k` whose content is the update `upd` of the content of
    `u`, in some state. The content is not created again (`create` is not used for it). -/
theorem slotUpd_reuse (k : Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (us : List IUnit) (S : UState F)
    (u : IUnit) (hu : u ∈ us) (hk : u.key = k) :
    ∃ u' ∈ (slotUpd C S (some k) create upd us).2, u'.key = k ∧ u'.st = .on ∧
      ∃ S' : UState F, u'.kids = (upd S' u.kids).2 := by
  rw [slotUpd_split]
  have hany : us.any (fun u => u.key == k) = true := List.any_eq_true.mpr ⟨u, hu, by simp [hk]⟩
  -- steps 2 and 3: the unit stays, with its content, and is shown
  have h23 : ∃ u1 ∈ (st23 C S (some k) create us).2, u1.key = k ∧ u1.st = .on ∧ u1.kids = u.kids := by
    simp only [st23]
    simp only [hany, ↓reduceIte]
    refine exists_of_fold (o := Prod.snd)
      (R := fun u u' => u'.key = u.key ∧ u'.kids = u.kids ∧ (u.key = k → u'.st = .on))
      (P := fun u1 => u1.key = k ∧ u1.st = .on ∧ u1.kids = u.kids) ?_ us _ (by rfl) u hu
      (fun u' r => ⟨by rw [r.1, hk], r.2.2 hk, r.2.1⟩)
    intro acc u
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k', st, g, kids⟩ := u
    simp only
    by_cases hk' : k' = k
    · subst hk'
      cases st with
      | leaving p => exact ⟨.mk k' .on none kids, by simp [resumeUnit_snd], by simp⟩
      | on => exact ⟨.mk k' .on g kids, by simp, by simp⟩
    · have : (k' == k) = false := by simpa using hk'
      exact ⟨.mk k' st g kids, by simp [this], by simp [hk']⟩
  obtain ⟨u1, hu1, k1, s1, c1⟩ := h23
  -- step 4: the shown unit of the selected key is updated
  obtain ⟨outs, e1, -, r1⟩ := fold_out (st4 C (some k) upd) Prod.snd (fun _ => True) (fun _ => True)
      (fun u u' => u'.key = u.key ∧ (u.key = k → u.st = .on → u'.st = .on ∧
        ∃ S' : UState F, u'.kids = (upd S' u.kids).2))
      (by
        intro acc u _ _
        obtain ⟨S1, out⟩ := acc
        obtain ⟨k', st, g, kids⟩ := u
        simp only [st4]
        by_cases hw : k' = k
        · subst hw
          cases st with
          | on => exact ⟨.mk k' .on g (upd S1 kids).2, by simp [IUnit.withKids], trivial, rfl,
              fun _ _ => ⟨rfl, S1, rfl⟩⟩
          | leaving p => exact ⟨.mk k' (.leaving p) g kids, by simp, trivial, rfl, fun _ h => by cases h⟩
        · have hw' : (some k' == some k) = false := by simpa using hw
          cases st with
          | on =>
            obtain ⟨p, hp⟩ := pauseUnit_snd C S1 none (.mk k' .on g kids)
            refine ⟨(pauseUnit C S1 none (.mk k' .on g kids)).2, by simp [hw'], trivial, ?_, fun h => absurd h hw⟩
            rw [hp]; rfl
          | leaving p => exact ⟨.mk k' (.leaving p) g kids, by simp [hw'], trivial, rfl, fun h => absurd h hw⟩)
      _ (_, []) (fun _ _ => trivial) trivial
  simp only [List.nil_append] at e1
  rw [e1]
  obtain ⟨u2, hu2, r⟩ := forall2_exists r1 u1 hu1
  obtain ⟨s2, S', c2⟩ := r.2 k1 s1
  exact ⟨u2, hu2, by rw [r.1, k1], s2, S', by rw [c2, c1]⟩

/-- **The update of a keyed each block keeps every item whose key stays in the list**
    (sec-createeachblock step 3.d.v, each.keyed.reuse, transition.outro.resume,
    transition.outro.each-group-resume): an item `u` whose key is one of the new keys `ks` is,
    after the update, a shown item with the same key that has left its outro group; if `u` was
    being removed its content is the old content (step 3.d.v.2, ResumeEffect), and if `u` was
    shown its content is the update `upd` of the old content (step 3.d.v.1). No item is created
    for that key. -/
theorem eachUpd_reuse (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (us : List IUnit) (S : UState F)
    (u : IUnit) (hu : u ∈ us) (hs : selected ks u = true) :
    ∃ u' ∈ (eachUpd C S anim oldKs ks create upd us).2, u'.key = u.key ∧ u'.st = .on ∧
      ((∃ p, u.st = .leaving p) → u'.kids = u.kids ∧ u'.grp = none) ∧
      (u.st = .on → ∃ S' : UState F, u'.kids = (upd S' (u.key.headD 0) u.kids).2) := by
  rw [eachUpd_split]
  obtain ⟨outs, e1, -, r1⟩ := fold_out (eStep C ks S.ngroups upd) (fun acc => acc.2.1)
      (fun _ => True) (fun _ => True)
      (fun u u' => u'.key = u.key ∧ (selected ks u = true → u'.st = .on ∧
        ((∃ p, u.st = .leaving p) → u'.kids = u.kids ∧ u'.grp = none) ∧
        (u.st = .on → ∃ S' : UState F, u'.kids = (upd S' (u.key.headD 0) u.kids).2)))
      (by
        intro acc u _ _
        obtain ⟨S1, out, res⟩ := acc
        obtain ⟨k', st, g, kids⟩ := u
        simp only [eStep]
        by_cases hsel : selected ks (.mk k' st g kids) = true
        · cases st with
          | leaving p =>
            exact ⟨.mk k' .on none kids, by simp [hsel, resumeUnit_snd], trivial, rfl,
              fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩⟩
          | on =>
            exact ⟨.mk k' .on g (upd S1 (k'.headD 0) kids).2, by simp [hsel, IUnit.withKids], trivial, rfl,
              fun _ => ⟨rfl, (fun ⟨_, h⟩ => by cases h), fun _ => ⟨S1, rfl⟩⟩⟩
        · have hsel' : selected ks (.mk k' st g kids) = false := by simpa using hsel
          cases st with
          | on =>
            obtain ⟨p, hp⟩ := pauseUnit_snd C S1 (some S.ngroups) (.mk k' .on g kids)
            refine ⟨(pauseUnit C S1 (some S.ngroups) (.mk k' .on g kids)).2, by simp [hsel'], trivial, ?_,
              fun h => absurd h hsel⟩
            rw [hp]; rfl
          | leaving p =>
            exact ⟨.mk k' (.leaving p) g kids, by simp [hsel'], trivial, rfl, fun h => absurd h hsel⟩)
      us (eS1 S anim ks us, [], []) (fun _ _ => trivial) trivial
  simp only [List.nil_append] at e1
  obtain ⟨u1, hu1, r⟩ := forall2_exists r1 u hu
  refine ⟨u1, ?_, r.1, (r.2 hs).1, (r.2 hs).2.1, (r.2 hs).2.2⟩
  apply cStep_keep
  rw [e1]; exact hu1

/-- **The machine's update of content made of elements only returns it unchanged** (sec-flush:
    an element without blocks has nothing that a write of a variable of the machine changes;
    attributes and text are not modelled). -/
theorem updL_flat (S : UState F) (path : List Nat) :
    ∀ (ns : List UNode) (is : List INode), FlatL ns = true → ConfL ns is → (updL C S path ns is).2 = is
  | [], is, _, _ => by simp [updL]
  | .el _ _ _ _ kT :: rT, [], _, hc => by simp [ConfL] at hc
  | .el _ _ _ _ kT :: rT, .el iid ms kids :: rest, hf, hc => by
    simp only [FlatL, Bool.and_eq_true] at hf
    simp only [ConfL] at hc
    simp only [updL, updL_flat S path kT kids hf.1 hc.1,
      updL_flat (updL C S path kT kids).1 path rT rest hf.2 hc.2]
  | .el _ _ _ _ kT :: rT, .slot _ _ :: _, _, hc => by simp [ConfL] at hc
  | .ifb _ _ _ :: _, _, hf, _ | .keyb _ _ _ :: _, _, hf, _ | .each _ _ _ :: _, _, hf, _
  | .dyn _ _ _ _ _ :: _, _, hf, _ | .later _ :: _, _, hf, _ | .nested :: _, _, hf, _ => by simp [FlatL] at hf

/-- **A kept or resumed item of an each block of elements keeps its element instances**
    (each.keyed.reuse: "its DOM nodes are kept, not recreated"; transition.outro.resume): for the
    update of a keyed each block as the machine performs it in a flush (`updL`), whose body is
    made of elements only (`DocT`), every item whose key is in the new list is, after the update, a
    shown item with the same key and exactly the same content (the same element instances). -/
theorem eachUpd_reuse_flat (anim : Option Nat) (oldKs ks : List Nat) (path : List Nat)
    (body : List UNode) (hb : FlatL body = true)
    (create : UState F → Nat → UState F × List INode) (us : List IUnit) (hc : ∀ u ∈ us, ConfL body u.kids)
    (S : UState F) (u : IUnit) (hu : u ∈ us) (hs : selected ks u = true) :
    ∃ u' ∈ (eachUpd C S anim oldKs ks create (fun S k ks => updL C S (path ++ [k]) body ks) us).2,
      u'.key = u.key ∧ u'.st = .on ∧ u'.kids = u.kids := by
  obtain ⟨u', hu', k', s', hl, ho⟩ := eachUpd_reuse C anim oldKs ks create _ us S u hu hs
  refine ⟨u', hu', k', s', ?_⟩
  cases e : u.st with
  | leaving p => exact (hl ⟨p, e⟩).1
  | on =>
    obtain ⟨S', h⟩ := ho e
    rw [h]; exact updL_flat C S' _ body u.kids hb (hc u hu)

end Doc
end MotionU
end SvelteRender
