/-
  Annex D.6 (SvelteRender), area render-motion: the fixing of the removed items of an animated each
  block (animate.fix, step 5 of AnimateEachUpdate, sec-animateeachupdate) over a layout that is a
  parameter: the bounding rectangle, the computed size and whether an element is positioned are
  functions of the inline styles of all elements, so taking one item out of the layout can change
  what another item measures.

  `fixAll` follows the clause: every removed item is measured first, then all of them get their
  inline position and size, then the translations are computed in the resulting layout. `fixSeq`
  fixes the items one after the other, as Svelte 5.59.2 does (sec-annex-f-animate-fix-several).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion.
-/
import SvelteRender.MotionLib

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Motion

open Lean.Grind

variable {F : Type} [Field F] [DecidableEq F]

/-- The inline styles that fixing writes: whether `position` is `absolute`, the inline width and
    height, and the translations of the inline `transform` in source order (sec-animate-fix). -/
structure Inline (F : Type) where
  abs : Bool
  size : Option (F × F)
  shifts : List (F × F)
deriving DecidableEq, Repr

/-- The inline styles of all elements, by the number of the item (sec-animate-fix). -/
abbrev Styles (F : Type) := Nat → Inline F

/-- What the host computes from the inline styles (sec-animateeachupdate step 5): the bounding client
    rectangle, the computed width and height, and whether the computed `position` is `absolute` or
    `fixed`. -/
structure Layout (F : Type) where
  rect : Styles F → Nat → Rect F
  size : Styles F → Nat → F × F
  positioned : Styles F → Nat → Bool

/-- The removed items that are fixed: `getAnimations()` is empty (`anim` is false) and the item is
    not positioned (animate.fix, animate.fix.positioned). -/
def fixable (L : Layout F) (st : Styles F) (anim : Nat → Bool) (i : Nat) : Bool :=
  !anim i && !L.positioned st i

/-- The inline position and size of every fixed item, from what was measured before any of them was
    changed. (animate.fix) -/
def takeOut (L : Layout F) (st : Styles F) (ids : List Nat) : Styles F := fun i =>
  if i ∈ ids then { st i with abs := true, size := some (L.size st i) } else st i

/-- The fixing of the removed items of one update (step 5 of sec-animateeachupdate, animate.fix). -/
def fixAll (L : Layout F) (anim : Nat → Bool) (removed : List Nat) (st : Styles F) : Styles F :=
  let ids := removed.filter (fixable L st anim)
  let out := takeOut L st ids
  fun i =>
    if i ∈ ids then
      let a := L.rect st i
      let b := L.rect out i
      if a.left = b.left ∧ a.top = b.top then out i
      else { out i with shifts := (out i).shifts ++ [(a.left - b.left, a.top - b.top)] }
    else out i

/-- The items fixed one after the other: each is measured after the ones before it were taken out of
    the layout. Not what animate.fix requires (sec-annex-f-animate-fix-several). -/
def fixSeq (L : Layout F) (anim : Nat → Bool) (removed : List Nat) (st : Styles F) : Styles F :=
  removed.foldl (fun st i => fixAll L anim [i] st) st

/-- **Every fixed item keeps the size it had before the update took any item out of the layout**
    (animate.fix): its inline width and height are the computed ones of the original layout,
    whatever the other removed items are and however the layout shares space between them. -/
theorem fix_size (L : Layout F) (anim : Nat → Bool) (removed : List Nat) (st : Styles F) (i : Nat)
    (hi : i ∈ removed) (hf : fixable L st anim i = true) :
    (fixAll L anim removed st i).abs = true ∧
      (fixAll L anim removed st i).size = some (L.size st i) := by
  have h : i ∈ removed.filter (fixable L st anim) := List.mem_filter.2 ⟨hi, hf⟩
  simp only [fixAll, takeOut, h, ite_true]
  split <;> exact ⟨rfl, rfl⟩

/-- **The other elements are left unchanged** (animate.fix, animate.fix.positioned): the items that
    stay, the positioned items and the items with an animation. -/
theorem fix_other (L : Layout F) (anim : Nat → Bool) (removed : List Nat) (st : Styles F) (i : Nat)
    (h : i ∉ removed ∨ anim i = true ∨ L.positioned st i = true) : fixAll L anim removed st i = st i := by
  have h' : i ∉ removed.filter (fixable L st anim) := by
    intro hm
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
    simp only [fixable, Bool.and_eq_true, Bool.not_eq_true'] at h2
    rcases h with h | h | h
    · exact h h1
    · rw [h2.1] at h; cases h
    · rw [h2.2] at h; cases h
  simp only [fixAll, takeOut, h', ite_false]

/-- Translations move the element that has them by their sum and nothing else: when two styles
    differ only in translations, each appended to those of an element that is `absolute`, the left
    and the top of an element differ by the translation appended to it. It holds for the CSS
    layout when the `transform` that the element had before has no scale or rotation. (animate.fix) -/
def Layout.Translates (L : Layout F) : Prop :=
  ∀ (st st' : Styles F) (d : Nat → Option (F × F)),
    (∀ j, st' j = match d j with
      | some x => { st j with shifts := (st j).shifts ++ [x] }
      | none => st j) →
    ∀ i, (L.rect st' i).left = (L.rect st i).left + ((d i).getD (0, 0)).1 ∧
      (L.rect st' i).top = (L.rect st i).top + ((d i).getD (0, 0)).2

/-- **Every fixed item stays where it was** (animate.fix): in a layout in which a translation moves
    only the element that has it, after the fixing of all removed items the left and the top of the
    rectangle of each of them are those of its from rectangle, although taking the items out of the
    layout moved them. -/
theorem fix_place (L : Layout F) (hL : L.Translates) (anim : Nat → Bool) (removed : List Nat)
    (st : Styles F) (i : Nat) (hi : i ∈ removed) (hf : fixable L st anim i = true) :
    (L.rect (fixAll L anim removed st) i).left = (L.rect st i).left ∧
      (L.rect (fixAll L anim removed st) i).top = (L.rect st i).top := by
  have hm : i ∈ removed.filter (fixable L st anim) := List.mem_filter.2 ⟨hi, hf⟩
  let out := takeOut L st (removed.filter (fixable L st anim))
  let d : Nat → Option (F × F) := fun j =>
    if j ∈ removed.filter (fixable L st anim) then
      if (L.rect st j).left = (L.rect out j).left ∧ (L.rect st j).top = (L.rect out j).top then none
      else some ((L.rect st j).left - (L.rect out j).left, (L.rect st j).top - (L.rect out j).top)
    else none
  have h := hL out (fixAll L anim removed st) d (by
    intro j
    simp only [fixAll, d, out]
    by_cases hj : j ∈ removed.filter (fixable L st anim)
    · simp only [hj, ite_true]
      split <;> rfl
    · simp only [hj, ite_false]) i
  rw [h.1, h.2]
  simp only [d, hm, ite_true]
  split
  · rename_i he
    rw [he.1, he.2]
    constructor <;> simp only [Option.getD_none] <;> grind
  · constructor <;> simp only [Option.getD_some] <;> grind

/-- One removed item: both orders are the same (animate.fix). -/
theorem fixSeq_single (L : Layout F) (anim : Nat → Bool) (i : Nat) (st : Styles F) :
    fixSeq L anim [i] st = fixAll L anim [i] st := rfl

/-- A row of `n` items that share the width 60 (a flex container whose items grow): an item in the
    flow has the width 60 divided by the number of items in the flow; an item taken out of it has
    its inline size. (sec-annex-f-animate-fix-several) -/
def flexRow (n : Nat) : Layout Rat where
  size st i := if (st i).abs then (st i).size.getD (0, 0)
    else (60 / (((List.range n).filter (fun j => !(st j).abs)).length : Nat), 10)
  rect st i := ⟨((st i).shifts.map (·.1)).sum, ((st i).shifts.map (·.2)).sum, 0, 0⟩
  positioned st i := (st i).abs

/-- **Fixing the items one after the other gives other sizes** (animate.fix,
    sec-annex-f-animate-fix-several): when two of three items that share the width 60 are removed by
    one update, both get the inline width 20 that they had, and the item fixed second would get 30
    if the items were fixed one after the other. -/
theorem fix_order_matters :
    let st : Styles Rat := fun _ => ⟨false, none, []⟩
    let anim : Nat → Bool := fun _ => false
    [0, 1].map (fun i => (fixAll (flexRow 3) anim [0, 1] st i).size) = [some (20, 10), some (20, 10)] ∧
      [0, 1].map (fun i => (fixSeq (flexRow 3) anim [0, 1] st i).size) =
        [some (20, 10), some (30, 10)] := by
  decide +kernel

end Motion
end SvelteRender
