/-
  Annex D.8 (SvelteStyle): PossibleElementSiblings with step 2.a.i as corrected for `slot`
  attributes (sec-possibleelementsiblings): an element with a `slot` attribute is skipped only
  when the node that owns its fragment is a component, which passes the element to one of its
  slots instead of rendering it in place (legacy.slot-attr.early.placement). Two versions:

  - `S0` follows the specification before the correction of step 4.b that this model found:
    step 2.a.i corrected, NestedSiblings (step 4.b) unchanged, so that the scan of a component's children still counts an element with a `slot`
    attribute as definitely there and stops at it (`IntegCounter.slotNested_counter`);
  - `slotP` also changes step 4.b for such an element, as sec-possibleelementsiblings now
    specifies (sec-annex-d-style-not-proved): it is probably there and does not end the scan, which is what
    makes the search sound (`IntegSiblings.sibHypDoc_integ`).

  Both include the correction of step 4.b for components that may render nothing
  (`ZeroFix.scanOneFix`). The definitions mirror those of `ExtZeroAnalysis.lean`, in the
  namespace `SvelteStyle.Integ`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.ExtZeroSiblings

namespace SvelteStyle.Integ

open SvelteStyle

/-- The node that owns the fragment of the innermost level of a context is a component
    (sec-possibleelementsiblings step 2.a.i: "the node that owns F is a component"). -/
def ownerIsComp : List TFrame → Bool
  | f :: _ => match f.owner with | .comp _ => true | _ => false
  | [] => false

/-- Step 2.a.i of PossibleElementSiblings as corrected (sec-possibleelementsiblings,
    legacy.slot-attr.early.placement): an element with the attributes `as` and the context `c` is
    skipped when it has a `slot` attribute and the node that owns its fragment is a component. -/
def slotSkip (c : List TFrame) (as : List Attr) : Bool := hasSlotAttr as && ownerIsComp c

/-! ## NestedSiblings with the slot correction of step 4.b -/

mutual

/-- Step 4 of NestedSiblings over the fragments `fs` of `n` (sec-possibleelementsiblings). -/
def nestedFragsS (dir : Dir) (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    List (Option (List Node)) → List Entry × Bool
  | [] => ([], true)
  | f :: fs =>
    let (m1, ex1) := nestedOptS dir adj n c i f
    let (m2, ex2) := nestedFragsS dir adj n c (i + 1) fs
    (m1 ++ m2, ex1 && ex2)
  termination_by structural fs => fs

/-- Steps 4.a-4.c of NestedSiblings for one fragment (sec-possibleelementsiblings). -/
def nestedOptS (dir : Dir) (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    Option (List Node) → List Entry × Bool
  | none => ([], false)
  | some f =>
    let (m, _) := match dir with
      | .fwd => scanFwdS dir adj n i c 0 f
      | .bwd => scanBwdS dir adj n i c 0 f
    (m, hasDef m)
  termination_by structural f => f

/-- Step 4.b of NestedSiblings, scanning from the first node (sec-possibleelementsiblings). -/
def scanFwdS (dir : Dir) (adj : Bool) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    List Node → List Entry × Bool
  | [] => ([], false)
  | m :: ms =>
    let (e1, s1) := scanOneS dir adj (⟨owner, fi, j⟩ :: c) m
    if s1 then (e1, true)
    else let (e2, s2) := scanFwdS dir adj owner fi c (j + 1) ms; (e1 ++ e2, s2)
  termination_by structural ms => ms

/-- Step 4.b of NestedSiblings, scanning from the last node (sec-possibleelementsiblings). -/
def scanBwdS (dir : Dir) (adj : Bool) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    List Node → List Entry × Bool
  | [] => ([], false)
  | m :: ms =>
    let (e2, s2) := scanBwdS dir adj owner fi c (j + 1) ms
    if s2 then (e2, true)
    else let (e1, s1) := scanOneS dir adj (⟨owner, fi, j⟩ :: c) m; (e2 ++ e1, s1)
  termination_by structural ms => ms

/-- Step 4.b of NestedSiblings for one node, with the slot correction now specified
    (sec-possibleelementsiblings; found in sec-annex-d-style-not-proved): a regular element is definitely
    there (and ends the scan if `adj`), **unless it has a `slot` attribute and the node that owns
    its fragment is a component: then it is probably there (the component renders it in one of
    its slots, or not at all) and does not end the scan**; a `svelte:element` is probably there;
    a block contributes its NestedSiblings (and ends the scan if `adj` and that has a definitely
    entry); a component is probably there and contributes its NestedSiblings with every value
    probably, without ending the scan; an `{@html ...}` tag is probably there. -/
def scanOneS (dir : Dir) (adj : Bool) (c : List TFrame) : Node → List Entry × Bool
  | n@(.el _ _ as _) =>
    if slotSkip c as then ([(.el ⟨n, c⟩, false)], false) else ([(.el ⟨n, c⟩, true)], adj)
  | n@(.dyn ..) => ([(.el ⟨n, c⟩, false)], false)
  | n@(.cond fs _) =>
    let (m, ex) := nestedFragsS dir adj n c 0 fs
    let m := if ex then m else allProbably m
    (m, adj && hasDef m)
  | n@(.each b a _) =>
    let (m1, _) := match dir with
      | .fwd => scanFwdS dir adj n 0 c 0 b
      | .bwd => scanBwdS dir adj n 0 c 0 b
    let (m2, ex2) := nestedOptS dir adj n c 1 a
    let m := if hasDef m1 && ex2 then m1 ++ m2 else allProbably (m1 ++ m2)
    (m, adj && hasDef m)
  | n@(.comp k) =>
    let (m, _) := match dir with
      | .fwd => scanFwdS dir adj n 0 c 0 k
      | .bwd => scanBwdS dir adj n 0 c 0 k
    ((.comp, false) :: allProbably m, false)
  | .html => ([(.comp, false)], false)
  | _ => ([], false)
  termination_by structural n => n

end

/-- NestedSiblings(n, direction, adjacentOnly) (sec-possibleelementsiblings) of a block or a
    component, with the slot correction of step 4.b. -/
def nestedS (dir : Dir) (adj : Bool) (c : List TFrame) : Node → List Entry
  | n@(.cond fs _) => let (m, ex) := nestedFragsS dir adj n c 0 fs; if ex then m else allProbably m
  | n@(.each b a _) =>
    let (m1, _) := match dir with
      | .fwd => scanFwdS dir adj n 0 c 0 b
      | .bwd => scanBwdS dir adj n 0 c 0 b
    let (m2, ex2) := nestedOptS dir adj n c 1 a
    if hasDef m1 && ex2 then m1 ++ m2 else allProbably (m1 ++ m2)
  | n@(.comp k) =>
    let (m, _) := match dir with
      | .fwd => scanFwdS dir adj n 0 c 0 k
      | .bwd => scanBwdS dir adj n 0 c 0 k
    if hasDef m then m else allProbably m
  | _ => []

/-- Step 2.a of PossibleElementSiblings (sec-possibleelementsiblings) with step 2.a.i as
    corrected for `slot` attributes and the NestedSiblings `nest`. -/
def sibScanG (nest : Dir → Bool → List TFrame → Node → List Entry) (dir : Dir) (adj : Bool)
    (f : TFrame) (rest : List TFrame) (ix : Nat → Nat) : Nat → List Node → List Entry × Bool
  | _, [] => ([], false)
  | k, n :: ns =>
    let c := { f with idx := ix k } :: rest
    let (e, stop) : List Entry × Bool := match n with
      | .el _ _ as _ => if slotSkip c as then ([], false) else ([(.el ⟨n, c⟩, true)], adj)
      | .dyn .. => ([(.el ⟨n, c⟩, false)], false)
      | .comp _ =>
        let m := nest dir adj c n
        ((.comp, false) :: m, false)
      | .cond .. | .each .. =>
        let m := nest dir adj c n
        (m, adj && hasDef m)
      | .html => ([(.comp, false)], false)
      | _ => ([], false)
    if stop then (e, true)
    else let (e2, s2) := sibScanG nest dir adj f rest ix (k + 1) ns; (e ++ e2, s2)

/-- PossibleElementSiblings(node, direction, adjacentOnly, seen) (sec-possibleelementsiblings)
    with step 2.a.i as corrected for `slot` attributes and the NestedSiblings `nest`. -/
def possibleSiblingsG (nest : Dir → Bool → List TFrame → Node → List Entry) (dir : Dir)
    (adj : Bool) : List TFrame → List Entry
  | [] => []
  | f :: rest =>
    let ns := match dir with | .fwd => f.after | .bwd => f.before
    let ix : Nat → Nat := match dir with | .fwd => fun k => f.idx + 1 + k | .bwd => fun k => f.idx - 1 - k
    let (m, stop) := sibScanG nest dir adj f rest ix 0 ns
    if stop then m
    else
      match f.owner with
      | .comp _ => m ++ possibleSiblingsG nest dir adj rest
      | .cond .. => m ++ possibleSiblingsG nest dir adj rest
      | o@(.each ..) =>
        m ++ (if f.fi = 0 then nest dir adj rest o else []) ++ possibleSiblingsG nest dir adj rest
      | _ => m

/-- PossibleElementSiblings as the specification states it (sec-possibleelementsiblings): step
    2.a.i corrected for `slot` attributes, NestedSiblings with the component correction of step
    4.b but without skipping `slot` attributes. -/
def possibleSiblingsS0 (dir : Dir) (adj : Bool) : List TFrame → List Entry :=
  possibleSiblingsG ZeroFix.nestedFix dir adj

/-- PossibleElementSiblings with step 2.a.i corrected and the slot correction of step 4.b
    (found in sec-annex-d-style-not-proved, now specified in sec-possibleelementsiblings). -/
def possibleSiblingsS (dir : Dir) (adj : Bool) : List TFrame → List Entry :=
  possibleSiblingsG nestedS dir adj

/-- The analysis as the specification states it, with step 2.a.i corrected for `slot`
    attributes (sec-css-selector-analysis). -/
def slot0 : AParams := ⟨possibleSiblingsS0, possibleValuesFix⟩

/-- The analysis with step 2.a.i corrected and the slot correction of step 4.b
    (sec-css-selector-analysis). -/
def slotP : AParams := ⟨possibleSiblingsS, possibleValuesFix⟩

/-- PruneStyleSheet with the analysis `slotP` (sec-prunestylesheet). -/
def pruneSlot (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel) (sx : Bool := true) :
    Marks :=
  pruneP slotP sheet t fuel sx

/-- PruneStyleSheet with the analysis `slot0` (sec-prunestylesheet). -/
def pruneSlot0 (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel) (sx : Bool := true) :
    Marks :=
  pruneP slot0 sheet t fuel sx

end SvelteStyle.Integ
