/-
  Annex D.8 (SvelteStyle): the corrected PossibleElementSiblings with one change in step 4.b of
  NestedSiblings (sec-possibleelementsiblings): a component contributes its NestedSiblings as
  probably, since it may render nothing. With this change (`fixZ`) the search over-approximates
  the preceding siblings of every render in which components render their children at most once
  (nothing or once, in place), which the specification as it stands does not
  (`ExtCounter.zero_counter`): `sibHypDoc_zero`, `prune_sound_zero`. Every other part of the
  analysis is that of `AParams.fix`. The definitions here mirror those of `FullAnalysis.lean`
  (same names, in the namespace `SvelteStyle.ZeroFix`); only `scanOneFix` differs, in its
  component case.
  See spec/93-annex-d-formal/08-style.md (sec-annex-d-style-not-proved).
-/
import SvelteStyle.ExtCounter

namespace SvelteStyle.ZeroFix

open SvelteStyle

/-! ## NestedSiblings with components -/

mutual

/-- Step 4 of NestedSiblings over the fragments `fs` of `n` (sec-possibleelementsiblings), with
    components scanned (`scanOneFix`). -/
def nestedFragsFix (dir : Dir) (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    List (Option (List Node)) → List Entry × Bool
  | [] => ([], true)
  | f :: fs =>
    let (m1, ex1) := nestedOptFix dir adj n c i f
    let (m2, ex2) := nestedFragsFix dir adj n c (i + 1) fs
    (m1 ++ m2, ex1 && ex2)
  termination_by structural fs => fs

/-- Steps 4.a-4.c of NestedSiblings for one fragment (sec-possibleelementsiblings). -/
def nestedOptFix (dir : Dir) (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    Option (List Node) → List Entry × Bool
  | none => ([], false)
  | some f =>
    let (m, _) := match dir with
      | .fwd => scanFwdFix dir adj n i c 0 f
      | .bwd => scanBwdFix dir adj n i c 0 f
    (m, hasDef m)
  termination_by structural f => f

/-- Step 4.b of NestedSiblings, scanning from the first node (sec-possibleelementsiblings). -/
def scanFwdFix (dir : Dir) (adj : Bool) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    List Node → List Entry × Bool
  | [] => ([], false)
  | m :: ms =>
    let (e1, s1) := scanOneFix dir adj (⟨owner, fi, j⟩ :: c) m
    if s1 then (e1, true)
    else let (e2, s2) := scanFwdFix dir adj owner fi c (j + 1) ms; (e1 ++ e2, s2)
  termination_by structural ms => ms

/-- Step 4.b of NestedSiblings, scanning from the last node (sec-possibleelementsiblings). -/
def scanBwdFix (dir : Dir) (adj : Bool) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    List Node → List Entry × Bool
  | [] => ([], false)
  | m :: ms =>
    let (e2, s2) := scanBwdFix dir adj owner fi c (j + 1) ms
    if s2 then (e2, true)
    else let (e1, s1) := scanOneFix dir adj (⟨owner, fi, j⟩ :: c) m; (e2 ++ e1, s1)
  termination_by structural ms => ms

/-- Step 4.b of NestedSiblings for one node, with the change proposed in
    sec-annex-d-style-not-proved (sec-possibleelementsiblings): a regular element is definitely
    there (and ends the scan if `adj`); a `svelte:element` probably; a block contributes its
    NestedSiblings (and ends the scan if `adj` and that has a definitely entry); a component is
    probably there and contributes its NestedSiblings **with every value probably** (it may
    render nothing), without ending the scan. `SvelteStyle.scanOneFix` (the specification as it
    stands) keeps the definitely entries of the children. -/
def scanOneFix (dir : Dir) (adj : Bool) (c : List TFrame) : Node → List Entry × Bool
  | n@(.el ..) => ([(.el ⟨n, c⟩, true)], adj)
  | n@(.dyn ..) => ([(.el ⟨n, c⟩, false)], false)
  | n@(.cond fs _) =>
    let (m, ex) := nestedFragsFix dir adj n c 0 fs
    let m := if ex then m else allProbably m
    (m, adj && hasDef m)
  | n@(.each b a _) =>
    let (m1, _) := match dir with
      | .fwd => scanFwdFix dir adj n 0 c 0 b
      | .bwd => scanBwdFix dir adj n 0 c 0 b
    let (m2, ex2) := nestedOptFix dir adj n c 1 a
    let m := if hasDef m1 && ex2 then m1 ++ m2 else allProbably (m1 ++ m2)
    (m, adj && hasDef m)
  | n@(.comp k) =>
    let (m, _) := match dir with
      | .fwd => scanFwdFix dir adj n 0 c 0 k
      | .bwd => scanBwdFix dir adj n 0 c 0 k
    ((.comp, false) :: allProbably m, false)
  | .html => ([(.comp, false)], false)
  | _ => ([], false)
  termination_by structural n => n

end

/-- NestedSiblings(n, direction, adjacentOnly) (sec-possibleelementsiblings) of a block or a
    component, with components scanned. -/
def nestedFix (dir : Dir) (adj : Bool) (c : List TFrame) : Node → List Entry
  | n@(.cond fs _) => let (m, ex) := nestedFragsFix dir adj n c 0 fs; if ex then m else allProbably m
  | n@(.each b a _) =>
    let (m1, _) := match dir with
      | .fwd => scanFwdFix dir adj n 0 c 0 b
      | .bwd => scanBwdFix dir adj n 0 c 0 b
    let (m2, ex2) := nestedOptFix dir adj n c 1 a
    if hasDef m1 && ex2 then m1 ++ m2 else allProbably (m1 ++ m2)
  | n@(.comp k) =>
    let (m, _) := match dir with
      | .fwd => scanFwdFix dir adj n 0 c 0 k
      | .bwd => scanBwdFix dir adj n 0 c 0 k
    if hasDef m then m else allProbably m
  | _ => []

/-- Step 2.a of PossibleElementSiblings (sec-possibleelementsiblings) with `nestedFix`. -/
def sibScanFix (dir : Dir) (adj : Bool) (f : TFrame) (rest : List TFrame) (ix : Nat → Nat) :
    Nat → List Node → List Entry × Bool
  | _, [] => ([], false)
  | k, n :: ns =>
    let c := { f with idx := ix k } :: rest
    let (e, stop) : List Entry × Bool := match n with
      | .el _ _ as _ => if hasSlotAttr as then ([], false) else ([(.el ⟨n, c⟩, true)], adj)
      | .dyn .. => ([(.el ⟨n, c⟩, false)], false)
      | .comp _ =>
        let m := nestedFix dir adj c n
        ((.comp, false) :: m, false)
      | .cond .. | .each .. =>
        let m := nestedFix dir adj c n
        (m, adj && hasDef m)
      | .html => ([(.comp, false)], false)
      | _ => ([], false)
    if stop then (e, true)
    else let (e2, s2) := sibScanFix dir adj f rest ix (k + 1) ns; (e ++ e2, s2)

/-- PossibleElementSiblings(node, direction, adjacentOnly, seen) (sec-possibleelementsiblings),
    with components scanned in NestedSiblings. -/
def possibleSiblingsFix (dir : Dir) (adj : Bool) : List TFrame → List Entry
  | [] => []
  | f :: rest =>
    let ns := match dir with | .fwd => f.after | .bwd => f.before
    let ix : Nat → Nat := match dir with | .fwd => fun k => f.idx + 1 + k | .bwd => fun k => f.idx - 1 - k
    let (m, stop) := sibScanFix dir adj f rest ix 0 ns
    if stop then m
    else
      match f.owner with
      | .comp _ => m ++ possibleSiblingsFix dir adj rest
      | .cond .. => m ++ possibleSiblingsFix dir adj rest
      | o@(.each ..) =>
        m ++ (if f.fi = 0 then nestedFix dir adj rest o else []) ++ possibleSiblingsFix dir adj rest
      | _ => m


/-- The analysis with the change of step 4.b proposed in sec-annex-d-style-not-proved
    (sec-css-selector-analysis): `AParams.fix` with this PossibleElementSiblings. -/
def fixZ : AParams := ⟨possibleSiblingsFix, possibleValuesFix⟩

/-- PruneStyleSheet with the change of step 4.b (sec-prunestylesheet). -/
def pruneFixZ (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel) (sx : Bool := true) :
    Marks :=
  pruneP fixZ sheet t fuel sx

end SvelteStyle.ZeroFix
