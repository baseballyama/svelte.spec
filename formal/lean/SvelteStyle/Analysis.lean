/-
  Annex D.8 (SvelteStyle): the selector analysis of chapter 17 (sec-css-selector-analysis):
  AncestorElements, DescendantElements, PossibleElementSiblings and NestedSiblings, AttributeMightMatch,
  IsGlobalForMatching and EveryIsGlobal, Truncate and MatchingSelectors, ApplySelector,
  ApplyCombinator, RelativeSelectorMightApply, and PruneStyleSheet with its marks.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Template

namespace SvelteStyle

/-! ## The template side -/

/-- An element of the template has the name `t` (ASCII case-insensitively)
    (step 1.h of sec-relativeselectormightapply, css.analysis.type). -/
def TRef.tagIs (e : TRef) (t : String) : Bool :=
  match e.node with
  | .el _ tag _ _ => ciEq tag t
  | _ => false

/-- The element is a `svelte:element` (sec-css-analysis-template, css.analysis.type). -/
def TRef.isDyn (e : TRef) : Bool :=
  match e.node with
  | .dyn .. => true
  | _ => false

/-- The id of an element of the template (0 for other nodes) (sec-css-scoped-elements). -/
def TRef.id (e : TRef) : Nat := e.node.elemId?.getD 0

/-- AncestorElements(node, adjacentOnly, seen) (sec-ancestorelements) for a node with the context
    `c`, without snippets and `select` elements (sec-annex-d-style-simplifications). -/
def ancestorElements : List TFrame → Bool → List TRef
  | [], _ => []
  | f :: rest, adj =>
    if f.owner.isElement then
      if adj then [⟨f.owner, rest⟩] else ⟨f.owner, rest⟩ :: ancestorElements rest adj
    else ancestorElements rest adj

mutual

/-- Step 2 of DescendantElements (sec-descendantelements) for a node with the context `c`: the
    element itself, and, unless `adj`, its descendants; for another node, the elements inside it. -/
def descNode (adj : Bool) (c : List TFrame) : Node → List TRef
  | n@(.el _ _ _ k) => ⟨n, c⟩ :: (if adj then [] else descFrag adj n 0 c 0 k)
  | n@(.dyn _ _ _ k) => ⟨n, c⟩ :: (if adj then [] else descFrag adj n 0 c 0 k)
  | n@(.cond fs _) => descFrags adj n c 0 fs
  | n@(.each b a _) => descFrag adj n 0 c 0 b ++ descOpt adj n c 1 a
  | n@(.comp k) => descFrag adj n 0 c 0 k
  | n@(.root k) => descFrag adj n 0 c 0 k
  | _ => []

/-- The elements visited in the fragments `fs` of `n`, the first at index `i`
    (sec-descendantelements). -/
def descFrags (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    List (Option (List Node)) → List TRef
  | [] => []
  | f :: fs => descOpt adj n c i f ++ descFrags adj n c (i + 1) fs

/-- The elements visited in an optional fragment `i` of `n` (sec-descendantelements). -/
def descOpt (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) : Option (List Node) → List TRef
  | none => []
  | some f => descFrag adj n i c 0 f

/-- The elements visited in the nodes `ns` of fragment `fi` of `owner`, the first at index `j`
    (sec-descendantelements). -/
def descFrag (adj : Bool) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    List Node → List TRef
  | [] => []
  | m :: ms => descNode adj (⟨owner, fi, j⟩ :: c) m ++ descFrag adj owner fi c (j + 1) ms

end

/-- DescendantElements(node, adjacentOnly, seen) (sec-descendantelements) of an element. -/
def descendantElements (e : TRef) (adj : Bool) : List TRef :=
  descFrag adj e.node 0 e.ctx 0 (e.node.frag 0)

/-- The direction of a sibling search (sec-possibleelementsiblings). -/
inductive Dir where
  | fwd
  | bwd
deriving Repr, BEq, DecidableEq, Inhabited

/-- A key of the mapping of PossibleElementSiblings: an element, or a component or an
    `{@html ...}` tag, whose content is unknown (`comp`) (sec-possibleelementsiblings,
    css.analysis.sibling-html). -/
inductive Sib where
  | el (e : TRef)
  | comp
deriving Inhabited

/-- An entry of the mapping: the key and whether it is definitely (true) or probably there
    (sec-possibleelementsiblings). -/
abbrev Entry := Sib × Bool

/-- The mapping has a definitely entry (sec-possibleelementsiblings). -/
def hasDef (m : List Entry) : Bool := m.any (·.2)

/-- Step 5 of NestedSiblings: every value becomes probably (sec-possibleelementsiblings). -/
def allProbably (m : List Entry) : List Entry := m.map fun (s, _) => (s, false)

mutual

/-- Step 4 of NestedSiblings over the fragments `fs` of `n` (the first at index `i`): the merged
    mapping and whether every fragment is present and has a definitely entry
    (sec-possibleelementsiblings). -/
def nestedFrags (dir : Dir) (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    List (Option (List Node)) → List Entry × Bool
  | [] => ([], true)
  | f :: fs =>
    let (m1, ex1) := nestedOpt dir adj n c i f
    let (m2, ex2) := nestedFrags dir adj n c (i + 1) fs
    (m1 ++ m2, ex1 && ex2)
  termination_by structural fs => fs

/-- Steps 4.a-4.c of NestedSiblings for one fragment (sec-possibleelementsiblings). -/
def nestedOpt (dir : Dir) (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    Option (List Node) → List Entry × Bool
  | none => ([], false)
  | some f =>
    let (m, _) := match dir with
      | .fwd => scanFwd dir adj n i c 0 f
      | .bwd => scanBwd dir adj n i c 0 f
    (m, hasDef m)
  termination_by structural f => f

/-- Step 4.b of NestedSiblings, scanning the nodes `ms` (the first at index `j`) of fragment `fi`
    of `owner` from the first: the mapping and whether the scan ended
    (sec-possibleelementsiblings). -/
def scanFwd (dir : Dir) (adj : Bool) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    List Node → List Entry × Bool
  | [] => ([], false)
  | m :: ms =>
    let (e1, s1) := scanOne dir adj (⟨owner, fi, j⟩ :: c) m
    if s1 then (e1, true)
    else let (e2, s2) := scanFwd dir adj owner fi c (j + 1) ms; (e1 ++ e2, s2)
  termination_by structural ms => ms

/-- Step 4.b of NestedSiblings, scanning the nodes `ms` from the last
    (sec-possibleelementsiblings). -/
def scanBwd (dir : Dir) (adj : Bool) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    List Node → List Entry × Bool
  | [] => ([], false)
  | m :: ms =>
    let (e2, s2) := scanBwd dir adj owner fi c (j + 1) ms
    if s2 then (e2, true)
    else let (e1, s1) := scanOne dir adj (⟨owner, fi, j⟩ :: c) m; (e2 ++ e1, s1)
  termination_by structural ms => ms

/-- Step 4.b of NestedSiblings for one node with the context `c`: a regular element is definitely
    there (and ends the scan if `adj`); a `svelte:element` probably; a block contributes its
    NestedSiblings (and ends the scan if `adj` and that has a definitely entry); an `{@html ...}`
    tag is probably there (css.analysis.sibling-html); other nodes,
    including components, contribute nothing (sec-possibleelementsiblings). -/
def scanOne (dir : Dir) (adj : Bool) (c : List TFrame) : Node → List Entry × Bool
  | n@(.el ..) => ([(.el ⟨n, c⟩, true)], adj)
  | n@(.dyn ..) => ([(.el ⟨n, c⟩, false)], false)
  | n@(.cond fs _) =>
    let (m, ex) := nestedFrags dir adj n c 0 fs
    let m := if ex then m else allProbably m
    (m, adj && hasDef m)
  | n@(.each b a _) =>
    let (m1, _) := match dir with
      | .fwd => scanFwd dir adj n 0 c 0 b
      | .bwd => scanBwd dir adj n 0 c 0 b
    let (m2, ex2) := nestedOpt dir adj n c 1 a
    let m := if hasDef m1 && ex2 then m1 ++ m2 else allProbably (m1 ++ m2)
    (m, adj && hasDef m)
  | .html => ([(.comp, false)], false)
  | _ => ([], false)
  termination_by structural n => n

end

/-- NestedSiblings(n, direction, adjacentOnly) (sec-possibleelementsiblings) of a block or a
    component `n` with the context `c`: the result is the mapping of its fragments, all probably
    unless the node is exhaustive. -/
def nested (dir : Dir) (adj : Bool) (c : List TFrame) : Node → List Entry
  | n@(.cond fs _) => let (m, ex) := nestedFrags dir adj n c 0 fs; if ex then m else allProbably m
  | n@(.each b a _) =>
    let (m1, _) := match dir with
      | .fwd => scanFwd dir adj n 0 c 0 b
      | .bwd => scanBwd dir adj n 0 c 0 b
    let (m2, ex2) := nestedOpt dir adj n c 1 a
    if hasDef m1 && ex2 then m1 ++ m2 else allProbably (m1 ++ m2)
  | n@(.comp k) =>
    let (m, _) := match dir with
      | .fwd => scanFwd dir adj n 0 c 0 k
      | .bwd => scanBwd dir adj n 0 c 0 k
    if hasDef m then m else allProbably m
  | _ => []

/-- The element has a `slot` attribute (step 2.a.i of sec-possibleelementsiblings). -/
def hasSlotAttr (as : List Attr) : Bool :=
  as.any fun | .attr n _ => ciEq n "slot" | _ => false

/-- Step 2.a of PossibleElementSiblings for the siblings `ns` (nearest first) of the frame `f`,
    `ix` giving the index of each in the fragment: the mapping and whether the search returns
    (sec-possibleelementsiblings). -/
def sibScan (dir : Dir) (adj : Bool) (f : TFrame) (rest : List TFrame) (ix : Nat → Nat) :
    Nat → List Node → List Entry × Bool
  | _, [] => ([], false)
  | k, n :: ns =>
    let c := { f with idx := ix k } :: rest
    let (e, stop) : List Entry × Bool := match n with
      | .el _ _ as _ => if hasSlotAttr as then ([], false) else ([(.el ⟨n, c⟩, true)], adj)
      | .dyn .. => ([(.el ⟨n, c⟩, false)], false)
      | .comp _ =>
        let m := nested dir adj c n
        ((.comp, false) :: m, false)
      | .cond .. | .each .. =>
        let m := nested dir adj c n
        (m, adj && hasDef m)
      | .html => ([(.comp, false)], false)
      | _ => ([], false)
    if stop then (e, true)
    else let (e2, s2) := sibScan dir adj f rest ix (k + 1) ns; (e ++ e2, s2)

/-- PossibleElementSiblings(node, direction, adjacentOnly, seen) (sec-possibleelementsiblings)
    of a node with the context `c` (without snippets and slots). -/
def possibleSiblings (dir : Dir) (adj : Bool) : List TFrame → List Entry
  | [] => []
  | f :: rest =>
    let ns := match dir with | .fwd => f.after | .bwd => f.before
    let ix : Nat → Nat := match dir with | .fwd => fun k => f.idx + 1 + k | .bwd => fun k => f.idx - 1 - k
    let (m, stop) := sibScan dir adj f rest ix 0 ns
    if stop then m
    else
      match f.owner with
      | .comp _ => m ++ possibleSiblings dir adj rest
      | .cond .. => m ++ possibleSiblings dir adj rest
      | o@(.each ..) =>
        m ++ (if f.fi = 0 then nested dir adj rest o else []) ++ possibleSiblings dir adj rest
      | _ => m

/-! ## Attributes -/

/-- TestAttribute(operator, expected, ci, v) (sec-attributemightmatch). -/
def testAttribute (m : Matcher) (e : String) (ci : Bool) (v : String) : Bool :=
  let (e, v) := if ci then (lower e, lower v) else (e, v)
  match m with
  | .eq => v == e
  | .incl => (wsSplit v).contains e
  | .dash => isPrefix (e ++ "-") (v ++ "-")
  | .pre => isPrefix e v
  | .suf => isSuffix e v
  | .sub => isInfix e v

/-- The loop of AttributeMightMatch(element, name, expected, operator, ci)
    (sec-attributemightmatch) over the attributes `as` of an element, without the test of step 1.a
    that a spread attribute follows. -/
def attributeMightMatchList (name : String) (expected : Option String) (op : Option Matcher)
    (ci : Bool) : List Attr → Bool
  | [] => false
  | a :: as =>
    match a with
    | .spread _ => true
    | .bind n => if ciEq n name then true else attributeMightMatchList name expected op ci as
    | .styleDir _ => if ciEq name "style" then true else attributeMightMatchList name expected op ci as
    | .classDir n _ =>
      if ciEq name "class" then
        if op != some .incl || some n == expected then true
        else attributeMightMatchList name expected op ci as
      else attributeMightMatchList name expected op ci as
    | .attr n v =>
      if !ciEq n name then attributeMightMatchList name expected op ci as
      else match v, expected, op with
        | .none, _, op =>
          op.isNone || ((ciEq name "class" || ciEq name "style") && attributeMightMatchList name expected op ci as)
        | _, none, _ => true
        | _, _, none => true
        | .text s, some e, some op =>
          let m := testAttribute op e ci s
          if !m && (ciEq name "class" || ciEq name "style") then
            attributeMightMatchList name expected op ci as
          else m
        | .chunks cs, some e, some op =>
          match possibleValues (ciEq name "class") cs with
          | none => true
          | some vs => vs.any (testAttribute op e ci) || attributeMightMatchList name expected op ci as

/-- Whether an attribute is a spread attribute. -/
def Attr.isSpread : Attr → Bool
  | .spread _ => true
  | _ => false

/-- AttributeMightMatch(element, name, expected, operator, ci) (sec-attributemightmatch) for the
    attributes `as` of an element. Step 1.a returns true at an attribute that is a spread
    attribute or that a spread attribute follows, so the result is true whenever the element has
    a spread attribute (css.analysis.spread). -/
def attributeMightMatch (name : String) (expected : Option String) (op : Option Matcher)
    (ci : Bool) (as : List Attr) : Bool :=
  as.any Attr.isSpread || attributeMightMatchList name expected op ci as

/-! ## Rules and marks -/

/-- The rule context of a selector: the selector lists of its rule and of the ancestor rules of
    that rule, innermost first (sec-style-sheet-abstract-syntax: parent rule). -/
abbrev RCtx := List (List Cx)

/-- What PruneStyleSheet marks (sec-prunestylesheet): elements (by id) and relative selectors (by
    id) as scoped, complex selectors (by id) as used. -/
structure Marks where
  els : List Nat := []
  rels : List Nat := []
  used : List Nat := []
deriving Repr, Inhabited

/-- Marks are combined by concatenating their lists (sec-prunestylesheet). -/
instance : Append Marks := ⟨fun a b => ⟨a.els ++ b.els, a.rels ++ b.rels, a.used ++ b.used⟩⟩

/-- No marks (sec-prunestylesheet). -/
def Marks.empty : Marks := {}

/-- The environment of the analysis of a style sheet: `afterBlock`, the ids of the relative
    selectors that are after a global block in a complex selector of the selector list of a rule
    (sec-global-blocks), computed from the style sheet; and `staticMarks`, whether PruneStyleSheet
    marks as used the complex selectors of step 1 of sec-prunestylesheet (`staticUsed`,
    css.unused.global-arguments; sec-annex-d-style-simplifications). -/
structure Env where
  afterBlock : List Nat := []
  staticMarks : Bool := true
deriving Repr, Inhabited

/-- IsGlobalLikeRelativeSelector(r) (sec-isgloballikerelativeselector). -/
def Env.globalLike (env : Env) (r : Rel) : Bool := env.afterBlock.contains r.id || r.globalLikeOwn

/-- Truncate(c) (sec-matchingselectors). -/
def truncate (env : Env) (c : Cx) : List Rel :=
  let keep (r : Rel) : Bool := !env.globalLike r && !r.startsBlock && !r.isGlobal
  let i := (c.rels.zipIdx.filter (fun (r, _) => keep r)).getLast?.map (·.2)
  match i with
  | none => []
  | some i =>
    (c.rels.take (i + 1)).map fun r =>
      if r.sels.any (Simple.isPC "root") && !env.globalLike r then
        { r with sels := r.sels.filter (Simple.isPC "has") }
      else r

mutual

/-- The simple selector contains a nesting selector, at any depth
    (step 2 of sec-matchingselectors). -/
def Simple.hasNest : Simple → Bool
  | .nest => true
  | .pc _ (some a) => cxsHasNest a
  | .pe _ (some a) => cxsHasNest a
  | _ => false

/-- Some complex selector of the list contains a nesting selector
    (step 2 of sec-matchingselectors). -/
def cxsHasNest : List Cx → Bool
  | [] => false
  | ⟨_, rels⟩ :: cs => relsHasNest rels || cxsHasNest cs

/-- Some relative selector contains a nesting selector (step 2 of sec-matchingselectors). -/
def relsHasNest : List Rel → Bool
  | [] => false
  | ⟨_, _, sels⟩ :: rs => selsHasNest sels || relsHasNest rs

/-- Some simple selector contains a nesting selector (step 2 of sec-matchingselectors). -/
def selsHasNest : List Simple → Bool
  | [] => false
  | s :: ss => s.hasNest || selsHasNest ss

end

/-- The relative selector `&` that MatchingSelectors prepends (id 0: no relative selector of the
    style sheet) (step 2.b of sec-matchingselectors). -/
def nestRel : Rel := ⟨0, none, [.nest]⟩

/-- The relative selector `*` of step a.iii.3 of RelativeSelectorMightApply
    (step 1.a.iii.3 of sec-relativeselectormightapply). -/
def univRel : Rel := ⟨0, none, [.type "*" none]⟩

/-- MatchingSelectors(c) (sec-matchingselectors) for a complex selector of a rule with the rule
    context `rc`. -/
def matchingSelectors (env : Env) (rc : RCtx) (c : Cx) : List Rel :=
  let t := truncate env c
  if rc.length > 1 && !t.isEmpty && !relsHasNest t then
    match t with
    | r :: rs => nestRel :: { r with comb := r.comb.orElse fun _ => some .desc } :: rs
    | [] => []
  else t

/-- IsGlobalForMatching(r, rule) (sec-everyisglobal) with the rule context `rc` of the rule. The
    recursion is bounded by `fuel`; out of fuel the answer is true, which only makes the analysis
    more permissive. -/
def isGlobalFM (env : Env) : Nat → Rel → RCtx → Bool
  | 0, _, _ => true
  | fuel + 1, r, rc =>
    r.isGlobal || env.globalLike r ||
      (let step (s : Simple) : Option Bool :=
        -- none: return false; some g: whether s is explicitly global
        let (list, canBeGlobal, owner) : Option (List Cx) × Bool × RCtx := match s with
          | .pc n (some a) => if n == "is" || n == "where" then (some a, false, rc) else (none, s.unscopedPC, rc)
          | .pc _ none => (none, s.unscopedPC, rc)
          | .nest => (rc.tail.head?, false, rc.tail)
          | _ => (none, false, rc)
        let hasGlobal := match list with
          | some l => l.any fun c => c.rels.all fun q => isGlobalFM env fuel q owner
          | none => false
        if !hasGlobal && !canBeGlobal then none else some hasGlobal
      match r.sels.mapM step with
      | none => false
      | some gs => gs.any id)

/-- EveryIsGlobal(selectors, from, to, rule) (sec-everyisglobal). -/
def everyIsGlobal (env : Env) (fuel : Nat) (sels : List Rel) (frm to : Nat) (rc : RCtx) : Bool :=
  ((sels.drop frm).take (to - frm)).all fun r => isGlobalFM env fuel r rc

/-- The marks that every complex selector in the arguments of a list, at any depth, is used
    (step c.iv of sec-relativeselectormightapply). -/
def usedDeep : List Cx → List Nat
  | [] => []
  | ⟨i, rels⟩ :: cs => i :: usedRels rels ++ usedDeep cs
where
  usedRels : List Rel → List Nat
    | [] => []
    | ⟨_, _, sels⟩ :: rs => usedSels sels ++ usedRels rs
  usedSels : List Simple → List Nat
    | [] => []
    | .pc _ (some a) :: ss => usedDeep a ++ usedSels ss
    | .pe _ (some a) :: ss => usedDeep a ++ usedSels ss
    | _ :: ss => usedSels ss

/-- The element ancestors of a node, by repeatedly taking the element parent
    (step 1.c.iv of sec-relativeselectormightapply, sec-css-analysis-template). -/
def elementAncestors (c : List TFrame) : List TRef := ancestorElements c false

mutual

/-- ApplySelector(selectors, rule, element, direction, from, to) (sec-applyselector), with its
    marks. Out of fuel the answer is true (a possible match), without marks. -/
def applySelector (env : Env) : Nat → List Rel → RCtx → TRef → Dir → Nat → Nat → Bool × Marks
  | 0, _, _, _, _, _, _ => (true, {})
  | fuel + 1, sels, rc, e, dir, frm, to =>
    if to ≤ frm then (false, {})
    else
      let idx := match dir with | .fwd => frm | .bwd => to - 1
      let r := sels[idx]?.getD univRel
      let (restFrom, restTo) := match dir with | .fwd => (frm + 1, to) | .bwd => (frm, to - 1)
      let (m1, k1) := mightApply env fuel r rc e dir
      let (m2, k2) := if m1 then applyCombinator env fuel r sels restFrom restTo rc e dir else (false, {})
      let matched := m1 && m2
      let k3 : Marks := if matched then
          { els := [e.id], rels := if r.isOuterGlobal then [] else [r.id] } else {}
      (matched, k1 ++ k2 ++ k3)

/-- ApplyCombinator(r, selectors, from, to, rule, node, direction) (sec-applycombinator). -/
def applyCombinator (env : Env) : Nat → Rel → List Rel → Nat → Nat → RCtx → TRef → Dir → Bool × Marks
  | 0, _, _, _, _, _, _, _ => (true, {})
  | fuel + 1, r, sels, frm, to, rc, node, dir =>
    let comb := match dir with
      | .fwd => if frm < to then (sels[frm]?.map (fun (x : Rel) => x.comb)).getD none else none
      | .bwd => r.comb
    match comb with
    | none => (true, {})
    | some .desc | some .child =>
      let adj := comb == some Comb.child
      let cands := match dir with
        | .fwd => descendantElements node adj
        | .bwd => ancestorElements node.ctx adj
      let rs := cands.map fun p => applySelector env fuel sels rc p dir frm to
      let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
      let matched := rs.any (·.1) ||
        (dir == Dir.bwd && (!adj || cands.isEmpty) && everyIsGlobal env fuel sels frm to rc)
      (matched, marks)
    | some .next | some .sub =>
      let sibs := possibleSiblings dir (comb == some Comb.next) node.ctx
      let rs := sibs.map fun (s, _) => match s with
        | .comp => (to - frm == 1 && (sels[frm]?.map Rel.isGlobal).getD false, ({} : Marks))
        | .el p => applySelector env fuel sels rc p dir frm to
      let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
      let matched := rs.any (·.1) ||
        (dir == Dir.bwd && (elementParent? node.ctx).isNone && everyIsGlobal env fuel sels frm to rc)
      (matched, marks)
    | some .column => (true, {})

/-- RelativeSelectorMightApply(r, rule, element, direction) (sec-relativeselectormightapply). -/
def mightApply (env : Env) : Nat → Rel → RCtx → TRef → Dir → Bool × Marks
  | 0, _, _, _, _ => (true, {})
  | fuel + 1, r, rc, e, dir => simplesApply env fuel r rc e dir r.sels

/-- Step 1 of RelativeSelectorMightApply over the remaining simple selectors `ss` of `r`
    (step 1 of sec-relativeselectormightapply). -/
def simplesApply (env : Env) : Nat → Rel → RCtx → TRef → Dir → List Simple → Bool × Marks
  | 0, _, _, _, _, _ => (true, {})
  | _, _, _, _, _, [] => (true, {})
  | fuel + 1, r, rc, e, dir, s :: ss =>
    let cont (k : Marks) : Bool × Marks :=
      let (b, k2) := simplesApply env fuel r rc e dir ss
      (b, k ++ k2)
    match s with
    | .pc "has" (some args) =>
      let includeSelf :=
        (rc.zipIdx.any fun (q, i) => q.any fun c => c.rels.any fun p => isGlobalFM env fuel p (rc.drop i)) ||
        ((rc.getLast?.map fun q => q.any fun c => c.rels.any fun r => r.sels.any fun s =>
          match s with
          | .pc "root" _ => true
          | .pc "global" (some _) => true
          | _ => false).getD false)
      let rs := args.map fun c =>
        let t := truncate env c
        match t with
        | [] => (true, ({ used := [c.id] } : Marks))
        | first :: rest =>
          let (b1, k1) := if includeSelf then
              let t' := { first with comb := none } :: rest
              applySelector env fuel t' rc e .fwd 0 t'.length
            else (false, {})
          let u := univRel :: { first with comb := first.comb.orElse fun _ => some .desc } :: rest
          let (b2, k2) := applySelector env fuel u rc e .fwd 0 u.length
          (b1 || b2, k1 ++ k2 ++ (if b1 || b2 then { used := [c.id] } else {}))
      let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
      if rs.any (·.1) then cont marks else (false, marks)
    | .nth _ | .pct _ | .pe _ _ | .scope => cont {}
    | .pc n args =>
      if n == "host" || n == "root" then (false, {})
      else if n == "global" then
        match args with
        | none => (true, {})
        | some a =>
          if r.sels.length == 1 then
            match a with
            | c :: _ => applySelector env fuel c.rels rc e .bwd 0 c.rels.length
            | [] => (false, {})
          else cont {}
      else if n == "not" then
        match args with
        | none => cont {}
        | some a =>
          let k : Marks := a.foldl (fun acc c =>
            acc ++ (if c.rels.length > 1 then
              { rels := (truncate env c).map (·.id),
                els := (e :: elementAncestors e.ctx).map TRef.id } else {})) { used := usedDeep a }
          cont k
      else if n == "is" || n == "where" then
        match args with
        | none => cont {}
        | some a =>
          let rs := a.map fun c =>
            let t := truncate env c
            if t.isEmpty then (true, ({ used := [c.id] } : Marks))
            else
              let (b, k) := applySelector env fuel t rc e .bwd 0 t.length
              if b then (true, k ++ { used := [c.id] })
              else if c.rels.length > 1 then (true, k ++ { used := [c.id], rels := t.map (·.id) })
              else (false, k)
          let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
          if rs.any (·.1) then cont marks else (false, marks)
      else cont {}
    | .attr name m v flags =>
      if (e.tagIs "details" || e.tagIs "dialog") && ciEq name "open" then cont {}
      else if attributeMightMatch name v m (htmlAttrCi name flags) e.node.attrs then cont {}
      else (false, {})
    | .cls n => if attributeMightMatch "class" (some n) (some .incl) false e.node.attrs then cont {} else (false, {})
    | .id n => if attributeMightMatch "id" (some n) (some .eq) false e.node.attrs then cont {} else (false, {})
    | .type n _ => if n == "*" || e.isDyn || e.tagIs n then cont {} else (false, {})
    | .nest =>
      match rc with
      | _ :: parent :: prc =>
        let prcFull := parent :: prc
        let rs := parent.map fun c =>
          let ms := matchingSelectors env prcFull c
          let (b, k) := applySelector env fuel ms prcFull e dir 0 ms.length
          let g := c.rels.all fun q => isGlobalFM env fuel q prcFull
          (b || g, k ++ (if b || g then { used := [c.id] } else {}))
        let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
        if rs.any (·.1) then cont marks else (false, marks)
      | _ => cont {}

end

end SvelteStyle
