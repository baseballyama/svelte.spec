/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: ApplySelector, ApplyCombinator,
  RelativeSelectorMightApply and PruneStyleSheet (sec-css-analysis-matching) on the template of
  `Pkg17Styling06Template.lean`. They are those of `FullAnalysis.lean` with the searches of the template
  as a parameter (`Search`); `searchOf` gives those of a template with snippets and render sites.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Siblings

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle

/-- What the analysis asks about the template: AncestorElements of a node with a path, DescendantElements
    of an element, PossibleElementSiblings of a node with a path (`none` for a node with unknown content),
    and PossibleAttributeValues (sec-ancestorelements, sec-descendantelements, sec-possibleelementsiblings,
    sec-possibleattributevalues). -/
structure Search where
  anc : List Fr → Bool → List At
  desc : At → Bool → List At
  sib : Dir → Bool → List Fr → List (Option At)
  pav : Bool → List Chunk → Option (List String)

/-- The searches of the template `t` (sec-css-selector-analysis). -/
def searchOf (t : List Node) : Search :=
  ⟨ancestorElements t, descendantElements t, possibleSiblings t, possibleValuesFix⟩

mutual

/-- ApplySelector (sec-applyselector) with the searches `S`. -/
def applySelector (S : Search) (env : Env) : Nat → List Rel → RCtx → At → Dir → Nat → Nat → Bool × Marks
  | 0, _, _, _, _, _, _ => (true, {})
  | fuel + 1, sels, rc, e, dir, frm, to =>
    if to ≤ frm then (false, {})
    else
      let idx := match dir with | .fwd => frm | .bwd => to - 1
      let r := sels[idx]?.getD univRel
      let (restFrom, restTo) := match dir with | .fwd => (frm + 1, to) | .bwd => (frm, to - 1)
      let (m1, k1) := mightApply S env fuel r rc e dir
      let (m2, k2) := if m1 then applyCombinator S env fuel r sels restFrom restTo rc e dir else (false, {})
      let matched := m1 && m2
      let k3 : Marks := if matched then
          { els := [e.id], rels := if r.isOuterGlobal then [] else [r.id] } else {}
      (matched, k1 ++ k2 ++ k3)

/-- ApplyCombinator (sec-applycombinator) with the searches `S`. -/
def applyCombinator (S : Search) (env : Env) : Nat → Rel → List Rel → Nat → Nat → RCtx → At → Dir → Bool × Marks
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
        | .fwd => S.desc node adj
        | .bwd => S.anc node.ctx adj
      let rs := cands.map fun p => applySelector S env fuel sels rc p dir frm to
      let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
      let matched := rs.any (·.1) ||
        (dir == Dir.bwd && (!adj || cands.isEmpty) && everyIsGlobal env fuel sels frm to rc)
      (matched, marks)
    | some .next | some .sub =>
      let sibs := S.sib dir (comb == some Comb.next) node.ctx
      let rs := sibs.map fun s => match s with
        | none => (to - frm == 1 && (sels[frm]?.map Rel.isGlobal).getD false, ({} : Marks))
        | some p => applySelector S env fuel sels rc p dir frm to
      let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
      let matched := rs.any (·.1) ||
        (dir == Dir.bwd && (pathElements node.ctx).isEmpty && everyIsGlobal env fuel sels frm to rc)
      (matched, marks)
    | some .column => (true, {})

/-- RelativeSelectorMightApply (sec-relativeselectormightapply) with the searches `S`. -/
def mightApply (S : Search) (env : Env) : Nat → Rel → RCtx → At → Dir → Bool × Marks
  | 0, _, _, _, _ => (true, {})
  | fuel + 1, r, rc, e, dir => simplesApply S env fuel r rc e dir r.sels

/-- Step 1 of RelativeSelectorMightApply with the searches `S`
    (sec-relativeselectormightapply). -/
def simplesApply (S : Search) (env : Env) : Nat → Rel → RCtx → At → Dir → List Simple → Bool × Marks
  | 0, _, _, _, _, _ => (true, {})
  | _, _, _, _, _, [] => (true, {})
  | fuel + 1, r, rc, e, dir, s :: ss =>
    let cont (k : Marks) : Bool × Marks :=
      let (b, k2) := simplesApply S env fuel r rc e dir ss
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
              applySelector S env fuel t' rc e .fwd 0 t'.length
            else (false, {})
          let u := univRel :: { first with comb := first.comb.orElse fun _ => some .desc } :: rest
          let (b2, k2) := applySelector S env fuel u rc e .fwd 0 u.length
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
            | c :: _ => applySelector S env fuel c.rels rc e .bwd 0 c.rels.length
            | [] => (false, {})
          else cont {}
      else if n == "not" then
        match args with
        | none => cont {}
        | some a =>
          let k : Marks := a.foldl (fun acc c =>
            acc ++ (if c.rels.length > 1 then
              { rels := (truncate env c).map (·.id),
                els := (e :: pathElements e.ctx).map At.id } else {})) { used := usedDeep a }
          cont k
      else if n == "is" || n == "where" then
        match args with
        | none => cont {}
        | some a =>
          let rs := a.map fun c =>
            let t := truncate env c
            if t.isEmpty then (true, ({ used := [c.id] } : Marks))
            else
              let (b, k) := applySelector S env fuel t rc e .bwd 0 t.length
              if b then (true, k ++ { used := [c.id] })
              else if c.rels.length > 1 then (true, k ++ { used := [c.id], rels := t.map (·.id) })
              else (false, k)
          let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
          if rs.any (·.1) then cont marks else (false, marks)
      else cont {}
    | .attr name m v flags =>
      if (e.tagIs "details" || e.tagIs "dialog") && ciEq name "open" then cont {}
      else if ammP S.pav name v m (htmlAttrCi name flags) e.node.attrs then cont {}
      else (false, {})
    | .cls n => if ammP S.pav "class" (some n) (some .incl) false e.node.attrs then cont {} else (false, {})
    | .id n => if ammP S.pav "id" (some n) (some .eq) false e.node.attrs then cont {} else (false, {})
    | .type n _ => if n == "*" || e.isDyn || e.tagIs n then cont {} else (false, {})
    | .nest =>
      match rc with
      | _ :: parent :: prc =>
        let prcFull := parent :: prc
        let rs := parent.map fun c =>
          let ms := matchingSelectors env prcFull c
          let (b, k) := applySelector S env fuel ms prcFull e dir 0 ms.length
          let g := c.rels.all fun q => isGlobalFM env fuel q prcFull
          (b || g, k ++ (if b || g then { used := [c.id] } else {}))
        let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
        if rs.any (·.1) then cont marks else (false, marks)
      | _ => cont {}

end

mutual

/-- PruneStyleSheet (sec-prunestylesheet) with the searches `S`. -/
def pruneItems (S : Search) (env : Env) (fuel : Nat) (els : List At) (rc : RCtx) : List Item → Marks
  | [] => {}
  | .rule sel block :: is =>
    let rc' := sel :: rc
    let k := sel.foldl (fun acc c =>
      let ms := matchingSelectors env rc' c
      let base : Marks := { used := (if everyIsGlobal env fuel ms 0 ms.length rc' || isNestedInGlobalParent c rc'
          then [c.id] else []) ++ (if env.staticMarks then staticUsed env c else []) }
      els.foldl (fun acc e =>
        let (b, k) := applySelector S env fuel ms rc' e .bwd 0 ms.length
        acc ++ k ++ (if b then { used := [c.id] } else {})) (acc ++ base)) Marks.empty
    k ++ (if isGlobalBlockRule sel then {} else pruneItems S env fuel els rc' block) ++
      pruneItems S env fuel els rc is
  | .at _ _ (some b) :: is => pruneItems S env fuel els rc b ++ pruneItems S env fuel els rc is
  | _ :: is => pruneItems S env fuel els rc is

end

/-- PruneStyleSheet of a style sheet against a template (sec-prunestylesheet): the marks. The elements
    inside `svelte:head` are not compared (step 2.a.iv, `subjects`); step 1 is `stepOne`; the fuel is
    `itemsCost`, which depends on the style sheet only. -/
def prune (sheet : List Item) (t : List Node) : Marks :=
  pruneItems (searchOf t) (envOf sheet false) (Pkg17Styling05.itemsCost [] sheet) (subjects t) [] sheet ++
    { used := Pkg17Styling05.stepOne (envOf sheet false) sheet }

/-- The complex selectors that are reported with `css_unused_selector` (sec-css-unused-selector-warnings). -/
def warnings (sheet : List Item) (t : List Node) : List Nat := Pkg17Styling05.wItems (prune sheet t).used sheet

end SvelteStyle.Pkg17Styling06
