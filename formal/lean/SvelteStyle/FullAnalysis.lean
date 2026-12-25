/-
  Annex D.8 (SvelteStyle): the selector analysis of chapter 17 (sec-css-selector-analysis) as the
  specification now states it: NestedSiblings scans components (sec-possibleelementsiblings), and
  Gather keeps the falsy values of step 3.a (`gatherFix`, sec-possibleattributevalues). The
  analysis is written once for any PossibleElementSiblings and PossibleAttributeValues (`AParams`);
  `AParams.old` gives the first version of the model (`prune_old_eq`), `AParams.fix` the corrected
  one (`pruneFix`). The effective style sheet with the corrected ScopeComplexSelector is
  `effectiveFix`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullFix

namespace SvelteStyle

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

/-- Step 4.b of NestedSiblings for one node (sec-possibleelementsiblings): a regular element is
    definitely there (and ends the scan if `adj`); a `svelte:element` probably; a block
    contributes its NestedSiblings (and ends the scan if `adj` and that has a definitely entry);
    a component is probably there and contributes its NestedSiblings (its children, all probably
    unless one is definitely there), without ending the scan; an
    `{@html ...}` tag is probably there. The first version of the model
    (`scanOne`) gave components nothing, as the reference implementation does
    (sec-annex-f-css-sibling-nested). -/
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
    ((.comp, false) :: (if hasDef m then m else allProbably m), false)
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

/-! ## Possible values with the corrected Gather -/

/-- The possible values of a chunk with the corrected Gather (sec-possibleattributevalues). -/
def chunkValuesFix (isClass : Bool) : Chunk → Option (List String)
  | .text s => some [s]
  | .expr g _ => (gatherFix isClass false g).map List.eraseDups

/-- PossibleAttributeValues(a) (sec-possibleattributevalues) with the corrected Gather. -/
def possibleValuesFix (isClass : Bool) (cs : List Chunk) : Option (List String) :=
  let r := cs.foldl (fun (acc : Option (List String × List String)) k =>
    match acc, chunkValuesFix isClass k with
    | some (possible, prev), some cur => pavStep possible prev cur
    | _, _ => none) (some ([], []))
  r.map fun (possible, prev) => possible ++ prev

/-! ## The analysis, for any PossibleElementSiblings and PossibleAttributeValues -/

/-- The two parts of the analysis that the corrections of chapter 17 changed: PossibleElementSiblings
    and PossibleAttributeValues (sec-possibleelementsiblings, sec-possibleattributevalues). -/
structure AParams where
  sib : Dir → Bool → List TFrame → List Entry
  pav : Bool → List Chunk → Option (List String)

/-- The first version of the model (`Analysis.lean`). -/
def AParams.old : AParams := ⟨possibleSiblings, possibleValues⟩

/-- The analysis as the specification now states it (sec-css-selector-analysis). -/
def AParams.fix : AParams := ⟨possibleSiblingsFix, possibleValuesFix⟩

/-- The loop of AttributeMightMatch (sec-attributemightmatch) with the PossibleAttributeValues
    `pav`. -/
def ammListP (pav : Bool → List Chunk → Option (List String)) (name : String)
    (expected : Option String) (op : Option Matcher) (ci : Bool) : List Attr → Bool
  | [] => false
  | a :: as =>
    match a with
    | .spread _ => true
    | .bind n => if ciEq n name then true else ammListP pav name expected op ci as
    | .styleDir _ => if ciEq name "style" then true else ammListP pav name expected op ci as
    | .classDir n _ =>
      if ciEq name "class" then
        if op != some .incl || some n == expected then true
        else ammListP pav name expected op ci as
      else ammListP pav name expected op ci as
    | .attr n v =>
      if !ciEq n name then ammListP pav name expected op ci as
      else match v, expected, op with
        | .none, _, op =>
          op.isNone || ((ciEq name "class" || ciEq name "style") && ammListP pav name expected op ci as)
        | _, none, _ => true
        | _, _, none => true
        | .text s, some e, some op =>
          let m := testAttribute op e ci s
          if !m && (ciEq name "class" || ciEq name "style") then
            ammListP pav name expected op ci as
          else m
        | .chunks cs, some e, some op =>
          match pav (ciEq name "class") cs with
          | none => true
          | some vs => vs.any (testAttribute op e ci) || ammListP pav name expected op ci as

/-- AttributeMightMatch(element, name, expected, operator, ci) (sec-attributemightmatch) with the
    PossibleAttributeValues `pav`. -/
def ammP (pav : Bool → List Chunk → Option (List String)) (name : String)
    (expected : Option String) (op : Option Matcher) (ci : Bool) (as : List Attr) : Bool :=
  as.any Attr.isSpread || ammListP pav name expected op ci as

mutual

/-- ApplySelector (sec-applyselector) with the parameters `P`. -/
def applySelectorP (P : AParams) (env : Env) : Nat → List Rel → RCtx → TRef → Dir → Nat → Nat → Bool × Marks
  | 0, _, _, _, _, _, _ => (true, {})
  | fuel + 1, sels, rc, e, dir, frm, to =>
    if to ≤ frm then (false, {})
    else
      let idx := match dir with | .fwd => frm | .bwd => to - 1
      let r := sels[idx]?.getD univRel
      let (restFrom, restTo) := match dir with | .fwd => (frm + 1, to) | .bwd => (frm, to - 1)
      let (m1, k1) := mightApplyP P env fuel r rc e dir
      let (m2, k2) := if m1 then applyCombinatorP P env fuel r sels restFrom restTo rc e dir else (false, {})
      let matched := m1 && m2
      let k3 : Marks := if matched then
          { els := [e.id], rels := if r.isOuterGlobal then [] else [r.id] } else {}
      (matched, k1 ++ k2 ++ k3)

/-- ApplyCombinator (sec-applycombinator) with the parameters `P`. -/
def applyCombinatorP (P : AParams) (env : Env) : Nat → Rel → List Rel → Nat → Nat → RCtx → TRef → Dir → Bool × Marks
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
      let rs := cands.map fun p => applySelectorP P env fuel sels rc p dir frm to
      let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
      let matched := rs.any (·.1) ||
        (dir == Dir.bwd && (!adj || cands.isEmpty) && everyIsGlobal env fuel sels frm to rc)
      (matched, marks)
    | some .next | some .sub =>
      let sibs := P.sib dir (comb == some Comb.next) node.ctx
      let rs := sibs.map fun (s, _) => match s with
        | .comp => (to - frm == 1 && (sels[frm]?.map Rel.isGlobal).getD false, ({} : Marks))
        | .el p => applySelectorP P env fuel sels rc p dir frm to
      let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
      let matched := rs.any (·.1) ||
        (dir == Dir.bwd && (elementParent? node.ctx).isNone && everyIsGlobal env fuel sels frm to rc)
      (matched, marks)
    | some .column => (true, {})

/-- RelativeSelectorMightApply (sec-relativeselectormightapply) with the parameters `P`. -/
def mightApplyP (P : AParams) (env : Env) : Nat → Rel → RCtx → TRef → Dir → Bool × Marks
  | 0, _, _, _, _ => (true, {})
  | fuel + 1, r, rc, e, dir => simplesApplyP P env fuel r rc e dir r.sels

/-- Step 1 of RelativeSelectorMightApply with the parameters `P`
    (sec-relativeselectormightapply). -/
def simplesApplyP (P : AParams) (env : Env) : Nat → Rel → RCtx → TRef → Dir → List Simple → Bool × Marks
  | 0, _, _, _, _, _ => (true, {})
  | _, _, _, _, _, [] => (true, {})
  | fuel + 1, r, rc, e, dir, s :: ss =>
    let cont (k : Marks) : Bool × Marks :=
      let (b, k2) := simplesApplyP P env fuel r rc e dir ss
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
              applySelectorP P env fuel t' rc e .fwd 0 t'.length
            else (false, {})
          let u := univRel :: { first with comb := first.comb.orElse fun _ => some .desc } :: rest
          let (b2, k2) := applySelectorP P env fuel u rc e .fwd 0 u.length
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
            | c :: _ => applySelectorP P env fuel c.rels rc e .bwd 0 c.rels.length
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
              let (b, k) := applySelectorP P env fuel t rc e .bwd 0 t.length
              if b then (true, k ++ { used := [c.id] })
              else if c.rels.length > 1 then (true, k ++ { used := [c.id], rels := t.map (·.id) })
              else (false, k)
          let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
          if rs.any (·.1) then cont marks else (false, marks)
      else cont {}
    | .attr name m v flags =>
      if (e.tagIs "details" || e.tagIs "dialog") && ciEq name "open" then cont {}
      else if ammP P.pav name v m (htmlAttrCi name flags) e.node.attrs then cont {}
      else (false, {})
    | .cls n => if ammP P.pav "class" (some n) (some .incl) false e.node.attrs then cont {} else (false, {})
    | .id n => if ammP P.pav "id" (some n) (some .eq) false e.node.attrs then cont {} else (false, {})
    | .type n _ => if n == "*" || e.isDyn || e.tagIs n then cont {} else (false, {})
    | .nest =>
      match rc with
      | _ :: parent :: prc =>
        let prcFull := parent :: prc
        let rs := parent.map fun c =>
          let ms := matchingSelectors env prcFull c
          let (b, k) := applySelectorP P env fuel ms prcFull e dir 0 ms.length
          let g := c.rels.all fun q => isGlobalFM env fuel q prcFull
          (b || g, k ++ (if b || g then { used := [c.id] } else {}))
        let marks := rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty
        if rs.any (·.1) then cont marks else (false, marks)
      | _ => cont {}

end

mutual

/-- PruneStyleSheet (sec-prunestylesheet) with the parameters `P`. -/
def pruneItemsP (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx) : List Item → Marks
  | [] => {}
  | .rule sel block :: is =>
    let rc' := sel :: rc
    let k := sel.foldl (fun acc c =>
      let ms := matchingSelectors env rc' c
      let base : Marks := { used := (if everyIsGlobal env fuel ms 0 ms.length rc' || isNestedInGlobalParent c rc'
          then [c.id] else []) ++ (if env.staticMarks then staticUsed env c else []) }
      els.foldl (fun acc e =>
        let (b, k) := applySelectorP P env fuel ms rc' e .bwd 0 ms.length
        acc ++ k ++ (if b then { used := [c.id] } else {})) (acc ++ base)) Marks.empty
    k ++ (if isGlobalBlockRule sel then {} else pruneItemsP P env fuel els rc' block) ++
      pruneItemsP P env fuel els rc is
  | .at _ _ (some b) :: is => pruneItemsP P env fuel els rc b ++ pruneItemsP P env fuel els rc is
  | _ :: is => pruneItemsP P env fuel els rc is

end

/-- PruneStyleSheet of a style sheet against a template with the parameters `P`
    (sec-prunestylesheet). -/
def pruneP (P : AParams) (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel)
    (sx : Bool := true) : Marks :=
  pruneItemsP P (envOf sheet sx) fuel (elements t) [] sheet

/-- PruneStyleSheet as the specification now states it (sec-prunestylesheet): NestedSiblings
    scans components and Gather keeps the falsy values of step 3.a. -/
def pruneFix (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel) (sx : Bool := true) :
    Marks :=
  pruneP AParams.fix sheet t fuel sx

/-! ## The first version is an instance -/

theorem ammListP_old (name : String) (exp : Option String) (op : Option Matcher) (ci : Bool) :
    ∀ as, ammListP possibleValues name exp op ci as = attributeMightMatchList name exp op ci as := by
  intro as
  induction as generalizing op with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp only [ammListP, attributeMightMatchList, ih] <;> rfl

theorem ammP_old (name : String) (exp : Option String) (op : Option Matcher) (ci : Bool)
    (as : List Attr) : ammP possibleValues name exp op ci as = attributeMightMatch name exp op ci as := by
  simp [ammP, attributeMightMatch, ammListP_old]

/-- The analysis with `AParams.old` is the analysis of the first version of the model
    (`Analysis.lean`): the four functions agree for every fuel. -/
theorem analysisP_old (env : Env) : ∀ fuel,
    (∀ sels rc e dir frm to, applySelectorP AParams.old env fuel sels rc e dir frm to =
      applySelector env fuel sels rc e dir frm to) ∧
    (∀ r sels frm to rc node dir, applyCombinatorP AParams.old env fuel r sels frm to rc node dir =
      applyCombinator env fuel r sels frm to rc node dir) ∧
    (∀ r rc e dir, mightApplyP AParams.old env fuel r rc e dir = mightApply env fuel r rc e dir) ∧
    (∀ r rc e dir ss, simplesApplyP AParams.old env fuel r rc e dir ss =
      simplesApply env fuel r rc e dir ss) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | rfl
      | (rename_i ss; cases ss <;> rfl)
  | succ fuel ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sels rc e dir frm to
      unfold applySelectorP applySelector
      simp only [h2, h3]
      rfl
    · intro r sels frm to rc node dir
      unfold applyCombinatorP applyCombinator
      simp only [h1]
      rfl
    · intro r rc e dir
      simp only [mightApplyP, mightApply, h4]
    · intro r rc e dir ss
      cases ss with
      | nil => rfl
      | cons s ss =>
        unfold simplesApplyP simplesApply
        simp only [h1, h4]
        simp only [AParams.old, ammP_old]
        rfl

theorem pruneItemsP_old (env : Env) (fuel : Nat) (els : List TRef) :
    ∀ (n : Nat) (l : List Item), sizeOf l < n → ∀ (rc : RCtx),
      pruneItemsP AParams.old env fuel els rc l = pruneItems env fuel els rc l := by
  intro n
  induction n with
  | zero => intro l h; omega
  | succ n ih =>
    intro l hl rc
    match l with
    | [] => simp [pruneItemsP, pruneItems]
    | .rule sel block :: is =>
      have h1 : sizeOf block < n := by simp at hl; omega
      have h2 : sizeOf is < n := by simp at hl; omega
      rw [pruneItemsP, pruneItems, ih block h1, ih is h2]
      simp only [(analysisP_old env fuel).1]
    | .at _ _ (some b) :: is =>
      have h1 : sizeOf b < n := by simp at hl; omega
      have h2 : sizeOf is < n := by simp at hl; omega
      rw [pruneItemsP, pruneItems, ih b h1, ih is h2]
    | .at _ _ none :: is =>
      have h2 : sizeOf is < n := by simp at hl; omega
      simp only [pruneItemsP, pruneItems, ih is h2]
    | .decl _ _ :: is =>
      have h2 : sizeOf is < n := by simp at hl; omega
      simp only [pruneItemsP, pruneItems, ih is h2]

/-- **Theorem.** PruneStyleSheet with `AParams.old` is the first version of the model's `prune`:
    the corrected analysis `pruneFix` differs from it only in PossibleElementSiblings and
    PossibleAttributeValues (sec-prunestylesheet). -/
theorem prune_old_eq (sheet : List Item) (t : List Node) (fuel : Nat) (sx : Bool) :
    pruneP AParams.old sheet t fuel sx = prune sheet t fuel sx :=
  pruneItemsP_old _ fuel _ _ sheet (Nat.lt_succ_self _) []

end SvelteStyle
