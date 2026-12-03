/-
  Annex D.8 (SvelteStyle): style sheets (sec-style-sheet-abstract-syntax), PruneStyleSheet
  (sec-prunestylesheet), the warnings `css_unused_selector` (sec-css-unused-selector-warnings),
  the effective style sheet (sec-effective-style-sheet) and the rules that apply to the elements
  of a document.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Scope

namespace SvelteStyle

open Lean (ToJson FromJson)

/-- An item of a style sheet or of a block (sec-style-sheet-abstract-syntax): a rule with its
    selector list and its block, an at-rule with its name, prelude and optional block, or a
    declaration. -/
inductive Item where
  | rule (sel : List Cx) (block : List Item)
  | at (name : String) (prelude : String) (block : Option (List Item))
  | decl (prop : String) (value : String)
deriving Repr, Inhabited, ToJson, FromJson

/-- The rule is a global block rule: some relative selector of its selector list starts a global
    block (sec-global-blocks). -/
def isGlobalBlockRule (sel : List Cx) : Bool := sel.any fun c => c.rels.any Rel.startsBlock

/-- The rule is a lone global block `:global { ... }` (sec-global-blocks). -/
def isLoneGlobal (sel : List Cx) : Bool :=
  match sel with
  | [⟨_, [⟨_, _, [.pc "global" none]⟩]⟩] => true
  | _ => false

/-- The name of an at-rule without a vendor prefix is `keyframes` (sec-css-keyframes-static). -/
def isKeyframes (name : String) : Bool :=
  let n := lower name
  n == "keyframes" || ["-webkit-", "-moz-", "-o-", "-ms-"].any (fun p => n == p ++ "keyframes")

mutual

/-- The ids of the relative selectors after a global block, in the selector lists of the rules of
    the items (sec-global-blocks). -/
def afterBlockItems : List Item → List Nat
  | [] => []
  | .rule sel block :: is =>
    sel.flatMap (fun c => ((c.rels.dropWhile (!·.startsBlock)).drop 1).map (·.id)) ++
      afterBlockItems block ++ afterBlockItems is
  | .at _ _ (some b) :: is => afterBlockItems b ++ afterBlockItems is
  | _ :: is => afterBlockItems is

end

/-- The environment of the analysis of a style sheet (sec-global-blocks, sec-prunestylesheet);
    `sx` is `Env.staticMarks`. -/
def envOf (sheet : List Item) (sx : Bool := true) : Env :=
  { afterBlock := afterBlockItems sheet, staticMarks := sx }

/-- IsNestedInGlobalParent(c, R) (sec-prunestylesheet), for a rule with the rule context `rc`. -/
def isNestedInGlobalParent (c : Cx) (rc : RCtx) : Bool :=
  match rc with
  | _ :: parent :: _ =>
    match c.rels with
    | ⟨_, _, .nest :: rest⟩ :: _ =>
      (match rest with
       | (s@(.pc _ _)) :: _ => s.unscopedPC
       | _ => true) &&
      parent.any fun p => match p.rels with
        | [r] => r.isGlobal
        | _ => false
    | _ => false
  | _ => false

/-- The complex selectors that the reference implementation marks as used in its analysis phase,
    independently of the template: the arguments of the simple selectors of a global or
    global-like relative selector, and of the simple selectors after a bare `:global` that starts
    a global block. PruneStyleSheet (sec-prunestylesheet) does not have this marking, so the
    specification requires a `css_unused_selector` warning (css.unused.in-is) for `.a` in
    `:root:is(.a) p`, which the reference does not report. The model adds it when
    `Env.staticMarks` is true (the default, used by the executable); with false, PruneStyleSheet is
    as specified. The theorems hold for both (sec-annex-d-style-simplifications). -/
def staticUsed (env : Env) (c : Cx) : List Nat :=
  c.rels.flatMap fun r =>
    if r.isGlobal || env.globalLike r then usedDeep.usedSels r.sels
    else if r.startsBlock then usedDeep.usedSels (r.sels.drop 1)
    else []

/-- The default fuel of the analysis: a bound on the depth of the recursion of ApplySelector
    (sec-annex-d-style-simplifications). -/
def defaultFuel : Nat := 400

mutual

/-- PruneStyleSheet(styleSheet, elements) (sec-prunestylesheet) over items with the rule context
    `rc`: the marks. -/
def pruneItems (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx) : List Item → Marks
  | [] => {}
  | .rule sel block :: is =>
    let rc' := sel :: rc
    let k := sel.foldl (fun acc c =>
      let ms := matchingSelectors env rc' c
      let base : Marks := { used := (if everyIsGlobal env fuel ms 0 ms.length rc' || isNestedInGlobalParent c rc'
          then [c.id] else []) ++ (if env.staticMarks then staticUsed env c else []) }
      els.foldl (fun acc e =>
        let (b, k) := applySelector env fuel ms rc' e .bwd 0 ms.length
        acc ++ k ++ (if b then { used := [c.id] } else {})) (acc ++ base)) Marks.empty
    k ++ (if isGlobalBlockRule sel then {} else pruneItems env fuel els rc' block) ++
      pruneItems env fuel els rc is
  | .at _ _ (some b) :: is => pruneItems env fuel els rc b ++ pruneItems env fuel els rc is
  | _ :: is => pruneItems env fuel els rc is

end

/-- PruneStyleSheet of a style sheet against a template (sec-prunestylesheet): the marks, with the
    fuel `fuel` and with (`sx`, the default) or without the marking of `staticUsed`. -/
def prune (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel) (sx : Bool := true) :
    Marks :=
  pruneItems (envOf sheet sx) fuel (elements t) [] sheet

/-! ## Warnings -/

mutual

/-- The number of `css_unused_selector` warnings for the complex selectors `cs`
    (sec-css-unused-selector-warnings); `container` is whether the complex selector containing the
    pseudo-class whose arguments they are is used (`none` for the selector list of a rule). -/
def warnCxs (used : List Nat) (container : Option Bool) : List Cx → Nat
  | [] => 0
  | ⟨i, rels⟩ :: cs =>
    (if !used.contains i && container != some false then 1 else 0) +
      warnRels used (used.contains i) rels + warnCxs used container cs

/-- The warnings in the arguments of `:is(...)` and `:where(...)` of relative selectors
    (sec-css-unused-selector-warnings, css.unused.in-is). -/
def warnRels (used : List Nat) (me : Bool) : List Rel → Nat
  | [] => 0
  | ⟨_, _, sels⟩ :: rs => warnSels used me sels + warnRels used me rs

/-- The warnings in the arguments of `:is(...)` and `:where(...)` of simple selectors
    (sec-css-unused-selector-warnings, css.unused.in-is). -/
def warnSels (used : List Nat) (me : Bool) : List Simple → Nat
  | [] => 0
  | .pc n (some a) :: ss =>
    (if n == "is" || n == "where" then warnCxs used (some me) a else 0) + warnSels used me ss
  | _ :: ss => warnSels used me ss

end

mutual

/-- The number of `css_unused_selector` warnings of items (sec-css-unused-selector-warnings):
    the content of keyframes at-rules and the blocks of global block rules are not visited. -/
def warnItems (used : List Nat) : List Item → Nat
  | [] => 0
  | .rule sel block :: is =>
    warnCxs used none sel + (if isGlobalBlockRule sel then 0 else warnItems used block) +
      warnItems used is
  | .at n _ (some b) :: is => (if isKeyframes n then 0 else warnItems used b) + warnItems used is
  | _ :: is => warnItems used is

end

/-! ## The effective style sheet -/

/-- A rule of the effective style sheet after CSS nesting is resolved: a selector list and the
    properties of its declarations (sec-effective-style-sheet). -/
structure FlatRule where
  sel : List Cx
  props : List String
deriving Repr, Inhabited

mutual

/-- Replaces every nesting selector, at any depth, by `:is(P)` (CSS Nesting)
    (sec-normative-references-css, css.analysis.nesting). -/
def Simple.replNest (P : List Cx) : Simple → Simple
  | .nest => .pc "is" (some P)
  | .pc n (some a) => .pc n (some (cxsReplNest P a))
  | .pe n (some a) => .pe n (some (cxsReplNest P a))
  | s => s

/-- `Simple.replNest` in a list of complex selectors (css.analysis.nesting). -/
def cxsReplNest (P : List Cx) : List Cx → List Cx
  | [] => []
  | ⟨i, rels⟩ :: cs => ⟨i, relsReplNest P rels⟩ :: cxsReplNest P cs

/-- `Simple.replNest` in relative selectors (css.analysis.nesting). -/
def relsReplNest (P : List Cx) : List Rel → List Rel
  | [] => []
  | ⟨i, c, sels⟩ :: rs => ⟨i, c, selsReplNest P sels⟩ :: relsReplNest P rs

/-- `Simple.replNest` in simple selectors (css.analysis.nesting). -/
def selsReplNest (P : List Cx) : List Simple → List Simple
  | [] => []
  | s :: ss => s.replNest P :: selsReplNest P ss

end

/-- CSS Nesting: the meaning of a complex selector of a nested rule whose parent rule has the
    selector list `P` (`none` for a rule without a parent rule): with a nesting selector, `&`
    stands for `:is(P)`; without one, the selector is relative to `:is(P)` (descendant if it has
    no leading combinator) (sec-normative-references-css, css.analysis.nesting). -/
def desugar (P : Option (List Cx)) (c : Cx) : Cx :=
  match P with
  | none => c
  | some P =>
    if relsHasNest c.rels then ⟨c.id, relsReplNest P c.rels⟩
    else match c.rels with
      | r :: rs => ⟨c.id, ⟨0, none, [.pc "is" (some P)]⟩ :: { r with comb := r.comb.orElse fun _ => some .desc } :: rs⟩
      | [] => c

/-- A rule has local selectors: some complex selector of its selector list is not global
    (sec-global-blocks). -/
def hasLocal (env : Env) (sel : List Cx) : Bool :=
  sel.any fun c => !((List.range c.rels.length).all fun i =>
    (c.rels[i]?.map fun r => r.isGlobal || env.globalLike r).getD false)

mutual

/-- The effective style sheet (sec-effective-style-sheet), with nesting resolved: `P` is the
    effective selector list of the parent rule, `bumped` whether an ancestor rule has local
    selectors, `inGlobal` whether the items are in the block of a global block rule (where rules
    are neither pruned nor scoped). -/
def effItems (env : Env) (m : Marks) (P : Option (List Cx)) (bumped inGlobal : Bool) :
    List Item → List FlatRule
  | [] => []
  | .rule sel block :: is =>
    let rest := effItems env m P bumped inGlobal is
    let props := block.filterMap fun | .decl p _ => some p | _ => none
    if inGlobal then
      let eff := (scopeList [] P.isSome bumped sel).map (desugar P)
      { sel := eff, props } :: effItems env m (some eff) bumped true block ++ rest
    else
      let usedSel := sel.filter fun c => m.used.contains c.id
      if usedSel.isEmpty then rest
      else if isLoneGlobal sel then effItems env m P bumped true block ++ rest
      else
        let eff := (scopeList m.rels P.isSome bumped usedSel).map (desugar P)
        { sel := eff, props } ::
          effItems env m (some eff) (bumped || hasLocal env sel) (isGlobalBlockRule sel) block ++ rest
  | .at n _ (some b) :: is =>
    (if isKeyframes n then [] else effItems env m P bumped inGlobal b) ++
      effItems env m P bumped inGlobal is
  | _ :: is => effItems env m P bumped inGlobal is

end

/-- The effective style sheet of a style sheet with the marks `m` (sec-effective-style-sheet). -/
def effective (sheet : List Item) (m : Marks) : List FlatRule :=
  effItems (envOf sheet) m none false false sheet

/-! ## Documents -/

/-- The document of the concrete render of a template: the element trees of the template, as
    children of the mount target `main`, inside `body` and `html`; an element instance bears the
    scope when its element is marked as scoped (css.scope.mark). -/
def documentOf (t : List Node) (m : Marks) : Tree TRef :=
  let rec mark : Tree TRef → Tree TRef
    | .mk i ks => .mk { i with bears := (i.src.map fun (s : TRef) => m.els.contains s.id).getD false } (ks.map mark)
  .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] }
    [.mk { tag := "main", attrs := [] } ((renderNode [] (.root t)).map mark)]]

/-- The properties that the effective rules give each element of the component in the document,
    in document order (sec-scoped-styles, sec-annex-d-style-executable). -/
def applied (o : Opq TRef) (rules : List FlatRule) (doc : Tree TRef) : List (TRef × List String) :=
  (treePos [] doc).filterMap fun p =>
    p.info.src.map fun s =>
      (s, (rules.filter fun r => r.sel.any fun c => matchCx o c p).flatMap (·.props) |>.eraseDups)

end SvelteStyle
