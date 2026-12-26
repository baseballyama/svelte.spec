/-
  Annex D.7 (SvelteSSR), work package 92-annex-c-diagnostics-05: **the program that a template is
  lowered to does not depend on what its comments say** (a11y.warning-only, sec-comments-syntax).

  `lowerComponentCo` (SvelteRender/RowsOptions.lean) turns the template of a component, with its
  compile options, into the program that the models of client rendering, server rendering and
  hydration run. `lowerCo_mute` proves, by induction over the lowering, that emptying the data of every
  comment (`mute`) does not change that program: whether a comment is a `svelte-ignore` comment that
  suppresses an accessibility warning, or one that does not, makes no difference to the output.
-/
import SvelteRender.RowsOptions
import SvelteStatic.Pkg02Markup05Mute

namespace SvelteSSR.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteStatic.Pkg02Markup05

/-! ## White space processing -/

theorem inPlace_mute (n : Node) : inPlace (muteNode n) = inPlace n := by
  cases n with
  | element e => cases e; rfl
  | _ => rfl

theorem proj_mute (n : Node) : proj (muteNode n) = proj n := by
  cases n with
  | element e => cases e; rfl
  | _ => rfl

theorem setText_mute (n : Node) (s : List Char) : setText (muteNode n) s = muteNode (setText n s) := by
  cases n <;> rfl

theorem wsOnly_mute (n : Node) : wsOnlyN (muteNode n) = wsOnlyN n := by
  unfold wsOnlyN; rw [proj_mute]

theorem step1_mute (c : Markup.WCtx) (ns : List Node) :
    step1N c (ns.map muteNode) = (step1N c ns).map muteNode := by
  unfold step1N
  rw [List.filter_map]
  congr 1
  congr 1
  funext n
  simp only [Function.comp, proj_mute]

theorem dropWhile_mute (ns : List Node) :
    (ns.map muteNode).dropWhile wsOnlyN = (ns.dropWhile wsOnlyN).map muteNode := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.dropWhile_cons, wsOnly_mute, ih]
    split <;> simp

theorem trimLead_mute (ns : List Node) :
    trimLeadN (ns.map muteNode) = (trimLeadN ns).map muteNode := by
  unfold trimLeadN
  rw [dropWhile_mute]
  cases ns.dropWhile wsOnlyN with
  | nil => rfl
  | cons n rest =>
    simp only [List.map_cons, proj_mute]
    cases proj n <;> simp [setText_mute]

theorem trimTrail_mute : ∀ ns : List Node,
    trimTrailN (ns.map muteNode) = (trimTrailN ns).map muteNode
  | [] => rfl
  | n :: rest => by
    simp only [List.map_cons, trimTrailN, trimTrail_mute rest, wsOnly_mute, proj_mute,
      List.map_eq_nil_iff]
    split
    · split
      · rfl
      · cases proj n <;> simp [setText_mute]
    · simp

theorem step5_mute (r : Bool) : ∀ (ns : List Node) (p : Option Markup.WNode),
    step5N r p (ns.map muteNode) = (step5N r p ns).map muteNode
  | [], _ => rfl
  | n :: rest, p => by
    have hh : (rest.map muteNode).head?.map proj = rest.head?.map proj := by
      cases rest with
      | nil => rfl
      | cons m rest => simp [proj_mute]
    simp only [List.map_cons, step5N, proj_mute, hh]
    cases proj n with
    | text s =>
      simp only [step5_mute r rest, List.map_append, setText_mute]
      congr 1
      split <;> rfl
    | _ => simp only [step5_mute r rest, List.map_cons]

theorem step7_mute (c : Markup.WCtx) (ns : List Node) :
    step7N c (ns.map muteNode) = (step7N c ns).map muteNode := by
  cases ns with
  | nil => rfl
  | cons n rest =>
    simp only [List.map_cons, step7N, proj_mute]
    cases proj n with
    | text s =>
      simp only [setText_mute]
      split
      · split <;> rfl
      · rfl
    | _ => rfl

/-- White space processing (sec-cleanfragmentnodes) does not read the data of a comment. -/
theorem clean_mute (c : Markup.WCtx) (ns : List Node) :
    cleanN c (ns.map muteNode) = (cleanN c ns).map muteNode := by
  unfold cleanN
  split
  · rw [step1_mute, step7_mute]
  · rw [step1_mute, trimLead_mute, trimTrail_mute, step5_mute]

/-! ## Namespaces -/

theorem svgChild_mute (n : Node) : svgChild (muteNode n) = svgChild n := by
  cases n with
  | element e => cases e; rfl
  | _ => rfl

theorem isSvgEl_mute (c : ClsCtx) (name : String) (ns : List Node) :
    isSvgEl c name (muteNodes ns) = isSvgEl c name ns := by
  unfold isSvgEl
  rw [muteNodes_eq, List.any_map]
  have : svgChild ∘ muteNode = svgChild := funext svgChild_mute
  rw [this]

theorem cls_mute (c : ClsCtx) (name : String) (ns : List Node) :
    clsU c name (muteNodes ns) = clsU c name ns := by
  unfold clsU; rw [isSvgEl_mute]

mutual

theorem leaves_mute (c : ClsCtx) : ∀ (k : Nat) (n : Node), leavesN c k (muteNode n) = leavesN c k n
  | 0, n => by cases n <;> simp only [leavesN]
  | k + 1, n => by
    cases n with
    | element e =>
      obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
      simp only [muteNode, muteElement, leavesN, cls_mute]
      rfl
    | ifBlock b =>
      obtain ⟨bs, alt, sp⟩ := b
      have h : ∀ br : IfBranch, leavesNL c k (muteBranch br).body = leavesNL c k br.body := by
        intro br; cases br; exact leavesL_mute c k _
      simp only [muteNode, muteIf, leavesN, muteBranches_eq, List.flatMap_map, h]
      cases alt with
      | none => rfl
      | some a => simp only [muteOpt, Option.getD_some, leavesL_mute c k a]
    | eachBlock b =>
      obtain ⟨_, _, _, _, body, fb, _⟩ := b
      simp only [muteNode, muteEach, leavesN, leavesL_mute c k body]
      cases fb with
      | none => rfl
      | some a => simp only [muteOpt, Option.getD_some, leavesL_mute c k a]
    | awaitBlock b =>
      obtain ⟨_, p, th, ca, _⟩ := b
      simp only [muteNode, muteAwait, leavesN]
      congr 1
      · congr 1
        · cases p with
          | none => rfl
          | some a => simp only [muteOpt, Option.getD_some, leavesL_mute c k a]
        · cases th with
          | none => rfl
          | some a => cases a; exact leavesL_mute c k _
      · cases ca with
        | none => rfl
        | some a => cases a; exact leavesL_mute c k _
    | keyBlock b => cases b; simp only [muteNode, muteKey, leavesN, leavesL_mute c k _]
    | _ => simp only [muteNode, leavesN]

theorem leavesL_mute (c : ClsCtx) : ∀ (k : Nat) (ns : List Node),
    leavesNL c k (muteNodes ns) = leavesNL c k ns
  | 0, ns => by cases ns <;> simp only [leavesNL]
  | k + 1, [] => by simp only [muteNodes, leavesNL]
  | k + 1, n :: ns => by simp only [muteNodes, leavesNL, leaves_mute c k n, leavesL_mute c k ns]

end

theorem nnode_mute (c : ClsCtx) (k : Nat) (n : Node) : nnodeOf c k (muteNode n) = nnodeOf c k n := by
  cases n with
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    simp only [muteNode, muteElement, nnodeOf, cls_mute]
    rfl
  | ifBlock b => exact congrArg Markup.NNode.block (leaves_mute c k (.ifBlock b))
  | eachBlock b => exact congrArg Markup.NNode.block (leaves_mute c k (.eachBlock b))
  | awaitBlock b => exact congrArg Markup.NNode.block (leaves_mute c k (.awaitBlock b))
  | keyBlock b => exact congrArg Markup.NNode.block (leaves_mute c k (.keyBlock b))
  | _ => rfl

theorem fragNs_mute (c : ClsCtx) (inh : Ns) (parent : PKind) (ns : List Node) :
    fragNs c inh parent (ns.map muteNode) = fragNs c inh parent ns := by
  have : nnodeOf c 100000 ∘ muteNode = nnodeOf c 100000 := funext (nnode_mute c 100000)
  unfold fragNs
  simp only [List.map_map, this]

/-! ## The lowering -/

theorem snippet_name (b : SnippetBlock) : (muteSnippet b).name = b.name := by cases b; rfl

/-- The loops of the lowering over the snippet blocks of a fragment (`g` selects them) see their names
    only. -/
theorem group_mute {β : Type} (g : Node → Option SnippetBlock)
    (hg : ∀ n, g (muteNode n) = (g n).map muteSnippet) (ns : List Node) (init : β)
    (body : SnippetBlock → β → LM (ForInStep β))
    (hb : ∀ b s, body (muteSnippet b) s = body b s) :
    forIn ((ns.map muteNode).filterMap g) init body = forIn (ns.filterMap g) init body := by
  have : (ns.map muteNode).filterMap g = (ns.filterMap g).map muteSnippet := by
    rw [List.filterMap_map, List.map_filterMap]
    congr 1
    funext n
    exact hg n
  rw [this, List.forIn_map]
  congr 1
  funext b s
  exact hb b s

theorem isTitle_mute (n : Node) : isTitleNode (muteNode n) = isTitleNode n := by
  cases n with
  | element e => cases e; rfl
  | _ => rfl

theorem slotAttr_mute (n : Node) : hasSlotAttr (muteNode n) = hasSlotAttr n := by
  cases n with
  | element e => cases e; rfl
  | _ => rfl

theorem isContent_mute (p : Bool) (n : Node) : isContentN p (muteNode n) = isContentN p n := by
  cases n <;> rfl

theorem filter_mute (p : Node → Bool) (h : ∀ n, p (muteNode n) = p n) (ns : List Node) :
    (ns.map muteNode).filter p = (ns.filter p).map muteNode := by
  rw [List.filter_map]
  congr 1
  congr 1
  funext n
  exact h n

section
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))

/-- The statement of the induction, for the bound `n` of the five functions of the lowering. -/
structure MuteAt (n : Nat) : Prop where
  frag : ∀ f parent ns, lowerFragU comps rc n f parent (ns.map muteNode) = lowerFragU comps rc n f parent ns
  specials : ∀ f ns, lowerSpecialsU comps rc n f (ns.map muteNode) = lowerSpecialsU comps rc n f ns
  decls : ∀ f g ns, lowerDeclsU comps rc n f g (ns.map muteNode) = lowerDeclsU comps rc n f g ns
  runs : ∀ f fns ns, lowerRunsU comps rc n f fns (ns.map muteNode) = lowerRunsU comps rc n f fns ns
  node : ∀ f fns nd, lowerNodeU comps rc n f fns (muteNode nd) = lowerNodeU comps rc n f fns nd

variable {comps rc}

theorem frag_step {n : Nat} (ih : MuteAt comps rc n) (f : FCtx) (parent : PKind) (ns : List Node) :
    lowerFragU comps rc (n + 1) f parent (ns.map muteNode) = lowerFragU comps rc (n + 1) f parent ns := by
  simp only [lowerFragU, fragNs_mute, clean_mute, ih.decls, ih.specials, ih.runs]
  rw [group_mute _ (fun n => by cases n <;> rfl) ns _ _ (fun b s => by rw [snippet_name])]

theorem specials_step {n : Nat} (ih : MuteAt comps rc n) (f : FCtx) (ns : List Node) :
    lowerSpecialsU comps rc (n + 1) f (ns.map muteNode) = lowerSpecialsU comps rc (n + 1) f ns := by
  cases ns with
  | nil => rfl
  | cons nd rest =>
    simp only [List.map_cons, lowerSpecialsU, ih.specials]
    congr 1
    funext tail
    cases nd with
    | element e =>
      obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
      simp only [muteNode, muteElement, muteNodes_eq,
        filter_mute (fun c => !isTitleNode c) (fun n => by simp only [isTitle_mute]),
        filter_mute isTitleNode isTitle_mute, ih.frag, ih.runs]
    | _ => rfl

theorem decls_step {n : Nat} (ih : MuteAt comps rc n) (f : FCtx) (g : List (String × Nat))
    (ns : List Node) :
    lowerDeclsU comps rc (n + 1) f g (ns.map muteNode) = lowerDeclsU comps rc (n + 1) f g ns := by
  cases ns with
  | nil => rfl
  | cons nd rest =>
    simp only [List.map_cons, lowerDeclsU, ih.decls]
    congr 1
    funext tail
    cases nd with
    | snippetBlock b =>
      obtain ⟨name, tps, params, body, sp⟩ := b
      simp only [muteNode, muteSnippet, muteNodes_eq, ih.frag]
    | _ => rfl

theorem takeWhile_mute (p : Node → Bool) (h : ∀ n, p (muteNode n) = p n) : ∀ ns : List Node,
    (ns.map muteNode).takeWhile p = (ns.takeWhile p).map muteNode
  | [] => rfl
  | n :: ns => by
    simp only [List.map_cons, List.takeWhile_cons, h, takeWhile_mute p h ns]
    split <;> simp

/-- The parts of a text run (sec-expression-tag-runtime). -/
def partOf : Node → Option TPart
  | .text t => some (TPart.text t.data)
  | .expressionTag t => some (TPart.expr t.expr)
  | _ => none

/-- Whether a node belongs to a text run (sec-expression-tag-runtime). -/
def inRun : Node → Bool
  | .text _ | .expressionTag _ => true
  | _ => false

theorem parts_mute (ns : List Node) :
    (ns.map muteNode).filterMap partOf = ns.filterMap partOf := by
  rw [List.filterMap_map]
  congr 1
  funext n
  cases n <;> rfl

/-- A text run and what follows it. -/
theorem runs_text {n : Nat} (f : FCtx) (fns : Ns) (nd : Node) (rest : List Node)
    (h : inRun nd = true) : lowerRunsU comps rc (n + 1) f fns (nd :: rest) = (do
      let tail ← lowerRunsU comps rc n f fns
        ((nd :: rest).drop ((nd :: rest).takeWhile inRun).length)
      pure (.text (((nd :: rest).takeWhile inRun).filterMap partOf) :: tail)) := by
  cases nd <;> first | rfl | cases h

/-- A node that is not part of a text run. -/
theorem runs_node {n : Nat} (f : FCtx) (fns : Ns) (nd : Node) (rest : List Node)
    (h : inRun nd = false) : lowerRunsU comps rc (n + 1) f fns (nd :: rest) = (do
      let r ← lowerNodeU comps rc n f fns nd
      let tail ← lowerRunsU comps rc n f fns rest
      pure (r ++ tail)) := by
  cases nd <;> first | rfl | cases h

theorem inRun_mute (n : Node) : inRun (muteNode n) = inRun n := by cases n <;> rfl

theorem runs_step {n : Nat} (ih : MuteAt comps rc n) (f : FCtx) (fns : Ns) (ns : List Node) :
    lowerRunsU comps rc (n + 1) f fns (ns.map muteNode) = lowerRunsU comps rc (n + 1) f fns ns := by
  cases ns with
  | nil => rfl
  | cons nd rest =>
    cases h : inRun nd with
    | true =>
      have h' : inRun (muteNode nd) = true := by rw [inRun_mute, h]
      rw [List.map_cons, runs_text f fns _ _ h', runs_text f fns _ _ h, ← List.map_cons,
        takeWhile_mute inRun inRun_mute, parts_mute, List.length_map, ← List.map_drop, ih.runs]
    | false =>
      have h' : inRun (muteNode nd) = false := by rw [inRun_mute, h]
      rw [List.map_cons, runs_node f fns _ _ h', runs_node f fns _ _ h, ih.node, ih.runs]

theorem checkComp_mute (e : Element) : checkComp comps (muteElement e) = checkComp comps e := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  have : hasSlotAttr ∘ muteNode = hasSlotAttr := funext slotAttr_mute
  simp only [checkComp, muteElement, muteNodes_eq, List.any_map, this]

theorem passes_mute (p : Bool) (attrs : List AttrItem) (ns : List Node) :
    passesContent p attrs (ns.map muteNode) = passesContent p attrs ns := by
  have : isContentN p ∘ muteNode = isContentN p := funext (isContent_mute p)
  simp only [passesContent, List.any_map, this]

theorem foldrM_mute {n : Nat} (ih : MuteAt comps rc n) (f : FCtx) (bs : List IfBranch) (alt : List RNode) :
    (bs.map muteBranch).foldrM (fun br acc => do
        let body ← lowerFragU comps rc n f .block br.body
        pure [RNode.ifb br.test body acc]) alt =
      (bs.foldrM (fun br acc => do
        let body ← lowerFragU comps rc n f .block br.body
        pure [RNode.ifb br.test body acc]) alt : LM (List RNode)) := by
  induction bs with
  | nil => rfl
  | cons b bs ihb =>
    rw [List.map_cons, List.foldrM_cons, List.foldrM_cons, ihb]
    congr 1
    funext acc
    obtain ⟨test, body, sp⟩ := b
    simp only [muteBranch, muteNodes_eq, ih.frag]

theorem node_step {n : Nat} (ih : MuteAt comps rc n) (f : FCtx) (fns : Ns) (nd : Node) :
    lowerNodeU comps rc (n + 1) f fns (muteNode nd) = lowerNodeU comps rc (n + 1) f fns nd := by
  cases nd with
  | ifBlock b =>
    obtain ⟨bs, alt, sp⟩ := b
    simp only [muteNode, muteIf, lowerNodeU, muteBranches_eq, foldrM_mute ih]
    cases alt with
    | none => rfl
    | some a => simp only [muteOpt, muteNodes_eq, ih.frag]
  | eachBlock b =>
    obtain ⟨expr, ctx, idx, key, body, fb, sp⟩ := b
    simp only [muteNode, muteEach, lowerNodeU, muteNodes_eq, ih.frag]
    cases fb with
    | none => rfl
    | some a => simp only [muteOpt, muteNodes_eq, ih.frag]
  | keyBlock b =>
    obtain ⟨expr, body, sp⟩ := b
    simp only [muteNode, muteKey, lowerNodeU, muteNodes_eq, ih.frag]
  | awaitBlock b =>
    obtain ⟨expr, p, th, ca, sp⟩ := b
    simp only [muteNode, muteAwait, lowerNodeU]
    rcases p with _ | p <;> rcases th with _ | ⟨_, tb, _, _⟩ <;> rcases ca with _ | ⟨_, cb, _, _⟩ <;>
      simp only [muteOpt, muteClause, muteNodes_eq, ih.frag]
  | element e =>
    have hc := checkComp_mute (comps := comps) e
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    have hcls := cls_mute f.cls name children
    simp only [muteElement, muteNodes_eq] at hc hcls
    simp only [muteNode, muteElement, muteNodes_eq, lowerNodeU]
    cases form with
    | regular => simp only [hcls, ih.frag]
    | component =>
      simp only [hc, passes_mute, ih.decls]
      rw [group_mute _ (fun n => by cases n <;> rfl) children _ _ (fun b s => by rw [snippet_name]),
        filter_mute _ (fun n => by cases n <;> rfl)]
      simp only [ih.frag]
    | special k =>
      cases k with
      | element => simp only [ih.frag]
      | boundary =>
        simp only [ih.decls]
        rw [group_mute _ (fun n => by cases n <;> rfl) children _ _ (fun b s => by rw [snippet_name]),
          filter_mute _ (fun n => by
            cases n with
            | snippetBlock b => cases b; rfl
            | _ => rfl)]
        simp only [ih.frag]
      | _ => rfl
    | _ => rfl
  | _ => rfl

variable (comps rc)

theorem mute_all : ∀ n, MuteAt comps rc n
  | 0 => ⟨fun _ _ _ => by simp only [lowerFragU], fun _ _ => by simp only [lowerSpecialsU],
      fun _ _ _ => by simp only [lowerDeclsU], fun _ _ _ => by simp only [lowerRunsU],
      fun _ _ _ => by simp only [lowerNodeU]⟩
  | n + 1 => let ih := mute_all n
    ⟨frag_step ih, specials_step ih, decls_step ih, runs_step ih, node_step ih⟩

theorem resolve_mute (co : Rows.CompileRun) (ns : List Node) :
    Rows.resolveRun co (ns.map muteNode) = Rows.resolveRun co ns := by
  have : Rows.optionAttrs (ns.map muteNode) = Rows.optionAttrs ns := by
    unfold Rows.optionAttrs
    rw [List.flatMap_map]
    congr 1
    funext n
    cases n with
    | element e => cases e; rfl
    | _ => rfl
  unfold Rows.resolveRun Rows.recordOpts
  rw [this]

/-- **The data of the comments does not reach the output** (a11y.warning-only): the lowering of a
    template, with any compile options, is the same program (nodes, snippets and errors of the
    model) when the data of every comment of the template is emptied. -/
theorem lowerCo_mute (co : Rows.CompileRun) (ns : List Node) :
    Rows.lowerComponentCo co comps rc (muteNodes ns) = Rows.lowerComponentCo co comps rc ns := by
  rw [muteNodes_eq]
  unfold Rows.lowerComponentCo Rows.rootCtxCo
  simp only [resolve_mute, (mute_all comps rc 100000).frag]

end

end SvelteSSR.Pkg92AnnexCDiagnostics05
