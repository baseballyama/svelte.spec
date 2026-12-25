/-
  Annex D.6 (SvelteRender), work package 10-template-tags-01: the type parameters of snippet blocks
  have no effect (snippet.syntax.type-parameters).

  `eraseTypes` removes the type parameters of every snippet block of a fragment, at any depth.
  `lowerComponent_erase` proves that the lowering (`Unify.lowerComponent`), from which the command `render` computes the DOM,
  gives the same result for the fragment without them.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.UnifyLower

namespace SvelteRender.Pkg10TemplateTags01

open SvelteCore SvelteRender SvelteRender.Lower SvelteRender.Unify SvelteRender.BindEventsExt

mutual
/-- A fragment without the type parameters of its snippet blocks, at any depth
    (snippet.syntax.type-parameters, sec-snippet-block-syntax). -/
def eraseTypes : List Node → List Node
  | [] => []
  | n :: ns => eraseNode n :: eraseTypes ns

/-- `eraseTypes` for one node (sec-fragments-syntax). -/
def eraseNode : Node → Node
  | .element ⟨form, name, sp, attrs, kids, ending, span⟩ =>
    .element ⟨form, name, sp, attrs, eraseTypes kids, ending, span⟩
  | .ifBlock ⟨brs, alt, span⟩ => .ifBlock ⟨eraseBranches brs, eraseOpt alt, span⟩
  | .eachBlock ⟨e, c, i, k, b, f, span⟩ => .eachBlock ⟨e, c, i, k, eraseTypes b, eraseOpt f, span⟩
  | .awaitBlock ⟨e, p, t, c, span⟩ => .awaitBlock ⟨e, eraseOpt p, eraseClause t, eraseClause c, span⟩
  | .keyBlock ⟨e, b, span⟩ => .keyBlock ⟨e, eraseTypes b, span⟩
  | .snippetBlock ⟨name, _, params, b, span⟩ => .snippetBlock ⟨name, none, params, eraseTypes b, span⟩
  | n => n

/-- `eraseTypes` for the branches of an if block (sec-if-block-syntax). -/
def eraseBranches : List IfBranch → List IfBranch
  | [] => []
  | ⟨t, b, s⟩ :: rest => ⟨t, eraseTypes b, s⟩ :: eraseBranches rest

/-- `eraseTypes` for an optional fragment (sec-fragments-syntax). -/
def eraseOpt : Option (List Node) → Option (List Node)
  | none => none
  | some b => some (eraseTypes b)

/-- `eraseTypes` for a clause of an await block (sec-await-block-syntax). -/
def eraseClause : Option AwaitClause → Option AwaitClause
  | none => none
  | some ⟨p, b, o, s⟩ => some ⟨p, eraseTypes b, o, s⟩
end

theorem eraseTypes_map (l : List Node) : eraseTypes l = l.map eraseNode := by
  induction l with
  | nil => rfl
  | cons n ns ih => rw [eraseTypes, ih]; rfl

theorem eraseTypes_empty (l : List Node) : (eraseTypes l).isEmpty = l.isEmpty := by cases l <;> rfl

theorem rendersInPlace_erase (n : Node) : rendersInPlace (eraseNode n) = rendersInPlace n := by
  cases n <;> first | rfl | (rename_i e; cases e; rfl)

/-! ## White space processing and namespaces -/

theorem proj_erase (n : Node) : proj (eraseNode n) = proj n := by
  cases n <;> first | rfl | (rename_i e; cases e; rfl)

theorem setText_erase (n : Node) (s : List Char) : setText (eraseNode n) s = eraseNode (setText n s) := by
  cases n <;> first | rfl | (rename_i e; cases e; rfl)

theorem trimLeadN_erase (l : List Node) : trimLeadN (l.map eraseNode) = (trimLeadN l).map eraseNode := by
  have h : (l.map eraseNode).dropWhile wsOnlyN = (l.dropWhile wsOnlyN).map eraseNode := by
    rw [List.dropWhile_map]
    congr 2
    funext n; simp only [Function.comp, wsOnlyN, proj_erase]
  unfold trimLeadN
  rw [h]
  cases l.dropWhile wsOnlyN with
  | nil => rfl
  | cons n rest =>
    simp only [List.map_cons, proj_erase, setText_erase]
    split <;> rfl

theorem trimTrailN_erase (l : List Node) : trimTrailN (l.map eraseNode) = (trimTrailN l).map eraseNode := by
  induction l with
  | nil => rfl
  | cons n rest ih =>
    have he : (trimTrailN rest).map eraseNode = [] ↔ trimTrailN rest = [] := List.map_eq_nil_iff
    simp only [List.map_cons, trimTrailN, ih, wsOnlyN, proj_erase, setText_erase, he]
    by_cases h1 : trimTrailN rest = []
    · by_cases h2 : Markup.wsOnly (proj n) = true
      · simp [h1, h2]
      · simp only [h1, h2]
        cases proj n <;> simp
    · simp [h1]

theorem step5N_erase (r : Bool) (p : Option Markup.WNode) (l : List Node) :
    step5N r p (l.map eraseNode) = (step5N r p l).map eraseNode := by
  induction l generalizing p with
  | nil => rfl
  | cons n rest ih =>
    have h : (rest.map eraseNode).head?.map proj = rest.head?.map proj := by
      cases rest with
      | nil => rfl
      | cons m _ => simp [proj_erase]
    simp only [List.map_cons, step5N, proj_erase, h]
    split
    · rw [ih, List.map_append, setText_erase]
      split <;> rfl
    · rw [ih]; rfl

theorem step7N_erase (c : Markup.WCtx) (l : List Node) :
    step7N c (l.map eraseNode) = (step7N c l).map eraseNode := by
  cases l with
  | nil => rfl
  | cons n rest =>
    simp only [List.map_cons, step7N, proj_erase, setText_erase]
    split
    · split
      · split <;> rfl
      · rfl
    · rfl

/-- White space processing does not read the type parameters (sec-cleanfragmentnodes). -/
theorem cleanN_erase (c : Markup.WCtx) (l : List Node) :
    cleanN c (l.map eraseNode) = (cleanN c l).map eraseNode := by
  have h : step1N c (l.map eraseNode) = (step1N c l).map eraseNode := by
    unfold step1N
    rw [List.filter_map]
    congr 2
    funext n; simp only [Function.comp, proj_erase]
  unfold cleanN
  split
  · rw [h, step7N_erase]
  · rw [h, trimLeadN_erase, trimTrailN_erase, step5N_erase]

theorem clsU_erase (c : ClsCtx) (name : String) (l : List Node) :
    clsU c name (eraseTypes l) = clsU c name l := by
  have h : (eraseTypes l).any svgChild = l.any svgChild := by
    rw [eraseTypes_map, List.any_map]
    congr 1
    funext n
    cases n <;> first | rfl | (rename_i e; cases e; rfl)
  unfold clsU isSvgEl
  rw [h]

/-- The walk of InferFragmentNamespace does not read the type parameters
    (sec-inferfragmentnamespace). -/
theorem leaves_erase (c : ClsCtx) : ∀ n, (∀ nd, leavesN c n (eraseNode nd) = leavesN c n nd) ∧
    ∀ l, leavesNL c n (eraseTypes l) = leavesNL c n l := by
  intro n
  induction n with
  | zero => simp [leavesN, leavesNL]
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    constructor
    · intro nd
      cases nd with
      | element e =>
        obtain ⟨form, name, sp, attrs, kids, ending, span⟩ := e
        cases form with
        | regular => simp only [eraseNode, leavesN, clsU_erase]
        | special k => cases k <;> rfl
        | _ => rfl
      | ifBlock b =>
        have h : ∀ l : List IfBranch, (eraseBranches l).flatMap (fun br => leavesNL c n br.body) =
            l.flatMap fun br => leavesNL c n br.body := by
          intro l
          induction l with
          | nil => rfl
          | cons b bs ih => obtain ⟨t, b, s⟩ := b; simp only [eraseBranches, List.flatMap_cons, ih, i2]
        rcases b with ⟨brs, _ | a, s⟩ <;> simp [eraseNode, eraseOpt, leavesN, h, i2]
      | eachBlock b =>
        rcases b with ⟨e, c, i, k, b, _ | f, s⟩ <;> simp [eraseNode, eraseOpt, leavesN, i2]
      | awaitBlock b =>
        rcases b with ⟨e, _ | p', _ | ⟨_, _, _, _⟩, _ | ⟨_, _, _, _⟩, s⟩ <;>
          simp [eraseNode, eraseOpt, eraseClause, leavesN, i2]
      | keyBlock b => cases b; simp only [eraseNode, leavesN, i2]
      | snippetBlock b => cases b; rfl
      | _ => rfl
    · intro l
      cases l with
      | nil => rfl
      | cons x xs => simp only [eraseTypes, leavesNL, i1, i2]

theorem fragNs_erase (c : ClsCtx) (inh : Ns) (p : PKind) (l : List Node) :
    fragNs c inh p (eraseTypes l) = fragNs c inh p l := by
  have h : ∀ fuel, (eraseTypes l).map (nnodeOf c fuel) = l.map (nnodeOf c fuel) := by
    intro fuel
    rw [eraseTypes_map, List.map_map]
    congr 1
    funext n
    simp only [Function.comp]
    have hl := (leaves_erase c fuel).1 n
    cases n with
    | element e =>
      obtain ⟨form, name, sp, attrs, kids, ending, span⟩ := e
      cases form with
      | regular => simp only [eraseNode, nnodeOf, clsU_erase]
      | special k => cases k <;> rfl
      | _ => rfl
    | ifBlock b => cases b; simp only [eraseNode, nnodeOf] at hl ⊢; rw [hl]
    | eachBlock b => cases b; simp only [eraseNode, nnodeOf] at hl ⊢; rw [hl]
    | awaitBlock b => cases b; simp only [eraseNode, nnodeOf] at hl ⊢; rw [hl]
    | keyBlock b => cases b; simp only [eraseNode, nnodeOf] at hl ⊢; rw [hl]
    | snippetBlock b => cases b; rfl
    | _ => rfl
  unfold fragNs
  cases p <;> simp only [h]

/-! ## The lowering -/

section
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))

/-- A snippet block without its type parameters, at any depth (snippet.syntax.type-parameters). -/
def eraseSnippet (b : SnippetBlock) : SnippetBlock :=
  { b with typeParameters := none, body := eraseTypes b.body }

theorem snippets_erase (f : Node → Option SnippetBlock)
    (hf : ∀ n, f (eraseNode n) = (f n).map eraseSnippet) (l : List Node) :
    (l.map eraseNode).filterMap f = (l.filterMap f).map eraseSnippet := by
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext n; exact hf n

theorem run_length (q : Node → Bool) (hq : ∀ n, q (eraseNode n) = q n) (l : List Node) :
    ((l.map eraseNode).takeWhile q).length = (l.takeWhile q).length := by
  rw [List.takeWhile_map, List.length_map]
  congr 2
  funext n; exact hq n

theorem run_parts {α : Type} (q : Node → Bool) (f : Node → Option α) (hq : ∀ n, q (eraseNode n) = q n)
    (hf : ∀ n, f (eraseNode n) = f n) (l : List Node) :
    ((l.map eraseNode).takeWhile q).filterMap f = (l.takeWhile q).filterMap f := by
  rw [List.takeWhile_map, List.filterMap_map]
  have h1 : q ∘ eraseNode = q := funext hq
  have h2 : f ∘ eraseNode = f := funext hf
  rw [h1, h2]

theorem filter_erase (p : Node → Bool) (hp : ∀ n, p (eraseNode n) = p n) (l : List Node) :
    (l.map eraseNode).filter p = (l.filter p).map eraseNode := by
  rw [List.filter_map]
  congr 2
  funext n; exact hp n

theorem any_erase (p : Node → Bool) (hp : ∀ n, p (eraseNode n) = p n) (l : List Node) :
    (l.map eraseNode).any p = l.any p := by
  rw [List.any_map]; exact congrArg (List.any l) (funext hp)

theorem titles_erase (n : Node) : isTitleNode (eraseNode n) = isTitleNode n := by
  cases n <;> first | rfl | (rename_i e; cases e; rfl)

/-- Whether a node is part of a text run (sec-expression-tag-runtime). -/
def inRun : Node → Bool
  | .text _ | .expressionTag _ => true
  | _ => false

theorem runs_other (n : Nat) (f : FCtx) (ns : Ns) (nd : Node) (rest : List Node) (h : inRun nd = false) :
    lowerRunsU comps rc (n + 1) f ns (nd :: rest) = (do
      let r ← lowerNodeU comps rc n f ns nd
      let tail ← lowerRunsU comps rc n f ns rest
      pure (r ++ tail)) := by
  cases nd <;> first | (simp [inRun] at h; done) | simp only [lowerRunsU]

theorem inRun_erase (n : Node) : inRun (eraseNode n) = inRun n := by
  cases n <;> first | rfl | (rename_i e; cases e; rfl)

/-- **The lowering does not read the type parameters** (snippet.syntax.type-parameters,
    sec-snippet-block-syntax): with any bound, for the five functions of the lowering. -/
theorem lower_erase : ∀ n,
    (∀ f p l, lowerFragU comps rc n f p (eraseTypes l) = lowerFragU comps rc n f p l) ∧
    (∀ f l, lowerSpecialsU comps rc n f (eraseTypes l) = lowerSpecialsU comps rc n f l) ∧
    (∀ f g l, lowerDeclsU comps rc n f g (eraseTypes l) = lowerDeclsU comps rc n f g l) ∧
    (∀ f ns l, lowerRunsU comps rc n f ns (eraseTypes l) = lowerRunsU comps rc n f ns l) ∧
    (∀ f ns nd, lowerNodeU comps rc n f ns (eraseNode nd) = lowerNodeU comps rc n f ns nd) := by
  intro n
  induction n with
  | zero => simp [lowerFragU, lowerSpecialsU, lowerDeclsU, lowerRunsU, lowerNodeU]
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun f p l => ?_, fun f l => ?_, fun f g l => ?_, fun f ns l => ?_, fun f ns nd => ?_⟩
    · simp only [lowerFragU, i2, i3, fragNs_erase]
      simp only [eraseTypes_map]
      rw [snippets_erase _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl)),
        List.forIn_map, cleanN_erase]
      simp only [← eraseTypes_map, i4]
      rfl
    · cases l with
      | nil => rfl
      | cons nd rest =>
        rw [eraseTypes]
        simp only [lowerSpecialsU, i2]
        cases nd with
        | element e =>
          obtain ⟨form, name, sp, attrs, kids, ending, span⟩ := e
          cases form with
          | special k =>
            cases k with
            | head =>
              simp only [eraseNode, eraseTypes_map]
              rw [filter_erase _ titles_erase, filter_erase _ (fun n => by rw [titles_erase])]
              simp only [← eraseTypes_map, i1, i4]
            | _ => rfl
          | _ => rfl
        | _ => first | rfl | (rename_i e; cases e; rfl)
    · cases l with
      | nil => rfl
      | cons nd rest =>
        rw [eraseTypes]
        simp only [lowerDeclsU, i3]
        cases nd <;> first | rfl | (rename_i e; cases e; first | rfl | (simp only [eraseNode, i1]))
    · cases l with
      | nil => rfl
      | cons nd rest =>
        cases nd with
        | text t =>
          have he : eraseTypes (.text t :: rest) = (Node.text t :: rest).map eraseNode := eraseTypes_map _
          have he' : eraseTypes (.text t :: rest) = .text t :: eraseTypes rest := rfl
          rw [he']
          simp only [lowerRunsU]
          rw [← he', he, run_length _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl)),
            run_parts _ _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl))
              (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl)),
            ← List.map_drop, ← eraseTypes_map, i4]
        | expressionTag t =>
          have he : eraseTypes (.expressionTag t :: rest) = (Node.expressionTag t :: rest).map eraseNode :=
            eraseTypes_map _
          have he' : eraseTypes (.expressionTag t :: rest) = .expressionTag t :: eraseTypes rest := rfl
          rw [he']
          simp only [lowerRunsU]
          rw [← he', he, run_length _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl)),
            run_parts _ _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl))
              (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl)),
            ← List.map_drop, ← eraseTypes_map, i4]
        | _ =>
          rw [eraseTypes, runs_other comps rc n f ns _ _ (by rw [inRun_erase]; rfl), i5, i4,
            runs_other comps rc n f ns _ _ rfl]
    · cases nd with
      | ifBlock b =>
        have hb : ∀ (l : List IfBranch) (acc : List RNode),
            (eraseBranches l).foldrM (fun br acc => do
              let body ← lowerFragU comps rc n f .block br.body
              pure [RNode.ifb br.test body acc]) acc = l.foldrM (fun br acc => do
              let body ← lowerFragU comps rc n f .block br.body
              pure [RNode.ifb br.test body acc]) acc := by
          intro l
          induction l with
          | nil => intro acc; rfl
          | cons b bs ih =>
            obtain ⟨t, b, s⟩ := b
            intro acc
            simp only [eraseBranches, List.foldrM_cons, ih, i1]
        rcases b with ⟨brs, _ | a, s⟩ <;> simp only [eraseNode, eraseOpt, lowerNodeU, i1, hb brs]
      | element e =>
        obtain ⟨form, name, sp, attrs, kids, ending, span⟩ := e
        cases form with
        | regular => simp only [eraseNode, lowerNodeU, i1, clsU_erase]
        | options => rfl
        | component =>
          simp only [eraseNode, lowerNodeU, i3]
          simp only [eraseTypes_map]
          rw [snippets_erase _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl)),
            List.forIn_map, filter_erase _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl))]
          simp only [checkComp, passesContent,
            any_erase hasSlotAttr (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl)),
            any_erase (isContentN f.preserve) (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl))]
          simp only [← eraseTypes_map, i1]
          rfl
        | special k =>
          cases k with
          | element => simp only [eraseNode, lowerNodeU, i1]
          | boundary =>
            simp only [eraseNode, lowerNodeU, i3]
            simp only [eraseTypes_map]
            rw [snippets_erase _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl)),
              List.forIn_map, filter_erase _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl))]
            simp only [← eraseTypes_map, i1]
            rfl
          | _ => rfl
      | snippetBlock b => cases b; rfl
      | awaitBlock b =>
        rcases b with ⟨e, _ | p', _ | ⟨_, _, _, _⟩, _ | ⟨_, _, _, _⟩, s⟩ <;>
          simp only [eraseNode, eraseOpt, eraseClause, lowerNodeU, i1]
      | eachBlock b =>
        rcases b with ⟨e, c, i, k, b, _ | f, s⟩ <;> simp only [eraseNode, eraseOpt, lowerNodeU, i1]
      | keyBlock b => cases b; simp only [eraseNode, lowerNodeU, i1]
      | _ => rfl

theorem flatMap_erase {α : Type} (f : Node → List α) (hf : ∀ n, f (eraseNode n) = f n) (l : List Node) :
    (l.map eraseNode).flatMap f = l.flatMap f := by
  rw [List.flatMap_map]
  exact congrArg (fun g => l.flatMap g) (funext hf)

theorem runOptions_erase (l : List Node) : runOptions (eraseTypes l) = runOptions l := by
  unfold runOptions
  rw [eraseTypes_map]
  simp only
  rw [flatMap_erase _ (by intro n; cases n <;> first | rfl | (rename_i e; cases e; rfl))]

/-- **Type parameters have no effect** (snippet.syntax.type-parameters): the lowering of a component,
    from which `render` computes the DOM, is the same without the type parameters of its snippet
    blocks, wherever these stand in the template. -/
theorem lowerComponent_erase (l : List Node) :
    Unify.lowerComponent comps rc (eraseTypes l) = Unify.lowerComponent comps rc l := by
  unfold Unify.lowerComponent
  simp only [runOptions_erase, (lower_erase comps rc _).1]

/-- **Two templates that differ only in type parameters have the same lowering**
    (snippet.syntax.type-parameters). -/
theorem lowerComponent_types {l l' : List Node} (h : eraseTypes l = eraseTypes l') :
    Unify.lowerComponent comps rc l = Unify.lowerComponent comps rc l' := by
  rw [← lowerComponent_erase, h, lowerComponent_erase]

/-- The snippet block `{#snippet f<T>()}{/snippet}`, with or without its type parameters. -/
def exampleBlock (types : Option String) : Node :=
  .snippetBlock ⟨⟨"f", ⟨10, 11⟩⟩, types, { kind := .parameters, span := ⟨14, 16⟩, text := "()" }, [], ⟨0, 27⟩⟩

example : eraseTypes [exampleBlock (some "T")] = eraseTypes [exampleBlock none] ∧
    exampleBlock (some "T") ≠ exampleBlock none := ⟨rfl, fun h => by cases h⟩

end

end SvelteRender.Pkg10TemplateTags01
