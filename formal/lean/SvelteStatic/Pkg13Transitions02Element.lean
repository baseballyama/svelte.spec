/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: the rules of the template for a component
  whose motion directives are rewritten, and `check_mapMotion`.
-/
import SvelteStatic.Pkg13Transitions02Role

namespace SvelteStatic.Pkg13Transitions02

open SvelteCore Ctx
open Pkg13Transitions01 (IsMotion IsTransition)

section
variable {ρ : DirectiveKind → DirectiveKind} {f : Directive → Directive}

/-- A directive, rewritten if it is a motion directive. -/
def mapD (f : Directive → Directive) (d : Directive) : Directive :=
  if IsMotion d.kind then f d else d

theorem mapD_ne (hk : KeepsName ρ f) (d : Directive) {k : DirectiveKind} (h : ¬ IsMotion k)
    (hu : k ≠ .use) : ((mapD f d).kind == k) = (d.kind == k) := by
  unfold mapD
  split
  · rename_i hd; exact hk.ne d hd h hu
  · rfl

theorem mapD_name (hk : KeepsName ρ f) (d : Directive) : (mapD f d).name = d.name := by
  unfold mapD
  split
  · rename_i hd; exact hk.name d hd
  · rfl

theorem mapD_inv {β : Type} {g : Directive → β} (h : ∀ d, IsMotion d.kind → g (f d) = g d)
    (d : Directive) : g (mapD f d) = g d := by
  unfold mapD
  split
  · rename_i hd; exact h d hd
  · rfl

theorem dirs_map {g : AttrItem → Option Directive}
    (h : ∀ a, g (mapItem f a) = (g a).map (mapD f)) (l : List AttrItem) :
    (l.map (mapItem f)).filterMap g = (l.filterMap g).map (mapD f) := by
  rw [List.filterMap_map, List.map_filterMap]; congr 1; funext a; exact h a

theorem filterMap_dirs {β : Type} {g : Directive → Option β}
    (h : ∀ d, IsMotion d.kind → g (f d) = g d) (l : List Directive) :
    (l.map (mapD f)).filterMap g = l.filterMap g := by
  rw [List.filterMap_map]; congr 1; funext a; exact mapD_inv h a

theorem flatMap_dirs {β : Type} {g : Directive → List β}
    (h : ∀ d, IsMotion d.kind → g (f d) = g d) (l : List Directive) :
    (l.map (mapD f)).flatMap g = l.flatMap g := by
  rw [List.flatMap_map]; congr 1; funext a; exact mapD_inv h a

theorem bindNamed_dirs (hk : KeepsName ρ f) (n : String) (l : List Directive) :
    (l.map (mapD f)).any (fun d => d.kind == .bind && d.name == n) =
      l.any (fun d => d.kind == .bind && d.name == n) := by
  rw [List.any_map]
  congr 1
  funext d
  simp only [Function.comp, mapD_ne hk d (k := .bind) (by decide) (by decide), mapD_name hk]

theorem isEmpty_attrs (l : List AttrItem) : (l.map (mapItem f)).isEmpty = l.isEmpty := by
  cases l <;> rfl

theorem attrValueOf_map (l : List AttrItem) (n : String) :
    attrValueOf (l.map (mapItem f)) n = attrValueOf l n :=
  findSome_inv (f := f) (item_inv (fun _ _ => rfl)) l

theorem isSlotElement_map (anc : List Anc) (e : Element) :
    isSlotElement anc (mapElement f e) = isSlotElement anc e := by cases e; rfl

theorem childSlotText_map (anc : List Anc) (n : Node) :
    childSlotText anc (mapNode f n) = childSlotText anc n := by
  cases n with
  | element e =>
    simp only [mapNode, childSlotText, isSlotElement_map, attributes_map, attrValueOf_map]
    cases e; rfl
  | _ => rfl

theorem children_map (e : Element) : (mapElement f e).children = mapNodes f e.children := by
  cases e; rfl
theorem form_map (e : Element) : (mapElement f e).form = e.form := by cases e; rfl
theorem name_map (e : Element) : (mapElement f e).name = e.name := by cases e; rfl
theorem span_map (e : Element) : (mapElement f e).span = e.span := by cases e; rfl
theorem visitAncestors_map (v : FragVisit) : (mapVisit f v).ancestors = v.ancestors := rfl
theorem visitKind_map (v : FragVisit) : (mapVisit f v).kind = v.kind := rfl
theorem isSlotElement_map' (v : FragVisit) (e : Element) :
    isSlotElement (mapVisit f v).ancestors (mapElement f e) = isSlotElement v.ancestors e :=
  isSlotElement_map _ e

/-- The same function on both sides of `any_nodes` and `all_nodes`. -/
theorem any_nodes' {g : Node → Bool} (h : ∀ n, g (mapNode f n) = g n) (ns : List Node) :
    (mapNodes f ns).any g = ns.any g := any_nodes h ns

theorem all_nodes' {g : Node → Bool} (h : ∀ n, g (mapNode f n) = g n) (ns : List Node) :
    (mapNodes f ns).all g = ns.all g := all_nodes h ns

theorem snippets_map {g : Node → Option SnippetBlock}
    (h : ∀ n, g (mapNode f n) = (g n).map (mapSnippet f)) (ns : List Node) :
    (mapNodes f ns).filterMap g = (ns.filterMap g).map (mapSnippet f) := by
  rw [List.map_filterMap]; exact filterMap_nodes h ns

theorem filterMap_snippets {β : Type} {g : SnippetBlock → Option β}
    (h : ∀ b, g (mapSnippet f b) = g b) (l : List SnippetBlock) :
    (l.map (mapSnippet f)).filterMap g = l.filterMap g := by
  rw [List.filterMap_map]; congr 1; funext b; exact h b

theorem any_snippets {g : SnippetBlock → Bool}
    (h : ∀ b, g (mapSnippet f b) = g b) (l : List SnippetBlock) :
    (l.map (mapSnippet f)).any g = l.any g := by
  rw [List.any_map]; congr 1; funext b; exact h b

theorem isTitleElement_map' (v : FragVisit) (e : Element) :
    isTitleElement (mapVisit f v).ancestors (mapElement f e) = isTitleElement v.ancestors e := by
  cases e; rfl

theorem isCustomElement_map (x : Ctx) : (mapCtx f x).isCustomElement = x.isCustomElement := by
  unfold isCustomElement mapCtx mapMotion
  dsimp only
  rw [options_any (f := f) (item_inv (fun _ _ => rfl))]

theorem directiveDiags_map (hk : KeepsElement ρ f) (e : Element) :
    directiveDiags (mapElement f e) = directiveDiags e := by
  cases e
  refine flatMap_inv (item_inv (fun d hd => ?_)) _
  simp only [hk.name d hd, hk.span d hd, hk.invalid d hd, hk.ne d hd (k' := .on) (by decide) (by decide),
    motion_ne hd (k' := .on) (by decide), Bool.false_and]
  rfl

theorem legacyElementDiags_map (hk : KeepsElement ρ f) (x : Ctx) (v : FragVisit) (ign : List String)
    (e : Element) : (mapCtx f x).legacyElementDiags (mapVisit f v) ign (mapElement f e) =
      x.legacyElementDiags v ign e := by
  unfold legacyElementDiags
  rw [isCustomElement_map, isSlotElement_map', attributes_map, children_map, form_map, name_map,
    span_map, visitAncestors_map, visitKind_map, attrNames_map hk.toKeepsName]
  simp only [attrValueOf_map]
  rw [filterMap_nodes (f := f) (childSlotText_map _)]
  repeat rw [any_inv (f := f)]
  repeat rw [any_nodes (f := f)]
  rfl
  all_goals first
    | exact item_inv (fun d hd => by simp only [bne, hk.ne d hd (k' := .let_) (by decide) (by decide)])
    | (intro n
       cases n with
       | element ch =>
         simp only [mapNode, form_map, isSlotElement_map, attributes_map, attrValueOf_map] <;> rfl
       | snippetBlock b => cases b; rfl
       | _ => rfl)

theorem isRegularLike_map (e : Element) : isRegularLike (mapElement f e) = isRegularLike e := by
  cases e; rfl

theorem isComponentLike_map (e : Element) :
    isComponentLike (mapElement f e) = isComponentLike e := by cases e; rfl

theorem thisAttribute_map (e : Element) :
    thisAttribute? (mapElement f e) = thisAttribute? e := by
  unfold thisAttribute?
  rw [form_map, attributes_map, filterMap_inv (f := f) (item_inv (fun _ _ => rfl))]

/-- The part of the rules of an element that counts its transition and animate directives:
    transition.duplicate, transition.conflict, animate.missing-key, animate.placement and
    animate.duplicate, for an element in a fragment of kind `k`. -/
def motionDiags (k : FragKind) (e : Element) : List Diagnostic :=
  let dirs := e.attributes.filterMap (fun | .directive d => some d | _ => none)
  let sp := e.span
  if isRegularLike e then
      let count (k : DirectiveKind) := (dirs.filter (·.kind == k)).length
      (if count .transition > 1 || count .in_ > 1 || count .out > 1 then
        [diag .transition_duplicate sp] else []) ++
      (if count .transition > 0 && (count .in_ > 0 || count .out > 0) then
        [diag .transition_conflict sp] else []) ++
      (if count .animate > 0 then
        match k with
        | .eachBody keyed n | .eachElse keyed n =>
          if !keyed then [diag .animation_missing_key sp]
          else if n > 1 then [diag .animation_invalid_placement sp] else []
        | _ => [diag .animation_invalid_placement sp]
       else []) ++
      (if count .animate > 1 then [diag .animation_duplicate sp] else [])
    else []

/-- The rewriting changes nothing in what `motionDiags` reports for the elements that the walk
    visits. -/
def SameMotion (f : Directive → Directive) (vs : List FragVisit) : Prop :=
  ∀ v ∈ vs, ∀ e, Node.element e ∈ v.nodes →
    motionDiags v.kind (mapElement f e) = motionDiags v.kind e

/-- A rewriting that keeps the kinds changes nothing in `motionDiags`. -/
theorem sameMotion_of_kind (hk : KeepsName ρ f) (h : ∀ k, ρ k = k) (vs : List FragVisit) :
    SameMotion f vs := by
  intro v _ e _
  have hc : ∀ (k : DirectiveKind) (l : List Directive),
      ((l.map (mapD f)).filter (·.kind == k)).length = (l.filter (·.kind == k)).length := by
    intro k l
    rw [List.filter_map, List.length_map]
    congr 2
    funext d
    simp only [Function.comp, mapD]
    split
    · rename_i hd; rw [hk.kind d hd, h]
    · rfl
  unfold motionDiags
  rw [attributes_map, span_map, show isRegularLike (mapElement f e) = isRegularLike e by cases e; rfl,
    dirs_map (f := f) (fun a => by
      cases a with
      | directive d => simp only [mapItem, mapD, Option.map_some]
      | _ => rfl)]
  simp only [hc]

theorem elementDiags_map (hk : KeepsElement ρ f) (x : Ctx) (v : FragVisit) (ign : List String)
    (e : Element) (hm : motionDiags v.kind (mapElement f e) = motionDiags v.kind e) :
    (mapCtx f x).elementDiags (mapVisit f v) ign (mapElement f e) =
      x.elementDiags v ign e := by
  unfold elementDiags
  dsimp only
  conv => lhs; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 2; change motionDiags v.kind (mapElement f e)
  conv => rhs; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 2; change motionDiags v.kind e
  rw [hm]
  rw [legacyElementDiags_map hk, directiveDiags_map hk, isTitleElement_map' , attributes_map,
    children_map, form_map, name_map, span_map, visitKind_map, isRegularLike_map,
    isComponentLike_map, thisAttribute_map]
  rw [filterMap_inv (f := f) (β := Attribute) (item_inv (fun _ _ => rfl)),
    dirs_map (f := f) (fun a => by
      cases a with
      | directive d => simp only [mapItem, mapD, Option.map_some]
      | _ => rfl)]
  simp only [isEmpty_nodes, isEmpty_attrs, bindNamed_dirs hk.toKeepsName]
  rw [snippets_map (f := f) (fun n => by cases n <;> rfl)]
  repeat rw [any_inv (f := f)]
  repeat rw [filterMap_dirs (f := f)]
  repeat rw [flatMap_dirs (f := f)]
  repeat rw [filterMap_inv (f := f)]
  repeat rw [filterMap_snippets (f := f)]
  repeat rw [any_snippets (f := f)]
  repeat rw [any_nodes' (f := f)]
  repeat rw [all_nodes' (f := f)]
  rfl
  all_goals first
    | exact item_inv (fun _ _ => rfl)
    | (intro b; cases b; rfl; done)
    | (intro n
       cases n with
       | snippetBlock b => cases b; rfl
       | _ => rfl)
    | (intro d hd; simp only [hk.ne d hd (k' := .on) (by decide) (by decide),
        motion_ne hd (k' := .on) (by decide), Bool.false_eq_true, ↓reduceIte]; done)
    | (intro d hd; simp only [hk.ne d hd (k' := .style) (by decide) (by decide),
        motion_ne hd (k' := .style) (by decide), Bool.false_and, Bool.false_eq_true, ↓reduceIte]; done)
    | (intro d hd
       have hs := hk.span d hd
       rcases hk.motionOrUse d hd with ((h | h | h) | h) | h <;>
         rcases hd with (hd | hd | hd) | hd <;> simp only [h, hd, hs])

theorem nodeIgnores_map (x : Ctx) (v : FragVisit) (i : Nat) :
    (mapCtx f x).nodeIgnores (mapVisit f v) i = x.nodeIgnores v i := by
  have h1 : ∀ l : List Node,
      (l.map (mapNode f)).takeWhile (fun | .comment _ | .text _ => true | _ => false) =
      (l.takeWhile (fun | .comment _ | .text _ => true | _ => false)).map (mapNode f) := by
    intro l
    induction l with
    | nil => rfl
    | cons n l ih => cases n <;> simp only [List.map_cons, mapNode, List.takeWhile_cons, ih] <;> rfl
  have h2 : ∀ l : List Node, (l.map (mapNode f)).filterMap
      (fun | .comment cm => if isIgnoreComment cm.data then some cm.data else none | _ => none) =
      l.filterMap
      (fun | .comment cm => if isIgnoreComment cm.data then some cm.data else none | _ => none) := by
    intro l
    rw [List.filterMap_map]
    congr 1
    funext n
    cases n <;> rfl
  have h : (((mapVisit f v).nodes.take i).reverse.takeWhile
        (fun | .comment _ | .text _ => true | _ => false)).filterMap
      (fun | .comment cm => if isIgnoreComment cm.data then some cm.data else none | _ => none) =
      ((v.nodes.take i).reverse.takeWhile
        (fun | .comment _ | .text _ => true | _ => false)).filterMap
      (fun | .comment cm => if isIgnoreComment cm.data then some cm.data else none | _ => none) := by
    simp only [mapVisit, mapNodes_eq, ← List.map_take, ← List.map_reverse, h1, h2]
  exact congrArg (fun l => (v.ignores ++ l).flatMap (ignoreCodes x.runes)) h

theorem fragmentDiags_map (hk : KeepsElement ρ f) (x : Ctx) (v : FragVisit)
    (hm : ∀ e, Node.element e ∈ v.nodes →
      motionDiags v.kind (mapElement f e) = motionDiags v.kind e) :
    (mapCtx f x).fragmentDiags (mapVisit f v) = x.fragmentDiags v := by
  unfold fragmentDiags
  show _ ++ _ = _ ++ _
  refine congr (congrArg HAppend.hAppend ?_) ?_
  · have hz : (mapVisit f v).nodes.zipIdx = v.nodes.zipIdx.map (fun p => (mapNode f p.1, p.2)) := by
      simp only [mapVisit, mapNodes_eq, List.zipIdx_map]
      rfl
    rw [hz, List.flatMap_map]
    refine flatMap_congr' _ (fun p hp => ?_)
    obtain ⟨n, i⟩ := p
    have hn : n ∈ v.nodes := (List.mem_zipIdx' hp).2 ▸ List.getElem_mem _
    dsimp only
    rw [nodeIgnores_map]
    cases n with
    | element e => exact elementDiags_map hk x v _ e (hm e hn)
    | ifBlock b =>
      obtain ⟨bs, alt, sp⟩ := b
      simp only [mapNode, mapIf, mapBranches_eq, List.any_map]
      have hb : (fun br : IfBranch => (mapCtx f x).spaceAfterBrace br.span) ∘ mapBranch f =
          fun br => x.spaceAfterBrace br.span := by
        funext br; cases br; rfl
      rw [hb]
      rfl
    | awaitBlock b =>
      obtain ⟨expr, pending, th, ca, sp⟩ := b
      rcases th with _ | ⟨_, _, _, _⟩ <;> rcases ca with _ | ⟨_, _, _, _⟩ <;> rfl
    | keyBlock b => cases b; rfl
    | eachBlock b => cases b; rfl
    | snippetBlock b => cases b; rfl
    | _ => rfl
  · simp only [mapVisit, mapNodes_eq]
    rcases v with ⟨k, ns, env, anc, ign⟩
    rcases ns with _ | ⟨n, _ | ⟨m, ns⟩⟩
    · rfl
    · cases k.isClause <;> cases n <;> rfl
    · cases k.isClause <;> cases n <;> simp only [List.map_cons] <;> rfl

theorem checkComponentWide_map (hk : KeepsElement ρ f) (x : Ctx) :
    (mapCtx f x).checkComponentWide = x.checkComponentWide := by
  have hd : ∀ (p : Element → Bool) (c : Code) (l : List Element),
      (∀ e, p (mapElement f e) = p e) →
      (((l.map (mapElement f)).filter p).drop 1).map (fun e => diag c e.span) =
        ((l.filter p).drop 1).map (fun e => diag c e.span) := by
    intro p c l h
    have hp : p ∘ mapElement f = p := funext h
    rw [List.filter_map, hp, ← List.map_drop, List.map_map]
    congr 1
    funext e
    simp only [Function.comp, span_map]
  have hf : ∀ (k : SpecialKind) (c : Code) (l : List Element),
      (((l.map (mapElement f)).filter (fun e => e.form == .special k)).drop 1).map
        (fun e => diag c e.span) =
      ((l.filter (fun e => e.form == .special k)).drop 1).map (fun e => diag c e.span) :=
    fun k c l => hd _ c l (fun e => by rw [form_map])
  have hr : isRegularLike ∘ mapElement f = isRegularLike := funext isRegularLike_map
  have ho : (fun e : Element => e.form == .options) ∘ mapElement f =
      (fun e : Element => e.form == .options) := by funext e; simp only [Function.comp, form_map]
  have hs : ∀ (c : Code) (l : List Element),
      ((l.map (mapElement f)).drop 1).map (fun e => diag c e.span) =
        (l.drop 1).map (fun e => diag c e.span) := by
    intro c l
    rw [← List.map_drop, List.map_map]
    congr 1
    funext e
    simp only [Function.comp, span_map]
  have hc : ∀ (l : List Element),
      (l.map (mapElement f)).filterMap (fun e => if e.children.isEmpty then none else
        some (diag .svelte_meta_invalid_content e.span)) =
      l.filterMap (fun e => if e.children.isEmpty then none else
        some (diag .svelte_meta_invalid_content e.span)) := by
    intro l
    rw [List.filterMap_map]
    congr 1
    funext e
    simp only [Function.comp, span_map, children_map, isEmpty_nodes]
  unfold checkComponentWide mapCtx mapMotion
  dsimp only
  rw [elements_visits (f := f) (fun n => by cases n <;> rfl)]
  simp only [hf, hc]
  simp only [List.filter_map, hr, ho, ← List.map_append, hs]
  rw [options_any (f := f) (item_inv (fun _ _ => rfl))]
  rw [options_filterMap (f := f) (item_inv (fun d hd => by simp only [hk.ne d hd (k' := .on) (by decide) (by decide), hk.span d hd]))]

theorem checkTemplate_map (hk : KeepsElement ρ f) (x : Ctx) (hm : SameMotion f x.visits) :
    (mapCtx f x).checkTemplate = x.checkTemplate := by
  unfold checkTemplate
  rw [checkComponentWide_map hk]
  refine congrArg (· ++ _) ?_
  exact (List.flatMap_map ..).trans
    (flatMap_congr' x.visits (fun v hv => fragmentDiags_map hk x v (hm v hv)))

theorem checkLegacy_map (hk : KeepsCheck ρ f) (x : Ctx) :
    (mapCtx f x).checkLegacy = x.checkLegacy := by
  unfold checkLegacy
  rw [show (mapCtx f x).reactiveEdges = x.reactiveEdges from rfl,
    show (mapCtx f x).runes = x.runes from rfl,
    show (mapCtx f x).reactiveStatements = x.reactiveStatements from rfl,
    show (mapCtx f x).stmtRefs = x.stmtRefs from rfl,
    show (mapCtx f x).instItems = x.instItems from rfl,
    show (mapCtx f x).modItems = x.modItems from rfl,
    show (mapCtx f x).refs = x.refs from rfl,
    show (mapCtx f x).frags = x.frags from rfl,
    show (mapCtx f x).st = x.st from rfl,
    show declaredInstanceBindings (mapCtx f x).c = declaredInstanceBindings x.c from rfl]
  rw [isCustomElement_map]
  rw [filterMap_visits (f := f) (fun n => by cases n <;> rfl)]
  simp only [reassigned_map hk]
  rw [show ∀ {g : FragVisit → Bool}, (∀ v, g (mapVisit f v) = g v) →
      (mapCtx f x).visits.any g = x.visits.any g from fun h => by
        simp only [mapCtx, List.any_map]; congr 1; funext v; exact h v]
  · intro v
    refine any_nodes' (fun n => ?_) v.nodes
    cases n with
    | element e => exact isSlotElement_map _ e
    | _ => rfl

theorem base_map (hk : KeepsCheck ρ f) (x : Ctx) (hm : SameMotion f x.visits) : (mapCtx f x).base = x.base := by
  unfold base
  rw [checkDuplicates_map, checkStores_map, checkDollarSnippets_map, checkImportsExports_map hk,
    checkMode_map hk, checkBinds_map hk, checkAwait_map hk, checkRunes_map, checkProps_map,
    checkTemplate_map hk.toKeepsElement x hm, checkScriptWarnings_map, checkNonReactive_map hk, checkLegacy_map hk,
    checkAttributeDuplicates_map hk.toKeepsName,
    checkOptionsElement_map hk.toKeepsElement]
  rfl

theorem withRef_map (x : Ctx) (r : RefOcc) :
    (mapCtx f x).withRef r = mapCtx f (x.withRef r) := by
  have h : (mapCtx f x).modeWith r = x.modeWith r := by
    unfold modeWith
    simp only [mapCtx, effectiveRunes_map, isFreeRune_map]
  simp only [withRef, h]
  rfl

theorem checkClassNames_map (hk : KeepsCheck ρ f) (x : Ctx) (hm : SameMotion f x.visits) :
    (mapCtx f x).checkClassNames = x.checkClassNames := by
  unfold checkClassNames
  refine congrArg (List.flatMap · x.classRefs) (funext fun r => ?_)
  rw [withRef_map]
  exact congrArg (classNameDiags · r) (base_map hk _ hm)

theorem nodeSpan_map (n : Node) : nodeSpan (mapNode f n) = nodeSpan n := by
  cases n with
  | element e => cases e; rfl
  | ifBlock e => cases e; rfl
  | eachBlock e => cases e; rfl
  | awaitBlock e => cases e; rfl
  | keyBlock e => cases e; rfl
  | snippetBlock e => cases e; rfl
  | _ => rfl

theorem scriptIgnoreComment_map (c : Component) (s : Script) :
    scriptIgnoreComment (mapMotion f c) s = scriptIgnoreComment c s := by
  have hn : (mapMotion f c).fragment ++ (mapMotion f c).options.map Node.element =
      (c.fragment ++ c.options.map Node.element).map (mapNode f) := by
    simp only [mapMotion, mapNodes_eq, List.map_append, List.map_map]
    rfl
  have hp : (fun n => decide ((nodeSpan n).stop ≤ s.span.start)) ∘ mapNode f =
      fun n => decide ((nodeSpan n).stop ≤ s.span.start) := by
    funext n; simp only [Function.comp, nodeSpan_map]
  have hm : ∀ l : List Node, (l.map (mapNode f)).mergeSort
      (fun a b => decide ((nodeSpan a).start ≤ (nodeSpan b).start)) =
      (l.mergeSort (fun a b => decide ((nodeSpan a).start ≤ (nodeSpan b).start))).map
        (mapNode f) := by
    intro l
    refine (List.map_mergeSort ?_).symm
    intro a _ b _
    simp only [nodeSpan_map]
  have hb : ∀ l : List Node, scriptIgnoreComment.back (l.map (mapNode f)) =
      scriptIgnoreComment.back l := by
    intro l
    induction l with
    | nil => rfl
    | cons n l ih =>
      cases n <;> simp only [List.map_cons, mapNode, scriptIgnoreComment.back, ih]
  unfold scriptIgnoreComment
  rw [hn, List.filter_map, hp, hm]
  dsimp only
  rw [List.getLast?_map, ← List.map_reverse, hb]
  cases (((c.fragment ++ c.options.map Node.element).filter
    (fun n => decide ((nodeSpan n).stop ≤ s.span.start))).mergeSort
    (fun a b => decide ((nodeSpan a).start ≤ (nodeSpan b).start))).getLast? with
  | none => rfl
  | some n => simp only [Option.map_some, nodeSpan_map]

theorem suppressed_role (x : Ctx) (d : Diagnostic) :
    (roleCtx ρ x).suppressed d = x.suppressed d := rfl

theorem suppressed_map (x : Ctx) (d : Diagnostic) :
    (mapCtx f x).suppressed d = x.suppressed d := by
  unfold suppressed scriptIgnoreCodes
  simp only [mapCtx, scriptIgnoreComment_map]
  rfl

/-- **`check` is the same for a component and for the component with its motion directives rewritten
    by a function that keeps what `KeepsCheck` names and does not change what the rules that count
    these directives report** (sec-transition-directive, sec-animate-directive,
    sec-diagnostic-codes): the same errors and warnings, at the same positions, in the same
    order. -/
theorem check_mapMotion (hk : KeepsCheck ρ f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hm : SameMotion f (fragVisits st c)) :
    check syn st o (mapMotion f c) = check syn st o c := by
  unfold check
  rw [mkCtx_map hk]
  dsimp only
  rw [base_role hk.kindMap, checkClassNames_role hk.kindMap, base_map hk _ hm, checkClassNames_map hk _ hm]
  refine congrArg (List.filter · _) (funext fun d => ?_)
  rw [suppressed_role, suppressed_map]

end

end SvelteStatic.Pkg13Transitions02
