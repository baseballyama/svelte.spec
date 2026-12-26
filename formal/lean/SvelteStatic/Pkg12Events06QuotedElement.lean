/-
  Annex D.3 (SvelteStatic), work package 12-events-06: the rules of the template for a component
  whose attributes with an `on` name are rewritten, and `check_mapOn`.
-/
import SvelteStatic.Pkg12Events06QuotedCheck

namespace SvelteStatic.Pkg12Events06.Quoted

open SvelteCore Ctx

section
variable {f : Attribute → Attribute}

theorem mapA_inv {β : Type} {g : Attribute → β} (h : ∀ a, onName a = true → g (f a) = g a)
    (a : Attribute) : g (mapA f a) = g a := by
  unfold mapA
  split
  · rename_i ha; exact h a ha
  · rfl

theorem mapA_name (hk : Keeps f) (a : Attribute) : (mapA f a).name = a.name :=
  mapA_inv (g := (·.name)) hk.name a

theorem attrs_map {g : AttrItem → Option Attribute}
    (h : ∀ a, g (mapItem f a) = (g a).map (mapA f)) (l : List AttrItem) :
    (l.map (mapItem f)).filterMap g = (l.filterMap g).map (mapA f) := by
  rw [List.filterMap_map, List.map_filterMap]; congr 1; funext a; exact h a

theorem flatMap_attrs {β : Type} {g : Attribute → List β}
    (h : ∀ a, onName a = true → g (f a) = g a) (l : List Attribute) :
    (l.map (mapA f)).flatMap g = l.flatMap g := by
  rw [List.flatMap_map]; congr 1; funext a; exact mapA_inv h a

theorem any_attrs {g : Attribute → Bool}
    (h : ∀ a, onName a = true → g (f a) = g a) (l : List Attribute) :
    (l.map (mapA f)).any g = l.any g := by
  rw [List.any_map]; congr 1; funext a; exact mapA_inv h a

theorem anyName_attrs (hk : Keeps f) (l : List Attribute) (n : String) :
    (l.map (mapA f)).any (fun a => a.name == n) = l.any (fun a => a.name == n) :=
  any_attrs (fun a h => by simp only [hk.name a h]) l

theorem isEvent_map (hk : Keeps f) (a : Attribute) (h : onName a = true) :
    isEventAttribute (f a) = isEventAttribute a := by
  simp only [isEventAttribute, hk.name a h, hk.single a h]

/-- An attribute with a name that does not start with `on` is found in both lists, unchanged. -/
theorem find_attrs (hk : Keeps f) {n : String} (hn : n.toList.take 2 ≠ ['o', 'n'])
    (l : List Attribute) :
    (l.map (mapA f)).find? (·.name == n) = l.find? (·.name == n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons, mapA_name hk, ih]
    cases h : a.name == n with
    | false => rfl
    | true =>
      have : onName a = false := by
        rw [beq_iff_eq] at h
        subst h
        cases ho : onName a with
        | false => rfl
        | true => have := on_ne ho hn; simp at this
      simp [mapA, this]

theorem isEmpty_attrs (l : List AttrItem) : (l.map (mapItem f)).isEmpty = l.isEmpty := by
  cases l <;> rfl

theorem attrValueOf_map (hk : Keeps f) (l : List AttrItem) {n : String}
    (hn : n.toList.take 2 ≠ ['o', 'n']) :
    attrValueOf (l.map (mapItem f)) n = attrValueOf l n :=
  findSome_inv (f := f) (item_inv (fun a h => by
    simp only [hk.name a h, on_ne h hn, Bool.false_eq_true, ite_false])) l

theorem slotValue_map (hk : Keeps f) (l : List AttrItem) :
    attrValueOf (l.map (mapItem f)) "slot" = attrValueOf l "slot" := attrValueOf_map hk l (by decide)

theorem nameValue_map (hk : Keeps f) (l : List AttrItem) :
    attrValueOf (l.map (mapItem f)) "name" = attrValueOf l "name" := attrValueOf_map hk l (by decide)

theorem thisValue_map (hk : Keeps f) (l : List AttrItem) :
    attrValueOf (l.map (mapItem f)) "this" = attrValueOf l "this" := attrValueOf_map hk l (by decide)

theorem isSlotElement_map (anc : List Anc) (e : Element) :
    isSlotElement anc (mapElement f e) = isSlotElement anc e := by cases e; rfl

theorem childSlotText_map (hk : Keeps f) (anc : List Anc) (n : Node) :
    childSlotText anc (mapNode f n) = childSlotText anc n := by
  cases n with
  | element e =>
    simp only [mapNode, childSlotText, isSlotElement_map, attributes_map, slotValue_map hk]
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

theorem isCustomElement_map (hk : Keeps f) (x : Ctx) : (mapCtx f x).isCustomElement = x.isCustomElement := by
  unfold isCustomElement mapCtx mapOn
  dsimp only
  rw [options_any (f := f) (item_inv (fun a h => by
    simp only [hk.name a h, on_ne h (n := "customElement") (by decide), Bool.false_and]))]

theorem directiveDiags_map (e : Element) :
    directiveDiags (mapElement f e) = directiveDiags e := by
  cases e
  exact flatMap_inv (f := f) (item_inv (fun _ _ => rfl)) _

theorem legacyElementDiags_map (hk : Keeps f) (x : Ctx) (v : FragVisit) (ign : List String)
    (e : Element) : (mapCtx f x).legacyElementDiags (mapVisit f v) ign (mapElement f e) =
      x.legacyElementDiags v ign e := by
  unfold legacyElementDiags
  rw [isCustomElement_map hk, isSlotElement_map', attributes_map, children_map, form_map, name_map,
    span_map, visitAncestors_map, visitKind_map, attrNames_map hk]
  simp only [slotValue_map hk, nameValue_map hk, thisValue_map hk]
  rw [filterMap_nodes (f := f) (childSlotText_map hk _)]
  repeat rw [any_inv (f := f)]
  repeat rw [any_nodes (f := f)]
  rfl
  all_goals first
    | exact item_inv (fun _ _ => rfl)
    | (intro n
       cases n with
       | element ch =>
         simp only [mapNode, form_map, isSlotElement_map, attributes_map, slotValue_map hk] <;> rfl
       | snippetBlock b => cases b; rfl
       | _ => rfl)

theorem isRegularLike_map (e : Element) : isRegularLike (mapElement f e) = isRegularLike e := by
  cases e; rfl

theorem isComponentLike_map (e : Element) :
    isComponentLike (mapElement f e) = isComponentLike e := by cases e; rfl

theorem thisAttribute_map (hk : Keeps f) (e : Element) :
    thisAttribute? (mapElement f e) = thisAttribute? e := by
  unfold thisAttribute?
  rw [form_map, attributes_map, attrs_map (f := f) (fun a => by cases a <;> rfl),
    find_attrs hk (by decide)]

theorem elementDiags_map (hk : Keeps f) (x : Ctx) (v : FragVisit) (ign : List String)
    (e : Element) : (mapCtx f x).elementDiags (mapVisit f v) ign (mapElement f e) =
      x.elementDiags v ign e := by
  unfold elementDiags
  rw [legacyElementDiags_map hk, directiveDiags_map, isTitleElement_map' , attributes_map,
    children_map, form_map, name_map, span_map, visitKind_map, isRegularLike_map,
    isComponentLike_map, thisAttribute_map hk]
  rw [attrs_map (f := f) (fun a => by cases a <;> rfl),
    filterMap_inv (f := f) (β := Directive) (item_inv (fun _ _ => rfl))]
  simp only [isEmpty_nodes, isEmpty_attrs, find_attrs hk (show "this".toList.take 2 ≠ ['o', 'n'] by decide), anyName_attrs hk]
  rw [snippets_map (f := f) (fun n => by cases n <;> rfl)]
  repeat rw [any_inv (f := f)]
  repeat rw [flatMap_attrs (f := f)]
  repeat rw [any_attrs (f := f)]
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
    | (intro a h; simp only [hk.name a h, hk.single a h]; done)
    | exact item_inv (fun a h => by simp only [isEvent_map hk a h, hk.name a h])
    | (intro a h
       have hs := hk.several a h
       simp only [hk.name a h, hk.single a h, hk.span a h, isEvent_map hk a h]
       generalize (f a).value = w at hs ⊢
       generalize a.value.singleExpression? = ex
       generalize a.value = w' at hs ⊢
       rcases w with _ | _ | ⟨_ | _ | _, cs⟩ <;> rcases w' with _ | _ | ⟨_ | _ | _, cs'⟩ <;>
         first
         | rfl
         | (simp only [severalUnquoted] at hs; simp only [hs])
         | (simp only [severalUnquoted] at hs; simp only [← hs]))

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

theorem fragmentDiags_map (hk : Keeps f) (x : Ctx) (v : FragVisit) :
    (mapCtx f x).fragmentDiags (mapVisit f v) = x.fragmentDiags v := by
  unfold fragmentDiags
  show _ ++ _ = _ ++ _
  refine congr (congrArg HAppend.hAppend ?_) ?_
  · have hz : (mapVisit f v).nodes.zipIdx = v.nodes.zipIdx.map (fun p => (mapNode f p.1, p.2)) := by
      simp only [mapVisit, mapNodes_eq, List.zipIdx_map]
      rfl
    rw [hz, List.flatMap_map]
    congr 1
    funext p
    obtain ⟨n, i⟩ := p
    dsimp only
    rw [nodeIgnores_map]
    cases n with
    | element e => exact elementDiags_map hk x v _ e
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

theorem checkComponentWide_map (hk : Keeps f) (x : Ctx) :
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
  unfold checkComponentWide mapCtx mapOn
  dsimp only
  rw [elements_visits (f := f) (fun n => by cases n <;> rfl)]
  simp only [hf, hc]
  simp only [List.filter_map, hr, ho, ← List.map_append, hs]
  rw [options_any (f := f) (item_inv (fun a h => by simp only [isEvent_map hk a h]))]
  rw [options_filterMap (f := f) (item_inv (fun _ _ => rfl))]

theorem checkTemplate_map (hk : Keeps f) (x : Ctx) :
    (mapCtx f x).checkTemplate = x.checkTemplate := by
  unfold checkTemplate
  rw [checkComponentWide_map hk]
  exact congrArg (· ++ _) (flatMap_visits (fun v => fragmentDiags_map hk x v) x.visits)

theorem checkLegacy_map (hk : Keeps f) (x : Ctx) :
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
  rw [isCustomElement_map hk]
  rw [filterMap_visits (f := f) (fun n => by cases n <;> rfl)]
  simp only [reassigned_map]
  rw [show ∀ {g : FragVisit → Bool}, (∀ v, g (mapVisit f v) = g v) →
      (mapCtx f x).visits.any g = x.visits.any g from fun h => by
        simp only [mapCtx, List.any_map]; congr 1; funext v; exact h v]
  · intro v
    refine any_nodes' (fun n => ?_) v.nodes
    cases n with
    | element e => exact isSlotElement_map _ e
    | _ => rfl

theorem base_map (hk : Keeps f) (x : Ctx) : (mapCtx f x).base = x.base := by
  unfold base
  rw [checkDuplicates_map, checkStores_map hk, checkDollarSnippets_map hk, checkImportsExports_map hk,
    checkMode_map hk, checkBinds_map hk, checkAwait_map, checkRunes_map hk, checkProps_map,
    checkTemplate_map hk, checkScriptWarnings_map hk, checkNonReactive_map, checkLegacy_map hk,
    checkAttributeDuplicates_map hk,
    checkOptionsElement_map hk]
  rfl

theorem withRef_map (hk : Keeps f) (x : Ctx) (r : RefOcc) :
    (mapCtx f x).withRef r = mapCtx f (x.withRef r) := by
  have h : (mapCtx f x).modeWith r = x.modeWith r := by
    unfold modeWith
    simp only [mapCtx, effectiveRunes_map hk, isFreeRune_map]
  simp only [withRef, h]
  rfl

theorem checkClassNames_map (hk : Keeps f) (x : Ctx) :
    (mapCtx f x).checkClassNames = x.checkClassNames := by
  unfold checkClassNames
  refine congrArg (List.flatMap · x.classRefs) (funext fun r => ?_)
  rw [withRef_map hk]
  exact congrArg (classNameDiags · r) (base_map hk _)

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
    scriptIgnoreComment (mapOn f c) s = scriptIgnoreComment c s := by
  have hn : (mapOn f c).fragment ++ (mapOn f c).options.map Node.element =
      (c.fragment ++ c.options.map Node.element).map (mapNode f) := by
    simp only [mapOn, mapNodes_eq, List.map_append, List.map_map]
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

theorem suppressed_map (x : Ctx) (d : Diagnostic) :
    (mapCtx f x).suppressed d = x.suppressed d := by
  unfold suppressed scriptIgnoreCodes
  simp only [mapCtx, scriptIgnoreComment_map]
  rfl

/-- **`check` is the same for a component and for the component with its event attributes rewritten
    by a function that keeps what `Keeps` names** (sec-iseventattribute,
    sec-diagnostic-codes): the same errors and warnings, at the same positions, in the same
    order. -/
theorem check_mapOn (hk : Keeps f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : check syn st o (mapOn f c) = check syn st o c := by
  unfold check
  rw [mkCtx_map hk]
  dsimp only
  rw [base_map hk, checkClassNames_map hk]
  refine congrArg (List.filter · _) (funext fun d => ?_)
  rw [suppressed_map]

end

end SvelteStatic.Pkg12Events06.Quoted
