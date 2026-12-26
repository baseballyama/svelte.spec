/-
  Annex D.3 (SvelteStatic), work package 12-events-06: rewriting the attributes with an `on` name.

  `Component.mapOn f c` is the component `c` in which every attribute `a` whose name starts with
  `on`, of an element or of a component element, at any depth of the template, is `f a`; nothing
  else changes. event.attr.quoted is stated with it (Pkg12Events06Quoted.lean): it compares `check`
  on a component and on the component without the quotes. The method is that of
  Pkg11Bindings01Map.lean, for attributes in place of bind directives.
-/
import SvelteStatic.Pkg12Events06

namespace SvelteStatic.Pkg12Events06.Quoted

open SvelteCore

/-- Whether the name of an attribute starts with `on` (sec-iseventattribute). -/
def onName (a : Attribute) : Bool := a.name.startsWith "on"

/-- An attribute, rewritten if its name starts with `on`. -/
def mapA (f : Attribute → Attribute) (a : Attribute) : Attribute := if onName a = true then f a else a

/-- An item of a start tag with its attribute rewritten (sec-iseventattribute). -/
def mapItem (f : Attribute → Attribute) : AttrItem → AttrItem
  | .attribute a => .attribute (mapA f a)
  | a => a

mutual

/-- The nodes of a fragment with their event attributes rewritten. -/
def mapNodes (f : Attribute → Attribute) : List Node → List Node
  | [] => []
  | n :: ns => mapNode f n :: mapNodes f ns

/-- A node with its event attributes rewritten, at any depth. -/
def mapNode (f : Attribute → Attribute) : Node → Node
  | .element e => .element (mapElement f e)
  | .ifBlock b => .ifBlock (mapIf f b)
  | .eachBlock b => .eachBlock (mapEach f b)
  | .awaitBlock b => .awaitBlock (mapAwait f b)
  | .keyBlock b => .keyBlock (mapKey f b)
  | .snippetBlock b => .snippetBlock (mapSnippet f b)
  | n => n

/-- An element with its event attributes rewritten, and those of its content. -/
def mapElement (f : Attribute → Attribute) : Element → Element
  | ⟨form, name, nsp, attrs, children, ending, sp⟩ =>
    ⟨form, name, nsp, attrs.map (mapItem f), mapNodes f children, ending, sp⟩

/-- The branches and the else fragment of an if block. -/
def mapIf (f : Attribute → Attribute) : IfBlock → IfBlock
  | ⟨branches, alternate, sp⟩ => ⟨mapBranches f branches, mapOpt f alternate, sp⟩

/-- The branches of an if block. -/
def mapBranches (f : Attribute → Attribute) : List IfBranch → List IfBranch
  | [] => []
  | b :: bs => mapBranch f b :: mapBranches f bs

/-- A branch of an if block. -/
def mapBranch (f : Attribute → Attribute) : IfBranch → IfBranch
  | ⟨test, body, sp⟩ => ⟨test, mapNodes f body, sp⟩

/-- An optional fragment. -/
def mapOpt (f : Attribute → Attribute) : Option (List Node) → Option (List Node)
  | none => none
  | some ns => some (mapNodes f ns)

/-- An each block. -/
def mapEach (f : Attribute → Attribute) : EachBlock → EachBlock
  | ⟨expr, ctx, idx, key, body, fallback, sp⟩ => ⟨expr, ctx, idx, key, mapNodes f body, mapOpt f fallback, sp⟩

/-- An await block. -/
def mapAwait (f : Attribute → Attribute) : AwaitBlock → AwaitBlock
  | ⟨expr, pending, th, ca, sp⟩ => ⟨expr, mapOpt f pending, mapClause f th, mapClause f ca, sp⟩

/-- An optional clause of an await block. -/
def mapClause (f : Attribute → Attribute) : Option AwaitClause → Option AwaitClause
  | none => none
  | some ⟨pat, body, inOpen, sp⟩ => some ⟨pat, mapNodes f body, inOpen, sp⟩

/-- A key block. -/
def mapKey (f : Attribute → Attribute) : KeyBlock → KeyBlock
  | ⟨expr, body, sp⟩ => ⟨expr, mapNodes f body, sp⟩

/-- A snippet block. -/
def mapSnippet (f : Attribute → Attribute) : SnippetBlock → SnippetBlock
  | ⟨name, tps, params, body, sp⟩ => ⟨name, tps, params, mapNodes f body, sp⟩

end

/-- **The component with every event attribute `d` replaced by `f d`** (sec-iseventattribute):
    those of elements and of component elements, at any depth of the template, and those of the
    `<svelte:options>` elements. -/
def mapOn (f : Attribute → Attribute) (c : Component) : Component :=
  { c with options := c.options.map (mapElement f), fragment := mapNodes f c.fragment }

/-- A rewriting that keeps, of an attribute whose name starts with `on`, what the static semantics
    reads: its name, its positions, its handler expression, the expressions of its value and whether
    the value is an unquoted sequence. It does not speak about the quotes. -/
structure Keeps (f : Attribute → Attribute) : Prop where
  name : ∀ a, onName a = true → (f a).name = a.name
  nameSpan : ∀ a, onName a = true → (f a).nameSpan = a.nameSpan
  span : ∀ a, onName a = true → (f a).span = a.span
  single : ∀ a, onName a = true → (f a).value.singleExpression? = a.value.singleExpression?
  exprs : ∀ a, onName a = true → valueExprs (f a).value = valueExprs a.value
  several : ∀ a, onName a = true → severalUnquoted (f a).value = severalUnquoted a.value

/-- A name that starts with `on` is no name that does not. -/
theorem on_ne {a : Attribute} (h : onName a = true) {n : String} (hn : n.toList.take 2 ≠ ['o', 'n']) :
    (a.name == n) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  obtain ⟨t, ht⟩ := (onName_iff _).mp h
  unfold OnName at ht
  rw [ht] at hn
  exact hn rfl

/-! ## What the walk of the template reads -/

section
variable {f : Attribute → Attribute}

theorem mapNodes_eq (ns : List Node) : mapNodes f ns = ns.map (mapNode f) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [mapNodes, ih]

theorem mapBranches_eq (bs : List IfBranch) : mapBranches f bs = bs.map (mapBranch f) := by
  induction bs with
  | nil => rfl
  | cons n ns ih => simp [mapBranches, ih]

theorem mapOpt_eq (o : Option (List Node)) : mapOpt f o = o.map (List.map (mapNode f)) := by
  cases o <;> simp [mapOpt, mapNodes_eq]

/-- `g` gives an item of a start tag and its rewriting the same result. -/
def ItemInv {β : Type} (f : Attribute → Attribute) (g : AttrItem → β) : Prop :=
  ∀ a, g (mapItem f a) = g a

theorem filterMap_inv {β : Type} {g : AttrItem → Option β} (h : ItemInv f g) (l : List AttrItem) :
    (l.map (mapItem f)).filterMap g = l.filterMap g := by
  rw [List.filterMap_map]; congr 1; funext a; exact h a

theorem flatMap_inv {β : Type} {g : AttrItem → List β} (h : ItemInv f g) (l : List AttrItem) :
    (l.map (mapItem f)).flatMap g = l.flatMap g := by
  rw [List.flatMap_map]; congr 1; funext a; exact h a

theorem any_inv {g : AttrItem → Bool} (h : ItemInv f g) (l : List AttrItem) :
    (l.map (mapItem f)).any g = l.any g := by
  rw [List.any_map]; congr 1; funext a; exact h a

theorem findSome_inv {β : Type} {g : AttrItem → Option β} (h : ItemInv f g) (l : List AttrItem) :
    (l.map (mapItem f)).findSome? g = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.findSome?_cons, h a, ih]

/-- To give an item and its rewriting the same result, a function has to give an attribute whose
    name starts with `on` and its rewriting the same result. -/
theorem item_inv {β : Type} {g : AttrItem → β}
    (h : ∀ a, onName a = true → g (.attribute (f a)) = g (.attribute a)) : ItemInv f g := by
  intro a
  cases a with
  | «attribute» a =>
    simp only [mapItem, mapA]
    split
    · rename_i ha
      exact h a ha
    · rfl
  | _ => rfl

theorem letBindings_map (st : JsStatic) (s : ScopeKind) (l : List AttrItem) :
    letBindings st s (l.map (mapItem f)) = letBindings st s l :=
  by unfold letBindings; exact flatMap_inv (f := f) (item_inv (fun _ _ => rfl)) l

theorem attrNames_map (hk : Keeps f) (l : List AttrItem) :
    attrNames (l.map (mapItem f)) = attrNames l := by
  unfold attrNames
  rw [filterMap_inv (item_inv (fun a h => by simp only [hk.name a h])) l,
    filterMap_inv (item_inv (fun a h => by
      simp only [hk.name a h, on_ne h (n := "slot") (by decide), Bool.false_and])) l]

theorem hasSlotAttr_map (hk : Keeps f) (l : List AttrItem) :
    hasSlotAttr (l.map (mapItem f)) = hasSlotAttr l :=
  any_inv (item_inv (fun a h => by simp only [hk.name a h])) l

theorem nodeDecls_map (st : JsStatic) (s : ScopeKind) (n : Node) :
    nodeDecls st s (mapNode f n) = nodeDecls st s n := by
  cases n with
  | snippetBlock b => cases b; rfl
  | _ => rfl

theorem fragDecls_map (st : JsStatic) (s : ScopeKind) (ns : List Node) :
    fragDecls st s (mapNodes f ns) = fragDecls st s ns := by
  rw [mapNodes_eq]; unfold fragDecls; rw [List.flatMap_map]
  congr 1; funext n; exact nodeDecls_map st s n

theorem nodeSignificant_map (n : Node) : nodeSignificant (mapNode f n) = nodeSignificant n := by
  cases n <;> rfl

theorem significant_length (ns : List Node) :
    ((mapNodes f ns).filter nodeSignificant).length = (ns.filter nodeSignificant).length := by
  rw [mapNodes_eq, List.filter_map, List.length_map]
  congr 2; funext n; exact nodeSignificant_map n

/-- A fragment of the walk with its nodes rewritten. -/
def mapVisit (f : Attribute → Attribute) (v : FragVisit) : FragVisit :=
  { v with nodes := mapNodes f v.nodes }

theorem plainFrame_map (st : JsStatic) (k : ScopeKind) (ex : List Binding) (ns : List Node) :
    plainFrame st k ex (mapNodes f ns) = plainFrame st k ex ns := by
  simp only [plainFrame, fragDecls_map]

theorem contentFrame_map (st : JsStatic) (form : ElementForm)
    (l : List AttrItem) (ns : List Node) :
    contentFrame st form (l.map (mapItem f)) (mapNodes f ns) = contentFrame st form l ns := by
  simp only [contentFrame, letBindings_map, plainFrame_map, fragDecls_map]

theorem eachFrame_map (st : JsStatic) (b : EachBlock) : eachFrame st (mapEach f b) = eachFrame st b := by
  obtain ⟨expr, ctx, idx, key, body, fb, sp⟩ := b
  simp only [mapEach, eachFrame, fragDecls_map]

theorem snippetFrame_map (st : JsStatic) (b : SnippetBlock) :
    snippetFrame st (mapSnippet f b) = snippetFrame st b := by
  obtain ⟨name, tps, params, body, sp⟩ := b
  simp only [mapSnippet, snippetFrame, fragDecls_map]

theorem awaitFrame_map (st : JsStatic) (fm : BindingForm) (pat : Option Js) (body : List Node)
    (io : Bool) (sp : Span) :
    awaitFrame st fm ⟨pat, mapNodes f body, io, sp⟩ = awaitFrame st fm ⟨pat, body, io, sp⟩ := by
  simp only [awaitFrame, fragDecls_map]

theorem visitNodes_cons_map (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String)
    (n : Node) (ns ms : List Node)
    (h1 : ∀ ign, visitNode st env anc ign (mapNode f n) = (visitNode st env anc ign n).map (mapVisit f))
    (h2 : ∀ pend, visitNodes st env anc ign pend ms = (visitNodes st env anc ign pend ns).map (mapVisit f)) :
    visitNodes st env anc ign pend (mapNode f n :: ms) =
      (visitNodes st env anc ign pend (n :: ns)).map (mapVisit f) := by
  cases n with
  | text _ | comment _ => simp only [mapNode, visitNodes, h2]
  | _ =>
    simp only [mapNode] at h1 ⊢
    simp only [visitNodes, List.map_append, h2]
    exact congrArg (· ++ _) (h1 _)

mutual

theorem visitNodes_map (hk : Keeps f) (st : JsStatic) : ∀ (ns : List Node) (env : Env)
    (anc : List Anc) (ign pend : List String), visitNodes st env anc ign pend (mapNodes f ns) =
      (visitNodes st env anc ign pend ns).map (mapVisit f)
  | [], _, _, _, _ => by simp [mapNodes, visitNodes]
  | n :: ns, env, anc, ign, pend => by
    rw [mapNodes]
    exact visitNodes_cons_map st env anc ign pend n ns _ (visitNode_map hk st n env anc)
      (visitNodes_map hk st ns env anc ign)

theorem visitNode_map (hk : Keeps f) (st : JsStatic) : ∀ (n : Node) (env : Env)
    (anc : List Anc) (ign : List String), visitNode st env anc ign (mapNode f n) =
      (visitNode st env anc ign n).map (mapVisit f)
  | .element ⟨form, name, nsp, attrs, children, ending, sp⟩, env, anc, ign => by
    simp only [mapNode, mapElement, visitNode, visitElement, contentFrame_map, attrNames_map hk,
      hasSlotAttr_map hk, List.map_cons, visitNodes_map hk st children]
    rfl
  | .ifBlock ⟨branches, alternate, sp⟩, env, anc, ign => by
    simp only [mapNode, mapIf, visitNode, visitIf, List.map_append,
      visitBranches_map hk st branches, visitElse_map hk st alternate]
  | .eachBlock ⟨expr, ctx, idx, key, body, fallback, sp⟩, env, anc, ign => by
    have he := eachFrame_map (f := f) st ⟨expr, ctx, idx, key, body, fallback, sp⟩
    simp only [mapEach] at he
    simp only [mapNode, mapEach, visitNode, visitEach, he, significant_length, List.map_append,
      List.map_cons, visitNodes_map hk st body, visitEachElse_map hk st fallback]
    rfl
  | .awaitBlock ⟨expr, pending, th, ca, sp⟩, env, anc, ign => by
    simp only [mapNode, mapAwait, visitNode, visitAwait, List.map_append,
      visitPending_map hk st pending, visitClause_map hk st th, visitClause_map hk st ca]
  | .keyBlock ⟨expr, body, sp⟩, env, anc, ign => by
    simp only [mapNode, mapKey, visitNode, visitKey, plainFrame_map, List.map_cons,
      visitNodes_map hk st body]
    rfl
  | .snippetBlock ⟨name, tps, params, body, sp⟩, env, anc, ign => by
    have he := snippetFrame_map (f := f) st ⟨name, tps, params, body, sp⟩
    simp only [mapSnippet] at he
    simp only [mapNode, mapSnippet, visitNode, visitSnippet, he, List.map_cons,
      visitNodes_map hk st body]
    rfl
  | .text _, _, _, _ | .comment _, _, _, _ | .expressionTag _, _, _, _ | .htmlTag _, _, _, _
  | .renderTag _, _, _, _ | .constTag _, _, _, _ | .debugTag _, _, _, _
  | .declarationTag _, _, _, _ => by simp [mapNode, visitNode]

theorem visitBranches_map (hk : Keeps f) (st : JsStatic) : ∀ (bs : List IfBranch) (env : Env)
    (anc : List Anc) (ign : List String), visitBranches st env anc ign (mapBranches f bs) =
      (visitBranches st env anc ign bs).map (mapVisit f)
  | [], _, _, _ => by simp [mapBranches, visitBranches]
  | ⟨test, body, sp⟩ :: bs, env, anc, ign => by
    simp only [mapBranches, mapBranch, visitBranches, visitBranch, plainFrame_map, List.map_append,
      List.map_cons, visitNodes_map hk st body, visitBranches_map hk st bs]
    rfl

theorem visitElse_map (hk : Keeps f) (st : JsStatic) : ∀ (o : Option (List Node)) (env : Env)
    (anc : List Anc) (ign : List String), visitElse st env anc ign (mapOpt f o) =
      (visitElse st env anc ign o).map (mapVisit f)
  | none, _, _, _ => by simp [mapOpt, visitElse]
  | some body, env, anc, ign => by
    simp only [mapOpt, visitElse, plainFrame_map, List.map_cons, visitNodes_map hk st body]
    rfl

theorem visitPending_map (hk : Keeps f) (st : JsStatic) : ∀ (o : Option (List Node)) (env : Env)
    (anc : List Anc) (ign : List String), visitPending st env anc ign (mapOpt f o) =
      (visitPending st env anc ign o).map (mapVisit f)
  | none, _, _, _ => by simp [mapOpt, visitPending]
  | some body, env, anc, ign => by
    simp only [mapOpt, visitPending, plainFrame_map, List.map_cons, visitNodes_map hk st body]
    rfl

theorem visitEachElse_map (hk : Keeps f) (st : JsStatic) : ∀ (o : Option (List Node)) (env : Env)
    (anc : List Anc) (ign : List String) (k : Bool) (n : Nat),
      visitEachElse st env anc ign k n (mapOpt f o) =
      (visitEachElse st env anc ign k n o).map (mapVisit f)
  | none, _, _, _, _, _ => by simp [mapOpt, visitEachElse]
  | some body, env, anc, ign, k, n => by
    simp only [mapOpt, visitEachElse, plainFrame_map, List.map_cons, visitNodes_map hk st body]
    rfl

theorem visitClause_map (hk : Keeps f) (st : JsStatic) : ∀ (o : Option AwaitClause) (env : Env)
    (anc : List Anc) (ign : List String) (fm : BindingForm) (k : FragKind),
      visitClause st env anc ign fm k (mapClause f o) =
      (visitClause st env anc ign fm k o).map (mapVisit f)
  | none, _, _, _, _, _ => by simp [mapClause, visitClause]
  | some ⟨pat, body, io, sp⟩, env, anc, ign, fm, k => by
    simp only [mapClause, visitClause, awaitFrame_map, List.map_cons, visitNodes_map hk st body]
    rfl

end

theorem topSnippetFrame_map (c : Component) : topSnippetFrame (mapOn f c) = topSnippetFrame c := by
  unfold topSnippetFrame mapOn
  simp only [mapNodes_eq, List.filterMap_map]
  congr 2
  funext n
  cases n with
  | snippetBlock b => cases b; rfl
  | _ => rfl

theorem instanceFrame_map (st : JsStatic) (c : Component) :
    instanceFrame st (mapOn f c) = instanceFrame st c := by
  have h : implicitBindings st (mapOn f c) = implicitBindings st c := by
    unfold implicitBindings
    rfl
  unfold instanceFrame
  rw [h]
  rfl

theorem rootEnv_map (st : JsStatic) (c : Component) : rootEnv st (mapOn f c) = rootEnv st c := by
  have h : rootFrame st (mapOn f c) = rootFrame st c := plainFrame_map st _ _ _
  unfold rootEnv
  rw [h, instanceFrame_map]
  rfl

/-- **The walk of the template commutes with the rewriting** (sec-fragments, sec-scope-tree): the
    fragments, with their scope chains, enclosing constructs and ignored codes, are the same, with
    rewritten nodes. -/
theorem fragVisits_map (hk : Keeps f) (st : JsStatic) (c : Component) :
    fragVisits st (mapOn f c) = (fragVisits st c).map (mapVisit f) := by
  unfold fragVisits
  simp only [rootEnv_map, List.map_cons]
  simp only [mapOn, visitNodes_map hk st]
  rfl
end

end SvelteStatic.Pkg12Events06.Quoted
