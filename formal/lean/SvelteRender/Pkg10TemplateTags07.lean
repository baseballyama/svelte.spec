/-
  Annex D.6, package 10-template-tags-07 (sec-annex-d-render-pkg-10-template-tags-07): the props that
  the content of a component element gives, for components, `svelte:component` and `svelte:self`, with
  `slot` attributes, the `preserveComments` option and attributes that a snippet prop replaces.

  * `componentSnippetProps` is ComponentSnippetProps (sec-componentsnippetprops) as a function on the
    abstract syntax of an element;
  * the lowering of the render model (`SvelteRender/UnifyLower.lean`) knows only components, drops
    comments and rejects `slot` attributes. `prepL` rewrites a template to what it knows;
  * `prep_origin`: every component element of a rewritten template is the rewriting of a component,
    `svelte:component` or `svelte:self` element of the template, at the same place.

  Requirements: snippet.props.named, snippet.props.children, snippet.props.children-whitespace,
  snippet.props.children-explicit, snippet.props.children-attribute, snippet.props.children-override,
  snippet.props.shadowing-dynamic. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components05Props

namespace SvelteRender.Pkg10TemplateTags07

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower
open SvelteRender.Rows (ChildFrag CompileRun)
open SvelteRender.Pkg15Components05 (blocksOf snippetNames At at_mono isPre IsChildWs HasAttr
  any_named_iff allWs_false_iff)

/-! ## Component elements and their content -/

/-- The elements to which sec-snippets-children-content applies: components, `svelte:component` and
    `svelte:self`. -/
def CompLike (e : Element) : Prop :=
  e.form = .component ∨ e.form = .special .component ∨ e.form = .special .self

instance (e : Element) : Decidable (CompLike e) := by unfold CompLike; infer_instance

/-- Whether an item of a start tag is `slot="default"` (sec-slot-attribute). -/
def isDefaultSlot : AttrItem → Bool
  | .attribute a => a.name == "slot" && match a.value with
    | .chunks _ [.text _ d _] => d == "default"
    | _ => false
  | _ => false

/-- Whether a direct child of a component element is passed to a legacy named slot
    (sec-snippets-children-content, sec-slot-attribute): it is an element with an attribute `slot`
    that does not name the default slot (`slot="default"` belongs to the content,
    sec-createcomponentprops step 5). -/
def namedSlot : Node → Bool
  | .element e => e.attributes.any (isAttrNamed "slot") && !e.attributes.any isDefaultSlot
  | _ => false

/-- Whether a direct child of a component element is in the list `children` of ComponentSnippetProps
    step 3 (sec-componentsnippetprops): `pw` says that white space is preserved for the content, `pc`
    is the `preserveComments` compile option. -/
def inChildren (pw pc : Bool) : Node → Bool
  | .snippetBlock _ => false
  | .comment _ => pc
  | .text t => pw || !t.data.toList.all isWs
  | nd => !namedSlot nd

/-- The nodes that the `children` snippet renders (sec-componentsnippetprops step 4.b): the content
    without the snippet props and the children for named slots. White space text and comments between
    the other nodes stay: CleanFragmentNodes treats them as in any fragment. -/
def contentNodes (ns : List Node) : List Node :=
  ns.filter fun nd => match nd with
    | .snippetBlock _ => false
    | nd => !namedSlot nd

/-- The value of a prop that the content gives (sec-componentsnippetprops): the snippet of a direct
    snippet block, or the snippet without parameters that renders the given nodes. -/
inductive Src where
  | block (b : SnippetBlock)
  | content (ns : List Node)

/-- **ComponentSnippetProps** (sec-componentsnippetprops), step by step. -/
def componentSnippetProps (pw pc : Bool) (e : Element) : List (String × Src) :=
  -- steps 1 and 2
  let props := (blocksOf e.children).map fun b => (b.name.name, Src.block b)
  -- step 3
  let children := e.children.filter (inChildren pw pc)
  -- step 4
  if !children.isEmpty && !e.attributes.any (isAttrNamed "children") then
    props.filter (fun p => p.1 != "children") ++ [("children", .content (contentNodes e.children))]
  -- step 5
  else props

/-! ## Rewriting the template for the lowering -/

/-- The items of the start tag that give props (sec-createcomponentprops steps 2 to 4): not the
    `this` of `svelte:component`, and not an attribute or `bind:` directive whose name a direct
    snippet block has, because the definition of the snippet comes later and replaces it
    (snippet.props.shadowing-dynamic). -/
def keptItems (e : Element) : List AttrItem :=
  e.attributes.filter fun it => match it with
    | .attribute a => !(decide (e.form = .special .component) && a.name == "this") &&
        !(snippetNames e.children).contains a.name
    | .directive d => !(d.kind == .bind && (snippetNames e.children).contains d.name)
    | _ => true

/-- A text without white space at its start and end (the spaces in `this={ C }`). -/
def trimmed (s : String) : String :=
  String.ofList (((s.toList.dropWhile isWs).reverse.dropWhile isWs).reverse)

/-- The component of a component element: for `svelte:component` the name in its `this` attribute,
    for `svelte:self` the component `cur` that contains it. -/
def compName (cur : String) (e : Element) : String :=
  match e.form with
  | .special .component => (e.attributes.findSome? fun it => match it with
      | .attribute a => if a.name == "this" then a.value.singleExpression?.map (trimmed ·.text)
        else none
      | _ => none).getD ""
  | .special .self => cur
  | _ => e.name

/-- The content that an attribute `children` and a snippet block `children` together keep from being a
    prop (snippet.props.shadowing-dynamic): the attribute keeps the content from being passed, and the
    snippet replaces the attribute. -/
def dropsContent (e : Element) : Bool :=
  e.attributes.any (isAttrNamed "children") && (snippetNames e.children).contains "children"

/-- A block that renders the given nodes and nothing else, with the span of the element. -/
def transparent (sp : Span) (ns : Option (List Node)) : Node :=
  .ifBlock { branches := [], alternate := ns, span := sp }

/-- What a direct child `nd` of a component element becomes, given its rewriting `nd'`: nothing if it
    is for a named slot or the content is dropped; a child with `slot="default"` is put in a
    transparent block, because the lowering rejects `slot` attributes there. -/
def place (drop : Bool) (nd nd' : Node) : List Node :=
  match nd with
  | .snippetBlock _ => [nd']
  | .element e =>
    if drop || namedSlot (.element e) then []
    else if e.attributes.any (isAttrNamed "slot") then [transparent e.span (some [nd'])]
    else [nd']
  | _ => if drop then [] else [nd']

section
variable (pc : Bool) (cur : String)

mutual
/-- Rewrite a node: a comment that `preserveComments` keeps is a node that renders nothing (the DOM of
    the model has no comments); `svelte:component` and `svelte:self` become the component that they
    render; the start tag and the content of a component element are those that give its props. -/
def prepN : Node → Node
  | .text t => .text t
  | .comment c => if pc then transparent c.span none else .comment c
  | .expressionTag t => .expressionTag t
  | .element ⟨form, name, nsp, attrs, kids, ending, sp⟩ =>
    if CompLike ⟨form, name, nsp, attrs, kids, ending, sp⟩ then
      .element ⟨.component, compName cur ⟨form, name, nsp, attrs, kids, ending, sp⟩, nsp,
        keptItems ⟨form, name, nsp, attrs, kids, ending, sp⟩,
        prepKids (dropsContent ⟨form, name, nsp, attrs, kids, ending, sp⟩) kids, ending, sp⟩
    else .element ⟨form, name, nsp, attrs, prepL kids, ending, sp⟩
  | .ifBlock ⟨brs, alt, sp⟩ => .ifBlock ⟨prepBrs brs, prepO alt, sp⟩
  | .eachBlock ⟨e, c, i, k, body, fb, sp⟩ => .eachBlock ⟨e, c, i, k, prepL body, prepO fb, sp⟩
  | .awaitBlock ⟨e, p, t, c, sp⟩ => .awaitBlock ⟨e, prepO p, prepC t, prepC c, sp⟩
  | .keyBlock ⟨e, body, sp⟩ => .keyBlock ⟨e, prepL body, sp⟩
  | .snippetBlock ⟨n, tp, ps, body, sp⟩ => .snippetBlock ⟨n, tp, ps, prepL body, sp⟩
  | .htmlTag t => .htmlTag t
  | .renderTag t => .renderTag t
  | .constTag t => .constTag t
  | .debugTag t => .debugTag t
  | .declarationTag t => .declarationTag t
/-- `prepN` for the nodes of a fragment. -/
def prepL : List Node → List Node
  | [] => []
  | n :: ns => prepN n :: prepL ns
/-- `prepN` for the direct children of a component element. -/
def prepKids (drop : Bool) : List Node → List Node
  | [] => []
  | n :: ns => place drop n (prepN n) ++ prepKids drop ns
/-- `prepN` for the branches of an if block. -/
def prepBrs : List IfBranch → List IfBranch
  | [] => []
  | ⟨t, body, sp⟩ :: bs => ⟨t, prepL body, sp⟩ :: prepBrs bs
/-- `prepN` for a fragment that may be absent. -/
def prepO : Option (List Node) → Option (List Node)
  | none => none
  | some ns => some (prepL ns)
/-- `prepN` for a clause of an await block. -/
def prepC : Option AwaitClause → Option AwaitClause
  | none => none
  | some ⟨p, body, o, sp⟩ => some ⟨p, prepL body, o, sp⟩
end

/-- The rewriting of a component element. -/
def prepE (e : Element) : Element :=
  { e with form := .component, name := compName cur e, attributes := keptItems e,
           children := prepKids pc cur (dropsContent e) e.children }

/-- The rewriting of a snippet block: that of its body. -/
def prepB (b : SnippetBlock) : SnippetBlock := { b with body := prepL pc cur b.body }

variable {pc cur}

theorem prepL_map (ns : List Node) : prepL pc cur ns = ns.map (prepN pc cur) := by
  induction ns with
  | nil => simp [prepL]
  | cons n ns ih => simp [prepL, ih]

theorem mem_prepL {ns : List Node} {x : Node} (h : x ∈ prepL pc cur ns) :
    ∃ y ∈ ns, x = prepN pc cur y := by
  rw [prepL_map, List.mem_map] at h
  obtain ⟨y, h1, h2⟩ := h
  exact ⟨y, h1, h2.symm⟩

theorem prepKids_flat (drop : Bool) (ns : List Node) :
    prepKids pc cur drop ns = ns.flatMap fun n => place drop n (prepN pc cur n) := by
  induction ns with
  | nil => simp [prepKids]
  | cons n ns ih => simp [prepKids, ih]

theorem prepBrs_map (bs : List IfBranch) :
    prepBrs pc cur bs = bs.map fun b => { b with body := prepL pc cur b.body } := by
  induction bs with
  | nil => simp [prepBrs]
  | cons b bs ih => obtain ⟨_, _, _⟩ := b; simp [prepBrs, ih]

theorem prepN_snippet (b : SnippetBlock) :
    prepN pc cur (.snippetBlock b) = .snippetBlock (prepB pc cur b) := by
  obtain ⟨_, _, _, _, _⟩ := b; simp [prepN, prepB]

theorem prepN_if (b : IfBlock) : prepN pc cur (.ifBlock b) =
    .ifBlock ⟨prepBrs pc cur b.branches, prepO pc cur b.alternate, b.span⟩ := by
  obtain ⟨_, _, _⟩ := b; simp [prepN]

theorem prepN_each (b : EachBlock) : prepN pc cur (.eachBlock b) =
    .eachBlock { b with body := prepL pc cur b.body, fallback := prepO pc cur b.fallback } := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b; simp [prepN]

theorem prepN_await (b : AwaitBlock) : prepN pc cur (.awaitBlock b) =
    .awaitBlock ⟨b.expression, prepO pc cur b.pending, prepC pc cur b.thenClause,
      prepC pc cur b.catchClause, b.span⟩ := by
  obtain ⟨_, _, _, _, _⟩ := b; simp [prepN]

theorem prepN_key (b : KeyBlock) : prepN pc cur (.keyBlock b) =
    .keyBlock { b with body := prepL pc cur b.body } := by
  obtain ⟨_, _, _⟩ := b; simp [prepN]

attribute [local simp] prepN_if prepN_each prepN_await prepN_key prepN_snippet

theorem prepN_comp {e : Element} (h : CompLike e) :
    prepN pc cur (.element e) = .element (prepE pc cur e) := by
  obtain ⟨form, _, _, _, _, _, _⟩ := e
  simp only [prepN, prepE, h, ↓reduceIte]

theorem prepN_other {e : Element} (h : ¬ CompLike e) :
    prepN pc cur (.element e) = .element { e with children := prepL pc cur e.children } := by
  obtain ⟨form, _, _, _, _, _, _⟩ := e
  simp only [prepN, h, ↓reduceIte]

/-! ## Component elements keep their place -/

/-- A node of a rewritten list comes from a node of the list: it is its rewriting, alone or in a
    transparent block. -/
def Img (pc : Bool) (cur : String) (l' l : List Node) : Prop :=
  ∀ x ∈ l', ∃ y ∈ l, x = prepN pc cur y ∨ ∃ sp, x = transparent sp (some [prepN pc cur y])

theorem img_prepL (l : List Node) : Img pc cur (prepL pc cur l) l := fun _ hx =>
  let ⟨y, h1, h2⟩ := mem_prepL hx
  ⟨y, h1, .inl h2⟩

theorem img_place {drop : Bool} {nd x : Node} (h : x ∈ place drop nd (prepN pc cur nd)) :
    x = prepN pc cur nd ∨ ∃ sp, x = transparent sp (some [prepN pc cur nd]) := by
  unfold place at h
  split at h
  · exact .inl (List.mem_singleton.mp h)
  · split at h
    · cases h
    · split at h
      · exact .inr ⟨_, List.mem_singleton.mp h⟩
      · exact .inl (List.mem_singleton.mp h)
  · split at h
    · cases h
    · exact .inl (List.mem_singleton.mp h)

theorem img_kids (drop : Bool) (l : List Node) : Img pc cur (prepKids pc cur drop l) l := by
  intro x hx
  rw [prepKids_flat, List.mem_flatMap] at hx
  obtain ⟨y, h1, h2⟩ := hx
  exact ⟨y, h1, img_place h2⟩

theorem isPre_prepN (nd : Node) : isPre (prepN pc cur nd) = isPre nd := by
  cases nd with
  | element e =>
    by_cases h : CompLike e
    · rw [prepN_comp h]
      rcases h with h | h | h <;> simp [isPre, prepE, h]
    · rw [prepN_other h]; simp [isPre]
  | comment c => simp only [prepN]; split <;> rfl
  | ifBlock _ | eachBlock _ | awaitBlock _ | keyBlock _ | snippetBlock _ => simp [isPre]
  | _ => simp [prepN, isPre]

/-- The fragments below a rewritten node are rewritten fragments of the node. -/
theorem child_img {nd : Node} {c' : List Node} (h : ChildFrag (prepN pc cur nd) c') :
    ∃ c, ChildFrag nd c ∧ Img pc cur c' c := by
  cases nd with
  | element e =>
    by_cases hc : CompLike e
    · rw [prepN_comp hc] at h
      cases h
      exact ⟨_, .element e, img_kids _ _⟩
    · rw [prepN_other hc] at h
      cases h
      exact ⟨_, .element e, img_prepL _⟩
  | comment c =>
    simp only [prepN] at h
    split at h
    · cases h with
      | ifBranch _ _ hb => cases hb
      | ifElse _ _ ha => cases ha
    · cases h
  | ifBlock b =>
    obtain ⟨brs, alt, sp⟩ := b
    simp only [prepN] at h
    cases h with
    | ifBranch _ br hb =>
      simp only [prepBrs_map, List.mem_map] at hb
      obtain ⟨br0, h1, rfl⟩ := hb
      exact ⟨_, .ifBranch _ br0 h1, img_prepL _⟩
    | ifElse _ a ha =>
      cases alt with
      | none => simp [prepO] at ha
      | some a0 =>
        simp only [prepO, Option.some.injEq] at ha
        subst ha
        exact ⟨_, .ifElse _ a0 rfl, img_prepL _⟩
  | eachBlock b =>
    obtain ⟨e, cx, i, k, body, fb, sp⟩ := b
    simp only [prepN] at h
    cases h with
    | eachBody => exact ⟨_, .eachBody _, img_prepL _⟩
    | eachElse _ a ha =>
      cases fb with
      | none => simp [prepO] at ha
      | some a0 =>
        simp only [prepO, Option.some.injEq] at ha
        subst ha
        exact ⟨_, .eachElse _ a0 rfl, img_prepL _⟩
  | awaitBlock b =>
    obtain ⟨e, p, t, cc, sp⟩ := b
    simp only [prepN] at h
    cases h with
    | pending _ a ha =>
      cases p with
      | none => simp [prepO] at ha
      | some a0 =>
        simp only [prepO, Option.some.injEq] at ha
        subst ha
        exact ⟨_, .pending _ a0 rfl, img_prepL _⟩
    | thenBody _ a ha =>
      cases t with
      | none => simp [prepC] at ha
      | some a0 =>
        obtain ⟨_, _, _, _⟩ := a0
        simp only [prepC, Option.some.injEq] at ha
        subst ha
        exact ⟨_, .thenBody _ _ rfl, img_prepL _⟩
    | catchBody _ a ha =>
      cases cc with
      | none => simp [prepC] at ha
      | some a0 =>
        obtain ⟨_, _, _, _⟩ := a0
        simp only [prepC, Option.some.injEq] at ha
        subst ha
        exact ⟨_, .catchBody _ _ rfl, img_prepL _⟩
  | keyBlock b =>
    obtain ⟨e, body, sp⟩ := b
    simp only [prepN] at h
    cases h
    exact ⟨_, .keyBody _, img_prepL _⟩
  | snippetBlock b =>
    rw [prepN_snippet] at h
    cases h
    exact ⟨_, .snippetBody b, img_prepL _⟩
  | _ => simp only [prepN] at h; cases h

theorem origin_node {nd : Node} {e' : Element} (h : prepN pc cur nd = .element e')
    (hf : e'.form = .component) : ∃ e, nd = .element e ∧ CompLike e ∧ e' = prepE pc cur e := by
  cases nd with
  | element e =>
    by_cases hc : CompLike e
    · rw [prepN_comp hc] at h; cases h; exact ⟨e, rfl, hc, rfl⟩
    · rw [prepN_other hc] at h; cases h; exact (hc (.inl hf)).elim
  | comment c => simp only [prepN] at h; split at h <;> cases h
  | ifBlock _ | eachBlock _ | awaitBlock _ | keyBlock _ | snippetBlock _ => simp at h
  | _ => simp [prepN] at h

/-- **Every component element of a rewritten list is the rewriting of a component, `svelte:component`
    or `svelte:self` element of the list**, at the same place, with the same preservation of white
    space (sec-snippets-children-content). -/
theorem prep_origin {b b' : Bool} {l' : List Node} {n' : Node} (h : At b l' b' n') :
    ∀ {l : List Node}, Img pc cur l' l → ∀ {e' : Element}, n' = .element e' → e'.form = .component →
      ∃ e, At b l b' (.element e) ∧ CompLike e ∧ e' = prepE pc cur e := by
  induction h with
  | mem hm =>
    intro l hi e' he hf
    subst he
    obtain ⟨y, hy, h | ⟨sp, h⟩⟩ := hi _ hm
    · obtain ⟨e, rfl, h1, h2⟩ := origin_node h.symm hf
      exact ⟨e, .mem hy, h1, h2⟩
    · cases h
  | @sub b b' l' m c n' hm hc _ ih =>
    intro l hi e' he hf
    obtain ⟨y, hy, rfl | ⟨sp, rfl⟩⟩ := hi _ hm
    · obtain ⟨c0, h1, h2⟩ := child_img hc
      obtain ⟨e, h3, h4⟩ := ih h2 he hf
      rw [isPre_prepN] at h3
      exact ⟨e, .sub hy h1 h3, h4⟩
    · have hx : c = [prepN pc cur y] := by
        cases hc with
        | ifBranch _ _ hb => cases hb
        | ifElse _ _ ha => cases ha; rfl
      subst hx
      obtain ⟨e, h3, h4⟩ := ih (l := [y]) (fun x hx => ⟨y, List.mem_singleton.mpr rfl,
        .inl (List.mem_singleton.mp hx)⟩) he hf
      have h5 : (b || isPre (transparent sp (some [prepN pc cur y]))) = b := by
        simp [isPre, transparent]
      rw [h5] at h3
      exact ⟨e, at_mono (fun x hx => by rw [List.mem_singleton.mp hx]; exact hy) h3, h4⟩

/-- The rewriting does not change the options of the component (sec-resolvecomponentoptions). -/
theorem optionAttrs_prep (l : List Node) : Rows.optionAttrs (prepL pc cur l) = Rows.optionAttrs l := by
  unfold Rows.optionAttrs
  rw [prepL_map, List.flatMap_map]
  congr 1
  funext nd
  cases nd with
  | element e =>
    by_cases hc : CompLike e
    · rw [prepN_comp hc]
      have h1 : ((prepE pc cur e).form == ElementForm.options) = false := rfl
      have h2 : (e.form == ElementForm.options) = false := by
        rcases hc with h | h | h <;> rw [h] <;> rfl
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · rw [prepN_other hc]
  | comment c => cases pc <;> simp [prepN, transparent]
  | ifBlock _ | eachBlock _ | awaitBlock _ | keyBlock _ | snippetBlock _ => simp
  | _ => simp [prepN]

end

/-! ## What the rewriting keeps -/

section
variable {pc : Bool} {cur : String}

attribute [local simp] prepN_if prepN_each prepN_await prepN_key

theorem blocksOf_append (a b : List Node) : blocksOf (a ++ b) = blocksOf a ++ blocksOf b := by
  simp [blocksOf]

theorem blocks_place (drop : Bool) (nd : Node) :
    blocksOf (place drop nd (prepN pc cur nd)) = (blocksOf [nd]).map (prepB pc cur) := by
  cases nd with
  | snippetBlock b => simp [place, prepN_snippet, blocksOf]
  | element e =>
    simp only [place]
    split
    · rfl
    · split
      · rfl
      · by_cases h : CompLike e
        · rw [prepN_comp h]; rfl
        · rw [prepN_other h]; rfl
  | comment c => cases drop <;> cases hpc : pc <;> simp [place, prepN, blocksOf, transparent]
  | ifBlock _ | eachBlock _ | awaitBlock _ | keyBlock _ => cases drop <;> simp [place, blocksOf]
  | _ => cases drop <;> simp [place, prepN, blocksOf]

/-- The direct snippet blocks are kept, in order, with their names and parameters. -/
theorem blocks_kids (drop : Bool) (ns : List Node) :
    blocksOf (prepKids pc cur drop ns) = (blocksOf ns).map (prepB pc cur) := by
  induction ns with
  | nil => simp [prepKids, blocksOf]
  | cons n ns ih =>
    rw [prepKids, blocksOf_append, ih, blocks_place, ← List.map_append, ← blocksOf_append]
    rfl

theorem names_kids (drop : Bool) (ns : List Node) :
    snippetNames (prepKids pc cur drop ns) = snippetNames ns := by
  unfold snippetNames
  rw [blocks_kids, List.map_map]
  rfl

/-- A rewritten child counts as content for the lowering exactly when it is in the list of
    ComponentSnippetProps step 3, unless the content is dropped. -/
theorem counts_place (pw drop : Bool) (nd : Node) :
    (place drop nd (prepN pc cur nd)).any (isContentN pw) = (!drop && inChildren pw pc nd) := by
  cases nd with
  | snippetBlock b => simp [place, prepN_snippet, isContentN, inChildren]
  | element e =>
    simp only [place, inChildren]
    cases drop <;> cases hs : namedSlot (.element e)
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self]
      split
      · rfl
      · by_cases h : CompLike e
        · rw [prepN_comp h]; rfl
        · rw [prepN_other h]; rfl
    all_goals simp
  | comment c => cases drop <;> cases pc <;> simp [place, prepN, transparent, isContentN, inChildren]
  | ifBlock _ | eachBlock _ | awaitBlock _ | keyBlock _ =>
    cases drop <;> simp [place, isContentN, inChildren, namedSlot]
  | _ => cases drop <;> simp [place, prepN, isContentN, inChildren, namedSlot]

theorem counts_kids (pw drop : Bool) (ns : List Node) :
    (prepKids pc cur drop ns).any (isContentN pw) = (!drop && ns.any (inChildren pw pc)) := by
  induction ns with
  | nil => simp [prepKids]
  | cons n ns ih =>
    rw [prepKids, List.any_append, ih, counts_place, List.any_cons]
    cases drop <;> simp

/-- An attribute gives a prop when no direct snippet block has its name, and it is not the `this` of
    `svelte:component` (sec-createcomponentprops, snippet.props.shadowing-dynamic). -/
theorem kept_iff (e : Element) (a : Attribute) :
    .attribute a ∈ keptItems e ↔ .attribute a ∈ e.attributes ∧
      ¬ (e.form = .special .component ∧ a.name = "this") ∧ a.name ∉ snippetNames e.children := by
  simp [keptItems, List.mem_filter, Classical.or_iff_not_imp_left]

theorem any_kept_children (e : Element) :
    (keptItems e).any (isAttrNamed "children") =
      (e.attributes.any (isAttrNamed "children") && !(snippetNames e.children).contains "children") := by
  rw [Bool.eq_iff_iff, any_named_iff, Bool.and_eq_true, any_named_iff]
  simp only [HasAttr, kept_iff, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  constructor
  · rintro ⟨a, ⟨h1, _, h3⟩, h2⟩; exact ⟨⟨a, h1, h2⟩, h2 ▸ h3⟩
  · rintro ⟨⟨a, h1, h2⟩, h3⟩
    exact ⟨a, ⟨h1, fun h => by rw [h2] at h; exact absurd h.2 (by decide), by rw [h2]; exact h3⟩, h2⟩

/-- **The lowering passes the content of a rewritten element exactly when step 4 of
    ComponentSnippetProps does** (sec-componentsnippetprops). -/
theorem passes_prep (pw : Bool) (e : Element) :
    passesContent pw (prepE pc cur e).attributes (prepE pc cur e).children =
      (!(e.children.filter (inChildren pw pc)).isEmpty &&
        !e.attributes.any (isAttrNamed "children")) := by
  have h1 : (!(e.children.filter (inChildren pw pc)).isEmpty) = e.children.any (inChildren pw pc) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.any_eq_true]
    simp [List.mem_filter]
  unfold passesContent
  simp only [prepE]
  rw [counts_kids, any_kept_children, h1, dropsContent]
  cases e.attributes.any (isAttrNamed "children") <;>
    cases (snippetNames e.children).contains "children" <;> simp

/-- The content that a rewritten element passes is the rewriting of the content of the element. -/
theorem content_prep (ns : List Node) :
    Pkg15Components05.contentOf (prepKids pc cur false ns) = prepKids pc cur false (contentNodes ns) := by
  induction ns with
  | nil => simp [prepKids, Pkg15Components05.contentOf, contentNodes]
  | cons n ns ih =>
    have hn : Pkg15Components05.contentOf (place false n (prepN pc cur n)) =
        prepKids pc cur false (contentNodes [n]) := by
      cases n with
      | snippetBlock b =>
        simp [place, prepN_snippet, Pkg15Components05.contentOf, contentNodes, prepKids]
      | element e =>
        cases hs : namedSlot (.element e)
        · simp only [contentNodes, List.filter_cons, hs, Bool.not_false, ↓reduceIte, List.filter_nil,
            prepKids, List.append_nil]
          simp only [place, hs, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · by_cases h : CompLike e
            · rw [prepN_comp h]; rfl
            · rw [prepN_other h]; rfl
        · simp [place, contentNodes, hs, prepKids, Pkg15Components05.contentOf]
      | comment c =>
        cases pc <;> simp [place, prepN, transparent, Pkg15Components05.contentOf, contentNodes,
          prepKids, namedSlot]
      | ifBlock _ | eachBlock _ | awaitBlock _ | keyBlock _ =>
        simp [place, Pkg15Components05.contentOf, contentNodes, prepKids, namedSlot]
      | _ => simp [place, prepN, Pkg15Components05.contentOf, contentNodes, prepKids, namedSlot]
    have ha : ∀ a b, Pkg15Components05.contentOf (a ++ b) =
        Pkg15Components05.contentOf a ++ Pkg15Components05.contentOf b := by
      intro a b; simp [Pkg15Components05.contentOf]
    have hc : contentNodes (n :: ns) = contentNodes [n] ++ contentNodes ns := by
      rw [show n :: ns = [n] ++ ns from rfl]
      simp only [contentNodes, List.filter_append]
    rw [prepKids, ha, hn, ih, hc]
    simp only [prepKids_flat, List.flatMap_append]

end

end SvelteRender.Pkg10TemplateTags07
