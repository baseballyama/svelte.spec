/-
  Annex D.6, package 10-template-tags-07 (sec-annex-d-render-pkg-10-template-tags-07): the props that a
  child sees for the content of its component element.

  `progPC` rewrites (`prepL`) and lowers the templates of a program, as the command `snippet-props`
  runs it. Every component node of the program comes from a component, `svelte:component` or
  `svelte:self` element of a template (`origin_of`). For such an element:

  * `props_computed`: the snippet props of the node are ComponentSnippetProps of the element
    (sec-componentsnippetprops), names, order and values;
  * `child_prop`: the prop of the child is the snippet that this function gives, whatever attributes
    the element has;
  * the theorems of the requirements: `named_prop`, `dynamic_shadowing`, `explicit_children`,
    `implicit_children`, `children_override`, `children_iff`, `no_children`, `no_children_default`,
    `children_attribute`, `render_arguments`, `children_live`, `children_live_anywhere`.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags07
import SvelteRender.Pkg15Components05Layers
import SvelteRender.Pkg15Components05Render

namespace SvelteRender.Pkg10TemplateTags07

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower
open SvelteRender.Rows (ChildFrag CompileRun)
open SvelteRender.Pkg15Components05 (blocksOf mem_blocksOf snippetNames At at_trans at_preserved
  at_preserved_only BelowPre isPre IsChildWs HasAttr Counts isContentN_iff any_named_iff
  allWs_false_iff passesContent_iff CompSrc progOf optOf InProgram Entry FromElement Instantiated
  element_of Fallback contentNames lowered_names snippet_prop content_prop compProps_mem
  child_snippet child_content child_attribute child_absent contentScope instanceDom)

/-! ## Programs -/

/-- The source of a component with its template rewritten; `svelte:self` is the component itself. -/
def prepSrc (pc : Bool) (c : CompSrc) : CompSrc :=
  { c with fragment := prepL pc c.name c.fragment }

/-- The program of a list of components (sec-annex-d-render-executable), compiled with the options
    `co` and with `preserveComments` when `pc` holds. -/
def progPC (co : CompileRun) (pc : Bool) (rc : Js → Option (String × List Js × Bool))
    (src : List CompSrc) : Except String Prog := progOf co rc (src.map (prepSrc pc))

/-- The definition `d` in the snippet table is the snippet that `x` stands for
    (sec-componentsnippetprops): for a snippet block, its parameters and its body; for the content, no
    parameters and the content. Both close over the scope of the component element, in which the direct
    snippet blocks of the element are declared as `group`. -/
def SrcDef (names : List String) (rc : Js → Option (String × List Js × Bool)) (pc : Bool)
    (cur : String) (f : FCtx) (group : List (String × Nat)) : Src → SnipDef → Prop
  | .block b, d => Entry names rc f (paramsOf b.parameters) group (prepL pc cur b.body) d
  | .content ns, d => Entry names rc f none group (prepKids pc cur false ns) d

/-- A component node of the program comes from the element `e` of the template of the component `cur`:
    a component, `svelte:component` or `svelte:self` element, at a place where white space is preserved
    when `pw` holds (sec-snippets-children-content). -/
structure Origin (co : CompileRun) (pc : Bool) (rc : Js → Option (String × List Js × Bool))
    (src : List CompSrc) (P : Prog) (name : String) (props : List (String × AVal))
    (snips : List (String × Nat)) (e : Element) (pw : Bool) (cur : String) (f : FCtx)
    (group : List (String × Nat)) : Prop where
  place : ∃ c ∈ src, c.name = cur ∧ At (optOf co c) c.fragment pw (.element e)
  form : CompLike e
  node : FromElement co rc (src.map (prepSrc pc)) P name props snips (prepE pc cur e) pw f group

section
variable {co : CompileRun} {pc : Bool} {rc : Js → Option (String × List Js × Bool)}
  {src : List CompSrc} {P : Prog} {name : String} {props : List (String × AVal)}
  {snips : List (String × Nat)} {e : Element} {pw : Bool} {cur : String} {f : FCtx}
  {group : List (String × Nat)}

theorem optOf_prep (c : CompSrc) : optOf co (prepSrc pc c) = optOf co c := by
  unfold optOf Rows.resolveRun Rows.recordOpts
  simp only [prepSrc, optionAttrs_prep]

/-- **Every component node of a program comes from an element** of one of its templates. -/
theorem origin_of (hP : progPC co pc rc src = .ok P) (h : InProgram P (.comp name props snips)) :
    ∃ e pw cur f group, Origin co pc rc src P name props snips e pw cur f group := by
  obtain ⟨e', pw, f, group, he⟩ := element_of hP h
  obtain ⟨c', hc', hat⟩ := he.place
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  rw [optOf_prep] at hat
  obtain ⟨e, h1, h2, rfl⟩ := prep_origin hat (img_prepL c.fragment) rfl he.form
  exact ⟨e, pw, c.name, f, group, ⟨c, hc, rfl, h1⟩, h2, he⟩

/-! ## ComponentSnippetProps in words -/

/-- The direct child `nd` is a node of the implicit children content, or a white space text node or
    comment that ComponentSnippetProps step 3 adds to it (sec-componentsnippetprops): a text node with
    a character other than U+0020, U+0009, U+000A and U+000D, or any text node where white space is
    preserved; a comment, with `preserveComments`; or another node that is neither a snippet block nor
    for a named slot. -/
def IsChild (pw pc : Bool) (nd : Node) : Prop :=
  (∃ t, nd = .text t ∧ (pw = true ∨ ∃ c ∈ t.data.toList, ¬ IsChildWs c)) ∨
  (∃ c, nd = .comment c ∧ pc = true) ∨
  ((∀ t, nd ≠ .text t) ∧ (∀ c, nd ≠ .comment c) ∧ (∀ b, nd ≠ .snippetBlock b) ∧ namedSlot nd = false)

theorem inChildren_iff (pw pc : Bool) (nd : Node) : inChildren pw pc nd = true ↔ IsChild pw pc nd := by
  cases nd with
  | text t => simp [inChildren, IsChild, ← allWs_false_iff]
  | _ => simp [inChildren, IsChild]

/-- The element has a direct snippet block named `n`. -/
def HasBlock (n : String) (e : Element) : Prop := ∃ b, .snippetBlock b ∈ e.children ∧ b.name.name = n

theorem hasBlock_iff (n : String) (e : Element) : n ∈ snippetNames e.children ↔ HasBlock n e := by
  simp [snippetNames, HasBlock, List.mem_map, mem_blocksOf]

theorem passes_iff (pw pc : Bool) (e : Element) :
    (!(e.children.filter (inChildren pw pc)).isEmpty && !e.attributes.any (isAttrNamed "children")) = true
      ↔ (∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes := by
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true (List.any _ _),
    any_named_iff, List.isEmpty_eq_false_iff_exists_mem]
  simp only [List.mem_filter, inChildren_iff]

theorem lookup_blocks {bs : List SnippetBlock} (hnd : (bs.map (·.name.name)).Nodup)
    {b : SnippetBlock} (hb : b ∈ bs) :
    (bs.map fun b => (b.name.name, Src.block b)).lookup b.name.name = some (.block b) := by
  induction bs with
  | nil => cases hb
  | cons a bs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp hb with rfl | h
    · simp
    · have : (b.name.name == a.name.name) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun he => hnd.1 (he ▸ List.mem_map_of_mem h)
      rw [this]
      exact ih hnd.2 h

theorem mem_of_lookup {β : Type} {l : List (String × β)} {n : String} {x : β}
    (h : l.lookup n = some x) : (n, x) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      rw [beq_iff_eq.mp he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_ne {β : Type} {l : List (String × β)} {n k : String} (h : n ≠ k) :
    (l.filter fun p => p.1 != k).lookup n = l.lookup n := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, x⟩ := p
    rw [List.filter_cons]
    by_cases ha : a = k
    · subst ha
      have : (n == a) = false := by simpa using h
      simp [List.lookup_cons, this, ih]
    · simp only [bne_iff_ne, ne_eq, ha, not_false_eq_true, ↓reduceIte, List.lookup_cons, ih]

theorem lookup_filtered {β : Type} {l : List (String × β)} {k : String} :
    (l.filter fun p => p.1 != k).lookup k = none := by
  cases h : (l.filter fun p => p.1 != k).lookup k with
  | none => rfl
  | some x => have := mem_of_lookup h; simp [List.mem_filter] at this

/-- The props with the content (step 4 of ComponentSnippetProps applies). -/
theorem props_content (h : (∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes) :
    componentSnippetProps pw pc e =
      ((blocksOf e.children).map fun b => (b.name.name, Src.block b)).filter (fun p => p.1 != "children") ++
        [("children", .content (contentNodes e.children))] := by
  unfold componentSnippetProps
  simp only [(passes_iff pw pc e).mpr h, ↓reduceIte]

/-- The props without the content. -/
theorem props_blocks (h : ¬ ((∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes)) :
    componentSnippetProps pw pc e = (blocksOf e.children).map fun b => (b.name.name, Src.block b) := by
  unfold componentSnippetProps
  simp only [Bool.eq_false_iff.mpr (fun hh => h ((passes_iff pw pc e).mp hh)), Bool.false_eq_true,
    ↓reduceIte]

/-- The content is the value of `children`, also next to a snippet block of this name. -/
theorem lookup_content (hc : ∃ nd ∈ e.children, IsChild pw pc nd)
    (ha : ¬ HasAttr "children" e.attributes) :
    (componentSnippetProps pw pc e).lookup "children" = some (.content (contentNodes e.children)) := by
  rw [props_content ⟨hc, ha⟩, List.lookup_append, lookup_filtered]
  simp

/-- A direct snippet block is the value of the prop of its name, unless it is named `children` and the
    content is passed. -/
theorem lookup_block (hnd : (snippetNames e.children).Nodup) {b : SnippetBlock}
    (hb : .snippetBlock b ∈ e.children)
    (hn : b.name.name ≠ "children" ∨ (∀ nd ∈ e.children, ¬ IsChild pw pc nd) ∨
      HasAttr "children" e.attributes) :
    (componentSnippetProps pw pc e).lookup b.name.name = some (.block b) := by
  by_cases h : (∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes
  · have hne : b.name.name ≠ "children" := by
      rcases hn with h1 | h1 | h1
      · exact h1
      · obtain ⟨⟨nd, h2, h3⟩, _⟩ := h; exact (h1 nd h2 h3).elim
      · exact (h.2 h1).elim
    rw [props_content h, List.lookup_append, lookup_ne hne, lookup_blocks hnd (mem_blocksOf.mpr hb)]
    rfl
  · rw [props_blocks h, lookup_blocks hnd (mem_blocksOf.mpr hb)]

/-- **When the content of a component element gives a prop `children`** (snippet.props.children,
    snippet.props.children-whitespace, snippet.props.children-explicit,
    snippet.props.children-attribute): exactly when a direct snippet block has this name, or a direct
    child is a child of the implicit content (`IsChild`) and there is no attribute `children`. -/
theorem children_iff (pw pc : Bool) (e : Element) :
    "children" ∈ (componentSnippetProps pw pc e).map (·.1) ↔ HasBlock "children" e ∨
      ((∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes) := by
  by_cases h : (∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes
  · rw [props_content h]; simp [h]
  · rw [props_blocks h, List.map_map, ← hasBlock_iff]
    simp only [h, or_false]
    exact Iff.rfl

/-! ## The program computes ComponentSnippetProps -/

theorem names_eq (pw pc : Bool) (e : Element) :
    contentNames pw (prepE pc cur e).attributes (prepE pc cur e).children =
      (componentSnippetProps pw pc e).map (·.1) := by
  have h1 : snippetNames (prepE pc cur e).children = snippetNames e.children := names_kids _ _
  unfold contentNames
  rw [passes_prep, h1]
  by_cases h : (∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes
  · rw [props_content h, (passes_iff pw pc e).mpr h, List.map_append, List.filter_map, List.map_map]
    simp only [snippetNames, List.filter_map, List.map_cons, List.map_nil]
    rfl
  · rw [props_blocks h, Bool.eq_false_iff.mpr (fun hh => h ((passes_iff pw pc e).mp hh)), List.map_map]
    rfl

theorem no_attr_kept (e : Element) (h : HasBlock "children" e ∨ ¬ HasAttr "children" e.attributes) :
    ¬ HasAttr "children" (prepE pc cur e).attributes := by
  rintro ⟨a, h1, h2⟩
  obtain ⟨h3, _, h4⟩ := (kept_iff e a).mp h1
  rcases h with h | h
  · exact h4 (h2 ▸ (hasBlock_iff _ _).mpr h)
  · exact h ⟨a, h3, h2⟩

theorem content_kids (ha : ¬ HasAttr "children" e.attributes) :
    Pkg15Components05.contentOf (prepE pc cur e).children = prepKids pc cur false (contentNodes e.children) := by
  have : dropsContent e = false := by
    unfold dropsContent
    rw [Bool.eq_false_iff.mpr fun h => ha ((any_named_iff _ _).mp h), Bool.false_and]
  simp only [prepE, this]
  exact content_prep e.children

/-- A child of the implicit content counts as content for the lowering. -/
theorem counts_prep (hc : ∃ nd ∈ e.children, IsChild pw pc nd)
    (ha : ¬ HasAttr "children" e.attributes) :
    (∃ nd ∈ (prepE pc cur e).children, Counts pw nd) ∧ ¬ HasAttr "children" (prepE pc cur e).attributes := by
  rw [← passesContent_iff, passes_prep]
  exact (passes_iff pw pc e).mpr ⟨hc, ha⟩

theorem names_nodup (hnd : (snippetNames e.children).Nodup) :
    (snippetNames (prepE pc cur e).children).Nodup := by
  have : snippetNames (prepE pc cur e).children = snippetNames e.children := names_kids _ _
  rw [this]; exact hnd

theorem block_prep {b : SnippetBlock} (hb : .snippetBlock b ∈ e.children) :
    .snippetBlock (prepB pc cur b) ∈ (prepE pc cur e).children := by
  rw [← mem_blocksOf]
  simp only [prepE]
  rw [blocks_kids]
  exact List.mem_map_of_mem (mem_blocksOf.mpr hb)

/-- What an entry of ComponentSnippetProps is. -/
theorem lookup_cases {n : String} {x : Src} (h : (componentSnippetProps pw pc e).lookup n = some x) :
    (∃ b, x = .block b ∧ .snippetBlock b ∈ e.children ∧ b.name.name = n ∧
      (n ≠ "children" ∨ ¬ ((∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes))) ∨
    (n = "children" ∧ x = .content (contentNodes e.children) ∧
      (∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes) := by
  have hm := mem_of_lookup h
  by_cases hc : (∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes
  · rw [props_content hc] at hm
    simp only [List.mem_append, List.mem_filter, List.mem_map, List.mem_singleton, Prod.mk.injEq,
      bne_iff_ne, ne_eq, mem_blocksOf] at hm
    rcases hm with ⟨⟨b, h1, h2, h3⟩, h4⟩ | ⟨h1, h2⟩
    · exact .inl ⟨b, h3.symm, h1, h2, .inl h4⟩
    · exact .inr ⟨h1, h2, hc⟩
  · rw [props_blocks hc] at hm
    simp only [List.mem_map, Prod.mk.injEq, mem_blocksOf] at hm
    obtain ⟨b, h1, h2, h3⟩ := hm
    exact .inl ⟨b, h3.symm, h1, h2, .inr hc⟩

/-- When the block of an entry named `children` is passed, the lowering does not pass the content. -/
theorem not_passes (h : ¬ ((∃ nd ∈ e.children, IsChild pw pc nd) ∧ ¬ HasAttr "children" e.attributes)) :
    passesContent pw (prepE pc cur e).attributes (prepE pc cur e).children = false := by
  rw [passes_prep, ← Bool.not_eq_true, passes_iff]; exact h

/-- **The program computes ComponentSnippetProps** (sec-componentsnippetprops; snippet.props.named,
    snippet.props.children, snippet.props.children-override): the snippet props of a component node
    have the names of `componentSnippetProps`, in this order, and the value of each is a snippet of the
    program that is the block, or the content, that this function gives. No two direct snippet blocks
    have the same name (snippet.duplicate). -/
theorem props_computed (g : Origin co pc rc src P name props snips e pw cur f group)
    (hnd : (snippetNames e.children).Nodup) :
    snips.map (·.1) = (componentSnippetProps pw pc e).map (·.1) ∧
    ∀ n x, (componentSnippetProps pw pc e).lookup n = some x →
      ∃ sid d, snips.lookup n = some sid ∧ P.snip sid = some d ∧
        SrcDef ((src.map (prepSrc pc)).map (·.name)) rc pc cur f group x d := by
  have hp := g.node.preserve
  constructor
  · rw [lowered_names g.node.props, hp, names_eq]
  · intro n x hx
    rcases lookup_cases hx with ⟨b, rfl, hb, rfl, hn⟩ | ⟨rfl, rfl, hc, ha⟩
    · obtain ⟨sid, d, h1, h2, h3⟩ := snippet_prop g.node.props (names_nodup hnd) (block_prep hb)
        (by rw [hp]; exact hn.imp id not_passes)
      exact ⟨sid, d, h1, h2, h3⟩
    · obtain ⟨h4, h5⟩ := counts_prep (cur := cur) hc ha
      obtain ⟨sid, d, _, h1, h2, h3⟩ := content_prop g.node.props (by rw [hp]; exact h4) h5
      rw [content_kids ha] at h3
      exact ⟨sid, d, h1, h2, h3⟩

end

/-! ## The props that the child sees -/

section
variable {V : Type} {co : CompileRun} {pc : Bool} {rc : Js → Option (String × List Js × Bool)}
  {src : List CompSrc} {P : Prog} {name : String} {props : List (String × AVal)}
  {snips : List (String × Nat)} {e : Element} {pw : Bool} {cur : String} {f : FCtx}
  {group : List (String × Nat)} {C : RCtx V} {sc : Scope V} {d : CompDef} {vals : List (String × V)}
  {s : Scope V}

/-- **The prop of the child is the snippet that ComponentSnippetProps gives** (snippet.props.named,
    snippet.props.children, snippet.props.shadowing-dynamic): every prop that the child declares and
    that is in `componentSnippetProps` is bound to this snippet, closed over the scope `sc` of the
    element, also when the element has an attribute of the same name. -/
theorem child_prop (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co pc rc src P name props snips e pw cur f group)
    (hnd : (snippetNames e.children).Nodup) {n : String} {x : Src}
    (hx : (componentSnippetProps pw pc e).lookup n = some x) {dflt : Option Js}
    (hd : d.props.lookup n = some dflt) :
    ∃ sid def_, s.lookup n = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      SrcDef ((src.map (prepSrc pc)).map (·.name)) rc pc cur f group x def_ := by
  rcases lookup_cases hx with ⟨b, rfl, hb, rfl, hn⟩ | ⟨rfl, rfl, hc, ha⟩
  · refine child_snippet hi g.node (names_nodup hnd) (block_prep hb) (hn.imp id not_passes) ?_ hd
    rintro ⟨a, h1, h2⟩
    exact ((kept_iff e a).mp h1).2.2 (h2 ▸ (hasBlock_iff _ _).mpr ⟨b, hb, rfl⟩)
  · obtain ⟨h4, h5⟩ := counts_prep (cur := cur) hc ha
    have := child_content hi g.node h4 h5 hd
    rw [content_kids ha] at this
    exact this

/-- **snippet.props.named.** A snippet block that is a direct child of a component element is the prop
    of its name: the child that declares the prop sees the snippet of the block, with its parameters
    and its body, closed over the scope of the element. For a block named `children` this needs that
    the content is not passed (snippet.props.children-override). -/
theorem named_prop (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co pc rc src P name props snips e pw cur f group)
    (hnd : (snippetNames e.children).Nodup) {b : SnippetBlock} (hb : .snippetBlock b ∈ e.children)
    (hn : b.name.name ≠ "children" ∨ (∀ nd ∈ e.children, ¬ IsChild pw pc nd) ∨
      HasAttr "children" e.attributes)
    {dflt : Option Js} (hd : d.props.lookup b.name.name = some dflt) :
    ∃ sid def_, s.lookup b.name.name = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      Entry ((src.map (prepSrc pc)).map (·.name)) rc f (paramsOf b.parameters) group
        (prepL pc cur b.body) def_ :=
  child_prop hi g hnd (lookup_block hnd hb hn) hd

/-- The start tag has an attribute or a `bind:` directive with the name `n` (snippet.props.shadowing). -/
def SameName (n : String) (e : Element) : Prop :=
  HasAttr n e.attributes ∨ ∃ d, .directive d ∈ e.attributes ∧ d.kind = .bind ∧ d.name = n

/-- **snippet.props.shadowing-dynamic.** When a component element has an attribute (`name={...}`,
    `name="..."`, `{name}`) or a `bind:` directive with the name of a direct snippet block, this item
    gives no prop, and the child sees the snippet of the block. For `svelte:component` and
    `svelte:self` this is no error (for a component element with a name it is `snippet_shadowing_prop`,
    snippet.props.shadowing). An attribute `children` also keeps the content from replacing the block;
    `bind:children` does not, so then this needs that no other child is content. -/
theorem dynamic_shadowing (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co pc rc src P name props snips e pw cur f group)
    (hnd : (snippetNames e.children).Nodup) {b : SnippetBlock} (hb : .snippetBlock b ∈ e.children)
    (ha : SameName b.name.name e)
    (hn : HasAttr b.name.name e.attributes ∨ b.name.name ≠ "children" ∨
      ∀ nd ∈ e.children, ¬ IsChild pw pc nd)
    {dflt : Option Js} (hd : d.props.lookup b.name.name = some dflt) :
    (∃ it ∈ e.attributes, it ∉ keptItems e ∧
      ((∃ a, it = .attribute a ∧ a.name = b.name.name) ∨ ∃ d, it = .directive d ∧ d.name = b.name.name)) ∧
    b.name.name ∉ props.map (·.1) ∧
    ∃ sid def_, s.lookup b.name.name = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      Entry ((src.map (prepSrc pc)).map (·.name)) rc f (paramsOf b.parameters) group
        (prepL pc cur b.body) def_ := by
  have hbn : b.name.name ∈ snippetNames e.children := (hasBlock_iff _ _).mpr ⟨b, hb, rfl⟩
  refine ⟨?_, fun h => ?_, named_prop hi g hnd hb ?_ hd⟩
  · rcases ha with ⟨a, h1, h2⟩ | ⟨x, h1, h2, h3⟩
    · exact ⟨_, h1, fun h => ((kept_iff e a).mp h).2.2 (h2 ▸ hbn), .inl ⟨a, rfl, h2⟩⟩
    · refine ⟨_, h1, fun h => ?_, .inr ⟨x, rfl, h3⟩⟩
      simp only [keptItems, List.mem_filter, h2, h3, List.contains_eq_mem, hbn, decide_true,
        Bool.and_true, Bool.not_eq_true'] at h
      exact absurd h.2 (by decide)
  · obtain ⟨a, h1, h2⟩ := (compProps_mem g.node.props.attrs _).mp h
    exact ((kept_iff e a).mp h1).2.2 (h2 ▸ hbn)
  · by_cases hc : b.name.name = "children"
    · rcases hn with h | h | h
      · exact .inr (.inr (hc ▸ h))
      · exact (h hc).elim
      · exact .inr (.inl h)
    · exact .inl hc

/-- **snippet.props.children-explicit.** A direct snippet block named `children` is the prop `children`
    when no other child is content (`IsChild`; for a component any other is a `snippet_conflict` or
    snippet.props.children-override). Its parameters are kept: `render_arguments`. -/
theorem explicit_children (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co pc rc src P name props snips e pw cur f group)
    (hnd : (snippetNames e.children).Nodup) {b : SnippetBlock} (hb : .snippetBlock b ∈ e.children)
    (hn : b.name.name = "children") (hc : ∀ nd ∈ e.children, ¬ IsChild pw pc nd)
    {dflt : Option Js} (hd : d.props.lookup "children" = some dflt) :
    ∃ sid def_, s.lookup "children" = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      Entry ((src.map (prepSrc pc)).map (·.name)) rc f (paramsOf b.parameters) group
        (prepL pc cur b.body) def_ := by
  have := named_prop hi g hnd hb (.inr (.inl hc)) (hn ▸ hd)
  rwa [hn] at this

/-- **snippet.props.children.** When a direct child is content and there is no attribute `children`,
    the child sees as `children` a snippet without parameters that renders the content, closed over the
    scope of the element. -/
theorem implicit_children (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co pc rc src P name props snips e pw cur f group)
    (hc : ∃ nd ∈ e.children, IsChild pw pc nd) (ha : ¬ HasAttr "children" e.attributes)
    {dflt : Option Js} (hd : d.props.lookup "children" = some dflt) :
    ∃ sid def_, s.lookup "children" = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      Entry ((src.map (prepSrc pc)).map (·.name)) rc f none group
        (prepKids pc cur false (contentNodes e.children)) def_ := by
  obtain ⟨h4, h5⟩ := counts_prep (cur := cur) hc ha
  have := child_content hi g.node h4 h5 hd
  rwa [content_kids ha] at this

/-- White space is preserved everywhere in a component compiled with `preserveWhitespace`
    (snippet.props.children-override, component.props.children-preserve-whitespace). -/
theorem preserved_option (g : Origin co pc rc src P name props snips e pw cur f group)
    (ho : ∀ c ∈ src, optOf co c = true) : pw = true := by
  obtain ⟨c, hc, _, hat⟩ := g.place
  rw [ho c hc] at hat
  exact at_preserved hat

/-- White space is preserved in the content of every element below a `pre` element of the same template,
    at any depth and whatever the option is (snippet.props.children-override). -/
theorem preserved_pre {b0 b1 pw' : Bool} {l c : List Node} {m : Node} {e : Element}
    (hm : At b0 l b1 m) (hp : isPre m = true) (hc : ChildFrag m c)
    (he : At (b1 || isPre m) c pw' (.element e)) : At b0 l pw' (.element e) ∧ pw' = true := by
  refine ⟨at_trans hm hc he, ?_⟩
  rw [hp, Bool.or_true] at he
  exact at_preserved he

/-- **snippet.props.children-override.** When the content has a snippet block named `children` next to
    a text node where white space is preserved (`preserved_option`, `preserved_pre`), or next to a
    comment with `preserveComments`, the prop `children` is the snippet that renders that content, and
    no prop is the snippet block. -/
theorem children_override (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co pc rc src P name props snips e pw cur f group)
    (_hb : HasBlock "children" e) (ha : ¬ HasAttr "children" e.attributes)
    (hc : (pw = true ∧ ∃ t, .text t ∈ e.children) ∨ (pc = true ∧ ∃ c, .comment c ∈ e.children))
    {dflt : Option Js} (hd : d.props.lookup "children" = some dflt) :
    (∃ sid def_, s.lookup "children" = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      Entry ((src.map (prepSrc pc)).map (·.name)) rc f none group
        (prepKids pc cur false (contentNodes e.children)) def_) ∧
    ∀ p ∈ componentSnippetProps pw pc e, ∀ b, p.2 = .block b → b.name.name ≠ "children" := by
  have hc' : ∃ nd ∈ e.children, IsChild pw pc nd := by
    rcases hc with ⟨h1, t, h2⟩ | ⟨h1, c, h2⟩
    · exact ⟨_, h2, .inl ⟨t, rfl, .inl h1⟩⟩
    · exact ⟨_, h2, .inr (.inl ⟨c, rfl, h1⟩)⟩
  refine ⟨implicit_children hi g hc' ha hd, ?_⟩
  rw [props_content ⟨hc', ha⟩]
  intro p hp b h
  simp only [List.mem_append, List.mem_filter, List.mem_map, List.mem_singleton, bne_iff_ne, ne_eq] at hp
  rcases hp with ⟨⟨b', _, rfl⟩, hne⟩ | rfl
  · cases h; exact hne
  · cases h

/-- **snippet.props.children-whitespace.** When no direct child is content (`IsChild`) and no direct
    snippet block is named `children`, the content gives no prop `children`; without an attribute of
    this name the child sees undefined, or the default value that it declares. -/
theorem no_children (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co pc rc src P name props snips e pw cur f group)
    (hc : ∀ nd ∈ e.children, ¬ IsChild pw pc nd) (hb : ¬ HasBlock "children" e)
    {dflt : Option Js} (hd : d.props.lookup "children" = some dflt) :
    "children" ∉ snips.map (·.1) ∧ (¬ HasAttr "children" e.attributes →
      "children" ∉ props.map (·.1) ∧ ∃ b, s.lookup "children" = some b ∧ Fallback C dflt b) := by
  constructor
  · rw [lowered_names g.node.props, g.node.preserve, names_eq, children_iff]
    rintro (h | ⟨⟨nd, h1, h2⟩, _⟩)
    · exact hb h
    · exact hc nd h1 h2
  · intro ha
    have hp : passesContent pw (prepE pc cur e).attributes (prepE pc cur e).children = false :=
      not_passes fun ⟨⟨nd, h1, h2⟩, _⟩ => hc nd h1 h2
    have ha' : ¬ HasAttr "children" (prepE pc cur e).attributes := no_attr_kept e (.inr ha)
    obtain ⟨⟨h1, _⟩, h2⟩ := child_absent hi g.node
      (fun nd h1 h2 => by
        rw [← Bool.not_eq_true, passesContent_iff] at hp
        exact hp ⟨⟨nd, h1, h2⟩, ha'⟩)
      (fun b h1 h2 => hb (by
        rw [← hasBlock_iff, ← names_kids (pc := pc) (cur := cur) (dropsContent e)]
        exact h2 ▸ List.mem_map_of_mem (mem_blocksOf.mpr h1)))
      ha' hd
    exact ⟨h1, h2⟩

/-- **snippet.props.children-whitespace in the words of the clause.** Without `preserveWhitespace` and
    outside of `pre` (and `textarea`) elements, and without `preserveComments`: when every direct child
    is a text of white space, a comment, a snippet block with another name or a node for a named slot,
    the element gives no prop `children`. -/
theorem no_children_default (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co false rc src P name props snips e pw cur f group)
    (ho : ∀ c ∈ src, optOf co c = false)
    (hpre : ∀ c ∈ src, ¬ BelowPre c.fragment (.element e))
    (hc : ∀ nd ∈ e.children, (∃ t, nd = .text t ∧ ∀ ch ∈ t.data.toList, IsChildWs ch) ∨
      (∃ x, nd = .comment x) ∨ (∃ b, nd = .snippetBlock b ∧ b.name.name ≠ "children") ∨
      namedSlot nd = true)
    (ha : ¬ HasAttr "children" e.attributes)
    {dflt : Option Js} (hd : d.props.lookup "children" = some dflt) :
    ("children" ∉ props.map (·.1) ∧ "children" ∉ snips.map (·.1)) ∧
      ∃ b, s.lookup "children" = some b ∧ Fallback C dflt b := by
  obtain ⟨c, hcs, _, hat⟩ := g.place
  rw [ho c hcs] at hat
  obtain rfl : pw = false := by
    cases pw with
    | false => rfl
    | true => exact absurd (at_preserved_only hat) (hpre c hcs)
  have hA : ∀ nd ∈ e.children, ¬ IsChild false false nd := by
    rintro nd hnd (⟨t, rfl, h | ⟨ch, h3, h4⟩⟩ | ⟨x, rfl, h⟩ | ⟨h3, h4, h5, h6⟩)
    · cases h
    · rcases hc _ hnd with ⟨t', h5, h6⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ | h
      · cases h5; exact h4 (h6 ch h3)
      · cases h
      · cases h
      · cases h
    · cases h
    · rcases hc _ hnd with ⟨t, h, _⟩ | ⟨x, h⟩ | ⟨b, h, _⟩ | h
      · exact h3 t h
      · exact h4 x h
      · exact h5 b h
      · rw [h6] at h; cases h
  have hB : ¬ HasBlock "children" e := by
    rintro ⟨b, hb, hn⟩
    rcases hc _ hb with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨b', h, hne⟩ | h
    · cases h
    · cases h
    · cases h; exact hne hn
    · cases h
  obtain ⟨h1, h2⟩ := no_children hi g hA hB hd
  obtain ⟨h3, h4⟩ := h2 ha
  exact ⟨⟨h3, h1⟩, h4⟩

/-- **snippet.props.children-attribute.** When the element has an attribute `children` and no direct
    snippet block of this name, the prop is the value of the attribute in the scope of the element
    (when this is undefined, the default value of the child), and the content is not passed, whatever it
    is. -/
theorem children_attribute (hi : Instantiated C P name props snips sc d vals s)
    (g : Origin co pc rc src P name props snips e pw cur f group)
    (ha : HasAttr "children" e.attributes) (hb : ¬ HasBlock "children" e)
    {dflt : Option Js} (hd : d.props.lookup "children" = some dflt) :
    (∃ a v b, .attribute a ∈ e.attributes ∧ a.name = "children" ∧
      attrValue C sc (avalOf a.value) = .ok v ∧ s.lookup "children" = some b ∧
      (if C.isUndefined v then Fallback C dflt b else b = .val v)) ∧
    "children" ∉ snips.map (·.1) := by
  constructor
  · have ha' : HasAttr "children" (prepE pc cur e).attributes := by
      obtain ⟨a, h1, h2⟩ := ha
      refine ⟨a, (kept_iff e a).mpr ⟨h1, fun h => ?_, fun h => hb ?_⟩, h2⟩
      · rw [h2] at h; exact absurd h.2 (by decide)
      · rw [h2] at h; exact (hasBlock_iff _ _).mp h
    obtain ⟨a, v, b, h1, h2⟩ := child_attribute hi g.node ha' hd
    exact ⟨a, v, b, ((kept_iff e a).mp h1).1, h2⟩
  · rw [lowered_names g.node.props, g.node.preserve, names_eq, children_iff]
    rintro (h | ⟨_, h⟩)
    · exact hb h
    · exact h ha

/-! ## Rendering a prop, and updates of the parent -/

/-- **A render tag passes its arguments to the snippet** (snippet.props.named,
    snippet.props.children-explicit): in any scope `s` of the child in which the name `n` is a snippet
    prop, `{@render n(args)}` renders the body of the snippet in the scope `sc` of the component
    element, with the parameters bound to the values that the arguments have in `s`. -/
theorem render_arguments (P : Prog) (C : RCtx V)
    (call : Scope V → List RNode → R V (List (Tree V))) {s sc : Scope V} {n : String} {sid : Nat}
    {def_ : SnipDef} (hs : s.lookup n = some (.snip sid sc)) (hd : P.snip sid = some def_)
    {ps : Js} (hp : def_.params = some ps) {args : List Js} {vs : List V}
    (hv : args.mapM (C.eval s) = .ok vs) {bs : List (String × V)}
    (hb : C.bindParams (contentScope def_.group sc) ps vs = .ok bs) (opt : Bool) :
    rNode P C call s (.render n args opt) = call (valBinds bs ++ contentScope def_.group sc) def_.body := by
  unfold contentScope at hb ⊢
  simp only [rNode, hs, hd, hv, snippetScope, hp, hb, bind, Except.bind, pure, Except.pure]

/-- **snippet.props.children-reactive** (and "renders the implicit children content" of
    snippet.props.children). The child renders `children` between any other nodes `pre` and `post` of
    its template, `s1` being the scope of its root fragment, in which `children` is still the prop.
    There is one body, the lowered content, such that for every scope `sc` of the parent the DOM of the
    instance has at the place of the render tag what the content renders in `sc`: after the creation in
    `sc`, and after an update from any earlier scope to `sc`. `g`, `p` and `i` name the instance;
    `is` is any well-formed instance (`mount_wf`, `update_wf`). -/
theorem children_live (g : Origin co pc rc src P name props snips e pw cur f group)
    (hin : InProgram P (.comp name props snips)) (hcomp : P.comp name = some d)
    (hc : ∃ nd ∈ e.children, IsChild pw pc nd) (ha : ¬ HasAttr "children" e.attributes)
    {dflt : Option Js} (hdp : d.props.lookup "children" = some dflt) {o : Bool} {pre post : List RNode}
    (hb : d.body = pre ++ .render "children" [] o :: post) :
    ∃ body, (∃ m s₁ s₂, lowerFragU ((src.map (prepSrc pc)).map (·.name)) rc m f .rootLike
        (prepKids pc cur false (contentNodes e.children)) s₁ = .ok (body, s₂)) ∧
      ∀ (sc : Scope V) (vals : List (String × V)) (s s1 : Scope V),
        props.mapM (fun (n, a) => do
          let v ← attrValue C sc a
          pure (n, v) : String × AVal → R V (String × V)) = .ok vals →
        propScope C sc d vals snips = .ok s → fragScope C s d.body = .ok s1 →
        s1.lookup "children" = s.lookup "children" →
        ∀ (n g : Nat) (p : List Nat) (i : Nat),
          let dom : R V (List (Tree V)) := do
            let a ← rList P C (render P C n) s1 pre
            let c ← render P C n (contentScope group sc) body
            let b ← rList P C (render P C n) s1 post
            pure (a ++ c ++ b)
          (mList P C g (mount P C g (n + 1)) p i sc [.comp name props snips]).map Inst.viewL = dom ∧
          ∀ is, WFs P [.comp name props snips] is → Inst.healthyL is = true →
            (uList P C g (mount P C g (n + 1)) (update P C g (n + 1)) p i sc [.comp name props snips]
              is).map Inst.viewL = dom := by
  obtain ⟨h4, h5⟩ := counts_prep (cur := cur) hc ha
  obtain ⟨sid, def_, _, h1, h2, h3⟩ := content_prop g.node.props (by rw [g.node.preserve]; exact h4) h5
  rw [content_kids ha] at h3
  obtain ⟨hp, hg, hl⟩ := h3
  refine ⟨def_.body, hl, fun sc vals s s1 hv hs hf hch n gg p i => ?_⟩
  have hi : Instantiated C P name props snips sc d vals s := ⟨hin, hcomp, hv, hs⟩
  obtain ⟨sid', def', h6, h7, _⟩ := child_content hi g.node h4 h5 hdp
  have hsid : sid' = sid := by
    obtain ⟨b, h8, h9⟩ := Pkg15Components05.propScope_lookup hs hdp
    have hvals := Pkg15Components05.values_lookup (C := C) (sc := sc) "children" hv
    rw [Pkg15Components05.lookup_none_iff.mpr
      (fun h => h5 ((compProps_mem g.node.props.attrs _).mp h))] at hvals
    unfold Pkg15Components05.PropBind at h9
    rw [hvals, h1] at h9
    simp only at h9
    rw [h6, h9] at h8
    cases h8; rfl
  subst hsid
  have hdom : instanceDom P C (n + 1) sc d props snips = (do
      let a ← rList P C (render P C n) s1 pre
      let c ← render P C n (contentScope group sc) def_.body
      let b ← rList P C (render P C n) s1 post
      pure (a ++ c ++ b)) := by
    unfold instanceDom
    rw [hv]
    simp only [bind, Except.bind, hs, render, hf]
    rw [hb, Pkg15Components05.rList_append]
    simp only [rList, Pkg15Components05.content_rendered P C (render P C n)
      (show s1.lookup "children" = some (.snip sid' sc) by rw [hch, h6]) h2 hp o, hg]
    cases rList P C (render P C n) s1 pre with
    | error e => rfl
    | ok a =>
      cases render P C n (contentScope group sc) def_.body with
      | error e => rfl
      | ok c =>
        cases rList P C (render P C n) s1 post with
        | error e => rfl
        | ok b => simp [bind, Except.bind, pure, Except.pure]
  have hone : ∀ x : R V (List (Tree V)), (do
      let a ← rList P C (render P C (n + 1)) sc []
      let c ← x
      let b ← rList P C (render P C (n + 1)) sc []
      pure (a ++ c ++ b)) = x := by
    intro x; cases x <;> simp [rList, bind, Except.bind, pure, Except.pure]
  constructor
  · have := Pkg15Components05.mount_in_place P C gg (n + 1) p i sc [] [] (props := props)
      (snips := snips) hcomp
    rw [hone] at this
    exact this.trans hdom
  · intro is hw hh
    have := Pkg15Components05.update_in_place P C gg (n + 1) p i sc [] [] (props := props)
      (snips := snips) hcomp is hw hh
    rw [hone] at this
    exact this.trans hdom

/-- One snippet of the program is the content of the element, and it is the prop `children` in every
    scope of the parent (snippet.props.children, snippet.props.children-reactive). -/
theorem content_bound (g : Origin co pc rc src P name props snips e pw cur f group)
    (hin : InProgram P (.comp name props snips)) (hcomp : P.comp name = some d)
    (hc : ∃ nd ∈ e.children, IsChild pw pc nd) (ha : ¬ HasAttr "children" e.attributes)
    {dflt : Option Js} (hdp : d.props.lookup "children" = some dflt) :
    ∃ sid def_, P.snip sid = some def_ ∧
      Entry ((src.map (prepSrc pc)).map (·.name)) rc f none group
        (prepKids pc cur false (contentNodes e.children)) def_ ∧
      ∀ (sc : Scope V) (vals : List (String × V)) (s : Scope V),
        props.mapM (fun (n, a) => do
          let v ← attrValue C sc a
          pure (n, v) : String × AVal → R V (String × V)) = .ok vals →
        propScope C sc d vals snips = .ok s → s.lookup "children" = some (.snip sid sc) := by
  obtain ⟨h4, h5⟩ := counts_prep (cur := cur) hc ha
  obtain ⟨sid, def_, _, h1, h2, h3⟩ := content_prop g.node.props (by rw [g.node.preserve]; exact h4) h5
  rw [content_kids ha] at h3
  refine ⟨sid, def_, h2, h3, fun sc vals s hv hs => ?_⟩
  obtain ⟨sid', def', h6, h7, _⟩ := child_content ⟨hin, hcomp, hv, hs⟩ g.node h4 h5 hdp
  obtain ⟨b, h8, h9⟩ := Pkg15Components05.propScope_lookup hs hdp
  have hvals := Pkg15Components05.values_lookup (C := C) (sc := sc) "children" hv
  rw [Pkg15Components05.lookup_none_iff.mpr
    (fun h => h5 ((compProps_mem g.node.props.attrs _).mp h))] at hvals
  unfold Pkg15Components05.PropBind at h9
  rw [hvals, h1] at h9
  simp only at h9
  rw [h8, h9]

/-- **snippet.props.children-reactive for a render tag at any place of the child**: also in a block, in
    an element, in the content of another component or in a snippet of the child. There is one body, the
    lowered content, such that for every scope `sc` of the parent
    * in every scope of the child in which `children` is still the prop, `{@render children()}` gives
      the DOM of this body in the scope `sc` of the element, whatever the names of the child are;
    * the DOM of the instance is what the template of the child renders for these props, after the
      creation in `sc` and after an update from any earlier scope to `sc`.
    So no render tag of the child shows the content of an earlier state of the parent. -/
theorem children_live_anywhere (g : Origin co pc rc src P name props snips e pw cur f group)
    (hin : InProgram P (.comp name props snips)) (hcomp : P.comp name = some d)
    (hc : ∃ nd ∈ e.children, IsChild pw pc nd) (ha : ¬ HasAttr "children" e.attributes)
    {dflt : Option Js} (hdp : d.props.lookup "children" = some dflt) :
    ∃ body, (∃ m s₁ s₂, lowerFragU ((src.map (prepSrc pc)).map (·.name)) rc m f .rootLike
        (prepKids pc cur false (contentNodes e.children)) s₁ = .ok (body, s₂)) ∧
      ∀ (sc : Scope V) (vals : List (String × V)) (s : Scope V),
        props.mapM (fun (n, a) => do
          let v ← attrValue C sc a
          pure (n, v) : String × AVal → R V (String × V)) = .ok vals →
        propScope C sc d vals snips = .ok s →
        (∀ (s' : Scope V) (o : Bool) (n : Nat), s'.lookup "children" = s.lookup "children" →
          rNode P C (render P C n) s' (.render "children" [] o) =
            render P C n (contentScope group sc) body) ∧
        ∀ (n g : Nat) (p : List Nat) (i : Nat),
          (mList P C g (mount P C g n) p i sc [.comp name props snips]).map Inst.viewL =
            render P C n s d.body ∧
          ∀ is, WFs P [.comp name props snips] is → Inst.healthyL is = true →
            (uList P C g (mount P C g n) (update P C g n) p i sc [.comp name props snips] is).map
              Inst.viewL = render P C n s d.body := by
  obtain ⟨sid, def_, h2, ⟨hp, hg, hl⟩, hb⟩ := content_bound (C := C) g hin hcomp hc ha hdp
  refine ⟨def_.body, hl, fun sc vals s hv hs => ⟨fun s' o n hs' => ?_, fun n gg p i => ?_⟩⟩
  · rw [Pkg15Components05.content_rendered P C (render P C n)
      (show s'.lookup "children" = some (.snip sid sc) by rw [hs', hb sc vals s hv hs]) h2 hp o, hg]
  · have hdom : instanceDom P C n sc d props snips = render P C n s d.body := by
      unfold instanceDom
      rw [hv]
      simp only [bind, Except.bind, hs]
    have hone : ∀ x : R V (List (Tree V)), (do
        let a ← rList P C (render P C n) sc []
        let c ← x
        let b ← rList P C (render P C n) sc []
        pure (a ++ c ++ b)) = x := by
      intro x; cases x <;> simp [rList, bind, Except.bind, pure, Except.pure]
    constructor
    · have := Pkg15Components05.mount_in_place P C gg n p i sc [] [] (props := props)
        (snips := snips) hcomp
      rw [hone] at this
      exact this.trans hdom
    · intro is hw hh
      have := Pkg15Components05.update_in_place P C gg n p i sc [] [] (props := props)
        (snips := snips) hcomp is hw hh
      rw [hone] at this
      exact this.trans hdom

end

end SvelteRender.Pkg10TemplateTags07
