/-
  Annex D.6, package 15-components-05 (sec-annex-d-render-pkg-15-components-05): which props the
  snippet blocks and the content of a component element give.

  `progOf` lowers the templates of a program, as the command `component-content` runs it.
  `program_component` says that every component node of the program, at any depth and in every
  snippet body, comes from a component element of one of the templates, with the props of
  `CompProps`. The other theorems read the requirements from `CompProps`:

  * `children_iff`: the element has a prop `children` exactly when it has an attribute or a direct
    snippet block of this name, or content that counts (component.props.children,
    component.props.children-absent, component.props.children-preserve-whitespace);
  * `snippetProp_iff`, `snippet_prop`: the names and the values of the snippet props
    (component.props.snippets);
  * `content_prop`: the content as the value of `children` (component.props.children), also next to a
    snippet block of this name (component.props.children-preserve-whitespace);
  * `attribute_prop`: the attribute `children` (component.props.children-attribute).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components05Elements

namespace SvelteRender.Pkg15Components05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower
open SvelteRender.Rows (ChildFrag RChild CompileRun resolveRun lowerComponentCo rootCtxCo)

/-! ## Programs -/

/-- A component of a program before lowering: its name, the props that it declares with `$props()`
    and their default values, and its template (sec-component-instantiation). -/
structure CompSrc where
  name : String
  props : List (String × Option Js)
  fragment : List Node

/-- Whether the component is compiled with white space preserved (ResolveComponentOptions,
    sec-resolvecomponentoptions; component.props.children-preserve-whitespace). -/
def optOf (co : CompileRun) (c : CompSrc) : Bool := (resolveRun co c.fragment).preserveWhitespace

/-- Lower the templates of the components, in order, with one snippet table
    (sec-annex-d-render-executable). -/
def lowerSrcs (co : CompileRun) (names : List String)
    (rc : Js → Option (String × List Js × Bool)) : List CompSrc → LM (List (String × CompDef))
  | [] => pure []
  | c :: cs => do
    let body ← lowerComponentCo co names rc c.fragment
    let rest ← lowerSrcs co names rc cs
    pure ((c.name, { props := c.props, body := body }) :: rest)

/-- The program of a list of components (sec-annex-d-render-executable). -/
def progOf (co : CompileRun) (rc : Js → Option (String × List Js × Bool)) (src : List CompSrc) :
    Except String Prog := do
  let (comps, st) ← lowerSrcs co (src.map (·.name)) rc src {}
  pure { snippets := st.snippets, comps := comps }

/-- A node occurs in a program: in the body of a component or of a snippet, at any depth. -/
def InProgram (P : Prog) (n : RNode) : Prop :=
  (∃ p ∈ P.comps, NodeIn p.2.body n) ∨ ∃ p ∈ P.snippets, NodeIn p.2.body n

section
variable {co : CompileRun} {rc : Js → Option (String × List Js × Bool)}

theorem root_inT (co : CompileRun) (tmpl : List Node) :
    InT (resolveRun co tmpl).preserveWhitespace tmpl (rootCtxCo co tmpl) tmpl :=
  fun _ _ h => h

theorem srcs_keep (names : List String) : ∀ cs, Keeps (lowerSrcs co names rc cs)
  | [] => keeps_pure _
  | c :: cs => by
    simp only [lowerSrcs]
    exact keeps_bind ((keep_all 100000).frag _ _ _) fun _ =>
      keeps_bind (srcs_keep names cs) fun _ => keeps_pure _

theorem srcs_ok (names : List String) (T : List (Nat × SnipDef)) :
    ∀ (cs : List CompSrc) (s : LState) (ds : List (String × CompDef)) (s' : LState),
      lowerSrcs co names rc cs s = .ok (ds, s') → Fresh s → s'.snippets <+: T →
      (∀ p ∈ s'.snippets, p ∈ s.snippets ∨ ∃ c ∈ cs,
        AllC names rc (optOf co c) c.fragment T p.2.body) ∧
      (∀ p ∈ ds, ∃ c ∈ cs, p.1 = c.name ∧ p.2.props = c.props ∧
        AllC names rc (optOf co c) c.fragment T p.2.body)
  | [], s, ds, s', h, _, _ => by
    simp only [lowerSrcs] at h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨fun p hp => .inl hp, fun p hp => by cases hp⟩
  | c :: cs, s, ds, s', h, hf, hT => by
    simp only [lowerSrcs] at h
    obtain ⟨body, s1, h1, h2⟩ := bind_ok.mp h
    obtain ⟨rest, s2, h3, h4⟩ := bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h4
    have x1 := (keep_all (comps := names) (rc := rc) 100000).frag _ _ _ _ _ _ h1
    have x2 := srcs_keep names cs _ _ _ h3
    obtain ⟨r1, hb⟩ := ((g_all (comps := names) (rc := rc) (opt := optOf co c)
      (tmpl := c.fragment) (T := T) 100000).frag True _ _ _
        (fun _ => root_inT co c.fragment)).2 trivial _ _ _ h1 hf (x2.prefix.trans hT)
    obtain ⟨r2, hr⟩ := srcs_ok names T cs _ _ _ h3 (x1.fresh hf) hT
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases r2 p hp with hp | ⟨c', hc', h⟩
      · exact (r1 p hp).imp id fun h => ⟨c, List.mem_cons_self, h⟩
      · exact .inr ⟨c', List.mem_cons_of_mem _ hc', h⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨c, List.mem_cons_self, rfl, rfl, hb⟩
      · obtain ⟨c', hc', h⟩ := hr p hp
        exact ⟨c', List.mem_cons_of_mem _ hc', h⟩

/-- **Every component node of a program is a component element of a template**
    (component.props.snippets, component.props.children): the node has the props that `CompProps`
    gives for the element, with the snippet table of the program. -/
theorem program_component {src : List CompSrc} {P : Prog} (hP : progOf co rc src = .ok P)
    {name : String} {props : List (String × AVal)} {snips : List (String × Nat)}
    (h : InProgram P (.comp name props snips)) :
    ∃ c ∈ src, CompOf (src.map (·.name)) rc (optOf co c) c.fragment P.snippets name props snips := by
  unfold progOf at hP
  cases hr : lowerSrcs co (src.map (·.name)) rc src {} with
  | error e => rw [hr] at hP; cases hP
  | ok r =>
    obtain ⟨ds, st⟩ := r
    rw [hr] at hP
    cases hP
    obtain ⟨h1, h2⟩ := srcs_ok _ st.snippets src {} ds st hr fresh_init (List.prefix_refl _)
    rcases h with ⟨p, hp, hin⟩ | ⟨p, hp, hin⟩
    · obtain ⟨c, hc, _, _, ha⟩ := h2 p hp
      exact ⟨c, hc, ha _ _ _ hin⟩
    · rcases h1 p hp with h | ⟨c, hc, ha⟩
      · cases h
      · exact ⟨c, hc, ha _ _ _ hin⟩

end

/-! ## Children white space and content -/

/-- The characters of children white space (component.props.children-absent): U+0020, U+0009, U+000A
    and U+000D, and no others; U+00A0 is content. -/
def IsChildWs (c : Char) : Prop :=
  c.toNat = 0x20 ∨ c.toNat = 0x09 ∨ c.toNat = 0x0A ∨ c.toNat = 0x0D

theorem isWs_iff (c : Char) : isWs c = true ↔ IsChildWs c := by
  have h : ∀ d : Char, c = d ↔ c.toNat = d.toNat := fun d =>
    ⟨fun h => by rw [h], fun h => Char.ext (UInt32.toNat_inj.mp h)⟩
  simp only [isWs, IsChildWs, Bool.or_eq_true, beq_iff_eq, h]
  simp only [show (' ' : Char).toNat = 0x20 from rfl, show ('\t' : Char).toNat = 0x09 from rfl,
    show ('\r' : Char).toNat = 0x0D from rfl, show ('\n' : Char).toNat = 0x0A from rfl]
  omega

/-- A direct child of a component element counts as content (component.props.children,
    component.props.children-absent, component.props.children-preserve-whitespace): a node that is
    neither a snippet block, nor a comment, nor a text node; or a text node, if white space is
    preserved or the text has a character that is not children white space. -/
def Counts (preserve : Bool) (nd : Node) : Prop :=
  (∃ t, nd = .text t ∧ (preserve = true ∨ ∃ c ∈ t.data.toList, ¬ IsChildWs c)) ∨
    ((∀ t, nd ≠ .text t) ∧ (∀ b, nd ≠ .snippetBlock b) ∧ ∀ d, nd ≠ .comment d)

theorem allWs_false_iff (s : String) :
    s.toList.all isWs = false ↔ ∃ c ∈ s.toList, ¬ IsChildWs c := by
  rw [List.all_eq_false]
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, fun hw => h ((isWs_iff c).mpr hw)⟩
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, fun hw => h ((isWs_iff c).mp hw)⟩

theorem isContentN_iff (preserve : Bool) (nd : Node) :
    isContentN preserve nd = true ↔ Counts preserve nd := by
  cases nd with
  | text t =>
    simp only [isContentN, Bool.or_eq_true, Bool.not_eq_true', allWs_false_iff]
    constructor
    · intro h; exact .inl ⟨t, rfl, h⟩
    · rintro (⟨_, h, h'⟩ | ⟨h, _⟩)
      · cases h; exact h'
      · exact absurd rfl (h t)
  | snippetBlock b =>
    simp only [isContentN, Bool.false_eq_true, false_iff]
    rintro (⟨_, h, _⟩ | ⟨_, h, _⟩)
    · cases h
    · exact absurd rfl (h b)
  | comment d =>
    simp only [isContentN, Bool.false_eq_true, false_iff]
    rintro (⟨_, h, _⟩ | ⟨_, _, h⟩)
    · cases h
    · exact absurd rfl (h d)
  | _ =>
    simp only [isContentN, true_iff]
    exact .inr ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- An attribute of the given name is in the start tag (sec-attributes-syntax). -/
def HasAttr (name : String) (items : List AttrItem) : Prop :=
  ∃ a, .attribute a ∈ items ∧ a.name = name

theorem any_named_iff (name : String) (items : List AttrItem) :
    items.any (isAttrNamed name) = true ↔ HasAttr name items := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨it, hit, h⟩
    cases it <;> simp only [isAttrNamed, beq_iff_eq, Bool.false_eq_true] at h
    exact ⟨_, hit, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ha, by simpa [isAttrNamed] using h⟩

/-- When a component element passes its content (sec-createcomponentprops step 5). -/
theorem passesContent_iff (preserve : Bool) (items : List AttrItem) (children : List Node) :
    passesContent preserve items children = true ↔
      (∃ nd ∈ children, Counts preserve nd) ∧ ¬ HasAttr "children" items := by
  unfold passesContent
  rw [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, any_named_iff]
  constructor
  · rintro ⟨⟨nd, h, hc⟩, h2⟩; exact ⟨⟨nd, h, (isContentN_iff _ _).mp hc⟩, h2⟩
  · rintro ⟨⟨nd, h, hc⟩, h2⟩; exact ⟨⟨nd, h, (isContentN_iff _ _).mpr hc⟩, h2⟩

/-- The snippet blocks among the nodes are the nodes that are snippet blocks, not those of nested
    nodes (component.props.snippets: a block nested deeper is not a prop). -/
theorem mem_blocksOf {b : SnippetBlock} {ns : List Node} :
    b ∈ blocksOf ns ↔ .snippetBlock b ∈ ns := by
  unfold blocksOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨nd, h, he⟩
    cases nd <;> simp only [Option.some.injEq, reduceCtorEq] at he
    subst he; exact h
  · intro h; exact ⟨_, h, rfl⟩

theorem compProps_mem : ∀ {items : List AttrItem} {props : List (String × AVal)},
    compProps items = .ok props → ∀ n, n ∈ props.map (·.1) ↔ HasAttr n items
  | [], props, h, n => by cases h; simp [HasAttr]
  | .attribute a :: as, props, h, n => by
    simp only [compProps] at h
    split at h
    · cases h
    · cases hr : compProps as with
      | error e => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; cases h
        have ih := compProps_mem hr n
        simp only [List.map_cons, List.mem_cons, ih, HasAttr]
        constructor
        · rintro (rfl | ⟨a', h, e⟩)
          · exact ⟨a, .inl rfl, rfl⟩
          · exact ⟨a', .inr h, e⟩
        · rintro ⟨a', h | h, e⟩
          · cases h; exact .inl e.symm
          · exact .inr ⟨a', h, e⟩
  | .attach _ _ :: as, props, h, n => by
    simp only [compProps] at h
    have ih := compProps_mem h n
    rw [ih]
    simp [HasAttr]
  | .directive d :: _, _, h, _ => by simp only [compProps] at h; cases h
  | .spread _ _ :: _, _, h, _ => by simp only [compProps] at h; cases h

/-- The value of an attribute prop is that of the first attribute of its name; there is only one
    (component.attr.duplicate). -/
theorem compProps_lookup : ∀ {items : List AttrItem} {props : List (String × AVal)},
    compProps items = .ok props → ∀ n v, props.lookup n = some v →
      ∃ a, .attribute a ∈ items ∧ a.name = n ∧ v = avalOf a.value
  | [], props, h, n, v, hl => by cases h; cases hl
  | .attribute a :: as, props, h, n, v, hl => by
    simp only [compProps] at h
    split at h
    · cases h
    · cases hr : compProps as with
      | error e => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; cases h
        rw [List.lookup_cons] at hl
        split at hl
        · rename_i hn
          cases hl
          exact ⟨a, List.mem_cons_self, (beq_iff_eq.mp hn).symm, rfl⟩
        · obtain ⟨a', h1, h2⟩ := compProps_lookup hr n v hl
          exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩
  | .attach _ _ :: as, props, h, n, v, hl => by
    simp only [compProps] at h
    obtain ⟨a', h1, h2⟩ := compProps_lookup h n v hl
    exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩
  | .directive d :: _, _, h, _, _, _ => by simp only [compProps] at h; cases h
  | .spread _ _ :: _, _, h, _, _, _ => by simp only [compProps] at h; cases h

/-! ## The requirements on the props of a component element -/

section
variable {comps : List String} {rc : Js → Option (String × List Js × Bool)}
  {T : List (Nat × SnipDef)} {e : Element} {f : FCtx} {group snips : List (String × Nat)}
  {props : List (String × AVal)}

theorem mem_names {l : List (String × Nat)} {m : String} : m ∈ l.map (·.1) ↔ ∃ i, (m, i) ∈ l := by
  simp

theorem lookup_isSome_iff {β : Type} {l : List (String × β)} {m : String} :
    (∃ i, l.lookup m = some i) ↔ m ∈ l.map (·.1) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a, i⟩ := p
    rw [List.lookup_cons]
    by_cases h : m = a
    · subst h; simp
    · have h' : (m == a) = false := by simpa using h
      simp only [h', List.map_cons, List.mem_cons, ih]
      simp [h]

/-- **The names of the snippet props** (component.props.snippets): a name is that of a snippet prop
    exactly when a direct child of the element is a snippet block of this name, or the name is
    `children` and the element passes its content. A snippet block nested deeper gives none. -/
theorem snippetProp_iff (h : CompProps comps rc T e f group props snips) (m : String) :
    m ∈ snips.map (·.1) ↔ (∃ b, .snippetBlock b ∈ e.children ∧ b.name.name = m) ∨
      (m = "children" ∧ passesContent f.preserve e.attributes e.children = true) := by
  have hg : m ∈ group.map (·.1) ↔ ∃ b, .snippetBlock b ∈ e.children ∧ b.name.name = m := by
    rw [h.names, snippetNames, List.mem_map]
    simp only [mem_blocksOf]
  cases hp : passesContent f.preserve e.attributes e.children with
  | false => rw [h.noContent hp, hg]; simp
  | true =>
    obtain ⟨i, d, hs, _⟩ := h.content hp
    rw [← hg, hs]
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton,
      and_true, mem_names, List.mem_filter]
    by_cases hm : m = "children"
    · simp [hm]
    · simp [hm]

theorem lookup_filter_ne {l : List (String × Nat)} {m k : String} (h : m ≠ k) :
    (l.filter (fun g => g.1 != k)).lookup m = l.lookup m := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, i⟩ := p
    rw [List.filter_cons]
    by_cases ha : a = k
    · subst ha
      have : (m == a) = false := by simpa using h
      simp [List.lookup_cons, this, ih]
    · simp only [bne_iff_ne, ne_eq, ha, not_false_eq_true, ↓reduceIte, List.lookup_cons, ih]

/-- **The value of a snippet prop** (component.props.snippets): the prop with the name of a direct
    snippet block is the snippet of this block, with its parameters and its body, unless the content
    replaces a block named `children` (snippet.props.children-override). Two snippet blocks of one
    element cannot have the same name (snippet.duplicate). -/
theorem snippet_prop (h : CompProps comps rc T e f group props snips)
    (hnd : (snippetNames e.children).Nodup) {b : SnippetBlock} (hb : .snippetBlock b ∈ e.children)
    (hn : b.name.name ≠ "children" ∨ passesContent f.preserve e.attributes e.children = false) :
    ∃ i d, snips.lookup b.name.name = some i ∧ T.lookup i = some d ∧
      Entry comps rc f (paramsOf b.parameters) group b.body d := by
  obtain ⟨i, d, h1, h2, h3⟩ := h.blocks hnd b (mem_blocksOf.mpr hb)
  refine ⟨i, d, ?_, h2, h3⟩
  cases hp : passesContent f.preserve e.attributes e.children with
  | false => rw [h.noContent hp, h1]
  | true =>
    obtain ⟨j, _, hs, _⟩ := h.content hp
    have hne : b.name.name ≠ "children" := hn.elim id (fun h => by rw [hp] at h; cases h)
    rw [hs, List.lookup_append, lookup_filter_ne hne, h1]; rfl

/-- **The content as a prop** (component.props.children, component.props.children-preserve-whitespace):
    when the element has content that counts and no attribute `children`, its only snippet prop named
    `children` is a snippet without parameters whose body is the content, even if a snippet block has
    this name. -/
theorem content_prop (h : CompProps comps rc T e f group props snips)
    (hc : ∃ nd ∈ e.children, Counts f.preserve nd) (ha : ¬ HasAttr "children" e.attributes) :
    ∃ i d, snips.filter (fun g => g.1 == "children") = [("children", i)] ∧
      snips.lookup "children" = some i ∧ T.lookup i = some d ∧
      Entry comps rc f none group (contentOf e.children) d := by
  obtain ⟨i, d, hs, h1, h2⟩ := h.content ((passesContent_iff _ _ _).mpr ⟨hc, ha⟩)
  refine ⟨i, d, ?_, ?_, h1, h2⟩
  · rw [hs, List.filter_append, List.filter_filter]
    have : (group.filter fun a => (a.1 == "children" && a.1 != "children")) = [] := by
      rw [List.filter_eq_nil_iff]; intro a _; simp
    rw [this]; simp
  · rw [hs, List.lookup_append]
    have : (group.filter fun g => g.1 != "children").lookup "children" = none := by
      cases hl : (group.filter fun g => g.1 != "children").lookup "children" with
      | none => rfl
      | some j =>
        have := lookup_isSome_iff.mp ⟨j, hl⟩
        simp [mem_names, List.mem_filter] at this
    rw [this]; simp

/-- **When a component element has a `children` prop** (component.props.children-absent, with
    component.props.children, component.props.children-preserve-whitespace,
    component.props.children-attribute and component.props.snippets): exactly when it has an attribute
    named `children`, or a direct child is a snippet block named `children`, or a direct child counts
    as content. So with children white space, comments and other snippet blocks only, there is
    none, unless white space is preserved. -/
theorem children_iff (h : CompProps comps rc T e f group props snips) :
    ("children" ∈ props.map (·.1) ∨ "children" ∈ snips.map (·.1)) ↔
      HasAttr "children" e.attributes ∨
      (∃ b, .snippetBlock b ∈ e.children ∧ b.name.name = "children") ∨
      ∃ nd ∈ e.children, Counts f.preserve nd := by
  rw [compProps_mem h.attrs, snippetProp_iff h, passesContent_iff]
  by_cases ha : HasAttr "children" e.attributes <;> simp [ha]

/-- **The attribute `children`** (component.props.children-attribute): the prop is the value of the
    attribute, and the content is not passed: every snippet prop is a direct snippet block. -/
theorem attribute_prop (h : CompProps comps rc T e f group props snips)
    (ha : HasAttr "children" e.attributes) :
    (∃ a, .attribute a ∈ e.attributes ∧ a.name = "children" ∧
      props.lookup "children" = some (avalOf a.value)) ∧ snips = group := by
  constructor
  · obtain ⟨v, hv⟩ := lookup_isSome_iff.mpr ((compProps_mem h.attrs "children").mpr ha)
    obtain ⟨a, h1, h2, rfl⟩ := compProps_lookup h.attrs _ _ hv
    exact ⟨a, h1, h2, hv⟩
  · refine h.noContent ?_
    rw [← Bool.not_eq_true, passesContent_iff]
    exact fun hc => hc.2 ha

end

end SvelteRender.Pkg15Components05
