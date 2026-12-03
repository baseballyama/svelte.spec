/-
  Annex D.8 (SvelteStyle): how the style sheet reaches the document (sec-css-output): external
  style sheets, AppendStyles on the client and the `head` of server rendering; nested `style`
  elements (sec-nested-style-elements); component custom properties and their wrapper element
  (sec-component-custom-properties). With their theorems.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullSheet

namespace SvelteStyle

/-! ## Injected style sheets on the client -/

/-- The root node of the node at which a component instance is inserted
    (step 1 of AppendStyles, sec-css-output-injected-client): a Document, a ShadowRoot, or a node
    that is in neither (detached, in a DocumentFragment), with its node document. Documents and
    shadow roots are identified by numbers; document 0 is the global `document`. -/
inductive RootOf where
  | document (d : Nat)
  | shadow (s : Nat)
  | detached (d : Nat)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- Where AppendStyles puts the style element: the head of a document, or a shadow root
    (sec-css-output-injected-client). -/
inductive StyleTarget where
  | head (d : Nat)
  | shadow (s : Nat)
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- Steps 2 to 4 of AppendStyles (sec-css-output-injected-client): a shadow root, the head of the
    document, or the head of the node document of a detached node. -/
def appendTarget : RootOf → StyleTarget
  | .document d => .head d
  | .shadow s => .shadow s
  | .detached d => .head d

/-- The style elements that components added: the target and the component whose effective style
    sheet it holds, in insertion order (sec-css-output). -/
abbrev Injected := List (StyleTarget × Nat)

/-- AppendStyles(anchor, component) (sec-css-output-injected-client): step 5 appends a style
    element for the component to the target unless one is there already. -/
def appendStyles (st : Injected) (comp : Nat) (root : RootOf) : Injected :=
  if st.contains (appendTarget root, comp) then st else st ++ [(appendTarget root, comp)]

/-- What happens to a document: a component instance is mounted (compiled with `css: "injected"`
    or `"external"`) or destroyed (sec-css-output). -/
inductive CssOp where
  | mount (comp : Nat) (injected : Bool) (root : RootOf)
  | destroy (comp : Nat) (root : RootOf)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The effect of an operation on the style elements (css.output.external, css.injected.client,
    css.injected.persist): only the mount of an injected component runs AppendStyles. -/
def cssStep (st : Injected) : CssOp → Injected
  | .mount c true r => appendStyles st c r
  | .mount _ false _ => st
  | .destroy _ _ => st

/-- The style elements after a sequence of operations (sec-css-output). -/
def cssRunOps (st : Injected) (ops : List CssOp) : Injected := ops.foldl cssStep st

theorem appendStyles_mem (st : Injected) (c : Nat) (r : RootOf) :
    (appendTarget r, c) ∈ appendStyles st c r := by
  unfold appendStyles; split
  · rename_i h; exact List.contains_iff_mem.mp h
  · simp

theorem appendStyles_mono (st : Injected) (c : Nat) (r : RootOf) :
    ∀ x ∈ st, x ∈ appendStyles st c r := by
  intro x hx; unfold appendStyles; split
  · exact hx
  · exact List.mem_append_left _ hx

theorem cssRunOps_mono : ∀ (ops : List CssOp) (st : Injected), ∀ x ∈ st, x ∈ cssRunOps st ops := by
  intro ops
  induction ops with
  | nil => intro st x hx; exact hx
  | cons op ops ih =>
    intro st x hx
    apply ih
    cases op with
    | mount c inj r => cases inj <;> simp only [cssStep] <;> first | exact hx | exact appendStyles_mono _ _ _ x hx
    | destroy => exact hx

/-- **Theorem (css.injected.client, css.injected.persist, css.injected.per-component,
    css.injected.shadow-root, css.injected.detached, css.injected.other-document).** After an
    injected component is mounted at a node whose root is `r`, the target of `r` (the shadow root,
    the head of the document, or the head of the node document of a detached node) holds a style
    element for it, and keeps it whatever is mounted or destroyed afterwards. -/
theorem injected_present (pre post : List CssOp) (st : Injected) (c : Nat) (r : RootOf) :
    (appendTarget r, c) ∈ cssRunOps st (pre ++ .mount c true r :: post) := by
  simp only [cssRunOps, List.foldl_append, List.foldl_cons]
  exact cssRunOps_mono post _ _ (appendStyles_mem _ _ _)

/-- **Theorem (css.injected.once, css.injected.hydrate).** Starting from style elements without
    duplicates (for example the `head` of a server-rendered page, which has one per component),
    no target ever holds two style elements for the same component, whatever is mounted. -/
theorem cssRunOps_nodup : ∀ (ops : List CssOp) (st : Injected), st.Nodup → (cssRunOps st ops).Nodup := by
  intro ops
  induction ops with
  | nil => intro st h; exact h
  | cons op ops ih =>
    intro st h
    apply ih
    cases op with
    | mount c inj r =>
      cases inj
      · exact h
      · simp only [cssStep, appendStyles]
        split
        · exact h
        · rename_i hn
          rw [List.nodup_append]
          refine ⟨h, by simp, ?_⟩
          intro a ha b hb
          simp at hb; subst hb
          intro he; subst he
          exact hn (List.contains_iff_mem.mpr ha)
    | destroy => exact h

/-- **Theorem (css.output.external).** A component compiled with `css: "external"` never adds a
    style element: operations without injected mounts leave the style elements unchanged. -/
theorem external_none (ops : List CssOp) (st : Injected)
    (h : ∀ op ∈ ops, ∀ c r, op ≠ .mount c true r) : cssRunOps st ops = st := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    simp only [cssRunOps, List.foldl_cons]
    have : cssStep st op = st := by
      cases op with
      | mount c inj r =>
        cases inj
        · rfl
        · exact absurd rfl (h _ (List.mem_cons_self ..) c r)
      | destroy => rfl
    rw [this]
    exact ih st (fun op' hop => h op' (List.mem_cons_of_mem _ hop))

/-- **Theorem (css.injected.other-document, css.injected.shadow-root).** Different documents and
    different shadow roots are different targets, and a shadow root is never a head. -/
theorem appendTarget_ne (r1 r2 : RootOf) (h : appendTarget r1 = appendTarget r2) :
    (∃ d, (r1 = .document d ∨ r1 = .detached d) ∧ (r2 = .document d ∨ r2 = .detached d)) ∨
      (∃ s, r1 = .shadow s ∧ r2 = .shadow s) := by
  cases r1 <;> cases r2 <;> simp_all [appendTarget]

/-! ## Injected style sheets on the server -/

/-- A component rendered on the server: its id, whether it is compiled with `css: "injected"`,
    and whether it is compiled as a custom element (sec-css-output-injected-server). -/
structure ServerComp where
  comp : Nat
  injected : Bool
  customElement : Bool
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The first occurrences of the elements of a list, in order. -/
def firstOcc : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (firstOcc xs).filter (· != x)

theorem mem_firstOcc (a : Nat) : ∀ l, a ∈ firstOcc l ↔ a ∈ l := by
  intro l
  induction l with
  | nil => simp [firstOcc]
  | cons x xs ih =>
    simp only [firstOcc, List.mem_cons, List.mem_filter, ih, bne_iff_ne, ne_eq]
    by_cases h : a = x <;> simp [h]

theorem nodup_firstOcc : ∀ l, (firstOcc l).Nodup := by
  intro l
  induction l with
  | nil => simp [firstOcc]
  | cons x xs ih =>
    simp only [firstOcc, List.nodup_cons, List.mem_filter, bne_self_eq_false, Bool.false_eq_true,
      and_false, not_false_eq_true, true_and]
    exact ih.filter _

/-- The `head` of server rendering (css.injected.server): the rest of the head content, then one
    style element for each component compiled with `css: "injected"` and not as a custom element,
    rendered at least once, in the order of their first render. -/
def serverHead (content : List String) (rendered : List ServerComp) : List (Sum String Nat) :=
  content.map .inl ++ (firstOcc ((rendered.filter fun c => c.injected && !c.customElement).map (·.comp))).map .inr

/-- **Theorem (css.injected.server).** The server `head` has, after its other content, exactly one
    style element for each injected component that was rendered, and none for components compiled
    with `css: "external"` or as custom elements (ce.server.no-css). -/
theorem serverHead_spec (content : List String) (rendered : List ServerComp) (c : Nat) :
    ((serverHead content rendered).count (.inr c) = 1 ↔
      ∃ x ∈ rendered, x.comp = c ∧ x.injected = true ∧ x.customElement = false) ∧
    (serverHead content rendered).take content.length = content.map .inl := by
  constructor
  · simp only [serverHead, List.count_append]
    have h0 : (content.map (Sum.inl : String → Sum String Nat)).count (.inr c) = 0 := by
      simp [List.count_eq_zero]
    rw [h0, Nat.zero_add]
    have hinj : ∀ (l : List Nat), (l.map (Sum.inr : Nat → Sum String Nat)).count (.inr c) = l.count c := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.count_cons, ih]
        by_cases h : x = c <;> simp [h]
    rw [hinj, (nodup_firstOcc _).count]
    simp only [mem_firstOcc]
    have hmem : c ∈ (rendered.filter fun c => c.injected && !c.customElement).map (·.comp) ↔
        ∃ x ∈ rendered, x.comp = c ∧ x.injected = true ∧ x.customElement = false := by
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨x, hx, rfl, h1, h2⟩
      · rintro ⟨x, hx, rfl, h1, h2⟩; exact ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    rw [← hmem]
    split <;> simp_all
  · simp [serverHead]

/-! ## Nested style elements -/

theorem fragElems_mid (o : Node) (fi : Nat) (c : List TFrame) (n : Node) (x : TRef) (ns : List Node) :
    ∀ (pre : List Node) (j : Nat), x ∈ nodeElems (⟨o, fi, j + pre.length⟩ :: c) n →
      x ∈ fragElems o fi c j (pre ++ n :: ns)
  | [], j, h => by simp only [List.nil_append, fragElems, List.mem_append]; left; simpa using h
  | y :: pre, j, h => by
    simp only [List.cons_append, fragElems, List.mem_append]
    right
    exact fragElems_mid o fi c n x ns pre (j + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)

/-- **Theorem (css.nested-style.element).** A nested `style` element (a `style` element inside
    an element of the template, at any position among its children) is an element of the
    component like any other: it is one of the analyzed elements, with the element that contains
    it as its element parent, so the selectors of the component's style sheet are tested against
    it and mark it as scoped when they may match it (sec-nested-style-elements,
    sec-css-analysis-template; `FullExamples.lean` checks `div > style`). -/
theorem nested_style_analyzed (pid id : Nat) (ptag : String) (pas as : List Attr)
    (kids pre post tpre tpost : List Node) :
    (⟨.el id "style" as kids,
      [⟨.el pid ptag pas (pre ++ .el id "style" as kids :: post), 0, pre.length⟩,
       ⟨.root (tpre ++ .el pid ptag pas (pre ++ .el id "style" as kids :: post) :: tpost), 0,
         tpre.length⟩]⟩ : TRef) ∈
      elements (tpre ++ .el pid ptag pas (pre ++ .el id "style" as kids :: post) :: tpost) ∧
    elementParent? [⟨.el pid ptag pas (pre ++ .el id "style" as kids :: post), 0, pre.length⟩,
       ⟨.root (tpre ++ .el pid ptag pas (pre ++ .el id "style" as kids :: post) :: tpost), 0,
         tpre.length⟩] =
      some ⟨.el pid ptag pas (pre ++ .el id "style" as kids :: post),
        [⟨.root (tpre ++ .el pid ptag pas (pre ++ .el id "style" as kids :: post) :: tpost), 0,
          tpre.length⟩]⟩ := by
  refine ⟨?_, by simp [elementParent?, Node.isElement]⟩
  simp only [elements, nodeElems]
  apply fragElems_mid _ 0 [] _ _ tpost tpre 0
  simp only [Nat.zero_add, nodeElems, List.mem_cons]
  right
  apply fragElems_mid _ 0 _ _ _ post pre 0
  simp [nodeElems]

/-! ## Component custom properties -/

/-- The namespace of the position of a component (sec-component-custom-properties). -/
inductive CpNs where
  | html
  | svg
  | mathml
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- An attribute of a component element whose name starts with `--` is a custom property
    attribute (sec-component-custom-properties). -/
def isCustomProp (n : String) : Bool := startsWith' "--" n

/-- The props passed to the component: the attributes that are not custom property attributes
    (css.custom-property.not-prop). -/
def propsPassed {α : Type} (attrs : List (String × α)) : List (String × α) :=
  attrs.filter fun a => !isCustomProp a.1

/-- The wrapper element (sec-component-custom-properties-client): a `g` element without other
    attributes in an SVG position, an element `svelte-css-wrapper` whose `style` initially is
    `display: contents` otherwise; none without custom property attributes. -/
structure Wrapper where
  tag : String
  ns : CpNs
  style : List (String × String)
deriving Repr, BEq, Inhabited

/-- The wrapper of a component with the attributes `attrs` at a position of namespace `ns`
    (css.custom-property.wrapper, css.custom-property.svg, css.custom-property.mathml). -/
def wrapperOf {α : Type} (ns : CpNs) (attrs : List (String × α)) : Option Wrapper :=
  if attrs.any (fun a => isCustomProp a.1) then
    some (match ns with
      | .svg => ⟨"g", .svg, []⟩
      | ns => ⟨"svelte-css-wrapper", ns, [("display", "contents")]⟩)
  else none

/-- `style.removeProperty(n)` on an inline style (CSSOM). -/
def removeProp (st : List (String × String)) (n : String) : List (String × String) :=
  st.filter (·.1 != n)

/-- `style.setProperty(n, v)` on an inline style (CSSOM): afterwards `n` has the value `v` (the
    position of the declaration in the inline style, which the model moves to the end, is not
    observable through values). -/
def setProp (st : List (String × String)) (n v : String) : List (String × String) :=
  removeProp st n ++ [(n, v)]

/-- One run of the render effect of the wrapper (sec-component-custom-properties-client): for
    each custom property attribute, in order, its value (`none` for null or undefined) removes the
    property when it is nullish or the empty string, and sets it otherwise
    (css.custom-property.dynamic, css.custom-property.nullish). -/
def applyCustomProps (st : List (String × String)) (vals : List (String × Option String)) :
    List (String × String) :=
  vals.foldl (fun st (n, v) => match v with
    | none => removeProp st n
    | some w => if w = "" then removeProp st n else setProp st n w) st

/-- The value of a property of an inline style. -/
def styleGet : List (String × String) → String → Option String
  | [], _ => none
  | (k, v) :: rest, m => if k = m then some v else styleGet rest m

theorem styleGet_remove (st : List (String × String)) (n m : String) :
    styleGet (removeProp st n) m = if m = n then none else styleGet st m := by
  induction st with
  | nil => simp [styleGet, removeProp]
  | cons x xs ih =>
    obtain ⟨k, w⟩ := x
    simp only [removeProp] at ih ⊢
    by_cases hk : k = n
    · subst hk
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih, styleGet]
      by_cases hm : m = k
      · simp [hm]
      · simp [hm, Ne.symm hm]
    · have : (k != n) = true := by simp [hk]
      simp only [List.filter_cons, this, ↓reduceIte, styleGet, ih]
      by_cases hm : m = n
      · subst hm; simp [hk]
      · simp [hm]

theorem styleGet_append (a b : List (String × String)) (m : String) :
    styleGet (a ++ b) m = match styleGet a m with | some v => some v | none => styleGet b m := by
  induction a with
  | nil => simp [styleGet]
  | cons x xs ih =>
    obtain ⟨k, w⟩ := x
    simp only [List.cons_append, styleGet, ih]
    split <;> simp_all

theorem styleGet_set (st : List (String × String)) (n v m : String) :
    styleGet (setProp st n v) m = if m = n then some v else styleGet st m := by
  simp only [setProp, styleGet_append, styleGet_remove]
  by_cases hm : m = n
  · simp [hm, styleGet]
  · simp only [hm, ↓reduceIte]
    cases styleGet st m <;> simp [styleGet, Ne.symm hm]

/-- What one run gives the property `m`: the value of the last attribute named `m` that sets or
    removes it, or the previous value if no attribute is named `m`. -/
def cpExpected (vals : List (String × Option String)) (prev : Option String) (m : String) : Option String :=
  vals.foldl (fun acc (n, v) => if m = n then (match v with
    | none => none
    | some w => if w = "" then none else some w) else acc) prev

theorem applyCustomProps_get (vals : List (String × Option String)) :
    ∀ (st : List (String × String)) (m : String),
      styleGet (applyCustomProps st vals) m = cpExpected vals (styleGet st m) m := by
  induction vals with
  | nil => intro st m; rfl
  | cons x xs ih =>
    intro st m
    obtain ⟨n, v⟩ := x
    simp only [applyCustomProps, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [cpExpected, List.foldl_cons]
    congr 1
    cases v with
    | none => simp only [styleGet_remove]
    | some w =>
      by_cases hw : w = ""
      · simp only [hw, ↓reduceIte, styleGet_remove]
      · simp only [hw, ↓reduceIte, styleGet_set]

theorem cpExpected_of_mem (vals : List (String × Option String)) (m : String)
    (hm : ∃ v, (m, v) ∈ vals) (p1 p2 : Option String) : cpExpected vals p1 m = cpExpected vals p2 m := by
  induction vals generalizing p1 p2 with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨n, v⟩ := x
    simp only [cpExpected, List.foldl_cons]
    by_cases hx : ∃ v, (m, v) ∈ xs
    · exact ih hx _ _
    · obtain ⟨v', hv'⟩ := hm
      rcases List.mem_cons.mp hv' with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · exact absurd ⟨v', h⟩ hx

/-- **Theorem (css.custom-property.dynamic, css.custom-property.nullish).** After any sequence of
    runs of the render effect, each custom property of the wrapper has the value that the last run
    gives it (none when that value is nullish or the empty string), whatever the earlier values
    were: the inline style follows the current values of the attributes. Properties that no
    attribute names (`display`) keep their initial value. -/
theorem customProps_last (st : List (String × String)) (runs : List (List (String × Option String)))
    (last : List (String × Option String)) (m : String) :
    styleGet ((runs ++ [last]).foldl applyCustomProps st) m =
      if last.any (fun x => x.1 == m) then cpExpected last none m
      else styleGet ((runs).foldl applyCustomProps st) m := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, applyCustomProps_get]
  split
  · rename_i h
    obtain ⟨⟨n, v⟩, hx, hn⟩ := List.any_eq_true.mp h
    simp only [beq_iff_eq] at hn; subst hn
    exact cpExpected_of_mem last _ ⟨v, hx⟩ _ _
  · rename_i h0
    have h : ¬∃ v, (m, v) ∈ last := by
      intro hv; obtain ⟨v, hv⟩ := hv; exact h0 (List.any_eq_true.mpr ⟨_, hv, by simp⟩)
    clear h0
    generalize styleGet (runs.foldl applyCustomProps st) m = p
    induction last generalizing p with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨n, v⟩ := x
      have hn : m ≠ n := fun he => h ⟨v, by simp [he]⟩
      simp only [cpExpected, List.foldl_cons, hn, ↓reduceIte] at ih ⊢
      have h' : ¬∃ v, (m, v) ∈ xs := by
        intro hv; obtain ⟨v', hv'⟩ := hv; exact h ⟨v', List.mem_cons_of_mem _ hv'⟩
      exact ih h' p

/-- **Theorem (css.custom-property.not-prop).** No custom property attribute is passed to the
    component as a prop. -/
theorem propsPassed_spec {α : Type} (attrs : List (String × α)) :
    ∀ a ∈ propsPassed attrs, isCustomProp a.1 = false := by
  intro a ha; simpa [propsPassed] using (List.mem_filter.mp ha).2

/-- **Theorem (css.custom-property.wrapper, css.custom-property.svg, css.custom-property.mathml).**
    A component has a wrapper exactly when it has a custom property attribute; the wrapper is a
    `g` element without `display` in an SVG position and an element `svelte-css-wrapper` of the
    namespace of the position with `display: contents` otherwise. -/
theorem wrapperOf_spec {α : Type} (ns : CpNs) (attrs : List (String × α)) :
    (wrapperOf ns attrs = none ↔ ∀ a ∈ attrs, isCustomProp a.1 = false) ∧
    (∀ w, wrapperOf ns attrs = some w →
      w.ns = ns ∧ (ns = .svg → w.tag = "g" ∧ styleGet w.style "display" = none) ∧
      (ns ≠ .svg → w.tag = "svelte-css-wrapper" ∧ styleGet w.style "display" = some "contents")) := by
  constructor
  · unfold wrapperOf
    split
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      intro hall
      obtain ⟨a, ha, hc⟩ := List.any_eq_true.mp h
      simp [hall a ha] at hc
    · rename_i h
      simp only [true_iff]
      intro a ha
      cases hc : isCustomProp a.1
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨a, ha, hc⟩) h
  · intro w hw
    unfold wrapperOf at hw
    split at hw
    · simp only [Option.some.injEq] at hw
      subst hw
      cases ns <;> simp [styleGet]
    · simp at hw

end SvelteStyle
