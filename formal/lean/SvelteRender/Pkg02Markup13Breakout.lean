/-
  Annex D.6 (SvelteRender), package 02-markup-13: the requirements on elements outside foreign content
  (sec-namespace-foreign-breakout), for the programs of `compile`.

  The theorems compare two layouts of the DOM of a template: the one of the program, which creates every element where the
  template has it, and the parser layout (`parseL`), which an implementation gets that creates the DOM with the HTML parser.

  * `foreign_breakout`: ns.children-svg and ns.children-mathml are not applied to an element outside foreign content: in the
    parser layout it is an HTML element. `children_layout`: to the other children they apply in both layouts.
  * `breakout_render`: both layouts render the elements outside foreign content, their content and the nodes after them, in
    the same order, from the current scope, after a mount and after every update.

  Clause references: sec-namespace-foreign-breakout.
-/
import SvelteRender.Pkg02Markup13Reqs
import SvelteRender.Pkg02Markup13Parser

namespace SvelteRender.Pkg02Markup13

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup12 (Pieces LoweredAs cleaned stripL_append)
open SvelteRender.Pkg02Markup08 (localName MadeL mount_made update_made)
open SvelteRender.Pkg02Markup09 (lower_idem)

variable {V : Type}

/-! ## The attributes of an element that the parser reads -/

/-- Every value of the attribute `k` in the template is a static text for which `Q` holds, and there is one
    (sec-attributes-syntax). -/
def Static (k : String) (Q : String → Prop) (l : List AttrItem) : Prop :=
  (∃ a, .attribute a ∈ l ∧ a.name = k) ∧ ∀ a, .attribute a ∈ l → a.name = k → ∃ v, avalOf a.value = .text v ∧ Q v

/-- A name that the lowering keeps as the name of an attribute (sec-annex-d-render-core). -/
def plainName (k : String) : Prop :=
  k ≠ "class" ∧ k ≠ "style" ∧ k.startsWith "on" = false ∧ k ≠ "bind:value" ∧ k ≠ "bind:checked"

theorem lowered_static {k : String} {Q : String → Prop} (hk : plainName k) : ∀ {l : List AttrItem} {as : List RAttr},
    lowerAttrs l = .ok as → (∀ a, .attribute a ∈ l → a.name = k → ∃ v, avalOf a.value = .text v ∧ Q v) →
    ((∃ a, .attribute a ∈ l ∧ a.name = k) → ∃ v, .attr k v ∈ as) ∧ ∀ v, .attr k v ∈ as → ∃ t, v = .text t ∧ Q t
  | [], as, h, _ => by
    cases h
    exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun _ h => by cases h⟩
  | it :: l, as, h, hq => by
    obtain ⟨k1, k2, k3, k4, k5⟩ := hk
    simp only [lowerAttrs] at h
    obtain ⟨tail, h1, h⟩ := E.bind_ok h
    obtain ⟨i1, i2⟩ := lowered_static ⟨k1, k2, k3, k4, k5⟩ h1 (fun a ha => hq a (List.mem_cons_of_mem _ ha))
    -- an item that is no attribute named `k`
    have other : (∀ a, it = .attribute a → a.name ≠ k) → ∀ as', (as' = tail ∨ ∃ r, as' = r :: tail ∧ ∀ v, r ≠ .attr k v) →
        ((∃ a, .attribute a ∈ it :: l ∧ a.name = k) → ∃ v, .attr k v ∈ as') ∧ ∀ v, .attr k v ∈ as' → ∃ t, v = .text t ∧ Q t := by
      intro hne as' h2
      have back : (∃ a, .attribute a ∈ it :: l ∧ a.name = k) → ∃ a, .attribute a ∈ l ∧ a.name = k := by
        rintro ⟨a, h3, h4⟩
        rcases List.mem_cons.mp h3 with h3 | h3
        · exact absurd h4 (hne a h3.symm)
        · exact ⟨a, h3, h4⟩
      rcases h2 with rfl | ⟨r, rfl, h2⟩
      · exact ⟨fun h => i1 (back h), i2⟩
      · refine ⟨fun h => let ⟨v, h⟩ := i1 (back h); ⟨v, List.mem_cons_of_mem _ h⟩, fun v h => ?_⟩
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm (h2 v)
        · exact i2 v h
    cases it with
    | «attribute» a =>
      by_cases hak : a.name = k
      · obtain ⟨v, hv, hQ⟩ := hq a (List.mem_cons_self ..) hak
        have e1 : (k == "class") = false := by simp [k1]
        have e2 : (k == "style") = false := by simp [k2]
        simp only [hv, hak, e1, e2, k3, Bool.false_and, Bool.false_eq_true, ite_false] at h
        cases E.pure_ok h
        refine ⟨fun _ => ⟨_, List.mem_cons_self ..⟩, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with hw | hw
        · cases hw; exact ⟨v, rfl, hQ⟩
        · exact i2 w hw
      · refine other (fun a' h => by cases h; exact hak) as ?_
        simp only at h
        split at h
        · cases E.pure_ok h; exact .inr ⟨_, rfl, fun _ h => by cases h⟩
        · split at h
          · cases E.pure_ok h; exact .inr ⟨_, rfl, fun _ h => by cases h⟩
          · split at h
            · split at h
              · cases E.pure_ok h; exact .inr ⟨_, rfl, fun _ h => by cases h⟩
              · cases E.pure_ok h; exact .inl rfl
            · cases E.pure_ok h; exact .inr ⟨_, rfl, fun _ h => by cases h; exact hak rfl⟩
    | directive d =>
      refine other (fun a' h => by cases h) as ?_
      simp only at h
      split at h
      · cases E.pure_ok h; exact .inr ⟨_, rfl, fun _ h => by cases h⟩
      · cases E.pure_ok h; exact .inr ⟨_, rfl, fun _ h => by cases h⟩
      · cases E.pure_ok h; exact .inl rfl
      · cases E.pure_ok h; exact .inl rfl
      · cases E.pure_ok h; exact .inl rfl
      · cases E.pure_ok h; exact .inl rfl
      · cases E.pure_ok h; exact .inl rfl
      · split at h
        · rename_i hd
          cases E.pure_ok h
          refine .inr ⟨_, rfl, fun _ h => ?_⟩
          simp only [Bool.or_eq_true, beq_iff_eq] at hd
          injection h with h _
          rcases hd with hd | hd <;> rw [hd] at h
          · exact k4 h.symm
          · exact k5 h.symm
        · cases h
      · cases h
    | attach _ _ => cases E.pure_ok h; exact other (fun a' h => by cases h) _ (.inl rfl)
    | spread _ _ => cases h

/-- One step of the attributes keeps what is known of the attribute `k` (sec-attribute-runtime-client). -/
theorem step_static {C : RCtx V} {sc : Scope V} {k : String} {Q : String → Prop} {acc acc' : AttrAcc V} {r : RAttr}
    (h : attrStep C false sc acc r = .ok acc') (hr : ∀ v, r = .attr k v → ∃ t, v = .text t ∧ Q t)
    (ha : ∀ v, (k, v) ∈ acc.attrs → Q v) :
    (∀ v, (k, v) ∈ acc'.attrs → Q v) ∧ ((∃ v, r = .attr k v) ∨ (∃ v, (k, v) ∈ acc.attrs) → ∃ v, (k, v) ∈ acc'.attrs) := by
  have keep : (∀ v, r ≠ .attr k v) → acc'.attrs = acc.attrs → (∀ v, (k, v) ∈ acc'.attrs → Q v) ∧
      ((∃ v, r = .attr k v) ∨ (∃ v, (k, v) ∈ acc.attrs) → ∃ v, (k, v) ∈ acc'.attrs) := by
    intro h1 h2; rw [h2]
    exact ⟨ha, fun h => h.elim (fun ⟨v, h⟩ => absurd h (h1 v)) id⟩
  cases r with
  | attr n v =>
    simp only [attrStep, Bool.false_eq_true, ite_false] at h
    obtain ⟨s, h1, h⟩ := E.bind_ok h
    by_cases hn : n = k
    · subst hn
      obtain ⟨t, rfl, hQ⟩ := hr v rfl
      cases E.pure_ok h1
      cases E.pure_ok h
      refine ⟨fun v hv => ?_, fun _ => ⟨t, by simp⟩⟩
      rcases List.mem_append.mp hv with hv | hv
      · exact ha v (List.mem_filter.mp hv).1
      · cases List.mem_singleton.mp hv; exact hQ
    · have hne : ∀ v' : String, ((k, v').1 != n) = true := fun _ => by simp [Ne.symm hn]
      cases s with
      | none =>
        cases E.pure_ok h
        refine ⟨fun v hv => ha v (List.mem_filter.mp hv).1, fun h => ?_⟩
        rcases h with ⟨v', h⟩ | ⟨v', h⟩
        · injection h with h _; exact absurd h hn
        · exact ⟨v', List.mem_filter.mpr ⟨h, hne v'⟩⟩
      | some s =>
        cases E.pure_ok h
        refine ⟨fun v hv => ?_, fun h => ?_⟩
        · rcases List.mem_append.mp hv with hv | hv
          · exact ha v (List.mem_filter.mp hv).1
          · cases List.mem_singleton.mp hv; exact absurd rfl hn
        · rcases h with ⟨v', h⟩ | ⟨v', h⟩
          · injection h with h _; exact absurd h hn
          · exact ⟨v', List.mem_append_left _ (List.mem_filter.mpr ⟨h, hne v'⟩)⟩
  | classAttr v clsx =>
    simp only [attrStep] at h
    obtain ⟨_, _, h⟩ := E.bind_ok h
    split at h <;> (obtain ⟨_, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact keep (fun _ h => by cases h) rfl)
  | styleAttr v =>
    simp only [attrStep] at h
    obtain ⟨_, _, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact keep (fun _ h => by cases h) rfl
  | classDir n e =>
    simp only [attrStep] at h
    obtain ⟨_, _, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact keep (fun _ h => by cases h) rfl
  | styleDir n v imp =>
    simp only [attrStep] at h
    obtain ⟨_, _, h⟩ := E.bind_ok h
    split at h
    · cases E.pure_ok h; exact keep (fun _ h => by cases h) rfl
    · obtain ⟨_, _, h⟩ := E.bind_ok h
      cases E.pure_ok h; exact keep (fun _ h => by cases h) rfl
  | event t e =>
    simp only [attrStep] at h
    obtain ⟨_, _, h⟩ := E.bind_ok h
    split at h <;> (cases E.pure_ok h; exact keep (fun _ h => by cases h) rfl)

theorem steps_static {C : RCtx V} {sc : Scope V} {k : String} {Q : String → Prop} : ∀ {as : List RAttr}
    {acc acc' : AttrAcc V}, as.foldlM (attrStep C false sc) acc = .ok acc' →
    (∀ v, .attr k v ∈ as → ∃ t, v = .text t ∧ Q t) → (∀ v, (k, v) ∈ acc.attrs → Q v) →
    (∀ v, (k, v) ∈ acc'.attrs → Q v) ∧
      ((∃ v, .attr k v ∈ as) ∨ (∃ v, (k, v) ∈ acc.attrs) → ∃ v, (k, v) ∈ acc'.attrs)
  | [], acc, acc', h, _, ha => by
    cases E.pure_ok h
    exact ⟨ha, fun h => h.elim (fun ⟨_, h⟩ => by cases h) id⟩
  | r :: as, acc, acc', h, hr, ha => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := E.bind_ok h
    obtain ⟨h2, h3⟩ := step_static h1 (fun v hv => hr v (hv ▸ List.mem_cons_self ..)) ha
    obtain ⟨h4, h5⟩ := steps_static h (fun v hv => hr v (List.mem_cons_of_mem _ hv)) h2
    refine ⟨h4, fun h => h5 ?_⟩
    rcases h with ⟨v, h⟩ | h
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h3 (.inl ⟨v, h.symm⟩))
      · exact .inl ⟨v, h⟩
    · exact .inr (h3 (.inr h))

/-- **A static attribute of the template is an attribute of the DOM element in every state** (sec-attribute-runtime-client),
    with its text. -/
theorem static_attr {C : RCtx V} {sc : Scope V} {k : String} {Q : String → Prop} (hk : plainName k) {l : List AttrItem}
    {as : List RAttr} {d : EData V} (h : lowerAttrs l = .ok as) (hd : attrsOf C false sc as = .ok d)
    (hs : Static k Q l) : (∃ v, (k, v) ∈ d.attrs) ∧ ∀ v, (k, v) ∈ d.attrs → Q v := by
  obtain ⟨h1, h2⟩ := lowered_static hk h hs.2
  unfold attrsOf at hd
  obtain ⟨acc, h3, hd⟩ := E.bind_ok hd
  cases E.pure_ok hd
  obtain ⟨h4, h5⟩ := steps_static h3 h2 (fun v hv => by cases hv)
  exact ⟨h5 (.inl (h1 hs.1)), h4⟩

/-- An attribute that the template does not have is not on the DOM element (sec-attribute-runtime-client). -/
theorem no_attr {C : RCtx V} {sc : Scope V} {k : String} (hk : plainName k) {l : List AttrItem}
    {as : List RAttr} {d : EData V} (h : lowerAttrs l = .ok as) (hd : attrsOf C false sc as = .ok d)
    (hs : ∀ a, .attribute a ∈ l → a.name ≠ k) : ∀ v, (k, v) ∉ d.attrs := by
  obtain ⟨_, h2⟩ := lowered_static (Q := fun _ => False) hk h (fun a ha hn => absurd hn (hs a ha))
  unfold attrsOf at hd
  obtain ⟨acc, h3, hd⟩ := E.bind_ok hd
  cases E.pure_ok hd
  exact (steps_static h3 h2 (fun v hv => by cases hv)).1

theorem plain_names : plainName "encoding" ∧ plainName "color" ∧ plainName "face" ∧ plainName "size" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The definition of the clause -/

/-- `e` is outside foreign content in its nearest enclosing regular element `p`, which `rest` encloses
    (sec-namespace-foreign-breakout). The HTML parser compares the names of `mglyph` and `malignmark` without case. In case 3
    "neither 1 nor 2 holds" needs no condition here: an element of cases 1 and 2 is outside foreign content anyway. -/
inductive OutsideOf (rest : List Node) (p e : Element) : Prop
  | svgPoint : IsSvgElement rest p → p.name = "desc" ∨ p.name = "title" → OutsideOf rest p e
  | annotation : p.name = "annotation-xml" → Static "encoding" (fun v => isHtmlEncoding v = true) p.attributes →
      OutsideOf rest p e
  | textPoint : p.name ∈ textPoints → e.name.toLower ≠ "mglyph" → e.name.toLower ≠ "malignmark" → OutsideOf rest p e
  | breaks : IsSvgElement rest p ∨ IsMathMLElement p → p.name ≠ "foreignObject" →
      e.name ∈ breakNames ∨ (e.name = "font" ∧ ∃ a, .attribute a ∈ e.attributes ∧ a.name ∈ fontNames) → OutsideOf rest p e

/-- `font` elements have no `color`, `face` or `size` attribute in the current state although the template has one: its value
    is nullish (attr.runtime.nullish-removed). -/
def Unset (e : Element) (d : EData V) : Prop :=
  e.name = "font" ∧ (∀ k ∈ fontNames, ¬ Static k (fun _ => True) e.attributes) ∧ ∀ p ∈ d.attrs, p.1 ∉ fontNames

/-- The element `p` is created in the namespace of its classification (sec-namespaces: otherwise the namespace of its
    children is implementation-defined). -/
def InOwn (rest : List Node) (p : Element) (pns : Ns) : Prop :=
  (pns = .svg ∧ IsSvgElement rest p) ∨ (pns = .mathml ∧ IsMathMLElement p)

theorem svg_not_math {rest : List Node} {p : Element} (h : IsSvgElement rest p) (hr : p.form = .regular) :
    ¬ IsMathMLElement p := by
  rcases (isSvg_iff hr).mp h with h | ⟨h, _⟩
  · cases h with
    | name h => exact fun h1 => names_disjoint.1 _ h1 h
    | parent h => rcases h with h | h <;> (unfold IsMathMLElement; rw [h]; decide)
  · unfold IsMathMLElement; rw [h]; decide

/-- The definition of the clause on the DOM elements of `p` and `e` (sec-namespace-foreign-breakout). -/
theorem outside_dom {C : RCtx V} {sp sc : Scope V} {rest : List Node} {p e : Element} (hr : p.form = .regular)
    (h : OutsideOf rest p e) {ps as : List RAttr} {dp d : EData V} (h1 : lowerAttrs p.attributes = .ok ps)
    (h2 : attrsOf C false sp ps = .ok dp) (h3 : lowerAttrs e.attributes = .ok as) (h4 : attrsOf C false sc as = .ok d)
    {pns : Ns} (ho : InOwn rest p pns) (n : Ns) : OutsideDom pns p.name dp (localName e.name n) d ∨ Unset e d := by
  have hl := lower_local e.name n
  cases h with
  | svgPoint h5 h6 =>
    rcases ho with ⟨rfl, _⟩ | ⟨rfl, h7⟩
    · exact .inl (.inl ⟨rfl, h6⟩)
    · exact absurd h7 (svg_not_math h5 hr)
  | annotation h5 h6 =>
    have hm : p.name ∈ Markup.mathNames := by rw [h5]; decide
    rcases ho with ⟨rfl, h7⟩ | ⟨rfl, h7⟩
    · exact absurd hm (svg_not_math h7 hr)
    · obtain ⟨⟨v, h8⟩, h9⟩ := static_attr plain_names.1 h1 h2 h6
      exact .inl (.inr (.inl ⟨rfl, h5, v, h8, h9 v h8⟩))
  | textPoint h5 h6 h7 =>
    have hm : p.name ∈ Markup.mathNames := by
      have : ∀ n ∈ textPoints, n ∈ Markup.mathNames := by decide
      exact this _ h5
    rcases ho with ⟨rfl, h8⟩ | ⟨rfl, h8⟩
    · exact absurd hm (svg_not_math h8 hr)
    · exact .inl (.inr (.inr (.inl ⟨rfl, h5, by rw [hl]; exact h6, by rw [hl]; exact h7⟩)))
  | breaks _ _ h6 =>
    rcases h6 with h6 | ⟨h6, _⟩
    · refine .inl (.inr (.inr (.inr ?_)))
      have : ∀ n ∈ breakNames, n.toLower = n := by decide +kernel
      simp only [Pkg02Markup13.breaks, hl, this _ h6, List.contains_iff_mem.mpr h6, Bool.true_or]
    · by_cases h7 : ∃ q ∈ d.attrs, q.1 ∈ fontNames
      · obtain ⟨q, h7, h8⟩ := h7
        refine .inl (.inr (.inr (.inr ?_)))
        have h9 : (e.name.toLower == "font") = true := by rw [h6]; decide +kernel
        have h10 : (d.attrs.any fun p => fontNames.contains p.1) = true :=
          List.any_eq_true.mpr ⟨q, h7, List.contains_iff_mem.mpr h8⟩
        simp only [Pkg02Markup13.breaks, hl, h9, h10, Bool.true_and, Bool.or_true]
      · refine .inr ⟨h6, fun k hk hs => h7 ?_, fun q hq h8 => h7 ⟨q, hq, h8⟩⟩
        have hp : plainName k := by
          simp only [fontNames, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl
          · exact plain_names.2.1
          · exact plain_names.2.2.1
          · exact plain_names.2.2.2
        obtain ⟨⟨v, h8⟩, _⟩ := static_attr hp h3 h4 hs
        exact ⟨_, h8, hk⟩

/-! ## The requirements -/

section
variable {co : Rows.CompileRun} {rc : Js → Option (String × List Js × Bool)} {comps : Comps} {P : Prog} {name : String}
  {tmpl up : List Node} {g : FCtx} {q : PKind} {c : List Node}

/-- **ns.children-svg and ns.children-mathml are not applied to an element outside foreign content** (ns.foreign-breakout).
    Let `e` be a regular element of any fragment of the program, `p` its nearest enclosing regular element (through blocks,
    snippet blocks, components and special elements) and `e` outside foreign content in it. In every state, take the DOM
    of the fragment, and a DOM element of `p`, in the namespace of its classification, with this DOM in its content. In the
    parser layout, wherever the parser reads `p`, the element `e` is an HTML element with its attributes and its content (or,
    named `svg` or `math`, has its own namespace), and not in the namespace of `p`. The only case left is a `font` element
    whose `color`, `face` and `size` attributes are all dynamic and absent in this state. -/
theorem foreign_breakout (h : Frag co rc comps P name tmpl up g q c) {e : Element} (hm : .element e ∈ c)
    (he : e.form = .regular) {p : Element} {rest : List Node} (hn : Nearest up p rest) (ho : OutsideOf rest p e) :
    ∃ oc, Place (comps.map (·.1)) rc P name g q c oc ∧
      ∀ (V : Type) (C : RCtx V) (sc sp : Scope V) (is : List (Inst V)), MadeL P C sc oc is →
      ∀ ps dp pns, lowerAttrs p.attributes = .ok ps → attrsOf C false sp ps = .ok dp → InOwn rest p pns →
      ∀ before behind cx, cx.ns = none ∨ cx.ns = some pns →
        ∃ n d kids as, .elem n (localName e.name n) d kids ∈ Tree.stripL (Inst.viewL is) ∧
          lowerAttrs e.attributes = .ok as ∧ attrsOf C false sc as = .ok d ∧
          (e.name.toLower ≠ "svg" → e.name.toLower ≠ "math" → ¬ Unset e d →
            Has (.elem .html e.name.toLower d (parseL .html kids).1)
              (flat (parseN cx (.elem pns p.name dp (before ++ Tree.stripL (Inst.viewL is) ++ behind))))) := by
  obtain ⟨n, hx, hk, oc, hpl, hall⟩ := element_ns h hm he
  refine ⟨oc, hpl, fun V C sc sp is hi ps dp pns h1 h2 h3 before behind cx h4 => ?_⟩
  obtain ⟨pre, post, hs⟩ := List.append_of_mem hk
  obtain ⟨ds1, d, kids, ds2, hd⟩ := hall V C sc is hi pre post hs
  obtain ⟨as, h5, h6⟩ := hd.data
  refine ⟨n, d, kids, as, by rw [hd.eq]; exact List.mem_append_right _ (List.mem_cons_self ..), h5, h6, fun h7 h8 h9 => ?_⟩
  have hreg : p.form = .regular := by
    clear hall hpl hk hx ho h3 h h1
    induction hn with
    | here h => exact h
    | through _ _ _ ih => exact ih
  have h10 := (outside_dom hreg ho h1 h2 h5 h6 h3 n).resolve_right h9
  have hl := lower_local e.name n
  have h11 := outside_html (ns := n) (kids := kids) (pre := before ++ ds1) (post := ds2 ++ behind) h10
    (by rw [hl]; exact h7) (by rw [hl]; exact h8) h4
  rw [hl] at h11
  rw [hd.eq]
  simpa only [List.append_assoc, List.cons_append] using h11

/-- **The children of an SVG (MathML) element that are not outside foreign content are in its namespace in both layouts**
    (ns.children-svg, ns.children-mathml with their exception), as long as no element before them in the parent closed it: the
    parser reads the parent as the element that it is (`enter`), and the nodes before `e` close nothing. An `svg` element
    directly in an `annotation-xml` element is an SVG element instead (`nested_foreign`), also for the parser. `CaseOk` holds for every lowercase name and every
    SVG and MathML element name (`caseOk_of`), also for `linearGradient`. -/
theorem children_layout (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hp : .element p ∈ c)
    (hr : p.form = .regular) (hf : p.name.toLower ≠ "foreignobject") (hl : CaseOk p.name) {pns : Ns}
    (ho : InOwn up p pns) {e : Element} (hm : .element e ∈ p.children) (he : e.form = .regular)
    (hx : ¬ OutsideOf up p e) (hlo : CaseOk e.name) (ha : p.name = "annotation-xml" → e.name ≠ "svg") :
    ∃ oc, Place (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children oc ∧
      ∀ (V : Type) (C : RCtx V) (sc : Scope V) (is : List (Inst V)), MadeL P C sc oc is →
        ∃ (ds1 : List (Tree V)) (d : EData V) (kids ds2 : List (Tree V)),
          Tree.stripL (Inst.viewL is) = ds1 ++ .elem pns e.name d kids :: ds2 ∧
          ∀ dp : EData V, (p.name = "annotation-xml" → ∀ v, ("encoding", v) ∈ dp.attrs → isHtmlEncoding v = false) →
          ∀ cx cx', enter cx p.name dp = some (pns, cx') → (parseL cx' ds1).2 = none →
            ∃ a b rest kids', (parseN cx (.elem pns p.name dp (Tree.stripL (Inst.viewL is)))).1 =
              .elem pns p.name dp (a ++ Tree.elem pns e.name d kids' :: b) :: rest := by
  have hfo : p.name ≠ "foreignObject" := by
    intro h1; rw [h1] at hf; exact hf (by decide +kernel)
  have hns : pns ≠ .html := by rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hc : Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children
      e pns := by
    rcases ho with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact children_svg h hp hr h1 hfo hm he
    · exact children_mathml h hp hr h1 hm he ha
  obtain ⟨hk, oc, hpl, hall⟩ := hc
  refine ⟨oc, hpl, fun V C sc is hi => ?_⟩
  obtain ⟨pre, post, hs⟩ := List.append_of_mem hk
  obtain ⟨ds1, d, kids, ds2, hd⟩ := hall V C sc is hi pre post hs
  obtain ⟨as, h5, h6⟩ := hd.data
  have hloc : localName e.name pns = e.name := by unfold localName; rw [ite_eq_right hns]
  refine ⟨ds1, d, kids, ds2, by rw [hd.eq, hloc], fun dp henc cx cx' h1 h2 => ?_⟩
  rw [hd.eq, hloc]
  refine inside_stays hns hf hl ?_ (fun h h1 => ha h (hlo _ (by decide) h1)) h1 h2
  have hcls : IsSvgElement up p ∨ IsMathMLElement p := ho.imp (·.2) (·.2)
  rintro (⟨h3, h4⟩ | ⟨h3, h4, v, h7, h8⟩ | ⟨h3, h4, h7, h8⟩ | h3)
  · rcases ho with ⟨_, h7⟩ | ⟨h7, _⟩
    · exact hx (.svgPoint h7 h4)
    · rw [h3] at h7; cases h7
  · rw [henc h4 v h7] at h8; cases h8
  · exact hx (.textPoint h4 h7 h8)
  · unfold breaks at h3
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true] at h3
    rcases h3 with h3 | ⟨h3, ⟨k, v⟩, h7, h8⟩
    · exact hx (.breaks hcls hfo (.inl (by rw [hlo _ (rule_break h3) rfl]; exact h3)))
    · have h3 := hlo _ (by decide) h3
      by_cases h9 : ∃ a, .attribute a ∈ e.attributes ∧ a.name = k
      · obtain ⟨a, h9, h10⟩ := h9
        exact hx (.breaks hcls hfo (.inr ⟨h3, a, h9, by rw [h10]; exact h8⟩))
      · have hpn : plainName k := by
          simp only [fontNames, List.mem_cons, List.not_mem_nil, or_false] at h8
          rcases h8 with rfl | rfl | rfl
          · exact plain_names.2.1
          · exact plain_names.2.2.1
          · exact plain_names.2.2.2
        exact no_attr hpn h5 h6 (fun a h10 h11 => h9 ⟨a, h10, h11⟩) v h7

/-- **Elements outside foreign content are rendered, with their content and the nodes after them, in order, and updated**
    (ns.foreign-breakout.render). For every regular element `e` of every fragment of the program (so in particular for one
    outside foreign content), and every division of the nodes of the fragment into those before `e`, `e` and those after it:

    * after a mount and after every update from any earlier instance, the DOM is the one of the current scope: the pieces of
      the nodes before `e`, one element for `e` with its current attributes and the pieces of its content, and the pieces of
      the nodes after it (`ElemDom`);
    * wherever the HTML parser reads this DOM, its layout has the same nodes with the same data in the same document
      order. -/
theorem breakout_render (h : Frag co rc comps P name tmpl up g q c) {e : Element} (hm : .element e ∈ c)
    (he : e.form = .regular) :
    ∃ n oc, .element e ∈ cleaned g q c ∧ Place (comps.map (·.1)) rc P name g q c oc ∧
      ∀ (V : Type) (C : RCtx V) (gen fuel : Nat) (path : List Nat) (sc : Scope V) (is : List (Inst V)),
      (mount P C gen fuel path sc oc = .ok is ∨ ∃ old, update P C gen fuel path sc oc old = .ok is) →
      ∀ pre post, cleaned g q c = pre ++ .element e :: post →
        ∃ s ds1 d kids ds2, fragScope C sc oc = .ok s ∧
          ElemDom (comps.map (·.1)) rc P C g (fragNs g.cls g.inh q c) pre e post n s (Tree.stripL (Inst.viewL is))
            ds1 d kids ds2 ∧
          ∀ cx, orderL (flat (parseL cx (Tree.stripL (Inst.viewL is)))) =
            orderL ds1 ++ Item.elem e.name.toLower d :: (orderL kids ++ orderL ds2) := by
  obtain ⟨n, _, hk, oc, hpl, hall⟩ := element_ns h hm he
  refine ⟨n, oc, hk, hpl, fun V C gen fuel path sc is hi pre post hs => ?_⟩
  obtain ⟨s, h1, h2⟩ : ∃ s, fragScope C sc oc = .ok s ∧ MadeL P C s oc is := by
    rcases hi with hi | ⟨old, hi⟩
    · exact mount_made hi
    · exact update_made hi
  obtain ⟨ds1, d, kids, ds2, hd⟩ := hall V C s is h2 pre post hs
  refine ⟨s, ds1, d, kids, ds2, h1, hd, fun cx => ?_⟩
  rw [orderL_parse, hd.eq, orderL_append]
  simp only [orderL, orderN, lower_local, List.cons_append]

end

end SvelteRender.Pkg02Markup13
