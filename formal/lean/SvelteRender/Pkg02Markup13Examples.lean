/-
  Annex D.6 (SvelteRender), package 02-markup-13: templates that satisfy the hypotheses of the theorems of the package,
  checked by the kernel, and what the model gives for them.
-/
import SvelteRender.Pkg02Markup13Fragment
import SvelteRender.Pkg02Markup08Examples

namespace SvelteRender.Pkg02Markup13.Examples

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.Pkg02Markup13
open SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup08 (localName MadeL mount_made)
open SvelteRender.Pkg02Markup08.Examples (C sp js tx ex)

/-- The components of an example: one, with the template `tmpl`. -/
def one (tmpl : List Node) : Comps := [("Main", [], tmpl)]

/-- The program of an example. -/
def prog (co : Rows.CompileRun) (tmpl : List Node) : Prog :=
  match compile co (fun _ => none) (one tmpl) with
  | .ok P => P
  | .error _ => { snippets := [], comps := [] }

/-- Whether the example is lowered. -/
def ok (co : Rows.CompileRun) (tmpl : List Node) : Bool :=
  match compile co (fun _ => none) (one tmpl) with
  | .ok _ => true
  | .error _ => false

theorem root {co : Rows.CompileRun} {tmpl : List Node} (h : ok co tmpl = true) :
    Frag co (fun _ => none) (one tmpl) (prog co tmpl) "Main" tmpl [] (Rows.rootCtxCo co tmpl) .rootLike tmpl := by
  refine ⟨?_, ⟨[], List.mem_cons_self ..⟩, .root⟩
  unfold ok at h; unfold prog
  split at h
  · next e => rw [e]
  · cases h

/-- A regular element with attributes. -/
def ea (name : String) (as : List AttrItem) (cs : List Node) : Element :=
  { form := .regular, name := name, nameSpan := sp, attributes := as, children := cs, ending := .endTag, span := sp }
/-- A regular element without attributes. -/
def e (name : String) (cs : List Node) : Element := ea name [] cs
def n (name : String) (cs : List Node) : Node := .element (e name cs)
/-- A static attribute. -/
def at_ (name v : String) : AttrItem :=
  .attribute { name := name, nameSpan := sp, value := .chunks .double [.text v v sp], span := sp }
/-- An `if` block with one branch. -/
def cond (cs : List Node) : Node := .ifBlock { branches := [{ test := js "x", body := cs, span := sp }], alternate := none, span := sp }
/-- `<svelte:element this={x} />`. -/
def dyn : Node := .element { ea "svelte:element"
  [.attribute { name := "this", nameSpan := sp, value := .expression (js "x") false sp, span := sp }] [] with form := .special .element }

/-- `svg_names`, `children_svg` (also `math` in `svg`: `nested_foreign`), `foreign_object`, and `svg_root_element`: an `svg`
    element with a `foreignObject` element that has a `rect` element. -/
def picture : List Node := [n "svg" [n "math" [], n "foreignObject" [n "rect" []], n "foreignobject" []]]

example : ok {} picture = true ∧ IsSvgElement [] (e "svg" [n "math" [], n "foreignObject" [n "rect" []], n "foreignobject" []]) ∧
    "foreignobject" ∉ Markup.svgNames ∧ IsMathMLElement (e "math" []) ∧
    fragNs (Rows.rootCtxCo {} picture).cls (Rows.rootCtxCo {} picture).inh .rootLike picture = .svg :=
  ⟨by decide +kernel, .ancestry (.name (by decide)), by decide, by unfold IsMathMLElement; decide, by decide +kernel⟩

/-- `svg_root_element` in a fragment of the MathML namespace, whose `svg` element has no enclosing element. -/
def both : List Node := [n "math" [], cond [n "svg" []]]

example : ok {} both = true ∧ ¬ Enclosed [] ∧ .element (e "math" []) ∈ both ∧
    fragNs (Rows.rootCtxCo {} both).cls (Rows.rootCtxCo {} both).inh .rootLike both = .mathml := by
  refine ⟨by decide +kernel, ?_, by simp [both, n], by decide +kernel⟩
  rintro ⟨_, _, h⟩; cases h

/-- `svg_a_title`: `a` in `g`, through a block. `svg_a_children`: an `a` element without an enclosing element whose child
    `rect` decides, and one that has only an `svg` child. -/
example : (∃ p rest, Nearest [cond [], .element (e "g" [])] p rest ∧ SvgByAncestry rest p.name) ∧
    ¬ Restricted [] ∧ IsSvgElement [] (e "a" [n "rect" []]) ∧ ¬ IsSvgElement [] (e "a" [n "svg" []]) := by
  have hr : ¬ Restricted [] := by intro h; cases h
  refine ⟨⟨_, _, .through rfl rfl (.here rfl), .name (by decide)⟩, hr,
    .child rfl hr (List.mem_singleton.mpr rfl) rfl (by decide) (.ancestry (.name (by decide))), ?_⟩
  intro h
  rcases (isSvg_iff rfl).mp h with h | ⟨_, _, k, h1, _, _, h2⟩
  · cases h with
    | name h => exact absurd h (by decide)
    | parent _ h => cases h
  · cases List.mem_singleton.mp h1; exact h2 rfl

/-- `children_html`: `rect` in `div`; the parent is in no table. -/
example : ok {} [n "div" [n "rect" []]] = true ∧ ¬ IsMathMLElement (e "div" [n "rect" []]) ∧
    ¬ IsSvgElement [] (e "div" [n "rect" []]) := by
  refine ⟨by decide +kernel, by unfold IsMathMLElement; decide, ?_⟩
  intro h
  rcases (isSvg_iff rfl).mp h with h | ⟨h, _⟩
  · cases h with
    | name h => exact absurd h (by decide)
    | parent h => exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The compile option `namespace: 'svg'`. -/
def svgOpt : Rows.CompileRun := { ns := some .svg, preserveWhitespace := none }

/-- `root_inferred`: a `g` element, text and a `svelte:element` whose static namespace is that of the option: all SVG; with
    the default option the `svelte:element` counts as an HTML element. -/
def mixed : List Node := [tx "x", n "g" [], dyn]

example : ok svgOpt mixed = true ∧ ok {} mixed = true ∧ Counts .svg [] dyn .svg ∧ Counts .html [] dyn .html ∧ dyn ∈ reachL mixed ∧
    fragNs (Rows.rootCtxCo svgOpt mixed).cls .svg .rootLike mixed = .svg ∧
    fragNs (Rows.rootCtxCo {} mixed).cls .html .rootLike mixed = .html :=
  ⟨by decide +kernel, by decide +kernel, .dynamic rfl, .dynamic rfl,
    by simp [mixed, reachL, reachN, n, dyn, e, ea, tx], by decide +kernel, by decide +kernel⟩

/-- `ns_option`: text and an SVG element in a block: no element decides. Without the text the element decides, for each
    option. `block_inherits`: the branch without an element. -/
def undecided : List Node := [tx "x", cond [n "g" []], cond [ex "x"]]

example : ok svgOpt undecided = true ∧ Undecided .svg [] undecided ∧ ¬ Undecided .svg [] [cond [n "g" []]] ∧
    fragNs (Rows.rootCtxCo svgOpt undecided).cls .svg .rootLike undecided = .svg ∧
    fragNs (Rows.rootCtxCo {} undecided).cls .html .rootLike undecided = .html ∧
    fragNs (Rows.rootCtxCo {} [cond [n "g" []]]).cls .html .rootLike [cond [n "g" []]] = .svg := by
  have hg : ¬ Counts .svg [] (n "g" []) .html := by
    intro h; cases h with
    | html _ h _ => exact h (.ancestry (.name (by decide)))
  refine ⟨by decide +kernel, ⟨?_, ?_, .inl ⟨tx "x", by simp [undecided, reachL, reachN, tx], ?_⟩⟩, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · intro e h; simp [undecided, tx, cond] at h
  · intro m h1 h2
    simp only [undecided, reachL, reachN, reachB, reachO, cond, tx, ex, n, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl
    · cases h2
    · exact hg h2
    · cases h2
  · exact ⟨_, rfl, 'x', by decide, by decide⟩
  · rintro ⟨_, _, h | h⟩
    · obtain ⟨m, h1, t, h2, _⟩ := h
      simp only [reachL, reachN, reachB, reachO, cond, n, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
      rw [h1] at h2; cases h2
    · exact h (n "g" []) (by simp [reachL, reachN, reachB, reachO, cond, n]) .svg (.svg rfl (.ancestry (.name (by decide))))

/-- `infer_ns`: a root with a MathML and an SVG element is in the namespace of the first, a block branch with both in HTML. -/
example : InferNs .html .html .html [] [n "mi" [], n "rect" []] .mathml ∧
    InferNs .html .html .svg [cond []] [n "mi" [], n "rect" []] .html := by
  have hr : ∀ up, IsSvgElement up (e "rect" []) := fun _ => .ancestry (.name (by decide))
  have hm : IsMathMLElement (e "mi" []) := by unfold IsMathMLElement; decide
  refine ⟨.walked trivial (.first (pre := []) (post := [n "rect" []]) (k := .mathml) ?_ ?_ (by simp [reachL, reachN, n])
    (fun _ h => by cases h) (.mathml rfl hm)), .other id id (.mixed (a := e "rect" []) (b := e "mi" [])
      ⟨by simp [n], rfl⟩ (hr _) ⟨by simp [n], rfl⟩ hm)⟩
  · intro x hx h
    simp only [reachL, reachN, n, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · cases h with
      | html _ _ h => exact h hm
      | dynamic h => cases h
    · cases h with
      | html _ h _ => exact h (hr _)
      | dynamic h => cases h
  · rintro x hx ⟨t, rfl, _⟩
    simp [reachL, reachN, n] at hx

/-- The content of `svelte:head`: accepted with an HTML element, rejected with only an SVG element. -/
def headOf (cs : List Node) : List Node := [.element { ea "svelte:head" [] cs with form := .special .head }]

example : ok {} (headOf [n "link" [], n "g" []]) = true ∧ ok {} (headOf [n "title" []]) = true ∧
    ok {} (headOf [n "g" []]) = false := by decide +kernel

/-! ## Elements outside foreign content -/

/-- The four ways to be outside foreign content, and a parent in the namespace of its classification. -/
example : OutsideOf [] (e "desc" []) (e "x" []) ∧ OutsideOf [] (ea "annotation-xml" [at_ "encoding" "Text/HTML"] []) (e "x" []) ∧
    OutsideOf [] (e "mi" []) (e "x" []) ∧ OutsideOf [] (e "g" []) (e "b" []) ∧
    OutsideOf [] (e "g" []) (ea "font" [at_ "color" "red"] []) ∧ InOwn [] (e "g" []) .svg ∧ InOwn [] (e "mi" []) .mathml := by
  have hg : IsSvgElement [] (e "g" []) := .ancestry (.name (by decide))
  refine ⟨.svgPoint (.ancestry (.name (by decide))) (.inl rfl), .annotation rfl ⟨⟨_, List.mem_singleton.mpr rfl, rfl⟩, ?_⟩,
    .textPoint (by decide) (by decide +kernel) (by decide +kernel), .breaks (.inl hg) (by decide) (.inl (by decide)),
    .breaks (.inl hg) (by decide) (.inr ⟨rfl, _, List.mem_singleton.mpr rfl, by decide⟩), .inl ⟨rfl, hg⟩,
    .inr ⟨rfl, by unfold IsMathMLElement; decide⟩⟩
  intro a ha _
  cases List.mem_singleton.mp ha
  exact ⟨"Text/HTML", rfl, by decide +kernel⟩

/-- `children_layout`: a `rect` element in `g` is not outside foreign content. -/
example : ¬ OutsideOf [] (e "g" []) (e "rect" []) := by
  rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases h with h | ⟨h, _⟩ <;> exact absurd h (by decide)

mutual
/-- A short text of a DOM tree. -/
def show1 : Tree String → String
  | .text s => s
  | .raw s => s
  | .elem ns t _ cs => (match ns with | .html => "" | .svg => "svg:" | .mathml => "math:") ++ t ++ "[" ++ showL cs ++ "]"
/-- `show1` for a list. -/
def showL : List (Tree String) → String
  | [] => ""
  | x :: xs => show1 x ++ showL xs
end

/-- The DOM of the first instance of an example, and its parser layout. -/
def doms (tmpl : List Node) : Option (String × String) :=
  match (prog {} tmpl).comp "Main" with
  | none => none
  | some d => match mount (prog {} tmpl) C 0 9 [] [("x", .val "v")] d.body with
    | .ok is => let ds := Tree.stripL (Inst.viewL is); some (showL ds, showL (flat (parseL .html ds)))
    | .error _ => none

/-- `foreign_breakout` and `breakout_render`: `b` closes `g` and `svg`, so that it and all nodes after it are outside. -/
example : doms [n "svg" [n "g" [n "path" [], n "b" [ex "x"], n "rect" [], tx "t"], n "circle" []], n "p" []] =
    some ("svg:svg[svg:g[svg:path[]svg:b[v]svg:rect[]t]svg:circle[]]p[]",
      "svg:svg[svg:g[svg:path[]]]b[v]rect[]tcircle[]p[]") := by decide +kernel

/-- Cases 1 and 2: the elements are HTML elements in their place; `mglyph` is a MathML element, and what closes it stays in
    `mi`. -/
example : doms [n "svg" [n "desc" [n "b" [], n "svg" [n "g" []]], n "rect" []], n "math" [n "mi" [n "mglyph" [n "b" []], n "g" []]]] =
    some ("svg:svg[svg:desc[svg:b[]svg:svg[svg:g[]]]svg:rect[]]math:math[math:mi[math:mglyph[b[]]math:g[]]]",
      "svg:svg[svg:desc[b[]svg:svg[svg:g[]]]svg:rect[]]math:math[math:mi[math:mglyph[]b[]g[]]]") := by decide +kernel

/-- The hypotheses of `foreign_breakout` hold together in an example: `b` in a block in `svg`. -/
example : ok {} [n "svg" [cond [n "b" []]]] = true ∧ Nearest [cond [n "b" []], n "svg" [cond [n "b" []]]] (e "svg" [cond [n "b" []]]) [] ∧
    OutsideOf [] (e "svg" [cond [n "b" []]]) (e "b" []) ∧ (Cx.html).ns = none ∧ ¬ Unset (V := String) (e "b" []) ⟨[], none, none, []⟩ :=
  ⟨by decide +kernel, .through rfl rfl (.here rfl), .breaks (.inl (.ancestry (.name (by decide)))) (by decide) (.inl (by decide)),
    rfl, fun h => absurd h.1 (by decide)⟩

end SvelteRender.Pkg02Markup13.Examples
