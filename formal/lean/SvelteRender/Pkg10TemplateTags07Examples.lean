/-
  Annex D.6, package 10-template-tags-07 (sec-annex-d-render-pkg-10-template-tags-07): examples that
  satisfy the hypotheses of the theorems of the package, on the definitions that the command
  `snippet-props` runs. Each `*_lowered` theorem gives the program of a template with one component
  element, and the example after it applies the theorem of a requirement to this element.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags07Props
import SvelteRender.Pkg15Components05Examples

namespace SvelteRender.Pkg10TemplateTags07

open SvelteCore SvelteRender SvelteRender.Tiny
open SvelteRender.Rows (ChildFrag CompileRun)
open SvelteRender.Pkg15Components05 (CompSrc sp0 txt treeJs exRc exBlock exAttr exC exProg exBody
  exParams ctxS At InProgram Instantiated HasAttr BelowPre isPre optOf Fallback snippetNames)

/-! ## A template with one component element -/

/-- A component element of the given form with the name `C`. -/
def exEl (form : ElementForm) (attrs : List AttrItem) (children : List Node) : Element :=
  { form, name := "C", nameSpan := sp0, attributes := attrs, children, ending := .endTag, span := sp0 }

/-- The template of the main component is the element; `C.svelte` has `let { children, row } = $props()`
    and the template `{@render children()}{@render children()}`. -/
def exSrcE (e : Element) : List CompSrc :=
  [{ name := "Main", props := [("a", none)], fragment := [.element e] },
   { name := "C", props := [("children", none), ("row", none)],
     fragment := [.renderTag ⟨treeJs "children()", sp0⟩, .renderTag ⟨treeJs "children()", sp0⟩] }]

/-- The attribute `this={C}`. -/
def exThis : AttrItem := .attribute ⟨"this", sp0, .expression (treeJs "C") false sp0, sp0⟩

/-- A direct child without component elements in it. -/
def Flat : Node → Prop
  | .text _ | .comment _ | .expressionTag _ => True
  | .snippetBlock b => b.body = [.expressionTag ⟨treeJs "a", sp0⟩]
  | .element e => e.form = .regular ∧ e.children = []
  | _ => False

theorem flat_none {b b' : Bool} {l : List Node} (hl : ∀ nd ∈ l, Flat nd) {x : Element}
    (h : At b l b' (.element x)) : ¬ CompLike x := by
  cases h with
  | mem hm =>
    have := hl _ hm
    simp only [Flat] at this
    simp [CompLike, this.1]
  | @sub _ _ _ m c _ hm hc hd =>
    have := hl _ hm
    cases hc with
    | element y =>
      simp only [Flat] at this
      rw [this.2] at hd
      cases hd with
      | mem h => cases h
      | sub h _ _ => cases h
    | snippetBody y =>
      simp only [Flat] at this
      rw [this] at hd
      cases hd with
      | mem h => simp at h
      | sub h hc _ => obtain rfl := List.mem_singleton.mp h; cases hc
    | _ => simp only [Flat] at this

/-- The hypotheses `Instantiated` and `Origin` are satisfied for the element of the template itself,
    for every value of `a`. -/
theorem ex_origin {co : CompileRun} {pc : Bool} {E : Element} (hf : ∀ nd ∈ E.children, Flat nd)
    {T : List (Nat × SnipDef)} {props : List (String × AVal)} {snips : List (String × Nat)}
    {v : TV} {vals : List (String × TV)} {s : Scope TV}
    (h : progPC co pc exRc (exSrcE E) = .ok (exProg T props snips))
    (hv : props.mapM (fun (n, a) => do
      let v ← attrValue ctxS [("a", .val v)] a
      pure (n, v) : String × AVal → R TV (String × TV)) = .ok vals)
    (hs : propScope ctxS [("a", .val v)] exC vals snips = .ok s) :
    ∃ pw f group, Instantiated ctxS (exProg T props snips) "C" props snips [("a", .val v)] exC vals s ∧
      Origin co pc exRc (exSrcE E) (exProg T props snips) "C" props snips E pw "Main" f group := by
  have hin : InProgram (exProg T props snips) (.comp "C" props snips) :=
    .inl ⟨_, List.mem_cons_self, .mem List.mem_cons_self⟩
  obtain ⟨e, pw, cur, f, group, g⟩ := origin_of h hin
  have key : e = E ∧ cur = "Main" := by
    obtain ⟨c, hc, hn, hat⟩ := g.place
    simp only [exSrcE, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨?_, hn.symm⟩
      cases hat with
      | mem h => simpa using h
      | sub h hc hd =>
        obtain rfl := List.mem_singleton.mp h
        cases hc
        exact (flat_none hf hd g.form).elim
    · cases hat with
      | mem h => simp at h
      | sub h hc _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h; subst h; cases hc
  obtain ⟨rfl, rfl⟩ := key
  exact ⟨pw, f, group, ⟨hin, rfl, hv, hs⟩, g⟩

/-! ## snippet.props.shadowing-dynamic, snippet.props.named, snippet.props.children-explicit -/

/-- `<svelte:component this={C} children={a}> {#snippet children()}{a}{/snippet}</svelte:component>`. -/
def exDyn : Element :=
  exEl (.special .component) [exThis, .attribute exAttr] [txt " ", .snippetBlock (exBlock "children")]

/-- The attribute gives no prop, and the snippet block is the prop, also with white space preserved. -/
theorem dynamic_lowered : progPC { preserveWhitespace := some true } false exRc (exSrcE exDyn) =
    .ok (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] })] []
      [("children", 0)]) := by
  kernel_rfl

theorem exDyn_flat : ∀ nd ∈ exDyn.children, Flat nd := by
  intro nd h
  simp only [exDyn, exEl, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · trivial
  · rfl

example (v : TV) : ∃ s : Scope TV, ∃ sid def_, s.lookup "children" = some (.snip sid [("a", .val v)]) ∧
    (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] })] []
      [("children", 0)]).snip sid = some def_ := by
  obtain ⟨pw, f, group, hi, g⟩ := ex_origin (v := v) exDyn_flat dynamic_lowered rfl rfl
  have ha : HasAttr "children" exDyn.attributes := ⟨exAttr, by simp [exDyn, exEl], rfl⟩
  obtain ⟨_, _, sid, d, h1, h2, _⟩ := dynamic_shadowing hi g
    (by simp [exDyn, exEl, snippetNames, Pkg15Components05.blocksOf, txt])
    (b := exBlock "children") (by simp [exDyn, exEl]) (.inl ha) (.inl ha) (dflt := none) rfl
  exact ⟨_, sid, d, h1, h2⟩

/-! ## snippet.props.children, snippet.props.children-reactive, snippet.props.children-override -/

/-- `<C><!--c-->{#snippet children()}{a}{/snippet}</C>`. -/
def exComment : Element :=
  exEl .component [] [.comment ⟨"c", sp0⟩, .snippetBlock (exBlock "children")]

/-- With `preserveComments` the comment is the content, in place of the snippet block. -/
theorem comment_lowered : progPC {} true exRc (exSrcE exComment) =
    .ok (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] }),
      (1, { params := none, body := [], group := [("children", 0)] })] [] [("children", 1)]) := by
  kernel_rfl

/-- Without the option the snippet block is the prop. -/
theorem comment_default : progPC {} false exRc (exSrcE exComment) =
    .ok (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] })] []
      [("children", 0)]) := by
  kernel_rfl

theorem exComment_flat : ∀ nd ∈ exComment.children, Flat nd := by
  intro nd h
  simp only [exComment, exEl, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · trivial
  · rfl

theorem exComment_attr : ¬ HasAttr "children" exComment.attributes := by
  rintro ⟨_, h, _⟩; simp [exComment, exEl] at h

/-- The hypotheses of `children_override`, and so those of `implicit_children`. -/
example (v : TV) : ∃ pw f group s, Instantiated ctxS
    (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] }),
      (1, { params := none, body := [], group := [("children", 0)] })] [] [("children", 1)])
    "C" [] [("children", 1)] [("a", .val v)] exC [] s ∧
    Origin {} true exRc (exSrcE exComment)
    (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] }),
      (1, { params := none, body := [], group := [("children", 0)] })] [] [("children", 1)])
    "C" [] [("children", 1)] exComment pw "Main" f group ∧
    HasBlock "children" exComment ∧ ¬ HasAttr "children" exComment.attributes ∧
    ((pw = true ∧ ∃ t, .text t ∈ exComment.children) ∨
      (true = true ∧ ∃ c, .comment c ∈ exComment.children)) := by
  obtain ⟨pw, f, group, hi, g⟩ := ex_origin (v := v) exComment_flat comment_lowered rfl rfl
  exact ⟨pw, f, group, _, hi, g, ⟨exBlock "children", by simp [exComment, exEl], rfl⟩, exComment_attr,
    .inr ⟨rfl, ⟨"c", sp0⟩, by simp [exComment, exEl]⟩⟩

/-- The hypotheses of `explicit_children`: the same element without the option. -/
example (v : TV) : ∃ pw f group s, Instantiated ctxS
    (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] })] []
      [("children", 0)])
    "C" [] [("children", 0)] [("a", .val v)] exC [] s ∧
    Origin {} false exRc (exSrcE exComment)
    (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] })] []
      [("children", 0)])
    "C" [] [("children", 0)] exComment pw "Main" f group ∧
    ∀ nd ∈ exComment.children, ¬ IsChild pw false nd := by
  obtain ⟨pw, f, group, hi, g⟩ := ex_origin (v := v) exComment_flat comment_default rfl rfl
  refine ⟨pw, f, group, _, hi, g, fun nd h => ?_⟩
  simp only [exComment, exEl, List.mem_cons, List.not_mem_nil, or_false] at h
  rw [← inChildren_iff]
  rcases h with rfl | rfl <;> simp [inChildren]

/-- The hypotheses of `children_live` for the scopes: `C.svelte` renders `children` twice, and its root
    fragment declares nothing. -/
example (v : TV) : ∃ s s1, propScope ctxS [("a", .val v)] exC [] [("children", 1)] = .ok s ∧
    fragScope ctxS s exC.body = .ok s1 ∧ s1.lookup "children" = s.lookup "children" ∧
    exC.body = [] ++ .render "children" [] false :: [.render "children" [] false] :=
  ⟨_, _, rfl, rfl, rfl, rfl⟩

/-! ## snippet.props.children-whitespace, snippet.props.children-attribute -/

/-- `<p slot="s"></p>`. -/
def exSlotted : Element :=
  { form := .regular, name := "p", nameSpan := sp0,
    attributes := [.attribute ⟨"slot", sp0, .chunks .double [.text "s" "s" sp0], sp0⟩],
    children := [], ending := .endTag, span := sp0 }

/-- `<C> <!--c-->{#snippet row()}{a}{/snippet}<p slot="s"></p></C>`. -/
def exNone : Element :=
  exEl .component [] [txt " ", .comment ⟨"c", sp0⟩, .snippetBlock (exBlock "row"), .element exSlotted]

theorem none_lowered : progPC {} false exRc (exSrcE exNone) =
    .ok (exProg [(0, { params := exParams, body := exBody, group := [("row", 0)] })] []
      [("row", 0)]) := by
  kernel_rfl

theorem exNone_flat : ∀ nd ∈ exNone.children, Flat nd := by
  intro nd h
  simp only [exNone, exEl, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · rfl
  · exact ⟨rfl, rfl⟩

/-- `no_children_default` applies: the child sees undefined. -/
example (v : TV) : ∃ s : Scope TV, propScope ctxS [("a", .val v)] exC [] [("row", 0)] = .ok s ∧
    ∃ b, s.lookup "children" = some b ∧ Fallback ctxS none b := by
  obtain ⟨pw, f, group, hi, g⟩ := ex_origin (v := v) exNone_flat none_lowered rfl rfl
  refine ⟨_, hi.scope, (no_children_default hi g ?_ ?_ ?_ ?_ (dflt := none) rfl).2⟩
  · intro c hc
    simp only [exSrcE, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  · intro c hc ⟨m, b, k, b', hm, hp, _, _⟩
    simp only [exSrcE, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · cases hm with
      | mem h => obtain rfl := List.mem_singleton.mp h; cases hp
      | sub h hc hd =>
        obtain rfl := List.mem_singleton.mp h
        cases hc
        cases hd with
        | mem h =>
          simp only [exNone, exEl, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> cases hp
        | sub h hc hd =>
          simp only [exNone, exEl, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl
          · cases hc
          · cases hc
          · cases hc
            cases hd with
            | mem h => obtain rfl := List.mem_singleton.mp h; cases hp
            | sub h hc _ => obtain rfl := List.mem_singleton.mp h; cases hc
          · cases hc
            cases hd with
            | mem h => cases h
            | sub h _ _ => cases h
    · cases hm with
      | mem h => simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h; subst h; cases hp
      | sub h hc _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h; subst h; cases hc
  · intro nd h
    simp only [exNone, exEl, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · refine .inl ⟨_, rfl, fun c hc => ?_⟩
      obtain rfl : c = ' ' := by simpa using hc
      exact .inl rfl
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, rfl, by simp [exBlock]⟩))
    · exact .inr (.inr (.inr (by decide)))
  · rintro ⟨_, h, _⟩; simp [exNone, exEl] at h

/-- `<C children={a}>{a}</C>`. -/
def exValue : Element := exEl .component [.attribute exAttr] [.expressionTag ⟨treeJs "a", sp0⟩]

theorem value_lowered : progPC {} false exRc (exSrcE exValue) =
    .ok (exProg [] [("children", .expr (treeJs "a"))] []) := by
  kernel_rfl

/-- The hypotheses of `children_attribute`, for every value of `a`, also undefined. -/
example (v : TV) : ∃ pw f group s vals,
    Instantiated ctxS (exProg [] [("children", .expr (treeJs "a"))] []) "C" [("children", .expr (treeJs "a"))] [] [("a", .val v)] exC vals s ∧
    Origin {} false exRc (exSrcE exValue) (exProg [] [("children", .expr (treeJs "a"))] [])
      "C" [("children", .expr (treeJs "a"))] [] exValue pw "Main"
      f group ∧ HasAttr "children" exValue.attributes ∧ ¬ HasBlock "children" exValue := by
  have hv : ctxS.eval [("a", .val v)] (treeJs "a") = .ok v := by
    show runO env (evaluate (host (Pkg15Components05.asValues [("a", .val v)])) (treeJs "a")) = _
    simp only [evaluate, treeJs, show parseExpr "a" = some (.var "a") by kernel_rfl]
    rfl
  obtain ⟨s, hs⟩ : ∃ s, propScope ctxS [("a", .val v)] exC [("children", v)] [] = .ok s := by
    cases v <;> exact ⟨_, rfl⟩
  obtain ⟨pw, f, group, hi, g⟩ := ex_origin (v := v) (vals := [("children", v)])
    (E := exValue) (fun nd h => by
      simp only [exValue, exEl, List.mem_singleton] at h; subst h; trivial) value_lowered
    (by simp only [List.mapM_cons, List.mapM_nil, attrValue, hv]; rfl) hs
  exact ⟨pw, f, group, s, _, hi, g, ⟨exAttr, by simp [exValue, exEl], rfl⟩,
    fun ⟨_, h, _⟩ => by simp [exValue, exEl] at h⟩

/-! ## Arguments of a render tag -/

/-- The hypotheses of `render_arguments`: a snippet with one parameter, for every value of the
    argument. -/
example (v : TV) : ∃ bs, ctxS.bindParams [] (treeJs "i") [v] = .ok bs ∧
    bs = [("i", v)] := by
  refine ⟨_, ?_, rfl⟩
  show runO env (bindParameters (host (Pkg15Components05.asValues [])) (treeJs "i") [v]) = _
  simp only [bindParameters, treeJs, show parseParams "i" = some [.id "i"] by kernel_rfl]
  cases v <;> rfl

/-- The hypothesis of `preserved_pre`: `<pre><C></C></pre>`. -/
example : At false [.element { exSlotted with name := "pre", children := [.element (exEl .component [] [])] }]
    false (.element { exSlotted with name := "pre", children := [.element (exEl .component [] [])] }) ∧
    isPre (.element { exSlotted with name := "pre", children := [.element (exEl .component [] [])] }) = true ∧
    At true [.element (exEl .component [] [])] true (.element (exEl .component [] [])) :=
  ⟨.mem List.mem_cons_self, rfl, .mem List.mem_cons_self⟩

end SvelteRender.Pkg10TemplateTags07
