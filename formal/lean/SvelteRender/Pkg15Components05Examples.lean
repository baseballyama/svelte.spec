/-
  Annex D.6, package 15-components-05 (sec-annex-d-render-pkg-15-components-05): examples that satisfy the
  hypotheses of the theorems of the package, evaluated on the definitions that the command
  `component-content` runs.

  * `tinyTree`: the values and the expressions of the tiny language satisfy `TreeHost`, so
    `tree_render` holds for the executable: `tiny_tree`;
  * the examples on `progOf`: elements with and without content that counts, and the props of their
    nodes.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components05Recursion
import SvelteRender.Pkg15Components05Render
import SvelteRender.Pkg15Components05Layers
import SvelteRender.Pkg15Components05Command
import Lean.Elab.Tactic

namespace SvelteRender.Pkg15Components05

open SvelteCore SvelteRender SvelteRender.Tiny

open Lean Elab Tactic Meta in
/-- Prove an equation by `Eq.refl` of its left side, which the kernel alone checks: the elaborator
    needs minutes to compare the results of the parser and of the lowering. -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let some (_, l, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl l)
  pure []

/-! ## The tree component with the values of the tiny language -/

mutual
/-- A tree as an object of the tiny language: `{ label, kids: [...] }` (component.recursive). -/
def encTree : LTree → TV
  | .node l ks => .obj [("label", .str l), ("kids", .arr (encTrees ks))]
/-- `encTree` for a list. -/
def encTrees : List LTree → List TV
  | [] => []
  | t :: ts => encTree t :: encTrees ts
end

theorem encTrees_map : ∀ ts, encTrees ts = ts.map encTree
  | [] => rfl
  | t :: ts => by rw [encTrees, encTrees_map ts]; rfl

theorem read_lookup {s : Scope TV} {n : String} {b : Bind TV} (h : s.lookup n = some b) :
    ∃ i, s.findIdx? (fun b => b.1 == n) = some i ∧ ∃ m, s[i]? = some (m, b) := by
  induction s with
  | nil => cases h
  | cons p s ih =>
    obtain ⟨m, c⟩ := p
    rw [List.lookup_cons] at h
    by_cases hm : n = m
    · subst hm
      simp only [BEq.rfl, Option.some.injEq] at h
      subst h
      exact ⟨0, by simp [List.findIdx?_cons], n, rfl⟩
    · have h1 : (n == m) = false := by simpa using hm
      have h2 : (m == n) = false := by simpa using fun h => hm h.symm
      rw [h1] at h
      obtain ⟨i, hi, k, hk⟩ := ih h
      exact ⟨i + 1, by simp [List.findIdx?_cons, h2, hi], k, by simpa using hk⟩

/-- `ctxS` reads a variable from the innermost binding of its name (sec-resolvebinding). -/
theorem read_var {s : Scope TV} {n : String} {v : TV} (h : s.lookup n = some (.val v)) :
    readVar (m := OM TV Unit) (H := Unit) (host (asValues s)) n = pure v := by
  have h' : (asValues s).lookup n = some (.val v) := by
    induction s with
    | nil => cases h
    | cons p s ih =>
      obtain ⟨m, c⟩ := p
      simp only [asValues, List.map_cons, List.lookup_cons] at h ⊢
      split at h
      · cases h; rfl
      · exact ih h
  obtain ⟨i, hi, m, hm⟩ := read_lookup h'
  simp only [readVar, host, hi, hm]

theorem parse_label : parseExpr "node.label" = some (.mem (.var "node") "label" false) := by kernel_rfl
theorem parse_kids : parseExpr "node.kids" = some (.mem (.var "node") "kids" false) := by kernel_rfl
theorem parse_k : parseExpr "k" = some (.var "k") := by kernel_rfl

/-- `ctxS` evaluates `x.k` for a variable `x` whose value is an object (sec-annex-d-render-tiny). -/
theorem eval_member {s : Scope TV} {x k text : String} {kvs : List (String × TV)} {n : Nat}
    (hp : parseExpr text = some (.mem (.var x) k false)) (hn : fuelOf text = n + 2)
    (h : s.lookup x = some (.val (.obj kvs))) :
    ctxS.eval s (treeJs text) = .ok ((kvs.lookup k).getD .undef) := by
  show runO env (evaluate (host (asValues s)) (treeJs text)) = _
  simp only [evaluate, treeJs, hp, hn, evalT, read_var h]
  rfl

/-- **The values and expressions of the executable satisfy the hypotheses of `tree_render`.** -/
def tinyTree : TreeHost ctxS encTree where
  labelV t := match t with | .node l _ => .str l
  kidsV t := match t with | .node _ ks => .arr (encTrees ks)
  label s t h := by
    obtain ⟨l, ks⟩ := t
    rw [encTree] at h
    rw [eval_member (n := 142) parse_label (by decide +kernel) h]
    rfl
  text l ks := by
    show runO env (pure (toStr (.str l))) = _
    rw [toStr]
    rfl
  kids s t h := by
    obtain ⟨l, ks⟩ := t
    rw [encTree] at h
    rw [eval_member (n := 134) parse_kids (by decide +kernel) h]
    rfl
  list l ks := by
    rw [← encTrees_map]
    rfl
  bind s v := by rfl
  item s v h := by
    have h1 := read_var h
    show runO env (evaluate (host (asValues s)) (treeJs "k")) = _
    simp only [evaluate, treeJs, parse_k]
    show runO env (evalT (host (asValues s)) (71 + 1) (.var "k")) = _
    simp only [evalT, h1]
    rfl
  defined t := by cases t; rfl

/-- The DOM that the executable gives for the tree component, for every tree (component.recursive). -/
theorem tiny_tree (t : LTree) :
    render treeProg ctxS (height t) (treeScope encTree t) treeBody = .ok [treeDom t] :=
  tree_render tinyTree t _ (Nat.le_refl _)

/-- The hypothesis of `recursion_terminates` for the executable. -/
example (t : LTree) : Acc (fun y x => Instantiates treeProg ctxS x y) (treeScope encTree t, treeBody) :=
  tree_acc tinyTree t

/-! ## A program with content -/

/-- A span; positions do not matter here. -/
def sp0 : Span := ⟨0, 0⟩

/-- A component element. -/
def compEl (name : String) (attrs : List AttrItem) (children : List Node) : Element :=
  { form := .component, name, nameSpan := sp0, attributes := attrs, children, ending := .endTag, span := sp0 }

/-- A text node. -/
def txt (s : String) : Node := .text ⟨s, s, sp0⟩

/-- The template of the main component is `<C attrs>children</C>`; `C.svelte` has
    `let { children, row } = $props()` and the template `{@render children()}{@render children()}`. -/
def exSrc (attrs : List AttrItem) (children : List Node) : List CompSrc :=
  [{ name := "Main", props := [("a", none)], fragment := [.element (compEl "C" attrs children)] },
   { name := "C", props := [("children", none), ("row", none)],
     fragment := [.renderTag ⟨treeJs "children()", sp0⟩, .renderTag ⟨treeJs "children()", sp0⟩] }]

/-- The answer of the oracle for the render tags of the example. -/
def exRc : Js → Option (String × List Js × Bool) := fun _ => some ("children", [], false)

/- It is what the command takes from the text. -/
#guard (renderCall (treeJs "children()")).map (fun (n, args, o) => (n, args.length, o)) == some ("children", 0, false)

/-- U+00A0 counts as content; U+0020 does not, unless white space is preserved. -/
example : Counts false (txt "\u00a0") ∧ ¬ Counts false (txt " ") ∧ Counts true (txt " ") := by
  refine ⟨(isContentN_iff _ _).mp (by decide), fun h => ?_, (isContentN_iff _ _).mp (by decide)⟩
  exact absurd ((isContentN_iff _ _).mpr h) (by decide)

/-- `{#snippet name()}{a}{/snippet}`. -/
def exBlock (name : String) : SnippetBlock :=
  { name := ⟨name, sp0⟩, parameters := { kind := .parameters, span := sp0, text := "" },
    typeParameters := none, body := [.expressionTag ⟨treeJs "a", sp0⟩], span := sp0 }

/-- The attribute `children={a}`. -/
def exAttr : Attribute :=
  { name := "children", nameSpan := sp0, value := .expression (treeJs "a") false sp0, span := sp0 }

/-- `C.svelte` after the lowering. -/
def exC : CompDef :=
  { props := [("children", none), ("row", none)], body := List.replicate 2 (.render "children" [] false) }

/-- The program of the example, for the props of the component node and the snippet table. -/
def exProg (snippets : List (Nat × SnipDef)) (props : List (String × AVal))
    (snips : List (String × Nat)) : Prog :=
  { snippets, comps := [("Main", { props := [("a", none)], body := [.comp "C" props snips] }),
      ("C", exC)] }

/-- The body `{a}`. -/
def exBody : List RNode := [.text [.expr (treeJs "a")]]

/-- The parameters of `exBlock`. -/
def exParams : Option Js := Lower.paramsOf { kind := .parameters, span := sp0, text := "" }

/- There are none. -/
#guard exParams.isNone

/-- White space and the snippet block `row`: no prop `children`. -/
def absentContent : List Node := [txt " ", .snippetBlock (exBlock "row"), .comment ⟨"c", sp0⟩]

theorem content_lowered : progOf {} exRc (exSrc [] [.expressionTag ⟨treeJs "a", sp0⟩]) =
    .ok (exProg [(0, { params := none, body := exBody, group := [] })] [] [("children", 0)]) := by
  kernel_rfl

theorem absent_lowered : progOf {} exRc (exSrc [] absentContent) =
    .ok (exProg [(0, { params := exParams, body := exBody, group := [("row", 0)] })] [] [("row", 0)]) := by
  kernel_rfl

theorem attribute_lowered : progOf {} exRc (exSrc [.attribute exAttr] [.expressionTag ⟨treeJs "a", sp0⟩]) =
    .ok (exProg [] [("children", .expr (treeJs "a"))] []) := by
  kernel_rfl

/-- With white space preserved the same white space is the prop `children`, in place of the snippet
    block of this name (component.props.children-preserve-whitespace). -/
theorem preserved_lowered :
    progOf { preserveWhitespace := some true } exRc (exSrc [] [txt " ", .snippetBlock (exBlock "children")]) =
      .ok (exProg [(0, { params := exParams, body := exBody, group := [("children", 0)] }),
        (1, { params := none, body := [.text [.text " "]], group := [("children", 0)] })] []
        [("children", 1)]) := by
  kernel_rfl

/-- The hypotheses `Instantiated` and `FromElement` of `child_snippet`, `child_content`,
    `child_absent` and `updated_content` are satisfied by a component node without attributes, for
    every value of `a`. -/
theorem ex_satisfied {co : Rows.CompileRun} {src : List CompSrc} {T : List (Nat × SnipDef)}
    {snips : List (String × Nat)} {v : TV} (h : progOf co exRc src = .ok (exProg T [] snips))
    {s : Scope TV}
    (hs : propScope ctxS [("a", .val v)] exC [] snips = .ok s) :
    ∃ e pw f group d, Instantiated ctxS (exProg T [] snips) "C" [] snips [("a", .val v)] d [] s ∧
      FromElement co exRc src (exProg T [] snips) "C" [] snips e pw f group := by
  have hin : InProgram (exProg T [] snips) (.comp "C" [] snips) :=
    .inl ⟨_, List.mem_cons_self, .mem List.mem_cons_self⟩
  obtain ⟨e, pw, f, group, he⟩ := element_of h hin
  exact ⟨e, pw, f, group, _, ⟨hin, rfl, rfl, hs⟩, he⟩

example (v : TV) := ex_satisfied (v := v) content_lowered rfl
example (v : TV) := ex_satisfied (v := v) absent_lowered rfl
example (v : TV) := ex_satisfied (v := v) preserved_lowered rfl

/-- `child_text_preserved` applies to the program of `preserved_lowered`: its components are compiled
    with the option. -/
example : ∀ c ∈ exSrc [] [txt " ", .snippetBlock (exBlock "children")],
    optOf { preserveWhitespace := some true } c = true := by
  intro c hc
  simp only [exSrc, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- `child_absent_default` applies to an element at the root of a template without the option. -/
example : (∀ c ∈ exSrc [] [txt " "], optOf {} c = false) ∧
    ∀ c ∈ exSrc [] [txt " "], ¬ BelowPre c.fragment (.element (compEl "C" [] [txt " "])) := by
  constructor
  · intro c hc
    simp only [exSrc, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  · intro c hc ⟨m, b, k, b', hm, hp, _, _⟩
    simp only [exSrc, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · cases hm with
      | mem h => obtain rfl := List.mem_singleton.mp h; cases hp
      | sub h hc hd =>
        obtain rfl := List.mem_singleton.mp h
        cases hc
        cases hd with
        | mem h => obtain rfl := List.mem_singleton.mp h; cases hp
        | sub h hc _ => obtain rfl := List.mem_singleton.mp h; cases hc
    · cases hm with
      | mem h => simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h; subst h; cases hp
      | sub h hc _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h; subst h; cases hc

/-- The hypotheses of `child_attribute` are satisfied by the attribute `children={a}` with content,
    for every value of `a`, also undefined. -/
example (v : TV) : ∃ e pw f group d vals s,
    Instantiated ctxS (exProg [] [("children", .expr (treeJs "a"))] []) "C"
      [("children", .expr (treeJs "a"))] [] [("a", .val v)] d vals s ∧
    FromElement {} exRc (exSrc [.attribute exAttr] [.expressionTag ⟨treeJs "a", sp0⟩])
      (exProg [] [("children", .expr (treeJs "a"))] []) "C" [("children", .expr (treeJs "a"))] [] e pw f group ∧
    HasAttr "children" e.attributes := by
  have hin : InProgram (exProg [] [("children", .expr (treeJs "a"))] [])
      (.comp "C" [("children", .expr (treeJs "a"))] []) :=
    .inl ⟨_, List.mem_cons_self, .mem List.mem_cons_self⟩
  obtain ⟨e, pw, f, group, he⟩ := element_of attribute_lowered hin
  have ha : HasAttr "children" e.attributes := (compProps_mem he.props.attrs _).mp (by simp)
  have hv : ctxS.eval [("a", .val v)] (treeJs "a") = .ok v := by
    show runO env (evaluate (host (asValues [("a", .val v)])) (treeJs "a")) = _
    simp only [evaluate, treeJs, show parseExpr "a" = some (.var "a") by kernel_rfl]
    rfl
  obtain ⟨s, hs⟩ : ∃ s, propScope ctxS [("a", .val v)] exC [("children", v)] [] = .ok s := by
    cases v <;> exact ⟨_, rfl⟩
  refine ⟨e, pw, f, group, _, [("children", v)], s, ⟨hin, rfl, ?_, hs⟩, he, ha⟩
  simp only [List.mapM_cons, List.mapM_nil, attrValue, hv]
  rfl

/-- The hypothesis of `recursion_measure` is satisfied, by a component that instantiates another
    one: the number of nodes decreases. -/
example (C : RCtx TV) : ∀ sc ns s b,
    Instantiates { snippets := [], comps := [("C", { props := [], body := [] })] } C (sc, ns) (s, b) →
      b.length < ns.length := by
  intro sc ns s b ⟨s0, n, hs, hn, h⟩
  have hb : b = [] := by
    clear hn hs
    simp only at h
    generalize hP : ({ snippets := [], comps := [("C", { props := [], body := [] })] } : Prog) = P at h
    induction h with
    | snippet _ _ h _ => subst hP; cases h
    | failed _ h _ => subst hP; cases h
    | component _ h _ =>
      subst hP
      simp only [Prog.comp, List.lookup_cons] at h
      split at h
      · cases h; rfl
      · cases h
    | _ => assumption
  subst hb
  exact List.length_pos_of_mem hn

/-! ## The lowering of a component that names itself -/

/-- A regular element without attributes. -/
def regEl (name : String) (children : List Node) : Node :=
  .element { form := .regular, name, nameSpan := sp0, attributes := [], children, ending := .endTag, span := sp0 }

/-- `<Tree node={k} />`. -/
def treeSelf : Node :=
  .element (compEl "Tree" [.attribute ⟨"node", sp0, .expression (treeJs "k") false sp0, sp0⟩] [])

/-- The source of `Tree.svelte`:
    `<ul><li>{node.label}</li>{#each node.kids as k}<Tree node={k} />{/each}</ul>`. -/
def treeSrc : List CompSrc :=
  [{ name := "Tree", props := [("node", none)],
     fragment := [regEl "ul" [regEl "li" [.expressionTag ⟨treeJs "node.label", sp0⟩],
       .eachBlock ⟨treeJs "node.kids", some (treeJs "k"), none, none, [treeSelf], none, sp0⟩]] }]

/-- **A component can name itself** (component.recursive): the lowering accepts a template that
    instantiates its own component, and gives the program `treeProg` of `tree_render`. -/
theorem tree_lowered : progOf {} exRc treeSrc = .ok treeProg := by
  kernel_rfl

/-- So the program of the source of `Tree.svelte` renders every tree completely, with the values and
    expressions of the executable (component.recursive). -/
theorem tree_source_render {P : Prog} (h : progOf {} exRc treeSrc = .ok P) (t : LTree) :
    ∃ d, P.comp "Tree" = some d ∧
      render P ctxS (height t) (treeScope encTree t) d.body = .ok [treeDom t] := by
  rw [tree_lowered] at h
  cases h
  exact ⟨_, rfl, tiny_tree t⟩

/-! ## The layers -/

/-- The hypothesis of `content_wins`, `snippet_wins` and `children_only_from` is satisfied by a start
    tag with a binding of any name, for every content. -/
example {P : Type} (I : SvelteReactivity.Pkg15Components04.Host P) (val : String → SvelteReactivity.StateExt.XJ P)
    (eq : Nat → SvelteReactivity.StateExt.SV P → SvelteReactivity.StateExt.SV P → Bool)
    (d : Directive) (children : List Node) (pw : Bool) (σ : Nat → SvelteReactivity.StateExt.SV P)
    (h : SvelteReactivity.StateExt.H P) :
    ∃ L, SvelteReactivity.Pkg15Components04.To eq
      (SvelteReactivity.Pkg15Components04.createProps I [.directive d]
        (contentEntries val (contentNames pw [.directive d] children))) σ h L σ h :=
  ⟨_, rfl, rfl⟩

end SvelteRender.Pkg15Components05
