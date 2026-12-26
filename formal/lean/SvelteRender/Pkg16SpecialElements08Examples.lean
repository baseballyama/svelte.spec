/-
  Annex D.6 (SvelteRender), package 16-special-elements-08, part 5: the hypotheses of the theorems of
  SvelteRender/Pkg16SpecialElements08Theorems.lean can be satisfied. The run of `page` mounts a component
  and updates it once; it shows an element for each theorem, and the theorems are applied to them.

  ```svelte
  <svg>
    {#if t}<svelte:element this={t} />{/if}
    <foreignObject><svelte:element this={t} /></foreignObject>
    <svelte:element this={t} xmlns="other" />
  </svg>
  <math><svelte:element this={t} /></math>
  <svelte:element this={'svg'} xmlns="http://www.w3.org/1998/Math/MathML" />
  <svelte:element this={t} xmlns="http://www.w3.org/2000/svg" />
  <svelte:element this={t} xmlns={n} />
  ```

  The first state has `t = "p"` and `n = "one"`, the second one `t = "p"` and `n = "two"`.
-/
import SvelteRender.Pkg16SpecialElements08Theorems

namespace SvelteRender.Pkg16SpecialElements08.Ex

open SvelteCore SvelteRender.Unify

/-- Values of the example: undefined and Strings (sec-annex-d-render-javascript). -/
abbrev W := Option String

/-- Evaluation for the example (sec-annex-d-render-javascript): an expression is a name of the scope, or
    stands for its own text. -/
def ctx : RCtx W where
  eval sc e := match sc.lookup e.text with
    | some (.val v) => .ok v
    | _ => .ok (some e.text)
  text v := .ok (v.getD "")
  truthy v := v.isSome && v != some ""
  nullish v := v.isNone
  string? v := v
  list _ := .ok []
  bind _ _ _ := .ok []
  bindParams _ _ _ := .ok []
  sameValueZero a b := a == b
  strictEq a b := a == b
  isUndefined v := v.isNone
  classOf _ v := .ok v
  awaitState v := .ok (.value v)
  index i := some (toString i)
  ofString s := some s
  true_ := some "true"
  undefined := none
  duplicateKey := some "each_key_duplicate"
  reset := none

/-- An expression (sec-annex-d-core-js). -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }
/-- An attribute whose value is an expression (sec-attributes-syntax). -/
def attrE (n t : String) : AttrItem :=
  .attribute { name := n, nameSpan := ⟨0, 0⟩, value := .expression (js t) false ⟨0, 0⟩, span := ⟨0, 0⟩ }
/-- An attribute whose value is a text (sec-attributes-syntax). -/
def attrT (n t : String) : AttrItem :=
  .attribute { name := n, nameSpan := ⟨0, 0⟩, value := .chunks .double [.text t t ⟨0, 0⟩], span := ⟨0, 0⟩ }
/-- A regular element (sec-elements-syntax). -/
def el (n : String) (kids : List Node) : Node :=
  .element { form := .regular, name := n, nameSpan := ⟨0, 0⟩, attributes := [], children := kids,
             ending := .endTag, span := ⟨0, 0⟩ }
/-- A `svelte:element` (sec-svelte-element). -/
def se (tag : String) (attrs : List AttrItem) : Node :=
  .element { form := .special .element, name := "svelte:element", nameSpan := ⟨0, 0⟩,
             attributes := attrE "this" tag :: attrs, children := [], ending := .selfClosing, span := ⟨0, 0⟩ }

/-- The component of the example (sec-svelte-element-namespace). -/
def page : Comp where
  name := "Main"
  props := []
  fragment := [
    el "svg" [.ifBlock { branches := [{ test := js "t", body := [se "t" []], span := ⟨0, 0⟩ }],
                         alternate := none, span := ⟨0, 0⟩ },
      el "foreignObject" [se "t" []], se "t" [attrT "xmlns" "other"]],
    el "math" [se "t" []],
    se "svg" [attrT "xmlns" mathUri], se "t" [attrT "xmlns" svgUri], se "t" [attrE "xmlns" "n"]]

/-- The program of the example (sec-compile-options). -/
def env : Env := { comps := [page] }

/-- The root scope of a step of the example (sec-term-flush). -/
def scope (n : W) : List (String × W) := [("t", some "p"), ("n", n)]

/-- The states of the example, newest first (sec-term-mount, sec-term-flush). -/
def states : List (St W) := (runAll env ctx (fun _ => none) page [scope (some "one"), scope (some "two")]).1

/-- The elements of a state: identity, namespace, tag and value of the `xmlns` expression
    (sec-createdynamicelement). -/
def shown (s : St W) : List (Nat × String × String × Option W) :=
  (s.occs env page).map fun o => (o.id, o.ns, o.tag, o.xv)

theorem states_shown : states.map shown =
    [[(1, svgUri, "p", none), (3, htmlUri, "p", none), (4, htmlUri, "p", none), (6, mathUri, "p", none),
      (7, svgUri, "svg", none), (8, svgUri, "p", none), (9, "one", "p", some (some "two"))],
     [(1, svgUri, "p", none), (3, htmlUri, "p", none), (4, htmlUri, "p", none), (6, mathUri, "p", none),
      (7, svgUri, "svg", none), (8, svgUri, "p", none), (9, "one", "p", some (some "one"))]] := by
  decide +kernel

/-- The states of the example are a run (the hypothesis `Run` of the theorems). -/
theorem states_run : ∃ s t, states = s :: t ∧ Run env ctx (fun _ => none) page (s :: t) := by
  rcases runAll_run env ctx (fun _ => none) page [scope (some "one"), scope (some "two")] with h | h
  · have := states_shown
    unfold states at this
    rw [h] at this
    cases this
  · obtain ⟨s, t, e, -⟩ := run_inv _ _ _ h
    exact ⟨s, t, e, e ▸ h⟩

/-- The enclosing constructs and `xmlns` attributes of the example: the hypotheses `Near` and those about
    `o.x` and `o.tag` of `svg_parent`, `foreign_object`, `xmlns_other`, `mathml_parent`, `svg_tag`,
    `xmlns_svg` and `dynamic_xmlns` hold, in this order. -/
theorem states_places : states.map (fun s => (s.occs env page).map fun o => (o.anc, o.x, o.tag)) =
    List.replicate 2 [
      ([.block, .regular "svg" .svg], .none, "p"),
      ([.regular "foreignObject" .svg, .regular "svg" .svg], .none, "p"),
      ([.regular "svg" .svg], .text "other", "p"),
      ([.regular "math" .mathml], .none, "p"),
      ([], .text mathUri, "svg"),
      ([], .text svgUri, "p"),
      ([], .expr, "p")] := by
  decide +kernel

example : Near [.block, .regular "svg" .svg] "svg" .svg := .block (.here _ _ _)
example : Near [.dynamic .none, .block, .regular "g" .svg] "g" .svg :=
  .dynamic (fun _ h => by cases h) (.block (.here _ _ _))

/-- `dynamic_xmlns` for the example: the value when the element was created counts, not the later one. -/
example : ∃ s t, states = s :: t ∧ ∀ o ∈ s.occs env page, o.x = .expr →
    ∃ s0 ∈ s :: t, ∃ o0 ∈ s0.occs env page, o0.id = o.id ∧ ∃ v, o0.xv = some v ∧
      (ctx.nullish v = false → ctx.text v = .ok o.ns) := by
  obtain ⟨s, t, e, hr⟩ := states_run
  refine ⟨s, t, e, fun o ho hx => ?_⟩
  obtain ⟨later, s0, earlier, h, -, o0, h0, hi, v, hv, -, hn⟩ := dynamic_xmlns hr ho hx
  exact ⟨s0, by rw [h]; exact List.mem_append_right _ List.mem_cons_self, o0, h0, hi, v, hv, hn⟩

end SvelteRender.Pkg16SpecialElements08.Ex
