/-
  Annex D.6 (SvelteRender), work package 02-markup-07: a `slot` element that is a regular element creates
  a DOM `slot` element (markup.classify.slot-shadowroot): in the lowering that the subcommand `render`
  runs and in the mount of the result (sec-instantiateregularelement). When a `slot` element is a regular
  element is `SvelteStatic.Pkg02Markup07.slot_regular_iff`.

  And the last sentence of attr.warning.quoted: on a regular element, `a="{x}"` is lowered as `a={x}`
  (`quoted_same`), except for `class` (attr.class.quoted-expression).
-/
import SvelteRender.Rows1016Head
import SvelteRender.UnifyExamples
import SvelteRender.Pkg12Events06Lower

namespace SvelteRender.Pkg02Markup07

open SvelteCore SvelteRender.Lower SvelteRender.Unify SvelteRender.BindEventsExt

variable {V : Type}

theorem r_bind {α β : Type} {x : R V α} {f : α → R V β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- **markup.classify.slot-shadowroot, the DOM**: the lowering of an element named `slot` with the form of
    a regular element is one element node with the tag `slot`, in the namespace of its place, and every
    mount of this node creates exactly one DOM node, an element with the tag name `slot`, whose children
    are the DOM of the content of the element (sec-instantiateregularelement, markup.element.create). -/
theorem slot_creates (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (n : Nat)
    (f : FCtx) (fns : Ns) (e : Element) (hf : e.form = .regular) (hn : e.name = "slot") (s s' : LState)
    (out : List RNode) (h : lowerNodeU comps renderCall (n + 1) f fns (.element e) s = .ok (out, s')) :
    ∃ attrs kids s1, lowerFragU comps renderCall n
        (f.inside "slot" (elemNs "slot" fns f.encl) (ofM (Markup.childNs "slot" (clsU f.cls "slot" e.children))))
        (.regular "slot" (clsU f.cls "slot" e.children)) e.children s1 = .ok (kids, s') ∧
      out = [.element (elemNs "slot" fns f.encl) "slot" attrs kids] ∧
      ∀ (P : Prog) (C : RCtx V) (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V))) (p : List Nat)
        (sc : Scope V) (x : Inst V),
        mNode P C g callM p sc (.element (elemNs "slot" fns f.encl) "slot" attrs kids) = .ok x →
        ∃ d sc' is, mList P C g callM p 0 sc' kids = .ok is ∧
          Inst.view x = [.elem (elemNs "slot" fns f.encl) "slot" d (Inst.viewL is)] := by
  simp only [lowerNodeU, hf, hn] at h
  obtain ⟨_, s1, _, h⟩ := sbind_ok h
  obtain ⟨attrs, s2, _, h⟩ := sbind_ok h
  obtain ⟨kids, s3, hk, h⟩ := sbind_ok h
  obtain ⟨rfl, rfl⟩ := spure_ok h
  refine ⟨attrs, kids, s2, hk, ?_, ?_⟩
  · have : "slot".toLower = "slot" := by decide +kernel
    rw [this]; split <;> rfl
  · intro P C g callM p sc x hx
    simp only [mNode] at hx
    obtain ⟨d, _, hx⟩ := r_bind hx
    obtain ⟨sc', _, hx⟩ := r_bind hx
    obtain ⟨is, hi, hx⟩ := r_bind hx
    cases hx
    exact ⟨d, sc', is, hi, rfl⟩

/-! ## Quoted single expressions -/

open SvelteStatic.Pkg12Events06 (unquoteValue)

/-- An item of a start tag without the quotes around a value that is one expression chunk
    (attr.warning.quoted). A `class` attribute keeps them: attr.class.quoted-expression makes a difference
    between the two forms. -/
def dropQuotes : AttrItem → AttrItem
  | .attribute a => if a.name = "class" then .attribute a else .attribute { a with value := unquoteValue a.value }
  | i => i

/-- `dropQuotes` changes what it should: a quoted single expression becomes the unquoted form
    (attr.warning.quoted). -/
theorem dropQuotes_quoted {a : Attribute} {q : Quote} {ex : Js} {sp : Span} (hn : a.name ≠ "class")
    (hv : a.value = .chunks q [.expression ex sp]) :
    dropQuotes (.attribute a) = .attribute { a with value := .expression ex false sp } := by
  simp only [dropQuotes, hn, ite_false, hv, unquoteValue]

theorem single_unquote (v : AttrValue) : (unquoteValue v).singleExpression? = v.singleExpression? := by
  unfold unquoteValue; split <;> rfl

theorem quoted_attrs (l : List AttrItem) : lowerAttrs (l.map dropQuotes) = lowerAttrs l := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    rw [List.map_cons]
    unfold lowerAttrs
    rw [ih]
    cases it with
    | «attribute» a =>
      unfold dropQuotes
      by_cases h : a.name = "class"
      · simp only [h, ite_true]
      · simp only [h, ite_false, beq_iff_eq, Pkg12Events06.aval_unquote, single_unquote]
    | _ => rfl

theorem quoted_type (l : List AttrItem) : staticType (l.map dropQuotes) = staticType l := by
  unfold staticType
  rw [List.findSome?_map]
  congr 1
  funext it
  cases it with
  | «attribute» a =>
    simp only [Function.comp, dropQuotes]
    by_cases h : a.name = "class"
    · simp only [h, ite_true]
    · simp only [h, ite_false, Pkg12Events06.aval_unquote]
  | _ => rfl

theorem quoted_bindings (el : String) (l : List AttrItem) :
    checkBindings el (l.map dropQuotes) = checkBindings el l := by
  unfold checkBindings
  rw [quoted_type, List.forM_eq_forM, List.forM_map]
  congr 1
  funext it
  cases it with
  | «attribute» a => unfold dropQuotes; by_cases h : a.name = "class" <;> simp only [h, ite_true, ite_false]
  | _ => rfl

/-- **attr.warning.quoted, "on other regular elements a quoted single expression is equivalent to the
    unquoted form"**: a regular element is lowered to the same nodes with and without the quotes around
    the single expressions of its attributes other than `class`, in every place of a template, with any
    other items in the start tag and any content; by the lowering of the subcommand `render`
    (`lowerNodeU`) and by the one of the component and server models (`lowerNode`). The models read
    nothing else of a start tag, so both forms give the same DOM, updates, listeners and HTML. -/
theorem quoted_same (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (n : Nat)
    (e : Element) (hf : e.form = .regular) :
    (∀ (f : FCtx) (fns : Ns), lowerNodeU comps renderCall n f fns (.element { e with attributes := e.attributes.map dropQuotes }) =
      lowerNodeU comps renderCall n f fns (.element e)) ∧
    ∀ (ns : Ns) (p : Bool), lowerNode comps renderCall n ns p (.element { e with attributes := e.attributes.map dropQuotes }) =
      lowerNode comps renderCall n ns p (.element e) := by
  cases n with
  | zero => constructor <;> intros <;> simp only [lowerNodeU, lowerNode]
  | succ n =>
    constructor <;> intros <;> simp only [lowerNodeU, lowerNode, hf, quoted_attrs, quoted_bindings]

/-! ## Examples -/

section
open SvelteRender.Unify.Examples

/-- The attributes of the lowering of a component with one element (attr.warning.quoted). -/
def loweredAttrs (frag : List Node) : Option (List RAttr) :=
  match (Unify.lowerComponent [] Tiny.renderCall frag).run {} with
  | .ok ([.element _ _ as _], _) => some as
  | _ => none

/-- `n="{e}"` (sec-attributes). -/
def quotedAttr (n e : String) : AttrItem :=
  .attribute { name := n, nameSpan := sp, value := .chunks .double [.expression (js e) sp], span := sp }

-- the hypothesis of `slot_creates` holds: a `slot` element in a shadow root is lowered
#guard lowered [mk .regular "div" [textAttr "shadowrootmode" "open"] [mk .regular "slot" [quotedAttr "name" "x"] [ex "y"]]] ==
  [(.html, "div"), (.html, "slot")]
-- `a="{x}"` has the value of `x`, and `class="{x}"` is not `class={x}` (attr.class.quoted-expression)
#guard (match loweredAttrs [mk .regular "p" [quotedAttr "a" "x"] []] with | some [.attr "a" (.expr e)] => e.text == "x" | _ => false)
#guard (match loweredAttrs [mk .regular "p" [quotedAttr "class" "x"] []] with | some [.classAttr (.expr _) b] => !b | _ => false)

end

end SvelteRender.Pkg02Markup07
