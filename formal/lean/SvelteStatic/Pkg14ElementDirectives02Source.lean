/-
  Annex D.3 and D.4 (SvelteStatic, SvelteSyntax), work package 14-element-directives-02: from the
  source text to `check` (use.syntax, class.syntax, style.syntax, attach.syntax).

  `source_accepted` composes the grammar and the static semantics: a source text `<tag D ... />`,
  whose items are `use:`, `class:` and `style:` directives and attach tags of the grammar, has an
  abstract syntax, and `check` accepts it exactly when no early error of the clauses applies.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteSyntax.Pkg14ElementDirectives02Doc
import SvelteStatic.Pkg14ElementDirectives02Accept
import SvelteStatic.Pkg91AnnexBLegacy01Source

namespace SvelteStatic.Pkg14ElementDirectives02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg91AnnexBLegacy01 (Tag Agrees)
open SvelteSyntax.Pkg14ElementDirectives02 (Items startOf items_component componentOf elementOf)
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems Bare ThisAttr Plain plain_bare PlainExpr Site)

/-- The attributes that the element needs: none, or `this={expression}` for `svelte:element` and
    `svelte:component` (sec-svelte-element, sec-legacy-svelte-component). -/
inductive Needs : Tag → List AttrItem → Prop where
  | none {t : Tag} : Plain t → Needs t []
  | this {t : Tag} {a : Attribute} : t = .element ∨ t = .svelteComponent → ThisAttr a →
      Needs t [.attribute a]

/-- The tag is a component (sec-component-elements): `C` or `svelte:component`. -/
def ComponentTag (t : Tag) : Prop := t = .component ∨ t = .svelteComponent

/-- What the early errors of the clauses ask of an item: for a `use:`, `class:` or `style:`
    directive a name, no component as its element, a single expression as the value of `use:` and
    `class:`, and no modifier other than one `important` on `style:`; for an attach tag on a
    component no unparenthesized sequence expression. -/
def Fine (syn : JsSyntax) (t : Tag) : AttrItem → Prop
  | .directive d => d.name ≠ "" ∧ ¬ ComponentTag t ∧
      (d.kind = .use ∨ d.kind = .class_ → ∀ v, d.value = some v →
        Pkg14ElementDirectives01.SingleExpression v) ∧
      (d.kind = .style → d.modifiers = [] ∨ d.modifiers = ["important"])
  | .attach ex _ => ComponentTag t → ∀ ops, syn.shape ex ≠ .sequence ops
  | _ => True

theorem fine_iff {syn : JsSyntax} {t : Tag} {e : Element} (hf : e.form = t.form) (hself : t ≠ .self)
    {i : AttrItem} (hi : ElementItem i) : (∀ D, ¬ ItemError syn e i D) ↔ Fine syn t i := by
  have hc : Pkg15Components02.ComponentLike e ↔ ComponentTag t := by
    unfold Pkg15Components02.ComponentLike ComponentTag
    rw [hf]
    cases t <;> simp [Tag.form] <;> exact absurd rfl hself
  constructor
  · intro h
    cases hi with
    | attach => exact fun h1 ops h2 => h _ (.sequence (hc.mpr h1) h2)
    | directive hk =>
      refine ⟨fun h1 => h _ (.name h1), fun h1 => h _ (.component (hc.mpr h1)), fun h1 v h2 => ?_, fun h1 => ?_⟩
      · exact Classical.byContradiction fun h3 => h _ (.value h1 h2 h3)
      · refine Classical.byContradiction fun h2 => h _ (.modifier h1 ?_)
        exact (Pkg14ElementDirectives01.badStyleModifiers_iff _).mpr h2
  · intro h D hD
    cases hD with
    | name h1 => exact h.1 h1
    | value h1 h2 h3 => exact h3 (h.2.2.1 h1 _ h2)
    | component h1 => exact h.2.1 (hc.mp h1)
    | modifier h1 h2 => exact (Pkg14ElementDirectives01.badStyleModifiers_iff _).mp h2 (h.2.2.2 h1)
    | sequence h1 h2 => exact h (hc.mp h1) _ h2

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {C : Build.Ctx} {X : Ext} {t : Tag}
  {e : Nat} {l m r : List AttrItem}

/-- **use.syntax, class.syntax, style.syntax, attach.syntax, from the source text**: a source text
    `<tag D ... />`, where `tag` is a regular element (`input`), `svelte:element`, `svelte:window`,
    `svelte:document`, `svelte:body`, a component or `svelte:component`, and the items are any
    number of `use:`, `class:` and `style:` directives and attach tags of the grammar, before and
    after the `this` attribute of `svelte:element` and `svelte:component`, with any white space
    between them, has an abstract syntax with exactly these items; and `check` reports no error for
    it, in either mode, exactly when the early errors of the clauses do not apply: every item is
    `Fine`, and no two `class:` or `style:` directives have the same name. The answers of the
    syntax oracle about the expressions are those of plain expressions. -/
theorem source_accepted (hX : ExtSound External.mayBeEmpty C.S X) (hs : Agrees (startOf t) C.S X 0)
    (hm : Needs t m) (hl : ∀ i ∈ l, ElementItem i) (hr : ∀ i ∈ r, ElementItem i)
    (hi : Items C X t.nameEnd e (l ++ m ++ r))
    (h47 : C.S[e]? = some 47) (h62 : C.S[e + 1]? = some 62) (hsize : C.S.size = e + 2)
    (hx : ∀ i ∈ l ++ m ++ r, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js)
    (hn : ∀ i ∈ l ++ r, PlainRefs i) :
    ∃ c el, Build.construct C X = some c ∧ c.fragment = [.element el] ∧ el.form = t.form ∧
      el.attributes = l ++ m ++ r ∧
      (errors (check syn st o c) = [] ↔
        (∀ i ∈ l ++ r, Fine syn t i) ∧
          Ctx.laterDuplicates ((l ++ m ++ r).filterMap Ctx.attrKey) = []) := by
  refine ⟨_, _, items_component t C X hX hs hi h47 h62 hsize, rfl, rfl, rfl, ?_⟩
  let e0 : Element := { elementOf t e (l ++ m ++ r) with attributes := m }
  have hb : Bare .top e0 := by
    cases hm with
    | none h => exact plain_bare h rfl rfl rfl rfl
    | this h ha =>
      rcases h with rfl | rfl
      · exact .element rfl rfl ha rfl
      · exact .svelteComponent rfl rfl ha rfl
  have hself : t ≠ .self := by
    cases hm with
    | none h => rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    | this h => rcases h with rfl | rfl <;> decide
  have hslot : Ctx.isSlotElement Site.top.ancestors e0 = false := by
    simp only [Ctx.isSlotElement, e0, elementOf]
    cases t <;> decide +kernel
  have key := items_accepted syn st o (p := .top) (src := C.str 0 C.S.size) (ts := C.ts) (e := e0)
    (l := l) (r := r) hb hslot hl hr trivial hx hn
  refine Iff.trans (Iff.of_eq (congrArg (fun c => errors (check syn st o c) = []) ?_)) (key.trans ?_)
  · rfl
  · refine and_congr (forall_congr' fun i => forall_congr' fun hi => ?_) Iff.rfl
    exact fine_iff (e := e0) rfl hself ((List.mem_append.mp hi).elim (hl i) (hr i))
end
end SvelteStatic.Pkg14ElementDirectives02
