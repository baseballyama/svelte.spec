/-
  Annex D.3 and D.4 (SvelteStatic, SvelteSyntax), work package 91-annex-b-legacy-01: from the
  source text to `check` (legacy.on.syntax, legacy.let.syntax, legacy.let.runes-mode).

  `on_source` and `let_source` compose the grammar and the static semantics: the source text
  `<tag D />`, where `D` is an `on:` or `let:` directive of the grammar, has an abstract syntax, and
  `check` accepts it exactly when no early error of the clause applies.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteSyntax.Pkg91AnnexBLegacy01Doc
import SvelteStatic.Pkg91AnnexBLegacy01Forms

namespace SvelteStatic.Pkg91AnnexBLegacy01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg91AnnexBLegacy01 (Tag Dir Agrees ItemAt directiveOf componentOf elementOf
  dir_component)

/-- The tags of `dir_component` that need no attribute and no enclosing block to be accepted. -/
def Plain (t : Tag) : Prop :=
  t = .input ∨ t = .component ∨ t = .window ∨ t = .document ∨ t = .body

theorem first_C : firstSegment "C" = "C" := by
  -- the second proof is for the definition of `firstSegment` of package 14-element-directives-01
  first
  | (have h : "C".splitOn "." = ["C"] := by
      unfold String.splitOn
      repeat (unfold String.splitOnAux; simp +decide)
     unfold firstSegment
     rw [h]; rfl)
  | decide +kernel

theorem plain_bare {t : Tag} (h : Plain t) {e : Element} (hf : e.form = t.form)
    (hn : e.name = t.name) (ha : e.attributes = []) (hc : e.children = []) : Bare .top e := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact .regular hf ha hc
  · refine .component hf ?_ ha hc
    rw [hn, show firstSegment Tag.component.name = "C" from first_C]
    constructor <;> decide +kernel
  · exact .window hf ha hc
  · exact .document hf ha hc
  · exact .body hf ha hc

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {C : Build.Ctx} {X : Ext}
  {t : Tag} {i n j e : Nat} {v : Option AttrValue}

/-- **legacy.on.syntax, from the source text**: a source text `<tag D />` with an `on:` directive
    `D` that the grammar matches, on `input`, a component, `svelte:window`, `svelte:document` or
    `svelte:body`, has an abstract syntax, and `check` reports no error for it, in either mode,
    exactly when no early error of sec-on-directive-early-errors applies to `D`. The answers of
    the syntax oracle about the handler are those of a plain expression. -/
theorem on_source (ht : Plain t) (hX : ExtSound External.mayBeEmpty C.S X)
    (hs : Agrees (t.known .on) C.S X 0)
    (hi : ItemAt C X t.item j (.directive (directiveOf .on C i n j v)))
    (hw : WsRun C.S j e) (h47 : C.S[e]? = some 47) (h62 : C.S[e + 1]? = some 62)
    (hsize : C.S.size = e + 2) (hx : ∀ w, v = some w → ∀ f ∈ valueExprs w, PlainExpr syn st f) :
    ∃ c d, Build.construct C X = some c ∧ d = directiveOf .on C i n j v ∧
      (errors (check syn st o c) = [] ↔
        d.name ≠ "" ∧ (∀ w, d.value = some w → ¬ ContainsText w) ∧
          (t = .input → ¬ UnknownModifier d.modifiers ∧ ¬ PassiveConflict d.modifiers) ∧
          (t = .component → d.modifiers = [] ∨ d.modifiers = ["once"])) := by
  refine ⟨_, _, dir_component .on t C X hX hs hi hw h47 h62 hsize, rfl, ?_⟩
  generalize hd : directiveOf .on C i n j v = d at *
  have hdk : d.kind = .on := by rw [← hd]; rfl
  have hdv : d.value = v := by rw [← hd]; rfl
  let e0 : Element := { elementOf t e (.directive d) with attributes := [] }
  have hb : Bare .top e0 := plain_bare ht rfl rfl rfl rfl
  have key := on_listed syn st o (p := .top) (src := C.str 0 C.S.size) (ts := C.ts) (e := e0)
    (l := []) (r := []) (d := d) hb (by
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Ctx.isSlotElement, e0, elementOf]; decide +kernel)) rfl hdk trivial (by
      intro i hi f hf
      cases List.mem_singleton.mp hi
      unfold attrFrags at hf
      dsimp only at hf
      split at hf
      · cases hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        rw [hdv] at hg
        cases v with
        | none => cases hg
        | some w => exact hx w rfl g hg)
  refine Iff.trans (Iff.of_eq (congrArg (fun c => errors (check syn st o c) = []) ?_)) (key.trans ?_)
  · rfl
  · refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
    · refine imp_congr ?_ Iff.rfl
      change (t.form = .regular ∨ t.form = .special .element) ↔ _
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [Tag.form]
    · refine imp_congr ?_ Iff.rfl
      change (t.form = .component ∨ t.form = .special .component ∨ t.form = .special .self) ↔ _
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [Tag.form]

/-- **legacy.let.syntax, from the source text** (and legacy.let.runes-mode): a source text
    `<input D />` or `<C D />` with a `let:` directive `D` that the grammar matches has an abstract
    syntax, and `check` reports no error for it, in either mode, exactly when `D` has a name and
    its value contains no text. -/
theorem let_source (ht : t = .input ∨ t = .component) (hX : ExtSound External.mayBeEmpty C.S X)
    (hs : Agrees (t.known .let_) C.S X 0)
    (hi : ItemAt C X t.item j (.directive (directiveOf .let_ C i n j v)))
    (hw : WsRun C.S j e) (h47 : C.S[e]? = some 47) (h62 : C.S[e + 1]? = some 62)
    (hsize : C.S.size = e + 2)
    (hl : Ctx.frameDuplicates
      (contentFrame st t.form [.directive (directiveOf .let_ C i n j v)] []) = []) :
    ∃ c d, Build.construct C X = some c ∧ d = directiveOf .let_ C i n j v ∧
      (errors (check syn st o c) = [] ↔
        d.name ≠ "" ∧ ∀ w, d.value = some w → ¬ ContainsText w) := by
  refine ⟨_, _, dir_component .let_ t C X hX hs hi hw h47 h62 hsize, rfl, ?_⟩
  generalize hd : directiveOf .let_ C i n j v = d at *
  have hdk : d.kind = .let_ := by rw [← hd]; rfl
  let e0 : Element := { elementOf t e (.directive d) with attributes := [] }
  have hb : Bare .top e0 := plain_bare (ht.elim .inl (fun h => .inr (.inl h))) rfl rfl rfl rfl
  have key := let_listed syn st o (p := .top) (src := C.str 0 C.S.size) (ts := C.ts) (e := e0)
    (l := []) (r := []) (d := d) hb (by
      rcases ht with rfl | rfl <;> simp [HostElement, e0, elementOf, Tag.form]) rfl hdk trivial
      (fun _ h => by cases h) hl
  exact key
end
end SvelteStatic.Pkg91AnnexBLegacy01
