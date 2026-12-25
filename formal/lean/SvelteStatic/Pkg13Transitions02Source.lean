/-
  Annex D.3 and D.4 (SvelteStatic, SvelteSyntax), work package 13-transitions-02: from the source
  text to `check` (transition.syntax, animate.syntax).

  `motion_source` composes the grammar and the static semantics: the source text `<input D />`,
  where `D` is a transition or animate directive of the grammar, has an abstract syntax, and
  `check` accepts it exactly when no early error of the two sections applies.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteSyntax.Pkg13Transitions02Doc
import SvelteStatic.Pkg13Transitions02Accept

namespace SvelteStatic.Pkg13Transitions02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01
open Pkg13Transitions01 (IsMotion NotSingleChunk Has Twice)
open Pkg91AnnexBLegacy01 (PlainName)
open SvelteSyntax.Pkg91AnnexBLegacy01 (Agrees ItemAt)
open SvelteSyntax.Pkg13Transitions02 (Tag Dir directiveOf componentOf elementOf dir_component)

theorem dir_motion (D : Dir) : IsMotion D.kind := by
  cases D
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inr (.inr rfl))
  · exact .inr rfl

/-- An element with one directive has no two of one kind. -/
theorem one_twice {e : Element} {d : Directive} (h : e.attributes = [.directive d])
    (t : DirectiveKind) : ¬ Twice e t := by
  rintro ⟨l, d1, m, d2, r, h', _, _⟩
  rw [h] at h'
  have := congrArg List.length h'
  simp at this
  omega

theorem one_has {e : Element} {d : Directive} (h : e.attributes = [.directive d])
    (t : DirectiveKind) : Has e t ↔ d.kind = t := by
  unfold Has
  rw [h]
  simp

/-- **transition.syntax and animate.syntax, from the source text**: a source text `<input D />`
    with a directive `D` that the grammar matches (`ItemAt`, given by `dir_accepted`,
    `item_unquoted`, `item_quoted` and `item_none`) has an abstract syntax, and `check` reports no
    error for it, in either mode, exactly when `D` has a name, its value is none or a single
    expression chunk, and it is not `animate:`, which has no place outside an each block
    (animate.placement). The modifiers never matter. The answers of the syntax oracle about the
    parameters expression are those of a plain expression. -/
theorem motion_source (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {C : Build.Ctx} {X : Ext}
    (D : Dir) {i n j e : Nat} {ms : List (Nat × Nat)} {v : Option AttrValue}
    (hX : ExtSound External.mayBeEmpty C.S X) (hs : Agrees (Tag.input.known D) C.S X 0)
    (hi : ItemAt C X Tag.input.item j (.directive (directiveOf D C i n ms j v)))
    (hw : WsRun C.S j e) (h47 : C.S[e]? = some 47) (h62 : C.S[e + 1]? = some 62)
    (hsize : C.S.size = e + 2) (hx : ∀ w, v = some w → ∀ f ∈ valueExprs w, PlainRead syn st f)
    (hn : PlainName (firstSegment (C.str (i + D.len) n))) :
    ∃ c, Build.construct C X = some c ∧
      (errors (check syn st o c) = [] ↔
        C.str (i + D.len) n ≠ "" ∧ (∀ w, v = some w → ¬ NotSingleChunk w) ∧ D ≠ .animate) := by
  refine ⟨_, dir_component D .input C X hX hs hi hw h47 h62 hsize, ?_⟩
  generalize hd : directiveOf D C i n ms j v = d at *
  have hdk : d.kind = D.kind := by rw [← hd]; rfl
  have hdv : d.value = v := by rw [← hd]; rfl
  have hdn : d.name = C.str (i + D.len) n := by rw [← hd]; rfl
  have hm : IsMotion d.kind := hdk ▸ dir_motion D
  let el : Element := elementOf .input e (.directive d)
  have hat : el.attributes = [.directive d] := rfl
  have hb : Bare el := by
    refine .regular rfl (show "input" ≠ "slot" by decide) ?_ rfl
    change [AttrItem.directive d].filter (fun i => !isMotion i) = []
    rw [List.filter_cons_of_neg (by simp [isMotion, hm])]; rfl
  have key := motion_listed syn st o (p := .top) (src := C.str 0 C.S.size) (ts := C.ts) (e := el) hb
    trivial (by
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
    (by
      intro d' hd' _
      cases List.mem_singleton.mp hd'
      rw [hdn]; exact hn)
  refine Iff.trans (Iff.of_eq (congrArg (fun c => errors (check syn st o c) = []) ?_)) (key.trans ?_)
  · rfl
  · unfold Early
    simp only [one_has hat, one_twice hat, hat, List.mem_singleton, AttrItem.directive.injEq,
      true_and, and_false, exists_false, false_or, exists_eq_left]
    constructor
    · intro h
      refine ⟨fun h1 => h (.inl (by rw [hdn]; exact h1)),
        fun w h1 h2 => h (.inr (.inl ⟨d, w, rfl, by rw [hdv]; exact h1, h2⟩)), ?_⟩
      rintro rfl
      exact h (.inr (.inr (.inr hdk)))
    · rintro ⟨h1, h2, h3⟩ (h | ⟨d', w, rfl, h, h'⟩ | ⟨h, h' | h'⟩ | h)
      · exact h1 (by rw [← hdn]; exact h)
      · exact h2 w (by rw [← hdv]; exact h) h'
      · rw [h] at h'; cases h'
      · rw [h] at h'; cases h'
      · rw [hdk] at h; cases D <;> first | exact h3 rfl | cases h

end SvelteStatic.Pkg13Transitions02
