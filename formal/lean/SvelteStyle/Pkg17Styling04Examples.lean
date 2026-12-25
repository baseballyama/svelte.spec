/-
  Annex D.8 (SvelteStyle), work package 17-styling-04: examples (sec-annex-d-lean-checking). Each
  nontrivial hypothesis of the theorems is satisfied by an example.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling04Prune

namespace SvelteStyle.Pkg17Styling04.Examples

open SvelteStyle

/-- `<p class class:x>`: `.x` might match, although an attribute `class` without a value comes before the
    directive (css.analysis.class-directive): step 1.f of AttributeMightMatch goes on after it
    (sec-attributemightmatch). -/
theorem boolean_class : ClassMight [] [.attr "class" .none, .classDir "x" true] "x" :=
  class_directive [] _ "x" true (by simp)

/-- `<p style style:color="red">`: the same for `[style*="red"]` (css.analysis.attribute-directives). -/
theorem boolean_style : amm [] "style" (some "red") (some .sub) false [.attr "style" .none, .styleDir "color"] = true :=
  style_might [] _ "style" "color" _ _ _ rfl (by decide +kernel) (by simp)

/-- `<input bind:value={v} VALUE="a">`: `[Value="q"]` might match, by the directive, in whatever letter case
    the selector writes the name (css.analysis.attribute-directives). In the other order the static
    attribute decides first: step 1.h of AttributeMightMatch returns false (sec-attributemightmatch). -/
theorem bind_order :
    amm [] "Value" (some "q") (some .eq) false [.bind "value", .attr "VALUE" (.text "a")] = true ∧
    ¬ amm [] "Value" (some "q") (some .eq) false [.attr "VALUE" (.text "a"), .bind "value"] = true := by
  refine ⟨bind_might [] _ "Value" "value" _ _ _ rfl (by decide +kernel) [] _ rfl (by simp), ?_⟩
  decide +kernel

/-- `[title="aB" I]` might match `<p title="Ab">`: the flag is ASCII case-insensitive
    (css.analysis.attribute-case); `[title="aB"]` does not. -/
theorem upper_flag :
    let e : TRef := ⟨.el 0 "p" [.attr "title" (.text "Ab")] [], []⟩
    Might [] e (.attr "title" (some .eq) (some "aB") "I") ∧ ¬ Might [] e (.attr "title" (some .eq) (some "aB") "") := by
  intro e
  have h : ¬ ((Named e "details" ∨ Named e "dialog") ∧ lower "title" = lower "open") := by
    rintro ⟨_, h⟩; revert h; decide +kernel
  constructor
  · rw [attribute_case [] e "title" "Ab" "title" "aB" "I" .eq rfl h]
    exact ⟨rfl, Or.inl ⟨Or.inl (Or.inr (by decide)), by simp only [Holds]; decide +kernel⟩⟩
  · rw [attribute_case [] e "title" "Ab" "title" "aB" "" .eq rfl h]
    rintro ⟨_, ⟨hc, _⟩ | ⟨_, hh⟩⟩
    · rcases hc with (h | h) | ⟨_, h⟩
      · simp at h
      · simp at h
      · revert h; decide +kernel
    · simp [Holds] at hh

/-- The class `z` might match `<p class="a {word}">` (css.analysis.class-dynamic). -/
theorem unknown_example : ClassMight [] [.attr "class" (.chunks [.text "a ", .expr .other "w"])] "z" :=
  class_variable [] _ "class" _ (List.mem_singleton.mpr rfl) (by simp [ciEq]) "w" (by simp) "z"

/-- `Once` holds for `<p id="a" title="b" hidden>` (hypothesis of `id_iff`, `attribute_iff`). -/
theorem once_id : Once "id" [.attr "id" (.text "a"), .attr "title" (.text "b"), .attr "hidden" .none] := by
  have h1 : ciEq "title" "id" = false := by decide +kernel
  have h2 : ciEq "hidden" "id" = false := by decide +kernel
  simp [Once, Names, h1, h2]

/-- `#a` might match the element of `once_id`, and `#b` does not (css.analysis.id). -/
theorem id_example :
    amm [] "id" (some "a") (some .eq) false [.attr "id" (.text "a"), .attr "title" (.text "b"), .attr "hidden" .none] = true ∧
    ¬ amm [] "id" (some "b") (some .eq) false [.attr "id" (.text "a"), .attr "title" (.text "b"), .attr "hidden" .none] = true := by
  have h1 : ciEq "title" "id" = false := by decide +kernel
  have h2 : ciEq "id" "id" = true := by decide +kernel
  constructor
  · rw [id_iff _ _ _ once_id (by simp [NoBind])]
    exact Or.inr ⟨"id", .text "a", by simp, h2, Or.inr rfl⟩
  · rw [id_iff _ _ _ once_id (by simp [NoBind])]
    rintro (⟨rt, h⟩ | ⟨n, v, h, hn, hv⟩)
    · simp at h
    · simp only [List.mem_cons, Attr.attr.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Unknown, Value] at hv
      · simp [h1] at hn
      · simp [Unknown, Value] at hv

/-- The hypotheses of `boolean_iff` for `<p hidden>`: `[hidden=""]` does not match it
    (css.analysis.attribute). -/
theorem boolean_example : ¬ amm [] "hidden" (some "") (some .eq) false [.attr "hidden" .none] = true := by
  rw [boolean_iff [] _ "hidden" "hidden" (some "") (some .eq) false rfl (by simp [Once]) (by simp) (by simp [ciEq])
    (by simp) (by simp [NoBind]) (by decide +kernel)]
  simp

/-- The hypotheses of `class_static` for `<p class="a b" class:c>`: `.d` does not match it
    (css.analysis.class-static). -/
theorem static_example : ¬ ClassMight [] [.attr "class" (.text "a b"), .classDir "c" true] "d" := by
  apply class_static
  · simp [NoBind]
  · intro n v h _
    simp only [List.mem_cons, Attr.attr.injEq, reduceCtorEq, List.not_mem_nil, or_false] at h
    refine Or.inr ⟨"a b", h.2, ?_⟩
    rw [Word, ← words_iff]; decide +kernel
  · simp
  · simp

/-- `class="a {u ? 'b' : 'c d'}"`: the hypotheses of `possible_words` and `class_concat_might` hold, and
    `.d` might match (css.analysis.class-dynamic). -/
theorem concat_example :
    ClassMight [] [.attr "class" (.chunks [.text "a ", .expr (.cond (.lit "b") (.lit "c d")) "b"])] "d" := by
  refine class_concat_might [] _ "class" _ (List.mem_singleton.mpr rfl) (by simp [ciEq]) [["a "], ["b", "c d"]] ?_
    (by simp) "a c d" (by decide +kernel) "d" (by simp) ?_
  · simp [chunkValuesFixWith, gatherFixWith, gatherStr, GExpr.toJWith, gatherJ, unionJ, JsPrim.toStr]
    decide +kernel
  · rw [Word, ← words_iff]; decide +kernel

/-- `class={[u && 'a', { b: u }]}`: the hypotheses of `class_array_iff` hold: `.b` might match and `.false`
    does not (css.analysis.class-object-array). -/
theorem array_example :
    let as : List Attr := [.attr "class" (.chunks [.expr (.arr [.and_ .other (.lit "a"), .obj (some ["b"])]) "a b"])]
    ClassMight [] as "b" ∧ ¬ ClassMight [] as "false" := by
  intro as
  have key : ∀ x, x ≠ "" → (ClassMight [] as x ↔ ∃ s, InArray (.arr [.and_ .other (.lit (.str "a")), .obj (some ["b"])]) s ∧ Word x s) := by
    intro x hx
    have := class_array_iff [] as "class" "a b" (.arr [.and_ .other (.lit "a"), .obj (some ["b"])])
      (by simp [GExpr.toJWith, isArrayOrObject]) (List.mem_singleton.mpr rfl) (by simp [ciEq])
      (by intro n v h _; simp only [as, List.mem_singleton, Attr.attr.injEq] at h; exact h.2)
      (by simp [as, NoBind]) (by simp [as]) x (by simp [as]) hx ["a", "b"]
      (by simp [GExpr.toJWith, gatherStr, gatherJ, unionJ, JsPrim.toStr]) (by simp)
    simpa [GExpr.toJWith] using this
  constructor
  · rw [key _ (by simp)]
    exact ⟨"b", .arr (by simp) (.obj (List.mem_singleton.mpr rfl)), by rw [Word, ← words_iff]; decide +kernel⟩
  · rw [key _ (by simp)]
    rintro ⟨s, hs, hw⟩
    cases hs with
    | arr hx hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · cases hs with
        | and_ hs => cases hs with
          | lit => rw [Word, ← words_iff] at hw; revert hw; decide +kernel
      · cases hs with
        | obj hk =>
          simp only [List.mem_singleton] at hk; subst hk
          rw [Word, ← words_iff] at hw; revert hw; decide +kernel

/-- `title={0 && 'x'}`: `[title="0"]` might match, by `falsy_might` (css.analysis.attribute-values-falsy). -/
theorem falsy_example :
    amm [("0", .num "0")] "title" (some "0") (some .eq) false
      [.attr "title" (.chunks [.expr (.and_ (.lit "0") (.lit "x")) "0"])] = true := by
  refine falsy_might _ _ "title" "title" "0" _ (Or.inl (by simp [Once])) (List.mem_singleton.mpr rfl) (by simp [ciEq])
    (.lit (.num "0")) (.lit (.str "x")) ?_ [.num "0"] (by simp [gatherJ]) (.num "0") (by simp) (by decide +kernel)
    (by decide +kernel) .eq "0" false rfl
  have : GExpr.toJWith [("0", .num "0")] (.and_ (.lit "0") (.lit "x")) = .and_ (.lit (.num "0")) (.lit (.str "x")) := by
    simp [GExpr.toJWith, List.lookup]
  rw [this]; exact .here _

/-- The hypotheses of `prune_simple` for `p:hover.x::before { } @media print { q { } }` on `<p class="x">`:
    the first selector is used, the second is not (css.analysis.pseudo, css.analysis.type). -/
theorem prune_example :
    let sheet : List Item := [.rule [⟨1, [⟨2, none, [.type "p" none, .pc "hover" none, .cls "x", .pe "before" none]⟩]⟩] [],
      .at "media" "print" (some [.rule [⟨3, [⟨4, none, [.type "q" none]⟩]⟩] []])]
    let t : List Node := [.el 7 "p" [.attr "class" (.text "x")] []]
    1 ∈ (pruneSimple [] sheet t).used ∧ 3 ∉ (pruneSimple [] sheet t).used := by
  intro sheet t
  have h := (prune_simple [] sheet
    (by simp [sheet, plainSheet, plainCx, plainSimple, ordinaryPseudo, viewTransitionNames]) t defaultFuel
    (by simp [sheet, selectorsOf, simples, defaultFuel]) true).1
  have he : elements t = [⟨.el 7 "p" [.attr "class" (.text "x")] [], [⟨.root t, 0, 0⟩]⟩] := by
    simp [elements, nodeElems, fragElems, t]
  constructor
  · refine (h 1).mpr ⟨⟨1, [⟨2, none, [.type "p" none, .pc "hover" none, .cls "x", .pe "before" none]⟩]⟩, by simp [sheet, selectorsOf],
      rfl, _, by rw [he]; exact List.mem_singleton.mpr rfl, ?_⟩
    intro s hs
    simp only [simples, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl⟩)
    · trivial
    · refine class_dynamic [] _ "x" "class" (.text "x") (List.mem_singleton.mpr rfl) (by simp [ciEq]) (Or.inr ⟨"x", rfl, ?_⟩)
      rw [Word, ← words_iff]; decide +kernel
    · trivial
  · intro hu
    obtain ⟨c, hc, h3, e, hm, ha⟩ := (h 3).mp hu
    simp only [sheet, selectorsOf, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [he, List.mem_singleton] at hm
    subst hm
    rcases hc with rfl | rfl
    · simp at h3
    · have := ha (.type "q" none) (by simp [simples])
      rcases this with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h, h'⟩
      · simp at h
      · simp at h
      · simp only [Node.el.injEq] at h
        rw [← h.2.1] at h'; revert h'; decide +kernel

end SvelteStyle.Pkg17Styling04.Examples
