/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: the hypotheses of the theorems can be
  satisfied together, and the theorems reject what the clauses reject.

  * `<p in:f|x|y={h} out:g />` and `<p animate:f />` at the top level;
  * `{#each h as h (h)}<svelte:element this={h} transition:f animate:g|x />{/each}`;
  * `<div><p in:f|x|y={h} out:g>t</p></div>`, and the same with a second `out:g`;
  * the source text `<input in:a.b|m|x = "{ p }" />`.
-/
import SvelteStatic.Pkg13Transitions02Source
import SvelteStatic.Pkg13Transitions02Use
import SvelteStatic.Pkg91AnnexBLegacy01Examples
import SvelteSyntax.Pkg13Transitions02Examples

namespace SvelteStatic.Pkg13Transitions02.Examples

open SvelteCore Pkg15Components02
open Pkg13Transitions01 (IsMotion Reported NotSingleChunk Has Twice)
open Pkg91AnnexBLegacy01 (PlainName PlainExpr ThisAttr)
open Pkg91AnnexBLegacy01.Examples (js syn plain_h thisH)

/-- A pattern binds the name that is its text. -/
def st : JsStatic := Pkg91AnnexBLegacy01.Examples.st

theorem read_h (a b : Nat) : PlainRead syn st (js a b "h") where
  toPlainExpr := plain_h a b
  reads r hr := by cases List.mem_singleton.mp hr; rfl

def dir (k : DirectiveKind) (n : String) (ms : List String) (v : Option AttrValue) (s : Nat) :
    Directive := ⟨k, n, ms, v, ⟨s, s + 1⟩, ⟨s, s + 2⟩⟩

def param : AttrValue := .expression (js 13 14 "h") false ⟨12, 15⟩

/-- `<p in:f|x|y={h} out:g />` -/
def two : Element :=
  ⟨.regular, "p", ⟨1, 2⟩, [.directive (dir .in_ "f" ["x", "y"] (some param) 3),
    .directive (dir .out "g" [] none 20)], [], .selfClosing, ⟨0, 42⟩⟩

/-- `<p animate:f />` -/
def lone : Element :=
  ⟨.regular, "p", ⟨1, 2⟩, [.directive (dir .animate "f" [] none 3)], [], .selfClosing, ⟨0, 42⟩⟩

/-- `<svelte:element this={h} transition:f animate:g|x />` -/
def dynamic : Element :=
  ⟨.special .element, "svelte:element", ⟨1, 2⟩, [.attribute thisH,
    .directive (dir .transition "f" [] none 20), .directive (dir .animate "g" ["x"] none 30)],
    [], .selfClosing, ⟨0, 42⟩⟩

/-- `{#each h as h (h)}...{/each}` -/
def each : Site := .inEach (js 7 8 "h") (js 12 13 "h") (js 15 16 "h") ⟨0, 99⟩

theorem segment (n : String) (h : n = "f" ∨ n = "g") : PlainName (firstSegment n) := by
  rcases h with rfl | rfl
  · rw [show firstSegment "f" = "f" by decide +kernel]; constructor <;> decide +kernel
  · rw [show firstSegment "g" = "g" by decide +kernel]; constructor <;> decide +kernel

theorem bare_two : Bare two := .regular rfl (by decide) (by decide +kernel) rfl
theorem bare_lone : Bare lone := .regular rfl (by decide) (by decide +kernel) rfl
theorem bare_dynamic : Bare dynamic :=
  .element (a := thisH) rfl rfl ⟨rfl, _, _, rfl⟩ rfl

theorem each_plain : each.Plain syn st "{#each h as h (h)}" :=
  ⟨read_h _ _, read_h _ _, read_h _ _, by
    intro i hi; cases List.mem_singleton.mp hi; change _; simp [js], by decide +kernel, by decide +kernel⟩

theorem frags_h {e : Element} (h : ∀ i ∈ e.attributes, i = .attribute thisH ∨
    ∃ d, i = .directive d ∧ (d.value = none ∨ d.value = some param)) :
    ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, PlainRead syn st f.js := by
  intro i hi f hf
  rcases h i hi with rfl | ⟨d, rfl, hv | hv⟩
  · cases List.mem_singleton.mp hf; exact read_h _ _
  · unfold attrFrags at hf
    dsimp only at hf
    rw [hv] at hf
    split at hf <;> cases hf
  · unfold attrFrags at hf
    dsimp only at hf
    rw [hv] at hf
    split at hf
    · cases hf
    · cases List.mem_singleton.mp hf; exact read_h _ _

/-- `<p in:f|x|y={h} out:g />` is accepted in both modes, with its unknown modifiers. -/
example (o : CheckOptions) : errors (check syn st o (Site.top.component "" false two)) = [] := by
  refine (motion_listed syn st o bare_two (p := .top) trivial (frags_h ?_) ?_).mpr ?_
  · intro i hi
    simp only [two, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact .inr ⟨_, rfl, .inr rfl⟩
    · exact .inr ⟨_, rfl, .inl rfl⟩
  · intro d hd _
    simp only [two, List.mem_cons, AttrItem.directive.injEq, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact segment _ (.inl rfl)
    · exact segment _ (.inr rfl)
  · rintro (⟨d, h, h'⟩ | ⟨d, v, h, h', h2⟩ | ⟨t, _, l, d, m, d', r, h, h1, h2⟩ | ⟨⟨d, h, h'⟩, _⟩ | ⟨_, ⟨d, h, h'⟩⟩)
    · simp only [two, List.mem_cons, AttrItem.directive.injEq, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact absurd h' (by decide)
    · simp only [two, List.mem_cons, AttrItem.directive.injEq, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · cases h'; exact h2 ⟨_, _, rfl⟩
      · cases h'
    · have hl := congrArg List.length h
      simp [two] at hl
      have : l = [] ∧ m = [] ∧ r = [] := by
        refine ⟨?_, ?_, ?_⟩ <;> apply List.eq_nil_of_length_eq_zero <;> omega
      obtain ⟨rfl, rfl, rfl⟩ := this
      cases h
      rw [← h1] at h2; cases h2
    · simp only [two, List.mem_cons, AttrItem.directive.injEq, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> cases h'
    · simp only [two, List.mem_cons, AttrItem.directive.injEq, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> cases h'

/-- `<p animate:f />` at the top level is rejected (animate.placement). -/
example (o : CheckOptions) : errors (check syn st o (Site.top.component "" false lone)) ≠ [] := by
  intro h
  refine (motion_listed syn st o bare_lone (p := .top) trivial (frags_h ?_) ?_).mp h
    (.inr (.inr (.inr (.inr ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩))))
  · intro i hi
    cases List.mem_singleton.mp hi
    exact .inr ⟨_, rfl, .inl rfl⟩
  · intro d hd _
    cases List.mem_singleton.mp hd
    exact segment _ (.inl rfl)

/-- In a keyed each block, `transition:f` and `animate:g|x` on `svelte:element` are accepted. -/
example (o : CheckOptions) : errors (check syn st o
    (each.component "{#each h as h (h)}" false dynamic)) = [] := by
  refine (motion_listed syn st o bare_dynamic each_plain (frags_h ?_) ?_).mpr ?_
  · intro i hi
    simp only [dynamic, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨_, rfl, .inl rfl⟩
    · exact .inr ⟨_, rfl, .inl rfl⟩
  · intro d hd _
    simp only [dynamic, List.mem_cons, reduceCtorEq, false_or, AttrItem.directive.injEq,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact segment _ (.inl rfl)
    · exact segment _ (.inr rfl)
  · have hd : ∀ d, .directive d ∈ dynamic.attributes →
        d = dir .transition "f" [] none 20 ∨ d = dir .animate "g" ["x"] none 30 := by
      intro d h
      simpa [dynamic] using h
    rintro (⟨d, h, h'⟩ | ⟨d, v, h, h', h2⟩ | ⟨t, _, l, d, m, d', r, h, h1, h2⟩ | ⟨_, ⟨d, h, h'⟩ | ⟨d, h, h'⟩⟩ | ⟨h, _⟩)
    · rcases hd d h with rfl | rfl <;> exact absurd h' (by decide)
    · rcases hd d h with rfl | rfl <;> cases h'
    · match l, m, h with
      | [], _, h => cases h
      | [_], [], h => cases h; rw [← h1] at h2; cases h2
      | [_], _ :: _, h =>
        have := congrArg List.length h; simp [dynamic] at this
      | [_, _], _, h => have := congrArg List.length h; simp [dynamic] at this
      | _ :: _ :: _ :: _, _, h => have := congrArg List.length h; simp [dynamic] at this
    · rcases hd d h with rfl | rfl <;> cases h'
    · rcases hd d h with rfl | rfl <;> cases h'
    · cases h

/-- The hypotheses of `motion_strip` hold for `two` in every fragment. -/
example (x : Ctx) (v : FragVisit) (ign : List String) (D : Diagnostic) :
    D ∈ x.elementDiags v ign two ↔ D ∈ x.elementDiags v ign (strip two) ∨ Reported v.kind two D :=
  motion_strip x v ign two (.inl rfl) (by simp [Ctx.isTitleElement, two])
    (by simp [Ctx.isSlotElement, two]) D

/-- `check_modifiers` on `two` without its modifiers: the same diagnostics. -/
example (o : CheckOptions) : mapMotion (withModifiers fun _ => []) (Site.top.component "" false two) ≠
      Site.top.component "" false two ∧
    check syn st o (mapMotion (withModifiers fun _ => []) (Site.top.component "" false two)) =
      check syn st o (Site.top.component "" false two) := by
  refine ⟨fun h => ?_, check_modifiers _ _ _ _ _⟩
  simp [mapMotion, mapNodes, mapNode, mapElement, mapItem, Site.component, Site.fragment, two, dir,
    IsMotion, Pkg13Transitions01.IsTransition, withModifiers] at h

/-! ### Elements with content (`accepted_everywhere`) -/

/-- `<div><p ...>t</p></div>` with the items `l` on the `p` element. -/
def nested (l : List AttrItem) : Component :=
  { source := "", ts := false, scripts := [], styles := [], options := [], fragment :=
    [.element ⟨.regular, "div", ⟨1, 4⟩, [], [.element ⟨.regular, "p", ⟨6, 7⟩, l,
      [.text ⟨"t", "t", ⟨50, 51⟩⟩], .endTag, ⟨5, 55⟩⟩], .endTag, ⟨0, 61⟩⟩] }

/-- An element with content inside another element is accepted: both sides of `accepted_everywhere`
    hold. -/
example : errors (check syn st {} (mapMotion asUse (nested two.attributes))) = [] ∧
    ∀ v ∈ fragVisits st (nested two.attributes), ∀ e, Node.element e ∈ v.nodes →
      ∀ D, ¬ Reported v.kind e D := by
  refine (accepted_everywhere syn st {} _).mp ?_
  exact List.isEmpty_iff.mp (by decide +kernel)

/-- With a second `out:g` it is rejected, although the component with the actions is accepted. -/
example : errors (check syn st {} (mapMotion asUse (nested (two.attributes ++ two.attributes.drop 1)))) = [] ∧
    errors (check syn st {} (nested (two.attributes ++ two.attributes.drop 1))) ≠ [] := by
  refine ⟨List.isEmpty_iff.mp (by decide +kernel), fun h => ?_⟩
  exact absurd (List.isEmpty_iff.mpr h) (by decide +kernel)

section Source
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg13Transitions02
open SvelteSyntax.Pkg13Transitions02.Examples (quoted ext input_agrees head_quoted braced_quoted ws_of)

theorem plain_p : PlainRead syn st (js 23 24 "p") where
  names r hr := by
    cases List.mem_singleton.mp hr
    constructor <;> (change _; first | decide +kernel | (simp [js]))
  declared b hb := by cases hb
  once := rfl
  await := rfl
  classes i hi := by cases hi
  labels := rfl
  reads r hr := by cases List.mem_singleton.mp hr; rfl

/-- The hypotheses of `motion_source` hold for `<input in:a.b|m|x = "{ p }" />`, which is accepted
    in both modes. -/
example (o : CheckOptions) : ∃ c, Build.construct quoted (guardExt quoted.S (ext .input 23)) = some c ∧
    errors (check syn st o c) = [] := by
  obtain ⟨c, h1, h2⟩ := motion_source syn st o (C := quoted) .in_ (guardExt_sound _ _)
    (input_agrees .in_ 23 (by decide) (by decide +kernel) (by decide +kernel))
    (item_quoted (q := .double) (w := 18) (v := 20) (p := 26) (by decide) head_quoted
      (ws_of (by decide +kernel)) (by decide +kernel)
      (ws_of (by decide +kernel)) (by decide +kernel) braced_quoted (by decide +kernel))
    (e := 28) (ws_of (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      rintro w h f hf
      cases h
      cases List.mem_singleton.mp hf
      rw [show SvelteSyntax.Pkg91AnnexBLegacy01.exprOf quoted 23 24 = js 23 24 "p" by decide +kernel]
      exact plain_p)
    (by
      rw [show quoted.str (Tag.input.item + Dir.in_.len) 13 = "a.b" by decide +kernel,
        show firstSegment "a.b" = "a" by decide +kernel]
      constructor <;> decide +kernel)
  refine ⟨c, h1, h2.mpr ⟨by decide +kernel, ?_, by decide⟩⟩
  rintro w h
  cases h
  exact fun h => h ⟨_, _, rfl⟩
end Source

end SvelteStatic.Pkg13Transitions02.Examples
