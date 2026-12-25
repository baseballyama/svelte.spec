/-
  Annex D.3 (SvelteStatic), work package 16-special-elements-04: the hypotheses of `class_style_accepted` can
  be satisfied, by `<svelte:window onkeydown={h} class:c={h} class:d style:color="div" style:--x|important={h} />`
  and the same for `svelte:document` and `svelte:body`.
-/
import SvelteStatic.Pkg16SpecialElements04Accept
import SvelteStatic.Pkg16SpecialElements02Examples

namespace SvelteStatic.Pkg16SpecialElements04.Examples

open SvelteCore
open SvelteStatic.Pkg16SpecialElements02
open SvelteStatic.Pkg16SpecialElements02.Examples (js syn st attr exprH textV el single_h plain first_a)
open SvelteStatic.Pkg91AnnexBLegacy01 (HostElement Site)

def dir (k : DirectiveKind) (n : String) (ms : List String) (v : Option AttrValue) (a : Nat) : Directive :=
  { kind := k, name := n, modifiers := ms, value := v, nameSpan := ⟨a, a + 1⟩, span := ⟨a, a + 9⟩ }

def host (k : SpecialKind) : Element := el (.special k) "svelte:host"
  [.attribute (attr "onkeydown" exprH 1), .directive (dir .class_ "c" [] (some exprH) 11),
    .directive (dir .class_ "d" [] none 21), .directive (dir .style "color" [] (some textV) 31),
    .directive (dir .style "--x" ["important"] (some exprH) 41)] [] 0 60

theorem host_plain (k : SpecialKind) : PlainTag syn st (host k) where
  children := rfl
  exprs i hi f hf := by
    simp only [host, el, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · cases List.mem_singleton.mp hf; exact plain _ _ _ (.inl rfl)
    · cases List.mem_singleton.mp hf; exact plain _ _ _ (.inl rfl)
    · cases hf
    · cases hf
    · cases List.mem_singleton.mp hf; exact plain _ _ _ (.inl rfl)
  names d hd n hn := by
    simp only [host, el, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      AttrItem.directive.injEq] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      · rcases hn with ⟨h, -⟩ | ⟨h, h'⟩
        · rcases h with h | h | h | h | h <;> cases h
        · first
            | (rcases h with h | h | h <;> cases h; done)
            | (rw [show n = "d" from h'.2]; constructor <;> decide +kernel)
            | cases h'.1
  arrows d hd hk := by
    simp only [host, el, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      AttrItem.directive.injEq] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> cases hk
  tag h := by cases h
  lets := by cases k <;> rfl
  attrs := by cases k <;> decide +kernel

/-- svelte-window.class-directive-ignored: the elements are accepted in every mode. -/
example (o : CheckOptions) {k : SpecialKind} (hk : k = .window ∨ k = .document ∨ k = .body) :
    errors (check syn st o (Site.top.component "" false (host k))) = [] := by
  refine class_style_accepted syn st o (host_plain k)
    (by rcases hk with rfl | rfl | rfl <;> simp [host, el, HostElement]) (fun i hi => ?_) (fun d hd hk => ?_)
  · simp only [host, el, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact .inl (.event ⟨⟨"keydown".toList, by decide +kernel⟩, single_h⟩)
    · exact .inr (.classDir rfl (by decide) (fun v h => by cases h; exact single_h))
    · exact .inr (.classDir rfl (by decide) (fun v h => by cases h))
    · exact .inr (.styleDir rfl (by decide) (by rintro (h | ⟨m, h, -⟩); cases h; cases h))
    · refine .inr (.styleDir rfl (by decide) ?_)
      rintro (h | ⟨m, h, hm⟩)
      · exact absurd h (by decide)
      · exact hm (List.mem_singleton.mp h)
  · simp only [host, el, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      AttrItem.directive.injEq] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> cases hk

end SvelteStatic.Pkg16SpecialElements04.Examples
