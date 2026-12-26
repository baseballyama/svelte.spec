/-
  Annex D.3 (SvelteStatic), work package 01-source-text-07: the hypotheses of the theorems of this package hold for
  concrete source texts. The small language of the examples is that of Pkg02Markup04Examples.lean.
-/
import SvelteStatic.Pkg01SourceText07
import SvelteSyntax.Pkg01SourceText07Examples

namespace SvelteStatic.Pkg01SourceText07.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup04.Examples (ctx ascii ascii_ok ascii_unicode sound)
open SvelteSyntax.Pkg09ControlFlow01.Examples (src runOf)
open SvelteSyntax.Pkg15Components01.Examples (cmX)
open SvelteSyntax.Pkg02Markup02 (Occurs)
open SvelteSyntax.Pkg02Markup03 (TagAt tagS)
open SvelteSyntax.Pkg01SourceText07 (bounded opens_iff)
open SvelteSyntax.Pkg01SourceText07.Examples (anyX nameOf valueOf)

def text : String := "<b>x<script>{a}</script></b>"

/-- An element whose first child is a text that ends at 4. -/
def outer (c : Component) : Bool := match c.fragment with
  | [.element p] => (match p.children with | .text t :: _ => t.span.stop == 4 && Pkg02Markup02.modeIn (.element p) == .fragment | _ => false)
  | _ => false

/-- `nested_script_kept` and `nested_script_element`: `<script` begins where the text `x` ends, the next child is the element,
    and its content is a text. -/
example : ∃ c p t e l a b, construct (ctx text) (cmX (src text)) = some c ∧ c.fragment = [.element p] ∧
    p.children = .text t :: .element e :: l ∧ e.name = "script" ∧ (e.ending ≠ .selfClosing →
      e.children = [.text { raw := (ctx text).str a b, data := (ctx text).str a b, span := ⟨a, b⟩ }]) := by
  have h : (construct (ctx text) (cmX (src text))).any outer = true := by decide +kernel
  obtain ⟨c, hc, hi⟩ : ∃ c, construct (ctx text) (cmX (src text)) = some c ∧ outer c = true := by
    cases hc : construct (ctx text) (cmX (src text)) with
    | none => rw [hc] at h; cases h
    | some c => rw [hc] at h; exact ⟨c, rfl, h⟩
  unfold outer at hi
  split at hi
  · rename_i p hp
    split at hi
    · rename_i t l ht
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hi
      have h1 : t.span.stop = 4 := by simpa using h1
      have hs : TagAt (src text) 4 (stringToCps "script") := tagS (by decide +kernel)
      have hm : Pkg02Markup02.modeIn (.element p) = .fragment := by simpa using h2
      have hop : Occurs c .fragment (.element p) := .template (by rw [hp]; exact List.mem_cons_self)
      obtain ⟨e, l3, rfl, h3, -, h4⟩ := nested_script_kept (C := ctx text) (l1 := [.text t]) (l2 := l) (sound _)
        (ascii_unicode _) ascii_ok hc hop hm
        (by rw [List.singleton_append, ← ht]; exact List.mem_singleton.mpr rfl) (.inr ⟨[], .text t, rfl, h1.symm⟩) hs
      have ho : Occurs c _ (.element e) := .inside hop (List.mem_singleton.mpr rfl) (by rw [ht]; simp)
      obtain ⟨-, -, h5⟩ := nested_script_element (C := ctx text) (sound _) (ascii_unicode _) ascii_ok hc ho (by rw [h3]; exact hs)
      by_cases hs : e.ending = .selfClosing
      · exact ⟨c, p, t, e, l3, 0, 0, hc, hp, ht, h4, fun h => absurd hs h⟩
      · obtain ⟨a, b, h6, -⟩ := h5 hs
        exact ⟨c, p, t, e, l3, a, b, hc, hp, ht, h4, fun _ => h6⟩
    · cases hi
  · cases hi

def text2 : String := "<script context=\"module'></script>"

/-- `mismatched_context`: `<script context="module'>` is a module script. -/
example : ∃ c, construct (ctx text2) (bounded (src text2) (anyX (src text2))) = some c ∧ ∃ s ∈ c.scripts, scriptIsModule s = true := by
  obtain ⟨c, hc⟩ := SvelteSyntax.Pkg01SourceText07.Examples.construct_of (C := ctx text2) (X := bounded (src text2) (anyX (src text2)))
    (by decide +kernel)
  have h : ((List.range 34).all fun k => decide (k ≤ 16) || (src text2)[k]? != some 34) = true := by decide +kernel
  obtain ⟨s, h1, -, -, h2⟩ := mismatched_context (C := ctx text2) hc (t := 0) (i := 8) (n := 15) (v := 16) (w := 24) (q := 34) .refl
    ⟨(opens_iff _ _).mp (by decide +kernel), 8, runOf (by decide +kernel), .nil⟩ (nameOf (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (runOf (by decide +kernel)) (.inl rfl) (by decide +kernel)
    (fun k hk h1 => by
      have h2 := List.all_eq_true.mp h k (List.mem_range.mpr (Pkg00Front05.lt_of_get h1))
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h2
      rcases h2 with h2 | h2
      · omega
      · exact h2 h1)
    ((valueOf (S := src text2) (v := 16) (w := 24) (by decide +kernel)).resolve_left (fun h => absurd h.2.2.1 (by decide +kernel)) |>.resolve_left
      (fun h => absurd h.2.1 (by decide +kernel))).2.2.2 (by decide +kernel)
  exact ⟨c, hc, s, h1, h2⟩

end SvelteStatic.Pkg01SourceText07.Examples
