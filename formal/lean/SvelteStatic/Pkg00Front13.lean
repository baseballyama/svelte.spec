/-
  Annex D.3 (SvelteStatic), work package 00-front-13: **the compile warnings are exactly those of the
  clauses** (conformance.compiler.warnings, conformance.compiler.no-other-warnings).

  Every clause that requires a warning names a kind of place (an attribute, a start tag, a declaration, a
  reference, a word of a comment, ...) and a condition. The packages of the other chapters prove, for one
  code at a time, *where* the warning is reported. The two requirements of sec-conformance-compiler say
  more: all codes together, and "once for each occurrence of its condition".

  This module has the vocabulary for that: a list of **sites**, which lists every place of a kind once,
  a test that the executable runs (`hits`), and the condition of the clause (`occ`). The modules
  `Pkg00Front13Elements`, `...A11y`, `...Words`, `...Scripts` prove `hits = occ` for the warnings of
  each kind.
-/
import SvelteStatic.Pkg02Markup07Reqs

namespace SvelteStatic.Pkg00Front13

open SvelteCore

/-- The positions of the sites for which the test holds, one for each site: what the executable
    computes. -/
def hits {S : Type} (sites : List S) (pos : S → Span) (test : S → Bool) : List Span :=
  (sites.filter test).map pos

open Classical in
/-- **The occurrences of a condition** (conformance.compiler.warnings): the positions of the sites for
    which the condition `P` holds, one for each site. This is not computable: `P` is any proposition. -/
noncomputable def occ {S : Type} (sites : List S) (pos : S → Span) (P : S → Prop) : List Span :=
  (sites.filter (fun s => decide (P s))).map pos

open Classical in
/-- A test that decides the condition finds every occurrence, once, and nothing else. -/
theorem hits_eq {S : Type} {sites : List S} {pos : S → Span} {test : S → Bool} {P : S → Prop}
    (h : ∀ s ∈ sites, test s = true ↔ P s) : hits sites pos test = occ sites pos P := by
  unfold hits occ
  rw [List.filter_congr]
  intro s hs
  rw [Bool.eq_iff_iff, h s hs, decide_eq_true_iff]

open Classical in
/-- An occurrence is a site for which the condition holds. -/
theorem mem_occ {S : Type} {sites : List S} {pos : S → Span} {P : S → Prop} {sp : Span} :
    sp ∈ occ sites pos P ↔ ∃ s ∈ sites, P s ∧ pos s = sp := by
  unfold occ
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

open Classical in
/-- Two conditions that agree on the sites have the same occurrences. -/
theorem occ_congr {S : Type} {sites : List S} {pos : S → Span} {P Q : S → Prop}
    (h : ∀ s ∈ sites, P s ↔ Q s) : occ sites pos P = occ sites pos Q := by
  unfold occ
  rw [List.filter_congr]
  intro s hs
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, h s hs]

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb hne h => hne (hf _ ha _ hb h)) hl

/-- If different sites have different positions, no position is reported twice. -/
theorem occ_nodup {S : Type} {sites : List S} {pos : S → Span} {P : S → Prop} (hs : (sites.map pos).Nodup) :
    (occ sites pos P).Nodup := by
  unfold occ
  exact List.Nodup.sublist (List.filter_sublist.map pos) hs

end SvelteStatic.Pkg00Front13
