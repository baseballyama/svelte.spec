/-
  Annex D.8 (SvelteStyle), work package 14-element-directives-11: examples (sec-annex-d-lean-checking). The
  hypotheses of the theorems hold for a component with directives, and the analysis gives different answers for
  the same component without them, so that the theorems are about the directives.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg14ElementDirectives11

namespace SvelteStyle.Pkg14ElementDirectives11.Examples

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05

/-- The analysis that the executable runs. -/
def P : AParams := AParams.fixZWith []
def ty (n : String) : Simple := .type n none
/-- `[style*="color"]`. -/
def styleSel : Simple := .attr "style" (some .sub) (some "color") ""

/-- `<p as><b></b></p>`. -/
def comp (as : List Attr) : List Node := [.el 0 "p" as [.el 1 "b" [] []]]
/-- `class:n={false}`, `class:m={true}` and `style:margin={...}`. -/
def dirs : List Attr := [.classDir "n" false, .classDir "m" true, .styleDir "margin"]
/-- The `b` and the `p` of the component. -/
def b : TRef := ⟨.el 1 "b" [] [], [⟨.el 0 "p" dirs [.el 1 "b" [] []], 0, 0⟩, ⟨.root (comp dirs), 0, 0⟩]⟩
def p : TRef := ⟨.el 0 "p" dirs [.el 1 "b" [] []], [⟨.root (comp dirs), 0, 0⟩]⟩

theorem elements_comp : elements (comp dirs) = [p, b] := rfl

/-- `p s > b`. -/
def child (i : Nat) (s : Simple) : Cx := ⟨i, [⟨i + 1, none, [ty "p", s]⟩, ⟨i + 2, some .child, [ty "b"]⟩]⟩
/-- `p.n > b, p[style*="color"] > b, p.z > b { }`. -/
def sel : List Cx := [child 10 (.cls "n"), child 20 styleSel, child 30 (.cls "z")]
def sheet : List Item := [.rule sel []]

/-- `p > b` matches `b`, where `p` is compared with the element `p` that has the directives: the hypothesis `h` of
    `provided_not_reported`, `class_not_reported` and `style_not_reported`, for a relative selector that is not
    the last one. -/
theorem at_example : At P (envOf sheet false) [sel] [] ⟨11, none, [ty "p"] ++ []⟩ p ([] ++ [⟨12, some .child, [ty "b"]⟩]) b :=
  .step (show (_ : Bool) = true by decide +kernel) (show p ∈ ancestorElements b.ctx true from List.mem_singleton.mpr rfl)
    (.here (show (_ : Bool) = true by decide +kernel) trivial)

theorem env_example : envOf sheet false = ⟨[], false⟩ := by
  simp [envOf, sheet, afterBlockItems, sel, child, ty, styleSel, Rel.startsBlock, Simple.isBareGlobal]

theorem distinct_example : Distinct sheet := by
  simp [Distinct, sheet, sel, child, ty, styleSel, occItems, occL, occR, occS]

theorem rule_example : RuleAt [] sheet [] sel [] := .here (by rw [sheet, rulesIn]; exact List.mem_cons_self)

/-- All hypotheses of `class_not_reported` together: `class:n={false}` keeps `p.n > b` from being reported. -/
theorem class_example : 10 ∉ warnings P sheet (comp dirs) :=
  class_not_reported (c := child 10 (.cls "n")) (A := [ty "p"]) (B := []) (l₁ := []) (n := "n") rule_example (by simp [sel]) (by rw [env_example]; rfl)
    (by simp [noBlock, ty, Simple.isBareGlobal]) (by simp [noBlock]) (by rw [elements_comp]; simp)
    (x := p) (on := false) (by simp [p, dirs, Node.attrs]) at_example

/-- All hypotheses of `other_reported` together, for `p.z > b`: the directives `class:n` and `class:m` do not make
    `.z` used. -/
theorem other_example : 30 ∈ warnings P sheet (comp dirs) :=
  other_reported (c := child 30 (.cls "z")) (r := ⟨31, none, [ty "p", .cls "z"]⟩) (n := "z") distinct_example
    rule_example (by simp [sel]) (by decide) (by simp [child]) (by rw [env_example]; decide +kernel) (by decide +kernel)
    (by simp [noBlock, ty, Simple.isBareGlobal]) rfl (by simp) (by rw [elements_comp]; decide +kernel)

#guard warnings P sheet (comp dirs) == [30]
-- without the directives, all three are reported; with one of them, the other
#guard warnings P sheet (comp []) == [10, 20, 30]
#guard warnings P sheet (comp [.classDir "n" true]) == [20, 30]
#guard warnings P sheet (comp [.styleDir "margin"]) == [10, 30]
-- a selector that does not match otherwise is reported in spite of the directives: the hypothesis `h` is needed
#guard warnings P [.rule [⟨10, [⟨11, none, [ty "b", .cls "n"]⟩]⟩, ⟨20, [⟨21, none, [ty "b", styleSel]⟩]⟩] []] (comp dirs) == [10, 20]

/-- `.n`, `[STYLE]` alone: the hypotheses of `alone_not_reported`. -/
def alone : List Cx := [⟨10, [⟨11, none, [.cls "n"]⟩]⟩, ⟨20, [⟨21, none, [.attr "STYLE" none none ""]⟩]⟩]
#guard !(envOf [.rule alone []] false).globalLike ⟨11, none, [.cls "n"]⟩ &&
  !(envOf [.rule alone []] false).globalLike ⟨21, none, [.attr "STYLE" none none ""]⟩ && ciEq "STYLE" "style"
#guard warnings P [.rule alone []] (comp dirs) == [] && warnings P [.rule alone []] (comp []) == [10, 20]

/-- `p:is(.n, [style*="color"], .z)`: the hypotheses of `argument_not_reported` hold for the first two arguments, and
    the third is reported. -/
def isSel : Cx := ⟨10, [⟨11, none, [ty "p", .pc "is" (some [⟨20, [⟨21, none, [.cls "n"]⟩]⟩, ⟨30, [⟨31, none, [styleSel]⟩]⟩,
  ⟨40, [⟨41, none, [.cls "z"]⟩]⟩])]⟩]⟩
theorem isEnv : envOf [.rule [isSel] []] false = ⟨[], false⟩ := by
  simp [envOf, afterBlockItems, isSel, ty, Rel.startsBlock, Simple.isBareGlobal]

theorem argument_example : 20 ∉ warnings P [.rule [isSel] []] (comp dirs) :=
  (argument_not_reported (c := isSel) (e := p) (z := p) (x := p) (c' := ⟨20, [⟨21, none, [.cls "n"]⟩]⟩) (l₁ := []) (l₂ := [])
    (A := []) (B := []) (s := .cls "n") (k := none) (i := 21)
    (.here (by rw [rulesIn]; exact List.mem_cons_self)) (List.mem_singleton.mpr rfl) (by rw [elements_comp]; simp)
    (by rw [isEnv]
        exact .arg (l₁ := []) (l₂ := []) (j := 11) (k := none) (A := [ty "p"]) (B := []) (Or.inl rfl) .here
          (by simp [noBlock, ty, Simple.isBareGlobal])
          (by intro s hs; rw [List.mem_singleton.mp hs]; exact (show (_ : Bool) = true by decide +kernel)) List.mem_cons_self)
    (by rw [isEnv]; rfl) (by simp [noBlock]) (by simp [noBlock]) (.provided ⟨false, by simp [p, dirs, Node.attrs]⟩)
    (.here (show (_ : Bool) = true by decide +kernel) trivial)).2
#guard warnings P [.rule [isSel] []] (comp dirs) == [40]

/-! ### Pseudo-classes and nested rules -/

/-- `<p><b class:n={false} ...></b></p>`. -/
def comp2 : List Node := [.el 0 "p" [] [.el 1 "b" dirs []]]
def p2 : TRef := ⟨.el 0 "p" [] [.el 1 "b" dirs []], [⟨.root comp2, 0, 0⟩]⟩
def b2 : TRef := ⟨.el 1 "b" dirs [], [⟨.el 0 "p" [] [.el 1 "b" dirs []], 0, 0⟩, ⟨.root comp2, 0, 0⟩]⟩
theorem elements_comp2 : elements comp2 = [p2, b2] := rfl

/-- `p:has(> s)`. -/
def hasSel (i : Nat) (s : Simple) : Cx :=
  ⟨i, [⟨i + 1, none, [ty "p", .pc "has" (some [⟨i + 2, [⟨i + 3, some .child, [s]⟩]⟩])]⟩]⟩
/-- `p:has(> .n), p:has(> .z) { }`. -/
def hasSheet : List Item := [.rule [hasSel 10 (.cls "n"), hasSel 20 (.cls "z")] []]
theorem hasEnv : envOf hasSheet false = ⟨[], false⟩ := by
  simp [envOf, hasSheet, afterBlockItems, hasSel, ty, Rel.startsBlock, Simple.isBareGlobal]

/-- All hypotheses of `satisfied_not_reported` together, for `:has(> .n)`. -/
theorem has_example : 10 ∉ warnings P hasSheet comp2 :=
  (satisfied_not_reported (c := hasSel 10 (.cls "n")) (A := [ty "p"]) (B := []) (l₁ := []) (l₂ := []) (i := 11) (k := none) (x := p2) (e := p2)
    (.here (by rw [hasSheet, rulesIn]; exact List.mem_cons_self)) List.mem_cons_self (by rw [hasEnv]; rfl)
    (by simp [noBlock, ty, Simple.isBareGlobal]) (by simp [noBlock]) (by rw [elements_comp2]; simp)
    (.has (l₁ := []) (l₂ := []) (A := []) (B := []) (s := .cls "n") (k := some .child) (x := b2) (p := b2) List.mem_cons_self
      (by rw [hasEnv]; rfl) (by simp [noBlock]) (by simp [noBlock]) (.provided ⟨false, by simp [b2, dirs, Node.attrs]⟩)
      (show b2 ∈ descendantElements p2 true from List.mem_singleton.mpr rfl)
      (.here (show (_ : Bool) = true by decide +kernel) (by simp)))
    (.here (show (_ : Bool) = true by decide +kernel) trivial)).2.1

/-- All hypotheses of `never_reported` together, for `:has(> .z)`. -/
theorem has_other_example : 20 ∈ warnings P hasSheet comp2 :=
  never_reported (c := hasSel 20 (.cls "z")) (r := ⟨21, none, [ty "p", .pc "has" (some [⟨22, [⟨23, some .child, [.cls "z"]⟩]⟩])]⟩)
    (s := .pc "has" (some [⟨22, [⟨23, some .child, [.cls "z"]⟩]⟩]))
    (by simp [Distinct, hasSheet, hasSel, ty, occItems, occL, occR, occS])
    (.here (by rw [hasSheet, rulesIn]; exact List.mem_cons_self)) (by simp) (by decide) (by simp [hasSel])
    (by rw [hasEnv]; decide +kernel) (by decide +kernel) (by simp [noBlock, ty, Simple.isBareGlobal]) rfl (by simp)
    (.has (fun _ => ⟨23, some .child, [.cls "z"]⟩) (fun _ => .cls "z") (by simp)
      (by intro c hc; rw [List.mem_singleton.mp hc, hasEnv]
          exact ⟨by decide, by simp, by decide +kernel, by decide +kernel, by simp [noBlock, Simple.isBareGlobal], by simp⟩)
      (fun _ _ => .cls (by rw [elements_comp2]; decide +kernel)))
#guard warnings P hasSheet comp2 == [20]
#guard warnings P hasSheet [.el 0 "p" [] [.el 1 "b" [] []]] == [10, 20]

/-- `s { b { } }`. -/
def nestSheet (s : Simple) : List Item := [.rule [⟨10, [⟨11, none, [s]⟩]⟩] [.rule [⟨20, [⟨21, none, [ty "b"]⟩]⟩] []]]
def pRule (s : Simple) : List Cx := [⟨10, [⟨11, none, [s]⟩]⟩]
def nRule : List Cx := [⟨20, [⟨21, none, [ty "b"]⟩]⟩]
theorem nestEnv (n : String) : envOf (nestSheet (.cls n)) false = ⟨[], false⟩ := by
  simp [envOf, nestSheet, afterBlockItems, ty, Rel.startsBlock, Simple.isBareGlobal]
theorem nestRule (n : String) : RuleAt [] (nestSheet (.cls n)) [pRule (.cls n)] nRule [] :=
  .nested (by rw [nestSheet, rulesIn]; exact List.mem_cons_self) rfl (.here (by rw [rulesIn]; exact List.mem_cons_self))

/-- All hypotheses of `satisfied_not_reported` together, for `b` in `.n { b { } }`: the `&` before it matches `p`. -/
theorem nest_example : 20 ∉ warnings P (nestSheet (.cls "n")) (comp dirs) :=
  (satisfied_not_reported (c := ⟨20, [⟨21, none, [ty "b"]⟩]⟩) (A := []) (B := []) (l₁ := []) (l₂ := [⟨21, some .desc, [ty "b"]⟩])
    (x := p) (e := b) (k := none) (i := 0) (nestRule "n") List.mem_cons_self (by rw [nestEnv]; rfl) (by simp [noBlock])
    (by simp [noBlock]) (by rw [elements_comp]; simp)
    (.nest (c := ⟨10, [⟨11, none, [.cls "n"]⟩]⟩) (l₁ := []) (l₂ := []) (A := []) (B := []) (s := .cls "n") (k := none) (x := p)
      (i := 11) List.mem_cons_self (by rw [nestEnv]; rfl) (by simp [noBlock]) (by simp [noBlock])
      (.provided ⟨false, by simp [p, dirs, Node.attrs]⟩) (.here (show (_ : Bool) = true by decide +kernel) trivial))
    (.step (l₂ := []) (p := p) (show (_ : Bool) = true by decide +kernel)
      (show p ∈ ancestorElements b.ctx false from List.mem_singleton.mpr rfl)
      (.here (show (_ : Bool) = true by decide +kernel) trivial))).2.1

/-- All hypotheses of `never_nested_reported` together, for `b` in `.z { b { } }`. -/
theorem nest_other_example : 20 ∈ warnings P (nestSheet (.cls "z")) (comp dirs) :=
  never_nested_reported (c := ⟨20, [⟨21, none, [ty "b"]⟩]⟩) (r := ⟨21, none, [ty "b"]⟩)
    (by simp [Distinct, nestSheet, ty, occItems, occL, occR, occS]) (nestRule "z") List.mem_cons_self (by decide)
    (by rw [nestEnv]; decide +kernel) (by simp) (by rw [nestEnv]; unfold Glob; decide +kernel)
    (by rw [nestEnv]; unfold Glob; decide +kernel) rfl (by rw [nestEnv]; rfl)
    (.nest (fun _ => ⟨11, none, [.cls "z"]⟩) (fun _ => .cls "z")
      (by intro c hc; rw [List.mem_singleton.mp hc, nestEnv]
          exact ⟨by decide, by simp, by decide +kernel, by decide +kernel, by simp [noBlock, Simple.isBareGlobal], by simp⟩)
      (fun _ _ => .cls (by rw [elements_comp]; decide +kernel)))
#guard warnings P (nestSheet (.cls "n")) (comp dirs) == [] && warnings P (nestSheet (.cls "n")) (comp []) == [10, 20]
#guard warnings P (nestSheet (.cls "z")) (comp dirs) == [10, 20]

/-- `satisfied_not_reported` for the selector with the `:is(...)`: it is used, because `.n` in it is. -/
theorem is_example : 10 ∈ (pruneU P [.rule [isSel] []] (comp dirs)).used ∧ 10 ∉ warnings P [.rule [isSel] []] (comp dirs) :=
  have h := satisfied_not_reported (lits := []) (t := comp dirs) (sheet := [.rule [isSel] []]) (c := isSel) (A := [ty "p"]) (B := [])
    (l₁ := []) (l₂ := []) (i := 11) (k := none) (x := p) (e := p)
    (.here (by rw [rulesIn]; exact List.mem_cons_self)) List.mem_cons_self (by rw [isEnv]; rfl)
    (by simp [noBlock, ty, Simple.isBareGlobal]) (by simp [noBlock]) (by rw [elements_comp]; simp)
    (.isWhere (c := ⟨20, [⟨21, none, [.cls "n"]⟩]⟩) (l₁ := []) (l₂ := []) (A := []) (B := []) (s := .cls "n") (k := none) (i := 21)
      (x := p) (Or.inl rfl) List.mem_cons_self (by rw [isEnv]; rfl) (by simp [noBlock]) (by simp [noBlock])
      (.provided ⟨false, by simp [p, dirs, Node.attrs]⟩) (.here (show (_ : Bool) = true by decide +kernel) trivial))
    (.here (show (_ : Bool) = true by decide +kernel) trivial)
  ⟨h.1, h.2.1⟩

/-- All hypotheses of `never_argument_reported` together, for `.z` in `p:is(.n, [style*="color"], .z)`. -/
theorem argument_other_example : 40 ∈ warnings P [.rule [isSel] []] (comp dirs) := by
  have hv : Visits [.rule [isSel] []] (some ⟨[[isSel]], [], false, isSel⟩) ⟨[[isSel]], ["is"], false, ⟨40, [⟨41, none, [.cls "z"]⟩]⟩⟩ := by
    have h := Visits.arg (sheet := [.rule [isSel] []]) (q := none) (o := ⟨[[isSel]], [], false, isSel⟩) (n := "is")
      (c := ⟨40, [⟨41, none, [.cls "z"]⟩]⟩) (.rule (.here (by rw [rulesIn]; exact List.mem_cons_self)) List.mem_cons_self)
      (List.mem_singleton.mpr rfl) (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) (Or.inl rfl) (by simp)
    rw [isEnv] at h; exact h
  exact never_argument_reported (r := ⟨41, none, [.cls "z"]⟩) (s := .cls "z")
    (by simp [Distinct, isSel, ty, styleSel, occItems, occL, occR, occS]) hv is_example.1 rfl rfl
    (by rw [isEnv]; decide +kernel) (by decide +kernel) (by simp [noBlock, Simple.isBareGlobal]) (by simp)
    (.cls (by rw [elements_comp]; decide +kernel))

end SvelteStyle.Pkg14ElementDirectives11.Examples
