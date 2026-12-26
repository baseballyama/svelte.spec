/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-08): programs that satisfy the hypotheses of the
  theorems of `Pkg91AnnexBLegacy08Reqs` and `Pkg91AnnexBLegacy08Views`, so that these are not vacuous.
-/
import SvelteLegacy.Pkg91AnnexBLegacy08Views

namespace SvelteLegacy.Pkg91AnnexBLegacy08.Examples

open SvelteLegacy.Pkg91AnnexBLegacy08

/-- `export let a = 1; let l; export { l as name }; class C {}; export { C as D }; export const k = 7;`,
    with accessors, `$: $$restProps.w = $$restProps.w ?? 9`, a statement that reads `$$props.a` and `a`, and
    an expression that reads `$$restProps.o`. -/
def child : Comp :=
  { runes := false, option := true, attr := none,
    script := [.vars .let_ true [(.id "a", some (.num 1))], .vars .let_ false [(.id "l", none)],
      .specs [("l", "name")], .cls "C" false, .specs [("C", "D")], .vars .const_ true [(.id "k", some (.num 7))]],
    writer := some ⟨true, "w", .orElse (.num 9)⟩,
    readers := [⟨false, [.view false "a", .name "a"]⟩, ⟨true, [.view true "o"]⟩] }

/-- `<Child a={x0} bind:name={x1} bind:k={x2} o={x3} />` in a parent that shows `x2`. -/
def E : Prog :=
  { comp := child, attrs := [.attr "a" (.var 0), .bind "name" 1, .bind "k" 2, .attr "o" (.var 3)],
    content := true, env := fun x => .num x, watch := [2] }

theorem wfE : E.WF := by decide +kernel

/-- The hypotheses about an instance hold in the states that are reached. -/
theorem aliveE : ∃ i, (exec E [.write 0 (.num 5), .flush]).inst = some i := ⟨_, rfl⟩

example : DeclaredBy E.comp.script .let_ "l" ∨ DeclaredBy E.comp.script .var_ "l" :=
  .inl ⟨false, [(.id "l", none)], by simp [E, child], (.id "l", none), by simp, by simp [Pat.names]⟩

theorem propA : ⟨"a", "a"⟩ ∈ E.props := by decide +kernel
theorem propL : ⟨"l", "name"⟩ ∈ E.props := by decide +kernel
theorem expK : ("k", "k") ∈ E.exports := by decide +kernel

/-- `declared_prop`: the prop `a` after an assignment of the parent. -/
example : ∃ i, (exec E [.write 0 (.num 5)]).inst = some i ∧
    nameVal E (exec E [.write 0 (.num 5)]).vars i "a" = .num 5 := by
  refine ⟨_, rfl, ?_⟩
  exact declared_prop wfE propA [.write 0 (.num 5)] (fun _ op h => by
    rw [List.mem_singleton] at h; subst h; exact ⟨fun v => by simp, fun v => by simp⟩) rfl (by decide +kernel)

/-- `prop_follows`: both cases occur. -/
example : E.passed (mount E).vars "a" ≠ E.passed (upd (mount E).vars 0 (.num 5)) "a" ∧
    E.passed (upd (mount E).vars 0 (.num 5)) "a" ≠ .undef ∧
    E.passed (mount E).vars "a" = E.passed (upd (mount E).vars 3 (.num 5)) "a" := by decide +kernel

/-- `specifier_prop`, for a bound prop: the assignment `l = 8` writes `x1`. -/
example : (step E (exec E []) (.assign "l" (.num 8))).vars 1 = .num 8 := by decide +kernel

/-- `export let { q: z, ...r } = { q: 5 }`, and a parent that passes nothing (`destructured_prop`). -/
def D : Prog :=
  { comp :=
      { runes := false, option := false, attr := none,
        script := [.vars .let_ true
          [(.obj (.cons "q" (.id "z") .nil) (some "r"), some (.obj (.cons "q" (.num 5) .nil)))]],
        writer := none, readers := [⟨true, [.name "z"]⟩] },
    attrs := [.attr "q" (.lit (.num 6))], content := false, env := fun _ => .undef, watch := [] }

theorem wfD : D.WF := by decide +kernel

example : ∀ k, D.setterOf k = none := fun k => by simp [Prog.setterOf, D]

example : ∃ i, (mount D).inst = some i ∧ nameVal D D.env i "z" = .num 5 := by
  have h := mount_value wfD (fun k => by simp [Prog.setterOf, D]) (l := "z") (n := "z") (by decide +kernel)
  obtain ⟨i, h1, _, h3⟩ := h
  refine ⟨i, h1, h3.trans ?_⟩
  decide +kernel

/-- `default_lasts`, `destructured_default`: `D` with a `bind:` for another prop, after operations. -/
def B : Prog := { D with attrs := [.bind "r" 0, .spread (.lit (.obj (.cons "q" (.num 6) .nil)))] }

theorem wfB : B.WF := by decide +kernel

theorem absentZ (vars : Nat → Val) : B.passed vars "z" = .undef :=
  passed_absent (by decide +kernel) (fun s h => by simp [B] at h) (fun x h => by simp [B] at h)
    (fun s h vars => by simp [B] at h; subst h; simp [Src.val, Val.entries, Fields.toList]) vars

example : ∃ i, (exec B [.assign "r" (.num 1), .flush]).inst = some i ∧
    nameVal B (exec B [.assign "r" (.num 1), .flush]).vars i "z" = .num 5 := by
  refine ⟨_, rfl, (default_lasts wfB (l := "z") (n := "z") (by decide +kernel) absentZ
    [.assign "r" (.num 1), .flush] (fun _ op h => ?_) rfl).trans (by decide +kernel)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp

/-- `specifier_class`, `export_property`, `bind_export` and `bind_export_destroy`. -/
example : Item.cls "C" false ∈ E.comp.script ∧ Item.specs [("C", "D")] ∈ E.comp.script := by
  simp [E, child]

example : (mount E).vars 2 = .num 7 := by
  have h := (bind_export wfE rfl expK (x := 2) (by decide +kernel) (fun m hm => by
    have := setterOf_mem hm
    simp [E] at this
    exact this)).1
  exact h.trans (by decide +kernel)

example : (step E (exec E []) .toggle).vars 2 = .null :=
  ((bind_export_destroy rfl [] rfl 2).2.1 ⟨"k", "k", expK, by decide +kernel⟩).1

/-- After the destruction there is no instance: the last part of `bind_export` applies. -/
example : (exec E [.toggle]).inst = none := by
  have h := (bind_export_destroy (P := E) rfl [] rfl 2).1
  exact h

/-- `accessor` and `runes_no_accessors`. -/
example : E.hasAccessors = true := by decide +kernel

def R : Prog :=
  { comp :=
      { runes := true, option := true, attr := some true,
        script := [.propsRune [("a", "a", some (.num 1)), ("b", "local", none)], .specs [("local", "c")]],
        writer := none, readers := [⟨true, [.name "a"]⟩] },
    attrs := [], content := false, env := fun _ => .undef, watch := [] }

theorem wfR : R.WF := by decide +kernel

example : R.comp.runes = true ∧ R.comp.custom = false ∧ "a" ∉ (exportsObject R).map (·.1) ∧
    "c" ∈ (exportsObject R).map (·.1) := by decide +kernel

/-- `view_content`, `dollar_props` and `rest_props`: a key that nothing touches; the writing statement
    touches `$$restProps.w` only. -/
theorem untouchedO : Untouched E true "o" [.write 3 (.num 4), .vset true "z" (.plus 1), .vdel false "o"] :=
  ⟨fun w hw => by cases hw; simp, fun op h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp⟩

example : ∃ i, (exec E [.write 3 (.num 4), .vset true "z" (.plus 1), .vdel false "o"]).inst = some i ∧
    "o" ∈ vkeys E (exec E [.write 3 (.num 4), .vset true "z" (.plus 1), .vdel false "o"]).vars i true := by
  refine ⟨_, rfl, ((view_content untouchedO rfl).1).mpr ?_⟩
  decide +kernel

/-- `view_write`, `parent_replaces`, `view_delete`: the key `o` of `$$restProps` after `mount`; `a` is left
    out of it and is a key of `$$props`. -/
example : ∃ i, (exec E []).inst = some i ∧ E.excluded true "o" = false ∧ "o" ∉ (i.views true).st.deleted ∧
    E.excluded true "a" = true ∧ E.excluded false "a" = false :=
  ⟨_, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `override_lasts`: an override of `o` through a change of another prop and a flush. -/
example : ∃ i, (exec E [.vset true "o" (.const (.str "x")), .write 0 (.num 5), .flush]).inst = some i ∧
    vget E (exec E [.vset true "o" (.const (.str "x")), .write 0 (.num 5), .flush]).vars i true "o" = .str "x" := by
  refine override_lasts (P := E) [.write 0 (.num 5), .flush]
    (st := step E (exec E []) (.vset true "o" (.const (.str "x")))) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨fun w hw => by cases hw; simp, fun op h => ?_⟩ (by simp) ⟨?_, ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel

/-- `statement_write`: after a new value of `o` the statement must run in the next flush. -/
example : ∃ i, (exec E [.write 3 (.num 4)]).inst = some i ∧ i.wlast ≠ some (i.views true).ver :=
  ⟨_, rfl, by decide +kernel⟩

/-- Accessor: the DOM shows the value when the setter has returned. -/
example : ∃ i, (step E (exec E []) (.iset "a" (.num 8))).inst = some i ∧
    nameVal E (step E (exec E []) (.iset "a" (.num 8))).vars i "a" = .num 8 := by
  obtain ⟨i, h1, h2, _⟩ := ((accessor wfE (by decide +kernel) propA).2 [] _ rfl).2 (.num 8)
  exact ⟨i, h1, (h2 (.inr (by simp))).1⟩

end SvelteLegacy.Pkg91AnnexBLegacy08.Examples
