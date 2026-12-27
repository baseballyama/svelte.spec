/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): concrete programs that satisfy the hypotheses of the
  theorems of `Pkg91AnnexBLegacy16Reqs` and `Pkg91AnnexBLegacy16Props`. Each example applies the theorem, so none of them is vacuous.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy16Props
import SvelteLegacy.Pkg91AnnexBLegacy13Examples

namespace SvelteLegacy.Pkg91AnnexBLegacy16.Examples

open Pkg91AnnexBLegacy07 (Val)
open Pkg91AnnexBLegacy13

/-- The program of `Pkg91AnnexBLegacy13.Examples`. -/
def prog : Prog := ⟨Pkg91AnnexBLegacy13.Examples.prog, []⟩

theorem prog_wf : prog.Wf := Pkg91AnnexBLegacy13.Examples.prog_wf

/-- The state of `Pkg91AnnexBLegacy13.Examples.prog` after `mount` and its flush. -/
def st1 : Pkg91AnnexBLegacy16.St := flush prog 5 (Pkg91AnnexBLegacy16.mounted prog)

theorem st1_exec : Exec prog false st1 := exec_flush 5 .mounted
theorem st1_settled : Pkg91AnnexBLegacy16.pending prog st1 = false := by decide +kernel

/-- The entry of a list of callbacks. -/
def entry (p : Prog) (i : Nat) (k : Which) : Nat :=
  ((p.entries .client).findIdx? fun l => decide (l.i = i ∧ l.role = k.role)).getD 0

theorem at_entry (p : Prog) (i : Nat) (k : Which)
    (h : (lab p (entry p i k)).map (fun l => (l.i, l.role)) = some (i, k.role)) : At p (entry p i k) i k.role := by
  cases hl : lab p (entry p i k) with
  | none => rw [hl] at h; cases h
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨l, hl, h.1, h.2⟩

theorem before0 : At prog (entry prog 0 .before) 0 Which.before.role := at_entry _ _ _ (by decide +kernel)
theorem after1 : At prog (entry prog 1 .after) 1 Which.after.role := at_entry _ _ _ (by decide +kernel)
theorem after2 : At prog (entry prog 2 .after) 2 Which.after.role := at_entry _ _ _ (by decide +kernel)
theorem before2 : At prog (entry prog 2 .before) 2 Which.before.role := at_entry _ _ _ (by decide +kernel)

/-- Legacy state: `x = x + 1` runs the callbacks of the component. -/
example : Called prog 0 .before st1 (flush prog 5 (Pkg91AnnexBLegacy16.event prog (.call 0 0) st1)) :=
  change_calls prog_wf st1_exec before0 (s := .var 0 "x") (by decide +kernel) (plain_of (by simp) (by simp) (by simp))
    (by decide +kernel) 4

/-- The variable of the parent in an attribute of a component that is not immutable. -/
example : Called prog 1 .after st1 (flush prog 5 (Pkg91AnnexBLegacy16.event prog (.call 0 3) st1)) :=
  change_calls prog_wf st1_exec after1 (s := .var 0 "o") (by decide +kernel) (plain_of (by simp) (by simp) (by simp))
    (by decide +kernel) 4

/-- The immutable child: another object as its prop runs its callbacks. -/
example : Called prog 2 .after st1 (flush prog 5 (Pkg91AnnexBLegacy16.event prog (.call 0 3) st1)) :=
  immutable_change_calls prog_wf st1_exec st1_settled after2 (by decide) (by decide) _ _ (by decide +kernel) (by decide +kernel)

/-- `called_or_same`: a mutation of the object leaves the recorded signals of the immutable child as they are. -/
example : ¬ Ran (entry prog 2 .after) st1 (flush prog 5 (Pkg91AnnexBLegacy16.event prog (.call 0 2) st1)) := by
  rintro ⟨T, h1, x, h2, h3⟩
  have h : ((flush prog 5 (Pkg91AnnexBLegacy16.event prog (.call 0 2) st1)).hist.map Prod.fst).count (entry prog 2 .after) =
      (st1.hist.map Prod.fst).count (entry prog 2 .after) := by decide +kernel
  rw [h1, List.map_append, List.count_append] at h
  have := List.count_pos_iff.mpr (List.mem_map.mpr ⟨x, h2, h3⟩)
  omega

example := called_or_same prog_wf st1_exec st1_settled after2 (by decide) (.call 0 2) 5 (by decide +kernel)

/-- The hypotheses of `immutable_previous` and `immutable_changed_iff`: the list of the immutable child has run. -/
example : ∃ env, lastOf prog 2 st1.hist = some env := by
  obtain ⟨l, hl, _, hr, _⟩ := at_lab after2
  obtain ⟨v, hv⟩ := settled_ran prog_wf st1_exec st1_settled hl (list_active hr)
  obtain ⟨env, h, _⟩ := immutable_previous prog_wf st1_exec after2 (by decide) hv
  exact ⟨env, h⟩

/-- The hypotheses of `immutable_runs_iff`: no prop is NaN. -/
example : ∃ env, lastRun (entry prog 2 .after) st1.hist = some env ∧ ∀ x ∈ props prog 2 env, x ≠ .nan := by
  obtain ⟨env, h1, h2⟩ := immutable_settled prog_wf st1_exec st1_settled after2 (by decide) (by decide)
  refine ⟨env, h1, ?_⟩
  rw [← h2]
  decide +kernel

/-- `<script>let x = 1;</script>` with the functions `x = 2` and `x = 1`. -/
def ownParent : Comp :=
  { immutable := false, props := [], script := [.letD "x" (.expr (.lit (.num 1)))], stmts := [], texts := [],
    handlers := [[.set "x" (.lit (.num 2))], [.set "x" (.lit (.num 1))]] }

/-- `<script>export let p; afterUpdate(..);</script>{p}` with the function `p = 7`. -/
def ownChild (immutable : Bool) : Comp :=
  { immutable := immutable, props := ["p"], script := [.after ⟨["p"], []⟩], stmts := [], texts := [.expr (.var "p")],
    handlers := [[.set "p" (.lit (.num 7))]] }

/-- The parent has `<Child p={x} />`; the child has one list. -/
def own (immutable : Bool) : Prog :=
  { insts := [⟨ownParent, []⟩, ⟨ownChild immutable, [("p", .var "x")]⟩],
    tree := .node 0 (.node 1 .nil .nil) .nil, objs := [], stores := [] }

theorem own_wf (b : Bool) : (own b).Wf := by
  cases b <;> exact ⟨by unfold Pkg91AnnexBLegacy13.Prog.Distinct; decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def own1 (b : Bool) : Pkg91AnnexBLegacy16.St := flush (own b) 5 (Pkg91AnnexBLegacy16.mounted (own b))

theorem own1_exec (b : Bool) : Exec (own b) false (own1 b) := exec_flush 5 .mounted
theorem own1_settled (b : Bool) : Pkg91AnnexBLegacy16.pending (own b) (own1 b) = false := by cases b <;> decide +kernel
theorem own_at (b : Bool) : At (own b) (entry (own b) 1 .after) 1 Which.after.role :=
  at_entry _ _ _ (by cases b <;> decide +kernel)

/-- An assignment of a component to its own prop. -/
example : Called (own false) 1 .after (own1 false)
    (flush (own false) 5 (Pkg91AnnexBLegacy16.event (own false) (.call 1 0) (own1 false))) :=
  own_prop_calls (own_wf false) (own1_exec false) (own1_settled false) (own_at false) rfl (x := "p") (by decide)
    (by decide +kernel)
    (a := .lit (.num 7)) (by decide) (by decide +kernel) 4

example : Called (own true) 1 .after (own1 true)
    (flush (own true) 5 (Pkg91AnnexBLegacy16.event (own true) (.call 1 0) (own1 true))) :=
  immutable_change_calls (own_wf true) (own1_exec true) (own1_settled true) (own_at true) rfl (by decide) _ _
    (by decide +kernel) (by decide +kernel)

/-- The hypothesis of `immutable_single`: the component has one list. -/
example : ∀ j, mine (own true) 1 j = true → j = entry (own true) 1 .after := by
  intro j hj
  by_cases h : j < size (own true)
  · have : ∀ j < size (own true), mine (own true) 1 j = true → j = entry (own true) 1 .after := by decide +kernel
    exact this j h hj
  · have : lab (own true) j = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
    simp [mine, this] at hj

/-- The parent changes the prop and changes it back before the flush: the list of the immutable child is marked
    and does not run (the clause: only when a prop is not the same as at the previous run); that of the child that is
    not immutable runs. -/
def back (b : Bool) : Pkg91AnnexBLegacy16.St :=
  Pkg91AnnexBLegacy16.event (own b) (.call 0 1) (Pkg91AnnexBLegacy16.event (own b) (.call 0 0) (own1 b))

example : (back true).mark (entry (own true) 1 .after) = true ∧
    (flush (own true) 5 (back true)).hist.length = (own1 true).hist.length ∧
    (flush (own false) 5 (back false)).hist.length = (own1 false).hist.length + 1 := by decide +kernel

/-- `own` with `<Child bind:p={x} />`, for a parent that has a list too. -/
def boundParent : Comp := { ownParent with script := ownParent.script ++ [.after ⟨["x"], []⟩] }

def boundProg (immutable : Bool) : Prog :=
  { insts := [⟨boundParent, []⟩, ⟨ownChild immutable, [("p", .var "x")]⟩],
    tree := .node 0 (.node 1 .nil .nil) .nil, objs := [], stores := [], binds := [(1, "p")] }

theorem bound_wf (b : Bool) : (boundProg b).Wf := by
  cases b <;> exact ⟨by unfold Pkg91AnnexBLegacy13.Prog.Distinct; decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The bound prop is the variable of the parent, which the binding makes legacy state. -/
example (b : Bool) : src (boundProg b) 1 "p" = .var 0 "x" := by cases b <;> decide +kernel

def bound1 (b : Bool) : Pkg91AnnexBLegacy16.St := flush (boundProg b) 5 (Pkg91AnnexBLegacy16.mounted (boundProg b))

theorem bound1_exec (b : Bool) : Exec (boundProg b) false (bound1 b) := exec_flush 5 .mounted
theorem bound1_settled (b : Bool) : Pkg91AnnexBLegacy16.pending (boundProg b) (bound1 b) = false := by cases b <;> decide +kernel
theorem bound_at (b : Bool) (i : Nat) (hi : i = 0 ∨ i = 1) : At (boundProg b) (entry (boundProg b) i .after) i Which.after.role := by
  rcases hi with rfl | rfl <;> exact at_entry _ _ _ (by cases b <;> decide +kernel)

/-- The derived of a bound prop is not among the update signals of the child; the variable of the parent is. -/
example : Src.prop 1 "p" ∉ (bound1 false).deps (entry (boundProg false) 1 .after) ∧
    Src.var 0 "x" ∈ (bound1 false).deps (entry (boundProg false) 1 .after) := by decide +kernel

/-- `p = 7` in the child: the lists of the parent and of the child run. -/
example : Called (boundProg false) 0 .after (bound1 false)
    (flush (boundProg false) 5 (Pkg91AnnexBLegacy16.event (boundProg false) (.call 1 0) (bound1 false))) :=
  change_calls (bound_wf false) (bound1_exec false) (bound_at false 0 (Or.inl rfl)) (s := .var 0 "x") (by decide +kernel)
    (plain_of (by simp) (by simp) (by simp)) (by decide +kernel) 4

example : Called (boundProg false) 1 .after (bound1 false)
    (flush (boundProg false) 5 (Pkg91AnnexBLegacy16.event (boundProg false) (.call 1 0) (bound1 false))) :=
  change_calls (bound_wf false) (bound1_exec false) (bound_at false 1 (Or.inr rfl)) (s := .var 0 "x") (by decide +kernel)
    (plain_of (by simp) (by simp) (by simp)) (by decide +kernel) 4

example : Called (boundProg true) 1 .after (bound1 true)
    (flush (boundProg true) 5 (Pkg91AnnexBLegacy16.event (boundProg true) (.call 1 0) (bound1 true))) :=
  immutable_change_calls (bound_wf true) (bound1_exec true) (bound1_settled true) (bound_at true 1 (Or.inr rfl)) rfl (by decide) _ _
    (by decide +kernel) (by decide +kernel)

/-- `write_marks`: `x` is a location that the version of the props depends on, through the value of the prop. -/
example : Src.var 0 "x" ∈ clos (own true) (own1 true).mem.der ((own1 true).deps (entry (own true) 1 .after)) := by
  decide +kernel

/-- `import { o } from ..`, a list that reads it, and the function `o.k = 1`. -/
def importer : Comp :=
  { immutable := false, props := [],
    script := [.imp "o" 0, .before ⟨["o"], []⟩],
    stmts := [], texts := [],
    handlers := [[.mut "o" "k" (.lit (.num 1))]] }

def imports : Prog :=
  { insts := [⟨importer, []⟩], tree := .node 0 .nil .nil, objs := [⟨false, [("k", .num 1)]⟩], stores := [] }

theorem imports_wf : imports.Wf :=
  ⟨by unfold Pkg91AnnexBLegacy13.Prog.Distinct; decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `signals_imports`: a mutated import. -/
example (env : E) : Src.var 0 "o" ∉ signals imports ⟨none, 0, .before⟩ env :=
  signals_imports (l := ⟨none, 0, .before⟩) imports_wf (by decide +kernel) (by decide +kernel)

/-- `own` with a child that does not assign its prop. -/
def pass : Prog :=
  { insts := [⟨ownParent, []⟩, ⟨{ ownChild true with handlers := [] }, [("p", .var "x")]⟩],
    tree := .node 0 (.node 1 .nil .nil) .nil, objs := [], stores := [] }

theorem pass_wf : pass.Wf :=
  ⟨by unfold Pkg91AnnexBLegacy13.Prog.Distinct; decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def pass1 : Pkg91AnnexBLegacy16.St := flush pass 5 (Pkg91AnnexBLegacy16.mounted pass)

theorem pass_attr : AttrOf pass 1 "p" 0 (.var "x") ⟨some 0, 1, .prop 0⟩ 0 :=
  ⟨by decide +kernel, rfl, rfl, ⟨.var "x", by decide⟩, by decide⟩

theorem pass_unassigned : Unassigned pass 1 "p" := by
  rintro (_ | _ | j) y h
  · simp [Pkg91AnnexBLegacy13.Prog.comp, pass, ownParent, Comp.updated, Comp.fnStmts, Stmt.assigns, Stmt.mutates, Item.cb?] at h
    subst h
    decide +kernel
  · simp [Pkg91AnnexBLegacy13.Prog.comp, pass, ownChild, Comp.updated, Comp.fnStmts, Item.cb?] at h
  · have : pass.comp (j + 2) = default := rfl
    rw [this] at h; cases h

/-- `immutable_attr_calls`: the parent passes another value. -/
example : Called pass 1 .after pass1 (flush pass 5 (Pkg91AnnexBLegacy16.event pass (.call 0 0) pass1)) :=
  immutable_attr_calls pass_wf pass_attr pass_unassigned ⟨rfl, by decide +kernel⟩ (exec_flush 5 .mounted) (by decide +kernel)
    (at_entry pass 1 .after (by decide +kernel)) rfl (by decide) _ _ (by decide +kernel) (by decide +kernel)

/-- Three state proxies, `o0.a = o1`, `o1.a = o2` and `o2.a = o0`, and a component with `o0` as its prop. -/
def cyc : Prog :=
  { insts := [⟨{ ownParent with script := [.imp "x" 0], handlers := [] }, []⟩,
      ⟨{ ownChild false with handlers := [] }, [("p", .var "x")]⟩],
    tree := .node 0 (.node 1 .nil .nil) .nil,
    objs := [⟨true, [("a", .obj 1)]⟩, ⟨true, [("a", .obj 2)]⟩, ⟨true, [("a", .obj 0), ("k", .num 1)]⟩], stores := [] }

theorem cyc_wf : cyc.Wf :=
  ⟨by unfold Pkg91AnnexBLegacy13.Prog.Distinct; decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def cyc1 : Pkg91AnnexBLegacy16.St := flush cyc 5 (Pkg91AnnexBLegacy16.mounted cyc)

theorem cyc1_exec : Exec cyc false cyc1 := exec_flush 5 .mounted

/-- `nested_calls`: `o2.k` is reachable from the prop. -/
example : Called cyc 1 .after cyc1
    (flush cyc 5 (Pkg91AnnexBLegacy16.event cyc (.ext [.setField 2 "k" (.lit (.num 5))]) cyc1)) := by
  obtain ⟨l, env, h1, h2, h3, h4⟩ := nested_calls cyc_wf cyc1_exec (by decide +kernel)
    (at_entry cyc 1 .after (by decide +kernel)) rfl
  have hl : l = ⟨some 0, 1, .after⟩ := by
    have : lab cyc (entry cyc 1 .after) = some ⟨some 0, 1, .after⟩ := by decide +kernel
    rw [this] at h1; exact (Option.some.inj h1).symm
  subst hl
  have hget : ∀ (P : E → Prop) [DecidablePred P],
      ((lastRun (entry cyc 1 .after) cyc1.hist).map fun env => decide (P env)) = some true → P env := by
    intro P _ h
    rw [h3] at h
    simpa using h
  exact h4 (0, .var "x") (by decide) 0 (hget (fun env => evalE cyc 0 env (.var "x") = .obj 0) (by decide +kernel)) (by decide)
    2 "k" (.prop (r' := 1) "a" (by decide) (hget (fun env => valOf env (.field 0 "a") = .obj 1) (by decide +kernel))
      (.prop (r' := 2) "a" (by decide) (hget (fun env => valOf env (.field 1 "a") = .obj 2) (by decide +kernel)) (.here 2)))
    (by decide) _ (by decide +kernel) 4

end SvelteLegacy.Pkg91AnnexBLegacy16.Examples
