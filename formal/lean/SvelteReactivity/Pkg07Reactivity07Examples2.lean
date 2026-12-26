/-
  Annex D.1, package 07-reactivity-07: programs that satisfy the hypotheses of `block_new_first`, `component_updates` and
  `deselected_stays` (sec-traverseeffecttree, sec-runeagerblocks). The states are evaluated by the kernel (`decide +kernel`).
-/
import SvelteReactivity.Pkg07Reactivity07Examples
import SvelteReactivity.Pkg07Reactivity07Later
import SvelteReactivity.Pkg07Reactivity07Deselect

namespace SvelteReactivity.Pkg07Reactivity07.Examples

open SvelteReactivity SvelteReactivity.XM

deriving instance DecidableEq for Ev

/-! ### The order of new user effects -/

/-- An `{#each}` whose items 0 and 1 are there if the sources 0 and 1 are not 0; the item k has an `$effect` that reads 2. -/
def test2 : BFn Int Nat := .read (.src 0) (fun a => .read (.src 1) (fun b =>
  .keys ((if a.toOption.getD 0 = 0 then [] else [0]) ++ (if b.toOption.getD 0 = 0 then [] else [1]))))
def comp2 : Comp Int Nat := .mk [] [] (.block 4 test2 (fun k => .mk [] [] .nil 0 [(k + 1, rd 2 (fun _ => .ret .done))]) .nil) 0 []

/-- The program, with the source 0 not 0: the item 0 is there. After the first flush, 1 and 2 are written: the item 1 is added. -/
def vals2 : Nat → Int := fun i => if i = 0 then 1 else 0
def p1 : St Int Nat := write g none 2 9 (write g none 1 1 (flush g 12 (mount g (toFn (compile comp2)) (St.init vals2))))
def p : St Int Nat := { p1 with view := some p1.prev }

theorem p_batch : Batch g (toFn (compile comp2)) vals2 12 p :=
  .first (.step (.set 2 9) (.step (.set 1 1) (.step .flush .mount))) (by decide +kernel)
theorem p_fuel : (process g 12 p).stuck = false := by decide +kernel

theorem starts_one {s : St Int Nat} (h : (starts g 12 12 (openB s)).length = 1) (hn : (openB s).sched.isEmpty = false) :
    starts g 12 12 (openB s) = [] ++ [openB s] := by
  have hh : ∃ l, starts g 12 12 (openB s) = openB s :: l := by
    unfold starts; rw [ite_eq_right (by rw [hn]; decide)]; exact ⟨_, rfl⟩
  obtain ⟨l, hh⟩ := hh
  rw [hh] at h ⊢
  cases l with
  | nil => rfl
  | cons _ _ => simp at h

/-- The state in which the traversal visits the block effect 1. -/
def pb : St Int Nat := nth (rtrace g 12 (openB p)) 1

/-- `block_new_first`: the `$effect` 5 of the new item is collected before the `$effect` 3 of the old one, which is before it
  in the tree. -/
example : (∃ m1 m2, collected g 12 p = m1 ++ m2 ∧ 5 ∈ m1 ∧ 5 ∉ m2 ∧ 3 ∈ m2 ∧ 3 ∉ m1) ∧
    Prec ((afterTrav g 12 p).effs 3).path ((afterTrav g 12 p).effs 5).path := by
  obtain ⟨l1, l2, h⟩ := nth_split (rtrace g 12 (openB p)) 1 (show _ = some 1 by decide +kernel)
  refine ⟨block_new_first g_acyclic 12 (batch_pi g_acyclic p_batch) p_fuel (l := []) (starts_one (by decide +kernel) (by decide +kernel)) (b := 1) (sb := pb) ?_
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (u := 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (w := 3) (by decide +kernel) (by decide +kernel) ?_ (by decide), ?_⟩
  · rw [h]; exact List.mem_append_right _ List.mem_cons_self
  · exact .step (p := 2) (by decide +kernel) (.step (p := 1) (by decide +kernel) .refl)
  · have h1 : ((afterTrav g 12 p).effs 3).path = [0, 0, 0] := by decide +kernel
    have h2 : ((afterTrav g 12 p).effs 5).path = [0, 1, 0] := by decide +kernel
    rw [h1, h2]; exact Or.inr ⟨rfl, Or.inl (by decide)⟩

/-! ### The texts -/

theorem rr_ids : ((rtrace g 12 (openB r)).map (·.1))[6]? = some 7 := by decide +kernel

/-- The state in which the traversal visits the template effect 7 of the component. -/
def st7 : St Int Nat := nth (rtrace g 12 (openB r)) 6

/-- `component_updates`: when the user effects run, the text 0 of the component is 5, the value written to the source 0. -/
example : ∀ x ∈ txt (rtrav g 12 (openB r)).2 0 0, x = 5 := by
  obtain ⟨l1, l2, h⟩ := nth_split (rtrace g 12 (openB r)) 6 rr_ids
  have hm : (7, st7) ∈ rtrace g 12 (openB r) := by
    have h : rtrace g 12 (openB r) = l1 ++ (7, st7) :: l2 := h
    rw [h]; exact List.mem_append_right _ List.mem_cons_self
  have rj := (openB_rj (batch_pi g_acyclic r_batch)).1
  have hd := (batch_blt g_acyclic r_batch).of (t := openB r) rfl (fun v _ => (openB_same r v).1.toSameS)
  have hf : ((openB r).effs 0).fn = toFn ([] ++ (compile comp ++ [])) := by
    obtain ⟨i, _⟩ := reach_pi g_acyclic m0_reach
    have h2 := (soft_write (g := g) (E := fun _ => False) none 0 5 m0 i.wf (fun _ h => nomatch h)).same 0
    exact (openB_same r 0).1.fn.trans (h2.fn.trans root_fn)
  obtain ⟨d, _, h1, h2⟩ := component_updates g_acyclic 12 rj hd (o := 0) (by decide +kernel) (by decide +kernel) (A := []) (B := []) hf hm
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide)
    (p := (0, .src 0)) (List.mem_singleton_self _) (by decide) (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hv : (XM.get g (.src 0) d).2 = .ok (d.sval 0) := rfl
  rw [show d.sval 0 = 5 by rw [h1]; decide +kernel] at hv
  exact (h2 5 hv).2

/-! ### A deselected branch -/

theorem et_ids : ((eturns g 12 (estart g 8 su)).map (·.1))[0]? = some 4 := by decide +kernel

/-- The state in which the `{#if}` 4 re-runs in the turn of the `$effect` 8, the state after that, and the state after the
  traversals of the next batch. -/
def sb : St Int Nat := nth (eturns g 12 (estart g 8 su)) 0
def T : St Int Nat := eagerRun g sb 4
def F : St Int Nat := afterTrav g 12 (process g 12 s)

/-- `deselected_stays`: the text 6 in the branch 5, which the re-run deselects, does not run any more, and the next batch destroys
  it. -/
example : NR 6 T (commitB g F) ∧ (F.effs 5).shown = true ∧ ((commitB g F).effs 6).dead = true := by
  obtain ⟨l1, l2, h⟩ := nth_split (eturns g 12 (estart g 8 su)) 0 et_ids
  have hb : (4, sb) ∈ eturns g 12 (estart g 8 su) := by
    have h : eturns g 12 (estart g 8 su) = l1 ++ (4, sb) :: l2 := h
    rw [h]; exact List.mem_append_right _ List.mem_cons_self
  have hnb : NR 4 T F := ⟨F.log.drop T.log.length, by decide +kernel, by decide +kernel⟩
  obtain ⟨a, b, _, c⟩ := deselected_stays g_acyclic 12 s_pi s_fuel su_mem ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ hb (c := 5) (u := 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (.step (p := 5) (by decide +kernel) .refl) hnb
  exact ⟨a, b.trans (by decide +kernel), c⟩

end SvelteReactivity.Pkg07Reactivity07.Examples
