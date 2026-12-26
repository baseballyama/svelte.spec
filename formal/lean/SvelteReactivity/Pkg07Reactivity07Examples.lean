/-
  Annex D.1, package 07-reactivity-07: a program that satisfies the hypotheses of the theorems of the package. The states are
  evaluated by the kernel (`decide +kernel`).
-/
import SvelteReactivity.Pkg07Reactivity07Eager

namespace SvelteReactivity.Pkg07Reactivity07.Examples

open SvelteReactivity SvelteReactivity.XM

/-- No derived. -/
def g : XGraph Int Nat Unit := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }

theorem g_acyclic : g.Acyclic := fun _ => trivial

def rd (i : Nat) (k : Int → UFn Int Nat) : UFn Int Nat := .read (.src i) (fun r => k (r.toOption.getD 0))

def pres : List (Nat × UFn Int Nat) :=
  [(1, rd 1 (fun _ => .ret .done)), (2, rd 0 (fun x => .write 1 x (.ret .done))), (3, rd 1 (fun _ => .ret .done))]
def test : BFn Int Nat := .read (.src 2) (fun r => .keys [if r.toOption.getD 0 = 0 then 1 else 0])
def branch (k : Nat) : Comp Int Nat := .mk [] [(k + 1, .src 1)] .nil 5 []
def items : Items Int Nat := .block 4 test branch .nil
def users : List (Nat × UFn Int Nat) :=
  [(7, rd 0 (fun x => .write 2 x (.effect false 8 (.ret .done) (.ret .done)))), (9, rd 2 (fun _ => .ret .done))]

/-- A component with the sources 0, 1, 2: `$effect.pre`s that read 1, copy 0 to 1, and read 1 (effects 1, 2, 3); an `{#if}` on 2
  (effect 4) with a text in each branch (effects 5 and 6); a text (7); `$effect`s that copy 0 to 2 and create an `$effect` (8), and
  that read 2 (9). -/
def comp : Comp Int Nat := .mk pres [(0, .src 0)] items 6 users

/-- The states after `mount`, after the first flush, after a write to 0, and at the start of the next flush. -/
def m0 : St Int Nat := mount g (toFn (compile comp)) (St.init (fun _ => 0))
def s0 : St Int Nat := flush g 12 m0
def s1 : St Int Nat := write g none 0 5 s0
def s : St Int Nat := { s1 with view := some s1.prev }

theorem m0_reach : Reach g (toFn (compile comp)) (fun _ => 0) 12 m0 := .mount
theorem s1_reach : Reach g (toFn (compile comp)) (fun _ => 0) 12 s1 := .step (.set 0 5) (.step .flush .mount)
theorem s_batch : Batch g (toFn (compile comp)) (fun _ => 0) 12 s := .first s1_reach (by decide +kernel)
theorem s_pi : PI g s := batch_pi g_acyclic s_batch
theorem s_fuel : (process g 12 s).stuck = false := by decide +kernel
/-- The next batch, which holds the writes of the user effects of the first. -/
theorem s_next : Batch g (toFn (compile comp)) (fun _ => 0) 12 (process g 12 s) := .next s_batch (by decide +kernel)
theorem s_fuel' : (process g 12 (process g 12 s)).stuck = false := by decide +kernel

/-- The state of the visit or turn number `k`. -/
def nth (L : List (Nat × St Int Nat)) (k : Nat) : St Int Nat := ((L[k]?).map (·.2)).getD s

theorem nth_split {e : Nat} : ∀ (L : List (Nat × St Int Nat)) (k : Nat), (L.map (·.1))[k]? = some e → ∃ l1 l2, L = l1 ++ (e, nth L k) :: l2
  | [], _, h => nomatch h
  | x :: L, 0, h => by
    have : x.1 = e := Option.some.inj h
    subst this; exact ⟨[], L, rfl⟩
  | x :: L, k + 1, h => by
    obtain ⟨l1, l2, h'⟩ := nth_split L k h
    refine ⟨x :: l1, l2, ?_⟩
    show x :: L = x :: (l1 ++ (e, nth L k) :: l2)
    rw [← h']

/-! ### The traversal -/

theorem s_starts : (openB s) ∈ starts g 12 12 (openB s) ∧ afterTrav g 12 s = (rtrav g 12 (openB s)).2 := by
  obtain ⟨_, _, _, _, _, _, sp⟩ := process_spec g_acyclic 12 s_pi
  obtain ⟨h1, _, _, ri⟩ := sp s_fuel
  have hl : (starts g 12 12 (openB s)).length = 1 := by decide +kernel
  have hh : ∀ (m : Nat) (x : St Int Nat), x.sched.isEmpty = false → ∃ l, starts g 12 (m + 1) x = x :: l := fun m x h => by
    unfold starts; rw [ite_eq_right (by rw [h]; decide)]; exact ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ := hh 11 (openB s) (by decide +kernel)
  rcases rounds_last g_acyclic 12 12 _ ri h1 with ⟨_, h, _⟩ | ⟨l, r, a, _, _, _, _, b⟩
  · rw [h] at hl; exact absurd hl (by decide)
  · have hl' : starts g 12 12 (openB s) = openB s :: l' := hl'
    rw [a] at hl hl'
    have : l = [] := by simpa using hl
    subst this
    have hr : r = openB s := (List.cons.inj hl').1
    subst hr
    exact ⟨by rw [a]; exact List.mem_singleton_self _, b⟩

/-- The visits: the branch 5, in which nothing is scheduled, is visited and not entered. -/
theorem tr_ids : (rtrace g 12 (openB s)).map (·.1) = [0, 1, 2, 3, 4, 5, 7, 8, 10, 9] := by decide +kernel

/-- The state in which the `$effect.pre` that writes 1 is visited. -/
def se : St Int Nat := nth (rtrace g 12 (openB s)) 2

theorem tr_se : ∃ l1 l2, rtrace g 12 (openB s) = l1 ++ (2, se) :: l2 := nth_split _ 2 (by rw [tr_ids]; rfl)

theorem se_mem : (2, se) ∈ rtrace g 12 (openB s) := by
  obtain ⟨l1, l2, h⟩ := tr_se
  rw [h]; exact List.mem_append_right _ List.mem_cons_self

theorem se_runs : Runs g 2 se := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The write reaches the `$effect.pre`s 1 and 3 and the text 6 in the branch. -/
theorem hits (v : Nat) (h : 0 < (se.effs v).deps.length) (h' : ((se.effs v).deps[0]'h).sig = .src 1) : Hits g 2 se v :=
  ⟨_, List.getElem_mem h, 1, h', by decide +kernel⟩

/-- `ancestors_first`, `later_same_traversal`: the `$effect.pre` 3 runs later in the traversal. -/
example : ∃ l1 l2, rtrace g 12 (openB s) = l1 ++ (2, se) :: l2 ∧ ((∃ sv, (3, sv) ∈ l2 ∧ Runs g 3 sv) ∨
    ((rtrav g 12 (openB s)).2.effs 3).dead = true ∨ Hid (rtrav g 12 (openB s)).2 3) := by
  obtain ⟨_, _, _, _, _, _, sp⟩ := process_spec g_acyclic 12 s_pi
  obtain ⟨_, _, _, ri⟩ := sp s_fuel
  have dk := (process_dk g_acyclic 12 s_pi (batch_dk g_acyclic s_batch)).1
  have w : WF se := (trace_stat g_acyclic (rtrav_go g_acyclic 12 ri.toRJ).1 se_mem).1
  refine later_same_traversal g_acyclic 12 ri dk (by decide +kernel) se_mem se_runs (v := 3) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel) (hits 3 (by decide +kernel) (by decide +kernel)) ?_ (fun b h1 h2 => ?_)
  · have h1 : (se.effs 2).path = [1] := by decide +kernel
    have h2 : (se.effs 3).path = [2] := by decide +kernel
    rw [h1, h2]; exact Or.inl (by decide)
  · have h1 := (mem_ancs w 3 (by decide +kernel) b).mpr h1
    have h2 : b ∉ 2 :: ancs se 2 := fun h => h2 ((mem_ancs w 2 (by decide +kernel) b).mp h)
    have e1 : 3 :: ancs se 3 = [3, 0] := by decide +kernel
    have e2 : 2 :: ancs se 2 = [2, 0] := by decide +kernel
    rw [e1] at h1; rw [e2] at h2
    have hb : b = 3 := by
      rcases List.mem_cons.mp h1 with h | h
      · exact h
      · exact absurd (List.mem_cons_of_mem _ h) h2
    subst hb
    intro h
    exact absurd h (by decide +kernel)

/-- `visited_not_again`, `visited_next_batch`: the `$effect.pre` 1, visited before, runs in the next batch. -/
example : ∃ r' ∈ starts g 12 12 (openB (process g 12 s)), ∃ sv, (1, sv) ∈ rtrace g 12 r' ∧ Runs g 1 sv := by
  obtain ⟨l1, l2, h⟩ := tr_se
  have rj := (openB_rj s_pi).1
  have hp : Prec (se.effs 1).path (se.effs 2).path := by
    have h1 : (se.effs 1).path = [0] := by decide +kernel
    have h2 : (se.effs 2).path = [1] := by decide +kernel
    rw [h1, h2]; exact Or.inl (by decide)
  rcases visited_next_batch g_acyclic 12 s_pi (batch_dk g_acyclic s_batch) s_fuel s_starts.1 s_starts.2 h se_runs (v := 1)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel) (hits 1 (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (visited_not_again g_acyclic 12 rj h (by decide +kernel) hp) with hd | ⟨_, _, _, _, hx⟩
  · exact absurd hd (by decide +kernel)
  · rcases hx s_fuel' with ⟨r', a, sv, b, _, c⟩ | hd
    · exact ⟨r', a, sv, b, c (by decide +kernel)⟩
    · exact absurd hd (by decide +kernel)

/-- `skips_clean`: nothing below the branch 5 is scheduled, so its text 6 is not visited. -/
example : ∀ x sx, (x, sx) ∈ rtrace g 12 (openB s) → ¬ (Anc sx 5 x ∧ 5 ≠ x) := by
  obtain ⟨_, _, _, _, _, _, sp⟩ := process_spec g_acyclic 12 s_pi
  obtain ⟨_, _, _, ri⟩ := sp s_fuel
  refine skips_clean g_acyclic 12 ri ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (fun e he _ _ h => ?_)
  have h1 := (mem_ancs ri.wf e (ri.lst e (Or.inl he)).1 5).mpr h.1
  have : ∀ e ∈ (openB s).sched, 5 ∉ e :: ancs (openB s) e := by decide +kernel
  exact this e he h1

/-! ### The user effects -/

theorem tu_ids : (uturns g 12 (collected g 12 s) (commitB g (afterTrav g 12 s))).map (·.1) = [8, 10, 9] := by decide +kernel

/-- The state in which the `$effect` 8 has its turn. -/
def su : St Int Nat := nth (uturns g 12 (collected g 12 s) (commitB g (afterTrav g 12 s))) 0

theorem su_mem : (8, su) ∈ uturns g 12 (collected g 12 s) (commitB g (afterTrav g 12 s)) := by
  obtain ⟨l1, l2, h⟩ := nth_split _ 0 (show _ = some 8 by rw [tu_ids]; rfl)
  have h : _ = l1 ++ (8, su) :: l2 := h
  rw [h]; exact List.mem_append_right _ List.mem_cons_self

/-- `invalidated_by_user`, `due_user`: the `$effect` 9 reads what 8 writes, and runs in the next batch. -/
example : NR 9 su (process g 12 s) ∧ ∃ l1 l2 x, collected g 12 (process g 12 s) = l1 ++ 9 :: l2 ∧ x = l1.foldl (userVisit g 12)
    (commitB g (afterTrav g 12 (process g 12 s))) ∧ ((x.effs 9).dead = true ∨ skipped x 9 = true ∨ URuns g 9 x) := by
  have hl : 0 < (su.effs 9).deps.length := by decide +kernel
  obtain ⟨a, _, b, c, d⟩ := invalidated_by_user g_acyclic 12 s_pi (batch_dk g_acyclic s_batch) su_mem (u := 9) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (List.getElem_mem hl) (j := 2) (by decide +kernel +revert) (by decide +kernel) (by decide +kernel)
  refine ⟨a, ?_⟩
  rcases due_user g_acyclic 12 (batch_pi g_acyclic s_next) s_fuel' b c (Or.inl d) with h | ⟨l1, l2, x, h1, _, h3, _, h5⟩
  · exact absurd h (by decide +kernel)
  · exact ⟨l1, l2, x, h1, h3, h5⟩

/-- `nested_user`: the `$effect` 11 that 8 creates waits for the next batch. -/
example : NR 11 su (process g 12 s) ∧ Due (process g 12 s) 11 := by
  obtain ⟨a, _, b, _⟩ := nested_user g_acyclic 12 s_pi su_mem (u := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨a, b⟩

/-- `eager_turn`: the `{#if}` 4 re-runs in the turn of 8. -/
example : ∃ sb, (4, sb) ∈ eturns g 12 (estart g 8 su) ∧ sb.dfr = some su.early := by
  obtain ⟨_, ui, lt, _⟩ := process_spec g_acyclic 12 s_pi
  obtain ⟨u, he, _⟩ := uturn_at g_acyclic 12 ui lt su_mem
  have hl : 0 < (su.effs 4).deps.length := by decide +kernel
  rcases eager_turn g_acyclic 12 u he ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (b := 4) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (List.getElem_mem hl) (j := 2) (by decide +kernel +revert) (by decide +kernel) with h | ⟨sb, h1, _, h2, _⟩
  · exact absurd h (by decide +kernel)
  · exact ⟨sb, h1, h2⟩

/-- `commit_view`: the next batch commits one action. -/
example : ∃ a : Act Int, (afterTrav g 12 (process g 12 s)).acts = [] ++ a :: [] := by
  have h : (afterTrav g 12 (process g 12 s)).acts.length = 1 := by decide +kernel
  match hq : (afterTrav g 12 (process g 12 s)).acts, h with
  | [a], _ => exact ⟨a, rfl⟩

/-! ### After `mount` -/

/-- `mounted_user`, `waits_write`, `user_sees_dom`. -/
example : Ev.run 8 ∉ m0.log ∧ Due (write g none 0 5 m0) 8 := by
  obtain ⟨a, b, c, d⟩ := mounted_user g_acyclic (toFn (compile comp)) (fun _ => (0 : Int)) (u := 8) (by decide +kernel) (by decide +kernel)
  exact ⟨a, (waits_write g_acyclic m0_reach 0 5 c d b).1⟩

/-- The function of the root is that of the component. -/
theorem root_fn : (m0.effs 0).fn = toFn ([] ++ (compile comp ++ [])) := by
  obtain ⟨_, h⟩ := mount_go g_acyclic (toFn (compile comp)) (fun _ => (0 : Int))
  refine (h.1.stat 0 Nat.one_pos).fn.trans ?_
  rw [begin_self]
  rw [List.nil_append, List.append_nil]
  exact congrArg ER.fn (fset_same (St.init (V := Int) (X := Nat) (fun _ => 0)).effs 0 _)

/-- `eager_select`, for the `{#if}` 4 of the component. -/
example : ∃ ks, (⟨4, ks, fun _ => none⟩ : Act Int) ∈ (rerun g 4 { m0 with dfr := some (fun _ => none) }).acts := by
  obtain ⟨i, _⟩ := reach_pi g_acyclic m0_reach
  have b := reach_blt g_acyclic m0_reach 0 (by decide +kernel) (by decide +kernel) _ root_fn 4 (by decide +kernel) (by decide +kernel)
  have hk : (m0.effs 4).key = 3 := by decide +kernel
  rw [hk] at b
  have hb : (Kd.block, 4, test.toFn (fun k => toFn (compile (branch k)))) = ((m0.effs 4).kind, (m0.effs 4).nm, (m0.effs 4).fn) := Option.some.inj b
  have hf : (m0.effs 4).fn = test.toFn (fun k => toFn (compile (branch k))) := ((Prod.mk.inj (Prod.mk.inj hb).2).2).symm
  obtain ⟨ks, h, _⟩ := eager_select g_acyclic (s := { m0 with dfr := some (fun _ => none) }) (dfr_ok i.wf (fun _ _ h => by rw [i.eag] at h; exact nomatch h) _).1
    (b := 4) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) rfl hf
  exact ⟨ks, h⟩

/-- `children_first`: the text 6 in the `{#if}` comes before the `$effect` 8. -/
example : Prec (m0.effs 6).path (m0.effs 8).path := by
  obtain ⟨i, _⟩ := reach_pi g_acyclic m0_reach
  have ha : Anc m0 4 6 := .step (p := 5) (by decide +kernel) (.step (p := 4) (by decide +kernel) .refl)
  exact (children_first i.wf (reach_blt g_acyclic m0_reach) (o := 0) (by decide +kernel) (by decide +kernel) (A := []) (B := []) root_fn (c := 4) (u := 8) (x := 6)
    (j := 0) (k := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) ha).1

/-- The state after a write between `mount` and the flush. -/
def r : St Int Nat := { write g none 0 5 m0 with view := some (write g none 0 5 m0).prev }

theorem r_batch : Batch g (toFn (compile comp)) (fun _ => 0) 12 r := .first (.step (.set 0 5) .mount) (by decide +kernel)

/-- The state in which the `$effect.pre` 2 is visited then. -/
def sr : St Int Nat := nth (rtrace g 12 (openB r)) 2

/-- `pre_sees_old`: the `$effect.pre` 2 of the component. -/
example : ∃ se, (2, se) ∈ rtrace g 12 (openB r) ∧ ∀ m, txt se 0 m = txt r 0 m := by
  obtain ⟨l1, l2, hs⟩ := nth_split (rtrace g 12 (openB r)) 2 (show _ = some 2 by decide +kernel)
  have rj := (openB_rj (batch_pi g_acyclic r_batch)).1
  have hd := (batch_blt g_acyclic r_batch).of (t := openB r) rfl (fun v _ => (openB_same r v).1.toSameS)
  have hf : ((openB r).effs 0).fn = toFn ([] ++ (compile comp ++ [])) := by
    obtain ⟨i, _⟩ := reach_pi g_acyclic m0_reach
    have h2 := (soft_write (g := g) (E := fun _ => False) none 0 5 m0 i.wf (fun _ h => nomatch h)).same 0
    exact (openB_same r 0).1.fn.trans (h2.fn.trans root_fn)
  have hk : (sr.effs 2).key < (effOps ([] : List (TOp Int Nat))).length + pres.length := by decide +kernel
  have hp : (sr.effs 2).parent = some 0 := by decide +kernel
  have hs : rtrace g 12 (openB r) = l1 ++ (2, sr) :: l2 := hs
  refine ⟨sr, by rw [hs]; exact List.mem_append_right _ List.mem_cons_self, fun m => ?_⟩
  have h := pre_sees_old g_acyclic 12 rj hd (o := 0) (by decide +kernel) (by decide +kernel) (A := []) (B := []) hf hs hp hk
  have h0 : ∀ q ∈ effOps ([] : List (TOp Int Nat)), q.2.2.Quiet m := fun _ h => nomatch h
  have e : (openB r).els = r.els := by unfold openB; rfl
  exact (h.1 m h0).trans (txt_of e 0 m)

end SvelteReactivity.Pkg07Reactivity07.Examples
