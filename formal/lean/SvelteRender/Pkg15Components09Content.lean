/-
  Annex D.6 (SvelteRender), package 15-components-09: the nodes that `mount` puts into its target are those of the
  template, in document order.
-/
import SvelteRender.Pkg15Components09Steps

namespace SvelteRender.Pkg15Components09

open SvelteRender.Comp (Path)
open SvelteRender.Pkg15Components08 (Op Stmt Tmpl Eff Sub Blk World Ev St Made Env Decl Dir What instE instL runScript runOps)

/-- The instances and elements among child nodes, by their places and what they are, in order.
    See sec-instantiatefragment. -/
def shown (M : List Made) (L : List Nd) : List (Path × What) :=
  L.filterMap fun
    | .own _ n => (M[n]?).map fun m => (m.path, m.what)
    | _ => none

/-- The numbers of the nodes of instances among child nodes. See sec-instantiatefragment. -/
def nums (L : List Nd) : List Nat :=
  L.filterMap fun
    | .own _ n => some n
    | _ => none

theorem nums_append (a b : List Nd) : nums (a ++ b) = nums a ++ nums b := List.filterMap_append ..

theorem shown_nums (M : List Made) : ∀ L : List Nd, shown M L = (nums L).filterMap fun n => (M[n]?).map fun m => (m.path, m.what)
  | [] => rfl
  | y :: L => by
    have ih := shown_nums M L
    unfold shown nums at *
    cases y <;> simp only [List.filterMap_cons] <;> simp only [ih]

theorem filterMap_range' (g : Made → Path × What) : ∀ (M N : List Made),
    (List.range' N.length M.length).filterMap (fun n => ((N ++ M)[n]?).map g) = M.map g
  | [], _ => rfl
  | m :: M, N => by
    have ih := filterMap_range' g M (N ++ [m])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at ih
    rw [List.length_cons, List.range'_succ, List.filterMap_cons]
    simp [ih]

theorem shown_all (M : List Made) {L : List Nd} (h : nums L = List.range M.length) :
    shown M L = M.map fun m => (m.path, m.what) := by
  have := filterMap_range' (fun m => (m.path, m.what)) M []
  rw [shown_nums, h, List.range_eq_range']
  simpa using this

/-- How many entries of `slots` are `b`. See sec-instantiatefragment. -/
abbrev cnt (b : Bool) (s : List Bool) : Nat := s.count b

theorem weave_append : ∀ (s1 : List Bool) {s2 : List Bool} {n1 n2 : List Nd} {b1 b2 : List (List Nd)},
    n1.length = cnt true s1 → b1.length = cnt false s1 → weave (s1 ++ s2) (n1 ++ n2) (b1 ++ b2) = weave s1 n1 b1 ++ weave s2 n2 b2
  | [], s2, n1, n2, b1, b2, h1, h2 => by
    have h1 : n1 = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
    have h2 : b1 = [] := List.eq_nil_of_length_eq_zero (by simpa using h2)
    subst h1; subst h2; simp [weave]
  | true :: s1, s2, n1, n2, b1, b2, h1, h2 => by
    cases n1 with
    | nil => simp at h1
    | cons n n1 =>
      have := weave_append s1 (s2 := s2) (n1 := n1) (n2 := n2) (b1 := b1) (b2 := b2) (by simpa using h1) (by simpa using h2)
      simp only [List.cons_append, weave, this]
  | false :: s1, s2, n1, n2, b1, b2, h1, h2 => by
    cases b1 with
    | nil => simp at h2
    | cons b b1 =>
      have := weave_append s1 (s2 := s2) (n1 := n1) (n2 := n2) (b1 := b1) (b2 := b2) (by simpa using h1) (by simpa using h2)
      simp only [List.cons_append, weave, this, List.append_assoc]

theorem layBlocks_append (k : Nat) : ∀ a b : List Eff, layBlocks k (a ++ b) = layBlocks k a ++ layBlocks k b
  | [], _ => rfl
  | .user _ :: a, b => by simp only [List.cons_append, layBlocks, layBlocks_append k a b]
  | .block .. :: a, b => by simp only [List.cons_append, layBlocks, layBlocks_append k a b]

theorem layBlocks_users (k : Nat) : ∀ es : List Eff, (∀ e ∈ es, ∃ u, e = .user u) → layBlocks k es = []
  | [], _ => rfl
  | e :: es, h => by
    obtain ⟨u, rfl⟩ := h e (List.mem_cons_self ..)
    simp only [layBlocks, layBlocks_users k es fun e he => h e (List.mem_cons_of_mem _ he)]

theorem runOps_made (e : Env) : ∀ (ops : List Op) (s : St), (runOps e ops s).made = s.made
  | [], _ => rfl
  | o :: ops, s => by
    have h1 : (Pkg15Components08.runOp e s o).made = s.made := by
      cases o <;> simp only [Pkg15Components08.runOp, Pkg15Components08.write] <;> repeat' split
      all_goals rfl
    have := runOps_made e ops (Pkg15Components08.runOp e s o)
    simp only [runOps, List.foldl_cons] at this ⊢
    rw [this, h1]

theorem runScript_made (ps : List Nat) : ∀ (ss : List Stmt) (r : Nat) (e : Env) (ds : List (Nat × Decl)) (s : St),
    (runScript ps r ss e ds s).2.2.made = s.made
  | [], _, _, _, _ => rfl
  | x :: ss, r, e, ds, s => by
    cases x <;> simp only [runScript, runScript_made ps ss, runOps_made] <;> rfl

/-- The nodes that the instantiation of a part of a template with the nodes `slots` creates: they stand in the order of their numbers.
    See sec-instantiatefragment. -/
structure InOrder (k : Nat) (sl : List Bool) (s : St) (y : Pkg15Components08.Frag × St) : Prop where
  ns : y.1.ns.length = cnt true sl
  bs : (layBlocks k y.1.effs).length = cnt false sl
  le : s.made.length ≤ y.2.made.length
  order : nums (weave sl (y.1.ns.map (.own k)) (layBlocks k y.1.effs)) = List.range' s.made.length (y.2.made.length - s.made.length)

theorem range'_split {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    List.range' a (c - a) = List.range' a (b - a) ++ List.range' b (c - b) := by
  have h := List.range'_append (s := a) (m := b - a) (n := c - b) (step := 1)
  rw [show a + 1 * (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at h
  exact h.symm

mutual
theorem instE_order (k : Nat) (e : Env) (p : Path) : ∀ (t : Tmpl) (s : St), InOrder k (slots t) s (instE e p t s)
  | .comp ps ss b, s => by
    simp only [instE]
    generalize hx : runScript ps 0 ss ⟨s.made.length, []⟩ [] s = x
    have hm : x.2.2.made = s.made := by rw [← hx]; exact runScript_made ..
    have ih := instL_order k x.1 p b 0 { x.2.2 with made := x.2.2.made ++ [⟨p, x.1, .inst ps ss⟩] }
    generalize instL x.1 p 0 b { x.2.2 with made := x.2.2.made ++ [⟨p, x.1, .inst ps ss⟩] } = y at ih
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [hm, List.length_append, List.length_singleton] at h3 h4
    have hu : layBlocks k (Pkg15Components08.deferred s.made.length x.1 x.2.1) = [] := by
      refine layBlocks_users k _ fun e he => ?_
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp he; exact ⟨_, rfl⟩
    refine ⟨by simp [slots, h1], by simp [slots, layBlocks_append, hu, h2], by simp only [St.put]; omega, ?_⟩
    simp only [slots, layBlocks_append, hu, List.append_nil, List.map_cons, weave, St.put]
    have : nums (.own k s.made.length :: weave (slotsL b) (y.1.ns.map (.own k)) (layBlocks k y.1.effs)) =
        s.made.length :: nums (weave (slotsL b) (y.1.ns.map (.own k)) (layBlocks k y.1.effs)) := rfl
    rw [this, h4, show y.2.made.length - s.made.length = (y.2.made.length - (s.made.length + 1)) + 1 by omega, List.range'_succ]
  | .el f ds, s => by
    have hu : layBlocks k (Pkg15Components08.dirEffs s.made.length e 0 ds) = [] :=
      layBlocks_users k _ (Pkg15Components08.dirEffs_users _ _ ds 0)
    simp only [instE]
    refine ⟨by simp [slots], by simp [slots, hu], by simp [St.put], ?_⟩
    simp [slots, hu, weave, nums, St.put]
  | .iff i a b, s => by
    simp only [instE]
    generalize hk : Pkg15Components08.sel i e s = j
    have key : ∀ (ts : List Tmpl) (y : Pkg15Components08.Frag × St), InOrder k (slotsL ts) s y →
        (if j = 0 then a else b) = ts → InOrder k [false] s (⟨[], [.block ⟨i, e, p, a, b⟩ j [.mk j true false (Pkg15Components08.fadesL ts) y.1.ns y.1.effs]]⟩, y.2) := by
      intro ts y ⟨_, _, h3, h4⟩ hts
      have hbr : Blk.branch ⟨i, e, p, a, b⟩ j = ts := hts
      refine ⟨rfl, rfl, h3, ?_⟩
      simp only [layBlocks, laySubs, laySub, Sub.key, hbr, ite_true, List.map_nil, weave, List.append_nil, List.flatten_nil,
        nums_append]
      simpa [nums] using h4
    simp only [slots]
    by_cases hj : j = 0
    · simp only [hj, ite_true] at key ⊢
      exact key a _ (instL_order k e (p ++ [0]) a 0 s) rfl
    · simp only [hj, ite_false] at key ⊢
      exact key b _ (instL_order k e (p ++ [1]) b 0 s) rfl

theorem instL_order (k : Nat) (e : Env) (p : Path) : ∀ (ts : List Tmpl) (j : Nat) (s : St), InOrder k (slotsL ts) s (instL e p j ts s)
  | [], j, s => ⟨rfl, rfl, Nat.le_refl _, by simp [instL, slotsL, weave, layBlocks, nums]⟩
  | t :: ts, j, s => by
    have h := instE_order k e (p ++ [j]) t s
    simp only [instL]
    generalize instE e (p ++ [j]) t s = x at h
    have g := instL_order k e p ts (j + 1) x.2
    generalize instL e p (j + 1) ts x.2 = y at g
    refine ⟨by simp [slotsL, h.ns, g.ns], by simp [slotsL, layBlocks_append, h.bs, g.bs], Nat.le_trans h.le g.le, ?_⟩
    simp only [slotsL, List.map_append, layBlocks_append]
    rw [weave_append _ (by simp [h.ns]) h.bs, nums_append, h.order, g.order, ← range'_split h.le g.le]
end

/-- The content of a root after `mount` or `hydrate`: the instances and elements of the template, those of the
    selected branch for each block, in document order (`ShowsE`). -/
theorem mount_content (k t : Nat) (tail : Bool) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) (x : Exports) :
    let r : Root := ⟨k, t, .comp ps ss b, x, tail, Pkg15Components08.mount {} ps ss b⟩
    Pkg15Components08.ShowsE [0] (.comp ps ss b) (shown r.w.s.made (r.lay r.w)) := by
  intro r
  obtain ⟨⟨l, h1, h2⟩, _⟩ := Pkg15Components08.mount_defers (limit := 0) (w := {}) .refl ps ss b
  have h := instE_order k ⟨0, []⟩ [0] (.comp ps ss b) {}
  have hl : r.lay r.w = weave (slots (.comp ps ss b)) ((instE ⟨0, []⟩ [0] (.comp ps ss b) {}).1.ns.map (.own k))
      (layBlocks k (instE ⟨0, []⟩ [0] (.comp ps ss b) {}).1.effs) := by
    simp only [r, Root.lay, Pkg15Components08.mount, List.nil_append, layTrees, laySub, ite_true, List.append_nil, slotsL]
  have hm : r.w.s.made = (instE ⟨0, []⟩ [0] (.comp ps ss b) {}).2.made := rfl
  have : shown r.w.s.made (r.lay r.w) = l := by
    rw [shown_all, ← h2]
    · simp [r]
    · rw [hl, h.order, hm]; simp [List.range_eq_range']
  rw [this]; exact h1

end SvelteRender.Pkg15Components09
