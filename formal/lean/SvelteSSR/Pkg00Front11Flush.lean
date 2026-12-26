/-
  Annex D.7 (SvelteSSR), work package 00-front-11: what a flush does (conformance.runtime.client,
  sec-traverseeffecttree, sec-runusereffects).

  `trav_ev`: the events of the traversal are `upd`, and only the variables of new instances change.
  `userEs_ev`: the events of the user effects are those of `uev`, in the order of `turns`.
-/
import SvelteSSR.Pkg00Front11Order

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender

set_option autoImplicit false

/-! ## The user effects -/

/-- What the function of an effect that has run depends on: only a `$effect` has dependencies. -/
def Spec.sees (x : Spec) (S : Store) : List Dep := if x.k = .user then fnReads S x.fn else []

/-- The effect has run, and its dependencies are those that a run would have now. -/
def RanAt (S : Store) (x : ENode) : Prop :=
  x.ran = true ∧ x.mark = false ∧ core x.deps = core (x.spec.sees S) ∧
    ∀ e v cs, .memo e v cs ∈ x.deps → ∃ S0, Ext S0 S ∧ cs = e.cells S0 ∧ v = e.eval S0

theorem reads_memo {S : Store} {e : CE} {v : Val} {cs : List (Src × Nat)} : ∀ {e' : CE}, .memo e v cs ∈ e'.reads S →
    cs = e.cells S ∧ v = e.eval S
  | .lit _, h => by simp [CE.reads] at h
  | .get _, h => by simp [CE.reads] at h
  | .memo _, h => by simp [CE.reads] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | .prop e', h => reads_memo (e' := e') h
  | .nth e' _, h => reads_memo (e' := e') h
  | .add a b, h | .cat a b, h | .eq a b, h => by
    simp only [CE.reads, List.mem_append] at h
    exact h.elim (reads_memo (e' := a)) (reads_memo (e' := b))
  | .cond c a b, h => by
    simp only [CE.reads, List.mem_append] at h
    rcases h with h | h
    · exact reads_memo (e' := c) h
    · split at h
      · exact reads_memo (e' := a) h
      · exact reads_memo (e' := b) h

theorem fnReads_memo {S : Store} {e : CE} {v : Val} {cs : List (Src × Nat)} {fn : List CAct}
    (h : .memo e v cs ∈ fnReads S fn) : cs = e.cells S ∧ v = e.eval S := by
  simp only [fnReads, List.mem_flatMap] at h
  obtain ⟨a, _, h⟩ := h
  cases a with
  | log _ _ => exact reads_memo h
  | _ => simp at h

/-- A dirty effect is scheduled: something behind its dependencies was written. -/
theorem stale_touched {S0 S : Store} {x : ENode} (he : Ext S0 S) (h : RanAt S0 x) (hs : stale S x.deps = true) :
    touched S x.deps = true := by
  simp only [stale, touched, List.any_eq_true] at hs ⊢
  obtain ⟨d, hd, hs⟩ := hs
  refine ⟨d, hd, ?_⟩
  cases d with
  | cell s n => exact hs
  | memo e v cs =>
    obtain ⟨Sb, hb, rfl, rfl⟩ := h.2.2.2 e v cs hd
    simp only [Dep.stale, ne_eq, decide_eq_true_eq] at hs
    simp only [Dep.touched]
    by_cases hc : ((e.cells Sb).any fun c => S.ver c.1 != c.2) = true
    · exact hc
    · exact absurd (cells_clean (hb.trans he) (by simpa using hc)).symm hs

theorem not_moved (S : Store) (ds : List Dep) : (ds.any fun d => d.moved S S) = false := by
  refine List.any_eq_false.mpr fun d _ => ?_
  cases d <;> simp [Dep.moved]

theorem core_refresh (S : Store) (ds : List Dep) : core (ds.map fun d => d.refresh S) = core ds := by
  simp only [core, List.map_map]
  refine List.map_congr_left fun d _ => ?_
  cases d <;> rfl

theorem sees_clean {S0 S : Store} (he : Ext S0 S) {x : Spec} (h : stale S (x.sees S0) = false) :
    core (x.sees S0) = core (x.sees S) := by
  by_cases hk : x.k = .user
  · simp only [Spec.sees, hk, ite_true] at h ⊢; exact fn_clean he h
  · simp only [Spec.sees, hk, ite_false]

/-- The effect at a turn: new, or left by the last flush. -/
def Turn (S0 : Store) (x : Spec × Bool) (n : ENode) : Prop :=
  n.spec = x.1 ∧ if x.2 then Fresh n else RanAt S0 n

/-- One turn (sec-runusereffects, sec-runeffect). -/
theorem userE_ev {S0 S : Store} (he : Ext S0 S) (d : List (DNode Unit)) {x : Spec × Bool} {n : ENode}
    (h : Turn S0 x n) (hq : Quiet x.1.fn) :
    (userE S d n S).1 = S ∧ (userE S d n S).2.1 = uev S0 S d x ∧ RanAt S (userE S d n S).2.2 := by
  obtain ⟨⟨x, new⟩, rfl, h⟩ : ∃ y : Spec × Bool, y = x ∧ Turn S0 y n := ⟨x, rfl, h⟩
  obtain ⟨rfl, h⟩ := h
  have hr := runActs_noset (some n.spec.t) true S hq
  dsimp only at hr hq
  -- the state after a run
  have hran : ∀ ds, ds = (if n.spec.k = .user then fnReads S n.spec.fn else []) → RanAt S ⟨n.spec, true, false, ds⟩ := by
    rintro _ rfl
    refine ⟨rfl, rfl, rfl, fun e v cs hm => ⟨S, .refl S, ?_⟩⟩
    dsimp only at hm
    split at hm
    · exact fnReads_memo hm
    · cases hm
  cases new with
  | true =>
    simp only [ite_true] at h
    have hd : n.due S S = true := by simp [ENode.due, h.1]
    by_cases hk : n.spec.k = .destroy
    · simp only [userE, hd, hk, ite_true, uev, true_and]
      exact hran [] (by simp [hk])
    · simp only [userE, hd, hk, ite_true, ite_false, uev, hr, true_and, not_moved]
      exact ⟨by simp [ENode.stop, h.1], hran _ rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    have hd : n.due S S = stale S (n.spec.sees S0) := by
      rw [← stale_core h.2.2.1]
      simp only [ENode.due, h.1, h.2.1, Bool.not_true, Bool.false_or, Bool.or_false]
      cases hs : stale S n.deps with
      | false => simp
      | true => simp [stale_touched he h hs]
    by_cases hs : stale S (n.spec.sees S0) = true
    · have hk : n.spec.k = .user := by
        by_cases hk : n.spec.k = .user
        · exact hk
        · simp [Spec.sees, hk, stale] at hs
      have hs' : stale S (fnReads S0 n.spec.fn) = true := by simpa [Spec.sees, hk] using hs
      rw [hs] at hd
      simp only [userE, hd, hk, ite_true, uev, hr, true_and, not_moved, hs', reduceCtorEq, ite_false, Bool.false_eq_true]
      refine ⟨?_, hran _ (by simp [hk])⟩
      simp [ENode.stop, h.1, stopsOf, hk]
    · have hs : stale S (n.spec.sees S0) = false := by simpa using hs
      rw [hs] at hd
      simp only [userE, hd, Bool.false_eq_true, ite_false, uev, true_and]
      refine ⟨?_, h.1, rfl, (core_refresh S _).trans (h.2.2.1.trans (sees_clean he hs)), ?_⟩
      · by_cases hk : n.spec.k = .user
        · have hs' : stale S (fnReads S0 n.spec.fn) = false := by simpa [Spec.sees, hk] using hs
          simp [hs', hk]
        · simp [hk]
      · intro e v cs hm
        obtain ⟨d, hd, hm⟩ := List.mem_map.mp hm
        cases d with
        | cell s n => simp [Dep.refresh] at hm
        | memo e' v' cs' =>
          simp only [Dep.refresh, Dep.memo.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          refine ⟨S, .refl S, rfl, ?_⟩
          rw [← stale_core h.2.2.1] at hs
          have := List.any_eq_false.mp hs _ hd
          simpa [Dep.stale] using (by simpa [Dep.stale] using this : _ = _).symm

/-- **The user effects of a flush** (sec-runusereffects), when they do not write: each has its turn, and at its
    turn it does what `uev` says. -/
theorem userEs_ev {S0 S : Store} (he : Ext S0 S) (d : List (DNode Unit)) {xs : List (Spec × Bool)} {ns : List ENode}
    (h : All2 (Turn S0) xs ns) : (∀ x ∈ xs, Quiet x.1.fn) →
    (userEs S d ns S).1 = S ∧ (userEs S d ns S).2.1 = xs.flatMap (uev S0 S d) ∧ ∀ n ∈ (userEs S d ns S).2.2, RanAt S n := by
  induction h with
  | nil => intro _; exact ⟨rfl, rfl, by simp [userEs]⟩
  | cons h _ ih =>
    intro hq
    obtain ⟨h1, h2, h3⟩ := userE_ev he d h (hq _ List.mem_cons_self)
    obtain ⟨g1, g2, g3⟩ := ih fun x hx => hq x (List.mem_cons_of_mem _ hx)
    simp only [userEs, h1, h2, g1, g2, List.flatMap_cons, List.mem_cons, true_and]
    rintro n (rfl | hn)
    · exact h3
    · exact g3 n hn

/-! ## The traversal -/

/-- A `pre` effect at its turn in the traversal. -/
theorem travP_ev {S0 S : Store} {g : ENode → Prop} {x : Spec} {n : ENode} (h : RepP (sett S0 g) x n) : (travP S n).1 = prev S0 S x := by
  obtain ⟨rfl, h2, -, h4⟩ := h
  unfold travP prev
  rw [stale_core h4]
  split
  · simp [ENode.stop, h2, stopsOf, runPre, runActs_quiet]
  · rfl

/-- What is said about the content at `L` after a part of a traversal from `S` to `r`, for final sources `Sf`. -/
structure Did (S0 S Sf : Store) (ev : List Ev) (nw : List Instance) (tn : List (Spec × Bool)) (r : Store × List Ev × List ENode) :
    Prop where
  ev : r.2.1 = ev
  init : ∀ I ∈ nw, InitOk Sf I
  frame : Same (fun s => ∀ I ∈ nw, s.1 ≠ I.L) S r.1
  turn : All2 (Turn S0) tn r.2.2

/-- `visit`: the items of the new keys are not visited, and the traversals of the others are independent. -/
theorem visit_ev (L : Path) (S0 : Store) (isNew : Nat → Bool) (E : Store → Nat → List Ev) (N : Store → Nat → List Instance)
    (T T' : Store → Nat → List (Spec × Bool)) : ∀ (ks : List Nat) (xs : List (Option Node × Option Trav)), ks.Nodup →
    ∀ S : Store, All2 (fun k x => (isNew k = true ∧ ∃ n, x.1 = some n ∧ ∀ Sf, Same (Near (L ++ [k])) S Sf →
          All2 (Turn S0) (T' Sf k) (lateN n)) ∨
        (isNew k = false ∧ x.1 = none ∧ ∃ f, x.2 = some f ∧ ∀ S', Ext S S' → Within (L ++ [k]) S' (f S').1 ∧
          ∀ Sf, Same (Near (L ++ [k])) (f S').1 Sf →
            Did S0 S' Sf (E Sf k) (N Sf k) (T Sf k) ((f S').1, (f S').2.1, lateN (f S').2.2))) ks xs →
      Parts L (fun k => k ∈ ks ∧ isNew k = false) S (visit xs S).1 ∧ (∀ Sf, Same (Near L) (visit xs S).1 Sf →
        (visit xs S).2.1 = (ks.flatMap fun k => if isNew k then [] else E Sf k) ∧
        (∀ k ∈ ks, isNew k = false → ∀ I ∈ N Sf k, InitOk Sf I) ∧
        Same (fun s => ∀ k ∈ ks, isNew k = false → ∀ I ∈ N Sf k, s.1 ≠ I.L) S (visit xs S).1 ∧
        All2 (Turn S0) (ks.flatMap fun k => if isNew k then T' Sf k else T Sf k) (lateL (visit xs S).2.2))
  | [], [], _, S, _ => ⟨.refl _ _ _, fun _ _ => ⟨rfl, by simp, .refl _ _, .nil⟩⟩
  | k :: ks, x :: xs, hn, S, h => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    cases h with
    | cons h hs =>
      obtain ⟨o, tr⟩ := x
      rcases h with ⟨hw, n, rfl, hi⟩ | ⟨hw, rfl, f, rfl, hf⟩
      · obtain ⟨g1, g2⟩ := visit_ev L S0 isNew E N T T' ks xs hn S hs
        refine ⟨g1.mono fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩, fun Sf hsf => ?_⟩
        obtain ⟨g2, g3, g4, g5⟩ := g2 Sf hsf
        refine ⟨?_, ?_, g4.mono fun s h k' hk' => h k' (List.mem_cons_of_mem _ hk'), ?_⟩
        · simp only [visit, List.flatMap_cons, hw, ite_true, List.nil_append]; exact g2
        · intro k' hk' hw'
          rcases List.mem_cons.mp hk' with rfl | hk'
          · rw [hw] at hw'; cases hw'
          · exact g3 k' hk' hw'
        · simp only [visit, List.flatMap_cons, hw, ite_true, List.singleton_append, lateL]
          exact (hi Sf ((g1.near fun h => hk h.1).trans
            (hsf.mono fun _ => near_of_below (List.prefix_append ..)))).append g5
      · obtain ⟨h1, h2⟩ := hf S (.refl S)
        have hs' := hs.imp (Q := fun k x => (isNew k = true ∧ ∃ n, x.1 = some n ∧ ∀ Sf, Same (Near (L ++ [k])) (f S).1 Sf →
            All2 (Turn S0) (T' Sf k) (lateN n)) ∨
          (isNew k = false ∧ x.1 = none ∧ ∃ f', x.2 = some f' ∧ ∀ S', Ext (f S).1 S' → Within (L ++ [k]) S' (f' S').1 ∧
            ∀ Sf, Same (Near (L ++ [k])) (f' S').1 Sf →
              Did S0 S' Sf (E Sf k) (N Sf k) (T Sf k) ((f' S').1, (f' S').2.1, lateN (f' S').2.2))) fun k' hk' _ _ hx => by
          rcases hx with ⟨hx, n, h3, h4⟩ | ⟨h3, h4, f', h5, h6⟩
          · exact .inl ⟨hx, n, h3, fun Sf hs => h4 Sf ((h1.parts.near (by rintro rfl; exact hk hk')).trans hs)⟩
          · exact .inr ⟨h3, h4, f', h5, fun S' he => h6 S' (h1.1.trans he)⟩
        obtain ⟨g1, g2⟩ := visit_ev L S0 isNew E N T T' ks xs hn (f S).1 hs'
        have hnear := g1.near (i := k) fun h => hk h.1
        refine ⟨(h1.parts.mono ?_).trans (g1.mono fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩), fun Sf hsf => ?_⟩
        · rintro _ rfl; exact ⟨List.mem_cons_self, hw⟩
        · obtain ⟨g2, g3, g4, g5⟩ := g2 Sf hsf
          have hd := h2 Sf (hnear.trans (hsf.mono fun _ => near_of_below (List.prefix_append ..)))
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [visit, List.flatMap_cons, hw, Bool.false_eq_true, ite_false]; rw [g2, hd.ev]
          · intro k' hk' hw'
            rcases List.mem_cons.mp hk' with rfl | hk'
            · exact hd.init
            · exact g3 k' hk' hw'
          · exact .trans (hd.frame.mono fun s h => h k List.mem_cons_self hw)
              (g4.mono fun s h k' hk' => h k' (List.mem_cons_of_mem _ hk'))
          · simp only [visit, List.flatMap_cons, hw, Bool.false_eq_true, ite_false, List.singleton_append, lateL]
            exact hd.turn.append g5
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

/-- The effects of new content have not run. -/
theorem fresh_turns {S0 S : Store} {ts : List Tm} {L : Path} {i : Nat} {env : Env} {ns : List Node}
    (h : RepL (now S Fresh) ts L i env ns) : All2 (Turn S0) ((lateEffsL S ts L i env).map (·, true)) (lateL ns) :=
  .map_left ((late_okL (K := now S Fresh) (fun _ _ _ h => h.2) ts L i env ns h).imp fun _ _ _ _ h => ⟨h.1, h.2⟩)

/-- New content, seen from the final sources. -/
theorem made_did {S0 S Sf S' : Store} {ts : List Tm} {L : Path} {i : Nat} {env : Env} {ns : List Node} {evs : List Ev}
    (he : EnvIn (Up L) env) (hs : Same (Near L) S' Sf) (h2 : RepL (now S' Fresh) ts L i env ns)
    (h3 : evs = logOf S' (instsL S' ts L i env)) (h4 : ∀ I ∈ instsL S' ts L i env, InitOk S' I)
    (h5 : Same (fun s => ∀ I ∈ instsL S' ts L i env, s.1 ≠ I.L) S S') :
    Did S0 S Sf (logOf Sf (instsL Sf ts L i env)) (instsL Sf ts L i env) ((lateEffsL Sf ts L i env).map (·, true))
      (S', evs, lateL ns) := by
  have hl := logOf_same hs (insts_atL S' ts L i env he)
  have hi := insts_sameL ts L i env he hs
  refine ⟨?_, ?_, ?_, fresh_turns (rep_movesL ts L i env ns he (now_same hs fun _ => id) h2)⟩
  · rw [← hi, ← hl.1]; exact h3
  · rw [← hi]; exact hl.2 h4
  · rw [← hi]; exact h5

/-- The effects that are not `pre` effects after a flush (`late`), or after `mount`. -/
def Old (late : Bool) (S0 : Store) (x : ENode) : Prop := if late then RanAt S0 x else Fresh x

theorem old_ran {late : Bool} {S0 : Store} {x : ENode} (h : Old late S0 x) : x.ran = late := by
  cases late <;> exact h.1

theorem prev_same {P : Src → Prop} {S0 S S' : Store} (hs : Same P S S') {x : Spec} (h : ∀ a ∈ x.fn, a.In P) :
    prev S0 S x = prev S0 S' x := by
  unfold prev; rw [fn_stale_same hs h, (logs_same hs (some x.t) h).1]

theorem flat_congr {α β : Type} {f g : α → List β} {as : List α} (h : ∀ a ∈ as, f a = g a) :
    as.flatMap f = as.flatMap g := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem flat_nil {α β : Type} {f : α → List β} {as : List α} (h : ∀ a ∈ as, f a = []) : as.flatMap f = [] :=
  List.flatMap_eq_nil_iff.mpr h

/-- The items of removed keys are destroyed. -/
theorem stop_items {R : Nat → Node → Prop} {E : Nat → List Ev} (hR : ∀ k n, R k n → n.key = k ∧ stopN n = E k)
    (ks : List Nat) {old : List Nat} {ns : List Node} (h : All2 R old ns) :
    stopL (ns.filter fun n => !ks.contains n.key) = old.flatMap fun k => if k ∈ ks then [] else E k := by
  induction h with
  | nil => rfl
  | @cons k n old ns h _ ih =>
    obtain ⟨h1, h2⟩ := hR k n h
    rw [List.flatMap_cons, ← ih, List.filter_cons, h1]
    by_cases hk : k ∈ ks
    · simp [hk]
    · simp [hk, stopL, h2]

theorem old_before {t : Tm} {L : Path} {env : Env} {n : Node} {S0 S : Store} {g : ENode → Prop} (he : EnvIn (Out L) env)
    (hx : Ext S0 S) (h : Rep (sett S0 g) t L env n) : Rep (before S any) t L env n :=
  rep_moves t L env n he (sett_before hx fun _ _ => trivial) h

theorem old_beforeL {ts : List Tm} {L : Path} {i : Nat} {env : Env} {ns : List Node} {S0 S : Store} {g : ENode → Prop}
    (he : EnvIn (Up L) env) (hx : Ext S0 S) (h : RepL (sett S0 g) ts L i env ns) : RepL (before S any) ts L i env ns :=
  rep_movesL ts L i env ns he (sett_before hx fun _ _ => trivial) h

mutual
/-- **The traversal of a flush** (sec-traverseeffecttree, conformance.runtime.client): in a tree that the last
    flush left with the sources `S0`, for the final sources `Sf`: the events are those of `upd`, the variables of
    the new instances get their initial values and no other source changes, and the user effects that wait for
    their turn are those of `turns`, in this order. -/
theorem trav_ev {late : Bool} {S0 : Store} : ∀ (t : Tm) (L : Path) (env : Env) (n : Node) (S : Store),
    EnvIn (Out L) env → Ext S0 S → Rep (sett S0 (Old late S0)) t L env n → ∀ Sf, Same (Near L) (trav n S).1 Sf →
      Did S0 S Sf (upd late S0 Sf t L env) (news S0 Sf t L env) (turns late S0 Sf t L env)
        ((trav n S).1, (trav n S).2.1, lateN (trav n S).2.2)
  | .text e, L, env, n, S, he, hx, h, Sf, hsf => by
    cases n <;> simp only [Rep] at h
    simp only [trav]
    split <;> exact ⟨rfl, by simp [news], .refl _ _, .nil⟩
  | .el tag as click kids, L, env, n, S, he, hx, h, Sf, hsf => by
    cases n <;> simp only [Rep] at h
    simp only [trav] at hsf ⊢
    exact trav_evL kids L 0 env _ S (he.mono fun _ => out_up) hx h.2.2.2 Sf hsf
  | .ifb c a b, L, env, n, S, he, hx, h, Sf, hsf => by
    have hw := (trav_ok (g := any) (fun _ _ => trivial) _ L env n S he (old_before he hx h)).1
    have hc := close_in (he.mono fun _ => out_not) c
    have hv : (c.close env).eval S = (c.close env).eval Sf := (eval_same hw.2 hc).1.trans
      (eval_same hsf (close_in (he.mono fun _ hs => up_near hs.1) c)).1
    cases n <;> simp only [Rep] at h
    rename_i o c' L' env' e a' b' deps on kids
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, ⟨h1, rfl⟩, h2⟩, h3, h4⟩ := h
    have hu : ∀ i, EnvIn (Up (L ++ [i])) env := fun i => he.mono fun _ hs => (up_out_snoc i hs.1).1
    have hn : ∀ {S' : Store} (i : Nat), Same (Near L) S' Sf → Same (Near (L ++ [i])) S' Sf := fun i h =>
      h.mono fun _ => near_of_below (List.prefix_append ..)
    have hst : stopL kids = if on then stopsOf late (effsL S0 a (L ++ [0]) 0 env) else stopsOf late (effsL S0 b (L ++ [1]) 0 env) := by
      cases on
      · exact stop_okL (K := sett S0 (Old late S0)) (fun _ _ _ h => h.2) (fun _ => old_ran) b _ 0 env _ (h4 rfl)
      · exact stop_okL (K := sett S0 (Old late S0)) (fun _ _ _ h => h.2) (fun _ => old_ran) a _ 0 env _ (h3 rfl)
    simp only [trav] at hsf ⊢
    by_cases hs : (stale S deps && ((c.close env).eval S).truthy != on) = true
    · simp only [hs, ite_true] at hsf ⊢
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
      cases on
      · have ht : ((c.close env).eval Sf).truthy = true := by rw [← hv]; simpa using hs.2
        obtain ⟨i1, i2, i3, i4, i5⟩ := inst_okL a (L ++ [0]) 0 env S (hu 0)
        simp only [instBranch, Bool.not_false, ite_true] at hsf ⊢
        obtain ⟨d1, d2, d3, d4⟩ := made_did (S0 := S0) (S := S) (hu 0) (hn 0 hsf) i2 i3 i4 i5
        simp only [upd, news, turns, ← h2, ht, lateN]
        exact ⟨congr (congrArg _ d1) hst, d2, d3, d4⟩
      · have ht : ((c.close env).eval Sf).truthy = false := by rw [← hv]; simpa using hs.2
        obtain ⟨i1, i2, i3, i4, i5⟩ := inst_okL b (L ++ [1]) 0 env S (hu 1)
        simp only [instBranch, Bool.not_true, Bool.false_eq_true, ite_false] at hsf ⊢
        obtain ⟨d1, d2, d3, d4⟩ := made_did (S0 := S0) (S := S) (hu 1) (hn 1 hsf) i2 i3 i4 i5
        simp only [upd, news, turns, ← h2, ht, lateN]
        exact ⟨congr (congrArg _ d1) hst, d2, d3, d4⟩
    · have ht : ((c.close env).eval Sf).truthy = on := by
        rw [← hv]
        by_cases hd : stale S deps = true
        · simpa [hd] using hs
        · rw [stale_core h1] at hd
          rw [h2, eval_clean hx (by simpa using hd)]
      simp only [hs, Bool.false_eq_true, ite_false] at hsf ⊢
      cases on
      · simp only [upd, news, turns, ← h2, ht, lateN]
        exact trav_evL b _ 0 env _ S (hu 1) hx (h4 rfl) Sf (hn 1 hsf)
      · simp only [upd, news, turns, ← h2, ht, lateN]
        exact trav_evL a _ 0 env _ S (hu 0) hx (h3 rfl) Sf (hn 0 hsf)
  | .each keyed c body, L, env, n, S, he, hx, h, Sf, hsf => by
    have hw := (trav_ok (g := any) (fun _ _ => trivial) _ L env n S he (old_before he hx h)).1
    have he' : EnvIn (Up L) env := he.mono fun _ => out_up
    have hc' := close_in he' c
    have hv : (c.close env).eval S = (c.close env).eval Sf :=
      (eval_same hw.2 (close_in (he.mono fun _ => out_not) c)).1.trans
        (eval_same hsf (hc'.mono fun _ => up_near)).1
    have hi : ∀ k, EnvIn (Up (L ++ [k])) (env ++ [itemOf keyed (c.close env) k]) := fun k => envIn_item he' keyed hc' k
    have hn : ∀ {S' : Store} (i : Nat), Same (Near L) S' Sf → Same (Near (L ++ [i])) S' Sf := fun i h =>
      h.mono fun _ => near_of_below (List.prefix_append ..)
    cases n <;> simp only [Rep] at h
    rename_i o c' L' env' keyed' e body' deps items
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, ⟨h1, rfl⟩, h2⟩ := h
    -- an item that stays
    have hold : ∀ k n, RepItem (sett S0 (Old late S0)) body L env keyed (c.close env) k n → ∀ S', Ext S0 S' →
        Within (L ++ [k]) S' (trav n S').1 ∧ ∀ Sf, Same (Near (L ++ [k])) (trav n S').1 Sf →
          Did S0 S' Sf (updL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
            (newsL S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
            (turnsL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
            ((trav n S').1, (trav n S').2.1, lateN (trav n S').2.2) := by
      rintro k _ ⟨m, kids, rfl, h⟩ S' hx
      simp only [trav, lateN]
      exact ⟨(trav_okL (g := any) (fun _ _ => trivial) body _ 0 _ kids S' (hi k) (old_beforeL (hi k) hx h)).1.within,
        trav_evL body _ 0 _ kids S' (hi k) hx h⟩
    simp only [trav] at hsf ⊢
    simp only [upd, news, turns, ← hv]
    by_cases hd : stale S deps = true
    · simp only [hd, ite_true] at hsf ⊢
      have hkn := keysOf_nodup keyed ((c.close env).eval S)
      have hlook : ∀ k, (List.lookup k (travI items)).isSome = decide (k ∈ keysOf keyed ((c.close env).eval S0)) := by
        intro k
        rcases lookup_travI (R := fun k n => RepItem (sett S0 (Old late S0)) body L env keyed (c.close env) k n)
          (by rintro k _ ⟨m, kids, rfl, _⟩; rfl) h2 k with ⟨hk, _, _, _, hf⟩ | ⟨hk, hf⟩ <;> simp [hf, hk]
      obtain ⟨n1, n2, n3, n4⟩ := newItem_ok keyed (c.close env) body L env (travI items) he' hc' hkn S
      have hvis := visit_ev L S0 (fun k => !decide (k ∈ keysOf keyed ((c.close env).eval S0)))
        (fun Sf k => updL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
        (fun Sf k => newsL S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
        (fun Sf k => turnsL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
        (fun Sf k => (lateEffsL Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k])).map (·, true)) _
        ((forKeys (newItem keyed (c.close env) body L env (travI items)) (keysOf keyed ((c.close env).eval S)) S).2.2.zip
          ((keysOf keyed ((c.close env).eval S)).map (List.lookup · (travI items)))) hkn
        (forKeys (newItem keyed (c.close env) body L env (travI items)) (keysOf keyed ((c.close env).eval S)) S).1
        ((all2_zip (List.lookup · (travI items)) n2).imp fun k _ x _ hx' => by
          obtain ⟨hx', hx2⟩ := hx'
          rcases hx' with ⟨hl, hx'⟩ | ⟨hl, n, hx', ⟨m, kids, rfl, hr⟩, _⟩
          · right
            rw [hlook] at hl
            refine ⟨by simpa using hl, hx', ?_⟩
            rcases lookup_travI (R := fun k n => RepItem (sett S0 (Old late S0)) body L env keyed (c.close env) k n)
              (by rintro k _ ⟨m, kids, rfl, _⟩; rfl) h2 k with ⟨_, n, _, hr, hf⟩ | ⟨hk, _⟩
            · exact ⟨trav n, hx2.trans hf, fun S' hS => hold k n hr S' (hx.trans (n1.1.trans hS))⟩
            · exact absurd (by simpa using hl) hk
          · left
            rw [hlook] at hl
            refine ⟨by simpa using hl, _, hx', fun Sf hs => ?_⟩
            exact fresh_turns (rep_movesL body _ 0 _ _ (hi k) (now_same hs fun _ => id) hr))
      obtain ⟨g1, g2⟩ := hvis
      obtain ⟨g2, g3, g4, g5⟩ := g2 Sf hsf
      have hnew : ∀ k, k ∉ keysOf keyed ((c.close env).eval S0) → Same (Near (L ++ [k]))
          (forKeys (newItem keyed (c.close env) body L env (travI items)) (keysOf keyed ((c.close env).eval S)) S).1 Sf :=
        fun k hk => (g1.near fun h => by simp [hk] at h).trans (hn k hsf)
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only
        refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) ?_
        · refine n3.trans (flat_congr fun k hk => ?_)
          rw [hlook]
          by_cases hk : k ∈ keysOf keyed ((c.close env).eval S0)
          · simp [hk]
          · simp only [hk, decide_false, Bool.false_eq_true, ite_false]
            rw [(logOf_same (hnew k hk) (insts_atL _ body _ 0 _ (hi k))).1, insts_sameL body _ 0 _ (hi k) (hnew k hk)]
        · refine stop_items (fun k n hr => ?_) _ h2
          obtain ⟨m, kids, rfl, hr⟩ := hr
          exact ⟨rfl, stop_okL (K := sett S0 (Old late S0)) (fun _ _ _ h => h.2) (fun _ => old_ran) body _ 0 _ _ hr⟩
        · refine g2.trans (flat_congr fun k _ => ?_)
          by_cases hk : k ∈ keysOf keyed ((c.close env).eval S0) <;> simp [hk]
      · intro I hI
        simp only [List.mem_flatMap] at hI
        obtain ⟨k, hks, hI⟩ := hI
        by_cases hk : k ∈ keysOf keyed ((c.close env).eval S0)
        · simp only [hk, ite_true] at hI
          exact g3 k hks (by simp [hk]) I hI
        · simp only [hk, ite_false] at hI
          obtain ⟨o, _, ho⟩ := n2.mem hks
          rw [hlook] at ho
          rcases ho with ⟨ho, _⟩ | ⟨_, n, _, _, ho⟩
          · exact absurd (by simpa using ho) hk
          · refine (logOf_same (hnew k hk) (insts_atL _ body _ 0 _ (hi k))).2 ho I ?_
            rw [insts_sameL body _ 0 _ (hi k) (hnew k hk)]; exact hI
      · refine .trans (n4.mono fun s hs k hks hk I hI => hs I ?_) (g4.mono fun s hs k hks hk I hI => hs I ?_)
        · rw [hlook] at hk
          have hk : k ∉ keysOf keyed ((c.close env).eval S0) := by simpa using hk
          refine List.mem_flatMap.mpr ⟨k, hks, ?_⟩
          simp only [hk, ite_false]
          rw [← insts_sameL body _ 0 _ (hi k) (hnew k hk)]; exact hI
        · have hk : k ∈ keysOf keyed ((c.close env).eval S0) := by simpa using hk
          refine List.mem_flatMap.mpr ⟨k, hks, ?_⟩
          simp only [hk, ite_true]; exact hI
      · have : ∀ k, (if (!decide (k ∈ keysOf keyed ((c.close env).eval S0))) = true then
            (lateEffsL Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k])).map (·, true)
            else turnsL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k])) =
            if k ∈ keysOf keyed ((c.close env).eval S0) then
              turnsL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k])
            else (lateEffsL Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k])).map (·, true) := by
          intro k
          by_cases hk : k ∈ keysOf keyed ((c.close env).eval S0) <;> simp [hk]
        simp only [this] at g5
        exact g5
    · have hd' := hd
      rw [stale_core h1] at hd'
      simp only [hd, Bool.false_eq_true, ite_false] at hsf ⊢
      rw [← eval_clean hx (by simpa using hd')]
      have hvis := visit_ev L S0 (fun _ => false)
        (fun Sf k => updL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
        (fun Sf k => newsL S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
        (fun Sf k => turnsL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
        (fun _ _ => []) _
        (items.map fun n => (none, some (trav n))) (keysOf_nodup keyed ((c.close env).eval S0)) S
        (all2_map _ (h2.imp fun k _ n _ hr => .inr ⟨rfl, rfl, trav n, rfl, fun S' hS => hold k n hr S' (hx.trans hS)⟩))
      rw [visit_all] at hvis
      obtain ⟨g2, g3, g4, g5⟩ := hvis.2 Sf hsf
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [flat_nil (fun k hk => by simp [hk]), flat_nil (fun k hk => by simp [hk]), g2]
        exact flat_congr fun k hk => by simp [hk]
      · intro I hI
        obtain ⟨k, hks, hI⟩ := List.mem_flatMap.mp hI
        simp only [hks, ite_true] at hI
        exact g3 k hks rfl I hI
      · refine g4.mono fun s hs k hks _ I hI => hs I (List.mem_flatMap.mpr ⟨k, hks, ?_⟩)
        simp only [hks, ite_true]; exact hI
      · rw [flat_congr (g := fun k => turnsL late S0 Sf body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]))
          (fun k hk => by simp [hk])]
        simpa [lateN] using g5
  | .comp props script body, L, env, n, S, he, hx, h, Sf, hsf => by
    cases n <;> simp only [Rep] at h
    have hp := propEnv_in he props
    obtain ⟨h1, h2, h3⟩ := h
    have hb := body_env hp script
    have hu := (trav_okL (g := any) (fun _ _ => trivial) body L 0 _ _ S hb (old_beforeL hb hx h2)).1.up
    simp only [trav] at hsf ⊢
    obtain ⟨d1, d2, d3, d4⟩ := trav_evL body L 0 _ _ S hb hx h2 Sf hsf
    simp only [upd, news, turns, lateN]
    refine ⟨?_, d2, d3, d4.append (.map_left (h3.imp fun x _ n _ hn => ⟨hn.1, ?_⟩))⟩
    · refine congr (congrArg _ ?_) d1
      refine (h1.flat fun x hxm n _ hn => ?_).symm
      rw [travP_ev hn]
      exact (prev_same (hu.trans (hsf.mono fun _ => up_near)) (effs_in true (hp.mono fun _ => .inl) (fun _ => id) x hxm)).symm
    · have := hn.2
      cases late <;> simpa [sett, Old] using this

/-- `trav_ev` for a fragment. -/
theorem trav_evL {late : Bool} {S0 : Store} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node) (S : Store),
    EnvIn (Up L) env → Ext S0 S → RepL (sett S0 (Old late S0)) ts L i env ns → ∀ Sf, Same (Near L) (travL ns S).1 Sf →
      Did S0 S Sf (updL late S0 Sf ts L i env) (newsL S0 Sf ts L i env) (turnsL late S0 Sf ts L i env)
        ((travL ns S).1, (travL ns S).2.1, lateL (travL ns S).2.2)
  | [], L, i, env, ns, S, _, _, h, Sf, _ => by
    simp only [RepL] at h; subst h; exact ⟨rfl, by simp [newsL], .refl _ _, .nil⟩
  | t :: ts, L, i, env, ns, S, he, hx, h, Sf, hsf => by
    simp only [RepL] at h
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    have ho := envIn_snoc i he
    have a := (trav_ok (g := any) (fun _ _ => trivial) t _ env x S ho (old_before ho hx h1)).1
    have hx' := hx.trans a.1
    have b := (trav_okL (g := any) (fun _ _ => trivial) ts L (i + 1) env xs _ he (old_beforeL he hx' h2)).1
    simp only [travL] at hsf ⊢
    have d := trav_ev t _ env x S ho hx h1 Sf ((b.near (by omega)).trans
      (hsf.mono fun _ => near_of_below (List.prefix_append ..)))
    have d' := trav_evL ts L (i + 1) env xs _ he hx' h2 Sf hsf
    simp only [updL, newsL, turnsL, lateL]
    refine ⟨congr (congrArg _ d.ev) d'.ev, ?_, ?_, d.turn.append d'.turn⟩
    · intro I hI
      rcases List.mem_append.mp hI with hI | hI
      · exact d.init I hI
      · exact d'.init I hI
    · exact (d.frame.mono fun s hs I hI => hs I (List.mem_append_left _ hI)).trans
        (d'.frame.mono fun s hs I hI => hs I (List.mem_append_right _ hI))
end

end SvelteSSR.Pkg00Front11
