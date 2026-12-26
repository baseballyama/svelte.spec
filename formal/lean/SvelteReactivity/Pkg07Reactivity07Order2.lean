/-
  Annex D.1, package 07-reactivity-07: the requirements on the order of the effects of a batch.

  reactivity.effect.order-update, reactivity.inv.effect-order, reactivity.inv.update-order,
  reactivity.effect.traversal-skips-clean-branches, reactivity.effect.invalidated-during-traversal.

  The theorems speak of any state `s` with the invariant `PI` in which ProcessBatch starts and does not run out of fuel;
  `batch_pi` shows that every batch that a flush of a program processes starts in such a state.
-/
import SvelteReactivity.Pkg07Reactivity07Flow

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-! ### Records keep their place -/

/-- The kind and the place of an effect are the same in a visit and at the end of the traversal. -/
theorem trace_fin (hg : g.Acyclic) {n : Nat} {w : List Nat} {s : St V X} (i : TI w s) {e : Nat} {se : St V X} (h : (e, se) ∈ trace g n (w, s)) :
    ∃ ks t, Vis g e se ks t ∧ t.next ≤ (trav g n (w, s)).2.next ∧ se.next ≤ t.next ∧
      ∀ v < t.next, SameS (t.effs v) ((trav g n (w, s)).2.effs v) ∧ (v < se.next → SameS (se.effs v) ((trav g n (w, s)).2.effs v)) := by
  obtain ⟨_, _, _, ks, t, _, vis, _, _, _, _, g2⟩ := trace_at hg i h
  refine ⟨ks, t, vis, g2.1.next, vis.go.1.next, fun v hv => ⟨g2.1.stat v hv, fun h => (vis.go.1.stat v h).trans (g2.1.stat v hv)⟩⟩

theorem round_same (hg : g.Acyclic) (n : Nat) {s : St V X} (i : RJ g s) : ∀ v < s.next, SameS (s.effs v) ((round g n s).effs v) := by
  intro v hv
  have m := resolve_mk i
  rw [(round_effs n s).1]
  exact ((m.same v).toSameS).trans ((rtrav_go hg n i).2.1.stat v (by rw [m.next]; exact hv))

theorem rounds_same (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → ∀ v < s.next, SameS (s.effs v) ((rounds g n m s).effs v)
  | 0, s, _, v, _ => by unfold rounds; exact SameS.refl _
  | m + 1, s, i, v, hv => by
    unfold rounds; split
    · exact SameS.refl _
    · exact (round_same hg n i v hv).trans (rounds_same hg n m _ (round_rj hg n i) v (Nat.lt_of_lt_of_le hv (round_next hg n i)))

theorem starts_same (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → ∀ r ∈ starts g n m s,
    (rtrav g n r).2.next ≤ (rounds g n m s).next ∧ ∀ v < (rtrav g n r).2.next, SameS ((rtrav g n r).2.effs v) ((rounds g n m s).effs v)
  | 0, _, _, _, h => nomatch h
  | m + 1, s, i, r, h => by
    unfold starts at h
    unfold rounds
    split at h
    · exact nomatch h
    · rename_i hn
      rw [ite_eq_right hn]
      have rj := round_rj hg n i
      have re := round_effs (g := g) n s
      rcases List.mem_cons.mp h with h | h
      · subst h
        rw [← re.1, ← re.2.2.1]
        exact ⟨rounds_next hg n m _ rj, rounds_same hg n m _ rj⟩
      · exact starts_same hg n m _ rj r h

/-- A traversal visits an effect once. -/
theorem trace_nodup (hg : g.Acyclic) {n : Nat} {w : List Nat} {s : St V X} (i : TI w s) :
    (trace g n (w, s)).Pairwise (fun a b => a.1 ≠ b.1) := by
  refine (List.Pairwise.and_mem.mp (trace_order hg n w s i)).imp (fun {a b} ⟨ha, hb, h⟩ he => ?_)
  obtain ⟨a, sa⟩ := a
  obtain ⟨b, sb⟩ := b
  dsimp only at he h
  subst he
  obtain ⟨_, _, _, _, n1, p1⟩ := trace_fin hg i ha
  obtain ⟨_, _, _, _, n2, p2⟩ := trace_fin hg i hb
  have s1 := (trace_stat hg i ha).2.1
  have s2 := (trace_stat hg i hb).2.1
  rw [← ((p1 a (Nat.lt_of_lt_of_le s1 n1)).2 s1).path, ← ((p2 a (Nat.lt_of_lt_of_le s2 n2)).2 s2).path] at h
  exact Prec.irrefl _ h

theorem split_unique {α : Type} {x : Nat × α} : ∀ {l1 l2 m1 m2 : List (Nat × α)}, (m1 ++ x :: m2).Pairwise (fun a b => a.1 ≠ b.1) →
    l1 ++ x :: l2 = m1 ++ x :: m2 → l2 = m2
  | [], _, [], _, _, h => (List.cons.inj h).2
  | [], _, m :: m1, m2, hp, h => by
    have h1 := (List.cons.inj h).1
    exact absurd (congrArg (·.1) h1.symm) ((List.pairwise_cons.mp hp).1 x (List.mem_append_right _ List.mem_cons_self))
  | l :: l1, l2, [], m2, hp, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    exact absurd rfl ((List.pairwise_cons.mp hp).1 x (h2 ▸ List.mem_append_right _ List.mem_cons_self))
  | l :: l1, l2, m :: m1, m2, hp, h => split_unique (List.pairwise_cons.mp hp).2 (List.cons.inj h).2

/-- An effect that comes before `e` in tree order has no visit after that of `e`. -/
theorem visited_not_again (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RJ g r) {e : Nat} {se : St V X} {l1 l2 : List (Nat × St V X)}
    (h : rtrace g n r = l1 ++ (e, se) :: l2) {v : Nat} (hv : v < se.next) (hp : Prec (se.effs v).path (se.effs e).path) : ∀ sv, (v, sv) ∉ l2 := by
  intro sv hsv
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  have ho := trace_order hg n [0] _ ti
  have h : trace g n ([0], resolve r) = l1 ++ (e, se) :: l2 := h
  have m1 : (e, se) ∈ trace g n ([0], resolve r) := by rw [h]; exact List.mem_append_right _ List.mem_cons_self
  have m2 : (v, sv) ∈ trace g n ([0], resolve r) := by rw [h]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hsv)
  rw [h] at ho
  have hh := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 _ hsv
  obtain ⟨_, _, _, _, n1, p1⟩ := trace_fin hg ti m1
  obtain ⟨_, _, _, _, n2, p2⟩ := trace_fin hg ti m2
  have s2 := (trace_stat hg ti m2).2.1
  dsimp only at hh
  rw [← ((p2 v (Nat.lt_of_lt_of_le s2 n2)).2 s2).path, ((p1 v (Nat.lt_of_lt_of_le hv n1)).2 hv).path] at hh
  exact Prec.asymm hh hp

/-! ### The log of a batch -/

theorem rounds_log (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s →
    (rounds g n m s).log = s.log ++ (starts g n m s).flatMap (fun r => (rtrace g n r).flatMap (fun p => vlog g p.1 p.2))
  | 0, s, _ => by unfold rounds starts; exact (List.append_nil _).symm
  | m + 1, s, i => by
    unfold rounds starts
    split
    · exact (List.append_nil _).symm
    · rw [rounds_log hg n m _ (round_rj hg n i), (round_effs n s).2.2.2.2.1, List.flatMap_cons, ← List.append_assoc]
      congr 1
      obtain ⟨ti, _⟩ := rtrav_go hg n i
      refine (trace_log hg n [0] (resolve s) ti).trans ?_
      rw [show (resolve s).log = s.log by rw [resolve_eq i]]; rfl

/-- The rounds of a batch start in states with the invariant. -/
theorem starts_rj (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → ∀ r ∈ starts g n m s, RJ g r
  | 0, _, _, _, h => nomatch h
  | m + 1, s, i, r, h => by
    unfold starts at h
    split at h
    · exact nomatch h
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact i
      · exact starts_rj hg n m _ (round_rj hg n i) r h

/-- What the turn of the user effect `e` in the state `s` adds to the log. -/
def ulog (g : XGraph V X Unit) (n e : Nat) (s : St V X) : List (Ev V) := (userVisit g n s e).log.drop s.log.length

theorem uturns_log (hg : g.Acyclic) (n : Nat) : ∀ (l : List Nat) (s : St V X), UI g s → (∀ e ∈ l, e < s.next) →
    (l.foldl (userVisit g n) s).log = s.log ++ (uturns g n l s).flatMap (fun p => ulog g n p.1 p.2)
  | [], _, _, _ => (List.append_nil _).symm
  | e :: l, s, i, hl => by
    obtain ⟨a, b, _⟩ := userVisit_go hg n i (hl e List.mem_cons_self)
    obtain ⟨x, hx, _⟩ := b.1.log
    have hx : (userVisit g n s e).log = s.log ++ x := hx
    have hu : ulog g n e s = x := by unfold ulog; rw [hx, List.drop_left]
    rw [List.foldl_cons, uturns_log hg n l _ a (fun y hy => Nat.lt_of_lt_of_le (hl y (List.mem_cons_of_mem _ hy)) b.1.next)]
    show _ = s.log ++ (ulog g n e s ++ _)
    rw [hu, hx, List.append_assoc]; rfl

theorem applyAct_log (s : St V X) (a : Act V) : ∃ l, (applyAct g s a).log = s.log ++ l ∧ ∀ v, Ev.run v ∉ l := by
  unfold applyAct
  split
  · exact ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩
  · refine ⟨_, rfl, fun v h => ?_⟩
    obtain ⟨c, _, h⟩ := List.mem_flatMap.mp h
    exact tdLog_say _ _ v h

theorem commitB_log (s : St V X) : ∃ l, (commitB g s).log = s.log ++ l ∧ ∀ v, Ev.run v ∉ l := by
  have : ∀ (l : List (Act V)) (t : St V X), ∃ l', (l.foldl (applyAct g) t).log = t.log ++ l' ∧ ∀ v, Ev.run v ∉ l' := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro t
      obtain ⟨x, h1, h2⟩ := applyAct_log (g := g) t a
      obtain ⟨y, h3, h4⟩ := ih (applyAct g t a)
      exact ⟨x ++ y, by rw [List.foldl_cons, h3, h1, List.append_assoc], fun v h => (List.mem_append.mp h).elim (h2 v) (h4 v)⟩
  exact this _ (closeB s)

/-! ### The last round -/

theorem rounds_last (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RI g s → (rounds g n m s).stuck = false →
    (s.sched = [] ∧ starts g n m s = [] ∧ rounds g n m s = s) ∨ ∃ l r, starts g n m s = l ++ [r] ∧ RI g r ∧ r.sched ≠ [] ∧ (rtrav g n r).1 = [] ∧
      (rtrav g n r).2.sched = [] ∧ rounds g n m s = (rtrav g n r).2 := by
  intro m
  induction m with
  | zero =>
    intro s i hs
    left
    unfold rounds starts at *
    obtain ⟨a, b⟩ := Bool.or_eq_false_iff.mp hs
    refine ⟨by simpa using b, rfl, ?_⟩
    rw [a, b]; cases s; simp_all
  | succ m ih =>
    intro s i hs
    by_cases hn : s.sched.isEmpty = true
    · left; exact ⟨List.isEmpty_iff.mp hn, by rw [starts, ite_eq_left hn], by rw [rounds, ite_eq_left hn]⟩
    · right
      obtain ⟨e1, e2, e3, e4, e5⟩ := rounds_cont hg n m i hs hn
      rw [e1, e2]
      rcases ih _ e4 e5 with ⟨a, b, c⟩ | ⟨l, r, a, b⟩
      · refine ⟨[], s, by rw [b]; rfl, i, fun h => hn (List.isEmpty_iff.mpr h), e3, ?_⟩
        rw [c] at e5 ⊢
        rw [round_eq] at a e5 ⊢
        by_cases h : (rtrav g n s).2.sched.isEmpty = true
        · rw [ite_eq_left h] at a e5 ⊢
          refine ⟨a, ?_⟩
          have : ((rtrav g n s).2.stuck || !(rtrav g n s).1.isEmpty) = (rtrav g n s).2.stuck := by rw [e3]; simp
          rw [this]
        · rw [ite_eq_right h] at a
          exact absurd (List.append_eq_nil_iff.mp a).1 (fun hh => h (List.isEmpty_iff.mpr hh))
      · exact ⟨s :: l, r, by rw [a]; rfl, b⟩

/-! ### Requirement order-update -/

/-- **Tree order in a traversal** ([[ref:reactivity.effect.order-update]]): the visits of each traversal are in tree order, so
  the block, render and pre effects that it runs (`vlog_run`) run in that order. -/
theorem traversal_order (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) : ∀ r ∈ starts g n n (openB s),
    (rtrace g n r).Pairwise (fun a b => Prec (a.2.effs a.1).path (b.2.effs b.1).path) := fun r hr => by
  have rj := starts_rj hg n n _ (openB_rj i).1 r hr
  exact trace_order hg n [0] _ (rtrav_go hg n rj).1

/-- **The order of the user effects** ([[ref:reactivity.effect.order-update]], [[ref:reactivity.inv.effect-order]]): the user
  effects of a batch are collected by its last traversal, each once, and run in this order: tree order, with the exceptions
  that `Ord` states. -/
theorem user_order (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false) :
    collected g n s = [] ∨ ∃ l r, starts g n n (openB s) = l ++ [r] ∧ afterTrav g n s = (rtrav g n r).2 ∧
      (∀ u ∈ collected g n s, ((afterTrav g n s).effs u).kind = .user ∧ Src g (rtrace g n r) (afterTrav g n s) u) ∧
      (collected g n s).Pairwise (Ord g (rtrace g n r) (afterTrav g n s)) ∧ (collected g n s).Nodup := by
  obtain ⟨_, _, _, _, _, _, sp⟩ := process_spec hg n i
  obtain ⟨s1, _, _, ri⟩ := sp hs
  rcases rounds_last hg n n _ ri s1 with ⟨_, _, h⟩ | ⟨l, r, h1, h2, h3, h4, h5, h6⟩
  · left; unfold collected afterTrav; rw [h]; rfl
  · right
    have h6 : afterTrav g n s = (rtrav g n r).2 := h6
    refine ⟨l, r, h1, h6, ?_⟩
    obtain ⟨ti, _⟩ := rtrav_go hg n h2.toRJ
    have hc : (resolve r).coll = some [] := by rw [resolve_eq h2.toRJ]; exact h2.sc h3
    obtain ⟨L, a, b, c⟩ := trav_coll hg n [0] (resolve r) ti [] hc (fun _ h => nomatch h)
    have e : collected g n s = L := by
      unfold collected; rw [h6]
      show (trav g n ([0], resolve r)).2.coll.getD [] = L
      rw [a]; rfl
    rw [e, h6]
    refine ⟨fun u hu => ⟨(b u hu).2.2.1, (b u hu).2.2.2⟩, c, ?_⟩
    refine c.imp (fun {a b} h hab => ?_)
    subst hab
    rcases h with h | ⟨b, sb, h1, _, h3, h4, _, _, h7⟩
    · exact Prec.irrefl _ h
    · rcases h7 with h7 | h7
      · omega
      · omega

/-- **The log of a batch**: first that of the visits of its traversals, then the teardowns of the branches that the commit
  destroys, then the turns of the collected user effects, in the order of CollectedEffects. No function of a user effect is
  called in the traversals and none at all by the commit ([[ref:reactivity.effect.order-update]],
  [[ref:reactivity.inv.effect-order]]). -/
theorem batch_log (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false) : ∃ td : List (Ev V), (∀ v, Ev.run v ∉ td) ∧
    (process g n s).log = s.log ++ (starts g n n (openB s)).flatMap (fun r => (rtrace g n r).flatMap (fun p => vlog g p.1 p.2)) ++ td ++
      (uturns g n (collected g n s) (commitB g (afterTrav g n s))).flatMap (fun p => ulog g n p.1 p.2) ∧
    (uturns g n (collected g n s) (commitB g (afterTrav g n s))).map (·.1) = collected g n s ∧
    (∀ r ∈ starts g n n (openB s), ∀ e se, (e, se) ∈ rtrace g n r → ∀ v, Ev.run v ∈ vlog g e se →
      ((afterTrav g n s).effs v).kind ≠ .user) ∧
    ∀ e ∈ collected g n s, ((afterTrav g n s).effs e).kind = .user := by
  obtain ⟨_, ui, lt, _⟩ := process_spec hg n i
  have j := (openB_rj i).1
  obtain ⟨td, h1, h2⟩ := commitB_log (g := g) (afterTrav g n s)
  refine ⟨td, h2, ?_, (uturns_spec hg n _ _ ui lt).1, fun r hr e se he v hv => ?_, fun u hu => ?_⟩
  · show (afterUsers g n s).log = _
    unfold afterUsers
    rw [uturns_log hg n _ _ ui lt, h1]
    unfold afterTrav
    rw [rounds_log hg n n _ j]; rfl
  · have rj := starts_rj hg n n _ j r hr
    obtain ⟨ti, _⟩ := rtrav_go hg n rj
    have st := trace_stat hg ti he
    obtain ⟨ks, t, vis, n1, n2, sm⟩ := trace_fin hg ti he
    obtain ⟨n3, sm'⟩ := starts_same hg n n _ j r hr
    by_cases hR : Runs g e se
    · obtain ⟨l0, l1, a, b, c⟩ := (vlog_run hg st.1 st.2.1).2 hR
      rw [a] at hv
      have hv : v = e ∨ (se.next ≤ v ∧ v < (aft g e se).next ∧ ((aft g e se).effs v).kind ≠ .user) := by
        rcases List.mem_append.mp hv with hv | hv
        · exact absurd hv (b v)
        · rcases List.mem_cons.mp hv with hv | hv
          · injection hv with hv; exact Or.inl hv
          · exact c v hv
      rcases hv with hv | ⟨_, x, y⟩
      · subst hv
        have hl := Nat.lt_of_lt_of_le st.2.1 n2
        have k1 := ((sm v hl).2 st.2.1).kind
        have k2 := (sm' v (Nat.lt_of_lt_of_le hl n1)).kind
        exact fun h => hR.2.2.1 (k1.symm.trans (k2.symm.trans h))
      · have ht : t = aft g e se := vis.run hR
        rw [← ht] at x y
        have k1 := ((sm v x).1).kind
        have k2 := (sm' v (Nat.lt_of_lt_of_le x n1)).kind
        exact fun h => y (k1.symm.trans (k2.symm.trans h))
    · rw [(vlog_run hg st.1 st.2.1).1 hR] at hv; exact nomatch hv
  · rcases user_order hg n i hs with h | ⟨_, _, _, _, h, _⟩
    · rw [h] at hu; exact nomatch hu
    · exact (h u hu).1


/-! ### Requirement update-order -/

/-- **Ancestors first** ([[ref:reactivity.inv.update-order]]): when a traversal runs an effect, it has visited all the effects
  around it before, so those of them that are dirty have run; and an effect that is destroyed then does not run. -/
theorem ancestors_first (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RJ g r) {x : Nat} {sx : St V X} (h : (x, sx) ∈ rtrace g n r)
    (hr : Runs g x sx) : (sx.effs x).dead = false ∧ ∀ a, Anc sx a x → a ≠ x → ∃ l1 l2 sa, rtrace g n r = l1 ++ (a, sa) :: l2 ∧ (x, sx) ∈ l2 ∧ Live sa a := by
  refine ⟨hr.1, fun a ha hne => ?_⟩
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  rcases trace_anc hg n [0] _ ti x sx h ha hne with ⟨sa, h1, h2⟩ | ⟨y, hy, h1, h2⟩
  · obtain ⟨m, b, w', e1, e2, e3⟩ := trace_split n [0] _ h1
    refine ⟨_, _, sa, e2, ?_, h2⟩
    have h := h
    unfold rtrace at h
    rw [e2] at h
    rcases List.mem_append.mp h with h | h
    · -- `x` before `a`: not in tree order
      exfalso
      have ho := trace_order hg n [0] _ ti
      rw [e2] at ho
      have hp := (List.pairwise_append.mp ho).2.2 _ h _ List.mem_cons_self
      have h' : (x, sx) ∈ trace g n ([0], resolve r) := by rw [e2]; exact List.mem_append_left _ h
      have s1 := trace_stat hg ti h1
      have s2 := trace_stat hg ti h'
      have hal := Nat.lt_of_le_of_lt (ha.le s2.1 s2.2.1) s2.2.1
      have hpa := ha.prec s2.1 s2.2.1 hne
      -- the position of `a` is the same in both states
      obtain ⟨_, _, _, _, n1, p1⟩ := trace_fin hg ti h1
      obtain ⟨_, _, _, _, n2, p2⟩ := trace_fin hg ti h'
      have q1 := ((p1 a (Nat.lt_of_lt_of_le s1.2.1 n1)).2 s1.2.1).path
      have q2 := ((p2 a (Nat.lt_of_lt_of_le hal n2)).2 hal).path
      dsimp only at hp
      rw [← q1, q2] at hp
      exact Prec.asymm hp hpa
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (Prod.mk.inj h).1.symm hne
      · exact h
  · exfalso
    rw [List.mem_singleton] at hy; subst hy
    exact h2 (Nat.le_zero.mp (h1.le ti.wf (ti.lt _ List.mem_cons_self)))

/-- **IsDirty stops at the first dependency that changed** ([[ref:reactivity.inv.update-order]]): if one of the first
  dependencies `l` (in the order of the reads of the last run) has changed, the later ones `l'` are not looked at: the
  result and the state are those of `l` alone, whatever `l'` is, so no derived of `l'` is evaluated. -/
theorem check_stops (l l' : List (Dep (Except X V))) (d : DS V X Unit) (h : (checkDeps g l d).1 = true) :
    checkDeps g (l ++ l') d = checkDeps g l d := by
  induction l generalizing d with
  | nil => exact absurd h (by simp [checkDeps])
  | cons p l ih =>
    rw [List.cons_append, checkDeps, checkDeps] at *
    split
    · rename_i hc; rw [ite_eq_left hc] at h; exact ih _ h
    · rfl

/-! ### Requirement traversal-skips-clean-branches -/

theorem markUp_only {s : St V X} (w : WF s) {a : Nat} (ha : a < s.next) {b : Nat}
    (h : ((markUp s a).effs b).status ≠ (s.effs b).status) : Anc s b a ∧ b ≠ a := by
  obtain ⟨_, k, _, _, _, h4⟩ := markUp_spec a s w ha
  exact ⟨(h4 b h).2.1, (h4 b h).2.2⟩

/-- ResolveRoots only marks branches around the effects that are scheduled. -/
theorem resolve_only {b : Nat} : ∀ (l : List Nat) (s : St V X), WF s → (∀ e ∈ l, e < s.next) →
    let t := l.foldl (fun s e => if (s.effs e).dead || decide ((s.effs e).status = .clean) then s else markUp s e) s
    Mk s t ∧ ((t.effs b).status ≠ (s.effs b).status → ∃ e ∈ l, Anc s b e ∧ b ≠ e ∧ (s.effs e).dead = false ∧ ((s.effs e).kind ≠ .branch → (s.effs e).status ≠ .clean)) := by
  intro l
  induction l with
  | nil => exact fun s _ _ => ⟨Mk.refl s, fun h => absurd rfl h⟩
  | cons a l ih =>
    intro s w hl
    dsimp only
    rw [List.foldl_cons]
    have ha := hl a List.mem_cons_self
    have hl' : ∀ e ∈ l, e < s.next := fun e he => hl e (List.mem_cons_of_mem _ he)
    split
    · obtain ⟨h1, h2⟩ := ih s w hl'
      exact ⟨h1, fun h => let ⟨e, x, y⟩ := h2 h; ⟨e, List.mem_cons_of_mem _ x, y⟩⟩
    · rename_i hc
      have hc : (s.effs a).dead = false ∧ ¬ (s.effs a).status = .clean := by simpa using hc
      have m := (markUp_spec a s w ha).1
      obtain ⟨h1, h2⟩ := ih (markUp s a) (m.wf w) (fun e he => by rw [m.next]; exact hl' e he)
      refine ⟨m.trans h1, fun h => ?_⟩
      by_cases h3 : ((markUp s a).effs b).status = (s.effs b).status
      · obtain ⟨e, x, y, z, u, v⟩ := h2 (fun hh => h (hh.trans h3))
        refine ⟨e, List.mem_cons_of_mem _ x, m.anc.mp y, z, (m.same e).dead.symm.trans u, fun hk hh => ?_⟩
        refine v (fun hh' => hk ((m.same e).kind.symm.trans hh')) ?_
        exact ((m.st e).resolve_right (fun x => hk x.1)).trans hh
      · obtain ⟨x, y⟩ := markUp_only w ha h3
        exact ⟨a, List.mem_cons_self, x, y, hc.1, fun _ => hc.2⟩

/-- **A traversal does not enter a branch below which no effect is scheduled**
  ([[ref:reactivity.effect.traversal-skips-clean-branches]]). `b` is a branch that the batch does not skip, and no effect that
  is scheduled at the start of the round (and is not destroyed and not `clean`) is below it. Then the traversal visits no
  effect below `b`, whatever its runs write. -/
theorem skips_clean (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RI g r) {b : Nat} (hb : Live r b) (hk : (r.effs b).kind = .branch)
    (hsk : skipped r b = false)
    (hc : ∀ e ∈ r.sched, (r.effs e).dead = false → (r.effs e).status ≠ .clean → ¬ (Anc r b e ∧ b ≠ e)) :
    ∀ x sx, (x, sx) ∈ rtrace g n r → ¬ (Anc sx b x ∧ b ≠ x) := by
  obtain ⟨ti, _⟩ := rtrav_go hg n i.toRJ
  have m := resolve_mk i.toRJ
  have hcl : (r.effs b).status = .clean := by
    refine Classical.byContradiction (fun h => ?_)
    obtain ⟨k, h1, h2⟩ := i.jh b hb hk h
    rw [(skipped_iff i.wf hb.1).mpr ⟨k, h2.1, h1⟩] at hsk
    exact absurd hsk (by decide)
  have hcl' : ((resolve r).effs b).status = .clean := by
    have w : WF ({ r with sched := [] } : St V X) := i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
    obtain ⟨_, h2⟩ := resolve_only (b := b) r.sched { r with sched := [] } w (fun e he => (i.lst e (Or.inl he)).1)
    by_cases h : ((resolve r).effs b).status = (r.effs b).status
    · exact h.trans hcl
    · obtain ⟨e, he, x, y, z, u⟩ := h2 h
      exact absurd ⟨by refine Anc.of (s := { r with sched := [] }) ?_ x; rfl, y⟩ (hc e he z (u (i.lst e (Or.inl he)).2))
  refine trace_clean hg ti (by rw [m.next]; exact hb.1) ((m.same b).kind.trans hk) hcl' (fun x hx h => ?_)
  rw [List.mem_singleton] at hx; subst hx
  exact h.2 (Nat.le_zero.mp (h.1.le ti.wf (ti.lt _ List.mem_cons_self)))

/-! ### Requirement invalidated-during-traversal -/

/-- The visit of `e` in the state `se` writes a source on which `v` depended in its last run. -/
def Hits (g : XGraph V X Unit) (e : Nat) (se : St V X) (v : Nat) : Prop :=
  ∃ p ∈ (se.effs v).deps, ∃ i, p.sig = .src i ∧ (aft g e se).ds.sver i ≠ se.ds.sver i

/-- What a write in a traversal does to an effect that depends on the source. -/
theorem hit_spec {e : Nat} {se t : St V X} {ks : List Nat} (hv : Vis g e se ks t) (hr : Runs g e se) {v : Nat}
    (hl : v < se.next) (hne : v ≠ e) (hi : Inv g se.ds) (hd : DK se) (hu : ∃ l, se.upds = some l) (h : Hits g e se v)
    (hlv : (t.effs v).dead = false) :
    Wt g True False (se.effs v).kind v t ∧ ((se.effs v).status ≠ .dirty → v ∈ t.upds.getD []) := by
  obtain ⟨p, hp, i, hs, hc⟩ := h
  have ht : t = aft g e se := hv.run hr
  rw [← ht] at hc
  have hE : ¬ Vs se e v := fun h => hne h.1
  have fr := hv.go.1
  obtain ⟨a, _, b, _⟩ := fr.ds hi
  have hle : p.ver ≤ se.ds.sver i := hd v hl p hp i hs
  have hst : Stl g v t := ⟨a, p, by rw [fr.deps v hl hE]; exact hp, i, hs, by have := b i; omega⟩
  obtain ⟨l, hu⟩ := hu
  obtain ⟨l', hu'⟩ := fr.upds
  rw [hu] at hu'
  have hu' : t.upds = some (l ++ l') := hu'
  have got : Got t v → (v ∈ t.upds.getD [] ∧ (t.effs v).status ≠ .clean) := fun h => by
    unfold Got at h; rw [hu'] at h ⊢; exact h
  rcases (fr.chg hi v hl hE).2 hlv p hp i hs hc with h | h
  · exact ⟨⟨Nat.lt_of_lt_of_le hl fr.next, (fr.stat v hl).kind, fr.ncl v hl hE (by rw [h]; decide), fun _ => hst, fun h => h.elim⟩,
      fun hh => absurd h hh⟩
  · exact ⟨⟨Nat.lt_of_lt_of_le hl fr.next, (fr.stat v hl).kind, (got h).2, fun _ => hst, fun h => h.elim⟩, fun _ => (got h).1⟩

/-- What is known at a visit of a traversal of a batch. -/
theorem visit_inv (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RJ g r) (hd : DK r) {e : Nat} {se : St V X} (h : (e, se) ∈ rtrace g n r) :
    Inv g se.ds ∧ DK se ∧ ∃ l, se.upds = some l := by
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  have hi : Inv g (resolve r).ds := by rw [resolve_eq i]; exact i.ds
  obtain ⟨_, h2⟩ := trav_dk hg n [0] _ ti hi (round_dk hg n i hd).1
  obtain ⟨a, b⟩ := h2 e se h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g1, _⟩ := trace_at hg ti h
  obtain ⟨l, hu⟩ := i.upds
  obtain ⟨l', hu'⟩ := g1.1.upds
  rw [show (resolve r).upds = r.upds by rw [resolve_eq i], hu] at hu'
  exact ⟨b, a, _, hu'⟩

/-- **An effect that a write of the traversal invalidates and that is still to be visited runs in the same traversal**
  ([[ref:reactivity.effect.invalidated-during-traversal]]). `e` runs in a traversal, and `v`
  waits after it (`hW`: it is not `clean`; `write_reaches`, `Fr.got`: a write of the run that reaches `v`, directly or through deriveds,
  does that); `v`
  comes after `e` in tree order, and the branches around it that are not around `e` are not `clean`, so that the
  traversal enters them ([[ref:reactivity.effect.traversal-skips-clean-branches]]). Then the traversal visits `v` later, not `clean`, and runs it if
  IsDirty says so, and in any case if a source of `v` has changed; or `v`
  is destroyed, or it is in a branch that the batch skips at its end. -/
theorem invalidated_same_traversal (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RI g r) (hw : (rtrav g n r).1 = []) {Q D : Prop}
    {e : Nat} {se : St V X} (h : (e, se) ∈ rtrace g n r) (hr : Runs g e se) {v : Nat} (hl : Live se v) (hb : (se.effs v).kind ≠ .branch) (hu : (se.effs v).kind ≠ .user)
    (hW : ((aft g e se).effs v).dead = false → Wt g Q D (se.effs v).kind v (aft g e se)) (hp : Prec (se.effs e).path (se.effs v).path) (hc : ∀ b, Anc se b v → ¬ Anc se b e → nc se b) :
    ∃ l1 l2, rtrace g n r = l1 ++ (e, se) :: l2 ∧ ((∃ sv, (v, sv) ∈ l2 ∧ (sv.effs v).status ≠ .clean ∧
      (Runs g v sv ↔ (isDirty g v sv).1 = true) ∧ (Q ∨ D → Runs g v sv)) ∨ ((rtrav g n r).2.effs v).dead = true ∨ Hid (rtrav g n r).2 v) := by
  obtain ⟨ti, _⟩ := rtrav_go hg n i.toRJ
  obtain ⟨a, b, w', ks, t, i1, vis, i2, q1, q2, _, g2⟩ := trace_at hg ti h
  refine ⟨_, _, q1, ?_⟩
  have q2 : rtrav g n r = trav g b (ks ++ w', t) := q2
  rw [q2] at hw ⊢
  have hel : Live se e := ⟨i1.lt e List.mem_cons_self, hr.1⟩
  have hne : v ≠ e := fun h => by subst h; exact Prec.irrefl _ hp
  -- `v` is below an effect of the list
  have hR : Rch (e :: w') se v := by
    by_cases ha : Anc se e v
    · refine Or.inr (Or.inl ⟨e, List.mem_cons_self, ha, fun b h1 h2 => ?_⟩)
      by_cases hbe : b = e
      · subst hbe; exact fun h => absurd h hr.2.1
      · exact hc b h2 (fun h3 => hbe (Nat.le_antisymm (h3.le i1.wf hel.1) (h1.le i1.wf (Nat.lt_of_le_of_lt (h2.le i1.wf hl.1) hl.1))))
    · obtain ⟨c, hcw, h1, h2⟩ := i1.later hel hl hp ha
      exact Or.inr (Or.inl ⟨c, List.mem_cons_of_mem _ hcw, h1, fun b h3 h4 => hc b h4 (fun h5 => h2 (h3.trans h5))⟩)
  have hR' := vis.rch i1.wf hl.1 hR (Or.inl hne)
  cases hdt : (t.effs v).dead with
  | true => exact Or.inr (Or.inl (g2.1.dead v (Nat.lt_of_lt_of_le hl.1 vis.go.1.next) hdt |> fun x => by rw [← q2]; exact x))
  | false =>
    have ht : t = aft g e se := vis.run hr
    have hW := hW (by rw [← ht]; exact hdt)
    rw [← ht] at hW
    rcases trav_rch hg (P := fun s => Wt g Q D (se.effs v).kind v s) (fun _ fr he _ hp => hp.fr fr he) b _ t i2 hW.lt hR' hW with
      ⟨sv, x, y, _, z⟩ | h
    · have mk : (isDirty g v sv).1 = true → Runs g v sv := fun hh => ⟨y.2, by rw [z.kind]; exact hb, by rw [z.kind]; exact hu, hh⟩
      exact Or.inl ⟨sv, x, z.nc, ⟨fun hh => hh.2.2.2, mk⟩, fun hq => mk (z.dirty hg hq)⟩
    · rw [hw] at h
      rcases h with h | ⟨_, h, _⟩ | h
      · exact Or.inr (Or.inl h)
      · exact nomatch h
      · exact Or.inr (Or.inr h)

/-- `invalidated_same_traversal` for a write of `e` to a source on which `v` depends directly: `v` runs later in the traversal; or it
  is destroyed, or it is in a branch that the batch skips at its end. -/
theorem later_same_traversal (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RI g r) (hd : DK r) (hw : (rtrav g n r).1 = []) {e : Nat} {se : St V X}
    (h : (e, se) ∈ rtrace g n r) (hr : Runs g e se) {v : Nat} (hl : Live se v) (hb : (se.effs v).kind ≠ .branch) (hu : (se.effs v).kind ≠ .user)
    (hh : Hits g e se v) (hp : Prec (se.effs e).path (se.effs v).path) (hc : ∀ b, Anc se b v → ¬ Anc se b e → nc se b) :
    ∃ l1 l2, rtrace g n r = l1 ++ (e, se) :: l2 ∧ ((∃ sv, (v, sv) ∈ l2 ∧ Runs g v sv) ∨ ((rtrav g n r).2.effs v).dead = true ∨ Hid (rtrav g n r).2 v) := by
  obtain ⟨hi, hdk, hup⟩ := visit_inv hg n i.toRJ hd h
  obtain ⟨_, _, _, ks, t, i1, vis, _⟩ := trace_at hg (rtrav_go hg n i.toRJ).1 h
  have hne : v ≠ e := fun h => by subst h; exact Prec.irrefl _ hp
  have ht : t = aft g e se := vis.run hr
  obtain ⟨l1, l2, a, b⟩ := invalidated_same_traversal hg n i hw (Q := True) (D := False) h hr hl hb hu (fun hdt => by
    rw [← ht] at hdt ⊢; exact (hit_spec vis hr hl.1 hne hi hdk hup hh hdt).1) hp hc
  exact ⟨l1, l2, a, b.imp (fun ⟨sv, x, _, _, y⟩ => ⟨sv, x, y (Or.inl trivial)⟩) id⟩

/-! ### The next batch -/

/-- An effect of TraversalUpdates that is not `clean` at the end of the traversals waits in the next batch. -/
theorem upds_due (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) {v : Nat} (hv : v ∈ (afterTrav g n s).upds.getD [])
    (hs : ((afterTrav g n s).effs v).status ≠ .clean) : Due (process g n s) v ∧ (process g n s).bopen = true ∧
      v ∈ keys (commitB g (afterTrav g n s)).unproc := by
  obtain ⟨rj, ui, lt, ui2, pi, _⟩ := process_spec hg n i
  have hl := (rj.lst v (Or.inr (Or.inr (Or.inl hv)))).1
  have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  have g1 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := (acts_foldl (g := g) _ _ w rj.acl).1
  have h1 := g1.1.un v ((closeB_keys _ v).mpr ⟨hv, hs⟩)
  have g2 := (users_go hg n _ _ ui lt).2.1
  have h2 : v ∈ keys (process g n s).unproc := g2.1.un v h1
  refine ⟨⟨Nat.lt_of_lt_of_le hl (Nat.le_trans g1.1.next g2.1.next), Or.inl h2⟩, pi.opn (Or.inl (fun h => ?_)), h1⟩
  rw [h] at h2; exact nomatch h2

/-- **An effect that a write of the traversal invalidates and that the traversal does not visit any more runs in the next batch
  of the flush, after the user effects** ([[ref:reactivity.effect.invalidated-during-traversal]],
  [[ref:reactivity.effect.traversal-skips-clean-branches]]). `e` runs in the last traversal of the batch (`hlast`), and `v` waits after
  it (`hW`) in TraversalUpdates (`hin`), as `write_reaches` and `Fr.got` say for a write of the run that reaches `v`, directly or through
  deriveds; `v` has no visit after that of `e`: it has been visited
  (`visited_not_again`), or it is in a branch that the traversal does not enter (`skips_clean`). Then:
  * the functions of effects called in the rest of the traversals, in the commit and in the user effects do not include that
    of `v` (if `v` is a block effect, a user effect may re-run it: [[ref:reactivity.effect.eager-block]]);
  * the next batch is not null, so the flush processes it (`batches`), and `v` waits in it;
  * if that batch does not run out of fuel, one of its traversals visits `v` while it is not `clean`, and runs it if
    IsDirty says so, and in any case if a source of `v` has changed and `v` is not a block effect; or `v` is destroyed by then. -/
theorem invalidated_next_batch (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false)
    {Q D : Prop} {r : St V X} (hr0 : r ∈ starts g n n (openB s)) (hlast : afterTrav g n s = (rtrav g n r).2)
    {e : Nat} {se : St V X} {l1 l2 : List (Nat × St V X)} (h : rtrace g n r = l1 ++ (e, se) :: l2) (hr : Runs g e se)
    {v : Nat} (hl : Live se v) (hb : (se.effs v).kind ≠ .branch) (hu : (se.effs v).kind ≠ .user)
    (hW : ((aft g e se).effs v).dead = false → Wt g Q D (se.effs v).kind v (aft g e se) ∧ v ∈ (aft g e se).upds.getD []) (hn : ∀ sv, (v, sv) ∉ l2) :
    ((afterTrav g n s).effs v).dead = true ∨
    (NR v (aft g e se) (commitB g (afterTrav g n s)) ∧ ((se.effs v).kind ≠ .block → NR v (aft g e se) (process g n s)) ∧
      (process g n s).bopen = true ∧ Due (process g n s) v ∧
      ((process g n (process g n s)).stuck = false →
        (∃ r' ∈ starts g n n (openB (process g n s)), ∃ sv, (v, sv) ∈ rtrace g n r' ∧ (sv.effs v).status ≠ .clean ∧
          (Runs g v sv ↔ (isDirty g v sv).1 = true) ∧ (Q → (se.effs v).kind ≠ .block → Runs g v sv)) ∨
        ((commitB g (afterTrav g n (process g n s))).effs v).dead = true)) := by
  obtain ⟨rj, ui, lt, ui2, pi, _⟩ := process_spec hg n i
  have rj0 := starts_rj hg n n _ (openB_rj i).1 r hr0
  obtain ⟨ti, _⟩ := rtrav_go hg n rj0
  have hm : (e, se) ∈ rtrace g n r := by rw [h]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨a, b, w', ks, t, i1, vis, i2, q1, q2, _, g2⟩ := trace_at hg ti hm
  -- the rest of the trace is the same list
  have hsp : l2 = trace g b (ks ++ w', t) := by
    have hq : l1 ++ (e, se) :: l2 = trace g a ([0], resolve r) ++ (e, se) :: trace g b (ks ++ w', t) := h.symm.trans q1
    exact split_unique (hq ▸ h ▸ trace_nodup hg ti) hq
  have hnv : ¬ (v ≠ e ∧ Vd g b (ks ++ w', t) v) := by
    rintro ⟨_, sv, x, _⟩; exact hn sv (by rw [hsp]; exact x)
  have q2 : (rtrav g n r).2 = (trav g b (ks ++ w', t)).2 := congrArg (·.2) q2
  have g2 : Go g (fun v => v ≠ e ∧ Vd g b (ks ++ w', t) v) t (afterTrav g n s) := by rw [hlast]; exact g2
  have ht : t = aft g e se := vis.run hr
  cases hdT : ((afterTrav g n s).effs v).dead with
  | true => exact Or.inl rfl
  | false =>
    right
    have hdt : (t.effs v).dead = false := (live_mono g2.1 (Nat.lt_of_lt_of_le hl.1 vis.go.1.next) ⟨Nat.lt_of_lt_of_le hl.1 (Nat.le_trans vis.go.1.next g2.1.next), hdT⟩).2
    obtain ⟨hW, hin⟩ := hW (by rw [← ht]; exact hdt)
    rw [← ht] at hW hin
    have hT := hW.fr g2.1 hnv
    have hinT : v ∈ (afterTrav g n s).upds.getD [] := by
      obtain ⟨l, x⟩ := g2.1.upds
      cases hu : t.upds with
      | none => rw [hu] at hin; exact nomatch hin
      | some u => rw [hu] at hin x; rw [x]; exact List.mem_append_left _ hin
    obtain ⟨due, bo, _⟩ := upds_due hg n i hinT hT.nc
    have nr1 : NR v (aft g e se) (afterTrav g n s) := by rw [← ht]; exact g2.1.nr hnv (Or.inl hW.lt)
    have nr2 : NR v (afterTrav g n s) (commitB g (afterTrav g n s)) := by
      obtain ⟨l, x, y⟩ := commitB_log (g := g) (afterTrav g n s)
      exact ⟨l, x, y v⟩
    have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
    have g3 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := (acts_foldl (g := g) _ _ w rj.acl).1
    have g4 := (users_go hg n _ _ ui lt).2.1
    have hvC : v < (commitB g (afterTrav g n s)).next := Nat.lt_of_lt_of_le hT.lt g3.1.next
    have hkC : ((commitB g (afterTrav g n s)).effs v).kind = (se.effs v).kind := (g3.1.stat v hT.lt).kind.trans hT.kind
    have hEu : (se.effs v).kind ≠ .block → ¬ Eu (· ∈ collected g n s) (afterUsers g n s) v := by
      intro hk hh
      rcases hh with hh | hh
      · have := (batch_log hg n i hs)
        obtain ⟨_, _, _, _, _, cu⟩ := this
        exact hu (hT.kind.symm.trans (cu v hh))
      · exact hk (hkC.symm.trans ((g4.1.stat v hvC).kind.symm.trans hh.2))
    refine ⟨nr1.trans nr2, fun hk => ?_, bo, due, fun hs' => ?_⟩
    · have : NR v (commitB g (afterTrav g n s)) (afterUsers g n s) := g4.1.nr (hEu hk) (Or.inl hvC)
      exact (nr1.trans nr2).trans this
    · have hk' : ((process g n s).effs v).kind = (se.effs v).kind := (g4.1.stat v hvC).kind.trans hkC
      rcases due_visit hg n pi hs' due (by rw [hk']; exact hb) (by rw [hk']; exact hu) with ⟨r', hr', sv, x1, x2, x3, x4⟩ | hx
      · refine Or.inl ⟨r', hr', sv, x1, x3, x2, fun q hk => x4 (Or.inl ?_)⟩
        have c1 : Stl g v (commitB g (afterTrav g n s)) := by
          obtain ⟨y1, p, y2, j, y3, y4⟩ := hT.stl q
          obtain ⟨z1, _, z2, _⟩ := g3.1.ds y1
          exact ⟨z1, p, by rw [commitB_deps]; exact y2, j, y3, Nat.lt_of_lt_of_le y4 (z2 j)⟩
        have c2 : Stl g v (nz (commitB g (afterTrav g n s))) := c1.of rfl rfl
        exact (c2.fr g4.1 hvC (hEu hk)).of rfl rfl
      · exact Or.inr hx

/-- `invalidated_next_batch` for a write of `e` to a source on which `v` depends directly, when `v` was not `dirty` already: `v` runs in the
  next batch (for a block effect: is visited there while it is not `clean`), or it is destroyed by then. -/
theorem visited_next_batch (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hdk : DK s) (hs : (process g n s).stuck = false)
    {r : St V X} (hr0 : r ∈ starts g n n (openB s)) (hlast : afterTrav g n s = (rtrav g n r).2)
    {e : Nat} {se : St V X} {l1 l2 : List (Nat × St V X)} (h : rtrace g n r = l1 ++ (e, se) :: l2) (hr : Runs g e se)
    {v : Nat} (hl : Live se v) (hne : v ≠ e) (hb : (se.effs v).kind ≠ .branch) (hu : (se.effs v).kind ≠ .user)
    (hh : Hits g e se v) (hnd : (se.effs v).status ≠ .dirty) (hn : ∀ sv, (v, sv) ∉ l2) :
    ((afterTrav g n s).effs v).dead = true ∨
    (NR v (aft g e se) (commitB g (afterTrav g n s)) ∧ ((se.effs v).kind ≠ .block → NR v (aft g e se) (process g n s)) ∧
      (process g n s).bopen = true ∧ Due (process g n s) v ∧
      ((process g n (process g n s)).stuck = false →
        (∃ r' ∈ starts g n n (openB (process g n s)), ∃ sv, (v, sv) ∈ rtrace g n r' ∧ (sv.effs v).status ≠ .clean ∧
          ((se.effs v).kind ≠ .block → Runs g v sv)) ∨
        ((commitB g (afterTrav g n (process g n s))).effs v).dead = true)) := by
  have rj0 := starts_rj hg n n _ (openB_rj i).1 r hr0
  have dk0 := (rounds_dk hg n n _ (openB_rj i).1 (process_dk hg n i hdk).1).2 r hr0
  have hm : (e, se) ∈ rtrace g n r := by rw [h]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hi, hd, hup⟩ := visit_inv hg n rj0 dk0 hm
  obtain ⟨_, _, _, ks, t, i1, vis, _⟩ := trace_at hg (rtrav_go hg n rj0).1 hm
  have ht : t = aft g e se := vis.run hr
  rcases invalidated_next_batch hg n i hs (Q := True) (D := False) hr0 hlast h hr hl hb hu (fun hdt => by
    rw [← ht] at hdt ⊢
    obtain ⟨a, b⟩ := hit_spec vis hr hl.1 hne hi hd hup hh hdt
    exact ⟨a, b hnd⟩) hn with h | ⟨a, b, c, d, f⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, c, d, fun hs' => (f hs').imp (fun ⟨r', x, sv, y, z, _, u⟩ => ⟨r', x, sv, y, z, u trivial⟩) id⟩

end SvelteReactivity.Pkg07Reactivity07
