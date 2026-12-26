/-
  Annex D.1, package 07-reactivity-07: what `Ord`, `invalidated_next_batch` and `user_sees_dom` leave open.

  * `created_first`: the user effects that a run of the traversal creates are really collected before those that the
    traversal collects later (`Ord` only allows it), so before those below a block that existed before it re-ran.
  * `invalidated_later`: an invalidated effect that has no visit any more, for every traversal of the batch and not only
    for the last one.
  * `template_updates`: the visit of a template effect that runs updates the texts, and they stay so.

  Clause references: sec-traverseeffecttree, sec-processbatch, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity07Order4

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-! ### The order of the user effects that a run creates -/

/-- **A user effect that a run of the traversal creates is collected at once** ([[ref:reactivity.effect.order-update]]): it is
  in CollectedEffects before every user effect `w` that is created later, and before every user effect `w` that existed
  when the traversal started and that the traversal has not visited yet. -/
theorem created_first (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false)
    {l : List (St V X)} {r : St V X} (hr0 : starts g n n (openB s) = l ++ [r])
    {b : Nat} {sb : St V X} {l1 l2 : List (Nat × St V X)} (h : rtrace g n r = l1 ++ (b, sb) :: l2) (hr : Runs g b sb)
    {u : Nat} (hu : sb.next ≤ u) (hu' : u < (aft g b sb).next) (hk : ((aft g b sb).effs u).kind = .user)
    {w : Nat} (hw : w ∈ collected g n s)
    (hw' : (aft g b sb).next ≤ w ∨ (w < r.next ∧ ∀ sw, (w, sw) ∉ l1)) :
    ∃ m1 m2, collected g n s = m1 ++ m2 ∧ u ∈ m1 ∧ u ∉ m2 ∧ w ∈ m2 ∧ w ∉ m1 := by
  obtain ⟨_, _, _, _, _, _, sp⟩ := process_spec hg n i
  obtain ⟨s1, _, _, ri⟩ := sp hs
  have hlast : ∃ r', starts g n n (openB s) = l ++ [r'] ∧ RI g r' ∧ r'.sched ≠ [] ∧ afterTrav g n s = (rtrav g n r').2 := by
    rcases rounds_last hg n n _ ri s1 with ⟨_, h, _⟩ | ⟨l', r', h1, h2, h3, _, _, h6⟩
    · rw [hr0] at h; simp at h
    · have := (List.append_inj' (hr0.symm.trans h1) rfl).1
      subst this
      exact ⟨r', h1, h2, h3, h6⟩
  obtain ⟨r', h1, h2, h3, h6⟩ := hlast
  have : r' = r := by
    have := (List.append_inj' (hr0.symm.trans h1) rfl).2
    exact (List.cons.inj this).1.symm
  subst this
  obtain ⟨ti, _⟩ := rtrav_go hg n h2.toRJ
  have hc : (resolve r').coll = some [] := by rw [resolve_eq h2.toRJ]; exact h2.sc h3
  have hnx : (resolve r').next = r'.next := (resolve_mk h2.toRJ).next
  have hm : (b, sb) ∈ trace g n ([0], resolve r') := by
    show (b, sb) ∈ rtrace g n r'
    rw [h]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨a, m, w', e1, e2, e3⟩ := trace_split n [0] _ hm
  -- the part before the visit of `b`
  have hl1 : l1 = trace g a ([0], resolve r') := by
    have hq : l1 ++ (b, sb) :: l2 = trace g a ([0], resolve r') ++ (b, sb) :: trace g m (tstep g (b :: w', sb)) := h.symm.trans e2
    have hl := split_unique (by rw [← hq, ← h]; exact trace_nodup hg ti) hq
    rw [hl] at hq
    exact List.append_cancel_right hq
  obtain ⟨La, a1, a2, _⟩ := trav_coll hg a [0] (resolve r') ti [] hc (fun _ h => nomatch h)
  have ta := (trav_ind hg (P := fun _ _ => True) (Q := fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) a [0] _ ti trivial).1
  rw [e1] at a1 a2 ta
  rw [List.nil_append] at a1
  dsimp only at a1 a2 ta
  have hsn := (trace_stat hg ti hm).2.2.1
  rw [hnx] at hsn
  have hwa : w ∉ La := by
    intro hin
    obtain ⟨_, x, _, y⟩ := a2 w hin
    rcases y with ⟨sw, y, _⟩ | ⟨b', sb', y1, _, y2, _⟩
    · rcases hw' with hw' | hw'
      · have := (rerun_go (g := g) hg b ((isDirty_soft hg b sb).go ta.wf).2 (((isDirty_soft hg b sb).go ta.wf).live ⟨ta.lt b List.mem_cons_self, hr.1⟩)).1.next
        rw [(isDirty_same (g := g) b sb).1] at this
        have hw' : (rerun g b (isDirty g b sb).2).next ≤ w := hw'
        omega
      · exact hw'.2 sw (by rw [hl1]; exact y)
    · rcases hw' with hw' | hw'
      · have := (rerun_go (g := g) hg b ((isDirty_soft hg b sb).go ta.wf).2 (((isDirty_soft hg b sb).go ta.wf).live ⟨ta.lt b List.mem_cons_self, hr.1⟩)).1.next
        rw [(isDirty_same (g := g) b sb).1] at this
        have hw' : (rerun g b (isDirty g b sb).2).next ≤ w := hw'
        omega
      · have hm' : (b', sb') ∈ trace g n ([0], resolve r') := by rw [e2]; exact List.mem_append_left _ y1
        have := (trace_stat hg ti hm').2.2.1
        rw [hnx] at this
        omega
  -- the visit of `b`
  obtain ⟨ks, t, heq, vis⟩ := tstep_vis hg (w := w') ta.wf (ta.lt b List.mem_cons_self)
  have ht : t = aft g b sb := vis.run hr
  have w1 := (isDirty_soft hg b sb).go ta.wf
  obtain ⟨Lb, nu⟩ := rerun_coll hg b w1.2 (w1.live ⟨ta.lt b List.mem_cons_self, hr.1⟩)
  have c1 : t.coll = some (La ++ Lb) := by
    rw [ht]
    refine nu.coll.trans ?_
    rw [(isDirty_same (g := g) b sb).2.2.2, a1]; rfl
  have hut : u ∈ La ++ Lb := by
    have := (vis.go.1.fresh u hu (by rw [ht]; exact hu') (by rw [ht]; exact hk)).2
    unfold Listed at this
    rw [c1] at this
    exact this
  have hwt : w ∉ La ++ Lb := by
    intro hin
    rcases List.mem_append.mp hin with hin | hin
    · exact hwa hin
    · obtain ⟨x, y, _⟩ := nu.mem w hin
      rw [(isDirty_same (g := g) b sb).1] at x
      rcases hw' with hw' | hw'
      · have hw' : (rerun g b (isDirty g b sb).2).next ≤ w := hw'
        omega
      · omega
  -- the rest of the traversal
  have hlt : ∀ v ∈ La ++ Lb, v < t.next := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact Nat.lt_of_lt_of_le (a2 v hv).2.1 vis.go.1.next
    · rw [ht]; exact (nu.mem v hv).2.1
  obtain ⟨Lc, d1, d2, _⟩ := trav_coll hg m (ks ++ w') t (vis.ti ta) _ c1 hlt
  have hcol : collected g n s = (La ++ Lb) ++ Lc := by
    unfold collected
    rw [h6]
    show (trav g n ([0], resolve r')).2.coll.getD [] = _
    rw [e3, heq, d1]; rfl
  refine ⟨La ++ Lb, Lc, hcol, hut, fun hh => (d2 u hh).1 hut, ?_, hwt⟩
  rw [hcol] at hw
  exact (List.mem_append.mp hw).resolve_left hwt

/-- **The user effects that a block effect creates when it re-runs come before the user effects below that block that existed
  before** ([[ref:reactivity.effect.order-update]]): `u` is created by the re-run of `b` in the last traversal of the batch, and
  `w`, which is below `b`, existed at the start of the traversal. (The theorem holds for every effect `b`; the effects that
  were below an effect that is not a block are destroyed when it re-runs: `rerun_drops`.) -/
theorem block_new_first (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false)
    {l : List (St V X)} {r : St V X} (hr0 : starts g n n (openB s) = l ++ [r])
    {b : Nat} {sb : St V X} (h : (b, sb) ∈ rtrace g n r) (hr : Runs g b sb)
    {u : Nat} (hu : sb.next ≤ u) (hu' : u < (aft g b sb).next) (hk : ((aft g b sb).effs u).kind = .user)
    {w : Nat} (hw : w ∈ collected g n s) (hwr : w < r.next) (hbw : Anc sb b w) (hne : b ≠ w) :
    ∃ m1 m2, collected g n s = m1 ++ m2 ∧ u ∈ m1 ∧ u ∉ m2 ∧ w ∈ m2 ∧ w ∉ m1 := by
  obtain ⟨l1, l2, hsp⟩ := List.append_of_mem h
  refine created_first hg n i hs hr0 hsp hr hu hu' hk hw (Or.inr ⟨hwr, fun sw hsw => ?_⟩)
  have rj := starts_rj hg n n _ (openB_rj i).1 r (by rw [hr0]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨ti, _⟩ := rtrav_go hg n rj
  have ho := trace_order hg n [0] _ ti
  have hsp' : trace g n ([0], resolve r) = l1 ++ (b, sb) :: l2 := hsp
  have hm : (w, sw) ∈ trace g n ([0], resolve r) := by rw [hsp']; exact List.mem_append_left _ hsw
  rw [hsp'] at ho
  have hp := (List.pairwise_append.mp ho).2.2 _ hsw _ List.mem_cons_self
  dsimp only at hp
  have s1 := trace_stat hg ti h
  have s2 := trace_stat hg ti hm
  have hwn : w < (resolve r).next := by rw [(resolve_mk rj).next]; exact hwr
  have hwb : w < sb.next := Nat.lt_of_lt_of_le hwn s1.2.2.1
  have hpb := hbw.prec s1.1 hwb hne
  rw [(s2.2.2.2 w hwn).1.path, ← (s1.2.2.2 w hwn).1.path] at hp
  exact Prec.asymm hp hpb

/-! ### An invalidated effect without another visit in its traversal -/

/-- What becomes of an effect of TraversalUpdates in the traversals that follow. -/
theorem rounds_or (hg : g.Acyclic) (n : Nat) {Q D : Prop} {k : Kd} (hk : k ≠ .branch) {v : Nat} : ∀ (m : Nat) (s : St V X), RI g s →
    (rounds g n m s).stuck = false → Wt g Q D k v s → v ∈ s.upds.getD [] →
    (∃ r ∈ starts g n m s, ∃ sv, (v, sv) ∈ rtrace g n r ∧ (sv.effs v).dead = false ∧ Wt g Q D k v sv) ∨
      (Wt g Q D k v (rounds g n m s) ∧ v ∈ (rounds g n m s).upds.getD [] ∧ NR v s (rounds g n m s)) := by
  intro m
  induction m with
  | zero =>
    intro s _ _ h hu
    right
    unfold rounds
    exact ⟨h.of rfl rfl rfl rfl rfl, hu, NR.of (NR.refl v s) rfl⟩
  | succ m ih =>
    intro s i hs h hu
    by_cases hn : s.sched.isEmpty = true
    · right; rw [rounds, ite_eq_left hn]; exact ⟨h, hu, NR.refl v s⟩
    · obtain ⟨e1, e2, _, e4, e5⟩ := rounds_cont hg n m i hs hn
      rw [e1, e2]
      obtain ⟨ti, gg⟩ := rtrav_go hg n i.toRJ
      have hr := h.resolve i.toRJ hk
      by_cases hvd : Vd g n ([0], resolve s) v
      · obtain ⟨sv, a, _, b⟩ := hvd
        exact Or.inl ⟨s, List.mem_cons_self, sv, a, b, visit_wt hg ti hr a⟩
      · have re := round_effs (g := g) n s
        have h2 : Wt g Q D k v (round g n s) :=
          (hr.fr gg.1 hvd).of re.2.2.1 (by rw [re.1]) (by rw [re.1]) (by rw [re.1]) re.2.2.2.1
        have hu2 : v ∈ (round g n s).upds.getD [] := by
          rw [re.2.2.2.2.2]
          obtain ⟨x, hx⟩ := gg.1.upds
          rw [show (resolve s).upds = s.upds by rw [resolve_eq i.toRJ]] at hx
          cases hsu : s.upds with
          | none => rw [hsu] at hu; exact nomatch hu
          | some y => rw [hsu] at hu hx; rw [hx]; exact List.mem_append_left _ hu
        have nr : NR v s (round g n s) := by
          have h3 : NR v (resolve s) (rtrav g n s).2 := gg.1.nr hvd (Or.inl hr.lt)
          have h4 : NR v s (rtrav g n s).2 := by
            obtain ⟨x, y, z⟩ := h3
            exact ⟨x, by rw [y, resolve_eq i.toRJ], z⟩
          exact h4.of re.2.2.2.2.1
        rcases ih _ e4 e5 h2 hu2 with ⟨r, a, b⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨r, List.mem_cons_of_mem _ a, b⟩
        · exact Or.inr ⟨a, b, nr.trans c⟩

/-- The traversals that follow a traversal of the batch. -/
theorem starts_tail (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RI g s → (rounds g n m s).stuck = false →
    ∀ (m1 : List (St V X)) (r : St V X) (m2 : List (St V X)), starts g n m s = m1 ++ r :: m2 →
    RI g r ∧ ∃ m', m2 = starts g n m' (round g n r) ∧ rounds g n m s = rounds g n m' (round g n r) ∧ RI g (round g n r)
  | 0, _, _, _, m1, r, m2, h => by unfold starts at h; simp at h
  | m + 1, s, i, hs, m1, r, m2, h => by
    by_cases hn : s.sched.isEmpty = true
    · unfold starts at h; rw [ite_eq_left hn] at h; simp at h
    · obtain ⟨e1, e2, _, e4, e5⟩ := rounds_cont hg n m i hs hn
      rw [e2] at h
      cases m1 with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨i, m, rfl, e1, e4⟩
      | cons a m1 =>
        obtain ⟨x, m', y, z, u⟩ := starts_tail hg n m _ e4 e5 m1 r m2 (List.cons.inj h).2
        exact ⟨x, m', y, by rw [e1]; exact z, u⟩

/-- **An effect that a write of a traversal invalidates and that this traversal does not visit any more**
  ([[ref:reactivity.effect.invalidated-during-traversal]], [[ref:reactivity.effect.traversal-skips-clean-branches]]), for every
  traversal `r` of the batch. `e` runs in the traversal, `v` waits after it in TraversalUpdates, and has no visit after that of
  `e`. Then `v` is visited, not `clean`, by a later traversal of the same batch (there is one only if an effect invalidated
  itself), or its function is not called in the rest of the batch, before the user effects and (if it is not a block
  effect) during them, and `v` waits in the next batch, which is not null: `due_visit` gives its visit there. So `v` is never
  lost, and if no later traversal visits it, it runs after the user effects of the batch. -/
theorem invalidated_later (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false)
    {Q D : Prop} {m1 m2 : List (St V X)} {r : St V X} (hr0 : starts g n n (openB s) = m1 ++ r :: m2)
    {e : Nat} {se : St V X} {l1 l2 : List (Nat × St V X)} (h : rtrace g n r = l1 ++ (e, se) :: l2) (hr : Runs g e se)
    {v : Nat} (hl : Live se v) (hb : (se.effs v).kind ≠ .branch) (hu : (se.effs v).kind ≠ .user)
    (hW : ((aft g e se).effs v).dead = false → Wt g Q D (se.effs v).kind v (aft g e se) ∧ v ∈ (aft g e se).upds.getD []) (hn : ∀ sv, (v, sv) ∉ l2) :
    ((afterTrav g n s).effs v).dead = true ∨
    (∃ r' ∈ m2, ∃ sv, (v, sv) ∈ rtrace g n r' ∧ (sv.effs v).status ≠ .clean ∧ (Runs g v sv ↔ (isDirty g v sv).1 = true) ∧ (Q ∨ D → Runs g v sv)) ∨
    (NR v (aft g e se) (commitB g (afterTrav g n s)) ∧ ((se.effs v).kind ≠ .block → NR v (aft g e se) (process g n s)) ∧
      (process g n s).bopen = true ∧ Due (process g n s) v ∧ ((process g n s).effs v).kind = (se.effs v).kind ∧
      (Q → (se.effs v).kind ≠ .block → Stl g v (process g n s))) := by
  obtain ⟨rj, ui, lt, ui2, pi, _, sp⟩ := process_spec hg n i
  obtain ⟨st1, _, _, ri⟩ := sp hs
  obtain ⟨rir, m', hm2, hrest, rir'⟩ := starts_tail hg n n _ ri st1 m1 r m2 hr0
  have hrest : afterTrav g n s = rounds g n m' (round g n r) := hrest
  obtain ⟨ti, _⟩ := rtrav_go hg n rir.toRJ
  have hm : (e, se) ∈ rtrace g n r := by rw [h]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨a, b, w', ks, t, i1, vis, i2, q1, q2, _, g2⟩ := trace_at hg ti hm
  have hsp : l2 = trace g b (ks ++ w', t) := by
    have hq : l1 ++ (e, se) :: l2 = trace g a ([0], resolve r) ++ (e, se) :: trace g b (ks ++ w', t) := h.symm.trans q1
    exact split_unique (hq ▸ h ▸ trace_nodup hg ti) hq
  have hnv : ¬ (v ≠ e ∧ Vd g b (ks ++ w', t) v) := by
    rintro ⟨_, sv, x, _⟩; exact hn sv (by rw [hsp]; exact x)
  have g2 : Go g (fun v => v ≠ e ∧ Vd g b (ks ++ w', t) v) t (rtrav g n r).2 := g2
  have ht : t = aft g e se := vis.run hr
  have re := round_effs (g := g) n r
  -- `v` is destroyed, or not
  have grow : ∀ v < (rtrav g n r).2.next, ((rtrav g n r).2.effs v).dead = true → ((afterTrav g n s).effs v).dead = true := by
    intro v hv hd
    rw [hrest]
    have : ∀ (m : Nat) (x : St V X), RJ g x → v < x.next → (x.effs v).dead = true → ((rounds g n m x).effs v).dead = true := by
      intro m
      induction m with
      | zero => intro x _ _ h; unfold rounds; exact h
      | succ m ih =>
        intro x j hx h
        unfold rounds; split
        · exact h
        · refine ih _ (round_rj hg n j) (Nat.lt_of_lt_of_le hx (round_next hg n j)) ?_
          rw [(round_effs n x).1]
          have mk := resolve_mk j
          exact (rtrav_go hg n j).2.1.dead v (by rw [mk.next]; exact hx) ((mk.same v).dead.trans h)
    exact this m' _ rir'.toRJ (by rw [re.2.2.1]; exact hv) (by rw [re.1]; exact hd)
  cases hdT : ((afterTrav g n s).effs v).dead with
  | true => exact Or.inl rfl
  | false =>
    right
    have hlt : v < t.next := Nat.lt_of_lt_of_le hl.1 vis.go.1.next
    have hdr : ((rtrav g n r).2.effs v).dead = false := by
      cases hh : ((rtrav g n r).2.effs v).dead with
      | false => rfl
      | true => exact absurd ((grow v (Nat.lt_of_lt_of_le hlt g2.1.next) hh).symm.trans hdT) (by decide)
    have hdt : (t.effs v).dead = false := (live_mono g2.1 hlt ⟨Nat.lt_of_lt_of_le hlt g2.1.next, hdr⟩).2
    obtain ⟨hW, hin⟩ := hW (by rw [← ht]; exact hdt)
    rw [← ht] at hW hin
    have hT := hW.fr g2.1 hnv
    have hinT : v ∈ (rtrav g n r).2.upds.getD [] := by
      obtain ⟨l, x⟩ := g2.1.upds
      cases hu : t.upds with
      | none => rw [hu] at hin; exact nomatch hin
      | some u => rw [hu] at hin x; rw [x]; exact List.mem_append_left _ hin
    have nr0 : NR v (aft g e se) (round g n r) := by
      rw [← ht]; exact (g2.1.nr hnv (Or.inl hW.lt)).of re.2.2.2.2.1
    have hstk : (rounds g n m' (round g n r)).stuck = false := by rw [← hrest]; exact st1
    rcases rounds_or hg n hb m' (round g n r) rir' hstk
      (hT.of re.2.2.1 (by rw [re.1]) (by rw [re.1]) (by rw [re.1]) re.2.2.2.1) (by rw [re.2.2.2.2.2]; exact hinT) with
      ⟨r', x, sv, y, z, wz⟩ | ⟨hF, hinF, nr1⟩
    · left
      have mk : (isDirty g v sv).1 = true → Runs g v sv := fun hh => ⟨z, by rw [wz.kind]; exact hb, by rw [wz.kind]; exact hu, hh⟩
      exact ⟨r', by rw [hm2]; exact x, sv, y, wz.nc, ⟨fun hh => hh.2.2.2, mk⟩, fun hq => mk (wz.dirty hg hq)⟩
    · right
      rw [← hrest] at hF hinF nr1
      obtain ⟨due, bo, _⟩ := upds_due hg n i hinF hF.nc
      have nr2 : NR v (afterTrav g n s) (commitB g (afterTrav g n s)) := by
        obtain ⟨l, x, y⟩ := commitB_log (g := g) (afterTrav g n s)
        exact ⟨l, x, y v⟩
      have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
      have g3 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := (acts_foldl (g := g) _ _ w rj.acl).1
      have g4 := (users_go hg n _ _ ui lt).2.1
      have hvC : v < (commitB g (afterTrav g n s)).next := Nat.lt_of_lt_of_le hF.lt g3.1.next
      have hkC : ((commitB g (afterTrav g n s)).effs v).kind = (se.effs v).kind := (g3.1.stat v hF.lt).kind.trans hF.kind
      have hEu : (se.effs v).kind ≠ .block → ¬ Eu (· ∈ collected g n s) (afterUsers g n s) v := by
        intro hk hh
        rcases hh with hh | hh
        · obtain ⟨_, _, _, _, _, cu⟩ := batch_log hg n i hs
          exact hu (hF.kind.symm.trans (cu v hh))
        · exact hk (hkC.symm.trans ((g4.1.stat v hvC).kind.symm.trans hh.2))
      refine ⟨(nr0.trans nr1).trans nr2, fun hk => ?_, bo, due, (g4.1.stat v hvC).kind.trans hkC, fun q hk => ?_⟩
      · have : NR v (commitB g (afterTrav g n s)) (afterUsers g n s) := g4.1.nr (hEu hk) (Or.inl hvC)
        exact ((nr0.trans nr1).trans nr2).trans this
      · have c1 : Stl g v (commitB g (afterTrav g n s)) := by
          obtain ⟨y1, p, y2, j, y3, y4⟩ := hF.stl q
          obtain ⟨z1, _, z2, _⟩ := g3.1.ds y1
          exact ⟨z1, p, by rw [commitB_deps]; exact y2, j, y3, Nat.lt_of_lt_of_le y4 (z2 j)⟩
        have c2 : Stl g v (nz (commitB g (afterTrav g n s))) := c1.of rfl rfl
        exact (c2.fr g4.1 hvC (hEu hk)).of rfl rfl

/-! ### The template effects update the document -/

theorem txt_set (s : St V X) {o n m : Nat} (v : V) :
    txt { s with els := s.els.map (fun x => if some x.own = some o ∧ x.lab = n then { x with txt := v } else x) } o m =
      if m = n then (txt s o m).map (fun _ => v) else txt s o m := by
  have key : ∀ (l : List (El V)), ((l.map (fun x => if some x.own = some o ∧ x.lab = n then { x with txt := v } else x)).filter
      (fun x => x.own == o && x.lab == m)).map (·.txt) = if m = n then ((l.filter (fun x => x.own == o && x.lab == m)).map (·.txt)).map (fun _ => v)
        else (l.filter (fun x => x.own == o && x.lab == m)).map (·.txt) := by
    intro l
    induction l with
    | nil => split <;> rfl
    | cons a l ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      by_cases h1 : a.own = o ∧ a.lab = n
      · rw [ite_eq_left (show some a.own = some o ∧ a.lab = n from ⟨congrArg some h1.1, h1.2⟩)]
        dsimp only
        by_cases hm : m = n
        · subst hm
          have : (a.own == o && a.lab == m) = true := by simp [h1.1, h1.2]
          rw [ite_eq_left this, ite_eq_left this, List.map_cons, ih, ite_eq_left rfl, ite_eq_left rfl, List.map_cons, List.map_cons]
        · have : (a.own == o && a.lab == m) = false := by simp [h1.2, Ne.symm hm]
          rw [this, ite_eq_right hm, ite_eq_right (by decide), ite_eq_right (by decide), ih, ite_eq_right hm]
      · rw [ite_eq_right (show ¬ (some a.own = some o ∧ a.lab = n) from fun h => h1 ⟨Option.some.inj h.1, h.2⟩)]
        by_cases hh : (a.own == o && a.lab == m) = true
        · have hm : m ≠ n := by
            intro hm; subst hm
            exact h1 (by simpa using hh)
          rw [ite_eq_left hh, ite_eq_left hh, List.map_cons, ih, ite_eq_right hm, ite_eq_right hm, List.map_cons]
        · rw [ite_eq_right hh, ite_eq_right hh, ih]
  exact key s.els

/-- What a run of a template effect does with the texts of the branch `o` around it. A read returns the value that the signal
  has for the sources as they are (`d`: the reads may bring deriveds up to date). -/
theorem tpl_exec (hg : g.Acyclic) {o : Nat} : ∀ (els : List (Nat × Sig)) (e : Nat) (r : Run V X) (s : St V X), (s.effs e).parent = some o →
    Inv g s.ds → (els.map (·.1)).Nodup →
    (∀ m, m ∉ els.map (·.1) → txt (exec g (tplFn els) e r s).1 o m = txt s o m) ∧
    ∀ p ∈ els, ∃ d, Inv g d ∧ d.sval = s.ds.sval ∧
      ∀ v, (XM.get g p.2 d).2 = .ok v → ∀ x ∈ txt (exec g (tplFn els) e r s).1 o p.1, x = v := by
  intro els
  induction els with
  | nil => exact fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons a els ih =>
    intro e r s hp hi hnd
    obtain ⟨n, sg⟩ := a
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨a1, _, _, a4⟩ := get_ds hg sg hi
    have step : ∃ r' s', exec g (tplFn ((n, sg) :: els)) e r s = exec g (tplFn els) e r' s' ∧ (s'.effs e).parent = some o ∧
        s'.ds = (XM.get g sg s.ds).1 ∧ (∀ m, m ≠ n → txt s' o m = txt s o m) ∧
        ∀ v, (XM.get g sg s.ds).2 = .ok v → ∀ x ∈ txt s' o n, x = v := by
      cases hv : (XM.get g sg s.ds).2 with
      | error x =>
        refine ⟨if (s.effs e).kind = .branch then r else { r with acc := recordX r.acc sg ((XM.get g sg s.ds).1.curVer sg) (XM.get g sg s.ds).2 },
          { s with ds := (XM.get g sg s.ds).1 }, ?_, hp, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
        rw [tplFn, exec, hv]
      | ok v =>
        refine ⟨if (s.effs e).kind = .branch then r else { r with acc := recordX r.acc sg ((XM.get g sg s.ds).1.curVer sg) (XM.get g sg s.ds).2 },
          { ({ s with ds := (XM.get g sg s.ds).1 } : St V X).logs [.say e [some v]] with
            els := s.els.map (fun x => if some x.own = (s.effs e).parent ∧ x.lab = n then { x with txt := v } else x) }, ?_, hp, rfl, fun m hm => ?_, fun v' hv' x hx => ?_⟩
        · rw [tplFn, exec]
          dsimp only
          rw [hv]
          rw [exec, exec]
          rfl
        · rw [hp]
          exact (txt_set s v).trans (ite_eq_right hm)
        · rw [hp] at hx
          have hx := (txt_set s (o := o) (n := n) (m := n) v) ▸ hx
          rw [ite_eq_left rfl] at hx
          obtain ⟨_, _, hx⟩ := List.mem_map.mp hx
          exact hx.symm.trans (Except.ok.inj hv')
    obtain ⟨r', s', e1, e2, e3, e4, e5⟩ := step
    rw [e1]
    obtain ⟨b1, b2⟩ := ih e r' s' e2 (by rw [e3]; exact a1) hnd.2
    refine ⟨fun m hm => ?_, fun p hp => ?_⟩
    · rw [List.map_cons, List.mem_cons] at hm
      rw [b1 m (fun h => hm (Or.inr h)), e4 m (fun h => hm (Or.inl h))]
    · rcases List.mem_cons.mp hp with hp | hp
      · subst hp
        refine ⟨s.ds, hi, rfl, fun v hv x hx => ?_⟩
        rw [b1 n hnd.1] at hx
        exact e5 v hv x hx
      · obtain ⟨d, x, y, z⟩ := b2 p hp
        exact ⟨d, x, by rw [y, e3, a4], z⟩

/-- **The DOM updates of a flush** ([[ref:reactivity.effect.user-after-mount]], [[ref:reactivity.inv.effect-order]]). `t` is the
  template effect of a component (`compile`) in the branch `o`; a traversal visits it in the state `st`, and IsDirty says that
  it is dirty. After the visit the text of each element of `o` with an expression is the value of the expression for the
  sources as they are then, and at the end of the traversal, before the user effects run, it is still that value, if no
  other effect sets it (`hq`; in a component, a text belongs to one template effect). -/
theorem template_updates (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RJ g r) {t o : Nat} {st : St V X} (h : (t, st) ∈ rtrace g n r)
    (hr : Runs g t st) (hp : (st.effs t).parent = some o) {els : List (Nat × Sig)} (hf : (st.effs t).fn = tplFn els) (hnd : (els.map (·.1)).Nodup)
    (ho : (st.effs o).kind = .branch) {p : Nat × Sig} (hpe : p ∈ els)
    (hq : ∀ c sc, (c, sc) ∈ rtrace g n r → Runs g c sc → c ≠ t → (sc.effs c).parent = some o → (sc.effs c).fn.Quiet p.1) :
    ∃ d, Inv g d ∧ d.sval = st.ds.sval ∧ ∀ v, (XM.get g p.2 d).2 = .ok v →
      (∀ x ∈ txt (aft g t st) o p.1, x = v) ∧ ∀ x ∈ txt (rtrav g n r).2 o p.1, x = v := by
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  obtain ⟨a, b, w', ks, t', i1, vis, i2, q1, q2, g1, g2⟩ := trace_at hg ti h
  have hi : Inv g st.ds := (g1.1.ds (by rw [resolve_eq i]; exact i.ds)).1
  have ht : t' = aft g t st := vis.run hr
  have hlt := i1.lt t List.mem_cons_self
  have hot : o < t := (i1.wf.par t hlt o hp).1
  -- the visit
  have w1 := (isDirty_soft hg t st).go i1.wf
  have hsm := (isDirty_soft hg t st).same t
  have hl := w1.live ⟨hlt, hr.1⟩
  have h1 := prep_go (g := g) t w1.2 hl
  have h2 := (soft_begin (g := g) (E := (· = t)) (prep g t (isDirty g t st).2) t rfl).go h1.2
  have h12 := h1.seq w1.2 h2 hl
  have hds : (begin t (prep g t (isDirty g t st).2)).ds = (isDirty g t st).2.ds := by
    unfold prep; dsimp only; split <;> rfl
  have hi1 := w1.1.ds hi
  have hsv : (isDirty g t st).2.ds.sval = st.ds.sval := by
    have hd := checkDeps_ds (g := g) hg (st.effs t).deps hi
    unfold isDirty
    split
    · rfl
    · rfl
    · dsimp only
      split
      · exact hd.2.2.2
      · exact hd.2.2.2
  obtain ⟨_, k⟩ := tpl_exec hg (o := o) els t (Run.new (prep g t (isDirty g t st).2)) (begin t (prep g t (isDirty g t st).2))
    ((h12.1.stat t hl.1).parent.trans (hsm.parent.trans hp)) (by rw [hds]; exact hi1.1) hnd
  obtain ⟨d, d1, d2, d3⟩ := k p hpe
  refine ⟨d, d1, by rw [d2, hds, hsv], fun v hv => ?_⟩
  have now : ∀ x ∈ txt (aft g t st) o p.1, x = v := by
    unfold aft
    rw [rerun_eq, hsm.fn, hf, txt_of (finish_els _ _ _) o p.1]
    exact d3 v hv
  refine ⟨now, ?_⟩
  -- the later visits do not set the text
  have q2 : (rtrav g n r).2 = (trav g b (ks ++ w', t')).2 := congrArg (·.2) q2
  have hvt : ∀ x sx, (x, sx) ∈ trace g b (ks ++ w', t') → x ≠ t := by
    intro x sx hx hxt
    subst hxt
    have ho := trace_order hg n [0] _ ti
    obtain ⟨a', b', w'', z1, z2, z3⟩ := trace_split n [0] _ h
    have hh : TI (x :: w'') st := by
      have := (trav_ind hg (P := fun _ _ => True) (Q := fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) a' [0] _ ti trivial).1
      rw [z1] at this; exact this
    have hw := (List.pairwise_cons.mp i1.ord).1
    have aft' := trace_after hg (st.effs x).path i2 (fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · rcases vis.ks with ⟨hks, _⟩ | ⟨hks, _⟩
        · rw [hks] at hy
          have hxt := Nat.lt_of_lt_of_le hlt vis.go.1.next
          obtain ⟨c1, c2, _⟩ := vis.go.2.kid x hxt y hy
          rw [(vis.go.2.par y c1 x c2).2.1, (vis.go.1.stat x hlt).path]
          exact Prec.ext _ _ []
        · rw [hks] at hy; exact nomatch hy
      · rw [(vis.go.1.stat y (i1.lt y (List.mem_cons_of_mem _ hy))).path]; exact (hw y hy).prec) x sx hx
    have := (trace_stat hg i2 hx).2.2.2 x (Nat.lt_of_lt_of_le hlt vis.go.1.next)
    rw [this.1.path, (vis.go.1.stat x hlt).path] at aft'
    exact Prec.irrefl _ aft'
  rw [q2]
  have hq' : ∀ x sx, (x, sx) ∈ trace g b (ks ++ w', t') → Runs g x sx → (sx.effs x).parent = some o → (sx.effs x).fn.Quiet p.1 :=
    fun x sx hx hrx hpx => hq x sx (by
      show (x, sx) ∈ trace g n ([0], resolve r)
      rw [q1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hrx (hvt x sx hx) hpx
  have hot' : o < t'.next := by have := vis.go.1.next; omega
  have hko : (t'.effs o).kind = .branch := (vis.go.1.stat o (by omega)).kind.trans ho
  have rest : ∀ (m : Nat) (w : List Nat) (s : St V X), TI w s → o < s.next → (s.effs o).kind = .branch →
      (∀ x sx, (x, sx) ∈ trace g m (w, s) → Runs g x sx → (sx.effs x).parent = some o → (sx.effs x).fn.Quiet p.1) →
      txt (trav g m (w, s)).2 o p.1 = txt s o p.1 := by
    intro m
    induction m with
    | zero => exact fun _ _ _ _ _ _ => rfl
    | succ m ih =>
      intro w s j hos hk hqq
      cases w with
      | nil => rfl
      | cons y w =>
        obtain ⟨ks, s', heq, hvis⟩ := tstep_vis hg (w := w) j.wf (j.lt y List.mem_cons_self)
        rw [trav_cons, heq]
        rw [trace_cons, heq] at hqq
        refine (ih _ _ (hvis.ti j) (Nat.lt_of_lt_of_le hos hvis.go.1.next) ((hvis.go.1.stat o hos).kind.trans hk)
          (fun x sx hx => hqq x sx (List.mem_cons_of_mem _ hx))).trans ?_
        by_cases hry : Runs g y s
        · have hy := j.lt y List.mem_cons_self
          have u1 := (isDirty_soft hg y s).go j.wf
          have us := (isDirty_soft hg y s).same y
          rw [hvis.run hry]
          refine (rerun_txt hg u1.2 (u1.live ⟨hy, hry.1⟩) (Nat.lt_of_lt_of_le hos u1.1.next) (fun hh => ?_) (fun hh => ?_)).trans
            (txt_of (isDirty_same y s).2.2.1 o p.1)
          · subst hh; exact hry.2.1 hk
          · rw [us.fn]
            exact hqq y s List.mem_cons_self hry (us.parent.symm.trans hh)
        · exact txt_of (hvis.norun hry).2.2 o p.1
  rw [rest b _ t' i2 hot' hko hq', ht]
  exact now

mutual
/-- The elements of a component in the branch that instantiates it: its own and those of its child components (the content of
  a block has its own branch). -/
def Comp.labs : Comp V X → List Nat
  | .mk _ els items _ _ => els.map (·.1) ++ items.labs
/-- Those of the child components of a template. -/
def Items.labs : Items V X → List Nat
  | .nil => []
  | .child c rest => c.labs ++ rest.labs
  | .block _ _ _ rest => rest.labs
end

theorem tplFn_quiet {m : Nat} : ∀ (els : List (Nat × Sig)), m ∉ els.map (·.1) → (tplFn els : Fn V X).Quiet m
  | [], _ => trivial
  | (n, sg) :: els, h => by
    rw [List.map_cons, List.mem_cons] at h
    intro r
    cases r with
    | error x => exact tplFn_quiet els (fun hh => h (Or.inr hh))
    | ok v => exact ⟨fun hh => h (Or.inl hh.symm), tplFn_quiet els (fun hh => h (Or.inr hh))⟩

theorem bfn_quiet' (content : Nat → Fn V X) (n : Nat) : ∀ (f : BFn V X), (f.toFn content).Quiet n
  | .keys _ => trivial
  | .read _ k => fun r => bfn_quiet' content n (k r)

mutual
/-- The effects of a component set only the texts of its elements and of those of its child components. -/
theorem comp_quiet {m : Nat} : ∀ (c : Comp V X), m ∉ c.labs → ∀ q ∈ effOps (compile c), q.2.2.Quiet m
  | .mk pres els items tn users, h, q, hq => by
    rw [Comp.labs, List.mem_append] at h
    rw [effOps_comp, List.mem_append, List.mem_append, List.mem_append] at hq
    rcases hq with hq | hq | hq | hq
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq; exact p.2.quiet m
    · exact items_quiet items (fun hh => h (Or.inr hh)) q hq
    · unfold tplOp at hq
      split at hq
      · exact nomatch hq
      · rw [List.mem_singleton] at hq; subst hq; exact tplFn_quiet els (fun hh => h (Or.inl hh))
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq; exact p.2.quiet m
theorem items_quiet {m : Nat} : ∀ (l : Items V X), m ∉ l.labs → ∀ q ∈ effOps (compileItems l), q.2.2.Quiet m
  | .nil, _, q, hq => by rw [compileItems] at hq; exact nomatch hq
  | .child c rest, h, q, hq => by
    rw [Items.labs, List.mem_append] at h
    rw [compileItems, effOps_append, List.mem_append] at hq
    exact hq.elim (comp_quiet c (fun hh => h (Or.inl hh)) q) (items_quiet rest (fun hh => h (Or.inr hh)) q)
  | .block nm test content rest, h, q, hq => by
    rw [Items.labs] at h
    rw [compileItems, effOps, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq; exact bfn_quiet' _ m test
    · exact items_quiet rest h q hq
end

/-- `template_updates` for a component that `compile` instantiates in the branch `o` (`A` and `B` are what is around it there): `t`
  is its template effect. The only condition on the texts is that an element `p` of the component is named differently from
  the others of the branch, as the elements of a document are. So when the user effects run, the elements of every component
  whose template effect the last traversal has run show the values of their expressions. -/
theorem component_updates (hg : g.Acyclic) (n : Nat) {r : St V X} (i : RJ g r) (hd : BLT r) {o : Nat} (ho : o < r.next) (hk : (r.effs o).kind = .branch)
    {A B : List (TOp V X)} {pres : List (Nat × UFn V X)} {els : List (Nat × Sig)} {items : Items V X} {tn : Nat} {users : List (Nat × UFn V X)}
    (hf : (r.effs o).fn = toFn (A ++ (compile (.mk pres els items tn users) ++ B)))
    {t : Nat} {st : St V X} (h : (t, st) ∈ rtrace g n r) (hr : Runs g t st) (hp : (st.effs t).parent = some o)
    (hkt : (st.effs t).key = (effOps A).length + (pres.length + (effOps (compileItems items)).length))
    (hnd : (els.map (·.1)).Nodup) {p : Nat × Sig} (hpe : p ∈ els) (hpi : p.1 ∉ items.labs) (hA : ∀ q ∈ effOps A, q.2.2.Quiet p.1)
    (hB : ∀ q ∈ effOps B, q.2.2.Quiet p.1) :
    ∃ d, Inv g d ∧ d.sval = st.ds.sval ∧ ∀ v, (XM.get g p.2 d).2 = .ok v →
      (∀ x ∈ txt (aft g t st) o p.1, x = v) ∧ ∀ x ∈ txt (rtrav g n r).2 o p.1, x = v := by
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  have m := resolve_mk i
  have ho' : o < (resolve r).next := by rw [m.next]; exact ho
  have hne : els.isEmpty = false := by cases els with
    | nil => exact nomatch hpe
    | cons _ _ => rfl
  have ops : effOps (A ++ (compile (.mk pres els items tn users) ++ B)) = effOps A ++ ((pres.map (fun p => (Kd.pre, p.1, p.2.toFn)) ++
      effOps (compileItems items)) ++ (Kd.render, tn, tplFn els) :: (users.map (fun p => (Kd.user, p.1, p.2.toFn)) ++ effOps B)) := by
    rw [effOps_append, effOps_append, effOps_comp]
    unfold tplOp
    rw [hne]
    simp only [List.append_assoc]
    rfl
  -- a child of `o` at its visit
  have at_ : ∀ {c : Nat} {sc : St V X}, (c, sc) ∈ rtrace g n r → (sc.effs c).parent = some o → (sc.effs o).kind = .branch ∧
      (effOps (A ++ (compile (.mk pres els items tn users) ++ B)))[(sc.effs c).key]? = some ((sc.effs c).kind, (sc.effs c).nm, (sc.effs c).fn) := by
    intro c sc hc hpc
    have s1 := trace_stat hg ti hc
    have so := (s1.2.2.2 o ho').1
    have ko := so.kind.trans ((m.same o).kind.trans hk)
    exact ⟨ko, visit_blt hg n i hd hc o (Nat.lt_of_lt_of_le ho' s1.2.2.1) ko _ (so.fn.trans ((m.same o).fn.trans hf)) c s1.2.1 hpc⟩
  obtain ⟨ko, et⟩ := at_ h hp
  have key : ∀ (X1 X2 Y : List (Kd × Nat × Fn V X)) (q : Kd × Nat × Fn V X), (X1 ++ (X2 ++ q :: Y))[X1.length + X2.length]? = some q := by
    intro X1 X2 Y q
    rw [← List.append_assoc, ← List.length_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hkt' : (st.effs t).key = (effOps A).length + (pres.map (fun p => (Kd.pre, p.1, p.2.toFn)) ++ effOps (compileItems items) : List (Kd × Nat × Fn V X)).length := by
    rw [hkt, List.length_append, List.length_map]
  rw [ops, hkt', key] at et
  have hfn : (st.effs t).fn = tplFn els := ((Prod.mk.inj (Prod.mk.inj (Option.some.inj et)).2).2).symm
  refine template_updates hg n i h hr hp hfn hnd ko hpe (fun c sc hc _ hct hpc => ?_)
  have ec := (at_ hc hpc).2
  rw [ops] at ec
  by_cases hkk : (sc.effs c).key = (st.effs t).key
  · -- two visits at the same place
    exfalso
    have ho := trace_order hg n [0] _ ti
    obtain ⟨_, _, _, _, n1, p1⟩ := trace_fin hg ti h
    obtain ⟨_, _, _, _, n2, p2⟩ := trace_fin hg ti hc
    have s1 := trace_stat hg ti h
    have s2 := trace_stat hg ti hc
    have pt := (s1.1.par t s1.2.1 o hp).2.1
    have pc := (s2.1.par c s2.2.1 o hpc).2.1
    rw [(s1.2.2.2 o ho').1.path] at pt
    rw [(s2.2.2.2 o ho').1.path, hkk] at pc
    have hpp : (sc.effs c).path = (st.effs t).path := pc.trans pt.symm
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem h
    have hsp : trace g n ([0], resolve r) = l1 ++ (t, st) :: l2 := hsp
    have hc : (c, sc) ∈ trace g n ([0], resolve r) := hc
    rw [hsp] at hc ho
    rcases List.mem_append.mp hc with hc | hc
    · have := (List.pairwise_append.mp ho).2.2 _ hc _ List.mem_cons_self
      dsimp only at this; rw [hpp] at this; exact Prec.irrefl _ this
    · rcases List.mem_cons.mp hc with hc | hc
      · exact hct (Prod.mk.inj hc).1
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 _ hc
        dsimp only at this; rw [hpp] at this; exact Prec.irrefl _ this
  · rw [hkt'] at hkk
    generalize hX : (effOps A : List (Kd × Nat × Fn V X)) = X1 at ec hkk hA
    generalize hY : (pres.map (fun p => (Kd.pre, p.1, p.2.toFn)) ++ effOps (compileItems items) : List (Kd × Nat × Fn V X)) = X2 at ec hkk
    have q2 : ∀ q ∈ X2, q.2.2.Quiet p.1 := by
      intro q hq
      rw [← hY] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨p', _, rfl⟩ := List.mem_map.mp hq; exact p'.2.quiet p.1
      · exact items_quiet items hpi q hq
    have q3 : ∀ q ∈ (users.map (fun p => (Kd.user, p.1, p.2.toFn)) ++ effOps B : List (Kd × Nat × Fn V X)), q.2.2.Quiet p.1 := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨p', _, rfl⟩ := List.mem_map.mp hq; exact p'.2.quiet p.1
      · exact hB q hq
    by_cases h1 : (sc.effs c).key < X1.length
    · rw [List.getElem?_append_left h1] at ec
      exact hA _ (List.mem_of_getElem? ec)
    · rw [List.getElem?_append_right (by omega)] at ec
      by_cases h2 : (sc.effs c).key - X1.length < X2.length
      · rw [List.getElem?_append_left h2] at ec
        exact q2 _ (List.mem_of_getElem? ec)
      · rw [List.getElem?_append_right (by omega)] at ec
        have : (sc.effs c).key - X1.length - X2.length ≠ 0 := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero this
        rw [hj, List.getElem?_cons_succ] at ec
        exact q3 _ (List.mem_of_getElem? ec)

end SvelteReactivity.Pkg07Reactivity07
