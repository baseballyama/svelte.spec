/-
  Annex D.1, package 07-reactivity-06: the edges of the effects in the middle of an operation, and what
  a write there reaches.

  `Core` says that a [[Reactions]] list has no element that did not record the signal. `Linked` is the
  other half for the effects: every effect that exists is in the [[Reactions]] of each signal that it
  recorded, and the deriveds among them are connected. It holds in every state that the machine meets
  (`Met.linked`), so a write in the middle of a flush invalidates every effect that depends on the source,
  not only no other one (`write_reaches`).

  Clause references: sec-markreactions, sec-commitdependencies, sec-removereaction, sec-get.
-/
import SvelteReactivity.Pkg07Reactivity06Reqs

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects06 (steps7_frame)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V] {g : Graph V}

/-- Every effect that exists is in the [[Reactions]] of each of its dependencies, and the deriveds among
  them are connected (step 4.a of sec-commitdependencies, step 3.c of sec-get). -/
def Linked (st : St V) : Prop := ∀ e, st.dead e = false → ∀ s ∈ sigs (st.effDeps e),
  Rx.eff e ∈ st.ds.rx s ∧ ∀ j, s = .der j → st.ds.conn j = true

theorem Linked.keep {st st' : St V} (h : Linked st) (hr : ∀ s f, Rx.eff f ∈ st.ds.rx s → Rx.eff f ∈ st'.ds.rx s)
    (hc : ∀ m f, st.ds.conn m = true → Rx.eff f ∈ st.ds.rx (.der m) → st'.ds.conn m = true)
    (hd : ∀ x, st'.dead x = false → st.dead x = false ∧ st'.effDeps x = st.effDeps x ∨ st'.effDeps x = []) :
    Linked st' := by
  intro e he s hs
  rcases hd e he with ⟨h1, h2⟩ | h2
  · rw [h2] at hs
    obtain ⟨a, b⟩ := h e h1 s hs
    exact ⟨hr _ _ a, fun j hj => hc j e (b j hj) (by rw [← hj]; exact a)⟩
  · rw [h2] at hs; simp [sigs] at hs

/-- The deriveds that the run in progress read are connected (step 3.c of sec-get), and stay so
  (step 2 of sec-removereaction). -/
def ConnAcc (ds : DSt V) (acc : List Sig) : Prop := ∀ j, Sig.der j ∈ acc → ds.conn j = true

variable (g) in
/-- Step 4 of CommitDependencies for `e` (sec-commitdependencies) removes no edge of another effect,
  whatever edges `e` had. -/
theorem linkEff_others (hrm : g.Std) (e : Nat) (old new : List Sig) (ds : DSt V) :
    (∀ f s, f ≠ e → Rx.eff f ∈ ds.rx s → Rx.eff f ∈ (linkEff g e old new ds).rx s) ∧
    (∀ m f, f ≠ e → ds.conn m = true → Rx.eff f ∈ ds.rx (.der m) → (linkEff g e old new ds).conn m = true) := by
  unfold linkEff
  rw [hrm.1]
  obtain ⟨_, _, c1, s1, _⟩ := addsEff_spec e old new ds
  generalize new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds = ds1 at c1 s1
  obtain ⟨B, hB⟩ := exists_bound old
  have hr := removesEff_spec e new B old ds1 hB
  generalize old.foldl (fun a s => if s ∈ new then a else removeR .spec [new] s (.eff e) a) ds1 = ds2 at hr
  have kept : ∀ f s, f ≠ e → Rx.eff f ∈ ds1.rx s → Rx.eff f ∈ ds2.rx s := by
    intro f s hf h
    by_cases h2 : Rx.eff f ∈ ds2.rx s
    · exact h2
    · rcases hr.gone s _ h h2 with ⟨he, _⟩ | ⟨y, hy, _⟩
      · cases he; exact absurd rfl hf
      · cases hy
  refine ⟨fun f s hf h => kept f s hf (s1 _ _ h), fun m f hf hm hrx => ?_⟩
  cases hn : ds2.conn m
  · obtain ⟨hE, _, _, _, _⟩ := hr.disc m (Or.inl ⟨by rw [c1]; exact hm, hn⟩)
    have := kept f _ hf (s1 _ _ hrx)
    rw [hE] at this; cases this
  · rfl

section
variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

theorem execEff_linked (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V), Core g st →
    Linked st → ConnAcc st.ds (sigs acc) →
    Linked (execEff g e p acc ws st).1 ∧ ConnAcc (execEff g e p acc ws st).1.ds (sigs (execEff g e p acc ws st).2.1) ∧
    (execEff g e p acc ws st).1.dead = st.dead ∧ (execEff g e p acc ws st).1.effDeps = st.effDeps
  | .done, _, _, _, _, h, ha => ⟨h, ha, rfl, rfl⟩
  | .throw, _, _, _, _, h, ha => ⟨h, ha, rfl, rfl⟩
  | .read s k, acc, ws, st, hc, h, ha => by
    simp only [execEff]
    obtain ⟨g1, p1, ⟨b, f1, c1⟩, _, o1⟩ := getEff_ok g hgr hrm st.src [sigs acc ++ [s]] s st.ds hc.good hc.conn
    have ho := getEff_op g st.src hgr hrm [sigs acc ++ [s]] s st.ds hc.good hc.conn
    generalize getEff g st.src [sigs acc ++ [s]] s st.ds = r at g1 p1 f1 c1 o1 ho
    have ht := TopFrame.of_frame f1 c1
    have h1 : Linked { st with ds := r.1 } := h.keep (st' := { st with ds := r.1 }) (fun s f => ht.rx s f) (fun m f => ht.conn m f) (fun x hx => Or.inl ⟨hx, rfl⟩)
    have h2 : ConnAcc r.1 (sigs (record acc s (curVer st.src r.1 s) r.2)) := by
      intro j hj
      have : Sig.der j ∈ sigs acc ∨ Sig.der j = s := by
        unfold SvelteReactivity.record at hj
        split at hj
        · exact Or.inl hj
        · simpa [sigs] using hj
      rcases this with h3 | h3
      · exact c1.prot j (ha j h3) (Or.inl (inRuns_head _ _ _ (List.mem_append_left _ h3)))
      · exact (o1 j h3.symm).2
    exact execEff_linked e (k r.2) _ ws { st with ds := r.1 } (hc.op g g1 p1 ho) h1 h2
  | .readU s k, acc, ws, st, hc, h, ha => by
    simp only [execEff]
    obtain ⟨g1, p1, ⟨b, f1, c1⟩⟩ := getU_ok g hgr hrm st.src [sigs acc] s st.ds hc.good hc.conn
    have ho := getU_op g st.src hgr hrm [sigs acc] s st.ds hc.good hc.conn
    generalize getU g st.src [sigs acc] s st.ds = r at g1 p1 f1 c1 ho
    have ht := TopFrame.of_frame f1 c1
    have h1 : Linked { st with ds := r.1 } := h.keep (st' := { st with ds := r.1 }) (fun s f => ht.rx s f) (fun m f => ht.conn m f) (fun x hx => Or.inl ⟨hx, rfl⟩)
    exact execEff_linked e (k r.2) acc ws { st with ds := r.1 } (hc.op g g1 p1 ho) h1
      (fun j hj => c1.prot j (ha j hj) (Or.inl (inRuns_head _ _ _ hj)))
  | .write i v next, acc, ws, st, hc, h, ha => by
    simp only [execEff]
    obtain ⟨_, k2, k3, _, _, k6, _⟩ := set_ds g st i v
    obtain ⟨l1, _⟩ := set_life g st i v
    have h1 : Linked (setBy g e st i v) := by
      refine h.keep (fun s f hm => ?_) (fun m f hm _ => ?_) (fun x hx => Or.inl ⟨?_, ?_⟩)
      · show Rx.eff f ∈ (set g st i v).ds.rx s; rw [k3]; exact hm
      · show (set g st i v).ds.conn m = true; rw [k2]; exact hm
      · rw [← l1]; exact hx
      · show (set g st i v).effDeps x = _; rw [k6]
    have h2 : ConnAcc (setBy g e st i v).ds (sigs acc) := fun j hj => by
      show (set g st i v).ds.conn j = true; rw [k2]; exact ha j hj
    obtain ⟨a, b, c, d⟩ := execEff_linked e next acc
      (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean then ws ++ [i] else ws)
      _ (hc.setBy g e i v) h1 h2
    exact ⟨a, b, c.trans l1, d.trans k6⟩

theorem runEff_linked (e : Nat) {st : St V} (hc : Core g st) (h : Linked st) (hd : st.dead e = false) :
    Linked (runEff g e st) := by
  obtain ⟨a, b, c, d⟩ := execEff_linked hgr hrm e (g.eff e) [] [] (runStart e st) (hc.same g rfl rfl rfl rfl)
    (fun x hx s hs => h x hx s hs) (fun j hj => by simp [sigs] at hj)
  unfold runEff
  dsimp only
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at a b c d
  have hde : r.1.dead e = false := by rw [c]; exact hd
  obtain ⟨_, _, _, _, l5, l6, l7, l8⟩ := linkEff_spec g hrm e (sigs (r.1.effDeps e)) (sigs r.2.1) r.1.ds
    (fun s hs => (a e hde s hs).1)
  have commit : ∀ st' : St V, st'.ds = linkEff g e (sigs (r.1.effDeps e)) (sigs r.2.1) r.1.ds →
      st'.effDeps = fset r.1.effDeps e r.2.1 → st'.dead = r.1.dead → Linked st' := by
    intro st' h2 h3 h4 x hx s hs
    rw [h4] at hx
    rw [h3] at hs
    rw [h2]
    by_cases hxe : x = e
    · subst hxe
      rw [fset_same] at hs
      exact ⟨l5 s hs, fun j hj => l6 j (hj ▸ hs) (b j (hj ▸ hs))⟩
    · rw [fset_ne _ _ hxe] at hs
      obtain ⟨m1, m2⟩ := a x hx s hs
      exact ⟨l7 x s hxe m1, fun j hj => l8 j x hxe (m2 j hj) (by rw [← hj]; exact m1)⟩
  have cv := commitVers_std g hrm r.2.1 r.1
  split
  · exact commit _ rfl (by simp only [commitAbrupt, cv]) rfl
  · obtain ⟨f1, f2, f3⟩ := steps7_frame e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)
    have hx : (commitEff g e r.2.1 r.1).dead = r.1.dead := rfl
    have hdd : (recheck e (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1))).dead = r.1.dead := by
      have h1 : ∀ (l : List Nat) (s : St V), (selfInval e l s).dead = s.dead := by
        intro l
        induction l with
        | nil => intro s; rfl
        | cons i l ih =>
          intro s
          show (selfInval e l (siStep e s i)).dead = _
          rw [ih]; unfold siStep; split
          · rfl
          · split <;> rfl
      have h2 : (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)).dead = r.1.dead := by
        unfold selfInvalIf; split
        · rw [h1]; rfl
        · rfl
      unfold recheck; split
      · exact h2
      · exact h2
    exact commit _ f2 (by rw [show ({ (recheck e (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1))) with
      log := _, failed := _ } : St V).effDeps = _ from f3]; simp only [commitEff, cv]) hdd

theorem micro_linked {l : Lab} {a b : Hist × St V} (hm : Micro g l a b) (hc : Core g a.2) (h : Linked a.2) :
    Linked b.2 := by
  cases hm with
  | set H st i v =>
    obtain ⟨_, k2, k3, _, _, k6, _⟩ := set_ds g st i v
    obtain ⟨l1, _⟩ := set_life g st i v
    exact h.keep (fun s f hm => by dsimp only; rw [k3]; exact hm) (fun m f hm _ => by dsimp only; rw [k2]; exact hm)
      (fun x hx => Or.inl ⟨by dsimp only at hx; rw [l1] at hx; exact hx, by dsimp only; rw [k6]⟩)
  | get H st s =>
    obtain ⟨_, _, t⟩ := get_ok g hgr hrm hc.good hc.conn s
    exact h.keep (fun s f => t.rx s f) (fun m f => t.conn m f) (fun x hx => Or.inl ⟨hx, rfl⟩)
  | check H st e =>
    obtain ⟨_, _, t, _⟩ := checkDepsTop_ok g hgr hrm st.src (st.effDeps e) st.ds hc.good hc.conn
    show Linked (isDirtyEff g st e).2
    unfold isDirtyEff
    split
    · exact h
    · exact h
    · dsimp only; split <;>
        exact h.keep (fun s f => t.rx s f) (fun m f => t.conn m f) (fun x hx => Or.inl ⟨hx, rfl⟩)
  | run H st e w hd _ => exact runEff_linked hgr hrm e hc h hd
  | create H st e hd _ =>
    refine h.keep (fun _ _ hm => hm) (fun _ _ hm _ => hm) (fun x hx => ?_)
    by_cases hxe : x = e
    · subst hxe; exact Or.inr (by simp [fresh])
    · refine Or.inl ⟨?_, by simp [fresh, fset_ne _ _ hxe]⟩
      simpa [fresh, fset_ne _ _ hxe] using hx
  | destroy H st st' e _ h2 h3 _ h5 _ _ _ =>
    obtain ⟨o1, o2⟩ := linkEff_others g hrm e (sigs (st.effDeps e)) [] st.ds
    intro x hx s hs
    dsimp only at hx hs ⊢
    have hxe : x ≠ e := by intro hxe; subst hxe; rw [h5, fset_same] at hx; cases hx
    rw [h5, fset_ne _ _ hxe] at hx
    rw [h3] at hs
    obtain ⟨m1, m2⟩ := h x hx s hs
    rw [h2]
    exact ⟨o1 x s hxe m1, fun j hj => o2 j x hxe (m2 j hj) (by rw [← hj]; exact m1)⟩
  | suspend H st st' e _ h2 h3 _ h5 _ _ _ =>
    obtain ⟨o1, o2⟩ := linkEff_others g hrm e (sigs (st.effDeps e)) [] st.ds
    intro x hx s hs
    dsimp only at hx hs ⊢
    have hxe : x ≠ e := by intro hxe; subst hxe; rw [h3, fset_same] at hs; simp [sigs] at hs
    rw [h5] at hx
    rw [h3, fset_ne _ _ hxe] at hs
    obtain ⟨m1, m2⟩ := h x hx s hs
    rw [h2]
    exact ⟨o1 x s hxe m1, fun j hj => o2 j x hxe (m2 j hj) (by rw [← hj]; exact m1)⟩
  | resume => exact h
  | other H st st' ha =>
    exact h.keep (fun s f hm => by dsimp only; rw [ha.ds]; exact hm) (fun m f hm _ => by dsimp only; rw [ha.ds]; exact hm)
      (fun x hx => Or.inl ⟨by dsimp only at hx; rw [ha.dead] at hx; exact hx, by dsimp only; rw [ha.effDeps]⟩)

/-- **The effects are in the [[Reactions]] of what they recorded, in every state that the machine meets.** -/
theorem Met.linked {H : Hist} {st : St V} (h : Met g H st) : Linked st := by
  obtain ⟨vals, L, p⟩ := h
  have key : ∀ {L : List (Tr V)} {a b : Hist × St V}, Path g L a b → Good1 g a.1 a.2 → Linked a.2 → Linked b.2 := by
    intro L a b p
    induction p with
    | nil _ => exact fun _ h => h
    | cons hm _ ih => exact fun hg h => ih (micro_good hgr hrm hm hg) (micro_linked hgr hrm hm hg.core h)
  exact key p (init_good1 g vals) (fun e _ s hs => by simp [init, sigs] at hs)

/-- **A write in the middle of a flush invalidates every effect that read the signal**
  (reactivity.get.tracks), the half that `write_exact` leaves out. In every state that the machine
  meets, let the program or the function of an effect `act` change source `i`. An effect `e` that exists,
  other than `act`, whose last run read `i` outside `untrack`, or read so a derived that depends on `i`, is
  not clean after MarkReactions, and it is scheduled if it was not `dirty` before. (`act` itself is
  passed over by step 1.a of sec-markreactions: reactivity.set.self-invalidation.) -/
theorem write_reaches {H : Hist} {st : St V} (h : Met g H st) (i : Nat) (v : V)
    (hv : ¬ g.srcEquals i v (st.src.val i) = true) : ∃ N, ∀ n, N ≤ n → ∀ act e, st.dead e = false →
      H.cut e = false → act ≠ some e → Uses H st i e →
      (setR g act n st i v).effStatus e ≠ .clean ∧
      (st.effStatus e ≠ .dirty → e ∈ (setR g act n st i v).sched) := by
  have hc := h.core hgr hrm
  have hl := h.linked hgr hrm
  obtain ⟨N, hN⟩ := setR_eq g (Topo.of_good hc.good) hc.tidy hc.none i v
  refine ⟨N, fun n hn act e hd hcut hact hu => ?_⟩
  rw [uses_iff hgr hrm h hcut] at hu
  have he : e < g.nEff := by
    rcases Nat.lt_or_ge e g.nEff with h1 | h1
    · exact h1
    · rw [hc.none e h1] at hd; cases hd
  have haff : affEff (bump st i v) (.src i) e = true := by
    obtain ⟨d, hm, hp⟩ := hu
    obtain ⟨m1, m2⟩ := hl e hd d.sig (List.mem_map.mpr ⟨d, hm, rfl⟩)
    unfold affEff
    rw [List.any_eq_true]
    refine ⟨d, hm, ?_⟩
    have m1' : Rx.eff e ∈ (bump st i v).ds.rx d.sig := m1
    rcases hp with hp | ⟨j, hj, hp⟩
    · simp [hp, hp ▸ m1']
    · have h1 : affDer (bump st i v).ds (.src i) j = true :=
        affDer_of_reach ((hp.reach hc.conn hc.good.below (m2 j hj)).congr (ds := st.ds) (ds' := (bump st i v).ds) rfl rfl)
      rw [hj] at m1' ⊢
      simp [m1', h1]
  have hst : (set g st i v).effStatus e ≠ .clean ∧ (st.effStatus e ≠ .dirty → e ∈ (set g st i v).sched) := by
    rw [set_ne g st i v hv]
    refine ⟨?_, fun hs => ?_⟩
    · show (if e < g.nEff then markStatus (affEff (bump st i v) (.src i) e)
        (directEff (bump st i v) (.src i) e) (st.effStatus e) else st.effStatus e) ≠ .clean
      rw [ite_eq_left he, haff]
      unfold markStatus
      simp only [ite_true]
      split
      · simp
      · split <;> simp
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr he, ?_⟩)
      rw [haff]
      have : (bump st i v).effStatus e ≠ .dirty := hs
      simp [this]
  cases act with
  | none => obtain ⟨_, h2, h3⟩ := (hN n hn).1; rw [h2, h3]; exact hst
  | some x =>
    have hx : e ≠ x := fun hx => hact (by rw [hx])
    obtain ⟨_, h2, h3⟩ := (hN n hn).2 x
    rw [h2, h3, setBy_status_ne g hx]
    refine ⟨hst.1, fun hs => ?_⟩
    show e ∈ (set g st i v).sched.filter _
    exact List.mem_filter.mpr ⟨hst.2 hs, by simp [hx]⟩

end

end SvelteReactivity.Pkg07Reactivity06
