/-
  Annex D.1: the invariant of the effects (their recorded dependencies, and the
  [[Reactions]] edges and connections that let a write reach them), and its preservation by
  Get, Set, IsDirty, RunEffect, rounds and Flush.
-/
import SvelteReactivity.EffectProofs

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Operations on deriveds, seen from the effects -/

/-- What the effects need from an operation on the deriveds: WriteVersion grows, an
  up-to-date derived keeps its value, version and dependencies, a version changes only to a
  new one, no effect is removed from a [[Reactions]] list, and a connected derived that an
  effect depends on stays connected. -/
structure TopFrame (σ : Src V) (ds ds' : DSt V) : Prop where
  wv : ds.wv ≤ ds'.wv
  ok : ∀ x, OK σ ds x → Keep ds ds' x
  ver : ∀ x, (ds'.ver x = ds.ver x ∧ ds'.val x = ds.val x) ∨ ds.wv < ds'.ver x
  rx : ∀ s f, Rx.eff f ∈ ds.rx s → Rx.eff f ∈ ds'.rx s
  conn : ∀ m f, ds.conn m = true → Rx.eff f ∈ ds.rx (.der m) → ds'.conn m = true

theorem TopFrame.refl (σ : Src V) (ds : DSt V) : TopFrame σ ds ds :=
  ⟨Nat.le_refl _, fun _ _ => Keep.refl _ _, fun _ => Or.inl ⟨rfl, rfl⟩, fun _ _ h => h,
   fun _ _ h _ => h⟩

theorem TopFrame.trans {σ : Src V} {ds₁ ds₂ ds₃ : DSt V} (h₁ : TopFrame σ ds₁ ds₂)
    (h₂ : TopFrame σ ds₂ ds₃) : TopFrame σ ds₁ ds₃ where
  wv := Nat.le_trans h₁.wv h₂.wv
  ok x hx := (h₁.ok x hx).trans (h₂.ok x (OK.keep h₁.ok hx))
  ver x := by
    rcases h₂.ver x with ⟨a, b⟩ | a
    · rcases h₁.ver x with ⟨c, d⟩ | c
      · exact Or.inl ⟨a.trans c, b.trans d⟩
      · right; rw [a]; exact c
    · right; exact Nat.lt_of_le_of_lt h₁.wv a
  rx s f h := h₂.rx s f (h₁.rx s f h)
  conn m f hc hm := h₂.conn m f (h₁.conn m f hc hm) (h₁.rx _ f hm)

theorem TopFrame.of_frame {σ : Src V} {b : Nat} {stk : Stk} {ds ds' : DSt V}
    (hf : Frame σ b ds ds') (hc : CFrame b stk ds ds') : TopFrame σ ds ds' where
  wv := hf.wv
  ok := hf.ok
  ver x := hf.ver x
  rx s _f h := hc.keep s _ h trivial
  conn m _f h hm := hc.prot m h (Or.inr ⟨_, hm, trivial⟩)

/-! ### The invariant of the effects -/

/-- The invariant of the effects. The last clause is required of every effect outside `X`
  (`X` holds the effect whose run is in progress, which RunEffect has set clean before its
  function runs). -/
structure EffGoodX (g : Graph V) (st : St V) (X : Nat → Prop) : Prop where
  /-- Recorded versions are at most WriteVersion. -/
  ver : ∀ e, ∀ d ∈ st.effDeps e, d.ver ≤ st.ds.wv
  /-- A version identifies a value (the ghost field `Dep.val` is the value read). -/
  ghost : ∀ e, ∀ d ∈ st.effDeps e,
    curVer st.src st.ds d.sig = d.ver → curVal st.src st.ds d.sig = d.val
  /-- An effect that is not destroyed is in the [[Reactions]] of each of its dependencies,
    and the deriveds it depends on are connected (step 4.a of sec-commitdependencies; effects
    are connected). -/
  conn : ∀ e, st.dead e = false → ∀ d ∈ st.effDeps e,
    Rx.eff e ∈ st.ds.rx d.sig ∧ ∀ j, d.sig = .der j → st.ds.conn j = true
  /-- A clean effect that is not destroyed has run, and every dependency it recorded is
    current: it has the version the run read, and the deriveds it depends on are up to date. -/
  clean : ∀ e, e < g.nEff → st.dead e = false → st.effStatus e = .clean → ¬ X e →
    st.effRan e = true ∧
    ∀ d ∈ st.effDeps e, curVer st.src st.ds d.sig = d.ver ∧ ∀ j, d.sig = .der j → OK st.src st.ds j
  /-- The dependencies of an effect that has run (and is not destroyed, and is not a suspended
    effect left with no dependencies by its suspension, step 1.e of sec-suspendownedeffects) are
    those of a replay of its program up to its first write (as `Good.trace` for deriveds): when
    every read is answered by the value recorded, every signal that the replay reads is
    recorded. -/
  trace : ∀ e, st.dead e = false → (st.susp e = false ∨ st.effDeps e ≠ []) → st.effRan e = true →
    ∀ s ∈ (g.eff e).pre (oracle (st.effDeps e)), (lookup (st.effDeps e) s).isSome
  /-- If that replay reaches no write, the effect recorded nothing else (as `Good.exact`). -/
  exact : ∀ e, st.dead e = false → (st.susp e = false ∨ st.effDeps e ≠ []) → st.effRan e = true →
    (g.eff e).reachesWrite (oracle (st.effDeps e)) = false →
    ∀ d ∈ st.effDeps e, d.sig ∈ (g.eff e).pre (oracle (st.effDeps e))
  /-- An effect that has not completed a run is `dirty` (step 2 of sec-createeffect), so IsDirty
    needs no special case for it (sec-isdirty). -/
  ran : ∀ e, e < g.nEff → st.dead e = false → st.effStatus e ≠ .dirty → ¬ X e → st.effRan e = true

/-- The invariant of the effects, for every effect but those whose last run threw (`failed`):
  such an effect is clean with the dependencies of the part of its run before the exception, which
  may have changed since (step 8 of sec-updatereaction). -/
abbrev EffGood (g : Graph V) (st : St V) : Prop := EffGoodX g st (fun x => x ∈ st.failed)

theorem EffGoodX.mono {g : Graph V} {st : St V} {X Y : Nat → Prop} (h : EffGoodX g st X)
    (hXY : ∀ x, X x → Y x) : EffGoodX g st Y :=
  ⟨h.ver, h.ghost, h.conn, fun x hx hd hc hy => h.clean x hx hd hc (fun hX => hy (hXY x hX)),
   h.trace, h.exact, fun x hx hd hc hy => h.ran x hx hd hc (fun hX => hy (hXY x hX))⟩

theorem EffGoodX.of_eq' (g : Graph V) {st st' : St V} {X : Nat → Prop} (h : EffGoodX g st X)
    (q1 : st'.src = st.src) (q2 : st'.ds = st.ds) (q3 : st'.effDeps = st.effDeps)
    (q4 : st'.effStatus = st.effStatus) (q5 : st'.effRan = st.effRan) (q7 : st'.dead = st.dead)
    (q9 : st'.susp = st.susp) : EffGoodX g st' X := by
  obtain ⟨a, b, c, d, e, f, k⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [q1, q2, q3, q4, q5, q7, q9] <;> assumption

/-- Clearing [[HasRun]] of an exempt effect `e` keeps the invariant (an effect whose first run
  threw has not completed its first run, sec-handleerror). -/
theorem EffGoodX.clearRan {g : Graph V} {st st' : St V} {X : Nat → Prop} {e : Nat} (h : EffGoodX g st X)
    (hX : X e) (q1 : st'.src = st.src) (q2 : st'.ds = st.ds) (q3 : st'.effDeps = st.effDeps)
    (q4 : st'.effStatus = st.effStatus) (q7 : st'.dead = st.dead) (q9 : st'.susp = st.susp)
    (q5 : ∀ x, x ≠ e → st'.effRan x = st.effRan x) (q6 : st'.effRan e = true → st.effRan e = true) :
    EffGoodX g st' X := by
  obtain ⟨a, b, c, d, f, k, n⟩ := h
  have hr : ∀ x, st'.effRan x = true → st.effRan x = true := by
    intro x hx
    by_cases hxe : x = e
    · subst hxe; exact q6 hx
    · rw [← q5 x hxe]; exact hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x dd hd; rw [q2]; rw [q3] at hd; exact a x dd hd
  · intro x dd hd; rw [q1, q2]; rw [q3] at hd; exact b x dd hd
  · intro x hx dd hd; rw [q2]; rw [q7] at hx; rw [q3] at hd; exact c x hx dd hd
  · intro x hx hdx hcl hnX
    have hxe : x ≠ e := fun h => hnX (h ▸ hX)
    rw [q7] at hdx; rw [q4] at hcl; rw [q5 x hxe, q1, q2, q3]; exact d x hx hdx hcl hnX
  · intro x hdx hsx hran; rw [q3]; rw [q7] at hdx; rw [q9, q3] at hsx; exact f x hdx hsx (hr x hran)
  · intro x hdx hsx hran; rw [q3]; rw [q7] at hdx; rw [q9, q3] at hsx; exact k x hdx hsx (hr x hran)
  · intro x hx hdx hst hnX
    have hxe : x ≠ e := fun h => hnX (h ▸ hX)
    rw [q7] at hdx; rw [q4] at hst; rw [q5 x hxe]; exact n x hx hdx hst hnX

/-- An operation on the deriveds keeps the invariant of the effects. -/
theorem EffGoodX.dop {g : Graph V} {st : St V} {X : Nat → Prop} {ds' : DSt V} (h : EffGoodX g st X)
    (hf : TopFrame st.src st.ds ds') : EffGoodX g { st with ds := ds' } X where
  ver e d hd := Nat.le_trans (h.ver e d hd) hf.wv
  ghost e d hd hc := by
    have hv := h.ver e d hd
    show curVal st.src ds' d.sig = d.val
    change curVer st.src ds' d.sig = d.ver at hc
    have h0 := h.ghost e d hd
    cases hs : d.sig with
    | src i => rw [hs] at hc h0; exact h0 hc
    | der j =>
      rw [hs] at hc h0
      simp only [curVer, curVal] at hc h0 ⊢
      rcases hf.ver j with ⟨a, b⟩ | a
      · rw [b]; exact h0 (by rw [← a]; exact hc)
      · omega
  conn e hde d hd := by
    obtain ⟨a, b⟩ := h.conn e hde d hd
    exact ⟨hf.rx _ _ a, fun j hj => hf.conn j e (b j hj) (by rw [← hj]; exact a)⟩
  clean e he hde hc hx := by
    obtain ⟨a, b⟩ := h.clean e he hde hc hx
    refine ⟨a, fun d hd => ?_⟩
    obtain ⟨c, o⟩ := b d hd
    refine ⟨?_, fun j hj => OK.keep hf.ok (o j hj)⟩
    show curVer st.src ds' d.sig = d.ver
    cases hs : d.sig with
    | src i => rw [hs] at c; exact c
    | der j => rw [hs] at c; simp only [curVer] at c ⊢; rw [(hf.ok j (o j hs)).2.1]; exact c
  trace := h.trace
  exact := h.exact
  ran := h.ran

/-- MarkReactions reaches an effect through a dependency whose [[Reactions]] contain it. -/
theorem affEff_of {st : St V} {s : Sig} {e : Nat} {d : Dep V} (hd : d ∈ st.effDeps e)
    (hrx : Rx.eff e ∈ st.ds.rx d.sig)
    (h : d.sig = s ∨ ∃ j, d.sig = .der j ∧ affDer st.ds s j = true) : affEff st s e = true := by
  simp only [affEff, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨d, hd, hrx, ?_⟩
  rcases h with h | ⟨j, hj, ha⟩
  · exact Or.inl h
  · right; rw [hj]; exact ha

theorem directEff_of {st : St V} {s : Sig} {e : Nat} {d : Dep V} (hd : d ∈ st.effDeps e)
    (hrx : Rx.eff e ∈ st.ds.rx d.sig) (h : d.sig = s) : directEff st s e = true := by
  simp only [directEff, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨d, hd, h, by rw [← h]; exact hrx⟩

section
variable (g : Graph V)

/-- Set keeps the invariant of the effects: an effect that stays clean is not reached from
  the source, so its dependencies keep their versions and stay up to date. -/
theorem set_effGood {st : St V} {X : Nat → Prop} (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds)
    (h : EffGoodX g st X) (i : Nat) (v : V) : EffGoodX g (set g st i v) X := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv]; exact h
  rw [set_ne g st i v hv]
  have hσ : ∀ j, j ≠ i → (mark g (bump st i v) (.src i)).src.ver j = st.src.ver j := by
    intro j hj; simp [mark, bump, fset_ne _ _ hj]
  have cv : ∀ s, s ≠ .src i →
      curVer (mark g (bump st i v) (.src i)).src (mark g (bump st i v) (.src i)).ds s
        = curVer st.src st.ds s ∧
      curVal (mark g (bump st i v) (.src i)).src (mark g (bump st i v) (.src i)).ds s
        = curVal st.src st.ds s := by
    intro s hs
    cases s with
    | src i' =>
      have : i' ≠ i := fun e => hs (by rw [e])
      simp [curVer, curVal, mark, bump, fset_ne _ _ this]
    | der j => exact ⟨rfl, rfl⟩
  have hverI : (mark g (bump st i v) (.src i)).src.ver i = st.ds.wv + 1 := by simp [mark, bump]
  refine ⟨?_, ?_, ?_, ?_, h.trace, h.exact, ?_⟩
  rotate_left 4
  · intro e he hde hst hx
    refine h.ran e he hde (fun hd => hst ?_) hx
    show (if e < g.nEff then markStatus _ _ (st.effStatus e) else st.effStatus e) = .dirty
    rw [hd]; unfold markStatus; repeat' split
    all_goals first | rfl | simp_all
  · intro e d hd; exact Nat.le_succ_of_le (h.ver e d hd)
  · intro e d hd hcur
    by_cases hs : d.sig = .src i
    · exfalso
      have := h.ver e d hd
      rw [hs] at hcur; simp only [curVer] at hcur; rw [hverI] at hcur; omega
    · rw [(cv _ hs).2]; exact h.ghost e d hd (by rw [← (cv _ hs).1]; exact hcur)
  · intro e hde d hd; exact h.conn e hde d hd
  · intro e he hde hcl hx
    have hcl' : markStatus (affEff (bump st i v) (.src i) e) (directEff (bump st i v) (.src i) e)
        (st.effStatus e) = .clean := by
      have : (mark g (bump st i v) (.src i)).effStatus e = .clean := hcl
      simpa [mark, he] using this
    obtain ⟨ha, hcl0⟩ := markStatus_clean hcl'
    obtain ⟨hran, hdeps⟩ := h.clean e he hde hcl0 hx
    refine ⟨hran, fun d hd => ?_⟩
    have hd' : d ∈ st.effDeps e := hd
    obtain ⟨hrx, hcj⟩ := h.conn e hde d hd'
    obtain ⟨hcur, hok⟩ := hdeps d hd'
    have hne : d.sig ≠ .src i := by
      intro hs
      have : affEff (bump st i v) (.src i) e = true := affEff_of (st := bump st i v) hd' hrx (Or.inl hs)
      rw [this] at ha; cases ha
    have hunr : ∀ j, d.sig = .der j → ¬ Reach st.ds (.src i) j := by
      intro j hj hr
      have h1 : affDer (bump st i v).ds (.src i) j = true :=
        affDer_of_reach (hr.congr (ds := st.ds) (ds' := (bump st i v).ds) rfl rfl)
      have : affEff (bump st i v) (.src i) e = true :=
        affEff_of (st := bump st i v) hd' hrx (Or.inr ⟨j, hj, h1⟩)
      rw [this] at ha; cases ha
    refine ⟨by rw [(cv _ hne).1]; exact hcur, fun j hj => ?_⟩
    refine OK.keep (ds := st.ds) (ds' := (mark g (bump st i v) (.src i)).ds)
      (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) ?_
    exact OK.unreached hc hg.below hσ (hok j hj) (hcj j hj) (hunr j hj)

/-- A write of the running effect `e` keeps the invariant of the effects, `e` excepted. -/
theorem setBy_effGood {st : St V} {X : Nat → Prop} (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds)
    (h : EffGoodX g st X) (e : Nat) (hX : X e) (i : Nat) (v : V) : EffGoodX g (setBy g e st i v) X := by
  have h1 := set_effGood g hg hc h i v
  refine ⟨h1.ver, h1.ghost, h1.conn, fun x hx hd hcl hnX => ?_, h1.trace, h1.exact, fun x hx hd hst hnX => ?_⟩
  · have hxe : x ≠ e := fun h => hnX (h ▸ hX)
    rw [setBy_status_ne g hxe] at hcl
    exact h1.clean x hx hd hcl hnX
  · have hxe : x ≠ e := fun h => hnX (h ▸ hX)
    rw [setBy_status_ne g hxe] at hst
    exact h1.ran x hx hd hst hnX

/-- **Dirtiness propagation (effects).** After a Set that changes the value, every effect
  that depends on the source, directly or through deriveds, is not clean and is
  scheduled, unless it is outside the schedule invariant (`R`). -/
theorem set_schedules_effects {st : St V} {R : List Nat} (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds)
    (hs : SchedInvR g st R) (he : EffGood g st)
    (i : Nat) (v : V) (hv : ¬ g.srcEquals i v (st.src.val i) = true) (e : Nat) (hlt : e < g.nEff) (hl : st.live e = true)
    (hd : EffDependsOn st (.src i) e) (hR : e ∉ R) :
    (set g st i v).effStatus e ≠ .clean ∧ e ∈ (set g st i v).sched := by
  have hde : st.dead e = false := by simp [St.live] at hl; exact hl.1
  rw [set_ne g st i v hv]
  have ha : affEff (bump st i v) (.src i) e = true := by
    obtain ⟨d, hdm, hds⟩ := hd
    obtain ⟨hrx, hcj⟩ := he.conn e hde d hdm
    refine affEff_of (st := bump st i v) hdm hrx ?_
    rcases hds with hds | ⟨j, hj, hdj⟩
    · exact Or.inl hds
    · exact Or.inr ⟨j, hj, affDer_of_reach
        ((hdj.reach hc hg.below (hcj j hj)).congr (ds := st.ds) (ds' := (bump st i v).ds) rfl rfl)⟩
  simp only [mark, hlt, ite_true, ha]
  refine ⟨markStatus_true _ _, ?_⟩
  by_cases hdirty : st.effStatus e = .dirty
  · have := hs e (by rw [hdirty]; simp) hl
    exact List.mem_append_left _ (this.2.resolve_right hR)
  · apply List.mem_append_right
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr hlt, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ha, hdirty⟩

/-! ### Get -/

/-- **Get inside the run of an effect** (sec-get): it connects the derived it reads
  (an effect is connected), brings it up to date, and keeps the invariants. -/
theorem getEff_ok (hgr : g.Acyclic) (hrm : g.Std) (σ : Src V) (stk : Stk) (s : Sig)
    (ds : DSt V) (hg : Good g σ ds) (hc : ConnP NoP ds) :
    Good g σ (getEff g σ stk s ds).1 ∧ ConnP NoP (getEff g σ stk s ds).1 ∧
    (∃ b, Frame σ b ds (getEff g σ stk s ds).1 ∧ CFrame b stk ds (getEff g σ stk s ds).1) ∧
    (getEff g σ stk s ds).2 = curVal σ (getEff g σ stk s ds).1 s ∧
    (∀ j, s = .der j → OK σ (getEff g σ stk s ds).1 j ∧ (getEff g σ stk s ds).1.conn j = true) := by
  cases s with
  | src i =>
    exact ⟨hg, hc, ⟨0, Frame.refl _ _ _, CFrame.refl _ _ _⟩, rfl, fun j h => by cases h⟩
  | der j =>
    simp only [getEff, connGet_eq]
    by_cases hsc : ds.conn j = true
    · simp only [hsc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      obtain ⟨g2, o2, f2, cf2, cj2, _, p2, _⟩ := upd_ok hgr hrm stk j ds NoP hg hc (fun _ h => h.elim)
      exact ⟨g2, p2, ⟨j + 1, f2, cf2⟩, rfl, fun j' h => by cases h; exact ⟨o2, by rw [cj2]; exact hsc⟩⟩
    · have hcj : ds.conn j = false := by simpa using hsc
      simp only [hcj, Bool.not_false, Bool.and_self, ite_true]
      have g1 := setConn_good hg j
      have c1 := setConn_cframe ds j (j + 1) stk (Nat.lt_succ_self j)
      have p1 := setConn_connP hc j
      have f1 : Frame σ (j + 1) ds (setConn ds j) :=
        Frame.of_keep (fun _ => Keep.refl _ _) (fun _ _ => rfl) rfl
      have cj1 : (setConn ds j).conn j = true := by simp [setConn]
      obtain ⟨g2, o2, f2, cf2, cj2, _, p2, n2⟩ :=
        upd_ok hgr hrm stk j (setConn ds j) (fun x => NoP x ∨ x = j) g1 p1
          (fun p hp => by rcases hp with hp | hp; exact hp.elim; omega)
      split
      · rename_i had
        obtain ⟨r1, r2, r3⟩ := recon_spec (upd g σ stk j (setConn ds j)) g2.below j
        refine ⟨r1.good g2, ?_, ⟨j + 1, f1.trans (f2.trans r1.frame), c1.trans (cf2.trans r1.cframe)⟩,
          rfl, fun j' h => by cases h; exact ⟨OK.keep (fun y _ => (r1.keep y).1) o2, r3⟩⟩
        have := r1.connP r2 _ p2
        intro x hx hPx
        refine this x hx ?_
        rintro ⟨hx1 | hx1, hx2⟩
        · exact hPx hx1
        · exact hx2 hx1
      · rename_i had
        have hdeps : (setConn ds j).deps j = [] := hg.fresh j (by simpa using had)
        refine ⟨g2, ?_, ⟨j + 1, f1.trans f2, c1.trans cf2⟩, rfl,
          fun j' h => by cases h; exact ⟨o2, by rw [cj2]; exact cj1⟩⟩
        intro x hx hPx
        by_cases hxj : x = j
        · subst hxj; exact n2 hdeps hx
        · exact p2 x hx (fun h => h.elim hPx hxj)

/-- **Get inside `untrack`** while an effect runs (sec-get, sec-untrack): it brings a
  derived up to date without connecting it, and keeps the invariants. -/
theorem getU_ok (hgr : g.Acyclic) (hrm : g.Std) (σ : Src V) (stk : Stk) (s : Sig)
    (ds : DSt V) (hg : Good g σ ds) (hc : ConnP NoP ds) :
    Good g σ (getU g σ stk s ds).1 ∧ ConnP NoP (getU g σ stk s ds).1 ∧
    (∃ b, Frame σ b ds (getU g σ stk s ds).1 ∧ CFrame b stk ds (getU g σ stk s ds).1) := by
  cases s with
  | src i => exact ⟨hg, hc, ⟨0, Frame.refl _ _ _, CFrame.refl _ _ _⟩⟩
  | der j =>
    obtain ⟨g2, _, f2, cf2, _, _, p2, _⟩ := upd_ok hgr hrm stk j ds NoP hg hc (fun _ h => h.elim)
    exact ⟨g2, p2, ⟨j + 1, f2, cf2⟩⟩

/-- Get from outside any reaction keeps the invariants of the deriveds and of connection. -/
theorem get_ok (hgr : g.Acyclic) (hrm : g.Std) {σ : Src V} {ds : DSt V}
    (hg : Good g σ ds) (hc : ConnP NoP ds) (s : Sig) :
    Good g σ (get g σ s ds).1 ∧ ConnP NoP (get g σ s ds).1 ∧ TopFrame σ ds (get g σ s ds).1 := by
  cases s with
  | src i => exact ⟨hg, hc, TopFrame.refl _ _⟩
  | der j =>
    obtain ⟨g1, _, f1, c1, _, _, p1, _⟩ := upd_ok hgr hrm [] j ds NoP hg hc (fun _ h => h.elim)
    exact ⟨g1, p1, TopFrame.of_frame f1 c1⟩

/-- **Get is consistent (pull).** Under the invariant, Get of any signal returns its
  current mathematical value (reactivity.derived.pull, reactivity.derived.glitch-free). -/
theorem get_val (hgr : g.Acyclic) (hrm : g.Std) {σ : Src V} {ds : DSt V}
    (hg : Good g σ ds) (hc : ConnP NoP ds) (s : Sig) : (get g σ s ds).2 = trueVal g σ s := by
  cases s with
  | src i => rfl
  | der j =>
    obtain ⟨g1, o1, _⟩ := upd_ok hgr hrm [] j ds NoP hg hc (fun _ h => h.elim)
    simp [get, g1.ok_val hgr j o1, trueVal]

/-- **Memoization.** Get of a clean derived changes nothing (in particular, runs no
  function) and returns its current mathematical value (reactivity.derived.memo). -/
theorem get_clean (hgr : g.Acyclic) {σ : Src V} {ds : DSt V} (hg : Good g σ ds) (j : Nat)
    (hc : ds.status j = .clean) : get g σ (.der j) ds = (ds, trueDer g σ j) := by
  simp [get, upd_clean g σ [] j ds hc, hg.ok_val hgr j (hg.clean j hc)]

/-- **At most one evaluation per derived per Get** (reactivity.derived.glitch-free: each
  affected derived is evaluated at most once, whatever the number of paths). -/
theorem get_runs_le (hgr : g.Acyclic) (hrm : g.Std) {σ : Src V} {ds : DSt V}
    (hg : Good g σ ds) (hc : ConnP NoP ds) (s : Sig) (x : Nat) :
    (get g σ s ds).1.runs x ≤ ds.runs x + 1 := by
  cases s with
  | src i => exact Nat.le_succ _
  | der j => exact ((upd_ok hgr hrm [] j ds NoP hg hc (fun _ h => h.elim)).2.2.1.runs x).2.1

/-! ### IsDirty for an effect -/

theorem checkDepsTop_ok (hgr : g.Acyclic) (hrm : g.Std) (σ : Src V) :
    ∀ (l : List (Dep V)) (ds : DSt V), Good g σ ds → ConnP NoP ds →
    Good g σ (checkDepsTop g σ l ds).2 ∧ ConnP NoP (checkDepsTop g σ l ds).2 ∧
    TopFrame σ ds (checkDepsTop g σ l ds).2 ∧
    ((checkDepsTop g σ l ds).1 = false → ∀ d ∈ l,
      curVer σ (checkDepsTop g σ l ds).2 d.sig = d.ver ∧
      ∀ j, d.sig = .der j → OK σ (checkDepsTop g σ l ds).2 j)
  | [], ds, hg, hc => ⟨hg, hc, TopFrame.refl _ _, fun _ d hd => by simp at hd⟩
  | d :: rest, ds, hg, hc => by
    unfold checkDepsTop
    split
    · rename_i i hsig
      split
      · rename_i hv
        obtain ⟨h1, h2, h3, h4⟩ := checkDepsTop_ok hgr hrm σ rest ds hg hc
        refine ⟨h1, h2, h3, fun hb d' hd' => ?_⟩
        simp only [List.mem_cons] at hd'
        rcases hd' with hd' | hd'
        · subst hd'
          exact ⟨by simp [hsig, curVer, hv], fun j hj => by simp [hsig] at hj⟩
        · exact h4 hb d' hd'
      · exact ⟨hg, hc, TopFrame.refl _ _, fun hb => by simp at hb⟩
    · rename_i j hsig
      obtain ⟨g1, o1, f1, c1, _, _, p1, _⟩ := upd_ok hgr hrm [] j ds NoP hg hc (fun _ h => h.elim)
      have t1 := TopFrame.of_frame f1 c1
      dsimp only
      split
      · rename_i hv
        obtain ⟨h1, h2, h3, h4⟩ := checkDepsTop_ok hgr hrm σ rest _ g1 p1
        refine ⟨h1, h2, t1.trans h3, fun hb d' hd' => ?_⟩
        simp only [List.mem_cons] at hd'
        rcases hd' with hd' | hd'
        · subst hd'
          have hk2 := h3.ok j o1
          refine ⟨by simp [hsig, curVer, hk2.2.1, hv], fun j' hj' => ?_⟩
          simp [hsig] at hj'; subst hj'
          exact OK.keep h3.ok o1
        · exact h4 hb d' hd'
      · exact ⟨g1, p1, t1, fun hb => by simp at hb⟩

theorem isDirtyEff_ok (hgr : g.Acyclic) (hrm : g.Std) (st : St V) (e : Nat)
    (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds) (he : EffGood g st) :
    (isDirtyEff g st e).2.src = st.src ∧ Good g st.src (isDirtyEff g st e).2.ds ∧
    ConnP NoP (isDirtyEff g st e).2.ds ∧ EffGood g (isDirtyEff g st e).2 ∧
    (isDirtyEff g st e).2.sched = st.sched ∧ (isDirtyEff g st e).2.log = st.log ∧
    (∀ x, x ≠ e → (isDirtyEff g st e).2.effStatus x = st.effStatus x) ∧
    ((isDirtyEff g st e).1 = false → (isDirtyEff g st e).2.effStatus e = .clean) ∧
    ((isDirtyEff g st e).1 = true → (isDirtyEff g st e).2.effStatus e = st.effStatus e ∧
      st.effStatus e ≠ .clean) := by
  unfold isDirtyEff
  split
  · rename_i h; exact ⟨rfl, hg, hc, he, rfl, rfl, fun _ _ => rfl, fun _ => h, fun h' => by simp at h'⟩
  · rename_i h
    exact ⟨rfl, hg, hc, he, rfl, rfl, fun _ _ => rfl, fun h' => by simp at h',
      fun _ => ⟨rfl, by rw [h]; simp⟩⟩
  · rename_i h
    obtain ⟨c1, c2, c3, c4⟩ := checkDepsTop_ok g hgr hrm st.src (st.effDeps e) st.ds hg hc
    have he1 := he.dop c3
    dsimp only
    split
    · exact ⟨rfl, c1, c2, he1, rfl, rfl, fun _ _ => rfl, fun h' => by simp at h',
        fun _ => ⟨rfl, by rw [h]; simp⟩⟩
    · rename_i hb
      have hb' : (checkDepsTop g st.src (st.effDeps e) st.ds).1 = false := by simpa using hb
      refine ⟨rfl, c1, c2, ?_, rfl, rfl, fun x hx => by simp [fset_ne _ _ hx], fun _ => by simp,
        fun h' => by simp at h'⟩
      refine ⟨he1.ver, he1.ghost, he1.conn, ?_, he1.trace, he1.exact, ?_⟩
      · intro x hx hdx hcl hX
        by_cases hxe : x = e
        · subst hxe
          exact ⟨he.ran x hx hdx (by rw [h]; simp) hX, fun d hd => c4 hb' d hd⟩
        · have hcl' : st.effStatus x = .clean := by simpa [fset_ne _ _ hxe] using hcl
          exact he1.clean x hx hdx hcl' hX
      · intro x hx hdx hst hX
        by_cases hxe : x = e
        · subst hxe; exact he.ran x hx hdx (by rw [h]; simp) hX
        · exact he1.ran x hx hdx (by simpa [fset_ne _ _ hxe] using hst) hX

end

/-! ### The reads recorded by the run of an effect -/

theorem Tainted.nil {ds : DSt V} {s : Sig} (h : Tainted [] ds s) : False := by
  induction h with
  | src hi => simp at hi
  | der _ _ ih => exact ih

/-- What the run of an effect knows about the reads it recorded so far (`acc`), `W` being
  the sources that its writes changed: each recorded version is at most WriteVersion and
  identifies the value read, each dependency still has the recorded version or depends on a
  source of `W`, and each derived read is connected and up to date except for `W`. -/
def AccE (W : List Nat) (σ : Src V) (ds : DSt V) (acc : List (Dep V)) : Prop :=
  ∀ d ∈ acc, d.ver ≤ ds.wv ∧ (curVer σ ds d.sig = d.ver → curVal σ ds d.sig = d.val) ∧
    (curVer σ ds d.sig = d.ver ∨ Tainted W ds d.sig) ∧
    ∀ j, d.sig = .der j → ds.conn j = true ∧ OKT W σ ds j

/-- An operation on the deriveds, made while the run is in progress (`stk` contains its
  reads), keeps what the run knows. -/
theorem AccE.dop {g : Graph V} {W : List Nat} {σ : Src V} {ds ds' : DSt V} {acc : List (Dep V)}
    {b : Nat} {stk : Stk} (h : AccE W σ ds acc) (hg : Good g σ ds) (hg' : Good g σ ds')
    (hf : Frame σ b ds ds') (hc : CFrame b stk ds ds')
    (hin : ∀ d ∈ acc, inRuns .spec stk d.sig = true) : AccE W σ ds' acc := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := h d hd
  refine ⟨Nat.le_trans h1 hf.wv, ?_, ?_, ?_⟩
  · cases hs : d.sig with
    | src i => rw [hs] at h2; exact h2
    | der j =>
      rw [hs] at h2
      simp only [curVer, curVal] at h2 ⊢
      intro hv
      rcases hf.ver j with ⟨a, b'⟩ | a
      · rw [b']; exact h2 (by rw [← a]; exact hv)
      · omega
  · cases hs : d.sig with
    | src i =>
      rw [hs] at h3
      rcases h3 with h3 | h3
      · exact Or.inl h3
      · cases h3 with | src hi => exact Or.inr (.src hi)
    | der j =>
      rw [hs] at h3
      obtain ⟨_, t2, t3⟩ := tframe W hg hg' hf j (h4 j hs).2
      by_cases hv : ds'.ver j = ds.ver j
      · rcases h3 with h3 | h3
        · left; simp only [curVer] at h3 ⊢; rw [hv]; exact h3
        · exact Or.inr (t2 h3)
      · exact Or.inr (t3 hv)
  · intro j hj
    obtain ⟨c, o⟩ := h4 j hj
    exact ⟨hc.prot j c (Or.inl (by rw [← hj]; exact hin d hd)), (tframe W hg hg' hf j o).1⟩

/-- AddDependency with step 4 of Get: the first read of a signal records its version and
  value. -/
theorem AccE.addDep {W : List Nat} {σ : Src V} {ds : DSt V} {acc : List (Dep V)} (h : AccE W σ ds acc)
    (s : Sig) (x : V) (hx : x = curVal σ ds s) (hv : curVer σ ds s ≤ ds.wv)
    (hd : ∀ j, s = .der j → ds.conn j = true ∧ OK σ ds j) :
    AccE W σ ds (SvelteReactivity.record acc s (curVer σ ds s) x) := by
  unfold SvelteReactivity.record
  split
  · exact h
  · intro d hd'
    rcases List.mem_append.mp hd' with hm | hm
    · exact h d hm
    · simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨hv, fun _ => hx.symm, Or.inl rfl, fun j hj => ⟨(hd j hj).1, (hd j hj).2.okt W⟩⟩

section
variable (g : Graph V)

theorem set_effRan (st : St V) (i : Nat) (v : V) : (set g st i v).effRan = st.effRan := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]
  · rw [set_ne g st i v h]; rfl

/-- A write that changes source `i`: what the run knows holds with `i` added to `W`. -/
theorem AccE.set {W : List Nat} {st : St V} {acc : List (Dep V)} (h : AccE W st.src st.ds acc)
    (i : Nat) (v : V) (hv : ¬ g.srcEquals i v (st.src.val i) = true) :
    AccE (W ++ [i]) (set g st i v).src (set g st i v).ds acc := by
  rw [set_ne g st i v hv]
  have hσ : ∀ j, j ≠ i → (mark g (bump st i v) (.src i)).src.ver j = st.src.ver j := by
    intro j hj; simp [mark, bump, fset_ne _ _ hj]
  have cv : ∀ s, s ≠ .src i →
      curVer (mark g (bump st i v) (.src i)).src (mark g (bump st i v) (.src i)).ds s
        = curVer st.src st.ds s ∧
      curVal (mark g (bump st i v) (.src i)).src (mark g (bump st i v) (.src i)).ds s
        = curVal st.src st.ds s := by
    intro s hs
    cases s with
    | src i' =>
      have : i' ≠ i := fun e => hs (by rw [e])
      simp [curVer, curVal, mark, bump, fset_ne _ _ this]
    | der j => exact ⟨rfl, rfl⟩
  have hverI : (mark g (bump st i v) (.src i)).src.ver i = st.ds.wv + 1 := by simp [mark, bump]
  have hk : ∀ x, Keep st.ds (mark g (bump st i v) (.src i)).ds x := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := h d hd
  refine ⟨Nat.le_succ_of_le h1, ?_, ?_, fun j hj => ⟨(h4 j hj).1,
    OKT.write (fun _ h => List.mem_append_left _ h) (by simp) hσ hk (h4 j hj).2⟩⟩
  · intro hc
    by_cases hs : d.sig = .src i
    · exfalso; rw [hs] at hc; simp only [curVer] at hc; rw [hverI] at hc; omega
    · rw [(cv _ hs).2]; exact h2 (by rw [← (cv _ hs).1]; exact hc)
  · by_cases hs : d.sig = .src i
    · rw [hs]; exact Or.inr (.src (by simp))
    · rw [(cv _ hs).1]
      exact h3.imp id (Tainted.mono (ds := st.ds) (ds' := (mark g (bump st i v) (.src i)).ds)
        (fun _ h => List.mem_append_left _ h) (fun _ => rfl))

/-- The invariant during the run of effect `e`, which has read `acc`, written `ws` while it
  was clean, and changed the sources `W`; `R` are the effects that the round will still
  visit. -/
structure RunInv (e : Nat) (R W : List Nat) (st : St V) (acc : List (Dep V)) (ws : List Nat) : Prop where
  good : Good g st.src st.ds
  conn : ConnP NoP st.ds
  sched : SchedInvR g st R
  eff : EffGoodX g st (fun x => x = e ∨ x ∈ st.failed)
  acc : AccE W st.src st.ds acc
  ws : st.effStatus e = .clean → ∀ i ∈ W, i ∈ ws

/-- The run of the function of an effect (sec-updatereaction, step 6) keeps the invariant. -/
theorem execEff_ok (hgr : g.Acyclic) (hrm : g.Std) (e : Nat) (R : List Nat) :
    ∀ (p : Eff V) (acc : List (Dep V)) (ws W : List Nat) (st : St V), RunInv g e R W st acc ws →
    ∃ W', RunInv g e R W' (execEff g e p acc ws st).1 (execEff g e p acc ws st).2.1
        (execEff g e p acc ws st).2.2 ∧
      (execEff g e p acc ws st).1.log = st.log ∧
      (execEff g e p acc ws st).1.effDeps = st.effDeps ∧
      (execEff g e p acc ws st).1.effRan = st.effRan ∧
      (p.NoWrite → (execEff g e p acc ws st).1.sched = st.sched ∧ W' = W ∧
        (execEff g e p acc ws st).2.2 = ws ∧ (execEff g e p acc ws st).1.exc = st.exc)
  | .done, acc, ws, W, st, h => ⟨W, h, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | .throw, acc, ws, W, st, h =>
    ⟨W, ⟨h.good, h.conn, h.sched, h.eff.of_eq' g rfl rfl rfl rfl rfl rfl rfl, h.acc, h.ws⟩,
      rfl, rfl, rfl, fun hn => hn.elim⟩
  | .read s k, acc, ws, W, st, h => by
    simp only [execEff]
    obtain ⟨g1, p1, ⟨b, f1, c1⟩, v1, o1⟩ :=
      getEff_ok g hgr hrm st.src [sigs acc ++ [s]] s st.ds h.good h.conn
    generalize getEff g st.src [sigs acc ++ [s]] s st.ds = r at g1 p1 f1 c1 v1 o1
    have hin : ∀ d ∈ acc, inRuns .spec [sigs acc ++ [s]] d.sig = true :=
      fun d hd => inRuns_head _ _ _ (List.mem_append_left _ (mem_sigs hd))
    have hacc := (h.acc.dop h.good g1 f1 c1 hin).addDep s r.2 v1
      (by cases s <;> simp [curVer, g1.srcVer, g1.derVer]) (fun j hj => ⟨(o1 j hj).2, (o1 j hj).1⟩)
    have h' : RunInv g e R W { st with ds := r.1 } (record acc s (curVer st.src r.1 s) r.2) ws :=
      ⟨g1, p1, h.sched, h.eff.dop (TopFrame.of_frame f1 c1), hacc, h.ws⟩
    obtain ⟨W', h1, h2, h3, h4, h5⟩ := execEff_ok hgr hrm e R (k r.2) _ ws W _ h'
    exact ⟨W', h1, h2, h3, h4, fun hn => h5 (hn _)⟩
  | .write i v next, acc, ws, W, st, h => by
    simp only [execEff]
    by_cases hv : g.srcEquals i v (st.src.val i) = true
    · have hws : (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean then ws ++ [i] else ws)
          = ws := by
        simp [hv]
      rw [hws, setBy_self g e st i v hv]
      obtain ⟨W', h1, h2, h3, h4, _⟩ := execEff_ok hgr hrm e R next acc ws W st h
      exact ⟨W', h1, h2, h3, h4, fun hn => absurd hn (by simp [Eff.NoWrite])⟩
    · have h' : RunInv g e R (W ++ [i]) (setBy g e st i v) acc
          (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean then ws ++ [i] else ws) :=
        ⟨set_good g h.good h.conn i v, set_connP g h.conn i v, setBy_schedR g h.sched e i v,
         by rw [setBy_failed]; exact setBy_effGood g h.good h.conn h.eff e (Or.inl rfl) i v, h.acc.set g i v hv, by
          intro hcl i' hi'
          have hcl0 := (setBy_status g e st i v).symm.trans hcl
          simp only [hv, hcl]
          rcases List.mem_append.mp hi' with hi' | hi'
          · exact List.mem_append_left _ (h.ws hcl0 i' hi')
          · exact List.mem_append_right _ hi'⟩
      obtain ⟨W', h1, h2, h3, h4, _⟩ := execEff_ok hgr hrm e R next acc _ _ _ h'
      refine ⟨W', h1, by rw [h2, setBy_log], by rw [h3]; exact (set_ds g st i v).2.2.2.2.2.1,
        by rw [h4]; exact set_effRan g st i v,
        fun hn => absurd hn (by simp [Eff.NoWrite])⟩
  | .readU s k, acc, ws, W, st, h => by
    simp only [execEff]
    obtain ⟨g1, p1, ⟨b, f1, c1⟩⟩ := getU_ok g hgr hrm st.src [sigs acc] s st.ds h.good h.conn
    generalize getU g st.src [sigs acc] s st.ds = r at g1 p1 f1 c1
    have hin : ∀ d ∈ acc, inRuns .spec [sigs acc] d.sig = true :=
      fun d hd => inRuns_head _ _ _ (mem_sigs hd)
    have h' : RunInv g e R W { st with ds := r.1 } acc ws :=
      ⟨g1, p1, h.sched, h.eff.dop (TopFrame.of_frame f1 c1), h.acc.dop h.good g1 f1 c1 hin, h.ws⟩
    obtain ⟨W', h1, h2, h3, h4, h5⟩ := execEff_ok hgr hrm e R (k r.2) acc ws W _ h'
    exact ⟨W', h1, h2, h3, h4, fun hn => h5 (hn _)⟩

/-- The run of an effect only appends to the reads it has recorded (AddDependency). -/
theorem execEff_prefix (e : Nat) :
    ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    ∃ rest, (execEff g e p acc ws st).2.1 = acc ++ rest
  | .done, acc, ws, st => ⟨[], by simp [execEff]⟩
  | .throw, acc, ws, st => ⟨[], by simp [execEff]⟩
  | .read s k, acc, ws, st => by
    simp only [execEff]
    generalize getEff g st.src [sigs acc ++ [s]] s st.ds = r
    obtain ⟨rest, h⟩ := execEff_prefix e (k r.2) (record acc s (curVer st.src r.1 s) r.2) ws
      { st with ds := r.1 }
    rw [h]
    unfold SvelteReactivity.record
    split
    · exact ⟨rest, rfl⟩
    · exact ⟨⟨s, curVer st.src r.1 s, r.2⟩ :: rest, by simp⟩
  | .write i v next, acc, ws, st => by
    simp only [execEff]
    exact execEff_prefix e next acc _ _
  | .readU s k, acc, ws, st => by
    simp only [execEff]
    exact execEff_prefix e _ acc _ _

/-- **The reads of a run up to its first write.** While the run of an effect has changed no
  source, a signal read again has the value of its first read (a source keeps its value, and a
  derived that the run read is up to date and stays so). So the signals that the run records are
  those of a replay of its program up to its first write in which every read is answered by the
  value recorded, plus, if the replay reaches a write, signals read after it. -/
theorem execEff_pre (hgr : g.Acyclic) (hrm : g.Std) (e : Nat) (R : List Nat) :
    ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V), RunInv g e R [] st acc ws →
    (∀ s ∈ p.pre (oracle (execEff g e p acc ws st).2.1),
      (lookup (execEff g e p acc ws st).2.1 s).isSome) ∧
    (p.reachesWrite (oracle (execEff g e p acc ws st).2.1) = false →
      ∀ d ∈ (execEff g e p acc ws st).2.1,
        d ∈ acc ∨ d.sig ∈ p.pre (oracle (execEff g e p acc ws st).2.1))
  | .done, acc, ws, st, _ => ⟨fun s hs => by simp [Eff.pre] at hs, fun _ d hd => Or.inl hd⟩
  | .throw, acc, ws, st, _ =>
    ⟨fun s hs => by simp [Eff.pre] at hs, fun h => by simp [Eff.reachesWrite] at h⟩
  | .write i v next, acc, ws, st, _ =>
    ⟨fun s hs => by simp [Eff.pre] at hs, fun h => by simp [Eff.reachesWrite] at h⟩
  | .readU s k, acc, ws, st, _ =>
    ⟨fun s hs => by simp [Eff.pre] at hs, fun h => by simp [Eff.reachesWrite] at h⟩
  | .read s k, acc, ws, st, h => by
    simp only [execEff]
    obtain ⟨g1, p1, ⟨b, f1, c1⟩, v1, o1⟩ :=
      getEff_ok g hgr hrm st.src [sigs acc ++ [s]] s st.ds h.good h.conn
    generalize getEff g st.src [sigs acc ++ [s]] s st.ds = r at g1 p1 f1 c1 v1 o1
    have hin : ∀ d ∈ acc, inRuns .spec [sigs acc ++ [s]] d.sig = true :=
      fun d hd => inRuns_head _ _ _ (List.mem_append_left _ (mem_sigs hd))
    have hacc0 := h.acc.dop h.good g1 f1 c1 hin
    have hacc := hacc0.addDep s r.2 v1
      (by cases s <;> simp [curVer, g1.srcVer, g1.derVer]) (fun j hj => ⟨(o1 j hj).2, (o1 j hj).1⟩)
    have h' : RunInv g e R [] { st with ds := r.1 } (record acc s (curVer st.src r.1 s) r.2) ws :=
      ⟨g1, p1, h.sched, h.eff.dop (TopFrame.of_frame f1 c1), hacc, h.ws⟩
    obtain ⟨ih1, ih2⟩ := execEff_pre hgr hrm e R (k r.2) _ ws _ h'
    obtain ⟨rest, hrest⟩ := execEff_prefix g e (k r.2) (record acc s (curVer st.src r.1 s) r.2) ws
      { st with ds := r.1 }
    generalize execEff g e (k r.2) (record acc s (curVer st.src r.1 s) r.2) ws { st with ds := r.1 } = res
      at ih1 ih2 hrest ⊢
    -- the run recorded, for `s`, the value of this read
    have hlk : lookup res.2.1 s = some r.2 := by
      rw [hrest]
      unfold SvelteReactivity.record
      by_cases hl : (lookup acc s).isSome
      · simp only [hl, ite_true]
        rw [lookup_append_of_isSome rest hl]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
        obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hw
        obtain ⟨_, hg', hc', _⟩ := hacc0 d hd
        have hcur : curVer st.src r.1 d.sig = d.ver := hc'.resolve_right (fun ht => Tainted.nil ht)
        rw [hw, ← hdv, ← hg' hcur, hds, ← v1]
      · have hnone : lookup acc s = none := by simpa using hl
        simp only [hl, Bool.false_eq_true, ite_false]
        rw [List.append_assoc, lookup_append_of_none _ hnone]
        simp [lookup]
    have ho : oracle res.2.1 s = r.2 := by simp [oracle, hlk]
    simp only [Eff.pre, Eff.reachesWrite, ho]
    refine ⟨fun s' hs' => ?_, fun hw d hd => ?_⟩
    · simp only [List.mem_cons] at hs'
      rcases hs' with hs' | hs'
      · subst hs'; simp [hlk]
      · exact ih1 s' hs'
    · rcases ih2 hw d hd with hm | hm
      · unfold SvelteReactivity.record at hm
        split at hm
        · exact Or.inl hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact Or.inl hm
          · simp only [List.mem_singleton] at hm
            subst hm
            exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ hm)

end

/-! ### CommitDependencies for an effect -/

theorem exists_bound (l : List Sig) : ∃ B, ∀ s ∈ l, ∀ x, s = .der x → x < B := by
  induction l with
  | nil => exact ⟨0, fun s hs => by simp at hs⟩
  | cons s l ih =>
    obtain ⟨B, hB⟩ := ih
    cases s with
    | src i =>
      refine ⟨B, fun s' hs' x hx => ?_⟩
      simp only [List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · cases hx
      · exact hB s' hs' x hx
    | der y =>
      refine ⟨max B (y + 1), fun s' hs' x hx => ?_⟩
      simp only [List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · cases hx; omega
      · have := hB s' hs' x hx; omega

/-- Step 4.a of CommitDependencies for effect `e`. -/
theorem addsEff_spec (e : Nat) (old : List Sig) :
    ∀ (l : List Sig) (ds : DSt V),
    (∀ x, Same ds (l.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds) x) ∧
    (l.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds).wv = ds.wv ∧
    (l.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds).conn = ds.conn ∧
    (∀ s r, r ∈ ds.rx s → r ∈ (l.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds).rx s) ∧
    (∀ s ∈ l, s ∉ old → Rx.eff e ∈ (l.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds).rx s)
  | [], ds => ⟨fun _ => ⟨Keep.refl _ _, rfl⟩, rfl, rfl, fun _ _ h => h, fun _ h => by simp at h⟩
  | s :: l, ds => by
    simp only [List.foldl_cons]
    let ds1 := if s ∈ old then ds else addRx ds s (.eff e)
    have e1 : ∀ x, Same ds ds1 x := by
      intro x; simp only [ds1]; split
      · exact ⟨Keep.refl _ _, rfl⟩
      · exact ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
    have w1 : ds1.wv = ds.wv := by simp only [ds1]; split <;> simp
    have c1 : ds1.conn = ds.conn := by simp only [ds1]; split <;> simp
    have s1 : ∀ s' r, r ∈ ds.rx s' → r ∈ ds1.rx s' := by
      intro s' r h; simp only [ds1]; split
      · exact h
      · exact (mem_addRx _ _ _ _ _).mpr (Or.inl h)
    have a1 : s ∉ old → Rx.eff e ∈ ds1.rx s := by
      intro hs; simp only [ds1, hs, ite_false]; exact (mem_addRx _ _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨e2, w2, c2, s2, a2⟩ := addsEff_spec e old l ds1
    refine ⟨fun x => ⟨(e1 x).1.trans (e2 x).1, (e2 x).2.trans (e1 x).2⟩, w2.trans w1, c2.trans c1,
      fun s' r h => s2 s' r (s1 s' r h), fun s' hs' hn => ?_⟩
    simp only [List.mem_cons] at hs'
    rcases hs' with hs' | hs'
    · subst hs'; exact s2 _ _ (a1 hn)
    · exact a2 s' hs' hn

/-- Step 4.b of CommitDependencies for effect `e`, whose run read `new`. -/
theorem removesEff_spec (e : Nat) (new : List Sig) (B : Nat) :
    ∀ (l : List Sig) (ds : DSt V), (∀ s ∈ l, ∀ x, s = .der x → x < B) →
    RemSpec .spec [new] B (.eff e) (· ∉ new) ds
      (l.foldl (fun a s => if s ∈ new then a else removeR .spec [new] s (.eff e) a) ds) := by
  intro l ds hl
  apply foldl_induct _ _ (RemSpec.refl _ _ _ _ _ ds)
  intro a s hs h
  split
  · exact h
  · rename_i hn
    exact h.trans ((removeR_spec .spec [new] B s (.eff e) a (hl s hs)).mono (Nat.le_refl _)
      (fun s' e => by rw [e]; exact hn))

section
variable (g : Graph V)

/-- **Step 4 of CommitDependencies for an effect** (sec-commitdependencies). The effect is in
  the [[Reactions]] of every signal its run read, and RemoveReaction disconnects no derived
  that the run read (step 2 of sec-removereaction) nor any derived that another effect
  depends on. -/
theorem linkEff_spec (hrm : g.Std) (e : Nat) (old new : List Sig) (ds : DSt V)
    (hold : ∀ s ∈ old, Rx.eff e ∈ ds.rx s) :
    (∀ x, Keep ds (linkEff g e old new ds) x) ∧ (linkEff g e old new ds).wv = ds.wv ∧
    (∀ (σ : Src V), Good g σ ds → Good g σ (linkEff g e old new ds)) ∧
    (ConnP NoP ds → ConnP NoP (linkEff g e old new ds)) ∧
    (∀ s ∈ new, Rx.eff e ∈ (linkEff g e old new ds).rx s) ∧
    (∀ j, Sig.der j ∈ new → ds.conn j = true → (linkEff g e old new ds).conn j = true) ∧
    (∀ f s, f ≠ e → Rx.eff f ∈ ds.rx s → Rx.eff f ∈ (linkEff g e old new ds).rx s) ∧
    (∀ m f, f ≠ e → ds.conn m = true → Rx.eff f ∈ ds.rx (.der m) →
      (linkEff g e old new ds).conn m = true) := by
  unfold linkEff
  rw [hrm.1]
  obtain ⟨e1, w1, c1, s1, a1⟩ := addsEff_spec e old new ds
  generalize new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds = ds1 at e1 w1 c1 s1 a1
  obtain ⟨B, hB⟩ := exists_bound old
  have hr := removesEff_spec e new B old ds1 hB
  generalize old.foldl (fun a s => if s ∈ new then a else removeR .spec [new] s (.eff e) a) ds1 = ds2 at hr
  have kept : ∀ f s, Rx.eff f ∈ ds1.rx s → (f = e → s ∈ new) → Rx.eff f ∈ ds2.rx s := by
    intro f s h hf
    by_cases h2 : Rx.eff f ∈ ds2.rx s
    · exact h2
    · rcases hr.gone s _ h h2 with ⟨he, hT⟩ | ⟨y, hy, _⟩
      · cases he; exact absurd (hf rfl) hT
      · cases hy
  have conn1 : ∀ m, ds.conn m = true → ds1.conn m = true := fun m h => by rw [c1]; exact h
  refine ⟨fun x => ⟨by rw [hr.val, (e1 x).1.1], by rw [hr.ver, (e1 x).1.2.1], by rw [hr.deps, (e1 x).1.2.2.1],
    by rw [hr.runs, (e1 x).1.2.2.2]⟩, by rw [hr.wv, w1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hg
    exact hr.good (hg.keep_all (fun x => (e1 x).1) w1 (fun x => (e1 x).2) conn1)
  · intro hc
    have hc1 : ∀ x, ds1.conn x = true → ¬ NoP x → Rx.der x ≠ Rx.eff e → C1 ds1 x := by
      intro x hx hP _
      rw [c1] at hx
      exact C1.mono (hc x hx hP) (e1 x).1.2.2.1 (fun _ _ h => s1 _ _ h) (fun _ _ _ _ h => conn1 _ h)
    intro x hx hP
    exact hr.connP NoP hc1 x hx hP (by simp)
  · intro s hs
    refine kept e s ?_ (fun _ => hs)
    by_cases ho : s ∈ old
    · exact s1 _ _ (hold s ho)
    · exact a1 s hs ho
  · intro j hj hcj
    cases hn : ds2.conn j
    · obtain ⟨_, hI, _, _, _⟩ := hr.disc j (Or.inl ⟨conn1 j hcj, hn⟩)
      rw [inRuns_head new [] _ hj] at hI; cases hI
    · rfl
  · intro f s hf h
    exact kept f s (s1 _ _ h) (fun e' => absurd e' hf)
  · intro m f hf hm hrx
    cases hn : ds2.conn m
    · obtain ⟨hE, _, _, _, _⟩ := hr.disc m (Or.inl ⟨conn1 m hm, hn⟩)
      have := kept f _ (s1 _ _ hrx) (fun e' => absurd e' hf)
      rw [hE] at this; cases this
    · rfl

/-! ### Self-invalidation and step 7.d -/

theorem directEff_congr {st st' : St V} (h1 : st'.effDeps = st.effDeps) (h2 : st'.ds = st.ds) (s : Sig)
    (e : Nat) : directEff st' s e = directEff st s e := by
  simp [directEff, h1, h2]

theorem affEff_congr {st st' : St V} (h1 : st'.effDeps = st.effDeps) (h2 : st'.ds = st.ds) (s : Sig)
    (e : Nat) : affEff st' s e = affEff st s e := by
  simp [affEff, h1, h2]

theorem scheduleEffect_schedR {st : St V} {R : List Nat} {e : Nat} (he : e < g.nEff)
    (h : SchedInvR g st R) (s : Status) : SchedInvR g (scheduleEffect st e s) R := by
  intro x hx hl
  by_cases hxe : x = e
  · subst hxe; exact ⟨he, Or.inl (by simp [scheduleEffect])⟩
  · simp only [scheduleEffect, fset_ne _ _ hxe] at hx ⊢
    have := h x hx hl
    exact ⟨this.1, this.2.imp (fun m => List.mem_append_left _ m) id⟩

theorem scheduleEffect_not_clean (st : St V) (e : Nat) {s : Status} (hs : s ≠ .clean) :
    (scheduleEffect st e s).effStatus e ≠ .clean := by
  simp only [scheduleEffect, fset_same]
  split
  · simp
  · exact hs

theorem selfInval_spec (e : Nat) (he : e < g.nEff) (R : List Nat) :
    ∀ (ws : List Nat) (st : St V), SchedInvR g st R →
    (selfInval e ws st).src = st.src ∧ (selfInval e ws st).ds = st.ds ∧
    (selfInval e ws st).effDeps = st.effDeps ∧ (selfInval e ws st).effRan = st.effRan ∧
    (selfInval e ws st).log = st.log ∧ SchedInvR g (selfInval e ws st) R ∧
    (∀ x, x ≠ e → (selfInval e ws st).effStatus x = st.effStatus x) ∧
    ((selfInval e ws st).effStatus e = .clean → st.effStatus e = .clean ∧
      ∀ i ∈ ws, directEff st (.src i) e = false ∧ affEff st (.src i) e = false)
  | [], st, h => ⟨rfl, rfl, rfl, rfl, rfl, h, fun _ _ => rfl, fun h' => ⟨h', fun _ h => by simp at h⟩⟩
  | i :: ws, st, h => by
    have hcons : selfInval e (i :: ws) st = selfInval e ws (siStep e st i) := rfl
    rw [hcons]
    have step : (siStep e st i).src = st.src ∧ (siStep e st i).ds = st.ds ∧
        (siStep e st i).effDeps = st.effDeps ∧ (siStep e st i).effRan = st.effRan ∧
        (siStep e st i).log = st.log ∧ SchedInvR g (siStep e st i) R ∧
        (∀ x, x ≠ e → (siStep e st i).effStatus x = st.effStatus x) ∧
        ((siStep e st i).effStatus e = .clean → st.effStatus e = .clean ∧
          directEff st (.src i) e = false ∧ affEff st (.src i) e = false) := by
      unfold siStep
      split
      · rename_i hd
        refine ⟨rfl, rfl, rfl, rfl, rfl, scheduleEffect_schedR g he h _,
          fun x hx => by simp [scheduleEffect, fset_ne _ _ hx], fun hc => ?_⟩
        exact absurd hc (scheduleEffect_not_clean st e (by simp))
      · rename_i hd
        split
        · refine ⟨rfl, rfl, rfl, rfl, rfl, scheduleEffect_schedR g he h _,
            fun x hx => by simp [scheduleEffect, fset_ne _ _ hx], fun hc => ?_⟩
          exact absurd hc (scheduleEffect_not_clean st e (by simp))
        · rename_i ha
          exact ⟨rfl, rfl, rfl, rfl, rfl, h, fun _ _ => rfl,
            fun hc => ⟨hc, by simpa using hd, by simpa using ha⟩⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := step
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := selfInval_spec e he R ws _ t6
    refine ⟨u1.trans t1, u2.trans t2, u3.trans t3, u4.trans t4, u5.trans t5, u6,
      fun x hx => (u7 x hx).trans (t7 x hx), fun hc => ?_⟩
    obtain ⟨c1, c2⟩ := u8 hc
    obtain ⟨c3, c4, c5⟩ := t8 c1
    refine ⟨c3, fun i' hi' => ?_⟩
    simp only [List.mem_cons] at hi'
    rcases hi' with hi' | hi'
    · subst hi'; exact ⟨c4, c5⟩
    · obtain ⟨d1, d2⟩ := c2 i' hi'
      rw [directEff_congr t3 t2, affEff_congr t3 t2] at *
      exact ⟨d1, d2⟩

/-! ### RunEffect -/

/-- The dependencies of effect `e` are those of a replay of its program (items `trace` and `exact`
  of `EffGoodX`, for one effect, which has run). -/
def TraceAt (g : Graph V) (st : St V) (e : Nat) : Prop :=
  st.dead e = false → st.effRan e = true →
  (∀ s ∈ (g.eff e).pre (oracle (st.effDeps e)), (lookup (st.effDeps e) s).isSome) ∧
  ((g.eff e).reachesWrite (oracle (st.effDeps e)) = false →
    ∀ d ∈ st.effDeps e, d.sig ∈ (g.eff e).pre (oracle (st.effDeps e)))

theorem selfInval_life (e : Nat) : ∀ (ws : List Nat) (st : St V), (selfInval e ws st).life = st.life
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).life = st.life
    rw [selfInval_life e ws]
    unfold siStep
    split
    · rfl
    · split <;> rfl

theorem selfInvalIf_life (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    (selfInvalIf e acc ws st).life = st.life := by
  unfold selfInvalIf
  split
  · exact selfInval_life e ws st
  · rfl

theorem recheck_life (e : Nat) (st : St V) : (recheck e st).life = st.life := by
  unfold recheck; split <;> rfl

theorem selfInval_failed (e : Nat) : ∀ (ws : List Nat) (st : St V),
    (selfInval e ws st).failed = st.failed
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).failed = st.failed
    rw [selfInval_failed e ws]
    unfold siStep
    split
    · rfl
    · split <;> rfl

theorem recheck_failed (e : Nat) (st : St V) : (recheck e st).failed = st.failed := by
  unfold recheck; split <;> rfl

theorem selfInvalIf_failed (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    (selfInvalIf e acc ws st).failed = st.failed := by
  unfold selfInvalIf
  split
  · exact selfInval_failed e ws st
  · rfl

theorem execEff_life (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    (execEff g e p acc ws st).1.life = st.life
  | .done, _, _, _ => rfl
  | .read s k, acc, ws, st => by simp only [execEff]; rw [execEff_life]; rfl
  | .write i v next, acc, ws, st => by simp only [execEff]; rw [execEff_life]; exact set_life' g st i v
  | .readU s k, acc, ws, st => by simp only [execEff]; rw [execEff_life]; rfl
  | .throw, _, _, _ => rfl

theorem set_again (st : St V) (i : Nat) (v : V) : (set g st i v).again = st.again := by
  unfold set; split <;> rfl

theorem execEff_again (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    (execEff g e p acc ws st).1.again = st.again
  | .done, _, _, _ => rfl
  | .read s k, acc, ws, st => by simp only [execEff]; rw [execEff_again]
  | .write i v next, acc, ws, st => by simp only [execEff]; rw [execEff_again]; exact set_again g st i v
  | .readU s k, acc, ws, st => by simp only [execEff]; rw [execEff_again]
  | .throw, _, _, _ => rfl

theorem runEff_life (e : Nat) (st : St V) : (runEff g e st).life = st.life := by
  unfold runEff
  have h0 := execEff_life g e (g.eff e) [] [] (runStart e st)
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at h0
  dsimp only
  split
  · exact h0
  · show (recheck e (selfInvalIf e _ _ (commitEff g e _ _))).life = st.life
    rw [recheck_life, selfInvalIf_life]
    exact h0

/-- **RunEffect keeps the invariants** (sec-runeffect, sec-updatereaction). In particular,
  if the effect is clean when its run ends, every dependency it recorded is current: a
  dependency that changed during the run either reaches it through the [[Reactions]] lists
  (step 7.c, which the corrected RemoveReaction keeps possible) or has another version
  (step 7.d). -/
theorem runEff_ok (hgr : g.Acyclic) (hrm : g.Std) (e : Nat) (he : e < g.nEff)
    (R : List Nat) (st : St V) (hde : st.dead e = false) (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds)
    (hs : SchedInvR g st (e :: R)) (hef : EffGood g st) :
    Good g (runEff g e st).src (runEff g e st).ds ∧ ConnP NoP (runEff g e st).ds ∧
    SchedInvR g (runEff g e st) R ∧ EffGood g (runEff g e st) ∧
    (runEff g e st).log = st.log ++ [e] ∧
    ((g.eff e).NoWrite → (runEff g e st).sched = st.sched ∧ (runEff g e st).again = st.again ∧
      (runEff g e st).exc = st.exc) ∧
    TraceAt g (runEff g e st) e := by
  have hs0 : SchedInvR g (runStart e st) R := by
    intro x hx hl
    by_cases hxe : x = e
    · subst hxe; simp [runStart] at hx
    · simp only [runStart, fset_ne _ _ hxe] at hx
      have := hs x hx hl
      refine ⟨this.1, this.2.imp id (fun m => ?_)⟩
      simp only [List.mem_cons] at m
      exact m.resolve_left hxe
  have h0 : RunInv g e R [] (runStart e st) [] [] := by
    refine ⟨hg, hc, hs0, ⟨hef.ver, hef.ghost, hef.conn, ?_, hef.trace, hef.exact, ?_⟩, fun d hd => by simp at hd,
      fun _ i hi => by simp at hi⟩
    rotate_left 1
    · intro x hx hdx hst hX
      have hxe : x ≠ e := fun h => hX (Or.inl h)
      exact hef.ran x hx hdx (by simpa [runStart, fset_ne _ _ hxe] using hst) (fun h => hX (Or.inr h))
    intro x hx hdx hcl hX
    have hxe : x ≠ e := fun h => hX (Or.inl h)
    exact hef.clean x hx hdx (by simpa [runStart, fset_ne _ _ hxe] using hcl) (fun h => hX (Or.inr h))
  obtain ⟨W, ri, l1, d1, r1, n1⟩ := execEff_ok g hgr hrm e R (g.eff e) [] [] [] _ h0
  obtain ⟨pt, px⟩ := execEff_pre g hgr hrm e R (g.eff e) [] [] _ h0
  have hlf := execEff_life g e (g.eff e) [] [] (runStart e st)
  have hag := execEff_again g e (g.eff e) [] [] (runStart e st)
  unfold runEff
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r
    at ri l1 d1 r1 n1 pt px hlf hag
  obtain ⟨st1, acc, ws⟩ := r
  simp only at ri l1 d1 r1 n1 pt px hlf hag ⊢
  have hl1 : st1.dead = st.dead := St.life_dead hlf
  have hcv : commitVers g acc st1 = acc := by unfold commitVers; rw [hrm.1]
  -- CommitDependencies
  have hold : ∀ s ∈ sigs (st1.effDeps e), Rx.eff e ∈ st1.ds.rx s := by
    intro s hs
    simp only [sigs, List.mem_map] at hs
    obtain ⟨d, hd, rfl⟩ := hs
    exact (ri.eff.conn e (by rw [hl1]; exact hde) d hd).1
  obtain ⟨k2, w2, gd2, cp2, nw2, nc2, kf2, kc2⟩ :=
    linkEff_spec g hrm e (sigs (st1.effDeps e)) (sigs acc) st1.ds hold
  have cv2 : curVer st1.src (linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds) = curVer st1.src st1.ds := by
    funext s; cases s <;> simp [curVer, (k2 _).2.1]
  have cl2 : curVal st1.src (linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds) = curVal st1.src st1.ds := by
    funext s; cases s <;> simp [curVal, (k2 _).1]
  have hok2 : ∀ x, OK st1.src st1.ds x → OK st1.src (linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds) x :=
    fun x h => OK.keep (fun y _ => k2 y) h
  have g2 : Good g (commitEff g e acc st1).src (commitEff g e acc st1).ds := gd2 _ ri.good
  have p2 : ConnP NoP (commitEff g e acc st1).ds := cp2 ri.conn
  have s2 : SchedInvR g (commitEff g e acc st1) R := ri.sched
  have ef2 : EffGoodX g (commitEff g e acc st1) (fun x => x = e ∨ x ∈ st1.failed) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 6
    · intro x hx hdx hst hX
      have hxe : x ≠ e := fun h => hX (Or.inl h)
      have := ri.eff.ran x hx hdx hst hX
      simp [commitEff, fset_ne _ _ hxe, this]
    · intro f d hd
      show d.ver ≤ (linkEff g e _ _ st1.ds).wv
      rw [w2]
      by_cases hfe : f = e
      · subst hfe; simp only [commitEff, fset_same, hcv] at hd; exact (ri.acc d hd).1
      · simp only [commitEff, fset_ne _ _ hfe] at hd; exact ri.eff.ver f d hd
    · intro f d hd
      show curVer st1.src (linkEff g e _ _ st1.ds) d.sig = d.ver →
        curVal st1.src (linkEff g e _ _ st1.ds) d.sig = d.val
      rw [cv2, cl2]
      by_cases hfe : f = e
      · subst hfe; simp only [commitEff, fset_same, hcv] at hd; exact (ri.acc d hd).2.1
      · simp only [commitEff, fset_ne _ _ hfe] at hd; exact ri.eff.ghost f d hd
    · intro f hdf d hd
      by_cases hfe : f = e
      · subst hfe
        simp only [commitEff, fset_same, hcv] at hd
        exact ⟨nw2 _ (mem_sigs hd), fun j hj => nc2 j (by rw [← hj]; exact mem_sigs hd)
          ((ri.acc d hd).2.2.2 j hj).1⟩
      · simp only [commitEff, fset_ne _ _ hfe] at hd
        obtain ⟨a, b⟩ := ri.eff.conn f hdf d hd
        exact ⟨kf2 f _ hfe a, fun j hj => kc2 j f hfe (b j hj) (by rw [← hj]; exact a)⟩
    · intro x hx hdx hcl hX
      have hxe : x ≠ e := fun h => hX (Or.inl h)
      obtain ⟨a, b⟩ := ri.eff.clean x hx hdx hcl hX
      refine ⟨by simp [commitEff, fset_ne _ _ hxe, a], fun d hd => ?_⟩
      simp only [commitEff, fset_ne _ _ hxe] at hd
      obtain ⟨c, o⟩ := b d hd
      exact ⟨by show curVer st1.src (linkEff g e _ _ st1.ds) d.sig = d.ver; rw [cv2]; exact c,
        fun j hj => hok2 j (o j hj)⟩
    · intro f hdf hsf hran s hs
      by_cases hfe : f = e
      · subst hfe; simp only [commitEff, fset_same, hcv] at hs ⊢; exact pt s hs
      · simp only [commitEff, fset_ne _ _ hfe] at hran hs hsf ⊢; exact ri.eff.trace f hdf hsf hran s hs
    · intro f hdf hsf hran hw d hd
      by_cases hfe : f = e
      · subst hfe
        simp only [commitEff, fset_same, hcv] at hw hd ⊢
        rcases px hw d hd with h | h
        · simp at h
        · exact h
      · simp only [commitEff, fset_ne _ _ hfe] at hran hw hd hsf ⊢
        exact ri.eff.exact f hdf hsf hran hw d hd
  -- the effect's own recorded dependencies, if it is still clean at the end
  have hdeps2 : (commitEff g e acc st1).effDeps e = acc := by simp [commitEff, hcv]
  by_cases hexc : st1.exc = true
  · -- the run threw (step 8 of sec-updatereaction)
    rw [ite_eq_left hexc]
    have efA : EffGoodX g (commitAbrupt g e acc st1) (fun x => x = e ∨ x ∈ st1.failed) :=
      ef2.clearRan (Or.inl rfl) rfl rfl rfl rfl rfl rfl
        (fun x hx => by simp [commitEff, commitAbrupt, fset_ne _ _ hx]) (fun _ => by simp [commitEff])
    have hA : (commitAbrupt g e acc st1).effDeps e = acc := by simp [commitAbrupt, hcv]
    refine ⟨g2, p2, s2, ?_, ?_, fun hn => ⟨(n1 hn).1, hag, (n1 hn).2.2.2⟩, fun _ _ => ⟨?_, ?_⟩⟩
    · exact (efA.mono (Y := fun x => x ∈ st1.failed ++ [e]) (fun x hx => by
        rcases hx with h | h
        · exact List.mem_append_right _ (by simp [h])
        · exact List.mem_append_left _ h)).of_eq' g rfl rfl rfl rfl rfl rfl rfl
    · show st1.log ++ [e] = st.log ++ [e]
      rw [l1]; rfl
    · show ∀ s ∈ (g.eff e).pre (oracle ((commitAbrupt g e acc st1).effDeps e)),
        (lookup ((commitAbrupt g e acc st1).effDeps e) s).isSome
      rw [hA]; exact pt
    · show (g.eff e).reachesWrite (oracle ((commitAbrupt g e acc st1).effDeps e)) = false →
        ∀ d ∈ (commitAbrupt g e acc st1).effDeps e, d.sig ∈ (g.eff e).pre (oracle ((commitAbrupt g e acc st1).effDeps e))
      rw [hA]
      intro hw d hd
      rcases px hw d hd with h | h
      · simp at h
      · exact h
  rw [ite_eq_right hexc]
  generalize hc2 : commitEff g e acc st1 = st2 at g2 p2 s2 ef2 hdeps2
  have hst2 : st2.effStatus = st1.effStatus ∧ st2.src = st1.src ∧ st2.sched = st1.sched ∧
      st2.log = st1.log ∧ st2.ds = linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds := by
    subst hc2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- self-invalidation (7.c)
  have hsi : (selfInvalIf e acc ws st2).src = st2.src ∧ (selfInvalIf e acc ws st2).ds = st2.ds ∧
      (selfInvalIf e acc ws st2).effDeps = st2.effDeps ∧ (selfInvalIf e acc ws st2).effRan = st2.effRan ∧
      (selfInvalIf e acc ws st2).log = st2.log ∧ SchedInvR g (selfInvalIf e acc ws st2) R ∧
      (∀ x, x ≠ e → (selfInvalIf e acc ws st2).effStatus x = st2.effStatus x) ∧
      ((selfInvalIf e acc ws st2).effStatus e = .clean → st2.effStatus e = .clean ∧
        (acc.isEmpty = false → ws.isEmpty = false →
          ∀ i ∈ ws, directEff st2 (.src i) e = false ∧ affEff st2 (.src i) e = false)) ∧
      (ws = [] → selfInvalIf e acc ws st2 = st2) := by
    unfold selfInvalIf
    split
    · rename_i hcond
      obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := selfInval_spec g e he R ws st2 s2
      refine ⟨u1, u2, u3, u4, u5, u6, u7, fun h => ⟨(u8 h).1, fun _ _ => (u8 h).2⟩, fun hw => ?_⟩
      subst hw; simp at hcond
    · rename_i hcond
      refine ⟨rfl, rfl, rfl, rfl, rfl, s2, fun _ _ => rfl, fun h => ⟨h, fun ha hw => ?_⟩, fun _ => rfl⟩
      exact absurd ⟨h, ha, hw⟩ hcond
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hsi
  generalize hc3 : selfInvalIf e acc ws st2 = st3 at i1 i2 i3 i4 i5 i6 i7 i8 i9
  -- 7.d
  have hrc : (recheck e st3).src = st3.src ∧ (recheck e st3).ds = st3.ds ∧
      (recheck e st3).effDeps = st3.effDeps ∧ (recheck e st3).effRan = st3.effRan ∧
      (recheck e st3).log = st3.log ∧ SchedInvR g (recheck e st3) R ∧
      (∀ x, x ≠ e → (recheck e st3).effStatus x = st3.effStatus x) ∧
      ((recheck e st3).effStatus e = .clean → st3.effStatus e = .clean ∧ staleDeps st3 e = false) ∧
      (staleDeps st3 e = false → recheck e st3 = st3) := by
    unfold recheck
    split
    · rename_i hcond
      refine ⟨rfl, rfl, rfl, rfl, rfl, scheduleEffect_schedR g he i6 _,
        fun x hx => by simp [scheduleEffect, fset_ne _ _ hx], fun h => ?_, fun h => ?_⟩
      · exact absurd h (scheduleEffect_not_clean st3 e (by simp))
      · rw [h] at hcond; simp at hcond
    · rename_i hcond
      refine ⟨rfl, rfl, rfl, rfl, rfl, i6, fun _ _ => rfl, fun h => ⟨h, ?_⟩, fun _ => rfl⟩
      cases hsd : staleDeps st3 e
      · rfl
      · exact absurd ⟨h, hsd⟩ hcond
  obtain ⟨q1, q2, q3, q4, ql, q5, q6, q7, q8⟩ := hrc
  have hds : (recheck e st3).ds = linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds := by
    rw [q2, i2, hst2.2.2.2.2]
  have hsrc : (recheck e st3).src = st1.src := by rw [q1, i1, hst2.2.1]
  have hlq : (recheck e st3).life = st2.life := by
    rw [recheck_life, ← hc3, selfInvalIf_life]
  have hdq : (recheck e st3).dead = st2.dead := St.life_dead hlq
  have hsq : (recheck e st3).susp = st2.susp := St.life_susp hlq
  have hed : (recheck e st3).effDeps = st2.effDeps := by rw [q3, i3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Good g (recheck e st3).src (recheck e st3).ds
    rw [hds, hsrc]; rw [hst2.2.2.2.2, hst2.2.1] at g2; exact g2
  · show ConnP NoP (recheck e st3).ds
    rw [hds]; rw [hst2.2.2.2.2] at p2; exact p2
  · exact q5
  · have he3 : ∀ f, ∀ d ∈ (recheck e st3).effDeps f, d ∈ st2.effDeps f := by
      intro f d hd; rw [hed] at hd; exact hd
    have hfl : (recheck e st3).failed = st1.failed := by
      rw [recheck_failed, ← hc3, selfInvalIf_failed, ← hc2]; rfl
    refine ⟨fun f d hd => ?_, fun f d hd => ?_, fun f hdf d hd => ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 6
    · intro x hx hdx hst hX
      have hdx2 : st2.dead x = false := by rw [← hdq]; exact hdx
      show (recheck e st3).effRan x = true
      rw [q4, i4]
      by_cases hxe : x = e
      · subst hxe; subst hc2; simp [commitEff]
      · refine ef2.ran x hx hdx2 (by rw [← i7 x hxe, ← q6 x hxe]; exact hst) (fun h => h.elim hxe
          (fun hm => hX (List.mem_filter.mpr ⟨by rw [hfl]; exact hm, by simp [hxe]⟩)))
    · show d.ver ≤ (recheck e st3).ds.wv
      rw [q2, i2]; exact ef2.ver f d (he3 f d hd)
    · show curVer (recheck e st3).src (recheck e st3).ds d.sig = d.ver →
        curVal (recheck e st3).src (recheck e st3).ds d.sig = d.val
      rw [q1, q2, i1, i2]; exact ef2.ghost f d (he3 f d hd)
    · show Rx.eff f ∈ (recheck e st3).ds.rx d.sig ∧ ∀ j, d.sig = .der j → (recheck e st3).ds.conn j = true
      rw [q2, i2]; exact ef2.conn f (by rw [← hdq]; exact hdf) d (he3 f d hd)
    · intro x hx hdx hcl hX
      have hdx2 : st2.dead x = false := by rw [← hdq]; exact hdx
      show (recheck e st3).effRan x = true ∧ ∀ d ∈ (recheck e st3).effDeps x,
        curVer (recheck e st3).src (recheck e st3).ds d.sig = d.ver ∧
        ∀ j, d.sig = .der j → OK (recheck e st3).src (recheck e st3).ds j
      rw [q4, i4, q1, q2, i1, i2, hed]
      by_cases hxe : x = e
      · subst hxe
        obtain ⟨hc3, hst⟩ := q7 hcl
        obtain ⟨hcl2, hsi⟩ := i8 hc3
        have hcl1 : st1.effStatus x = .clean := by rw [← hst2.1]; exact hcl2
        have hW := ri.ws hcl1
        refine ⟨by subst hc2; simp [commitEff], fun d hd => ?_⟩
        rw [hdeps2] at hd
        have hcur : curVer st2.src st2.ds d.sig = d.ver := by
          have : staleDeps st3 x = false := hst
          simp only [staleDeps, List.any_eq_false, bne_iff_ne, ne_eq, Classical.not_not] at this
          have h' := this d (by rw [i3, hdeps2]; exact hd)
          rw [i1, i2] at h'; exact h'
        refine ⟨hcur, fun j hj => ?_⟩
        rw [hst2.2.2.2.2, hst2.2.1]
        apply hok2
        obtain ⟨hcj, hokt⟩ := (ri.acc d hd).2.2.2 j hj
        apply hokt.ok
        intro ht
        obtain ⟨i, hiW, hdep⟩ := ht.target
        have hiws := hW i hiW
        have hacc : acc.isEmpty = false := by
          cases acc with
          | nil => simp at hd
          | cons _ _ => rfl
        have hwsne : ws.isEmpty = false := by
          cases ws with
          | nil => simp at hiws
          | cons _ _ => rfl
        have hnot := (hsi hacc hwsne i hiws).2
        have hconn2 : st2.ds.conn j = true := (ef2.conn x hdx2 d (by rw [hdeps2]; exact hd)).2 j hj
        have hrx2 : Rx.eff x ∈ st2.ds.rx d.sig := (ef2.conn x hdx2 d (by rw [hdeps2]; exact hd)).1
        have hdep2 : DependsOn st2.ds (.src i) j := hdep.congr (by rw [hst2.2.2.2.2]; funext y; exact (k2 y).2.2.1)
        have hreach := hdep2.reach p2 g2.below hconn2
        have : affEff st2 (.src i) x = true :=
          affEff_of (by rw [hdeps2]; exact hd) hrx2 (Or.inr ⟨j, hj, affDer_of_reach hreach⟩)
        rw [this] at hnot; cases hnot
      · have hcl' : st2.effStatus x = .clean := by rw [← i7 x hxe, ← q6 x hxe]; exact hcl
        exact ef2.clean x hx hdx2 hcl' (fun h => h.elim hxe
          (fun hm => hX (List.mem_filter.mpr ⟨by rw [hfl]; exact hm, by simp [hxe]⟩)))
    · intro f hdf hsf hran s hs
      change (recheck e st3).effRan f = true at hran
      change s ∈ (g.eff f).pre (oracle ((recheck e st3).effDeps f)) at hs
      show (lookup ((recheck e st3).effDeps f) s).isSome
      rw [hed] at hs ⊢; rw [q4, i4] at hran
      exact ef2.trace f (by rw [← hdq]; exact hdf) (by
        change (recheck e st3).susp f = false ∨ (recheck e st3).effDeps f ≠ [] at hsf
        rw [← hsq, ← hed]; exact hsf) hran s hs
    · intro f hdf hsf hran hw d hd
      change (recheck e st3).effRan f = true at hran
      change (g.eff f).reachesWrite (oracle ((recheck e st3).effDeps f)) = false at hw
      change d ∈ (recheck e st3).effDeps f at hd
      show d.sig ∈ (g.eff f).pre (oracle ((recheck e st3).effDeps f))
      rw [hed] at hw hd ⊢; rw [q4, i4] at hran
      exact ef2.exact f (by rw [← hdq]; exact hdf) (by
        change (recheck e st3).susp f = false ∨ (recheck e st3).effDeps f ≠ [] at hsf
        rw [← hsq, ← hed]; exact hsf) hran hw d hd
  · show (recheck e st3).log ++ [e] = st.log ++ [e]
    rw [ql, i5, hst2.2.2.2.1, l1]; rfl
  · intro hn
    obtain ⟨hsch, hW, hws, hex⟩ := n1 hn
    subst hW
    subst hws
    have hst3 : st3 = st2 := i9 rfl
    have hsd : staleDeps st3 e = false := by
      rw [hst3]
      simp only [staleDeps, List.any_eq_false, bne_iff_ne, ne_eq, Classical.not_not]
      intro d hd
      rw [hdeps2] at hd
      rw [hst2.2.2.2.2, hst2.2.1, cv2]
      rcases (ri.acc d hd).2.2.1 with h | h
      · exact h
      · exact (Tainted.nil h).elim
    refine ⟨?_, ?_, ?_⟩
    · show (recheck e st3).sched = st.sched
      rw [q8 hsd, hst3, hst2.2.2.1]; exact hsch
    · show (recheck e st3).again = st.again
      rw [q8 hsd, hst3, ← hc2]; exact hag
    · show (recheck e st3).exc = st.exc
      rw [q8 hsd, hst3, ← hc2]; exact hex
  · intro _ _
    refine ⟨?_, ?_⟩
    · show ∀ s ∈ (g.eff e).pre (oracle ((recheck e st3).effDeps e)),
        (lookup ((recheck e st3).effDeps e) s).isSome
      rw [hed, hdeps2]; exact pt
    · show (g.eff e).reachesWrite (oracle ((recheck e st3).effDeps e)) = false →
        ∀ d ∈ (recheck e st3).effDeps e, d.sig ∈ (g.eff e).pre (oracle ((recheck e st3).effDeps e))
      rw [hed, hdeps2]
      intro hw d hd
      rcases px hw d hd with h | h
      · simp at h
      · exact h

end

end SvelteReactivity
