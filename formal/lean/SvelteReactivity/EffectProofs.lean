/-
  Annex D.1: properties of Set, MarkReactions, effects and Flush, including connection and
  self-invalidation.
-/
import SvelteReactivity.Effects

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- No derived is between steps 3.c and 3.e of Get. -/
def NoP : Nat → Prop := fun _ => False

/-! ### Programs that read different values -/

/-- Two runs of a program with different answers either read the same signals and return
  the same value, or there is a signal that both read and for which the answers differ (the
  first read whose answer differs). -/
theorem Prog.diverge (o₁ o₂ : Sig → V) : ∀ p : Prog V,
    (∃ s, s ∈ p.reads o₁ ∧ s ∈ p.reads o₂ ∧ o₁ s ≠ o₂ s) ∨ (p.eval o₁ = p.eval o₂ ∧ p.reads o₁ = p.reads o₂)
  | .pure _ => Or.inr ⟨rfl, rfl⟩
  | .read s k => by
    by_cases h : o₁ s = o₂ s
    · rcases Prog.diverge o₁ o₂ (k (o₁ s)) with ⟨s', h1, h2, h3⟩ | ⟨h1, h2⟩
      · left
        refine ⟨s', ?_, ?_, h3⟩
        · simp only [Prog.reads, List.mem_cons]; exact Or.inr h1
        · simp only [Prog.reads, List.mem_cons, ← h]; exact Or.inr h2
      · right
        simp only [Prog.eval, Prog.reads, ← h]
        exact ⟨h1, by rw [h2]⟩
    · left
      exact ⟨s, by simp [Prog.reads], by simp [Prog.reads], h⟩

/-! ### Deriveds that depend on written sources -/

/-- Signal `s` depends, through the recorded dependencies, on a source of `W`. -/
inductive Tainted (W : List Nat) (ds : DSt V) : Sig → Prop
  | src {i : Nat} : i ∈ W → Tainted W ds (.src i)
  | der {w : Nat} {d : Dep V} : d ∈ ds.deps w → Tainted W ds d.sig → Tainted W ds (.der w)

/-- Derived `x` is up to date except for dependencies on the sources of `W`: it has a value,
  and every dependency it recorded, recursively, has its recorded version or depends on a
  source of `W`. This is what a run of an effect knows about the deriveds it read when it
  wrote the sources `W` after reading them. -/
inductive OKT (W : List Nat) (σ : Src V) (ds : DSt V) : Nat → Prop
  | mk {x : Nat} : (ds.val x).isSome →
      (∀ d ∈ ds.deps x, curVer σ ds d.sig = d.ver ∨ Tainted W ds d.sig) →
      (∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → OKT W σ ds j) → OKT W σ ds x

theorem OK.parts {σ : Src V} {ds : DSt V} {x : Nat} (h : OK σ ds x) :
    (ds.val x).isSome ∧ (∀ d ∈ ds.deps x, curVer σ ds d.sig = d.ver) ∧
    (∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → OK σ ds j) := by
  cases h with
  | mk a b c => exact ⟨a, b, c⟩

theorem OK.okt {σ : Src V} {ds : DSt V} (W : List Nat) {x : Nat} (h : OK σ ds x) : OKT W σ ds x := by
  induction h with
  | mk hs hv _ ih => exact .mk hs (fun d hd => Or.inl (hv d hd)) ih

/-- A derived that is up to date except for `W`, and does not depend on `W`, is up to date. -/
theorem OKT.ok {W : List Nat} {σ : Src V} {ds : DSt V} {x : Nat} (h : OKT W σ ds x)
    (hn : ¬ Tainted W ds (.der x)) : OK σ ds x := by
  induction h with
  | @mk x hs hv _ ih =>
    refine .mk hs (fun d hd => ?_) (fun d hd j hj => ih d hd j hj ?_)
    · rcases hv d hd with h | h
      · exact h
      · exact absurd (.der hd h) hn
    · intro ht
      apply hn
      exact .der hd (by rw [hj]; exact ht)

theorem Tainted.mono {W W' : List Nat} {ds ds' : DSt V} (hW : ∀ i ∈ W, i ∈ W')
    (hd : ∀ x, ds'.deps x = ds.deps x) {s : Sig} (h : Tainted W ds s) : Tainted W' ds' s := by
  induction h with
  | src hi => exact .src (hW _ hi)
  | der hm _ ih => exact .der (by rw [hd]; exact hm) ih

theorem OKT.keep_all {W : List Nat} {σ : Src V} {ds ds' : DSt V} (hk : ∀ x, Keep ds ds' x) {x : Nat}
    (h : OKT W σ ds x) : OKT W σ ds' x := by
  induction h with
  | @mk x hs hv _ ih =>
    refine .mk (by rw [(hk x).1]; exact hs) (fun d hd => ?_) (fun d hd j hj => ?_)
    · rw [(hk x).2.2.1] at hd
      rcases hv d hd with h | h
      · left
        cases e : d.sig with
        | src i => rw [e] at h; exact h
        | der j => rw [e] at h; simp only [curVer] at h ⊢; rw [(hk j).2.1]; exact h
      · exact Or.inr (Tainted.mono (fun _ h => h) (fun y => (hk y).2.2.1) h)
    · rw [(hk x).2.2.1] at hd; exact ih d hd j hj

/-- A write to source `i` keeps the deriveds up to date except for `W`, once `i` is in `W`. -/
theorem OKT.write {W W' : List Nat} {σ σ' : Src V} {ds ds' : DSt V} {i : Nat}
    (hW : ∀ j ∈ W, j ∈ W') (hi : i ∈ W') (hσ : ∀ j, j ≠ i → σ'.ver j = σ.ver j)
    (hk : ∀ x, Keep ds ds' x) {x : Nat} (h : OKT W σ ds x) : OKT W' σ' ds' x := by
  induction h with
  | @mk x hs hv _ ih =>
    refine .mk (by rw [(hk x).1]; exact hs) (fun d hd => ?_) (fun d hd j hj => ?_)
    · rw [(hk x).2.2.1] at hd
      rcases hv d hd with h | h
      · cases e : d.sig with
        | src i' =>
          by_cases hii : i' = i
          · subst hii; exact Or.inr (.src hi)
          · left; rw [e] at h; simp only [curVer] at h ⊢; rw [hσ i' hii]; exact h
        | der j => left; rw [e] at h; simp only [curVer] at h ⊢; rw [(hk j).2.1]; exact h
      · exact Or.inr (Tainted.mono hW (fun y => (hk y).2.2.1) h)
    · rw [(hk x).2.2.1] at hd; exact ih d hd j hj

/-- **UpdateDerived keeps what a run knows about the deriveds it read.** For any operation
  on the deriveds that satisfies the value frame (in particular UpdateDerived, Reconnect and
  RemoveReaction): a derived up to date except for `W` stays so; one that depends on `W`
  still does; and one whose version changed depends on `W` afterwards. The last two hold
  because a derived that runs again and gets another value has a first read whose value
  changed, and that read is still among its dependencies. -/
theorem tframe {g : Graph V} {σ : Src V} {b : Nat} {ds ds' : DSt V} (W : List Nat)
    (hg : Good g σ ds) (hg' : Good g σ ds') (hf : Frame σ b ds ds') :
    ∀ x, OKT W σ ds x → OKT W σ ds' x ∧ (Tainted W ds (.der x) → Tainted W ds' (.der x)) ∧
      (ds'.ver x ≠ ds.ver x → Tainted W ds' (.der x)) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
  intro hx
  cases hx with
  | mk hs hcur hrec =>
  have hlow := hg.below x
  have tsig : ∀ d ∈ ds.deps x, Tainted W ds d.sig → Tainted W ds' d.sig := by
    intro d hd ht
    cases hsig : d.sig with
    | src i => rw [hsig] at ht; cases ht with | src hi => exact .src hi
    | der j => rw [hsig] at ht; exact (ih j (hlow d hd j hsig) (hrec d hd j hsig)).2.1 ht
  by_cases hr : ds'.runs x = ds.runs x
  · -- `x` did not run: it keeps its value, version and dependencies
    have hk := (hf.runs x).2.2.2 hr
    refine ⟨.mk (by rw [hk.1]; exact hs) (fun d hd => ?_) (fun d hd j hj => ?_), fun ht => ?_,
      fun hv => absurd hk.2.1 hv⟩
    · rw [hk.2.2.1] at hd
      rcases hcur d hd with c | t
      · cases hsig : d.sig with
        | src i => left; rw [hsig] at c; exact c
        | der j =>
          rw [hsig] at c
          by_cases hv : ds'.ver j = ds.ver j
          · left; simp only [curVer] at c ⊢; rw [hv]; exact c
          · right; exact (ih j (hlow d hd j hsig) (hrec d hd j hsig)).2.2 hv
      · exact Or.inr (tsig d hd t)
    · rw [hk.2.2.1] at hd; exact (ih j (hlow d hd j hj) (hrec d hd j hj)).1
    · cases ht with
      | der hm ht0 => exact .der (by rw [hk.2.2.1]; exact hm) (tsig _ hm ht0)
  · -- `x` ran: it is up to date
    have hok' : OK σ ds' x := (hf.runs x).2.2.1 hr
    obtain ⟨hs', hcur', _⟩ := hok'.parts
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨he0, hr0⟩ := hg.trace x v0 hv0
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hs'
    obtain ⟨he1, hr1⟩ := hg'.trace x v1 hv1
    have mem_new : ∀ s ∈ (g.fn x).reads (oracle (ds'.deps x)), Tainted W ds' s →
        Tainted W ds' (.der x) := by
      intro s hs1 ht
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hr1 s hs1)
      obtain ⟨d, hd, hds, _⟩ := lookup_mem hw
      exact .der hd (by rw [hds]; exact ht)
    have key : (Tainted W ds (.der x) ∨ ds'.ver x ≠ ds.ver x) → Tainted W ds' (.der x) := by
      intro hcase
      rcases Prog.diverge (oracle (ds'.deps x)) (oracle (ds.deps x)) (g.fn x) with
        ⟨s, hsn, hso, hne⟩ | ⟨heq, hrd⟩
      · apply mem_new s hsn
        obtain ⟨wo, hwo⟩ := Option.isSome_iff_exists.mp (hr0 s hso)
        obtain ⟨d0, hd0, hd0s, hd0v⟩ := lookup_mem hwo
        obtain ⟨wn, hwn⟩ := Option.isSome_iff_exists.mp (hr1 s hsn)
        obtain ⟨d1, hd1, hd1s, hd1v⟩ := lookup_mem hwn
        have ho : oracle (ds.deps x) s = d0.val := by simp [oracle, hwo, hd0v]
        have hn : oracle (ds'.deps x) s = d1.val := by simp [oracle, hwn, hd1v]
        rcases hcur d0 hd0 with c | t
        · have g0 := hg.ghost x d0 hd0 c
          have g1 := hg'.ghost x d1 hd1 (hcur' d1 hd1)
          rw [hd0s] at g0
          rw [hd1s] at g1
          have hdiff : curVal σ ds' s ≠ curVal σ ds s := by
            rw [g0, g1, ← ho, ← hn]; exact hne
          cases s with
          | src i => exact absurd rfl hdiff
          | der u =>
            have hu : u < x := hlow d0 hd0 u hd0s
            have hvu : ds'.val u ≠ ds.val u := fun e => hdiff (by simp [curVal, e])
            have hver : ds'.ver u ≠ ds.ver u := by
              rcases hf.ver u with ⟨_, e⟩ | l
              · exact absurd e hvu
              · have := hg.derVer u; omega
            exact (ih u hu (hrec d0 hd0 u hd0s)).2.2 hver
        · have := tsig d0 hd0 t
          rw [hd0s] at this; exact this
      · rcases hcase with ht | hv
        · cases ht with
          | der hm ht0 =>
            have hmm := hg.exact x _ hm
            rw [← hrd] at hmm
            exact mem_new _ hmm (tsig _ hm ht0)
        · -- `x` ran again and read the same values: it read a signal that depends on `W`, or it
          -- was up to date and did not run (the new version may have the same value, since an
          -- equality function need not be reflexive)
          by_cases ht : Tainted W ds (.der x)
          · cases ht with
            | der hm ht0 =>
              have hmm := hg.exact x _ hm
              rw [← hrd] at hmm
              exact mem_new _ hmm (tsig _ hm ht0)
          · exact absurd (hf.ok x (OKT.ok (.mk hs hcur hrec) ht)).2.2.2 hr
    exact ⟨hok'.okt W, fun ht => key (Or.inl ht), fun hv => key (Or.inr hv)⟩

/-! ### Reachability over the [[Reactions]] lists -/

/-- `k` is reached from `s` by MarkReactions: through dependencies whose [[Reactions]]
  contain the dependent. -/
inductive Reach (ds : DSt V) (s : Sig) : Nat → Prop
  | direct {k : Nat} {d : Dep V} : d ∈ ds.deps k → Rx.der k ∈ ds.rx d.sig → d.sig = s → Reach ds s k
  | trans {k j : Nat} {d : Dep V} : d ∈ ds.deps k → Rx.der k ∈ ds.rx d.sig → d.sig = .der j → j < k →
      Reach ds s j → Reach ds s k

theorem affDer_of_reach {ds : DSt V} {s : Sig} {k : Nat} (h : Reach ds s k) : affDer ds s k = true := by
  induction h with
  | @direct k d hd hrx hs =>
    rw [affDer, List.any_eq_true]
    subst hs
    exact ⟨⟨d, hd⟩, List.mem_attach _ _, by simp [hrx]⟩
  | @trans k j d hd hrx hs hj _ ih =>
    rw [affDer, List.any_eq_true]
    refine ⟨⟨d, hd⟩, List.mem_attach _ _, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨hrx, Or.inr ?_⟩
    split
    · rename_i j' h; rw [hs] at h; cases h; simp [hj, ih]
    · rename_i i h; rw [hs] at h; cases h

theorem reach_of_affDer {ds : DSt V} {s : Sig} {k : Nat} (h : affDer ds s k = true) : Reach ds s k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [affDer, List.any_eq_true] at h
    obtain ⟨⟨d, hd⟩, _, hp⟩ := h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hrx, hp⟩ := hp
    rcases hp with hp | hp
    · exact .direct hd hrx hp
    · split at hp
      · rename_i j hj
        split at hp
        · rename_i hlt
          exact .trans hd hrx hj hlt (ih j hlt hp)
        · cases hp
      · cases hp

theorem Reach.congr {ds ds' : DSt V} {s : Sig} {k : Nat} (hd : ds'.deps = ds.deps) (hr : ds'.rx = ds.rx)
    (h : Reach ds s k) : Reach ds' s k := by
  induction h with
  | direct hm hrx hs => exact .direct (by rw [hd]; exact hm) (by rw [hr]; exact hrx) hs
  | trans hm hrx hs hj _ ih => exact .trans (by rw [hd]; exact hm) (by rw [hr]; exact hrx) hs hj ih

/-- `j` depends on `s` through the recorded dependencies. -/
inductive DependsOn (ds : DSt V) (s : Sig) : Nat → Prop
  | direct {k : Nat} {d : Dep V} : d ∈ ds.deps k → d.sig = s → DependsOn ds s k
  | trans {k j : Nat} {d : Dep V} : d ∈ ds.deps k → d.sig = .der j → DependsOn ds s j →
      DependsOn ds s k

theorem Reach.dependsOn {ds : DSt V} {s : Sig} {k : Nat} (h : Reach ds s k) : DependsOn ds s k := by
  induction h with
  | direct hm _ hs => exact .direct hm hs
  | trans hm _ hs _ _ ih => exact .trans hm hs ih

theorem DependsOn.congr {ds ds' : DSt V} {s : Sig} {k : Nat} (hd : ds'.deps = ds.deps)
    (h : DependsOn ds s k) : DependsOn ds' s k := by
  induction h with
  | direct hm hs => exact .direct (by rw [hd]; exact hm) hs
  | trans hm hs _ ih => exact .trans (by rw [hd]; exact hm) hs ih

/-- Under the connection invariant, MarkReactions reaches every connected derived that
  depends on the signal. -/
theorem DependsOn.reach {ds : DSt V} {s : Sig} {k : Nat} (hc : ConnP NoP ds)
    (hb : ∀ x, ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → j < x) (h : DependsOn ds s k) :
    ds.conn k = true → Reach ds s k := by
  induction h with
  | @direct k d hm hs =>
    intro hk
    exact .direct hm (hc k hk id d hm).1 hs
  | @trans k j d hm hs _ ih =>
    intro hk
    have c := hc k hk id d hm
    exact .trans hm c.1 hs (hb k d hm j hs) (ih (c.2 j hs))

/-- What a tainted signal depends on. -/
def TaintTarget (W : List Nat) (ds : DSt V) : Sig → Prop
  | .src i => i ∈ W
  | .der x => ∃ i ∈ W, DependsOn ds (.src i) x

theorem Tainted.target {W : List Nat} {ds : DSt V} {s : Sig} (h : Tainted W ds s) : TaintTarget W ds s := by
  induction h with
  | src hi => exact hi
  | @der w d hm _ ih =>
    cases hs : d.sig with
    | src i => rw [hs] at ih; exact ⟨i, ih, .direct hm hs⟩
    | der j =>
      rw [hs] at ih
      obtain ⟨i, hi, hdep⟩ := ih
      exact ⟨i, hi, .trans hm hs hdep⟩

/-- Effect `e` depends on `s`, directly or through deriveds. -/
def EffDependsOn (st : St V) (s : Sig) (e : Nat) : Prop :=
  ∃ d ∈ st.effDeps e, d.sig = s ∨ ∃ j, d.sig = .der j ∧ DependsOn st.ds s j

theorem affEff_dependsOn {st : St V} {s : Sig} {e : Nat} (h : affEff st s e = true) : EffDependsOn st s e := by
  simp only [affEff, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hdm, _, hp⟩ := h
  refine ⟨d, hdm, ?_⟩
  rcases hp with hp | hp
  · exact Or.inl hp
  · split at hp
    · rename_i j hj
      exact Or.inr ⟨j, hj, (reach_of_affDer hp).dependsOn⟩
    · cases hp

/-! ### markStatus -/

theorem markStatus_clean {a b : Bool} {o : Status} (h : markStatus a b o = .clean) :
    a = false ∧ o = .clean := by
  cases a <;> cases b <;> cases o <;> simp_all [markStatus]

theorem markStatus_true (b : Bool) (o : Status) : markStatus true b o ≠ .clean := by
  cases b <;> cases o <;> simp [markStatus]

theorem markStatus_dirty {a b : Bool} {o : Status} (h : markStatus a b o = .dirty) :
    (a = true ∧ b = true) ∨ o = .dirty := by
  cases a <;> cases b <;> cases o <;> simp_all [markStatus]

/-! ### Set -/

section
variable (g : Graph V)

theorem set_eq_self (st : St V) (i : Nat) (v : V) (h : g.srcEquals i v (st.src.val i) = true) : set g st i v = st := by
  simp [set, h]

/-- The state right before MarkReactions in InternalSet (steps 5 and 2 of sec-internalset). -/
abbrev bump (st : St V) (i : Nat) (v : V) : St V :=
  { st with src := ⟨fset st.src.val i v, fset st.src.ver i (st.ds.wv + 1)⟩, ds := { st.ds with wv := st.ds.wv + 1 },
            prev := recPrev st i, tview := recView st i }

theorem set_ne (st : St V) (i : Nat) (v : V) (h : ¬ g.srcEquals i v (st.src.val i) = true) :
    set g st i v = mark g (bump st i v) (.src i) := by
  simp [set, h, bump]

theorem set_log (st : St V) (i : Nat) (v : V) : (set g st i v).log = st.log := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]
  · rw [set_ne g st i v h]; rfl

theorem set_failed (st : St V) (i : Nat) (v : V) : (set g st i v).failed = st.failed := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]
  · rw [set_ne g st i v h]; rfl

theorem set_exc (st : St V) (i : Nat) (v : V) : (set g st i v).exc = st.exc := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]
  · rw [set_ne g st i v h]; rfl

theorem setBy_src (e : Nat) (st : St V) (i : Nat) (v : V) : (setBy g e st i v).src = (set g st i v).src := rfl

theorem setBy_failed (e : Nat) (st : St V) (i : Nat) (v : V) : (setBy g e st i v).failed = st.failed :=
  set_failed g st i v

theorem setBy_log (e : Nat) (st : St V) (i : Nat) (v : V) : (setBy g e st i v).log = st.log :=
  set_log g st i v

theorem setBy_exc (e : Nat) (st : St V) (i : Nat) (v : V) : (setBy g e st i v).exc = st.exc :=
  set_exc g st i v

/-- **The running effect is passed over** (step 1.a of sec-markreactions): a write made by the
  function of `e` leaves the [[Status]] of `e` as it is. -/
theorem setBy_status (e : Nat) (st : St V) (i : Nat) (v : V) :
    (setBy g e st i v).effStatus e = st.effStatus e := by
  simp [setBy]

/-- For every other effect, a write of the running effect marks as `set` does. -/
theorem setBy_status_ne {e x : Nat} (h : x ≠ e) (st : St V) (i : Nat) (v : V) :
    (setBy g e st i v).effStatus x = (set g st i v).effStatus x := by
  simp [setBy, fset_ne _ _ h]

/-- **A write of the running effect does not schedule it** (step 1.a of sec-markreactions), also
  when its previous run read the source; every other effect is scheduled as by `set`. -/
theorem mem_setBy_sched (e : Nat) (st : St V) (i : Nat) (v : V) (x : Nat) :
    x ∈ (setBy g e st i v).sched ↔ x ∈ (set g st i v).sched ∧ (x ≠ e ∨ x ∈ st.sched) := by
  simp [setBy]

theorem setBy_self (e : Nat) (st : St V) (i : Nat) (v : V) (h : g.srcEquals i v (st.src.val i) = true) :
    setBy g e st i v = st := by
  unfold setBy
  rw [set_eq_self g st i v h]
  have h1 : fset st.effStatus e (st.effStatus e) = st.effStatus := by
    funext x
    by_cases hx : x = e
    · subst hx; simp
    · simp [fset_ne _ _ hx]
  have h2 : st.sched.filter (fun x => decide (x ≠ e) || decide (x ∈ st.sched)) = st.sched :=
    List.filter_eq_self.mpr (fun x hx => by simp [hx])
  simp only [h1, h2]

/-- The lifecycle fields of a state, which the operations of the dependency machine (Get,
  Set, IsDirty, UpdateReaction) do not change. -/
def St.life (st : St V) :=
  (st.dead, st.inert, st.paused, st.susp, st.td, st.flushing, st.ev)

theorem St.life_dead {st st' : St V} (h : st'.life = st.life) : st'.dead = st.dead :=
  congrArg (fun x => x.1) h
theorem St.life_inert {st st' : St V} (h : st'.life = st.life) : st'.inert = st.inert :=
  congrArg (fun x => x.2.1) h
theorem St.life_susp {st st' : St V} (h : st'.life = st.life) : st'.susp = st.susp :=
  congrArg (fun x => x.2.2.2.1) h
theorem St.life_live {st st' : St V} (h : st'.life = st.life) : st'.live = st.live := by
  funext e; simp [St.live, St.life_dead h, St.life_inert h]

/-- A Set changes nothing in the lifecycle of the effects. -/
theorem set_life (st : St V) (i : Nat) (v : V) :
    (set g st i v).dead = st.dead ∧ (set g st i v).inert = st.inert ∧
    (set g st i v).paused = st.paused ∧ (set g st i v).susp = st.susp ∧ (set g st i v).td = st.td ∧
    (set g st i v).flushing = st.flushing ∧ (set g st i v).ev = st.ev ∧
    (set g st i v).effRan = st.effRan ∧ (set g st i v).effDeps = st.effDeps := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]; simp
  · rw [set_ne g st i v h]; simp [mark, bump]

theorem set_life' (st : St V) (i : Nat) (v : V) : (set g st i v).life = st.life := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := set_life g st i v
  simp only [St.life, a1, a2, a3, a4, a5, a6, a7]

/-- What a Set changes in the deriveds: only statuses and WriteVersion. -/
theorem set_ds (st : St V) (i : Nat) (v : V) :
    (∀ x, Keep st.ds (set g st i v).ds x) ∧ (set g st i v).ds.conn = st.ds.conn ∧
    (set g st i v).ds.rx = st.ds.rx ∧ (set g st i v).ds.deps = st.ds.deps ∧
    st.ds.wv ≤ (set g st i v).ds.wv ∧ (set g st i v).effDeps = st.effDeps ∧
    (∀ j, j ≠ i → (set g st i v).src.ver j = st.src.ver j) ∧
    (∀ j, j ≠ i → (set g st i v).src.val j = st.src.val j) := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]
    exact ⟨fun _ => Keep.refl _ _, rfl, rfl, rfl, Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [set_ne g st i v h]
    exact ⟨fun _ => Keep.refl _ _, rfl, rfl, rfl, Nat.le_succ _, rfl,
      fun j hj => by simp [mark, bump, fset_ne _ _ hj], fun j hj => by simp [mark, bump, fset_ne _ _ hj]⟩

/-- A derived that is up to date, connected and not reached from source `i` stays up to date
  when only the version of `i` changes. -/
theorem OK.unreached {σ σ' : Src V} {ds : DSt V} {i : Nat} (hc : ConnP NoP ds)
    (hb : ∀ x, ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → j < x)
    (hσ : ∀ j, j ≠ i → σ'.ver j = σ.ver j) :
    ∀ {x}, OK σ ds x → ds.conn x = true → ¬ Reach ds (.src i) x → OK σ' ds x := by
  intro x hx
  induction hx with
  | @mk x hs hv hok ih =>
    intro hconn hnr
    have c := hc x hconn id
    refine .mk hs (fun d hd => ?_) (fun d hd j hj => ih d hd j hj ((c d hd).2 j hj)
      (fun hr => hnr (.trans hd (c d hd).1 hj (hb x d hd j hj) hr)))
    have h := hv d hd
    cases e : d.sig with
    | src i' =>
      by_cases hii : i' = i
      · subst hii; exact absurd (.direct hd (c d hd).1 e) hnr
      · rw [e] at h; simp only [curVer] at h ⊢; rw [hσ i' hii]; exact h
    | der j => rw [e] at h; exact h

/-- The invariant of the deriveds is preserved by Set. -/
theorem set_good {st : St V} (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds) (i : Nat) (v : V) :
    Good g (set g st i v).src (set g st i v).ds := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]; exact hg
  rw [set_ne g st i v h]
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show fset st.src.ver i (st.ds.wv + 1) x ≤ st.ds.wv + 1
    simp only [fset_apply]; split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (hg.srcVer x)
  · intro j; exact Nat.le_succ_of_le (hg.derVer j)
  · intro x d hd; exact Nat.le_succ_of_le (hg.depVer x d hd)
  · intro x d hd hcur
    by_cases hs : d.sig = .src i
    · exfalso
      have := hg.depVer x d hd
      rw [hs] at hcur; simp only [curVer] at hcur; rw [hverI] at hcur; omega
    · rw [(cv _ hs).2]; exact hg.ghost x d hd (by rw [← (cv _ hs).1]; exact hcur)
  · exact hg.below
  · exact hg.trace
  · intro x hx
    obtain ⟨ha, hcl⟩ := markStatus_clean hx
    have hok := hg.clean x hcl
    have hσ : ∀ j, j ≠ i → (mark g (bump st i v) (.src i)).src.ver j = st.src.ver j := by
      intro j hj; simp [mark, bump, fset_ne _ _ hj]
    rcases hg.cleanConn x hcl with hcx | hnil
    · refine OK.keep (ds := st.ds) (ds' := (mark g (bump st i v) (.src i)).ds)
        (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) ?_
      exact OK.unreached hc hg.below hσ hok hcx (fun hr => by
        have := affDer_of_reach (hr.congr (ds := st.ds) (ds' := (bump st i v).ds) rfl rfl)
        rw [this] at ha; cases ha)
    · obtain ⟨h1, _, _⟩ := hok.parts
      refine .mk h1 (fun d hd => ?_) (fun d hd => ?_) <;>
      · have hd' : d ∈ st.ds.deps x := hd
        simp [hnil] at hd'
  · intro x hx
    rcases markStatus_dirty hx with ⟨_, hdir⟩ | hdx
    · right
      simp only [directDer, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdir
      obtain ⟨d, hd, hs, _⟩ := hdir
      refine ⟨d, hd, i, hs, ?_⟩
      have := hg.depVer x d hd
      rw [hverI]; omega
    · rcases hg.dirty x hdx with h' | ⟨d, hd, i', hi', hne⟩
      · exact Or.inl h'
      · right
        refine ⟨d, hd, i', hi', ?_⟩
        by_cases hii : i' = i
        · subst hii; have := hg.depVer x d hd; rw [hverI]; omega
        · simp [mark, bump, fset_ne _ _ hii]; exact hne
  · intro x hx
    exact hg.cleanConn x (markStatus_clean hx).2
  · exact hg.fresh
  · exact hg.exact

theorem set_connP {st : St V} {P : Nat → Prop} (hc : ConnP P st.ds) (i : Nat) (v : V) :
    ConnP P (set g st i v).ds := by
  obtain ⟨_, hconn, hrx, hdeps, _⟩ := set_ds g st i v
  intro x hx hP
  rw [hconn] at hx
  exact C1.mono (hc x hx hP) (by rw [hdeps]) (fun _ _ h => by rw [hrx]; exact h)
    (fun _ _ _ _ h => by rw [hconn]; exact h)

/-- Invariant of the schedule, relative to a list `R` of effects that will still be
  visited: every live effect that is not clean is scheduled (or will be visited). A destroyed
  or inert effect is skipped by the traversal (steps 2.b of sec-traverseeffecttree and 1.a of
  sec-runusereffects), so it may be left out of the schedule; ResumeEffect schedules it again
  (sec-resumeeffect). -/
def SchedInvR (st : St V) (R : List Nat) : Prop :=
  ∀ e, st.effStatus e ≠ .clean → st.live e = true → e < g.nEff ∧ (e ∈ st.sched ∨ e ∈ R)

/-- Every live effect that is not clean is scheduled. -/
def SchedInv (st : St V) : Prop := SchedInvR g st []

theorem set_schedR {st : St V} {R : List Nat} (h : SchedInvR g st R) (i : Nat) (v : V) :
    SchedInvR g (set g st i v) R := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv]; exact h
  rw [set_ne g st i v hv]
  intro e he hl
  have hl' : st.live e = true := hl
  simp only [mark] at he ⊢
  split at he
  · rename_i hlt
    cases ha : affEff (bump st i v) (.src i) e
    · rw [ha] at he
      have := h e (by simpa [markStatus] using he) hl'
      exact ⟨this.1, this.2.imp (fun m => List.mem_append_left _ m) id⟩
    · by_cases hd : st.effStatus e = .dirty
      · have := h e (by rw [hd]; simp) hl'
        exact ⟨this.1, this.2.imp (fun m => List.mem_append_left _ m) id⟩
      · refine ⟨hlt, Or.inl (List.mem_append_right _ ?_)⟩
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr hlt, by simp [ha, hd]⟩
  · have := h e he hl'
    exact ⟨this.1, this.2.imp (fun m => List.mem_append_left _ m) id⟩

theorem setBy_schedR {st : St V} {R : List Nat} (h : SchedInvR g st R) (e i : Nat) (v : V) :
    SchedInvR g (setBy g e st i v) R := by
  have h1 := set_schedR g h i v
  intro x hx hl
  have hl0 : (set g st i v).live x = true := hl
  by_cases hxe : x = e
  · subst hxe
    rw [setBy_status] at hx
    have hl' : st.live x = true := by
      rw [St.life_live (set_life' g st i v)] at hl0; exact hl0
    obtain ⟨a, b⟩ := h x hx hl'
    refine ⟨a, b.imp (fun hm => (mem_setBy_sched g x st i v x).mpr ⟨?_, Or.inr hm⟩) id⟩
    by_cases hv : g.srcEquals i v (st.src.val i) = true
    · rw [set_eq_self g st i v hv]; exact hm
    · rw [set_ne g st i v hv]; exact List.mem_append_left _ hm
  · rw [setBy_status_ne g hxe] at hx
    obtain ⟨a, b⟩ := h1 x hx hl0
    exact ⟨a, b.imp (fun hm => (mem_setBy_sched g e st i v x).mpr ⟨hm, Or.inl hxe⟩) id⟩

/-- The status of an effect after a Set is clean only if it was clean before. -/
theorem set_effStatus_clean (st : St V) (i : Nat) (v : V) (e : Nat)
    (h : (set g st i v).effStatus e = .clean) : st.effStatus e = .clean := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv] at h; exact h
  rw [set_ne g st i v hv] at h
  simp only [mark] at h
  split at h
  · exact (markStatus_clean h).2
  · exact h

/-- **Dirtiness propagation (deriveds).** After a Set that changes the value, every
  derived that transitively depends on the source is not clean. -/
theorem set_marks_deriveds {st : St V} (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds) (i : Nat) (v : V)
    (hv : ¬ g.srcEquals i v (st.src.val i) = true) (k : Nat) (hd : DependsOn st.ds (.src i) k) :
    (set g st i v).ds.status k ≠ .clean := by
  rw [set_ne g st i v hv]
  show markStatus _ _ _ ≠ .clean
  by_cases hk : st.ds.conn k = true
  · rw [affDer_of_reach ((hd.reach hc hg.below hk).congr (ds := st.ds) (ds' := (bump st i v).ds) rfl rfl)]
    exact markStatus_true _ _
  · intro hcl
    have hcl0 := (markStatus_clean hcl).2
    rcases hg.cleanConn k hcl0 with h | h
    · exact hk h
    · cases hd with
      | direct hm _ => rw [h] at hm; simp at hm
      | trans hm _ _ => rw [h] at hm; simp at hm

/-- A Set changes the status of no derived that does not depend on the source. -/
theorem set_keeps_deriveds {st : St V} (i : Nat) (v : V) (k : Nat)
    (hd : ¬ DependsOn st.ds (.src i) k) : (set g st i v).ds.status k = st.ds.status k := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv]
  rw [set_ne g st i v hv]
  show markStatus (affDer (bump st i v).ds (.src i) k) _ _ = _
  have ha : affDer (bump st i v).ds (.src i) k = false := by
    cases h : affDer (bump st i v).ds (.src i) k
    · rfl
    · exact absurd ((reach_of_affDer h).congr (ds := (bump st i v).ds) (ds' := st.ds) rfl rfl).dependsOn hd
  rw [ha]
  simp [markStatus]

/-- A Set changes the status of, and schedules, no effect that does not depend on the
  source. -/
theorem set_keeps_effects {st : St V} (i : Nat) (v : V) (e : Nat)
    (hd : ¬ EffDependsOn st (.src i) e) :
    (set g st i v).effStatus e = st.effStatus e ∧ (e ∈ (set g st i v).sched → e ∈ st.sched) := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv]; exact ⟨rfl, id⟩
  rw [set_ne g st i v hv]
  have ha : affEff (bump st i v) (.src i) e = false := by
    cases h : affEff (bump st i v) (.src i) e
    · rfl
    · exfalso
      apply hd
      obtain ⟨d, hdm, hp⟩ := affEff_dependsOn h
      exact ⟨d, hdm, hp.imp id (fun ⟨j, hj, hdj⟩ =>
        ⟨j, hj, hdj.congr (ds := (bump st i v).ds) (ds' := st.ds) rfl⟩)⟩
  constructor
  · simp only [mark, ha]
    split <;> simp [markStatus]
  · intro hm
    simp only [mark] at hm
    rcases List.mem_append.mp hm with h | h
    · exact h
    · rw [List.mem_filter, ha] at h; simp at h

/-- A Set marks every connected direct dependent dirty. -/
theorem set_marks_direct {st : St V} (hc : ConnP NoP st.ds) (i : Nat) (v : V) (hv : ¬ g.srcEquals i v (st.src.val i) = true)
    (k : Nat) (hk : st.ds.conn k = true)
    (d : Dep V) (hd : d ∈ st.ds.deps k) (hs : d.sig = .src i) :
    (set g st i v).ds.status k = .dirty := by
  rw [set_ne g st i v hv]
  show markStatus _ _ _ = .dirty
  have hrx := (hc k hk id d hd).1
  have h1 : affDer (bump st i v).ds (.src i) k = true :=
    affDer_of_reach (.direct (ds := (bump st i v).ds) hd hrx hs)
  have h2 : directDer (bump st i v).ds (.src i) k = true := by
    simp only [directDer, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨d, hd, hs, by rw [← hs]; exact hrx⟩
  rw [h1, h2]; rfl

/-- A change gives the source a version that no recorded dependency has
  (reactivity.version.new-on-change). -/
theorem set_new_version {st : St V} (hg : Good g st.src st.ds) (i : Nat) (v : V)
    (hv : ¬ g.srcEquals i v (st.src.val i) = true) :
    (set g st i v).src.ver i = st.ds.wv + 1 ∧ st.src.ver i < (set g st i v).src.ver i ∧
    ∀ x, ∀ d ∈ st.ds.deps x, d.ver < (set g st i v).src.ver i := by
  rw [set_ne g st i v hv]
  refine ⟨by simp [mark], ?_, ?_⟩
  · show st.src.ver i < fset st.src.ver i (st.ds.wv + 1) i
    simp; exact Nat.lt_succ_of_le (hg.srcVer i)
  · intro x d hd
    show d.ver < fset st.src.ver i (st.ds.wv + 1) i
    simp; exact Nat.lt_succ_of_le (hg.depVer x d hd)

end

end SvelteReactivity
