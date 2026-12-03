/-
  Annex D.1: preservation of the invariants of the deriveds and of connection by
  UpdateDerived.
-/
import SvelteReactivity.Conn

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Up-to-date and stale deriveds -/

/-- Derived `k` is stale: it never ran, or a dependency it recorded has another version. -/
def Stale (σ : Src V) (ds : DSt V) (k : Nat) : Prop :=
  ds.val k = none ∨ ∃ d ∈ ds.deps k, curVer σ ds d.sig ≠ d.ver

theorem Stale.not_ok {σ : Src V} {ds : DSt V} {k : Nat} (h : Stale σ ds k) : ¬ OK σ ds k := by
  intro hk
  cases hk with
  | mk hs hv _ =>
  rcases h with h | ⟨d, hd, hne⟩
  · rw [h] at hs; cases hs
  · exact hne (hv d hd)

theorem Stale.frame {g : Graph V} {σ : Src V} {b : Nat} {ds ds' : DSt V} {k : Nat} (hg : Good g σ ds)
    (hf : Frame σ b ds ds') (hk : b ≤ k) (h : Stale σ ds k) : Stale σ ds' k := by
  have hs := (hf.above k hk).1
  rcases h with h | ⟨d, hd, hne⟩
  · left; rw [hs.1]; exact h
  · right
    refine ⟨d, by rw [hs.2.2.1]; exact hd, ?_⟩
    cases e : d.sig with
    | src i => rw [e] at hne; simpa [curVer] using hne
    | der j =>
      rw [e] at hne
      simp only [curVer] at hne ⊢
      rcases hf.ver j with ⟨h1, _⟩ | h1
      · rw [h1]; exact hne
      · have := hg.depVer k d hd; omega

/-- Up-to-date deriveds below `b` stay up to date when nothing below `b` changes. -/
theorem OK.keep_below {σ : Src V} {ds ds' : DSt V} {b : Nat}
    (hk : ∀ y, y < b → Keep ds ds' y) (hb : ∀ x, ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → j < x) :
    ∀ {x}, OK σ ds x → x < b → OK σ ds' x := by
  intro x hx
  induction hx with
  | @mk x hs hv hok ih =>
    intro hxb
    have hkx := hk x hxb
    refine .mk (by rw [hkx.1]; exact hs) (fun d hd => ?_) (fun d hd j hj => ?_)
    · rw [hkx.2.2.1] at hd
      cases e : d.sig with
      | src i => have := hv d hd; rw [e] at this; simpa [curVer] using this
      | der j =>
        have := hv d hd
        rw [e] at this
        have hjx := hb x d hd j e
        simpa [curVer, (hk j (by omega)).2.1] using this
    · rw [hkx.2.2.1] at hd
      exact ih d hd j hj (by have := hb x d hd j hj; omega)

/-- Up-to-date deriveds stay up to date when only a stale derived `k` changes, and `k` is
  up to date afterwards. -/
theorem OK.after {σ : Src V} {ds ds' : DSt V} {k : Nat} (hk' : OK σ ds' k)
    (hsame : ∀ y, y ≠ k → Keep ds ds' y) (hnk : ¬ OK σ ds k) : ∀ {x}, OK σ ds x → OK σ ds' x := by
  intro x hx
  induction hx with
  | @mk x hs hv hok ih =>
    have hxk : x ≠ k := by
      intro e; subst e; exact hnk (.mk hs hv hok)
    have hkx := hsame x hxk
    refine .mk (by rw [hkx.1]; exact hs) (fun d hd => ?_) (fun d hd j hj => ?_)
    · rw [hkx.2.2.1] at hd
      cases e : d.sig with
      | src i => have := hv d hd; rw [e] at this; simpa [curVer] using this
      | der j =>
        have := hv d hd
        rw [e] at this
        have hjk : j ≠ k := by intro e'; subst e'; exact hnk (hok d hd _ e)
        simpa [curVer, (hsame j hjk).2.1] using this
    · rw [hkx.2.2.1] at hd
      exact ih d hd j hj

/-! ### Status changes -/

theorem Good.keep_all {g : Graph V} {σ : Src V} {ds ds' : DSt V} (hg : Good g σ ds)
    (hk : ∀ x, Keep ds ds' x) (hwv : ds'.wv = ds.wv) (hst : ∀ x, ds'.status x = ds.status x)
    (hconn : ∀ x, ds.conn x = true → ds'.conn x = true) : Good g σ ds' := by
  have hval : ds'.val = ds.val := funext fun x => (hk x).1
  have hver : ds'.ver = ds.ver := funext fun x => (hk x).2.1
  have hdeps : ds'.deps = ds.deps := funext fun x => (hk x).2.2.1
  have cv : curVer σ ds' = curVer σ ds := by funext s; cases s <;> simp [curVer, hver]
  have cl : curVal σ ds' = curVal σ ds := by funext s; cases s <;> simp [curVal, hval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hwv]; exact hg.srcVer i
  · intro j; rw [hwv, hver]; exact hg.derVer j
  · intro x d hd; rw [hwv]; rw [hdeps] at hd; exact hg.depVer x d hd
  · intro x d hd hc; rw [hdeps] at hd; rw [cv] at hc; rw [cl]; exact hg.ghost x d hd hc
  · intro x d hd; rw [hdeps] at hd; exact hg.below x d hd
  · intro x v hv; rw [hval] at hv; rw [hdeps]; exact hg.trace x v hv
  · intro x hx; rw [hst] at hx; exact OK.keep (fun y _ => hk y) (hg.clean x hx)
  · intro x hx; rw [hst] at hx; rw [hval, hdeps]; exact hg.dirty x hx
  · intro x hx; rw [hst] at hx; rw [hdeps]
    rcases hg.cleanConn x hx with h' | h'
    · exact Or.inl (hconn x h')
    · exact Or.inr h'
  · intro x hx; rw [hval] at hx; rw [hdeps]; exact hg.fresh x hx
  · intro x d hd; rw [hdeps] at hd ⊢; exact hg.exact x d hd

/-- Step 5 of IsDirty: a connected derived that is up to date becomes clean. -/
theorem Good.mark_clean {g : Graph V} {σ : Src V} {ds : DSt V} (hg : Good g σ ds) (k : Nat)
    (hok : OK σ ds k) (hc : ds.conn k = true) :
    Good g σ { ds with status := fset ds.status k .clean } := by
  have hk : ∀ x, Keep ds { ds with status := fset ds.status k .clean } x := fun _ => Keep.refl _ _
  refine ⟨hg.srcVer, hg.derVer, hg.depVer, hg.ghost, hg.below, hg.trace, ?_, ?_, ?_, hg.fresh, hg.exact⟩
  · intro x hx
    by_cases hxk : x = k
    · subst hxk; exact OK.keep (fun y _ => hk y) hok
    · simp only [fset_ne _ _ hxk] at hx; exact OK.keep (fun y _ => hk y) (hg.clean x hx)
  · intro x hx
    by_cases hxk : x = k
    · subst hxk; simp at hx
    · simp only [fset_ne _ _ hxk] at hx; exact hg.dirty x hx
  · intro x hx
    by_cases hxk : x = k
    · subst hxk; exact Or.inl hc
    · simp only [fset_ne _ _ hxk] at hx; exact hg.cleanConn x hx

/-- Step 3.c of Get: setting [[Connected]]. -/
def setConn (ds : DSt V) (j : Nat) : DSt V := { ds with conn := fset ds.conn j true }

theorem setConn_good {g : Graph V} {σ : Src V} {ds : DSt V} (hg : Good g σ ds) (j : Nat) :
    Good g σ (setConn ds j) :=
  hg.keep_all (fun _ => Keep.refl _ _) rfl (fun _ => rfl)
    (fun x h => by simp only [setConn, fset_apply]; split <;> simp [h])

theorem setConn_cframe (ds : DSt V) (j b : Nat) (stk : Stk) (hj : j < b) :
    CFrame b stk ds (setConn ds j) where
  connAbove x hx := by
    simp only [setConn, fset_apply]
    split
    · omega
    · rfl
  rxAbove _ _ := rfl
  keep _ _ h _ := h
  prot m h _ := by simp only [setConn, fset_apply]; split <;> simp [h]

theorem setConn_connP {P : Nat → Prop} {ds : DSt V} (hc : ConnP P ds) (j : Nat) :
    ConnP (fun x => P x ∨ x = j) (setConn ds j) := by
  intro x hx hP
  have hxj : x ≠ j := fun e => hP (Or.inr e)
  have hx' : ds.conn x = true := by simpa [setConn, fset_ne _ _ hxj] using hx
  exact C1.mono (hc x hx' (fun h => hP (Or.inl h))) rfl (fun _ _ h => h)
    (fun _ _ j' _ h => by simp only [setConn, fset_apply]; split <;> simp [h])

theorem connGet_eq (act : Bool) (j : Nat) (u : DSt V → DSt V) (ds : DSt V) :
    connGet act j u ds = if (act && !ds.conn j) = true then
      (if (ds.val j).isSome = true then recon j (u (setConn ds j)) else u (setConn ds j)) else u ds := by
  unfold connGet setConn
  cases act <;> cases ds.conn j <;> simp

/-! ### Specification of the bounded recursion handle -/

/-- What UpdateDerived guarantees, for the deriveds below `k`, when run with the runs in
  progress `stk` and the deriveds `P` connected by a Get in progress. -/
def RecOK (g : Graph V) (σ : Src V) (k : Nat) (rec : Rec V k) : Prop :=
  ∀ stk j (h : j < k) ds (P : Nat → Prop), Good g σ ds → ConnP P ds → (∀ p, P p → j ≤ p) →
    Good g σ (rec stk j h ds) ∧ OK σ (rec stk j h ds) j ∧ Frame σ (j + 1) ds (rec stk j h ds) ∧
    CFrame (j + 1) stk ds (rec stk j h ds) ∧
    (rec stk j h ds).conn j = ds.conn j ∧ (rec stk j h ds).rx (.der j) = ds.rx (.der j) ∧
    ConnP P (rec stk j h ds) ∧ (ds.deps j = [] → (rec stk j h ds).conn j = true → C1 (rec stk j h ds) j)

section
variable {g : Graph V} {σ : Src V}

/-! ### checkDeps -/

theorem checkDeps_ok {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec) (stk : Stk)
    (P : Nat → Prop) (hP : ∀ p, P p → k ≤ p) :
    ∀ (l : List (Dep V)) (ds : DSt V), (∀ d ∈ l, ∀ j, d.sig = .der j → j < k) →
    Good g σ ds → ConnP P ds →
    Good g σ (checkDeps σ k rec stk l ds).2 ∧ Frame σ k ds (checkDeps σ k rec stk l ds).2 ∧
    CFrame k stk ds (checkDeps σ k rec stk l ds).2 ∧ ConnP P (checkDeps σ k rec stk l ds).2 ∧
    ((checkDeps σ k rec stk l ds).1 = false → ∀ d ∈ l,
      curVer σ (checkDeps σ k rec stk l ds).2 d.sig = d.ver ∧
      ∀ j, d.sig = .der j → OK σ (checkDeps σ k rec stk l ds).2 j) ∧
    ((checkDeps σ k rec stk l ds).1 = true → ∃ d ∈ l,
      curVer σ (checkDeps σ k rec stk l ds).2 d.sig ≠ d.ver) ∧
    ((∀ d ∈ l, curVer σ ds d.sig = d.ver ∧ ∀ j, d.sig = .der j → OK σ ds j) →
      (checkDeps σ k rec stk l ds).1 = false)
  | [], ds, _, hg, hc =>
    ⟨hg, Frame.refl _ _ _, CFrame.refl _ _ _, hc, fun _ d hd => by simp at hd,
      fun h => by simp [checkDeps] at h, fun _ => rfl⟩
  | d :: rest, ds, hl, hg, hc => by
    have hl' : ∀ d ∈ rest, ∀ j, d.sig = .der j → j < k := fun d' hd' => hl d' (by simp [hd'])
    unfold checkDeps
    split
    · rename_i i hsig
      split
      · rename_i hv
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := checkDeps_ok hrec stk P hP rest ds hl' hg hc
        refine ⟨h1, h2, h3, h4, fun hb d' hd' => ?_, fun hb => ?_, fun hall => ?_⟩
        · simp only [List.mem_cons] at hd'
          rcases hd' with hd' | hd'
          · subst hd'
            exact ⟨by simp [hsig, curVer, hv], fun j hj => by simp [hsig] at hj⟩
          · exact h5 hb d' hd'
        · obtain ⟨d', hd', hne⟩ := h6 hb; exact ⟨d', by simp [hd'], hne⟩
        · exact h7 (fun d' hd' => hall d' (by simp [hd']))
      · rename_i hv
        refine ⟨hg, Frame.refl _ _ _, CFrame.refl _ _ _, hc, fun hb => by simp at hb,
          fun _ => ⟨d, by simp, by simp [hsig, curVer, hv]⟩, fun hall => ?_⟩
        exfalso
        have := (hall d (by simp)).1
        simp only [hsig, curVer] at this
        exact hv this
    · rename_i j hsig
      have hj : j < k := hl d (by simp) j hsig
      simp only [hj, dite_true]
      obtain ⟨g1, o1, f1, c1, _, _, p1, _⟩ := hrec stk j hj ds P hg hc (fun p hp => by have := hP p hp; omega)
      have f1' := f1.mono hj
      have c1' := c1.mono hj
      split
      · rename_i hv
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := checkDeps_ok hrec stk P hP rest _ hl' g1 p1
        refine ⟨h1, f1'.trans h2, c1'.trans h3, h4, fun hb d' hd' => ?_, fun hb => ?_, fun hall => ?_⟩
        · simp only [List.mem_cons] at hd'
          rcases hd' with hd' | hd'
          · subst hd'
            have hk2 := h2.ok j o1
            refine ⟨by simp [hsig, curVer, hk2.2.1, hv], fun j' hj' => ?_⟩
            simp [hsig] at hj'; subst hj'
            exact OK.keep h2.ok o1
          · exact h5 hb d' hd'
        · obtain ⟨d', hd', hne⟩ := h6 hb; exact ⟨d', by simp [hd'], hne⟩
        · apply h7
          intro d' hd'
          obtain ⟨a, b⟩ := hall d' (by simp [hd'])
          refine ⟨?_, fun j' hj' => OK.keep f1.ok (b j' hj')⟩
          cases e : d'.sig with
          | src i => rw [e] at a; simpa [curVer] using a
          | der j' =>
            rw [e] at a
            simpa [curVer, (f1.ok j' (b j' e)).2.1] using a
      · rename_i hv
        refine ⟨g1, f1', c1', p1, fun hb => by simp at hb,
          fun _ => ⟨d, by simp, by simp [hsig, curVer, hv]⟩, fun hall => ?_⟩
        exfalso
        obtain ⟨a, b⟩ := hall d (by simp)
        have hkj := f1.ok j (b j hsig)
        simp only [hsig, curVer] at a
        exact hv (by rw [hkj.2.1]; exact a)

/-! ### isDirty -/

theorem isDirtyDer_ok {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec) (stk : Stk)
    (P : Nat → Prop) (hP : ∀ p, P p → k ≤ p) (ds : DSt V) (hg : Good g σ ds) (hc : ConnP P ds) :
    Good g σ (isDirtyDer σ k rec stk ds).2 ∧ Frame σ (k + 1) ds (isDirtyDer σ k rec stk ds).2 ∧
    Keep ds (isDirtyDer σ k rec stk ds).2 k ∧
    CFrame k stk ds (isDirtyDer σ k rec stk ds).2 ∧ ConnP P (isDirtyDer σ k rec stk ds).2 ∧
    ((isDirtyDer σ k rec stk ds).1 = false → OK σ (isDirtyDer σ k rec stk ds).2 k) ∧
    ((isDirtyDer σ k rec stk ds).1 = true → Stale σ (isDirtyDer σ k rec stk ds).2 k) ∧
    (OK σ ds k → (isDirtyDer σ k rec stk ds).1 = false) := by
  unfold isDirtyDer
  split
  · rename_i hs
    exact ⟨hg, Frame.refl _ _ _, Keep.refl _ _, CFrame.refl _ _ _, hc, fun _ => hg.clean k hs,
      fun h => by simp at h, fun _ => rfl⟩
  · rename_i hs
    refine ⟨hg, Frame.refl _ _ _, Keep.refl _ _, CFrame.refl _ _ _, hc, fun h => by simp at h,
      fun _ => ?_, fun hok => absurd hs (hok.not_dirty hg)⟩
    rcases hg.dirty k hs with h | ⟨d, hd, i, hi, hne⟩
    · exact Or.inl h
    · exact Or.inr ⟨d, hd, by simp [hi, curVer, hne]⟩
  · rename_i hs
    split
    · rename_i hnone
      refine ⟨hg, Frame.refl _ _ _, Keep.refl _ _, CFrame.refl _ _ _, hc, fun h => by simp at h,
        fun _ => Or.inl (by simpa using hnone), fun hok => ?_⟩
      exfalso
      cases hok with
      | mk hsome _ _ => simp_all
    · rename_i hnone
      have hl : ∀ d ∈ ds.deps k, ∀ j, d.sig = .der j → j < k := hg.below k
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := checkDeps_ok hrec stk P hP (ds.deps k) ds hl hg hc
      have hk := (h2.above k (Nat.le_refl k)).1
      dsimp only
      split
      · rename_i hb
        refine ⟨h1, h2.mono (Nat.le_succ k), hk, h3, h4, fun h => by simp at h, fun _ => ?_,
          fun hok => ?_⟩
        · obtain ⟨d, hd, hne⟩ := h6 hb
          exact Or.inr ⟨d, by rw [hk.2.2.1]; exact hd, hne⟩
        · cases hok with
          | mk _ hv hok' =>
          have := h7 (fun d hd => ⟨hv d hd, hok' d hd⟩)
          rw [this] at hb; cases hb
      · rename_i hb
        have hb' : (checkDeps σ k rec stk (ds.deps k) ds).1 = false := by simpa using hb
        have hok : OK σ (checkDeps σ k rec stk (ds.deps k) ds).2 k := by
          have hall := h5 hb'
          refine .mk (by rw [hk.1]; cases h : ds.val k <;> simp_all) (fun d hd => ?_) (fun d hd => ?_)
          · rw [hk.2.2.1] at hd; exact (hall d hd).1
          · rw [hk.2.2.1] at hd; exact (hall d hd).2
        generalize (checkDeps σ k rec stk (ds.deps k) ds).2 = r at h1 h2 h3 h4 hok hk
        have hkeepAll : ∀ x, Keep r { r with status := if r.conn k = true then fset r.status k .clean else r.status } x :=
          fun _ => Keep.refl _ _
        refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => OK.keep (fun y _ => hkeepAll y) hok,
          fun h => by simp at h, fun _ => rfl⟩
        · split
          · rename_i hck; exact h1.mark_clean k hok hck
          · exact h1
        · refine (h2.mono (Nat.le_succ k)).trans (Frame.of_keep hkeepAll ?_ rfl)
          intro x hx
          have hxk : x ≠ k := by omega
          simp only
          split <;> simp [fset_ne _ _ hxk]
        · exact hk.trans (hkeepAll k)
        · exact h3.trans ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h _ => h, fun _ h _ => h⟩
        · intro x hx hPx
          have := h4 x hx hPx
          exact C1.mono this rfl (fun _ _ h => h) (fun _ _ _ _ h => h)

/-! ### Get inside a run -/

/-- The reads recorded so far by a run of derived `k` are current and up to date. -/
def AccOK (σ : Src V) (k : Nat) (ds : DSt V) (acc : List (Dep V)) : Prop :=
  ∀ d ∈ acc, curVer σ ds d.sig = d.ver ∧ curVal σ ds d.sig = d.val ∧
    (∀ j, d.sig = .der j → j < k ∧ OK σ ds j) ∧ d.ver ≤ ds.wv

/-- If `k` is connected, the deriveds it has read so far are connected. -/
def AccConn (k : Nat) (ds : DSt V) (acc : List (Dep V)) : Prop :=
  ds.conn k = true → ∀ d ∈ acc, ∀ j, d.sig = .der j → ds.conn j = true

theorem AccOK.frame {k : Nat} {ds ds' : DSt V} {acc : List (Dep V)}
    (h : AccOK σ k ds acc) (hf : Frame σ k ds ds') : AccOK σ k ds' acc := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := h d hd
  refine ⟨?_, ?_, ?_, Nat.le_trans h4 hf.wv⟩
  · cases hs : d.sig with
    | src i => simpa [hs, curVer] using h1
    | der j =>
      have := hf.ok j (h3 j hs).2
      simpa [hs, curVer, this.2.1] using h1
  · cases hs : d.sig with
    | src i => simpa [hs, curVal] using h2
    | der j =>
      have := hf.ok j (h3 j hs).2
      simpa [hs, curVal, this.1] using h2
  · intro j hj
    exact ⟨(h3 j hj).1, OK.keep hf.ok (h3 j hj).2⟩

theorem mem_sigs {l : List (Dep V)} {d : Dep V} (h : d ∈ l) : d.sig ∈ sigs l := by
  simp only [sigs, List.mem_map]; exact ⟨d, h, rfl⟩

theorem inRuns_head (x : List Sig) (stk : Stk) (s : Sig) (h : s ∈ x) :
    inRuns .spec (x :: stk) s = true := by
  simp only [inRuns, List.any_cons, Bool.or_eq_true]
  left; simpa using h

theorem getBelow_ok {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec) (stk : Stk)
    (P : Nat → Prop) (hP : ∀ p, P p → k ≤ p) (s : Sig) (hs : ∀ j, s = .der j → j < k)
    (ds : DSt V) (hg : Good g σ ds) (hc : ConnP P ds) :
    Good g σ (getBelow σ k rec stk s ds).1 ∧ Frame σ k ds (getBelow σ k rec stk s ds).1 ∧
    CFrame k stk ds (getBelow σ k rec stk s ds).1 ∧ ConnP P (getBelow σ k rec stk s ds).1 ∧
    (getBelow σ k rec stk s ds).2 = curVal σ (getBelow σ k rec stk s ds).1 s ∧
    (∀ j, s = .der j → OK σ (getBelow σ k rec stk s ds).1 j) ∧
    (∀ j, s = .der j → ds.conn k = true → (getBelow σ k rec stk s ds).1.conn j = true) := by
  cases s with
  | src i =>
    exact ⟨hg, Frame.refl _ _ _, CFrame.refl _ _ _, hc, rfl, fun j h => (by cases h),
      fun j h => (by cases h)⟩
  | der j =>
    have hj := hs j rfl
    simp only [getBelow, hj, dite_true, connGet_eq]
    have hPj : ∀ p, P p → j < p := fun p hp => by have := hP p hp; omega
    by_cases hsc : (ds.conn k && !ds.conn j) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsc
      obtain ⟨hck, hcj⟩ := hsc
      simp only [hck, hcj, Bool.not_false, Bool.and_self, ite_true]
      have g1 := setConn_good hg j
      have c1 := setConn_cframe ds j k stk hj
      have p1 := setConn_connP hc j
      obtain ⟨g2, o2, f2, cf2, cj2, _, p2, n2⟩ :=
        hrec stk j hj (setConn ds j) (fun x => P x ∨ x = j) g1 p1
          (fun p hp => by
            rcases hp with hp | hp
            · exact Nat.le_of_lt (hPj p hp)
            · omega)
      have f1 : Frame σ k ds (setConn ds j) :=
        Frame.of_keep (fun _ => Keep.refl _ _) (fun _ _ => rfl) rfl
      have cj1 : (setConn ds j).conn j = true := by simp [setConn]
      split
      · rename_i had
        obtain ⟨r1, r2, r3⟩ := recon_spec (rec stk j hj (setConn ds j)) g2.below j
        refine ⟨r1.good g2, f1.trans ((f2.mono hj).trans ((r1.frame).mono hj)),
          c1.trans ((cf2.mono hj).trans (r1.cframe.mono hj)), ?_, rfl,
          fun j' h => by cases h; exact OK.keep (fun y _ => (r1.keep y).1) o2,
          fun j' h _ => by cases h; exact r3⟩
        have := r1.connP r2 _ p2
        intro x hx hPx
        refine this x hx ?_
        rintro ⟨hx1 | hx1, hx2⟩
        · exact hPx hx1
        · exact hx2 hx1
      · rename_i had
        have hdeps : (setConn ds j).deps j = [] := hg.fresh j (by simpa using had)
        refine ⟨g2, f1.trans (f2.mono hj), c1.trans (cf2.mono hj), ?_, rfl, fun j' h => by cases h; exact o2,
          fun j' h _ => by cases h; rw [cj2]; exact cj1⟩
        intro x hx hPx
        by_cases hxj : x = j
        · subst hxj; exact n2 hdeps hx
        · exact p2 x hx (fun h => h.elim hPx hxj)
    · have hsc' : (ds.conn k && !ds.conn j) = false := by simpa using hsc
      simp only [hsc', Bool.false_eq_true, ite_false]
      obtain ⟨g2, o2, f2, cf2, cj2, _, p2, _⟩ := hrec stk j hj ds P hg hc (fun p hp => Nat.le_of_lt (hPj p hp))
      refine ⟨g2, f2.mono hj, cf2.mono hj, p2, rfl, fun j' h => by cases h; exact o2,
        fun j' h hck => by cases h; rw [cj2]; simpa [hck] using hsc'⟩

/-! ### runProg -/

theorem runProg_ok {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec) (stk : Stk)
    (P : Nat → Prop) (hP : ∀ p, P p → k ≤ p) :
    ∀ (p : Prog V) (acc : List (Dep V)) (ds : DSt V), p.Below k → Good g σ ds → ConnP P ds →
    AccOK σ k ds acc → AccConn k ds acc →
    let r := runProg σ (fun acc s => getBelow σ k rec ((sigs acc ++ [s]) :: stk) s) p acc ds
    Good g σ r.1 ∧ Frame σ k ds r.1 ∧ CFrame k stk ds r.1 ∧ ConnP P r.1 ∧ AccOK σ k r.1 r.2.2 ∧
    AccConn k r.1 r.2.2 ∧ (∃ more, r.2.2 = acc ++ more) ∧
    p.eval (oracle r.2.2) = r.2.1 ∧ (∀ s ∈ p.reads (oracle r.2.2), (lookup r.2.2 s).isSome) ∧
    ∀ d ∈ r.2.2, d ∈ acc ∨ d.sig ∈ p.reads (oracle r.2.2)
  | .pure v, acc, ds, _, hg, hc, hacc, haccC => by
    simp only [runProg, Prog.eval, Prog.reads]
    exact ⟨hg, Frame.refl _ _ _, CFrame.refl _ _ _, hc, hacc, haccC, ⟨[], by simp⟩, trivial, by simp,
      fun d hd => Or.inl hd⟩
  | .read s kp, acc, ds, hb, hg, hc, hacc, haccC => by
    obtain ⟨hbs, hbk⟩ := hb
    obtain ⟨g1, f1, cf1, p1, v1, o1, n1⟩ :=
      getBelow_ok hrec ((sigs acc ++ [s]) :: stk) P hP s hbs ds hg hc
    generalize hr : getBelow σ k rec ((sigs acc ++ [s]) :: stk) s ds = r at g1 f1 cf1 p1 v1 o1 n1
    obtain ⟨ds1, x⟩ := r
    simp only at g1 f1 cf1 p1 v1 o1 n1
    have hacc1 : AccOK σ k ds1 acc := hacc.frame f1
    have hck : ds1.conn k = ds.conn k := cf1.connAbove k (Nat.le_refl k)
    have haccC1 : AccConn k ds1 acc := by
      intro hk d hd j hj
      rw [hck] at hk
      have hcj := haccC hk d hd j hj
      refine cf1.prot j hcj (Or.inl (inRuns_head _ _ _ ?_))
      rw [← hj]; exact List.mem_append_left _ (mem_sigs hd)
    have hrecd : AccOK σ k ds1 (record acc s (curVer σ ds1 s) x) := by
      unfold record
      split
      · exact hacc1
      · intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | hd
        · exact hacc1 d hd
        · subst hd
          refine ⟨rfl, v1.symm, fun j hj => ⟨hbs j hj, o1 j hj⟩, ?_⟩
          cases s with
          | src i => exact g1.srcVer i
          | der j => exact g1.derVer j
    have hrecdC : AccConn k ds1 (record acc s (curVer σ ds1 s) x) := by
      unfold record
      split
      · exact haccC1
      · intro hk d hd j hj
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | hd
        · exact haccC1 hk d hd j hj
        · subst hd; rw [hck] at hk; exact n1 j hj hk
    have hlook : lookup (record acc s (curVer σ ds1 s) x) s = some x := by
      unfold record
      split
      · rename_i hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hw
        have := (hacc1 d hd).2.1
        rw [hw, ← hdv, ← this, hds, v1]
      · rename_i hnone
        rw [lookup_append_of_none _ (by simpa using hnone)]
        simp [lookup]
    obtain ⟨g2, f2, cf2, p2, a2, ac2, ⟨more, hmore⟩, e2, r2, x2⟩ :=
      runProg_ok hrec stk P hP (kp x) _ ds1 (hbk x) g1 p1 hrecd hrecdC
    simp only [runProg, hr]
    generalize hrp : runProg σ (fun acc s => getBelow σ k rec ((sigs acc ++ [s]) :: stk) s) (kp x)
      (record acc s (curVer σ ds1 s) x) ds1 = rp at g2 f2 cf2 p2 a2 ac2 hmore e2 r2 x2
    have hlook2 : lookup rp.2.2 s = some x := by
      rw [hmore, lookup_append_of_isSome _ (by simp [hlook]), hlook]
    have ho : oracle rp.2.2 s = x := by simp [oracle, hlook2]
    refine ⟨g2, f1.trans f2, cf1.pop.trans cf2, p2, a2, ac2, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (record acc s (curVer σ ds1 s) x).drop acc.length ++ more
    · rw [hmore]
      unfold record
      split <;> simp
    · simp only [Prog.eval, ho]; exact e2
    · intro s' hs'
      simp only [Prog.reads, ho, List.mem_cons] at hs'
      rcases hs' with hs' | hs'
      · subst hs'; simp [hlook2]
      · exact r2 s' hs'
    · intro d hd
      simp only [Prog.reads, ho, List.mem_cons]
      rcases x2 d hd with h | h
      · unfold record at h
        split at h
        · exact Or.inl h
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · subst h; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)

/-! ### Commit -/

theorem Good.commit_core {ds ds' : DSt V} {k : Nat} {acc : List (Dep V)} {v : V}
    (hg : Good g σ ds) (hnk : ¬ OK σ ds k) (hacc : AccOK σ k ds acc)
    (heval : (g.fn k).eval (oracle acc) = v)
    (hreads : ∀ s ∈ (g.fn k).reads (oracle acc), (lookup acc s).isSome)
    (hexact : ∀ d ∈ acc, d.sig ∈ (g.fn k).reads (oracle acc))
    (hsame : ∀ x, x ≠ k → Keep ds ds' x)
    (hst : ∀ x, x ≠ k → ds'.status x = ds.status x ∨ ds'.status x = discSt ds x)
    (hcc : ∀ x, x ≠ k → ds.conn x = true → ds'.conn x = false → ds'.status x = discSt ds x)
    (hval : ds'.val k = some v) (hdeps : ds'.deps k = acc) (hstK : ds'.status k ≠ .dirty)
    (hcleanK : ds'.status k = .clean → ds'.conn k = true ∨ acc = [])
    (hver : (ds'.ver k = ds.ver k ∧ ds'.val k = ds.val k) ∨ ds.wv < ds'.ver k)
    (hwv : ds.wv ≤ ds'.wv) (hverk : ds'.ver k ≤ ds'.wv) : Good g σ ds' ∧ OK σ ds' k := by
  have cv : ∀ s, s ≠ .der k → curVer σ ds' s = curVer σ ds s ∧ curVal σ ds' s = curVal σ ds s := by
    intro s hs
    cases s with
    | src i => exact ⟨rfl, rfl⟩
    | der j =>
      have hj : j ≠ k := fun e => hs (by rw [e])
      simp [curVer, curVal, (hsame j hj).1, (hsame j hj).2.1]
  have hne : ∀ d ∈ acc, d.sig ≠ .der k := fun d hd e => Nat.lt_irrefl k ((hacc d hd).2.2.1 k e).1
  have hok : OK σ ds' k := by
    refine .mk (by simp [hval]) (fun d hd => ?_) (fun d hd j hj => ?_)
    · rw [hdeps] at hd; rw [(cv _ (hne d hd)).1]; exact (hacc d hd).1
    · rw [hdeps] at hd
      obtain ⟨hjk, hokj⟩ := (hacc d hd).2.2.1 j hj
      exact OK.keep_below (b := k) (fun y hy => hsame y (by omega)) hg.below hokj hjk
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hok⟩
  · intro i; exact Nat.le_trans (hg.srcVer i) hwv
  · intro j
    by_cases hj : j = k
    · subst hj; exact hverk
    · rw [(hsame j hj).2.1]; exact Nat.le_trans (hg.derVer j) hwv
  · intro x d hd
    by_cases hx : x = k
    · subst hx; rw [hdeps] at hd; exact Nat.le_trans (hacc d hd).2.2.2 hwv
    · rw [(hsame x hx).2.2.1] at hd; exact Nat.le_trans (hg.depVer x d hd) hwv
  · intro x d hd hcur
    by_cases hx : x = k
    · subst hx
      rw [hdeps] at hd
      rw [(cv _ (hne d hd)).2]; exact (hacc d hd).2.1
    · rw [(hsame x hx).2.2.1] at hd
      by_cases hs : d.sig = .der k
      · rcases hver with ⟨e1, e2⟩ | hlt
        · have := hg.ghost x d hd (by rw [hs] at hcur ⊢; simpa [curVer, e1] using hcur)
          rw [hs] at this ⊢; simpa [curVal, e2] using this
        · exfalso
          have := hg.depVer x d hd
          rw [hs] at hcur; simp [curVer] at hcur; omega
      · rw [(cv _ hs).2]
        exact hg.ghost x d hd (by rw [← (cv _ hs).1]; exact hcur)
  · intro x d hd j hj
    by_cases hx : x = k
    · subst hx; rw [hdeps] at hd; exact ((hacc d hd).2.2.1 j hj).1
    · rw [(hsame x hx).2.2.1] at hd; exact hg.below x d hd j hj
  · intro x w hw
    by_cases hx : x = k
    · subst hx
      rw [hval] at hw; cases hw
      rw [hdeps]; exact ⟨heval, hreads⟩
    · rw [(hsame x hx).1] at hw; rw [(hsame x hx).2.2.1]; exact hg.trace x w hw
  · intro x hx
    by_cases hxk : x = k
    · subst hxk; exact hok
    · rcases hst x hxk with e | e
      · rw [e] at hx
        exact OK.after hok hsame hnk (hg.clean x hx)
      · rw [hx] at e
        unfold discSt at e
        split at e
        · rename_i hv
          split at e
          · rename_i he
            refine .mk (by rw [(hsame x hxk).1]; exact hv) ?_ ?_ <;>
            · intro d hd; rw [(hsame x hxk).2.2.1] at hd; simp [List.isEmpty_iff.mp he] at hd
          · cases e
        · exact OK.after hok hsame hnk (hg.clean x e.symm)
  · intro x hx
    by_cases hxk : x = k
    · subst hxk; exact absurd hx hstK
    · rw [(hsame x hxk).1, (hsame x hxk).2.2.1]
      rcases hst x hxk with e | e
      · rw [e] at hx; exact hg.dirty x hx
      · rw [hx] at e
        unfold discSt at e
        split at e
        · split at e <;> cases e
        · exact hg.dirty x e.symm
  · intro x hx
    by_cases hxk : x = k
    · subst hxk; rw [hdeps]; exact hcleanK hx
    · cases hc' : ds'.conn x
      · right
        rw [(hsame x hxk).2.2.1]
        have key : ds'.status x = discSt ds x ∨ (ds'.status x = ds.status x ∧ ds.conn x = false) := by
          cases hc0 : ds.conn x
          · rcases hst x hxk with e | e
            · exact Or.inr ⟨e, rfl⟩
            · exact Or.inl e
          · exact Or.inl (hcc x hxk hc0 hc')
        rcases key with e | ⟨e, hn⟩
        · rw [hx] at e
          unfold discSt at e
          split at e
          · split at e
            · rename_i he; exact List.isEmpty_iff.mp he
            · cases e
          · rename_i hv
            have := hg.clean x e.symm
            cases this with
            | mk hs _ _ => exact absurd hs hv
        · rw [hx] at e
          rcases hg.cleanConn x e.symm with h' | h'
          · rw [hn] at h'; cases h'
          · exact h'
      · exact Or.inl rfl
  · intro x hx
    by_cases hxk : x = k
    · subst hxk; rw [hval] at hx; cases hx
    · rw [(hsame x hxk).1] at hx; rw [(hsame x hxk).2.2.1]; exact hg.fresh x hx
  · intro x d hd
    by_cases hxk : x = k
    · subst hxk; rw [hdeps] at hd ⊢; exact hexact d hd
    · rw [(hsame x hxk).2.2.1] at hd ⊢; exact hg.exact x d hd

/-- The first part of step 4 of CommitDependencies: derived `k` is appended to the
  [[Reactions]] of the signals its run read and its previous run did not. -/
theorem adds_spec (k : Nat) (old : List Sig) :
    ∀ (l : List Sig) (ds : DSt V), (∀ s ∈ l, ∀ x, s = .der x → x < k) →
    (∀ x, Same ds (l.foldl (fun a s => if s ∈ old then a else addRx a s (.der k)) ds) x) ∧
    (l.foldl (fun a s => if s ∈ old then a else addRx a s (.der k)) ds).wv = ds.wv ∧
    (l.foldl (fun a s => if s ∈ old then a else addRx a s (.der k)) ds).conn = ds.conn ∧
    (∀ s r, r ∈ ds.rx s → r ∈ (l.foldl (fun a s => if s ∈ old then a else addRx a s (.der k)) ds).rx s) ∧
    (∀ s r, r ∈ (l.foldl (fun a s => if s ∈ old then a else addRx a s (.der k)) ds).rx s →
      r ∉ ds.rx s → r = .der k) ∧
    (∀ s ∈ l, s ∉ old → Rx.der k ∈ (l.foldl (fun a s => if s ∈ old then a else addRx a s (.der k)) ds).rx s) ∧
    (∀ x, k ≤ x → (l.foldl (fun a s => if s ∈ old then a else addRx a s (.der k)) ds).rx (.der x) = ds.rx (.der x))
  | [], ds, _ =>
    ⟨fun _ => ⟨Keep.refl _ _, rfl⟩, rfl, rfl, fun _ _ h => h, fun _ _ h h' => absurd h h',
      fun _ h => by simp at h, fun _ _ => rfl⟩
  | s :: l, ds, hl => by
    simp only [List.foldl_cons]
    let ds1 := if s ∈ old then ds else addRx ds s (.der k)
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
    have n1 : ∀ s' r, r ∈ ds1.rx s' → r ∉ ds.rx s' → r = .der k := by
      intro s' r h h'; simp only [ds1] at h; split at h
      · exact absurd h h'
      · rcases (mem_addRx _ _ _ _ _).mp h with h | ⟨_, e⟩
        · exact absurd h h'
        · exact e
    have a1 : s ∉ old → Rx.der k ∈ ds1.rx s := by
      intro hs; simp only [ds1, hs, ite_false]; exact (mem_addRx _ _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    have x1 : ∀ x, k ≤ x → ds1.rx (.der x) = ds.rx (.der x) := by
      intro x hx; simp only [ds1]; split
      · rfl
      · unfold addRx; split
        · rfl
        · simp only [sset_apply]; split
          · rename_i e; have := hl s (by simp) x e.symm; omega
          · rfl
    obtain ⟨e2, w2, c2, s2, n2, a2, x2⟩ := adds_spec k old l ds1 (fun s' hs' => hl s' (by simp [hs']))
    refine ⟨fun x => ⟨(e1 x).1.trans (e2 x).1, (e2 x).2.trans (e1 x).2⟩, w2.trans w1, c2.trans c1,
      fun s' r h => s2 s' r (s1 s' r h), fun s' r h h' => ?_, fun s' hs' hn => ?_,
      fun x hx => (x2 x hx).trans (x1 x hx)⟩
    · by_cases h1 : r ∈ ds1.rx s'
      · exact n1 s' r h1 h'
      · exact n2 s' r h h1
    · simp only [List.mem_cons] at hs'
      rcases hs' with hs' | hs'
      · subst hs'; exact s2 _ _ (a1 hn)
      · exact a2 s' hs' hn

/-- The second part of step 4 of CommitDependencies: RemoveReaction for each signal of the
  previous run that this run did not read. -/
theorem removes_spec (stk : Stk) (k : Nat) (new : List Sig) :
    ∀ (l : List Sig) (ds : DSt V), (∀ s ∈ l, ∀ x, s = .der x → x < k) →
    RemSpec .spec (new :: stk) k (.der k) (· ∉ new) ds
      (l.foldl (fun a s => if s ∈ new then a else removeR .spec (new :: stk) s (.der k) a) ds) := by
  intro l ds hl
  apply foldl_induct _ _ (RemSpec.refl _ _ _ _ _ ds)
  intro a s hs h
  split
  · exact h
  · rename_i hn
    exact h.trans ((removeR_spec .spec (new :: stk) k s (.der k) a (hl s hs)).mono (Nat.le_refl _)
      (fun s' e => by rw [e]; exact hn))

theorem commitDer_ok (hrm : g.Std) {ds : DSt V} {k : Nat}
    {acc : List (Dep V)} {v : V} (stk : Stk) (P : Nat → Prop)
    (hg : Good g σ ds) (hc : ConnP P ds) (hnk : ¬ OK σ ds k)
    (hacc : AccOK σ k ds acc) (haccC : AccConn k ds acc)
    (heval : (g.fn k).eval (oracle acc) = v)
    (hreads : ∀ s ∈ (g.fn k).reads (oracle acc), (lookup acc s).isSome)
    (hexact : ∀ d ∈ acc, d.sig ∈ (g.fn k).reads (oracle acc))
    (hold : ds.conn k = true → ¬ P k → ∀ d ∈ ds.deps k, Rx.der k ∈ ds.rx d.sig) :
    Good g σ (commitDer g stk k acc v ds) ∧ OK σ (commitDer g stk k acc v ds) k ∧
    Frame σ (k + 1) ds (commitDer g stk k acc v ds) ∧ CFrame (k + 1) stk ds (commitDer g stk k acc v ds) ∧
    (commitDer g stk k acc v ds).conn k = ds.conn k ∧
    (commitDer g stk k acc v ds).rx (.der k) = ds.rx (.der k) ∧
    ConnP P (commitDer g stk k acc v ds) ∧
    ((commitDer g stk k acc v ds).conn k = true → (¬ P k ∨ ds.deps k = []) →
      C1 (commitDer g stk k acc v ds) k) := by
  have hbelowAcc : ∀ s ∈ sigs acc, ∀ x, s = .der x → x < k := by
    intro s hs x hx
    simp only [sigs, List.mem_map] at hs
    obtain ⟨d, hd, rfl⟩ := hs
    exact ((hacc d hd).2.2.1 x hx).1
  have hbelowOld : ∀ s ∈ sigs (ds.deps k), ∀ x, s = .der x → x < k := by
    intro s hs x hx
    simp only [sigs, List.mem_map] at hs
    obtain ⟨d, hd, rfl⟩ := hs
    exact hg.below k d hd x hx
  -- the state after CommitDependencies, before SetDerivedValue
  let ds1 : DSt V := { ds with deps := fset ds.deps k acc }
  let adds := fun (a : DSt V) (s : Sig) => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k)
  let rems := fun (a : DSt V) (s : Sig) =>
    if s ∈ sigs acc then a else removeR .spec (sigs acc :: stk) s (.der k) a
  let dsA := (sigs acc).foldl adds ds1
  let ds2 := if ds1.conn k = true then (sigs (ds.deps k)).foldl rems dsA else ds1
  have hA := adds_spec k (sigs (ds.deps k)) (sigs acc) ds1 hbelowAcc
  have eA : ∀ x, Same ds1 dsA x := hA.1
  have wA : dsA.wv = ds1.wv := hA.2.1
  have cA : dsA.conn = ds1.conn := hA.2.2.1
  have sA : ∀ s r, r ∈ ds1.rx s → r ∈ dsA.rx s := hA.2.2.2.1
  have aA : ∀ s ∈ sigs acc, s ∉ sigs (ds.deps k) → Rx.der k ∈ dsA.rx s := hA.2.2.2.2.2.1
  have xA : ∀ x, k ≤ x → dsA.rx (.der x) = ds1.rx (.der x) := hA.2.2.2.2.2.2
  have hR : RemSpec .spec (sigs acc :: stk) k (.der k) (· ∉ sigs acc) dsA
      ((sigs (ds.deps k)).foldl rems dsA) :=
    removes_spec stk k (sigs acc) (sigs (ds.deps k)) dsA hbelowOld
  have hR2 : RemSpec .spec (sigs acc :: stk) k (.der k) (· ∉ sigs acc) dsA ds2 ∨
      (ds2 = ds1 ∧ ds1.conn k = false) := by
    simp only [ds2]
    split
    · exact Or.inl hR
    · rename_i h; exact Or.inr ⟨rfl, by simpa using h⟩
  have k2 : ∀ x, x ≠ k → Keep ds ds2 x := by
    intro x hx
    have h1 : Keep ds ds1 x := ⟨rfl, rfl, by simp [ds1, fset_ne _ _ hx], rfl⟩
    rcases hR2 with h | ⟨h, _⟩
    · exact h1.trans ((eA x).1.trans ⟨by rw [h.val], by rw [h.ver], by rw [h.deps], by rw [h.runs]⟩)
    · rw [h]; exact h1
  have v2 : ds2.val = ds.val := by
    rcases hR2 with h | ⟨h, _⟩
    · rw [h.val]; exact funext fun x => (eA x).1.1
    · rw [h]
  have ver2 : ds2.ver = ds.ver := by
    rcases hR2 with h | ⟨h, _⟩
    · rw [h.ver]; exact funext fun x => (eA x).1.2.1
    · rw [h]
  have d2 : ds2.deps k = acc := by
    rcases hR2 with h | ⟨h, _⟩
    · rw [h.deps, (eA k).1.2.2.1]; simp [ds1]
    · rw [h]; simp [ds1]
  have r2 : ds2.runs = ds.runs := by
    rcases hR2 with h | ⟨h, _⟩
    · rw [h.runs]; exact funext fun x => (eA x).1.2.2.2
    · rw [h]
  have w2 : ds2.wv = ds.wv := by
    rcases hR2 with h | ⟨h, _⟩
    · rw [h.wv, wA]
    · rw [h]
  have hdA : ∀ y, y ≠ k → discSt dsA y = discSt ds y := by
    intro y hy
    have e := eA y
    simp only [discSt]
    rw [e.1.1, e.1.2.2.1, e.2]
    simp [ds1, fset_ne _ _ hy]
  have st2 : ∀ x, x ≠ k → ds2.status x = ds.status x ∨ ds2.status x = discSt ds x := by
    intro x hx
    rcases hR2 with h | ⟨h, _⟩
    · by_cases hs : ds2.status x = dsA.status x
      · left; rw [hs, (eA x).2]
      · right
        rw [(h.disc x (Or.inr hs)).2.2.2.2]
        exact hdA x hx
    · left; rw [h]
  have st2above : ∀ x, k ≤ x → ds2.status x = ds.status x := by
    intro x hx
    rcases hR2 with h | ⟨h, _⟩
    · by_cases hs : ds2.status x = dsA.status x
      · rw [hs, (eA x).2]
      · have := (h.disc x (Or.inr hs)).2.2.2.1; omega
    · rw [h]
  have cle2 : ∀ x, ds2.conn x = true → ds.conn x = true := by
    intro x hx
    rcases hR2 with h | ⟨h, _⟩
    · have := h.connLe x hx; rw [cA] at this; exact this
    · rw [h] at hx; exact hx
  have cc2 : ∀ x, ds.conn x = true → ds2.conn x = false →
      ds2.status x = discSt ds x ∧ x < k := by
    intro x hx hx2
    rcases hR2 with h | ⟨h, _⟩
    · have hxA : dsA.conn x = true := by rw [cA]; exact hx
      obtain ⟨_, _, _, hlt, hs⟩ := h.disc x (Or.inl ⟨hxA, hx2⟩)
      exact ⟨by rw [hs]; exact hdA x (by omega), hlt⟩
    · rw [h] at hx2; simp [ds1] at hx2; rw [hx] at hx2; cases hx2
  have ck2 : ds2.conn k = ds.conn k := by
    cases e : ds2.conn k <;> cases e' : ds.conn k
    · rfl
    · have := (cc2 k e' e).2; omega
    · have := cle2 k e; rw [e'] at this; cases this
    · rfl
  -- SetDerivedValue
  let ds3 : DSt V := if derSame g k v (ds2.val k) = true then ds2 else
    { ds2 with val := fset ds2.val k (some v), ver := fset ds2.ver k (ds2.wv + 1), wv := ds2.wv + 1 }
  let sk : Status := if ds3.conn k || acc.isEmpty then .clean else .maybeDirty
  let ds4 : DSt V := { ds3 with status := fset ds3.status k sk, runs := fset ds3.runs k (ds3.runs k + 1) }
  have hfinal : commitDer g stk k acc v ds = ds4 := by
    simp only [commitDer, hrm.1]; rfl
  rw [hfinal]
  have c3 : ds3.conn = ds2.conn := by simp only [ds3]; split <;> rfl
  have rx3 : ds3.rx = ds2.rx := by simp only [ds3]; split <;> rfl
  have st3 : ds3.status = ds2.status := by simp only [ds3]; split <;> rfl
  have k4 : ∀ x, x ≠ k → Keep ds ds4 x := by
    intro x hx
    refine (k2 x hx).trans ⟨?_, ?_, ?_, ?_⟩
    · simp only [ds4, ds3]; split <;> simp [fset_ne _ _ hx]
    · simp only [ds4, ds3]; split <;> simp [fset_ne _ _ hx]
    · simp only [ds4, ds3]; split <;> simp
    · simp only [ds4, fset_ne _ _ hx, ds3]; split <;> simp
  have val4 : ds4.val k = some v := by
    simp only [ds4, ds3]; split
    · rename_i h
      have hw : ∀ w, ds2.val k = some w → ∃ ρ : Sig → V, (g.fn k).eval ρ = w := by
        intro w hw
        rw [v2] at hw
        exact ⟨_, (hg.trace k w hw).1⟩
      revert h hw; cases ds2.val k with
      | none => intro h; cases h
      | some w => intro h hw; exact congrArg some (hrm.2 k v w h ⟨_, heval⟩ (hw w rfl)).symm
    · simp
  have deps4 : ds4.deps k = acc := by simp only [ds4, ds3]; split <;> simp [d2]
  have conn4 : ds4.conn = ds2.conn := by simp only [ds4]; exact c3
  have rx4 : ds4.rx = ds2.rx := by simp only [ds4]; exact rx3
  have st4 : ∀ x, x ≠ k → ds4.status x = ds2.status x := by
    intro x hx; simp only [ds4, fset_ne _ _ hx, st3]
  have stK4 : ds4.status k = if ds2.conn k || acc.isEmpty then .clean else .maybeDirty := by
    simp only [ds4, sk, fset_same, c3]
  have ver4 : (ds4.ver k = ds.ver k ∧ ds4.val k = ds.val k) ∨ ds.wv < ds4.ver k := by
    simp only [ds4, ds3]; split
    · left; rw [ver2, v2]; exact ⟨rfl, rfl⟩
    · right; simp [w2]
  have wv4 : ds.wv ≤ ds4.wv := by simp only [ds4, ds3]; split <;> simp [w2]
  have verk4 : ds4.ver k ≤ ds4.wv := by
    simp only [ds4, ds3]; split
    · rw [ver2, w2]; exact hg.derVer k
    · simp
  have runs4 : ds4.runs k = ds.runs k + 1 := by
    simp only [ds4, fset_same, ds3]; split <;> simp [r2]
  obtain ⟨g4, ok4⟩ := hg.commit_core hnk hacc heval hreads hexact k4
    (fun x hx => by rw [st4 x hx]; exact st2 x hx)
    (fun x hx hc0 hc4 => by rw [st4 x hx]; rw [conn4] at hc4; exact (cc2 x hc0 hc4).1)
    val4 deps4 (by rw [stK4]; split <;> simp)
    (by
      rw [stK4, conn4]
      intro h
      split at h
      · rename_i h'
        simp only [Bool.or_eq_true, List.isEmpty_iff] at h'
        exact h'
      · cases h)
    ver4 wv4 verk4
  have st2above : ∀ x, k ≤ x → ds2.status x = ds.status x := by
    intro x hx
    rcases hR2 with h | ⟨h, _⟩
    · by_cases hs : ds2.status x = dsA.status x
      · rw [hs, (eA x).2]
      · have := (h.disc x (Or.inr hs)).2.2.2.1; omega
    · rw [h]
  have rxk2 : ds2.rx (.der k) = ds.rx (.der k) := by
    rcases hR2 with h | ⟨h, _⟩
    · rw [h.rxAbove k (Nat.le_refl k), xA k (Nat.le_refl k)]
    · rw [h]
  -- the connection frame of ds → ds2
  have cf2 : CFrame (k + 1) stk ds ds2 := by
    have cf1 : CFrame (k + 1) stk ds dsA := by
      refine ⟨fun x _ => by rw [cA], fun x hx => ?_, fun s r h _ => sA s r h,
        fun m h _ => by rw [cA]; exact h⟩
      rw [xA x (by omega)]
    rcases hR2 with h | ⟨h, _⟩
    · exact cf1.trans ((h.mono (Nat.le_succ k) (fun _ h' => h')).cframe (stk := stk) (by simp [Stable])
        (fun s hs => inRuns_cons _ _ _ hs))
    · rw [h]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h' _ => h', fun _ h' _ => h'⟩
  have deps42 : ds4.deps = ds2.deps := by simp only [ds4, ds3]; split <;> rfl
  have c1A : ∀ x, x ≠ k → ds.conn x = true → ¬ P x → C1 dsA x := by
    intro x hxk hx hPx
    refine C1.mono (hc x hx hPx) ?_ (fun _ _ h => sA _ _ h) (fun _ _ _ _ h => by rw [cA]; exact h)
    rw [(eA x).1.2.2.1]; simp [ds1, fset_ne _ _ hxk]
  have c1x : ∀ x, x ≠ k → ds2.conn x = true → ¬ P x → C1 ds2 x := by
    intro x hxk hx hPx
    have hx0 := cle2 x hx
    rcases hR2 with h | ⟨h, _⟩
    · refine h.connP P (fun y hy hPy hr => ?_) x hx hPx (by intro e; cases e; exact hxk rfl)
      have hyk : y ≠ k := by intro e; subst e; exact hr rfl
      rw [cA] at hy
      exact c1A y hyk hy hPy
    · rw [h]
      refine C1.mono (hc x hx0 hPx) ?_ (fun _ _ h' => h') (fun _ _ _ _ h' => h')
      simp [ds1, fset_ne _ _ hxk]
  have c1k : ds2.conn k = true → (¬ P k ∨ ds.deps k = []) → C1 ds2 k := by
    intro hk hcase
    have hk0 : ds.conn k = true := by rw [← ck2]; exact hk
    rcases hR2 with h | ⟨_, h1⟩
    · intro d hd
      rw [d2] at hd
      have hmem : d.sig ∈ sigs acc := mem_sigs hd
      have hA : Rx.der k ∈ dsA.rx d.sig := by
        by_cases ho : d.sig ∈ sigs (ds.deps k)
        · rcases hcase with hPk | hnil
          · simp only [sigs, List.mem_map] at ho
            obtain ⟨d', hd', he⟩ := ho
            have := hold hk0 hPk d' hd'
            rw [he] at this
            exact sA _ _ this
          · rw [hnil] at ho; simp [sigs] at ho
        · exact aA d.sig hmem ho
      refine ⟨?_, fun j hj => ?_⟩
      · by_cases h2 : Rx.der k ∈ ds2.rx d.sig
        · exact h2
        · rcases h.gone _ _ hA h2 with ⟨_, hn⟩ | ⟨y, e, _, hy⟩
          · exact absurd hmem hn
          · cases e; omega
      · have hcj : dsA.conn j = true := by rw [cA]; exact haccC hk0 d hd j hj
        cases e : ds2.conn j
        · obtain ⟨_, hI, _, _, _⟩ := h.disc j (Or.inl ⟨hcj, e⟩)
          rw [inRuns_head _ _ _ (by rw [← hj]; exact hmem)] at hI; cases hI
        · rfl
    · simp [ds1] at h1; rw [hk0] at h1; cases h1
  refine ⟨g4, ok4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x hx => ?_, fun x hx => ?_, wv4, fun x => ?_, fun x => ?_⟩
    · have hxk : x ≠ k := by omega
      exact ⟨k4 x hxk, by rw [st4 x hxk, st2above x (by omega)]⟩
    · have hxk : x ≠ k := by intro e; subst e; exact hnk hx
      exact k4 x hxk
    · by_cases hxk : x = k
      · subst hxk
        refine ⟨by omega, by omega, fun _ => ok4, fun h => by omega⟩
      · have := k4 x hxk
        refine ⟨by rw [this.2.2.2]; exact Nat.le_refl _, by rw [this.2.2.2]; omega,
          fun h => absurd this.2.2.2 h, fun _ => this⟩
    · by_cases hxk : x = k
      · subst hxk; exact ver4
      · exact Or.inl ⟨(k4 x hxk).2.1, (k4 x hxk).1⟩
  · exact cf2.trans ⟨fun _ _ => by rw [conn4], fun _ _ => by rw [rx4], fun _ _ h _ => by rw [rx4]; exact h,
      fun _ h _ => by rw [conn4]; exact h⟩
  · rw [conn4]; exact ck2
  · rw [rx4]; exact rxk2
  · intro x hx hPx
    rw [conn4] at hx
    by_cases hxk : x = k
    · subst hxk
      exact C1.mono (c1k hx (Or.inl hPx)) (by rw [deps42]) (fun _ _ h => by rw [rx4]; exact h)
        (fun _ _ _ _ h => by rw [conn4]; exact h)
    · exact C1.mono (c1x x hxk hx hPx) (by rw [deps42]) (fun _ _ h => by rw [rx4]; exact h)
        (fun _ _ _ _ h => by rw [conn4]; exact h)
  · intro hx hcase
    rw [conn4] at hx
    exact C1.mono (c1k hx hcase) (by rw [deps42]) (fun _ _ h => by rw [rx4]; exact h)
      (fun _ _ _ _ h => by rw [conn4]; exact h)

/-! ### ExecuteDerived and UpdateDerived -/

theorem executeDer_ok (hgr : g.Acyclic) (hrm : g.Std) {k : Nat} {rec : Rec V k}
    (hrec : RecOK g σ k rec) (stk : Stk) (P : Nat → Prop) (hP : ∀ p, P p → k ≤ p)
    (ds : DSt V) (hg : Good g σ ds) (hc : ConnP P ds) (hst : Stale σ ds k) :
    Good g σ (executeDer g σ k rec stk ds) ∧ OK σ (executeDer g σ k rec stk ds) k ∧
    Frame σ (k + 1) ds (executeDer g σ k rec stk ds) ∧
    CFrame (k + 1) stk ds (executeDer g σ k rec stk ds) ∧
    (executeDer g σ k rec stk ds).conn k = ds.conn k ∧
    (executeDer g σ k rec stk ds).rx (.der k) = ds.rx (.der k) ∧
    ConnP P (executeDer g σ k rec stk ds) ∧
    ((executeDer g σ k rec stk ds).conn k = true → (¬ P k ∨ ds.deps k = []) →
      C1 (executeDer g σ k rec stk ds) k) := by
  have hacc0 : AccOK σ k ds [] := fun d hd => by simp at hd
  have haccC0 : AccConn k ds [] := fun _ d hd => by simp at hd
  obtain ⟨g1, f1, cf1, p1, a1, ac1, _, e1, r1, x1⟩ :=
    runProg_ok hrec stk P hP (g.fn k) [] ds (hgr k) hg hc hacc0 haccC0
  unfold executeDer
  generalize runProg σ (fun acc s => getBelow σ k rec ((sigs acc ++ [s]) :: stk) s) (g.fn k) [] ds = r
    at g1 f1 cf1 p1 a1 ac1 e1 r1 x1
  have x1' : ∀ d ∈ r.2.2, d.sig ∈ (g.fn k).reads (oracle r.2.2) := fun d hd =>
    (x1 d hd).resolve_left (by simp)
  have hst1 : Stale σ r.1 k := hst.frame hg f1 (Nat.le_refl k)
  have hsame := (f1.above k (Nat.le_refl k)).1
  have hck : r.1.conn k = ds.conn k := cf1.connAbove k (Nat.le_refl k)
  have hrxk : r.1.rx (.der k) = ds.rx (.der k) := cf1.rxAbove k (Nat.le_refl k)
  have hold : r.1.conn k = true → ¬ P k → ∀ d ∈ r.1.deps k, Rx.der k ∈ r.1.rx d.sig := by
    intro hk hPk d hd
    rw [hck] at hk
    rw [hsame.2.2.1] at hd
    exact cf1.keep _ _ (hc k hk hPk d hd).1 (by simp [Stable])
  obtain ⟨g2, o2, f2, cf2, ck2, rx2, p2, c2⟩ :=
    commitDer_ok hrm stk P g1 p1 hst1.not_ok a1 ac1 e1 r1 x1' hold
  refine ⟨g2, o2, (f1.mono (Nat.le_succ k)).trans f2, (cf1.mono (Nat.le_succ k)).trans cf2,
    by rw [ck2, hck], by rw [rx2, hrxk], p2, fun h hcase => c2 h ?_⟩
  rw [hsame.2.2.1]; exact hcase

theorem updStep_ok (hgr : g.Acyclic) (hrm : g.Std) {k : Nat} {rec : Rec V k}
    (hrec : RecOK g σ k rec) (stk : Stk) (P : Nat → Prop) (hP : ∀ p, P p → k ≤ p)
    (ds : DSt V) (hg : Good g σ ds) (hc : ConnP P ds) :
    Good g σ (updStep g σ k rec stk ds) ∧ OK σ (updStep g σ k rec stk ds) k ∧
    Frame σ (k + 1) ds (updStep g σ k rec stk ds) ∧
    CFrame (k + 1) stk ds (updStep g σ k rec stk ds) ∧
    (updStep g σ k rec stk ds).conn k = ds.conn k ∧
    (updStep g σ k rec stk ds).rx (.der k) = ds.rx (.der k) ∧
    ConnP P (updStep g σ k rec stk ds) ∧
    (ds.deps k = [] → (updStep g σ k rec stk ds).conn k = true → C1 (updStep g σ k rec stk ds) k) := by
  obtain ⟨g1, f1, k1, cf1, p1, o1, s1, _⟩ := isDirtyDer_ok hrec stk P hP ds hg hc
  have hck : (isDirtyDer σ k rec stk ds).2.conn k = ds.conn k := cf1.connAbove k (Nat.le_refl k)
  have hrxk : (isDirtyDer σ k rec stk ds).2.rx (.der k) = ds.rx (.der k) := cf1.rxAbove k (Nat.le_refl k)
  unfold updStep
  generalize isDirtyDer σ k rec stk ds = r at g1 f1 k1 cf1 p1 o1 s1 hck hrxk
  obtain ⟨b, ds1⟩ := r
  simp only at g1 f1 k1 cf1 p1 o1 s1 hck hrxk
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨g1, o1 rfl, f1, cf1.mono (Nat.le_succ k), hck, hrxk, p1, fun hnil _ => ?_⟩
    intro d hd
    rw [k1.2.2.1, hnil] at hd; simp at hd
  | true =>
    simp only [ite_true]
    obtain ⟨g2, o2, f2, cf2, ck2, rx2, p2, c2⟩ :=
      executeDer_ok hgr hrm hrec stk P hP ds1 g1 p1 (s1 rfl)
    refine ⟨g2, o2, f1.trans f2, (cf1.mono (Nat.le_succ k)).trans cf2, by rw [ck2, hck],
      by rw [rx2, hrxk], p2, fun hnil h => c2 h (Or.inr (by rw [k1.2.2.1]; exact hnil))⟩

/-- **UpdateDerived preserves the invariants**, leaves the derived up to date, only runs the
  functions of deriveds with a number not greater than `k`, and keeps the connection
  invariant (sec-updatederived). -/
theorem upd_ok (hgr : g.Acyclic) (hrm : g.Std) (stk : Stk) (k : Nat) (ds : DSt V)
    (P : Nat → Prop) (hg : Good g σ ds) (hc : ConnP P ds) (hP : ∀ p, P p → k ≤ p) :
    Good g σ (upd g σ stk k ds) ∧ OK σ (upd g σ stk k ds) k ∧ Frame σ (k + 1) ds (upd g σ stk k ds) ∧
    CFrame (k + 1) stk ds (upd g σ stk k ds) ∧
    (upd g σ stk k ds).conn k = ds.conn k ∧ (upd g σ stk k ds).rx (.der k) = ds.rx (.der k) ∧
    ConnP P (upd g σ stk k ds) ∧
    (ds.deps k = [] → (upd g σ stk k ds).conn k = true → C1 (upd g σ stk k ds) k) := by
  rw [upd_eq]
  apply updStep_ok hgr hrm _ stk P hP ds hg hc
  intro stk' j hj ds' P' hg' hc' hP'
  exact upd_ok hgr hrm stk' j ds' P' hg' hc' hP'
termination_by k

/-- UpdateDerived on a clean derived does nothing (step 1 of IsDirty). -/
theorem upd_clean (g : Graph V) (σ : Src V) (stk : Stk) (k : Nat) (ds : DSt V)
    (h : ds.status k = .clean) : upd g σ stk k ds = ds := by
  rw [upd_eq]
  simp [updStep, isDirtyDer, h]

end

end SvelteReactivity
