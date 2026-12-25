/-
  Annex D.1, package 05-derived-effects-06: what the operations of a flush of the base machine
  (`Lifecycle.lean`) do to an effect that they neither run nor destroy.

  `Fr g X L st st'` relates the state before and after an operation that emits the lifecycle events
  `L`: versions only grow (sec-newversion), and every live effect `e` outside `X` that `L` neither
  runs nor destroys keeps its dependencies, stays live, stays `dirty` if it was, and becomes
  `dirty` only by a write to a source that it depends on (sec-markreactions, sec-scheduleeffect).
  It is used for effect.order.rounds, effect.order.rounds.observed-write and
  effect.self-invalidation.

  Clause references: sec-set, sec-markreactions, sec-scheduleeffect, sec-runeffect,
  sec-destroyeffect, sec-createeffect, sec-isdirty, sec-updatederived, sec-newversion.
-/
import SvelteReactivity.Theorems

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### WriteVersion only grows -/

omit [Inhabited V] [DecidableEq V] in
theorem foldl_wv {α : Type} (f : DSt V → α → DSt V) (l : List α)
    (hf : ∀ a x, x ∈ l → a.wv ≤ (f a x).wv) : ∀ (ds : DSt V), ds.wv ≤ (l.foldl f ds).wv := by
  induction l with
  | nil => intro ds; exact Nat.le_refl _
  | cons x l ih =>
    intro ds
    exact Nat.le_trans (hf ds x (List.mem_cons_self ..))
      (ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy)) _)

omit [Inhabited V] [DecidableEq V] in
/-- The fold starts from a state whose WriteVersion is at least `w` (sec-newversion). -/
theorem foldl_wv' {α : Type} {w : Nat} (f : DSt V → α → DSt V) (l : List α) (ds : DSt V) (h : w ≤ ds.wv)
    (hf : ∀ a x, x ∈ l → a.wv ≤ (f a x).wv) : w ≤ (l.foldl f ds).wv :=
  Nat.le_trans h (foldl_wv f l hf ds)

theorem addRx_wv (ds : DSt V) (s : Sig) (r : Rx) : (addRx ds s r).wv = ds.wv := by
  unfold addRx; split <;> rfl

theorem removeDer_wv (rm : Variant) : ∀ (n j : Nat) (stk : Stk) (r : Rx) (ds : DSt V), j = n →
    ds.wv ≤ (removeDer rm stk j r ds).wv := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j stk r ds hj
    subst hj
    rw [removeDer]
    dsimp only
    split
    · refine foldl_wv' _ _ _ (Nat.le_refl _) (fun a d _ => ?_)
      split
      · exact Nat.le_refl _
      · split
        · rename_i h; exact ih _ h _ _ _ _ rfl
        · exact Nat.le_refl _
    · exact Nat.le_refl _

theorem removeR_wv (rm : Variant) (stk : Stk) (s : Sig) (r : Rx) (ds : DSt V) :
    ds.wv ≤ (removeR rm stk s r ds).wv := by
  unfold removeR
  split
  · exact Nat.le_refl _
  · exact removeDer_wv rm _ _ _ _ _ rfl

theorem recon_wv : ∀ (n j : Nat) (ds : DSt V), j = n → ds.wv ≤ (recon j ds).wv := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j ds hj
    subst hj
    rw [recon]
    dsimp only
    refine foldl_wv' _ _ _ (Nat.le_refl _) (fun a d _ => ?_)
    split
    · exact Nat.le_of_eq (addRx_wv _ _ _).symm
    · split
      · split
        · exact Nat.le_of_eq (addRx_wv _ _ _).symm
        · rename_i h _
          exact Nat.le_trans (Nat.le_of_eq (addRx_wv _ _ _).symm) (ih _ h _ _ rfl)
      · exact Nat.le_of_eq (addRx_wv _ _ _).symm

theorem connGet_wv (act : Bool) (j : Nat) (u : DSt V → DSt V) (hu : ∀ ds, ds.wv ≤ (u ds).wv)
    (ds : DSt V) : ds.wv ≤ (connGet act j u ds).wv := by
  unfold connGet
  dsimp only
  have h1 : ds.wv ≤ (u (if (act && !ds.conn j) = true then { ds with conn := fset ds.conn j true } else ds)).wv := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (hu _)
    split <;> rfl
  split
  · exact Nat.le_trans h1 (recon_wv _ _ _ rfl)
  · exact h1

section
variable (g : Graph V) (σ : Src V)

theorem runProg_wv (get : List (Dep V) → Sig → DSt V → DSt V × V)
    (hg : ∀ acc s ds, ds.wv ≤ (get acc s ds).1.wv) : ∀ (p : Prog V) (acc : List (Dep V)) (ds : DSt V),
    ds.wv ≤ (runProg σ get p acc ds).1.wv
  | .pure _, _, _ => Nat.le_refl _
  | .read _ _, _, _ => by
    simp only [runProg]
    exact Nat.le_trans (hg _ _ _) (runProg_wv get hg _ _ _)

theorem commitDer_wv (stk : Stk) (k : Nat) (acc : List (Dep V)) (v : V) (ds : DSt V) :
    ds.wv ≤ (commitDer g stk k acc v ds).wv := by
  have h2 : ∀ (l1 l2 : List Sig) (P Q : Sig → Prop) [DecidablePred P] [DecidablePred Q] (d0 : DSt V),
      ds.wv ≤ d0.wv → ds.wv ≤ (l2.foldl (fun a s => if Q s then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
        (l1.foldl (fun a s => if P s then a else addRx a s (.der k)) d0)).wv := by
    intro l1 l2 P Q _ _ d0 h0
    refine foldl_wv' _ _ _ (foldl_wv' _ _ _ h0 (fun a s _ => ?_)) (fun a s _ => ?_)
    · split
      · exact Nat.le_refl _
      · exact Nat.le_of_eq (addRx_wv _ _ _).symm
    · split
      · exact Nat.le_refl _
      · exact removeR_wv _ _ _ _ _
  have key : ∀ (d0 : DSt V), ds.wv ≤ d0.wv → ds.wv ≤ (if d0.conn k = true then
      (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
        ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k)) d0)
      else d0).wv := by
    intro d0 h0
    split
    · exact h2 _ _ _ _ _ h0
    · exact h0
  have fin : ∀ (d2 : DSt V), ds.wv ≤ d2.wv → ds.wv ≤ (if derSame g k v (d2.val k) = true then d2 else
      { d2 with val := fset d2.val k (some v), ver := fset d2.ver k (d2.wv + 1), wv := d2.wv + 1 }).wv := by
    intro d2 h3
    split
    · exact h3
    · exact Nat.le_succ_of_le h3
  exact fin _ (key { ds with deps := fset ds.deps k acc } (Nat.le_refl _))

theorem checkDeps_wv (k : Nat) (rec : Rec V k) (hr : ∀ stk j h ds, ds.wv ≤ (rec stk j h ds).wv)
    (stk : Stk) : ∀ (l : List (Dep V)) (ds : DSt V), ds.wv ≤ (checkDeps σ k rec stk l ds).2.wv
  | [], _ => Nat.le_refl _
  | d :: rest, ds => by
    unfold checkDeps
    split
    · split
      · exact checkDeps_wv k rec hr stk rest ds
      · exact Nat.le_refl _
    · split
      · dsimp only
        split
        · exact Nat.le_trans (hr _ _ _ _) (checkDeps_wv k rec hr stk rest _)
        · exact hr _ _ _ _
      · exact Nat.le_refl _

/-- UpdateDerived (sec-updatederived) allocates versions and gives none back (sec-newversion). -/
theorem upd_wv : ∀ (n k : Nat) (stk : Stk) (ds : DSt V), k = n → ds.wv ≤ (upd g σ stk k ds).wv := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k stk ds hk
    subst hk
    have hr : ∀ stk' j (h : j < k) ds', ds'.wv ≤ (upd g σ stk' j ds').wv := fun stk' j h ds' => ih j h j stk' ds' rfl
    rw [upd_eq]
    unfold updStep
    dsimp only
    have hd : ds.wv ≤ (isDirtyDer σ k (fun stk' j _ ds' => upd g σ stk' j ds') stk ds).2.wv := by
      unfold isDirtyDer
      split
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · dsimp only
          split
          · exact checkDeps_wv σ k _ hr stk _ _
          · exact checkDeps_wv σ k _ hr stk _ _
    split
    · refine Nat.le_trans hd ?_
      unfold executeDer
      dsimp only
      refine Nat.le_trans (runProg_wv σ _ (fun acc s ds' => ?_) _ _ _) (commitDer_wv g _ _ _ _ _)
      unfold getBelow
      split
      · exact Nat.le_refl _
      · split
        · rename_i h; exact connGet_wv _ _ _ (fun ds'' => hr _ _ h ds'') _
        · exact Nat.le_refl _
    · exact hd

theorem checkDepsTop_wv : ∀ (l : List (Dep V)) (ds : DSt V), ds.wv ≤ (checkDepsTop g σ l ds).2.wv
  | [], _ => Nat.le_refl _
  | d :: rest, ds => by
    unfold checkDepsTop
    split
    · split
      · exact checkDepsTop_wv rest ds
      · exact Nat.le_refl _
    · dsimp only
      split
      · exact Nat.le_trans (upd_wv g σ _ _ _ _ rfl) (checkDepsTop_wv rest _)
      · exact upd_wv g σ _ _ _ _ rfl

theorem getEff_wv (stk : Stk) (s : Sig) (ds : DSt V) : ds.wv ≤ (getEff g σ stk s ds).1.wv := by
  unfold getEff
  split
  · exact Nat.le_refl _
  · exact connGet_wv _ _ _ (fun ds' => upd_wv g σ _ _ _ _ rfl) _

theorem getU_wv (stk : Stk) (s : Sig) (ds : DSt V) : ds.wv ≤ (getU g σ stk s ds).1.wv := by
  unfold getU
  split
  · exact Nat.le_refl _
  · exact upd_wv g σ _ _ _ _ rfl

end

theorem linkEff_wv (g : Graph V) (e : Nat) (old new : List Sig) (ds : DSt V) :
    ds.wv ≤ (linkEff g e old new ds).wv := by
  unfold linkEff
  dsimp only
  refine foldl_wv' _ _ _ (foldl_wv' _ _ _ (Nat.le_refl _) (fun a s _ => ?_)) (fun a s _ => ?_)
  · split
    · exact Nat.le_refl _
    · exact Nat.le_of_eq (addRx_wv _ _ _).symm
  · split
    · exact Nat.le_refl _
    · exact removeR_wv _ _ _ _ _

/-! ### The frame of an operation -/

/-- Every version of a source is at most WriteVersion (sec-newversion). -/
def VB (st : St V) : Prop := ∀ i, st.src.ver i ≤ st.ds.wv

/-- What an operation that neither runs nor destroys the live effect `e` keeps of it: it stays
  live, keeps its dependencies, stays `dirty` if it was, and is `dirty` afterwards only if it was
  or if a source that its last run read has a new version (sec-markreactions,
  sec-scheduleeffect). -/
structure EffKeep (e : Nat) (st st' : St V) : Prop where
  dead : st'.dead e = false
  inert : st'.inert e = st.inert e
  deps : st'.effDeps e = st.effDeps e
  failed : e ∈ st'.failed ↔ e ∈ st.failed
  dirty : st.effStatus e = .dirty → st'.effStatus e = .dirty
  cause : st'.effStatus e = .dirty → st.effStatus e = .dirty ∨
    ∃ i, Sig.src i ∈ sigs (st.effDeps e) ∧ st.src.ver i < st'.src.ver i

theorem EffKeep.refl {e : Nat} {st : St V} (h : st.dead e = false) : EffKeep e st st :=
  ⟨h, rfl, rfl, Iff.rfl, id, Or.inl⟩

/-- Whether the events `L` contain a run or the destruction of `e` (`St.ev`). -/
def Touched (e : Nat) (L : List Event) : Prop := (∃ b, Event.run e b ∈ L) ∨ Event.destroy e ∈ L

theorem touched_append {e : Nat} {L1 L2 : List Event} :
    Touched e (L1 ++ L2) ↔ Touched e L1 ∨ Touched e L2 := by
  unfold Touched
  simp only [List.mem_append, exists_or]
  constructor
  · rintro ((h | h) | (h | h)) <;> simp [h]
  · rintro ((h | h) | (h | h)) <;> simp [h]

/-- What an operation that emits `L` does to the schedule and to the existence of the effects: it
  removes no effect from [[Scheduled]] (sec-scheduleeffect), an effect that does not exist comes to
  exist only by a creation in `L`, and a user effect that `L` creates and that still exists is
  scheduled (step 4.b of sec-createeffect). -/
structure Sg (g : Graph V) (L : List Event) (st st' : St V) : Prop where
  sched : ∀ x ∈ st.sched, x ∈ st'.sched
  mid : st'.mid = st.mid
  dead : ∀ e, st.dead e = true → Event.create e ∉ L → st'.dead e = true
  crea : ∀ e, g.kind e = .user → Event.create e ∈ L → st'.dead e = false → e ∈ st'.sched
  kill : ∀ e, Event.destroy e ∈ L → Event.create e ∉ L → st'.dead e = true

theorem Sg.trans {g : Graph V} {L1 L2 : List Event} {a b c : St V} (h1 : Sg g L1 a b)
    (h2 : Sg g L2 b c) : Sg g (L1 ++ L2) a c := by
  refine ⟨fun x hx => h2.sched x (h1.sched x hx), h2.mid.trans h1.mid, fun e hd hc => ?_, fun e hk hc hd => ?_,
    fun e hk hc => ?_⟩
  · simp only [List.mem_append, not_or] at hc
    exact h2.dead e (h1.dead e hd hc.1) hc.2
  · by_cases hc2 : Event.create e ∈ L2
    · exact h2.crea e hk hc2 hd
    · rcases List.mem_append.mp hc with hc | hc
      · cases hb : b.dead e
        · exact h2.sched e (h1.crea e hk hc hb)
        · rw [h2.dead e hb hc2] at hd; cases hd
      · exact absurd hc hc2
  · simp only [List.mem_append, not_or] at hc
    rcases List.mem_append.mp hk with hk | hk
    · exact h2.dead e (h1.kill e hk hc.1) hc.2
    · exact h2.kill e hk hc.2

/-- An operation that creates and destroys no effect. -/
theorem Sg.easy {g : Graph V} {L : List Event} {st st' : St V} (h1 : ∀ x ∈ st.sched, x ∈ st'.sched)
    (h2 : st'.mid = st.mid) (h3 : ∀ e, st.dead e = true → st'.dead e = true)
    (h4 : ∀ e, Event.create e ∉ L ∧ Event.destroy e ∉ L) : Sg g L st st' :=
  ⟨h1, h2, fun e hd _ => h3 e hd, fun e _ hc _ => absurd hc (h4 e).1, fun e hk _ => absurd hk (h4 e).2⟩

/-- The frame of an operation that emits the events `L`, for the effects outside `X`. -/
structure Fr (g : Graph V) (X : Nat → Prop) (L : List Event) (st st' : St V) : Prop where
  ev : st'.ev = st.ev ++ L
  ver : VB st → ∀ i, st.src.ver i ≤ st'.src.ver i
  vb : VB st → VB st'
  eff : VB st → ∀ e, ¬ X e → st.dead e = false → ¬ Touched e L → EffKeep e st st'
  sg : Sg g L st st'
  newd : VB st → ∀ e, ¬ X e → g.kind e = .user → Event.create e ∈ L → (∀ b, Event.run e b ∉ L) →
    st'.dead e = false → st'.effStatus e = .dirty

variable {g : Graph V}

/-- No effect is left out. -/
def No : Nat → Prop := fun _ => False

theorem Fr.refl (X : Nat → Prop) (st : St V) : Fr g X [] st st :=
  ⟨by simp, fun _ _ => Nat.le_refl _, id, fun _ _ _ h _ => EffKeep.refl h,
    Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩

theorem Fr.trans {X : Nat → Prop} {L1 L2 : List Event} {a b c : St V} (h1 : Fr g X L1 a b)
    (h2 : Fr g X L2 b c) : Fr g X (L1 ++ L2) a c := by
  refine ⟨by rw [h2.ev, h1.ev, List.append_assoc], fun hv i => Nat.le_trans (h1.ver hv i) (h2.ver (h1.vb hv) i),
    fun hv => h2.vb (h1.vb hv), fun hv e hX hd ht => ?_, h1.sg.trans h2.sg,
    fun hv e hX hk hc hr hd => ?_⟩
  rotate_left
  · simp only [List.mem_append, not_or] at hr
    by_cases hc2 : Event.create e ∈ L2
    · exact h2.newd (h1.vb hv) e hX hk hc2 (fun b => (hr b).2) hd
    · have hc1 := (List.mem_append.mp hc).resolve_right hc2
      have hb : b.dead e = false := by
        cases hb : b.dead e
        · rfl
        · rw [h2.sg.dead e hb hc2] at hd; cases hd
      have hdes : Event.destroy e ∉ L2 := fun h => by rw [h2.sg.kill e h hc2] at hd; cases hd
      refine (h2.eff (h1.vb hv) e hX hb ?_).dirty (h1.newd hv e hX hk hc1 (fun b => (hr b).1) hb)
      rintro (⟨b, h⟩ | h)
      · exact (hr b).2 h
      · exact hdes h
  rw [touched_append] at ht
  have k1 := h1.eff hv e hX hd (fun h => ht (Or.inl h))
  have k2 := h2.eff (h1.vb hv) e hX k1.dead (fun h => ht (Or.inr h))
  refine ⟨k2.dead, k2.inert.trans k1.inert, k2.deps.trans k1.deps, k2.failed.trans k1.failed,
    fun h => k2.dirty (k1.dirty h), fun h => ?_⟩
  rcases k2.cause h with h | ⟨i, hi, hlt⟩
  · rcases k1.cause h with h | ⟨i, hi, hlt⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, Nat.lt_of_lt_of_le hlt (h2.ver (h1.vb hv) i)⟩
  · rw [k1.deps] at hi
    exact Or.inr ⟨i, hi, Nat.lt_of_le_of_lt (h1.ver hv i) hlt⟩

theorem Fr.weaken {X Y : Nat → Prop} {L : List Event} {a b : St V} (h : Fr g X L a b)
    (hXY : ∀ e, X e → Y e) : Fr g Y L a b :=
  ⟨h.ev, h.ver, h.vb, fun hv e hY hd ht => h.eff hv e (fun hX => hY (hXY e hX)) hd ht, h.sg, fun hv e hY => h.newd hv e (fun hX => hY (hXY e hX))⟩

/-- An operation whose events run or destroy every effect of `X`. -/
theorem Fr.close {X : Nat → Prop} {L : List Event} {a b : St V} (h : Fr g X L a b)
    (hX : ∀ e, X e → a.dead e = false → Touched e L)
    (hC : ∀ e, X e → Event.create e ∉ L ∨ ∃ b, Event.run e b ∈ L) : Fr g No L a b :=
  ⟨h.ev, h.ver, h.vb, fun hv e _ hd ht => h.eff hv e (fun hx => ht (hX e hx hd)) hd ht, h.sg, 
    fun hv e _ hk hc hr => h.newd hv e (fun hx => (hC e hx).elim (fun h => h hc) (fun ⟨b, h⟩ => hr b h)) hk hc hr⟩

/-- A change of fields that the frame does not mention (and of the deriveds, whose WriteVersion
  grows). -/
theorem Fr.same {X : Nat → Prop} {st st' : St V} (h1 : st'.ev = st.ev) (h2 : st'.src = st.src)
    (h3 : st.ds.wv ≤ st'.ds.wv) (h4 : st'.dead = st.dead) (h5 : st'.inert = st.inert)
    (h6 : st'.effDeps = st.effDeps) (h7 : st'.failed = st.failed) (h8 : st'.effStatus = st.effStatus)
    (h9 : st'.sched = st.sched) (h10 : st'.mid = st.mid) :
    Fr g X [] st st' :=
  ⟨by simp [h1], fun _ i => by rw [h2]; exact Nat.le_refl _,
    fun hv i => by rw [h2]; exact Nat.le_trans (hv i) h3,
    fun _ e _ hd _ => ⟨by rw [h4]; exact hd, by rw [h5], by rw [h6], by rw [h7],
      by rw [h8]; exact id, by rw [h8]; exact Or.inl⟩,
    Sg.easy (fun _ h => by rw [h9]; exact h) h10 (fun _ h => by rw [h4]; exact h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩

section
variable (g : Graph V)

theorem directEff_src {st : St V} {i e : Nat} (h : directEff st (.src i) e = true) :
    Sig.src i ∈ sigs (st.effDeps e) := by
  simp only [directEff, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, h1, _⟩ := h
  simp only [sigs, List.mem_map]
  exact ⟨d, hd, h1⟩

/-- Set (sec-set): the effects marked `dirty` depend directly on the source, which has a new
  version. -/
theorem set_fr (st : St V) (i : Nat) (v : V) : Fr g No [] st (set g st i v) := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv]; exact Fr.refl _ _
  · rw [set_ne g st i v hv]
    refine ⟨by simp [mark, bump], fun hb j => ?_, fun hb j => ?_, fun hb e _ hd _ => ?_,
      Sg.easy (fun _ h => List.mem_append_left _ h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
    · show st.src.ver j ≤ fset st.src.ver i (st.ds.wv + 1) j
      rw [fset_apply]; split
      · subst_vars; exact Nat.le_succ_of_le (hb _)
      · exact Nat.le_refl _
    · show fset st.src.ver i (st.ds.wv + 1) j ≤ st.ds.wv + 1
      rw [fset_apply]; split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (hb _)
    · refine ⟨hd, rfl, rfl, Iff.rfl, fun h => ?_, fun h => ?_⟩
      · show (if e < g.nEff then markStatus _ _ (st.effStatus e) else st.effStatus e) = _
        rw [h]; split
        · unfold markStatus; split
          · split <;> rfl
          · rfl
        · rfl
      · have h' : (if e < g.nEff then markStatus (affEff (bump st i v) (.src i) e)
            (directEff (bump st i v) (.src i) e) (st.effStatus e) else st.effStatus e) = .dirty := h
        split at h'
        · rcases markStatus_dirty h' with ⟨_, h2⟩ | h2
          · refine Or.inr ⟨i, directEff_src h2, ?_⟩
            show st.src.ver i < fset st.src.ver i (st.ds.wv + 1) i
            rw [fset_same]; exact Nat.lt_succ_of_le (hb i)
          · exact Or.inl h2
        · exact Or.inl h'

theorem setBy_fr (x : Nat) (st : St V) (i : Nat) (v : V) : Fr g No [] st (setBy g x st i v) := by
  have h := set_fr g st i v
  refine ⟨h.ev, h.ver, h.vb, fun hb e hX hd ht => ?_,
    Sg.easy (fun y hy => (mem_setBy_sched g x st i v y).mpr ⟨h.sg.sched y hy, Or.inr hy⟩) h.sg.mid
      (fun e hd => h.sg.dead e hd (by simp)) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
  obtain ⟨a, b, c, d, k1, k2⟩ := h.eff hb e hX hd ht
  by_cases hex : e = x
  · subst hex
    exact ⟨a, b, c, d, fun h' => by rw [setBy_status]; exact h', fun h' => by
      rw [setBy_status] at h'; exact Or.inl h'⟩
  · exact ⟨a, b, c, d, fun h' => by rw [setBy_status_ne g hex]; exact k1 h', fun h' => by
      rw [setBy_status_ne g hex] at h'; exact k2 h'⟩

theorem runTd_fr : ∀ (p : Eff V) (st : St V), Fr g No [] st (runTd g p st)
  | .done, st => Fr.refl _ st
  | .throw, st => Fr.refl _ st
  | .read _ _, st => by simp only [runTd]; exact runTd_fr _ st
  | .readU _ _, st => by simp only [runTd]; exact runTd_fr _ st
  | .write i v next, st => by
    simp only [runTd]
    have h1 := set_fr g st i v
    have h2 : Fr g No [] (set g st i v) { set g st i v with tview := fset (set g st i v).tview i none } :=
      Fr.same rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl
    simpa using (h1.trans h2).trans (runTd_fr next _)

/-- The lifecycle events other than a creation (sec-createeffect) and a run (sec-runeffect). -/
def Calm (L : List Event) : Prop := ∀ x ∈ L, (∀ e, x ≠ .create e) ∧ ∀ e b, x ≠ .run e b

theorem Calm.nil : Calm [] := fun _ h => by simp at h
theorem Calm.append {L1 L2 : List Event} (h1 : Calm L1) (h2 : Calm L2) : Calm (L1 ++ L2) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact h1 x h
  · exact h2 x h

theorem runTeardown_fr (d : Bool) (e : Nat) (st : St V) :
    ∃ L, Fr g No L st (runTeardown g d e st) ∧ Calm L := by
  unfold runTeardown
  split
  · exact ⟨[], Fr.refl _ _, Calm.nil⟩
  · rename_i p _
    refine ⟨[.teardown e d], ?_, by intro x hx; simp at hx; subst hx; simp⟩
    have h1 : Fr g No [.teardown e d] st { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] } :=
      ⟨rfl, fun _ _ => Nat.le_refl _, id, fun _ _ _ hd _ => ⟨hd, rfl, rfl, Iff.rfl, id, Or.inl⟩,
        Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
    simpa using h1.trans (runTd_fr g p _)

theorem destroyTail_fr (e : Nat) (st : St V) :
    ∃ L, Fr g No (L ++ [.destroy e]) st (destroyTail g e st) ∧ Calm L := by
  unfold destroyTail
  dsimp only
  let st2 : St V := { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true }
  have h1 : Fr g (fun x => x = e) [] st st2 := by
    refine ⟨by simp [st2], fun _ _ => Nat.le_refl _, fun hv i => Nat.le_trans (hv i) (linkEff_wv g _ _ _ _), ?_,
      Sg.easy (fun _ h => h) rfl (fun x h => by
        show fset st.dead e true x = true; rw [fset_apply]; split <;> simp_all) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
    intro _ x hx hd _
    exact ⟨by show fset st.dead e true x = false; rw [fset_ne _ _ hx]; exact hd, rfl, rfl, Iff.rfl, id, Or.inl⟩
  obtain ⟨L, h2, hc⟩ := runTeardown_fr g true e st2
  refine ⟨L, ?_, hc⟩
  have h3 : Fr g (fun x => x = e) [.destroy e] (runTeardown g true e st2)
      { (runTeardown g true e st2) with
        ev := (runTeardown g true e st2).ev ++ [.destroy e]
        kidsGen := fset (runTeardown g true e st2).kidsGen e ((runTeardown g true e st2).kidsGen e + 1) } :=
    ⟨rfl, fun _ _ => Nat.le_refl _, id, fun _ _ _ hd _ => ⟨hd, rfl, rfl, Iff.rfl, id, Or.inl⟩,
      ⟨fun _ h => h, rfl, fun _ h _ => h, fun _ _ h _ => by simp at h, fun x hx _ => by
        simp only [List.mem_singleton, Event.destroy.injEq] at hx
        subst hx
        show (runTeardown g true x st2).dead x = true
        rw [runTeardown_dead]; simp [st2]⟩, fun _ e _ _ hc => by simp at hc⟩
  have := (h1.trans (h2.weaken (fun _ h => h.elim))).trans h3
  rw [List.nil_append] at this
  refine this.close (fun x hx _ => ?_) (fun x _ => Or.inl (fun h => ?_))
  · subst hx
    exact Or.inr (by simp)
  · rcases List.mem_append.mp h with h | h
    · exact (hc _ h).1 x rfl
    · simp at h

/-- A fold of operations that have a frame has a frame. -/
theorem foldl_fr {α : Type} (P : List Event → Prop) (hnil : P []) (happ : ∀ a b, P a → P b → P (a ++ b))
    (f : St V → α → St V) (l : List α) (hf : ∀ a x, x ∈ l → ∃ L, Fr g No L a (f a x) ∧ P L) :
    ∀ (st : St V), ∃ L, Fr g No L st (l.foldl f st) ∧ P L := by
  induction l with
  | nil => intro st; exact ⟨[], Fr.refl _ _, hnil⟩
  | cons x l ih =>
    intro st
    obtain ⟨L1, h1, p1⟩ := hf st x (List.mem_cons_self ..)
    obtain ⟨L2, h2, p2⟩ := ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy)) (f st x)
    exact ⟨L1 ++ L2, h1.trans h2, happ _ _ p1 p2⟩

theorem destroy_fr : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    ∃ L, Fr g No (L ++ [.destroy e]) st (destroy g e st) ∧ Calm L := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e st hn
    rw [destroy_eq]
    have hk : ∃ L, Fr g No L st (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st) ∧ Calm L := by
      refine foldl_fr g Calm Calm.nil (fun _ _ => Calm.append) _ _ (fun a c hc => ?_) st
      obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
      split
      · obtain ⟨L, h, hq⟩ := ih (g.nEff - c) (by omega) c a rfl
        exact ⟨_, h, hq.append (by intro x hx; simp at hx; subst hx; simp)⟩
      · exact ⟨[], Fr.refl _ _, Calm.nil⟩
    obtain ⟨L1, h1, c1⟩ := hk
    obtain ⟨L2, h2, c2⟩ := destroyTail_fr g e (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st)
    refine ⟨L1 ++ L2, ?_, c1.append c2⟩
    rw [List.append_assoc]
    exact h1.trans h2

theorem destroyKids_fr (P : Nat → Bool) (e : Nat) (st : St V) :
    ∃ L, Fr g No L st (destroyKids g P e st) ∧ Calm L := by
  refine foldl_fr g Calm Calm.nil (fun _ _ => Calm.append) _ _ (fun a c _ => ?_) st
  split
  · obtain ⟨L, h, hq⟩ := destroy_fr g _ c a rfl
    exact ⟨_, h, hq.append (by intro x hx; simp at hx; subst hx; simp)⟩
  · exact ⟨[], Fr.refl _ _, Calm.nil⟩

theorem boundaryUp_fr : ∀ (a : Nat) (st : St V), ∃ L, Fr g No L st (boundaryUp g a st) ∧ Calm L := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro st
    rw [boundaryUp]
    split
    · split
      · obtain ⟨L, h, hc⟩ := destroyKids_fr g (fun c => decide (g.kind c ≠ .root)) a
          { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) }
        have h0 : Fr g No [] st { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) } :=
          Fr.same rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl
        exact ⟨L, by simpa using h0.trans h, hc⟩
      · exact ⟨[], Fr.refl _ _, Calm.nil⟩
    · split
      · exact ⟨[], Fr.refl _ _, Calm.nil⟩
      · split
        · rename_i hp
          split
          · exact ⟨[], Fr.refl _ _, Calm.nil⟩
          · exact ih _ hp st
        · exact ⟨[], Fr.refl _ _, Calm.nil⟩

theorem invokeBoundary_fr (a : Nat) (st : St V) :
    ∃ L, Fr g No L st (invokeBoundary g a st) ∧ Calm L := by
  unfold invokeBoundary
  split
  · exact ⟨[], Fr.same rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl, Calm.nil⟩
  · exact boundaryUp_fr g a st

theorem fr_exc (st : St V) (b : Bool) : Fr g No [] st { st with exc := b } :=
  Fr.same rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl

theorem handleError_fr (e : Nat) (st : St V) :
    ∃ L, Fr g No L st (handleError g e st) ∧ Calm L := by
  unfold handleError
  split
  · obtain ⟨L, h, hc⟩ := destroy_fr g _ e { st with exc := false } rfl
    have h0 := (fr_exc g st false).trans h
    have hc' : Calm (L ++ [.destroy e]) := hc.append (by intro x hx; simp at hx; subst hx; simp)
    dsimp only
    split
    · exact ⟨_, (h0.trans (fr_exc g _ true)), by simpa using hc'⟩
    · rename_i p _
      obtain ⟨L2, h2, c2⟩ := invokeBoundary_fr g p { destroy g e { st with exc := false } with exc := true }
      exact ⟨_, (h0.trans (fr_exc g _ true)).trans h2, by simpa using hc'.append c2⟩
  · exact invokeBoundary_fr g e st

/-! ### Running effects -/

theorem execEff_fr (x : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    Fr g No [] st (execEff g x p acc ws st).1
  | .done, _, _, st => Fr.refl _ st
  | .throw, _, _, st => fr_exc g st true
  | .read s k, acc, ws, st => by
    simp only [execEff]
    have h0 : Fr g No [] st { st with ds := (getEff g st.src [sigs acc ++ [s]] s st.ds).1 } :=
      Fr.same rfl rfl (getEff_wv g _ _ _ _) rfl rfl rfl rfl rfl rfl rfl
    exact h0.trans (execEff_fr x _ _ _ _)
  | .readU s k, acc, ws, st => by
    simp only [execEff]
    have h0 : Fr g No [] st { st with ds := (getU g st.src [sigs acc] s st.ds).1 } :=
      Fr.same rfl rfl (getU_wv g _ _ _ _) rfl rfl rfl rfl rfl rfl rfl
    exact h0.trans (execEff_fr x _ _ _ _)
  | .write i v next, acc, ws, st => by
    simp only [execEff]
    exact (setBy_fr g x st i v).trans (execEff_fr x next _ _ _)

theorem scheduleEffect_fr (x : Nat) (st : St V) (s : Status) :
    Fr g (fun y => y = x) [] st (scheduleEffect st x s) :=
  ⟨by simp [scheduleEffect], fun _ _ => Nat.le_refl _, id, fun _ y hy hd _ =>
    ⟨hd, rfl, rfl, Iff.rfl, fun h => by simp only [scheduleEffect, fset_ne _ _ hy]; exact h,
      fun h => by simp only [scheduleEffect, fset_ne _ _ hy] at h; exact Or.inl h⟩,
    Sg.easy (fun _ h => List.mem_append_left _ h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩

theorem selfInval_fr (x : Nat) : ∀ (ws : List Nat) (st : St V),
    Fr g (fun y => y = x) [] st (selfInval x ws st)
  | [], st => Fr.refl _ st
  | i :: ws, st => by
    have h : Fr g (fun y => y = x) [] st (siStep x st i) := by
      unfold siStep
      split
      · exact scheduleEffect_fr g x st _
      · split
        · exact scheduleEffect_fr g x st _
        · exact Fr.refl _ st
    exact h.trans (selfInval_fr x ws _)

/-- The run of an effect (`runEff`, sec-updatereaction): a frame for every other effect. -/
theorem runEff_fr (x : Nat) (st : St V) : Fr g (fun y => y = x) [] st (runEff g x st) := by
  have h0 : Fr g (fun y => y = x) [] st (runStart x st) :=
    ⟨by simp [runStart], fun _ _ => Nat.le_refl _, id, fun _ y hy hd _ =>
      ⟨hd, rfl, rfl, Iff.rfl, fun h => by simp only [runStart, fset_ne _ _ hy]; exact h,
        fun h => by simp only [runStart, fset_ne _ _ hy] at h; exact Or.inl h⟩,
      Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
  have h1 := h0.trans ((execEff_fr g x (g.eff x) [] [] (runStart x st)).weaken (fun _ h => h.elim))
  have hcommit : ∀ (a : St V) (acc : List (Dep V)) (r : Nat → Bool), Fr g (fun y => y = x) [] a
      { a with ds := linkEff g x (sigs (a.effDeps x)) (sigs acc) a.ds,
               effDeps := fset a.effDeps x (commitVers g acc a), effRan := r } := by
    intro a acc r
    refine ⟨by simp, fun _ _ => Nat.le_refl _, fun hv i => Nat.le_trans (hv i) (linkEff_wv g _ _ _ _), ?_,
      Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
    intro _ y hy hd _
    exact ⟨hd, rfl, by simp only [fset_ne _ _ hy], Iff.rfl, id, Or.inl⟩
  have hfail : ∀ (a : St V) (l : List Nat) (f : List Nat), (∀ y, y ≠ x → (y ∈ f ↔ y ∈ a.failed)) →
      Fr g (fun y => y = x) [] a { a with log := l, failed := f } := fun a l f hf =>
    ⟨by simp, fun _ _ => Nat.le_refl _, id, fun _ y hy hd _ => ⟨hd, rfl, rfl, hf y hy, id, Or.inl⟩,
      Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
  unfold runEff
  dsimp only
  generalize execEff g x (g.eff x) [] [] (runStart x st) = r at h1
  split
  · exact (h1.trans (hcommit r.1 r.2.1 r.1.effRan)).trans
      (hfail _ _ _ (fun y hy => by simp [commitAbrupt, hy]))
  · have h2 := h1.trans (hcommit r.1 r.2.1 (fset r.1.effRan x true))
    have h3 : Fr g (fun y => y = x) [] (commitEff g x r.2.1 r.1)
        (selfInvalIf x r.2.1 r.2.2 (commitEff g x r.2.1 r.1)) := by
      unfold selfInvalIf
      split
      · exact selfInval_fr g x _ _
      · exact Fr.refl _ _
    have h4 : ∀ a : St V, Fr g (fun y => y = x) [] a (recheck x a) := by
      intro a; unfold recheck; split
      · exact scheduleEffect_fr g x a _
      · exact Fr.refl _ _
    exact ((h2.trans h3).trans (h4 _)).trans (hfail _ _ _ (fun y hy => by simp [hy]))

/-- Steps 3 to 8 of RunEffect (`runBody`, sec-runeffect): destructions and teardown calls, then
  the run. -/
theorem runBody_fr (e : Nat) (st : St V) :
    ∃ L b, Fr g No (L ++ [.run e b]) st (runBody g e st) ∧ Calm L := by
  unfold runBody
  dsimp only
  obtain ⟨L1, h1, c1⟩ := destroyKids_fr g (destroyable g e) e st
  obtain ⟨L2, h2, c2⟩ := runTeardown_fr g false e (destroyKids g (destroyable g e) e st)
  have h3 := runEff_fr g e (runTeardown g false e (destroyKids g (destroyable g e) e st))
  generalize runEff g e (runTeardown g false e (destroyKids g (destroyable g e) e st)) = st3 at h3
  refine ⟨L1 ++ L2, (if st3.exc = true then none else g.teardown e (st3.effDeps e)).isSome, ?_, c1.append c2⟩
  have h4 : Fr g (fun y => y = e) [.run e (if st3.exc = true then none else g.teardown e (st3.effDeps e)).isSome] st3
      { st3 with td := fset st3.td e (if st3.exc = true then none else g.teardown e (st3.effDeps e)),
                 ev := st3.ev ++ [.run e (if st3.exc = true then none else g.teardown e (st3.effDeps e)).isSome],
                 kidsGen := fset st3.kidsGen e (st3.kidsGen e + 1) } :=
    ⟨rfl, fun _ _ => Nat.le_refl _, id, fun _ _ _ hd _ => ⟨hd, rfl, rfl, Iff.rfl, id, Or.inl⟩,
      Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
  have h5 := (((h1.trans h2).weaken (Y := fun y => y = e) (fun _ h => h.elim)).trans h3).trans h4
  rw [List.append_nil] at h5
  exact h5.close (fun x hx _ => by subst hx; exact Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
    (fun x hx => by subst hx; exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)

/-- CreateEffect (`fresh`, step 2 of sec-createeffect) for an effect that does not exist. -/
theorem fresh_fr (c : Nat) (st : St V) (hd : st.dead c = true) (s : List Nat)
    (hs : ∀ x ∈ st.sched, x ∈ s) (hc : g.kind c = .user → c ∈ s) :
    Fr g No [.create c] st { fresh c st with sched := s } := by
  refine ⟨rfl, fun _ _ => Nat.le_refl _, id, fun _ y _ hy _ => ?_, ⟨hs, rfl, fun y hy hyc => ?_, fun y hk hyc _ => ?_,
    fun y hy => by simp at hy⟩, fun _ y _ _ hy _ _ => ?_⟩
  rotate_left
  · have : y ≠ c := fun h => hyc (by simp [h])
    simp only [fresh, fset_ne _ _ this]; exact hy
  · simp only [List.mem_singleton, Event.create.injEq] at hyc; subst hyc; exact hc hk
  · simp only [List.mem_singleton, Event.create.injEq] at hy; subst hy; simp [fresh]
  have hyc : y ≠ c := fun h => by subst h; rw [hd] at hy; cases hy
  exact ⟨by simp only [fresh, fset_ne _ _ hyc]; exact hy, by simp only [fresh, fset_ne _ _ hyc],
    by simp only [fresh, fset_ne _ _ hyc], by simp [fresh, hyc],
    fun h => by simp only [fresh, fset_ne _ _ hyc]; exact h,
    fun h => by simp only [fresh, fset_ne _ _ hyc] at h; exact Or.inl h⟩

theorem isDirtyEff_fr (st : St V) (e : Nat) : Fr g No [] st (isDirtyEff g st e).2 := by
  unfold isDirtyEff
  split
  · exact Fr.refl _ _
  · exact Fr.refl _ _
  · rename_i hs
    dsimp only
    split
    · exact Fr.same rfl rfl (checkDepsTop_wv g _ _ _) rfl rfl rfl rfl rfl rfl rfl
    · refine ⟨by simp, fun _ _ => Nat.le_refl _, fun hv i => Nat.le_trans (hv i) (checkDepsTop_wv g _ _ _),
        fun _ y _ hd _ => ⟨hd, rfl, rfl, Iff.rfl, fun h => ?_, fun h => ?_⟩,
        Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp), fun _ e _ _ hc => by simp at hc⟩
      · by_cases hy : y = e
        · subst hy; rw [hs] at h; cases h
        · simp only [fset_ne _ _ hy]; exact h
      · by_cases hy : y = e
        · subst hy; simp at h
        · simp only [fset_ne _ _ hy] at h; exact Or.inl h

end

end SvelteReactivity.Pkg05DerivedEffects06
