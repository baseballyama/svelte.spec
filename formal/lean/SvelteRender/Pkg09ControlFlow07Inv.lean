/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: what holds in every state that the machine
  reaches.

  `Inv`: identities are distinct; every evaluation that is kept is what the expression would give now unless a
  signal that it read has changed; the last evaluations that a block keeps are the last ones in the history of
  the machine; the slots are in order. `reach_inv` proves it for every template, all signals and every sequence
  of operations.
-/
import SvelteRender.Pkg09ControlFlow07Origin

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

/-- The evaluations of the block `b` in a log: the number of the test (0 for the key) and the evaluation. -/
def evalsOf (b : Nat) (l : List Ev) : List (Nat × Memo) :=
  l.filterMap fun
    | .eval c i m => if c == b then some (i, m) else none
    | _ => none

theorem evalsOf_append (b : Nat) (l l' : List Ev) : evalsOf b (l ++ l') = evalsOf b l ++ evalsOf b l' := List.filterMap_append ..

theorem evalsOf_own (b : Nat) (l : List Ev) : evalsOf b (own b l) = evalsOf b l := by
  induction l with
  | nil => rfl
  | cons ev l ih =>
    have h1 : own b (ev :: l) = (if isB b ev then [ev] else []) ++ own b l := by
      simp only [own, List.filter_cons]; split <;> simp
    have h2 : evalsOf b (ev :: l) = evalsOf b [ev] ++ evalsOf b l := evalsOf_append b [ev] l
    rw [h1, evalsOf_append, ih, h2]
    congr 1
    cases ev with
    | eval c i m => by_cases h : c = b <;> simp [isB, evalsOf, h]
    | begin c => by_cases h : c = b <;> simp [isB, evalsOf, h]
    | _ => simp [isB, evalsOf]

theorem evalsOf_runLog (b : Nat) (evs : List (Nat × Memo)) : evalsOf b (runLog b evs) = evs := by
  induction evs with
  | nil => simp [runLog, evalsOf]
  | cons p evs ih => simp only [runLog, evalsOf, List.map_cons, List.filterMap_cons, beq_self_eq_true, ite_true] at ih ⊢; rw [ih]

/-! ## Logs without runs of blocks -/

mutual
theorem tears_noB : ∀ (i : Inst), ∀ ev ∈ tears i, ∃ x nm, ev = .tear x nm
  | .nil => by simp [tears]
  | .seq a b => by
    intro ev h; simp only [tears, List.mem_append] at h; exact h.elim (tears_noB a ev) (tears_noB b ev)
  | .dom .. => by simp [tears]
  | .elem _ _ _ k => tears_noB k
  | .eff _ _ _ _ m => by
    intro ev h; simp only [tears] at h; split at h <;> simp at h; exact ⟨_, _, h⟩
  | .comp _ _ _ b => tears_noB b
  | .block _ _ _ _ _ s => tearsS_noB s
theorem tearsS_noB : ∀ (s : Slot), ∀ ev ∈ tearsS s, ∃ x nm, ev = .tear x nm
  | .nil => by simp [tearsS]
  | .cons _ _ _ c r => by
    intro ev h; simp only [tearsS, List.mem_append] at h; exact h.elim (tears_noB c ev) (tearsS_noB r ev)
end

mutual
theorem post_noB (σ : Store) : ∀ (i : Inst), ∀ ev ∈ (post σ i).2, (∃ x nm, ev = .tear x nm) ∨ ∃ x nm m, ev = .run x nm m
  | .nil => by simp [post]
  | .seq a b => by
    intro ev h; simp only [post, List.mem_append] at h; exact h.elim (post_noB σ a ev) (post_noB σ b ev)
  | .dom .. => by simp [post]
  | .elem _ _ _ k => post_noB σ k
  | .eff id p nm e m => by
    intro ev h
    cases p <;> cases m <;> simp only [post] at h
    · simp only [List.mem_singleton] at h; exact .inr ⟨_, _, _, h⟩
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact h.imp (fun h => ⟨_, _, h⟩) (fun h => ⟨_, _, _, h⟩)
      · simp at h
    · simp at h
    · simp at h
  | .comp _ _ _ b => post_noB σ b
  | .block _ _ _ _ _ s => postS_noB σ s
theorem postS_noB (σ : Store) : ∀ (s : Slot), ∀ ev ∈ (postS σ s).2, (∃ x nm, ev = .tear x nm) ∨ ∃ x nm m, ev = .run x nm m
  | .nil => by simp [postS]
  | .cons b k o c r => by
    intro ev h
    simp only [postS] at h
    split at h
    · exact postS_noB σ r ev h
    · simp only [List.mem_append] at h; exact h.elim (post_noB σ c ev) (postS_noB σ r ev)
end

mutual
theorem fin_noB (x : Nat) : ∀ (i : Inst), ∀ ev ∈ (fin x i).2, ∃ x nm, ev = .tear x nm
  | .nil => by simp [fin]
  | .seq a b => by
    intro ev h; simp only [fin, List.mem_append] at h; exact h.elim (fin_noB x a ev) (fin_noB x b ev)
  | .dom .. => by simp [fin]
  | .elem _ _ _ k => fin_noB x k
  | .eff .. => by simp [fin]
  | .comp _ _ _ b => fin_noB x b
  | .block _ _ _ _ _ s => finS_noB x s
theorem finS_noB (x : Nat) : ∀ (s : Slot), ∀ ev ∈ (finS x s).2, ∃ x nm, ev = .tear x nm
  | .nil => by simp [finS]
  | .cons b k o c r => by
    intro ev h
    simp only [finS] at h
    split at h <;> simp only [List.mem_append] at h
    · exact h.elim (tears_noB c ev) (finS_noB x r ev)
    · exact h.elim (fin_noB x c ev) (finS_noB x r ev)
end

theorem own_noB {b : Nat} {l : List Ev} (h : ∀ ev ∈ l, isB b ev = false) : own b l = [] := by
  unfold own; rw [List.filter_eq_nil_iff]; intro ev he; rw [h ev he]; simp

theorem own_post (σ : Store) (b : Nat) (i : Inst) : own b (post σ i).2 = [] :=
  own_noB fun ev he => by rcases post_noB σ i ev he with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem own_fin (x b : Nat) (i : Inst) : own b (fin x i).2 = [] :=
  own_noB fun ev he => by obtain ⟨_, _, rfl⟩ := fin_noB x i ev he; rfl

/-! ## The identities of a block are among those of the fragment -/

mutual
theorem blks_sub (all : Bool) : ∀ (i : Inst), ∀ R ∈ blks all i, (ids R.inst).Sublist (ids i)
  | .nil => by simp [blks]
  | .seq a b => by
    intro R h
    simp only [blks, ids, List.mem_append] at h ⊢
    exact h.elim (fun h => (blks_sub all a R h).trans (List.sublist_append_left _ _))
      (fun h => (blks_sub all b R h).trans (List.sublist_append_right _ _))
  | .dom .. => by simp [blks]
  | .elem _ _ _ k => fun R h => (blks_sub all k R h).cons _
  | .eff .. => by simp [blks]
  | .comp _ _ _ b => fun R h => (blks_sub all b R h).cons _
  | .block id s has frag ms slot => fun R h => by
    simp only [blks, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.Sublist.refl _
    · exact (blksS_sub all slot R h).cons _
theorem blksS_sub (all : Bool) : ∀ (s : Slot), ∀ R ∈ blksS all s, (ids R.inst).Sublist (idsS s)
  | .nil => by simp [blksS]
  | .cons b k o c r => fun R h => by
    simp only [blksS, idsS, List.mem_append] at h ⊢
    refine List.Sublist.cons _ (h.elim (fun h => ?_) (fun h => (blksS_sub all r R h).trans (List.sublist_append_right _ _)))
    split at h
    · exact (blks_sub all c R h).trans (List.sublist_append_left _ _)
    · simp at h
end

theorem blks_nodup {all : Bool} {i : Inst} (h : (ids i).Nodup) {R : Rec} (hR : R ∈ blks all i) :
    R.id ∉ idsS R.slot ∧ (idsS R.slot).Nodup := by
  have := h.sublist (blks_sub all i R hR)
  simpa [Rec.inst, ids] using this

/-! ## The invariant -/

/-- What holds for each block of a state with the signals `σ` and the history `h`. -/
structure RecOk (σ : Store) (h : List Ev) (R : Rec) : Prop where
  ms : MsOk σ R.s.tests R.ms
  short : Short R.s R.ms
  hist : ∀ j, lastE (evalsOf R.id h) j = R.ms[j]?.join
  slot : SlotOk R

/-- What holds in every state that the machine reaches. -/
structure Inv (W : World) : Prop where
  nd : (ids W.i).Nodup
  lt : ∀ x ∈ ids W.i, x < W.n
  hlt : ∀ ev ∈ W.hist, ev.id < W.n
  mems : ∀ p ∈ mems W.i, MemoOk W.σ p.1 p.2
  blks : ∀ R ∈ blks true W.i, RecOk W.σ W.hist R

/-- After a run a block is in order, and what it keeps is its history. -/
theorem Ran.ok {σ : Store} {p : Nat → Bool} {s : Src} {b : Nat} {ms0 ms : List (Option Memo)} {l h : List Ev}
    (r : Ran σ p s b ms0 ms l) (h0 : MsOk σ s.tests ms0) (h1 : Short s ms0)
    (h2 : ∀ j, lastE (evalsOf b h) j = ms0[j]?.join) :
    MsOk σ s.tests ms ∧ Short s ms ∧ ∀ j, lastE (evalsOf b (h ++ l)) j = ms[j]?.join := by
  obtain ⟨r, rfl, e⟩ := r
  refine ⟨run_msOk h0, run_short h0 h1, fun j => ?_⟩
  rw [run_last h0 h1, evalsOf_append, lastE_append, h2 j, ← evalsOf_own b l, e, evalsOf_runLog]

theorem MsOk.le {σ σ' : Store} {ts : List Test} {ms : List (Option Memo)} (h : MsOk σ ts ms) (l : Le σ σ') : MsOk σ' ts ms :=
  fun i t m hi hm => (h i t m hi hm).le l

theorem Inv.signals {W : World} (h : Inv W) {σ' : Store} (l : Le W.σ σ') : Inv { W with σ := σ' } :=
  ⟨h.nd, h.lt, h.hlt, fun p hp => (h.mems p hp).le l,
    fun R hR => ⟨(h.blks R hR).ms.le l, (h.blks R hR).short, (h.blks R hR).hist, (h.blks R hR).slot⟩⟩

/-- An operation on the tree `i` with the log `l` that keeps the blocks. -/
theorem lastE_new {b n : Nat} {h : List Ev} (hl : ∀ ev ∈ h, ev.id < n) (hb : n ≤ b) (j : Nat) :
    lastE (evalsOf b h) j = (none : Option Memo) := by
  rw [← evalsOf_own, own_nil fun ev he => by have := hl ev he; omega]; rfl

/-- The invariant after the user effects, from what holds before them. -/
theorem inv_post {i : Inst} {σ : Store} {n : Nat} {l : List Ev} (h : Inv ⟨i, σ, n, l⟩) :
    Inv ⟨(post σ i).1, σ, n, l ++ (post σ i).2⟩ := by
  have hp := post_ids σ i
  refine ⟨by show (ids (post σ i).1).Nodup; rw [hp.1]; exact h.nd, ?_, ?_, ?_, ?_⟩
  · intro x hx; dsimp only at hx; rw [hp.1] at hx; exact h.lt x hx
  · intro ev he; exact (List.mem_append.1 he).elim (h.hlt ev) (fun he => h.lt _ (hp.2 ev he))
  · intro p hm
    rcases post_mems σ i p hm with hm | hm
    · exact h.mems p hm
    · rw [hm]; exact run_ok σ _
  · intro R' hR'
    obtain ⟨R, hR, e⟩ := post_origin σ i R' hR'
    have hk := h.blks R hR
    have he : ∀ b, evalsOf b (l ++ (post σ i).2) = evalsOf b l := fun b => by
      rw [evalsOf_append, ← evalsOf_own b (post σ i).2, own_post]; simp [evalsOf]
    rcases e with rfl | e
    · exact ⟨hk.ms, hk.short, fun j => by rw [he]; exact hk.hist j, hk.slot⟩
    · have e' : R' = ⟨R.id, R.s, R.has, R.frag, R.ms, (postS σ R.slot).1⟩ := Rec.inst_inj e
      have a : R'.id = R.id := by rw [e']
      have b : R'.s = R.s := by rw [e']
      have c : R'.ms = R.ms := by rw [e']
      exact ⟨by rw [b, c]; exact hk.ms, by rw [b, c]; exact hk.short,
        fun j => by rw [he, a, c]; exact hk.hist j, hk.slot.post σ e⟩

theorem inv_mount (t : Tpl) (σ : Store) : Inv ⟨(mount σ t 0).i, σ, (mount σ t 0).n, (mount σ t 0).log⟩ := by
  have h := mount_ids σ t 0
  refine ⟨h.nd, fun x hx => (h.mem x hx).2, fun ev he => (h.log ev he).2, fun p hp => ?_, fun R hR => ?_⟩
  · rw [mount_mems σ t 0 p hp]; exact run_ok σ _
  · have := (mount_blks σ true (fun _ => false) t 0 R hR).ok (h := []) (msOk_nil σ _) (Short.nil _) (fun j => by simp [evalsOf, lastE])
    exact ⟨this.1, this.2.1, this.2.2, mount_slotOk σ true t 0 R hR⟩

theorem inv_boot (t : Tpl) (σ : Store) : Inv (boot t σ) := inv_post (inv_mount t σ)

/-- The invariant after a traversal. -/
theorem inv_trav {W : World} (h : Inv W) (pol : Nat → Nat → Bool) :
    Inv ⟨(W.trav pol).i, W.σ, (W.trav pol).n, W.hist ++ (W.trav pol).log⟩ := by
  have hu := upd_ids W.σ pol W.i W.n h.nd h.lt
  refine ⟨hu.nd, fun x hx => ?_, fun ev he => ?_, fun p hp => ?_, fun R' hR' => ?_⟩
  · rcases hu.mem x hx with hx | hx
    · exact Nat.lt_of_lt_of_le (h.lt x hx) hu.le
    · exact hx.2
  · rcases List.mem_append.1 he with he | he
    · exact Nat.lt_of_lt_of_le (h.hlt ev he) hu.le
    · rcases hu.log ev he with hx | hx
      · exact Nat.lt_of_lt_of_le (h.lt _ hx) hu.le
      · exact hx.2
  · rcases upd_mems W.σ pol W.i W.n p hp with hp | hp
    · exact h.mems p hp
    · rw [hp]; exact run_ok W.σ _
  · have hs : SlotOk R' := by
      rcases upd_origin W.σ pol W.i W.n R' hR' with hR | ⟨R, hR, n0, hn0, e⟩ | ⟨t, n0, hR⟩
      · exact (h.blks R' hR).slot
      · refine (h.blks R hR).slot.upd W.σ pol (blks_nodup h.nd hR).2 (fun x hx => ?_) e
        have := h.lt x (blks_ids true W.i R hR x (by simp only [Rec.inst, ids]; exact List.mem_cons_of_mem _ hx))
        omega
      · exact mount_slotOk W.σ true t n0 R' hR
    rcases upd_blks W.σ pol W.i W.n h.nd h.lt R' hR' with ⟨R, hR, a, b, c, e⟩ | ⟨R, hR, a, b, _, r⟩ | ⟨a, r⟩
    · have hk := h.blks R hR
      refine ⟨by rw [← b, ← c]; exact hk.ms, by rw [← b, ← c]; exact hk.short, fun j => ?_, hs⟩
      dsimp only
      rw [evalsOf_append, lastE_append, ← evalsOf_own R'.id (W.trav pol).log]
      unfold World.trav
      rw [e, ← a, ← c, hk.hist j]; rfl
    · have hk := h.blks R hR
      have := r.ok (h := W.hist) (by rw [← b]; exact hk.ms) (by rw [← b]; exact hk.short) (by rw [← a]; exact hk.hist)
      exact ⟨this.1, this.2.1, this.2.2, hs⟩
    · have := r.ok (h := W.hist) (msOk_nil W.σ _) (Short.nil _) (fun j => by rw [lastE_new h.hlt a]; simp)
      exact ⟨this.1, this.2.1, this.2.2, hs⟩

theorem inv_step {W : World} (h : Inv W) (op : Op) : Inv (W.step op) := by
  cases op with
  | set l s v => exact h.signals (W.σ.set_le l s v)
  | derive l s e => exact h.signals (W.σ.set_le l s _)
  | flush pol =>
    have := inv_post (inv_trav h pol)
    simpa [World.step, World.flushLog, List.append_assoc] using this
  | finish x =>
    have hf := fin_ids x W.i
    refine ⟨h.nd.sublist hf.1, fun y hy => h.lt y (hf.1.subset hy), ?_, fun p hp => h.mems p (fin_mems x W.i p hp), ?_⟩
    · intro ev he; exact (List.mem_append.1 he).elim (h.hlt ev) (fun he => h.lt _ (hf.2 ev he))
    · intro R' hR'
      obtain ⟨R, hR, e⟩ := fin_origin x W.i R' hR'
      have hk := h.blks R hR
      have e' : R' = ⟨R.id, R.s, R.has, R.frag, R.ms, (finS x R.slot).1⟩ := Rec.inst_inj e
      have a : R'.id = R.id := by rw [e']
      have b : R'.s = R.s := by rw [e']
      have c : R'.ms = R.ms := by rw [e']
      refine ⟨by rw [b, c]; exact hk.ms, by rw [b, c]; exact hk.short, fun j => ?_, hk.slot.fin e⟩
      show lastE (evalsOf R'.id (W.hist ++ (fin x W.i).2)) j = _
      rw [evalsOf_append, ← evalsOf_own R'.id (fin x W.i).2, own_fin, a, c]
      simpa [evalsOf] using hk.hist j

/-- **The invariant holds in every state that the machine reaches.** -/
theorem reach_inv {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) : Inv W := by
  obtain ⟨ops, rfl⟩ := h
  have : ∀ (ops : List Op) (W : World), Inv W → Inv (ops.foldl World.step W) := by
    intro ops
    induction ops with
    | nil => exact fun _ h => h
    | cons op ops ih => exact fun W h => ih _ (inv_step h op)
  exact this ops _ (inv_boot t σ)

end SvelteRender.Pkg09ControlFlow07
