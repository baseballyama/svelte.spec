/-
  Annex D.1, package 07-reactivity-11: the teardown views are what the history says.

  `Good11` relates a state of `Core` to its history: the views with versions, saved, inherited, pruned
  and changed as sec-flushbatch, sec-processbatch, sec-recordpreviousvalue and sec-teardownwrite say,
  are the entries of `tr`, which has the batch of each undone write instead of versions; and every read
  that a teardown made returned the value of its signal for the values `Tr.seen` of the sources.
  `run_good` proves it for every state that programs reach.

  Clause references: sec-teardownvalue, sec-flushbatch, sec-processbatch, sec-recordpreviousvalue,
  sec-teardownwrite, sec-newversion.
-/
import SvelteReactivity.Pkg07Reactivity11

namespace SvelteReactivity.Pkg07Reactivity11

open SvelteReactivity
open SvelteReactivity.Pkg07Reactivity02 (Known tdValue tdValue_eq set_known init_known)
open SvelteReactivity.Pkg05DerivedEffects06 (valueOf valueOf_view)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- The values of the entries of a stack of views. -/
def vals2 (l : List (Nat × View V)) : List (Nat × (Nat → Option V)) :=
  l.map (fun p => (p.1, fun i => (p.2 i).map (·.1)))

/-- The values of the entries that a history gives. -/
def valsT (l : List (Nat × (Nat → Option (Nat × V)))) : List (Nat × (Nat → Option V)) :=
  l.map (fun p => (p.1, fun i => (p.2 i).map (·.2)))

/-- The views, CurrentBatch and [[Previous]] of a state are those of the history `t`. The last two
  clauses say when an entry of TeardownView and one of [[Previous]] of CurrentBatch have the same
  version, which is what step 12 of ProcessBatch (sec-processbatch) asks. -/
structure Rel (c : Core V) (t : Tr V) : Prop where
  now : c.src.val = t.now
  cur : c.cur = t.cur
  nb : c.nb = t.nb
  curLt : ∀ b, t.cur = some b → b < t.nb
  wrsLt : ∀ b i, t.wrs b i = true → b < t.nb
  tagLt : ∀ p ∈ t.ents, ∀ i b v, p.2 i = some (b, v) → b < t.nb
  prevNone : t.cur = none → ∀ i, c.prev i = none
  prevSome : ∀ b, t.cur = some b → ∀ i, (c.prev i).map (·.1) = if t.wrs b i then some (t.sts b i) else none
  ents : vals2 c.fl = valsT t.ents
  same : ∀ b, t.cur = some b → ∀ i p e, c.top i = some p → c.prev i = some e → p = e
  tag : ∀ b, t.cur = some b → ∀ i b' v, t.hd i = some (b', v) → (b' = b ↔ (c.prev i).isSome)

theorem Rel.hd {c : Core V} {t : Tr V} (h : Rel c t) (i : Nat) :
    (c.top i).map (·.1) = (t.hd i).map (·.2) := by
  have := h.ents
  unfold Core.top Tr.hd
  cases hc : c.fl with
  | nil =>
    cases ht : t.ents with
    | nil => rfl
    | cons q m => rw [hc, ht] at this; cases this
  | cons p l =>
    cases ht : t.ents with
    | nil => rw [hc, ht] at this; cases this
    | cons q m =>
      rw [hc, ht] at this
      simp only [vals2, valsT, List.map_cons, List.cons.injEq, Prod.mk.injEq] at this
      exact congrFun this.1.2 i

/-- The batches of undone writes exist. -/
theorem Rel.hdLt {c : Core V} {t : Tr V} (h : Rel c t) {i b : Nat} {v : V} (he : t.hd i = some (b, v)) :
    b < t.nb := by
  unfold Tr.hd at he
  cases hents : t.ents with
  | nil => rw [hents] at he; cases he
  | cons p l => rw [hents] at he; exact h.tagLt p (by rw [hents]; exact List.mem_cons_self ..) i b v he

/-- The two stacks have the same length and process the same batches. -/
theorem Rel.shape {c : Core V} {t : Tr V} (h : Rel c t) :
    (c.fl = [] ∧ t.ents = []) ∨ ∃ b w l e m, c.fl = (b, w) :: l ∧ t.ents = (b, e) :: m ∧
      (∀ i, (w i).map (·.1) = (e i).map (·.2)) ∧ vals2 l = valsT m := by
  have := h.ents
  cases hc : c.fl with
  | nil =>
    cases ht : t.ents with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons q m => rw [hc, ht] at this; cases this
  | cons p l =>
    cases ht : t.ents with
    | nil => rw [hc, ht] at this; cases this
    | cons q m =>
      rw [hc, ht] at this
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only [vals2, valsT, List.map_cons, List.cons.injEq, Prod.mk.injEq] at this
      obtain ⟨⟨rfl, h1⟩, h2⟩ := this
      exact Or.inr ⟨p1, p2, l, q2, m, rfl, rfl, fun i => congrFun h1 i, h2⟩

theorem vals2_out (i : Nat) (l : List (Nat × View V)) (m : List (Nat × (Nat → Option (Nat × V))))
    (h : vals2 l = valsT m) : vals2 (out i l) = valsT (m.map (fun p => (p.1, fset p.2 i none))) := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons q m => cases h
  | cons p l ih => cases m with
    | nil => cases h
    | cons q m =>
      simp only [vals2, valsT, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      have := ih m h.2
      simp only [vals2, valsT, out, List.map_cons, List.cons.injEq, Prod.mk.injEq] at this ⊢
      refine ⟨⟨h.1.1, ?_⟩, this⟩
      funext j
      simp only [fset_apply]
      split
      · rfl
      · exact congrFun h.1.2 j

section
variable (g : Graph V)

/-- The invariant of a state with the history that it has recorded. -/
structure Good11 (vals : Nat → V) (c : Core V) : Prop where
  rel : Rel c (tr vals c.log)
  valid : Valid vals c.log
  known0 : Known g (base g c (fun _ => none))
  known : ∀ p ∈ c.fl, Known g (base g c p.2)
  reads : ∀ A s v B, c.log = A ++ .rd s v :: B → v = valueOf g (tr vals A).seen s

variable {g} {vals : Nat → V}

theorem reads_snoc {A : List (Ev V)} {e : Ev V}
    (h : ∀ A' s v B, A = A' ++ .rd s v :: B → v = valueOf g (tr vals A').seen s)
    (he : ∀ s v, e = .rd s v → v = valueOf g (tr vals A).seen s) :
    ∀ A' s v B, A ++ [e] = A' ++ .rd s v :: B → v = valueOf g (tr vals A').seen s := by
  intro A' s v B hs
  rcases snoc_split hs with ⟨_, h1, rfl⟩ | ⟨B', _, h2⟩
  · exact he s v h1.symm
  · exact h A' s v B' h2

theorem known_top {c : Core V} (h0 : Known g (base g c (fun _ => none))) (h : ∀ p ∈ c.fl, Known g (base g c p.2)) :
    Known g (base g c c.top) := by
  unfold Core.top
  cases hf : c.fl with
  | nil => exact h0
  | cons p l => exact h p (by rw [hf]; exact List.mem_cons_self ..)

theorem viewSrc_base {c : Core V} {t : Tr V} (h : Rel c t) (i : Nat) : viewSrc (base g c c.top) i = t.seen i := by
  have hh := h.hd i
  unfold viewSrc Tr.seen base
  simp only [Bool.not_eq_eq_eq_not, Bool.not_false]
  rcases h.shape with ⟨h1, h2⟩ | ⟨b, w, l, e, m, h1, h2, _, _⟩
  · have : t.hd i = none := by unfold Tr.hd; rw [h2]
    rw [this, h1]; simp [h.now]
  · rw [h1]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases hc : c.top i with
    | none =>
      rw [hc] at hh
      cases ht : t.hd i with
      | none => simp [h.now]
      | some x => rw [ht] at hh; cases hh
    | some x =>
      rw [hc] at hh
      cases ht : t.hd i with
      | none => rw [ht] at hh; cases hh
      | some y => rw [ht] at hh; simpa using hh

variable (hgr : g.Acyclic) (hrm : g.Std)

include hgr hrm in
theorem read_good (s : Sig) {c : Core V} (h : Good11 g vals c) : Good11 g vals (c.read g s).1 := by
  have hv : (tdValue g (base g c c.top) s).1 = valueOf g (tr vals c.log).seen s := by
    rw [tdValue_eq g hgr hrm (known_top h.known0 h.known)]
    exact valueOf_view g _ _ (viewSrc_base h.rel) s
  refine ⟨?_, h.valid.snoc trivial, h.known0, h.known, reads_snoc h.reads (fun s' v' e => ?_)⟩
  · show Rel _ (tr vals (c.log ++ [_]))
    rw [tr_snoc]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h.rel
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  · cases e; exact hv

theorem ensure_good {c : Core V} (h : Good11 g vals c) : Good11 g vals c.ensure := by
  unfold Core.ensure
  cases hc : c.cur with
  | some b => exact h
  | none =>
    have hr := h.rel
    have hcur : (tr vals c.log).cur = none := by rw [← hr.cur, hc]
    refine ⟨?_, h.valid.snoc ⟨hcur, hr.nb⟩, ?_, fun p hp => ?_,
      reads_snoc h.reads (fun s v e => by cases e)⟩
    · show Rel _ (tr vals (c.log ++ [_]))
      rw [tr_snoc]
      have hw : ∀ i, (tr vals c.log).wrs c.nb i = false := by
        intro i
        cases hw : (tr vals c.log).wrs c.nb i with
        | false => rfl
        | true => have := hr.wrsLt _ _ hw; rw [hr.nb] at this; exact absurd this (Nat.lt_irrefl _)
      refine ⟨hr.now, rfl, rfl, fun b hb => ?_, fun b i hb => ?_, fun p hp i b v hb => ?_, fun he => (by cases he),
        fun b hb i => ?_, hr.ents, fun b hb i p e _ he => (by cases he), fun b hb i b' v he => ?_⟩
      · cases hb; exact Nat.lt_succ_self _
      · have := hr.wrsLt b i hb; rw [← hr.nb] at this; exact Nat.lt_succ_of_lt this
      · have := hr.tagLt p hp i b v hb; rw [← hr.nb] at this; exact Nat.lt_succ_of_lt this
      · cases hb
        show none = _
        simp [Tr.step, hw]
      · cases hb
        have he : (tr vals c.log).hd i = some (b', v) := he
        have : b' < c.nb := by
          rw [hr.nb]; exact hr.hdLt he
        simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
        omega
    · exact h.known0.of g rfl (fun _ _ he => by cases he) (fun _ _ he => Or.inr he) rfl
    · exact (h.known p hp).of g rfl (fun _ _ he => by cases he) (fun _ _ he => Or.inr he) rfl

/-! ### Writes -/

theorem ensure_cur (c : Core V) : ∃ b, c.ensure.cur = some b := by
  unfold Core.ensure
  cases hc : c.cur with
  | some b => exact ⟨b, hc⟩
  | none => exact ⟨_, rfl⟩

theorem ensure_val (c : Core V) : c.ensure.src = c.src := by
  unfold Core.ensure
  cases c.cur <;> rfl

theorem store_fields {c : Core V} {i : Nat} {v : V} (h : ¬ g.srcEquals i v (c.src.val i) = true) :
    (c.store g i v).src.val = fset c.src.val i v ∧
    ∀ j, (c.store g i v).prev j = if c.prev i = none ∧ j = i then some (c.src.val i, c.src.ver i) else c.prev j := by
  have := TView.set_fields g (base g c (fun _ => none)) i v h
  refine ⟨this.1, fun j => ?_⟩
  have h2 : (c.store g i v).prev = recPrev (base g c (fun _ => none)) i := this.2.1
  rw [h2, TView.recPrev_apply]; rfl

/-- Set keeps the invariant of the versions, for each of the views, also for the view in which the
  entry of the source is the one of [[Previous]]. -/
theorem store_known {c : Core V} {t : View V} (i : Nat) (v : V) (h : ¬ g.srcEquals i v (c.src.val i) = true)
    (hk : Known g (base g c t)) (l : List (Nat × View V)) (log : List (Ev V)) (t' : View V)
    (ht : ∀ j e, t' j = some e → t j = some e ∨ (c.store g i v).prev j = some e) :
    Known g (base g { c.store g i v with fl := l, log := log } t') := by
  have h1 : Known g { base g c t with flushing := false } :=
    hk.of g rfl (fun _ _ he => Or.inl he) (fun _ _ he => Or.inr he) rfl
  have h2 := set_known g h1 i v
  have f1 := TView.set_fields g { base g c t with flushing := false } i v h
  have ne1 := set_ne g { base g c t with flushing := false } i v h
  have ne2 := set_ne g (base g c (fun _ => none)) i v h
  refine h2.of g ?_ (fun j e he => Or.inl ?_) (fun j e he => ?_) ?_
  · rw [ne1]; show (SvelteReactivity.set g (base g c (fun _ => none)) i v).src = _; rw [ne2]; rfl
  · rw [f1.2.1]
    have he : (c.store g i v).prev j = some e := he
    have h3 : (c.store g i v).prev = recPrev (base g c (fun _ => none)) i :=
      (TView.set_fields g (base g c (fun _ => none)) i v h).2.1
    rw [h3] at he; exact he
  · rw [f1.2.1, f1.2.2.1]
    have he : t' j = some e := he
    rcases ht j e he with he | he
    · exact Or.inr he
    · have h3 : (c.store g i v).prev = recPrev (base g c (fun _ => none)) i :=
        (TView.set_fields g (base g c (fun _ => none)) i v h).2.1
      rw [h3] at he; exact Or.inl he
  · rw [ne1]; show (SvelteReactivity.set g (base g c (fun _ => none)) i v).ds = _; rw [ne2]; rfl

theorem mark2_iff (f : Nat → Nat → Bool) (b i b' j : Nat) :
    mark2 f b i b' j = true ↔ (b' = b ∧ j = i) ∨ f b' j = true := by
  simp [mark2]

/-- [[Previous]] after a changing write, in terms of the history. -/
theorem prev_write {c : Core V} {t : Tr V} (h : Rel c t) {b i : Nat} (hb : t.cur = some b) (v : V)
    (hne : ¬ g.srcEquals i v (c.src.val i) = true) (hst : ∀ j, t.wrs b j = false → t.sts b j = t.now j) (j : Nat) :
    ((c.store g i v).prev j).map (·.1) = if mark2 t.wrs b i b j then some (t.sts b j) else none := by
  rw [(store_fields hne).2 j]
  have hp := h.prevSome b hb
  by_cases hj : j = i
  · subst hj
    have hm : mark2 t.wrs b j b j = true := (mark2_iff ..).mpr (Or.inl ⟨rfl, rfl⟩)
    rw [hm]
    cases hc : c.prev j with
    | none =>
      have := hp j
      rw [hc] at this
      have hw : t.wrs b j = false := by
        cases hw : t.wrs b j with
        | false => rfl
        | true => rw [hw] at this; cases this
      simp [hst j hw, h.now]
    | some e =>
      have := hp j
      rw [hc] at this
      simp only [Option.map_some] at this
      split at this
      · simpa using this
      · cases this
  · have hm : mark2 t.wrs b i b j = t.wrs b j := by simp [mark2, hj]
    rw [hm]; simp only [hj, and_false, ↓reduceIte]; exact hp j

/-- A batch that has no write to a source started when the source had its present value. -/
theorem sts_now {vals : Nat → V} (A : List (Ev V)) : Valid vals A → ∀ b, (tr vals A).cur = some b →
    ∀ j, (tr vals A).wrs b j = false → (tr vals A).sts b j = (tr vals A).now j := by
  induction A using snocInd with
  | h0 => intro _ b h; cases h
  | h1 A e ih =>
    intro hv b hb j hw
    have he := hv A e [] rfl
    have ih := ih hv.prefix
    rw [tr_snoc] at hb hw ⊢
    have hm : ∀ x i, mark2 (tr vals A).wrs x i b j = false → (tr vals A).wrs b j = false ∧ (b = x → j ≠ i) := by
      intro x i h
      constructor
      · cases h' : (tr vals A).wrs b j with
        | false => rfl
        | true => rw [(mark2_iff ..).mpr (Or.inr h')] at h; cases h
      · rintro rfl rfl; rw [(mark2_iff ..).mpr (Or.inl ⟨rfl, rfl⟩)] at h; cases h
    cases e with
    | rd s v => exact ih b hb j hw
    | tw x i w =>
      cases x with
      | none =>
        have he : w = (tr vals A).now i := he
        show _ = fset _ i w j
        by_cases hj : j = i
        · subst hj; rw [fset_same, he]; exact ih b hb j hw
        · rw [fset_ne _ _ hj]; exact ih b hb j hw
      | some x =>
        have he : (tr vals A).cur = some x := he
        have hb : (tr vals A).cur = some b := hb
        obtain ⟨h1, h2⟩ := hm x i hw
        show _ = fset _ i w j
        rw [fset_ne _ _ (h2 (by rw [he] at hb; cases hb; rfl))]; exact ih b hb j h1
    | uw x i w =>
      have he : (tr vals A).cur = some x := he
      have hb : (tr vals A).cur = some b := hb
      obtain ⟨h1, h2⟩ := hm x i hw
      show _ = fset _ i w j
      rw [fset_ne _ _ (h2 (by rw [he] at hb; cases hb; rfl))]; exact ih b hb j h1
    | batch x =>
      have hb : some x = some b := hb
      obtain rfl : x = b := by injection hb
      show fset (tr vals A).sts x (tr vals A).now x j = (tr vals A).now j
      rw [fset_same]
    | drop => cases hb
    | openF x => exact ih b hb j hw
    | next x => exact ih b hb j hw
    | closeF => cases hb

theorem write_good (i : Nat) (v : V) {c0 : Core V} (h0 : Good11 g vals c0) : Good11 g vals (c0.write g i v) := by
  unfold Core.write
  split
  · exact h0
  · rename_i hne
    have h := ensure_good h0
    obtain ⟨b, hb⟩ := ensure_cur c0
    rw [← ensure_val c0] at hne
    generalize c0.ensure = c at h hb hne
    have hr := h.rel
    have hbt : (tr vals c.log).cur = some b := by rw [← hr.cur]; exact hb
    have hP := prev_write hr hbt v hne (sts_now c.log h.valid b hbt)
    have hS := store_fields (g := g) hne
    have hcur : (c.store g i v).cur.getD 0 = b := by show c.cur.getD 0 = b; rw [hb]; rfl
    dsimp only
    rw [hcur]
    have hfl : (c.store g i v).fl = c.fl := rfl
    have hlog : (c.store g i v).log = c.log := rfl
    rw [hfl, hlog]
    -- the entry of [[Previous]] for the source
    have hpi : ((c.store g i v).prev i).map (·.1) = some ((tr vals c.log).sts b i) := by
      have := hP i
      rwa [(mark2_iff ..).mpr (Or.inl ⟨rfl, rfl⟩)] at this
    refine ⟨?_, h.valid.snoc hbt, ?_, fun p hp => ?_, reads_snoc h.reads (fun s v e => by cases e)⟩
    · show Rel _ (tr vals (c.log ++ [_]))
      rw [tr_snoc]
      have hold : ∀ j, j ≠ i → (c.store g i v).prev j = c.prev j := by
        intro j hj; rw [hS.2 j]; simp [hj]
      refine ⟨?_, hr.cur, hr.nb, hr.curLt, fun b' j hw => ?_, fun p hp j b' v' he => ?_, fun he => ?_,
        fun b' hb' j => ?_, ?_, fun b' hb' j p e hp he => ?_, fun b' hb' j b'' v' he => ?_⟩
      · show (c.store g i v).src.val = fset _ i v
        rw [hS.1, hr.now]
      · rcases (mark2_iff ..).mp hw with ⟨rfl, _⟩ | hw
        · exact hr.curLt _ hbt
        · exact hr.wrsLt _ _ hw
      · show b' < (tr vals c.log).nb
        unfold Tr.step at hp
        dsimp only at hp
        split at hp
        · cases hp
        · rename_i q e l hents
          rcases List.mem_cons.mp hp with rfl | hp
          · dsimp only at he
            by_cases hj : j = i
            · subst hj; rw [fset_same] at he; cases he; exact hr.curLt _ hbt
            · rw [fset_ne _ _ hj] at he
              exact hr.tagLt _ (by rw [hents]; exact List.mem_cons_self ..) j b' v' he
          · exact hr.tagLt _ (by rw [hents]; exact List.mem_cons_of_mem _ hp) j b' v' he
      · have he : (tr vals c.log).cur = none := he
        rw [hbt] at he; cases he
      · have hb' : (tr vals c.log).cur = some b' := hb'
        rw [hbt] at hb'; cases hb'
        exact hP j
      · unfold Tr.step
        dsimp only
        rcases hr.shape with ⟨h1, h2⟩ | ⟨p, w, l, e, m, h1, h2, h3, h4⟩
        · rw [h1, h2]; rfl
        · rw [h1, h2]
          simp only [vals2, valsT, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
          refine ⟨?_, h4⟩
          funext j
          by_cases hj : j = i
          · subst hj; simp only [fset_same]; exact hpi
          · simp only [fset_ne _ _ hj]; exact h3 j
      · have hb' : (tr vals c.log).cur = some b' := hb'
        have he : (c.store g i v).prev j = some e := he
        unfold Core.top at hp
        rcases hr.shape with ⟨h1, h2⟩ | ⟨q, w, l, e', m, h1, h2, h3, h4⟩
        · rw [h1] at hp; cases hp
        · rw [h1] at hp
          have hp : fset w i ((c.store g i v).prev i) j = some p := hp
          by_cases hj : j = i
          · subst hj; rw [fset_same, he] at hp; cases hp; rfl
          · rw [fset_ne _ _ hj] at hp
            rw [hold j hj] at he
            exact hr.same b' hb' j p e (by unfold Core.top; rw [h1]; exact hp) he
      · have hb' : (tr vals c.log).cur = some b' := hb'
        obtain rfl : b = b' := Option.some.inj (hbt.symm.trans hb')
        show _ ↔ ((c.store g i v).prev j).isSome
        unfold Tr.hd Tr.step at he
        dsimp only at he
        rcases hr.shape with ⟨h1, h2⟩ | ⟨q, w, l, e', m, h1, h2, h3, h4⟩
        · rw [h2] at he; cases he
        · rw [h2] at he
          dsimp only at he
          by_cases hj : j = i
          · subst hj; rw [fset_same] at he; cases he
            refine ⟨fun _ => ?_, fun _ => rfl⟩
            cases hx : (c.store g j v).prev j with
            | none => rw [hx] at hpi; cases hpi
            | some _ => rfl
          · rw [fset_ne _ _ hj] at he
            rw [hold j hj]
            exact hr.tag b hbt j b'' v' (by unfold Tr.hd; rw [h2]; exact he)
    · exact store_known i v hne h.known0 _ _ _ (fun j e he => by cases he)
    · split at hp
      · cases hp
      · rename_i q w l hfl
        rcases List.mem_cons.mp hp with rfl | hp
        · refine store_known i v hne (h.known (q, w) (by rw [hfl]; exact List.mem_cons_self ..)) _ _ _
            (fun j e he => ?_)
          dsimp only at he
          by_cases hj : j = i
          · subst hj; rw [fset_same] at he; exact Or.inr he
          · rw [fset_ne _ _ hj] at he; exact Or.inl he
        · exact store_known i v hne (h.known p (by rw [hfl]; exact List.mem_cons_of_mem _ hp)) _ _ _
            (fun j e he => Or.inl he)

/-- TeardownWrite in a state whose [[Previous]] is as `Rel` says for the history with the write. -/
theorem out_rel {c c' : Core V} {t t' : Tr V} (i : Nat) (hr : Rel c t) (hfl : c'.fl = out i c.fl)
    (hents : t'.ents = t.ents.map (fun p => (p.1, fset p.2 i none))) (hnow : c'.src.val = t'.now)
    (hcur : c'.cur = c.cur) (hcur' : t'.cur = t.cur) (hnb : c'.nb = c.nb) (hnb' : t'.nb = t.nb)
    (hw : ∀ b j, t'.wrs b j = true → b < t.nb)
    (hpn : t.cur = none → ∀ j, c'.prev j = none)
    (hps : ∀ b, t.cur = some b → ∀ j, (c'.prev j).map (·.1) = if t'.wrs b j then some (t'.sts b j) else none)
    (hold : ∀ j, j ≠ i → c'.prev j = c.prev j) : Rel c' t' := by
  refine ⟨hnow, by rw [hcur, hcur', hr.cur], by rw [hnb, hnb', hr.nb], fun b hb => ?_, fun b j h => ?_,
    fun p hp j b v he => ?_, fun he => ?_, fun b hb => ?_, ?_, fun b hb j p e hp he => ?_,
    fun b hb j b' v he => ?_⟩
  · rw [hcur'] at hb; rw [hnb']; exact hr.curLt b hb
  · rw [hnb']; exact hw b j h
  · rw [hents] at hp; rw [hnb']
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    dsimp only at he
    by_cases hj : j = i
    · subst hj; rw [fset_same] at he; cases he
    · rw [fset_ne _ _ hj] at he; exact hr.tagLt q hq j b v he
  · rw [hcur'] at he; exact hpn he
  · rw [hcur'] at hb; exact hps b hb
  · rw [hfl, hents]; exact vals2_out i _ _ hr.ents
  · rw [hcur'] at hb
    unfold Core.top at hp
    rw [hfl] at hp
    rcases hr.shape with ⟨h1, h2⟩ | ⟨q, w, l, e', m, h1, h2, h3, h4⟩
    · rw [h1] at hp; cases hp
    · rw [h1] at hp
      have hp : fset w i none j = some p := hp
      by_cases hj : j = i
      · subst hj; rw [fset_same] at hp; cases hp
      · rw [fset_ne _ _ hj] at hp
        rw [hold j hj] at he
        exact hr.same b hb j p e (by unfold Core.top; rw [h1]; exact hp) he
  · rw [hcur'] at hb
    unfold Tr.hd at he
    rw [hents] at he
    rcases hr.shape with ⟨h1, h2⟩ | ⟨q, w, l, e', m, h1, h2, h3, h4⟩
    · rw [h2] at he; cases he
    · rw [h2] at he
      have he : fset e' i none j = some (b', v) := he
      by_cases hj : j = i
      · subst hj; rw [fset_same] at he; cases he
      · rw [fset_ne _ _ hj] at he
        rw [hold j hj]
        exact hr.tag b hb j b' v (by unfold Tr.hd; rw [h2]; exact he)

theorem fset_self {α : Type} (f : Nat → α) (i : Nat) : fset f i (f i) = f := by
  funext j; by_cases hj : j = i
  · subst hj; exact fset_same ..
  · exact fset_ne _ _ hj

theorem tdWrite_good (i : Nat) (v : V) {c0 : Core V} (h0 : Good11 g vals c0) : Good11 g vals (c0.tdWrite g i v) := by
  have hout : ∀ {l : List (Nat × View V)} {p : Nat × View V}, p ∈ out i l →
      ∃ q ∈ l, ∀ j e, p.2 j = some e → q.2 j = some e := by
    intro l p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    refine ⟨q, hq, fun j e he => ?_⟩
    dsimp only at he
    by_cases hj : j = i
    · subst hj; rw [fset_same] at he; cases he
    · rwa [fset_ne _ _ hj] at he
  unfold Core.tdWrite
  split
  · have hr := h0.rel
    refine ⟨?_, h0.valid.snoc ?_, h0.known0.of g rfl (fun _ _ he => Or.inl he) (fun _ _ he => Or.inr he) rfl,
      fun p hp => ?_, reads_snoc h0.reads (fun s v e => by cases e)⟩
    · show Rel _ (tr vals (c0.log ++ [_]))
      rw [tr_snoc]
      refine out_rel i hr rfl rfl ?_ rfl rfl rfl rfl hr.wrsLt hr.prevNone hr.prevSome (fun _ _ => rfl)
      show c0.src.val = fset _ i (c0.src.val i)
      rw [hr.now, fset_self]
    · show c0.src.val i = _; rw [hr.now]
    · obtain ⟨q, hq, h⟩ := hout hp
      exact (h0.known q hq).of g rfl (fun _ _ he => Or.inl he) (fun j e he => Or.inr (h j e he)) rfl
  · rename_i hne
    have h := ensure_good h0
    obtain ⟨b, hb⟩ := ensure_cur c0
    rw [← ensure_val c0] at hne
    generalize c0.ensure = c at h hb hne
    have hr := h.rel
    have hbt : (tr vals c.log).cur = some b := by rw [← hr.cur]; exact hb
    have hP := prev_write hr hbt v hne (sts_now c.log h.valid b hbt)
    have hS := store_fields (g := g) hne
    have hcur : (c.store g i v).cur = some b := hb
    dsimp only
    rw [hcur]
    have hfl : (c.store g i v).fl = c.fl := rfl
    have hlog : (c.store g i v).log = c.log := rfl
    rw [hfl, hlog]
    refine ⟨?_, h.valid.snoc hbt, ?_, fun p hp => ?_, reads_snoc h.reads (fun s v e => by cases e)⟩
    · show Rel _ (tr vals (c.log ++ [_]))
      rw [tr_snoc]
      refine out_rel i hr rfl rfl ?_ hb.symm rfl rfl rfl (fun b' j hw => ?_) (fun he => ?_) (fun b' hb' j => ?_)
        (fun j hj => ?_)
      · show (c.store g i v).src.val = fset _ i v
        rw [hS.1, hr.now]
      · rcases (mark2_iff ..).mp hw with ⟨rfl, _⟩ | hw
        · exact hr.curLt _ hbt
        · exact hr.wrsLt _ _ hw
      · rw [hbt] at he; cases he
      · rw [hbt] at hb'; cases hb'; exact hP j
      · show (c.store g i v).prev j = _
        rw [hS.2 j]; simp [hj]
    · exact store_known i v hne h.known0 (out i c.fl) (c.log ++ [.tw (some b) i v]) _ (fun j e he => by cases he)
    · obtain ⟨q, hq, h'⟩ := hout hp
      exact store_known i v hne (h.known q hq) (out i c.fl) (c.log ++ [.tw (some b) i v]) _ (fun j e he => Or.inl (h' j e he))

/-! ### Batches and flushes -/

theorem unset_good (b : Nat) {c : Core V} (h : Good11 g vals c) : Good11 g vals (c.unset b) := by
  unfold Core.unset
  split
  · have hr := h.rel
    refine ⟨?_, h.valid.snoc trivial, h.known0.of g rfl (fun _ _ he => by cases he) (fun _ _ he => Or.inr he) rfl,
      fun p hp => (h.known p hp).of g rfl (fun _ _ he => by cases he) (fun _ _ he => Or.inr he) rfl,
      reads_snoc h.reads (fun s v e => by cases e)⟩
    show Rel _ (tr vals (c.log ++ [_]))
    rw [tr_snoc]
    exact ⟨hr.now, rfl, hr.nb, fun _ he => (by cases he), hr.wrsLt, hr.tagLt, fun _ _ => rfl,
      fun _ he => (by cases he), hr.ents, fun _ he => (by cases he), fun _ he => (by cases he)⟩
  · exact h

theorem closeF_good {c : Core V} (h : Good11 g vals c) : Good11 g vals c.closeF := by
  unfold Core.closeF
  split
  · exact h
  · rename_i p l hfl
    have hr := h.rel
    obtain ⟨q, w, l', e, m, h1, h2, h3, h4⟩ := hr.shape.resolve_left (fun h => by rw [hfl] at h; cases h.1)
    rw [hfl] at h1
    obtain ⟨rfl, rfl⟩ := List.cons.inj h1
    refine ⟨?_, h.valid.snoc (by show (tr vals c.log).ents ≠ []; rw [h2]; simp),
      h.known0.of g rfl (fun _ _ he => by cases he) (fun _ _ he => Or.inr he) rfl,
      fun p hp => (h.known p (by rw [hfl]; exact List.mem_cons_of_mem _ hp)).of g rfl
        (fun _ _ he => by cases he) (fun _ _ he => Or.inr he) rfl,
      reads_snoc h.reads (fun s v e => by cases e)⟩
    show Rel _ (tr vals (c.log ++ [_]))
    rw [tr_snoc]
    refine ⟨hr.now, rfl, hr.nb, fun _ he => (by cases he), hr.wrsLt, fun p hp => hr.tagLt p (List.mem_of_mem_tail hp),
      fun _ _ => rfl, fun _ he => (by cases he), ?_, fun _ he => (by cases he), fun _ he => (by cases he)⟩
    show vals2 l = valsT (tr vals c.log).ents.tail
    rw [h2]; exact h4

theorem openF_good {c : Core V} (h : Good11 g vals c) : Good11 g vals c.openF := by
  unfold Core.openF
  split
  · exact h
  · rename_i b hb
    have hr := h.rel
    have hbt : (tr vals c.log).cur = some b := by rw [← hr.cur]; exact hb
    have hk : ∀ {t : View V}, Known g (base g c t) → ∀ l log, Known g (base g { c with fl := l, log := log } t) :=
      fun h l log => h.of g rfl (fun _ _ he => Or.inl he) (fun _ _ he => Or.inr he) rfl
    refine ⟨?_, h.valid.snoc hbt, hk h.known0 _ _, fun p hp => ?_, reads_snoc h.reads (fun s v e => by cases e)⟩
    · show Rel _ (tr vals (c.log ++ [_]))
      rw [tr_snoc]
      have hw : ∀ i, (tr vals c.log).wrs b i = (c.prev i).isSome := by
        intro i
        have := hr.prevSome b hbt i
        cases h1 : c.prev i <;> cases h2 : (tr vals c.log).wrs b i <;> rw [h1, h2] at this <;> simp at this ⊢
      refine ⟨hr.now, hr.cur, hr.nb, hr.curLt, hr.wrsLt, fun p hp i b' v he => ?_, hr.prevNone, hr.prevSome, ?_,
        fun b' hb' i p e hp he => ?_, fun b' hb' i b'' v he => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · dsimp only at he
          split at he
          · cases he; exact hr.curLt _ hbt
          · exact hr.hdLt he
        · exact hr.tagLt p hp i b' v he
      · unfold Tr.step
        simp only [vals2, valsT, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
        refine ⟨?_, hr.ents⟩
        funext i
        have h1 := hr.prevSome b hbt i
        rw [hw i] at h1 ⊢
        cases hp : c.prev i with
        | none => simpa using hr.hd i
        | some e => rw [hp] at h1; simpa using h1
      · have hp : (match c.prev i with | some e => some e | none => c.top i) = some p := hp
        have he : c.prev i = some e := he
        rw [he] at hp; cases hp; rfl
      · have hb' : (tr vals c.log).cur = some b' := hb'
        rw [hbt] at hb'; cases hb'
        have he : (if (tr vals c.log).wrs b i then some (b, (tr vals c.log).sts b i) else (tr vals c.log).hd i) =
          some (b'', v) := he
        show _ ↔ (c.prev i).isSome
        rw [hw i] at he
        split at he
        · rename_i hs; cases he; exact ⟨fun _ => hs, fun _ => rfl⟩
        · exact hr.tag b hbt i b'' v he
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine (known_top h.known0 h.known).of g rfl (fun _ _ he => Or.inl he) (fun i e he => ?_) rfl
        have he : (match c.prev i with | some e => some e | none => c.top i) = some e := he
        split at he
        · rename_i hp; rw [← he]; exact Or.inl hp
        · exact Or.inr he
      · exact hk (h.known p hp) _ _

theorem nextB_good {c : Core V} (h : Good11 g vals c) : Good11 g vals c.nextB := by
  unfold Core.nextB
  split
  · rename_i b b0 t l hb hfl
    split
    · exact h
    · rename_i hne
      have hr := h.rel
      have hbt : (tr vals c.log).cur = some b := by rw [← hr.cur]; exact hb
      obtain ⟨q, w, l', e, m, h1, h2, h3, h4⟩ := hr.shape.resolve_left (fun h => by rw [hfl] at h; cases h.1)
      rw [hfl] at h1
      obtain ⟨h1, rfl⟩ := List.cons.inj h1
      cases h1
      have hk : ∀ {t : View V}, Known g (base g c t) → ∀ l log, Known g (base g { c with fl := l, log := log } t) :=
        fun h l log => h.of g rfl (fun _ _ he => Or.inl he) (fun _ _ he => Or.inr he) rfl
      have htop : c.top = t := by unfold Core.top; rw [hfl]
      have hhd : (tr vals c.log).hd = e := by unfold Tr.hd; rw [h2]
      -- the entries that stay are those of the new batch
      have hkeep : ∀ i, prune t c.prev i = if (c.prev i).isSome then t i else none := by
        intro i
        unfold prune
        cases hti : t i with
        | none => cases c.prev i <;> rfl
        | some p =>
          cases hpi : c.prev i with
          | none => rfl
          | some p' =>
            obtain rfl := hr.same b hbt i p p' (by rw [htop]; exact hti) hpi
            simp
      refine ⟨?_, h.valid.snoc ⟨hbt, _, m, h2, hne⟩, hk h.known0 _ _, fun p hp => ?_,
        reads_snoc h.reads (fun s v e => by cases e)⟩
      · show Rel _ (tr vals (c.log ++ [_]))
        rw [tr_snoc]
        have hst : ((tr vals c.log).step (.next b)).ents = (b, fun i => match e i with
            | some (b', v) => if b' = b then some (b', v) else none
            | none => none) :: m := by
          show (match (tr vals c.log).ents with
            | [] => []
            | (_, e) :: l => (b, fun i => match e i with
                | some (b', v) => if b' = b then some (b', v) else none
                | none => none) :: l) = _
          rw [h2]
        refine ⟨hr.now, hr.cur, hr.nb, hr.curLt, hr.wrsLt, fun p hp i b' v he => ?_, hr.prevNone, hr.prevSome, ?_,
          fun b' hb' i p p' hp he => ?_, fun b' hb' i b'' v he => ?_⟩
        · rw [hst] at hp
          rcases List.mem_cons.mp hp with rfl | hp
          · dsimp only at he
            split at he
            · rename_i b1 v1 hei
              split at he
              · cases he; exact hr.tagLt _ (by rw [h2]; exact List.mem_cons_self ..) i _ _ hei
              · cases he
            · cases he
          · exact hr.tagLt p (by rw [h2]; exact List.mem_cons_of_mem _ hp) i b' v he
        · rw [hst]
          simp only [vals2, valsT, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
          refine ⟨?_, h4⟩
          funext i
          rw [hkeep i]
          have h5 := h3 i
          cases hei : e i with
          | none => rw [hei] at h5; split <;> simp_all
          | some x =>
            obtain ⟨b1, v1⟩ := x
            have := hr.tag b hbt i b1 v1 (by rw [hhd]; exact hei)
            rw [hei] at h5
            by_cases hs : (c.prev i).isSome = true
            · simp only [hs, ↓reduceIte, this.mpr hs]; exact h5
            · have hb1 : b1 ≠ b := fun h => hs (this.mp h)
              simp [hs, hb1]
        · have hb' : (tr vals c.log).cur = some b' := hb'
          have hp : prune t c.prev i = some p := hp
          rw [hkeep i] at hp
          split at hp
          · exact hr.same b' hb' i p p' (by rw [htop]; exact hp) he
          · cases hp
        · have hb' : (tr vals c.log).cur = some b' := hb'
          unfold Tr.hd at he
          rw [hst] at he
          dsimp only at he
          split at he
          · rename_i b1 v1 hei
            split at he
            · cases he; exact hr.tag b' hb' i b'' v (by rw [hhd]; exact hei)
            · cases he
          · cases he
      · rcases List.mem_cons.mp hp with rfl | hp
        · refine (h.known (b0, t) (by rw [hfl]; exact List.mem_cons_self ..)).of g rfl (fun _ _ he => Or.inl he)
            (fun i e he => ?_) rfl
          have he : prune t c.prev i = some e := he
          rw [hkeep i] at he
          split at he
          · exact Or.inr he
          · cases he
        · exact hk (h.known p (by rw [hfl]; exact List.mem_cons_of_mem _ hp)) _ _
  · exact h

theorem init_good : Good11 g vals (Core.init g vals) := by
  refine ⟨⟨rfl, rfl, rfl, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ => rfl,
    fun _ h => (by cases h), rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩, Valid.nil vals, ?_,
    fun _ h => (by cases h), fun A s v B h => by simp [Core.init] at h⟩
  exact (init_known g vals).of g rfl (fun _ _ he => by cases he) (fun _ _ he => by cases he) rfl

include hgr hrm in
/-- **Every state that programs reach is as its history says** (sec-teardown-view). -/
theorem run_good {c : Core V} (h : Run g vals c) : Good11 g vals c := by
  induction h with
  | init => exact init_good
  | read s _ ih => exact read_good hgr hrm s ih
  | ensure _ ih => exact ensure_good ih
  | write i v _ ih => exact write_good i v ih
  | tdWrite i v _ ih => exact tdWrite_good i v ih
  | unset b _ ih => exact unset_good b ih
  | openF _ ih => exact openF_good ih
  | nextB _ ih => exact nextB_good ih
  | closeF _ ih => exact closeF_good ih
  | frame ds hk _ ih =>
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, h2, h3, h4, h5⟩ := ih
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, h2, hk _ h3, fun p hp => hk _ (h4 p hp), h5⟩

end
end SvelteReactivity.Pkg07Reactivity11
