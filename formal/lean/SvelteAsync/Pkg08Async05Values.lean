/-
  Annex D.9 (SvelteAsync), work package 08-async-05: the values that code outside a fork reads, before and
  after a flush and `commit()` (sec-async-fork-client, sec-flush).
-/
import SvelteAsync.Pkg08Async05World
import SvelteAsync.Pkg08Async02Upd

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup latest_spec latest_none)
open SvelteAsync.Full.Pkg08Async03 hiding Current
open SvelteAsync.Full.Conn (DSig openId Cmtd openId_iff)
open SvelteAsync.Full.Row08 (ErrO)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V] {R : Type}

/-! ## The latest write of two lists -/

theorem latest_app : ∀ (l m : List (W V)) (i : Nat),
    latest (l ++ m) i = latest m i ∨ latest (l ++ m) i = latest l i
  | [], m, i => .inl rfl
  | w :: l, m, i => by
    simp only [List.cons_append, latest]
    rcases latest_app l m i with h | h
    · rw [h]
      cases hm : latest m i with
      | none =>
        cases hl : latest l i with
        | none => exact .inr rfl
        | some x =>
          rw [hm] at h
          have := (latest_spec hl).1
          exact absurd (latest_spec hl).2.1 (latest_none h x (List.mem_append_left _ this))
      | some x =>
        by_cases hw : w.src = i ∧ x.bid ≤ w.bid
        · right
          simp only [hw, and_self, ↓reduceIte]
          cases hl : latest l i with
          | none => simp
          | some y =>
            have h1 := latest_spec hl
            have h2 := (latest_spec (h.trans hm)).2.2 y (List.mem_append_left _ h1.1) h1.2.1
            have : y.bid ≤ w.bid := Nat.le_trans h2 hw.2
            simp [this]
        · left; simp only [hw, ↓reduceIte]
    · right; rw [h]

/-- The latest write to `i` is one of the writes that are added, or the one before. -/
theorem latest_add (l m : List (W V)) (i : Nat) {l' : List (W V)} (h : l' = l ++ m ∨ l' = m ++ l) :
    latest l' i = latest l i ∨ ∃ w ∈ m, w.src = i ∧ latest l' i = some w := by
  have : latest l' i = latest l i ∨ latest l' i = latest m i := by
    rcases h with rfl | rfl
    · exact (latest_app l m i).symm
    · exact latest_app m l i
  rcases this with h1 | h1
  · exact .inl h1
  · cases hm : latest m i with
    | some w => exact .inr ⟨w, (latest_spec hm).1, (latest_spec hm).2.1, h1.trans hm⟩
    | none =>
      left
      rw [hm] at h1
      cases hl : latest l i with
      | none => exact h1
      | some x =>
        exfalso
        refine latest_none h1 x ?_ (latest_spec hl).2.1
        rcases h with rfl | rfl
        · exact List.mem_append_left _ (latest_spec hl).1
        · exact List.mem_append_right _ (latest_spec hl).1

/-- Added writes that take no effect: each is to a source that a later write gives its value, or has the
  value that the source already has. -/
theorem srcVal_noEffect (init : Nat → V) (l m : List (W V)) (i : Nat) {l' : List (W V)} (h : l' = l ++ m ∨ l' = m ++ l)
    (hm : ∀ w ∈ m, (∃ d ∈ l, d.src = w.src ∧ w.bid < d.bid) ∨ w.val = srcVal init l w.src) : srcVal init l' i = srcVal init l i := by
  rcases latest_add l m i h with h1 | ⟨w, hw, hi, h1⟩
  · unfold srcVal; rw [h1]
  · rcases hm w hw with ⟨d, hd, h2, h3⟩ | h2
    · exfalso
      have := (latest_spec h1).2.2 d (by rcases h with rfl | rfl <;> simp [hd]) (h2.trans hi)
      omega
    · unfold srcVal at h2 ⊢
      rw [h1]; simp only; rw [h2, hi]

theorem batch_unique {t : Nat} {ws : List (Nat × V)} {w w' : W V} (h : w ∈ (newBatch t ws).ws) (h' : w' ∈ (newBatch t ws).ws)
    (he : w.src = w'.src) : w = w' := by
  simp only [newBatch, List.mem_map] at h h'
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨p', hp', rfl⟩ := h'
  rw [Pkg08Async02.dedup_unique hp hp' he]

theorem batch_bid {t : Nat} {ws : List (Nat × V)} {w : W V} (h : w ∈ (newBatch t ws).ws) : w.bid = t := by
  simp only [newBatch, List.mem_map] at h
  obtain ⟨p, _, rfl⟩ := h; rfl

/-- The writes of a batch that is later than all the others can be written before or after them. -/
theorem srcVal_comm (init : Nat → V) {l : List (W V)} {t : Nat} (ws : List (Nat × V)) (hl : ∀ w ∈ l, w.bid < t) (i : Nat) :
    srcVal init (l ++ (newBatch t ws).ws) i = srcVal init ((newBatch t ws).ws ++ l) i := by
  have key : ∀ {l' : List (W V)}, (l' = l ++ (newBatch t ws).ws ∨ l' = (newBatch t ws).ws ++ l) →
      latest l' i = match latest (newBatch t ws).ws i with | some w => some w | none => latest l i := by
    intro l' h
    rcases latest_add l _ i h with h1 | ⟨w, hw, hi, h1⟩
    · cases hn : latest (newBatch t ws).ws i with
      | none => exact h1
      | some w =>
        exfalso
        obtain ⟨g1, g2, _⟩ := latest_spec hn
        cases hx : latest l' i with
        | none => exact latest_none hx w (by rcases h with rfl | rfl <;> simp [g1]) g2
        | some x =>
          have h2 := (latest_spec hx).2.2 w (by rcases h with rfl | rfl <;> simp [g1]) g2
          rw [hx] at h1
          have h3 := hl x (latest_spec h1.symm).1
          have := batch_bid g1; omega
    · cases hn : latest (newBatch t ws).ws i with
      | none => exact absurd hi (latest_none hn w hw)
      | some x =>
        obtain ⟨g1, g2, _⟩ := latest_spec hn
        rw [h1, batch_unique hw g1 (hi.trans g2.symm)]
  unfold srcVal
  rw [key (.inl rfl), key (.inr rfl)]

/-! ## The writes that have been made -/

theorem hist_tstep {P : Comp V} (t : TSt V) (e : FEvent V) : (tstep P t e).s.st.hist = (fpre P t.s e).st.hist := by
  have hop : ∀ {st s0 : St V}, Op P.A st s0 → (revalAll P.A s0).hist = st.hist := by
    intro st s0 o; cases o <;> rfl
  have hstab : ∀ (n : Nat) (u : TSt V), (tstab P n u).s.st.hist = u.s.st.hist := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ n ih =>
      intro u
      simp only [tstab]
      split
      · rfl
      · rename_i s' he
        rw [ih]
        obtain ⟨s0, o, hs⟩ := fadvance_cases he
        show s'.st.hist = _
        rw [hs]; exact hop o
  unfold tstep
  simp only
  rw [hstab]
  show (ffirst P t.s e).st.hist = _
  rcases ffirst_cases (P := P) t.s e with ⟨s0, o, he⟩ | he
  · rw [he]; exact (hop o).trans rfl
  · rw [he]; rfl

theorem mstep_st {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : TReach P w.t) (e : FEvent V) :
    (mstep P J w e).t.s.st = (tstep P w.t e).s.st := (discards hP _ (.step e h)).2.1

theorem hist_lt {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) : ∀ w ∈ t.s.st.hist, w.bid < t.s.st.clock :=
  fun w hw => ((freach_inv hP (treach_freach h)).inv.si.hist w hw).1

/-- **A flush does not change what is read** (sec-flush, sec-fork step 3): the changes that were pending are
  the writes of a batch. -/
theorem flush_val {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : TReach P w.t) (i : Nat) :
    (flushW P J w).val P i = w.val P i := by
  unfold flushW
  split
  · rfl
  · unfold World.val outside
    show srcVal P.A.init ((newBatch _ []).ws ++ (mstep P J w _).t.s.st.hist) i = _
    rw [mstep_st hP h, hist_tstep]
    have h1 : (fpre P w.t.s (.input (.update w.t.s.st.clock w.cur))).st.hist = w.t.s.st.hist ++ (newBatch w.t.s.st.clock w.cur).ws := by
      simp only [fpre, pre, Nat.le_refl, ↓reduceIte, addBatch]
    rw [h1]
    show srcVal P.A.init (w.t.s.st.hist ++ _) i = _
    exact srcVal_comm P.A.init w.cur (hist_lt hP h) i

/-- After a flush no change is pending. -/
theorem flush_cur {P : Comp V} {J : ErrO R} (w : World V R) : (flushW P J w).cur = [] := by
  unfold flushW
  split
  · rename_i h; simpa using h
  · rfl

/-- The pending changes are applied as a batch that is not a fork (sec-fork step 3): after the flush it is
  open, or committed. -/
theorem flush_carried {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : TReach P w.t) (hc : w.cur ≠ []) :
    Carried (flushW P J w).t.s.st w.t.s.st.clock (newBatch w.t.s.st.clock w.cur).ws ∧ w.t.s.st.clock < (flushW P J w).t.s.st.clock := by
  have he : w.cur.isEmpty = false := by simpa using hc
  have hst : (flushW P J w).t.s.st = (tstep P w.t (.input (.update w.t.s.st.clock w.cur))).s.st := by
    unfold flushW; simp only [he, Bool.false_eq_true, ↓reduceIte]; exact mstep_st hP h _
  rw [hst]
  have hp : (fpre P w.t.s (.input (.update w.t.s.st.clock w.cur))).st = addBatch w.t.s.st w.t.s.st.clock w.cur := by
    simp only [fpre, pre, Nat.le_refl, ↓reduceIte]
  refine ⟨carried_keep (keep_after hP h _) (.inl ⟨newBatch w.t.s.st.clock w.cur, ?_, ?_, fun _ h => h⟩), ?_⟩
  · rw [hp]; simp [addBatch]
  · simp [newBatch]
  · rw [(sub_after hP h _).1, hp]; simp [addBatch]

/-- The committed value of an expression comes from the request that the committed state gives. -/
theorem shown_req {P : Comp V} {s : Pkg08Async03.FSt V} (i : FInv P s) {j : Nat} {c : Shown V} (h : s.st.shown j = some c)
    (hr : P.A.pb j ∈ s.st.rev) : c.req = (P.A.req j).eval (K P.A s.st) := by
  obtain ⟨hj, _, po, hpo⟩ := i.inv.base.shownWF j c h
  obtain ⟨c', h1, h2⟩ := i.inv.base.coh j hj hr
  rw [h] at h1; cases h1
  have h3 := KProg.run_cons (po' := fun k => some (K P.A s.st k)) hpo (by rw [cons_iff] at h2; exact h2)
  obtain ⟨d, hd⟩ := KProg.run_total (K P.A s.st) (P.A.req j)
  rw [hd] at h3
  exact ((Prod.mk.inj (Option.some.inj h3)).2).symm

theorem eval_reads {Q : Key → Prop} {o o' : Key → V} (h : ∀ k, Q k → o k = o' k) : ∀ {p : KProg V}, p.Reads Q → p.eval o = p.eval o'
  | .pure _, _ => rfl
  | .read k c, hr => by simp only [KProg.eval]; rw [h k hr.1]; exact eval_reads h (hr.2 _)

end SvelteAsync.Full.Pkg08Async05
