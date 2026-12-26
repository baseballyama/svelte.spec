/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: what a flush does with the blocks of a rendered
  fragment.

  * `blks`: the blocks of a fragment, those in outroing branches included or not;
  * `own b l`: the runs and evaluations of the block `b` in a log;
  * `upd_blks`: after a traversal every block either has not run, and has the evaluations that it had, or has
    run once, from the evaluations that it had, or is new and has run once, without earlier evaluations.
-/
import SvelteRender.Pkg09ControlFlow07Tree

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

/-- A rendered block: the fields of `Inst.block`. -/
structure Rec where
  id : Nat
  s : Src
  has : Nat → Bool
  frag : Nat → Tpl
  ms : List (Option Memo)
  slot : Slot

/-- The block as a rendered fragment. -/
def Rec.inst (R : Rec) : Inst := .block R.id R.s R.has R.frag R.ms R.slot

mutual
/-- The blocks of a rendered fragment in tree order; those inside outroing branches only if `all`. -/
def blks (all : Bool) : Inst → List Rec
  | .nil => []
  | .seq a b => blks all a ++ blks all b
  | .dom .. => []
  | .elem _ _ _ k => blks all k
  | .eff .. => []
  | .comp _ _ _ b => blks all b
  | .block id s has frag ms slot => ⟨id, s, has, frag, ms, slot⟩ :: blksS all slot
def blksS (all : Bool) : Slot → List Rec
  | .nil => []
  | .cons _ _ o c r => (if all || !o then blks all c else []) ++ blksS all r
end

theorem blksS_snoc (all : Bool) (b : Nat) (k : K) (c : Inst) : ∀ (s : Slot),
    blksS all (s.snoc b k c) = blksS all s ++ blks all c
  | .nil => by simp [Slot.snoc, blksS]
  | .cons b' k' o c' r => by simp [Slot.snoc, blksS, blksS_snoc all b k c r]

mutual
theorem blks_ids (all : Bool) : ∀ (i : Inst), ∀ R ∈ blks all i, ∀ x ∈ ids R.inst, x ∈ ids i
  | .nil => by simp [blks]
  | .seq a b => by
    intro R h x hx
    simp only [blks, ids, List.mem_append] at h ⊢
    exact h.imp (fun h => blks_ids all a R h x hx) (fun h => blks_ids all b R h x hx)
  | .dom .. => by simp [blks]
  | .elem _ _ _ k => fun R h x hx => List.mem_cons_of_mem _ (blks_ids all k R h x hx)
  | .eff .. => by simp [blks]
  | .comp _ _ _ b => fun R h x hx => List.mem_cons_of_mem _ (blks_ids all b R h x hx)
  | .block id s has frag ms slot => fun R h x hx => by
    simp only [blks, List.mem_cons] at h
    rcases h with rfl | h
    · exact hx
    · exact List.mem_cons_of_mem _ (blksS_ids all slot R h x hx)
theorem blksS_ids (all : Bool) : ∀ (s : Slot), ∀ R ∈ blksS all s, ∀ x ∈ ids R.inst, x ∈ idsS s
  | .nil => by simp [blksS]
  | .cons b k o c r => fun R h x hx => by
    simp only [blksS, idsS, List.mem_append, List.mem_cons] at h ⊢
    refine .inr (h.imp (fun h => ?_) (fun h => blksS_ids all r R h x hx))
    split at h
    · exact blks_ids all c R h x hx
    · simp at h
end

theorem Rec.id_mem (R : Rec) : R.id ∈ ids R.inst := by simp [Rec.inst, ids]

theorem blks_id {all : Bool} {i : Inst} {R : Rec} (h : R ∈ blks all i) : R.id ∈ ids i :=
  blks_ids all i R h _ R.id_mem

theorem blksS_id {all : Bool} {s : Slot} {R : Rec} (h : R ∈ blksS all s) : R.id ∈ idsS s :=
  blksS_ids all s R h _ R.id_mem

/-! ## The events of a block -/

/-- The event is a run of the block `b` or an evaluation of one of its tests or of its key. -/
def isB (b : Nat) : Ev → Bool
  | .begin c => c == b
  | .eval c _ _ => c == b
  | _ => false

/-- The runs and evaluations of the block `b` in a log. -/
def own (b : Nat) (l : List Ev) : List Ev := l.filter (isB b)

theorem own_append (b : Nat) (l l' : List Ev) : own b (l ++ l') = own b l ++ own b l' := List.filter_append ..

theorem isB_id {b : Nat} {ev : Ev} (h : isB b ev = true) : ev.id = b := by
  cases ev <;> simp_all [isB, Ev.id]

theorem own_nil {b : Nat} {l : List Ev} (h : ∀ ev ∈ l, ev.id ≠ b) : own b l = [] := by
  unfold own
  rw [List.filter_eq_nil_iff]
  exact fun ev he hb => h ev he (isB_id hb)

theorem own_runLog (b : Nat) (evs : List (Nat × Memo)) : own b (runLog b evs) = runLog b evs := by
  unfold own
  rw [List.filter_eq_self]
  intro ev h
  simp only [runLog, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨p, _, rfl⟩ <;> simp [isB]

/-- In the log `l` the block `b` has run once, from the evaluations `ms0`, and has the evaluations `ms`. -/
def Ran (σ : Store) (p : Nat → Bool) (s : Src) (b : Nat) (ms0 ms : List (Option Memo)) (l : List Ev) : Prop :=
  ∃ r, ms = (s.run σ p ms0 r).ms ∧ own b l = runLog b (s.run σ p ms0 r).evs

theorem chain_nil (σ : Store) (p p' : Nat → Bool) : ∀ (ts : List Test) (i : Nat), chain σ p i ts [] = chain σ p' i ts [] := by
  intro ts
  induction ts with
  | nil => intro i; rfl
  | cons t ts ih => intro i; simp only [chain, List.head?_nil, Option.join_none, evalT, List.tail_nil, ih (i + 1)]

/-- Without earlier evaluations there is nothing to reuse. -/
theorem Ran.pol {σ : Store} {p : Nat → Bool} (p' : Nat → Bool) {s : Src} {b : Nat} {ms : List (Option Memo)} {l : List Ev}
    (h : Ran σ p s b [] ms l) : Ran σ p' s b [] ms l := by
  obtain ⟨r, h1, h2⟩ := h
  have : s.run σ p' [] r = s.run σ p [] r := by cases s <;> simp only [Src.run]; rw [chain_nil σ p']
  exact ⟨r, by rw [this]; exact h1, by rw [this]; exact h2⟩

theorem Ran.frame {σ : Store} {p : Nat → Bool} {s : Src} {b : Nat} {ms0 ms : List (Option Memo)} {l : List Ev}
    (h : Ran σ p s b ms0 ms l) {l1 l2 : List Ev} (h1 : ∀ ev ∈ l1, ev.id ≠ b) (h2 : ∀ ev ∈ l2, ev.id ≠ b) :
    Ran σ p s b ms0 ms (l1 ++ (l ++ l2)) := by
  obtain ⟨r, a, c⟩ := h
  exact ⟨r, a, by rw [own_append, own_append, own_nil h1, own_nil h2, List.nil_append, List.append_nil, c]⟩

/-- **Every block of a mounted fragment has run once.** -/
theorem mount_blks (σ : Store) (all : Bool) (p : Nat → Bool) : ∀ (t : Tpl) (n : Nat), ∀ R ∈ blks all (mount σ t n).i,
    Ran σ p R.s R.id [] R.ms (mount σ t n).log := by
  intro t
  induction t with
  | nil => intro n R h; simp [mount, blks] at h
  | seq a b iha ihb =>
    intro n R h
    have ha := mount_ids σ a n
    have hb := mount_ids σ b (mount σ a n).n
    simp only [mount, blks, List.mem_append] at h ⊢
    rcases h with h | h
    · have := (iha n R h).frame (l1 := []) (l2 := (mount σ b (mount σ a n).n).log) (by simp) (fun ev he => by
        have := hb.log ev he; have := ha.mem _ (blks_id h); omega)
      simpa using this
    · have := (ihb _ R h).frame (l1 := (mount σ a n).log) (l2 := []) (fun ev he => by
        have := ha.log ev he; have := hb.mem _ (blks_id h); omega) (by simp)
      simpa using this
  | dom a e => intro n R h; simp [mount, blks] at h
  | elem t o k ih => intro n R h; exact ih _ R h
  | eff pr nm e => intro n R h; cases pr <;> simp [mount, blks] at h
  | comp nm i body ih =>
    intro n R h
    have hb := mount_ids σ (body (i.run σ).val) (n + 1)
    have := (ih _ _ R h).frame (l1 := [.init n nm (i.run σ).val]) (l2 := []) (fun ev he => by
      simp only [List.mem_singleton] at he; subst he
      have := hb.mem _ (blks_id h); simp only [Ev.id]; omega) (by simp)
    simpa [mount] using this
  | block s has frag ih =>
    intro n R h
    simp only [mount] at h ⊢
    split at h
    · next hs =>
      simp only [hs, ite_true]
      have hb := mount_ids σ (frag (s.run σ (fun _ => false) [] (n + 1)).sel) (n + 2)
      simp only [blks, blksS, Bool.not_false, Bool.or_true, ite_true, List.append_nil, List.mem_cons] at h
      rcases h with rfl | h
      · refine Ran.pol (p := fun _ => false) p ⟨n + 1, rfl, ?_⟩
        dsimp only
        rw [own_append, own_runLog, own_nil, List.append_nil]
        intro ev he; have := hb.log ev he; omega
      · have := (ih _ _ R h).frame (l1 := runLog n (s.run σ (fun _ => false) [] (n + 1)).evs) (l2 := []) (fun ev he => by
          rw [runLog_ids _ _ ev he]; have := hb.mem _ (blks_id h); omega) (by simp)
        simpa using this
    · next hs =>
      simp only [hs]
      simp only [blks, blksS, List.mem_singleton] at h
      subst h
      exact Ran.pol (p := fun _ => false) p ⟨n + 1, rfl, own_runLog _ _⟩

/-! ## The blocks after a traversal -/

/-- What a traversal with the log `l` did with the block `R'`, of which `old` are the blocks before it and
    `n` the next free identity: it has not run; or it has run once, because something it depends on has
    changed; or it is new, and has run once. -/
def Fate (σ : Store) (pol : Nat → Nat → Bool) (old : List Rec) (n : Nat) (l : List Ev) (R' : Rec) : Prop :=
  (∃ R ∈ old, R.id = R'.id ∧ R.s = R'.s ∧ R.ms = R'.ms ∧ own R'.id l = []) ∨
  (∃ R ∈ old, R.id = R'.id ∧ R.s = R'.s ∧ dirty σ R.ms = true ∧ Ran σ (pol R'.id) R'.s R'.id R.ms R'.ms l) ∨
  (n ≤ R'.id ∧ Ran σ (pol R'.id) R'.s R'.id [] R'.ms l)

theorem Fate.frame {σ : Store} {pol : Nat → Nat → Bool} {old old' : List Rec} {n n0 : Nat} {l l1 l2 : List Ev} {R' : Rec}
    (h : Fate σ pol old n l R') (ho : ∀ R ∈ old, R ∈ old') (hn : n0 ≤ n)
    (h1 : ∀ ev ∈ l1, ev.id ≠ R'.id) (h2 : ∀ ev ∈ l2, ev.id ≠ R'.id) : Fate σ pol old' n0 (l1 ++ (l ++ l2)) R' := by
  rcases h with ⟨R, a, b, c, d, e⟩ | ⟨R, a, b, c, d, e⟩ | ⟨a, e⟩
  · exact .inl ⟨R, ho R a, b, c, d, by rw [own_append, own_append, own_nil h1, own_nil h2, e]; rfl⟩
  · exact .inr (.inl ⟨R, ho R a, b, c, d, e.frame h1 h2⟩)
  · exact .inr (.inr ⟨by omega, e.frame h1 h2⟩)

theorem Fate.left {σ : Store} {pol : Nat → Nat → Bool} {old : List Rec} {n : Nat} {l : List Ev} {R' : Rec} (old' : List Rec)
    (h : Fate σ pol old n l R') {l2 : List Ev} (h2 : ∀ ev ∈ l2, ev.id ≠ R'.id) : Fate σ pol (old ++ old') n (l ++ l2) R' := by
  simpa using h.frame (l1 := []) (fun R hR => List.mem_append_left old' hR) (Nat.le_refl n) (by simp) h2

theorem Fate.right {σ : Store} {pol : Nat → Nat → Bool} {old : List Rec} {n n0 : Nat} {l : List Ev} {R' : Rec} (old' : List Rec)
    (h : Fate σ pol old n l R') (hn : n0 ≤ n) {l1 : List Ev} (h1 : ∀ ev ∈ l1, ev.id ≠ R'.id) :
    Fate σ pol (old' ++ old) n0 (l1 ++ l) R' := by
  simpa using h.frame (l2 := []) (fun R hR => List.mem_append_right old' hR) hn h1 (by simp)

theorem Fate.keep {σ : Store} {pol : Nat → Nat → Bool} {old : List Rec} {n : Nat} {l : List Ev} {R : Rec}
    (h : R ∈ old) (hl : ∀ ev ∈ l, ev.id ≠ R.id) : Fate σ pol old n l R :=
  .inl ⟨R, h, rfl, rfl, rfl, own_nil hl⟩

variable (σ : Store) (pol : Nat → Nat → Bool)

/-- Different parts have different identities, before and after the update of both. -/
theorem OldNew.ne {l1 l2 : List Nat} {n n1 n2 x y : Nat} (hd : ∀ a ∈ l1, ∀ b ∈ l2, a ≠ b) (hn : ∀ a ∈ l1 ++ l2, a < n)
    (h01 : n ≤ n1) (hx : OldNew l1 n n1 x) (hy : OldNew l2 n1 n2 y) : x ≠ y := by
  intro e; subst e
  rcases hx with h | h <;> rcases hy with h' | h'
  · exact hd x h x h' rfl
  · have := hn x (List.mem_append_left _ h); omega
  · have := hn x (List.mem_append_right _ h'); omega
  · omega

mutual
/-- **The blocks after a traversal.** -/
theorem upd_blks : ∀ (i : Inst) (n : Nat), (ids i).Nodup → (∀ x ∈ ids i, x < n) →
    ∀ R' ∈ blks true (upd σ pol i n).i, Fate σ pol (blks true i) n (upd σ pol i n).log R'
  | .nil, n => fun _ _ R' h => by simp [upd, blks] at h
  | .seq a b, n => fun h hn R' hR => by
    simp only [ids] at h hn
    have hd := List.nodup_append.1 h
    have ha := upd_ids σ pol a n hd.1 (fun x hx => hn x (List.mem_append_left _ hx))
    have hnb : ∀ x ∈ ids b, x < (upd σ pol a n).n := fun x hx => Nat.lt_of_lt_of_le (hn x (List.mem_append_right _ hx)) ha.le
    have hb := upd_ids σ pol b (upd σ pol a n).n hd.2.1 hnb
    simp only [upd, blks, List.mem_append] at hR ⊢
    rcases hR with hR | hR
    · exact (upd_blks a n hd.1 (fun x hx => hn x (List.mem_append_left _ hx)) R' hR).left _
        fun ev he => (OldNew.ne hd.2.2 hn ha.le (ha.mem _ (blks_id hR)) (hb.log ev he)).symm
    · exact (upd_blks b _ hd.2.1 hnb R' hR).right _ ha.le
        fun ev he => OldNew.ne hd.2.2 hn ha.le (ha.log ev he) (hb.mem _ (blks_id hR))
  | .dom id a e m, n => fun _ _ R' h => by simp only [upd] at h; split at h <;> simp [blks] at h
  | .elem id t o k, n => fun h hn R' hR => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    exact upd_blks k n h.2 hn.2 R' hR
  | .eff id p nm e m, n => fun _ _ R' h => by
    cases p <;> cases m <;> simp only [upd] at h
    · simp [blks] at h
    · simp [blks] at h
    · simp [blks] at h
    · split at h <;> simp [blks] at h
  | .comp id nm v b, n => fun h hn R' hR => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    exact upd_blks b n h.2 hn.2 R' hR
  | .block id s has frag ms slot, n => fun h hn R' hR => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hn1 : ∀ x ∈ idsS slot, x < n + 1 := fun x hx => Nat.lt_succ_of_lt (hn.2 x hx)
    -- the events of the content are not those of the block
    have hx : ∀ n1 n2 x, n ≤ n1 → OldNew (idsS slot) n1 n2 x → x ≠ id := by
      intro n1 n2 x h1 hx e; subst e
      rcases hx with hx | hx
      · exact h.1 hx
      · omega
    -- a run that goes on with an update of the slot
    have run : ∀ (sel : Option Nat) (l0 : List Ev) (n1 : Nat) (hn1' : n < n1), (∀ ev ∈ l0, n < ev.id ∧ ev.id < n1) → dirty σ ms = true →
        ∀ R', (R' = ⟨id, s, has, frag, (s.run σ (pol id) ms n).ms, R'.slot⟩ ∨ R' ∈ blksS true (updS σ pol sel slot n1).s) →
        Fate σ pol (blks true (.block id s has frag ms slot)) n (runLog id (s.run σ (pol id) ms n).evs ++
          (l0 ++ ((updS σ pol sel slot n1).tears ++ (updS σ pol sel slot n1).log))) R' := by
      intro sel l0 n1 h1 hl0 hdirty R' hR
      have hn1 : ∀ x ∈ idsS slot, x < n1 := fun x hx => by have := hn.2 x hx; omega
      have hu := updS_ids σ pol slot sel n1 h.2 hn1
      rcases hR with hR | hR
      · rw [hR]
        refine .inr (.inl ⟨⟨id, s, has, frag, ms, slot⟩, by simp [blks], rfl, rfl, hdirty, n, rfl, ?_⟩)
        dsimp only
        rw [own_append, own_append, own_runLog, own_nil (l := l0), own_nil (l := _ ++ _), List.append_nil, List.append_nil]
        · exact fun ev he => hx _ _ _ (by omega) (hu.log ev he)
        · exact fun ev he => by have := hl0 ev he; omega
      · have := (updS_blks slot sel n1 h.2 hn1 R' hR).right (n0 := n) [⟨id, s, has, frag, ms, slot⟩] (by omega)
          (l1 := runLog id (s.run σ (pol id) ms n).evs ++ l0) (fun ev he => ?_)
        · simpa [blks] using this
        · have hm := hu.mem _ (blksS_id hR)
          rcases List.mem_append.1 he with he | he
          · rw [runLog_ids _ _ ev he]; exact (hx _ _ _ (by omega) hm).symm
          · have := hl0 ev he
            rcases hm with hm | hm
            · have := hn.2 _ hm; omega
            · omega
    simp only [upd] at hR ⊢
    split at hR
    · next hdirty =>
      rw [ite_eq_left hdirty]
      split at hR
      · next b hb =>
        simp only
        simp only [blks, List.mem_cons] at hR
        have := run (some b) [] (n + 1) (Nat.lt_succ_self n) (by simp) hdirty R' (hR.imp (fun h => by rw [h]) (fun h => h))
        simpa using this
      · next hb =>
        split at hR
        · next hh =>
          rw [ite_eq_left hh]
          have hc := mount_ids σ (frag (s.run σ (pol id) ms n).sel) (n + 1)
          have lc := hc.le
          have hl0 : ∀ ev ∈ (mount σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).log, n < ev.id ∧
              ev.id < (mount σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).n := fun ev he => by have := hc.log ev he; omega
          simp only [blks, blksS_snoc, List.mem_cons, List.mem_append] at hR
          rcases hR with hR | hR | hR
          · exact run (some n) _ _ (by omega) hl0 hdirty R' (.inl (by rw [hR]))
          · exact run (some n) _ _ (by omega) hl0 hdirty R' (.inr hR)
          · have hm := hc.mem _ (blks_id hR)
            have hu := updS_ids σ pol slot (some n) (mount σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).n h.2
              (fun x hx => by have := hn.2 x hx; omega)
            refine .inr (.inr ⟨by omega, (mount_blks σ true (pol R'.id) _ _ R' hR).frame (fun ev he => ?_) (fun ev he => ?_)⟩)
            · rw [runLog_ids _ _ ev he]; omega
            · rcases hu.log ev he with h1 | h1
              · have := hn.2 _ h1; omega
              · omega
        · next hh =>
          rw [ite_eq_right hh]
          simp only [blks, List.mem_cons] at hR
          have := run (some n) [] (n + 1) (Nat.lt_succ_self n) (by simp) hdirty R' (hR.imp (fun h => by rw [h]) (fun h => h))
          simpa using this
    · next hd =>
      rw [ite_eq_right hd]
      simp only [blks, List.mem_cons] at hR
      have hu := updS_ids σ pol slot none n h.2 hn.2
      rcases hR with rfl | hR
      · exact .inl ⟨⟨id, s, has, frag, ms, slot⟩, by simp [blks], rfl, rfl, rfl,
          own_nil fun ev he => hx _ _ _ (Nat.le_refl n) (hu.log ev he)⟩
      · have := (updS_blks slot none n h.2 hn.2 R' hR).right (n0 := n) [⟨id, s, has, frag, ms, slot⟩] (Nat.le_refl n) (l1 := []) (by simp)
        simpa [blks] using this
theorem updS_blks : ∀ (s : Slot) (sel : Option Nat) (n : Nat), (idsS s).Nodup → (∀ x ∈ idsS s, x < n) →
    ∀ R' ∈ blksS true (updS σ pol sel s n).s,
      Fate σ pol (blksS true s) n ((updS σ pol sel s n).tears ++ (updS σ pol sel s n).log) R'
  | .nil, sel, n => fun _ _ R' h => by simp [updS, blksS] at h
  | .cons b k o c r, sel, n => fun h hn R' hR => by
    simp only [idsS, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hd := List.nodup_append.1 h.2
    have hnc := fun x hx => hn.2 x (List.mem_append_left _ hx)
    have hnr := fun x hx => hn.2 x (List.mem_append_right _ hx)
    simp only [updS] at hR ⊢
    split at hR
    · next hs =>
      rw [ite_eq_left hs]
      have h1 := upd_ids σ pol c n hd.1 hnc
      have hnr' : ∀ x ∈ idsS r, x < (upd σ pol c n).n := fun x hx => Nat.lt_of_lt_of_le (hnr x hx) h1.le
      have h2 := updS_ids σ pol r sel (upd σ pol c n).n hd.2.1 hnr'
      simp only [blksS, Bool.true_or, ite_true, List.mem_append] at hR ⊢
      rcases hR with hR | hR
      · exact (upd_blks c n hd.1 hnc R' hR).frame (fun R h => List.mem_append_left _ h) (Nat.le_refl n)
          (fun ev he => (OldNew.ne hd.2.2 hn.2 h1.le (h1.mem _ (blks_id hR)) (h2.log ev (List.mem_append_left _ he))).symm)
          (fun ev he => (OldNew.ne hd.2.2 hn.2 h1.le (h1.mem _ (blks_id hR)) (h2.log ev (List.mem_append_right _ he))).symm)
      · have hf := updS_blks r sel _ hd.2.1 hnr' R' hR
        have hne : ∀ ev ∈ (upd σ pol c n).log, ev.id ≠ R'.id := fun ev he =>
          OldNew.ne hd.2.2 hn.2 h1.le (h1.log ev he) (h2.mem _ (blksS_id hR))
        have e : ∀ l1 l2, own R'.id (l1 ++ ((upd σ pol c n).log ++ l2)) = own R'.id (l1 ++ l2) := by
          intro l1 l2; simp only [own_append, own_nil hne, List.nil_append]
        have ho : ∀ R ∈ blksS true r, R ∈ blks true c ++ blksS true r := fun R h => List.mem_append_right _ h
        have hle := h1.le
        rcases hf with ⟨R, a, b, c, d, f⟩ | ⟨R, a, b, c, d, q, f, g⟩ | ⟨a, q, f, g⟩
        · exact .inl ⟨R, ho R a, b, c, d, by rw [e]; exact f⟩
        · exact .inr (.inl ⟨R, ho R a, b, c, d, q, f, by rw [e]; exact g⟩)
        · exact .inr (.inr ⟨by omega, q, f, by rw [e]; exact g⟩)
    · next hs =>
      rw [ite_eq_right hs]
      have h2 := updS_ids σ pol r sel n hd.2.1 hnr
      have h0 : Upd (ids c) n n (ids c) [] := Upd.same hd.1
      -- the branch is not updated
      have other : ∀ R ∈ blks true c, Fate σ pol (blks true c ++ blksS true r) n
          ((updS σ pol sel r n).tears ++ (updS σ pol sel r n).log) R := fun R h =>
        .keep (List.mem_append_left _ h) fun ev he =>
          (OldNew.ne hd.2.2 hn.2 (Nat.le_refl n) (.inl (blks_id h)) (h2.log ev he)).symm
      split at hR
      · next ho =>
        rw [ite_eq_left ho]
        simp only [blksS, Bool.true_or, ite_true, List.mem_append] at hR ⊢
        exact hR.elim (other R') (fun hR => (updS_blks r sel n hd.2.1 hnr R' hR).right _ (Nat.le_refl n) (l1 := []) (by simp))
      · next ho =>
        rw [ite_eq_right ho]
        split at hR
        · next hq =>
          rw [ite_eq_left hq]
          simp only [blksS, Bool.true_or, ite_true, List.mem_append] at hR ⊢
          exact hR.elim (other R') (fun hR => (updS_blks r sel n hd.2.1 hnr R' hR).right _ (Nat.le_refl n) (l1 := []) (by simp))
        · next hq =>
          rw [ite_eq_right hq]
          simp only [blksS, Bool.true_or, ite_true]
          rw [List.append_assoc]
          exact (updS_blks r sel n hd.2.1 hnr R' hR).right _ (Nat.le_refl n) fun ev he =>
            OldNew.ne hd.2.2 hn.2 (Nat.le_refl n) (.inl (tears_ids c ev he)) (h2.mem _ (blksS_id hR))
end

end SvelteRender.Pkg09ControlFlow07
