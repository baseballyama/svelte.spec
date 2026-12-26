/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: where the blocks and the evaluations of a state
  come from, and the branch slots.

  * `sameKey_iff`: SameValueZero of branch keys is the equality of canonical forms, so an equivalence;
  * `upd_origin`, `post_origin`, `fin_origin`: a block after an operation is a block before it, updated by the
    same operation, or a new one;
  * `SlotOk`: the branches of a slot have different keys, a key block shows one branch, whose key is that of
    its last evaluation, and the new objects of legacy mode are different from each other.
-/
import SvelteRender.Pkg09ControlFlow07Blocks

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV JNum toBool sameValueZero strictEq typeOf objId eqNonNum)

/-! ## SameValueZero is an equivalence -/

/-- What SameValueZero compares (ECMA-262 7.2.11): an object is its identity, -0 is +0. -/
inductive Canon where
  | undef | null
  | bool (b : Bool)
  | num (x : JNum)
  | big (n : Int)
  | str (u : List UInt16)
  | sym (i : Nat)
  | intr (s : String)
  | obj (i : Nat)

def canon : JV → Canon
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num .negZero => .num (.fin 0)
  | .num x => .num x
  | .big n => .big n
  | .str u => .str u
  | .sym i => .sym i
  | .intr s => .intr s
  | .arr i _ | .arrOwn i _ _ | .set i _ | .map i _ | .plain i _ _ | .fn i _ _ | .proxy i _ => .obj i

theorem svz_iff (a b : JV) : sameValueZero a b = true ↔ canon a = canon b := by
  cases a with
  | num x =>
    cases b with
    | num y =>
      cases x <;> cases y <;> simp [sameValueZero, canon, JNum.eqv]
      · exact eq_comm
    | _ => cases x <;> simp [sameValueZero, eqNonNum, objId, canon]
  | _ =>
    cases b with
    | num y => cases y <;> simp [sameValueZero, eqNonNum, objId, canon]
    | _ => simp [sameValueZero, eqNonNum, objId, canon]

/-- What `sameKey` compares. -/
inductive KCanon where
  | idx (i : Nat) | els | val (c : Canon) | fresh (r : Nat)

def kcanon : K → KCanon
  | .idx i => .idx i
  | .els => .els
  | .val v => .val (canon v)
  | .fresh r => .fresh r

theorem sameKey_iff (a b : K) : sameKey a b = true ↔ kcanon a = kcanon b := by
  cases a <;> cases b <;> simp [sameKey, kcanon, svz_iff]

/-! ## The branches of a slot -/

/-- An element of [[Branches]] (sec-createbranchslot). -/
structure Br where
  b : Nat
  k : K
  out : Bool
  c : Inst

def Slot.list : Slot → List Br
  | .nil => []
  | .cons b k o c r => ⟨b, k, o, c⟩ :: r.list

/-- The branches that are not outroing. -/
def Slot.live (s : Slot) : List Br := s.list.filter (!·.out)

theorem list_snoc (b : Nat) (k : K) (c : Inst) : ∀ (s : Slot), (s.snoc b k c).list = s.list ++ [⟨b, k, false, c⟩]
  | .nil => rfl
  | .cons b' k' o c' r => by simp [Slot.snoc, Slot.list, list_snoc b k c r]

theorem list_ids : ∀ (s : Slot), ∀ x ∈ s.list, x.b ∈ idsS s ∧ ∀ y ∈ ids x.c, y ∈ idsS s
  | .nil => by simp [Slot.list]
  | .cons b k o c r => by
    intro x h
    simp only [Slot.list, List.mem_cons, idsS, List.mem_append] at h ⊢
    rcases h with rfl | h
    · exact ⟨.inl rfl, fun y hy => .inr (.inl hy)⟩
    · have := list_ids r x h
      exact ⟨.inr (.inr this.1), fun y hy => .inr (.inr (this.2 y hy))⟩

theorem bids_nodup : ∀ (s : Slot), (idsS s).Nodup → (s.list.map (·.b)).Nodup
  | .nil => by simp [Slot.list]
  | .cons b k o c r => by
    intro h
    simp only [idsS, List.nodup_cons, List.mem_append, not_or] at h
    simp only [Slot.list, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun x hx e => h.1.2 (e ▸ (list_ids r x hx).1), bids_nodup r (List.nodup_append.1 h.2).2.1⟩

/-- Step 1 of sec-updatebranchslot. -/
theorem find_some {k : K} : ∀ {s : Slot} {b : Nat}, s.find k = some b → ∃ x ∈ s.list, x.b = b ∧ sameKey x.k k = true
  | .nil, _ => by simp [Slot.find]
  | .cons b' k' o c r, b => by
    intro h
    simp only [Slot.find] at h
    simp only [Slot.list, List.mem_cons]
    split at h
    · next hk => cases h; exact ⟨_, .inl rfl, rfl, hk⟩
    · obtain ⟨x, hx, h1⟩ := find_some h; exact ⟨x, .inr hx, h1⟩

theorem find_none {k : K} : ∀ {s : Slot}, s.find k = none ↔ ∀ x ∈ s.list, sameKey x.k k = false
  | .nil => by simp [Slot.find, Slot.list]
  | .cons b' k' o c r => by
    simp only [Slot.find, Slot.list, List.mem_cons, forall_eq_or_imp]
    split
    · next hk => simp [hk]
    · next hk => simp [find_none (s := r), hk]

variable (σ : Store) (pol : Nat → Nat → Bool)

/-- The branches after steps 2 and 4 of sec-updatebranchslot are branches from before, with the same keys. -/
theorem updS_bk (sel : Option Nat) : ∀ (s : Slot) (n : Nat),
    ((updS σ pol sel s n).s.list.map fun x => (x.b, x.k)).Sublist (s.list.map fun x => (x.b, x.k))
  | .nil, n => by simp [updS, Slot.list]
  | .cons b k o c r, n => by
    simp only [updS]
    split
    · exact (updS_bk sel r _).cons_cons _
    · split
      · exact (updS_bk sel r _).cons_cons _
      · split
        · exact (updS_bk sel r _).cons_cons _
        · exact (updS_bk sel r _).cons _

theorem updS_live_none : ∀ (s : Slot) (n : Nat),
    (updS σ pol none s n).s.live.map (fun x => (x.b, x.k)) = s.live.map fun x => (x.b, x.k)
  | .nil, n => by simp [updS]
  | .cons b k o c r, n => by
    have ih := fun n => updS_live_none r n
    simp only [Slot.live] at ih
    cases o <;> simp [updS, Slot.live, Slot.list, ih]

theorem updS_live_some (b0 : Nat) : ∀ (s : Slot) (n : Nat),
    (updS σ pol (some b0) s n).s.live.map (fun x => (x.b, x.k)) = (s.list.filter (·.b == b0)).map fun x => (x.b, x.k)
  | .nil, n => by simp [updS, Slot.live, Slot.list]
  | .cons b k o c r, n => by
    have ih := fun n => updS_live_some b0 r n
    simp only [Slot.live] at ih
    by_cases h : b0 = b
    · subst h; simp [updS, Slot.live, Slot.list, ih]
    · have h' : ¬ b = b0 := fun e => h e.symm
      simp only [updS, Option.elim, beq_iff_eq, h, ite_false]
      split
      · simp [Slot.live, Slot.list, ih, h']
      · split <;> simp [Slot.live, Slot.list, ih, h']

theorem postS_list : ∀ (s : Slot),
    (postS σ s).1.list = s.list.map fun x => if x.out then x else { x with c := (post σ x.c).1 }
  | .nil => by simp [postS, Slot.list]
  | .cons b k o c r => by
    cases o <;> simp [postS, Slot.list, postS_list r]

theorem finS_list (y : Nat) : ∀ (s : Slot),
    (finS y s).1.list = (s.list.filter fun x => !(x.out && x.b == y)).map fun x => { x with c := (fin y x.c).1 }
  | .nil => by simp [finS, Slot.list]
  | .cons b k o c r => by
    simp only [finS, Slot.list, List.filter_cons]
    split
    · next h => simp [h, finS_list y r]
    · next h => simp [h, Slot.list, finS_list y r]

/-- The branch slot of a block: the keys of its branches are different (sec-updatebranchslot); the new object of
    a run in legacy mode is identified by the branch created for it; and a key block shows one branch, whose key
    is SameValueZero to that of the last evaluation (key.initial). -/
structure SlotOk (R : Rec) : Prop where
  dis : (R.slot.list.map fun x => kcanon x.k).Nodup
  fr : ∀ x ∈ R.slot.list, ∀ r, x.k = .fresh r → r = x.b
  key : ∀ l t, R.s = .key l t → R.has 0 = true → ∃ (m : Memo) (r b : Nat) (k : K),
    R.ms[0]?.join = some m ∧ sameKey k (keyOf l m.val r) = true ∧ R.slot.live.map (fun x => (x.b, x.k)) = [(b, k)]

theorem list_nodup_filter {α : Type} (f : α → Nat) {x : α} : ∀ {l : List α}, (l.map f).Nodup → x ∈ l →
    l.filter (f · == f x) = [x]
  | [], _, h => by simp at h
  | y :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.1 h with rfl | h
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
      intro z hz e; exact hn.1 z hz (by simpa using e)
    · rw [List.filter_cons_of_neg (by simpa using fun e => hn.1 x h e.symm)]
      exact list_nodup_filter f hn.2 h

theorem kcanon_keyOf_fresh {l : Bool} {v : JV} {r r' : Nat} (h : keyOf l v r = .fresh r') : r' = r := by
  unfold keyOf at h; split at h <;> cases h; rfl

theorem run_key_fresh {σ : Store} {p : Nat → Bool} {ms : List (Option Memo)} {s : Src} {r r' : Nat}
    (h : (s.run σ p ms r).key = .fresh r') : r' = r := by
  cases s with
  | key l t => exact kcanon_keyOf_fresh h
  | ifs ts => simp only [Src.run] at h; cases hc : (chain σ p 0 ts ms).sel <;> rw [hc] at h <;> cases h

theorem Rec.inst_inj {R R' : Rec} (h : R.inst = R'.inst) : R = R' := by
  cases R; cases R'; simp only [Rec.inst, Inst.block.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

/-- **UpdateBranchSlot keeps the slot in order.** -/
theorem SlotOk.upd {R R' : Rec} {n : Nat} (h : SlotOk R) (hn : (idsS R.slot).Nodup)
    (hl : ∀ x ∈ idsS R.slot, x < n) (e : R'.inst = (upd σ pol R.inst n).i) :
    SlotOk R' := by
  obtain ⟨id, s, has, frag, ms, slot⟩ := R
  dsimp only at hn hl
  have kbk : ∀ (l : List Br), l.map (fun x => kcanon x.k) = (l.map fun x => (x.b, x.k)).map (fun p => kcanon p.2) := by simp
  have dis' : ∀ sel n, ((updS σ pol sel slot n).s.list.map fun x => kcanon x.k).Nodup := by
    intro sel n; rw [kbk]; have := h.dis; rw [kbk] at this
    exact this.sublist ((updS_bk σ pol sel slot n).map _)
  have fr' : ∀ sel n, ∀ x ∈ (updS σ pol sel slot n).s.list, ∀ r, x.k = .fresh r → r = x.b := by
    intro sel n x hx r hr
    have := (updS_bk σ pol sel slot n).subset (List.mem_map_of_mem (f := fun x => (x.b, x.k)) hx)
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at e
    rw [← e.1]; exact h.fr y hy r (e.2.trans hr)
  simp only [Rec.inst, Pkg09ControlFlow07.upd] at e
  split at e
  · split at e
    · next b hb =>
      have e : R' = ⟨id, s, has, frag, _, _⟩ := Rec.inst_inj e
      subst e
      refine ⟨dis' _ _, fr' _ _, ?_⟩
      intro l t hs hh
      dsimp only at hs hh
      subst hs
      obtain ⟨x, hx, h1, h2⟩ := find_some hb
      refine ⟨t.e.run σ, n, x.b, x.k, rfl, h2, ?_⟩
      dsimp only
      rw [updS_live_some, ← h1, list_nodup_filter (·.b) (bids_nodup slot hn) hx]; rfl
    · next hb =>
      split at e
      · have e : R' = ⟨id, s, has, frag, _, _⟩ := Rec.inst_inj e
        subst e
        refine ⟨?_, ?_, ?_⟩
        · dsimp only
          rw [list_snoc, List.map_append, List.nodup_append]
          refine ⟨dis' _ _, by simp, ?_⟩
          intro a ha b hb' e
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
          subst e; subst hb'
          rw [kbk] at ha
          have := ((updS_bk σ pol (some n) slot _).map _).subset ha
          simp only [List.map_map, List.mem_map, Function.comp] at this
          obtain ⟨y, hy, e⟩ := this
          have := find_none.1 hb y hy
          rw [(sameKey_iff _ _).2 e] at this; cases this
        · intro x hx r hr
          dsimp only at hx
          rw [list_snoc, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact fr' _ _ x hx r hr
          · exact run_key_fresh hr
        · intro l t hs hh
          dsimp only at hs hh
          subst hs
          refine ⟨t.e.run σ, n, n, keyOf l (t.e.run σ).val n, rfl, (sameKey_iff _ _).2 rfl, ?_⟩
          dsimp only
          unfold Slot.live
          rw [list_snoc, List.filter_append, List.map_append]
          have := updS_live_some σ pol n slot (mount σ (frag (Src.run σ (pol id) ms n (.key l t)).sel) (n + 1)).n
          unfold Slot.live at this
          rw [this, List.filter_eq_nil_iff.2]
          · rfl
          · intro x hx hb'
            have hb' : x.b = n := by simpa using hb'
            have := hl _ (list_ids slot x hx).1; omega
      · next hh' =>
        have e : R' = ⟨id, s, has, frag, _, _⟩ := Rec.inst_inj e
        subst e
        refine ⟨dis' _ _, fr' _ _, ?_⟩
        intro l t hs hh
        dsimp only at hs hh
        subst hs
        exact absurd hh hh'
  · have e : R' = ⟨id, s, has, frag, _, _⟩ := Rec.inst_inj e
    subst e
    refine ⟨dis' _ _, fr' _ _, ?_⟩
    intro l t hs hh
    dsimp only at hs hh ⊢
    rw [updS_live_none]
    exact h.key l t hs hh

theorem SlotOk.post {R R' : Rec} (h : SlotOk R) (e : R'.inst = (post σ R.inst).1) : SlotOk R' := by
  obtain ⟨id, s, has, frag, ms, slot⟩ := R
  simp only [Rec.inst, Pkg09ControlFlow07.post] at e
  have e : R' = ⟨id, s, has, frag, ms, _⟩ := Rec.inst_inj e
  subst e
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [postS_list, List.map_map]
    have : ((fun x : Br => kcanon x.k) ∘ fun x : Br => if x.out then x else { x with c := (Pkg09ControlFlow07.post σ x.c).1 }) =
        fun x => kcanon x.k := by funext x; simp only [Function.comp]; split <;> rfl
    rw [this]; exact h.dis
  · intro x hx r hr
    dsimp only at hx
    rw [postS_list, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    cases ho : y.out <;> simp only [ho, Bool.false_eq_true, ite_true, ite_false] at hr ⊢ <;> exact h.fr y hy r hr
  · intro l t hs hh
    have := h.key l t hs hh
    dsimp only at this ⊢
    unfold Slot.live at this ⊢
    rw [postS_list, List.filter_map, List.map_map]
    have e1 : ((fun x : Br => !x.out) ∘ fun x : Br => if x.out then x else { x with c := (Pkg09ControlFlow07.post σ x.c).1 }) =
        fun x => !x.out := by funext x; simp only [Function.comp]; split <;> simp_all
    have e2 : ((fun x : Br => (x.b, x.k)) ∘ fun x : Br => if x.out then x else { x with c := (Pkg09ControlFlow07.post σ x.c).1 }) =
        fun x => (x.b, x.k) := by funext x; simp only [Function.comp]; split <;> rfl
    rw [e1, e2]; exact this

theorem SlotOk.fin {R R' : Rec} {y : Nat} (h : SlotOk R) (e : R'.inst = (fin y R.inst).1) : SlotOk R' := by
  obtain ⟨id, s, has, frag, ms, slot⟩ := R
  simp only [Rec.inst, Pkg09ControlFlow07.fin] at e
  have e : R' = ⟨id, s, has, frag, ms, _⟩ := Rec.inst_inj e
  subst e
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [finS_list, List.map_map]
    exact h.dis.sublist (List.filter_sublist.map _)
  · intro x hx r hr
    dsimp only at hx
    rw [finS_list, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact h.fr y (List.mem_filter.1 hy).1 r hr
  · intro l t hs hh
    have := h.key l t hs hh
    dsimp only at this ⊢
    unfold Slot.live at this ⊢
    rw [finS_list, List.filter_map, List.map_map, List.filter_filter]
    have e1 : (fun a : Br => ((fun x : Br => !x.out) ∘ fun x : Br => { x with c := (Pkg09ControlFlow07.fin y x.c).1 }) a && !(a.out && a.b == y)) =
        fun x => !x.out := by funext x; simp only [Function.comp]; cases x.out <;> simp
    rw [e1]; exact this

/-! ## Where the blocks come from -/

/-- Every block of a mounted fragment has a slot in order. -/
theorem mount_slotOk (all : Bool) : ∀ (t : Tpl) (n : Nat), ∀ R ∈ blks all (mount σ t n).i, SlotOk R := by
  intro t
  induction t with
  | nil => intro n R h; simp [mount, blks] at h
  | seq a b iha ihb =>
    intro n R h
    simp only [mount, blks, List.mem_append] at h
    exact h.elim (iha _ R) (ihb _ R)
  | dom a e => intro n R h; simp [mount, blks] at h
  | elem t o k ih => intro n R h; exact ih _ R h
  | eff pr nm e => intro n R h; cases pr <;> simp [mount, blks] at h
  | comp nm i body ih => intro n R h; exact ih _ _ R h
  | block s has frag ih =>
    intro n R h
    simp only [mount] at h
    split at h
    · simp only [blks, blksS, Bool.not_false, Bool.or_true, ite_true, List.append_nil, List.mem_cons] at h
      rcases h with rfl | h
      · refine ⟨by simp [Slot.list], ?_, ?_⟩
        · intro x hx r hr
          simp only [Slot.list, List.mem_singleton] at hx; subst hx
          exact run_key_fresh hr
        · intro l t hs hh
          dsimp only at hs; subst hs
          exact ⟨t.e.run σ, n + 1, n + 1, _, rfl, (sameKey_iff _ _).2 rfl, rfl⟩
      · exact ih _ _ R h
    · next hh' =>
      simp only [blks, blksS, List.mem_singleton] at h
      subst h
      refine ⟨by simp [Slot.list], by simp [Slot.list], ?_⟩
      intro l t hs hh
      dsimp only at hs; subst hs
      exact absurd hh hh'

mutual
theorem upd_le : ∀ (i : Inst) (n : Nat), n ≤ (upd σ pol i n).n
  | .nil, n => Nat.le_refl _
  | .seq a b, n => Nat.le_trans (upd_le a n) (upd_le b _)
  | .dom id a e m, n => by simp only [upd]; split <;> exact Nat.le_refl _
  | .elem id t o k, n => upd_le k n
  | .eff id p nm e m, n => by
    cases p <;> cases m <;> simp only [upd] <;> first | exact Nat.le_refl _ | (split <;> exact Nat.le_refl _)
  | .comp id nm v b, n => upd_le b n
  | .block id s has frag ms slot, n => by
    simp only [upd]
    split
    · split
      · exact Nat.le_trans (Nat.le_succ n) (updS_le slot _ _)
      · split
        · exact Nat.le_trans (Nat.le_trans (Nat.le_succ n) (mount_ids σ _ (n + 1)).le) (updS_le slot _ _)
        · exact Nat.le_trans (Nat.le_succ n) (updS_le slot _ _)
    · exact updS_le slot _ _
theorem updS_le : ∀ (s : Slot) (sel : Option Nat) (n : Nat), n ≤ (updS σ pol sel s n).n
  | .nil, sel, n => Nat.le_refl _
  | .cons b k o c r, sel, n => by
    simp only [updS]
    split
    · exact Nat.le_trans (upd_le c n) (updS_le r _ _)
    · split
      · exact updS_le r _ _
      · split <;> exact updS_le r _ _
end

/-- `R'` is a block of `old`, or the update of one, or a block of a fragment that is mounted. -/
def From (old : List Rec) (n : Nat) (R' : Rec) : Prop :=
  R' ∈ old ∨ (∃ R ∈ old, ∃ n0, n ≤ n0 ∧ R'.inst = (upd σ pol R.inst n0).i) ∨ ∃ t n0, R' ∈ blks true (mount σ t n0).i

variable {σ pol} in
theorem From.mono {old old' : List Rec} {n n' : Nat} {R' : Rec} (h : From σ pol old n R') (ho : ∀ R ∈ old, R ∈ old')
    (hn : n' ≤ n) : From σ pol old' n' R' := by
  rcases h with h | ⟨R, h, n0, h1, h2⟩ | h
  · exact .inl (ho _ h)
  · exact .inr (.inl ⟨R, ho R h, n0, by omega, h2⟩)
  · exact .inr (.inr h)

mutual
/-- **A block after a traversal** is a block that the traversal did not reach, a block that it updated, or a
    block of a fragment that it mounted. -/
theorem upd_origin : ∀ (i : Inst) (n : Nat), ∀ R' ∈ blks true (upd σ pol i n).i, From σ pol (blks true i) n R'
  | .nil, n => fun R' h => by simp [upd, blks] at h
  | .seq a b, n => fun R' h => by
    simp only [upd, blks, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (upd_origin a n R' h).mono (fun R h => List.mem_append_left _ h) (Nat.le_refl n)
    · exact (upd_origin b _ R' h).mono (fun R h => List.mem_append_right _ h) (upd_le σ pol a n)
  | .dom id a e m, n => fun R' h => by simp only [upd] at h; split at h <;> simp [blks] at h
  | .elem id t o k, n => fun R' h => upd_origin k n R' h
  | .eff id p nm e m, n => fun R' h => by
    cases p <;> cases m <;> simp only [upd] at h
    · simp [blks] at h
    · simp [blks] at h
    · simp [blks] at h
    · split at h <;> simp [blks] at h
  | .comp id nm v b, n => fun R' h => upd_origin b n R' h
  | .block id s has frag ms slot, n => fun R' h => by
    by_cases hs : R'.inst = (upd σ pol (.block id s has frag ms slot) n).i
    · exact .inr (.inl ⟨⟨id, s, has, frag, ms, slot⟩, by simp [blks], n, Nat.le_refl n, hs⟩)
    · have old : ∀ sel n1, n ≤ n1 → R' ∈ blksS true (updS σ pol sel slot n1).s →
          From σ pol (blks true (.block id s has frag ms slot)) n R' := fun sel n1 hn h =>
        (updS_origin slot sel n1 R' h).mono (fun R h => by simp only [blks]; exact List.mem_cons_of_mem _ h) hn
      have hs' : ∀ x : Rec, (upd σ pol (.block id s has frag ms slot) n).i = x.inst → R' ≠ x := fun x h e => hs (by rw [h, e])
      simp only [upd] at h hs'
      split at h
      · next hd =>
        rw [ite_eq_left hd] at hs'
        split at h
        · next b hb =>
          simp only [hb] at hs'
          simp only [blks, List.mem_cons] at h
          exact h.elim (fun h => absurd h (hs' _ rfl)) (old _ _ (Nat.le_succ n))
        · next hb =>
          simp only [hb] at hs'
          split at h
          · next hh =>
            rw [ite_eq_left hh] at hs'
            simp only [blks, List.mem_cons, blksS_snoc, List.mem_append] at h
            have := (mount_ids σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).le
            exact h.elim (fun h => absurd h (hs' _ rfl)) (fun h => h.elim (old _ _ (by omega)) (fun h => .inr (.inr ⟨_, _, h⟩)))
          · next hh =>
            rw [ite_eq_right hh] at hs'
            simp only [blks, List.mem_cons] at h
            exact h.elim (fun h => absurd h (hs' _ rfl)) (old _ _ (Nat.le_succ n))
      · next hd =>
        rw [ite_eq_right hd] at hs'
        simp only [blks, List.mem_cons] at h
        exact h.elim (fun h => absurd h (hs' _ rfl)) (old _ _ (Nat.le_refl n))
theorem updS_origin : ∀ (s : Slot) (sel : Option Nat) (n : Nat), ∀ R' ∈ blksS true (updS σ pol sel s n).s,
    From σ pol (blksS true s) n R'
  | .nil, sel, n => fun R' h => by simp [updS, blksS] at h
  | .cons b k o c r, sel, n => fun R' h => by
    have hl : ∀ n1, n ≤ n1 → R' ∈ blksS true (updS σ pol sel r n1).s → From σ pol (blksS true (.cons b k o c r)) n R' := fun n1 hn h =>
      (updS_origin r sel n1 R' h).mono (fun R h => by simp only [blksS]; exact List.mem_append_right _ h) hn
    have hc : R' ∈ blks true c → From σ pol (blksS true (.cons b k o c r)) n R' := fun h =>
      .inl (by simp only [blksS, Bool.true_or, ite_true]; exact List.mem_append_left _ h)
    simp only [updS] at h
    split at h
    · simp only [blksS, Bool.true_or, ite_true, List.mem_append] at h
      exact h.elim (fun h => (upd_origin c n R' h).mono
        (fun R h => by simp only [blksS, Bool.true_or, ite_true]; exact List.mem_append_left _ h) (Nat.le_refl n))
        (hl _ (upd_le σ pol c n))
    · split at h
      · simp only [blksS, Bool.true_or, ite_true, List.mem_append] at h; exact h.elim hc (hl n (Nat.le_refl n))
      · split at h
        · simp only [blksS, Bool.true_or, ite_true, List.mem_append] at h; exact h.elim hc (hl n (Nat.le_refl n))
        · exact hl n (Nat.le_refl n) h
end

mutual
/-- A block after the user effects is a block that they did not reach (in an outroing branch) or that they
    updated. -/
theorem post_origin : ∀ (i : Inst), ∀ R' ∈ blks true (post σ i).1,
    ∃ R ∈ blks true i, R' = R ∨ R'.inst = (post σ R.inst).1
  | .nil => fun R' h => by simp [post, blks] at h
  | .seq a b => fun R' h => by
    simp only [post, blks, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨R, h1, h2⟩ := post_origin a R' h; exact ⟨R, .inl h1, h2⟩
    · obtain ⟨R, h1, h2⟩ := post_origin b R' h; exact ⟨R, .inr h1, h2⟩
  | .dom .. => fun R' h => by simp [post, blks] at h
  | .elem _ _ _ k => fun R' h => post_origin k R' h
  | .eff id p nm e m => fun R' h => by
    cases p <;> cases m <;> simp only [post] at h
    · simp [blks] at h
    · split at h <;> simp [blks] at h
    · simp [blks] at h
    · simp [blks] at h
  | .comp _ _ _ b => fun R' h => post_origin b R' h
  | .block id s has frag ms slot => fun R' h => by
    simp only [post, blks, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨_, .inl rfl, .inr rfl⟩
    · obtain ⟨R, h1, h2⟩ := postS_origin slot R' h; exact ⟨R, .inr h1, h2⟩
theorem postS_origin : ∀ (s : Slot), ∀ R' ∈ blksS true (postS σ s).1,
    ∃ R ∈ blksS true s, R' = R ∨ R'.inst = (post σ R.inst).1
  | .nil => fun R' h => by simp [postS, blksS] at h
  | .cons b k o c r => fun R' h => by
    simp only [postS] at h
    simp only [blksS, Bool.true_or, ite_true, List.mem_append]
    split at h <;> simp only [blksS, Bool.true_or, ite_true, List.mem_append] at h
    · rcases h with h | h
      · exact ⟨R', .inl h, .inl rfl⟩
      · obtain ⟨R, h1, h2⟩ := postS_origin r R' h; exact ⟨R, .inr h1, h2⟩
    · rcases h with h | h
      · obtain ⟨R, h1, h2⟩ := post_origin c R' h; exact ⟨R, .inl h1, h2⟩
      · obtain ⟨R, h1, h2⟩ := postS_origin r R' h; exact ⟨R, .inr h1, h2⟩
end

mutual
/-- A block after the end of an outro. -/
theorem fin_origin (x : Nat) : ∀ (i : Inst), ∀ R' ∈ blks true (fin x i).1, ∃ R ∈ blks true i, R'.inst = (fin x R.inst).1
  | .nil => fun R' h => by simp [fin, blks] at h
  | .seq a b => fun R' h => by
    simp only [fin, blks, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨R, h1, h2⟩ := fin_origin x a R' h; exact ⟨R, .inl h1, h2⟩
    · obtain ⟨R, h1, h2⟩ := fin_origin x b R' h; exact ⟨R, .inr h1, h2⟩
  | .dom .. => fun R' h => by simp [fin, blks] at h
  | .elem _ _ _ k => fun R' h => fin_origin x k R' h
  | .eff .. => fun R' h => by simp [fin, blks] at h
  | .comp _ _ _ b => fun R' h => fin_origin x b R' h
  | .block id s has frag ms slot => fun R' h => by
    simp only [fin, blks, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨_, .inl rfl, rfl⟩
    · obtain ⟨R, h1, h2⟩ := finS_origin x slot R' h; exact ⟨R, .inr h1, h2⟩
theorem finS_origin (x : Nat) : ∀ (s : Slot), ∀ R' ∈ blksS true (finS x s).1, ∃ R ∈ blksS true s, R'.inst = (fin x R.inst).1
  | .nil => fun R' h => by simp [finS, blksS] at h
  | .cons b k o c r => fun R' h => by
    simp only [finS] at h
    simp only [blksS, Bool.true_or, ite_true, List.mem_append]
    split at h
    · obtain ⟨R, h1, h2⟩ := finS_origin x r R' h; exact ⟨R, .inr h1, h2⟩
    · simp only [blksS, Bool.true_or, ite_true, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨R, h1, h2⟩ := fin_origin x c R' h; exact ⟨R, .inl h1, h2⟩
      · obtain ⟨R, h1, h2⟩ := finS_origin x r R' h; exact ⟨R, .inr h1, h2⟩
end

/-! ## The other evaluations -/

mutual
/-- The evaluations that a rendered fragment keeps, those of the tests of its blocks excepted. -/
def mems : Inst → List (Ex × Memo)
  | .nil => []
  | .seq a b => mems a ++ mems b
  | .dom _ _ e m => [(e, m)]
  | .elem _ _ _ k => mems k
  | .eff _ _ _ e m => (m.map fun m => (e, m)).toList
  | .comp _ _ _ b => mems b
  | .block _ _ _ _ _ s => memsS s
def memsS : Slot → List (Ex × Memo)
  | .nil => []
  | .cons _ _ _ c r => mems c ++ memsS r
end

theorem memsS_snoc (b : Nat) (k : K) (c : Inst) : ∀ (s : Slot), memsS (s.snoc b k c) = memsS s ++ mems c
  | .nil => by simp [Slot.snoc, memsS]
  | .cons b' k' o c' r => by simp [Slot.snoc, memsS, memsS_snoc b k c r]

theorem mount_mems : ∀ (t : Tpl) (n : Nat), ∀ p ∈ mems (mount σ t n).i, p.2 = p.1.run σ := by
  intro t
  induction t with
  | nil => intro n p h; simp [mount, mems] at h
  | seq a b iha ihb => intro n p h; simp only [mount, mems, List.mem_append] at h; exact h.elim (iha _ p) (ihb _ p)
  | dom a e => intro n p h; simp only [mount, mems, List.mem_singleton] at h; subst h; rfl
  | elem t o k ih => intro n p h; exact ih _ p h
  | eff pr nm e => intro n p h; cases pr <;> simp [mount, mems] at h; subst h; rfl
  | comp nm i body ih => intro n p h; exact ih _ _ p h
  | block s has frag ih =>
    intro n p h
    simp only [mount] at h
    split at h
    · simp only [mems, memsS, List.append_nil] at h; exact ih _ _ p h
    · simp [mems, memsS] at h

mutual
theorem upd_mems : ∀ (i : Inst) (n : Nat), ∀ p ∈ mems (upd σ pol i n).i, p ∈ mems i ∨ p.2 = p.1.run σ
  | .nil, n => fun p h => .inl h
  | .seq a b, n => fun p h => by
    simp only [upd, mems, List.mem_append] at h ⊢
    exact h.elim (fun h => (upd_mems a _ p h).imp .inl id) (fun h => (upd_mems b _ p h).imp .inr id)
  | .dom id a e m, n => fun p h => by
    simp only [upd] at h
    split at h
    · simp only [mems, List.mem_singleton] at h; subst h; exact .inr rfl
    · exact .inl h
  | .elem id t o k, n => fun p h => upd_mems k n p h
  | .eff id pr nm e m, n => fun p h => by
    cases pr <;> cases m <;> simp only [upd] at h
    · exact .inl h
    · exact .inl h
    · exact .inl h
    · split at h
      · simp [mems] at h; subst h; exact .inr rfl
      · exact .inl h
  | .comp id nm v b, n => fun p h => upd_mems b n p h
  | .block id s has frag ms slot, n => fun p h => by
    simp only [upd] at h
    split at h
    · split at h
      · exact updS_mems slot _ _ p h
      · split at h
        · simp only [mems, memsS_snoc, List.mem_append] at h
          exact h.elim (updS_mems slot _ _ p) (fun h => .inr (mount_mems σ _ _ p h))
        · exact updS_mems slot _ _ p h
    · exact updS_mems slot _ _ p h
theorem updS_mems : ∀ (s : Slot) (sel : Option Nat) (n : Nat), ∀ p ∈ memsS (updS σ pol sel s n).s, p ∈ memsS s ∨ p.2 = p.1.run σ
  | .nil, sel, n => fun p h => .inl h
  | .cons b k o c r, sel, n => fun p h => by
    simp only [updS] at h
    simp only [memsS, List.mem_append]
    split at h
    · simp only [memsS, List.mem_append] at h
      exact h.elim (fun h => (upd_mems c _ p h).imp .inl id) (fun h => (updS_mems r _ _ p h).imp .inr id)
    · split at h
      · simp only [memsS, List.mem_append] at h
        exact h.elim (fun h => .inl (.inl h)) (fun h => (updS_mems r _ _ p h).imp .inr id)
      · split at h
        · simp only [memsS, List.mem_append] at h
          exact h.elim (fun h => .inl (.inl h)) (fun h => (updS_mems r _ _ p h).imp .inr id)
        · exact (updS_mems r _ _ p h).imp .inr id
end

mutual
theorem post_mems : ∀ (i : Inst), ∀ p ∈ mems (post σ i).1, p ∈ mems i ∨ p.2 = p.1.run σ
  | .nil => fun p h => .inl h
  | .seq a b => fun p h => by
    simp only [post, mems, List.mem_append] at h ⊢
    exact h.elim (fun h => (post_mems a p h).imp .inl id) (fun h => (post_mems b p h).imp .inr id)
  | .dom id a e m => fun p h => .inl h
  | .elem id t o k => fun p h => post_mems k p h
  | .eff id pr nm e m => fun p h => by
    cases pr <;> cases m <;> simp only [post] at h
    · simp [mems] at h; subst h; exact .inr rfl
    · split at h
      · simp [mems] at h; subst h; exact .inr rfl
      · exact .inl h
    · exact .inl h
    · exact .inl h
  | .comp id nm v b => fun p h => post_mems b p h
  | .block id s has frag ms slot => fun p h => postS_mems slot p h
theorem postS_mems : ∀ (s : Slot), ∀ p ∈ memsS (postS σ s).1, p ∈ memsS s ∨ p.2 = p.1.run σ
  | .nil => fun p h => .inl h
  | .cons b k o c r => fun p h => by
    simp only [postS] at h
    simp only [memsS, List.mem_append]
    split at h <;> simp only [memsS, List.mem_append] at h
    · exact h.elim (fun h => .inl (.inl h)) (fun h => (postS_mems r p h).imp .inr id)
    · exact h.elim (fun h => (post_mems c p h).imp .inl id) (fun h => (postS_mems r p h).imp .inr id)
end

mutual
theorem fin_mems (x : Nat) : ∀ (i : Inst), ∀ p ∈ mems (fin x i).1, p ∈ mems i
  | .nil => fun p h => h
  | .seq a b => fun p h => by
    simp only [fin, mems, List.mem_append] at h ⊢
    exact h.imp (fin_mems x a p) (fin_mems x b p)
  | .dom .. => fun p h => h
  | .elem _ _ _ k => fun p h => fin_mems x k p h
  | .eff .. => fun p h => h
  | .comp _ _ _ b => fun p h => fin_mems x b p h
  | .block _ _ _ _ _ s => fun p h => finS_mems x s p h
theorem finS_mems (x : Nat) : ∀ (s : Slot), ∀ p ∈ memsS (finS x s).1, p ∈ memsS s
  | .nil => fun p h => h
  | .cons b k o c r => fun p h => by
    simp only [finS] at h
    simp only [memsS, List.mem_append]
    split at h
    · exact .inr (finS_mems x r p h)
    · simp only [memsS, List.mem_append] at h; exact h.imp (fin_mems x c p) (finS_mems x r p)
end

end SvelteRender.Pkg09ControlFlow07
