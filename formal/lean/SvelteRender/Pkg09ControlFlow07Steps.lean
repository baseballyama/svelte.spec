/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: the part of a flush that belongs to one block.

  `flush_part`: when a block runs in a flush, the flush applies to it exactly the step of the machine for a
  block (`upd`, then `post`), and everything else that the flush does is about other identities (`Within`).
  `updS_sel`, `updS_drop`, `updS_out` say the same of the branches of a slot.
-/
import SvelteRender.Pkg09ControlFlow07Inv

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

/-- The events `a` are a part of the log `l`, and the rest of `l` is not about the identities `xs`. -/
def Within (xs : List Nat) (a l : List Ev) : Prop :=
  ∃ l1 l2, l = l1 ++ (a ++ l2) ∧ (∀ ev ∈ l1, ev.id ∉ xs) ∧ ∀ ev ∈ l2, ev.id ∉ xs

theorem Within.refl (xs : List Nat) (a : List Ev) : Within xs a a := ⟨[], [], by simp, by simp, by simp⟩

theorem Within.frame {xs : List Nat} {a l : List Ev} (h : Within xs a l) {l1 l2 : List Ev} (h1 : ∀ ev ∈ l1, ev.id ∉ xs)
    (h2 : ∀ ev ∈ l2, ev.id ∉ xs) : Within xs a (l1 ++ (l ++ l2)) := by
  obtain ⟨m1, m2, rfl, h3, h4⟩ := h
  refine ⟨l1 ++ m1, m2 ++ l2, by simp, ?_, ?_⟩
  · intro ev he; exact (List.mem_append.1 he).elim (h1 ev) (h3 ev)
  · intro ev he; exact (List.mem_append.1 he).elim (h4 ev) (h2 ev)

theorem Within.left {xs : List Nat} {a l : List Ev} (h : Within xs a l) {l2 : List Ev} (h2 : ∀ ev ∈ l2, ev.id ∉ xs) :
    Within xs a (l ++ l2) := by simpa using h.frame (l1 := []) (by simp) h2

theorem Within.right {xs : List Nat} {a l : List Ev} (h : Within xs a l) {l1 : List Ev} (h1 : ∀ ev ∈ l1, ev.id ∉ xs) :
    Within xs a (l1 ++ l) := by simpa using h.frame (l2 := []) h1 (by simp)

theorem Within.trans {xs ys : List Nat} {a b l : List Ev} (h : Within xs a b) (h' : Within ys b l) (hs : ∀ x ∈ xs, x ∈ ys) :
    Within xs a l := by
  obtain ⟨m1, m2, rfl, h3, h4⟩ := h'
  exact h.frame (fun ev he hx => h3 ev he (hs _ hx)) (fun ev he hx => h4 ev he (hs _ hx))

/-- The events about one identity. -/
def about (x : Nat) (l : List Ev) : List Ev := l.filter (·.id == x)

theorem about_append (x : Nat) (l l' : List Ev) : about x (l ++ l') = about x l ++ about x l' := List.filter_append ..

theorem about_nil {x : Nat} {l : List Ev} (h : ∀ ev ∈ l, ev.id ≠ x) : about x l = [] := by
  unfold about; rw [List.filter_eq_nil_iff]; exact fun ev he e => h ev he (by simpa using e)

theorem Within.about {xs : List Nat} {a l : List Ev} (h : Within xs a l) {x : Nat} (hx : x ∈ xs) : about x l = about x a := by
  obtain ⟨m1, m2, rfl, h3, h4⟩ := h
  rw [about_append, about_append, about_nil (fun ev he e => h3 ev he (e ▸ hx)), about_nil (l := m2) (fun ev he e => h4 ev he (e ▸ hx))]
  simp

variable (σ : Store) (pol : Nat → Nat → Bool)

/-! ## The traversal -/

/-- The block `R'` is the block `R` after its own step, and the rest of the log `l` is about others. -/
def Step (n : Nat) (R R' : Rec) (l : List Ev) : Prop :=
  ∃ n0, n ≤ n0 ∧ R'.inst = (upd σ pol R.inst n0).i ∧ Within (ids R.inst) (upd σ pol R.inst n0).log l

variable {σ pol} in
theorem Step.frame {n n' : Nat} {R R' : Rec} {l l1 l2 : List Ev} (h : Step σ pol n R R' l) (hn : n' ≤ n)
    (h1 : ∀ ev ∈ l1, ev.id ∉ ids R.inst) (h2 : ∀ ev ∈ l2, ev.id ∉ ids R.inst) : Step σ pol n' R R' (l1 ++ (l ++ l2)) := by
  obtain ⟨n0, a, b, c⟩ := h
  exact ⟨n0, by omega, b, c.frame h1 h2⟩

mutual
/-- **A block that is still rendered after a traversal has made its own step**, and the rest of the traversal is
    about other identities. -/
theorem upd_step : ∀ (i : Inst) (n : Nat), (ids i).Nodup → (∀ x ∈ ids i, x < n) →
    ∀ R ∈ blks true i, ∀ R' ∈ blks false (upd σ pol i n).i, R'.id = R.id → Step σ pol n R R' (upd σ pol i n).log
  | .nil, n => fun _ _ R h => by simp [blks] at h
  | .seq a b, n => fun h hn R hR R' hR' e => by
    simp only [ids] at h hn
    have hd := List.nodup_append.1 h
    have hna := fun x hx => hn x (List.mem_append_left _ hx)
    have ha := upd_ids σ pol a n hd.1 hna
    have hnb : ∀ x ∈ ids b, x < (upd σ pol a n).n := fun x hx => Nat.lt_of_lt_of_le (hn x (List.mem_append_right _ hx)) ha.le
    have hb := upd_ids σ pol b (upd σ pol a n).n hd.2.1 hnb
    simp only [upd, blks, List.mem_append] at hR hR' ⊢
    rcases hR with hR | hR <;> rcases hR' with hR' | hR'
    · have := (upd_step a n hd.1 hna R hR R' hR' e).frame (l1 := []) (l2 := (upd σ pol b (upd σ pol a n).n).log) (Nat.le_refl n) (by simp)
        (fun ev he hx => (OldNew.ne hd.2.2 hn ha.le (.inl (blks_ids true a R hR _ hx)) (hb.log ev he)) rfl)
      simpa using this
    · exact absurd e.symm (OldNew.ne hd.2.2 hn ha.le (.inl (blks_id hR)) (hb.mem _ (blks_id hR')))
    · exact absurd e (OldNew.ne (n2 := 0) hd.2.2 hn ha.le (ha.mem _ (blks_id hR')) (.inl (blks_id hR)))
    · have := (upd_step b _ hd.2.1 hnb R hR R' hR' e).frame (l1 := (upd σ pol a n).log) (l2 := []) ha.le
        (fun ev he hx => (OldNew.ne (n2 := 0) hd.2.2 hn ha.le (ha.log ev he) (.inl (blks_ids true b R hR _ hx))) rfl) (by simp)
      simpa using this
  | .dom .., n => fun _ _ R h => by simp [blks] at h
  | .elem id t o k, n => fun h hn R hR R' hR' e => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    exact upd_step k n h.2 hn.2 R hR R' hR' e
  | .eff .., n => fun _ _ R h => by simp [blks] at h
  | .comp id nm v b, n => fun h hn R hR R' hR' e => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    exact upd_step b n h.2 hn.2 R hR R' hR' e
  | .block id s has frag ms slot, n => fun h hn R hR R' hR' e => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    simp only [blks, List.mem_cons] at hR
    -- the block itself
    have self : ∀ x : Rec, x.id = id → x.inst = (upd σ pol (.block id s has frag ms slot) n).i → R' = x →
        Step σ pol n R R' (upd σ pol (.block id s has frag ms slot) n).log := by
      intro x hx hi e'
      subst e'
      rcases hR with rfl | hR
      · exact ⟨n, Nat.le_refl n, hi, Within.refl _ _⟩
      · exact absurd (by rw [← hx, e]; exact blksS_id hR) h.1
    -- a block in the slot
    have deep : ∀ sel n1 (l1 : List Ev), n ≤ n1 → (∀ ev ∈ l1, ev.id = id ∨ n ≤ ev.id) →
        R' ∈ blksS false (updS σ pol sel slot n1).s →
        Step σ pol n R R' (l1 ++ ((updS σ pol sel slot n1).tears ++ (updS σ pol sel slot n1).log)) := by
      intro sel n1 l1 hn1 hl1 hR'
      have hlt : ∀ x ∈ idsS slot, x < n1 := fun x hx => Nat.lt_of_lt_of_le (hn.2 x hx) hn1
      have hu := updS_ids σ pol slot sel n1 h.2 hlt
      rcases hR with rfl | hR
      · rcases hu.mem _ (blksS_id hR') with hx | hx
        · rw [e] at hx; exact absurd hx h.1
        · rw [e] at hx; have := hn.1; dsimp only at hx; omega
      · have hs := updS_step slot sel n1 h.2 hlt R hR R' hR' e
        have := hs.2.frame (l1 := l1 ++ (updS σ pol sel slot n1).tears) (l2 := []) hn1 (fun ev he hx => by
          rcases List.mem_append.1 he with he | he
          case inr => exact hs.1 ev he hx
          have hx := blksS_ids true slot R hR _ hx
          rcases hl1 ev he with h1 | h1
          · rw [h1] at hx; exact h.1 hx
          · have := hn.2 _ hx; omega) (by simp)
        simpa using this
    -- a block of a new branch
    have new : ∀ t, R' ∈ blks false (mount σ t (n + 1)).i → False := by
      intro t hR'
      have h1 := (mount_ids σ t (n + 1)).mem _ (blks_id hR')
      rw [e] at h1
      rcases hR with rfl | hR
      · have := hn.1; dsimp only at h1; omega
      · have := hn.2 _ (blksS_id hR); omega
    simp only [upd] at hR' self ⊢
    have hrl : ∀ evs, ∀ ev ∈ runLog id evs, ev.id = id ∨ n ≤ ev.id := fun evs ev he => .inl (runLog_ids _ _ ev he)
    split at hR'
    · next hd =>
      rw [ite_eq_left hd] at self ⊢
      split at hR'
      · next b hb =>
        simp only [hb] at self
        simp only [blks, List.mem_cons] at hR'
        exact hR'.elim (self _ rfl rfl) (deep _ _ _ (Nat.le_succ n) (hrl _))
      · next hb =>
        simp only [hb] at self
        split at hR'
        · next hh =>
          rw [ite_eq_left hh] at self ⊢
          simp only [blks, List.mem_cons, blksS_snoc, List.mem_append] at hR'
          have hm := mount_ids σ (frag (s.run σ (pol id) ms n).sel) (n + 1)
          rcases hR' with hR' | hR' | hR'
          · exact self _ rfl rfl hR'
          · have := deep _ _ (runLog id (s.run σ (pol id) ms n).evs ++ (mount σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).log)
              (Nat.le_trans (Nat.le_succ n) hm.le)
              (fun ev he => (List.mem_append.1 he).elim (hrl _ ev) (fun he => .inr (by have := hm.log ev he; omega))) hR'
            simpa using this
          · exact (new _ hR').elim
        · next hh =>
          rw [ite_eq_right hh] at self ⊢
          simp only [blks, List.mem_cons] at hR'
          exact hR'.elim (self _ rfl rfl) (deep _ _ _ (Nat.le_succ n) (hrl _))
    · next hd =>
      rw [ite_eq_right hd] at self ⊢
      simp only [blks, List.mem_cons] at hR'
      refine hR'.elim (self _ rfl rfl) (fun hR' => ?_)
      simpa using deep none n [] (Nat.le_refl n) (by simp) hR'
theorem updS_step : ∀ (s : Slot) (sel : Option Nat) (n : Nat), (idsS s).Nodup → (∀ x ∈ idsS s, x < n) →
    ∀ R ∈ blksS true s, ∀ R' ∈ blksS false (updS σ pol sel s n).s, R'.id = R.id →
      (∀ ev ∈ (updS σ pol sel s n).tears, ev.id ∉ ids R.inst) ∧ Step σ pol n R R' (updS σ pol sel s n).log
  | .nil, sel, n => fun _ _ R h => by simp [blksS] at h
  | .cons b k o c r, sel, n => fun h hn R hR R' hR' e => by
    simp only [idsS, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hd := List.nodup_append.1 h.2
    have hnc := fun x hx => hn.2 x (List.mem_append_left _ hx)
    have hnr := fun x hx => hn.2 x (List.mem_append_right _ hx)
    simp only [blksS, Bool.true_or, ite_true, List.mem_append] at hR
    simp only [updS] at hR' ⊢
    split at hR'
    · next hs =>
      rw [ite_eq_left hs]
      have h1 := upd_ids σ pol c n hd.1 hnc
      have hnr' : ∀ x ∈ idsS r, x < (upd σ pol c n).n := fun x hx => Nat.lt_of_lt_of_le (hnr x hx) h1.le
      have h2 := updS_ids σ pol r sel (upd σ pol c n).n hd.2.1 hnr'
      simp only [blksS, Bool.not_false, Bool.or_true, ite_true, List.mem_append] at hR' ⊢
      rcases hR with hR | hR <;> rcases hR' with hR' | hR'
      · refine ⟨fun ev he hx => ?_, ?_⟩
        · exact (OldNew.ne hd.2.2 hn.2 h1.le (.inl (blks_ids true c R hR _ hx)) (h2.log ev (List.mem_append_left _ he))) rfl
        · have := (upd_step c n hd.1 hnc R hR R' hR' e).frame (l1 := []) (l2 := (updS σ pol sel r (upd σ pol c n).n).log)
            (Nat.le_refl n) (by simp) (fun ev he hx =>
              (OldNew.ne hd.2.2 hn.2 h1.le (.inl (blks_ids true c R hR _ hx)) (h2.log ev (List.mem_append_right _ he))) rfl)
          simpa using this
      · exact absurd e.symm (OldNew.ne hd.2.2 hn.2 h1.le (.inl (blks_id hR)) (h2.mem _ (blksS_id hR')))
      · exact absurd e (OldNew.ne (n2 := 0) hd.2.2 hn.2 h1.le (h1.mem _ (blks_id hR')) (.inl (blksS_id hR)))
      · have hs := updS_step r sel _ hd.2.1 hnr' R hR R' hR' e
        refine ⟨hs.1, ?_⟩
        have := hs.2.frame (l1 := (upd σ pol c n).log) (l2 := []) h1.le (fun ev he hx =>
          (OldNew.ne (n2 := 0) hd.2.2 hn.2 h1.le (h1.log ev he) (.inl (blksS_ids true r R hR _ hx))) rfl) (by simp)
        simpa using this
    · next hs =>
      rw [ite_eq_right hs]
      have h2 := updS_ids σ pol r sel n hd.2.1 hnr
      have contra : R ∈ blks true c → R' ∈ blksS false (updS σ pol sel r n).s → False := fun hR hR' =>
        (OldNew.ne hd.2.2 hn.2 (Nat.le_refl n) (.inl (blks_id hR)) (h2.mem _ (blksS_id hR'))) e.symm
      split at hR'
      · next ho =>
        rw [ite_eq_left ho]
        simp only [blksS, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, List.nil_append] at hR' ⊢
        exact hR.elim (fun hR => (contra hR hR').elim) (fun hR => updS_step r sel n hd.2.1 hnr R hR R' hR' e)
      · next ho =>
        rw [ite_eq_right ho]
        split at hR'
        · next hq =>
          rw [ite_eq_left hq]
          simp only [blksS, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, List.nil_append] at hR' ⊢
          exact hR.elim (fun hR => (contra hR hR').elim) (fun hR => updS_step r sel n hd.2.1 hnr R hR R' hR' e)
        · next hq =>
          rw [ite_eq_right hq]
          refine hR.elim (fun hR => (contra hR hR').elim) (fun hR => ?_)
          have hs := updS_step r sel n hd.2.1 hnr R hR R' hR' e
          refine ⟨fun ev he hx => ?_, hs.2⟩
          rcases List.mem_append.1 he with he | he
          · exact (OldNew.ne (n1 := n) (n2 := 0) hd.2.2 hn.2 (Nat.le_refl n) (.inl (tears_ids c ev he)) (.inl (blksS_ids true r R hR _ hx))) rfl
          · exact hs.1 ev he hx
end

/-- A block that runs in a mount is rendered. -/
theorem mount_begin (b : Nat) : ∀ (t : Tpl) (n : Nat), ∀ ev ∈ (mount σ t n).log, isB b ev = true →
    ∃ R' ∈ blks false (mount σ t n).i, R'.id = b := by
  intro t
  induction t with
  | nil => intro n ev h _; simp [mount] at h
  | seq a c iha ihc =>
    intro n ev h hb
    simp only [mount, blks, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨R, h1, h2⟩ := iha n ev h hb; exact ⟨R, .inl h1, h2⟩
    · obtain ⟨R, h1, h2⟩ := ihc _ ev h hb; exact ⟨R, .inr h1, h2⟩
  | dom a e => intro n ev h hb; simp only [mount, List.mem_singleton] at h; subst h; cases hb
  | elem t o k ih => intro n ev h hb; exact ih _ ev h hb
  | eff p nm e => intro n ev h hb; cases p <;> simp [mount] at h; subst h; cases hb
  | comp nm i body ih =>
    intro n ev h hb
    simp only [mount, List.mem_cons] at h
    rcases h with rfl | h
    · cases hb
    · exact ih _ _ ev h hb
  | block s has frag ih =>
    intro n ev h hb
    have hrl : ∀ evs, ev ∈ runLog n evs → n = b := fun evs h => (runLog_ids _ _ ev h).symm.trans (isB_id hb)
    simp only [mount] at h ⊢
    split at h
    · next hh =>
      rw [ite_eq_left hh]
      simp only [blks, blksS, Bool.not_false, Bool.or_true, ite_true, List.append_nil, List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h
      · exact ⟨_, .inl rfl, hrl _ h⟩
      · obtain ⟨R, h1, h2⟩ := ih _ _ ev h hb; exact ⟨R, .inr h1, h2⟩
    · next hh =>
      rw [ite_eq_right hh]
      exact ⟨_, by simp only [blks]; exact List.mem_cons_self, hrl _ h⟩

mutual
/-- A block that runs is rendered after the traversal. -/
theorem upd_begin (b : Nat) : ∀ (i : Inst) (n : Nat), ∀ ev ∈ (upd σ pol i n).log, isB b ev = true →
    ∃ R' ∈ blks false (upd σ pol i n).i, R'.id = b
  | .nil, n => fun ev h _ => by simp [upd] at h
  | .seq a c, n => fun ev h hb => by
    simp only [upd, blks, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨R, h1, h2⟩ := upd_begin b a n ev h hb; exact ⟨R, .inl h1, h2⟩
    · obtain ⟨R, h1, h2⟩ := upd_begin b c _ ev h hb; exact ⟨R, .inr h1, h2⟩
  | .dom .., n => fun ev h hb => by
    simp only [upd] at h; split at h <;> simp at h; subst h; cases hb
  | .elem id t o k, n => fun ev h hb => upd_begin b k n ev h hb
  | .eff id p nm e m, n => fun ev h hb => by
    cases p <;> cases m <;> simp only [upd] at h
    · simp at h
    · simp at h
    · simp at h
    · split at h <;> simp at h; rcases h with rfl | rfl <;> cases hb
  | .comp id nm v c, n => fun ev h hb => upd_begin b c n ev h hb
  | .block id s has frag ms slot, n => fun ev h hb => by
    have hrl : ∀ evs, ev ∈ runLog id evs → id = b := fun evs h => (runLog_ids _ _ ev h).symm.trans (isB_id hb)
    simp only [upd] at h ⊢
    split at h
    · next hd =>
      rw [ite_eq_left hd]
      split at h
      · next b' hb' =>
        simp only [List.mem_append, blks, List.mem_cons] at h ⊢
        rcases h with h | h
        · exact ⟨_, .inl rfl, hrl _ h⟩
        · obtain ⟨R, h1, h2⟩ := updS_begin b slot _ _ ev h hb; exact ⟨R, .inr h1, h2⟩
      · next hb' =>
        split at h
        · next hh =>
          rw [ite_eq_left hh]
          simp only [List.mem_append, blks, List.mem_cons, blksS_snoc] at h ⊢
          rcases h with h | h | h
          · exact ⟨_, .inl rfl, hrl _ h⟩
          · obtain ⟨R, h1, h2⟩ := mount_begin σ b _ _ ev h hb; exact ⟨R, .inr (.inr h1), h2⟩
          · obtain ⟨R, h1, h2⟩ := updS_begin b slot _ _ ev h hb; exact ⟨R, .inr (.inl h1), h2⟩
        · next hh =>
          rw [ite_eq_right hh]
          simp only [List.mem_append, blks, List.mem_cons] at h ⊢
          rcases h with h | h
          · exact ⟨_, .inl rfl, hrl _ h⟩
          · obtain ⟨R, h1, h2⟩ := updS_begin b slot _ _ ev h hb; exact ⟨R, .inr h1, h2⟩
    · next hd =>
      rw [ite_eq_right hd]
      simp only [List.mem_append, blks, List.mem_cons] at h ⊢
      obtain ⟨R, h1, h2⟩ := updS_begin b slot _ _ ev h hb; exact ⟨R, .inr h1, h2⟩
theorem updS_begin (b : Nat) : ∀ (s : Slot) (sel : Option Nat) (n : Nat), ∀ ev,
    ev ∈ (updS σ pol sel s n).tears ∨ ev ∈ (updS σ pol sel s n).log → isB b ev = true →
    ∃ R' ∈ blksS false (updS σ pol sel s n).s, R'.id = b
  | .nil, sel, n => fun ev h _ => by simp [updS] at h
  | .cons b' k o c r, sel, n => fun ev h hb => by
    simp only [updS] at h ⊢
    split at h
    · next hs =>
      rw [ite_eq_left hs]
      simp only [List.mem_append, blksS, Bool.not_false, Bool.or_true, ite_true] at h ⊢
      rcases h with h | h | h
      · obtain ⟨R, h1, h2⟩ := updS_begin b r sel _ ev (.inl h) hb; exact ⟨R, .inr h1, h2⟩
      · obtain ⟨R, h1, h2⟩ := upd_begin b c _ ev h hb; exact ⟨R, .inl h1, h2⟩
      · obtain ⟨R, h1, h2⟩ := updS_begin b r sel _ ev (.inr h) hb; exact ⟨R, .inr h1, h2⟩
    · next hs =>
      rw [ite_eq_right hs]
      split at h
      · next ho =>
        rw [ite_eq_left ho]
        obtain ⟨R, h1, h2⟩ := updS_begin b r sel _ ev h hb
        exact ⟨R, by simpa [blksS] using h1, h2⟩
      · next ho =>
        rw [ite_eq_right ho]
        split at h
        · next hq =>
          rw [ite_eq_left hq]
          obtain ⟨R, h1, h2⟩ := updS_begin b r sel _ ev h hb
          exact ⟨R, by simpa [blksS] using h1, h2⟩
        · next hq =>
          rw [ite_eq_right hq]
          simp only [List.mem_append] at h
          have ht : ev ∉ tears c := fun h => by obtain ⟨_, _, rfl⟩ := tears_noB c ev h; cases hb
          exact updS_begin b r sel _ ev (h.imp (fun h => h.resolve_left ht) id) hb
end

/-! ## The user effects -/

mutual
/-- The user effects of a block that is not in an outroing branch. -/
theorem post_step : ∀ (i : Inst), (ids i).Nodup → ∀ R ∈ blks false i, ∃ R' ∈ blks false (post σ i).1,
    R'.inst = (post σ R.inst).1 ∧ Within (ids R.inst) (post σ R.inst).2 (post σ i).2
  | .nil => fun _ R h => by simp [blks] at h
  | .seq a b => fun h R hR => by
    simp only [ids] at h
    have hd := List.nodup_append.1 h
    simp only [post, blks, List.mem_append] at hR ⊢
    rcases hR with hR | hR
    · obtain ⟨R', h1, h2, h3⟩ := post_step a hd.1 R hR
      exact ⟨R', .inl h1, h2, h3.left fun ev he hx => hd.2.2 _ (blks_ids false a R hR _ hx) _ ((post_ids σ b).2 ev he) rfl⟩
    · obtain ⟨R', h1, h2, h3⟩ := post_step b hd.2.1 R hR
      exact ⟨R', .inr h1, h2, h3.right fun ev he hx => hd.2.2 _ ((post_ids σ a).2 ev he) _ (blks_ids false b R hR _ hx) rfl⟩
  | .dom .. => fun _ R h => by simp [blks] at h
  | .elem _ _ _ k => fun h R hR => post_step k (List.nodup_cons.1 h).2 R hR
  | .eff .. => fun _ R h => by simp [blks] at h
  | .comp _ _ _ b => fun h R hR => post_step b (List.nodup_cons.1 h).2 R hR
  | .block id s has frag ms slot => fun h R hR => by
    simp only [post, blks, List.mem_cons] at hR ⊢
    rcases hR with rfl | hR
    · exact ⟨_, .inl rfl, rfl, Within.refl _ _⟩
    · obtain ⟨R', h1, h2, h3⟩ := postS_step slot (List.nodup_cons.1 h).2 R hR
      exact ⟨R', .inr h1, h2, h3⟩
theorem postS_step : ∀ (s : Slot), (idsS s).Nodup → ∀ R ∈ blksS false s, ∃ R' ∈ blksS false (postS σ s).1,
    R'.inst = (post σ R.inst).1 ∧ Within (ids R.inst) (post σ R.inst).2 (postS σ s).2
  | .nil => fun _ R h => by simp [blksS] at h
  | .cons b k o c r => fun h R hR => by
    simp only [idsS, List.nodup_cons] at h
    have hd := List.nodup_append.1 h.2
    cases o with
    | true =>
      simp only [blksS, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, List.nil_append] at hR
      obtain ⟨R', h1, h2, h3⟩ := postS_step r hd.2.1 R hR
      exact ⟨R', by simpa [postS, blksS] using h1, h2, by simpa [postS] using h3⟩
    | false =>
      simp only [blksS, Bool.not_false, Bool.or_true, ite_true, List.mem_append] at hR
      simp only [postS, blksS, Bool.not_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false, List.mem_append]
      rcases hR with hR | hR
      · obtain ⟨R', h1, h2, h3⟩ := post_step c hd.1 R hR
        exact ⟨R', .inl h1, h2, h3.left fun ev he hx => hd.2.2 _ (blks_ids false c R hR _ hx) _ ((postS_ids σ r).2 ev he) rfl⟩
      · obtain ⟨R', h1, h2, h3⟩ := postS_step r hd.2.1 R hR
        exact ⟨R', .inr h1, h2, h3.right fun ev he hx => hd.2.2 _ ((post_ids σ c).2 ev he) _ (blksS_ids false r R hR _ hx) rfl⟩
end

/-! ## A flush -/

/-- The part of a flush that belongs to the block `R`: `u` is its step in the traversal, `R'` the block after
    the flush, and what the rest of the traversal and of the user effects does is about other identities. -/
structure Part (W : World) (pol : Nat → Nat → Bool) (R R' : Rec) (n : Nat) : Prop where
  le : W.n ≤ n
  mid : ∃ R1 ∈ blks false (W.trav pol).i, R1.inst = (upd W.σ pol R.inst n).i
  live : R' ∈ blks false (W.step (.flush pol)).i
  eq : R'.inst = (post W.σ (upd W.σ pol R.inst n).i).1
  dirty : dirty W.σ R.ms = true
  trav : Within (ids R.inst) (upd W.σ pol R.inst n).log (W.trav pol).log
  post : Within (ids (upd W.σ pol R.inst n).i) (post W.σ (upd W.σ pol R.inst n).i).2 (post W.σ (W.trav pol).i).2

/-- A block whose tests read nothing that has changed does not run. -/
theorem upd_clean {R : Rec} {n : Nat} (hd : ¬ dirty σ R.ms = true) :
    upd σ pol R.inst n = ⟨.block R.id R.s R.has R.frag R.ms (updS σ pol none R.slot n).s, (updS σ pol none R.slot n).n,
      (updS σ pol none R.slot n).tears ++ (updS σ pol none R.slot n).log⟩ := by
  simp only [Rec.inst, upd]; rw [ite_eq_right hd]

/-- **When a block runs in a flush**, the flush performs its step, and it is rendered afterwards. -/
theorem flush_part {W : World} (h : Inv W) {pol : Nat → Nat → Bool} {R : Rec} (hR : R ∈ blks true W.i) {ev : Ev}
    (he : ev ∈ W.flushLog pol) (hb : isB R.id ev = true) : ∃ R' n, Part W pol R R' n := by
  have he : ev ∈ (W.trav pol).log := by
    rcases List.mem_append.1 he with he | he
    · exact he
    · rcases post_noB _ _ ev he with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hb
  obtain ⟨R1, h1, h2⟩ := upd_begin W.σ pol R.id W.i W.n ev he hb
  obtain ⟨n, h3, h4, h5⟩ := upd_step W.σ pol W.i W.n h.nd h.lt R hR R1 h1 h2
  obtain ⟨R', h6, h7, h8⟩ := post_step W.σ (W.trav pol).i (inv_trav h pol).nd R1 h1
  rw [h4] at h7 h8
  refine ⟨R', n, h3, ⟨R1, h1, h4⟩, h6, h7, ?_, h5, h8⟩
  cases hd : dirty W.σ R.ms with
  | true => rfl
  | false =>
    obtain ⟨l1, l2, e, h9, h10⟩ := h5
    unfold World.trav at he
    rw [e] at he
    have hx := isB_id hb
    have hn := blks_nodup h.nd hR
    rcases List.mem_append.1 he with he | he
    · exact absurd (hx ▸ R.id_mem) (h9 ev he)
    · rcases List.mem_append.1 he with he | he
      · rw [upd_clean W.σ pol (by simp [hd])] at he
        have hlt : ∀ x ∈ idsS R.slot, x < n := fun x hx => by
          have := h.lt x (blks_ids true W.i R hR x (by simp only [Rec.inst, ids]; exact List.mem_cons_of_mem _ hx)); omega
        have := (updS_ids W.σ pol R.slot none n hn.2 hlt).log ev he
        rw [hx] at this
        rcases this with this | this
        · exact absurd this hn.1
        · have := h.lt _ (blks_id hR); omega
      · exact absurd (hx ▸ R.id_mem) (h10 ev he)

end SvelteRender.Pkg09ControlFlow07
