/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: what is new in a flush is created once.

  `mount_born` and `upd_born`: every part of a new content, at any depth, has exactly the events of its
  creation in the log: one instantiation, one run of an `$effect.pre`, one write of a text or attribute, and,
  after the traversal, one run of an `$effect`. `tears_once`: a content that is destroyed runs each of its
  teardowns once.
-/
import SvelteRender.Pkg09ControlFlow07Content

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

variable (σ : Store) (pol : Nat → Nat → Bool)

/-- The events of a mount about a new part (sec-instantiatefragment, effect.pre.init): a component is instantiated
    once, an `$effect.pre` runs once, a text or attribute is written once; an `$effect` does not run. -/
def Node.born : Node → List Ev
  | .comp id nm v => [.init id nm v]
  | .eff id true nm e _ => [.run id nm (e.run σ)]
  | .dom id _ e _ => [.write id (e.run σ)]
  | _ => []

/-- The events of the user effects that follow about a new part (sec-runusereffects): an `$effect` runs once. -/
def Node.bornU : Node → List Ev
  | .eff id false nm e _ => [.run id nm (e.run σ)]
  | _ => []

theorem about_cons_ne {x : Nat} {ev : Ev} {l : List Ev} (h : ev.id ≠ x) : about x (ev :: l) = about x l := by
  simp [about, h]

theorem about_runLog {x b : Nat} {evs : List (Nat × Memo)} (h : b ≠ x) : about x (runLog b evs) = [] :=
  about_nil fun ev he => by rw [runLog_ids _ _ ev he]; exact h

/-- **Everything in a new content is created once** (key.change): the events of the mount, and of the user effects after
    it, about a part at any depth. -/
theorem mount_born : ∀ (t : Tpl) (n : Nat), ∀ p ∈ deep (mount σ t n).i, p.isBlk = false →
    about p.id (mount σ t n).log = p.born σ ∧ about p.id (post σ (mount σ t n).i).2 = p.bornU σ := by
  intro t
  induction t with
  | nil => intro n p h; simp [mount, deep] at h
  | seq a b iha ihb =>
    intro n p h hb
    have ha := mount_ids σ a n
    have hb' := mount_ids σ b (mount σ a n).n
    simp only [mount, deep, post, List.mem_append, about_append] at h ⊢
    rcases h with h | h
    · have hp := ha.mem _ (deep_ids _ p h)
      rw [(iha n p h hb).1, (iha n p h hb).2, about_nil fun ev he e => by have := hb'.log ev he; omega,
        about_nil fun ev he e => by have := hb'.mem _ ((post_ids σ _).2 ev he); omega]
      simp
    · have hp := hb'.mem _ (deep_ids _ p h)
      rw [(ihb _ p h hb).1, (ihb _ p h hb).2, about_nil fun ev he e => by have := ha.log ev he; omega,
        about_nil fun ev he e => by have := ha.mem _ ((post_ids σ _).2 ev he); omega]
      simp
  | dom a e =>
    intro n p h _; simp only [mount, deep, List.mem_singleton] at h; subst h
    simp [mount, post, about, Node.born, Node.bornU, Node.id, Ev.id]
  | elem t o k ih =>
    intro n p h hb
    have hk := mount_ids σ k (n + 1)
    simp only [mount, deep, post, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢
    have self : about n (mount σ k (n + 1)).log = [] ∧ about n (post σ (mount σ k (n + 1)).i).2 = [] :=
      ⟨about_nil fun ev he e => by have := hk.log ev he; omega,
        about_nil fun ev he e => by have := hk.mem _ ((post_ids σ _).2 ev he); omega⟩
    rcases h with rfl | h | rfl
    · exact self
    · exact ih _ p h hb
    · exact self
  | eff pr nm e =>
    intro n p h _
    cases pr <;> simp only [mount, deep, List.mem_singleton] at h <;> subst h <;>
      simp [mount, post, about, Node.born, Node.bornU, Node.id, Ev.id]
  | comp nm i body ih =>
    intro n p h hb
    have hk := mount_ids σ (body (i.run σ).val) (n + 1)
    simp only [mount, deep, post, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · refine ⟨?_, about_nil fun ev he e => ?_⟩
      · have : about n (mount σ (body (i.run σ).val) (n + 1)).log = [] :=
          about_nil fun ev he e => by have := hk.log ev he; omega
        simp only [Node.id, Node.born]
        rw [show ∀ l, Ev.init n nm (i.run σ).val :: l = [Ev.init n nm (i.run σ).val] ++ l from fun _ => rfl, about_append, this]
        simp [about, Ev.id]
      · have := hk.mem _ ((post_ids σ _).2 ev he); simp only [Node.id] at e; omega
    · have hp := hk.mem _ (deep_ids _ p h)
      rw [about_cons_ne (by simp only [Ev.id]; omega)]
      exact ih _ _ p h hb
  | block s has frag ih =>
    intro n p h hb
    simp only [mount] at h ⊢
    split at h
    · next hh =>
      rw [ite_eq_left hh]
      have hk := mount_ids σ (frag (s.run σ (fun _ => false) [] (n + 1)).sel) (n + 2)
      simp only [deep, deepS, List.append_nil, List.mem_cons] at h
      simp only [post, postS, Bool.false_eq_true, ite_false, List.append_nil, about_append]
      rcases h with rfl | h
      · cases hb
      · have hp := hk.mem _ (deep_ids _ p h)
        rw [about_runLog (by omega), List.nil_append]
        exact ih _ _ p h hb
    · simp only [deep, deepS, List.mem_singleton] at h
      subst h; cases hb

theorem deepS_snoc (b : Nat) (k : K) (c : Inst) : ∀ (s : Slot), deepS (s.snoc b k c) = deepS s ++ deep c
  | .nil => by simp [Slot.snoc, deepS]
  | .cons b' k' o c' r => by simp [Slot.snoc, deepS, deepS_snoc b k c r]

mutual
/-- **A traversal creates every new part once**: a part of the tree after it whose identity is new has exactly the
    events of its creation. -/
theorem upd_born : ∀ (i : Inst) (n : Nat), (ids i).Nodup → (∀ x ∈ ids i, x < n) →
    ∀ p ∈ deep (upd σ pol i n).i, n ≤ p.id → p.isBlk = false → about p.id (upd σ pol i n).log = p.born σ
  | .nil, n => fun _ _ p h => by simp [upd, deep] at h
  | .seq a b, n => fun h hn p hp hl hb => by
    simp only [ids] at h hn
    have hd := List.nodup_append.1 h
    have hna := fun x hx => hn x (List.mem_append_left _ hx)
    have ha := upd_ids σ pol a n hd.1 hna
    have hnb : ∀ x ∈ ids b, x < (upd σ pol a n).n := fun x hx => Nat.lt_of_lt_of_le (hn x (List.mem_append_right _ hx)) ha.le
    have hb' := upd_ids σ pol b (upd σ pol a n).n hd.2.1 hnb
    simp only [upd, deep, List.mem_append, about_append] at hp ⊢
    rcases hp with hp | hp
    · rw [upd_born a n hd.1 hna p hp hl hb, about_nil (l := (upd σ pol b (upd σ pol a n).n).log) fun ev he =>
        (OldNew.ne hd.2.2 hn ha.le (ha.mem _ (deep_ids _ p hp)) (hb'.log ev he)).symm, List.append_nil]
    · have hp1 : (upd σ pol a n).n ≤ p.id := by
        rcases hb'.mem _ (deep_ids _ p hp) with hx | hx
        · have := hn _ (List.mem_append_right _ hx); omega
        · exact hx.1
      rw [upd_born b _ hd.2.1 hnb p hp hp1 hb, about_nil (l := (upd σ pol a n).log) fun ev he =>
        OldNew.ne hd.2.2 hn ha.le (ha.log ev he) (hb'.mem _ (deep_ids _ p hp)), List.nil_append]
  | .dom id a e m, n => fun _ hn p hp hl _ => by
    have := hn id (by simp [ids])
    simp only [upd] at hp
    split at hp <;> simp only [deep, List.mem_singleton] at hp <;> subst hp <;> simp only [Node.id] at hl <;> omega
  | .elem id t o k, n => fun h hn p hp hl hb => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    simp only [upd, deep, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | hp | rfl
    · simp only [Node.id] at hl; omega
    · exact upd_born k n h.2 hn.2 p hp hl hb
    · simp only [Node.id] at hl; omega
  | .eff id pr nm e m, n => fun _ hn p hp hl _ => by
    have := hn id (by simp [ids])
    have : p.id = id := by
      cases pr <;> cases m <;> simp only [upd] at hp
      · simp only [deep, List.mem_singleton] at hp; subst hp; rfl
      · simp only [deep, List.mem_singleton] at hp; subst hp; rfl
      · simp only [deep, List.mem_singleton] at hp; subst hp; rfl
      · split at hp <;> simp only [deep, List.mem_singleton] at hp <;> subst hp <;> rfl
    omega
  | .comp id nm v b, n => fun h hn p hp hl hb => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    simp only [upd, deep, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · simp only [Node.id] at hl; omega
    · exact upd_born b n h.2 hn.2 p hp hl hb
  | .block id s has frag ms slot, n => fun h hn p hp hl hb => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hid : id ≠ p.id := by omega
    -- a part in the slot after its update from `m` on
    have old : ∀ sel m, n ≤ m → p ∈ deepS (updS σ pol sel slot m).s →
        about p.id (updS σ pol sel slot m).tears = [] ∧ about p.id (updS σ pol sel slot m).log = p.born σ ∧ m ≤ p.id := by
      intro sel m hm hp
      have hlt : ∀ x ∈ idsS slot, x < m := fun x hx => Nat.lt_of_lt_of_le (hn.2 x hx) hm
      have hp1 : m ≤ p.id := by
        rcases (updS_ids σ pol slot sel m h.2 hlt).mem _ (deepS_ids _ p hp) with hx | hx
        · have := hn.2 _ hx; omega
        · exact hx.1
      obtain ⟨a, b⟩ := updS_born slot sel m h.2 hlt p hp hp1 hb
      exact ⟨a, b, hp1⟩
    simp only [upd] at hp ⊢
    split at hp
    · next hd =>
      rw [ite_eq_left hd]
      split at hp
      · next b' hb' =>
        simp only [deep, List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hb
        · obtain ⟨a, b, _⟩ := old _ _ (Nat.le_succ n) hp
          simp only [about_append, about_runLog hid, a, b, List.nil_append]
      · next hb' =>
        split at hp
        · next hh =>
          rw [ite_eq_left hh]
          have hm := mount_ids σ (frag (s.run σ (pol id) ms n).sel) (n + 1)
          have hle := hm.le
          simp only [deep, List.mem_cons, deepS_snoc, List.mem_append] at hp
          rcases hp with rfl | hp | hp
          · cases hb
          · obtain ⟨a, b, c⟩ := old _ _ (by omega) hp
            simp only [about_append, about_runLog hid, a, b, List.nil_append]
            rw [about_nil fun ev he e => by have := hm.log ev he; omega, List.nil_append]
          · have hx := hm.mem _ (deep_ids _ p hp)
            have hu := updS_ids σ pol slot (some n) (mount σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).n h.2
              (fun x hx => by have := hn.2 x hx; omega)
            have hno : ∀ ev, ev ∈ (updS σ pol (some n) slot (mount σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).n).tears ∨
                ev ∈ (updS σ pol (some n) slot (mount σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).n).log → ev.id ≠ p.id := by
              intro ev he
              rcases hu.log ev (List.mem_append.2 he) with h' | h'
              · have := hn.2 _ h'; omega
              · omega
            simp only [about_append, about_runLog hid, List.nil_append]
            rw [(mount_born σ _ _ p hp hb).1, about_nil fun ev he => hno ev (.inl he), about_nil fun ev he => hno ev (.inr he)]
            simp
        · next hh =>
          rw [ite_eq_right hh]
          simp only [deep, List.mem_cons] at hp
          rcases hp with rfl | hp
          · cases hb
          · obtain ⟨a, b, _⟩ := old _ _ (Nat.le_succ n) hp
            simp only [about_append, about_runLog hid, a, b, List.nil_append]
    · next hd =>
      rw [ite_eq_right hd]
      simp only [deep, List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hb
      · obtain ⟨a, b, _⟩ := old _ _ (Nat.le_refl n) hp
        simp only [about_append, a, b, List.nil_append]
theorem updS_born : ∀ (s : Slot) (sel : Option Nat) (n : Nat), (idsS s).Nodup → (∀ x ∈ idsS s, x < n) →
    ∀ p ∈ deepS (updS σ pol sel s n).s, n ≤ p.id → p.isBlk = false →
      about p.id (updS σ pol sel s n).tears = [] ∧ about p.id (updS σ pol sel s n).log = p.born σ
  | .nil, sel, n => fun _ _ p h => by simp [updS, deepS] at h
  | .cons b k o c r, sel, n => fun h hn p hp hl hb => by
    simp only [idsS, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hd := List.nodup_append.1 h.2
    have hnc := fun x hx => hn.2 x (List.mem_append_left _ hx)
    have hnr := fun x hx => hn.2 x (List.mem_append_right _ hx)
    have hc : p ∈ deep c → False := fun hp => by have := hnc _ (deep_ids _ p hp); omega
    simp only [updS] at hp ⊢
    split at hp
    · next hs =>
      rw [ite_eq_left hs]
      have h1 := upd_ids σ pol c n hd.1 hnc
      have hnr' : ∀ x ∈ idsS r, x < (upd σ pol c n).n := fun x hx => Nat.lt_of_lt_of_le (hnr x hx) h1.le
      have h2 := updS_ids σ pol r sel (upd σ pol c n).n hd.2.1 hnr'
      simp only [deepS, List.mem_append, about_append] at hp ⊢
      rcases hp with hp | hp
      · have hx := h1.mem _ (deep_ids _ p hp)
        rw [upd_born c n hd.1 hnc p hp hl hb,
          about_nil (l := (updS σ pol sel r (upd σ pol c n).n).log) fun ev he =>
            (OldNew.ne hd.2.2 hn.2 h1.le hx (h2.log ev (List.mem_append_right _ he))).symm,
          about_nil (l := (updS σ pol sel r (upd σ pol c n).n).tears) fun ev he =>
            (OldNew.ne hd.2.2 hn.2 h1.le hx (h2.log ev (List.mem_append_left _ he))).symm]
        simp
      · have hx := h2.mem _ (deepS_ids _ p hp)
        have hp1 : (upd σ pol c n).n ≤ p.id := by
          rcases hx with hx | hx
          · have := hnr _ hx; omega
          · exact hx.1
        obtain ⟨a, b⟩ := updS_born r sel _ hd.2.1 hnr' p hp hp1 hb
        rw [a, b, about_nil (l := (upd σ pol c n).log) fun ev he => OldNew.ne hd.2.2 hn.2 h1.le (h1.log ev he) hx]
        simp
    · next hs =>
      rw [ite_eq_right hs]
      split at hp
      · next ho =>
        rw [ite_eq_left ho]
        simp only [deepS, List.mem_append] at hp
        exact updS_born r sel n hd.2.1 hnr p (hp.resolve_left hc) hl hb
      · next ho =>
        rw [ite_eq_right ho]
        split at hp
        · next hq =>
          rw [ite_eq_left hq]
          simp only [deepS, List.mem_append] at hp
          exact updS_born r sel n hd.2.1 hnr p (hp.resolve_left hc) hl hb
        · next hq =>
          rw [ite_eq_right hq]
          obtain ⟨a, b⟩ := updS_born r sel n hd.2.1 hnr p hp hl hb
          refine ⟨?_, b⟩
          simp only [about_append, a, List.append_nil]
          exact about_nil fun ev he e => by have := hnc _ (tears_ids c ev he); omega
end

mutual
/-- The parts of a block are parts of the tree. -/
theorem blks_deep : ∀ (i : Inst), ∀ R ∈ blks true i, ∀ p ∈ deep R.inst, p ∈ deep i
  | .nil => by simp [blks]
  | .seq a b => by
    intro R h p hp; simp only [blks, deep, List.mem_append] at h ⊢
    exact h.imp (fun h => blks_deep a R h p hp) (fun h => blks_deep b R h p hp)
  | .dom .. => by simp [blks]
  | .elem _ _ _ k => by
    intro R h p hp; simp only [deep, List.mem_cons, List.mem_append]
    exact .inr (.inl (blks_deep k R h p hp))
  | .eff .. => by simp [blks]
  | .comp _ _ _ b => by
    intro R h p hp; simp only [deep, List.mem_cons]; exact .inr (blks_deep b R h p hp)
  | .block id s has frag ms slot => by
    intro R h p hp; simp only [blks, List.mem_cons] at h
    rcases h with rfl | h
    · exact hp
    · simp only [deep, List.mem_cons]; exact .inr (blksS_deep slot R h p hp)
theorem blksS_deep : ∀ (s : Slot), ∀ R ∈ blksS true s, ∀ p ∈ deep R.inst, p ∈ deepS s
  | .nil => by simp [blksS]
  | .cons b k o c r => by
    intro R h p hp; simp only [blksS, Bool.true_or, ite_true, List.mem_append, deepS] at h ⊢
    exact h.imp (fun h => blks_deep c R h p hp) (fun h => blksS_deep r R h p hp)
end

mutual
/-- The blocks that are not in an outroing branch are blocks of the tree. -/
theorem blks_live : ∀ (i : Inst), ∀ R ∈ blks false i, R ∈ blks true i
  | .nil => by simp [blks]
  | .seq a b => by
    intro R h; simp only [blks, List.mem_append] at h ⊢; exact h.imp (blks_live a R) (blks_live b R)
  | .dom .. => by simp [blks]
  | .elem _ _ _ k => blks_live k
  | .eff .. => by simp [blks]
  | .comp _ _ _ b => blks_live b
  | .block id s has frag ms slot => by
    intro R h; simp only [blks, List.mem_cons] at h ⊢; exact h.imp (fun h => h) (blksS_live slot R)
theorem blksS_live : ∀ (s : Slot), ∀ R ∈ blksS false s, R ∈ blksS true s
  | .nil => by simp [blksS]
  | .cons b k o c r => by
    intro R h; simp only [blksS, Bool.true_or, ite_true, List.mem_append] at h ⊢
    refine h.imp (fun h => ?_) (blksS_live r R)
    split at h
    · exact blks_live c R h
    · cases h
end

mutual
/-- **A content that is destroyed runs each of its teardowns once** (key.change). -/
theorem tears_once : ∀ (i : Inst), (ids i).Nodup → ∀ id p nm e m, Node.eff id p nm e (some m) ∈ deep i →
    about id (tears i) = [.tear id nm]
  | .nil => by simp [deep]
  | .seq a b => by
    intro h id p nm e m hp
    simp only [ids] at h
    have hd := List.nodup_append.1 h
    simp only [deep, tears, List.mem_append, about_append] at hp ⊢
    rcases hp with hp | hp
    · rw [tears_once a hd.1 id p nm e m hp, about_nil (x := id) fun ev he e' =>
        hd.2.2 _ (deep_ids a _ hp) _ (tears_ids b ev he) e'.symm]; rfl
    · rw [tears_once b hd.2.1 id p nm e m hp, about_nil (x := id) fun ev he e' =>
        hd.2.2 _ (tears_ids a ev he) _ (deep_ids b _ hp) e']; rfl
  | .dom .. => by simp [deep]
  | .elem _ _ _ k => by
    intro h; have := tears_once k (List.nodup_cons.1 h).2; simpa [deep, tears] using this
  | .eff .. => by
    simp only [deep, List.mem_singleton, Node.eff.injEq]
    rintro _ _ _ _ _ _ ⟨rfl, _, rfl, _, rfl⟩; simp [tears, about, Ev.id]
  | .comp _ _ _ b => by
    intro h; have := tears_once b (List.nodup_cons.1 h).2; simpa [deep, tears] using this
  | .block _ _ _ _ _ s => by
    intro h; have := tearsS_once s (List.nodup_cons.1 h).2; simpa [deep, tears] using this
theorem tearsS_once : ∀ (s : Slot), (idsS s).Nodup → ∀ id p nm e m, Node.eff id p nm e (some m) ∈ deepS s →
    about id (tearsS s) = [.tear id nm]
  | .nil => by simp [deepS]
  | .cons _ _ _ c r => by
    intro h id p nm e m hp
    simp only [idsS, List.nodup_cons] at h
    have hd := List.nodup_append.1 h.2
    simp only [deepS, tearsS, List.mem_append, about_append] at hp ⊢
    rcases hp with hp | hp
    · rw [tears_once c hd.1 id p nm e m hp, about_nil (x := id) fun ev he e' =>
        hd.2.2 _ (deep_ids c _ hp) _ (tearsS_ids r ev he) e'.symm]; rfl
    · rw [tearsS_once r hd.2.1 id p nm e m hp, about_nil (x := id) fun ev he e' =>
        hd.2.2 _ (tears_ids c ev he) _ (deepS_ids r _ hp) e']; rfl
end

end SvelteRender.Pkg09ControlFlow07
