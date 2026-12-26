/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: the identities and the blocks of a rendered
  fragment.

  * `ids`: every identity in a fragment; `mount_ids`, `upd_ids`: a mount and a traversal create only new
    identities, keep them distinct, and log only events about the old and the new ones;
  * `blks`: the blocks of a fragment, those in outroing branches included or not.
-/
import SvelteRender.Pkg09ControlFlow07Chain

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

/-! ## Identities -/

mutual
/-- The identities of a rendered fragment, in tree order: nodes, effects, component instances, blocks and
    branches. -/
def ids : Inst → List Nat
  | .nil => []
  | .seq a b => ids a ++ ids b
  | .dom id _ _ _ => [id]
  | .elem id _ _ k => id :: ids k
  | .eff id _ _ _ _ => [id]
  | .comp id _ _ b => id :: ids b
  | .block id _ _ _ _ s => id :: idsS s
def idsS : Slot → List Nat
  | .nil => []
  | .cons b _ _ c r => b :: (ids c ++ idsS r)
end

theorem idsS_snoc (b : Nat) (k : K) (c : Inst) : ∀ (s : Slot), idsS (s.snoc b k c) = idsS s ++ b :: ids c
  | .nil => by simp [Slot.snoc, idsS]
  | .cons b' k' o c' r => by simp [Slot.snoc, idsS, idsS_snoc b k c r]

theorem runLog_ids (b : Nat) (evs : List (Nat × Memo)) : ∀ ev ∈ runLog b evs, ev.id = b := by
  intro ev h
  simp only [runLog, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨p, _, rfl⟩ <;> rfl

/-- What a mount from `n` on gives: identities from `n` to the next free one, each once, and events about
    them only. -/
structure FreshO (n : Nat) (r : Out) : Prop where
  le : n ≤ r.n
  mem : ∀ x ∈ ids r.i, n ≤ x ∧ x < r.n
  nd : (ids r.i).Nodup
  log : ∀ ev ∈ r.log, n ≤ ev.id ∧ ev.id < r.n

/-- **A mount creates new identities only.** -/
theorem mount_ids (σ : Store) : ∀ (t : Tpl) (n : Nat), FreshO n (mount σ t n) := by
  intro t
  induction t with
  | nil => intro n; exact ⟨Nat.le_refl _, by simp [mount, ids], by simp [mount, ids], by simp [mount]⟩
  | seq a b iha ihb =>
    intro n
    have ha := iha n
    have hb := ihb (mount σ a n).n
    have l1 := ha.le; have l2 := hb.le
    simp only [mount]
    refine ⟨Nat.le_trans l1 l2, ?_, ?_, ?_⟩
    · intro x hx
      simp only [ids, List.mem_append] at hx
      rcases hx with hx | hx
      · have := ha.mem x hx; dsimp only; omega
      · have := hb.mem x hx; dsimp only; omega
    · simp only [ids, List.nodup_append]
      refine ⟨ha.nd, hb.nd, fun x hx y hy => ?_⟩
      have := ha.mem x hx; have := hb.mem y hy; omega
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · have := ha.log x hx; dsimp only; omega
      · have := hb.log x hx; dsimp only; omega
  | dom a e => intro n; constructor <;> simp [mount, ids, Ev.id]
  | elem t o k ih =>
    intro n
    have h := ih (n + 1)
    have l := h.le
    simp only [mount]
    refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
    · intro x hx
      simp only [ids, List.mem_cons] at hx
      rcases hx with rfl | hx
      · dsimp only; omega
      · have := h.mem x hx; dsimp only; omega
    · simp only [ids, List.nodup_cons]
      exact ⟨fun hx => by have := h.mem n hx; omega, h.nd⟩
    · intro x hx; have := h.log x hx; dsimp only; omega
  | eff p nm e => intro n; cases p <;> constructor <;> simp [mount, ids, Ev.id]
  | comp nm i body ih =>
    intro n
    have h := ih (i.run σ).val (n + 1)
    have l := h.le
    simp only [mount]
    refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
    · intro x hx
      simp only [ids, List.mem_cons] at hx
      rcases hx with rfl | hx
      · dsimp only; omega
      · have := h.mem x hx; dsimp only; omega
    · simp only [ids, List.nodup_cons]
      exact ⟨fun hx => by have := h.mem n hx; omega, h.nd⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only [Ev.id]; omega
      · have := h.log x hx; dsimp only; omega
  | block s has frag ih =>
    intro n
    simp only [mount]
    split
    · have h := ih (s.run σ (fun _ => false) [] (n + 1)).sel (n + 2)
      have l := h.le
      refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
      · intro x hx
        simp only [ids, idsS, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | hx
        · dsimp only; omega
        · dsimp only; omega
        · have := h.mem x hx; dsimp only; omega
      · simp only [ids, idsS, List.append_nil, List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨by omega, fun hx => by have := h.mem _ hx; omega⟩, fun hx => by have := h.mem _ hx; omega, h.nd⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [runLog_ids _ _ x hx]; dsimp only; omega
        · have := h.log x hx; dsimp only; omega
    · refine ⟨by dsimp only; omega, ?_, by simp [ids, idsS], ?_⟩
      · intro x hx; simp only [ids, idsS, List.mem_singleton] at hx; subst hx; dsimp only; omega
      · intro x hx; rw [runLog_ids _ _ x hx]; dsimp only; omega

mutual
theorem tears_ids : ∀ (i : Inst), ∀ ev ∈ tears i, ev.id ∈ ids i
  | .nil => by simp [tears]
  | .seq a b => by
    intro ev h
    simp only [tears, ids, List.mem_append] at h ⊢
    exact h.imp (tears_ids a ev) (tears_ids b ev)
  | .dom .. => by simp [tears]
  | .elem _ _ _ k => fun ev h => List.mem_cons_of_mem _ (tears_ids k ev h)
  | .eff _ _ _ _ m => by
    intro ev h
    simp only [tears] at h
    split at h <;> simp at h
    subst h; simp [ids, Ev.id]
  | .comp _ _ _ b => fun ev h => List.mem_cons_of_mem _ (tears_ids b ev h)
  | .block _ _ _ _ _ s => fun ev h => List.mem_cons_of_mem _ (tearsS_ids s ev h)
theorem tearsS_ids : ∀ (s : Slot), ∀ ev ∈ tearsS s, ev.id ∈ idsS s
  | .nil => by simp [tearsS]
  | .cons _ _ _ c r => by
    intro ev h
    simp only [tearsS, idsS, List.mem_append, List.mem_cons] at h ⊢
    exact Or.inr (h.imp (tears_ids c ev) (tearsS_ids r ev))
end

/-- `x` is one of `l` or a new identity between `n` and `n'`. -/
def OldNew (l : List Nat) (n n' x : Nat) : Prop := x ∈ l ∨ (n ≤ x ∧ x < n')

/-- What an update of a part with the identities `l` gives, from the next free identity `n` on. -/
structure Upd (l : List Nat) (n n' : Nat) (l' : List Nat) (log : List Ev) : Prop where
  le : n ≤ n'
  mem : ∀ x ∈ l', OldNew l n n' x
  nd : l'.Nodup
  log : ∀ ev ∈ log, OldNew l n n' ev.id

theorem Upd.same {l : List Nat} {n : Nat} (h : l.Nodup) : Upd l n n l [] :=
  ⟨Nat.le_refl _, fun _ hx => .inl hx, h, by simp⟩

/-- Two parts that are updated one after the other. -/
theorem Upd.append {l1 l2 : List Nat} {n n1 n2 : Nat} {l1' l2' : List Nat} {g1 g2 : List Ev}
    (hl : (l1 ++ l2).Nodup) (hn : ∀ x ∈ l1 ++ l2, x < n) (h1 : Upd l1 n n1 l1' g1) (h2 : Upd l2 n1 n2 l2' g2) :
    Upd (l1 ++ l2) n n2 (l1' ++ l2') (g1 ++ g2) := by
  have a := h1.le; have b := h2.le
  have k1 : ∀ x, OldNew l1 n n1 x → OldNew (l1 ++ l2) n n2 x := fun x h => by
    rcases h with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inr (by omega)
  have k2 : ∀ x, OldNew l2 n1 n2 x → OldNew (l1 ++ l2) n n2 x := fun x h => by
    rcases h with h | h
    · exact .inl (List.mem_append_right _ h)
    · exact .inr (by omega)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro x hx
    exact (List.mem_append.1 hx).elim (fun h => k1 x (h1.mem x h)) (fun h => k2 x (h2.mem x h))
  · rw [List.nodup_append] at hl ⊢
    refine ⟨h1.nd, h2.nd, fun x hx y hy e => ?_⟩
    subst e
    rcases h1.mem x hx with h | h <;> rcases h2.mem x hy with h' | h'
    · exact hl.2.2 x h x h' rfl
    · have := hn x (List.mem_append_left _ h); omega
    · have := hn x (List.mem_append_right _ h'); omega
    · omega
  · intro x hx
    exact (List.mem_append.1 hx).elim (fun h => k1 _ (h1.log x h)) (fun h => k2 _ (h2.log x h))

/-- The part has another identity `x`, which stays. -/
theorem Upd.cons {l : List Nat} {n n' : Nat} {l' : List Nat} {g : List Ev} {x : Nat} (hx : x < n) (hl : x ∉ l)
    (h : Upd l n n' l' g) : Upd (x :: l) n n' (x :: l') g := by
  have k : ∀ y, OldNew l n n' y → OldNew (x :: l) n n' y := fun y h => h.imp (List.mem_cons_of_mem _) id
  refine ⟨h.le, ?_, List.nodup_cons.2 ⟨fun hm => ?_, h.nd⟩, fun ev he => k _ (h.log ev he)⟩
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact .inl List.mem_cons_self
    · exact k y (h.mem y hy)
  · rcases h.mem x hm with h1 | h1
    · exact hl h1
    · omega

/-- More events about the same identities. -/
theorem Upd.events {l : List Nat} {n n' : Nat} {l' : List Nat} {g g' : List Ev} (h : Upd l n n' l' g)
    (hg : ∀ ev ∈ g', ev ∈ g ∨ OldNew l n n' ev.id) : Upd l n n' l' g' :=
  ⟨h.le, h.mem, h.nd, fun ev he => (hg ev he).elim (h.log ev) id⟩

/-- Fewer identities are left. -/
theorem Upd.sub {l : List Nat} {n n' : Nat} {l' l'' : List Nat} {g : List Ev} (h : Upd l n n' l' g)
    (hs : l''.Sublist l') : Upd l n n' l'' g :=
  ⟨h.le, fun x hx => h.mem x (hs.subset hx), h.nd.sublist hs, h.log⟩

/-- An update that starts after some identities were given away. -/
theorem Upd.from {l : List Nat} {n m n' : Nat} {l' : List Nat} {g : List Ev} (hm : m ≤ n) (h : Upd l n n' l' g) :
    Upd l m n' l' g := by
  have := h.le
  have k : ∀ y, OldNew l n n' y → OldNew l m n' y := fun y h => h.imp id (by omega)
  exact ⟨by omega, fun x hx => k x (h.mem x hx), h.nd, fun e he => k _ (h.log e he)⟩

variable (σ : Store) (pol : Nat → Nat → Bool)

mutual
/-- **A traversal keeps identities or creates new ones**, and everything that it does is about them. -/
theorem upd_ids : ∀ (i : Inst) (n : Nat), (ids i).Nodup → (∀ x ∈ ids i, x < n) →
    Upd (ids i) n (upd σ pol i n).n (ids (upd σ pol i n).i) (upd σ pol i n).log
  | .nil, n => fun h _ => by simpa [upd] using Upd.same h
  | .seq a b, n => fun h hn => by
    simp only [ids] at h hn
    have ha := upd_ids a n (List.nodup_append.1 h).1 (fun x hx => hn x (List.mem_append_left _ hx))
    have hb := upd_ids b (upd σ pol a n).n (List.nodup_append.1 h).2.1
      (fun x hx => Nat.lt_of_lt_of_le (hn x (List.mem_append_right _ hx)) ha.le)
    simp only [upd, ids]
    exact ha.append h hn hb
  | .dom id a e m, n => fun h _ => by
    simp only [upd]
    split
    · exact (Upd.same h).events (by simp [OldNew, Ev.id, ids])
    · exact Upd.same h
  | .elem id t o k, n => fun h hn => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    simp only [upd, ids]
    exact (upd_ids k n h.2 hn.2).cons hn.1 h.1
  | .eff id p nm e m, n => fun h _ => by
    cases p with
    | false => simpa [upd] using Upd.same h
    | true =>
      cases m with
      | none => simpa [upd] using Upd.same h
      | some m =>
        simp only [upd]
        split
        · exact (Upd.same h).events (by simp [OldNew, Ev.id, ids])
        · exact Upd.same h
  | .comp id nm v b, n => fun h hn => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    simp only [upd, ids]
    exact (upd_ids b n h.2 hn.2).cons hn.1 h.1
  | .block id s has frag ms slot, n => fun h hn => by
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hr : ∀ evs n' ev, ev ∈ runLog id evs → OldNew (id :: idsS slot) n n' ev.id := fun evs n' ev he => by
      rw [runLog_ids _ _ ev he]; exact .inl List.mem_cons_self
    simp only [upd]
    split
    · split
      · next b _ =>
        have := (updS_ids slot (some b) (n + 1) h.2 (fun x hx => Nat.lt_succ_of_lt (hn.2 x hx)))
        have := (this.from (Nat.le_succ n)).cons hn.1 h.1
        exact this.events fun ev he => (List.mem_append.1 he).elim (fun h => .inr (hr _ _ ev h)) .inl
      · split
        · have hc := mount_ids σ (frag (s.run σ (pol id) ms n).sel) (n + 1)
          have lc := hc.le
          have hu := updS_ids slot (some n) (mount σ (frag (s.run σ (pol id) ms n).sel) (n + 1)).n h.2
            (fun x hx => by have := hn.2 x hx; omega)
          have lu := hu.le
          simp only [ids, idsS_snoc]
          refine ⟨by omega, ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | hx | rfl | hx
            · exact .inl List.mem_cons_self
            · exact (hu.mem x hx).imp (List.mem_cons_of_mem _) (by omega)
            · exact .inr (by omega)
            · have := hc.mem x hx; exact .inr (by omega)
          · rw [List.nodup_cons, List.nodup_append]
            refine ⟨?_, hu.nd, List.nodup_cons.2 ⟨fun hx => ?_, hc.nd⟩, ?_⟩
            · intro hx
              simp only [List.mem_append, List.mem_cons] at hx
              rcases hx with hx | rfl | hx
              · rcases hu.mem _ hx with hx | hx
                · exact h.1 hx
                · omega
              · omega
              · have := hc.mem _ hx; omega
            · have := hc.mem _ hx; omega
            · intro x hx y hy e
              subst e
              rw [List.mem_cons] at hy
              rcases hu.mem _ hx with hx' | hx' <;> rcases hy with rfl | hy
              · have := hn.2 _ hx'; omega
              · have := hn.2 _ hx'; have := hc.mem _ hy; omega
              · omega
              · have := hc.mem _ hy; omega
          · intro ev he
            simp only [List.mem_append] at he
            rcases he with he | he | he
            · exact hr _ _ ev he
            · have := hc.log _ he; exact .inr (by omega)
            · exact (hu.log ev (List.mem_append.2 he)).imp (List.mem_cons_of_mem _) (by omega)
        · have := (updS_ids slot (some n) (n + 1) h.2 (fun x hx => Nat.lt_succ_of_lt (hn.2 x hx)))
          have := (this.from (Nat.le_succ n)).cons hn.1 h.1
          exact this.events fun ev he => (List.mem_append.1 he).elim (fun h => .inr (hr _ _ ev h)) .inl
    · exact (updS_ids slot none n h.2 hn.2).cons hn.1 h.1
theorem updS_ids : ∀ (s : Slot) (sel : Option Nat) (n : Nat), (idsS s).Nodup → (∀ x ∈ idsS s, x < n) →
    Upd (idsS s) n (updS σ pol sel s n).n (idsS (updS σ pol sel s n).s)
      ((updS σ pol sel s n).tears ++ (updS σ pol sel s n).log)
  | .nil, sel, n => fun h _ => by simpa [updS] using Upd.same h
  | .cons b k o c r, sel, n => fun h hn => by
    simp only [idsS, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hn
    have hc := List.nodup_append.1 h.2
    simp only [updS]
    split
    · have h1 := upd_ids c n hc.1 (fun x hx => hn.2 x (List.mem_append_left _ hx))
      have h2 := updS_ids r sel (upd σ pol c n).n hc.2.1
        (fun x hx => Nat.lt_of_lt_of_le (hn.2 x (List.mem_append_right _ hx)) h1.le)
      have h3 := (h1.append h.2 hn.2 h2).cons hn.1 h.1
      exact h3.events fun ev he => .inl (by simp only [List.mem_append] at he ⊢; exact or_left_comm.1 he)
    · have h0 : Upd (ids c) n n (ids c) [] := Upd.same hc.1
      have h2 := updS_ids r sel n hc.2.1 (fun x hx => hn.2 x (List.mem_append_right _ hx))
      have h3 := (h0.append h.2 hn.2 h2).cons hn.1 h.1
      rw [List.nil_append] at h3
      split
      · exact h3
      · split
        · exact h3
        · refine (h3.sub ((List.sublist_append_right _ _).cons _)).events fun ev he => ?_
          rw [List.append_assoc, List.mem_append] at he
          exact he.symm.imp id fun he => .inl (List.mem_cons_of_mem _ (List.mem_append_left _ (tears_ids c ev he)))
end

mutual
theorem post_ids : ∀ (i : Inst), ids (post σ i).1 = ids i ∧ ∀ ev ∈ (post σ i).2, ev.id ∈ ids i
  | .nil => by simp [post, ids]
  | .seq a b => by
    have ha := post_ids a; have hb := post_ids b
    simp only [post, ids, ha.1, hb.1, List.mem_append, true_and]
    exact fun ev h => h.imp (ha.2 ev) (hb.2 ev)
  | .dom .. => by simp [post, ids]
  | .elem _ _ _ k => by
    have h := post_ids k
    simp only [post, ids, h.1, true_and]
    exact fun ev he => List.mem_cons_of_mem _ (h.2 ev he)
  | .eff id p nm e m => by
    cases p <;> cases m <;> simp only [post]
    · simp [ids, Ev.id]
    · split <;> simp [ids, Ev.id]
    · simp [ids]
    · simp [ids]
  | .comp _ _ _ b => by
    have h := post_ids b
    simp only [post, ids, h.1, true_and]
    exact fun ev he => List.mem_cons_of_mem _ (h.2 ev he)
  | .block _ _ _ _ _ s => by
    have h := postS_ids s
    simp only [post, ids, h.1, true_and]
    exact fun ev he => List.mem_cons_of_mem _ (h.2 ev he)
theorem postS_ids : ∀ (s : Slot), idsS (postS σ s).1 = idsS s ∧ ∀ ev ∈ (postS σ s).2, ev.id ∈ idsS s
  | .nil => by simp [postS, idsS]
  | .cons b k o c r => by
    have hc := post_ids c; have hr := postS_ids r
    simp only [postS]
    split
    · simp only [idsS, hr.1, true_and]
      exact fun ev he => List.mem_cons_of_mem _ (List.mem_append_right _ (hr.2 ev he))
    · simp only [idsS, hc.1, hr.1, true_and, List.mem_append, List.mem_cons]
      exact fun ev he => .inr (he.imp (hc.2 ev) (hr.2 ev))
end

mutual
theorem fin_ids (x : Nat) : ∀ (i : Inst), (ids (fin x i).1).Sublist (ids i) ∧ ∀ ev ∈ (fin x i).2, ev.id ∈ ids i
  | .nil => by simp [fin]
  | .seq a b => by
    have ha := fin_ids x a; have hb := fin_ids x b
    simp only [fin, ids, List.mem_append]
    exact ⟨ha.1.append hb.1, fun ev h => h.imp (ha.2 ev) (hb.2 ev)⟩
  | .dom .. => by simp [fin]
  | .elem _ _ _ k => by
    have h := fin_ids x k
    simp only [fin, ids]
    exact ⟨h.1.cons_cons _, fun ev he => List.mem_cons_of_mem _ (h.2 ev he)⟩
  | .eff .. => by simp [fin]
  | .comp _ _ _ b => by
    have h := fin_ids x b
    simp only [fin, ids]
    exact ⟨h.1.cons_cons _, fun ev he => List.mem_cons_of_mem _ (h.2 ev he)⟩
  | .block _ _ _ _ _ s => by
    have h := finS_ids x s
    simp only [fin, ids]
    exact ⟨h.1.cons_cons _, fun ev he => List.mem_cons_of_mem _ (h.2 ev he)⟩
theorem finS_ids (x : Nat) : ∀ (s : Slot), (idsS (finS x s).1).Sublist (idsS s) ∧ ∀ ev ∈ (finS x s).2, ev.id ∈ idsS s
  | .nil => by simp [finS]
  | .cons b k o c r => by
    have hc := fin_ids x c; have hr := finS_ids x r
    simp only [finS]
    split
    · simp only [idsS, List.mem_append, List.mem_cons]
      exact ⟨(hr.1.trans (List.sublist_append_right _ _)).cons _,
        fun ev he => .inr (he.imp (tears_ids c ev) (hr.2 ev))⟩
    · simp only [idsS, List.mem_append, List.mem_cons]
      exact ⟨(hc.1.append hr.1).cons_cons _, fun ev he => .inr (he.imp (hc.2 ev) (hr.2 ev))⟩
end

end SvelteRender.Pkg09ControlFlow07
