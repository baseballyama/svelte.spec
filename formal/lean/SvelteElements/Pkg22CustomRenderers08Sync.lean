/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": what SyncSharedContainer does.

  * `Inv` is the invariant of the worlds that rendering, updates, teardown and synchronization produce (`Pkg22CustomRenderers08Run.lean`):
    in every container, the contents of the crossings that are registered with it lie one after the other, each between
    its markers, in the order in which the crossings are registered;
  * `syncBox_ok`: SyncSharedContainer moves only children of the container, keeps the content of every crossing between its
    markers, and records the order;
  * `settle_ok`: when no content moves any more, the contents of every container are in the order of the host nodes
    (`World.Sorted`);
  * `settle_ends`: this happens after at most one round for each container and one more, when the containers are not nested
    in a cycle (`Acyclic`).
-/
import SvelteElements.Pkg22CustomRenderers08Tree

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

/-! ## Moving the content of a crossing -/

/-- `s'` has the same nodes as `s`, with the same parents; the children of nodes other than `b` are the same, and those of `b` are the
    same in another order. -/
structure Shuf (k b : Nat) (s s' : S) : Prop where
  tree : Tree s' k
  par : ∀ n, parOf s' n = parOf s n
  kids : ∀ q, q ≠ b → kidsOf s' q = kidsOf s q
  perm : (kidsOf s' b).Perm (kidsOf s b)

theorem Shuf.trans {k b : Nat} {s s1 s2 : S} (h : Shuf k b s s1) (h' : Shuf k b s1 s2) : Shuf k b s s2 :=
  ⟨h'.tree, fun n => (h'.par n).trans (h.par n), fun q hq => (h'.kids q hq).trans (h.kids q hq), h'.perm.trans h.perm⟩

theorem moveAll_ok {k b a : Nat} : ∀ (X : List Nat) (s : S), Tree s k → a ∈ kidsOf s b → (∀ x ∈ X, x ∈ kidsOf s b) → a ∉ X →
    Shuf k b s (moveAll s b a X) ∧ kidsOf (moveAll s b a X) b = moved X a (kidsOf s b)
  | [], s, h, _, _, _ => ⟨⟨h, fun _ => rfl, fun _ _ => rfl, .refl _⟩, rfl⟩
  | x :: X, s, h, ha, hX, hx => by
    simp only [List.mem_cons, not_or] at hx
    have h1 := (h.mem x b).mpr (hX x (by simp))
    obtain ⟨_, i2, i3⟩ := insert_facts h (some a) (h.lt _ _ h1) (h.lt_next h1)
    have hT := h.insert (some a) (h.lt _ _ h1) (h.lt_next h1)
    have hs : Shuf k b s (s.insert b x (some a)) := by
      refine ⟨hT, fun n => ?_, fun q hq => ?_, ?_⟩
      · rw [i2]; split
        · rename_i e; rw [e, h1]
        · rfl
      · rw [i3, ite_eq_right hq]
        exact filter_none fun hm => hq (by rw [← h.mem, h1] at hm; cases hm; rfl)
      · rw [i3, ite_eq_left rfl]
        refine (insBefore_perm _ _ _).trans ?_
        rw [List.perm_iff_count]; intro n
        by_cases e : n = x
        · subst e
          rw [List.count_cons_self, List.count_eq_zero.mpr (by simp), (h.nodup b).count, ite_eq_left (hX n (by simp))]
        · rw [List.count_cons_of_ne (Ne.symm e), List.count_filter (by simpa using e)]
    have ih := moveAll_ok X (s.insert b x (some a)) hT (hs.perm.mem_iff.mpr ha) (fun y hy => hs.perm.mem_iff.mpr (hX y (by simp [hy]))) hx.2
    refine ⟨hs.trans ih.1, ?_⟩
    have e : kidsOf (moveAll s b a (x :: X)) b = kidsOf (moveAll (s.insert b x (some a)) b a X) b := rfl
    rw [e, ih.2, i3, ite_eq_left rfl]; rfl

theorem split_eq {A A' B B' : List Nat} {x : Nat} : A ++ x :: B = A' ++ x :: B' → (A ++ x :: B).Nodup → A = A' ∧ B = B' := by
  intro e h
  have h1 : x ∉ A := fun hm => (List.nodup_append.mp h).2.2 x hm x (by simp) rfl
  have h2 : x ∉ A' := fun hm => by rw [e] at h; exact (List.nodup_append.mp h).2.2 x hm x (by simp) rfl
  induction A generalizing A' with
  | nil => cases A' with
    | nil => simpa using e
    | cons y A' => simp at e; simp [e.1] at h2
  | cons y A ih => cases A' with
    | nil => simp at e; simp [e.1] at h1
    | cons z A' =>
      simp only [List.cons_append, List.cons.injEq] at e
      simp only [List.mem_cons, not_or] at h1 h2
      obtain ⟨h3, h4⟩ := ih e.2 (List.nodup_cons.mp h).2 h1.2 h2.2
      exact ⟨by rw [e.1, h3], h4⟩

theorem nextAfter_eq {x y : Nat} : ∀ {K : List Nat}, nextAfter x K = some y → ∃ A B, K = A ++ x :: y :: B
  | [], h => by simp [nextAfter] at h
  | [_], h => by simp [nextAfter] at h
  | u :: v :: K, h => by
    unfold nextAfter at h; split at h
    · rename_i e; cases h; exact ⟨[], K, by simp [e]⟩
    · obtain ⟨A, B, e⟩ := nextAfter_eq h; exact ⟨u :: A, B, by rw [e]; rfl⟩

theorem content_infix {K0 K : List Nat} {c : Cr} (hK : K.Nodup) (h : block K0 c <:+: K) : content K c = content K0 c := by
  obtain ⟨A, B, rfl⟩ := infix_of.mp h
  have e : A ++ (block K0 c ++ B) = A ++ c.start :: (content K0 c ++ c.stop :: B) := by simp [block]
  rw [e] at hK ⊢
  obtain ⟨_, k2, k3⟩ := List.nodup_append.mp hK
  exact content_at (fun hm => k3 _ hm _ (by simp) rfl) fun hm => (List.nodup_append.mp (List.nodup_cons.mp k2).2).2.2 _ hm _ (by simp) rfl

/-- **Step 6 of SyncSharedContainer**: the contents are then one after the other in the order `o`. -/
theorem arrange_ok {k b : Nat} {s : S} (h : Tree s k) {cs : List Cr} (hl : Laid (kidsOf s b) cs) : ∀ o : List Cr, (∀ c ∈ o, c ∈ cs) → o.Nodup →
    Shuf k b s (arrange s b o) ∧ o.flatMap (block (kidsOf s b)) <:+: kidsOf (arrange s b o) b ∧
      ∀ c ∈ cs, block (kidsOf s b) c <:+: kidsOf (arrange s b o) b
  | [], _, _ => ⟨⟨h, fun _ => rfl, fun _ _ => rfl, .refl _⟩, List.nil_infix, fun c hc => ((hl.lay (h.nodup b)).at c hc).1⟩
  | c :: o, hm, hn => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨h1, h2, h3⟩ := arrange_ok h hl o (fun c hc => hm c (by simp [hc])) hn2
    have hc := hm c (by simp)
    unfold arrange
    cases o with
    | nil => exact ⟨h1, by simpa using h3 c hc, h3⟩
    | cons d o =>
      dsimp only
      generalize arrange s b (d :: o) = t at h1 h2 h3 ⊢
      have hN := h1.tree.nodup b
      have hd := hm d (by simp)
      have hsub : ((cs.flatMap (block (kidsOf s b)))).Nodup := (h.nodup b).sublist (hl.lay (h.nodup b)).sub
      have hap : ∀ e ∈ cs, e ≠ c → ∀ y ∈ block (kidsOf s b) e, y ∉ block (kidsOf s b) c := by
        intro e he hec y hy hy'
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hc
        have he : e ∈ l1 ∨ e ∈ l2 := by simpa [hec] using he
        rw [List.flatMap_append, List.flatMap_cons] at hsub
        obtain ⟨_, n2, n3⟩ := List.nodup_append.mp hsub
        rcases he with he | he
        · exact n3 y (List.mem_flatMap.mpr ⟨e, he, hy⟩) y (by simp [hy']) rfl
        · exact (List.nodup_append.mp n2).2.2 y hy' y (List.mem_flatMap.mpr ⟨e, he, hy⟩) rfl
      have hdc : d ≠ c := fun e => hn1 (by simp [e])
      have ha : d.start ∈ kidsOf t b := (h3 d hd).mem (by simp [block])
      have hax : d.start ∉ block (kidsOf s b) c := hap d hd hdc _ (by simp [block])
      have hr : (d :: o).flatMap (block (kidsOf s b)) = d.start :: (content (kidsOf s b) d ++ (d.stop :: o.flatMap (block (kidsOf s b)))) := by
        simp [block]
      split
      · rename_i hs
        refine ⟨h1, ?_, h3⟩
        have hp : parOf t c.stop = some b := (h1.tree.mem _ _).mpr ((h3 c hc).mem (by simp [block]))
        have hs' : nextAfter c.stop (kidsOf t b) = some d.start := by
          unfold Store.nextSibling at hs
          rw [show (t c.stop).bind (·.parent) = some b from hp] at hs
          dsimp only at hs
          unfold kidsOf
          cases e : t b with
          | none => rw [e] at hs; cases hs
          | some r => rw [e] at hs; exact hs
        obtain ⟨A, B, e1⟩ := nextAfter_eq hs'
        obtain ⟨A1, B1, e2⟩ := infix_of.mp (h3 c hc)
        obtain ⟨A2, B2, e3⟩ := infix_of.mp h2
        rw [hr] at e3
        rw [e1] at hN
        have q1 : A ++ c.stop :: (d.start :: B) = (A1 ++ c.start :: content (kidsOf s b) c) ++ c.stop :: B1 := by
          rw [show A ++ c.stop :: (d.start :: B) = kidsOf t b from e1.symm, e2]; simp [block]
        obtain ⟨p1, p2⟩ := split_eq q1 hN
        have q2 : (A ++ [c.stop]) ++ d.start :: B = A2 ++ d.start :: ((content (kidsOf s b) d ++ (d.stop :: o.flatMap (block (kidsOf s b)))) ++ B2) := by
          rw [show (A ++ [c.stop]) ++ d.start :: B = A ++ c.stop :: d.start :: B by simp, ← e1, e3]; simp
        obtain ⟨p3, p4⟩ := split_eq q2 (by simpa using hN)
        refine infix_of.mpr ⟨A1, B2, ?_⟩
        rw [List.flatMap_cons, hr, e1, p1, p4]
        simp [block]
      · have hb : block (kidsOf t b) c = block (kidsOf s b) c := by unfold block; rw [content_infix hN (h3 c hc)]
        rw [hb]
        have hX : ∀ x ∈ block (kidsOf s b) c, x ∈ kidsOf t b := fun x hx => (h3 c hc).mem hx
        have hXn : (block (kidsOf s b) c).Nodup := hN.sublist (h3 c hc).sublist
        obtain ⟨m1, m2⟩ := moveAll_ok (block (kidsOf s b) c) t h1.tree ha hX hax
        rw [m2, moved_eq _ _ ha hax hN hXn]
        refine ⟨h1.trans m1, ?_, fun e he => ?_⟩
        · rw [List.flatMap_cons, hr]
          refine splice_joins ha hax hN (by rw [← hr]; exact h2) fun y hy => ?_
          have hy : y ∈ (d :: o).flatMap (block (kidsOf s b)) := by rw [hr]; exact List.mem_cons_of_mem _ hy
          obtain ⟨e, he, hye⟩ := List.mem_flatMap.mp hy
          exact hap e (hm e (List.mem_cons_of_mem _ he)) (fun h => hn1 (h ▸ he)) y hye
        · by_cases hec : e = c
          · subst hec
            obtain ⟨U, V, _, _, hu⟩ := splice_split ha hax
            rw [hu]; exact infix_of.mpr ⟨U, d.start :: V, rfl⟩
          · by_cases hed : e = d
            · subst hed
              have : (block (kidsOf s b) c ++ e.start :: (content (kidsOf s b) e ++ [e.stop])) <:+: _ :=
                splice_joins ha hax hN (h3 e he) fun y hy => hap e he hec y (by simp only [block]; exact List.mem_cons_of_mem _ hy)
              obtain ⟨A, B, hh⟩ := infix_of.mp this
              rw [hh]; exact infix_of.mpr ⟨A ++ block (kidsOf s b) c, B, by simp [block]⟩
            · refine splice_infix ha hax hN (h3 e he) (hap e he hec) fun hms => ?_
              -- the start of `d` is not in the block of another crossing
              obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hd
              have he : e ∈ l1 ∨ e ∈ l2 := by simpa [hed] using he
              rw [List.flatMap_append, List.flatMap_cons] at hsub
              obtain ⟨_, n2, n3⟩ := List.nodup_append.mp hsub
              rcases he with he | he
              · exact n3 _ (List.mem_flatMap.mpr ⟨e, he, hms⟩) d.start (by simp [block]) rfl
              · exact (List.nodup_append.mp n2).2.2 d.start (by simp [block]) _ (List.mem_flatMap.mpr ⟨e, he, hms⟩) rfl

/-! ## The invariant -/

/-- What the theorems know about a program: the nodes from `base` on were created by the runtime, so the containers that
    renderers name are below; `K` are the containers of which it is known how they are nested, and `ρ` numbers them from the
    outside to the inside. With `K` empty, nothing is known; with `all`, every container that a renderer names is in `K`. -/
structure Cfg where
  base : Nat
  K : Nat → Prop
  ρ : Nat → Nat
  all : Prop

/-- **The invariant of the containers.** -/
structure Inv (z : Cfg) (w : World) : Prop where
  tree : Tree w.st w.next
  laid : ∀ b, Laid (kidsOf w.st b) (w.reg b)
  box : ∀ b, ∀ c ∈ w.reg b, c.box = b
  leaf : ∀ b, ∀ c ∈ w.reg b, kidsOf w.st c.node = []
  lt : ∀ b, ∀ c ∈ w.reg b, z.base ≤ c.node ∧ c.node < w.next
  uniq : ∀ b b' c c', c ∈ w.reg b → c' ∈ w.reg b' → c.node = c'.node → c = c'
  boxes : ∀ b, w.reg b ≠ [] → b ∈ w.boxes
  base : z.base ≤ w.next
  one : ∀ b, z.base ≤ b → (w.reg b).length ≤ 1
  low : ∀ b, ∀ c ∈ w.reg b, b < z.base → z.K b → ∀ b', b' < z.base → z.K b' → Below w.st b' c.node → z.ρ b' < z.ρ b
  nest : ∀ b, b < z.base → z.K b → ∀ b', b' < z.base → z.K b' → Below w.st b' b → b' = b
  known : ∀ b, ∀ c ∈ w.reg b, (b < z.base ∧ ((z.all ∨ ∃ x, z.K x) → z.K b)) ∨ (z.base ≤ b ∧ parOf w.st b = none)

theorem nodup_of_ms : ∀ {cs : List Cr}, (ms cs).Nodup → cs.Nodup
  | [], _ => .nil
  | c :: cs, h => by
    have h : (c.start :: c.stop :: ms cs).Nodup := by simpa [ms] using h
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    exact List.nodup_cons.mpr ⟨fun hc => h.1.2 (mem_ms.mpr ⟨c, hc, .inl rfl⟩), nodup_of_ms h.2.2⟩

theorem Inv.nodup {z : Cfg} {w : World} (h : Inv z w) (b : Nat) : (w.reg b).Nodup :=
  nodup_of_ms ((h.laid b).nodup (h.tree.nodup b))

/-- What synchronization keeps: every node keeps its parent, no node is created, the containers have the same children and the same
    crossings, and between the markers of every crossing is the same content. -/
structure Same (w w' : World) : Prop where
  next : w'.next = w.next
  calls : w'.calls = w.calls
  boxes : w'.boxes = w.boxes
  par : ∀ n, parOf w'.st n = parOf w.st n
  kids : ∀ q, (kidsOf w'.st q).Perm (kidsOf w.st q)
  reg : ∀ b, (w'.reg b).Perm (w.reg b)
  content : ∀ b, ∀ c ∈ w.reg b, content (kidsOf w'.st b) c = content (kidsOf w.st b) c

theorem Same.refl (w : World) : Same w w :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => .refl _, fun _ => .refl _, fun _ _ _ => rfl⟩

theorem Same.trans {w w1 w2 : World} (h : Same w w1) (h' : Same w1 w2) : Same w w2 :=
  ⟨h'.next.trans h.next, h'.calls.trans h.calls, h'.boxes.trans h.boxes, fun n => (h'.par n).trans (h.par n), fun q => (h'.kids q).trans (h.kids q),
    fun b => (h'.reg b).trans (h.reg b), fun b c hc => (h'.content b c ((h.reg b).mem_iff.mpr hc)).trans (h.content b c hc)⟩

theorem perm_nil {α : Type} {l l' : List α} (h : l.Perm l') : l' = [] → l = [] := fun e => by subst e; exact h.eq_nil

theorem Same.uniform_iff {l l' : List Cr} (h : l'.Perm l) : uniform l' = uniform l := by
  have key : ∀ m : List Cr, uniform m = true ↔ ∀ c ∈ m, ∀ d ∈ m, c.host = d.host := by
    intro m
    cases m with
    | nil => simp [uniform]
    | cons c m =>
      simp only [uniform, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        have : ∀ d ∈ c :: m, d.host = c.host := fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd
          · rfl
          · exact h d hd
        exact fun x hx y hy => (this x hx).trans (this y hy).symm
      · intro h d hd; exact h d (by simp [hd]) c (by simp)
  rw [Bool.eq_iff_iff, key, key]
  simp only [h.mem_iff]

/-- The container `b` is synchronized. -/
def World.Set (w : World) (b : Nat) : Prop := uniform (w.reg b) = true → w.order (w.reg b) = w.reg b

/-- **SyncSharedContainer** keeps the invariant and what `Same` says; it changes only the children of the container; and
    when nothing moves, the container is synchronized. -/
theorem syncBox_ok {z : Cfg} {w : World} (h : Inv z w) (b : Nat) : Inv z (syncBox w b).1 ∧ Same w (syncBox w b).1 ∧
    (∀ q, q ≠ b → kidsOf (syncBox w b).1.st q = kidsOf w.st q ∧ (syncBox w b).1.reg q = w.reg q) ∧
    ((syncBox w b).2 = false → (syncBox w b).1 = w ∧ w.Set b) ∧ ((syncBox w b).2 = true → ¬ w.Set b ∧ (syncBox w b).1.reg b = w.order (w.reg b)) := by
  unfold syncBox
  split
  · rename_i hu
    dsimp only
    split
    · rename_i he
      exact ⟨h, .refl w, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, fun _ => he⟩, by simp⟩
    · rename_i he
      have hp := order_perm w (w.reg b)
      obtain ⟨a1, a2, a3⟩ := arrange_ok h.tree (h.laid b) (w.order (w.reg b)) (fun c hc => hp.mem_iff.mp hc) (hp.nodup_iff.mpr (h.nodup b))
      obtain ⟨l1, l2⟩ := laid_of_infix (h.tree.nodup b) (a1.tree.nodup b) (h.laid b) hp a2
      have hreg : ∀ q, (if q = b then w.order (w.reg b) else w.reg q).Perm (w.reg q) := fun q => by
        split
        · rename_i e; subst e; exact hp
        · exact .refl _
      have hkids : ∀ q, (kidsOf (arrange w.st b (w.order (w.reg b))) q).Perm (kidsOf w.st q) := fun q => by
        by_cases e : q = b
        · subst e; exact a1.perm
        · rw [a1.kids q e]
      refine ⟨?_, ?_, ?_, fun h => absurd h (by simp), fun _ => ⟨fun hs => he (hs hu), ite_eq_left rfl⟩⟩
      · constructor <;> dsimp only <;> (try rw [arrangeT_eq])
        · exact a1.tree
        · intro q; split
          · rename_i e; subst e; exact l1
          · rename_i e; rw [a1.kids q e]; exact h.laid q
        · intro q c hc; exact h.box q c ((hreg q).mem_iff.mp hc)
        · intro q c hc; have := h.leaf q c ((hreg q).mem_iff.mp hc); exact perm_nil (hkids c.node) this
        · intro q c hc; exact h.lt q c ((hreg q).mem_iff.mp hc)
        · intro q q' c c' hc hc'; exact h.uniq q q' c c' ((hreg q).mem_iff.mp hc) ((hreg q').mem_iff.mp hc')
        · intro q hq; exact h.boxes q fun e => hq (perm_nil (hreg q) e)
        · exact h.base
        · intro q hq; rw [(hreg q).length_eq]; exact h.one q hq
        · intro q c hc h1 h2 b' h3 h4 h5; exact h.low q c ((hreg q).mem_iff.mp hc) h1 h2 b' h3 h4 (h5.par a1.par)
        · intro q h1 h2 b' h3 h4 h5; exact h.nest q h1 h2 b' h3 h4 (h5.par a1.par)
        · intro q c hc; rw [a1.par]; exact h.known q c ((hreg q).mem_iff.mp hc)
      · refine ⟨rfl, rfl, rfl, fun n => ?_, fun q => ?_, hreg, fun q c hc => ?_⟩ <;> dsimp only <;> rw [arrangeT_eq]
        · exact a1.par n
        · exact hkids q
        · by_cases e : q = b
          · subst e; exact l2 c hc
          · rw [a1.kids q e]
      · intro q e
        dsimp only
        rw [arrangeT_eq]
        exact ⟨a1.kids q e, by rw [ite_eq_right e]⟩
  · rename_i hu
    exact ⟨h, .refl w, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, fun h => absurd h hu⟩, by simp⟩

theorem pass_ok {z : Cfg} : ∀ (bs : List Nat) (w : World), Inv z w → Inv z (pass bs w).1 ∧ Same w (pass bs w).1 ∧
    ((pass bs w).2 = false → (pass bs w).1 = w ∧ ∀ b ∈ bs, w.Set b)
  | [], w, h => ⟨h, .refl w, fun _ => ⟨rfl, by simp⟩⟩
  | b :: bs, w, h => by
    obtain ⟨a1, a2, _, a4, _⟩ := syncBox_ok h b
    obtain ⟨b1, b2, b3⟩ := pass_ok bs _ a1
    unfold pass
    dsimp only
    refine ⟨b1, a2.trans b2, fun e => ?_⟩
    obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp e
    obtain ⟨c1, c2⟩ := a4 e1
    obtain ⟨d1, d2⟩ := b3 e2
    rw [c1] at d1 d2
    exact ⟨by rw [c1]; exact d1, fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact c2
      · exact d2 q hq⟩

/-! ## The order of the contents -/

/-- **The content of `c` is before that of `d`** among the children `K` of the container, each between its markers. -/
def InOrder (K : List Nat) (c d : Cr) : Prop := ∃ A B C, K = A ++ (block K c ++ (B ++ (block K d ++ C)))

/-- **The contents in every container are in the order of their host nodes** (renderer.cross.shared-container,
    renderer.cross.shared-container-nested): for two crossings of a container whose crossings have the same host. -/
def World.Sorted (w : World) : Prop := ∀ b, uniform (w.reg b) = true → ∀ c ∈ w.reg b, ∀ d ∈ w.reg b,
  Precedes w.st c.node d.node → InOrder (kidsOf w.st b) c d

theorem Lay.order {q : Nat → Prop} {K0 K : List Nat} {cs : List Cr} (h : Lay q K0 K cs) {c d : Cr} (hs : [c, d].Sublist cs) :
    ∃ A B C, K = A ++ (block K0 c ++ (B ++ (block K0 d ++ C))) := by
  induction h with
  | nil K => cases hs
  | cons A B x cs _ hl ih =>
    cases hs with
    | cons _ hs =>
      obtain ⟨A', B', C', rfl⟩ := ih hs
      exact ⟨A ++ (block K0 x ++ A'), B', C', by simp⟩
    | cons_cons _ hs =>
      obtain ⟨A', B', rfl⟩ := infix_of.mp (hl.at d (hs.subset (by simp))).1
      exact ⟨A, A', B', rfl⟩

theorem pair_sub {c d : Cr} (hne : c ≠ d) : ∀ {l : List Cr}, c ∈ l → d ∈ l → [c, d].Sublist l ∨ [d, c].Sublist l
  | x :: l, hc, hd => by
    rcases List.mem_cons.mp hc with rfl | h1 <;> rcases List.mem_cons.mp hd with rfl | h2
    · exact absurd rfl hne
    · exact .inl ((List.singleton_sublist.mpr h2).cons_cons _)
    · exact .inr ((List.singleton_sublist.mpr h1).cons_cons _)
    · exact (pair_sub hne h1 h2).imp (.cons _) (.cons _)

theorem ltPath_head (s : S) (K K' : List Nat) : ∀ (a b : List Nat), (∀ d e, a.headD d = b.headD e) → ltPath s K a b = ltPath s K' a b
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by obtain rfl : x = y := h 0 0; simp [ltPath]

theorem root_head (w : World) (c d : Cr) (h : w.root c = w.root d) : ∀ x y, (w.path c).headD x = (w.path d).headD y := by
  unfold World.root at h
  have h1 := path_ne (s := w.st) w.next c.node
  have h2 := path_ne (s := w.st) w.next d.node
  unfold World.path at h ⊢
  cases e1 : path w.st w.next c.node with
  | nil => exact absurd e1 h1
  | cons x xs => cases e2 : path w.st w.next d.node with
    | nil => exact absurd e2 h2
    | cons y ys => rw [e1, e2] at h; exact fun _ _ => h

/-- The host nodes of the crossings of a container that are in one tree have an order. -/
theorem lt_orders {z : Cfg} {w : World} (h : Inv z w) (b τ : Nat) : Orders w.lt ((w.reg b).filter fun c => decide (w.root c = τ)) where
  total c hc d hd hne := by
    obtain ⟨hc, ec⟩ := List.mem_filter.mp hc
    obtain ⟨hd, ed⟩ := List.mem_filter.mp hd
    have hr : w.root c = w.root d := by simp at ec ed; rw [ec, ed]
    have hh := root_head w c d hr
    have p1 := path_down h.tree c.node
    have p2 := path_down h.tree d.node
    have e0 : (path w.st w.next d.node).headD d.node = (path w.st w.next c.node).headD c.node := (hh _ _).symm
    rw [e0] at p2
    have := ltPath_total w.st _ _ _ p1 p2 (path_ne _ _) (path_ne _ _) (fun n hn => by
      rw [path_last] at hn; cases hn; exact h.leaf b c hc) (fun n hn => by rw [path_last] at hn; cases hn; exact h.leaf b d hd)
    rcases this with e | e | e
    · refine absurd (h.uniq b b c d hc hd ?_) hne
      have := congrArg List.getLast? e
      rw [path_last, path_last] at this; exact Option.some.inj this
    · left; unfold World.lt; rw [ltPath_head _ _ [(path w.st w.next c.node).headD c.node] _ _ hh]; exact e
    · right; unfold World.lt; rw [ltPath_head _ _ [(path w.st w.next c.node).headD c.node] _ _ (fun x y => (hh y x).symm)]; exact e
  trans a b c := ltPath_trans _ _ _ _ _

theorem group_sorted {z : Cfg} {w : World} (h : Inv z w) (b τ : Nat) :
    (isort w.lt ((w.reg b).filter fun c => decide (w.root c = τ))).Pairwise (w.lt · · = true) :=
  isort_sorted (lt_orders h b τ) ((h.nodup b).sublist List.filter_sublist)

theorem set_sorted {z : Cfg} {w : World} (h : Inv z w) {b : Nat} (hs : w.order (w.reg b) = w.reg b) {c d : Cr} (hc : c ∈ w.reg b)
    (hd : d ∈ w.reg b) (hp : Precedes w.st c.node d.node) : InOrder (kidsOf w.st b) c d := by
  obtain ⟨h1, h2⟩ := lt_of_precedes h.tree hp []
  have hr : w.root d = w.root c := (h2 c.node d.node).symm
  have hlt : w.lt c d = true := h1
  have hne : c ≠ d := by rintro rfl; unfold World.lt at hlt; rw [ltPath_irrefl] at hlt; cases hlt
  have hg := group_sorted h b (w.root c)
  rw [← order_filter, hs] at hg
  refine (h.laid b |>.lay (h.tree.nodup b)).order ?_
  refine ((pair_sub hne (l := (w.reg b).filter fun x => decide (w.root x = w.root c)) (by simp [hc]) (by simp [hd, hr])).resolve_right fun hh => ?_).trans List.filter_sublist
  have : w.lt d c = true := by simpa using hg.sublist hh
  have := ltPath_trans _ _ _ _ _ hlt this
  rw [ltPath_irrefl] at this; cases this

/-- **When no content moves any more, every shared container is in the order of its host nodes**
    (renderer.cross.shared-container-nested). -/
theorem settle_ok {z : Cfg} : ∀ (f : Nat) (w w' : World), Inv z w → settle f w = some w' → Inv z w' ∧ Same w w' ∧ w'.Sorted
  | 0, _, _, _, h => by cases h
  | f + 1, w, w', h, e => by
    obtain ⟨a1, a2, a3⟩ := pass_ok w.boxes w h
    unfold settle at e
    dsimp only at e
    split at e
    · obtain ⟨b1, b2, b3⟩ := settle_ok f _ _ a1 e
      exact ⟨b1, a2.trans b2, b3⟩
    · rename_i hm
      cases e
      obtain ⟨c1, c2⟩ := a3 (by simpa using hm)
      rw [c1]
      refine ⟨h, .refl w, fun b hu c hc d hd hp => ?_⟩
      exact set_sorted h (c2 b (h.boxes b fun e => by rw [e] at hc; cases hc) hu) hc hd hp

/-! ## The repetition ends -/

/-- **The containers are not nested in a cycle.** There is a number for each container such that a container whose content has the
    host node of a crossing of another container has a smaller number. Containers whose crossings have several hosts, or with only one
    crossing, are never synchronized, and do not count. -/
def Acyclic (w : World) : Prop := ∃ ρ : Nat → Nat, ∀ b b', uniform (w.reg b) = true → uniform (w.reg b') = true → 1 < (w.reg b').length →
  ∀ c ∈ w.reg b, b' ∈ (w.path c).dropLast → ρ b' < ρ b

theorem ltPath_congr {s s' : S} : ∀ (K a b : List Nat), (∀ x ∈ a.dropLast, kidsOf s' x = kidsOf s x) → ltPath s' K a b = ltPath s K a b
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | K, x :: xs, y :: ys, h => by
    unfold ltPath
    split
    · cases xs with
      | nil => simp [ltPath]
      | cons u us =>
        rw [h x (by simp)]
        exact ltPath_congr _ _ _ fun z hz => h z (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hz)
    · rfl

theorem ins_congr {lt lt' : Cr → Cr → Bool} (x : Cr) : ∀ l : List Cr, (∀ y ∈ l, lt' x y = lt x y) → ins lt' x l = ins lt x l
  | [], _ => rfl
  | y :: ys, h => by unfold ins; rw [h y (by simp), ins_congr x ys fun z hz => h z (by simp [hz])]

theorem isort_congr {lt lt' : Cr → Cr → Bool} : ∀ l : List Cr, (∀ x ∈ l, ∀ y ∈ l, lt' x y = lt x y) → isort lt' l = isort lt l
  | [], _ => rfl
  | x :: xs, h => by
    unfold isort
    rw [isort_congr xs fun a ha b hb => h a (by simp [ha]) b (by simp [hb])]
    exact ins_congr x _ fun y hy => h x (by simp) y (by simp [(isort_perm lt xs).mem_iff.mp hy])

theorem same_path {w w' : World} (h : Same w w') (c : Cr) : w'.path c = w.path c := by
  unfold World.path; rw [h.next]
  generalize w.next = f
  generalize c.node = n
  induction f generalizing n with
  | zero => rfl
  | succ f ih => unfold path; rw [h.par]; split <;> simp [ih]

theorem Acyclic.same {w w' : World} (h : Same w w') (ha : Acyclic w) : Acyclic w' := by
  obtain ⟨ρ, hρ⟩ := ha
  refine ⟨ρ, fun b b' hu hu' hne c hc hm => ?_⟩
  rw [Same.uniform_iff (h.reg _)] at hu hu'
  rw [same_path h] at hm
  exact hρ b b' hu hu' (by rw [← (h.reg b').length_eq]; exact hne) c ((h.reg b).mem_iff.mp hc) hm

theorem order_congr {w w' : World} (h : Same w w') (cs : List Cr) (hk : ∀ c ∈ cs, ∀ x ∈ (w.path c).dropLast, kidsOf w'.st x = kidsOf w.st x) :
    w'.order cs = w.order cs := by
  have h1 : w'.root = w.root := funext fun c => by unfold World.root; rw [same_path h]
  unfold World.order
  rw [h1]
  congr 1
  funext τ
  refine isort_congr _ fun c hc d hd => ?_
  unfold World.lt
  rw [same_path h, same_path h]
  exact ltPath_congr _ _ _ (hk c (List.mem_filter.mp hc).1)

section
variable {z : Cfg} {ρ : Nat → Nat}

/-- `ρ` numbers the containers as `Acyclic` says. -/
def Ranks (ρ : Nat → Nat) (w : World) : Prop := ∀ b b', uniform (w.reg b) = true → uniform (w.reg b') = true → 1 < (w.reg b').length →
  ∀ c ∈ w.reg b, b' ∈ (w.path c).dropLast → ρ b' < ρ b

theorem Ranks.same {w w' : World} (h : Same w w') (ha : Ranks ρ w) : Ranks ρ w' := by
  intro b b' hu hu' hne c hc hm
  rw [Same.uniform_iff (h.reg _)] at hu hu'
  rw [same_path h] at hm
  exact ha b b' hu hu' (by rw [← (h.reg b').length_eq]; exact hne) c ((h.reg b).mem_iff.mp hc) hm

theorem set_one {w : World} {b : Nat} (h : (w.reg b).length ≤ 1) : w.Set b := fun _ => by
  have hp := order_perm w (w.reg b)
  match e : w.reg b, h with
  | [], _ => rfl
  | [c], _ => rw [e] at hp; exact hp.eq_singleton

theorem set_nil {w : World} {b : Nat} (h : w.reg b = []) : w.Set b := set_one (by simp [h])

/-- A container that is synchronized stays so when a container is synchronized that has none of its host nodes. -/
theorem set_stays {w : World} (h : Inv z w) {b b' : Nat} (hs : w.Set b)
    (hn : b' ≠ b → w.Set b' ∨ ∀ c ∈ w.reg b, b' ∉ (w.path c).dropLast) : (syncBox w b').1.Set b := by
  obtain ⟨_, a2, a3, a4, a5⟩ := syncBox_ok h b'
  cases e : (syncBox w b').2 with
  | false => rw [(a4 e).1]; exact hs
  | true =>
    by_cases hb : b' = b
    · subst hb; exact absurd hs (a5 e).1
    · have hn := (hn hb).resolve_left (a5 e).1
      have e2 := (a3 b (Ne.symm hb)).2
      intro hu
      rw [e2] at hu ⊢
      rw [order_congr a2 _ fun c hc x hx => (a3 x fun e => hn c hc (e ▸ hx)).1]
      exact hs hu

/-- A container is synchronized after its synchronization, when it has none of its own host nodes. -/
theorem set_done {w : World} (h : Inv z w) {b : Nat} (hn : uniform (w.reg b) = true → ∀ c ∈ w.reg b, b ∉ (w.path c).dropLast) : (syncBox w b).1.Set b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := syncBox_ok h b
  cases e : (syncBox w b).2 with
  | false => rw [(a4 e).1]; exact (a4 e).2
  | true =>
    have e2 := (a5 e).2
    intro hu
    rw [Same.uniform_iff (a2.reg b)] at hu
    rw [e2, order_congr a2 _ fun c hc x hx => (a3 x fun e => hn hu c ((order_perm w (w.reg b)).mem_iff.mp hc) (e ▸ hx)).1]
    refine order_id w _ fun τ => ?_
    rw [order_filter]
    exact group_sorted h b τ

theorem pass_set {n : Nat} : ∀ (bs : List Nat) (w : World), Inv z w → Ranks ρ w → (∀ b, ρ b < n → w.Set b) →
    ∀ vs : List Nat, (∀ b ∈ vs, ρ b ≤ n → w.Set b) → ∀ b, (b ∈ vs ∨ b ∈ bs) → ρ b ≤ n → (pass bs w).1.Set b
  | [], w, _, _, _, vs, hv, b, hb, hr => hv b (by simpa using hb) hr
  | b0 :: bs, w, h, hρ, hn, vs, hv, b, hb, hr => by
    obtain ⟨a1, a2, _, _, _⟩ := syncBox_ok h b0
    have key : ∀ q, w.Set q → ρ q ≤ n → (syncBox w b0).1.Set q := fun q hq hr hu => by
      rw [Same.uniform_iff (a2.reg q)] at hu
      refine set_stays h hq (fun hne => ?_) (by rw [Same.uniform_iff (a2.reg q)]; exact hu)
      by_cases hs : w.Set b0
      · exact .inl hs
      · refine .inr fun c hc hm => ?_
        have hs' : uniform (w.reg b0) = true := by
          cases e : uniform (w.reg b0) with
          | true => rfl
          | false => exact absurd (fun h => by rw [e] at h; cases h) hs
        have := hρ q b0 hu hs' (Nat.lt_of_not_le fun e => hs (set_one e)) c hc hm
        exact hs (hn b0 (by omega))
    refine pass_set bs _ a1 (hρ.same a2) (fun q hq => key q (hn q hq) (by omega)) (b0 :: vs) (fun q hq hr => ?_) b ?_ hr
    · rcases List.mem_cons.mp hq with rfl | hq
      · by_cases h1 : (w.reg q).length ≤ 1
        · exact set_one (by rw [(a2.reg q).length_eq]; exact h1)
        · refine set_done h fun hu c hc hm => ?_
          have := hρ q q hu hu (by omega) c hc hm
          omega
      · exact key q (hv q hq hr) hr
    · simp only [List.mem_cons] at hb ⊢
      rcases hb with hb | rfl | hb
      · exact .inl (.inr hb)
      · exact .inl (.inl rfl)
      · exact .inr hb

theorem pass_quiet : ∀ (bs : List Nat) (w : World), (∀ b, w.Set b) → pass bs w = (w, false)
  | [], _, _ => rfl
  | b :: bs, w, h => by
    have e : syncBox w b = (w, false) := by
      unfold syncBox; split
      · rename_i hu; dsimp only; rw [ite_eq_left (h b hu)]
      · rfl
    unfold pass; rw [e]; dsimp only; rw [pass_quiet bs w h]; rfl

theorem settle_set {n m : Nat} : ∀ (f : Nat) (w : World), Inv z w → Ranks ρ w → (∀ b ∈ w.boxes, ρ b < m) → (∀ b, ρ b < n → w.Set b) →
    m ≤ n + f → (settle (f + 1) w).isSome = true := by
  intro f
  induction f generalizing n with
  | zero =>
    intro w h _ hm hn hf
    have : ∀ b, w.Set b := fun b => by
      by_cases e : w.reg b = []
      · exact set_nil e
      · exact hn b (by have := hm b (h.boxes b e); omega)
    unfold settle; rw [pass_quiet _ _ this]; rfl
  | succ f ih =>
    intro w h hρ hm hn hf
    unfold settle
    dsimp only
    split
    · obtain ⟨a1, a2, _⟩ := pass_ok w.boxes w h
      refine ih (n := n + 1) _ a1 (hρ.same a2) (by rw [a2.boxes]; exact hm) (fun b hb => ?_) (by omega)
      by_cases e : w.reg b = []
      · exact set_nil (perm_nil (a2.reg b) e)
      · exact pass_set w.boxes w h hρ hn [] (by simp) b (.inr (h.boxes b e)) (by omega)
    · rfl

theorem countP_lt {p q : Nat → Bool} {x : Nat} : ∀ {l : List Nat}, (∀ y ∈ l, p y = true → q y = true) → x ∈ l → p x = false → q x = true →
    l.countP p < l.countP q
  | y :: l, h, hx, h1, h2 => by
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left fun z hz => h z (by simp [hz])
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [List.countP_cons_of_neg (by simp [h1]), List.countP_cons_of_pos h2]; omega
    · have ih := countP_lt (fun z hz => h z (by simp [hz])) hx h1 h2
      by_cases e : p y = true
      · rw [List.countP_cons_of_pos e, List.countP_cons_of_pos (h y (by simp) e)]; omega
      · rw [List.countP_cons_of_neg e]
        by_cases e' : q y = true
        · rw [List.countP_cons_of_pos e']; omega
        · rw [List.countP_cons_of_neg e']; omega

/-- **The repetition ends** (renderer.cross.shared-container-nested): when the containers are not nested in a cycle, no content moves
    any more after at most one round for each container and one more. -/
theorem settle_ends {w : World} (h : Inv z w) (ha : Acyclic w) {f : Nat} (hf : w.boxes.length < f) : ∃ w', settle f w = some w' := by
  obtain ⟨ρ, hρ⟩ := ha
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hr : Ranks (fun b => w.boxes.countP fun y => decide (ρ y < ρ b)) w := fun b b' hu hu' hne c hc hm => by
    have := hρ b b' hu hu' hne c hc hm
    refine countP_lt (x := b') (fun y _ hy => ?_) (h.boxes b' fun e => by rw [e] at hne; simp at hne) (by simp) (by simpa using this)
    simp only [decide_eq_true_eq] at hy ⊢; omega
  refine Option.isSome_iff_exists.mp (settle_set (n := 0) (m := w.boxes.length) g w h hr (fun b hb => ?_) (fun b hb => by omega) (by omega))
  have := countP_lt (p := fun y => decide (ρ y < ρ b)) (q := fun _ => true) (x := b) (l := w.boxes) (by simp) hb (by simp) rfl
  simpa using this

end

end SvelteElements.Pkg22CustomRenderers08
