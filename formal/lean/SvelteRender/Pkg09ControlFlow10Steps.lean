/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: what an update does at one block. `blocks` lists the
  blocks of content with their units. `Lift`: a block that is in the content before and, shown, after an
  update has been updated by `slotUpd` from its units before, and the other events of the update are not
  about its nodes, except for the transitions of a unit around it that is selected again (`Seg`).
-/
import SvelteRender.Pkg09ControlFlow10Inv

set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg09ControlFlow10

open MotionU (UDir schedulesIntro)
open Pkg09ControlFlow05 (JV toBool sameValueZero)

/-! ## The invariant of content -/

/-- The keys of items (sec-eachitemkey). -/
def Key.isItem : Key → Bool
  | .item _ | .pos _ => true
  | _ => false

/-- The units `us` of a block that shows the units `w`: their keys are different; each unit of `w` is shown;
    no unit is finished; units that share an outro group are items of the same each block. -/
structure SlotOk (w : List (Key × Scope)) (us : List U) : Prop where
  keys : Distinct us
  shown : ∀ x ∈ w, ∃ u ∈ us, u.2.1 = .on ∧ (x.1 == u.1) = true
  waits : ∀ u ∈ us, finished us u.2.1 = false
  alone : ∀ u ∈ us, ∀ v ∈ us, ∀ g t t', u.2.1 = .leaving g t → v.2.1 = .leaving g t' →
    (u.1 == v.1) = true ∨ (u.1.isItem = true ∧ v.1.isItem = true)

mutual
/-- Content that was updated in the scope `sc`: its texts show the values of their expressions there, and its
    blocks have the units that they show there. The outro groups are smaller than `m`. -/
def Good (m : Nat) (sc : Scope) : N → Prop
  | .nil => True
  | .text _ e v n => v = e sc ∧ Good m sc n
  | .el _ _ _ a n => Good m sc a ∧ Good m sc n
  | .slot _ k _ sc' us n => sc' = sc ∧ SlotOk (k.wants sc) (units us) ∧ GoodU m (k.wants sc) us ∧ Good m sc n
  | .unit .. => False
/-- `Good` for the units of a block that shows `w`: a shown one is in `w` and is updated in its scope there; one
    that is being removed waits for outros of TransitionsOf the unit, and its content has been updated in some
    scope, the last one that it was shown in. -/
def GoodU (m : Nat) (w : List (Key × Scope)) : N → Prop
  | .nil => True
  | .unit key st a n =>
    (match st with
      | .on => ∃ sc, sel w key = some sc ∧ Good m sc a
      | .leaving g todo => g < m ∧ (∀ x ∈ todo, x ∈ outs a) ∧ ∃ sc, Good m sc a) ∧ GoodU m w n
  | _ => False
end

/-- `GoodU` for one unit. -/
def UnitOk (m : Nat) (w : List (Key × Scope)) (u : U) : Prop :=
  match u.2.1 with
  | .on => ∃ sc, sel w u.1 = some sc ∧ Good m sc u.2.2
  | .leaving g todo => g < m ∧ (∀ x ∈ todo, x ∈ outs u.2.2) ∧ ∃ sc, Good m sc u.2.2

theorem goodU_ofUnits {m : Nat} {w : List (Key × Scope)} (l : List U) :
    GoodU m w (ofUnits l) ↔ ∀ u ∈ l, UnitOk m w u := by
  induction l with
  | nil => simp [ofUnits, GoodU]
  | cons u l ih =>
    obtain ⟨key, st, a⟩ := u
    simp only [ofUnits, GoodU, List.mem_cons, forall_eq_or_imp, ih]
    exact Iff.rfl

theorem goodU_units {m : Nat} {w : List (Key × Scope)} (n : N) (h : GoodU m w n) :
    ofUnits (units n) = n ∧ ∀ u ∈ units n, UnitOk m w u := by
  have : ofUnits (units n) = n := by
    induction n with
    | nil => rfl
    | unit key st a n _ ih => simp only [GoodU] at h; simp [units, ofUnits, ih h.2]
    | _ => simp [GoodU] at h
  exact ⟨this, (goodU_ofUnits _).1 (this.symm ▸ h)⟩

theorem good_mono {m m' : Nat} (hm : m ≤ m') (n : N) :
    (∀ sc, Good m sc n → Good m' sc n) ∧ ∀ w, GoodU m w n → GoodU m' w n := by
  induction n with
  | nil => simp [Good, GoodU]
  | text k e v n ih => exact ⟨fun sc h => ⟨h.1, ih.1 sc h.2⟩, fun w h => h.elim⟩
  | el e id dirs a n iha ihn => exact ⟨fun sc h => ⟨iha.1 sc h.1, ihn.1 sc h.2⟩, fun w h => h.elim⟩
  | slot b k body sc us n ihu ihn =>
    exact ⟨fun sc h => ⟨h.1, h.2.1, ihu.2 _ h.2.2.1, ihn.1 sc h.2.2.2⟩, fun w h => h.elim⟩
  | unit key st a n iha ihn =>
    refine ⟨fun sc h => h.elim, fun w h => ?_⟩
    cases st with
    | on => exact ⟨let ⟨sc, h1, h2⟩ := h.1; ⟨sc, h1, iha.1 sc h2⟩, ihn.2 w h.2⟩
    | leaving g todo =>
      exact ⟨⟨Nat.lt_of_lt_of_le h.1.1 hm, h.1.2.1, let ⟨sc, h2⟩ := h.1.2.2; ⟨sc, iha.1 sc h2⟩⟩, ihn.2 w h.2⟩

theorem good_own {m : Nat} (n : N) :
    (∀ sc, Good m sc n → Shape false n ∧ Own n) ∧ ∀ w, GoodU m w n → Shape true n ∧ Own n := by
  induction n with
  | nil => simp [Shape, Own]
  | text k e v n ih => exact ⟨fun sc h => ⟨⟨rfl, (ih.1 sc h.2).1⟩, (ih.1 sc h.2).2⟩, fun w h => h.elim⟩
  | el e id dirs a n iha ihn =>
    exact ⟨fun sc h => ⟨⟨rfl, (iha.1 sc h.1).1, (ihn.1 sc h.2).1⟩, (iha.1 sc h.1).2, (ihn.1 sc h.2).2⟩, fun w h => h.elim⟩
  | slot b k body sc us n ihu ihn =>
    exact ⟨fun sc h => ⟨⟨rfl, (ihu.2 _ h.2.2.1).1, (ihn.1 sc h.2.2.2).1⟩, (ihu.2 _ h.2.2.1).2, (ihn.1 sc h.2.2.2).2⟩,
      fun w h => h.elim⟩
  | unit key st a n iha ihn =>
    refine ⟨fun sc h => h.elim, fun w h => ?_⟩
    cases st with
    | on =>
      obtain ⟨⟨sc, _, h2⟩, h3⟩ := h
      exact ⟨⟨rfl, (iha.1 sc h2).1, (ihn.2 w h3).1⟩, by simp, (iha.1 sc h2).2, (ihn.2 w h3).2⟩
    | leaving g todo =>
      obtain ⟨⟨_, h1, sc, h2⟩, h3⟩ := h
      refine ⟨⟨rfl, (iha.1 sc h2).1, (ihn.2 w h3).1⟩, ?_, (iha.1 sc h2).2, (ihn.2 w h3).2⟩
      intro g' t e x hx
      cases e
      exact tOf_ids _ _ _ x (h1 x hx)

/-! ## One unit in the update of a block -/

/-- The events of a unit that is selected again, or of one around it. -/
def Ev.tin : Ev → Bool
  | .intro _ _ | .abort _ _ => true
  | _ => false

/-- The part from `S0` to `S1` of an operation from `S` to `S'`: the other events are not about the new nodes of the
    part, and not about the nodes `I`, except for intros and aborted outros if `x` is false. -/
def Seg (S S0 S1 S' : St) (x : Bool) (I : List Nat) : Prop :=
  S.nid ≤ S0.nid ∧ S0.nid ≤ S1.nid ∧ S1.nid ≤ S'.nid ∧ ∃ p q, S0.hist = S.hist ++ p ∧ S'.hist = S1.hist ++ q ∧
    ∀ ev ∈ p ++ q, (ev.node ∈ I → x = false ∧ ev.tin = true) ∧ ¬(S0.nid ≤ ev.node ∧ ev.node < S1.nid)

theorem Seg.refl {S S' : St} (h : S.nid ≤ S'.nid) (x : Bool) (I : List Nat) : Seg S S S' S' x I :=
  ⟨Nat.le_refl _, h, Nat.le_refl _, [], [], by simp, by simp, by simp⟩

theorem Seg.weak {S S0 S1 S' : St} {I : List Nat} (h : Seg S S0 S1 S' true I) (x : Bool) : Seg S S0 S1 S' x I := by
  obtain ⟨h1, h2, h3, p, q, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, p, q, h4, h5, fun ev hev => ⟨fun hi => absurd ((h6 ev hev).1 hi).1 (by simp), (h6 ev hev).2⟩⟩

theorem Seg.trans {S S0 S1 S' T0 T1 : St} {x y : Bool} {I J : List Nat} (h : Seg S S0 S1 S' x I)
    (h' : Seg S0 T0 T1 S1 y J) (hx : y = true → x = true) (hJ : ∀ n ∈ J, n ∈ I) :
    Seg S T0 T1 S' y J := by
  obtain ⟨h1, h2, h3, p, q, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, p', q', g4, g5, g6⟩ := h'
  refine ⟨by omega, g2, by omega, p ++ p', q' ++ q, by rw [g4, h4, List.append_assoc],
    by rw [h5, g5, List.append_assoc], fun ev hev => ?_⟩
  have : ev ∈ p ++ q ∨ ev ∈ p' ++ q' := by
    simp only [List.mem_append] at hev ⊢
    rcases hev with (h | h) | h | h <;> simp [h]
  rcases this with h | h
  · refine ⟨fun hj => ?_, fun hc => (h6 ev h).2 ⟨by omega, by omega⟩⟩
    obtain ⟨e1, e2⟩ := (h6 ev h).1 (hJ _ hj)
    refine ⟨?_, e2⟩
    cases y with
    | false => rfl
    | true => rw [hx rfl] at e1; simp at e1
  · exact g6 ev h

/-- An operation on other nodes before. -/
theorem Seg.after {A B : List Nat} {S S1 S' T0 T1 : St} {e : List Ev} {y : Bool} {J : List Nat}
    (h : Post A S S1 B e) (h' : Seg S1 T0 T1 S' y J) (hA : ∀ n ∈ A, n ∉ J) (hl : ∀ n ∈ A, n < S.nid)
    (hj : ∀ n ∈ J, n < S.nid) : Seg S T0 T1 S' y J := by
  have l := h.le
  have ⟨g1, g2, g3, _⟩ := h'
  refine Seg.trans (I := J) (x := true) ⟨l, by omega, Nat.le_refl _, e, [], h.hist, by simp, fun ev hev => ?_⟩ h' (by simp) (by simp)
  rw [List.append_nil] at hev
  rcases h.ev ev hev with h1 | h1
  · exact ⟨fun hc => absurd hc (hA _ h1), fun hc => by have := hl _ h1; omega⟩
  · exact ⟨fun hc => by have := hj _ hc; omega, fun hc => by omega⟩

/-- An operation on other nodes afterwards. -/
theorem Seg.before {A B : List Nat} {S S1 S' T0 T1 : St} {e : List Ev} {y : Bool} {J : List Nat}
    (h' : Seg S T0 T1 S1 y J) (h : Post A S1 S' B e) (hA : ∀ n ∈ A, n ∉ J) (hl : ∀ n ∈ A, n < S.nid)
    (hj : ∀ n ∈ J, n < S.nid) : Seg S T0 T1 S' y J := by
  have l := h.le
  have ⟨g1, g2, g3, _⟩ := h'
  refine Seg.trans (I := J) (x := true) ⟨Nat.le_refl _, by omega, l, [], e, by simp, h.hist, fun ev hev => ?_⟩ h' (by simp) (by simp)
  rw [List.nil_append] at hev
  rcases h.ev ev hev with h1 | h1
  · exact ⟨fun hc => absurd hc (hA _ h1), fun hc => by have := hl _ h1; omega⟩
  · exact ⟨fun hc => by have := hj _ hc; omega, fun hc => by omega⟩

/-- The update of one unit from `S0` to `S1`. -/
def UnitStep (w : List (Key × Scope)) (g : Nat) (S0 S1 : St) (u u' : U) : Prop :=
  match sel w u.1 with
  | some sc => u' = (u.1, .on, (upd (S0.emit (resumed u.2.1 u.2.2)) sc u.2.2).2) ∧
      S1 = (upd (S0.emit (resumed u.2.1 u.2.2)) sc u.2.2).1
  | none => match u.2.1 with
    | .on => u' = (u.1, .leaving g (outs u.2.2), u.2.2) ∧ S1 = S0.emit ((outs u.2.2).map fun x => .outro x.1 x.2)
    | .leaving _ _ => u' = u ∧ S1 = S0

theorem updUnits_keys (n : N) : ∀ (S : St) (w : List (Key × Scope)) (g : Nat),
    (updUnits S w g n).2.map (·.1) = (units n).map (·.1) := by
  induction n with
  | unit key st a n _ ih =>
    intro S w g
    simp only [updUnits, units]
    split
    · simp [ih]
    · split <;> simp [ih]
  | _ => simp [updUnits, units]

/-- Every unit of a block is updated in its own part of the update. -/
theorem updUnits_unit (n : N) : Shape true n → Own n → (ids n).Nodup →
    ∀ (S : St) (w : List (Key × Scope)) (g : Nat), (∀ m ∈ ids n, m < S.nid) →
    ∀ u ∈ units n, ∃ u' ∈ (updUnits S w g n).2, ∃ S0 S1, UnitStep w g S0 S1 u u' ∧
      Seg S S0 S1 (updUnits S w g n).1 true (ids u.2.2) := by
  induction n with
  | unit key st a n _ ih =>
    intro hs ho hd S w g hl u hu
    simp only [ids] at hd hl
    have hd' := List.nodup_append.1 hd
    have hdj : ∀ m ∈ ids n, m ∉ ids a := fun m h1 h2 => hd'.2.2 m h2 m h1 rfl
    have hla : ∀ m ∈ ids a, m < S.nid := fun m hm => hl m (List.mem_append_left _ hm)
    have hln : ∀ m ∈ ids n, m < S.nid := fun m hm => hl m (List.mem_append_right _ hm)
    -- the head, from `S` to `S1`, and the rest
    have main : ∀ (S1 : St) (st' : USt) (a' : N) (e : List Ev), UnitStep w g S S1 (key, st, a) (key, st', a') →
        Post (ids a) S S1 (ids a') e →
        ∃ u' ∈ (key, st', a') :: (updUnits S1 w g n).2, ∃ S0 S2, UnitStep w g S0 S2 u u' ∧
          Seg S S0 S2 (updUnits S1 w g n).1 true (ids u.2.2) := by
      intro S1 st' a' e h1 h2
      have hln' : ∀ m ∈ ids n, m < S1.nid := fun m hm => Nat.lt_of_lt_of_le (hln m hm) h2.le
      rcases List.mem_cons.1 hu with rfl | hu
      · obtain ⟨e', h3⟩ := (upd_post n).2 hs.2.2 ho.2.2 hd'.2.1 S1 w g hln'
        exact ⟨_, List.mem_cons_self, S, S1, h1,
          (Seg.refl h2.le true _).before h3 hdj hln hla⟩
      · obtain ⟨u', hu', S0, S2, h3, h4⟩ := ih hs.2.2 ho.2.2 hd'.2.1 S1 w g hln' u hu
        have hsub : ∀ m ∈ ids u.2.2, m ∈ ids n := fun m hm =>
          ids_units n m (List.mem_flatMap.2 ⟨u, hu, hm⟩)
        exact ⟨u', List.mem_cons_of_mem _ hu', S0, S2, h3,
          h4.after h2 (fun m h1 h2 => hdj m (hsub m h2) h1) hla (fun m hm => hln m (hsub m hm))⟩
    have keep : ∀ evs0, (∀ x ∈ evs0, x.node ∈ ids a ∧ (∀ n, x ≠ .gone n) ∧ ∀ n, x ≠ .create n) →
        Post (ids a) S (S.emit evs0) (ids a) (evs0 ++ []) := fun evs0 h0 =>
      Post.front ⟨Nat.le_refl _, hd'.1, fun n hn => .inl hn, by simp, by simp, by simp, fun n hn => .inl hn, by simp⟩ h0
    simp only [updUnits]
    split
    · rename_i sc hsel
      obtain ⟨e1, h1⟩ := (upd_post a).1 hs.2.1 ho.2.1 hd'.1 (S.emit (resumed st a)) sc hla
      exact main _ _ _ _ (by simp [UnitStep, hsel]) (h1.front (resumed_node st a ho.1))
    · rename_i hsel
      split
      · exact main _ _ _ _ (by simp [UnitStep, hsel]) (keep _ (by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ⟨tOf_ids _ _ _ y hy, by simp, by simp⟩))
      · have h1 := keep [] (by simp)
        rw [emit_nil] at h1
        exact main _ _ _ _ (by simp [UnitStep, hsel]) h1
  | _ => intro _ _ _ S w g _ u hu; simp [units] at hu

theorem distinct_map {α : Type} (l : List (Key × α)) :
    Distinct l ↔ (l.map (·.1)).Pairwise (fun x y => (x == y) = false) := by
  unfold Distinct
  exact (List.pairwise_map (f := fun x : Key × α => x.1) (R := fun x y : Key => (x == y) = false)).symm

theorem unitStep_key {w : List (Key × Scope)} {g : Nat} {S0 S1 : St} {u u' : U} (h : UnitStep w g S0 S1 u u') :
    u'.1 = u.1 := by
  unfold UnitStep at h
  split at h
  · rw [h.1]
  · split at h
    · rw [h.1]
    · rw [h.1]

/-- Every unit after the update of the units comes from a unit before it. -/
theorem updUnits_from (n : N) (hs : Shape true n) (ho : Own n) (hd : (ids n).Nodup) (hk : Distinct (units n))
    (S : St) (w : List (Key × Scope)) (g : Nat) (hl : ∀ m ∈ ids n, m < S.nid) :
    ∀ u' ∈ (updUnits S w g n).2, ∃ u ∈ units n, ∃ S0 S1, UnitStep w g S0 S1 u u' ∧
      Seg S S0 S1 (updUnits S w g n).1 true (ids u.2.2) := by
  intro u' hu'
  have hk' : Distinct (updUnits S w g n).2 := by
    rw [distinct_map] at hk ⊢
    rw [updUnits_keys]
    exact hk
  have : u'.1 ∈ (units n).map (·.1) := by
    rw [← updUnits_keys n S w g]
    exact List.mem_map_of_mem hu'
  obtain ⟨u, hu, e⟩ := List.mem_map.1 this
  obtain ⟨v, hv, S0, S1, h1, h2⟩ := updUnits_unit n hs ho hd S w g hl u hu
  have : v = u' := hk'.eq hv hu' (by rw [unitStep_key h1, e]; exact Key.beq_refl _)
  exact ⟨u, hu, S0, S1, this ▸ h1, h2⟩

/-- The new units of a block. -/
theorem instUnits_unit {f : St → Key × Scope → St × N}
    (hf : ∀ S w, ∃ evs, Post [] S (f S w).1 (ids (f S w).2) evs) : ∀ (ws : List (Key × Scope)) (S : St),
    (instUnits f S ws).2.map (·.1) = ws.map (·.1) ∧
    (∀ x ∈ ws, ∃ S0, (x.1, .on, (f S0 x).2) ∈ (instUnits f S ws).2 ∧
      Seg S S0 (f S0 x).1 (instUnits f S ws).1 true []) ∧
    ∀ u' ∈ (instUnits f S ws).2, ∃ x ∈ ws, ∃ S0, u' = (x.1, .on, (f S0 x).2) ∧
      Seg S S0 (f S0 x).1 (instUnits f S ws).1 true [] := by
  intro ws
  induction ws with
  | nil => intro S; simp [instUnits]
  | cons w ws ih =>
    intro S
    obtain ⟨e1, h1⟩ := hf S w
    obtain ⟨i1, i2, i3⟩ := ih (f S w).1
    obtain ⟨e2, h2⟩ := instUnits_post hf ws (f S w).1
    have hh : Seg S S (f S w).1 (instUnits f S (w :: ws)).1 true [] :=
      (Seg.refl h1.le true _).before h2 (by simp) (by simp) (by simp)
    refine ⟨by simp [instUnits, i1], fun x hx => ?_, fun u' hu' => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨S, List.mem_cons_self, hh⟩
      · obtain ⟨S0, h3, h4⟩ := i2 x hx
        exact ⟨S0, List.mem_cons_of_mem _ h3, h4.after h1 (by simp) (by simp) (by simp)⟩
    · rcases List.mem_cons.1 hu' with rfl | hu'
      · exact ⟨w, List.mem_cons_self, S, rfl, hh⟩
      · obtain ⟨x, hx, S0, h3, h4⟩ := i3 u' hu'
        exact ⟨x, List.mem_cons_of_mem _ hx, S0, h3, h4.after h1 (by simp) (by simp) (by simp)⟩

/-! ## Blocks -/

/-- A block of content. -/
structure Blk where
  b : Nat
  k : Kind
  body : Nat → T
  sc : Scope
  us : N

/-- The blocks of content, each with whether it is shown: whether `l` holds and no unit of the content that is
    being removed encloses it. -/
def blocks (l : Bool) : N → List (Bool × Blk)
  | .nil => []
  | .text _ _ _ n => blocks l n
  | .el _ _ _ a n => blocks l a ++ blocks l n
  | .slot b k body sc us n => (l, ⟨b, k, body, sc, us⟩) :: (blocks l us ++ blocks l n)
  | .unit _ st a n => blocks (l && decide (st = .on)) a ++ blocks l n

theorem blocks_ids (n : N) : ∀ (l : Bool), ∀ s ∈ blocks l n, s.2.b ∈ ids n ∧ ∀ m ∈ ids s.2.us, m ∈ ids n := by
  induction n with
  | nil => simp [blocks]
  | text m e v n ih =>
    intro l s hs
    exact ⟨List.mem_cons_of_mem _ (ih l s hs).1, fun m hm => List.mem_cons_of_mem _ ((ih l s hs).2 m hm)⟩
  | el e id dirs a n iha ihn =>
    intro l s hs
    simp only [ids, List.mem_cons, List.mem_append]
    rcases List.mem_append.1 hs with hs | hs
    · exact ⟨.inr (.inl (iha l s hs).1), fun m hm => .inr (.inl ((iha l s hs).2 m hm))⟩
    · exact ⟨.inr (.inr (ihn l s hs).1), fun m hm => .inr (.inr ((ihn l s hs).2 m hm))⟩
  | slot b k body sc us n ihu ihn =>
    intro l s hs
    simp only [ids, List.mem_cons, List.mem_append]
    simp only [blocks, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact ⟨.inl rfl, fun m hm => .inr (.inl hm)⟩
    · exact ⟨.inr (.inl (ihu l s hs).1), fun m hm => .inr (.inl ((ihu l s hs).2 m hm))⟩
    · exact ⟨.inr (.inr (ihn l s hs).1), fun m hm => .inr (.inr ((ihn l s hs).2 m hm))⟩
  | unit key st a n iha ihn =>
    intro l s hs
    simp only [ids, List.mem_append]
    rcases List.mem_append.1 hs with hs | hs
    · exact ⟨.inl (iha _ s hs).1, fun m hm => .inl ((iha _ s hs).2 m hm)⟩
    · exact ⟨.inr (ihn l s hs).1, fun m hm => .inr ((ihn l s hs).2 m hm)⟩

theorem blocks_false (n : N) : ∀ s ∈ blocks false n, s.1 = false := by
  induction n with
  | nil => simp [blocks]
  | text m e v n ih => exact ih
  | el e id dirs a n iha ihn => exact fun s hs => (List.mem_append.1 hs).elim (iha s) (ihn s)
  | slot b k body sc us n ihu ihn =>
    intro s hs
    simp only [blocks, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · rfl
    · exact ihu s hs
    · exact ihn s hs
  | unit key st a n iha ihn =>
    intro s hs
    simp only [blocks, Bool.false_and, List.mem_append] at hs
    exact hs.elim (iha s) (ihn s)

/-- A shown block of units is in a shown unit. -/
theorem blocks_units (l : List U) (s : Blk) (h : (true, s) ∈ blocks true (ofUnits l)) :
    ∃ u ∈ l, u.2.1 = .on ∧ (true, s) ∈ blocks true u.2.2 := by
  induction l with
  | nil => simp [ofUnits, blocks] at h
  | cons u l ih =>
    simp only [ofUnits, blocks, List.mem_append, Bool.true_and] at h
    rcases h with h | h
    · by_cases hu : u.2.1 = .on
      · exact ⟨u, List.mem_cons_self, hu, by simpa [hu] using h⟩
      · rw [decide_eq_false hu] at h
        exact absurd (blocks_false _ _ h) (by simp)
    · obtain ⟨v, hv, h⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- `s'` is the block `s` after an update from `S` to `S'` (see the head of the file). -/
def Lift (S S' : St) (l : Bool) (s s' : Blk) : Prop :=
  s'.b = s.b ∧ s'.k = s.k ∧ s'.body = s.body ∧ ∃ S0, s'.us = ofUnits (slotUpd S0 s.k s.body s'.sc s.us).2 ∧
    Seg S S0 (slotUpd S0 s.k s.body s'.sc s.us).1 S' l (ids s.us)

/-- `slotUpd` as an operation on the nodes of the units. -/
theorem slotUpd_post {us : N} (hs : Shape true us) (ho : Own us) (hd : (ids us).Nodup) (S : St) (k : Kind)
    (body : Nat → T) (sc : Scope) (hl : ∀ n ∈ ids us, n < S.nid) :
    ∃ evs, Post (ids us) S (slotUpd S k body sc us).1 (idsU (slotUpd S k body sc us).2) evs := by
  obtain ⟨e0, h0⟩ := (upd_post us).2 hs ho hd S.next (k.wants sc) S.nid (fun m hm => Nat.lt_succ_of_lt (hl m hm))
  exact updSlot_post h0 hd hl

theorem slotUpd_sub (S : St) (k : Kind) (body : Nat → T) (sc : Scope) (us : N) :
    let A := updUnits S.next (k.wants sc) S.nid us
    let C := instUnits (fun S' x => inst true S' x.2 (some true) (body x.1.body)) A.1 (missing (k.wants sc) us)
    ∀ u, u ∈ (slotUpd S k body sc us).2 ↔ (u ∈ A.2 ∨ u ∈ C.2) ∧ finished (A.2 ++ C.2) u.2.1 = false := by
  intro A C u
  have hp := (arrange_perm k (k.wants sc) (A.2 ++ C.2))
  show u ∈ sweep (k.arrange (k.wants sc) (A.2 ++ C.2)) ↔ _
  rw [mem_sweep, hp.mem_iff, List.mem_append, finished_congr (fun v => hp.mem_iff)]

theorem frozen {w : List (Key × Scope)} {g : Nat} {S0 S1 : St} {u u' : U} (h : UnitStep w g S0 S1 u u')
    (hu : u'.2.1 ≠ .on) : u'.2.2 = u.2.2 := by
  unfold UnitStep at h
  split at h
  · rw [h.1] at hu; simp at hu
  · split at h
    · rw [h.1]
    · rw [h.1]

/-- A unit after the update of the units comes from a unit before it. -/
theorem frozen_from (n : N) (_ : Shape true n) (_ : Own n) (_ : (ids n).Nodup)
    (S : St) (w : List (Key × Scope)) (g : Nat) (_ : ∀ m ∈ ids n, m < S.nid) :
    ∀ u' ∈ (updUnits S w g n).2, ∃ u ∈ units n, ∃ S0 S1, UnitStep w g S0 S1 u u' ∧ True := by
  induction n generalizing S with
  | unit key st a n _ ih =>
    rename_i hs ho hd hl
    simp only [ids] at hd hl
    intro u' hu'
    have rest : ∀ (S1 : St) (v : U), S.nid ≤ S1.nid → (∃ S0 S1, UnitStep w g S0 S1 (key, st, a) v) →
        u' ∈ v :: (updUnits S1 w g n).2 →
        ∃ u ∈ units (.unit key st a n), ∃ S0 S1, UnitStep w g S0 S1 u u' ∧ True := by
      intro S1 v h0 h1 h
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨S0, S1, h1⟩ := h1
        exact ⟨_, List.mem_cons_self, S0, S1, h1, trivial⟩
      · obtain ⟨u, hu, h⟩ := ih hs.2.2 ho.2.2 (List.nodup_append.1 hd).2.1 S1
          (fun m hm => Nat.lt_of_lt_of_le (hl m (List.mem_append_right _ hm)) h0) u' h
        exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
    simp only [updUnits] at hu'
    split at hu'
    · rename_i sc hsel
      obtain ⟨e1, h1⟩ := (upd_post a).1 hs.2.1 ho.2.1 (List.nodup_append.1 hd).1 (S.emit (resumed st a)) sc
        (fun m hm => hl m (List.mem_append_left _ hm))
      exact rest _ _ h1.le ⟨S, (upd (S.emit (resumed st a)) sc a).1, by simp [UnitStep, hsel]⟩ hu'
    · rename_i hsel
      split at hu'
      · exact rest (S.emit ((outs a).map fun x => .outro x.1 x.2)) (key, .leaving g (outs a), a) (Nat.le_refl _)
          ⟨S, S.emit ((outs a).map fun x => .outro x.1 x.2), by simp [UnitStep, hsel]⟩ hu'
      · rename_i g' todo
        exact rest _ (key, .leaving g' todo, a) (Nat.le_refl _) ⟨S, S, by simp [UnitStep, hsel]⟩ hu'
  | _ => intro u' hu'; simp [updUnits] at hu'

/-- See the head of the file. -/
theorem upd_lift (n : N) :
    (Shape false n → Own n → (ids n).Nodup → ∀ (S : St) (sc : Scope), (∀ m ∈ ids n, m < S.nid) →
      ∀ l0 l s s', (l, s) ∈ blocks l0 n → (true, s') ∈ blocks true (upd S sc n).2 → s'.b = s.b →
        Lift S (upd S sc n).1 l s s') ∧
    (Shape true n → Own n → (ids n).Nodup → ∀ (S : St) (w : List (Key × Scope)) (g : Nat), (∀ m ∈ ids n, m < S.nid) →
      ∀ l0 l s s' u', (l, s) ∈ blocks l0 n → u' ∈ (updUnits S w g n).2 → u'.2.1 = .on →
        (true, s') ∈ blocks true u'.2.2 → s'.b = s.b → Lift S (updUnits S w g n).1 l s s' ∧
        ∀ v ∈ (updUnits S w g n).2, v.2.1 ≠ .on → ∀ m ∈ ids v.2.2, m ∉ ids s.us) := by
  induction n with
  | nil => exact ⟨fun _ _ _ S sc _ l0 l s s' h => by simp [blocks] at h, fun _ _ _ S w g _ l0 l s s' u' h => by simp [blocks] at h⟩
  | text m e v n ih =>
    refine ⟨fun hs ho hd S sc hl l0 l s s' h h' hb => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    exact ih.1 hs.2 ho hd.2 S sc hl.2 l0 l s s' h h' hb
  | el e id dirs a n iha ihn =>
    refine ⟨fun hs ho hd S sc hl l0 l s s' h h' hb => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have hla : ∀ m ∈ ids a, m < S.nid := fun m hm => hl.2 m (List.mem_append_left _ hm)
    have hln : ∀ m ∈ ids n, m < S.nid := fun m hm => hl.2 m (List.mem_append_right _ hm)
    obtain ⟨e1, h1⟩ := (upd_post a).1 hs.2.1 ho.1 hd'.1 S sc hla
    have hln' : ∀ m ∈ ids n, m < (upd S sc a).1.nid := fun m hm => Nat.lt_of_lt_of_le (hln m hm) h1.le
    obtain ⟨e2, h2⟩ := (upd_post n).1 hs.2.2 ho.2 hd'.2.1 (upd S sc a).1 sc hln'
    have hB : ∀ m ∈ ids (upd S sc a).2, m ∉ ids (upd (upd S sc a).1 sc n).2 :=
      fun m h3 h4 => (List.nodup_append.1 (h1.seq h2 hl.2 hd.2).nd).2.2 m h3 m h4 rfl
    simp only [upd, blocks, List.mem_append] at h h'
    simp only [upd]
    rcases h with h | h <;> rcases h' with h' | h'
    · obtain ⟨g1, g2, g3, S0, g4, g5⟩ := iha.1 hs.2.1 ho.1 hd'.1 S sc hla l0 l s s' h h' hb
      have hi := (blocks_ids _ _ _ h).2
      exact ⟨g1, g2, g3, S0, g4, g5.before h2 (fun m h3 h4 => hd'.2.2 m (hi m h4) m h3 rfl) hln (fun m hm => hla m (hi m hm))⟩
    · exfalso
      have hi := (blocks_ids _ _ _ h).1
      have hi' := (blocks_ids _ _ _ h').1
      dsimp only at hi hi'
      rw [hb] at hi'
      rcases h2.mem _ hi' with h3 | h3
      · exact hd'.2.2 _ hi _ h3 rfl
      · have := hla _ hi; have := h1.le; omega
    · exfalso
      have hi := (blocks_ids _ _ _ h).1
      have hi' := (blocks_ids _ _ _ h').1
      dsimp only at hi hi'
      rw [hb] at hi'
      rcases h1.mem _ hi' with h3 | h3
      · exact hd'.2.2 _ h3 _ hi rfl
      · have := hln _ hi; omega
    · obtain ⟨g1, g2, g3, S0, g4, g5⟩ := ihn.1 hs.2.2 ho.2 hd'.2.1 (upd S sc a).1 sc hln' l0 l s s' h h' hb
      have hi := (blocks_ids _ _ _ h).2
      exact ⟨g1, g2, g3, S0, g4, g5.after h1 (fun m h3 h4 => hd'.2.2 m h3 m (hi m h4) rfl) hla (fun m hm => hln m (hi m hm))⟩
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun hs ho hd S sc hl l0 l s s' h h' hb => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have hla : ∀ m ∈ ids us, m < S.nid := fun m hm => hl.2 m (List.mem_append_left _ hm)
    have hln : ∀ m ∈ ids n, m < S.nid := fun m hm => hl.2 m (List.mem_append_right _ hm)
    have hbu : b ∉ ids us := fun h => hd.1 (List.mem_append_left _ h)
    have hbn : b ∉ ids n := fun h => hd.1 (List.mem_append_right _ h)
    obtain ⟨e1, h1⟩ := slotUpd_post hs.2.1 ho.1 hd'.1 S k body sc hla
    have hln' : ∀ m ∈ ids n, m < (slotUpd S k body sc us).1.nid := fun m hm => Nat.lt_of_lt_of_le (hln m hm) h1.le
    obtain ⟨e2, h2⟩ := (upd_post n).1 hs.2.2 ho.2 hd'.2.1 (slotUpd S k body sc us).1 sc hln'
    rw [upd_slot] at h' ⊢
    simp only [blocks, List.mem_append, List.mem_cons, Prod.mk.injEq, true_and] at h h'
    dsimp only
    -- the number of `s'` tells where it is
    have inA : ∀ m, m ∈ ids (ofUnits (slotUpd S k body sc us).2) → m < S.nid → m ∈ ids us := by
      intro m hm hm'
      rw [ids_ofUnits] at hm
      rcases h1.mem m hm with h | h
      · exact h
      · omega
    have inN : ∀ m, m ∈ ids (upd (slotUpd S k body sc us).1 sc n).2 → m < S.nid → m ∈ ids n := by
      intro m hm hm'
      rcases h2.mem m hm with h | h
      · exact h
      · have := h1.le; omega
    rcases h with ⟨rfl, rfl⟩ | h | h
    · -- the block itself
      dsimp only at hb
      rcases h' with rfl | h' | h'
      · exact ⟨rfl, rfl, rfl, S, rfl, (((Seg.refl h1.le true _).before h2 (fun m h3 h4 => hd'.2.2 m h4 m h3 rfl) hln hla)).weak l⟩
      · have := (blocks_ids _ _ _ h').1
        dsimp only at this
        rw [hb] at this
        exact absurd (inA _ this hl.1) hbu
      · have := (blocks_ids _ _ _ h').1
        dsimp only at this
        rw [hb] at this
        exact absurd (inN _ this hl.1) hbn
    · -- a block in a unit
      have hi := blocks_ids _ _ _ h
      dsimp only at hi
      rcases h' with rfl | h' | h'
      · dsimp only at hb; exact absurd (hb ▸ hi.1) hbu
      · obtain ⟨u', hu', hon, h'⟩ := blocks_units _ _ h'
        rcases ((slotUpd_sub S k body sc us u').1 hu').1 with hu' | hu'
        · obtain ⟨⟨g1, g2, g3, S0, g4, g5⟩, g6⟩ := ihu.2 hs.2.1 ho.1 hd'.1 S.next (k.wants sc) S.nid
            (fun m hm => Nat.lt_succ_of_lt (hla m hm)) l0 l s s' u' h hu' hon h' hb
          refine ⟨g1, g2, g3, S0, g4, ?_⟩
          obtain ⟨e3, h3⟩ := instUnits_post (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
            (fun S' w => inst_post _ _ _ _ _) (missing (k.wants sc) us) (updUnits S.next (k.wants sc) S.nid us).1
          have g7 := g5.before h3 (by simp) (by simp) (fun m hm => Nat.lt_succ_of_lt (hla m (hi.2 m hm)))
          have hle : (slotUpd S k body sc us).1.nid = (instUnits (fun S' x => inst true S' x.2 (some true) (body x.1.body))
            (updUnits S.next (k.wants sc) S.nid us).1 (missing (k.wants sc) us)).1.nid := rfl
          obtain ⟨p1, p2, p3, p, q, p4, p5, p6⟩ := g7
          -- the destroyed nodes are in units that were not selected
          have g8 : Seg S S0 (slotUpd S0 s.k s.body s'.sc s.us).1 (slotUpd S k body sc us).1 l (ids s.us) := by
            refine ⟨Nat.le_of_succ_le p1, p2, hle ▸ p3, p,
              q ++ (swept (k.arrange (k.wants sc) ((updUnits S.next (k.wants sc) S.nid us).2 ++
                (instUnits (fun S' x => inst true S' x.2 (some true) (body x.1.body))
                  (updUnits S.next (k.wants sc) S.nid us).1 (missing (k.wants sc) us)).2))).map .gone, p4,
              ?_, fun ev hev => ?_⟩
            · simp only [slotUpd, St.emit]
              rw [p5, List.append_assoc]
              rfl
            · rw [← List.append_assoc] at hev
              rcases List.mem_append.1 hev with hev | hev
              · exact p6 ev hev
              · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hev
                obtain ⟨v, hv, hm⟩ := List.mem_flatMap.1 hm
                obtain ⟨hv1, hv2⟩ := List.mem_filter.1 hv
                obtain ⟨g, t, e, _⟩ := (finished_iff _ _).1 hv2
                have hvn : v.2.1 ≠ .on := by rw [e]; simp
                have hv1 := (arrange_perm k (k.wants sc) _).mem_iff.1 hv1
                rcases List.mem_append.1 hv1 with hv1 | hv1
                · refine ⟨fun hc => absurd hc (g6 v hv1 hvn m hm), fun hc => ?_⟩
                  obtain ⟨u, hu, S2, S3, g9, _⟩ : ∃ u ∈ units us, ∃ S0 S1, UnitStep (k.wants sc) S.nid S0 S1 u v ∧ True := by
                    exact frozen_from us hs.2.1 ho.1 hd'.1 S.next (k.wants sc) S.nid
                      (fun m hm => Nat.lt_succ_of_lt (hla m hm)) v hv1
                  rw [frozen g9 hvn] at hm
                  have := hla m (ids_units us m (List.mem_flatMap.2 ⟨u, hu, hm⟩))
                  simp only [Ev.node] at hc
                  simp only [St.next] at p1
                  omega
                · obtain ⟨x, _, S2, e2, _⟩ := (instUnits_unit (fun S' w => inst_post _ _ _ _ _) _ _).2.2 v hv1
                  rw [e2] at hvn
                  simp at hvn
          exact g8.before h2 (fun m h3 h4 => hd'.2.2 m (hi.2 m h4) m h3 rfl) hln (fun m hm => hla m (hi.2 m hm))
        · exfalso
          obtain ⟨x, _, S2, e2, h5⟩ := (instUnits_unit (fun S' w => inst_post _ _ _ _ _) _ _).2.2 u' hu'
          obtain ⟨e6, h6⟩ := inst_post true (body x.1.body) S2 x.2 (some true)
          have hi' := (blocks_ids _ _ _ h').1
          dsimp only at hi'
          rw [e2, hb] at hi'
          have := hla _ hi.1
          rcases h6.mem _ hi' with h7 | h7
          · simp at h7
          · obtain ⟨e0, h0⟩ := (upd_post us).2 hs.2.1 ho.1 hd'.1 S.next (k.wants sc) S.nid
              (fun m hm => Nat.lt_succ_of_lt (hla m hm))
            have := h0.le
            have := h5.1
            simp only [St.next] at *
            omega
      · exfalso
        have := (blocks_ids _ _ _ h').1
        dsimp only at this
        rw [hb] at this
        exact hd'.2.2 _ hi.1 _ (inN _ this (hla _ hi.1)) rfl
    · -- a block after it
      have hi := blocks_ids _ _ _ h
      dsimp only at hi
      rcases h' with rfl | h' | h'
      · dsimp only at hb; exact absurd (hb ▸ hi.1) hbn
      · exfalso
        have := (blocks_ids _ _ _ h').1
        dsimp only at this
        rw [hb] at this
        exact hd'.2.2 _ (inA _ this (hln _ hi.1)) _ hi.1 rfl
      · obtain ⟨g1, g2, g3, S0, g4, g5⟩ := ihn.1 hs.2.2 ho.2 hd'.2.1 (slotUpd S k body sc us).1 sc hln' l0 l s s' h h' hb
        exact ⟨g1, g2, g3, S0, g4, g5.after h1 (fun m h3 h4 => hd'.2.2 m h3 m (hi.2 m h4) rfl) hla
          (fun m hm => hln m (hi.2 m hm))⟩
  | unit key st a n iha ihn =>
    refine ⟨fun hs => absurd hs.1 (by simp), fun hs ho hd S w g hl l0 l s s' u' h hu' hon h' hb => ?_⟩
    simp only [ids] at hd hl
    have hd' := List.nodup_append.1 hd
    have hla : ∀ m ∈ ids a, m < S.nid := fun m hm => hl m (List.mem_append_left _ hm)
    have hln : ∀ m ∈ ids n, m < S.nid := fun m hm => hl m (List.mem_append_right _ hm)
    have keep : ∀ evs0, (∀ x ∈ evs0, x.node ∈ ids a ∧ (∀ n, x ≠ .gone n) ∧ ∀ n, x ≠ .create n) →
        Post (ids a) S (S.emit evs0) (ids a) (evs0 ++ []) := fun evs0 h0 =>
      Post.front ⟨Nat.le_refl _, hd'.1, fun n hn => .inl hn, by simp, by simp, by simp, fun n hn => .inl hn, by simp⟩ h0
    -- a unit in the rest, after the head has given `a'` and `S1`
    have rest : ∀ (S1 : St) (st' : USt) (a' : N) (e : List Ev), Post (ids a) S S1 (ids a') e →
        (st' = .on → ∀ s', (true, s') ∈ blocks true a' → s'.b = s.b → (l, s) ∈ blocks (l0 && decide (st = .on)) a →
          Lift S S1 l s s') → (st' ≠ .on → a' = a) →
        u' ∈ (key, st', a') :: (updUnits S1 w g n).2 → Lift S (updUnits S1 w g n).1 l s s' ∧
          ∀ v ∈ (key, st', a') :: (updUnits S1 w g n).2, v.2.1 ≠ .on → ∀ m ∈ ids v.2.2, m ∉ ids s.us := by
      intro S1 st' a' e h1 hhead hfr hu'
      have hln' : ∀ m ∈ ids n, m < S1.nid := fun m hm => Nat.lt_of_lt_of_le (hln m hm) h1.le
      obtain ⟨e2, h2⟩ := (upd_post n).2 hs.2.2 ho.2.2 hd'.2.1 S1 w g hln'
      simp only [blocks, List.mem_append] at h
      rcases h with h | h <;> rcases List.mem_cons.1 hu' with rfl | hu'
      · obtain ⟨g1, g2, g3, S0, g4, g5⟩ := hhead hon s' h' hb h
        have hi := (blocks_ids _ _ _ h).2
        dsimp only at hi
        refine ⟨⟨g1, g2, g3, S0, g4, g5.before h2 (fun m h3 h4 => hd'.2.2 m (hi m h4) m h3 rfl) hln
          (fun m hm => hla m (hi m hm))⟩, fun v hv hvn m hm hm' => ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hvn hon
        · obtain ⟨u, hu, S2, S3, g9, _⟩ := frozen_from n hs.2.2 ho.2.2 hd'.2.1 S1 w g hln' v hv
          rw [frozen g9 hvn] at hm
          exact hd'.2.2 m (hi m hm') m (ids_units n m (List.mem_flatMap.2 ⟨u, hu, hm⟩)) rfl
      · exfalso
        have hi := (blocks_ids _ _ _ h).1
        have hi' := (blocks_ids _ _ _ h').1
        dsimp only at hi hi'
        rw [hb] at hi'
        rcases h2.mem _ (List.mem_flatMap.2 ⟨u', hu', hi'⟩) with h3 | h3
        · exact hd'.2.2 _ hi _ h3 rfl
        · have := hla _ hi; have := h1.le; omega
      · exfalso
        have hi := (blocks_ids _ _ _ h).1
        have hi' := (blocks_ids _ _ _ h').1
        dsimp only at hi hi'
        rw [hb] at hi'
        rcases h1.mem _ hi' with h3 | h3
        · exact hd'.2.2 _ h3 _ hi rfl
        · have := hln _ hi; omega
      · obtain ⟨⟨g1, g2, g3, S0, g4, g5⟩, g6⟩ := ihn.2 hs.2.2 ho.2.2 hd'.2.1 S1 w g hln' l0 l s s' u' h hu' hon h' hb
        have hi := (blocks_ids _ _ _ h).2
        dsimp only at hi
        refine ⟨⟨g1, g2, g3, S0, g4, g5.after h1 (fun m h3 h4 => hd'.2.2 m h3 m (hi m h4) rfl) hla
          (fun m hm => hln m (hi m hm))⟩, fun v hv hvn m hm hm' => ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv
        · dsimp only at hvn hm
          rw [hfr hvn] at hm
          exact hd'.2.2 m hm m (hi m hm') rfl
        · exact g6 v hv hvn m hm hm'
    simp only [updUnits] at hu' ⊢
    cases hsel : sel w key with
    | some sc =>
      simp only [hsel] at hu' ⊢
      obtain ⟨e1, h1⟩ := (upd_post a).1 hs.2.1 ho.2.1 hd'.1 (S.emit (resumed st a)) sc hla
      refine rest _ _ _ _ (h1.front (resumed_node st a ho.1)) (fun _ s' hs' hb h => ?_) (by simp) hu'
      obtain ⟨g1, g2, g3, S0, g4, g5⟩ := iha.1 hs.2.1 ho.2.1 hd'.1 (S.emit (resumed st a)) sc hla _ l s s' h hs' hb
      refine ⟨g1, g2, g3, S0, g4, ?_⟩
      have hx : l = true → st = .on := by
        intro hl
        by_cases hst : st = .on
        · exact hst
        · rw [decide_eq_false hst, Bool.and_false] at h
          exact absurd (blocks_false _ _ h) (by simp [hl])
      have ⟨p1, p2, p3, _⟩ := g5
      refine Seg.trans (S0 := S.emit (resumed st a)) (I := ids s.us) (x := l) ⟨Nat.le_refl _, by simp only [St.emit] at *; omega, Nat.le_refl _, resumed st a, [], rfl, by simp,
        fun ev hev => ?_⟩ g5 id (by simp)
      rw [List.append_nil] at hev
      have hnode := (resumed_node st a ho.1 ev hev).1
      refine ⟨fun _ => ?_, fun hc => ?_⟩
      · cases st with
        | on => simp [resumed] at hev
        | leaving g' todo =>
          refine ⟨by cases l with | false => rfl | true => exact absurd (hx rfl) (by simp), ?_⟩
          simp only [resumed, List.mem_append, List.mem_map] at hev
          rcases hev with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;> rfl
      · have := hla _ hnode
        simp only [St.emit] at hc
        omega
    | none =>
      simp only [hsel] at hu' ⊢
      cases st with
      | on =>
        refine rest _ _ _ _ (keep _ ?_) (by simp) (fun _ => rfl) hu'
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨tOf_ids _ _ _ y hy, by simp, by simp⟩
      | leaving g' todo =>
        have h1 := keep [] (by intro x hx; cases hx)
        rw [emit_nil] at h1
        exact rest _ _ _ _ h1 (by intro h; cases h) (fun _ => rfl) hu'

end SvelteRender.Pkg09ControlFlow10
