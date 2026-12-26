/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: the units of a block before and after its update
  (`slot_unit`, `slot_new`, `slot_from`), and the invariants of content for creation, updates and the end of
  outros (`inst_good`, `upd_good`, `endN_good`).
-/
import SvelteRender.Pkg09ControlFlow10Steps

set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg09ControlFlow10

open MotionU (UDir schedulesIntro)
open Pkg09ControlFlow05 (JV toBool sameValueZero)

/-! ## The update of a block, before the finished units are destroyed -/

/-- The state and the units of a block after its units have been updated and the missing ones created. -/
def slotMid (S : St) (k : Kind) (body : Nat → T) (sc : Scope) (us : N) : St × List U :=
  let A := updUnits S.next (k.wants sc) S.nid us
  let C := instUnits (fun S' x => inst true S' x.2 (some true) (body x.1.body)) A.1 (missing (k.wants sc) us)
  (C.1, k.arrange (k.wants sc) (A.2 ++ C.2))

theorem slotUpd_mid (S : St) (k : Kind) (body : Nat → T) (sc : Scope) (us : N) :
    slotUpd S k body sc us = ((slotMid S k body sc us).1.emit ((swept (slotMid S k body sc us).2).map .gone),
      sweep (slotMid S k body sc us).2) := rfl

/-- What is known of the units of a block before an update. -/
structure Units (S : St) (us : N) : Prop where
  shape : Shape true us
  own : Own us
  nd : (ids us).Nodup
  lt : ∀ n ∈ ids us, n < S.nid
  keys : Distinct (units us)

theorem Units.next {S : St} {us : N} (h : Units S us) : Units S.next us :=
  ⟨h.shape, h.own, h.nd, fun n hn => Nat.lt_succ_of_lt (h.lt n hn), h.keys⟩

theorem mem_missing {w : List (Key × Scope)} {us : N} {x : Key × Scope} :
    x ∈ missing w us ↔ x ∈ w ∧ ∀ u ∈ units us, (u.1 == x.1) = false := by
  simp [missing, List.mem_filter]

theorem Seg.of_next {S S0 S1 S' : St} {x : Bool} {I : List Nat} (h : Seg S.next S0 S1 S' x I) :
    Seg S S0 S1 S' x I ∧ S.nid < S0.nid :=
  ⟨⟨Nat.le_of_succ_le h.1, h.2.1, h.2.2.1, h.2.2.2⟩, h.1⟩

section
variable {S : St} {us : N} (h : Units S us) (k : Kind) (body : Nat → T) (sc : Scope)
include h

theorem mid_post : ∃ e, Post (ids us) S.next (updUnits S.next (k.wants sc) S.nid us).1
    (idsU (updUnits S.next (k.wants sc) S.nid us).2) e :=
  (upd_post us).2 h.shape h.own h.nd S.next (k.wants sc) S.nid h.next.lt

/-- Every unit of the block is updated in its own part of the update. -/
theorem slot_unit : ∀ u ∈ units us, ∃ u' ∈ (slotMid S k body sc us).2, ∃ S0 S1,
    UnitStep (k.wants sc) S.nid S0 S1 u u' ∧ Seg S S0 S1 (slotMid S k body sc us).1 true (ids u.2.2) ∧
      S.nid < S0.nid := by
  intro u hu
  obtain ⟨u', hu', S0, S1, h1, h2⟩ := updUnits_unit us h.shape h.own h.nd S.next (k.wants sc) S.nid h.next.lt u hu
  obtain ⟨e, h3⟩ := instUnits_post (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
    (fun S' w => inst_post _ _ _ _ _) (missing (k.wants sc) us) (updUnits S.next (k.wants sc) S.nid us).1
  exact ⟨u', (arrange_perm _ _ _).mem_iff.2 (List.mem_append_left _ hu'), S0, S1, h1,
    ((h2.before h3 (by simp) (by simp)
      (fun m hm => h.next.lt m (ids_units us m (List.mem_flatMap.2 ⟨u, hu, hm⟩)))).of_next)⟩

/-- Every unit that the block did not have is created. -/
theorem slot_new : ∀ x ∈ missing (k.wants sc) us, ∃ S0,
    (x.1, .on, (inst true S0 x.2 (some true) (body x.1.body)).2) ∈ (slotMid S k body sc us).2 ∧ S.nid < S0.nid ∧
      Seg S S0 (inst true S0 x.2 (some true) (body x.1.body)).1 (slotMid S k body sc us).1 true [] := by
  intro x hx
  obtain ⟨S0, h1, h2⟩ := (instUnits_unit (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
    (fun S' w => inst_post _ _ _ _ _) _ (updUnits S.next (k.wants sc) S.nid us).1).2.1 x hx
  obtain ⟨e, h3⟩ := mid_post h k sc
  have h4 := (h2.after h3 (by simp) h.next.lt (by simp)).of_next
  exact ⟨S0, (arrange_perm _ _ _).mem_iff.2 (List.mem_append_right _ h1), h4.2, h4.1⟩

/-- Every unit after the update was there before or is created. -/
theorem slot_from : ∀ u' ∈ (slotMid S k body sc us).2,
    (∃ u ∈ units us, ∃ S0 S1, S.nid < S0.nid ∧ UnitStep (k.wants sc) S.nid S0 S1 u u') ∨
    ∃ x ∈ missing (k.wants sc) us, ∃ S0, S.nid < S0.nid ∧
      Seg S S0 (inst true S0 x.2 (some true) (body x.1.body)).1 (slotMid S k body sc us).1 true [] ∧
      u' = (x.1, .on, (inst true S0 x.2 (some true) (body x.1.body)).2) := by
  intro u' hu'
  rcases List.mem_append.1 ((arrange_perm _ _ _).mem_iff.1 hu') with hu' | hu'
  · obtain ⟨u, hu, S0, S1, h1, h2⟩ := updUnits_from us h.shape h.own h.nd h.keys S.next (k.wants sc) S.nid h.next.lt u' hu'
    exact .inl ⟨u, hu, S0, S1, h2.1, h1⟩
  · obtain ⟨x, hx, S0, h1, h2⟩ := (instUnits_unit (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
      (fun S' w => inst_post _ _ _ _ _) _ (updUnits S.next (k.wants sc) S.nid us).1).2.2 u' hu'
    obtain ⟨e, h3⟩ := mid_post h k sc
    have h4 := (h2.after h3 (by simp) h.next.lt (by simp)).of_next
    exact .inr ⟨x, hx, S0, h4.2, h4.1, h1⟩

omit h in
theorem perm_distinct {α : Type} {l l' : List (Key × α)} (hp : l.Perm l') (hd : Distinct l) : Distinct l' :=
  (hp.pairwise_iff (fun h => beq_false_symm h)).1 hd

/-- The keys are different after the update. -/
theorem slot_keys : Distinct (slotMid S k body sc us).2 := by
  refine perm_distinct (arrange_perm _ _ _).symm ?_
  rw [distinct_map, List.map_append, updUnits_keys,
    (instUnits_unit (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
      (fun S' w => inst_post _ _ _ _ _) _ (updUnits S.next (k.wants sc) S.nid us).1).1]
  refine List.pairwise_append.2 ⟨(distinct_map _).1 h.keys,
    (distinct_map _).1 (List.Pairwise.filter _ (wants_distinct k sc)), fun a ha b hb => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
  exact (mem_missing.1 hx).2 u hu

end

/-! ## The invariants are kept -/

/-- Two units that a block shows at the same time are items. -/
theorem wants_alone (k : Kind) (sc : Scope) : ∀ x ∈ k.wants sc, ∀ y ∈ k.wants sc,
    (x.1 == y.1) = true ∨ (x.1.isItem = true ∧ y.1.isItem = true) := by
  have one : ∀ (a : Key × Scope), ∀ x ∈ [a], ∀ y ∈ [a], (x.1 == y.1) = true ∨ (x.1.isItem = true ∧ y.1.isItem = true) := by
    intro a x hx y hy
    rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
    exact .inl (Key.beq_refl _)
  have items : ∀ (key : Option Expr) (l : List JV) (i : Nat), ∀ x ∈ itemsOf key sc l i, x.1.isItem = true := by
    intro key l
    induction l with
    | nil => simp [itemsOf]
    | cons v l ih =>
      intro i x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · cases key <;> rfl
      · exact ih _ x hx
  unfold Kind.wants
  split
  · split
    · exact one _
    · split
      · exact one _
      · simp
  · exact one _
  · split
    · split
      · exact one _
      · simp
    · exact fun x hx y hy => .inr ⟨items _ _ _ x (dedup_sub _ x hx), items _ _ _ y (dedup_sub _ y hy)⟩

theorem isItem_congr {a b : Key} (h : (a == b) = true) : a.isItem = b.isItem := by
  cases a <;> cases b <;> simp_all [Key.beq_def, Key.eqv, Key.isItem]

theorem SlotOk.units {m : Nat} {S : St} {us : N} {w : List (Key × Scope)} (h : SlotOk w (units us)) (hg : GoodU m w us)
    (hd : (ids us).Nodup) (hl : ∀ n ∈ ids us, n < S.nid) : Units S us :=
  ⟨((good_own us).2 w hg).1, ((good_own us).2 w hg).2, hd, hl, h.keys⟩

/-- The units of a block after an update are those that it shows, and the invariants hold for them. -/
theorem slot_good {m : Nat} {S : St} {us : N} {k0 : Kind} {sc0 : Scope} (h : SlotOk (k0.wants sc0) (units us))
    (hg : GoodU m (k0.wants sc0) us) (hd : (ids us).Nodup) (hl : ∀ n ∈ ids us, n < S.nid) (hm : m ≤ S.nid)
    (k : Kind) (body : Nat → T) (sc : Scope)
    (hu : ∀ u ∈ units us, ∀ (S0 : St) sc', S.nid ≤ S0.nid → Good (upd S0 sc' u.2.2).1.nid sc' (upd S0 sc' u.2.2).2)
    (hi : ∀ m S0 sc' inn t, Good m sc' (inst true S0 sc' inn t).2) :
    SlotOk (k.wants sc) (slotUpd S k body sc us).2 ∧
      GoodU (slotUpd S k body sc us).1.nid (k.wants sc) (ofUnits (slotUpd S k body sc us).2) := by
  have hU := h.units hg hd hl
  have hw := wants_distinct k sc
  have ho := (goodU_units _ hg).2
  rw [slotUpd_mid]
  -- every unit is all right before the finished ones are destroyed
  have hall : ∀ u' ∈ (slotMid S k body sc us).2, UnitOk (slotMid S k body sc us).1.nid (k.wants sc) u' := by
    intro u' hu'
    rcases slot_from hU k body sc u' hu' with ⟨u, hu1, S0, S1, hS0, h1⟩ | ⟨x, hx, S0, hS0, _, rfl⟩
    · have hle : S.nid < (slotMid S k body sc us).1.nid := by
        obtain ⟨_, _, _, _, _, h2⟩ := slot_unit hU k body sc u hu1
        obtain ⟨e, h3⟩ := mid_post hU k sc
        obtain ⟨e', h4⟩ := instUnits_post (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
          (fun S' w => inst_post _ _ _ _ _) (missing (k.wants sc) us) (updUnits S.next (k.wants sc) S.nid us).1
        have := h3.le; have := h4.le
        simp only [St.next] at *
        exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le ‹_›) ‹_›
      have hou := ho u hu1
      -- the content of `u` in the scope of its last update
      have hc : ∃ sc', Good m sc' u.2.2 := by
        unfold UnitOk at hou
        split at hou
        · exact ⟨_, hou.choose_spec.2⟩
        · exact hou.2.2
      obtain ⟨sc', hc⟩ := hc
      obtain ⟨u2, hu2, S2, S3, h5, h6, _⟩ := slot_unit hU k body sc u hu1
      have e : u2 = u' := (slot_keys hU k body sc).eq hu2 hu' (by
        rw [unitStep_key h1, unitStep_key h5]; exact Key.beq_refl _)
      subst e
      unfold UnitStep at h5
      split at h5
      · rename_i sc2 hsel
        obtain ⟨rfl, e2⟩ := h5
        refine ⟨sc2, hsel, (good_mono ?_ _).1 _ (hu u hu1 (S2.emit (resumed u.2.1 u.2.2)) sc2 h6.1)⟩
        rw [← e2]; exact h6.2.2.1
      · split at h5
        · obtain ⟨rfl, _⟩ := h5
          exact ⟨hle, fun x hx => hx, sc', (good_mono (by omega) _).1 _ hc⟩
        · rename_i g t hst
          obtain ⟨rfl, _⟩ := h5
          unfold UnitOk at hou ⊢
          rw [hst] at hou ⊢
          exact ⟨by have := hou.1; omega, hou.2.1, sc', (good_mono (by omega) _).1 _ hc⟩
    · exact ⟨x.2, sel_mem hw (mem_missing.1 hx).1 (Key.beq_refl _), hi _ _ _ _ _⟩
  refine ⟨⟨?_, ?_, sweep_open _, ?_⟩, (goodU_ofUnits _).2 fun u hu => hall u (mem_sweep.1 hu).1⟩
  · exact List.Pairwise.filter _ (slot_keys hU k body sc)
  · intro x hx
    by_cases hex : ∃ u ∈ units us, (u.1 == x.1) = true
    · obtain ⟨u, hu1, e⟩ := hex
      obtain ⟨u', hu', S0, S1, h1, _⟩ := slot_unit hU k body sc u hu1
      have hsel := sel_mem hw hx (Key.beq_symm e)
      unfold UnitStep at h1
      rw [hsel] at h1
      refine ⟨u', mem_sweep.2 ⟨hu', ?_⟩, ?_, ?_⟩ <;> rw [h1.1]
      · rfl
      · exact Key.beq_symm e
    · obtain ⟨S0, h1, _⟩ := slot_new hU k body sc x (mem_missing.2 ⟨hx, fun u hu => by
        cases he : u.1 == x.1 with
        | false => rfl
        | true => exact absurd ⟨u, hu, he⟩ hex⟩)
      exact ⟨_, mem_sweep.2 ⟨h1, rfl⟩, rfl, Key.beq_refl _⟩
  · intro u' hu' v' hv' g t t' hs hs'
    have hu' := (mem_sweep.1 hu').1
    have hv' := (mem_sweep.1 hv').1
    -- where a unit that is being removed comes from
    have from' : ∀ u' ∈ (slotMid S k body sc us).2, ∀ g t, u'.2.1 = .leaving g t →
        ∃ u ∈ units us, u'.1 = u.1 ∧ ((u.2.1 = .on ∧ g = S.nid) ∨ (u.2.1 = .leaving g t)) := by
      intro u' hu' g t hs
      rcases slot_from hU k body sc u' hu' with ⟨u, hu1, S0, S1, _, h1⟩ | ⟨x, hx, S0, _, _, rfl⟩
      · refine ⟨u, hu1, unitStep_key h1, ?_⟩
        unfold UnitStep at h1
        split at h1
        · rw [h1.1] at hs; simp at hs
        · split at h1
          · rename_i hon
            rw [h1.1] at hs
            exact .inl ⟨hon, (USt.leaving.inj hs).1.symm⟩
          · rw [h1.1] at hs; exact .inr hs
      · simp at hs
    obtain ⟨u, hu1, e1, h1⟩ := from' u' hu' g t hs
    obtain ⟨v, hv1, e2, h2⟩ := from' v' hv' g t' hs'
    have old : ∀ u ∈ units us, ∀ t, u.2.1 = .leaving g t → g < S.nid := by
      intro u hu t hs
      have := ho u hu
      unfold UnitOk at this
      rw [hs] at this
      exact Nat.lt_of_lt_of_le this.1 hm
    have on : ∀ u ∈ units us, u.2.1 = .on → ∃ x ∈ k0.wants sc0, (x.1 == u.1) = true := by
      intro u hu hs
      have := ho u hu
      unfold UnitOk at this
      rw [hs] at this
      obtain ⟨sc', h1, _⟩ := this
      obtain ⟨x, hx, h2, _⟩ := sel_some h1
      exact ⟨x, hx, h2⟩
    rw [e1, e2]
    rcases h1 with ⟨h1, rfl⟩ | h1 <;> rcases h2 with ⟨h2, h3⟩ | h2
    · obtain ⟨x, hx, f1⟩ := on u hu1 h1
      obtain ⟨y, hy, f2⟩ := on v hv1 h2
      rcases wants_alone k0 sc0 x hx y hy with f3 | f3
      · exact .inl (Key.beq_trans (Key.beq_symm f1) (Key.beq_trans f3 f2))
      · rw [isItem_congr f1, isItem_congr f2] at f3; exact .inr f3
    · exact absurd (old v hv1 _ h2) (Nat.lt_irrefl _)
    · exact absurd (old u hu1 _ h1) (by omega)
    · exact h.alone u hu1 v hv1 _ _ _ h1 h2

theorem units_on_ok {l : List U} (h : ∀ u ∈ l, u.2.1 = .on) : ∀ u ∈ l, finished l u.2.1 = false := by
  intro u hu; rw [h u hu]; rfl

theorem inst_good (ie : Bool) (t : T) : ∀ (m : Nat) (S : St) (sc : Scope) (inn : Option Bool),
    Good m sc (inst ie S sc inn t).2 := by
  induction t with
  | nil => intro m S sc inn; trivial
  | text e n ih => intro m S sc inn; exact ⟨rfl, ih _ _ _ _⟩
  | el id dirs a n iha ihn => intro m S sc inn; exact ⟨iha _ _ _ _, ihn _ _ _ _⟩
  | slot k body n ihb ihn =>
    intro m S sc inn
    simp only [inst, Good, units_ofUnits, true_and]
    have hw := wants_distinct k sc
    obtain ⟨h1, h2, h3⟩ := instUnits_unit (f := fun S' w => inst ie S' w.2 (some false) (body w.1.body))
      (fun S' w => inst_post _ _ _ _ _) (k.wants sc) S.next
    have hon : ∀ u ∈ (instUnits (fun S' w => inst ie S' w.2 (some false) (body w.1.body)) S.next (k.wants sc)).2,
        u.2.1 = .on := by
      intro u hu
      obtain ⟨x, _, S0, rfl, _⟩ := h3 u hu
      rfl
    refine ⟨⟨?_, ?_, units_on_ok hon, ?_⟩, ?_, ihn _ _ _ _⟩
    · rw [distinct_map, h1]; exact (distinct_map _).1 hw
    · intro x hx
      obtain ⟨S0, h4, _⟩ := h2 x hx
      exact ⟨_, h4, rfl, Key.beq_refl _⟩
    · intro u hu v hv g t t' hs; rw [hon u hu] at hs; simp at hs
    · refine (goodU_ofUnits _).2 fun u hu => ?_
      obtain ⟨x, hx, S0, rfl, _⟩ := h3 u hu
      exact ⟨x.2, sel_mem hw hx (Key.beq_refl _), ihb _ _ _ _ _⟩

/-- An update leaves content that is up to date, whatever it was before. -/
theorem upd_good (n : N) :
    (∀ m sc0, Good m sc0 n → (ids n).Nodup → ∀ (S : St) (sc : Scope), (∀ i ∈ ids n, i < S.nid) → m ≤ S.nid →
      Good (upd S sc n).1.nid sc (upd S sc n).2) ∧
    (∀ m w, GoodU m w n → (ids n).Nodup → ∀ u ∈ units n, ∀ (S : St) (sc : Scope), (∀ i ∈ ids n, i < S.nid) → m ≤ S.nid →
      Good (upd S sc u.2.2).1.nid sc (upd S sc u.2.2).2) := by
  induction n with
  | nil => exact ⟨fun _ _ _ _ S sc _ _ => trivial, fun _ _ _ _ u hu => by simp [units] at hu⟩
  | text m e v n ih =>
    refine ⟨fun m sc0 h hd S sc hl hm => ?_, fun _ _ h => h.elim⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    exact ⟨rfl, ih.1 m sc0 h.2 hd.2 S sc hl.2 hm⟩
  | el e id dirs a n iha ihn =>
    refine ⟨fun m sc0 h hd S sc hl hm => ?_, fun _ _ h => h.elim⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have ha : ∀ i ∈ ids a, i < S.nid := fun i hi => hl.2 i (List.mem_append_left _ hi)
    have oa := (good_own a).1 sc0 h.1
    have on := (good_own n).1 sc0 h.2
    obtain ⟨e1, h1⟩ := (upd_post a).1 oa.1 oa.2 hd'.1 S sc ha
    have hn : ∀ i ∈ ids n, i < (upd S sc a).1.nid := fun i hi =>
      Nat.lt_of_lt_of_le (hl.2 i (List.mem_append_right _ hi)) h1.le
    obtain ⟨e2, h2⟩ := (upd_post n).1 on.1 on.2 hd'.2.1 (upd S sc a).1 sc hn
    have l1 := h1.le
    exact ⟨(good_mono h2.le _).1 _ (iha.1 m sc0 h.1 hd'.1 S sc ha hm),
      ihn.1 m sc0 h.2 hd'.2.1 (upd S sc a).1 sc hn (by omega)⟩
  | slot b k body sc1 us n ihu ihn =>
    refine ⟨fun m sc0 h hd S sc hl hm => ?_, fun _ _ h => h.elim⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have ha : ∀ i ∈ ids us, i < S.nid := fun i hi => hl.2 i (List.mem_append_left _ hi)
    obtain ⟨rfl, hs, hu, hg⟩ := h
    have ou := (good_own us).2 _ hu
    have on := (good_own n).1 _ hg
    obtain ⟨e1, h1⟩ := slotUpd_post ou.1 ou.2 hd'.1 S k body sc ha
    have hn : ∀ i ∈ ids n, i < (slotUpd S k body sc us).1.nid := fun i hi =>
      Nat.lt_of_lt_of_le (hl.2 i (List.mem_append_right _ hi)) h1.le
    obtain ⟨e2, h2⟩ := (upd_post n).1 on.1 on.2 hd'.2.1 (slotUpd S k body sc us).1 sc hn
    have l1 := h1.le
    obtain ⟨g1, g2⟩ := slot_good hs hu hd'.1 ha hm k body sc
      (fun u hu1 S0 sc' hS => ihu.2 m _ hu hd'.1 u hu1 S0 sc' (fun i hi => Nat.lt_of_lt_of_le (ha i hi) hS) (by omega))
      (fun m S0 sc' inn t => inst_good true t m S0 sc' inn)
    rw [upd_slot]
    simp only [Good, units_ofUnits, true_and]
    exact ⟨g1, (good_mono h2.le _).2 _ g2, ihn.1 m _ hg hd'.2.1 _ sc hn (by omega)⟩
  | unit key st a n iha ihn =>
    refine ⟨fun _ _ h => h.elim, fun m w h hd u hu S sc hl hm => ?_⟩
    simp only [ids] at hd hl
    have hd' := List.nodup_append.1 hd
    rcases List.mem_cons.1 hu with rfl | hu
    · have : ∃ sc0, Good m sc0 a := by
        cases st with
        | on => exact ⟨_, h.1.choose_spec.2⟩
        | leaving g t => exact h.1.2.2
      obtain ⟨sc0, h1⟩ := this
      exact iha.1 m sc0 h1 hd'.1 S sc (fun i hi => hl i (List.mem_append_left _ hi)) hm
    · exact ihn.2 m w h.2 hd'.2.1 u hu S sc (fun i hi => hl i (List.mem_append_right _ hi)) hm

end SvelteRender.Pkg09ControlFlow10
