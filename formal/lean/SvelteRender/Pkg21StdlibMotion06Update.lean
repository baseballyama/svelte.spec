/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the update of the blocks in a flush: the DOM, the
  requests, and the destruction of items.
-/
import SvelteRender.Pkg21StdlibMotion06Transition

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion05 (keyOf normKey)

variable {C : Ctx}

/-! ### The update of the DOM of a block -/

/-- The item of a block with a key. -/
def itemAt (B : Blk) (k : Nat) : Item := ((B.find k).or (B.findOut k)).getD (Item.new k 0)

theorem itemAt_eq {S : St} (h : BI S) {b : Nat} {i : Item} (hi : i ∈ (S.blocks b).items) : itemAt (S.blocks b) i.key = i := by
  unfold itemAt
  rcases mem_items.1 hi with hi | hi
  · rw [h.find hi]; rfl
  · cases hf : (S.blocks b).find i.key with
    | none => rw [h.findOut hi]; rfl
    | some j =>
      obtain ⟨h1, h2⟩ := find_some hf
      exact absurd h2 (h.disjoint h1 hi)

theorem updDom_le (S : St) (b : Nat) (ks : List Nat) : Le S (updDom C b ks S) := by
  refine ⟨Rat.le_refl, Nat.le_add_right _ _, fun r x e => ⟨x, e, .refl x⟩, fun b' p hp => ?_⟩
  by_cases hb : b' = b
  · subst hb
    exact (updDom_ids C S b' ks p hp).imp id fun h => by rw [h.2]; exact Nat.le_add_right _ _
  · simp only [St.ids, St.shownIds, St.outIds, updDom_other C S ks hb] at hp; exact .inl hp

/-- Where the items of an updated block come from. (sec-createeachblock) -/
theorem updDom_items (S : St) (b : Nat) (ks : List Nat) {i : Item} (hi : i ∈ ((updDom C b ks S).blocks b).items) :
    (i.mans = fun _ => Man.new) ∧ i.anim = none ∨
    ∃ i0 ∈ (S.blocks b).items, i.id = i0.id ∧ i.anim = i0.anim ∧ ∀ j, (i.mans j).introRun = (i0.mans j).introRun ∧ (i.mans j).outroRun = (i0.mans j).outroRun ∧
      ((i.mans j).got = (i0.mans j).got ∨ (i.mans j).got = none) := by
  rw [updDom_self] at hi
  rcases mem_items.1 hi with hi | hi
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hi
    rcases itemFor_cases C S b ks k with ⟨i, h, h'⟩ | ⟨i, _, h, h'⟩ | ⟨_, _, h'⟩ <;> rw [h']
    · exact .inr ⟨i, mem_items.2 (.inl (find_some h).1), rfl, rfl, fun j => ⟨rfl, rfl, .inl rfl⟩⟩
    · refine .inr ⟨i, mem_items.2 (.inr (findOut_some h).1), rfl, rfl, fun j => ?_⟩
      simp only [Item.back]
      split
      · split
        · exact ⟨rfl, rfl, .inr rfl⟩
        · exact ⟨rfl, rfl, .inl rfl⟩
      · exact ⟨rfl, rfl, .inl rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · rcases List.mem_append.1 hi with hi | hi
    · exact .inr ⟨i, mem_items.2 (.inr (List.mem_filter.1 hi).1), rfl, rfl, fun j => ⟨rfl, rfl, .inl rfl⟩⟩
    · obtain ⟨i0, hi0, rfl⟩ := List.mem_map.1 hi
      refine .inr ⟨i0, mem_items.2 (.inl (List.mem_filter.1 hi0).1), rfl, rfl, fun j => ?_⟩
      simp only [Item.leave]
      split
      · split
        · exact ⟨rfl, rfl, .inl rfl⟩
        · exact ⟨rfl, rfl, .inr rfl⟩
      · exact ⟨rfl, rfl, .inl rfl⟩

theorem updDom_core {S : St} (h : Core C S) (b : Nat) (ks : List Nat) (hks : ks.Nodup) : Core C (updDom C b ks S) := by
  have l := updDom_le (C := C) S b ks
  refine ⟨updDom_bi C h.bi b ks hks, fun r x e => (h.runs r x e).mono C l, fun b' i hi => ?_, fun b' i hi j d hd h1 h2 => ?_, fun b' i hi j d hd h1 => ?_⟩
  · by_cases hb : b' = b
    · subst hb
      rcases updDom_items S b' ks hi with ⟨e1, e2⟩ | ⟨i0, hi0, e1, e2, e3⟩
      · refine ⟨fun r e => (by rw [e2] at e; cases e), fun j r e => (by rw [e1] at e; cases e), fun j r e => (by rw [e1] at e; cases e), fun j d g _ e => (by rw [e1] at e; cases e), fun j g e => (by rw [e1] at e; cases e)⟩
      · have ok := (h.items b' i0 hi0).mono C l
        have hk : i.key = i0.key := congrArg Prod.fst e1
        have hn : i.node = i0.node := congrArg Prod.snd e1
        refine ⟨fun r e => by rw [hk]; exact ok.anim r (e2 ▸ e), fun j r e => by rw [hk, hn]; exact ok.introRun j r ((e3 j).1 ▸ e),
          fun j r e => by rw [hk, hn]; exact ok.outroRun j r ((e3 j).2.1 ▸ e), fun j d g hd e => ?_, fun j g e => ?_⟩
        · rcases (e3 j).2.2 with e' | e' <;> rw [e'] at e
          · rw [hk, hn]; exact ok.got j d g hd e
          · cases e
        · rcases (e3 j).2.2 with e' | e' <;> rw [e'] at e
          · rw [(e3 j).1, (e3 j).2.1]; exact ok.kept j g e
          · cases e
    · rw [updDom_other C S ks hb] at hi; exact (h.items b' i hi).mono C l
  · by_cases hb : b' = b
    · subst hb
      rw [updDom_self] at hi
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hi
      rcases itemFor_cases C S b' ks k with ⟨i, h', e⟩ | ⟨i, _, h', e⟩ | ⟨_, _, e⟩ <;> rw [e]
      · exact h.shown b' i (find_some h').1 j d hd h1 h2
      · have hd : (C.dirs b')[j]? = some d := hd
        simp [Item.back, hd, h1, h2]
      · rfl
    · rw [updDom_other C S ks hb] at hi; exact h.shown b' i hi j d hd h1 h2
  · by_cases hb : b' = b
    · subst hb
      rw [updDom_self] at hi
      rcases List.mem_append.1 hi with hi | hi
      · exact h.out b' i (List.mem_filter.1 hi).1 j d hd h1
      · obtain ⟨i0, hi0, rfl⟩ := List.mem_map.1 hi
        simp [Item.leave, hd, h1]
    · rw [updDom_other C S ks hb] at hi; exact h.out b' i hi j d hd h1

/-- The items after the update of the DOM of `b`. -/
def setItems (C : Ctx) (S : St) (b : Nat) (ks : List Nat) (I0 : Nat → Nat → Item) : Nat → Nat → Item :=
  fun b' => if b' = b then itemAt ((updDom C b ks S).blocks b) else I0 b'

theorem Mid.updDom {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {S : St} (h : Mid C M I0 D [] none S) (he : Ent C S) (b : Nat) (ks : List Nat) (hks : ks.Nodup)
    (hD : ∀ q ∈ D, q.blk ≠ b) : Mid C M (setItems C S b ks I0) D [] none (updDom C b ks S) ∧ Ent C (updDom C b ks S) := by
  have l := updDom_le (C := C) S b ks
  have c := updDom_core h.core b ks hks
  have ne : ∀ {b' k j}, Asked D b' k j → b' ≠ b := fun ⟨q, hq, e, _⟩ => e ▸ hD q hq
  have tk : ∀ t, t ∈ [] ++ (Pkg21StdlibMotion06.updDom C b ks S).tasks ↔ t ∈ [] ++ S.tasks ∨ ∃ m, (C.blocks b).anim.isSome = true ∧ t = .apply b m ∧
      m = (ks.filterMap (S.blocks b).find).map (fun i => (i.key, i.node, (C.world S).rect i.node)) := fun t => by
    show t ∈ (match (C.blocks b).anim with | some _ => S.tasks ++ [_] | none => S.tasks) ↔ _
    cases (C.blocks b).anim <;> simp
  have dfr : ∀ r, Task.deferred r ∈ [] ++ (Pkg21StdlibMotion06.updDom C b ks S).tasks ↔ Task.deferred r ∈ [] ++ S.tasks := fun r => by
    rw [tk]; exact ⟨fun h => h.resolve_right fun ⟨_, _, e, _⟩ => (by cases e), .inl⟩
  refine ⟨⟨c, h.len, fun r hr => ?_, ?_, fun r hr => ?_, fun r x hx ha hp hh => ?_, h.play, fun b' i hi j r hr hM => ?_, fun b' i hi => ?_, h.cps,
    fun r hr x b' k j hx hs => ?_, h.log, h.uniq, fun q hq d hd hi => ?_⟩, ?_⟩
  · exact h.pend r ((dfr r).1 hr)
  · have e : ([] ++ (Pkg21StdlibMotion06.updDom C b ks S).tasks).filterMap Task.run? = ([] ++ S.tasks).filterMap Task.run? := by
      show (match (C.blocks b).anim with | some _ => S.tasks ++ [_] | none => S.tasks).filterMap Task.run? = _
      cases (C.blocks b).anim <;> simp [Task.run?]
    rw [e]; exact h.nodup
  · rcases (tk _).1 hr with hr | ⟨_, _, e, _⟩
    · exact h.begin_ r hr
    · cases e
  · exact (h.task r x hx ha hp hh).imp (fun h => ⟨h.1, (tk _).2 (.inl h.2)⟩) fun h => (tk _).2 (.inl h)
  · by_cases hb : b' = b
    · subst hb
      rcases updDom_items S b' ks hi with ⟨e1, _⟩ | ⟨i0, hi0, e1, _, e3⟩
      · rw [e1] at hr; rcases hr with hr | hr <;> cases hr
      · rw [(e3 j).1, (e3 j).2.1] at hr
        exact absurd rfl (ne (h.refs b' i0 hi0 j r hr hM))
    · rw [updDom_other C S ks hb] at hi; exact h.refs b' i hi j r hr hM
  · by_cases hb : b' = b
    · subst hb
      have e : setItems C S b' ks I0 b' i.key = i := by
        unfold setItems; rw [ite_eq_left rfl]; exact itemAt_eq c.bi hi
      rw [e]
      exact ⟨rfl, fun _ _ => rfl, fun g m hg => ⟨m, hg, fun _ h _ => h⟩⟩
    · rw [updDom_other C S ks hb] at hi
      unfold setItems; rw [ite_eq_right hb]; exact h.base b' i hi
  · have hr := (dfr r).1 hr
    obtain ⟨_, x', hx', hM, _⟩ := h.pend r hr
    have hb : b' ≠ b := hD _ (h.log r x b' k j hx hM hs)
    have := h.item r hr x b' k j hx hs
    simp only [St.shownIds, updDom_other C S ks hb]; exact this
  · have hb := hD q hq
    unfold setItems; rw [ite_eq_right hb]; exact h.made q hq d hd hi
  · exact he.keep l rfl (fun r hr => (dfr r).2 hr) fun r y hr hy _ => ⟨y, (dfr r).1 hr, hy⟩

/-! ### The requests of an update -/

/-- Two requests are for different directives. -/
def Apart (q q' : Req) : Prop := ¬ (q.blk = q'.blk ∧ q.key = q'.key ∧ q.j = q'.j)

theorem ReqOk.same {I0 : Nat → Nat → Item} {S S' : St} (e : SameSkel S S') {q : Req} {d : Dir} (h : ReqOk C I0 S q d) : ReqOk C I0 S' q d := by
  unfold ReqOk at h ⊢; rw [e.shown, e.out]; exact h

/-- Requests in sequence. -/
theorem Mid.requests {M : Nat} {I0 : Nat → Nat → Item} : ∀ (rs D : List Req) (S : St), Mid C M I0 D [] none S → Ent C S → rs.Pairwise Apart →
    (∀ q ∈ rs, ¬ Asked D q.blk q.key q.j) → (∀ q ∈ rs, ∃ d, ReqOk C I0 S q d) →
    let S' := rs.foldl (Pkg21StdlibMotion06.request C) S
    ∃ D', Mid C M I0 D' [] none S' ∧ (∀ q, q ∈ D' ↔ q ∈ rs ∨ q ∈ D) ∧ Le S S' ∧ SameSkel S S' ∧ S'.now = S.now ∧ S'.groups = S.groups ∧ Ent C S' ∧
      (∀ b, (∀ q ∈ rs, q.blk ≠ b) → S'.blocks b = S.blocks b) ∧ (∀ t ∈ S.tasks, t ∈ S'.tasks) ∧
      ∀ b mv, Task.apply b mv ∈ S'.tasks → Task.apply b mv ∈ S.tasks
  | [], D, S, h, he, _, _, _ => ⟨D, h, fun q => by simp, .refl S, .refl S, rfl, rfl, he, fun _ _ => rfl, fun _ h => h, fun _ _ h => h⟩
  | q :: rs, D, S, h, he, hp, ha, ho => by
    obtain ⟨d, hd⟩ := ho q List.mem_cons_self
    obtain ⟨m, l, sk, n, g, e, bl, tt, ta⟩ := h.request (ha q List.mem_cons_self) hd he
    rw [List.pairwise_cons] at hp
    obtain ⟨D', m', hD', l', sk', n', g', e', bl', tt', ta'⟩ := Mid.requests rs (q :: D) (Pkg21StdlibMotion06.request C S q) m e hp.2
      (fun q' hq' ⟨x, hx, e1, e2, e3⟩ => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hp.1 q' hq' ⟨e1, e2, e3⟩
        · exact ha q' (List.mem_cons_of_mem _ hq') ⟨x, hx, e1, e2, e3⟩)
      (fun q' hq' => (ho q' (List.mem_cons_of_mem _ hq')).imp fun _ h => h.same sk)
    refine ⟨D', m', fun x => ?_, l.trans l', sk.trans sk', n'.trans n, g'.trans g, e', fun b hb => ?_, fun t h => tt' t (tt t h), fun b mv h => ta b mv (ta' b mv h)⟩
    · rw [hD']; simp only [List.mem_cons]; grind
    · exact (bl' b fun q' hq' => hb q' (List.mem_cons_of_mem _ hq')).trans (bl b fun e => hb q List.mem_cons_self e.symm)

theorem mem_reqsFor {b k : Nat} {intro : Bool} {p : Dir → Bool} {q : Req} :
    q ∈ reqsFor C b k intro p ↔ q.blk = b ∧ q.key = k ∧ q.intro = intro ∧ ∃ d, (C.dirs b)[q.j]? = some d ∧ p d = true := by
  unfold reqsFor
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj := (List.mem_filter.1 hj).2
    refine ⟨rfl, rfl, rfl, ?_⟩
    dsimp only at hj ⊢
    split at hj
    · next d e => exact ⟨d, e, hj⟩
    · cases hj
  · rintro ⟨rfl, rfl, rfl, d, hd, hp⟩
    refine ⟨q.j, List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 hd).1, ?_⟩, rfl⟩
    rw [hd]; exact hp

theorem reqsFor_apart (b k : Nat) (intro : Bool) (p : Dir → Bool) : (reqsFor C b k intro p).Pairwise Apart := by
  unfold reqsFor
  refine List.Pairwise.map _ (R := fun a c => a ≠ c) (fun a c h e => h e.2.2) ?_
  exact List.Pairwise.filter _ List.nodup_range

theorem flat_apart {α : Type} (l : List α) (key : α → Nat) (hl : (l.map key).Nodup) (b : Nat) (intro : Bool) (p : Dir → Bool) :
    (l.flatMap fun a => reqsFor C b (key a) intro p).Pairwise Apart := by
  induction l with
  | nil => exact .nil
  | cons a r ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨reqsFor_apart _ _ _ _, ih hl.2, fun q hq q' hq' e => ?_⟩
    obtain ⟨a', ha', hq'⟩ := List.mem_flatMap.1 hq'
    have e1 := (mem_reqsFor.1 hq).2.1
    have e2 := (mem_reqsFor.1 hq').2.1
    exact hl.1 (List.mem_map.2 ⟨a', ha', by rw [← e2, ← e.2.1, e1]⟩)

/-- The requests of the update of a block. (sec-createeachblock) -/
theorem mem_updReqs {S : St} {b : Nat} {ks : List Nat} {q : Req} : q ∈ updReqs C S b ks ↔ q.blk = b ∧ ∃ d, (C.dirs b)[q.j]? = some d ∧
    ((q.intro = true ∧ q.key ∈ ks ∧ (S.blocks b).find q.key = none ∧ ((S.blocks b).findOut q.key).isSome = true) ∨
     (q.intro = false ∧ q.key ∉ ks ∧ d.isOut = true ∧ ∃ i ∈ (S.blocks b).shown, i.key = q.key)) := by
  unfold updReqs
  dsimp only
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro (⟨k, hk, hq⟩ | ⟨i, hi, hq⟩)
    · obtain ⟨rfl, rfl, e, d, hd, _⟩ := mem_reqsFor.1 hq
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hk
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h2
      exact ⟨rfl, d, hd, .inl ⟨e, h1, h2.1, h2.2⟩⟩
    · obtain ⟨rfl, e1, e, d, hd, hp⟩ := mem_reqsFor.1 hq
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
      exact ⟨rfl, d, hd, .inr ⟨e, by rw [e1]; simpa using h2, hp, i, h1, e1.symm⟩⟩
  · rintro ⟨rfl, d, hd, ⟨e, h1, h2, h3⟩ | ⟨e, h1, hp, i, hi, e1⟩⟩
    · exact .inl ⟨q.key, List.mem_filter.2 ⟨h1, by simp [h2, h3]⟩, mem_reqsFor.2 ⟨rfl, rfl, e, d, hd, rfl⟩⟩
    · exact .inr ⟨i, List.mem_filter.2 ⟨hi, by rw [e1]; simpa using h1⟩, mem_reqsFor.2 ⟨rfl, e1.symm, e, d, hd, hp⟩⟩

theorem updReqs_apart {S : St} (h : BI S) (b : Nat) (ks : List Nat) (hks : ks.Nodup) : (updReqs C S b ks).Pairwise Apart := by
  unfold updReqs
  dsimp only
  rw [List.pairwise_append]
  refine ⟨flat_apart _ id (by rw [List.map_id]; exact hks.sublist List.filter_sublist) b true _, flat_apart _ (fun i : Item => i.key) ?_ b false _, fun q hq q' hq' e => ?_⟩
  · have := h.keys b
    simp only [St.ids, St.shownIds, List.map_append, List.map_map] at this
    exact (List.nodup_append.1 this).1.sublist (List.filter_sublist.map _)
  · obtain ⟨k, hk, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨i, hi, hq'⟩ := List.mem_flatMap.1 hq'
    have e1 := (mem_reqsFor.1 hq).2.1
    have e2 := (mem_reqsFor.1 hq').2.1
    have h1 := (List.mem_filter.1 hk).1
    have h2 := (List.mem_filter.1 hi).2
    rw [← e2, ← e.2.1, e1] at h2
    simp [h1] at h2

/-- The requests for the new items of a block. (sec-maybescheduleintro) -/
theorem mem_newReqs {S : St} {b : Nat} {ks : List Nat} {q : Req} : q ∈ newReqs C S b ks ↔ q.blk = b ∧ q.intro = true ∧ q.key ∈ ks ∧
    (S.blocks b).find q.key = none ∧ (S.blocks b).findOut q.key = none ∧ ∃ d, (C.dirs b)[q.j]? = some d ∧ d.isIn = true := by
  unfold newReqs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hq⟩
    obtain ⟨rfl, rfl, e, hd⟩ := mem_reqsFor.1 hq
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hk
    obtain ⟨h1, h3⟩ := List.mem_filter.1 h1
    exact ⟨rfl, e, h1, by simpa using h3, by simpa using h2, hd⟩
  · rintro ⟨rfl, e, h1, h2, h3, hd⟩
    exact ⟨q.key, List.mem_filter.2 ⟨List.mem_filter.2 ⟨h1, by simp [h2]⟩, by simp [h3]⟩, mem_reqsFor.2 ⟨rfl, rfl, e, hd⟩⟩

theorem newReqs_apart (S : St) (b : Nat) (ks : List Nat) (hks : ks.Nodup) : (newReqs C S b ks).Pairwise Apart :=
  flat_apart _ id (by rw [List.map_id]; exact (hks.sublist List.filter_sublist).sublist List.filter_sublist) b true _

/-! ### The update of a block -/

theorem updReqs_ok {S : St} (h : BI S) (I0 : Nat → Nat → Item) (b : Nat) (ks : List Nat) (hks : ks.Nodup) {q : Req} (hq : q ∈ updReqs C S b ks) :
    ∃ d, ReqOk C (setItems C S b ks I0) (updDom C b ks S) q d := by
  obtain ⟨rfl, d, hd, hc⟩ := mem_updReqs.1 hq
  refine ⟨d, hd, ?_⟩
  rcases hc with ⟨e, h1, _, _⟩ | ⟨e, h1, hp, i, hi, e1⟩
  · rw [e, ite_eq_left rfl]
    refine ⟨(itemFor C S q.blk ks q.key).node, ?_⟩
    rw [St.shownIds, updDom_self]
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨q.key, h1, rfl⟩, Prod.ext (itemFor_key C S q.blk ks q.key) rfl⟩
  · rw [e, ite_eq_right (by simp)]
    have m : i.leave (C.dirs q.blk) S.groups ∈ ((updDom C q.blk ks S).blocks q.blk).leaving := by
      rw [updDom_self]
      exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by rw [e1]; simpa using h1⟩, rfl⟩)
    refine ⟨hp, ⟨i.node, List.mem_map.2 ⟨_, m, Prod.ext e1 rfl⟩⟩, S.groups,
      (List.range (C.dirs q.blk).length).filter fun j => match (C.dirs q.blk)[j]? with | some d => d.isOut | none => false, ?_, ?_⟩
    · have := itemAt_eq (updDom_bi C h q.blk ks hks) (mem_items.2 (.inr m))
      unfold setItems
      rw [ite_eq_left rfl, ← e1]
      rw [show (i.leave (C.dirs q.blk) S.groups).key = i.key from rfl] at this
      rw [this]; rfl
    · refine List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 hd).1, ?_⟩
      rw [hd]; exact hp

/-- The update of a block keeps what is true during a flush. (sec-createeachblock) -/
theorem Mid.updBlock {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {S : St} (h : Mid C M I0 D [] none S) (he : Ent C S) (want : Nat → List Nat) (b : Nat)
    (hks : (want b).Nodup) (hD : ∀ q ∈ D, q.blk ≠ b) :
    let S' := updBlock C want S b
    ∃ D', Mid C M (setItems C S b (want b) I0) D' [] none S' ∧ (∀ q, q ∈ D' ↔ q ∈ updReqs C S b (want b) ∨ q ∈ D) ∧ Le S S' ∧
      SameSkel (Pkg21StdlibMotion06.updDom C b (want b) S) S' ∧ S'.now = S.now ∧ Ent C S' ∧ (∀ b', b' ≠ b → S'.blocks b' = S.blocks b') ∧
      (∀ t ∈ (Pkg21StdlibMotion06.updDom C b (want b) S).tasks, t ∈ S'.tasks) ∧
      ∀ b' mv, Task.apply b' mv ∈ S'.tasks → Task.apply b' mv ∈ (Pkg21StdlibMotion06.updDom C b (want b) S).tasks := by
  obtain ⟨m, e⟩ := h.updDom he b (want b) hks hD
  obtain ⟨D', m', hD', l, sk, n, _, e', bl, tt, ta⟩ := m.requests (updReqs C S b (want b)) D _ e (updReqs_apart h.core.bi b _ hks)
    (fun q hq ⟨x, hx, e1, _⟩ => hD x hx (e1.trans (mem_updReqs.1 hq).1)) (fun q hq => updReqs_ok h.core.bi I0 b _ hks hq)
  exact ⟨D', m', hD', (updDom_le S b _).trans l, sk, n, e', fun b' hb => (bl b' fun q hq e => hb (e.symm.trans (mem_updReqs.1 hq).1)).trans (updDom_other C S _ hb), tt, ta⟩

/-! ### The update of all blocks -/

/-- The items that stay in a block, with their rectangles before the update of its DOM. (sec-animateeachupdate) -/
def moving (C : Ctx) (S0 : St) (b : Nat) (ks : List Nat) : List (Nat × Nat × (String → Dbl)) :=
  (ks.filterMap (S0.blocks b).find).map fun i => (i.key, i.node, (C.world S0).rect i.node)

/-- After the blocks before `m` have been updated for the keys `want`, starting from `S`. -/
structure Upd (C : Ctx) (S : St) (want : Nat → List Nat) (m : Nat) (I : Nat → Nat → Item) (D : List Req) (S' : St) : Prop where
  mid : Mid C S.runs.length I D [] none S'
  ent : Ent C S'
  le : Le S S'
  now : S'.now = S.now
  rest : ∀ b, m ≤ b → S'.blocks b = S.blocks b
  keys : ∀ b, b < m → (S'.shownIds b).map (·.1) = want b
  mans : ∀ b, b < m → ∀ k ∈ want b, (I b k).mans = (itemFor C S b (want b) k).mans ∧ (k, (I b k).node) ∈ S'.shownIds b ∧
    ∀ i, (S.blocks b).find k = some i → (I b k).node = i.node
  gone : ∀ b, b < m → ∀ i ∈ (S.blocks b).shown, i.key ∉ want b → (I b i.key).node = i.node ∧
    ∀ j d, (C.dirs b)[j]? = some d → d.isOut = true → (I b i.key).mans j = i.mans j
  apply : ∀ b, b < m → (C.blocks b).anim.isSome = true → ∃ S0, S0.blocks b = S.blocks b ∧ S0.now = S.now ∧ Task.apply b (moving C S0 b (want b)) ∈ S'.tasks
  applyOk : ∀ b mv, Task.apply b mv ∈ S'.tasks → b < m ∧ ∀ x ∈ mv, (x.1, x.2.1) ∈ S'.shownIds b

theorem itemFor_congr {S S' : St} (b : Nat) (ks : List Nat) (k : Nat) (hb : S'.blocks b = S.blocks b) : (itemFor C S' b ks k).mans = (itemFor C S b ks k).mans := by
  unfold itemFor
  dsimp only
  rw [hb]
  cases (S.blocks b).find k with
  | some i => rfl
  | none => cases (S.blocks b).findOut k <;> rfl

theorem Upd.next {S S' : St} {want : Nat → List Nat} {m : Nat} {I : Nat → Nat → Item} {D : List Req} (h : Upd C S want m I D S') (hw : (want m).Nodup)
    (hD : ∀ q ∈ D, q.blk < m) :
    ∃ I' D', Upd C S want (m + 1) I' D' (updBlock C want S' m) ∧ ∀ q, q ∈ D' ↔ q ∈ updReqs C S m (want m) ∨ q ∈ D := by
  have hm := h.rest m (Nat.le_refl _)
  obtain ⟨D', m', hD', l, sk, n, e, bl, tt, ta⟩ := h.mid.updBlock h.ent want m hw fun q hq e => by have := hD q hq; omega
  have hreq : updReqs C S' m (want m) = updReqs C S m (want m) := by unfold updReqs; rw [hm]
  rw [hreq] at hD'
  have bi1 := updDom_bi C h.mid.core.bi m (want m) hw
  have I1 : ∀ i ∈ ((updDom C m (want m) S').blocks m).items, setItems C S' m (want m) I m i.key = i := fun i hi => by
    unfold setItems; rw [ite_eq_left rfl]; exact itemAt_eq bi1 hi
  have I2 : ∀ b, b ≠ m → setItems C S' m (want m) I b = I b := fun b hb => by unfold setItems; rw [ite_eq_right hb]
  have sh : ∀ b, b ≠ m → (updBlock C want S' m).shownIds b = S'.shownIds b := fun b hb => by simp only [St.shownIds, bl b hb]
  refine ⟨_, D', ⟨m', e, h.le.trans l, n.trans h.now, fun b hb => ?_, fun b hb => ?_, fun b hb k hk => ?_, fun b hb i hi hk => ?_, fun b hb ha => ?_, fun b mv hb => ?_⟩, hD'⟩
  · rw [bl b (by omega)]; exact h.rest b (by omega)
  · by_cases hbm : b = m
    · subst hbm
      rw [sk.shown, St.shownIds, List.map_map]
      exact updDom_shown C S' b (want b)
    · rw [sh b hbm]; exact h.keys b (by omega)
  · by_cases hbm : b = m
    · subst hbm
      have hi : itemFor C S' b (want b) k ∈ ((updDom C b (want b) S').blocks b).shown := by
        rw [updDom_self]; exact List.mem_map.2 ⟨k, hk, rfl⟩
      have e1 := I1 _ (mem_items.2 (.inl hi))
      rw [itemFor_key] at e1
      rw [e1]
      refine ⟨itemFor_congr b _ k hm, ?_, fun i hf => ?_⟩
      · rw [sk.shown]; exact List.mem_map.2 ⟨_, hi, Prod.ext (itemFor_key C S' b _ k) rfl⟩
      · rcases itemFor_cases C S' b (want b) k with ⟨i', h1, h2⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> rw [hm, hf] at h1
        · rw [h2, Option.some.inj h1]
        · cases h1
        · cases h1
    · rw [I2 b hbm, sh b hbm]; exact h.mans b (by omega) k hk
  · by_cases hbm : b = m
    · subst hbm
      have hi' : i.leave (C.dirs b) S'.groups ∈ ((updDom C b (want b) S').blocks b).leaving := by
        rw [updDom_self, hm]
        exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by simpa using hk⟩, rfl⟩)
      have e1 := I1 _ (mem_items.2 (.inr hi'))
      rw [show (i.leave (C.dirs b) S'.groups).key = i.key from rfl] at e1
      rw [e1]
      refine ⟨rfl, fun j d hd ho => ?_⟩
      simp [Item.leave, hd, ho]
    · rw [I2 b hbm]; exact h.gone b (by omega) i hi hk
  · by_cases hbm : b = m
    · subst hbm
      refine ⟨S', hm, h.now, tt _ ?_⟩
      show _ ∈ (match (C.blocks b).anim with | some _ => S'.tasks ++ [_] | none => S'.tasks)
      cases hc : (C.blocks b).anim with
      | none => rw [hc] at ha; cases ha
      | some p => exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · obtain ⟨S0, h1, h2, h3⟩ := h.apply b (by omega) ha
      refine ⟨S0, h1, h2, tt _ ?_⟩
      show _ ∈ (match (C.blocks m).anim with | some _ => S'.tasks ++ [_] | none => S'.tasks)
      cases (C.blocks m).anim with
      | none => exact h3
      | some p => exact List.mem_append_left _ h3
  · have hb := ta b mv hb
    have hb : Task.apply b mv ∈ S'.tasks ∨ (b = m ∧ mv = moving C S' m (want m)) := by
      replace hb : _ ∈ (match (C.blocks m).anim with | some _ => S'.tasks ++ [Task.apply m (moving C S' m (want m))] | none => S'.tasks) := hb
      cases hc : (C.blocks m).anim with
      | none => rw [hc] at hb; exact .inl hb
      | some p =>
        rw [hc] at hb
        refine (List.mem_append.1 hb).imp id fun hb => ?_
        have := List.mem_singleton.1 hb
        injection this with e1 e2
        exact ⟨e1, e2⟩
    rcases hb with hb | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := h.applyOk b mv hb
      exact ⟨by omega, by rw [sh b (by omega)]; exact h2⟩
    · refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hk, hf⟩ := List.mem_filterMap.1 hi
      rw [sk.shown, St.shownIds, updDom_self]
      refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, ?_⟩
      unfold itemFor
      dsimp only
      rw [hf]; rfl

theorem Upd.all {S : St} {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {I : Nat → Nat → Item} (h : Mid C S.runs.length I [] [] none S) (he : Ent C S) (ht : S.tasks = []) :
    ∀ m, ∃ I' D', Upd C S want m I' D' ((List.range m).foldl (updBlock C want) S) ∧ ∀ q, q ∈ D' ↔ q.blk < m ∧ q ∈ updReqs C S q.blk (want q.blk)
  | 0 => ⟨I, [], ⟨h, he, .refl S, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun b mv h => by (have h : Task.apply b mv ∈ S.tasks := h); rw [ht] at h; cases h⟩, fun q => by simp⟩
  | m + 1 => by
    obtain ⟨I1, D1, h1, d1⟩ := Upd.all hw h he ht m
    obtain ⟨I2, D2, h2, d2⟩ := h1.next (hw m) fun q hq => ((d1 q).1 hq).1
    refine ⟨I2, D2, by rw [List.range_succ, List.foldl_append]; exact h2, fun q => ?_⟩
    rw [d2, d1]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · have := (mem_updReqs.1 h).1; exact ⟨by omega, by rw [this]; exact h⟩
      · exact ⟨by omega, h'⟩
    · rintro ⟨h, h'⟩
      by_cases hb : q.blk = m
      · exact .inl (hb ▸ h')
      · exact .inr ⟨by omega, h'⟩

/-- The requests for the new items: they are for different directives, which have not been requested, and the items
    are shown. (sec-maybescheduleintro, step 3) -/
theorem Upd.new_ok {S S' : St} {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {n : Nat} {I : Nat → Nat → Item} {D : List Req} (h : Upd C S want n I D S')
    (hD : ∀ q, q ∈ D ↔ q.blk < n ∧ q ∈ updReqs C S q.blk (want q.blk)) :
    let rs := (List.range n).flatMap fun b => newReqs C S b (want b)
    (∀ q, q ∈ rs ↔ q.blk < n ∧ q ∈ newReqs C S q.blk (want q.blk)) ∧ rs.Pairwise Apart ∧ (∀ q ∈ rs, ¬ Asked D q.blk q.key q.j) ∧ ∀ q ∈ rs, ∃ d, ReqOk C I S' q d := by
  intro rs
  have mem : ∀ q, q ∈ rs ↔ q.blk < n ∧ q ∈ newReqs C S q.blk (want q.blk) := fun q => by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨b, hb, hq⟩
      have := (mem_newReqs.1 hq).1
      subst this; exact ⟨List.mem_range.1 hb, hq⟩
    · exact fun h => ⟨q.blk, List.mem_range.2 h.1, h.2⟩
  have ap : rs.Pairwise Apart := by
    have : ∀ m, ((List.range m).flatMap fun b => newReqs C S b (want b)).Pairwise Apart := fun m => by
      induction m with
      | zero => exact .nil
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
        refine ⟨ih, newReqs_apart S m _ (hw m), fun q hq q' hq' e => ?_⟩
        obtain ⟨b, hb, hq⟩ := List.mem_flatMap.1 hq
        have h1 := (mem_newReqs.1 hq).1
        have h2 := (mem_newReqs.1 hq').1
        have := List.mem_range.1 hb
        have := e.1; omega
    exact this n
  exact ⟨mem, ap,
    fun q hq ⟨x, hx, e1, e2, _⟩ => by
      have h1 := mem_newReqs.1 ((mem q).1 hq).2
      obtain ⟨_, d, _, h2⟩ := mem_updReqs.1 ((hD x).1 hx).2
      rw [e1, e2] at h2
      rcases h2 with ⟨_, _, _, h2⟩ | ⟨_, h2, _⟩
      · rw [h1.2.2.2.2.1] at h2; cases h2
      · exact h2 h1.2.2.1,
    fun q hq => by
      obtain ⟨hb, hq⟩ := (mem q).1 hq
      obtain ⟨_, h1, h2, _, _, d, hd, _⟩ := mem_newReqs.1 hq
      exact ⟨d, hd, by rw [h1, ite_eq_left rfl]; exact ⟨_, (h.mans q.blk hb q.key h2).2.1⟩⟩⟩

/-- The intros of the new items. (sec-maybescheduleintro, step 3) -/
theorem Upd.intros {S S' : St} {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {n : Nat} {I : Nat → Nat → Item} {D : List Req} (h : Upd C S want n I D S')
    (hD : ∀ q, q ∈ D ↔ q.blk < n ∧ q ∈ updReqs C S q.blk (want q.blk)) :
    let rs := (List.range n).flatMap fun b => newReqs C S b (want b)
    ∃ D', Upd C S want n I D' (rs.foldl (request C) S') ∧ ∀ q, q ∈ D' ↔ q.blk < n ∧ (q ∈ updReqs C S q.blk (want q.blk) ∨ q ∈ newReqs C S q.blk (want q.blk)) := by
  intro rs
  obtain ⟨mem, ap, na, ok⟩ := h.new_ok hw hD
  obtain ⟨D', m', hD', l, sk, nn, _, e', bl, tt, ta⟩ := h.mid.requests rs D S' h.ent ap na ok
  refine ⟨D', ⟨m', e', h.le.trans l, nn.trans h.now, fun b hb => ?_, fun b hb => by rw [sk.shown]; exact h.keys b hb,
    fun b hb k hk => by rw [sk.shown]; exact h.mans b hb k hk, h.gone, fun b hb ha => ?_, fun b mv hb => by rw [sk.shown]; exact h.applyOk b mv (ta b mv hb)⟩, fun q => ?_⟩
  · rw [bl b fun q hq e => by have := ((mem q).1 hq).1; omega]; exact h.rest b hb
  · obtain ⟨S0, h1, h2, h3⟩ := h.apply b hb ha; exact ⟨S0, h1, h2, tt _ h3⟩
  · rw [hD', hD, mem]; grind

end Pkg21StdlibMotion06
end SvelteRender
