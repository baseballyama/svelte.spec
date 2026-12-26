/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: every change keeps the invariant (`Change.inv`), and what a sequence of changes leaves as it was (`Frame`, `Steps`).
-/
import SvelteStdlib.Pkg20StdlibReactivity10Queue

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {b m : Nat} {w w' : World}

theorem snoc_ind {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ a e, P a → P (a ++ [e])) (l : List α) : P l := by
  suffices ∀ (c a : List α), P a → P (a ++ c) from this l [] h0
  intro c
  induction c with
  | nil => intro a h; simpa using h
  | cons e c ih => intro a h; have := ih _ (h1 a e h); simpa using this

/-- The value of a store is one that it was created with or that was written to it. -/
theorem value_origin {l : List Ev} {s : Nat} (h : ∃ k v, Ev.made s k v ∈ l) : (∃ k, .made s k (valueAt l s) ∈ l) ∨ ∃ b, .wrote s (valueAt l s) b ∈ l := by
  revert h
  refine snoc_ind (P := fun l => (∃ k v, Ev.made s k v ∈ l) → (∃ k, .made s k (valueAt l s) ∈ l) ∨ ∃ b, .wrote s (valueAt l s) b ∈ l) (by simp) (fun a e ih h => ?_) l
  rw [valueAt_snoc]
  cases e
  case made t k v =>
    dsimp only; split
    · next e => subst e; exact .inl ⟨k, by simp⟩
    · next e =>
      have h : ∃ k v, Ev.made s k v ∈ a := by
        obtain ⟨k', v', h⟩ := h; refine ⟨k', v', ?_⟩
        rcases List.mem_append.1 h with h | h
        · exact h
        · simp at h; exact absurd h.1.symm e
      exact (ih h).imp (fun ⟨k, h⟩ => ⟨k, List.mem_append_left _ h⟩) fun ⟨b, h⟩ => ⟨b, List.mem_append_left _ h⟩
  case wrote t v b =>
    dsimp only; split
    · next e => subst e; exact .inr ⟨b, by simp⟩
    · have h : ∃ k v, Ev.made s k v ∈ a := by obtain ⟨k, v, h⟩ := h; exact ⟨k, v, by simpa using h⟩
      exact (ih h).imp (fun ⟨k, h⟩ => ⟨k, List.mem_append_left _ h⟩) fun ⟨b, h⟩ => ⟨b, List.mem_append_left _ h⟩
  all_goals
    dsimp only
    have h : ∃ k v, Ev.made s k v ∈ a := by obtain ⟨k, v, h⟩ := h; exact ⟨k, v, by simpa using h⟩
    exact (ih h).imp (fun ⟨k, h⟩ => ⟨k, List.mem_append_left _ h⟩) fun ⟨b, h⟩ => ⟨b, List.mem_append_left _ h⟩

theorem legal_pends {l es : List Ev} (h : Legal l) (he : ∀ e, e ∈ es → ∃ q j, e = .pend q j) : Legal (l ++ es) := by
  induction es generalizing l with
  | nil => simpa using h
  | cons e es ih =>
    obtain ⟨q, j, rfl⟩ := he e List.mem_cons_self
    have := ih (h.snoc (e := .pend q j) trivial) fun e h => he e (List.mem_cons_of_mem _ h)
    simpa using this

theorem allowed_recv (I : Inv w) {l : List Ev} (hl : ∀ x, x ∈ w.log → x ∈ l) {sid p i : Nat} (hs : sid < w.nsub) (ht : (w.sub sid).tgt = .dep p i) {v : Value}
    (hv : (∃ k, .made (w.sub sid).store k v ∈ w.log) ∨ ∃ b, .wrote (w.sub sid).store v b ∈ w.log) : Allowed l (.recv p i v) :=
  ⟨_, sid, hl _ (ht ▸ I.view.join' sid hs), hv.imp (fun ⟨k, h⟩ => ⟨k, hl _ h⟩) fun ⟨b, h⟩ => ⟨b, hl _ h⟩⟩

theorem Inv.value (I : Inv w) {s : Nat} (hs : s < w.nstore) : (∃ k, .made s k (w.store s).value ∈ w.log) ∨ ∃ b, .wrote s (w.store s).value b ∈ w.log := by
  rw [I.view.value]; obtain ⟨v, h⟩ := I.view.made' s hs; exact value_origin ⟨_, v, h⟩

theorem legal_reach (I : Inv w) {w1 : World} (hL : Legal w1.log) (hl : ∀ x, x ∈ w.log → x ∈ w1.log) (hu : w1.sub = w.sub) {sid : Nat} (hs : sid < w.nsub) {v : Value}
    (hv : (∃ k, .made (w.sub sid).store k v ∈ w.log) ∨ ∃ b, .wrote (w.sub sid).store v b ∈ w.log) : Legal (w1.reach sid v).log := by
  unfold World.reach; split
  · next p i h => rw [hu] at h; exact hL.snoc (allowed_recv I hl hs h hv)
  · exact hL

theorem legal_join (I : Inv w) {s : Nat} {t : Target} (ht : TgtOk b w s t) : Legal (w.join s t).log := by
  obtain ⟨es, h1, h2, _⟩ := join_log w s t
  have hL : Legal (w.log ++ es) := by
    rcases h2 with rfl | ⟨rfl, _⟩
    · simpa using I.legal
    · exact I.legal.snoc trivial
  rw [h1]
  refine hL.snoc ?_
  cases t with
  | user f => trivial
  | dep p i =>
    obtain ⟨_, h3, h4, h5, _⟩ := ht p i rfl
    obtain ⟨h6, h7, ds, sg, f, a, h8⟩ := I.view.opened' p h3
    obtain ⟨v, h9⟩ := I.view.made' _ h7
    have hd : w.deps p = ds := by simp only [World.deps, h8]
    refine ⟨fun h => ?_, _, ds, sg, f, a, v, List.mem_append_left _ (hd ▸ h6), List.mem_append_left _ (h8 ▸ h9), hd ▸ h5⟩
    rcases List.mem_append.1 h with h | h
    · exact h4 h
    · rcases h2 with rfl | ⟨rfl, _⟩ <;> simp at h

theorem plain {l : List Ev} {e : Ev} (h : Plain l e) : Neutral e ∧ Allowed l e := by
  cases e
  case call y f args => cases y <;> first | exact h.elim | exact ⟨trivial, h⟩
  case ret y v => cases y <;> exact ⟨trivial, h⟩
  case threw y => exact ⟨trivial, trivial⟩
  all_goals exact h.elim

/-- Every change of the machine keeps the invariant. -/
theorem Change.inv (h : Change b m w w') (I : Inv w) : Inv w' := by
  have ⟨L, V, S, Q⟩ := I
  cases h with
  | note e h =>
    exact I.note (plain h).1 (plain h).2
  | callFn p f ds sg a hp hk hc =>
    have hd : w.deps p = ds := by simp only [World.deps, hk]
    obtain ⟨h6, h7, _⟩ := V.opened' p hp
    obtain ⟨v, h9⟩ := V.made' _ h7
    refine I.note trivial ⟨_, ds, sg, a, v, hd ▸ h6, hk ▸ h9, ?_, ?_, hc⟩
    · simp only [World.elems, hd]; exact List.map_congr_left fun i _ => V.vals p i
    · rw [V.vals]
  | sync p hs hn =>
    refine I.note trivial ⟨((V.started p).1 hs).1, ((V.started p).1 hs).2, fun s n h i hi => ?_⟩
    obtain ⟨_, _, rfl⟩ := V.opened s p n h
    simp only [World.isPending, List.any_eq_false, List.mem_range] at hn
    have := hn i hi; rw [V.pend] at this; simpa using this
  | closing p hs he =>
    obtain ⟨h1, _⟩ := S.began _ _ (S.stop _ _ hs)
    refine ⟨L.snoc fun s n h => ?_, view_closing V p, shape_closing S h1, queue_frame Q S rfl rfl ⟨_, rfl⟩ rfl (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ => ⟨rfl, fun _ h => h, .inl rfl⟩) fun h p s h1 h2 => ?_⟩
    · obtain ⟨_, h2, _⟩ := V.opened s p n h; subst h2; rw [← V.subs]; exact he
    · simp only [World.note, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h1 h2
      exact Q.tidy (fun h' => h (messy_mono h')) p s h1 h2
  | make k v hk =>
    have T : ∀ s, s < w.nstore → (w.make k v).store s = w.store s := by intro s hs; simp only [World.make, upd]; exact ite_eq_right (Nat.ne_of_lt hs)
    refine ⟨L.snoc ⟨hk, fun _ _ h => Nat.lt_irrefl _ (V.made _ _ _ h).1⟩, view_make V S k v, shape_make V S k v, queue_frame Q S rfl rfl ⟨_, rfl⟩ rfl (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
      (fun s hs => by rw [T s hs]; exact ⟨rfl, fun _ h => h, .inl rfl⟩) fun h p s h1 h2 => ?_⟩
    simp only [World.make, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h1 h2
    obtain ⟨h3, h4⟩ := S.began s p h1
    rw [T s (h4 ▸ (V.opened' p (S.ready p h3).1).2.1)]
    exact Q.tidy (fun h' => h (messy_mono h')) p s h1 h2
  | publish s v hs ho =>
    refine ⟨?_, view_publish V hs v, shape_publish S s v, queue_publish Q V S s v⟩
    obtain ⟨l, _, _, _, _, _, _, _, _, _, _, es, h1, h2, _⟩ := published w s v
    have := legal_pends (L.snoc (e := .wrote s v (w.store s).stop.isSome) ho) h2
    rw [h1]; simpa using this
  | take sid v hq =>
    obtain ⟨h1, b, h2⟩ := Q.queue _ (List.mem_iff_getElem?.2 ⟨_, hq⟩)
    have V' : View w.pop := ⟨V.subs, V.value, V.vals, V.pend, V.started, V.made, V.made', V.opened, V.opened', V.join, V.join'⟩
    have S' : Shape w.pop := ⟨S.subLt, S.subOld, S.subStore, S.out, S.dep, S.uniq, S.unsubs, S.ready, S.over, S.closing, S.began, S.stop, S.held, S.blank, S.auto⟩
    exact ⟨legal_reach I (w1 := w.pop) L (fun _ h => h) rfl h1 (.inr ⟨b, h2⟩), view_reach V' _ _, shape_reach S' h1 v, queue_take Q S hq⟩
  | clear hq =>
    exact ⟨L, ⟨V.subs, V.value, V.vals, V.pend, V.started, V.made, V.made', V.opened, V.opened', V.join, V.join'⟩,
      ⟨S.subLt, S.subOld, S.subStore, S.out, S.dep, S.uniq, S.unsubs, S.ready, S.over, S.closing, S.began, S.stop, S.held, S.blank, S.auto⟩, queue_clear Q hq⟩
  | join s t hs he ht => exact ⟨legal_join I ht, view_join V t hs, shape_join S hs ht, (queue_join Q L V ht).1 he⟩
  | enter s t hs he ht =>
    have S' := shape_join S hs ht
    refine ⟨?_, view_reach (view_join V t hs) _ _, shape_reach S' (Nat.lt_succ_self _) _, (queue_join Q L V ht).2 he⟩
    have hL := legal_join I ht
    have hu : (w.join s t).sub w.nsub = ⟨s, t, false⟩ := by simp [World.join, upd]
    have M := join_mem w s t
    unfold World.reach; rw [hu]
    cases t with
    | user f => exact hL
    | dep p i =>
      refine hL.snoc ⟨s, w.nsub, (M _ (by simp)).2 (.inr rfl), (I.value hs).imp (fun ⟨k, h⟩ => ⟨k, (M _ (by simp)).2 (.inl h)⟩) fun ⟨b, h⟩ => ⟨b, (M _ (by simp)).2 (.inl h)⟩⟩
  | begin s f sid l hm hl hu ho hs hf =>
    obtain ⟨hx, hxs⟩ := S.subLt s sid (by rw [hl]; simp)
    have hs' : s < w.nstore := Nat.lt_of_not_le fun h => by have := S.subOld s h; rw [hl] at this; cases this
    refine ⟨?_, view_reach (view_begin V s f) _ _, shape_reach (shape_begin S s hf) hx _, queue_begin Q S hl hu ho hs hf⟩
    obtain ⟨es, h1, h2⟩ := begin_log w s f
    refine legal_reach I (w1 := w.begin s f) ?_ (fun x h => by rw [h1]; exact List.mem_append_left _ h) rfl hx (by rw [hxs]; exact I.value hs')
    rcases h2 with ⟨p, _, rfl⟩ | ⟨_, rfl⟩
    · rw [h1]; exact L.snoc trivial
    · rw [h1]; simpa using L
  | give sid hm hs ht =>
    refine ⟨L.snoc trivial, view_give V sid, shape_give S ht, queue_frame Q S rfl rfl ⟨_, rfl⟩ rfl (fun x => ?_) (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ => ⟨rfl, fun _ h => h, .inl rfl⟩) fun h p s h1 h2 => ?_⟩
    · simp only [World.give, upd]; grind
    · simp only [World.give, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h1 h2
      exact Q.tidy (fun h' => h (messy_mono h')) p s h1 h2
  | leave sid hs h =>
    refine ⟨?_, view_leave V sid, shape_leave S h, ?_⟩
    · rcases leave_eq w sid with ⟨e, _⟩ | ⟨_, hl, _⟩
      · rw [e]; exact L
      · rw [hl]; refine L.snoc fun p i hj => ?_
        obtain ⟨_, _, h2⟩ := V.join _ _ _ hj
        rcases h with h | ⟨q, j, h1, h3⟩
        · exact absurd h2 (S.out sid p i h)
        · rw [h1] at h2; cases h2; exact h3
    · rcases leave_eq w sid with ⟨e, _⟩ | ⟨_, hl, T, U, P, N1, N2, N3, Q1, Q2⟩
      · rw [e]; exact Q
      · refine queue_frame Q S Q1 Q2 ⟨_, hl⟩ N2 (fun _ => by rw [U]; exact ⟨rfl, rfl⟩) (fun _ _ => by rw [P]; exact ⟨rfl, rfl⟩) (fun s _ => ?_) fun h p s h1 h2 => ?_
        · rw [T]; split <;> simp_all
        · rw [hl] at h1 h2 h; simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h1 h2
          have := Q.tidy (fun h' => h (messy_mono h')) p s h1 h2; rw [T]; split <;> simp_all
  | openPer s hs hk hj =>
    refine ⟨L.snoc hj, view_openPer V S hs hk, shape_openPer S s, queue_frame Q S rfl rfl ⟨_, rfl⟩ rfl (fun _ => ⟨rfl, rfl⟩) (fun p i => ?_)
      (fun _ _ => ⟨rfl, fun _ h => h, .inl rfl⟩) fun h p s h1 h2 => ?_⟩
    · have := S.blank w.nper (Nat.le_refl _); simp only [World.openPer, upd]; split <;> simp_all
    · simp only [World.openPer, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h1 h2
      exact Q.tidy (fun h' => h (messy_mono h')) p s h1 h2
  | keep p sid hb hp hr hs ht hv =>
    exact ⟨L, view_keep V p sid, shape_keep S hp hr hs ht hv, queue_frame Q S rfl rfl ⟨[], by simp [World.keep]⟩ rfl (fun _ => ⟨rfl, rfl⟩) (fun q i => by simp only [World.keep, upd]; split <;> simp_all)
      (fun _ _ => ⟨rfl, fun _ h => h, .inl rfl⟩) Q.tidy⟩
  | ready p hb hp hr hl ha =>
    refine ⟨L.snoc ⟨⟨_, _, (V.opened' p hp).1⟩, fun s n h i hi => ?_⟩, view_ready V S hr, shape_ready S hp hl ha, queue_frame Q S rfl rfl ⟨_, rfl⟩ rfl (fun _ => ⟨rfl, rfl⟩) (fun q i => by simp only [World.ready, upd]; split <;> simp_all)
      (fun _ _ => ⟨rfl, fun _ h => h, .inl rfl⟩) fun h p s h1 h2 => ?_⟩
    · obtain ⟨_, _, rfl⟩ := V.opened s p n h
      rw [← hl] at hi
      obtain ⟨h1, h2, h3⟩ := S.unsubs p i _ (List.getElem?_eq_getElem hi)
      exact ⟨_, _, h2 ▸ V.join' _ h1, by rw [← V.vals]; exact h3⟩
    · simp only [World.ready, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h1 h2
      exact Q.tidy (fun h' => h (messy_mono h')) p s h1 h2
  | over p hc hl =>
    refine ⟨L.snoc ⟨hc, fun s sid i h => ?_⟩, view_over V p, shape_over S hc, queue_frame Q S rfl rfl ⟨_, rfl⟩ rfl (fun _ => ⟨rfl, rfl⟩) (fun q i => by simp only [World.over, upd]; split <;> simp_all)
      (fun _ _ => ⟨rfl, fun _ h => h, .inl rfl⟩) fun h p s h1 h2 => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := V.join _ _ _ h
      have := (S.ready p (S.closing p hc)).2.2 sid h1 i h3
      rw [← V.subs, ← h2]; exact hl sid (List.mem_iff_getElem?.2 ⟨_, this⟩)
    · simp only [World.over, List.mem_append, List.mem_singleton, reduceCtorEq, or_false, not_or] at h1 h2
      exact Q.tidy (fun h' => h (messy_mono h')) p s h1 h2.1
  | halt s f hf =>
    refine ⟨L.snoc trivial, view_halt V s f, shape_halt S s f, queue_frame Q S rfl rfl ⟨_, rfl⟩ rfl (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
      (fun s' _ => by simp only [World.halt, upd]; split <;> simp_all) fun h p s' h1 h2 => ?_⟩
    have hh : (w.store s).stop = some f := Classical.byContradiction fun e => h ⟨s, .inr (by simp [World.halt, e])⟩
    simp only [World.halt, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h1 h2
    have := Q.tidy (fun h' => h (messy_mono h')) p s' h1 h2
    simp only [World.halt, upd]; split
    · next e => subst e; rw [hh] at this; cases this; exact absurd (hf p rfl) h2
    · exact this
  | setCleanup p c hp hk =>
    exact ⟨L, view_setCleanup V p c, shape_setCleanup S hp hk, queue_frame Q S rfl rfl ⟨[], by simp [World.setCleanup]⟩ rfl (fun _ => ⟨rfl, rfl⟩) (fun q i => by simp only [World.setCleanup, upd]; split <;> simp_all)
      (fun _ _ => ⟨rfl, fun _ h => h, .inl rfl⟩) Q.tidy⟩

/-! ## What the changes leave as it was -/

/-- The `subscribe` that made the first record `sid` of the store `s` has not returned: user code has no unsubscriber, and the start of the period of a dependency still runs. -/
structure Outstanding (b m : Nat) (w : World) (s sid : Nat) (l : List Nat) : Prop where
  subs : (w.store s).subs = sid :: l
  lt : sid < m
  out : (w.sub sid).out = false
  dep : ∀ p i, (w.sub sid).tgt = .dep p i → p < b ∧ .ready p ∉ w.log

/-- What happens to such a store: the record stays, the store is not started by another call, and all later records had their first call. -/
structure Kept (w w' : World) (s sid : Nat) (l l' : List Nat) : Prop where
  subs : (w'.store s).subs = sid :: l'
  stop : ¬ Messy w'.log → (w.store s).stop = none → (w'.store s).stop = none
  first : ¬ Messy w'.log → ∀ p i, (w.sub sid).tgt = .dep p i → (w.per p).vals i = none → (w'.per p).vals i = none
  later : (∀ x, x ∈ l → ∀ p i, (w.sub x).tgt = .dep p i → (w.per p).vals i ≠ none) → ∀ x, x ∈ l' → ∀ p i, (w'.sub x).tgt = .dep p i → (w'.per p).vals i ≠ none

structure Frame (b m : Nat) (w w' : World) : Prop where
  log : ∃ l, w'.log = w.log ++ l
  nstore : w.nstore ≤ w'.nstore
  nsub : w.nsub ≤ w'.nsub
  nper : w.nper ≤ w'.nper
  kind : ∀ s, s < w.nstore → (w'.store s).kind = (w.store s).kind
  sub : ∀ sid, sid < w.nsub → (w'.sub sid).store = (w.sub sid).store ∧ (w'.sub sid).tgt = (w.sub sid).tgt
  out : ∀ sid, sid < w.nsub → sid < m → (w'.sub sid).out = (w.sub sid).out
  store : ∀ p, p < w.nper → (w'.per p).store = (w.per p).store
  vals : ∀ p i, (w.per p).vals i ≠ none → (w'.per p).vals i ≠ none
  per : ∀ p, p < b → p < w.nper → (w'.per p).unsubs = (w.per p).unsubs ∧ (.ready p ∈ w'.log → .ready p ∈ w.log)
  recs : ∀ p, p < b → ∀ sid, sid < w'.nsub → ∀ i, (w'.sub sid).tgt = .dep p i → sid < w.nsub
  gone : ∀ sid, sid < w.nsub → sid ∉ (w.store (w.sub sid).store).subs → sid ∉ (w'.store (w.sub sid).store).subs
  kept : ∀ s sid l, Outstanding b m w s sid l → ∃ l', Kept w w' s sid l l'

theorem Frame.refl (b m : Nat) (w : World) : Frame b m w w :=
  ⟨⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ _ _ => ⟨rfl, id⟩, fun _ _ _ h _ _ => h,
    fun _ _ h => h, fun _ _ l h => ⟨l, h.subs, fun _ h => h, fun _ _ _ _ h => h, fun h => h⟩⟩

theorem Frame.trans {w1 w2 : World} (S : Shape w) (F : Frame b m w w1) (G : Frame b m w1 w2) : Frame b m w w2 := by
  have F0 := F
  obtain ⟨⟨l1, F1⟩, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13⟩ := F
  obtain ⟨⟨l2, G1⟩, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13⟩ := G
  refine ⟨⟨l1 ++ l2, by rw [G1, F1]; simp⟩, by omega, by omega, by omega, fun s h => ?_, fun s h => ?_, fun s h h' => ?_, fun s h => ?_, fun p i h => G9 p i (F9 p i h), fun p h h' => ?_,
    fun p h sid h1 i h2 => ?_, fun sid h h' => ?_, fun s sid l h => ?_⟩
  · rw [G5 s (by omega), F5 s h]
  · have a := G6 s (by omega); have b := F6 s h; exact ⟨a.1.trans b.1, a.2.trans b.2⟩
  · rw [G7 s (by omega) h', F7 s h h']
  · rw [G8 s (by omega), F8 s h]
  · have a := G10 p h (by omega); have b := F10 p h h'; exact ⟨a.1.trans b.1, fun h => b.2 (a.2 h)⟩
  · have h3 := G11 p h sid h1 i h2; exact F11 p h sid h3 i (by rw [← (G6 sid h3).2]; exact h2)
  · have := G12 sid (by omega); rw [(F6 sid h).1] at this; exact this (F12 sid h h')
  · obtain ⟨l', K1, K2, K3, K4⟩ := F13 s sid l h
    have hx := S.subLt s sid (by rw [h.subs]; simp)
    have h' : Outstanding b m w1 s sid l' := by
      refine ⟨K1, h.lt, by rw [F7 sid hx.1 h.lt]; exact h.out, fun p i h1 => ?_⟩
      rw [(F6 sid hx.1).2] at h1
      obtain ⟨h2, h3⟩ := h.dep p i h1
      exact ⟨h2, fun h4 => h3 ((F10 p h2 (S.dep sid hx.1 p i h1).1).2 h4)⟩
    obtain ⟨l'', J1, J2, J3, J4⟩ := G13 s sid l' h'
    have hM : ¬ Messy w2.log → ¬ Messy w1.log := fun h h' => h (by rw [G1]; exact messy_mono h')
    exact ⟨l'', J1, fun h h1 => J2 h (K2 (hM h) h1), fun h p i h1 h2 => J3 h p i (by rw [(F6 sid hx.1).2]; exact h1) (K3 (hM h) p i h1 h2), fun h => J4 (K4 h)⟩

/-- Changes that touch no record, no value and nothing that `Kept` speaks of. -/
theorem frame_same (S : Shape w) (hl : ∃ l, w'.log = w.log ++ l) (h1 : w.nstore ≤ w'.nstore) (h2 : w'.nsub = w.nsub) (h3 : w.nper ≤ w'.nper)
    (h4 : ∀ s, s < w.nstore → (w'.store s).kind = (w.store s).kind ∧ (w'.store s).subs = (w.store s).subs ∧ ((w'.store s).stop = (w.store s).stop ∨ (w'.store s).stop = none))
    (h5 : ∀ sid, (w'.sub sid).store = (w.sub sid).store ∧ (w'.sub sid).tgt = (w.sub sid).tgt ∧ (sid < m → (w'.sub sid).out = (w.sub sid).out)) (h6 : ∀ p, p < w.nper → (w'.per p).store = (w.per p).store)
    (h7 : ∀ p i, (w'.per p).vals i = (w.per p).vals i) (h8 : ∀ p, p < b → p < w.nper → (w'.per p).unsubs = (w.per p).unsubs ∧ (.ready p ∈ w'.log → .ready p ∈ w.log)) : Frame b m w w' := by
  refine ⟨hl, h1, by omega, h3, fun s h => (h4 s h).1, fun s _ => ⟨(h5 s).1, (h5 s).2.1⟩, fun s _ h => (h5 s).2.2 h, h6, fun p i h => by rw [h7]; exact h, h8, fun p _ sid h i _ => by omega, fun sid h h' => ?_, fun s sid l h => ?_⟩
  · rw [(h4 _ (S.subStore sid h)).2.1]; exact h'
  · have hs : s < w.nstore := Nat.lt_of_not_le fun h' => by have := S.subOld s h'; rw [h.subs] at this; cases this
    refine ⟨l, by rw [(h4 s hs).2.1]; exact h.subs, fun _ h => ?_, fun _ p i _ h => by rw [h7]; exact h, fun h x hx p i h' => by rw [h7]; exact h x hx p i (by rw [← (h5 x).2.1]; exact h')⟩
    rcases (h4 s hs).2.2 with e | e
    · rw [e]; exact h
    · exact e

theorem reach_facts (w : World) (sid : Nat) (v : Value) : (w.reach sid v).store = w.store ∧ (w.reach sid v).sub = w.sub ∧ (w.reach sid v).nsub = w.nsub ∧ (w.reach sid v).nstore = w.nstore ∧ (w.reach sid v).nper = w.nper ∧
    (∃ l, (w.reach sid v).log = w.log ++ l ∧ ∀ p, .ready p ∉ l) ∧ (∀ p, ((w.reach sid v).per p).store = (w.per p).store ∧ ((w.reach sid v).per p).unsubs = (w.per p).unsubs) ∧
    ∀ p i, ((w.reach sid v).per p).vals i = if (w.sub sid).tgt = .dep p i then some v else (w.per p).vals i := by
  unfold World.reach; split
  · next p i h =>
    have R := recv_per w p i v
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, by simp⟩, fun q => ⟨(R q 0).2.2.1, (R q 0).2.2.2.2.1⟩, fun q j => ?_⟩
    rw [(R q j).1, h]; simp only [Target.dep.injEq]
  · next f h => exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, fun _ => ⟨rfl, rfl⟩, fun q j => by rw [h]; simp⟩

theorem Change.frame (h : Change b m w w') (I : Inv w) : Frame b m w w' := by
  have ⟨L, V, S, Q⟩ := I
  have N : ∀ e, (∀ p, e ≠ .ready p) → ∀ p, .ready p ∈ (w.note e).log → .ready p ∈ w.log := by
    intro e he p h; simp only [World.note, List.mem_append, List.mem_singleton] at h; exact h.elim id fun h => absurd h.symm (he p)
  have O : ∀ e, (∀ p, e ≠ .ready p) → Frame b m w (w.note e) := fun e he =>
    frame_same S ⟨_, rfl⟩ (Nat.le_refl _) rfl (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun p _ _ => ⟨rfl, N e he p⟩
  cases h with
  | note e h => exact O e (by rintro p rfl; exact h)
  | callFn => exact O _ (by simp)
  | sync => exact O _ (by simp)
  | closing => exact O _ (by simp)
  | make k v hk =>
    refine frame_same S ⟨_, rfl⟩ (Nat.le_succ _) rfl (Nat.le_refl _) (fun s hs => ?_) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun p _ _ => ⟨rfl, fun h => by simpa [World.make] using h⟩
    have : (w.make k v).store s = w.store s := by simp only [World.make, upd]; exact ite_eq_right (Nat.ne_of_lt hs)
    rw [this]; exact ⟨rfl, rfl, .inl rfl⟩
  | publish s v hs ho =>
    obtain ⟨l, P0, P1, P2, P3, P4, P5, _, _, P6, _, es, P8, P9, _⟩ := published w s v
    refine frame_same S ⟨_, P8⟩ (by omega) P4 (by omega) (fun s' _ => ?_) (fun _ => by rw [P2]; exact ⟨rfl, rfl, fun _ => rfl⟩) (fun p _ => (P6 p).1) (fun p i => by rw [(P6 p).2.2.1]) fun p _ _ => ⟨(P6 p).2.2.2.1, fun h => ?_⟩
    · rw [P1]; simp only [upd]; split <;> simp_all
    · rw [P8] at h; have := P9 (.ready p); grind
  | clear hq => exact frame_same S ⟨[], by simp [World.clear]⟩ (Nat.le_refl _) rfl (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun p _ _ => ⟨rfl, id⟩
  | give sid hm hs ht =>
    refine frame_same S ⟨_, rfl⟩ (Nat.le_refl _) rfl (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) (fun x => ?_) (fun _ _ => rfl) (fun _ _ => rfl) fun p _ _ => ⟨rfl, fun h => by simpa [World.give] using h⟩
    simp only [World.give, upd]; split
    · next e => subst e; exact ⟨rfl, rfl, fun h => absurd h (Nat.not_lt.2 hm)⟩
    · exact ⟨rfl, rfl, fun _ => rfl⟩
  | openPer s hs hk hj =>
    have B := S.blank w.nper (Nat.le_refl _)
    refine frame_same S ⟨_, rfl⟩ (Nat.le_refl _) rfl (Nat.le_succ _) (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun p hp => ?_) (fun p i => ?_) fun p _ hp => ⟨?_, fun h => by simpa [World.openPer] using h⟩
    · simp only [World.openPer, upd]; rw [ite_eq_right (Nat.ne_of_lt hp)]
    · simp only [World.openPer, upd]; split <;> simp_all
    · simp only [World.openPer, upd]; rw [ite_eq_right (Nat.ne_of_lt hp)]
  | keep p sid hb' hp hr hs ht hv =>
    refine frame_same S ⟨[], by simp [World.keep]⟩ (Nat.le_refl _) rfl (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun q _ => ?_) (fun q i => ?_) fun q hq _ => ⟨?_, id⟩
    · simp only [World.keep, upd]; split <;> simp_all
    · simp only [World.keep, upd]; split <;> simp_all
    · simp only [World.keep, upd]; rw [ite_eq_right (by omega)]
  | ready p hb' hp hr hl ha =>
    refine frame_same S ⟨_, rfl⟩ (Nat.le_refl _) rfl (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun q _ => ?_) (fun q i => ?_) fun q hq _ => ⟨?_, fun h => ?_⟩
    · simp only [World.ready, upd]; split <;> simp_all
    · simp only [World.ready, upd]; split <;> simp_all
    · simp only [World.ready, upd]; rw [ite_eq_right (by omega)]
    · simp only [World.ready, List.mem_append, List.mem_singleton, Ev.ready.injEq] at h; rcases h with h | h; exact h; omega
  | over p hc hl =>
    refine frame_same S ⟨_, rfl⟩ (Nat.le_refl _) rfl (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun q _ => ?_) (fun q i => ?_) fun q hq _ => ⟨?_, fun h => by simpa [World.over] using h⟩ <;>
      simp only [World.over, upd] <;> split <;> simp_all
  | halt s f hf =>
    refine frame_same S ⟨_, rfl⟩ (Nat.le_refl _) rfl (Nat.le_refl _) (fun s' _ => ?_) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun q _ => rfl) (fun q i => rfl) fun q hq _ => ⟨rfl, fun h => by simpa [World.halt] using h⟩
    simp only [World.halt, upd]; split <;> simp_all
  | setCleanup p c hp hk =>
    refine frame_same S ⟨[], by simp [World.setCleanup]⟩ (Nat.le_refl _) rfl (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun q _ => ?_) (fun q i => ?_) fun q hq _ => ⟨?_, id⟩ <;>
      simp only [World.setCleanup, upd] <;> split <;> simp_all
  | leave sid hs h =>
    rcases leave_eq w sid with ⟨e, _⟩ | ⟨_, hl, T, U, P, N1, N2, N3, _⟩
    · rw [e]; exact .refl _ _ _
    · refine ⟨⟨_, hl⟩, by omega, by omega, by omega, fun s _ => by rw [T]; split <;> rfl, fun _ _ => by rw [U]; exact ⟨rfl, rfl⟩, fun _ _ _ => by rw [U], fun _ _ => by rw [P], fun p i h => by rw [P]; exact h,
        fun p _ _ => ⟨by rw [P], fun h => by rw [hl] at h; simpa using h⟩, fun p _ x h i _ => by omega, fun x hx h' => ?_, fun s x l h' => ?_⟩
      · rw [T]; split
        · exact fun h => h' (List.mem_filter.1 h).1
        · exact h'
      · have hne : x ≠ sid := by
          rintro rfl
          rcases h with h | ⟨p, i, h1, h2⟩
          · rw [h'.out] at h; cases h
          · exact (h'.dep p i h1).2 (S.closing p h2)
        refine ⟨if s = (w.sub sid).store then l.filter (· ≠ sid) else l, ?_, fun _ h => by rw [T]; split <;> exact h, fun _ p i _ h => by rw [P]; exact h, fun h y hy p i h1 => ?_⟩
        · rw [T]; split
          · simp [h'.subs, hne]
          · exact h'.subs
        · rw [U] at h1; rw [P]; refine h y ?_ p i h1; split at hy
          · exact (List.mem_filter.1 hy).1
          · exact hy
  | take sid v hq =>
    obtain ⟨R1, R2, R3, R4, R5, ⟨l0, R6, R7⟩, R8, R9⟩ := reach_facts w.pop sid v
    have hs : sid < w.nsub := (Q.queue _ (List.mem_iff_getElem?.2 ⟨_, hq⟩)).1
    refine ⟨⟨_, R6⟩, Nat.le_of_eq R4.symm, Nat.le_of_eq R3.symm, Nat.le_of_eq R5.symm, fun s _ => by rw [R1]; rfl, fun _ _ => by rw [R2]; exact ⟨rfl, rfl⟩, fun _ _ _ => by rw [R2]; rfl, fun p _ => (R8 p).1, fun p i h => ?_,
      fun p _ _ => ⟨(R8 p).2, fun h => ?_⟩, fun p _ x h i _ => ?_, fun x _ h' => by rw [R1]; exact h', fun s x l h' => ?_⟩
    · rw [R9]; split; simp; exact h
    · rw [R6] at h; exact (List.mem_append.1 h).elim id fun h => absurd h (R7 p)
    · rw [R3] at h; exact h
    · have hx := (S.subLt s x (by rw [h'.subs]; simp)).1
      refine ⟨l, by rw [R1]; exact h'.subs, fun _ h => by rw [R1]; exact h, fun h p i h1 h2 => ?_, fun h y hy p i h1 => ?_⟩
      · rw [R9]; split
        · next h3 =>
          have := S.uniq x sid hx hs p i h1 h3; subst this
          exact absurd rfl ((Q.unheard (fun h' => h (by rw [R6]; exact messy_mono h')) x hx p i h1 h2).1 _ (List.mem_iff_getElem?.2 ⟨_, hq⟩))
        · exact h2
      · rw [R9]; split
        · simp
        · rw [R2] at h1; exact h y hy p i h1
  | join s t hs he ht =>
    have M := join_mem w s t
    obtain ⟨es, h1, _⟩ := join_log w s t
    have T : ∀ s', ((w.join s t).store s').subs = (if s' = s then (w.store s).subs ++ [w.nsub] else (w.store s').subs) ∧ ((w.join s t).store s').stop = (w.store s').stop ∧ ((w.join s t).store s').kind = (w.store s').kind := by
      intro s'; simp only [World.join, upd]; grind
    have U : ∀ x, x < w.nsub → (w.join s t).sub x = w.sub x := by intro x h; simp only [World.join, upd]; exact ite_eq_right (Nat.ne_of_lt h)
    refine ⟨⟨_, by rw [h1, List.append_assoc]⟩, Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, fun s' _ => (T s').2.2, fun x h => by rw [U x h]; exact ⟨rfl, rfl⟩, fun x h _ => by rw [U x h], fun _ _ => rfl, fun _ _ h => h,
      fun p _ _ => ⟨rfl, fun h => by simpa using (M _ (by simp)).1 h⟩, fun p hp x h i h2 => ?_, fun x hx h' => ?_, fun s' x l h' => ?_⟩
    · rcases Nat.lt_or_ge x w.nsub with h3 | h3
      · exact h3
      · have : x = w.nsub := Nat.le_antisymm (Nat.le_of_lt_succ h) h3
        subst this; have : t = .dep p i := by simpa [World.join, upd] using h2
        have := (ht p i this).1; omega
    · rw [(T _).1]; split
      · next e => rw [e] at h'; simp; exact ⟨h', Nat.ne_of_lt hx⟩
      · exact h'
    · have hx := (S.subLt s' x (by rw [h'.subs]; simp)).1
      have hne : s' ≠ s := by rintro rfl; rw [h'.subs] at he; cases he
      refine ⟨l, by rw [(T s').1, ite_eq_right hne]; exact h'.subs, fun _ h => by rw [(T s').2.1]; exact h, fun _ p i _ h => h, fun h y hy p i h1 => ?_⟩
      rw [U y (S.subLt s' y (by rw [h'.subs]; simp [hy])).1] at h1; exact h y hy p i h1
  | enter s t hs he ht =>
    have M := join_mem w s t
    obtain ⟨es, h1, _⟩ := join_log w s t
    have T : ∀ s', ((w.join s t).store s').subs = (if s' = s then (w.store s).subs ++ [w.nsub] else (w.store s').subs) ∧ ((w.join s t).store s').stop = (w.store s').stop ∧ ((w.join s t).store s').kind = (w.store s').kind := by
      intro s'; simp only [World.join, upd]; grind
    have U : ∀ x, x < w.nsub → (w.join s t).sub x = w.sub x := by intro x h; simp only [World.join, upd]; exact ite_eq_right (Nat.ne_of_lt h)
    have Un : (w.join s t).sub w.nsub = ⟨s, t, false⟩ := by simp [World.join, upd]
    obtain ⟨R1, R2, R3, R4, R5, ⟨l0, R6, R7⟩, R8, R9⟩ := reach_facts (w.join s t) w.nsub (w.store s).value
    rw [Un] at R9; dsimp only at R9
    refine ⟨⟨es ++ [.join s w.nsub t] ++ l0, by rw [R6, h1]; simp⟩, by rw [R4]; exact Nat.le_refl _, by rw [R3]; exact Nat.le_succ _, by rw [R5]; exact Nat.le_refl _, fun s' _ => by rw [R1]; exact (T s').2.2,
      fun x h => by rw [R2, U x h]; exact ⟨rfl, rfl⟩, fun x h _ => by rw [R2, U x h], fun p _ => (R8 p).1, fun p i h => by rw [R9]; split; simp; exact h,
      fun p _ _ => ⟨(R8 p).2, fun h => ?_⟩, fun p hp x h i h2 => ?_, fun x hx h' => ?_, fun s' x l h' => ?_⟩
    · rw [R6] at h; rcases List.mem_append.1 h with h | h
      · simpa using (M _ (by simp)).1 h
      · exact absurd h (R7 p)
    · rw [R3] at h; rw [R2] at h2
      rcases Nat.lt_or_ge x w.nsub with h3 | h3
      · exact h3
      · have : x = w.nsub := Nat.le_antisymm (Nat.le_of_lt_succ h) h3
        subst this; rw [Un] at h2
        have := (ht p i h2).1; omega
    · rw [R1, (T _).1]; split
      · next e => rw [e] at h'; simp; exact ⟨h', Nat.ne_of_lt hx⟩
      · exact h'
    · have hx := (S.subLt s' x (by rw [h'.subs]; simp)).1
      refine ⟨if s' = s then l ++ [w.nsub] else l, ?_, fun _ h => by rw [R1, (T s').2.1]; exact h, fun _ p i h2 h => ?_, fun h y hy p i h1 => ?_⟩
      · rw [R1, (T s').1]; split
        · next e => subst e; rw [h'.subs]; rfl
        · exact h'.subs
      · rw [R9]; split
        · next e => exact absurd h2 ((ht p i e).2.2.2.2 x hx)
        · exact h
      · rw [R9]; split
        · simp
        · next hn =>
          have hy : y ∈ l := by
            split at hy
            · rcases List.mem_append.1 hy with hy | hy
              · exact hy
              · simp at hy; subst hy; rw [R2, Un] at h1; exact absurd h1 hn
            · exact hy
          rw [R2, U y (S.subLt s' y (by rw [h'.subs]; simp [hy])).1] at h1; exact h y hy p i h1
  | begin s f sid l hm' hl hu ho hs hf =>
    obtain ⟨es, h1, h2⟩ := begin_log w s f
    have T : ∀ s', ((w.begin s f).store s').subs = (w.store s').subs ∧ ((w.begin s f).store s').stop = (if s' = s then some f else (w.store s').stop) ∧ ((w.begin s f).store s').kind = (w.store s').kind := by
      intro s'; simp only [World.begin, upd]; grind
    obtain ⟨R1, R2, R3, R4, R5, ⟨l0, R6, R7⟩, R8, R9⟩ := reach_facts (w.begin s f) sid (w.store s).value
    obtain ⟨hx, hxs⟩ := S.subLt s sid (by rw [hl]; simp)
    have hes : ∀ p, .ready p ∉ es := by intro p; rcases h2 with ⟨q, _, rfl⟩ | ⟨_, rfl⟩ <;> simp
    refine ⟨⟨es ++ l0, by rw [R6, h1]; simp⟩, by rw [R4]; exact Nat.le_refl _, by rw [R3]; exact Nat.le_refl _, by rw [R5]; exact Nat.le_refl _, fun s' _ => by rw [R1]; exact (T s').2.2,
      fun x h => by rw [R2]; exact ⟨rfl, rfl⟩, fun x h _ => by rw [R2]; rfl, fun p _ => (R8 p).1, fun p i h => by rw [R9]; split; simp; exact h,
      fun p _ _ => ⟨(R8 p).2, fun h => ?_⟩, fun p hp x h i h2 => by rw [R3] at h; exact h, fun x hx h' => by rw [R1, (T _).1]; exact h', fun s' x l' h' => ?_⟩
    · rw [R6, h1] at h; simp only [List.mem_append] at h; rcases h with (h | h) | h
      · exact h
      · exact absurd h (hes p)
      · exact absurd h (R7 p)
    · have hx' := S.subLt s' x (by rw [h'.subs]; simp)
      have hne : s' ≠ s := by rintro rfl; rw [h'.subs] at hl; cases hl; have := h'.lt; omega
      refine ⟨l', by rw [R1, (T s').1]; exact h'.subs, fun _ h => by rw [R1, (T s').2.1, ite_eq_right hne]; exact h, fun _ p i h2 h => ?_, fun h y hy p i h1 => ?_⟩
      · rw [R9]; split
        · next e =>
          have := S.uniq x sid hx'.1 hx p i h2 e; subst this; exact absurd (hx'.2.symm.trans hxs) hne
        · exact h
      · rw [R9]; split
        · simp
        · rw [R2] at h1; exact h y hy p i h1

/-! ## Sequences of changes -/

/-- A sequence of changes. -/
inductive Steps (b m : Nat) : World → World → Prop where
  | refl (w : World) : Steps b m w w
  | tail {w w1 w2 : World} : Steps b m w w1 → Change b m w1 w2 → Steps b m w w2

theorem Steps.one (h : Change b m w w') : Steps b m w w' := .tail (.refl _) h

theorem Steps.trans {w1 w2 : World} (h : Steps b m w w1) (g : Steps b m w1 w2) : Steps b m w w2 := by
  induction g with
  | refl => exact h
  | tail _ c ih => exact .tail ih c

theorem Change.mono {b' m' : Nat} (hb : b' ≤ b) (hm : m' ≤ m) (h : Change b m w w') : Change b' m' w w' := by
  have ht : ∀ {s t}, TgtOk b w s t → TgtOk b' w s t := fun h p i e => ⟨Nat.le_trans hb (h p i e).1, (h p i e).2⟩
  cases h with
  | note e h => exact .note _ e h
  | callFn p f ds sg a h1 h2 h3 => exact .callFn _ p f ds sg a h1 h2 h3
  | sync p h1 h2 => exact .sync _ p h1 h2
  | closing p h1 h2 => exact .closing _ p h1 h2
  | make k v h => exact .make _ k v h
  | publish s v h1 h2 => exact .publish _ s v h1 h2
  | take sid v h => exact .take _ sid v h
  | clear h => exact .clear _ h
  | join s t h1 h2 h3 => exact .join _ s t h1 h2 (ht h3)
  | enter s t h1 h2 h3 => exact .enter _ s t h1 h2 (ht h3)
  | begin s f sid l h1 h2 h3 h4 h5 h6 => exact .begin _ s f sid l (Nat.le_trans hm h1) h2 h3 h4 h5 h6
  | give sid h1 h2 h3 => exact .give _ sid (Nat.le_trans hm h1) h2 h3
  | leave sid h1 h2 => exact .leave _ sid h1 h2
  | openPer s h1 h2 h3 => exact .openPer _ s h1 h2 h3
  | keep p sid h1 h2 h3 h4 h5 h6 => exact .keep _ p sid (Nat.le_trans hb h1) h2 h3 h4 h5 h6
  | ready p h1 h2 h3 h4 h5 => exact .ready _ p (Nat.le_trans hb h1) h2 h3 h4 h5
  | over p h1 h2 => exact .over _ p h1 h2
  | halt s f h => exact .halt _ s f h
  | setCleanup p c h1 h2 => exact .setCleanup _ p c h1 h2

theorem Steps.mono {b' m' : Nat} (hb : b' ≤ b) (hm : m' ≤ m) (h : Steps b m w w') : Steps b' m' w w' := by
  induction h with
  | refl => exact .refl _
  | tail _ c ih => exact .tail ih (c.mono hb hm)

theorem Steps.inv (h : Steps b m w w') (I : Inv w) : Inv w' := by
  induction h with
  | refl => exact I
  | tail _ c ih => exact c.inv ih

theorem Steps.frame (h : Steps b m w w') (I : Inv w) : Frame b m w w' := by
  induction h with
  | refl => exact .refl _ _ _
  | tail g c ih => exact ih.trans I.shape (c.frame (g.inv I))

end Pkg20StdlibReactivity10
end SvelteStdlib
