/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: every change of the machine keeps the invariant (`Change.inv`).
-/
import SvelteStdlib.Pkg20StdlibReactivity10Inv

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {b m : Nat} {w w' : World}

theorem missed_mono {l l' : List Ev} {s p i : Nat} (h : Missed l s p i) : Missed (l ++ l') s p i := by
  obtain ⟨a, v, c, x, rfl, h2⟩ := h; exact ⟨a, v, c ++ l', x, by simp, h2⟩

theorem messy_mono {l l' : List Ev} (h : Messy l) : Messy (l ++ l') := by
  obtain ⟨s, h⟩ := h; exact ⟨s, h.imp (List.mem_append_left _) (List.mem_append_left _)⟩

/-- The events that the state does not depend on. -/
def Neutral : Ev → Prop
  | .call _ _ _ | .ret _ _ | .threw _ | .sync _ => True
  | _ => False

theorem Inv.note (I : Inv w) {e : Ev} (hn : Neutral e) (ha : Allowed w.log e) : Inv (w.note e) := by
  obtain ⟨L, V, S, Q⟩ := I
  have M : ∀ x, ¬ Neutral x → (x ∈ (w.note e).log ↔ x ∈ w.log) := by
    intro x hx; simp only [World.note, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id fun h => absurd (h ▸ hn) hx, .inl⟩
  have A : Neutral e → (∀ p i, lastRecv (w.log ++ [e]) p i = lastRecv w.log p i) ∧ (∀ p i, pendingAt (w.log ++ [e]) p i = pendingAt w.log p i) ∧
      (∀ s, subsAt (w.log ++ [e]) s = subsAt w.log s) ∧ (∀ s, valueAt (w.log ++ [e]) s = valueAt w.log s) := by
    intro h
    refine ⟨fun p i => ?_, fun p i => ?_, fun s => ?_, fun s => ?_⟩ <;> simp only [lastRecv_snoc, pendingAt_snoc, subsAt_snoc, valueAt_snoc] <;> cases e <;> simp_all [Neutral]
  obtain ⟨A1, A2, A3, A4⟩ := A hn
  have hM : ¬ Messy (w.note e).log → ¬ Messy w.log := fun h h' => h (messy_mono h')
  refine ⟨L.snoc ha, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨S.subLt, S.subOld, S.subStore, S.out, S.dep, S.uniq, S.unsubs, ?_, ?_, ?_, ?_, ?_, ?_, S.blank, S.auto⟩,
    ⟨Q.idx, ?_, Q.pend, fun h => Q.unheard (hM h), fun h sid h1 p i x h2 h3 h4 h5 => Q.current (hM h) sid h1 p i x h2 h3 h4 fun h => h5 (missed_mono h), ?_⟩⟩
  · intro s; exact (V.subs s).trans (A3 s).symm
  · intro s; exact (V.value s).trans (A4 s).symm
  · intro p i; exact (V.vals p i).trans (A1 p i).symm
  · intro p i; exact (V.pend p i).trans (A2 p i).symm
  · intro p; rw [M _ (by simp [Neutral]), M _ (by simp [Neutral])]; exact V.started p
  · intro s k v h; exact V.made s k v ((M _ (by simp [Neutral])).1 h)
  · intro s h; obtain ⟨v, h⟩ := V.made' s h; exact ⟨v, (M _ (by simp [Neutral])).2 h⟩
  · intro s p n h; exact V.opened s p n ((M _ (by simp [Neutral])).1 h)
  · intro p h; obtain ⟨h1, h2⟩ := V.opened' p h; exact ⟨(M _ (by simp [Neutral])).2 h1, h2⟩
  · intro s sid t h; exact V.join s sid t ((M _ (by simp [Neutral])).1 h)
  · intro s h; exact (M _ (by simp [Neutral])).2 (V.join' s h)
  · intro p h; exact S.ready p ((M _ (by simp [Neutral])).1 h)
  · intro p h; exact (M _ (by simp [Neutral])).2 (S.over p ((M _ (by simp [Neutral])).1 h))
  · intro p h; exact (M _ (by simp [Neutral])).2 (S.closing p ((M _ (by simp [Neutral])).1 h))
  · intro s p h; have := S.began s p ((M _ (by simp [Neutral])).1 h); exact ⟨(M _ (by simp [Neutral])).2 this.1, this.2⟩
  · intro s p h; exact (M _ (by simp [Neutral])).2 (S.stop s p h)
  · intro sid h p i h1 h2; exact S.held sid h p i h1 fun h => h2 ((M _ (by simp [Neutral])).2 h)
  · intro e h; obtain ⟨h1, b, h2⟩ := Q.queue e h; exact ⟨h1, b, (M _ (by simp [Neutral])).2 h2⟩
  · intro h p s h1 h2; exact Q.tidy (hM h) p s ((M _ (by simp [Neutral])).1 h1) fun h => h2 ((M _ (by simp [Neutral])).2 h)

/-! ### The log and the state -/

theorem deps_congr {q : Nat} (h : (w'.per q).store = (w.per q).store) (hk : ∀ s, (w'.store s).kind = (w.store s).kind) : w'.deps q = w.deps q := by
  simp only [World.deps, h, hk]

theorem view_make (V : View w) (S : Shape w) (k : Kind) (v : Value) : View (w.make k v) := by
  have D : ∀ p, p < w.nper → (w.make k v).deps p = w.deps p := by
    intro p hp; have := (V.opened' p hp).2.1; simp only [World.deps, World.make, upd]; grind [upd]
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; have := S.subOld s; have := V1 s; simp only [World.make, upd, subsAt_snoc]; grind [upd]
  · intro s; have := V2 s; simp only [World.make, upd, valueAt_snoc]; grind [upd]
  · intro p i; simp only [World.make, lastRecv_snoc, V3]
  · intro p i; simp only [World.make, pendingAt_snoc, V4]
  · intro p; simp only [World.make]; grind [upd]
  · simp only [World.make, upd]; grind [upd]
  · intro s hs
    by_cases e : s = w.nstore
    · subst e; exact ⟨v, by simp [World.make, upd]⟩
    · obtain ⟨x, h⟩ := V7 s (by simp only [World.make] at hs; omega); exact ⟨x, by simp [World.make, upd, e, h]⟩
  · intro s p n h; simp only [World.make] at h; have := V8 s p n (by grind); rw [D p this.1]; exact this
  · intro p h; have := V9 p h; rw [D p h]; simp only [World.make, upd]; grind [upd]
  · simp only [World.make]; grind [upd]
  · simp only [World.make]; grind [upd]

theorem recv_per (w : World) (p i : Nat) (v : Value) (q j : Nat) : ((w.recv p i v).per q).vals j = (if p = q ∧ i = j then some v else (w.per q).vals j) ∧
    ((w.recv p i v).per q).pending j = (if p = q ∧ i = j then false else (w.per q).pending j) ∧ ((w.recv p i v).per q).store = (w.per q).store ∧
    ((w.recv p i v).per q).started = (w.per q).started ∧ ((w.recv p i v).per q).unsubs = (w.per q).unsubs ∧ ((w.recv p i v).per q).cleanup = (w.per q).cleanup := by
  by_cases e : q = p
  · subst e; by_cases e' : j = i
    · subst e'; simp [World.recv, upd]
    · simp [World.recv, upd, e', Ne.symm e']
  · simp [World.recv, upd, e, Ne.symm e]

theorem view_recv (V : View w) (p i : Nat) (v : Value) : View (w.recv p i v) := by
  have D : ∀ q, (w.recv p i v).deps q = w.deps q := by
    intro q; simp only [World.deps, World.recv, upd]; grind [upd]
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; simp only [World.recv, subsAt_snoc, V1]
  · intro s; simp only [World.recv, valueAt_snoc, V2]
  · intro q j; rw [(recv_per w p i v q j).1, V3 q j]; simp only [World.recv, lastRecv_snoc]
  · intro q j; rw [(recv_per w p i v q j).2.1, V4 q j]; simp only [World.recv, pendingAt_snoc]
  · intro q; have := V5 q; simp only [World.recv, upd]; grind [upd]
  · simp only [World.recv]; grind [upd]
  · intro s hs; obtain ⟨x, h⟩ := V7 s hs; exact ⟨x, List.mem_append_left _ h⟩
  · intro s q n h; rw [D]; simp only [World.recv, upd] at h ⊢; have := V8 s q n; grind [upd]
  · intro q h; rw [D]; have := V9 q h; simp only [World.recv, upd]; grind [upd]
  · simp only [World.recv]; grind [upd]
  · simp only [World.recv]; grind [upd]

theorem view_reach (V : View w) (sid : Nat) (v : Value) : View (w.reach sid v) := by
  unfold World.reach; split
  · exact view_recv V _ _ _
  · exact V

/-- `join`, with the event `again` or not. -/
theorem view_join (V : View w) {s : Nat} (t : Target) (hs : s < w.nstore) : View (w.join s t) := by
  have D : ∀ q, (w.join s t).deps q = w.deps q := by
    intro q; simp only [World.deps, World.join, upd]; grind [upd]
  have A : ∀ es, es = [] ∨ es = [Ev.again s] → (∀ p i, lastRecv (w.log ++ es) p i = lastRecv w.log p i) ∧ (∀ p i, pendingAt (w.log ++ es) p i = pendingAt w.log p i) ∧
      (∀ s, subsAt (w.log ++ es) s = subsAt w.log s) ∧ (∀ s, valueAt (w.log ++ es) s = valueAt w.log s) := by
    rintro es (rfl | rfl)
    · simp
    · exact ⟨fun p i => by rw [lastRecv_snoc], fun p i => by rw [pendingAt_snoc], fun s => by rw [subsAt_snoc], fun s => by rw [valueAt_snoc]⟩
  generalize he : (if (w.store s).subs = [] ∧ (w.store s).stop ≠ none then [Ev.again s] else []) = es
  have he' : es = [] ∨ es = [Ev.again s] := by subst he; split <;> simp
  obtain ⟨A1, A2, A3, A4⟩ := A es he'
  have M : ∀ x, x ∈ (w.join s t).log ↔ x ∈ w.log ∨ (x = .again s ∧ es ≠ []) ∨ x = .join s w.nsub t := by
    intro x; simp only [World.join, he]; rcases he' with rfl | rfl <;> simp
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; have := V1 s'; simp only [World.join, upd, subsAt_snoc, he, A3]; grind [upd]
  · intro s'; have := V2 s'; simp only [World.join, upd, valueAt_snoc, he, A4]; grind [upd]
  · intro q j; have := V3 q j; simp only [World.join, lastRecv_snoc, he, A1]; exact this
  · intro q j; have := V4 q j; simp only [World.join, pendingAt_snoc, he, A2]; exact this
  · intro q; have := V5 q; rw [M, M]; simp only [World.join]; grind [upd]
  · intro s' k v h; rw [M] at h; have := V6 s' k v; simp only [World.join, upd]; grind [upd]
  · intro s' hs'; obtain ⟨x, h⟩ := V7 s' hs'; refine ⟨x, ?_⟩; rw [M]; simp only [World.join, upd]; grind [upd]
  · intro s' q n h; rw [D]; rw [M] at h; have := V8 s' q n; simp only [World.join]; grind [upd]
  · intro q h; rw [D, M]; have := V9 q h; simp only [World.join, upd]; grind [upd]
  · intro s' sid t' h; rw [M] at h; have := V10 s' sid t'; simp only [World.join, upd]; grind [upd]
  · intro sid h; rw [M]; simp only [World.join, upd] at h ⊢; have := V11 sid; grind [upd]

theorem view_begin (V : View w) (s : Nat) (f : Stop) : View (w.begin s f) := by
  have D : ∀ q, (w.begin s f).deps q = w.deps q := by
    intro q; simp only [World.deps, World.begin, upd]; grind [upd]
  have A : ∀ es, es = [] ∨ (∃ p, es = [Ev.began s p]) → (∀ p i, lastRecv (w.log ++ es) p i = lastRecv w.log p i) ∧ (∀ p i, pendingAt (w.log ++ es) p i = pendingAt w.log p i) ∧
      (∀ s, subsAt (w.log ++ es) s = subsAt w.log s) ∧ (∀ s, valueAt (w.log ++ es) s = valueAt w.log s) ∧ ∀ x, x ∈ w.log ++ es ↔ x ∈ w.log ∨ ∃ p, x = .began s p ∧ es = [.began s p] := by
    rintro es (rfl | ⟨p, rfl⟩)
    · simp
    · exact ⟨fun p i => by rw [lastRecv_snoc], fun p i => by rw [pendingAt_snoc], fun s => by rw [subsAt_snoc], fun s => by rw [valueAt_snoc], by grind⟩
  generalize he : (match f with | .period p => [Ev.began s p] | _ => []) = es
  have he' : es = [] ∨ ∃ p, es = [Ev.began s p] := by subst he; split <;> simp
  obtain ⟨A1, A2, A3, A4, M⟩ := A es he'
  have hl : (w.begin s f).log = w.log ++ es := by subst he; rfl
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; have := V1 s'; rw [hl, A3]; simp only [World.begin, upd]; grind [upd]
  · intro s'; have := V2 s'; rw [hl, A4]; simp only [World.begin, upd]; grind [upd]
  · intro q j; rw [hl, A1]; exact V3 q j
  · intro q j; rw [hl, A2]; exact V4 q j
  · intro q; have := V5 q; rw [hl, M, M]; simp only [World.begin]; grind [upd]
  · intro s' k v h; rw [hl, M] at h; have := V6 s' k v; simp only [World.begin, upd]; grind [upd]
  · intro s' hs'; obtain ⟨x, h⟩ := V7 s' hs'; refine ⟨x, ?_⟩; rw [hl, M]; simp only [World.begin, upd]; grind [upd]
  · intro s' q n h; rw [D]; rw [hl, M] at h; have := V8 s' q n; simp only [World.begin]; grind [upd]
  · intro q h; rw [D, hl, M]; have := V9 q h; simp only [World.begin, upd]; grind [upd]
  · intro s' sid t' h; rw [hl, M] at h; have := V10 s' sid t'; simp only [World.begin]; grind [upd]
  · intro sid h; rw [hl, M]; simp only [World.begin] at h ⊢; have := V11 sid; grind [upd]

/-- One event that changes neither subscribers nor values, and no period except started. -/
theorem view_halt (V : View w) (s : Nat) (f : Stop) : View (w.halt s f) := by
  have D : ∀ q, (w.halt s f).deps q = w.deps q := by
    intro q; simp only [World.deps, World.halt, upd]; grind [upd]
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; have := V1 s'; simp only [World.halt, upd, subsAt_snoc]; grind [upd]
  · intro s'; have := V2 s'; simp only [World.halt, upd, valueAt_snoc]; grind [upd]
  · intro q j; simp only [World.halt, lastRecv_snoc]; exact V3 q j
  · intro q j; simp only [World.halt, pendingAt_snoc]; exact V4 q j
  · intro q; have := V5 q; simp only [World.halt]; grind [upd]
  · intro s' k v h; have := V6 s' k v; simp only [World.halt, upd] at h ⊢; grind [upd]
  · intro s' hs'; obtain ⟨x, h⟩ := V7 s' hs'; refine ⟨x, ?_⟩; simp only [World.halt, upd]; grind [upd]
  · intro s' q n h; rw [D]; have := V8 s' q n; simp only [World.halt] at h ⊢; grind [upd]
  · intro q h; rw [D]; have := V9 q h; simp only [World.halt, upd]; grind [upd]
  · intro s' sid t' h; have := V10 s' sid t'; simp only [World.halt] at h ⊢; grind [upd]
  · intro sid h; have := V11 sid h; simp only [World.halt]; grind [upd]

theorem view_leave (V : View w) (sid : Nat) : View (w.leave sid) := by
  unfold World.leave; dsimp only; split
  case isFalse => exact V
  case isTrue hm =>
  generalize (w.sub sid).store = s at hm ⊢
  generalize hw : ({ w with store := upd w.store s { w.store s with subs := (w.store s).subs.filter (· ≠ sid) }, log := w.log ++ [.leave s sid] } : World) = w2
  have D : ∀ q, w2.deps q = w.deps q := by
    intro q; subst hw; simp only [World.deps, upd]; grind [upd]
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; have := V1 s'; subst hw; simp only [upd, subsAt_snoc]; grind [upd]
  · intro s'; have := V2 s'; subst hw; simp only [upd, valueAt_snoc]; grind [upd]
  · intro q j; subst hw; simp only [lastRecv_snoc]; exact V3 q j
  · intro q j; subst hw; simp only [pendingAt_snoc]; exact V4 q j
  · intro q; have := V5 q; subst hw; simp only; grind [upd]
  · intro s' k v h; have := V6 s' k v; subst hw; simp only [upd] at h ⊢; grind [upd]
  · intro s' hs'; subst hw; obtain ⟨x, h⟩ := V7 s' hs'; refine ⟨x, ?_⟩; simp only [upd]; grind [upd]
  · intro s' q n h; rw [D]; have := V8 s' q n; subst hw; simp only at h ⊢; grind [upd]
  · intro q h; rw [D]; have := V9 q; subst hw; simp only [upd] at h ⊢; grind [upd]
  · intro s' x t' h; have := V10 s' x t'; subst hw; simp only at h ⊢; grind [upd]
  · intro x h; have := V11 x; subst hw; simp only at h ⊢; grind [upd]

theorem view_openPer (V : View w) (S : Shape w) {s : Nat} (hs : s < w.nstore) (hk : ∃ deps single fn auto, (w.store s).kind = .derived deps single fn auto) : View (w.openPer s) := by
  obtain ⟨ds, sg, f, a, hk⟩ := hk
  have D : ∀ q, q < w.nper → (w.openPer s).deps q = w.deps q := by
    intro q; simp only [World.deps, World.openPer, upd]; grind [upd]
  have D' : (w.openPer s).deps w.nper = ds := by simp [World.deps, World.openPer, upd, hk]
  have hl : (w.openPer s).log = w.log ++ [.opened s w.nper ds.length] := by simp [World.openPer, hk]
  obtain ⟨B1, B2, B3, B4, B5⟩ := S.blank w.nper (Nat.le_refl _)
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; rw [hl, subsAt_snoc]; exact V1 s'
  · intro s'; rw [hl, valueAt_snoc]; exact V2 s'
  · intro q j; rw [hl, lastRecv_snoc]; have := V3 q j; simp only [World.openPer, upd]; grind [upd]
  · intro q j; rw [hl, pendingAt_snoc]; have := V4 q j; simp only [World.openPer, upd]; grind [upd]
  · intro q; rw [hl]; have := V5 q; simp only [World.openPer, upd]; grind [upd]
  · intro s' k v h; rw [hl] at h; have := V6 s' k v; simp only [World.openPer]; grind [upd]
  · intro s' hs'; obtain ⟨x, h⟩ := V7 s' hs'; exact ⟨x, by rw [hl]; exact List.mem_append_left _ h⟩
  · intro s' q n h; rw [hl] at h
    rcases List.mem_append.1 h with h | h
    · have := V8 s' q n h; rw [D q this.1]; simp only [World.openPer, upd]; grind [upd]
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; rw [D']; simp [World.openPer, upd]
  · intro q h
    by_cases e : q = w.nper
    · subst e; rw [hl, D']; simp only [World.openPer, upd, ite_true]; exact ⟨by simp, hs, ds, sg, f, a, hk⟩
    · have h : q < w.nper := by simp only [World.openPer] at h; omega
      rw [hl, D q h]; have := V9 q h; simp only [World.openPer, upd]; grind [upd]
  · intro s' x t' h; rw [hl] at h; have := V10 s' x t'; simp only [World.openPer]; grind [upd]
  · intro x h; rw [hl]; exact List.mem_append_left _ (V11 x h)

/-! ### Writes -/

/-- What step 6 of StoreSet does for the records `l`. -/
structure Marked (w w' : World) (l : List Nat) (v : Value) : Prop where
  store : w'.store = w.store
  sub : w'.sub = w.sub
  nstore : w'.nstore = w.nstore
  nsub : w'.nsub = w.nsub
  nper : w'.nper = w.nper
  idx : w'.idx = w.idx
  queue : w'.queue = w.queue ++ l.map (·, v)
  per : ∀ q, (w'.per q).store = (w.per q).store ∧ (w'.per q).started = (w.per q).started ∧ (w'.per q).vals = (w.per q).vals ∧ (w'.per q).unsubs = (w.per q).unsubs ∧ (w'.per q).cleanup = (w.per q).cleanup
  pend : ∀ q j, (w'.per q).pending j = true ↔ (w.per q).pending j = true ∨ ∃ sid, sid ∈ l ∧ (w.sub sid).tgt = .dep q j
  log : ∃ es, w'.log = w.log ++ es ∧ (∀ e, e ∈ es → ∃ q j, e = .pend q j) ∧ ∀ q j, .pend q j ∈ es ↔ ∃ sid, sid ∈ l ∧ (w.sub sid).tgt = .dep q j

theorem marked (l : List Nat) (v : Value) : ∀ w : World, Marked w (l.foldl (fun w sid => w.mark sid v) w) l v := by
  induction l with
  | nil => intro w; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp, [], by simp, by simp, by simp⟩
  | cons x l ih =>
    intro w
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, es, h10, h11, h12⟩ := ih (w.mark x v)
    simp only [List.foldl]
    generalize List.foldl _ (w.mark x v) l = w2 at *
    cases ht : (w.sub x).tgt with
    | user f =>
      have e : w.mark x v = { w with queue := w.queue ++ [(x, v)] } := by unfold World.mark; rw [ht]
      rw [e] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h12
      exact ⟨h1, h2, h3, h4, h5, h6, by rw [h7]; simp, h8, by intro q j; rw [h9]; grind, es, h10, h11, by intro q j; rw [h12]; grind⟩
    | dep p i =>
      have e : w.mark x v = { w with per := upd w.per p { w.per p with pending := upd (w.per p).pending i true }, queue := w.queue ++ [(x, v)], log := w.log ++ [.pend p i] } := by
        unfold World.mark; rw [ht]
      rw [e] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h12
      refine ⟨h1, h2, h3, h4, h5, h6, by rw [h7]; simp, fun q => ?_, fun q j => ?_, .pend p i :: es, by rw [h10]; simp, fun e he => ?_, fun q j => ?_⟩
      · obtain ⟨g1, g2, g3, g4, g5⟩ := h8 q; rw [g1, g2, g3, g4, g5]; dsimp only; simp only [upd]; split <;> simp_all
      · rw [h9]
        by_cases e : q = p
        · subst e; by_cases e' : j = i
          · subst e'; simp [upd, ht]
          · simp [upd, e', ht, Ne.symm e']
        · simp [upd, e, ht, Ne.symm e]
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨p, i, rfl⟩
        · exact h11 e he
      · rw [List.mem_cons, h12]; grind

/-- What steps 2 to 6 of StoreSet do. -/
structure Published (w w' : World) (s : Nat) (v : Value) (l : List Nat) : Prop where
  live : l = if (w.store s).stop.isSome then (w.store s).subs else []
  store : w'.store = upd w.store s { w.store s with value := v }
  sub : w'.sub = w.sub
  nstore : w'.nstore = w.nstore
  nsub : w'.nsub = w.nsub
  nper : w'.nper = w.nper
  idx : w'.idx = w.idx
  queue : w'.queue = w.queue ++ l.map (·, v)
  per : ∀ q, (w'.per q).store = (w.per q).store ∧ (w'.per q).started = (w.per q).started ∧ (w'.per q).vals = (w.per q).vals ∧ (w'.per q).unsubs = (w.per q).unsubs ∧ (w'.per q).cleanup = (w.per q).cleanup
  pend : ∀ q j, (w'.per q).pending j = true ↔ (w.per q).pending j = true ∨ ∃ sid, sid ∈ l ∧ (w.sub sid).tgt = .dep q j
  log : ∃ es, w'.log = w.log ++ .wrote s v (w.store s).stop.isSome :: es ∧ (∀ e, e ∈ es → ∃ q j, e = .pend q j) ∧ ∀ q j, .pend q j ∈ es ↔ ∃ sid, sid ∈ l ∧ (w.sub sid).tgt = .dep q j

theorem published (w : World) (s : Nat) (v : Value) : ∃ l, Published w (w.publish s v) s v l := by
  unfold World.publish; dsimp only
  generalize hb : (w.store s).stop.isSome = b
  cases b with
  | false => exact ⟨[], by simp [hb], rfl, rfl, rfl, rfl, rfl, rfl, by simp, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp, [], by simp [hb], by simp, by simp⟩
  | true =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, es, h10, h11, h12⟩ := marked (w.store s).subs v { w with store := upd w.store s { w.store s with value := v }, log := w.log ++ [.wrote s v true] }
    exact ⟨(w.store s).subs, by simp [hb], h1, h2, h3, h4, h5, h6, h7, h8, h9, es, by rw [hb]; simpa using h10, h11, h12⟩

/-- The effect of `pend` events on what the log says. -/
theorem pends (l es : List Ev) (h : ∀ e, e ∈ es → ∃ q j, e = .pend q j) : (∀ p i, lastRecv (l ++ es) p i = lastRecv l p i) ∧ (∀ s, subsAt (l ++ es) s = subsAt l s) ∧ (∀ s, valueAt (l ++ es) s = valueAt l s) ∧
    ∀ p i, pendingAt (l ++ es) p i = true ↔ pendingAt l p i = true ∨ .pend p i ∈ es := by
  induction es generalizing l with
  | nil => simp
  | cons e es ih =>
    obtain ⟨q, j, rfl⟩ := h e List.mem_cons_self
    obtain ⟨h1, h2, h3, h4⟩ := ih (l ++ [.pend q j]) fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [List.append_assoc, List.singleton_append] at h1 h2 h3 h4
    refine ⟨fun p i => ?_, fun s => ?_, fun s => ?_, fun p i => ?_⟩
    · rw [h1, lastRecv_snoc]
    · rw [h2, subsAt_snoc]
    · rw [h3, valueAt_snoc]
    · rw [h4, pendingAt_snoc]; grind

theorem view_publish (V : View w) {s : Nat} (hs : s < w.nstore) (v : Value) : View (w.publish s v) := by
  obtain ⟨l, P⟩ := published w s v
  generalize w.publish s v = w2 at *
  have D : ∀ q, w2.deps q = w.deps q := by
    intro q; refine deps_congr (P.per q).1 fun s' => ?_; rw [P.store]; simp only [upd]; grind
  obtain ⟨_, P1, P2, P3, P4, P5, _, _, P6, P7, es, P8, N, P9⟩ := P
  have M : ∀ x, x ∈ w2.log ↔ x ∈ w.log ∨ x = .wrote s v (w.store s).stop.isSome ∨ x ∈ es := by rw [P8]; simp
  obtain ⟨A1, A2, A3, A4⟩ := pends (w.log ++ [.wrote s v (w.store s).stop.isSome]) es N
  have P8 : w2.log = w.log ++ [.wrote s v (w.store s).stop.isSome] ++ es := by rw [P8]; simp
  rw [← P8] at A1 A2 A3 A4
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; rw [A2, subsAt_snoc, P1]; have := V1 s'; simp only [upd]; grind
  · intro s'; rw [A3, valueAt_snoc, P1]; have := V2 s'; simp only [upd]; grind
  · intro q j; rw [A1, lastRecv_snoc, (P6 q).2.2.1]; exact V3 q j
  · intro q j
    have h1 := P7 q j; have h2 := A4 q j; rw [pendingAt_snoc] at h2; dsimp only at h2; have h3 := V4 q j
    rw [Bool.eq_iff_iff, h1, h2, h3, P9]
  · intro q; rw [(P6 q).2.1, V5, M, M]; grind
  · intro s' k x h; rw [M] at h; have := V6 s' k x; rw [P1, P3]; simp only [upd]; grind
  · intro s' hs'; rw [P3] at hs'; obtain ⟨x, h⟩ := V7 s' hs'; refine ⟨x, ?_⟩; rw [M, P1]; simp only [upd]; grind
  · intro s' q n h; rw [M] at h; rw [D, P5, (P6 q).1]; have := V8 s' q n; grind
  · intro q h; rw [P5] at h; rw [D, P3, P1, (P6 q).1, M]; have := V9 q h; simp only [upd]; grind
  · intro s' x t h; rw [M] at h; rw [P4, P2]; have := V10 s' x t; grind
  · intro x h; rw [P4] at h; rw [P2, M]; exact .inl (V11 x h)

/-! ### The other changes -/

theorem view_ready (V : View w) (S : Shape w) {p : Nat} (hr : .ready p ∉ w.log) : View (w.ready p) := by
  have D : ∀ q, (w.ready p).deps q = w.deps q := by
    intro q; refine deps_congr ?_ fun _ => rfl; simp only [World.ready, upd]; grind
  have ho : .over p ∉ w.log := fun h => hr (S.closing p (S.over p h))
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; simp only [World.ready, subsAt_snoc]; exact V1 s'
  · intro s'; simp only [World.ready, valueAt_snoc]; exact V2 s'
  · intro q j; have := V3 q j; simp only [World.ready, upd, lastRecv_snoc]; grind
  · intro q j; have := V4 q j; simp only [World.ready, upd, pendingAt_snoc]; grind
  · intro q; have := V5 q; simp only [World.ready, upd]; grind
  · intro s' k v h; have := V6 s' k v; simp only [World.ready] at h ⊢; grind
  · intro s' hs'; obtain ⟨x, h⟩ := V7 s' hs'; exact ⟨x, List.mem_append_left _ h⟩
  · intro s' q n h; rw [D]; have := V8 s' q n; simp only [World.ready, upd] at h ⊢; grind
  · intro q h; rw [D]; have := V9 q h; simp only [World.ready, upd]; grind
  · intro s' x t' h; have := V10 s' x t'; simp only [World.ready] at h ⊢; grind
  · intro x h; exact List.mem_append_left _ (V11 x h)

theorem view_over (V : View w) (p : Nat) : View (w.over p) := by
  have D : ∀ q, (w.over p).deps q = w.deps q := by
    intro q; refine deps_congr ?_ fun _ => rfl; simp only [World.over, upd]; grind
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; simp only [World.over, subsAt_snoc]; exact V1 s'
  · intro s'; simp only [World.over, valueAt_snoc]; exact V2 s'
  · intro q j; have := V3 q j; simp only [World.over, upd, lastRecv_snoc]; grind
  · intro q j; have := V4 q j; simp only [World.over, upd, pendingAt_snoc]; grind
  · intro q; have := V5 q; simp only [World.over, upd]; grind
  · intro s' k v h; have := V6 s' k v; simp only [World.over] at h ⊢; grind
  · intro s' hs'; obtain ⟨x, h⟩ := V7 s' hs'; exact ⟨x, List.mem_append_left _ h⟩
  · intro s' q n h; rw [D]; have := V8 s' q n; simp only [World.over, upd] at h ⊢; grind
  · intro q h; rw [D]; have := V9 q h; simp only [World.over, upd]; grind
  · intro s' x t' h; have := V10 s' x t'; simp only [World.over] at h ⊢; grind
  · intro x h; exact List.mem_append_left _ (V11 x h)

theorem view_closing (V : View w) (p : Nat) : View (w.note (.closing p)) := by
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; simp only [World.note, subsAt_snoc]; exact V1 s'
  · intro s'; simp only [World.note, valueAt_snoc]; exact V2 s'
  · intro q j; simp only [World.note, lastRecv_snoc]; exact V3 q j
  · intro q j; simp only [World.note, pendingAt_snoc]; exact V4 q j
  · intro q; have := V5 q; simp only [World.note]; grind
  · intro s' k v h; have := V6 s' k v; simp only [World.note] at h ⊢; grind
  · intro s' hs'; obtain ⟨x, h⟩ := V7 s' hs'; exact ⟨x, List.mem_append_left _ h⟩
  · intro s' q n h; have := V8 s' q n; simp only [World.note] at h ⊢; exact this (by grind)
  · intro q h; have := V9 q h; exact ⟨List.mem_append_left _ this.1, this.2⟩
  · intro s' x t' h; have := V10 s' x t'; simp only [World.note] at h ⊢; grind
  · intro x h; exact List.mem_append_left _ (V11 x h)

theorem view_give (V : View w) (sid : Nat) : View (w.give sid) := by
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s'; simp only [World.give, subsAt_snoc]; exact V1 s'
  · intro s'; simp only [World.give, valueAt_snoc]; exact V2 s'
  · intro q j; simp only [World.give, lastRecv_snoc]; exact V3 q j
  · intro q j; simp only [World.give, pendingAt_snoc]; exact V4 q j
  · intro q; have := V5 q; simp only [World.give]; grind
  · intro s' k v h; have := V6 s' k v; simp only [World.give] at h ⊢; grind
  · intro s' hs'; obtain ⟨x, h⟩ := V7 s' hs'; exact ⟨x, List.mem_append_left _ h⟩
  · intro s' q n h; have := V8 s' q n; simp only [World.give] at h ⊢; exact this (by grind)
  · intro q h; have := V9 q h; exact ⟨List.mem_append_left _ this.1, this.2⟩
  · intro s' x t' h; have := V10 s' x t'; simp only [World.give, upd] at h ⊢; grind
  · intro x h; have := V11 x h; simp only [World.give, upd] at h ⊢; grind

theorem view_keep (V : View w) (p sid : Nat) : View (w.keep p sid) := by
  have D : ∀ q, (w.keep p sid).deps q = w.deps q := by
    intro q; refine deps_congr ?_ fun _ => rfl; simp only [World.keep, upd]; grind
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨V1, V2, ?_, ?_, ?_, V6, V7, ?_, ?_, V10, V11⟩
  · intro q j; have := V3 q j; simp only [World.keep, upd]; grind
  · intro q j; have := V4 q j; simp only [World.keep, upd]; grind
  · intro q; have := V5 q; simp only [World.keep, upd]; grind
  · intro s' q n h; rw [D]; have := V8 s' q n h; simp only [World.keep, upd]; grind
  · intro q h; rw [D]; have := V9 q h; simp only [World.keep, upd]; grind

theorem view_setCleanup (V : View w) (p : Nat) (c : Option Value) : View (w.setCleanup p c) := by
  have D : ∀ q, (w.setCleanup p c).deps q = w.deps q := by
    intro q; refine deps_congr ?_ fun _ => rfl; simp only [World.setCleanup, upd]; grind
  obtain ⟨V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11⟩ := V
  refine ⟨V1, V2, ?_, ?_, ?_, V6, V7, ?_, ?_, V10, V11⟩
  · intro q j; have := V3 q j; simp only [World.setCleanup, upd]; grind
  · intro q j; have := V4 q j; simp only [World.setCleanup, upd]; grind
  · intro q; have := V5 q; simp only [World.setCleanup, upd]; grind
  · intro s' q n h; rw [D]; have := V8 s' q n h; simp only [World.setCleanup, upd]; grind
  · intro q h; rw [D]; have := V9 q h; simp only [World.setCleanup, upd]; grind

end Pkg20StdlibReactivity10
end SvelteStdlib
