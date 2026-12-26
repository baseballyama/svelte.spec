/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: every change of the machine keeps what `Queue` says about the store notification queue and the values
  that the dependencies delivered; with that, `Change.inv`.
-/
import SvelteStdlib.Pkg20StdlibReactivity10Shape

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {b m : Nat} {w w' : World}

theorem lastFor_append (sid : Nat) (q : List (Nat × Value)) (l : List Nat) (v x : Value) :
    lastFor sid (q ++ l.map (·, v)) x = if sid ∈ l then v else lastFor sid q x := by
  simp only [lastFor, List.foldl_append]
  generalize List.foldl _ x q = y
  induction l generalizing y with
  | nil => simp
  | cons a l ih => simp only [List.map, List.foldl]; rw [ih]; grind

theorem lastFor_none {sid : Nat} {q : List (Nat × Value)} (h : ∀ e, e ∈ q → e.1 ≠ sid) (x : Value) : lastFor sid q x = x := by
  induction q generalizing x with
  | nil => rfl
  | cons a q ih =>
    simp only [lastFor, List.foldl]
    rw [ite_eq_right (h a List.mem_cons_self)]; exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) x

theorem mem_of_lastRecv {l : List Ev} {p i : Nat} {x : Value} (h : lastRecv l p i = some x) : .recv p i x ∈ l := by
  suffices ∀ (r a : List Ev), lastRecv a p i = some x ∨ True → lastRecv (a ++ r) p i = some x → .recv p i x ∈ r ∨ lastRecv a p i = some x by
    have := this l [] (.inr trivial) (by simpa using h)
    simpa [lastRecv] using this
  intro r
  induction r with
  | nil => intro a _ h; exact .inr (by simpa using h)
  | cons e r ih =>
    intro a _ h
    rcases ih (a ++ [e]) (.inr trivial) (by simpa using h) with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [lastRecv_snoc] at h; split at h
      · split at h
        · next q j v hq => cases h; obtain ⟨rfl, rfl⟩ := hq; exact .inl List.mem_cons_self
        · exact .inr h
      · exact .inr h

/-- Changes that do not touch the queue, and no value and no subscriber except those that leave. -/
theorem queue_frame (Q : Queue w) (S : Shape w) (hq : w'.queue = w.queue) (hi : w'.idx = w.idx) (hl : ∃ es, w'.log = w.log ++ es) (hn : w'.nsub = w.nsub)
    (hu : ∀ sid, (w'.sub sid).store = (w.sub sid).store ∧ (w'.sub sid).tgt = (w.sub sid).tgt) (hp : ∀ p i, (w'.per p).vals i = (w.per p).vals i ∧ (w'.per p).pending i = (w.per p).pending i)
    (hs : ∀ s, s < w.nstore → (w'.store s).value = (w.store s).value ∧ (∀ sid, sid ∈ (w'.store s).subs → sid ∈ (w.store s).subs) ∧ ((w'.store s).stop = (w.store s).stop ∨ (w'.store s).stop = none))
    (ht : ¬ Messy w'.log → ∀ p s, .began s p ∈ w'.log → .over p ∉ w'.log → (w'.store s).stop = some (.period p)) : Queue w' := by
  obtain ⟨es, hl⟩ := hl
  have hM : ¬ Messy w'.log → ¬ Messy w.log := fun h h' => h (by rw [hl]; exact messy_mono h')
  refine ⟨by rw [hq, hi]; exact Q.idx, fun e h => ?_, fun p i h => ?_, fun h sid h1 p i h2 h3 => ?_, fun h sid h1 p i x h2 h3 h4 h5 => ?_, ht⟩
  · rw [hq] at h; obtain ⟨h1, b, h2⟩ := Q.queue e h; rw [hn, (hu _).1, hl]; exact ⟨h1, b, List.mem_append_left _ h2⟩
  · rw [(hp p i).2] at h; rw [hq, hi, hn]; obtain ⟨e, h1, h2, h3⟩ := Q.pend p i h; exact ⟨e, h1, h2, by rw [(hu _).2]; exact h3⟩
  · rw [hn] at h1; rw [(hu _).2] at h2; rw [(hp p i).1] at h3; rw [hq, (hu _).1]
    obtain ⟨h4, h5⟩ := Q.unheard (hM h) sid h1 p i h2 h3
    refine ⟨h4, fun h6 => ?_⟩
    obtain ⟨_, a, b⟩ := hs _ (S.subStore sid h1)
    rcases b with b | b
    · rw [b]; exact h5 (a sid h6)
    · exact b
  · rw [hn] at h1; rw [(hu _).2] at h2; rw [(hu _).1] at h3 h5 ⊢; rw [(hp p i).1] at h4
    obtain ⟨a, b, _⟩ := hs _ (S.subStore sid h1)
    rw [hq, hi, a]; exact Q.current (hM h) sid h1 p i x h2 (b sid h3) h4 fun h => h5 (by rw [hl]; exact missed_mono h)

theorem queue_clear (Q : Queue w) (hq : w.queue[w.idx]? = none) : Queue w.clear := by
  have hd : w.queue.drop w.idx = [] := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hq)
  refine ⟨Nat.le_refl _, fun e h => (nomatch h), fun p i h => ?_, fun h sid h1 p i h2 h3 => ?_, fun h sid h1 p i x h2 h3 h4 h5 => ?_, Q.tidy⟩
  · obtain ⟨e, h1, _⟩ := Q.pend p i h; rw [hd] at h1; cases h1
  · exact ⟨fun e h => (nomatch h), (Q.unheard h sid h1 p i h2 h3).2⟩
  · have := Q.current h sid h1 p i x h2 h3 h4 h5; rw [hd] at this; exact this

theorem queue_publish (Q : Queue w) (V : View w) (S : Shape w) (s : Nat) (v : Value) : Queue (w.publish s v) := by
  obtain ⟨l, P⟩ := published w s v
  generalize w.publish s v = w2 at *
  obtain ⟨P0, P1, P2, P3, P4, P5, Pi, Pq, P6, P7, es, P8, P9, _⟩ := P
  have T : ∀ s', (w2.store s').subs = (w.store s').subs ∧ (w2.store s').stop = (w.store s').stop ∧ (w2.store s').value = if s' = s then v else (w.store s').value := by intro s'; rw [P1]; simp only [upd]; grind
  have M : ∀ x, (∀ p i, x ≠ .pend p i) → (x ∈ w2.log ↔ x ∈ w.log ∨ x = .wrote s v (w.store s).stop.isSome) := by intro x h1; rw [P8]; have := P9 x; grind
  have hl : ∀ x, x ∈ l → x < w.nsub ∧ (w.sub x).store = s ∧ x ∈ (w.store s).subs ∧ (w.store s).stop ≠ none := by
    intro x hx; rw [P0] at hx; split at hx
    · next h => have := S.subLt s x hx; exact ⟨this.1, this.2, hx, by intro h'; rw [h'] at h; cases h⟩
    · cases hx
  have hd : w2.queue.drop w2.idx = w.queue.drop w.idx ++ l.map (·, v) := by rw [Pq, Pi, List.drop_append_of_le_length Q.idx]
  have hM : ¬ Messy w2.log → ¬ Messy w.log := fun h h' => h (by rw [P8]; exact messy_mono h')
  refine ⟨by rw [Pq, Pi]; have := Q.idx; simp; omega, fun e h => ?_, fun p i h => ?_, fun h sid h1 p i h2 h3 => ?_, fun h sid h1 p i x h2 h3 h4 h5 => ?_, fun h p s' h1 h2 => ?_⟩
  · rw [Pq] at h; rw [P4, P2]
    rcases List.mem_append.1 h with h | h
    · obtain ⟨h1, b, h2⟩ := Q.queue e h; exact ⟨h1, b, (M _ (by simp)).2 (.inl h2)⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨(hl x hx).1, _, (M _ (by simp)).2 (.inr (by rw [(hl x hx).2.1]))⟩
  · rw [hd, P4, P2]
    rcases (P7 p i).1 h with h | ⟨x, hx, h⟩
    · obtain ⟨e, h1, h2⟩ := Q.pend p i h; exact ⟨e, List.mem_append_left _ h1, h2⟩
    · exact ⟨(x, v), List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩), (hl x hx).1, h⟩
  · rw [P4] at h1; rw [P2] at h2 ⊢; rw [(P6 p).2.2.1] at h3; rw [(T _).1, (T _).2.1]
    obtain ⟨h4, h5⟩ := Q.unheard (hM h) sid h1 p i h2 h3
    refine ⟨fun e he => ?_, h5⟩
    rw [Pq] at he
    rcases List.mem_append.1 he with he | he
    · exact h4 e he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      rintro rfl
      obtain ⟨_, g2, g3, g4⟩ := hl x hx; rw [g2] at h5; exact g4 (h5 g3)
  · rw [P4] at h1; rw [P2] at h2 h3 h5 ⊢; rw [(T _).1] at h3; rw [(P6 p).2.2.1] at h4; rw [(T _).2.2, hd, lastFor_append]
    have c := Q.current (hM h) sid h1 p i x h2 h3 h4 fun h => h5 (by rw [P8]; exact missed_mono h)
    by_cases e : (w.sub sid).store = s
    · rw [ite_eq_left e]; rw [e] at h3
      cases hb : (w.store s).stop.isSome with
      | true => rw [ite_eq_left (by rw [P0, hb]; exact h3)]
      | false =>
        refine absurd ⟨w.log, v, es, x, by rw [P8, hb, e], mem_of_lastRecv ?_⟩ h5
        rw [← V.vals]; exact h4
    · rw [ite_eq_right e, ite_eq_right fun h => e (hl _ h).2.1]; exact c
  · rw [(T _).2.1]; exact Q.tidy (hM h) p s' (by simpa using (M _ (by simp)).1 h1) fun h => h2 ((M _ (by simp)).2 (.inl h))

theorem queue_take (Q : Queue w) (S : Shape w) {sid : Nat} {v : Value} (hq : w.queue[w.idx]? = some (sid, v)) : Queue (w.pop.reach sid v) := by
  obtain ⟨hlt, hg⟩ := List.getElem?_eq_some_iff.1 hq
  have hd : w.queue.drop w.idx = (sid, v) :: w.queue.drop (w.idx + 1) := by rw [List.drop_eq_getElem_cons hlt, hg]
  have hs : sid < w.nsub := (Q.queue _ (List.mem_iff_getElem?.2 ⟨_, hq⟩)).1
  cases ht : (w.sub sid).tgt with
  | user f =>
    have e : w.pop.reach sid v = w.pop := by unfold World.reach; rw [show (w.pop.sub sid).tgt = _ from ht]
    rw [e]
    refine ⟨hlt, Q.queue, fun p i h => ?_, Q.unheard, fun h x h1 p i y h2 h3 h4 h5 => ?_, Q.tidy⟩
    · obtain ⟨e, h1, h2, h3⟩ := Q.pend p i h; rw [hd] at h1
      rcases List.mem_cons.1 h1 with rfl | h1
      · rw [ht] at h3; cases h3
      · exact ⟨e, h1, h2, h3⟩
    · have c := Q.current h x h1 p i y h2 h3 h4 h5
      rw [hd] at c; simp only [lastFor, List.foldl] at c
      rw [ite_eq_right] at c
      · exact c
      · rintro rfl; have h2 : (w.sub sid).tgt = _ := h2; rw [ht] at h2; cases h2
  | dep p i =>
    have e : w.pop.reach sid v = w.pop.recv p i v := by unfold World.reach; rw [show (w.pop.sub sid).tgt = _ from ht]
    rw [e]
    have R : ∀ q j, ((w.pop.recv p i v).per q).vals j = (if p = q ∧ i = j then some v else (w.per q).vals j) ∧ ((w.pop.recv p i v).per q).pending j = (if p = q ∧ i = j then false else (w.per q).pending j) :=
      fun q j => ⟨(recv_per w.pop p i v q j).1, (recv_per w.pop p i v q j).2.1⟩
    have L : (w.pop.recv p i v).log = w.log ++ [.recv p i v] := rfl
    have hM : ¬ Messy (w.pop.recv p i v).log → ¬ Messy w.log := fun h h' => h (by rw [L]; exact messy_mono h')
    refine ⟨hlt, fun e h => ?_, fun q j h => ?_, fun h x h1 q j h2 h3 => ?_, fun h x h1 q j y h2 h3 h4 h5 => ?_, fun h p s' h1 h2 => ?_⟩
    · obtain ⟨h1, b, h2⟩ := Q.queue e h; exact ⟨h1, b, List.mem_append_left _ h2⟩
    · rw [(R q j).2] at h
      split at h
      · cases h
      · next hne =>
        obtain ⟨e, h1, h2, h3⟩ := Q.pend q j h; rw [hd] at h1
        rcases List.mem_cons.1 h1 with rfl | h1
        · rw [ht] at h3; cases h3; exact absurd ⟨rfl, rfl⟩ hne
        · exact ⟨e, h1, h2, h3⟩
    · rw [(R q j).1] at h3; split at h3
      · cases h3
      · exact Q.unheard (hM h) x h1 q j h2 h3
    · rw [(R q j).1] at h4
      have hx : p = q ∧ i = j ↔ x = sid := by
        constructor
        · rintro ⟨rfl, rfl⟩; exact S.uniq x sid h1 hs p i h2 ht
        · rintro rfl; have h2 : (w.sub x).tgt = _ := h2; rw [ht] at h2; cases h2; exact ⟨rfl, rfl⟩
      have h5' : ¬ Missed w.log (w.sub x).store q j := fun h => h5 (by rw [L]; exact missed_mono h)
      show lastFor x (w.queue.drop (w.idx + 1)) y = (w.store (w.sub x).store).value
      have G : ∀ z, (w.per q).vals j = some z → lastFor x (w.queue.drop (w.idx + 1)) (if sid = x then v else z) = (w.store (w.sub x).store).value := by
        intro z hz; have c := Q.current (hM h) x h1 q j z h2 h3 hz h5'; rw [hd] at c; exact c
      split at h4
      · next hc =>
        cases h4; have hx := hx.1 hc; subst hx
        cases hz : (w.per q).vals j with
        | none => exact absurd rfl ((Q.unheard (hM h) x h1 q j h2 hz).1 (x, v) (by rw [← List.take_append_drop w.idx w.queue, hd]; simp))
        | some z => simpa using G z hz
      · next hc => have := G y h4; rwa [ite_eq_right fun e => hc (hx.2 e.symm)] at this
    · rw [L] at h1 h2; exact Q.tidy (hM h) p s' (by simpa using h1) fun h => h2 (List.mem_append_left _ h)

theorem messy_join {s : Nat} {t : Target} (h : ¬ Messy (w.join s t).log) : ¬ Messy w.log ∧ ((w.store s).subs = [] → (w.store s).stop = none) := by
  obtain ⟨es, h1, h2, h3⟩ := join_log w s t
  refine ⟨fun h' => h (by rw [h1, List.append_assoc]; exact messy_mono h'), fun h4 => ?_⟩
  cases h5 : (w.store s).stop with
  | none => rfl
  | some f => exact absurd ⟨s, .inl (by rw [h1, h3 h4 (by rw [h5]; simp)]; simp)⟩ h

theorem missed_join {s s' p i : Nat} {t : Target} (h : Missed w.log s' p i) : Missed (w.join s t).log s' p i := by
  obtain ⟨es, h1, _⟩ := join_log w s t
  rw [h1, List.append_assoc]; exact missed_mono h

/-- A dependency that delivered a value has a subscriber record. -/
theorem heard (L : Legal w.log) (V : View w) {p i : Nat} (h : (w.per p).vals i ≠ none) : ∃ sid, sid < w.nsub ∧ (w.sub sid).tgt = .dep p i := by
  cases hx : (w.per p).vals i with
  | none => exact absurd hx h
  | some x =>
    rw [V.vals] at hx
    obtain ⟨a, c, hl⟩ := List.append_of_mem (mem_of_lastRecv hx)
    obtain ⟨s, sid, hj, _⟩ := L _ _ _ hl
    obtain ⟨h1, _, h2⟩ := V.join s sid _ (by rw [hl]; exact List.mem_append_left _ hj)
    exact ⟨sid, h1, h2⟩

/-- A record joins, and its run callback is called at once if the store has subscribers. -/
theorem queue_join (Q : Queue w) (L : Legal w.log) (V : View w) {s : Nat} {t : Target} (ht : TgtOk b w s t) :
    ((w.store s).subs = [] → Queue (w.join s t)) ∧ ((w.store s).subs ≠ [] → Queue ((w.join s t).reach w.nsub (w.store s).value)) := by
  have M := join_mem w s t
  have U : ∀ sid, (w.join s t).sub sid = if sid = w.nsub then ⟨s, t, false⟩ else w.sub sid := fun _ => rfl
  have T : ∀ s', ((w.join s t).store s').subs = (if s' = s then (w.store s).subs ++ [w.nsub] else (w.store s').subs) ∧ ((w.join s t).store s').stop = (w.store s').stop ∧
      ((w.join s t).store s').value = (w.store s').value := by
    intro s'; simp only [World.join, upd]; grind
  have N : (w.join s t).nsub = w.nsub + 1 := rfl
  have hold : ∀ sid, sid < w.nsub → (w.join s t).sub sid = w.sub sid ∧ (sid ∈ ((w.join s t).store (w.sub sid).store).subs → sid ∈ (w.store (w.sub sid).store).subs) := by
    intro sid h; rw [U, (T _).1]; refine ⟨by grind, fun h' => ?_⟩; split at h' <;> grind
  have h1 : ∀ e, e ∈ w.queue → e.1 < w.nsub + 1 ∧ ∃ b, .wrote ((w.join s t).sub e.1).store e.2 b ∈ (w.join s t).log := by
    intro e h; obtain ⟨h1, b, h2⟩ := Q.queue e h; rw [(hold _ h1).1]; exact ⟨by omega, b, (M _ (by simp)).2 (.inl h2)⟩
  have h2 : ∀ p i, (w.per p).pending i = true → ∃ e, e ∈ w.queue.drop w.idx ∧ e.1 < w.nsub + 1 ∧ ((w.join s t).sub e.1).tgt = .dep p i := by
    intro p i h; obtain ⟨e, g1, g2, g3⟩ := Q.pend p i h; exact ⟨e, g1, by omega, by rw [(hold _ g2).1]; exact g3⟩
  have h3 : ¬ Messy (w.join s t).log → ∀ sid, sid < w.nsub → ∀ p i, ((w.join s t).sub sid).tgt = .dep p i → (w.per p).vals i = none →
      (∀ e, e ∈ w.queue → e.1 ≠ sid) ∧ (sid ∈ ((w.join s t).store ((w.join s t).sub sid).store).subs → ((w.join s t).store ((w.join s t).sub sid).store).stop = none) := by
    intro h sid g1 p i g2 g3; rw [(hold sid g1).1] at g2 ⊢; obtain ⟨g4, g5⟩ := Q.unheard (messy_join h).1 sid g1 p i g2 g3
    exact ⟨g4, fun h' => by rw [(T _).2.1]; exact g5 ((hold sid g1).2 h')⟩
  have h4 : ¬ Messy (w.join s t).log → ∀ sid, sid < w.nsub → ∀ p i x, ((w.join s t).sub sid).tgt = .dep p i → sid ∈ ((w.join s t).store ((w.join s t).sub sid).store).subs → (w.per p).vals i = some x →
      ¬ Missed (w.join s t).log ((w.join s t).sub sid).store p i → lastFor sid (w.queue.drop w.idx) x = ((w.join s t).store ((w.join s t).sub sid).store).value := by
    intro h sid g1 p i x g2 g3 g4 g5; rw [(hold sid g1).1] at g2 g3 g5 ⊢; rw [(T _).2.2]
    exact Q.current (messy_join h).1 sid g1 p i x g2 ((hold sid g1).2 g3) g4 fun h => g5 (missed_join h)
  have h5 : ¬ Messy (w.join s t).log → ∀ p s', .began s' p ∈ (w.join s t).log → .over p ∉ (w.join s t).log → ((w.join s t).store s').stop = some (.period p) := by
    intro h p s' g1 g2; rw [(T _).2.1]; exact Q.tidy (messy_join h).1 p s' (by simpa using (M _ (by simp)).1 g1) fun h => g2 ((M _ (by simp)).2 (.inl h))
  have hnew : ∀ e, e ∈ w.queue → e.1 ≠ w.nsub := fun e h => Nat.ne_of_lt (Q.queue e h).1
  have Un : (w.join s t).sub w.nsub = ⟨s, t, false⟩ := by rw [U]; simp
  constructor
  · intro he
    refine ⟨Q.idx, h1, h2, fun h sid g1 p i g2 g3 => ?_, fun h sid g1 p i x g2 g3 g4 g5 => ?_, h5⟩
    · by_cases e : sid = w.nsub
      · subst e; refine ⟨hnew, fun _ => ?_⟩; rw [Un, (T _).2.1]; exact (messy_join h).2 he
      · exact h3 h sid (by rw [N] at g1; omega) p i g2 g3
    · by_cases e : sid = w.nsub
      · subst e; rw [Un] at g2; dsimp only at g2
        obtain ⟨_, _, _, _, hu⟩ := ht p i g2
        exact absurd g4 (by rw [show ((w.join s t).per p).vals i = none from Classical.byContradiction fun h => by
          obtain ⟨x, h1, h2⟩ := heard (w := w) L V h; exact hu x h1 h2]; simp)
      · exact h4 h sid (by rw [N] at g1; omega) p i x g2 g3 g4 g5
  · intro he
    cases t with
    | user f =>
      have e : (w.join s (.user f)).reach w.nsub (w.store s).value = w.join s (.user f) := by unfold World.reach; rw [Un]
      rw [e]
      refine ⟨Q.idx, h1, h2, fun h sid g1 p i g2 g3 => ?_, fun h sid g1 p i x g2 g3 g4 g5 => ?_, h5⟩
      · by_cases e : sid = w.nsub
        · subst e; rw [Un] at g2; cases g2
        · exact h3 h sid (by rw [N] at g1; omega) p i g2 g3
      · by_cases e : sid = w.nsub
        · subst e; rw [Un] at g2; cases g2
        · exact h4 h sid (by rw [N] at g1; omega) p i x g2 g3 g4 g5
    | dep p i =>
      have e : (w.join s (.dep p i)).reach w.nsub (w.store s).value = (w.join s (.dep p i)).recv p i (w.store s).value := by unfold World.reach; rw [Un]
      rw [e]
      have R := recv_per (w.join s (.dep p i)) p i (w.store s).value
      have L : ((w.join s (.dep p i)).recv p i (w.store s).value).log = (w.join s (.dep p i)).log ++ [.recv p i (w.store s).value] := rfl
      have hM : ¬ Messy ((w.join s (.dep p i)).recv p i (w.store s).value).log → ¬ Messy (w.join s (.dep p i)).log := fun h h' => h (by rw [L]; exact messy_mono h')
      obtain ⟨_, _, _, _, hu⟩ := ht p i rfl
      refine ⟨Q.idx, fun e h => ?_, fun q j h => ?_, fun h sid g1 q j g2 g3 => ?_, fun h sid g1 q j x g2 g3 g4 g5 => ?_, fun h q s' g1 g2 => ?_⟩
      · obtain ⟨g1, b, g2⟩ := h1 e h; exact ⟨g1, b, List.mem_append_left _ g2⟩
      · rw [(R q j).2.1] at h; split at h
        · cases h
        · exact h2 q j h
      · rw [(R q j).1] at g3; split at g3
        · cases g3
        · next hne =>
          by_cases e : sid = w.nsub
          · subst e; have g2 : ((w.join s (.dep p i)).sub w.nsub).tgt = _ := g2; rw [Un] at g2; cases g2; exact absurd ⟨rfl, rfl⟩ hne
          · exact h3 (hM h) sid (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g1) e) q j g2 g3
      · rw [(R q j).1] at g4
        by_cases e : sid = w.nsub
        · subst e
          have g2 : ((w.join s (.dep p i)).sub w.nsub).tgt = _ := g2
          rw [Un] at g2; cases g2; simp at g4; subst g4
          show lastFor w.nsub (w.queue.drop w.idx) _ = ((w.join s (.dep p i)).store ((w.join s (.dep p i)).sub w.nsub).store).value
          rw [Un, (T _).2.2, lastFor_none fun e h => hnew e (List.mem_of_mem_drop h)]
        · have g1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g1) e
          rw [ite_eq_right] at g4
          · exact h4 (hM h) sid g1 q j x g2 g3 g4 fun h => g5 (by rw [L]; exact missed_mono h)
          · rintro ⟨rfl, rfl⟩; have g2 : ((w.join s (.dep p i)).sub sid).tgt = _ := g2; rw [(hold sid g1).1] at g2; exact hu sid g1 g2
      · rw [L] at g1 g2; exact h5 (hM h) q s' (by simpa using g1) fun h => g2 (List.mem_append_left _ h)

theorem queue_begin (Q : Queue w) (S : Shape w) {s sid : Nat} {f : Stop} {l : List Nat} (hl : (w.store s).subs = sid :: l)
    (hu : ¬ Messy w.log → ∀ p i, (w.sub sid).tgt = .dep p i → (w.per p).vals i = none)
    (ho : ¬ Messy w.log → ∀ sid', sid' ∈ l → ∀ p i, (w.sub sid').tgt = .dep p i → (w.per p).vals i ≠ none)
    (hs : (w.store s).stop = none ∨ Messy w.log) (hf : ∀ p, f = .period p → .ready p ∈ w.log ∧ (w.per p).store = s) : Queue ((w.begin s f).reach sid (w.store s).value) := by
  obtain ⟨es, hg, he⟩ := begin_log w s f
  have M : ∀ x, x ∈ (w.begin s f).log ↔ x ∈ w.log ∨ ∃ p, f = .period p ∧ x = .began s p := by intro x; rw [hg]; grind
  have T : ∀ s', ((w.begin s f).store s').subs = (w.store s').subs ∧ ((w.begin s f).store s').stop = (if s' = s then some f else (w.store s').stop) ∧ ((w.begin s f).store s').value = (w.store s').value := by
    intro s'; simp only [World.begin, upd]; grind
  have hM : ¬ Messy (w.begin s f).log → ¬ Messy w.log := fun h h' => h (by rw [hg]; exact messy_mono h')
  obtain ⟨hx, hxs⟩ := S.subLt s sid (by rw [hl]; simp)
  have tidy : ¬ Messy (w.begin s f).log → ∀ p s', .began s' p ∈ (w.begin s f).log → .over p ∉ (w.begin s f).log → ((w.begin s f).store s').stop = some (.period p) := by
    intro h p s' g1 g2
    have hs := hs.resolve_right (hM h)
    rw [M] at g1 g2; rw [(T _).2.1]
    rcases g1 with g1 | ⟨q, rfl, g1⟩
    · have t := Q.tidy (hM h) p s' g1 fun h => g2 (.inl h)
      split
      · next e => subst e; rw [hs] at t; cases t
      · exact t
    · cases g1; simp
  have un : ¬ Messy (w.begin s f).log → ∀ x, x < w.nsub → ∀ p i, (w.sub x).tgt = .dep p i → (w.per p).vals i = none → x ≠ sid →
      (∀ e, e ∈ w.queue → e.1 ≠ x) ∧ (x ∈ ((w.begin s f).store (w.sub x).store).subs → ((w.begin s f).store (w.sub x).store).stop = none) := by
    intro h x g1 p i g2 g3 g4
    obtain ⟨g5, g6⟩ := Q.unheard (hM h) x g1 p i g2 g3
    refine ⟨g5, fun g7 => ?_⟩
    rw [(T _).1] at g7; rw [(T _).2.1]; split
    · next e => rw [e, hl] at g7; rcases List.mem_cons.1 g7 with g7 | g7; exact absurd g7 g4; exact absurd g3 (ho (hM h) x g7 p i g2)
    · exact g6 g7
  have cu : ¬ Messy (w.begin s f).log → ∀ x, x < w.nsub → ∀ p i y, (w.sub x).tgt = .dep p i → x ∈ ((w.begin s f).store (w.sub x).store).subs → (w.per p).vals i = some y →
      ¬ Missed (w.begin s f).log (w.sub x).store p i → lastFor x (w.queue.drop w.idx) y = ((w.begin s f).store (w.sub x).store).value := by
    intro h x g1 p i y g2 g3 g4 g5
    rw [(T _).1] at g3; rw [(T _).2.2]; exact Q.current (hM h) x g1 p i y g2 g3 g4 fun h => g5 (by rw [hg]; exact missed_mono h)
  cases ht : (w.sub sid).tgt with
  | user g =>
    have e : (w.begin s f).reach sid (w.store s).value = w.begin s f := by unfold World.reach; rw [show ((w.begin s f).sub sid).tgt = _ from ht]
    rw [e]
    refine ⟨Q.idx, fun e h => ?_, Q.pend, fun h x g1 p i g2 g3 => un h x g1 p i g2 g3 ?_, cu, tidy⟩
    · obtain ⟨h1, b, h2⟩ := Q.queue e h; exact ⟨h1, b, (M _).2 (.inl h2)⟩
    · rintro rfl; have g2 : (w.sub x).tgt = _ := g2; rw [ht] at g2; cases g2
  | dep p i =>
    have e : (w.begin s f).reach sid (w.store s).value = (w.begin s f).recv p i (w.store s).value := by unfold World.reach; rw [show ((w.begin s f).sub sid).tgt = _ from ht]
    rw [e]
    have R := recv_per (w.begin s f) p i (w.store s).value
    have L : ((w.begin s f).recv p i (w.store s).value).log = (w.begin s f).log ++ [.recv p i (w.store s).value] := rfl
    have hM' : ¬ Messy ((w.begin s f).recv p i (w.store s).value).log → ¬ Messy (w.begin s f).log := fun h h' => h (by rw [L]; exact messy_mono h')
    have same : ∀ x q j, x < w.nsub → (w.sub x).tgt = .dep q j → ((p = q ∧ i = j) ↔ x = sid) := by
      intro x q j g1 g2; constructor
      · rintro ⟨rfl, rfl⟩; exact S.uniq x sid g1 hx p i g2 ht
      · rintro rfl; rw [ht] at g2; cases g2; exact ⟨rfl, rfl⟩
    refine ⟨Q.idx, fun e h => ?_, fun q j h => ?_, fun h x g1 q j g2 g3 => ?_, fun h x g1 q j y g2 g3 g4 g5 => ?_, fun h q s' g1 g2 => ?_⟩
    · obtain ⟨h1, b, h2⟩ := Q.queue e h; exact ⟨h1, b, List.mem_append_left _ ((M _).2 (.inl h2))⟩
    · rw [(R q j).2.1] at h; split at h
      · cases h
      · exact Q.pend q j h
    · rw [(R q j).1] at g3; split at g3
      · cases g3
      · next hne => exact un (hM' h) x g1 q j g2 g3 fun e => hne ((same x q j g1 g2).2 e)
    · rw [(R q j).1] at g4; split at g4
      · next hc =>
        have hc := (same x q j g1 g2).1 hc; subst hc
        cases g4
        show lastFor x (w.queue.drop w.idx) _ = ((w.begin s f).store (w.sub x).store).value
        rw [(T _).2.2, hxs, lastFor_none]
        intro e he
        exact (Q.unheard (hM (hM' h)) x hx p i ht (hu (hM (hM' h)) p i ht)).1 e (List.mem_of_mem_drop he)
      · exact cu (hM' h) x g1 q j y g2 g3 g4 fun h => g5 (by rw [L]; exact missed_mono h)
    · rw [L] at g1 g2; exact tidy (hM' h) q s' (by simpa using g1) fun h => g2 (List.mem_append_left _ h)

end Pkg20StdlibReactivity10
end SvelteStdlib
