/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: every change of the machine keeps what `Shape` says about the subscriber records and the periods.
-/
import SvelteStdlib.Pkg20StdlibReactivity10Keep

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {b m : Nat} {w w' : World}

theorem shape_make (V : View w) (S : Shape w) (k : Kind) (v : Value) : Shape (w.make k v) := by
  have D : ∀ p, p < w.nper → (w.make k v).deps p = w.deps p := by
    intro p hp; have := (V.opened' p hp).2.1; simp only [World.deps, World.make, upd]; grind
  have M : ∀ x, x ∈ (w.make k v).log ↔ x ∈ w.log ∨ x = .made w.nstore k v := by intro x; simp [World.make]
  have K : ∀ s, ((w.make k v).store s).subs = (w.store s).subs ∧ (((w.make k v).store s).stop = (w.store s).stop ∨ ((w.make k v).store s).stop = none) := by
    intro s; have := S.subOld s; simp only [World.make, upd]; grind
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨?_, ?_, fun sid h => Nat.lt_succ_of_lt (S0 sid h), S3, ?_, S5, S6, ?_, ?_, ?_, ?_, ?_, ?_, S13, ?_⟩
  · intro s sid h; rw [(K s).1] at h; exact S1 s sid h
  · intro s h; rw [(K s).1]; exact S2 s (by simp only [World.make] at h; omega)
  · intro sid h p i h'; have := S4 sid h p i h'; rw [D p this.1]; exact this
  · intro p h; rw [M] at h; have := S7 p (by grind); rw [D p this.1]; exact this
  · intro p h; rw [M] at h ⊢; have := S8 p; grind
  · intro p h; rw [M] at h ⊢; have := S9 p; grind
  · intro s p h; rw [M] at h ⊢; have := S10 s p; simp only [World.make]; grind
  · intro s p h; rw [M]; have := K s; have := S11 s p; grind
  · intro sid h p i h1 h2; rw [M] at h2; have := S12 sid h p i h1; have h3 := (K (w.sub sid).store).1
    show sid ∈ ((w.make k v).store (w.sub sid).store).subs; grind
  · intro p ds sg f h
    by_cases hp : p < w.nper
    · have := (V.opened' p hp).2.1; have := S14 p ds sg f; simp only [World.make, upd] at h ⊢; grind
    · exact (S13 p (by omega)).2.2.2.1

theorem shape_recv (S : Shape w) {p : Nat} (hp : p < w.nper) (i : Nat) (v : Value) : Shape (w.recv p i v) := by
  have D : ∀ q, (w.recv p i v).deps q = w.deps q := fun q => deps_congr (recv_per w p i v q 0).2.2.1 fun _ => rfl
  have M : ∀ x, x ∈ (w.recv p i v).log ↔ x ∈ w.log ∨ x = .recv p i v := by intro x; simp [World.recv]
  have R := recv_per w p i v
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨S1, S2, S0, S3, ?_, S5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sid h q j h'; rw [D]; exact S4 sid h q j h'
  · intro q j sid h; rw [(R q 0).2.2.2.2.1] at h; rw [(R q j).1]; have := S6 q j sid h; exact ⟨this.1, this.2.1, by grind⟩
  · intro q h; rw [M] at h; rw [D, (R q 0).2.2.2.2.1]; exact S7 q (by grind)
  · intro q h; rw [M] at h ⊢; have := S8 q; grind
  · intro q h; rw [M] at h ⊢; have := S9 q; grind
  · intro s q h; rw [M] at h ⊢; rw [(R q 0).2.2.1]; have := S10 s q; grind
  · intro s q h; rw [M]; have := S11 s q h; grind
  · intro sid h q j h1 h2; rw [M] at h2; exact S12 sid h q j h1 (by grind)
  · intro q h
    have e : q ≠ p := by simp only [World.recv] at h; omega
    simp only [World.recv, upd, e, ite_false]; exact S13 q h
  · intro q ds sg f h; rw [(R q 0).2.2.1] at h; rw [(R q 0).2.2.2.2.2]; exact S14 q ds sg f h

theorem shape_reach (S : Shape w) {sid : Nat} (hs : sid < w.nsub) (v : Value) : Shape (w.reach sid v) := by
  unfold World.reach; split
  · next p i h => exact shape_recv S (S.dep sid hs p i h).1 i v
  · exact S

theorem join_log (w : World) (s : Nat) (t : Target) : ∃ es, (w.join s t).log = w.log ++ es ++ [.join s w.nsub t] ∧ (es = [] ∨ es = [.again s] ∧ (w.store s).subs = [] ∧ (w.store s).stop ≠ none) ∧
    ((w.store s).subs = [] → (w.store s).stop ≠ none → es = [.again s]) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · split
    · next h => exact .inr ⟨rfl, h⟩
    · exact .inl rfl
  · intro h1 h2; rw [ite_eq_left ⟨h1, h2⟩]

theorem join_mem (w : World) (s : Nat) (t : Target) (x : Ev) (h : x ≠ .again s) : x ∈ (w.join s t).log ↔ x ∈ w.log ∨ x = .join s w.nsub t := by
  obtain ⟨es, h1, h2, _⟩ := join_log w s t
  rw [h1]; grind

theorem shape_join (S : Shape w) {s : Nat} {t : Target} (hs : s < w.nstore) (ht : TgtOk b w s t) : Shape (w.join s t) := by
  have D : ∀ q, (w.join s t).deps q = w.deps q := by
    intro q; refine deps_congr rfl fun s' => ?_; simp only [World.join, upd]; grind
  have M := join_mem w s t
  have U : ∀ sid, (w.join s t).sub sid = if sid = w.nsub then ⟨s, t, false⟩ else w.sub sid := fun _ => rfl
  have T : ∀ s', ((w.join s t).store s').subs = (if s' = s then (w.store s).subs ++ [w.nsub] else (w.store s').subs) ∧ ((w.join s t).store s').stop = (w.store s').stop ∧
      ((w.join s t).store s').kind = (w.store s').kind := by
    intro s'; simp only [World.join, upd]; grind
  have N : (w.join s t).nsub = w.nsub + 1 := rfl
  have P : (w.join s t).per = w.per := rfl
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, S13, ?_⟩
  · intro s' sid h; rw [(T s').1] at h; rw [U, N]; have := S1 s' sid; grind
  · intro s' h; rw [(T s').1]; have := S2 s'; simp only [World.join] at h; grind
  · intro sid h; rw [U]; rw [N] at h; have := S0 sid; simp only [World.join]; grind
  · intro sid p i h; rw [U] at h ⊢; have := S3 sid p i; grind
  · intro sid h p i h'; rw [U] at h' ⊢; rw [D]; rw [N] at h; have := S4 sid; have := ht p i; simp only [World.join]; grind
  · intro sid sid' h h' p i h1 h2; rw [U] at h1 h2; rw [N] at h h'; have := ht p i; have := S5 sid sid'; grind
  · intro p j sid h; rw [U, N, P]; rw [P] at h; have := S6 p j sid h; grind
  · intro p h
    have h : .ready p ∈ w.log := by have := (M (.ready p) (by simp)).1 h; grind
    have h7 := S7 p h; rw [D, P]; refine ⟨h7.1, h7.2.1, fun sid hs i h' => ?_⟩
    rw [U] at h'; rw [N] at hs; have := ht p i; have := h7.2.2 sid; grind
  · intro p h; rw [M _ (by simp)] at h ⊢; have := S8 p; grind
  · intro p h; rw [M _ (by simp)] at h ⊢; have := S9 p; grind
  · intro s' p h; rw [M _ (by simp)] at h ⊢; have := S10 s' p; rw [P]; grind
  · intro s' p h; rw [(T s').2.1] at h; rw [M _ (by simp)]; exact .inl (S11 s' p h)
  · intro sid h p i h1 h2; rw [M _ (by simp)] at h2; rw [U] at h1 ⊢; rw [N] at h; rw [(T _).1]; have := S12 sid; grind
  · intro p ds sg f h; rw [(T _).2.2] at h; exact S14 p ds sg f h

theorem begin_log (w : World) (s : Nat) (f : Stop) : ∃ es, (w.begin s f).log = w.log ++ es ∧ ((∃ p, f = .period p ∧ es = [.began s p]) ∨ (∀ p, f ≠ .period p) ∧ es = []) := by
  refine ⟨_, rfl, ?_⟩; cases f <;> simp

theorem shape_begin (S : Shape w) (s : Nat) {f : Stop} (hf : ∀ p, f = .period p → .ready p ∈ w.log ∧ (w.per p).store = s) : Shape (w.begin s f) := by
  have D : ∀ q, (w.begin s f).deps q = w.deps q := by
    intro q; refine deps_congr rfl fun s' => ?_; simp only [World.begin, upd]; grind
  obtain ⟨es, hl, he⟩ := begin_log w s f
  have M : ∀ x, x ∈ (w.begin s f).log ↔ x ∈ w.log ∨ ∃ p, f = .period p ∧ x = .began s p := by intro x; rw [hl]; grind
  have T : ∀ s', ((w.begin s f).store s').subs = (w.store s').subs ∧ ((w.begin s f).store s').stop = (if s' = s then some f else (w.store s').stop) ∧ ((w.begin s f).store s').kind = (w.store s').kind := by
    intro s'; simp only [World.begin, upd]; grind
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨?_, ?_, S0, S3, ?_, S5, S6, ?_, ?_, ?_, ?_, ?_, ?_, S13, ?_⟩
  · intro s' sid h; rw [(T s').1] at h; exact S1 s' sid h
  · intro s' h; rw [(T s').1]; exact S2 s' h
  · intro sid h p i h'; rw [D]; exact S4 sid h p i h'
  · intro p h; rw [M] at h; rw [D]; exact S7 p (by grind)
  · intro p h; rw [M] at h ⊢; have := S8 p; grind
  · intro p h; rw [M] at h ⊢; have := S9 p; grind
  · intro s' p h; rw [M] at h ⊢; have := S10 s' p; have := hf p; simp only [World.begin]; grind
  · intro s' p h; rw [(T s').2.1] at h; rw [M]; have := S11 s' p; grind
  · intro sid h p i h1 h2; rw [M] at h2; have := S12 sid h p i h1; have := (T (w.sub sid).store).1
    show sid ∈ ((w.begin s f).store (w.sub sid).store).subs; grind
  · intro p ds sg g h; exact S14 p ds sg g (by rw [← h]; exact ((T _).2.2).symm)

theorem shape_halt (S : Shape w) (s : Nat) (f : Stop) : Shape (w.halt s f) := by
  have D : ∀ q, (w.halt s f).deps q = w.deps q := by
    intro q; refine deps_congr rfl fun s' => ?_; simp only [World.halt, upd]; grind
  have M : ∀ x, x ∈ (w.halt s f).log ↔ x ∈ w.log ∨ x = .halted s ((w.store s).stop ≠ some f) := by intro x; simp only [World.halt, List.mem_append, List.mem_singleton]
  have T : ∀ s', ((w.halt s f).store s').subs = (w.store s').subs ∧ ((w.halt s f).store s').stop = (if s' = s then none else (w.store s').stop) ∧ ((w.halt s f).store s').kind = (w.store s').kind := by
    intro s'; simp only [World.halt, upd]; grind
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨?_, ?_, S0, S3, ?_, S5, S6, ?_, ?_, ?_, ?_, ?_, ?_, S13, ?_⟩
  · intro s' sid h; rw [(T s').1] at h; exact S1 s' sid h
  · intro s' h; rw [(T s').1]; exact S2 s' h
  · intro sid h p i h'; rw [D]; exact S4 sid h p i h'
  · intro p h; rw [M] at h; rw [D]; exact S7 p (by grind)
  · intro p h; rw [M] at h ⊢; have := S8 p; grind
  · intro p h; rw [M] at h ⊢; have := S9 p; grind
  · intro s' p h; rw [M] at h ⊢; have := S10 s' p; simp only [World.halt]; grind
  · intro s' p h; rw [(T s').2.1] at h; rw [M]; have := S11 s' p; grind
  · intro sid h p i h1 h2; rw [M] at h2; have := S12 sid h p i h1; have := (T (w.sub sid).store).1
    show sid ∈ ((w.halt s f).store (w.sub sid).store).subs; grind
  · intro p ds sg g h; exact S14 p ds sg g (by rw [← h]; exact ((T _).2.2).symm)

/-- A record leaves, or had left. -/
theorem leave_eq (w : World) (sid : Nat) : (w.leave sid = w ∧ sid ∉ (w.store (w.sub sid).store).subs) ∨ sid ∈ (w.store (w.sub sid).store).subs ∧ (w.leave sid).log = w.log ++ [.leave (w.sub sid).store sid] ∧
    (∀ s, (w.leave sid).store s = if s = (w.sub sid).store then { w.store s with subs := (w.store s).subs.filter (· ≠ sid) } else w.store s) ∧ (w.leave sid).sub = w.sub ∧ (w.leave sid).per = w.per ∧
    (w.leave sid).nstore = w.nstore ∧ (w.leave sid).nsub = w.nsub ∧ (w.leave sid).nper = w.nper ∧ (w.leave sid).queue = w.queue ∧ (w.leave sid).idx = w.idx := by
  unfold World.leave; dsimp only; split
  · next h => refine .inr ⟨h, rfl, fun s => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; simp only [upd]; split <;> simp_all
  · next h => exact .inl ⟨rfl, h⟩

theorem shape_leave (S : Shape w) {sid : Nat} (h : (w.sub sid).out = true ∨ ∃ p i, (w.sub sid).tgt = .dep p i ∧ .closing p ∈ w.log) : Shape (w.leave sid) := by
  rcases leave_eq w sid with ⟨e, _⟩ | ⟨hm, hl, T, U, P, N1, N2, N3, _⟩
  · rw [e]; exact S
  generalize w.leave sid = w2 at *
  have D : ∀ q, w2.deps q = w.deps q := by
    intro q; refine deps_congr (by rw [P]) fun s' => ?_; rw [T]; grind
  have M : ∀ x, x ∈ w2.log ↔ x ∈ w.log ∨ x = .leave (w.sub sid).store sid := by intro x; rw [hl]; simp
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨?_, ?_, by rw [U, N1, N2]; exact S0, by rw [U]; exact S3, ?_, by rw [U, N2]; exact S5, by rw [U, N2, P]; exact S6, ?_, ?_, ?_, ?_, ?_, ?_, by rw [N3, P]; exact S13, ?_⟩
  · intro s' x h; rw [T] at h; rw [N2, U]; have := S1 s' x; grind
  · intro s' h; rw [T]; rw [N1] at h; have := S2 s' h; grind
  · intro x h p i h'; rw [U] at h'; rw [N2] at h; rw [D, N3, U]; exact S4 x h p i h'
  · intro p h; rw [M] at h; rw [D, N2, N3, P, U]; exact S7 p (by grind)
  · intro p h; rw [M] at h ⊢; have := S8 p; grind
  · intro p h; rw [M] at h ⊢; have := S9 p; grind
  · intro s' p h; rw [M] at h ⊢; have := S10 s' p; rw [P]; grind
  · intro s' p h; rw [T] at h; rw [M]; have := S11 s' p; grind
  · intro x h' p i h1 h2; rw [M] at h2; rw [U] at h1 ⊢; rw [N2] at h'; rw [T]; have := S12 x h' p i h1; have := S3 sid p i; grind
  · intro p ds sg g h; rw [P] at h ⊢; rw [T] at h; exact S14 p ds sg g (by grind)

theorem shape_openPer (S : Shape w) (s : Nat) : Shape (w.openPer s) := by
  have D : ∀ q, q < w.nper → (w.openPer s).deps q = w.deps q := by
    intro q; simp only [World.deps, World.openPer, upd]; grind
  have M : ∀ x, x ∈ (w.openPer s).log → x ∈ w.log ∨ ∃ n, x = .opened s w.nper n := by intro x; simp only [World.openPer]; grind
  have M' : ∀ x, x ∈ w.log → x ∈ (w.openPer s).log := fun x h => List.mem_append_left _ h
  have P : ∀ q, (w.openPer s).per q = if q = w.nper then ⟨s, false, fun _ => none, fun _ => false, [], none⟩ else w.per q := fun _ => rfl
  have N : (w.openPer s).nper = w.nper + 1 := rfl
  have N1 : (w.openPer s).nsub = w.nsub := rfl
  have N2 : (w.openPer s).sub = w.sub := rfl
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨S1, S2, S0, S3, ?_, S5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h p i h'; have := S4 x h p i h'; rw [D p this.1, N]; exact ⟨by omega, this.2⟩
  · intro q j sid h; rw [P] at h ⊢; rw [N1, N2]; have := S6 q j sid; grind
  · intro p h
    have h : .ready p ∈ w.log := by have := M _ h; grind
    have := S7 p h; rw [D p this.1, N, P, N1, N2]; grind
  · intro p h; have := M _ h; exact M' _ (S8 p (by grind))
  · intro p h; have := M _ h; exact M' _ (S9 p (by grind))
  · intro s' p h; have h1 := S10 s' p (by have := M _ h; grind); have := S7 p h1.1; exact ⟨M' _ h1.1, by rw [P]; grind⟩
  · intro s' p h; exact M' _ (S11 s' p h)
  · intro x h p i h1 h2; exact S12 x h p i h1 fun h => h2 (M' _ h)
  · intro p h; rw [N] at h; have := S13 p (by omega); rw [P]; grind
  · intro p ds sg f h; rw [P] at h ⊢; have := S14 p ds sg f; simp only [World.openPer] at h; grind

theorem shape_ready (S : Shape w) {p : Nat} (hp : p < w.nper) (hl : (w.per p).unsubs.length = (w.deps p).length)
    (ha : ∀ sid, sid < w.nsub → ∀ i, (w.sub sid).tgt = .dep p i → (w.per p).unsubs[i]? = some sid) : Shape (w.ready p) := by
  have P : ∀ q, ((w.ready p).per q).store = (w.per q).store ∧ ((w.ready p).per q).unsubs = (w.per q).unsubs ∧ ((w.ready p).per q).vals = (w.per q).vals ∧ ((w.ready p).per q).pending = (w.per q).pending ∧
      ((w.ready p).per q).cleanup = (w.per q).cleanup ∧ (q ≠ p → (w.ready p).per q = w.per q) := by
    intro q; simp only [World.ready, upd]; grind
  have D : ∀ q, (w.ready p).deps q = w.deps q := fun q => deps_congr (P q).1 fun _ => rfl
  have M : ∀ x, x ∈ (w.ready p).log ↔ x ∈ w.log ∨ x = .ready p := by intro x; simp only [World.ready, List.mem_append, List.mem_singleton]
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨S1, S2, S0, S3, ?_, S5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h q i h'; rw [D]; exact S4 x h q i h'
  · intro q j sid h; rw [(P q).2.1] at h; rw [(P q).2.2.1]; exact S6 q j sid h
  · intro q h; rw [M] at h; rw [D, (P q).2.1]
    rcases h with h | h
    · exact S7 q h
    · cases h; exact ⟨hp, hl, ha⟩
  · intro q h; rw [M] at h ⊢; have := S8 q; grind
  · intro q h; rw [M] at h ⊢; have := S9 q; grind
  · intro s' q h; rw [M] at h ⊢; rw [(P q).1]; have := S10 s' q; grind
  · intro s' q h; rw [M]; exact .inl (S11 s' q h)
  · intro x h q i h1 h2; exact S12 x h q i h1 fun h => h2 ((M _).2 (.inl h))
  · intro q h
    have h : w.nper ≤ q := h
    rw [(P q).2.2.2.2.2 (by omega)]; exact S13 q h
  · intro q ds sg f h; rw [(P q).2.2.2.2.1]; rw [(P q).1] at h; exact S14 q ds sg f h

theorem shape_over (S : Shape w) {p : Nat} (hc : .closing p ∈ w.log) : Shape (w.over p) := by
  have P : ∀ q, ((w.over p).per q).store = (w.per q).store ∧ ((w.over p).per q).unsubs = (w.per q).unsubs ∧ ((w.over p).per q).vals = (w.per q).vals ∧ ((w.over p).per q).pending = (w.per q).pending ∧
      ((w.over p).per q).cleanup = (w.per q).cleanup ∧ (q ≠ p → (w.over p).per q = w.per q) := by
    intro q; simp only [World.over, upd]; grind
  have D : ∀ q, (w.over p).deps q = w.deps q := fun q => deps_congr (P q).1 fun _ => rfl
  have M : ∀ x, x ∈ (w.over p).log ↔ x ∈ w.log ∨ x = .over p := by intro x; simp only [World.over, List.mem_append, List.mem_singleton]
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  have hp : p < w.nper := (S7 p (S9 p hc)).1
  refine ⟨S1, S2, S0, S3, ?_, S5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h q i h'; rw [D]; exact S4 x h q i h'
  · intro q j sid h; rw [(P q).2.1] at h; rw [(P q).2.2.1]; exact S6 q j sid h
  · intro q h; rw [M] at h; rw [D, (P q).2.1]; exact S7 q (by grind)
  · intro q h; rw [M] at h ⊢; have := S8 q; grind
  · intro q h; rw [M] at h ⊢; have := S9 q; grind
  · intro s' q h; rw [M] at h ⊢; rw [(P q).1]; have := S10 s' q; grind
  · intro s' q h; rw [M]; exact .inl (S11 s' q h)
  · intro x h q i h1 h2; exact S12 x h q i h1 fun h => h2 ((M _).2 (.inl h))
  · intro q h
    have h : w.nper ≤ q := h
    rw [(P q).2.2.2.2.2 (by omega)]; exact S13 q h
  · intro q ds sg f h; rw [(P q).2.2.2.2.1]; rw [(P q).1] at h; exact S14 q ds sg f h

theorem shape_closing (S : Shape w) {p : Nat} (hr : .ready p ∈ w.log) : Shape (w.note (.closing p)) := by
  have M : ∀ x, x ∈ (w.note (.closing p)).log ↔ x ∈ w.log ∨ x = .closing p := by intro x; simp only [World.note, List.mem_append, List.mem_singleton]
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨S1, S2, S0, S3, S4, S5, S6, ?_, ?_, ?_, ?_, ?_, ?_, S13, S14⟩
  · intro q h; rw [M] at h; exact S7 q (by grind)
  · intro q h; rw [M] at h ⊢; have := S8 q; grind
  · intro q h; rw [M] at h ⊢; have := S9 q; grind
  · intro s' q h; rw [M] at h ⊢; have := S10 s' q; simp only [World.note]; grind
  · intro s' q h; rw [M]; exact .inl (S11 s' q h)
  · intro x h q i h1 h2; exact S12 x h q i h1 fun h => h2 ((M _).2 (.inl h))

theorem shape_give (S : Shape w) {sid : Nat} (ht : ∀ p i, (w.sub sid).tgt ≠ .dep p i) : Shape (w.give sid) := by
  have M : ∀ x, x ∈ (w.give sid).log ↔ x ∈ w.log ∨ x = .gave sid := by intro x; simp only [World.give, List.mem_append, List.mem_singleton]
  have U : ∀ x, ((w.give sid).sub x).store = (w.sub x).store ∧ ((w.give sid).sub x).tgt = (w.sub x).tgt ∧ (((w.give sid).sub x).out = true → (w.sub x).out = true ∨ x = sid) := by
    intro x; simp only [World.give, upd]; grind
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨?_, S2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, S13, S14⟩
  · intro s' x h; rw [(U x).1]; exact S1 s' x h
  · intro x h; rw [(U x).1]; exact S0 x h
  · intro x p i h; rw [(U x).2.1]; have := S3 x p i; have := (U x).2.2 h; grind
  · intro x h p i h'; rw [(U x).2.1] at h'; rw [(U x).1]; exact S4 x h p i h'
  · intro x x' h h' p i h1 h2; rw [(U _).2.1] at h1 h2; exact S5 x x' h h' p i h1 h2
  · intro q j x h; rw [(U _).2.1]; exact S6 q j x h
  · intro q h; rw [M] at h; obtain ⟨h1, h2, h3⟩ := S7 q (by grind); exact ⟨h1, h2, fun x hx i h => h3 x hx i (by rw [← h]; exact ((U _).2.1).symm)⟩
  · intro q h; rw [M] at h ⊢; have := S8 q; grind
  · intro q h; rw [M] at h ⊢; have := S9 q; grind
  · intro s' q h; rw [M] at h ⊢; have := S10 s' q; simp only [World.give]; grind
  · intro s' q h; rw [M]; exact .inl (S11 s' q h)
  · intro x h q i h1 h2; rw [(U _).2.1] at h1; rw [(U _).1]; exact S12 x h q i h1 fun h => h2 ((M _).2 (.inl h))

theorem shape_keep (S : Shape w) {p sid : Nat} (hp : p < w.nper) (hr : .ready p ∉ w.log) (hs : sid < w.nsub) (ht : (w.sub sid).tgt = .dep p (w.per p).unsubs.length)
    (hv : (w.per p).vals (w.per p).unsubs.length ≠ none) : Shape (w.keep p sid) := by
  have P : ∀ q, ((w.keep p sid).per q).store = (w.per q).store ∧ ((w.keep p sid).per q).vals = (w.per q).vals ∧ ((w.keep p sid).per q).cleanup = (w.per q).cleanup ∧ (q ≠ p → (w.keep p sid).per q = w.per q) := by
    intro q; simp only [World.keep, upd]; grind
  have Pp : ((w.keep p sid).per p).unsubs = (w.per p).unsubs ++ [sid] := by simp [World.keep, upd]
  have D : ∀ q, (w.keep p sid).deps q = w.deps q := fun q => deps_congr (P q).1 fun _ => rfl
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨S1, S2, S0, S3, ?_, S5, ?_, ?_, S8, S9, ?_, S11, S12, ?_, ?_⟩
  · intro x h q i h'; rw [D]; exact S4 x h q i h'
  · intro q j x h; rw [(P q).2.1]
    by_cases e : q = p
    · subst e; rw [Pp, List.getElem?_append] at h
      split at h
      · exact S6 q j x h
      · next hj =>
        have : j = (w.per q).unsubs.length := by
          cases hj' : j - (w.per q).unsubs.length with
          | zero => omega
          | succ n => rw [hj'] at h; simp at h
        subst this; simp at h; subst h; exact ⟨hs, ht, hv⟩
    · rw [(P q).2.2.2 e] at h; exact S6 q j x h
  · intro q h
    have e : q ≠ p := fun e => hr (e ▸ h)
    rw [D, (P q).2.2.2 e]; exact S7 q h
  · intro s' q h; rw [(P q).1]; exact S10 s' q h
  · intro q h
    have h : w.nper ≤ q := h
    rw [(P q).2.2.2 (by omega)]; exact S13 q h
  · intro q ds sg f h; rw [(P q).2.2.1]; rw [(P q).1] at h; exact S14 q ds sg f h

theorem shape_setCleanup (S : Shape w) {p : Nat} {c : Option Value} (hp : p < w.nper) (hk : ∃ deps single fn, (w.store (w.per p).store).kind = .derived deps single fn false) : Shape (w.setCleanup p c) := by
  have P : ∀ q, ((w.setCleanup p c).per q).store = (w.per q).store ∧ ((w.setCleanup p c).per q).vals = (w.per q).vals ∧ ((w.setCleanup p c).per q).unsubs = (w.per q).unsubs ∧ (q ≠ p → (w.setCleanup p c).per q = w.per q) := by
    intro q; simp only [World.setCleanup, upd]; grind
  have D : ∀ q, (w.setCleanup p c).deps q = w.deps q := fun q => deps_congr (P q).1 fun _ => rfl
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨S1, S2, S0, S3, ?_, S5, ?_, ?_, S8, S9, ?_, S11, S12, ?_, ?_⟩
  · intro x h q i h'; rw [D]; exact S4 x h q i h'
  · intro q j x h; rw [(P q).2.2.1] at h; rw [(P q).2.1]; exact S6 q j x h
  · intro q h; rw [D, (P q).2.2.1]; exact S7 q h
  · intro s' q h; rw [(P q).1]; exact S10 s' q h
  · intro q h
    have h : w.nper ≤ q := h
    rw [(P q).2.2.2 (by omega)]; exact S13 q h
  · intro q ds sg f h; rw [(P q).1] at h
    by_cases e : q = p
    · subst e; obtain ⟨_, _, _, hk⟩ := hk; exact absurd (h.symm.trans hk) (by simp)
    · rw [(P q).2.2.2 e]; exact S14 q ds sg f h

theorem shape_publish (S : Shape w) (s : Nat) (v : Value) : Shape (w.publish s v) := by
  obtain ⟨l, P⟩ := published w s v
  generalize w.publish s v = w2 at *
  obtain ⟨P0, P1, P2, P3, P4, P5, _, _, P6, P7, es, P8, P9, _⟩ := P
  have T : ∀ s', (w2.store s').subs = (w.store s').subs ∧ (w2.store s').stop = (w.store s').stop ∧ (w2.store s').kind = (w.store s').kind := by intro s'; rw [P1]; simp only [upd]; grind
  have D : ∀ q, w2.deps q = w.deps q := fun q => deps_congr (P6 q).1 fun s' => (T s').2.2
  have M : ∀ x, (∀ p i, x ≠ .pend p i) → (∀ b, x ≠ .wrote s v b) → (x ∈ w2.log ↔ x ∈ w.log) := by intro x h1 h2; rw [P8]; have := P9 x; grind
  obtain ⟨S1, S2, S0, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14⟩ := S
  refine ⟨?_, ?_, by rw [P2, P3, P4]; exact S0, by rw [P2]; exact S3, ?_, by rw [P2, P4]; exact S5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s' x h; rw [(T s').1] at h; rw [P2, P4]; exact S1 s' x h
  · intro s' h; rw [(T s').1]; rw [P3] at h; exact S2 s' h
  · intro x h p i h'; rw [P2] at h'; rw [P4] at h; rw [D, P5, P2]; exact S4 x h p i h'
  · intro q j x h; rw [(P6 q).2.2.2.1] at h; rw [P2, P4, (P6 q).2.2.1]; exact S6 q j x h
  · intro q h; rw [M _ (by simp) (by simp)] at h; rw [D, P5, P4, P2, (P6 q).2.2.2.1]; exact S7 q h
  · intro q h; rw [M _ (by simp) (by simp)] at h ⊢; exact S8 q h
  · intro q h; rw [M _ (by simp) (by simp)] at h ⊢; exact S9 q h
  · intro s' q h; rw [M _ (by simp) (by simp)] at h ⊢; rw [(P6 q).1]; exact S10 s' q h
  · intro s' q h; rw [(T s').2.1] at h; rw [M _ (by simp) (by simp)]; exact S11 s' q h
  · intro x h q i h1 h2; rw [M _ (by simp) (by simp)] at h2; rw [P2] at h1 ⊢; rw [P4] at h; rw [(T _).1]; exact S12 x h q i h1 h2
  · intro q h; rw [P5] at h; have := S13 q h; obtain ⟨h1, h2, h3, h4, h5⟩ := P6 q; rw [h2, h3, h4, h5]
    refine ⟨this.1, fun i => ?_, this.2.2⟩
    cases h' : (w2.per q).pending i with
    | false => rfl
    | true =>
      rcases (P7 q i).1 h' with h'' | ⟨x, hx, ht⟩
      · rw [this.2.1] at h''; cases h''
      · have hm : x ∈ (w.store s).subs := by rw [P0] at hx; split at hx; exact hx; cases hx
        have := (S4 x (S1 s x hm).1 q i ht).1; omega
  · intro q ds sg f h; rw [(P6 q).1, (T _).2.2] at h; rw [(P6 q).2.2.2.2]; exact S14 q ds sg f h

end Pkg20StdlibReactivity10
end SvelteStdlib
