/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: the requirements of `derived` that hold for all programs, whatever user code does.
  Those about one `set` in a graph of stores are in Pkg20StdlibReactivity10Quiet.lean.
-/
import SvelteStdlib.Pkg20StdlibReactivity10Run

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {H : User} {b m k : Nat} {w w' : World} {r : Res}

/-! ## Reachable states -/

theorem init_inv : Inv init := by
  refine ⟨fun a e c h => (nomatch (List.append_eq_nil_iff.1 h.symm).2), ?_, ?_, ?_⟩
  · constructor <;> simp [init, subsAt, valueAt, lastRecv, pendingAt]
  · constructor <;> simp [init, World.deps]
  · constructor <;> simp [init]

/-- A state that the changes of the algorithms reach from the first one. Every state of a program is one (`main_reach`). -/
def Reach (w : World) : Prop := Steps 0 0 init w

theorem Reach.inv (h : Reach w) : Inv w := Steps.inv h init_inv

/-- The state after a program is reachable, whatever its code and its functions are. -/
theorem main_reach {c : Code} (h : runMain H k c = some (r, w)) : Reach w :=
  (run_steps k (.code c) init_inv (Nat.zero_le _) (Nat.zero_le _) trivial h).1

/-- What is true besides `Inv`: the subscriber records of a store are in the order in which they came, and no dependency of a period that is over has a record of it. -/
structure Extra (w : World) : Prop where
  sorted : ∀ s, (w.store s).subs.Pairwise (· < ·)
  gone : ∀ p, .over p ∈ w.log → ∀ sid, sid < w.nsub → ∀ i, (w.sub sid).tgt = .dep p i → sid ∉ (w.store (w.sub sid).store).subs

theorem Extra.nodup (E : Extra w) (s : Nat) : (w.store s).subs.Nodup := (E.sorted s).imp Nat.ne_of_lt

theorem extra_same (E : Extra w) (h1 : ∀ s, (w'.store s).subs = (w.store s).subs) (h2 : ∀ sid, (w'.sub sid).store = (w.sub sid).store ∧ (w'.sub sid).tgt = (w.sub sid).tgt) (h3 : w'.nsub = w.nsub)
    (h4 : ∀ p, .over p ∈ w'.log → .over p ∈ w.log) : Extra w' :=
  ⟨fun s => by rw [h1]; exact E.sorted s, fun p hp sid hs i ht => by rw [h1, (h2 sid).1]; exact E.gone p (h4 p hp) sid (h3 ▸ hs) i (by rw [← (h2 sid).2]; exact ht)⟩

theorem reach_over (w : World) (sid : Nat) (v : Value) (p : Nat) : .over p ∈ (w.reach sid v).log ↔ .over p ∈ w.log := by
  unfold World.reach; split <;> simp [World.recv]

theorem extra_join (E : Extra w) (I : Inv w) {s : Nat} {t : Target} (ht : TgtOk b w s t) : Extra (w.join s t) := by
  have S := I.shape
  have hl : ∀ p, .over p ∈ (w.join s t).log → .over p ∈ w.log := by
    intro p h; simp only [World.join, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact h
    · split at h <;> simp at h
    · cases h
  constructor
  · intro x
    simp only [World.join, upd]
    split
    · refine List.pairwise_append.2 ⟨E.sorted s, by simp, fun a ha b hb => ?_⟩
      have := (S.subLt s a ha).1; simp only [List.mem_singleton] at hb; omega
    · exact E.sorted x
  · intro p hp sid hs i h
    have hp := hl p hp
    have hs : sid < w.nsub + 1 := hs
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hs | rfl
    · have e : (w.join s t).sub sid = w.sub sid := by simp [World.join, upd, Nat.ne_of_lt hs]
      rw [e] at h ⊢
      have := E.gone p hp sid hs i h
      simp only [World.join, upd]; split
      · next e' => rw [e'] at this; simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨this, Nat.ne_of_lt hs⟩
      · exact this
    · have e : (w.join s t).sub w.nsub = ⟨s, t, false⟩ := by simp [World.join, upd]
      rw [e] at h
      exact absurd (S.closing p (S.over p hp)) (ht p i h).2.2.1

theorem extra_reach (E : Extra w) (sid : Nat) (v : Value) : Extra (w.reach sid v) := by
  obtain ⟨R1, R2, R3, _⟩ := reach_facts w sid v
  exact extra_same E (fun s => by rw [R1]) (fun x => by rw [R2]; exact ⟨rfl, rfl⟩) R3 fun p h => (reach_over w sid v p).1 h

theorem Change.extra (h : Change b m w w') (I : Inv w) (E : Extra w) : Extra w' := by
  have S := I.shape
  cases h with
  | note e h => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl (fun p hp => by
      simp only [World.note, List.mem_append, List.mem_singleton] at hp; exact hp.elim id (fun h' => by subst h'; exact h.elim))
  | callFn p f ds sg a h1 h2 h3 => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun p hp => by simpa [World.note] using hp
  | sync p h1 h2 => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun p hp => by simpa [World.note] using hp
  | closing p h1 h2 => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun p hp => by simpa [World.note] using hp
  | make k v h =>
    refine extra_same E (fun s => ?_) (fun _ => ⟨rfl, rfl⟩) rfl fun p hp => by simpa [World.make] using hp
    simp only [World.make, upd]; split
    · next e => subst e; exact (S.subOld _ (Nat.le_refl _)).symm
    · rfl
  | publish s v h1 h2 =>
    obtain ⟨l, P⟩ := published w s v
    obtain ⟨es, P1, P2, _⟩ := P.log
    refine extra_same E (fun x => ?_) (fun _ => by rw [P.sub]; exact ⟨rfl, rfl⟩) P.nsub fun p hp => ?_
    · rw [P.store]; simp only [upd]; split <;> simp_all
    · rw [P1] at hp; simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with h | h | h
      · exact h
      · cases h
      · obtain ⟨_, _, h⟩ := P2 _ h; cases h
  | take sid v h => exact extra_reach (extra_same (w' := w.pop) E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun _ h => h) _ _
  | clear h => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun _ h => h
  | join s t h1 h2 h3 => exact extra_join E I h3
  | enter s t h1 h2 h3 => exact extra_reach (extra_join E I h3) _ _
  | begin s f sid l h1 h2 h3 h4 h5 h6 =>
    refine extra_reach (extra_same (w' := w.begin s f) E (fun x => ?_) (fun _ => ⟨rfl, rfl⟩) rfl fun p hp => ?_) _ _
    · simp only [World.begin, upd]; split <;> simp_all
    · cases f <;> simpa [World.begin] using hp
  | give sid h1 h2 h3 =>
    refine extra_same E (fun _ => rfl) (fun x => ?_) rfl fun p hp => by simpa [World.give] using hp
    simp only [World.give, upd]; split <;> simp_all
  | leave sid h1 h2 =>
    have hl : ∀ p, .over p ∈ (w.leave sid).log → .over p ∈ w.log := by
      intro p h; unfold World.leave at h; dsimp only at h; split at h
      · simpa using h
      · exact h
    have hs : ∀ s, ((w.leave sid).store s).subs.Sublist (w.store s).subs := by
      intro s; unfold World.leave; dsimp only; split
      · simp only [upd]; split
        · next e => subst e; exact List.filter_sublist
        · exact List.Sublist.refl _
      · exact List.Sublist.refl _
    have hu : (w.leave sid).sub = w.sub ∧ (w.leave sid).nsub = w.nsub := by unfold World.leave; dsimp only; split <;> exact ⟨rfl, rfl⟩
    refine ⟨fun s => (E.sorted s).sublist (hs s), fun p hp x hx i ht h => ?_⟩
    rw [hu.1] at ht h; rw [hu.2] at hx
    exact E.gone p (hl p hp) x hx i ht ((hs _).subset h)
  | openPer s h1 h2 h3 => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun p hp => by simpa [World.openPer] using hp
  | keep p sid h1 h2 h3 h4 h5 h6 => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun _ h => h
  | ready p h1 h2 h3 h4 h5 => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun p hp => by simpa [World.ready] using hp
  | over p h1 h2 =>
    refine ⟨E.sorted, fun q hq sid hs i ht => ?_⟩
    simp only [World.over, List.mem_append, List.mem_singleton, Ev.over.injEq] at hq
    rcases hq with hq | rfl
    · exact E.gone q hq sid hs i ht
    · exact h2 sid (List.mem_of_getElem? ((S.ready q (S.closing q h1)).2.2 sid hs i ht))
  | halt s f h1 =>
    refine extra_same E (fun x => ?_) (fun _ => ⟨rfl, rfl⟩) rfl fun p hp => by simpa [World.halt] using hp
    simp only [World.halt, upd]; split <;> simp_all
  | setCleanup p c h1 h2 => exact extra_same E (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl fun _ h => h

theorem Steps.extra (h : Steps b m w w') (I : Inv w) (E : Extra w) : Extra w' := by
  induction h with
  | refl => exact E
  | tail g c ih => exact c.extra (g.inv I) ih

theorem Reach.extra (h : Reach w) : Extra w :=
  Steps.extra h init_inv ⟨fun _ => List.Pairwise.nil, fun p h => by simp [init] at h⟩

/-! ## A call of the callback -/

/-- The events that a change adds, except a call of a callback of a derived store. -/
def NoFn (e : Ev) : Prop := ∀ p vs f args, e ≠ .call (.fn p vs) f args

theorem Change.log (h : Change b m w w') : (∃ es, w'.log = w.log ++ es ∧ ∀ e, e ∈ es → NoFn e) ∨
    ∃ p f ds sg a, p < w.nper ∧ (w.store (w.per p).store).kind = .derived ds sg f a ∧ Checked w.log p a ∧
      w' = w.note (.call (.fn p (w.elems p)) f [if sg then ((w.per p).vals 0).getD .undef else .values p, .fn (.set (w.per p).store), .fn (.update (w.per p).store)]) := by
  have R : ∀ (w : World) sid v, ∃ es, (w.reach sid v).log = w.log ++ es ∧ ∀ e, e ∈ es → NoFn e := by
    intro w sid v; unfold World.reach; split
    · exact ⟨_, rfl, by simp [NoFn]⟩
    · exact ⟨[], by simp, by simp⟩
  have J : ∀ s t, ∃ es, (w.join s t).log = w.log ++ es ∧ ∀ e, e ∈ es → NoFn e := by
    intro s t; refine ⟨_, by simp only [World.join, List.append_assoc]; rfl, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · split at he
      · simp only [List.mem_singleton] at he; subst he; simp [NoFn]
      · cases he
    · simp [NoFn]
  have T : ∀ {w1 : World}, (∃ es, w1.log = w.log ++ es ∧ ∀ e, e ∈ es → NoFn e) → ∀ sid v, ∃ es, (w1.reach sid v).log = w.log ++ es ∧ ∀ e, e ∈ es → NoFn e := by
    rintro w1 ⟨es, h1, h2⟩ sid v
    obtain ⟨es', h3, h4⟩ := R w1 sid v
    exact ⟨es ++ es', by rw [h3, h1, List.append_assoc], fun e he => (List.mem_append.1 he).elim (h2 e) (h4 e)⟩
  cases h with
  | callFn p f ds sg a h1 h2 h3 => exact .inr ⟨p, f, ds, sg, a, h1, h2, h3, rfl⟩
  | note e h =>
    refine .inl ⟨[e], rfl, fun e' he => ?_⟩
    simp only [List.mem_singleton] at he; subst he; rintro p vs f args rfl; exact h
  | publish s v h1 h2 =>
    obtain ⟨l, P⟩ := published w s v
    obtain ⟨es, P1, P2, _⟩ := P.log
    refine .inl ⟨_, P1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · simp [NoFn]
    · obtain ⟨_, _, rfl⟩ := P2 _ he; simp [NoFn]
  | take sid v h => exact .inl (T (w1 := w.pop) ⟨[], by simp [World.pop], by simp⟩ _ _)
  | join s t h1 h2 h3 => exact .inl (J s t)
  | enter s t h1 h2 h3 => exact .inl (T (J s t) _ _)
  | begin s f sid l h1 h2 h3 h4 h5 h6 =>
    refine .inl (T (w1 := w.begin s f) ⟨_, rfl, fun e he => ?_⟩ _ _)
    cases f <;> simp at he
    subst he; simp [NoFn]
  | leave sid h1 h2 =>
    refine .inl ?_
    unfold World.leave; dsimp only; split
    · exact ⟨_, rfl, by simp [NoFn]⟩
    · exact ⟨[], by simp, by simp⟩
  | clear | keep | setCleanup => exact .inl ⟨[], by simp [World.clear, World.keep, World.setCleanup], by simp⟩
  | _ => exact .inl ⟨_, rfl, by simp [NoFn]⟩

/-- The state in which the callback of a derived store is called. -/
theorem before_fn (h : Reach w) {a c : List Ev} {p : Nat} {vs : List (Option Value)} {f : Value} {args : List Value} (hl : w.log = a ++ .call (.fn p vs) f args :: c) :
    ∃ w1 ds sg au, Reach w1 ∧ w1.log = a ∧ p < w1.nper ∧ (w1.store (w1.per p).store).kind = .derived ds sg f au ∧ Checked a p au ∧ vs = w1.elems p ∧
      args = [if sg then ((w1.per p).vals 0).getD .undef else .values p, .fn (.set (w1.per p).store), .fn (.update (w1.per p).store)] := by
  unfold Reach at h
  generalize hi : init = w0 at h
  induction h generalizing c with
  | refl => subst hi; simp [init] at hl
  | tail g ch ih =>
    rename_i wa wb
    have IH := fun c' h => ih (c := c') h
    subst hi
    -- the call is in the log before the change, or it is the change
    have cut : ∀ es, wb.log = wa.log ++ es → (∃ c', wa.log = a ++ .call (.fn p vs) f args :: c') ∨ .call (.fn p vs) f args ∈ es ∧ (es.length = 1 → a = wa.log) := by
      intro es h1
      rw [hl] at h1
      rcases List.append_eq_append_iff.1 h1 with ⟨x, h2, h3⟩ | ⟨x, h2, h3⟩
      · cases x with
        | nil => exact .inr ⟨by rw [List.nil_append] at h3; rw [← h3]; exact List.mem_cons_self, fun _ => by simpa using h2.symm⟩
        | cons y x => cases h3; exact .inl ⟨x, h2⟩
      · refine .inr ⟨by rw [h3]; simp, fun h => ?_⟩
        rw [h3] at h; simp only [List.length_append, List.length_cons] at h
        have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [h2, this]; simp
    rcases ch.log with ⟨es, h1, h2⟩ | ⟨q, g', ds, sg, au, h1, h2, h3, h4⟩
    · rcases cut es h1 with ⟨c', h⟩ | ⟨h, _⟩
      · exact IH c' h
      · exact absurd rfl (h2 _ h p vs f args)
    · subst h4
      rcases cut _ rfl with ⟨c', h⟩ | ⟨h, h'⟩
      · exact IH c' h
      · have := h' rfl; subst this
        simp only [List.mem_singleton, Ev.call.injEq, Why.fn.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨wa, ds, sg, au, g, rfl, h1, h2, h3, rfl, rfl⟩

theorem Checked.sync_mem {l : List Ev} {p : Nat} {au : Bool} (h : Checked l p au) : .sync p ∈ l := by
  obtain ⟨a, c, rfl, _⟩ := h; simp

theorem synced (h : Reach w) {p : Nat} (hs : .sync p ∈ w.log) : .ready p ∈ w.log := by
  obtain ⟨a, c, hl⟩ := List.append_of_mem hs
  have := (h.inv.legal a _ c hl).1
  rw [hl]; exact List.mem_append_left _ this

theorem made_single {l : List Ev} (L : Legal l) {s : Nat} {ds : List Value} {f : Value} {au : Bool} {u : Value} (h : .made s (.derived ds true f au) u ∈ l) : ds.length = 1 := by
  obtain ⟨a, c, e⟩ := List.append_of_mem h; exact (L a _ c e).1 _ _ _ rfl

/-- A store is created once, with one value. -/
theorem made_once {l : List Ev} (L : Legal l) {s : Nat} {κ κ' : Kind} {u u' : Value} (h : .made s κ u ∈ l) (h' : .made s κ' u' ∈ l) : u = u' := by
  obtain ⟨a, c, e⟩ := List.append_of_mem h
  have h1 := h'; rw [e] at h1
  rcases List.mem_append.1 h1 with h1 | h1
  · exact absurd h1 ((L a _ c e).2 _ _)
  · rcases List.mem_cons.1 h1 with h1 | h1
    · cases h1; rfl
    · obtain ⟨a', c', e'⟩ := List.append_of_mem h1
      exact absurd (by simp) ((L (a ++ .made s κ u :: a') (.made s κ' u') c' (by rw [e, e']; simp)).2 κ u)

/-- The start of a period is noted before the period is ready. -/
theorem opened_before (h : Reach w) {p s n : Nat} {a c : List Ev} (hl : w.log = a ++ .ready p :: c) (ho : .opened s p n ∈ w.log) : .opened s p n ∈ a := by
  have ⟨L, V, _, _⟩ := h.inv
  obtain ⟨⟨s', n', h1⟩, _⟩ := L a _ c hl
  obtain ⟨_, a1, a2⟩ := V.opened _ _ _ ho
  obtain ⟨_, b1, b2⟩ := V.opened _ _ _ (by rw [hl]; exact List.mem_append_left _ h1 : _ ∈ w.log)
  rw [← a1, a2, b1, ← b2]; exact h1

/-- **What the callback of a derived store is called with**, at the point `a` of the log of a program: it is the callback of a store `s` that was created by `derived` with the dependencies `ds`, in a period `p` of `s`. The array of
    the values has one element for each dependency, in order; the element `i` is a value of the dependency `i`: one that it was created with or that was written to it. It is the value that the
    dependency has now, unless a notification of the dependency with a later value is still queued (lib.store.derived.reentrant-write), or `s` is being stopped, or stores were subscribed or written in functions that start or stop them (`Messy`, `Missed`).
    (lib.store.derived.single, lib.store.derived.array, lib.store.derived.lazy) -/
theorem fn_values (h : Reach w) {a c : List Ev} {p : Nat} {vs : List (Option Value)} {f : Value} {args : List Value} (hl : w.log = a ++ .call (.fn p vs) f args :: c) :
    ∃ w1 s ds sg au u, Reach w1 ∧ w1.log = a ∧ .made s (.derived ds sg f au) u ∈ a ∧ .opened s p ds.length ∈ a ∧ Checked a p au ∧ vs.length = ds.length ∧
      args = [if sg then ((vs[0]?).getD none).getD .undef else .values p, .fn (.set s), .fn (.update s)] ∧
      ∀ i, i < ds.length → ∃ d sid x, ds[i]? = some (.store d) ∧ .join d sid (.dep p i) ∈ a ∧ vs[i]? = some (some x) ∧ ((∃ k, .made d k x ∈ a) ∨ ∃ b, .wrote d x b ∈ a) ∧
        (¬ Messy a → ¬ Missed a d p i → .closing p ∉ a → (∀ e, e ∈ w1.queue.drop w1.idx → e.1 ≠ sid) → x = valueAt a d) := by
  obtain ⟨w1, ds, sg, au, h1, h2, h3, h4, h5, h6, h7⟩ := before_fn h hl
  subst h2
  have ⟨L, V, S, Q⟩ := h1.inv
  obtain ⟨o1, o2, _⟩ := V.opened' p h3
  obtain ⟨u, m1⟩ := V.made' _ o2
  have hd : w1.deps p = ds := by simp only [World.deps, h4]
  rw [hd] at o1; rw [h4] at m1
  have hv : ∀ i, i < ds.length → vs[i]? = some ((w1.per p).vals i) := by
    intro i hi; rw [h6]; simp only [World.elems, hd, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  refine ⟨w1, _, ds, sg, au, u, h1, rfl, m1, o1, h5, by rw [h6]; simp [World.elems, hd], ?_, fun i hi => ?_⟩
  · rw [h7]
    cases sg with
    | false => rfl
    | true => have := made_single L m1; rw [hv 0 (by omega)]; rfl
  · have hr := S.ready p (synced h1 h5.sync_mem)
    rw [hd] at hr
    obtain ⟨sid, hs⟩ : ∃ sid, (w1.per p).unsubs[i]? = some sid := ⟨_, List.getElem?_eq_getElem (by rw [hr.2.1]; exact hi)⟩
    obtain ⟨s1, s2, s3⟩ := S.unsubs p i sid hs
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 s3
    have hj := V.join' sid s1
    rw [s2] at hj
    refine ⟨_, sid, x, by rw [← hd]; exact (S.dep sid s1 p i s2).2, hj, by rw [hv i hi, hx], ?_, fun q1 q2 q3 q4 => ?_⟩
    · have hx' := hx; rw [V.vals] at hx'
      have hm := mem_of_lastRecv hx'
      obtain ⟨a, c, e⟩ := List.append_of_mem hm
      obtain ⟨d, sid', j1, j2⟩ := L a _ c e
      have sub : ∀ x, x ∈ a → x ∈ w1.log := fun x h => by rw [e]; exact List.mem_append_left _ h
      obtain ⟨t1, t2, t3⟩ := V.join _ _ _ (sub _ j1)
      have := S.uniq sid sid' s1 t1 p i s2 t3; subst this
      rw [← t2] at j2
      exact j2.imp (fun ⟨k, h⟩ => ⟨k, sub _ h⟩) fun ⟨b, h⟩ => ⟨b, sub _ h⟩
    · have := Q.current q1 sid s1 p i x s2 (S.held sid s1 p i s2 q3) hx q2
      rw [lastFor_none q4, V.value] at this
      exact this

/-! ## The log grows -/

/-- `w'` is a later state than `w`. -/
def Later (w w' : World) : Prop := ∃ l, w'.log = w.log ++ l

theorem Later.refl (w : World) : Later w w := ⟨[], by simp⟩

theorem Later.trans {w1 w2 : World} (h : Later w w1) (g : Later w1 w2) : Later w w2 := by
  obtain ⟨l, h⟩ := h; obtain ⟨l', g⟩ := g; exact ⟨l ++ l', by rw [g, h, List.append_assoc]⟩

theorem Later.note (w : World) (e : Ev) : Later w (w.note e) := ⟨_, rfl⟩

theorem later_reach (w : World) (sid : Nat) (v : Value) : Later w (w.reach sid v) := by
  obtain ⟨_, _, _, _, _, ⟨l, h, _⟩, _⟩ := reach_facts w sid v; exact ⟨l, h⟩

theorem later_leave (w : World) (sid : Nat) : Later w (w.leave sid) := by
  unfold World.leave; dsimp only; split
  · exact ⟨_, rfl⟩
  · exact .refl _

/-- What happened is not changed by a run, whatever its result is. -/
theorem run_later : ∀ (k : Nat) (task : Task) {w w' : World} {r : Res}, run H k task w = some (r, w') → Later w w' := by
  intro k
  induction k with
  | zero => intro task w w' r h; cases h
  | succ k ih =>
  intro task w w' r h
  have A : ∀ {x : Out} {g : Value → World → Out} {w0 : World}, (∀ r w1, x = some (r, w1) → Later w0 w1) → (∀ v w1 r w2, g v w1 = some (r, w2) → Later w1 w2) → x.andThen g = some (r, w') → Later w0 w' := by
    intro x g w0 h1 h2 h
    rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
    · exact h1 _ _ e1
    · exact (h1 _ _ e1).trans (h2 _ _ _ _ e2)
  have O : ∀ {x : Value} {w0 w1 w2 : World} {r : Res}, Later w0 w1 → ok x w1 = some (r, w2) → Later w0 w2 := fun h e => by cases e; exact h
  simp only [run] at h
  cases task with
  | call y f args =>
    simp only [step] at h
    have : ∀ r1 w1, (if (w.note (.call y f args)).callable f = true then (match f with | .fn g => run H k (.body g args) (w.note (.call y f args)) | _ => none) else some (.err .typeError, w.note (.call y f args))) = some (r1, w1) → Later w w1 := by
      intro r1 w1 h
      split at h
      · split at h
        · exact (Later.note _ _).trans (ih _ h)
        · cases h
      · cases h; exact .note _ _
    rcases finish_some h with ⟨v, w1, rfl, h1, rfl⟩ | ⟨e, w1, rfl, h1, rfl⟩ <;> exact (this _ _ h1).trans (.note _ _)
  | body g args =>
    cases g <;> simp only [step] at h
    case update => exact A (fun _ _ h => ih _ h) (fun _ _ _ _ h => ih _ h) h
    all_goals exact ih _ h
  | code c =>
    cases c <;> simp only [step] at h
    case ret => exact O (.refl _) h
    case throw => cases h; exact .refl _
    case call =>
      split at h
      · cases h
      · next e => exact (ih _ e).trans (ih _ h)
    case writable => exact Later.trans ⟨_, rfl⟩ (ih _ h)
    case derived =>
      refine Later.trans ?_ (ih _ h)
      unfold World.derive; split
      · exact .refl _
      · dsimp only; split <;> first | exact .refl _ | exact ⟨_, rfl⟩
    case subscribe s run c =>
      split at h
      · cases h
      · next e =>
        refine Later.trans ?_ (ih _ h)
        cases s with
        | store s => dsimp only at e; split at e; exact ih _ e; cases e; exact .refl _
        | _ => cases e; exact .refl _
    case read => exact ih _ h
  | set s v =>
    simp only [step] at h
    obtain ⟨l, P⟩ := published w s v
    have c : Later w (w.publish s v) := ⟨_, P.log.choose_spec.1⟩
    split at h
    · exact O (.refl _) h
    · split at h
      · exact c.trans (ih _ h)
      · exact O c h
  | drain =>
    simp only [step] at h
    split at h
    · exact O ⟨[], by simp [World.clear]⟩ h
    · exact A (fun _ _ h => Later.trans (w1 := w.pop.reach _ _) (later_reach w.pop _ _) (ih _ h)) (fun _ _ _ _ h => ih _ h) h
  | fire y sid v =>
    simp only [step] at h
    split at h
    · exact ih _ h
    · split at h
      · exact ih _ h
      · exact O (.refl _) h
  | sub s t =>
    simp only [step] at h
    have j : Later w (w.join s t) := ⟨_, by simp only [World.join, List.append_assoc]; rfl⟩
    have fin : ∀ {w0 : World} {x : Value}, Later w w0 → Out.andThen (run H k (.fire (.first w.nsub) w.nsub x) (w0.reach w.nsub x)) (fun _ w' => match (generalizing := false) t with | .user _ => ok (.fn (.unsub w.nsub)) (w'.give w.nsub) | .dep _ _ => ok .undef w') = some (r, w') → Later w w' := by
      intro w0 x h0 h
      refine A (fun _ _ h => (h0.trans (later_reach _ _ _)).trans (ih _ h)) (fun _ _ _ _ h => ?_) h
      cases t
      · exact O ⟨_, rfl⟩ h
      · exact O (.refl _) h
    split at h
    · rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
      · exact j.trans (ih _ e1)
      · exact fin ((j.trans (ih _ e1)).trans ⟨_, rfl⟩) e2
    · exact fin j h
  | start s =>
    simp only [step] at h
    split at h
    · split at h
      · exact O (.refl _) h
      · exact ih _ h
    · exact A (fun _ _ h => Later.trans (w1 := w.openPer s) ⟨_, rfl⟩ (ih _ h)) (fun _ w1 _ _ h => Later.trans (w1 := w1.ready w.nper) ⟨_, rfl⟩ (ih _ h)) h
  | loop p i =>
    simp only [step] at h
    split at h
    · exact O (.refl _) h
    · split at h
      · exact A (fun _ _ h => ih _ h) (fun _ w1 _ _ h => Later.trans (w1 := w1.keep p w.nsub) ⟨[], by simp [World.keep]⟩ (ih _ h)) h
      · cases h; exact .refl _
    · cases h; exact .refl _
  | sync p =>
    simp only [step] at h
    split at h
    · exact O (.refl _) h
    · split at h
      · exact O (.refl _) h
      · refine A (fun _ _ h => ?_) (fun _ _ _ _ h => ?_) h
        · split at h
          · exact O (.note _ _) h
          · exact (Later.note _ _).trans (ih _ h)
        · rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
          · exact ih _ e1
          · refine (ih _ e1).trans ?_
            split at e2
            · exact ih _ e2
            · exact O ⟨[], by simp [World.setCleanup]⟩ e2
  | unsub sid =>
    simp only [step] at h
    have c := later_leave w sid
    split at h
    · split at h
      · exact O c h
      · exact O (c.trans ⟨_, rfl⟩) h
      · exact A (fun _ _ h => c.trans (ih _ h)) (fun _ _ _ _ h => O ⟨_, rfl⟩ h) h
      · exact A (fun _ _ h => c.trans (ih _ h)) (fun _ _ _ _ h => O ⟨_, rfl⟩ h) h
    · exact O c h
  | stop p =>
    simp only [step] at h
    refine A (fun _ _ h => (Later.note _ _).trans (ih _ h)) (fun _ _ _ _ h => ?_) h
    rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
    · split at e1
      · cases e1
      · exact ih _ e1
    · split at e1
      · cases e1; exact O ⟨_, rfl⟩ e2
      · exact (ih _ e1).trans (O ⟨_, rfl⟩ e2)
  | drop l =>
    simp only [step] at h
    split at h
    · exact O (.refl _) h
    · exact A (fun _ _ h => ih _ h) (fun _ _ _ _ h => ih _ h) h

/-- A call is noted first. -/
theorem call_log {y : Why} {f : Value} {args : List Value} (h : run H k (.call y f args) w = some (r, w')) : ∃ l, w'.log = w.log ++ .call y f args :: l := by
  cases k with
  | zero => cases h
  | succ k =>
    simp only [run, step] at h
    have : ∀ r1 w1, (if (w.note (.call y f args)).callable f = true then (match f with | .fn g => run H k (.body g args) (w.note (.call y f args)) | _ => none) else some (.err .typeError, w.note (.call y f args))) = some (r1, w1) → Later (w.note (.call y f args)) w1 := by
      intro r1 w1 h
      split at h
      · split at h
        · exact run_later _ _ h
        · cases h
      · cases h; exact .refl _
    rcases finish_some h with ⟨v, w1, rfl, h1, rfl⟩ | ⟨e, w1, rfl, h1, rfl⟩ <;> obtain ⟨l, h2⟩ := (this _ _ h1).trans (.note _ _) <;> exact ⟨l, by rw [h2]; simp [World.note]⟩

end Pkg20StdlibReactivity10
end SvelteStdlib
