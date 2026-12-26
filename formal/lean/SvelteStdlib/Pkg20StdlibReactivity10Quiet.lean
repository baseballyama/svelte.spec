/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: one `set` in any graph of stores whose callbacks write no store, except that a manual callback may set its own store once (`Quiet`), and what the delivery loop then does with
  one notification (`iter`).
-/
import SvelteStdlib.Pkg20StdlibReactivity10Reqs

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {H : User} {k : Nat} {w w' : World} {r : Res}

/-! ## Callbacks that write no store -/

/-- `v` is a function of user code in `M`, or not callable. -/
def Tame (M : Nat → Prop) (v : Value) : Prop := ∀ g, v = .fn g → ∃ n, g = .user n ∧ M n

/-- Code that only reads arrays, calls functions in `M`, throws, and returns values; it calls no `set`, `update`, `subscribe` or unsubscriber. With `T` it moreover returns only functions in `M`, or values that are not callable. -/
inductive Mute (M : Nat → Prop) (T : Bool) : Code → Prop
  | ret (v) (h : T = true → Tame M v) : Mute M T (.ret v)
  | throw (e) : Mute M T (.throw e)
  | call (f args k) (h : Tame M f) (hk : ∀ r l, Mute M T (k r l)) : Mute M T (.call f args k)
  | read (v k) (hk : ∀ x, Mute M T (k x)) : Mute M T (.read v k)

/-- Code of a manual callback of the store `s`: like `Mute` code that returns a cleanup function in `M`, but it may call `set` of its own store `s` once. -/
inductive OneSet (M : Nat → Prop) (s : Nat) : Code → Prop
  | ret (v) (h : Tame M v) : OneSet M s (.ret v)
  | throw (e) : OneSet M s (.throw e)
  | call (f args k) (h : Tame M f) (hk : ∀ r l, OneSet M s (k r l)) : OneSet M s (.call f args k)
  | read (v k) (hk : ∀ x, OneSet M s (k x)) : OneSet M s (.read v k)
  | set (args k) (hk : ∀ r l, Mute M true (k r l)) : OneSet M s (.call (.fn (.set s)) args k)

/-- The functions that a delivery can call: the run callbacks, the automatic callbacks and the cleanup functions are in a set `M` of functions of user code that write no store. They may do anything else: return any value, throw, call each other.
    A manual callback, which gets `set` of its store as its second argument, may call it once besides (any number of times would be several writes), and returns a cleanup function in `M`, or a value that is not callable. Nothing is assumed about the code that set up the stores. -/
structure Quiet (H : User) (M : Nat → Prop) (w : World) : Prop where
  code : ∀ n, M n → ∀ args l, Mute M false (H.code n args l)
  subs : ∀ sid, sid < w.nsub → ∀ f, (w.sub sid).tgt = .user f → Tame M f
  fns : ∀ s, s < w.nstore → ∀ ds sg f, (w.store s).kind = .derived ds sg f true → Tame M f
  manual : ∀ s, s < w.nstore → ∀ ds sg f, (w.store s).kind = .derived ds sg f false → ∀ g, f = .fn g → ∃ i, g = .user i ∧ ∀ args l, args[1]? = some (.fn (.set s)) → OneSet M s (H.code i args l)
  cleanup : ∀ p c, (w.per p).cleanup = some c → Tame M c

/-- The contents of the array `values` at the calls of the callback in the period `p`, in order. -/
def fnCalls (l : List Ev) (p : Nat) : List (List (Option Value)) :=
  l.filterMap fun | .call (.fn q vs) _ _ => if q = p then some vs else none | _ => none

theorem fnCalls_append (l l' : List Ev) (p : Nat) : fnCalls (l ++ l') p = fnCalls l p ++ fnCalls l' p := by simp [fnCalls]

/-- The state with more events in the log. -/
def World.app (w : World) (l : List Ev) : World := { w with log := w.log ++ l }

theorem app_app (w : World) (l l' : List Ev) : (w.app l).app l' = w.app (l ++ l') := by simp [World.app]

theorem mute_run {M : Nat → Prop} (hM : ∀ n, M n → ∀ args l, Mute M false (H.code n args l)) : ∀ k,
    (∀ {y f args} {w w' : World} {r} (T : Bool), Tame M f → (T = true → ∀ i, f = .fn (.user i) → ∀ args l, Mute M true (H.code i args l)) → run H k (.call y f args) w = some (r, w') → ∃ l, w' = w.app (.call y f args :: l) ∧ (∀ p, fnCalls l p = []) ∧ (T = true → ∀ v, r = .ok v → Tame M v)) ∧
    ∀ {c : Code} {w w' : World} {r} (T : Bool), Mute M T c → run H k (.code c) w = some (r, w') → ∃ l, w' = w.app l ∧ (∀ p, fnCalls l p = []) ∧ (T = true → ∀ v, r = .ok v → Tame M v) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  cases k with
  | zero => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | succ k =>
  constructor
  · intro y f args w w' r T hf hT h
    simp only [run, step] at h
    -- the body
    have hb : ∀ r1 w1, (if (w.note (.call y f args)).callable f = true then (match f with | .fn g => run H k (.body g args) (w.note (.call y f args)) | _ => none) else some (.err .typeError, w.note (.call y f args))) = some (r1, w1) →
        ∃ l, w1 = w.app (.call y f args :: l) ∧ (∀ p, fnCalls l p = []) ∧ (T = true → ∀ v, r1 = .ok v → Tame M v) := by
      intro r1 w1 h
      split at h
      · cases f with
        | fn g =>
          obtain ⟨n, rfl, hn⟩ := hf _ rfl
          cases k with
          | zero => cases h
          | succ k =>
            simp only [run, step] at h
            have hm : ∀ args l, Mute M T (H.code n args l) := by
              cases T with
              | false => exact hM n hn
              | true => exact hT rfl n rfl
            obtain ⟨l, h1, h2, h3⟩ := (ih k (by omega)).2 T (hm _ _) h
            exact ⟨l, by rw [h1]; simp [World.app, World.note], h2, h3⟩
        | _ => cases h
      · cases h; exact ⟨[], rfl, fun _ => rfl, fun _ _ h => (nomatch h)⟩
    rcases finish_some h with ⟨v, w1, rfl, h1, rfl⟩ | ⟨e, w1, rfl, h1, rfl⟩
    · obtain ⟨l, rfl, h2, h3⟩ := hb _ _ h1
      exact ⟨l ++ [.ret y v], by simp [World.app, World.note], fun p => by rw [fnCalls_append, h2]; rfl, fun t v' e => by cases e; exact h3 t v rfl⟩
    · obtain ⟨l, rfl, h2, h3⟩ := hb _ _ h1
      exact ⟨l ++ [.threw y], by simp [World.app, World.note], fun p => by rw [fnCalls_append, h2]; rfl, fun _ v' e => (nomatch e)⟩
  · intro c w w' r T hc h
    have ih := ih k (by omega)
    simp only [run] at h
    cases hc with
    | ret v hv => cases h; exact ⟨[], by simp [World.app], fun _ => rfl, fun t v e => by cases e; exact hv t⟩
    | throw e => cases h; exact ⟨[], by simp [World.app], fun _ => rfl, fun _ v e => (nomatch e)⟩
    | call f args c hf hk =>
      simp only [step] at h
      split at h
      · cases h
      · next e =>
        obtain ⟨l, rfl, h2, _⟩ := ih.1 false hf (fun h => (nomatch h)) e
        obtain ⟨l', rfl, h4, h5⟩ := ih.2 T (hk _ _) h
        exact ⟨_, app_app _ _ _, fun p => by rw [fnCalls_append, h4, List.append_nil]; exact h2 p, h5⟩
    | read v c hk => simp only [step] at h; exact ih.2 T (hk _) h

/-! ## One notification -/

/-- The notifications that are not delivered yet. -/
def rest (w : World) : List (Nat × Value) := w.queue.drop w.idx

/-- What does not change in a delivery to quiet callbacks: the stores but for their values, the subscriber records, and which periods run. -/
structure Same (w w' : World) : Prop where
  sub : w'.sub = w.sub
  nsub : w'.nsub = w.nsub
  nper : w'.nper = w.nper
  nstore : w'.nstore = w.nstore
  store : ∀ s, (w'.store s).kind = (w.store s).kind ∧ (w'.store s).subs = (w.store s).subs ∧ (w'.store s).stop = (w.store s).stop
  per : ∀ p, (w'.per p).store = (w.per p).store ∧ (w'.per p).started = (w.per p).started

theorem Same.refl (w : World) : Same w w := ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem Same.trans {w1 w2 : World} (h : Same w w1) (g : Same w1 w2) : Same w w2 :=
  ⟨g.sub.trans h.sub, g.nsub.trans h.nsub, g.nper.trans h.nper, g.nstore.trans h.nstore,
    fun s => ⟨(g.store s).1.trans (h.store s).1, (g.store s).2.1.trans (h.store s).2.1, (g.store s).2.2.trans (h.store s).2.2⟩, fun p => ⟨(g.per p).1.trans (h.per p).1, (g.per p).2.trans (h.per p).2⟩⟩

theorem Same.deps (h : Same w w') (p : Nat) : w'.deps p = w.deps p := by simp only [World.deps, (h.per p).1, (h.store _).1]

theorem Quiet.same {M : Nat → Prop} (Q : Quiet H M w) (h : Same w w') (hc : ∀ q c, (w'.per q).cleanup = some c → Tame M c) : Quiet H M w' :=
  ⟨Q.code, by rw [h.sub, h.nsub]; exact Q.subs, fun s hs ds sg f e => Q.fns s (h.nstore ▸ hs) ds sg f (by rw [← (h.store s).1]; exact e), fun s hs ds sg f e => Q.manual s (h.nstore ▸ hs) ds sg f (by rw [← (h.store s).1]; exact e), hc⟩

/-- A run of the code of a manual callback, while the queue is not empty: besides events that are no calls of callbacks of derived stores, it does at most one write, to its own store, and delivers nothing. -/
theorem one_run {M : Nat → Prop} {s : Nat} (hM : ∀ n, M n → ∀ args l, Mute M false (H.code n args l)) : ∀ k {c : Code} {w w' : World} {r : Res}, OneSet M s c → w.queue ≠ [] → run H k (.code c) w = some (r, w') →
    (∀ v, r = .ok v → Tame M v) ∧ ((∃ l, w' = w.app l ∧ ∀ p, fnCalls l p = []) ∨ ∃ l1 y l2, w' = ((w.app l1).publish s y).app l2 ∧ (∀ p, fnCalls l1 p = []) ∧ ∀ p, fnCalls l2 p = []) := by
  intro k
  induction k with
  | zero => intro c w w' r _ _ h; cases h
  | succ k ih =>
  intro c w w' r hc hq h
  -- after events that write nothing
  have more : ∀ {c' : Code} {l : List Ev}, OneSet M s c' → (∀ p, fnCalls l p = []) → run H k (.code c') (w.app l) = some (r, w') →
      (∀ v, r = .ok v → Tame M v) ∧ ((∃ l, w' = w.app l ∧ ∀ p, fnCalls l p = []) ∨ ∃ l1 y l2, w' = ((w.app l1).publish s y).app l2 ∧ (∀ p, fnCalls l1 p = []) ∧ ∀ p, fnCalls l2 p = []) := by
    intro c' l h1 h2 h3
    obtain ⟨a1, a2⟩ := ih (w := w.app l) h1 hq h3
    refine ⟨a1, a2.imp ?_ ?_⟩
    · rintro ⟨l', rfl, h4⟩; exact ⟨l ++ l', app_app _ _ _, fun p => by rw [fnCalls_append, h2, h4]; rfl⟩
    · rintro ⟨l1, y, l2, rfl, h4, h5⟩; exact ⟨l ++ l1, y, l2, by rw [app_app], fun p => by rw [fnCalls_append, h2, h4]; rfl, h5⟩
  simp only [run] at h
  cases hc with
  | ret v hv => cases h; exact ⟨fun v e => by cases e; exact hv, .inl ⟨[], by simp [World.app], fun _ => rfl⟩⟩
  | throw e => cases h; exact ⟨fun v e => (nomatch e), .inl ⟨[], by simp [World.app], fun _ => rfl⟩⟩
  | call f args c hf hk =>
    simp only [step] at h
    split at h
    · cases h
    · next e =>
      obtain ⟨l, rfl, h2, _⟩ := (mute_run hM k).1 false hf (fun h => (nomatch h)) e
      exact more (l := .call .user f args :: l) (hk _ _) h2 h
  | read v c hk =>
    simp only [step] at h
    exact more (l := []) (hk _) (fun _ => rfl) (by simpa [World.app] using h)
  | set args c hk =>
    simp only [step] at h
    split at h
    · cases h
    · next r1 w1 e =>
      obtain ⟨l2, rfl, h5, h6⟩ := (mute_run hM k).2 true (hk _ _) h
      refine ⟨h6 rfl, ?_⟩
      -- the call of `set`
      have hb : (∃ l, w1 = w.app l ∧ ∀ p, fnCalls l p = []) ∨ ∃ l1 y l, w1 = ((w.app l1).publish s y).app l ∧ (∀ p, fnCalls l1 p = []) ∧ ∀ p, fnCalls l p = [] := by
        cases k with
        | zero => cases e
        | succ k =>
        rw [run] at e
        simp only [step] at e
        have hb : ∀ r2 w2, (if (w.note (.call .user (.fn (.set s)) args)).callable (.fn (.set s)) = true then run H k (.body (.set s) args) (w.note (.call .user (.fn (.set s)) args)) else some (.err .typeError, w.note (.call .user (.fn (.set s)) args))) = some (r2, w2) →
            w2 = w.app [.call .user (.fn (.set s)) args] ∨ ∃ y, w2 = (w.app [.call .user (.fn (.set s)) args]).publish s y := by
          intro r2 w2 h
          split at h
          · cases k with
            | zero => cases h
            | succ k =>
            rw [run] at h; simp only [step] at h
            rcases set_run h with ⟨_, _, h⟩ | ⟨_, _, _, ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩⟩
            · exact .inl h
            · exact .inr ⟨_, h⟩
            · exact absurd h hq
          · cases h; exact .inl rfl
        rcases finish_some e with ⟨v, w2, rfl, h1, rfl⟩ | ⟨e', w2, rfl, h1, rfl⟩
        · rcases hb _ _ h1 with rfl | ⟨y, rfl⟩
          · exact .inl ⟨[.call .user (.fn (.set s)) args, .ret .user v], by simp [World.app, World.note], fun _ => rfl⟩
          · exact .inr ⟨_, y, [.ret .user v], rfl, fun _ => rfl, fun _ => rfl⟩
        · rcases hb _ _ h1 with rfl | ⟨y, rfl⟩
          · exact .inl ⟨[.call .user (.fn (.set s)) args, .threw .user], by simp [World.app, World.note], fun _ => rfl⟩
          · exact .inr ⟨_, y, [.threw .user], rfl, fun _ => rfl, fun _ => rfl⟩
      rcases hb with ⟨l, rfl, h7⟩ | ⟨l1, y, l, rfl, h7, h8⟩
      · exact .inl ⟨_, app_app _ _ _, fun p => by rw [fnCalls_append, h7, h5]; rfl⟩
      · exact .inr ⟨l1, y, l ++ l2, app_app _ _ _, h7, fun p => by rw [fnCalls_append, h8, h5]; rfl⟩

/-- The effect of the delivery of the notification `e` to a quiet subscriber, from `w` to `w'`; `t` are the notifications after `e`, `l` the new events.
    The dependency, if `e` is for one, has a new value and is not pending. Then either no callback of a derived store is called, and nothing else changes; if the subscriber is a started derived store, another dependency of it is pending. Or the callback of the derived
    store with the period `p` is called, once, and maybe a value `y` is written to that store, which marks and notifies its subscribers `N`. -/
structure Iter (w w' : World) (e : Nat × Value) (t : List (Nat × Value)) (l : List Ev) : Prop where
  same : Same w w'
  vals : ∀ q j, (w'.per q).vals j = if (w.sub e.1).tgt = .dep q j then some e.2 else (w.per q).vals j
  what : (rest w' = t ∧ (∀ q j, (w'.per q).pending j = if (w.sub e.1).tgt = .dep q j then false else (w.per q).pending j) ∧ (∀ s, (w'.store s).value = (w.store s).value) ∧ (∀ q, fnCalls l q = []) ∧
      ∀ p i, (w.sub e.1).tgt = .dep p i → (w.per p).started = true → ∃ j, j < (w.deps p).length ∧ (w'.per p).pending j = true) ∨
    ∃ p i N y, (w.sub e.1).tgt = .dep p i ∧ (w.per p).started = true ∧ (∀ j, j < (w.deps p).length → j ≠ i → (w.per p).pending j = false) ∧ (∀ q, fnCalls l q = if q = p then [(List.range (w.deps p).length).map (w'.per p).vals] else []) ∧
      rest w' = t ++ N.map (·, y) ∧ (∀ q j, (w'.per q).pending j = true ↔ ((w.sub e.1).tgt ≠ .dep q j ∧ (w.per q).pending j = true) ∨ ∃ s, s ∈ N ∧ (w.sub s).tgt = .dep q j) ∧
      ((N = [] ∧ ∀ s, (w'.store s).value = (w.store s).value) ∨
        N = (if (w.store (w.per p).store).stop.isSome then (w.store (w.per p).store).subs else []) ∧ (w'.store (w.per p).store).value = y ∧ ∀ s, s ≠ (w.per p).store → (w'.store s).value = (w.store s).value)

/-- More events, and another cleanup function, are no difference for `Iter`. -/
theorem Iter.app {e : Nat × Value} {t : List (Nat × Value)} {l l2 : List Ev} (T : Iter w w' e t l) (h : ∀ p, fnCalls l2 p = []) : Iter w (w'.app l2) e t (l ++ l2) := by
  have hc : ∀ q, fnCalls (l ++ l2) q = fnCalls l q := fun q => by rw [fnCalls_append, h, List.append_nil]
  exact ⟨⟨T.same.sub, T.same.nsub, T.same.nper, T.same.nstore, T.same.store, T.same.per⟩, T.vals, by simp only [hc]; exact T.what⟩

theorem Iter.cleanup {e : Nat × Value} {t : List (Nat × Value)} {l : List Ev} (T : Iter w w' e t l) (p : Nat) (c : Option Value) : Iter w (w'.setCleanup p c) e t l := by
  have h : ∀ q, ((w'.setCleanup p c).per q).store = (w'.per q).store ∧ ((w'.setCleanup p c).per q).started = (w'.per q).started ∧ ((w'.setCleanup p c).per q).vals = (w'.per q).vals ∧ ((w'.setCleanup p c).per q).pending = (w'.per q).pending := by
    intro q; simp only [World.setCleanup, upd]; split
    · next e => subst e; exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨T.same.sub, T.same.nsub, T.same.nper, T.same.nstore, T.same.store, fun q => ?_⟩, fun q j => ?_, ?_⟩
  · rw [(h q).1, (h q).2.1]; exact T.same.per q
  · rw [(h q).2.2.1]; exact T.vals q j
  · simp only [h]; exact T.what

theorem rest_cons {e : Nat × Value} (h : w.queue[w.idx]? = some e) : rest w = e :: w.queue.drop (w.idx + 1) := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  unfold rest; rw [List.drop_eq_getElem_cons h1, h2]

/-- One notification of a delivery to quiet callbacks. -/
theorem iter {M : Nat → Prop} (I : Inv w) (Q : Quiet H M w) {sid : Nat} {v x : Value} (hq : w.queue[w.idx]? = some (sid, v)) {w1 : World}
    (h : run H k (.fire (.deliver sid) sid v) (w.pop.reach sid v) = some (.ok x, w1)) :
    ∃ l, w1.log = w.log ++ l ∧ Quiet H M w1 ∧ Iter w w1 (sid, v) (w.queue.drop (w.idx + 1)) l := by
  have hsid := (I.queue.queue _ (List.mem_of_getElem? hq)).1
  have hlen : w.idx + 1 ≤ w.queue.length := (List.getElem?_eq_some_iff.1 hq).1
  cases k with
  | zero => cases h
  | succ k =>
  rw [run] at h
  simp only [step] at h
  cases ht : (w.sub sid).tgt with
  | user f =>
    have e : w.pop.reach sid v = w.pop := by unfold World.reach; rw [show (w.pop.sub sid).tgt = _ from ht]
    rw [e, show (w.pop.sub sid).tgt = _ from ht] at h
    obtain ⟨l, rfl, h2, _⟩ := (mute_run Q.code k).1 false (Q.subs sid hsid f ht) (fun h => (nomatch h)) h
    refine ⟨_, rfl, Q.same ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩ Q.cleanup, ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, fun q j => by simp [ht]; rfl, .inl ⟨rfl, fun q j => by simp [ht]; rfl, fun _ => rfl, fun q => ?_, fun p i h => by simp [ht] at h⟩⟩
    simp only [fnCalls, List.filterMap_cons]; exact h2 q
  | dep p i =>
    have e : w.pop.reach sid v = w.pop.recv p i v := by unfold World.reach; rw [show (w.pop.sub sid).tgt = _ from ht]
    rw [e] at h
    rw [show ((w.pop.recv p i v).sub sid).tgt = _ from ht] at h
    dsimp only at h
    generalize hu : w.pop.recv p i v = u at h
    have R := recv_per w.pop p i v
    rw [hu] at R
    have hS : Same w u := by subst hu; exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun q => ⟨(R q 0).2.2.1, (R q 0).2.2.2.1⟩⟩
    have hv : ∀ q j, (u.per q).vals j = if (w.sub (sid, v).1).tgt = .dep q j then some (sid, v).2 else (w.per q).vals j := fun q j => by
      rw [(R q j).1]; dsimp only; rw [ht]; simp only [Target.dep.injEq]; rfl
    have hp : ∀ q j, (u.per q).pending j = if (w.sub (sid, v).1).tgt = .dep q j then false else (w.per q).pending j := fun q j => by
      rw [(R q j).2.1]; dsimp only; rw [ht]; simp only [Target.dep.injEq]; rfl
    have hr : rest u = w.queue.drop (w.idx + 1) ∧ u.queue = w.queue ∧ u.idx = w.idx + 1 := by subst hu; exact ⟨rfl, rfl, rfl⟩
    have hl : u.log = w.log ++ [.recv p i v] := by subst hu; rfl
    have hsv : ∀ s, (u.store s).value = (w.store s).value := by subst hu; exact fun _ => rfl
    have hQ : Quiet H M u := Q.same hS fun q c h => Q.cleanup q c (by rw [← h]; exact ((R q 0).2.2.2.2.2).symm)
    rw [(hS.per p).2] at h
    split at h
    · next hst =>
      -- sync
      cases k with
      | zero => cases h
      | succ k =>
      cases hn : u.isPending p with
      | true =>
        rw [run] at h; simp only [step, hn, ite_true] at h
        cases h
        refine ⟨_, hl, hQ, hS, hv, .inl ⟨hr.1, hp, hsv, fun _ => rfl, fun p' i' h' _ => ?_⟩⟩
        dsimp only at h'; rw [ht] at h'; cases h'
        simp only [World.isPending, List.any_eq_true, List.mem_range] at hn
        obtain ⟨j, h1, h2⟩ := hn
        exact ⟨j, by rw [hS.deps] at h1; exact h1, h2⟩
      | false =>
        obtain ⟨hpn, _⟩ := I.shape.dep sid hsid p i ht
        obtain ⟨_, hsn, ds, sg, f, au, hk⟩ := I.view.opened' p hpn
        have hk' : (u.store (u.per p).store).kind = .derived ds sg f au := by rw [(hS.per p).1, (hS.store _).1]; exact hk
        obtain ⟨k', ⟨_, _, _, h1, _⟩ | ⟨u1, y, u2, hc, h2, h3, h4⟩⟩ := sync_run h hk' hn
        · cases h1
        · -- the call of the cleanup function
          obtain ⟨l1, rfl, c1⟩ : ∃ l1, u1 = u.app l1 ∧ ∀ q, fnCalls l1 q = [] := by
            rcases hc with ⟨_, rfl⟩ | ⟨g, z, hg, hc⟩
            · exact ⟨[.sync p], rfl, fun _ => rfl⟩
            · obtain ⟨l, h5, h6, _⟩ := (mute_run Q.code k').1 false (hQ.cleanup p g hg) (fun h => (nomatch h)) hc
              exact ⟨[.sync p] ++ .call (.cleanup p) g [] :: l, by rw [h5]; simp [World.app, World.note], fun q => by simp only [fnCalls, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.nil_append]; exact h6 q⟩
          have hA : ∃ A : List Value, A = [if sg then (((u.app l1).per p).vals 0).getD .undef else .values p, .fn (.set (u.per p).store), .fn (.update (u.per p).store)] := ⟨_, rfl⟩
          obtain ⟨A, hA⟩ := hA
          rw [← hA] at h2
          have hel : u.elems p = (List.range (w.deps p).length).map (u.per p).vals := by simp only [World.elems, hS.deps]
          -- the calls
          have hcalls : ∀ {l2 : List Ev}, (∀ q, fnCalls l2 q = []) → ∀ q, fnCalls (l1 ++ .call (.fn p ((u.app l1).elems p)) f A :: l2) q =
              if q = p then [(List.range (w.deps p).length).map (u.per p).vals] else [] := by
            intro l2 h q
            rw [fnCalls_append, c1, List.nil_append, show Ev.call (.fn p ((u.app l1).elems p)) f A :: l2 = [Ev.call (.fn p ((u.app l1).elems p)) f A] ++ l2 from rfl, fnCalls_append, h, List.append_nil, show (u.app l1).elems p = u.elems p from rfl, hel]
            simp only [fnCalls, List.filterMap_cons, List.filterMap_nil]
            by_cases e : q = p
            · subst e; simp
            · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
          have pend' : ∀ q j, (w.sub (sid, v).1).tgt = .dep q j → (u.per q).pending j = false := fun q j h => by rw [hp, ite_eq_left h]
          have hoth : ∀ j, j < (w.deps p).length → j ≠ i → (w.per p).pending j = false := by
            intro j hj hne
            have h5 := hn
            simp only [World.isPending, List.any_eq_false, List.mem_range, Bool.not_eq_true, hS.deps] at h5
            have := h5 j hj
            rw [hp, ite_eq_right (by dsimp only; rw [ht]; intro h; cases h; exact hne rfl)] at this; exact this
          have noN : ∀ q j, (u.per q).pending j = true ↔ ((w.sub (sid, v).1).tgt ≠ .dep q j ∧ (w.per q).pending j = true) ∨ ∃ s, s ∈ ([] : List Nat) ∧ (w.sub s).tgt = .dep q j := by
            intro q j; rw [hp]; split
            · next e => simp [e]
            · next e => simp [e]
          have hrecv : ∀ {L : List Ev} (q : Nat), fnCalls ([.recv p i v] ++ L) q = fnCalls L q := fun _ => rfl
          -- the state after the events `L`, one of which is the call, and after a write that follows
          have keep : ∀ {L : List Ev}, (∀ q, fnCalls L q = if q = p then [(List.range (w.deps p).length).map (u.per p).vals] else []) → Iter w (u.app L) (sid, v) (w.queue.drop (w.idx + 1)) ([.recv p i v] ++ L) := by
            intro L hL
            exact ⟨⟨hS.sub, hS.nsub, hS.nper, hS.nstore, hS.store, hS.per⟩, hv, .inr ⟨p, i, [], .undef, ht, hst, hoth, fun q => hL q, by simp only [List.map_nil, List.append_nil]; exact hr.1, noN, .inl ⟨rfl, hsv⟩⟩⟩
          have write : ∀ {L : List Ev} (y : Value), (∀ q, fnCalls L q = if q = p then [(List.range (w.deps p).length).map (u.per p).vals] else []) →
              ∃ es, ((u.app L).publish (u.per p).store y).log = w.log ++ ([.recv p i v] ++ L ++ es) ∧ (∀ q, (((u.app L).publish (u.per p).store y).per q).cleanup = (u.per q).cleanup) ∧
                Iter w ((u.app L).publish (u.per p).store y) (sid, v) (w.queue.drop (w.idx + 1)) ([.recv p i v] ++ L ++ es) := by
            intro L y hL
            obtain ⟨N, P⟩ := published (u.app L) (u.per p).store y
            generalize (u.app L).publish (u.per p).store y = w1 at P ⊢
            obtain ⟨es, P1, P2, _⟩ := P.log
            have hs1 : ∀ s, (w1.store s).kind = (u.store s).kind ∧ (w1.store s).subs = (u.store s).subs ∧ (w1.store s).stop = (u.store s).stop ∧ (w1.store s).value = if s = (u.per p).store then y else (u.store s).value := by
              intro s; rw [P.store]; simp only [upd]; split
              · next e => subst e; exact ⟨rfl, rfl, rfl, rfl⟩
              · exact ⟨rfl, rfl, rfl, rfl⟩
            have hS1 : Same w w1 := hS.trans ⟨P.sub, P.nsub, P.nper, P.nstore, fun s => ⟨(hs1 s).1, (hs1 s).2.1, (hs1 s).2.2.1⟩, fun q => ⟨(P.per q).1, (P.per q).2.1⟩⟩
            have hvv : ∀ q, (w1.per q).vals = (u.per q).vals := fun q => (P.per q).2.2.1
            refine ⟨.wrote (u.per p).store y ((u.app L).store (u.per p).store).stop.isSome :: es, by rw [P1]; simp only [World.app, hl]; simp only [List.append_assoc], fun q => (P.per q).2.2.2.2, hS1, fun q j => by rw [hvv]; exact hv q j,
              .inr ⟨p, i, N, y, ht, hst, hoth, fun q => ?_, ?_, fun q j => ?_, .inr ⟨?_, ?_, fun s hs => ?_⟩⟩⟩
            · have : ∀ q, fnCalls (.wrote (u.per p).store y ((u.app L).store (u.per p).store).stop.isSome :: es) q = [] := by
                intro q; simp only [fnCalls, List.filterMap_cons, List.filterMap_eq_nil_iff]
                intro e he; obtain ⟨_, _, rfl⟩ := P2 e he; rfl
              rw [hvv, fnCalls_append, this, List.append_nil, hrecv]; exact hL q
            · unfold rest; rw [P.queue, P.idx]
              show List.drop u.idx (u.queue ++ _) = _
              rw [hr.2.1, hr.2.2, List.drop_append_of_le_length hlen]
            · rw [P.pend]
              have h6 := noN q j
              simp only [List.not_mem_nil, false_and, exists_false, or_false] at h6
              show (u.per q).pending j = true ∨ (∃ sid, sid ∈ N ∧ (u.sub sid).tgt = _) ↔ _
              rw [h6, hS.sub]
            · rw [P.live]
              show (if (u.store (u.per p).store).stop.isSome = true then (u.store (u.per p).store).subs else []) = _
              rw [(hS.per p).1, (hS.store _).2.1, (hS.store _).2.2]
            · rw [← (hS.per p).1, (hs1 _).2.2.2, ite_eq_left rfl]
            · rw [(hs1 s).2.2.2, ite_eq_right (by rw [(hS.per p).1]; exact hs), hsv]
          have hs' : (u.per p).store < u.nstore := by rw [hS.nstore, (hS.per p).1]; exact hsn
          have hqu : u.queue ≠ [] := by rw [hr.2.1]; intro h; rw [h] at hlen; simp at hlen
          cases au with
          | true =>
            obtain ⟨l2, rfl, c2, _⟩ := (mute_run Q.code k').1 false (hQ.fns _ hs' ds sg f hk') (fun h => (nomatch h)) h2
            cases y with
            | err e => cases (h3 e rfl).1
            | ok y =>
            have h4 := h4 y rfl
            simp only [ite_true] at h4
            rw [app_app] at h4
            rcases set_run h4 with ⟨_, _, h5⟩ | ⟨_, _, _, ⟨_, h5, _⟩ | ⟨_, _, _, h6, _⟩⟩
            · have T := keep (hcalls c2)
              rw [h5]
              exact ⟨_, by simp only [World.app, hl]; simp only [List.append_assoc], Q.same T.same hQ.cleanup, T⟩
            · obtain ⟨es, a1, a2, T⟩ := write y (hcalls c2)
              rw [h5]
              exact ⟨_, a1, Q.same T.same (fun q c h => hQ.cleanup q c (by rw [← a2]; exact h)), T⟩
            · exact absurd h6 hqu
          | false =>
            cases y with
            | err e => cases (h3 e rfl).1
            | ok y =>
            obtain ⟨_, h5, _, _⟩ := h4 y rfl
            -- the call of the manual callback
            obtain ⟨hy, hcall⟩ : Tame M y ∧ ((∃ l2, u2 = u.app (l1 ++ .call (.fn p ((u.app l1).elems p)) f A :: l2) ∧ ∀ q, fnCalls l2 q = []) ∨
                ∃ l2 y' l3, u2 = ((u.app (l1 ++ .call (.fn p ((u.app l1).elems p)) f A :: l2)).publish (u.per p).store y').app l3 ∧ (∀ q, fnCalls l2 q = []) ∧ ∀ q, fnCalls l3 q = []) := by
              cases k' with
              | zero => cases h2
              | succ k' =>
              rw [run] at h2; simp only [step] at h2
              rcases finish_some h2 with ⟨y0, w3, h6, h7, rfl⟩ | ⟨_, _, h6, _, _⟩
              rotate_left
              · cases h6
              cases h6
              split at h7
              rotate_left
              · cases h7
              split at h7
              rotate_left
              · cases h7
              next g _ =>
              obtain ⟨j, rfl, hj⟩ := hQ.manual _ hs' ds sg _ hk' g rfl
              cases k' with
              | zero => cases h7
              | succ k' =>
              rw [run] at h7; simp only [step] at h7
              obtain ⟨a1, a2⟩ := one_run (w := (u.app l1).note (.call (.fn p ((u.app l1).elems p)) (.fn (.user j)) A)) Q.code k' (hj A _ (by rw [hA]; rfl)) hqu h7
              refine ⟨a1 y rfl, a2.imp ?_ ?_⟩
              · rintro ⟨l, rfl, h8⟩
                exact ⟨l ++ [.ret (.fn p ((u.app l1).elems p)) y], by simp [World.app, World.note], fun q => by rw [fnCalls_append, h8]; rfl⟩
              · rintro ⟨la, y', lb, rfl, h8, h9⟩
                refine ⟨la, y', lb ++ [.ret (.fn p ((u.app l1).elems p)) y], ?_, h8, fun q => by rw [fnCalls_append, h9]; rfl⟩
                rw [show ((u.app l1).note (.call (.fn p ((u.app l1).elems p)) (.fn (.user j)) A)).app la = u.app (l1 ++ .call (.fn p ((u.app l1).elems p)) (.fn (.user j)) A :: la) by simp [World.app, World.note]]
                simp [World.app, World.note]
            have hcl : ∀ {W : World}, (∀ q, (W.per q).cleanup = (u.per q).cleanup) → ∀ q c, ((W.setCleanup p (if W.callable y then some y else none)).per q).cleanup = some c → Tame M c := by
              intro W hW q c h
              simp only [World.setCleanup, upd] at h
              split at h
              · dsimp only at h; split at h
                · cases h; exact hy
                · cases h
              · exact hQ.cleanup q c (by rw [← hW]; exact h)
            rcases hcall with ⟨l2, rfl, c2⟩ | ⟨l2, y', l3, rfl, c2, c3⟩
            · have T := (keep (hcalls c2)).cleanup p (if (u.app (l1 ++ .call (.fn p ((u.app l1).elems p)) f A :: l2)).callable y then some y else none)
              rw [h5]
              exact ⟨_, by simp only [World.app, World.setCleanup, hl]; simp only [List.append_assoc], Q.same T.same (hcl fun _ => rfl), T⟩
            · obtain ⟨es, a1, a2, T⟩ := write y' (hcalls c2)
              have T := (T.app c3).cleanup p (if (((u.app (l1 ++ .call (.fn p ((u.app l1).elems p)) f A :: l2)).publish (u.per p).store y').app l3).callable y then some y else none)
              rw [h5]
              refine ⟨_, ?_, Q.same T.same (hcl a2), T⟩
              show _ ++ l3 = _
              rw [a1]; simp only [List.append_assoc]
    · next hst =>
      cases h
      refine ⟨_, hl, hQ, hS, hv, .inl ⟨hr.1, hp, hsv, fun _ => rfl, fun p' i' h' h'' => ?_⟩⟩
      dsimp only at h'; rw [ht] at h'; cases h'
      exact absurd h'' hst

end Pkg20StdlibReactivity10
end SvelteStdlib
