/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: the requirements of sec-svelte-store and
  sec-store-writable-readable about `writable` and `readable`, for every program (`Reach`), every state in which
  a program calls a function of a store, and all callbacks.
-/
import SvelteStdlib.Pkg20StdlibReactivity09Trace

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)
open Pkg20StdlibReactivity08.Objects (toBool)
open Store (upd)

variable {H : Nat → List Val → List Ev → Code} {b n k : Nat} {w w' : World} {r : Res}

/-! ## Programs -/

/-- `w` is a state of a program between two changes. -/
def Reach (w : World) : Prop := ∃ nfn, Steps 0 0 (init nfn) w

theorem Reach.inv (h : Reach w) : Inv w := by obtain ⟨n, h⟩ := h; exact h.inv (init_inv n)

theorem Reach.steps (h : Reach w) (g : Steps b n w w') : Reach w' := by
  obtain ⟨m, h⟩ := h; exact ⟨m, h.trans (g.mono (Nat.zero_le _) (Nat.zero_le _))⟩

/-- A task that an algorithm performs in a state of a program leaves a state of the program. -/
theorem Reach.run (h : Reach w) {task : Task} (hp : Pre 0 0 w task) (g : run H k task w = some (r, w')) : Reach w' :=
  h.steps (run_steps k task h.inv (Nat.zero_le _) (Nat.zero_le _) hp g)

/-- The state after a program is a state of the program. -/
theorem main_reach {nfn : Nat} {c : Code} (h : runMain H k nfn c = some (r, w)) : Reach w :=
  Reach.run (task := .code c) ⟨nfn, .refl⟩ trivial h

/-- The state in which the steps of a called function start is a state of the program, and its store exists. -/
theorem call_reach (h : Reach w) {y : Why} {f : Val} {args : List Val} (hc : Can 0 0 w y f args) {g : Fn} (hg : w.fnOf f = some g) :
    Reach (w.note (.call y f args)) ∧ FnOK (w.note (.call y f args)) g := by
  have h1 := h.steps (.one (.call y f args hc))
  exact ⟨h1, h1.inv.fns f g hg⟩

theorem seg_eq {a l m : List Ev} (h : a ++ l = a ++ m) : l = m := List.append_cancel_left h

/-- Calls of `set`: the steps are StoreSet with the first argument, whatever the reason for the call is (user code, or an algorithm that got `set` as a callback). -/
theorem call_set {y : Why} {f : Val} {args : List Val} {s : Nat} (hf : w.fnOf f = some (.set s)) (h : run H k (.call y f args) w = some (r, w')) :
    ∃ j w1, run H j (.set s (arg args 0)) (w.note (.call y f args)) = some (r, w1) ∧ (w' = w1 ∨ (∃ e, r = .err e) ∧ w' = w1.note (.threw y)) := by
  obtain ⟨j, w1, rfl, h1, h2⟩ := call_inv h
  rcases h1 with ⟨h1, _⟩ | ⟨g, h1, h3⟩
  · rw [hf] at h1; cases h1
  · rw [hf] at h1; cases h1
    cases j with
    | zero => cases h3
    | succ j => exact ⟨j, w1, h3, h2.imp (fun ⟨_, _, h⟩ => h) fun ⟨e, h, h'⟩ => ⟨⟨e, h⟩, h'⟩⟩

/-- lib.store.writable.update: a call of `update(fn)` calls `fn` once, with the value of the store as its only argument; if it returns `x`, the rest is the call of StoreSet with `x`, as for `set(x)`
    (`call_set`), in the state that `fn` left; if it throws, so does `update`, and the store is not written. -/
theorem update_spec {y : Why} {f : Val} {args : List Val} {s : Nat} (hf : w.fnOf f = some (.update s)) (h : run H k (.call y f args) w = some (r, w')) :
    ∃ j w1 r1, run H j (.call (.upd s) (arg args 0) [(w.store s).value]) (w.note (.call y f args)) = some (r1, w1) ∧
      match r1 with
      | .err e => r = .err e ∧ w' = w1.note (.threw y)
      | .ok x => ∃ w2, run H j (.set s x) w1 = some (r, w2) ∧ (w' = w2 ∨ (∃ e, r = .err e) ∧ w' = w2.note (.threw y)) := by
  obtain ⟨j, w1, rfl, h1, h2⟩ := call_inv h
  rcases h1 with ⟨h1, _⟩ | ⟨g, h1, h3⟩
  · rw [hf] at h1; cases h1
  · rw [hf] at h1; cases h1
    cases j with
    | zero => cases h3
    | succ j =>
      simp only [run, step] at h3
      rcases andThen_some h3 with ⟨e, e1, rfl⟩ | ⟨x, w2, e1, e2⟩
      · rcases h2 with ⟨_, h2, _⟩ | ⟨e', h2, h4⟩
        · cases h2
        · cases h2; exact ⟨j, w1, _, e1, rfl, h4⟩
      · exact ⟨j, w2, _, e1, w1, e2, h2.imp (fun ⟨_, _, h⟩ => h) fun ⟨e, h, h'⟩ => ⟨⟨e, h⟩, h'⟩⟩

/-! ## SafeNotEqual -/

/-- lib.store.safe-not-equal, the values: a value replaces a primitive as a change exactly if it is not `===` to it and they are not both NaN; every value is a change of an object or a function. -/
theorem safeEq_spec (a b : Val) : (safeEq a b = false) ↔ (∃ o, a = .obj o) ∨ (strictEq a b = false ∧ ¬(a = .nan ∧ b = .nan)) := by
  cases a <;> simp [safeEq, strictEq, Val.zero]

/-- What `===` of the model is: the same value, except NaN; 0 and -0 are equal. -/
theorem strictEq_spec (a b : Val) : strictEq a b = true ↔ (a = b ∧ a ≠ .nan) ∨ (a.zero = true ∧ b.zero = true) := by
  simp [strictEq]

/-- lib.store.safe-not-equal, no change: the store is what it was and nothing is called. -/
theorem set_same {s : Nat} {v : Val} (h : run H k (.set s v) w = some (r, w')) (he : safeEq (w.store s).value v = true) : r = .ok .undef ∧ w' = w := by
  rcases set_inv h with ⟨_, h1, h2⟩ | ⟨ne, _⟩
  · exact ⟨h1, h2⟩
  · rw [he] at ne; cases ne

/-- Equal values that are not stored differ at most in the sign of 0. -/
theorem same_value {a b : Val} (h : safeEq a b = true) : a = b ∨ (a.zero = true ∧ b.zero = true) := by
  cases a <;> simp [safeEq, strictEq] at h ⊢ <;> first | exact h | exact h.symm | exact .inl h.symm | (rcases h with h | h; exact .inl h; exact .inr h)

/-! ## The object that writable and readable return -/

/-- lib.store.writable.shape: `writable(value, start)` returns an object whose own properties are the enumerable data properties `set`, `update` and `subscribe`, which are functions: those of a new store record with the value, whose
    [[Start]] is `start` or a function that does nothing, and to whose [[Start]] the functions `set` and `update` are passed (`subscribe_spec`). -/
theorem writable_shape (w : World) (v start : Val) : ∃ f g u, (w.writable v start).2.own (w.writable v start).1 = [("set", ⟨f, true, true, true⟩), ("update", ⟨g, true, true, true⟩), ("subscribe", ⟨u, true, true, true⟩)] ∧
    (w.writable v start).2.fnOf f = some (.set w.nstore) ∧ (w.writable v start).2.fnOf g = some (.update w.nstore) ∧ (w.writable v start).2.fnOf u = some (.subscribe w.nstore) ∧
    (w.writable v start).2.store w.nstore = ⟨v, if start = .undef then noopFn else start, none, [], f, g⟩ ∧ (w.writable v start).2.nstore = w.nstore + 1 ∧
    ∀ s, s ≠ w.nstore → (w.writable v start).2.store s = w.store s := by
  refine ⟨.obj w.next, .obj (w.next + 1), .obj (w.next + 2), ?_, ?_, ?_, ?_, ?_, rfl, fun s hs => ?_⟩
  · simp [World.writable, World.own, World.alloc, World.make, upd, dataProp]
  · simp only [World.writable, World.fnOf, World.alloc, World.make, upd]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · simp only [World.writable, World.fnOf, World.alloc, World.make, upd]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · simp only [World.writable, World.fnOf, World.alloc, World.make, upd]
    rw [ite_eq_right (by omega)]; simp
  · simp [World.writable, World.alloc, World.make, upd]
  · simp [World.writable, World.alloc, World.make, upd, hs]

/-- lib.store.readable: `readable(value, start)` returns an object whose only own property is `subscribe`; its value is the function `subscribe` that `writable(value, start)` creates in the same state, and the store
    record is the same, so that its calls are those of `subscribe_spec`, and start receives the functions `set` and `update` of that store. -/
theorem readable_shape (w : World) (v start : Val) : ∃ u, (w.readable v start).2.own (w.readable v start).1 = [("subscribe", ⟨u, true, true, true⟩)] ∧
    (w.writable v start).2.get (w.writable v start).1 "subscribe" = u ∧ (w.readable v start).2.fnOf u = some (.subscribe w.nstore) ∧
    (w.readable v start).2.store = (w.writable v start).2.store ∧ (w.readable v start).2.nstore = w.nstore + 1 ∧
    (w.readable v start).2.fnOf ((w.readable v start).2.store w.nstore).setFn = some (.set w.nstore) ∧
    (w.readable v start).2.fnOf ((w.readable v start).2.store w.nstore).updFn = some (.update w.nstore) := by
  have e : (w.writable v start).2.get (w.writable v start).1 "subscribe" = .obj (w.next + 2) := by
    simp [World.get, World.writable, World.own, World.alloc, World.make, upd, dataProp, List.lookup]
  refine ⟨.obj (w.next + 2), ?_, e, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [World.readable]; rw [e]; simp [World.own, World.alloc, upd, dataProp]
  · simp only [World.readable, World.writable, World.fnOf, World.alloc, World.make, upd]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · simp only [World.readable, World.writable, World.fnOf, World.alloc, World.make, upd, ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · simp only [World.readable, World.writable, World.fnOf, World.alloc, World.make, upd, ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-! ## When a store is started -/

theorem snoc_ind {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ a e, P a → P (a ++ [e])) (l : List α) : P l := by
  suffices ∀ (c a : List α), P a → P (a ++ c) from this l [] h0
  intro c
  induction c with
  | nil => intro a h; simpa using h
  | cons e c ih => intro a h; have := ih _ (h1 a e h); simpa using this

/-- `stopping` says that the last call of the stop function has not returned normally: it is running, or it threw. -/
theorem stopping_iff {l : List Ev} {s : Nat} (h : (look l s).stopping = true) : ∃ a f x c, l = a ++ .call (.stop s) f x :: c ∧ ∀ again, Ev.stopped s again ∉ c := by
  revert h
  refine snoc_ind (P := fun l => (look l s).stopping = true → ∃ a f x c, l = a ++ .call (.stop s) f x :: c ∧ ∀ again, Ev.stopped s again ∉ c) (by simp [look_nil]) (fun a e ih h => ?_) l
  by_cases h1 : ∃ f x, e = .call (.stop s) f x
  · obtain ⟨f, x, rfl⟩ := h1; exact ⟨a, f, x, [], rfl, by simp⟩
  · by_cases h2 : ∃ again, e = .stopped s again
    · obtain ⟨again, rfl⟩ := h2; rw [look_snoc] at h; simp [View.next] at h
    · have : (look a s).stopping = true := by
        rw [look_snoc] at h; unfold View.next at h
        split at h <;> (try split at h) <;> simp_all
      obtain ⟨a', f, x, c, rfl, h3⟩ := ih this
      refine ⟨a', f, x, c ++ [e], by simp, fun again hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact h3 _ hm
      · exact h2 ⟨again, (List.mem_singleton.1 hm).symm⟩

/-- `unstarted` says that the last call of the start function has not returned normally, or that the stop function added a subscriber to the store (after which [[Stop]] is null, step 6.b.ii of StoreSubscribe). -/
theorem unstarted_iff {l : List Ev} {s : Nat} (h : (look l s).unstarted = true) :
    ∃ a e c, l = a ++ e :: c ∧ ((∃ f x, e = .call (.start s) f x) ∨ e = .stopped s true) ∧ ∀ sid f, Ev.started s sid f ∉ c := by
  revert h
  refine snoc_ind (P := fun l => (look l s).unstarted = true → ∃ a e c, l = a ++ e :: c ∧ ((∃ f x, e = .call (.start s) f x) ∨ e = .stopped s true) ∧ ∀ sid f, Ev.started s sid f ∉ c) (by simp [look_nil]) (fun a e ih h => ?_) l
  by_cases h1 : (∃ f x, e = .call (.start s) f x) ∨ e = .stopped s true
  · exact ⟨a, e, [], rfl, h1, by simp⟩
  · by_cases h2 : ∃ sid f, e = .started s sid f
    · obtain ⟨sid, f, rfl⟩ := h2; rw [look_snoc] at h; simp [View.next] at h
    · have : (look a s).unstarted = true := by
        rw [look_snoc] at h; unfold View.next at h
        split at h <;> (try split at h) <;> simp_all
      obtain ⟨a', e', c, rfl, h4, h3⟩ := ih this
      refine ⟨a', e', c ++ [e], by simp, h4, fun sid f hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact h3 _ _ hm
      · exact h2 ⟨sid, f, (List.mem_singleton.1 hm).symm⟩

/-- [[Stop]] is what the last `started` event says. -/
theorem stop_started {l : List Ev} {s : Nat} {f : Val} (h : (look l s).stop = some f) : ∃ a sid c, l = a ++ .started s sid f :: c ∧ (∀ x g, Ev.started s x g ∉ c) ∧ ∀ again, Ev.stopped s again ∉ c := by
  revert h
  refine snoc_ind (P := fun l => (look l s).stop = some f → ∃ a sid c, l = a ++ .started s sid f :: c ∧ (∀ x g, Ev.started s x g ∉ c) ∧ ∀ again, Ev.stopped s again ∉ c) (by simp [look_nil]) (fun a e ih h => ?_) l
  by_cases h1 : ∃ sid g, e = .started s sid g
  · obtain ⟨sid, g, rfl⟩ := h1
    rw [look_snoc] at h; simp [View.next] at h; subst h
    exact ⟨a, sid, [], rfl, by simp, by simp⟩
  · by_cases h2 : ∃ again, e = .stopped s again
    · obtain ⟨again, rfl⟩ := h2; rw [look_snoc] at h; simp [View.next] at h
    · have : (look a s).stop = some f := by
        rw [look_snoc] at h; unfold View.next at h
        split at h <;> (try split at h) <;> simp_all
      obtain ⟨a', sid, c, rfl, h3, h4⟩ := ih this
      refine ⟨a', sid, c ++ [e], by simp, fun x g hm => ?_, fun again hm => ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · exact h3 _ _ hm
        · exact h1 ⟨x, g, (List.mem_singleton.1 hm).symm⟩
      · rcases List.mem_append.1 hm with hm | hm
        · exact h4 _ hm
        · exact h2 ⟨again, (List.mem_singleton.1 hm).symm⟩

/-- A store has subscribers and no call of its start or stop function is running or threw (`stopping_iff`, `unstarted_iff`): then it is started. Without subscribers it is not. -/
theorem started_iff (R : Reach w) {s : Nat} (h1 : (look w.log s).stopping = false) (h2 : (look w.log s).unstarted = false) : (w.store s).stop ≠ none ↔ (w.store s).subs ≠ [] := by
  constructor
  · intro h h'; have := R.inv.idle s h h'; rw [h1] at this; cases this
  · intro h h'; have := R.inv.open_ s h' h; rw [h2] at this; cases this

/-- lib.store.writable.start: in the log of every program, start is called with the functions `set` and `update` of the store immediately after a subscriber joined a store that had none, and only then. -/
theorem start_calls (R : Reach w) : (∀ a s f args c, w.log = a ++ .call (.start s) f args :: c →
      ∃ a' sid r i v set update, a = a' ++ [.join s sid r i] ∧ (look a' s).subs = [] ∧ .made s v f set update ∈ a' ∧ args = [set, update] ∧ w.fnOf set = some (.set s) ∧ w.fnOf update = some (.update s)) ∧
    ∀ a s sid r i c, w.log = a ++ .join s sid r i :: c → (look a s).subs = [] → ∃ f args c', c = .call (.start s) f args :: c' := by
  refine ⟨fun a s f args c h => ?_, R.inv.follows⟩
  obtain ⟨a', sid, r, i, v, set, update, rfl, h2, h3, h4⟩ := R.inv.legal.at h
  have h3 : Ev.made s v f set update ∈ a' := by simpa using h3
  have hm : Ev.made s v f set update ∈ w.log := by rw [h]; simp [h3]
  obtain ⟨⟨v', m⟩, m2, m3⟩ := R.inv.made s (R.inv.madeLt _ _ _ _ _ hm)
  have : set = (w.store s).setFn ∧ update = (w.store s).updFn := by
    obtain ⟨p, q, e⟩ := List.append_of_mem hm
    have := made_once R.inv.legal (a := p ++ [.made s v f set update]) (c := q) (by rw [e]; simp) (hm := (List.mem_append_right _ List.mem_cons_self : Ev.made s v f set update ∈ p ++ [.made s v f set update]))
    rw [e] at m
    rcases List.mem_append.1 m with m | m
    · exact absurd m ((R.inv.legal.at e) _ _ _ _)
    · rcases List.mem_cons.1 m with m | m
      · cases m; exact ⟨rfl, rfl⟩
      · exact absurd m (this _ _ _ _)
  exact ⟨a', sid, r, i, v, set, update, rfl, h2, h3, h4, by rw [this.1]; exact m2, by rw [this.2]; exact m3⟩

/-! ## Calls of subscribe -/

/-- The call of the start function in StoreSubscribe: its events, without `started` of this store and without the call of the run callback. -/
theorem start_segment (R : Reach w) {s : Nat} {f i : Val} (hs : s < w.nstore) (h0 : (w.store s).subs = []) {j : Nat} {w0 : World}
    (h : run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f i) = some (r, w0)) :
    ∃ S, w0.log = w.log ++ .join s w.nsub f i :: .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: S ∧ (∀ x g, Ev.started s x g ∉ S) ∧ (∀ g a, Ev.call (.first w.nsub) g a ∉ S) ∧
      w.nsub ∈ (w0.store s).subs := by
  obtain ⟨st, st2⟩ := start_steps (b := 0) (n := 0) (fun m _ => run_steps m) R.inv hs h0 h
  obtain ⟨S, h1, h2⟩ := st2.seg
  have h1 : w0.log = w.log ++ .join s w.nsub f i :: .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: S := by rw [h1]; simp [World.note, World.join]
  have I0 : Inv w0 := st2.inv (st.inv R.inv)
  have nf : ∀ g a, Ev.call (.first w.nsub) g a ∉ S := fun g a hm => absurd (h2 _ hm) (Nat.not_succ_le_self _)
  have nl : ∀ g a, Ev.call (.first w.nsub) g a ∉ w0.log := by
    intro g a hm; rw [h1] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact Nat.lt_irrefl _ (R.inv.firstLt _ _ _ hm)
    · simp at hm; exact nf _ _ hm
  have L : ∀ S1 S2, S = S1 ++ S2 → w.nsub ∈ (look (w.log ++ .join s w.nsub f i :: .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: S1) s).subs := by
    intro S1 S2 e
    rw [look_cons]
    refine stays (fun hm => ?_) _ (by rw [look_snoc]; simp [View.next])
    have hm : Ev.leave s w.nsub ∈ S1 := by simpa using hm
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
    obtain ⟨_, g, a, h3⟩ := I0.legal.at (a := w.log ++ .join s w.nsub f i :: .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: p) (e := .leave s w.nsub) (c := q ++ S2) (by rw [h1, e]; simp)
    exact nl g a (by rw [h1, e]; simp at h3 ⊢; grind)
  refine ⟨S, h1, fun x g hm => ?_, nf, ?_⟩
  · have hx : w.nsub + 1 ≤ x := h2 _ hm
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
    obtain ⟨a1, r', i', a2, e, h3⟩ := I0.legal.at (a := w.log ++ .join s w.nsub f i :: .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: p) (e := .started s x g) (c := q) (by rw [h1]; simp)
    have jx : ∀ r i, Ev.join s x r i ∉ w.log := fun r i hm => by have := (R.inv.joinLt _ _ _ _ hm).1; omega
    rcases split_two e with ⟨_, e1, _⟩ | ⟨m, e1⟩ | ⟨m, e1⟩
    · cases e1; omega
    · -- the record `x` joins after this one
      rw [e1] at e
      have e2 : .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: p = m ++ .join s x r' i' :: a2 := by simpa using e
      cases m with
      | nil => cases e2
      | cons z m =>
        simp at e2; obtain ⟨rfl, rfl⟩ := e2
        have := L m (.join s x r' i' :: a2 ++ .started s x g :: q) (by simp)
        rw [e1] at h3; rw [h3] at this; cases this
    · exact jx r' i' (by rw [e1]; simp)
  · have := L S [] (by simp)
    rw [← h1, (I0.view s).2.1] at this; exact this

/-- lib.store.writable.initial, lib.store.writable.start, lib.store.writable.start-set, lib.store.writable.idle-set: what a call of `subscribe(run, invalidate)` does, for every store of a program, all callbacks and every bound of the depth.
    Either the start function threw, and `subscribe` throws. Or the events are: the record joins; if the store had no subscriber, start is called with `set` and `update`, and [[Stop]] is set; then `run` is called with
    the value that the store has at that time, when the record is subscribed already. The run callback is not called in this way before or after that. Then `subscribe` throws what `run` threw, or returns
    a new function, the unsubscriber of the record. -/
theorem subscribe_spec (R : Reach w) {s : Nat} {f i : Val} (hs : s < w.nstore) (h : run H k (.sub s f i) w = some (r, w')) :
    ((w.store s).subs = [] ∧ (∃ e, r = .err e) ∧ Ev.threw (.start s) ∈ w'.log) ∨
    ∃ S T x, w'.log = w.log ++ .join s w.nsub f (invOr i) :: (S ++ .call (.first w.nsub) f [x] :: T) ∧
      x = (look (w.log ++ .join s w.nsub f (invOr i) :: S) s).val ∧ w.nsub ∈ (look (w.log ++ .join s w.nsub f (invOr i) :: S) s).subs ∧
      (∀ g a, Ev.call (.first w.nsub) g a ∉ w.log ∧ Ev.call (.first w.nsub) g a ∉ S ∧ Ev.call (.first w.nsub) g a ∉ T) ∧
      ((w.store s).subs ≠ [] → S = []) ∧
      ((w.store s).subs = [] → ∃ S' y j w0, S = .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: (S' ++ [.started s w.nsub (stopOr y)]) ∧ (∀ x g, Ev.started s x g ∉ S') ∧
        run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f (invOr i)) = some (.ok y, w0)) ∧
      ((∃ e, r = .err e ∧ Ev.threw (.first w.nsub) ∈ T) ∨ ∃ u, r = .ok u ∧ w'.fnOf u = some (.unsub s w.nsub)) := by
  have nf0 : ∀ g a, Ev.call (.first w.nsub) g a ∉ w.log := fun g a hm => Nat.lt_irrefl _ (R.inv.firstLt _ _ _ hm)
  rcases sub_inv h with ⟨h0, e, j, hj, h1, rfl⟩ | ⟨w1, j, hj, h1, h2⟩
  · obtain ⟨l, h3, _, h4⟩ := run_fifo j _ h1
    exact .inl ⟨h0, ⟨e, rfl⟩, by rw [h3]; exact List.mem_append_right _ (h4 _ _ _ _ rfl rfl)⟩
  · right
    have A : ∃ S, w1.log = w.log ++ .join s w.nsub f (invOr i) :: S ∧ Steps 0 0 w w1 ∧ w.nsub ∈ (w1.store s).subs ∧ (∀ g a, Ev.call (.first w.nsub) g a ∉ S) ∧ ((w.store s).subs ≠ [] → S = []) ∧
        ((w.store s).subs = [] → ∃ S' y j w0, S = .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: (S' ++ [.started s w.nsub (stopOr y)]) ∧ (∀ x g, Ev.started s x g ∉ S') ∧
        run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f (invOr i)) = some (.ok y, w0)) ∧ w1.sub w.nsub = ⟨s, f, invOr i⟩ ∧ w.nsub < w1.nsub := by
      rcases h1 with ⟨h0, y, w0, h1, rfl⟩ | ⟨h0, rfl⟩
      · obtain ⟨S, h3, h4, h5, h6⟩ := start_segment R hs h0 h1
        obtain ⟨st, st2⟩ := start_steps (b := 0) (n := 0) (fun m _ => run_steps m) R.inv hs h0 h1
        have st3 : Steps 0 0 w w0 := (Steps.one st).trans (st2.mono (Nat.zero_le _) (Nat.zero_le _))
        refine ⟨.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] :: (S ++ [.started s w.nsub (stopOr y)]), by simp only [World.begin]; rw [h3]; simp,
          st3.tail (.begin s w.nsub _ (Nat.lt_of_lt_of_le hs st3.grow.nstore) (List.ne_nil_of_mem h6) (Nat.zero_le _) ⟨_, _, _, _, h3, by rw [(R.inv.view s).2.1]; exact h0⟩), ?_, by simpa using h5, fun h => absurd h0 h,
          fun _ => ⟨S, y, j, w0, rfl, h4, h1⟩, ?_, ?_⟩
        · simpa [World.begin, upd] using h6
        · show w0.sub w.nsub = _
          rw [st2.grow.sub w.nsub (Nat.lt_succ_self _)]; simp [World.note, World.join]
        · exact st2.grow.nsub
      · exact ⟨[], rfl, .one (.join s f _ hs h0), by simp [World.join], by simp, fun _ => rfl, fun h => absurd h h0, by simp [World.join], Nat.lt_succ_self _⟩
    obtain ⟨S, a1, a2, a3, a4, a5, a6, a7, a8⟩ := A
    have R1 := R.steps a2
    have nl : ∀ g a, Ev.call (.first w.nsub) g a ∉ w1.log := by
      intro g a hm; rw [a1] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact nf0 _ _ hm
      · simp at hm; exact a4 _ _ hm
    have can : Can 0 w.nsub w1 (.first w.nsub) f [(w1.store s).value] := ⟨Nat.le_refl _, a8, by rw [a7], by rw [a7], nl⟩
    have s1 : Step 0 w.nsub w1 (w1.note (.call (.first w.nsub) f [(w1.store s).value])) := .call _ _ _ can
    have key : ∀ {r2 w2}, run H j (.call (.first w.nsub) f [(w1.store s).value]) w1 = some (r2, w2) →
        ∃ T, w2.log = w1.log ++ .call (.first w.nsub) f [(w1.store s).value] :: T ∧ ∀ g a, Ev.call (.first w.nsub) g a ∉ T := by
      intro r2 w2 h
      obtain ⟨T, h1, h2⟩ := (call_steps (b := 0) (n := w.nsub + 1) (fun m _ => run_steps m) (s1.inv R1.inv) (Nat.zero_le _) a8 h).seg
      exact ⟨T, by rw [h1]; simp [World.note], fun g a hm => absurd (h2 _ hm) (Nat.not_succ_le_self _)⟩
    have v1 := R1.inv.view s
    rw [a1] at v1
    rcases h2 with ⟨e, h2, rfl⟩ | ⟨x, w2, h2, rfl, rfl⟩
    · obtain ⟨T, h3, h4⟩ := key h2
      refine ⟨S, T, _, by rw [h3, a1]; simp, v1.1.symm, by rw [v1.2.1]; exact a3, fun g a => ⟨nf0 g a, a4 g a, h4 g a⟩, a5, a6, .inl ⟨e, rfl, ?_⟩⟩
      obtain ⟨l, h5, _, h6⟩ := run_fifo j _ h2
      have h6 := h6 _ _ _ _ rfl rfl
      rw [h5] at h3; rw [seg_eq h3] at h6
      simpa using h6
    · obtain ⟨T, h3, h4⟩ := key h2
      refine ⟨S, T, _, by show w2.log = _; rw [h3, a1]; simp, v1.1.symm, by rw [v1.2.1]; exact a3, fun g a => ⟨nf0 g a, a4 g a, h4 g a⟩, a5, a6, .inr ⟨_, rfl, ?_⟩⟩
      simp [World.fnOf, World.alloc, upd]

/-- lib.store.writable.initial: whether the store is started when `subscribe` makes the first call of the run callback, where `S` are the events of the start function (`subscribe_spec`): always if the subscriber was the first one; otherwise if it was started before the call of `subscribe`, that is, unless
    `subscribe` was called while start runs, or after the cases of `unstarted_iff`. In a started store a `set` by the run callback notifies the new subscriber, which is subscribed then (`set_notifies`). -/
theorem first_call_started (R : Reach w) {s : Nat} {f i : Val} {S : List Ev} (h1 : (w.store s).subs ≠ [] → S = []) (h2 : (w.store s).subs = [] → ∃ S' sid g, S = S' ++ [.started s sid g]) :
    (look (w.log ++ .join s w.nsub f i :: S) s).stop ≠ none ↔ (w.store s).subs = [] ∨ (w.store s).stop ≠ none := by
  by_cases h0 : (w.store s).subs = []
  · obtain ⟨S', sid, g, rfl⟩ := h2 h0
    have : w.log ++ .join s w.nsub f i :: (S' ++ [.started s sid g]) = (w.log ++ .join s w.nsub f i :: S') ++ [.started s sid g] := by simp
    rw [this, look_snoc]
    simp [View.next, h0]
  · rw [h1 h0, look_snoc]
    simp [View.next, h0, (R.inv.view s).2.2]

/-- lib.store.writable.start-set: a set of the store that starts while start runs (before `started`) is never delivered: no notification of it is ever enqueued, in no continuation of the program. The condition `h0` says that
    [[Stop]] was null when the subscriber joined; it holds unless a call of the stop function is running or threw (`started_iff`). With `subscribe_spec`, the first call of the run callback has the last value that was set (`look_val`). -/
theorem start_set_silent {a S c : List Ev} {s sid : Nat} {f i st : Val} {args : List Val} (L : Legal (a ++ .join s sid f i :: .call (.start s) st args :: (S ++ c))) (h0 : (look a s).stop = none)
    (hS : ∀ x g, Ev.started s x g ∉ S) {t : Nat} (h1 : a.length ≤ t) (h2 : t < a.length + 2 + S.length) {y : Nat} {v g j : Val} (hy : Ev.join s y g j ∈ a ++ .join s sid f i :: .call (.start s) st args :: (S ++ c)) :
    Ev.enq t y v ∉ a ++ .join s sid f i :: .call (.start s) st args :: (S ++ c) ∧ ∀ g x, Ev.call (.deliver t y) g x ∉ a ++ .join s sid f i :: .call (.start s) st args :: (S ++ c) := by
  have N : ∀ v, Ev.enq t y v ∉ a ++ .join s sid f i :: .call (.start s) st args :: (S ++ c) := by
    intro v hm
    generalize hl : a ++ .join s sid f i :: .call (.start s) st args :: (S ++ c) = l at *
    obtain ⟨p, q, e⟩ := List.append_of_mem hm
    obtain ⟨_, _, i', _, h4, _⟩ := L.at e
    obtain ⟨p1, p2, rfl⟩ := List.append_of_mem h4
    obtain ⟨_, s', r', w', h5, _, h7, h8, _⟩ := L.at (a := p1) (e := .call (.inv t y) i' []) (c := p2 ++ .enq t y v :: q) (by rw [e]; simp)
    obtain ⟨rfl, _, _⟩ := join_unique L hy (by rw [e]; simp [h5] : Ev.join s' y r' i' ∈ l)
    have lt := (List.getElem?_eq_some_iff.1 h7).1
    have e1 : p1.take t = l.take t := by rw [e]; simp [List.take_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)]
    rw [e1] at h8
    apply h8
    have e2 : l.take t = a ++ (.join s sid f i :: .call (.start s) st args :: S).take (t - a.length) := by
      rw [← hl, show a ++ .join s sid f i :: .call (.start s) st args :: (S ++ c) = a ++ ((.join s sid f i :: .call (.start s) st args :: S) ++ c) by simp, List.take_append, List.take_of_length_le h1,
        List.take_append_of_le_length (by simp; omega)]
    rw [e2]
    refine look_stop (fun x g hm => ?_) a h0
    have := List.mem_of_mem_take hm
    simp at this; exact hS _ _ this
  refine ⟨N v, fun g x hm => ?_⟩
  obtain ⟨p, q, e⟩ := List.append_of_mem hm
  obtain ⟨_, _, v', _, h4, _⟩ := L.at e
  exact N v' (by rw [e]; exact List.mem_append_left _ h4)

end Pkg20StdlibReactivity09
end SvelteStdlib
