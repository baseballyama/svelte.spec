/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the store that `spring` and `tweened` return
  (sec-motion-legacy-stores): one writable store of the machine of Store.lean, whose `set` only the motion performs.

  `Out` is that store with the values that were written to it. The subscribers log the values that they get. The theorems say what
  every operation does to the log of every subscriber: a subscriber gets the value when it subscribes, and then every written value
  that is SafeNotEqual to the one before it.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.StoreProofs

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Store

variable {V : Type}

/-- One store, `writable(v)` (sec-store-writable), whose subscriber callbacks do nothing but log. (sec-motion-legacy-stores) -/
def cfg (sn : V → V → Bool) (v : V) : Cfg V :=
  { n := 1, kind := fun _ => .writable v [] false, cb := fun _ _ => [], safeNeq := sn }

/-- The store of a motion, with SafeNotEqual, the initial value, and the values written to it so far. (sec-motion-legacy-stores) -/
structure Out (V : Type) where
  sn : V → V → Bool
  init : V
  st : St V
  writes : List V

/-- The store that `writable(v)` creates. (sec-motion-legacy-stores) -/
def Out.new (sn : V → V → Bool) (v : V) : Out V := ⟨sn, v, Store.init (cfg sn v), []⟩

/-- Performs an action of user code on the store, with everything that it causes. The fuel suffices (`Good`). (sec-svelte-store) -/
def Out.act [Inhabited V] (o : Out V) (a : Act V) : St V :=
  (Store.run (cfg o.sn o.init) ((o.st.store 0).subs.length + 3) o.st [.act a]).1

/-- "Perform the store's set with v": StoreSet (sec-storeset). (sec-legacy-spring, sec-legacy-tweened) -/
def Out.write [Inhabited V] (o : Out V) (v : V) : Out V := { o with st := o.act (.set 0 v), writes := o.writes ++ [v] }

/-- `store.subscribe(run)` with a callback that logs its calls (sec-storesubscribe). -/
def Out.subscribe [Inhabited V] (o : Out V) : Out V := { o with st := o.act (.subscribe 0 0) }

/-- A call of the function that the `h`-th call of `subscribe` returned. (sec-storesubscribe) -/
def Out.unsubscribe [Inhabited V] (o : Out V) (h : Nat) : Out V := { o with st := o.act (.unsubscribe h) }

/-- The value of the store. (sec-store-records) -/
def Out.value (o : Out V) : V := (o.st.store 0).value

/-- The number of calls of `subscribe` so far; the next one gets this number. -/
def Out.count (o : Out V) : Nat := o.st.users.length

/-- The value of an event that is a call of the `h`-th subscriber. (sec-storeset) -/
def callOf (h : Nat) : Ev V → Option V
  | .call h' _ v => if h' = h then some v else none
  | _ => none

/-- The values with which the `h`-th subscriber was called, in order. (sec-storeset) -/
def Out.got (o : Out V) (h : Nat) : List V := o.st.log.filterMap (callOf h)

/-- Whether the `h`-th subscriber is subscribed. (sec-store-records) -/
def Out.live (o : Out V) (h : Nat) : Prop := ∃ sid, o.st.users[h]? = some (some sid) ∧ sid ∈ (o.st.store 0).subs

/-- Of the values `ws` written one after the other to a store with the value `v`, those that change it: the ones that are SafeNotEqual
    to the value at that time. (sec-storeset) -/
def changes (sn : V → V → Bool) : V → List V → List V
  | _, [] => []
  | v, w :: ws => if sn v w then w :: changes sn w ws else changes sn v ws

/-- The value of a store with the value `v` after the values `ws` were written to it. (sec-storeset) -/
def stored (sn : V → V → Bool) (v : V) (ws : List V) : V := ws.foldl (fun v w => if sn v w then w else v) v

/-! ### The invariant -/

/-- No notification waits, and every subscription is that of one call of `subscribe`. (sec-store-records) -/
structure Good (o : Out V) : Prop where
  queue : o.st.queue = []
  idx : o.st.dIdx = 0
  started : (o.st.store 0).subs ≠ [] → (o.st.store 0).started = true
  nodup : (o.st.store 0).subs.Nodup
  subs : ∀ sid ∈ (o.st.store 0).subs, sid < o.st.nSubs
  users : ∀ (h : Nat) s, o.st.users[h]? = some s → ∃ sid, s = some sid ∧ sid < o.st.nSubs ∧ o.st.sub sid = ⟨0, .user 0 h⟩
  named : ∀ sid < o.st.nSubs, ∃ h : Nat, o.st.users[h]? = some (some sid)
  log : ∀ h ≥ o.count, o.got h = []

theorem good_new (sn : V → V → Bool) (v : V) : Good (Out.new sn v) :=
  ⟨rfl, rfl, by simp [Out.new, Store.init], by simp [Out.new, Store.init], by simp [Out.new, Store.init], by simp [Out.new, Store.init], by simp [Out.new, Store.init],
    fun _ _ => rfl⟩

/-- The subscription ids and the numbers of the subscribers determine each other. -/
theorem Good.name {o : Out V} (g : Good o) {sid : Nat} (hs : sid < o.st.nSubs) :
    ∃ h : Nat, o.st.users[h]? = some (some sid) ∧ o.st.sub sid = ⟨0, .user 0 h⟩ := by
  obtain ⟨h, hh⟩ := g.named sid hs
  obtain ⟨sid', e, _, q⟩ := g.users h _ hh
  cases e; exact ⟨h, hh, q⟩

theorem Good.inj {o : Out V} (g : Good o) {h h' sid : Nat} (a : o.st.users[h]? = some (some sid)) (b : o.st.users[h']? = some (some sid)) :
    h = h' := by
  obtain ⟨_, e, _, q⟩ := g.users h _ a
  obtain ⟨_, e', _, q'⟩ := g.users h' _ b
  cases e; cases e'; rw [q] at q'; injection q' with _ q'; injection q'

/-! ### Deliveries -/

/-- The number of the subscriber of a subscription. -/
def hOf (σ : St V) (sid : Nat) : Nat :=
  match (σ.sub sid).kind with
  | .user _ h => h
  | _ => 0

theorem notify_users (l : List Nat) (σ : St V) (v : V) (hu : ∀ sid ∈ l, ∃ h, σ.sub sid = ⟨0, .user 0 h⟩) :
    l.foldl (fun σ sid => notify σ sid v) σ =
      { σ with queue := σ.queue ++ l.map (fun s => (s, v)), enq := σ.enq ++ l.map (fun s => (s, v)) } := by
  induction l generalizing σ with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h, ha⟩ := hu a (by simp)
    have e : notify σ a v = { σ with queue := σ.queue ++ [(a, v)], enq := σ.enq ++ [(a, v)] } := by simp [notify, ha]
    have q := ih (notify σ a v) (fun s hs => by rw [e]; exact hu s (by simp [hs]))
    rw [List.foldl_cons]
    refine Eq.trans q ?_
    rw [e]; simp

/-- Step 7 of StoreSet delivers every notification of the queue in order and empties it. (sec-storeset) -/
theorem deliver_all [Inhabited V] (sn : V → V → Bool) (v0 v : V) (rest : List Nat) (σ : St V) (f : Nat)
    (hq : σ.queue.drop σ.dIdx = rest.map (fun s => (s, v))) (hu : ∀ sid ∈ rest, ∃ h, σ.sub sid = ⟨0, .user 0 h⟩) :
    ∃ d, Store.run (cfg sn v0) (rest.length + 1 + f) σ [.deliver] =
      ({ σ with queue := [], dIdx := 0, dlv := d, log := σ.log ++ rest.map fun s => .call (hOf σ s) 0 v }, []) := by
  induction rest generalizing σ with
  | nil =>
    refine ⟨σ.dlv, ?_⟩
    have h : σ.queue[σ.dIdx]? = none := by
      rw [List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.1 (by simpa using hq)
    rw [show [].length + 1 + f = f + 1 by simp; omega]
    have stop : ∀ (n : Nat) (τ : St V), Store.run (cfg sn v0) n τ [] = (τ, []) := fun n τ => by cases n <;> rfl
    simp only [Store.run, Store.step, h, stop]
    simp
  | cons a l ih =>
    obtain ⟨h, ha⟩ := hu a (by simp)
    have hget : σ.queue[σ.dIdx]? = some (a, v) := by
      have := congrArg (·[0]?) hq
      simpa using this
    have hdrop : σ.queue.drop (σ.dIdx + 1) = l.map (fun s => (s, v)) := by
      have := congrArg (List.drop 1) hq
      simpa [List.drop_drop, Nat.add_comm] using this
    obtain ⟨d, e⟩ := ih { σ with dIdx := σ.dIdx + 1, dlv := σ.dlv ++ [(a, v)], log := σ.log ++ [.call h 0 v] } hdrop
      (fun s hs => hu s (by simp [hs]))
    refine ⟨d, ?_⟩
    rw [show (a :: l).length + 1 + f = (l.length + 1 + f) + 1 by simp; omega]
    simp only [Store.run, Store.step, hget, callRun, ha, cfg, List.map_nil, List.nil_append]
    simp only [cfg] at e
    rw [e]
    have : hOf σ a = h := by simp [hOf, ha]
    simp only [List.map_cons, this, List.append_assoc, List.singleton_append]
    rfl

theorem run_nil [Inhabited V] (c : Cfg V) (n : Nat) (τ : St V) : Store.run c n τ [] = (τ, []) := by cases n <;> rfl

theorem run_step [Inhabited V] {c : Cfg V} {n : Nat} {σ σ' : St V} {k k' : List (Ctl V)} (e : Store.step c σ k = some (σ', k')) :
    Store.run c (n + 1) σ k = Store.run c n σ' k' := by simp only [Store.run, e]

/-! ### Writing -/

theorem filterMap_calls (l : List Nat) (f : Nat → Nat) (h : Nat) (v : V) :
    (l.map fun s => Ev.call (f s) 0 v).filterMap (callOf h) = (l.filter (fun s => f s == h)).map fun _ => v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filterMap_cons, callOf, ih, List.filter_cons]
    by_cases e : f a = h <;> simp [e]

theorem filter_one {l : List Nat} (hn : l.Nodup) (p : Nat → Bool) (h : ∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) :
    l.filter p = [] ∨ ∃ x ∈ l, p x = true ∧ l.filter p = [x] := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    cases ha : p a with
    | false =>
      rcases ih hn.2 (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])) with e | ⟨x, hx, hp, e⟩
      · exact .inl (by simp [ha, e])
      · exact .inr ⟨x, by simp [hx], hp, by simp [ha, e]⟩
    | true =>
      refine .inr ⟨a, by simp, ha, ?_⟩
      have : l.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hp
        have := h a (by simp) x (by simp [hx]) ha hp
        subst this; exact hn.1 hx
      simp [ha, this]

/-- What a write does (sec-storeset): the store has the new value if it is SafeNotEqual to the old one, and then every subscriber is called once
    with it; otherwise nothing happens. (lib.motion.legacy.spring.store, lib.motion.legacy.tweened.store) -/
theorem write_spec [Inhabited V] {o : Out V} (g : Good o) (v : V) :
    Good (o.write v) ∧ (o.write v).value = (if o.sn o.value v then v else o.value) ∧ (o.write v).count = o.count ∧
    (∀ h, (o.write v).live h ↔ o.live h) ∧
    ∀ h, (o.live h → (o.write v).got h = o.got h ++ if o.sn o.value v then [v] else []) ∧ (¬ o.live h → (o.write v).got h = o.got h) := by
  have hu : ∀ sid ∈ (o.st.store 0).subs, ∃ h, o.st.sub sid = ⟨0, .user 0 h⟩ := fun sid hs =>
    let ⟨h, _, q⟩ := g.name (g.subs sid hs); ⟨h, q⟩
  -- the state after the write
  have key : ∃ e d st', o.act (.set 0 v) = { o.st with
        store := st', enq := e, dlv := d,
        log := o.st.log ++ (if o.sn o.value v then (o.st.store 0).subs.map (fun s => .call (hOf o.st s) 0 v) else []) } ∧
      (st' 0).subs = (o.st.store 0).subs ∧ (st' 0).value = (if o.sn o.value v then v else o.value) ∧
      (st' 0).started = (o.st.store 0).started := by
    have hv : (o.st.store 0).value = o.value := rfl
    unfold Out.act
    rw [show (o.st.store 0).subs.length + 3 = ((o.st.store 0).subs.length + 1 + 1) + 1 from rfl]
    cases hsn : o.sn o.value v with
    | false =>
      have e1 : Store.step (cfg o.sn o.init) o.st [.act (.set 0 v)] = some (o.st, []) := by simp [Store.step, execAct, cfg, storeSet, hv, hsn]
      rw [run_step e1, run_nil]
      exact ⟨o.st.enq, o.st.dlv, o.st.store, by simp, rfl, rfl, rfl⟩
    | true =>
      cases hst : (o.st.store 0).started with
      | false =>
        have hs : (o.st.store 0).subs = [] := by
          cases hs : (o.st.store 0).subs with
          | nil => rfl
          | cons a l => have := g.started (by simp [hs]); rw [hst] at this; cases this
        have e1 : Store.step (cfg o.sn o.init) o.st [.act (.set 0 v)] =
            some ({ o.st with store := upd o.st.store 0 { o.st.store 0 with value := v } }, []) := by
          simp [Store.step, execAct, cfg, storeSet, hv, hsn, hst]
        rw [run_step e1, run_nil]
        exact ⟨o.st.enq, o.st.dlv, _, by simp [hs]; rfl, by simp [hs], by simp, by simp [hst]⟩
      | true =>
        have e1 : Store.step (cfg o.sn o.init) o.st [.act (.set 0 v)] =
            some ({ o.st with store := upd o.st.store 0 { o.st.store 0 with value := v }, queue := (o.st.store 0).subs.map (fun s => (s, v)), enq := o.st.enq ++ (o.st.store 0).subs.map (fun s => (s, v)) }, [.deliver]) := by
          have q := notify_users (o.st.store 0).subs { o.st with store := upd o.st.store 0 { o.st.store 0 with value := v } } v hu
          simp only [Store.step, execAct, cfg, storeSet, hv, hsn, hst, ite_true] at q ⊢
          rw [q]; simp [g.queue]
        obtain ⟨d, e⟩ := deliver_all o.sn o.init v (o.st.store 0).subs
          { o.st with store := upd o.st.store 0 { o.st.store 0 with value := v }, queue := (o.st.store 0).subs.map (fun s => (s, v)), enq := o.st.enq ++ (o.st.store 0).subs.map (fun s => (s, v)) } 1 (by simp [g.idx]) hu
        rw [run_step e1, e]
        exact ⟨_, d, _, by simp [g.queue, g.idx]; exact ⟨rfl, rfl, fun _ _ => rfl⟩, by simp, by simp, by simp [hst]⟩
  obtain ⟨e, d, st', hact, hsubs, hval, hsta⟩ := key
  have hst : (o.write v).st = _ := hact
  have hlog : ∀ h, (o.write v).got h = o.got h ++
      if o.sn o.value v then ((o.st.store 0).subs.filter (fun s => hOf o.st s == h)).map (fun _ => v) else [] := by
    intro h
    simp only [Out.got, hst, List.filterMap_append]
    split
    · rw [filterMap_calls]
    · rfl
  have hlive : ∀ h, (o.write v).live h ↔ o.live h := fun h => by simp only [Out.live, hst, hsubs]
  have hof : ∀ {sid h}, o.st.users[h]? = some (some sid) → hOf o.st sid = h := fun {sid h} hh => by
    obtain ⟨_, e, _, q⟩ := g.users h _ hh
    cases e; simp [hOf, q]
  have fil : ∀ h, (o.live h → ∃ s, (o.st.store 0).subs.filter (fun s => hOf o.st s == h) = [s]) ∧
      (¬ o.live h → (o.st.store 0).subs.filter (fun s => hOf o.st s == h) = []) := fun h => by
    constructor
    · rintro ⟨sid, hh, hs⟩
      rcases filter_one g.nodup (fun s => hOf o.st s == h) (fun x hx y hy px py => by
        obtain ⟨hx', a, _⟩ := g.name (g.subs x hx)
        obtain ⟨hy', b, _⟩ := g.name (g.subs y hy)
        have px : hOf o.st x = h := by simpa using px
        have py : hOf o.st y = h := by simpa using py
        rw [hof a] at px; rw [hof b] at py; subst px; subst py
        rw [a] at b; simpa using b) with e | ⟨x, _, _, e⟩
      · rw [List.filter_eq_nil_iff] at e
        exact absurd (by simp [hof hh]) (e sid hs)
      · exact ⟨x, e⟩
    · intro hl
      rw [List.filter_eq_nil_iff]
      intro sid hs he
      obtain ⟨h', a, _⟩ := g.name (g.subs sid hs)
      have he : hOf o.st sid = h := by simpa using he
      rw [hof a] at he; subst he
      exact hl ⟨sid, a, hs⟩
  refine ⟨⟨by rw [hst]; exact g.queue, by rw [hst]; exact g.idx, by rw [hst]; simp only [hsubs, hsta]; exact g.started, by rw [hst]; simp only [hsubs]; exact g.nodup,
    by rw [hst]; simp only [hsubs]; exact g.subs, by rw [hst]; exact g.users, by rw [hst]; exact g.named, fun h hh => ?_⟩, ?_, by simp only [Out.count, hst],
    hlive, fun h => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · have hh : h ≥ o.count := by simpa only [Out.count, hst] using hh
    have hn : ¬ o.live h := by
      rintro ⟨sid, a, _⟩
      have := (List.getElem?_eq_some_iff.1 a).1
      exact absurd this (Nat.not_lt.2 hh)
    rw [hlog, (fil h).2 hn, g.log h hh]; simp
  · simp only [Out.value, hst]; exact hval
  · obtain ⟨s, e⟩ := (fil h).1 hl
    rw [hlog, e]; rfl
  · rw [hlog, (fil h).2 hl]; simp

/-- What a new subscriber gets (sec-storesubscribe): it is called once, before `subscribe` returns, with the value of the store. Nothing else changes.
    (lib.motion.legacy.spring.store, lib.motion.legacy.tweened.store) -/
theorem subscribe_spec [Inhabited V] {o : Out V} (g : Good o) :
    Good o.subscribe ∧ o.subscribe.value = o.value ∧ o.subscribe.count = o.count + 1 ∧ o.subscribe.live o.count ∧
    o.subscribe.got o.count = [o.value] ∧ ∀ h ≠ o.count, (o.subscribe.live h ↔ o.live h) ∧ o.subscribe.got h = o.got h := by
  have key : ∃ st' l, o.act (.subscribe 0 0) = { o.st with
        sub := upd o.st.sub o.st.nSubs ⟨0, .user 0 o.count⟩, nSubs := o.st.nSubs + 1, store := st', users := o.st.users ++ [some o.st.nSubs],
        log := o.st.log ++ (l ++ [.call o.count 0 o.value]) } ∧ (∀ h, l.filterMap (callOf h) = []) ∧
      (st' 0).subs = (o.st.store 0).subs ++ [o.st.nSubs] ∧ (st' 0).value = o.value ∧ (st' 0).started = true := by
    unfold Out.act
    cases hs : (o.st.store 0).subs with
    | nil =>
      simp only [Store.run, Store.step, execAct, cfg, Store.subscribe, hs, List.isEmpty_nil, ite_true, startWritable, addSub, callRun,
        startValue, upd_same, List.map_nil, List.nil_append, List.append_nil]
      refine ⟨upd o.st.store 0 ⟨o.value, [] ++ [o.st.nSubs], true, (o.st.store 0).period⟩, [.start 0], ?_, fun h => rfl, ?_, ?_, ?_⟩
      · simp only [Out.count, Out.value, List.append_assoc]
        congr 1
        · funext j; by_cases hj : j = 0 <;> simp [upd, hj]
        · simp
      all_goals simp
    | cons a l =>
      have ht := g.started (by simp [hs])
      simp only [Store.run, Store.step, execAct, cfg, Store.subscribe, hs, List.isEmpty_cons, Bool.false_eq_true, ite_false, addSub, callRun,
        upd_same, List.map_nil, List.nil_append, List.cons_append]
      refine ⟨upd o.st.store 0 ⟨o.value, (a :: l) ++ [o.st.nSubs], true, (o.st.store 0).period⟩, [], ?_, fun h => rfl, ?_, ?_, ?_⟩
      · simp only [Out.count, Out.value, List.nil_append]
        congr 1
        · simp [ht]
        · simp
      all_goals simp
  obtain ⟨st', l, hact, hl, hsubs, hval, hsta⟩ := key
  have hst : o.subscribe.st = _ := hact
  have hu : ∀ (h : Nat) s, o.subscribe.st.users[h]? = some s →
      (h = o.count ∧ s = some o.st.nSubs) ∨ (h < o.count ∧ o.st.users[h]? = some s) := fun h s hh => by
    rw [hst] at hh
    simp only at hh
    rcases Nat.lt_trichotomy h o.st.users.length with q | q | q
    · rw [List.getElem?_append_left q] at hh; exact .inr ⟨q, hh⟩
    · subst q; rw [List.getElem?_append_right (Nat.le_refl _)] at hh; simp at hh; exact .inl ⟨rfl, hh.symm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hh; cases hh
  have hold : ∀ (h : Nat), h < o.count → o.subscribe.st.users[h]? = o.st.users[h]? := fun h hh => by
    rw [hst]; exact List.getElem?_append_left hh
  have hnew : o.subscribe.st.users[o.count]? = some (some o.st.nSubs) := by
    rw [hst]; simp [Out.count]
  have hgot : ∀ h, o.subscribe.got h = o.got h ++ (if o.count = h then [o.value] else []) := fun h => by
    simp only [Out.got, hst, List.filterMap_append, hl]
    by_cases e : o.count = h <;> simp [callOf, e]
  refine ⟨⟨by rw [hst]; exact g.queue, by rw [hst]; exact g.idx, by rw [hst]; exact fun _ => hsta, ?_, ?_, fun h s hh => ?_, fun sid hs => ?_, fun h hh => ?_⟩,
    by simp only [Out.value, hst]; exact hval, by simp [Out.count, hst], ⟨o.st.nSubs, hnew, by rw [hst]; simp [hsubs]⟩, ?_, fun h hh => ⟨?_, ?_⟩⟩
  · rw [hst]; simp only [hsubs]
    rw [List.nodup_append]
    exact ⟨g.nodup, by simp, fun a ha b hb => by have := g.subs a ha; simp at hb; omega⟩
  · rw [hst]; simp only [hsubs]
    intro sid hs
    rcases List.mem_append.1 hs with hs | hs
    · have := g.subs sid hs; omega
    · simp at hs; omega
  · rcases hu h s hh with ⟨rfl, rfl⟩ | ⟨_, q⟩
    · exact ⟨_, rfl, by rw [hst]; simp, by rw [hst]; simp⟩
    · obtain ⟨sid, a, b, c⟩ := g.users h s q
      refine ⟨sid, a, by rw [hst]; simp only; omega, ?_⟩
      rw [hst]; simp only
      rw [upd_other _ _ _ _ (by omega)]; exact c
  · rw [hst] at hs; simp only at hs
    by_cases e : sid = o.st.nSubs
    · subst e; exact ⟨_, hnew⟩
    · obtain ⟨h, a, _⟩ := g.name (show sid < o.st.nSubs by omega)
      exact ⟨h, by rw [hold h (List.getElem?_eq_some_iff.1 a).1]; exact a⟩
  · have h1 : h ≥ o.count + 1 := by simpa [Out.count, hst] using hh
    rw [hgot, g.log h (by omega), ite_eq_right (by omega)]; rfl
  · rw [hgot, g.log _ (Nat.le_refl _)]; simp
  · constructor
    · rintro ⟨sid, a, b⟩
      rcases hu h _ a with ⟨e, _⟩ | ⟨_, q⟩
      · exact absurd e hh
      · refine ⟨sid, q, ?_⟩
        rw [hst] at b; simp only [hsubs, List.mem_append, List.mem_singleton] at b
        rcases b with b | b
        · exact b
        · obtain ⟨_, e, c, _⟩ := g.users h _ q; cases e; omega
    · rintro ⟨sid, a, b⟩
      exact ⟨sid, by rw [hold h (List.getElem?_eq_some_iff.1 a).1]; exact a, by rw [hst]; simp only [hsubs, List.mem_append]; exact .inl b⟩
  · rw [hgot, ite_eq_right (Ne.symm hh)]; simp

/-- What an unsubscriber does (sec-storesubscribe): its subscriber is not subscribed any more, and nothing else changes. (lib.motion.legacy.spring.store,
    lib.motion.legacy.tweened.store) -/
theorem unsubscribe_spec [Inhabited V] {o : Out V} (g : Good o) (h : Nat) :
    Good (o.unsubscribe h) ∧ (o.unsubscribe h).value = o.value ∧ (o.unsubscribe h).count = o.count ∧
    (∀ h', (o.unsubscribe h).got h' = o.got h') ∧ ∀ h', (o.unsubscribe h).live h' ↔ o.live h' ∧ h' ≠ h := by
  have same : o.unsubscribe h = o → (¬ o.live h) → Good (o.unsubscribe h) ∧ (o.unsubscribe h).value = o.value ∧ (o.unsubscribe h).count = o.count ∧
      (∀ h', (o.unsubscribe h).got h' = o.got h') ∧ ∀ h', (o.unsubscribe h).live h' ↔ o.live h' ∧ h' ≠ h := fun e hn => by
    rw [e]; exact ⟨g, rfl, rfl, fun _ => rfl, fun h' => ⟨fun a => ⟨a, fun e => hn (e ▸ a)⟩, (·.1)⟩⟩
  cases hh : o.st.users[h]? with
  | none =>
    refine same ?_ (by rintro ⟨_, a, _⟩; rw [hh] at a; cases a)
    simp only [Out.unsubscribe, Out.act, Store.run, Store.step, execAct, hh, List.nil_append]
  | some s =>
    obtain ⟨sid, rfl, hlt, hsub⟩ := g.users h s hh
    by_cases hm : sid ∈ (o.st.store 0).subs
    · have key : ∃ st', o.act (.unsubscribe h) = { o.st with store := st' } ∧ (st' 0).subs = (o.st.store 0).subs.erase sid ∧
          (st' 0).value = o.value ∧ ((o.st.store 0).subs.erase sid ≠ [] → (st' 0).started = true) := by
        have ht := g.started (List.ne_nil_of_mem hm)
        simp only [Out.act, Store.run, Store.step, execAct, hh, List.nil_append, hsub, Store.unsubscribe, hm, ite_true, cfg]
        by_cases he : (o.st.store 0).subs.erase sid = []
        · simp only [he, ht, and_self, ite_true, Bool.false_eq_true, ite_false]
          exact ⟨_, rfl, by simp, by simp [Out.value], by simp⟩
        · simp only [he, false_and, ite_false]
          exact ⟨_, rfl, by simp, by simp [Out.value], by simp [ht]⟩
      obtain ⟨st', hact, hsubs, hval, hsta⟩ := key
      have hst : (o.unsubscribe h).st = _ := hact
      refine ⟨⟨by rw [hst]; exact g.queue, by rw [hst]; exact g.idx, by rw [hst]; simp only [hsubs]; exact hsta,
        by rw [hst]; simp only [hsubs]; exact g.nodup.erase _,
        by rw [hst]; simp only [hsubs]; exact fun x hx => g.subs x (List.mem_of_mem_erase hx), by rw [hst]; exact g.users, by rw [hst]; exact g.named,
        fun h' hh' => by have := g.log h' (by simpa [Out.count, hst] using hh'); simpa [Out.got, hst] using this⟩,
        by simp only [Out.value, hst]; exact hval, by simp [Out.count, hst], fun h' => by simp [Out.got, hst], fun h' => ?_⟩
      simp only [Out.live, hst, hsubs]
      constructor
      · rintro ⟨x, a, b⟩
        rw [g.nodup.mem_erase_iff] at b
        exact ⟨⟨x, a, b.2⟩, fun e => by subst e; rw [hh] at a; cases a; exact b.1 rfl⟩
      · rintro ⟨⟨x, a, b⟩, c⟩
        exact ⟨x, a, by rw [g.nodup.mem_erase_iff]; exact ⟨fun e => c (g.inj (e ▸ a) hh), b⟩⟩
    · refine same ?_ (by rintro ⟨x, a, b⟩; rw [hh] at a; cases a; exact hm b)
      simp only [Out.unsubscribe, Out.act, Store.run, Store.step, execAct, hh, List.nil_append, hsub, Store.unsubscribe, hm, ite_false]


/-! ### Several writes -/

theorem changes_append (sn : V → V → Bool) (v : V) (a b : List V) :
    changes sn v (a ++ b) = changes sn v a ++ changes sn (stored sn v a) b := by
  induction a generalizing v with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append, changes, stored, List.foldl_cons]
    split <;> simp [ih, stored]

/-- From `o` to `o'` the values `ws` were written, while the `h`-th subscriber was subscribed: it was called with those of them that changed the
    value, in order, and with nothing else. (sec-storeset) -/
structure Fed (h : Nat) (o o' : Out V) (ws : List V) : Prop where
  good : Good o'
  sn : o'.sn = o.sn
  live : o'.live h
  writes : o'.writes = o.writes ++ ws
  value : o'.value = stored o.sn o.value ws
  got : o'.got h = o.got h ++ changes o.sn o.value ws

theorem Fed.refl {o : Out V} (g : Good o) {h : Nat} (l : o.live h) : Fed h o o [] :=
  ⟨g, rfl, l, by simp, rfl, by simp [changes]⟩

theorem Fed.trans {o o' o'' : Out V} {h : Nat} {a b : List V} (x : Fed h o o' a) (y : Fed h o' o'' b) : Fed h o o'' (a ++ b) :=
  ⟨y.good, y.sn.trans x.sn, y.live, by rw [y.writes, x.writes, List.append_assoc],
    by rw [y.value, x.value, x.sn]; simp [stored], by rw [y.got, x.got, x.value, x.sn, changes_append, List.append_assoc]⟩

theorem Fed.write [Inhabited V] {o : Out V} (g : Good o) {h : Nat} (l : o.live h) (v : V) : Fed h o (o.write v) [v] := by
  obtain ⟨a, b, _, d, e⟩ := write_spec g v
  exact ⟨a, rfl, (d h).2 l, rfl, by rw [b]; simp [stored], by rw [(e h).1 l]; simp [changes]⟩

theorem live_lt {o : Out V} {h : Nat} (l : o.live h) : h < o.count := by
  obtain ⟨_, a, _⟩ := l; exact (List.getElem?_eq_some_iff.1 a).1

theorem Fed.subscribe [Inhabited V] {o : Out V} (g : Good o) {h : Nat} (l : o.live h) : Fed h o o.subscribe [] := by
  obtain ⟨a, b, _, _, _, f⟩ := subscribe_spec g
  have := f h (Nat.ne_of_lt (live_lt l))
  exact ⟨a, rfl, this.1.2 l, by simp [Out.subscribe], b, by rw [this.2]; simp [changes]⟩

theorem Fed.unsubscribe [Inhabited V] {o : Out V} (g : Good o) {h h' : Nat} (l : o.live h) (n : h ≠ h') : Fed h o (o.unsubscribe h') [] := by
  obtain ⟨a, b, _, d, e⟩ := unsubscribe_spec g h'
  exact ⟨a, rfl, (e h).2 ⟨l, n⟩, by simp [Out.unsubscribe], b, by rw [d]; simp [changes]⟩

end Pkg21StdlibMotion11
end SvelteStdlib
