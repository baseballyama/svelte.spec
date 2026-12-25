/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: the requirements of Subscribe
  (sec-subscribe) and StoreGet (sec-storeget), for any stores, any code and every point of every run
  (`Reach`). The requirements about updates are in Pkg03Scoping05Flush.lean.
-/
import SvelteStdlib.Pkg03Scoping05Inv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping05

variable {cfg : Cfg}

/-! ## Subscribe -/

/-- store.sub.subscribe-untracked: a call of `subscribe` records no dependency, whatever signals the
    store reads and in whatever code the subscription is made. -/
theorem subscribe_untracked (md : Mode) (h : Nat) (st : St) : (subscribeTo cfg md h st).2.1 = [] := by
  have k := sexec_untracked cfg md.untrack rfl (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st
  unfold subscribeTo
  dsimp only
  split
  · split <;> exact k
  · rfl

/-- What Subscribe returns if `subscribe` returned an object: no exception, and the unsubscriber
    for this object. -/
theorem subscribe_object {md : Mode} {h : Nat} {st : St} {o : RObj} (hc : cfg.callable (st.sub h).s = true)
    (hr : (sexec cfg md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st).1 = .ok (.obj o)) :
    (subscribeTo cfg md h st).1 = none ∧ ((subscribeTo cfg md h st).2.2.sub h).res = some o := by
  unfold subscribeTo
  dsimp only
  rw [ite_eq_left hc, hr]
  simp [setSub, upd]

/-- What a call of the unsubscriber logs and runs, if the object that `subscribe` returned has a
    function to call. -/
theorem callUnsub_calls {md : Mode} {h : Nat} {st : St} {o : RObj} {t : Option Nat} (hr : (st.sub h).res = some o)
    (ht : target h o = some t) :
    ∃ l, (callUnsub cfg md h st).2.2.log = l ++ .unsub h t :: st.log ∧ ∀ e ∈ l, e.fromStore = true := by
  unfold callUnsub
  dsimp only
  have : (st.sub h).res.bind (target h) = some t := by rw [hr]; exact ht
  rw [this]
  obtain ⟨l, hl, hp⟩ := (sexec_frame cfg md (.unsub h) (st.sub h).s ((cfg.sto (st.sub h).s).unsub h)
    (note (.unsub h t) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 }))).log
  exact ⟨l, hl, hp⟩

/-- The calls of unsubscribers that a call of an unsubscriber makes: exactly this one. -/
theorem callUnsub_count {md : Mode} {h : Nat} {st : St} {o : RObj} {t : Option Nat} (hr : (st.sub h).res = some o)
    (ht : target h o = some t) (k : Nat) :
    unsubCount k (callUnsub cfg md h st).2.2.log = unsubCount k st.log + if h = k then 1 else 0 := by
  obtain ⟨l, hl, hp⟩ := callUnsub_calls (cfg := cfg) (md := md) hr ht
  have : unsubCount k l = 0 := by
    simp only [unsubCount, List.countP_eq_zero]
    intro e he; have := hp e he
    cases e <;> simp_all [Ev.fromStore, Ev.unsubs]
  rw [hl]; unfold unsubCount at *
  simp [List.countP_append, List.countP_cons, this, Ev.unsubs]

/-- store.sub.contract-function: when `subscribe` returns a function (without a property `unsubscribe`
    that is true), calling the unsubscriber calls that function, once, and as a function. -/
theorem contract_function {md : Mode} {h : Nat} {st : St} (hr : (st.sub h).res = some ⟨true, .falsy⟩) :
    (∃ l, (callUnsub cfg md h st).2.2.log = l ++ .unsub h none :: st.log ∧ ∀ e ∈ l, e.fromStore = true) ∧
    (callUnsub cfg md h st).2.2 = (sexec cfg md (.unsub h) (st.sub h).s ((cfg.sto (st.sub h).s).unsub h)
      (note (.unsub h none) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 }))).2.2 := by
  refine ⟨callUnsub_calls hr rfl, ?_⟩
  unfold callUnsub; dsimp only; rw [hr]; rfl

/-- store.sub.contract-object: when `subscribe` returns an object (a function or not) with a method
    `unsubscribe`, calling the unsubscriber calls that method, once, with the object as `this`. -/
theorem contract_object {md : Mode} {h : Nat} {st : St} {fn : Bool} (hr : (st.sub h).res = some ⟨fn, .method⟩) :
    (∃ l, (callUnsub cfg md h st).2.2.log = l ++ .unsub h (some h) :: st.log ∧ ∀ e ∈ l, e.fromStore = true) ∧
    (callUnsub cfg md h st).2.2 = (sexec cfg md (.unsub h) (st.sub h).s ((cfg.sto (st.sub h).s).unsub h)
      (note (.unsub h (some h)) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 }))).2.2 := by
  refine ⟨callUnsub_calls hr rfl, ?_⟩
  unfold callUnsub; dsimp only; rw [hr]; rfl

/-- store.sub.contract-nullish, Subscribe: a `subscribe` that returns `undefined` or `null` gives a
    `TypeError`. -/
theorem contract_nullish {md : Mode} {h : Nat} {st : St} (hc : cfg.callable (st.sub h).s = true)
    (hr : (sexec cfg md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st).1 = .ok .nullish) :
    (subscribeTo cfg md h st).1 = some .typeError := by
  unfold subscribeTo
  dsimp only
  rw [ite_eq_left hc, hr]

/-! ## StoreGet -/

/-- Step 1 of StoreGet lets the store pass. -/
def Accepted (cfg : Cfg) (v : Val) : Prop := (cfg.dev && !v.nullish && !shaped cfg v) = false

theorem Accepted.nullish {v : Val} (h : v.nullish = true) : Accepted cfg v := by simp [Accepted, h]

theorem Accepted.obj {s : Nat} (h : cfg.callable s = true) : Accepted cfg (.obj s) := by simp [Accepted, shaped, Val.object, h]

/-- The state in which step 3.a of StoreGet begins, and the call of the unsubscriber. -/
def ended (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (st : St) : Option Exn × List Dep × St :=
  release cfg md i n (note (.change i n v) (touch i n st))

/-- The state in which step 3.d.iii of StoreGet calls `subscribe`. -/
def opening (cfg : Cfg) (md : Mode) (i n s : Nat) (st : St) : St := openRec cfg i n s (ended cfg md i n (.obj s) st).2.2

/-- StoreGet with the store of the last evaluation. -/
theorem storeGet_same {md : Mode} {i n : Nat} {v : Val} {st : St} (ha : Accepted cfg v) (hg : st.gone i = false)
    (hv : (st.tbl i n).store = v) :
    storeGet cfg md i n v st = readRec cfg md i n v [] (note (.get i n v) (touch i n st)) := by
  have t := touch_eq st i n
  unfold storeGet
  rw [ite_eq_right (by rw [ha]; simp)]
  dsimp only
  rw [t.2.1, hg, t.1, hv]; simp

/-- StoreGet with another store. -/
theorem storeGet_change {md : Mode} {i n : Nat} {v : Val} {st : St} (ha : Accepted cfg v) (hg : st.gone i = false)
    (hv : (st.tbl i n).store ≠ v) :
    storeGet cfg md i n v st = match ended cfg md i n v st with
      | (some e, ds, st) => (.err e, ds, st)
      | (none, ds, st) => reopen cfg md i n v ds st := by
  have t := touch_eq st i n
  unfold storeGet ended
  rw [ite_eq_right (by rw [ha]; simp)]
  dsimp only
  rw [t.2.1, hg, t.1, ite_eq_right hv]; simp; rfl

/-- StoreGet after the destruction of the instance. -/
theorem storeGet_gone {md : Mode} {i n : Nat} {v : Val} {st : St} (ha : Accepted cfg v) (hg : st.gone i = true) :
    storeGet cfg md i n v st = if v.nullish then readRec cfg md i n v [] (touch i n st)
      else match v.object with
        | some s => peek cfg md i n s (touch i n st)
        | none => (.err .typeError, [], touch i n st) := by
  have t := touch_eq st i n
  unfold storeGet
  rw [ite_eq_right (by rw [ha]; simp)]
  dsimp only
  rw [t.2.1, hg]; simp; rfl

theorem accepted_of_ok {md : Mode} {i n : Nat} {v w : Val} {st st' : St} {ds : List Dep}
    (h : storeGet cfg md i n v st = (.ok w, ds, st')) : Accepted cfg v := by
  unfold storeGet at h
  split at h
  · simp at h
  · rename_i hh; simpa [Accepted] using hh

theorem reopen_post {md : Mode} {i n : Nat} {v w : Val} {ds ds' : List Dep} {st st' : St}
    (h : reopen cfg md i n v ds st = (.ok w, ds', st')) :
    (st'.tbl i n).store = v ∧ w = (if cfg.fixed && v.nullish then .undef else readSrc md st' (.rcd i n)) ∧
    st'.gone = st.gone ∧ ∃ d, ds' = d ++ track md st' (.rcd i n) .code := by
  unfold reopen at h
  split at h
  · split at h
    · simp only [readRec, Prod.mk.injEq, Res.ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp [clearRec, note, setRec], rfl, rfl, _, rfl⟩
    · simp at h
  · rename_i s ho
    have hv : v = .obj s := by cases v <;> simp_all [Val.object]
    have o := openRec_rec (cfg := cfg) i n s st
    dsimp only at h
    split at h
    · simp at h
    · rename_i ds1 st1 e1
      have p := subscribeTo_post e1
      simp only [readRec, Prod.mk.injEq, Res.ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨?_, rfl, ?_, _, rfl⟩
      · simp [setRec, p.1, o.1, hv]
      · exact p.2.2.1.trans o.2.2.2.1

/-- What a StoreGet that did not throw leaves, while the instance exists: the record has the store,
    the result is that of a read of the source, and the read is recorded. -/
theorem storeGet_post {md : Mode} {i n : Nat} {v w : Val} {st st' : St} {ds : List Dep}
    (h : storeGet cfg md i n v st = (.ok w, ds, st')) (hg : st.gone i = false) :
    (st'.tbl i n).store = v ∧ w = (if cfg.fixed && v.nullish then .undef else readSrc md st' (.rcd i n)) ∧
    st'.gone i = false ∧ ∃ d, ds = d ++ track md st' (.rcd i n) .code := by
  have ha := accepted_of_ok h
  have t := touch_eq st i n
  by_cases hv : (st.tbl i n).store = v
  · rw [storeGet_same ha hg hv] at h
    simp only [readRec, Prod.mk.injEq, Res.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [note, t.1, hv], rfl, by simp [note, t.2.1, hg], _, rfl⟩
  · rw [storeGet_change ha hg hv] at h
    split at h
    · simp at h
    · rename_i ds1 st1 e1
      have q := reopen_post h
      refine ⟨q.1, q.2.1, ?_, q.2.2.2⟩
      have r := release_tbl cfg md i n (note (.change i n v) (touch i n st))
      rw [show release cfg md i n (note (.change i n v) (touch i n st)) = _ from e1] at r
      rw [q.2.2.1, r.2.2.1]; simp [note, t.2.1, hg]

/-- The source of the record has no value in the teardown view: it has not been written in the
    batch whose teardown functions run now (sec-teardown-view). -/
def Unviewed (md : Mode) (st : St) (i n : Nat) : Prop := md.tear = true → st.view.find? (·.1 = .rcd i n) = none

theorem readSrc_unviewed {md : Mode} {st : St} {i n : Nat} (h : Unviewed md st i n) :
    readSrc md st (.rcd i n) = (st.cell (.rcd i n)).val := by
  unfold readSrc; split
  · rename_i ht; rw [h ht]; rfl
  · rfl

/-- store.sub.value: at every point of every run, the evaluation of a store subscription (while its
    instance exists) returns the most recent value that the store passed to the subscriber of the
    newest subscription of this store subscription, which is a subscription to this store;
    `undefined` if it has passed none. (0 and -0 count as the same value: see `Val.same`. In a teardown
    function the read of the source gives the value of the teardown view: `destroying`.) -/
theorem store_value {st st' : St} {md : Mode} {i n s : Nat} {w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (h : storeGet cfg md i n (.obj s) st = (.ok w, ds, st')) (hg : st.gone i = false) (hu : Unviewed md st' i n) :
    ∃ k, lastSub i n st'.log = some k ∧ .sub k i n s ∈ st'.log ∧ w.same ((lastRun k st'.log).getD .undef) := by
  have I : Inv st' := by have := storeGet_inv hf md i n (.obj s) (hr.inv hf); rwa [h] at this
  obtain ⟨h1, h2, h3, _⟩ := storeGet_post h hg
  cases hk : (st'.tbl i n).cur with
  | none => exact ((I.nocur i n hk).2 s h1).elim
  | some k =>
    have c := I.cur i n k hk
    have m := I.mem2 k c.1 c.2.2.2.1
    rw [c.2.1, c.2.2.1] at m
    have e : (st'.sub k).s = s := by have := c.2.2.2.2.1; rw [h1] at this; injection this with this; exact this.symm
    rw [e] at m
    refine ⟨k, I.lst i n k hk, m, ?_⟩
    rw [h2]; simp only [Val.nullish, Bool.and_false]; rw [readSrc_unviewed hu]; exact c.2.2.2.2.2

/-- store.sub.async-first-value: if the store has not called the subscriber, the evaluation returns
    `undefined`, whatever values a store before it had. When it has called it, it returns the
    value (`store_value`). -/
theorem async_first_value {st st' : St} {md : Mode} {i n s k : Nat} {w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (h : storeGet cfg md i n (.obj s) st = (.ok w, ds, st')) (hg : st.gone i = false) (hu : Unviewed md st' i n)
    (hk : lastSub i n st'.log = some k) (hn : lastRun k st'.log = none) : w = .undef := by
  obtain ⟨k', h1, _, h2⟩ := store_value hr hf h hg hu
  rw [hk] at h1; injection h1 with h1; subst h1
  rw [hn] at h2
  rcases h2 with h2 | h2
  · exact h2
  · exact absurd h2.2 (by decide)

/-- store.sub.nullish: with `undefined` or `null` as the store the evaluation gives `undefined`, before
    and after the destruction of the instance; the only exception possible is one that the
    unsubscriber of the previous store throws. -/
theorem store_nullish {st : St} {md : Mode} {i n : Nat} {v : Val} (hf : cfg.fixed = true) (hv : v.nullish = true) :
    (storeGet cfg md i n v st).1 = .ok .undef ∨
      ∃ e, (ended cfg md i n v st).1 = some e ∧ (storeGet cfg md i n v st).1 = .err e := by
  have ha : Accepted cfg v := .nullish hv
  have ho : v.object = none := by cases v <;> simp_all [Val.nullish, Val.object]
  cases hg : st.gone i with
  | true => rw [storeGet_gone ha hg, ite_eq_left hv]; left; simp [readRec, hf, hv]
  | false =>
    by_cases hs : (st.tbl i n).store = v
    · rw [storeGet_same ha hg hs]; left; simp [readRec, hf, hv]
    · rw [storeGet_change ha hg hs]
      split
      · rename_i e ds st1 e1; right; exact ⟨e, by rw [e1], rfl⟩
      · left; simp [reopen, ho, hv, readRec, hf]

/-- The same without a side condition when nothing is to be unsubscribed. -/
theorem store_nullish_ok {st : St} {md : Mode} {i n : Nat} {v : Val} (hf : cfg.fixed = true) (hv : v.nullish = true)
    (hu : (st.tbl i n).unsub = none) : (storeGet cfg md i n v st).1 = .ok .undef := by
  rcases store_nullish (cfg := cfg) (st := st) (md := md) (i := i) (n := n) hf hv with h | ⟨e, h, _⟩
  · exact h
  · exfalso
    unfold ended release at h
    rw [show (note (.change i n v) (touch i n st)).tbl = st.tbl from (touch_eq st i n).1] at h
    simp [hu] at h

theorem subscribeTo_err {md : Mode} {h : Nat} {st : St} {e : Exn} (he : (subscribeTo cfg md h st).1 = some e) :
    e = .typeError ∨ ∃ v, e = .user v := by
  unfold subscribeTo at he
  dsimp only at he
  split at he
  · split at he
    · rename_i e' h'; right; simp at he; subst he; exact sexec_err _ _ _ _ _ _ _ h'
    · simp at he; exact .inl he.symm
    · simp at he
  · simp at he; exact .inl he.symm

theorem callUnsub_err {md : Mode} {h : Nat} {st : St} {e : Exn} (he : (callUnsub cfg md h st).1 = some e) :
    e = .typeError ∨ ∃ v, e = .user v := by
  unfold callUnsub at he
  dsimp only at he
  split at he
  · simp at he; exact .inl he.symm
  · dsimp only at he
    split at he
    · rename_i h'; simp at he; subst he; exact .inr (sexec_err _ _ _ _ _ _ _ h')
    · simp at he

theorem release_err {md : Mode} {i n : Nat} {st : St} {e : Exn} (he : (release cfg md i n st).1 = some e) :
    e = .typeError ∨ ∃ v, e = .user v := by
  unfold release at he
  dsimp only at he
  split at he
  · simp at he
  · exact callUnsub_err he

/-- store.sub.invalid-shape: the evaluation throws the runtime error `store_invalid_shape` exactly in
    development mode for a value that is neither `undefined`, `null` nor an object with a callable
    `subscribe`; no other failure of the evaluation has this code. -/
theorem invalid_shape {st : St} {md : Mode} {i n : Nat} {v : Val} :
    (storeGet cfg md i n v st).1 = .err (.code "store_invalid_shape") ↔
      cfg.dev = true ∧ v ≠ .undef ∧ v ≠ .null ∧ ∀ o, v = .obj o → cfg.callable o = false := by
  have key : Accepted cfg v ∨ ¬Accepted cfg v := Classical.em _
  have iff : ¬Accepted cfg v ↔ cfg.dev = true ∧ v ≠ .undef ∧ v ≠ .null ∧ ∀ o, v = .obj o → cfg.callable o = false := by
    unfold Accepted shaped; cases cfg.dev <;> cases v <;> simp [Val.nullish, Val.object]
  rcases key with ha | ha
  · refine ⟨fun h => ?_, fun h => absurd ha (iff.2 h)⟩
    exfalso
    have ue : ∀ e : Exn, (e = .typeError ∨ ∃ v, e = .user v) → e ≠ .code "store_invalid_shape" := by
      rintro e (rfl | ⟨v, rfl⟩) <;> simp
    cases hg : st.gone i with
    | true =>
      rw [storeGet_gone ha hg] at h
      split at h
      · simp [readRec] at h
      · split at h
        · unfold peek at h
          dsimp only at h
          split at h
          · rename_i e1; simp at h; exact ue _ (subscribeTo_err (by rw [e1])) h
          · split at h
            · rename_i e2; simp at h; exact ue _ (callUnsub_err (by rw [e2])) h
            · simp at h
        · simp at h
    | false =>
      by_cases hv : (st.tbl i n).store = v
      · rw [storeGet_same ha hg hv] at h; simp [readRec] at h
      · rw [storeGet_change ha hg hv] at h
        split at h
        · rename_i e1; simp at h; exact ue _ (release_err (by unfold ended at e1; rw [e1])) h
        · unfold reopen at h
          split at h
          · split at h <;> simp [readRec] at h
          · dsimp only at h
            split at h
            · rename_i e1; simp at h; exact ue _ (subscribeTo_err (by rw [e1])) h
            · simp [readRec] at h
  · refine ⟨fun _ => iff.1 ha, fun _ => ?_⟩
    unfold storeGet
    rw [ite_eq_left (by simpa [Accepted, and_assoc] using ha)]

/-- store.sub.contract-nullish, StoreGet: the evaluation of the store subscription that called such a
    `subscribe` throws the `TypeError`. -/
theorem storeGet_contract_nullish {st : St} {md : Mode} {i n s : Nat} (hc : cfg.callable s = true) (hg : st.gone i = false)
    (hs : (st.tbl i n).store ≠ .obj s) (he : (ended cfg md i n (.obj s) st).1 = none)
    (hr : (sexec cfg md.untrack (.subscribe st.nsub) s ((cfg.sto s).subscribe st.nsub) (opening cfg md i n s st)).1 = .ok .nullish) :
    (storeGet cfg md i n (.obj s) st).1 = .err .typeError := by
  have o := openRec_rec (cfg := cfg) i n s (ended cfg md i n (.obj s) st).2.2
  have ns : (ended cfg md i n (.obj s) st).2.2.nsub = st.nsub := by
    unfold ended; rw [(release_tbl _ _ _ _ _).2.2.2]; exact (touch_eq st i n).2.2.2.1
  have hx : (subscribeTo cfg md st.nsub (opening cfg md i n s st)).1 = some .typeError := by
    rw [ns] at o
    refine contract_nullish ?_ ?_
    · unfold opening; rw [o.2.2.2.2]; exact hc
    · unfold opening at hr ⊢; rw [o.2.2.2.2]; exact hr
  rw [storeGet_change (.obj hc) hg hs]
  unfold opening at hx
  revert he ns hx
  generalize ended cfg md i n (.obj s) st = r
  obtain ⟨a, b, c⟩ := r
  intro he ns hx
  simp only at he ns hx; subst he
  simp only [reopen, Val.object, ns]
  split
  · rename_i e1; rw [e1] at hx; simp at hx; simp [hx]
  · rename_i e1; rw [e1] at hx; simp at hx

/-! ## The first evaluation and a change of the store -/

theorem lastSub_mem {i n h : Nat} {log : List Ev} (hl : lastSub i n log = some h) : ∃ s, .sub h i n s ∈ log := by
  obtain ⟨e, he, hq⟩ := List.exists_of_findSome?_eq_some hl
  cases e <;> simp [Ev.subs] at hq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
  exact ⟨_, he⟩

/-- What StoreGet logs when the store is not that of the last evaluation: the unsubscriber of the
    previous subscription is called if there is one, and then `subscribe` of the new store; between
    them there are only calls of subscribers by the stores. -/
theorem storeGet_log {st : St} {md : Mode} {i n s : Nat} (hc : cfg.callable s = true) (hg : st.gone i = false)
    (hs : (st.tbl i n).store ≠ .obj s) (he : (ended cfg md i n (.obj s) st).1 = none) :
    ∃ l1 l2 u, (storeGet cfg md i n (.obj s) st).2.2.log =
        l2 ++ .sub st.nsub i n s :: .get i n (.obj s) :: (l1 ++ (u ++ .change i n (.obj s) :: st.log)) ∧
      (∀ e ∈ l1 ++ l2, e.fromStore = true) ∧
      (match (st.tbl i n).unsub with | none => u = [] | some h => ∃ t, u = [.unsub h t]) := by
  have t := touch_eq st i n
  have r1 : ∃ l1 u, (ended cfg md i n (.obj s) st).2.2.log = l1 ++ (u ++ .change i n (.obj s) :: st.log) ∧ (∀ e ∈ l1, e.fromStore = true) ∧
      (match (st.tbl i n).unsub with | none => u = [] | some h => ∃ t, u = [.unsub h t]) := by
    unfold ended release at he ⊢
    dsimp only at he ⊢
    rw [show (note (.change i n (.obj s)) (touch i n st)).tbl = st.tbl from t.1] at he ⊢
    split at he
    · rename_i h1; rw [h1]; exact ⟨[], [], by simp [note, t.2.2.2.2.1], by simp, rfl⟩
    · rename_i h h1; rw [h1]
      unfold callUnsub at he ⊢
      dsimp only at he ⊢
      split at he
      · simp at he
      · rename_i t' h2
        obtain ⟨l, hl, hp⟩ := (sexec_frame cfg md (.unsub h) _ ((cfg.sto _).unsub h)
          (note (.unsub h t') (setSub (setRec (note (.change i n (.obj s)) (touch i n st)) i n { st.tbl i n with unsub := none }) h _))).log
        exact ⟨l, [.unsub h t'], by rw [hl]; simp [note, setSub, setRec, t.2.2.2.2.1], hp, t', rfl⟩
  have ns : (ended cfg md i n (.obj s) st).2.2.nsub = st.nsub := by
    unfold ended; rw [(release_tbl _ _ _ _ _).2.2.2]; exact t.2.2.2.1
  rw [storeGet_change (.obj hc) hg hs]
  revert he r1 ns
  generalize ended cfg md i n (.obj s) st = r
  obtain ⟨a, b, st1⟩ := r
  intro he r1 ns
  simp only at he r1 ns; subst he
  obtain ⟨l1, u, h1, h2, h3⟩ := r1
  have ol : (openRec cfg i n s st1).log = .sub st.nsub i n s :: .get i n (.obj s) :: st1.log := by
    unfold openRec; dsimp only; split <;> simp [note, setRec, newSub, silent, ns]
  have q : ∃ l2, (subscribeTo cfg md st.nsub (openRec cfg i n s st1)).2.2.log = l2 ++ (openRec cfg i n s st1).log ∧ ∀ e ∈ l2, e.fromStore = true := by
    unfold subscribeTo
    dsimp only
    split
    · have k := (sexec_frame cfg md.untrack (.subscribe st.nsub) ((openRec cfg i n s st1).sub st.nsub).s
        ((cfg.sto ((openRec cfg i n s st1).sub st.nsub).s).subscribe st.nsub) (openRec cfg i n s st1)).log
      split
      · exact k
      · exact k
      · exact k
    · exact ⟨[], rfl, by simp⟩
  obtain ⟨l2, q1, q2⟩ := q
  refine ⟨l1, l2, u, ?_, fun e he => (List.mem_append.1 he).elim (h2 e) (q2 e), h3⟩
  simp only [reopen, Val.object, ns]
  split <;> rename_i e1 <;> rw [e1] at q1 <;> simp only at q1
  · rw [q1, ol, h1]
  · simp only [readRec, setRec]; rw [q1, ol, h1]

/-- store.sub.lazy, first half: the evaluation establishes the subscription. At any point of a run
    at which there is no subscription to the store (`prevStore`), an evaluation calls `subscribe` of
    the store exactly once, unless the unsubscriber of the previous store throws. -/
theorem first_evaluation_subscribes {st : St} {md : Mode} {i n s : Nat} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hc : cfg.callable s = true) (hg : st.gone i = false) (hs : prevStore i n st.log ≠ .obj s) (he : (ended cfg md i n (.obj s) st).1 = none) :
    ∃ l l', (storeGet cfg md i n (.obj s) st).2.2.log = l ++ .sub st.nsub i n s :: (l' ++ st.log) ∧
      (∀ h i' n' s', .sub h i' n' s' ∉ l ++ l') ∧ (∀ h s', .sub h i n s' ∈ st.log → h ≠ st.nsub) := by
  have I := hr.inv hf
  obtain ⟨l1, l2, u, h1, h2, h3⟩ := storeGet_log hc hg (by rw [I.prv]; exact hs) he
  refine ⟨l2, .get i n (.obj s) :: (l1 ++ (u ++ [.change i n (.obj s)])), by rw [h1]; simp, ?_, fun h s' hm => ?_⟩
  · intro h i' n' s' hm
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact absurd (h2 _ (List.mem_append_right _ hm)) (by simp [Ev.fromStore])
    · exact absurd (h2 _ (List.mem_append_left _ hm)) (by simp [Ev.fromStore])
    · split at h3
      · subst h3; simp at hm
      · obtain ⟨t, rfl⟩ := h3; simp at hm
  · exact Nat.ne_of_lt (I.mem1 _ _ _ _ hm).1

/-- store.sub.store-change: when the store subscription is evaluated and its store name holds another
    store, then after the evaluation the unsubscriber of every earlier subscription of this store
    subscription has been called exactly once, and there is one subscription to the new store,
    which is open and which the value comes from. (The order is that of `storeGet_log`. With
    `Cfg.eager` the previous subscription is ended by the assignment; the theorem covers both.) -/
theorem store_change {st st' : St} {md : Mode} {i n s : Nat} {w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hg : st.gone i = false) (hs : prevStore i n st.log ≠ .obj s) (h : storeGet cfg md i n (.obj s) st = (.ok w, ds, st')) :
    .sub st.nsub i n s ∈ st'.log ∧ lastSub i n st'.log = some st.nsub ∧ (st'.tbl i n).unsub = some st.nsub ∧ unsubCount st.nsub st'.log = 0 ∧
    ∀ k s' o, .sub k i n s' ∈ st.log → (st.sub k).res = some o → (target k o).isSome = true → unsubCount k st'.log = 1 := by
  have I := hr.inv hf
  have I' : Inv st' := by have := storeGet_inv hf md i n (.obj s) I; rwa [h] at this
  have ha := accepted_of_ok h
  have hs' : (st.tbl i n).store ≠ .obj s := by rw [I.prv]; exact hs
  rw [storeGet_change ha hg hs'] at h
  split at h
  · simp at h
  · rename_i ds1 st1 e1
    have rt := release_tbl cfg md i n (note (.change i n (.obj s)) (touch i n st))
    have t := touch_eq st i n
    have ns : st1.nsub = st.nsub := by
      have := rt.2.2.2; unfold ended at e1; rw [e1] at this; exact this.trans t.2.2.2.1
    have tb : (st'.tbl i n) = ⟨.obj s, some st.nsub, some st.nsub⟩ ∧ (∀ k, k < st.nsub → (st'.sub k).res = (st1.sub k).res) ∧
        (st'.sub st.nsub).s = s := by
      have o := openRec_rec (cfg := cfg) i n s st1
      simp only [reopen, Val.object] at h
      split at h
      · simp at h
      · rename_i ds2 st2 e2
        have p := subscribeTo_post e2
        simp only [readRec, Prod.mk.injEq, Res.ok.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        rw [ns] at o p e2
        refine ⟨by simp [setRec, p.1, o.1, ns], fun k hk => ?_, by simp only [setRec]; rw [p.2.2.2.2.2.2.2.1, o.2.2.2.2]⟩
        have : ((subscribeTo cfg md st.nsub (openRec cfg i n s st1)).2.2.sub k).res = ((openRec cfg i n s st1).sub k).res := by
          unfold subscribeTo; dsimp only; split
          · obtain ⟨g, hg'⟩ := (sexec_frame cfg md.untrack (.subscribe st.nsub) ((openRec cfg i n s st1).sub st.nsub).s
              ((cfg.sto ((openRec cfg i n s st1).sub st.nsub).s).subscribe st.nsub) (openRec cfg i n s st1)).sub k
            split
            · rw [hg']
            · rw [hg']
            · simp only [setSub, upd]; rw [ite_eq_right (by omega), hg']
          · rfl
        rw [e2] at this
        simp only [setRec]
        rw [this]
        unfold openRec; dsimp only
        split <;> simp [note, setRec, newSub, silent, upd, ns, Nat.ne_of_lt hk]
    have u := I'.uns i n st.nsub (by rw [tb.1])
    have c := I'.cur i n st.nsub u.1
    have m := I'.mem2 _ c.1 c.2.2.2.1
    rw [c.2.1, c.2.2.1, tb.2.2] at m
    refine ⟨m, I'.lst _ _ _ u.1, by rw [tb.1], ?_, ?_⟩
    · have := (I'.cnt st.nsub).2; rw [u.2.1] at this; simpa using this
    · intro k s' o hk ho ht
      have m1 := I.mem1 _ _ _ _ hk
      have g : Grow st st' := by
        have := grow_storeGet cfg md i n (.obj s) st
        rw [storeGet_change ha hg hs', e1] at this; simp only at this; rw [h] at this; exact this
      have m1' := I'.mem1 _ _ _ _ (g.mem hk)
      have ro : (st'.sub k).res = some o := by
        rw [tb.2.1 k m1.1]
        have : ((release cfg md i n (note (.change i n (.obj s)) (touch i n st))).2.2.sub k).res = (st.sub k).res := by
          have ts : (note (.change i n (.obj s)) (touch i n st)).sub = st.sub := t.2.2.1
          unfold release; dsimp only; split
          · rw [ts]
          · rename_i h0 _
            have key : ∀ st2 : St, st2.sub = st.sub → ((callUnsub cfg md h0 st2).2.2.sub k).res = (st.sub k).res := by
              intro st2 h2
              have e3 : ((setSub st2 h0 { st2.sub h0 with closed := (st2.sub h0).closed + 1 }).sub k).res = (st.sub k).res := by
                simp only [setSub, upd, h2]; split
                · rename_i e; subst e; rfl
                · rfl
              unfold callUnsub; dsimp only; split
              · exact e3
              · rename_i t' _
                obtain ⟨g, hg'⟩ := (sexec_frame cfg md (.unsub h0) (st2.sub h0).s ((cfg.sto (st2.sub h0).s).unsub h0)
                  (note (.unsub h0 t') (setSub st2 h0 { st2.sub h0 with closed := (st2.sub h0).closed + 1 }))).sub k
                rw [hg']; exact e3
            exact key _ ts
        unfold ended at e1; rw [e1] at this; exact this.trans ho
      have cn := I'.cnt k
      have cl : (st'.sub k).closed = 1 := by
        have : (st'.sub k).closed ≠ 0 := by
          intro h0
          have op := I'.opn k m1'.1 (by simp) m1'.2.2.2.2 (by rw [ro]; simp) h0
          rw [m1'.2.1, m1'.2.2.1, tb.1] at op; simp at op; omega
        have := cn.1; omega
      have := cn.2; rw [cl, ro] at this; simpa [ht] using this

/-! ## One subscription for each store value -/

/-- store.sub.subscribe-once: at every point of every run, each call of `subscribe` for a store
    subscription was made by an evaluation whose store is not that of the evaluation before it (or
    whose subscription an assignment of the store name has ended). -/
theorem subscribe_once {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) {l rest : List Ev} {h i n s : Nat}
    (hl : st.log = l ++ .sub h i n s :: rest) :
    ∃ rest', rest = .get i n (.obj s) :: rest' ∧ prevStore i n rest' ≠ .obj s :=
  (hr.inv hf).sok l _ rest hl

/-- store.sub.subscribe-once and store.sub.lifetime: an evaluation with the store of the last
    evaluation, in any code of the instance, changes no table, calls neither `subscribe` nor an
    unsubscriber, and reads the source of the record. -/
theorem same_store_no_call {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) {md : Mode} {i n : Nat} {v : Val}
    (hg : st.gone i = false) (ha : Accepted cfg v) (hs : prevStore i n st.log = v) :
    (storeGet cfg md i n v st).2.2.log = .get i n v :: st.log ∧ (storeGet cfg md i n v st).2.2.tbl = st.tbl ∧
    (storeGet cfg md i n v st).2.2.nsub = st.nsub ∧
    (storeGet cfg md i n v st).1 = .ok (if v.nullish then .undef else readSrc md st (.rcd i n)) := by
  have t := touch_eq st i n
  rw [storeGet_same ha hg (by rw [(hr.inv hf).prv]; exact hs)]
  refine ⟨by simp [readRec, note, t.2.2.2.2.1], t.1, t.2.2.2.1, ?_⟩
  simp only [readRec, hf, Bool.true_and, readSrc, note, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2]

theorem subs_le_one (i n : Nat) (v : Val) (log : List Ev) (hq : Every SubQ log) (hv : ∀ w, .get i n w ∈ log → w = v)
    (hd : .drop i n ∉ log) : (log.filterMap (Ev.subs i n)).length ≤ 1 ∧
      (log.filterMap (Ev.subs i n) ≠ [] → prevStore i n log = v) := by
  have pre : ∀ log : List Ev, (∀ w, .get i n w ∈ log → w = v) → .drop i n ∉ log → (∃ w, .get i n w ∈ log) → prevStore i n log = v := by
    intro log
    induction log with
    | nil => intro _ _ ⟨w, h⟩; simp at h
    | cons e log ih =>
      intro h1 h2 h3
      have ih' := ih (fun w hw => h1 w (List.mem_cons_of_mem _ hw)) (fun h => h2 (List.mem_cons_of_mem _ h))
      unfold prevStore; rw [List.findSome?_cons]
      cases he : e.holds i n with
      | some w =>
        cases e <;> simp [Ev.holds] at he
        · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he; exact h1 _ (by simp)
        · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he; simp at h2
      | none =>
        refine ih' ?_
        obtain ⟨w, hw⟩ := h3
        rcases List.mem_cons.1 hw with rfl | hw
        · simp [Ev.holds] at he
        · exact ⟨w, hw⟩
  induction log with
  | nil => simp
  | cons e log ih =>
    have hq' : Every SubQ log := fun l e' r h => hq (e :: l) e' r (by simp [h])
    have ih' := ih hq' (fun w hw => hv w (List.mem_cons_of_mem _ hw)) (fun h => hd (List.mem_cons_of_mem _ h))
    cases he : e.subs i n with
    | none =>
      simp only [List.filterMap_cons, he]
      refine ⟨ih'.1, fun hne => ?_⟩
      have := ih'.2 hne
      unfold prevStore at this ⊢; rw [List.findSome?_cons]
      cases hh : e.holds i n with
      | none => exact this
      | some w =>
        cases e <;> simp [Ev.holds] at hh
        · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh; exact hv _ (by simp)
        · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh; simp at hd
    | some k =>
      cases e <;> simp [Ev.subs] at he
      rename_i h' i' n' s
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      obtain ⟨rest, hr, hp⟩ := hq [] _ _ rfl
      have es : Val.obj s = v := hv _ (by rw [hr]; simp)
      have none' : (log.filterMap (Ev.subs i' n')) = [] := by
        apply Classical.byContradiction
        intro hne
        have hne' : rest.filterMap (Ev.subs i' n') ≠ [] := by rw [hr] at hne; exact hne
        obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne'
        obtain ⟨e, he1, he2⟩ := List.mem_filterMap.1 hk
        cases e <;> simp [Ev.subs] at he2
        rename_i k' i2 n2 s'
        obtain ⟨⟨e1, e2⟩, _⟩ := he2
        subst e1 e2
        obtain ⟨a, b, hab⟩ := List.append_of_mem he1
        obtain ⟨c, hc, _⟩ := hq' (.get i2 n2 (.obj s) :: a) _ b (by rw [hr, hab]; rfl)
        refine hp ((pre rest (fun w hw => hv w (by rw [hr]; simp [hw])) (fun h => hd (by rw [hr]; simp [h])) ⟨.obj s', ?_⟩).trans es.symm)
        rw [hab, hc]; simp
      refine ⟨by simp [List.filterMap_cons, Ev.subs, none'], fun _ => ?_⟩
      exact pre _ hv hd ⟨.obj s, by rw [hr]; simp⟩

/-- store.sub.subscribe-once: if the store name of a store subscription has the same value at all its
    evaluations, in all code of the instance, however many they are, `subscribe` is called at most
    once for it. (`drop`: no assignment of the store name has ended the subscription.) -/
theorem subscribe_at_most_once {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) (i n : Nat) (v : Val)
    (hv : ∀ w, .get i n w ∈ st.log → w = v) (hd : .drop i n ∉ st.log) : (st.log.filterMap (Ev.subs i n)).length ≤ 1 :=
  (subs_le_one i n v st.log (hr.inv hf).sok hv hd).1

/-! ## Laziness -/

/-- store.sub.lazy, second half: if `subscribe` has been called for a store subscription, then code
    that evaluates it has run: a handler or script (`C`), or a derived, an effect, its teardown or a block
    whose run the log has (`Origin`). A store subscription that only occurs in code that has not
    run, such as the content of a branch that is not rendered, has made no call. Also after the
    destruction (`peek`). -/
theorem lazy_origin {C : List Code} {a st : St} (h : Steps cfg C a st) (i n : Nat) (ha : ∀ k s, .sub k i n s ∉ a.log)
    {k s : Nat} (hm : .sub k i n s ∈ st.log) : ∃ v, Origin cfg C st.log (.store i n v) := by
  have fs : ∀ {x y : St} (f : SFrame x y), Ev.sub k i n s ∈ y.log → Ev.sub k i n s ∈ x.log := by
    intro x y f hy
    obtain ⟨l, hl, hp⟩ := f.log
    rw [hl] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact absurd (hp _ hy) (by simp [Ev.fromStore])
    · exact hy
  have cu : ∀ md g (x : St), Ev.sub k i n s ∈ (callUnsub cfg md g x).2.2.log → Ev.sub k i n s ∈ x.log := by
    intro md g x; unfold callUnsub; dsimp only; split
    · exact id
    · intro hy; have := fs (sexec_frame _ _ _ _ _ _) hy; simpa [note, setSub] using this
  have rl : ∀ md j m (x : St), Ev.sub k i n s ∈ (release cfg md j m x).2.2.log → Ev.sub k i n s ∈ x.log := by
    intro md j m x; unfold release; dsimp only; split
    · exact id
    · intro hy; have := cu _ _ _ hy; exact this
  have su : ∀ md g (x : St), Ev.sub k i n s ∈ (subscribeTo cfg md g x).2.2.log → Ev.sub k i n s ∈ x.log := by
    intro md g x; unfold subscribeTo; dsimp only; split
    · split <;> exact fun hy => fs (sexec_frame _ _ _ _ _ _) hy
    · exact id
  induction h with
  | refl => exact absurd hm (ha k s)
  | note st e he _ ih =>
    have : .sub k i n s ∈ st.log := by
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [Ev.plain] at he
      · exact hm
    obtain ⟨v, o⟩ := ih this
    exact ⟨v, o.mono fun _ h => List.mem_cons_of_mem _ h⟩
  | sig st md j v _ ih =>
    obtain ⟨v', o⟩ := ih (fs (setSrc_frame _ _ _ _) hm)
    exact ⟨v', o.mono fun _ h => (setSrc_frame md st (.sig j) v).grow.mem h⟩
  | storeGet st md j m v ho _ ih =>
    have g := grow_storeGet cfg md j m v st
    by_cases e : j = i ∧ m = n
    · obtain ⟨rfl, rfl⟩ := e; exact ⟨v, ho.mono fun _ h => g.mem h⟩
    · have t := touch_eq st j m
      have : .sub k i n s ∈ st.log := by
        revert hm
        unfold storeGet; dsimp only
        split
        · exact id
        · split
          · split
            · intro hm; rw [← t.2.2.2.2.1]; exact hm
            · split
              · unfold peek; dsimp only
                split <;> rename_i e1
                · intro hm
                  have := su md _ _ (by rw [e1]; exact hm)
                  simpa [note, newSub, t.2.2.2.2.1] using this
                · split <;> rename_i e2 <;> intro hm
                  all_goals
                    have h1 := cu md _ _ (by rw [e2]; exact hm)
                    have := su md _ _ (by rw [e1]; exact h1)
                    simpa [note, newSub, t.2.2.2.2.1] using this
              · intro hm; rw [← t.2.2.2.2.1]; exact hm
          · split
            · intro hm; simpa [readRec, note, t.2.2.2.2.1] using hm
            · have fin : ∀ x : St, Ev.sub k i n s ∈ x.log → x.log = (release cfg md j m (note (.change j m v) (touch j m st))).2.2.log → Ev.sub k i n s ∈ st.log := by
                intro x hx e; rw [e] at hx; have := rl _ _ _ _ hx; simpa [note, t.2.2.2.2.1] using this
              split <;> rename_i e1
              · intro hm; exact fin _ hm (by rw [e1])
              · rename_i ds st1
                intro hm
                refine fin st1 ?_ (by rw [e1])
                revert hm
                unfold reopen; split
                · split <;> intro hm <;> simpa [readRec, clearRec, note, setRec, silent] using hm
                · rename_i s' _
                  have op : Ev.sub k i n s ∈ (openRec cfg j m s' st1).log → Ev.sub k i n s ∈ st1.log := by
                    unfold openRec; dsimp only
                    have ne : ¬(k = st1.nsub ∧ i = j ∧ n = m ∧ s = s') := fun h => e ⟨h.2.1.symm, h.2.2.1.symm⟩
                    split <;> simp [note, setRec, newSub, silent, ne] <;> intro h1 h2 h3 _ <;> exact absurd ⟨h2.symm, h3.symm⟩ e
                  dsimp only
                  split <;> rename_i e2 <;> intro hm
                  · exact op (su md _ _ (by rw [e2]; exact hm))
                  · exact op (su md _ _ (by rw [e2]; exact hm))
      obtain ⟨v', o⟩ := ih this
      exact ⟨v', o.mono fun _ h => g.mem h⟩
  | callSet st md s' v _ ih =>
    have : .sub k i n s ∈ st.log := by
      revert hm; unfold callSet; split
      · intro hm; have := fs (sexec_frame _ _ _ _ _ _) hm; simpa [note] using this
      · exact id
    obtain ⟨v', o⟩ := ih this
    exact ⟨v', o.mono fun _ h => (grow_callSet cfg md s' v st).mem h⟩
  | assign st md j m x v _ ih =>
    have : .sub k i n s ∈ st.log := by
      have f0 := fun hy => fs (setSrc_frame md st (.sig x) v) hy
      revert hm f0; unfold assignName
      split <;> rename_i e0 <;> rw [e0] <;> intro hm f0
      · exact f0 hm
      · refine f0 ?_
        revert hm; split
        · split <;> rename_i e1 <;> intro hm
          · have := rl _ _ _ _ (by rw [e1]; exact hm); simpa [note] using this
          · rename_i ds1 st2
            have hm : Ev.sub k i n s ∈ st2.log := by simpa [dropRec, note, setRec, silent] using hm
            have := rl _ _ _ _ (by rw [e1]; exact hm); simpa [note] using this
        · exact id
    obtain ⟨v', o⟩ := ih this
    exact ⟨v', o.mono fun _ h => (grow_assignName cfg md j m x v st).mem h⟩
  | commit st0 st d r ds _ _ _ _ ih =>
    have e : (commit st d r ds).log = st.log := by unfold commit; dsimp only; split <;> rfl
    rw [e] at hm ⊢; exact ih hm
  | mount st e he _ ih =>
    obtain ⟨v, o⟩ := ih (by simpa [note, setEff] using hm)
    exact ⟨v, o.mono fun _ h => List.mem_cons_of_mem _ h⟩
  | stop st e he _ ih =>
    obtain ⟨v, o⟩ := ih (by simpa [note, setEff] using hm)
    exact ⟨v, o.mono fun _ h => List.mem_cons_of_mem _ h⟩
  | disarm st e _ ih => exact ih hm
  | ran st st' e ds _ _ hg ih ih' => exact ih' hm
  | begin st p v f _ ih => exact ih hm
  | close st j _ ih =>
    have ra : ∀ ns (x : St), Ev.sub k i n s ∈ (releaseAll cfg j ns x).log → Ev.sub k i n s ∈ x.log := by
      intro ns
      induction ns with
      | nil => intro x; exact id
      | cons m ns ih2 =>
        intro x hx; unfold releaseAll at hx; dsimp only at hx
        have := ih2 _ hx
        refine rl .teardown j m _ ?_
        revert this; split
        · exact id
        · intro h; simpa [note] using h
    have : .sub k i n s ∈ st.log := by
      revert hm; unfold close; split
      · exact id
      · intro hm
        have := ra _ _ (by simpa [note] using hm : Ev.sub k i n s ∈ (releaseAll cfg j (st.keys j).reverse (note (.destroy j) st)).log)
        simpa [note] using this
    obtain ⟨v', o⟩ := ih this
    exact ⟨v', o.mono fun _ h => (grow_close cfg j st).mem h⟩

/-- store.sub.lazy for whole programs: a store subscription that occurs in no code that has run has
    made no call of `subscribe`. -/
theorem never_evaluated_never_subscribed (ops : List Op) (sig cur : Nat → Val) (i n : Nat)
    (hn : ∀ v, ¬Origin cfg (codesOf ops) (runOps cfg ops (init sig cur)).log (.store i n v)) (k s : Nat) :
    .sub k i n s ∉ (runOps cfg ops (init sig cur)).log := by
  intro hm
  obtain ⟨v, o⟩ := lazy_origin (steps_runOps ops (init sig cur)) i n (by simp [init]) hm
  exact hn v o

/-! ## Values passed during `subscribe` -/

/-- The first call of a subscriber, and every one before `subscribe` has returned, is accepted in all code,
    also while a derived is evaluated, and changes the value of the source without a new version. -/
theorem run_during_subscribe {st : St} {md : Mode} {s h : Nat} {v : Val} (hn : h < st.nsub) (hs : (st.sub h).s = s)
    (ht : (st.sub h).tmp = false) (hc : (st.tbl (st.sub h).i (st.sub h).n).cur = some h) (hfst : (st.sub h).first = true) :
    (passRun cfg md s h v st).1 = .ok .undef ∧
    ((passRun cfg md s h v st).2.cell (.rcd (st.sub h).i (st.sub h).n)).val = v ∧
    ∀ x, ((passRun cfg md s h v st).2.cell x).ver = (st.cell x).ver := by
  unfold passRun
  dsimp only
  rw [ite_eq_left ⟨hn, hs⟩, ht, hfst, hc]
  simp [note, silent, upd]
  intro x; split <;> simp_all

/-- store.sub.initial-sync-values: in an evaluation that subscribes, in any code (`md.der`: a derived),
    the values that the store passes to its subscriber before `subscribe` returns are all accepted
    (none is refused as an unsafe mutation) and leave the version of the source, so that no
    reaction that depends on it is found out of date; the source ends with the last of them. (Compared
    with the state after the unsubscriber of the previous store has run, `ended`.) -/
theorem initial_sync_values {st st' : St} {md : Mode} {i n s : Nat} {w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hg : st.gone i = false) (hs : prevStore i n st.log ≠ .obj s) (h : storeGet cfg md i n (.obj s) st = (.ok w, ds, st')) :
    (st'.cell (.rcd i n)).ver = ((ended cfg md i n (.obj s) st).2.2.cell (.rcd i n)).ver ∧
    (∀ v, .refused st.nsub v ∉ st'.log) ∧ (st'.cell (.rcd i n)).val.same ((lastRun st.nsub st'.log).getD .undef) := by
  have I := hr.inv hf
  have I' : Inv st' := by have := storeGet_inv hf md i n (.obj s) I; rwa [h] at this
  have sc := store_change hr hf hg hs h
  have cu := I'.cur i n _ (I'.uns i n _ sc.2.2.1).1
  have ha := accepted_of_ok h
  have hs' : (st.tbl i n).store ≠ .obj s := by rw [I.prv]; exact hs
  have fr0 : ∀ v, .refused st.nsub v ∉ st.log := fun v hm => Nat.lt_irrefl _ (I.frs' _ _ hm rfl)
  have t := touch_eq st i n
  have rt := release_tbl cfg md i n (note (.change i n (.obj s)) (touch i n st))
  have ge : Grow st (ended cfg md i n (.obj s) st).2.2 := ((grow_touch i n st).trans (grow_note _ _)).trans (grow_release _ _ _ _ _)
  have Ie : Inv (ended cfg md i n (.obj s) st).2.2 :=
    release_inv hf md i n ((touch_inv I i n).note rfl) (.inl ⟨_, _, by rw [show (note (.change i n (.obj s)) (touch i n st)).tbl = st.tbl from t.1]; exact fun h => hs' h.symm, .inl rfl⟩)
  rw [storeGet_change ha hg hs'] at h
  split at h
  · simp at h
  · rename_i ds1 st1 e1
    rw [e1] at Ie
    have ns : st1.nsub = st.nsub := by
      have := rt.2.2.2; unfold ended at e1; rw [e1] at this; exact this.trans t.2.2.2.1
    have o := openRec_rec (cfg := cfg) i n s st1
    simp only [reopen, Val.object] at h
    rw [e1]; simp only
    rw [ns] at o h
    have key : ∀ (c : SCode), let y := (sexec cfg md.untrack (.subscribe st.nsub) s c (openRec cfg i n s st1)).2.2
        (y.cell (.rcd i n)).ver = (st1.cell (.rcd i n)).ver ∧ (∀ v, .refused st.nsub v ∉ y.log) := by
      intro c
      have P := sexec_ind (cfg := cfg) (md := md.untrack) (b := .subscribe st.nsub) (s := s)
        (P := fun y => (y.tbl i n).cur = some st.nsub ∧ st.nsub < y.nsub ∧ (y.sub st.nsub).i = i ∧ (y.sub st.nsub).n = n ∧
          (y.sub st.nsub).tmp = false ∧ (y.sub st.nsub).first = true ∧ (y.cell (.rcd i n)).ver = (st1.cell (.rcd i n)).ver ∧
          ∀ v, .refused st.nsub v ∉ y.log) ?_ ?_ ?_ c (openRec cfg i n s st1) ?_
      · exact ⟨P.2.2.2.2.2.2.1, P.2.2.2.2.2.2.2⟩
      · intro y j v hy
        have f := setSrc_frame md.untrack y (.sig j) v
        have sb := setSrc_sub md.untrack y (.sig j) v
        refine ⟨by rw [f.tbl]; exact hy.1, by rw [f.nsub]; exact hy.2.1, by rw [sb.1]; exact hy.2.2.1, by rw [sb.1]; exact hy.2.2.2.1,
          by rw [sb.1]; exact hy.2.2.2.2.1, by rw [sb.1]; exact hy.2.2.2.2.2.1, ?_, by rw [sb.2]; exact hy.2.2.2.2.2.2.2⟩
        rw [← hy.2.2.2.2.2.2.1]
        unfold setSrc; split
        · rfl
        · split
          · split <;> rfl
          · simp [writeSrc, upd]
      · intro y m hy; exact hy
      · intro y g v hy
        have f := passRun_frame cfg md.untrack s g v y
        obtain ⟨g0, hg0⟩ := f.sub st.nsub
        refine ⟨by rw [f.tbl]; exact hy.1, by rw [f.nsub]; exact hy.2.1, by rw [hg0]; exact hy.2.2.1, by rw [hg0]; exact hy.2.2.2.1,
          by rw [hg0]; exact hy.2.2.2.2.1, by rw [hg0]; exact hy.2.2.2.2.2.1, ?_⟩
        by_cases e : g = st.nsub
        · subst e
          unfold passRun; dsimp only
          split
          · rw [hy.2.2.2.2.1, hy.2.2.2.2.2.1, hy.2.2.1, hy.2.2.2.1, hy.1]
            simp only [Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, and_false, ite_true]
            refine ⟨?_, by simpa [note, silent] using hy.2.2.2.2.2.2.2⟩
            show ((silent y (.rcd i n) v).cell _).ver = _
            rw [ver_silent]; exact hy.2.2.2.2.2.2.1
          · exact hy.2.2.2.2.2.2
        · unfold passRun; dsimp only
          split
          · split
            · simpa [note, setSub] using hy.2.2.2.2.2.2
            · split
              · simpa [note] using hy.2.2.2.2.2.2
              · rename_i hc
                have hc : (y.tbl (y.sub g).i (y.sub g).n).cur = some g := by simpa [hf] using hc
                have ne : Src.rcd i n ≠ .rcd (y.sub g).i (y.sub g).n := by
                  intro h2; injection h2 with h2 h3; rw [← h2, ← h3, hy.1] at hc; injection hc with hc; exact e hc.symm
                split
                · refine ⟨?_, by simpa [note, silent] using hy.2.2.2.2.2.2.2⟩
                  show ((silent y _ v).cell _).ver = _
                  rw [ver_silent]; exact hy.2.2.2.2.2.2.1
                · have sb := setSrc_sub md.untrack y (.rcd (y.sub g).i (y.sub g).n) v
                  have vr : ((setSrc md.untrack y (.rcd (y.sub g).i (y.sub g).n) v).2.cell (.rcd i n)).ver = (y.cell (.rcd i n)).ver := by
                    unfold setSrc; split
                    · rfl
                    · split
                      · split <;> rfl
                      · simp only [writeSrc, upd]; rw [ite_eq_right ne]
                  split <;> rename_i e2 <;> rw [e2] at sb vr <;> simp only at sb vr
                  · refine ⟨vr.trans hy.2.2.2.2.2.2.1, fun v' => ?_⟩
                    simp only [note, List.mem_cons, sb.2, Ev.refused.injEq, not_or]
                    exact ⟨fun h => e h.1.symm, hy.2.2.2.2.2.2.2 v'⟩
                  · refine ⟨vr.trans hy.2.2.2.2.2.2.1, fun v' => ?_⟩
                    simp only [note, List.mem_cons, sb.2, reduceCtorEq, false_or]
                    exact hy.2.2.2.2.2.2.2 v'
          · exact hy.2.2.2.2.2.2
      · refine ⟨by rw [o.1], by rw [o.2.1]; exact Nat.lt_succ_self _, by rw [o.2.2.2.2], by rw [o.2.2.2.2], by rw [o.2.2.2.2], by rw [o.2.2.2.2], ?_, ?_⟩
        · simp only [openRec, hf, ite_true]
          exact ver_silent st1 (.rcd i n) (.rcd i n) .undef
        · intro v hm
          have hm : Ev.refused st.nsub v ∈ st1.log := by
            revert hm; unfold openRec; dsimp only; split <;> simp [note, setRec, newSub, silent]
          exact absurd (Ie.frs' _ _ hm rfl) (by simp only [ns]; exact Nat.lt_irrefl _)
    split at h
    · simp at h
    · rename_i ds2 st2 e2
      simp only [readRec, Prod.mk.injEq, Res.ok.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      have k := key ((cfg.sto s).subscribe st.nsub)
      have e3 : st2.cell = (sexec cfg md.untrack (.subscribe st.nsub) s ((cfg.sto s).subscribe st.nsub) (openRec cfg i n s st1)).2.2.cell ∧
          st2.log = (sexec cfg md.untrack (.subscribe st.nsub) s ((cfg.sto s).subscribe st.nsub) (openRec cfg i n s st1)).2.2.log := by
        unfold subscribeTo at e2; dsimp only at e2; rw [o.2.2.2.2] at e2; simp only at e2
        split at e2
        · split at e2 <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and] at e2
          obtain ⟨_, _, rfl⟩ := e2; exact ⟨rfl, rfl⟩
        · simp at e2
      refine ⟨?_, ?_, cu.2.2.2.2.2⟩
      · show (st2.cell _).ver = _; rw [e3.1]; exact k.1
      · show ∀ v, _ ∉ st2.log; rw [e3.2]; exact k.2

/-! ## Points of a run -/

theorem Steps.more {C C' : List Code} (hC : ∀ c ∈ C, c ∈ C') {a b : St} (h : Steps cfg C a b) : Steps cfg C' a b := by
  induction h with
  | refl => exact .refl
  | note st e he _ ih => exact .note st e he ih
  | sig st md i v _ ih => exact .sig st md i v ih
  | storeGet st md i n v ho _ ih =>
    refine .storeGet st md i n v ?_ ih
    cases ho with
    | code c h1 h2 => exact .code c (hC c h1) h2
    | der d h1 h2 => exact .der d h1 h2
    | eff e h1 h2 => exact .eff e h1 h2
    | tear e c h1 h2 h3 => exact .tear e c h1 h2 h3
    | life e v c h1 h2 h3 => exact .life e v c h1 h2 h3
  | callSet st md s v _ ih => exact .callSet st md s v ih
  | assign st md i n k v _ ih => exact .assign st md i n k v ih
  | commit st st' d r ds _ _ hg ih ih' => exact .commit st st' d r ds ih ih' hg
  | mount st e he _ ih => exact .mount st e he ih
  | stop st e he _ ih => exact .stop st e he ih
  | disarm st e _ ih => exact .disarm st e ih
  | ran st st' e ds _ _ hg ih ih' => exact .ran st st' e ds ih ih' hg
  | begin st p v f _ ih => exact .begin st p v f ih
  | close st i _ ih => exact .close st i ih

/-- An evaluation at a point of a run ends at a point of a run. -/
theorem Reach.storeGet {st : St} (h : Reach cfg st) (md : Mode) (i n : Nat) (v : Val) : Reach cfg (storeGet cfg md i n v st).2.2 := by
  obtain ⟨C, sig, cur, h⟩ := h
  exact ⟨.act (.store i n v) (fun _ => .ret .undef) :: C, sig, cur,
    .storeGet st md i n v (.code _ List.mem_cons_self (.here _)) (h.more fun c hc => List.mem_cons_of_mem _ hc)⟩

theorem Reach.callSet {st : St} (h : Reach cfg st) (md : Mode) (s : Nat) (v : Val) : Reach cfg (callSet cfg md s v st).2.2 := by
  obtain ⟨C, sig, cur, h⟩ := h; exact ⟨C, sig, cur, .callSet st md s v h⟩

/-- Every run of code from a point of a run stays at points of a run. -/
theorem Reach.exec {st : St} (h : Reach cfg st) (md : Mode) (c : Code) : Reach cfg (execAll cfg md c st).2.2 := by
  obtain ⟨C, sig, cur, h⟩ := h
  exact ⟨c :: C, sig, cur, (h.more fun c' hc => List.mem_cons_of_mem _ hc).trans
    (steps_execAll md c st fun a ha => .code c (by simp) ha)⟩

/-- The same for any continuation of a program. -/
theorem Reach.ops {st : St} (h : Reach cfg st) (ops : List Op) : Reach cfg (runOps cfg ops st) := by
  obtain ⟨C, sig, cur, h⟩ := h
  exact ⟨codesOf ops ++ C, sig, cur, (h.more fun c' hc => List.mem_append_right _ hc).trans
    (steps_ops ops st fun c hc => List.mem_append_left _ hc)⟩

/-! ## Earlier subscriptions -/

/-- At every point of every run, each earlier subscription of a store subscription that the record does not
    have open has been ended, by exactly one call. -/
theorem ended_once {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) {i n s k : Nat} {o : RObj} (hk : .sub k i n s ∈ st.log)
    (ho : (st.sub k).res = some o) (ht : (target k o).isSome = true) (hu : (st.tbl i n).unsub ≠ some k) : unsubCount k st.log = 1 := by
  have I := hr.inv hf
  have m := I.mem1 _ _ _ _ hk
  have cn := I.cnt k
  have c1 : (st.sub k).closed = 1 := by
    have : (st.sub k).closed ≠ 0 := by
      intro h0
      have op := I.opn k m.1 (by simp) m.2.2.2.2 (by rw [ho]; simp) h0
      rw [m.2.1, m.2.2.1] at op; exact hu op
    have := cn.1; omega
  have := cn.2; rw [c1, ho] at this; simpa [ht] using this

/-- store.sub.store-change and store.sub.nullish: when the store name becomes `undefined` or `null`, the
    evaluation ends the previous subscription. After it no subscription of the store subscription is
    open, and each one has been ended by exactly one call. -/
theorem store_change_nullish {st st' : St} {md : Mode} {i n : Nat} {v w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hg : st.gone i = false) (hv : v.nullish = true) (hs : prevStore i n st.log ≠ v) (h : storeGet cfg md i n v st = (.ok w, ds, st')) :
    (st'.tbl i n).unsub = none ∧
    ∀ k s o, .sub k i n s ∈ st'.log → (st'.sub k).res = some o → (target k o).isSome = true → unsubCount k st'.log = 1 := by
  have r1 : Reach cfg st' := by have := hr.storeGet md i n v; rwa [h] at this
  have ha := accepted_of_ok h
  have u : (st'.tbl i n).unsub = none := by
    rw [storeGet_change ha hg (by rw [(hr.inv hf).prv]; exact hs)] at h
    split at h
    · simp at h
    · have ob : v.object = none := by cases v <;> simp_all [Val.nullish, Val.object]
      simp only [reopen, ob, hv, ite_true, readRec, Prod.mk.injEq] at h
      rw [← h.2.2]; simp [clearRec, note, setRec]
  exact ⟨u, fun k s o h1 h2 h3 => ended_once r1 hf h1 h2 h3 (by rw [u]; simp)⟩

/-! ## Destruction of the instance -/

/-- store.sub.unsubscribe-destroy: once the instance is destroyed, and at every later point, the function
    or method that ends the subscription has been called exactly once for every subscription of its
    table, also if one of them threw. -/
theorem unsubscribe_destroy {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) {i : Nat} (hg : st.gone i = true)
    {h n s : Nat} (hm : .sub h i n s ∈ st.log) {o : RObj} (ho : (st.sub h).res = some o) (ht : (target h o).isSome = true) :
    unsubCount h st.log = 1 := by
  have I := hr.inv hf
  have m := I.mem1 _ _ _ _ hm
  have c := I.cnt h
  have : (st.sub h).closed ≠ 0 := by
    intro h0
    have op := I.opn h m.1 (by simp) m.2.2.2.2 (by rw [ho]; simp) h0
    have u := I.uns _ _ _ op
    rw [m.2.1, hg] at u; simp at u
  have c1 : (st.sub h).closed = 1 := by have := c.1; omega
  have := c.2; rw [c1, ho] at this; simpa [ht] using this

/-- The destruction of an instance (`close`) makes it destroyed. -/
theorem close_gone (i : Nat) (st : St) : (close cfg i st).gone i = true := by
  unfold close; split
  · assumption
  · simp [note, upd]

/-- No unsubscriber is ever called twice, at any point of any run. -/
theorem unsubscribe_at_most_once {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) (h : Nat) : unsubCount h st.log ≤ 1 := by
  have c := (hr.inv hf).cnt h
  rw [c.2]; split
  · exact c.1
  · exact Nat.zero_le _

/-- store.sub.lifetime: at every point of every run, each call that ended a subscription was made because
    the store subscription was evaluated with another store, because another store was assigned to
    its store name, or during the destruction of the component instance. So the destruction of an
    effect or a block that evaluated it never ends it; and by `subscribe_once` and
    `same_store_no_call` no evaluation in a new block subscribes again. -/
theorem lifetime {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) {l rest : List Ev} {h : Nat} {t : Option Nat}
    (hl : st.log = l ++ .unsub h t :: rest) {i n s : Nat} (hm : .sub h i n s ∈ rest) :
    (∃ v rest', v ≠ .obj s ∧ (rest = .change i n v :: rest' ∨ rest = .assign i n v :: rest')) ∨ .destroy i ∈ rest :=
  (hr.inv hf).uok l _ rest hl i n s hm

/-- store.sub.lifetime, the destruction of an effect or block without a teardown function: no table and no
    subscription changes, and nothing of a store is called. -/
theorem stop_keeps {st : St} {e : Nat} (ht : cfg.tear e = none) :
    (doLife cfg st (.stop e)).tbl = st.tbl ∧ (doLife cfg st (.stop e)).sub = st.sub ∧ (doLife cfg st (.stop e)).cell = st.cell ∧
    ((doLife cfg st (.stop e)).log = st.log ∨ (doLife cfg st (.stop e)).log = .stop e :: st.log) := by
  show (if _ then _ else st : St).tbl = _ ∧ (if _ then _ else st : St).sub = _ ∧ (if _ then _ else st : St).cell = _ ∧ ((if _ then _ else st : St).log = _ ∨ (if _ then _ else st : St).log = _)
  split
  · unfold runTear; rw [ht]; dsimp only; split <;> exact ⟨rfl, rfl, rfl, .inr rfl⟩
  · exact ⟨rfl, rfl, rfl, .inl rfl⟩

/-! ## After the destruction -/

/-- The value kept for step 4 of StoreGet is the last one passed. -/
def Kept (h : Nat) (y : St) : Prop :=
  (y.sub h).tmp = true ∧ h < y.nsub ∧ (y.sub h).got = (lastRun h y.log).getD .undef

theorem kept_sexec {h : Nat} (md : Mode) (b : By) (s : Nat) (c : SCode) {y : St} (hy : Kept h y) :
    Kept h (sexec cfg md b s c y).2.2 := by
  refine sexec_ind (P := Kept h) ?_ ?_ ?_ c y hy
  · intro y i v hy
    have sb := setSrc_sub md y (.sig i) v
    unfold Kept; rw [sb.1, sb.2, (setSrc_frame md y (.sig i) v).nsub]; exact hy
  · intro y m hy; exact hy
  · intro y g v hy
    have other : ∀ (y' : St) (e : Ev), y'.sub = y.sub → y'.nsub = y.nsub → y'.log = e :: y.log → e.passes h = none → Kept h y' := by
      intro y' e h1 h2 h3 h4
      unfold Kept; rw [h1, h2, h3]
      refine ⟨hy.1, hy.2.1, ?_⟩
      simp only [lastRun, List.findSome?_cons, h4]; exact hy.2.2
    by_cases e : g = h
    · subst e
      unfold passRun; dsimp only
      split
      · rw [hy.1]
        simp only [ite_true]
        refine ⟨by simp [note, setSub, upd, hy.1], hy.2.1, ?_⟩
        simp [note, setSub, upd, lastRun, Ev.passes, List.findSome?_cons]
      · exact hy
    · unfold passRun; dsimp only
      split
      · split
        · refine ⟨?_, hy.2.1, ?_⟩
          · simp only [note, setSub, upd]; rw [ite_eq_right (fun e' => e e'.symm)]; exact hy.1
          · simp only [note, setSub, upd]; rw [ite_eq_right (fun e' => e e'.symm)]
            simp only [lastRun, List.findSome?_cons, Ev.passes, ite_eq_right e]; exact hy.2.2
        · split
          · exact other _ (.stale g v) rfl rfl rfl (by simp [Ev.passes, e])
          · split
            · exact other _ (.run g _ _ v) rfl rfl rfl (by simp [Ev.passes, e])
            · have sb := setSrc_sub md y (.rcd (y.sub g).i (y.sub g).n) v
              have ns := (setSrc_frame md y (.rcd (y.sub g).i (y.sub g).n) v).nsub
              split <;> rename_i e2 <;> rw [e2] at sb ns
              · exact other _ (.refused g v) sb.1 ns (congrArg (_ :: ·) sb.2) (by simp [Ev.passes])
              · exact other _ (.run g _ _ v) sb.1 ns (congrArg (_ :: ·) sb.2) (by simp [Ev.passes, e])
      · exact hy

/-- store.sub.destroyed, after the subscriptions have been removed: an evaluation subscribes to the
    store, returns the last value that the store passed to this subscriber (`undefined` if none), and
    has called its unsubscriber once; no table changes, and no subscription of a table is made. -/
theorem destroyed_value {st st' : St} {md : Mode} {i n s : Nat} {w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hg : st.gone i = true) (h : storeGet cfg md i n (.obj s) st = (.ok w, ds, st')) :
    .peek st.nsub s ∈ st'.log ∧ w = (lastRun st.nsub st'.log).getD .undef ∧ unsubCount st.nsub st'.log = 1 ∧ st'.tbl = st.tbl := by
  have I := hr.inv hf
  have ha := accepted_of_ok h
  have t := touch_eq st i n
  rw [storeGet_gone ha hg] at h
  simp only [Val.nullish, Bool.false_eq_true, ite_false, Val.object, peek] at h
  rw [t.2.2.2.1] at h
  have x0 : Kept st.nsub (note (.peek st.nsub s) (newSub (touch i n st) i n s true)) := by
    refine ⟨by simp [note, newSub, upd, t.2.2.2.1], by simp [note, newSub, t.2.2.2.1], ?_⟩
    have := (I.frs st.nsub (Nat.le_refl _)).1
    simp only [lastRun] at this
    simp [note, newSub, upd, t.2.2.2.1, t.2.2.2.2.1, lastRun, List.findSome?_cons, Ev.passes, this]
  have x1 : (note (.peek st.nsub s) (newSub (touch i n st) i n s true)).tbl = st.tbl := t.1
  have x2 : Inv (note (.peek st.nsub s) (newSub (touch i n st) i n s true)) := (newSub_inv (touch_inv I i n) i n s).note rfl
  have x3 : (note (.peek st.nsub s) (newSub (touch i n st) i n s true)).sub st.nsub = ⟨i, n, s, true, true, .undef, none, 0⟩ := by
    simp [note, newSub, upd, t.2.2.2.1]
  have x4 : .peek st.nsub s ∈ (note (.peek st.nsub s) (newSub (touch i n st) i n s true)).log := by simp [note]
  revert h x0 x1 x2 x3 x4
  generalize note (.peek st.nsub s) (newSub (touch i n st) i n s true) = x
  intro h x0 x1 x2 x3 x4
  split at h
  · simp at h
  · rename_i ds1 y e1
    have p := subscribeTo_post e1
    have g1 := grow_subscribeTo cfg md st.nsub x
    have I2 := (subscribeTo_inv hf (md := md) x2 (h := st.nsub) x0.2.1 (by rw [x3]) (by rw [x3])).2 _ _ e1
    have k1 : Kept st.nsub y := by
      have k := kept_sexec (cfg := cfg) md.untrack (.subscribe st.nsub) (x.sub st.nsub).s ((cfg.sto (x.sub st.nsub).s).subscribe st.nsub) x0
      unfold subscribeTo at e1; dsimp only at e1
      split at e1
      · split at e1 <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and] at e1
        obtain ⟨_, _, rfl⟩ := e1
        refine ⟨by simp only [setSub, upd, ite_true]; exact k.1, k.2.1, by simp only [setSub, upd, ite_true]; exact k.2.2⟩
      · simp at e1
    split at h
    · simp at h
    · rename_i ds2 z e2
      simp only [Prod.mk.injEq, Res.ok.injEq] at h
      obtain ⟨rfl, _, rfl⟩ := h
      have g2 := grow_callUnsub cfg md st.nsub y
      rw [e1] at g1; rw [e2] at g2
      have c0 : unsubCount st.nsub y.log = 0 := by
        have := (I2.cnt st.nsub).2; rw [p.2.2.2.2.1, x3] at this; simpa using this
      cases hres : (y.sub st.nsub).res with
      | none => exact absurd hres (p.2.2.2.2.2.2.2.2.2 rfl).1
      | some o =>
        cases ht : target st.nsub o with
        | none =>
          exfalso
          have : (callUnsub cfg md st.nsub y).1 = some .typeError := by
            unfold callUnsub; dsimp only; rw [show (y.sub st.nsub).res.bind (target st.nsub) = none by rw [hres]; exact ht]
          rw [e2] at this; simp at this
        | some t' =>
          have cn := callUnsub_count (cfg := cfg) (md := md) hres ht st.nsub
          rw [e2, c0] at cn
          have hb : (y.sub st.nsub).res.bind (target st.nsub) = some t' := by rw [hres]; exact ht
          have k2 : Kept st.nsub z ∧ z.tbl = y.tbl := by
            have e2' := congrArg (fun r => r.2.2) e2
            simp only at e2'
            unfold callUnsub at e2'; dsimp only at e2'; rw [hb] at e2'
            dsimp only at e2'
            rw [← e2']
            refine ⟨kept_sexec md _ _ _ ⟨by simp only [note, setSub, upd, ite_true]; exact k1.1, k1.2.1, ?_⟩, (sexec_frame _ _ _ _ _ _).tbl⟩
            simp only [note, setSub, upd, ite_true, lastRun, List.findSome?_cons, Ev.passes]; exact k1.2.2
          exact ⟨g2.mem (g1.mem x4), k2.1.2.2, by simpa using cn, by rw [k2.2, p.1, x1]⟩

/-- store.sub.destroyed, while the subscriptions are still active: in a teardown function that runs before
    the subscriptions are removed (step 5 of StoreGet) an evaluation returns the value of the source: its
    value in the teardown view if it was written in the batch that runs the teardown
    (sec-teardownvalue), and otherwise the last value that the store passed. -/
theorem destroying {st st' : St} {i n s : Nat} {w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hg : st.gone i = false) (h : storeGet cfg .teardown i n (.obj s) st = (.ok w, ds, st')) :
    (∃ v, st'.view.find? (·.1 = .rcd i n) = some (.rcd i n, v) ∧ w = v) ∨
    (st'.view.find? (·.1 = .rcd i n) = none ∧
      ∃ k, lastSub i n st'.log = some k ∧ .sub k i n s ∈ st'.log ∧ w.same ((lastRun k st'.log).getD .undef)) := by
  cases hv : st'.view.find? (·.1 = .rcd i n) with
  | none => exact .inr ⟨rfl, store_value hr hf h hg fun _ => hv⟩
  | some e =>
    left
    have he : e.1 = .rcd i n := by simpa using List.find?_some hv
    obtain ⟨a, b⟩ := e
    simp only at he; subst he
    refine ⟨b, rfl, ?_⟩
    rw [(storeGet_post h hg).2.1]
    simp [Val.nullish, readSrc, Mode.teardown, hv]

/-- store.sub.destroyed, assignments: `store.set(v)` is called in every state, destroyed or not, and in every
    code; what the operation gives is the completion of this call. -/
theorem set_always {st : St} {md : Mode} {s : Nat} {v : Val} (hc : cfg.callable s = true)
    (rd : Mode → Nat → St → Res × List Dep × St) :
    ∃ l, (doAct cfg rd md (.set s v) st).2.2.log = l ++ .setCall s v :: st.log ∧ (∀ e ∈ l, e.fromStore = true) ∧
    (doAct cfg rd md (.set s v) st).2.2 = (sexec cfg md (.set s) s ((cfg.sto s).set v) (note (.setCall s v) st)).2.2 := by
  show ∃ l, (callSet cfg md s v st).2.2.log = _ ∧ _ ∧ (callSet cfg md s v st).2.2 = _
  unfold callSet; rw [ite_eq_left hc]
  obtain ⟨l, h1, h2⟩ := (sexec_frame cfg md (.set s) s ((cfg.sto s).set v) (note (.setCall s v) st)).log
  exact ⟨l, h1, h2, rfl⟩

/-! ## Instances -/

/-- store.sub.per-instance: an evaluation changes no other record, in particular none of another instance. -/
theorem other_records {st : St} {md : Mode} {i n j m : Nat} {v : Val} (hne : ¬(j = i ∧ m = n)) :
    (storeGet cfg md i n v st).2.2.tbl j m = st.tbl j m := by
  have t := touch_eq st i n
  unfold storeGet; dsimp only
  split
  · rfl
  · split
    · split
      · show (touch i n st).tbl j m = _; rw [t.1]
      · split
        · rename_i s _
          unfold peek; dsimp only
          split <;> rename_i e1 <;> have p := subscribeTo_post e1
          · show _ = _; simp only; rw [p.1]; simp [note, newSub, t.1]
          · rename_i ds1 y
            have cu : ∀ k, (callUnsub cfg md k y).2.2.tbl = y.tbl := by
              intro k; unfold callUnsub; dsimp only; split
              · rfl
              · exact (sexec_frame _ _ _ _ _ _).tbl
            split <;> rename_i e2 <;> have c := cu (touch i n st).nsub <;> rw [e2] at c <;> simp only at c ⊢ <;>
              rw [c, p.1] <;> simp [note, newSub, t.1]
        · show (touch i n st).tbl j m = _; rw [t.1]
    · split
      · show (touch i n st).tbl j m = _; rw [t.1]
      · have rt := (release_tbl cfg md i n (note (.change i n v) (touch i n st))).1
        have rt' : (release cfg md i n (note (.change i n v) (touch i n st))).2.2.tbl j m = st.tbl j m := by
          rw [rt]; simp only [setRec]; rw [ite_eq_right hne]; show (touch i n st).tbl j m = _; rw [t.1]
        split <;> rename_i e1 <;> rw [e1] at rt'
        · exact rt'
        · rename_i ds1 y
          simp only at rt'
          rw [← rt']
          unfold reopen
          split
          · split <;> (show (setRec _ _ _ _).tbl j m = _) <;> simp only [setRec] <;> rw [ite_eq_right hne] <;> rfl
          · rename_i s _
            have op : (openRec cfg i n s y).tbl j m = y.tbl j m := by
              unfold openRec; dsimp only
              split <;> (show (setRec _ _ _ _).tbl j m = _) <;> simp only [setRec] <;> rw [ite_eq_right hne] <;> rfl
            dsimp only
            split <;> rename_i e2 <;> have p := subscribeTo_post e2
            · simp only; rw [p.1]; exact op
            · show (setRec _ _ _ _).tbl j m = _
              simp only [setRec]; rw [ite_eq_right hne, p.1]; exact op

/-- store.sub.per-instance: two instances that evaluate a subscription to the same store, of which
    neither has one yet, make two calls of `subscribe`, and both subscriptions are open. -/
theorem per_instance {st st1 st2 : St} {md md' : Mode} {i j n m s : Nat} {w w' : Val} {ds ds' : List Dep} (hr : Reach cfg st)
    (hf : cfg.fixed = true) (hij : i ≠ j) (hi : st.gone i = false) (hj : st.gone j = false)
    (h1 : prevStore i n st.log ≠ .obj s) (h2 : prevStore j m st.log ≠ .obj s)
    (e1 : storeGet cfg md i n (.obj s) st = (.ok w, ds, st1)) (e2 : storeGet cfg md' j m (.obj s) st1 = (.ok w', ds', st2)) :
    ∃ k k', k ≠ k' ∧ .sub k i n s ∈ st2.log ∧ .sub k' j m s ∈ st2.log ∧ (st2.tbl i n).unsub = some k ∧ (st2.tbl j m).unsub = some k' := by
  have I := hr.inv hf
  have r1 : Reach cfg st1 := by have := hr.storeGet md i n (.obj s); rwa [e1] at this
  have o1 : st1.tbl j m = st.tbl j m := by
    have := other_records (cfg := cfg) (md := md) (i := i) (n := n) (v := .obj s) (st := st) (j := j) (m := m) (fun h => hij h.1.symm)
    rwa [e1] at this
  have o2 : st2.tbl i n = st1.tbl i n := by
    have := other_records (cfg := cfg) (md := md') (i := j) (n := m) (v := .obj s) (st := st1) (j := i) (m := n) (fun h => hij h.1)
    rwa [e2] at this
  have s1 := store_change hr hf hi h1 e1
  have gj : st1.gone j = false := by
    have ha := accepted_of_ok e1
    rw [storeGet_change ha hi (by rw [I.prv]; exact h1)] at e1
    split at e1
    · simp at e1
    · rename_i ds0 y e0
      have rt := release_tbl cfg md i n (note (.change i n (.obj s)) (touch i n st))
      unfold ended at e0; rw [e0] at rt
      rw [(reopen_post e1).2.2.1, rt.2.2.1]
      show (touch i n st).gone j = _; rw [(touch_eq st i n).2.1]; exact hj
  have s2 := store_change r1 hf gj (by rw [← (r1.inv hf).prv, o1, I.prv]; exact h2) e2
  have g2 : Grow st1 st2 := by have := grow_storeGet cfg md' j m (.obj s) st1; rwa [e2] at this
  refine ⟨st.nsub, st1.nsub, ?_, g2.mem s1.1, s2.1, by rw [o2]; exact s1.2.2.1, s2.2.2.1⟩
  exact Nat.ne_of_lt ((r1.inv hf).mem1 _ _ _ _ s1.1).1

/-! ## Reads after `set` -/

/-- store.sub.script-read: after `store.set(v)` (or `$store = v`), without a flush, an evaluation returns `v`,
    for every store that has passed `v` to the subscriber when `set` returns: the evaluation reads what the
    store has passed at that time. For `writable` of `svelte/store` this is no assumption
    (`script_read_writable`). -/
theorem script_read {st st2 : St} {md md' : Mode} {i n s k : Nat} {v w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hg : st.gone i = false) (hs : prevStore i n st.log = .obj s) (hk : lastSub i n st.log = some k)
    (hp : lastRun k (callSet cfg md s v st).2.2.log = some v)
    (h : storeGet cfg md' i n (.obj s) (callSet cfg md s v st).2.2 = (.ok w, ds, st2)) (hu : Unviewed md' st2 i n) : w.same v := by
  have r1 := hr.callSet md s v
  have fr : (callSet cfg md s v st).2.2.gone = st.gone ∧ (callSet cfg md s v st).2.2.tbl = st.tbl := by
    unfold callSet; split
    · exact ⟨(sexec_frame _ _ _ _ _ _).gone, (sexec_frame _ _ _ _ _ _).tbl⟩
    · exact ⟨rfl, rfl⟩
  have I := hr.inv hf
  have I1 := r1.inv hf
  have g1 : (callSet cfg md s v st).2.2.gone i = false := by rw [fr.1]; exact hg
  have p1 : prevStore i n (callSet cfg md s v st).2.2.log = .obj s := by rw [← I1.prv, fr.2, I.prv]; exact hs
  have sm := same_store_no_call r1 hf (md := md') g1 (accepted_of_ok h) p1
  rw [h] at sm
  obtain ⟨k', h1, _, h2⟩ := store_value r1 hf h g1 hu
  have : k' = k := by
    cases hc : ((callSet cfg md s v st).2.2.tbl i n).cur with
    | none => exact ((I1.nocur i n hc).2 s (by rw [I1.prv]; exact p1)).elim
    | some c =>
      have e1 := I1.lst i n c hc
      rw [fr.2] at hc
      have e2 := I.lst i n c hc
      rw [hk] at e2; injection e2 with e2
      rw [sm.1] at h1
      have : lastSub i n (.get i n (.obj s) :: (callSet cfg md s v st).2.2.log) = lastSub i n (callSet cfg md s v st).2.2.log := by
        simp [lastSub, Ev.subs, List.findSome?_cons]
      rw [this, e1] at h1; injection h1 with h1; rw [← h1, e2]
  subst this
  rw [sm.1] at h2
  have : lastRun k' (.get i n (.obj s) :: (callSet cfg md s v st).2.2.log) = some v := by
    rw [← hp]; simp [lastRun, Ev.passes, List.findSome?_cons]
  rw [this] at h2; exact h2

/-! ## Dependencies of reactions -/

theorem callUnsub_by {md : Mode} {h : Nat} {st : St} : ∀ d ∈ (callUnsub cfg md h st).2.1, d.from_ = .unsub h := by
  unfold callUnsub; dsimp only; split
  · intro d hd; simp at hd
  · exact sexec_by _ _ _ _ _ _

theorem track_by {md : Mode} {st : St} {x : Src} {b : By} : ∀ d ∈ track md st x b, d.from_ = b := by
  intro d hd; unfold track at hd; split at hd <;> simp at hd; rw [hd]

/-- store.sub.subscribe-untracked for StoreGet: a dependency that an evaluation records comes from the
    read of the source of the record or from the unsubscriber of the previous store, never from
    `subscribe`. -/
theorem storeGet_untracked {md : Mode} {i n : Nat} {v : Val} {st : St} :
    ∀ d ∈ (storeGet cfg md i n v st).2.1, d.on = .src (.rcd i n) ∧ d.from_ = .code ∨ ∃ h, d.from_ = .unsub h := by
  have rr : ∀ (y : St) (ds : List Dep), (∀ d ∈ ds, d.on = .src (.rcd i n) ∧ d.from_ = .code ∨ ∃ h, d.from_ = .unsub h) →
      ∀ d ∈ (readRec cfg md i n v ds y).2.1, d.on = .src (.rcd i n) ∧ d.from_ = .code ∨ ∃ h, d.from_ = .unsub h := by
    intro y ds hy d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact hy d hd
    · left; unfold track at hd; split at hd <;> simp at hd; subst hd; exact ⟨rfl, rfl⟩
  unfold storeGet; dsimp only
  split
  · intro d hd; simp at hd
  · split
    · split
      · exact rr _ _ (by simp)
      · split
        · rename_i s _
          have su := subscribe_untracked (cfg := cfg) md (touch i n st).nsub (note (.peek (touch i n st).nsub s) (newSub (touch i n st) i n s true))
          unfold peek; dsimp only
          split <;> rename_i e1 <;> rw [e1] at su <;> simp only at su <;> subst su
          · intro d hd; simp at hd
          · rename_i y
            have cb := callUnsub_by (cfg := cfg) (md := md) (h := (touch i n st).nsub) (st := y)
            split <;> rename_i e2 <;> rw [e2] at cb <;> intro d hd <;> exact .inr ⟨_, cb d (by simpa using hd)⟩
        · intro d hd; simp at hd
    · split
      · exact rr _ _ (by simp)
      · have rb : ∀ d ∈ (release cfg md i n (note (.change i n v) (touch i n st))).2.1, ∃ h, d.from_ = .unsub h := by
          unfold release; dsimp only; split
          · intro d hd; simp at hd
          · intro d hd; exact ⟨_, callUnsub_by d hd⟩
        split <;> rename_i e1 <;> rw [e1] at rb <;> simp only at rb
        · intro d hd; exact .inr (rb d hd)
        · rename_i ds1 y
          unfold reopen; split
          · split
            · exact rr _ _ fun d hd => .inr (rb d hd)
            · intro d hd; exact .inr (rb d hd)
          · rename_i s _
            have su := subscribe_untracked (cfg := cfg) md y.nsub (openRec cfg i n s y)
            dsimp only
            split <;> rename_i e2 <;> rw [e2] at su <;> simp only at su <;> subst su
            · intro d hd; exact .inr (rb d (by simpa using hd))
            · exact rr _ _ fun d hd => .inr (rb d (by simpa using hd))

/-- store.sub.subscribe-untracked for reactions: nothing that a derived or an effect records in a run of its
    code (`runEff` and `readDer` store exactly this list as its dependencies) was read by a call of
    `subscribe`. -/
theorem reaction_untracked (md : Mode) (c : Code) : ∀ (b : Nat) (st : St),
    ∀ d ∈ (exec cfg (readDer cfg b) md c st).2.1, ∀ h, d.from_ ≠ .subscribe h := by
  have rd : ∀ b md j (st : St), ∀ d ∈ (readDer cfg b md j st).2.1, d.from_ = .code := by
    intro b
    induction b with
    | zero => intro md j st d hd; simp [readDer] at hd
    | succ b ih =>
      intro md j st
      unfold readDer; split
      · split
        · intro d hd; simp at hd
        · dsimp only; intro d hd; split at hd <;> simp at hd; subst hd; rfl
      · exact ih _ _ _
  induction c with
  | ret v => intro b st d hd; simp [exec] at hd
  | throw v => intro b st d hd; simp [exec] at hd
  | act a k ih =>
    intro b st d hd h
    simp only [exec, List.mem_append] at hd
    rcases hd with hd | hd
    · cases a with
      | sig i => rw [track_by d hd]; simp
      | put i v => simp [doAct] at hd
      | der j => rw [rd _ _ _ _ d hd]; simp
      | store i n v =>
        rcases storeGet_untracked d hd with h' | ⟨g, h'⟩
        · rw [h'.2]; simp
        · rw [h']; simp
      | set s v =>
        simp only [doAct, callSet] at hd
        split at hd
        · rw [sexec_by _ _ _ _ _ _ d hd]; simp
        · simp at hd
      | assign i n x v =>
        have rb : ∀ (y : St), ∀ d ∈ (release cfg md i n y).2.1, ∃ h, d.from_ = .unsub h := by
          intro y; unfold release; dsimp only; split
          · intro d hd; simp at hd
          · intro d hd; exact ⟨_, callUnsub_by d hd⟩
        simp only [doAct, assignName] at hd
        split at hd
        · simp at hd
        · split at hd
          · rename_i y _ _
            have rb' := rb (note (.assign i n v) y)
            split at hd <;> rename_i e1 <;> rw [e1] at rb' <;> obtain ⟨g, h'⟩ := rb' d hd <;> rw [h'] <;> simp
          · simp at hd
      | say v => simp [doAct] at hd
    · exact ih _ _ _ d hd h

end Pkg03Scoping05
end SvelteStdlib
