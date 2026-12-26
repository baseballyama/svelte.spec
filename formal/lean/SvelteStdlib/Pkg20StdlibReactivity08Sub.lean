/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: `get` (sec-store-get) and the subscriptions of a derived store (sec-derivedstart), with
  SubscribeToStore (sec-subscribetostore), for any stores.

  A store is any code of Pkg03Scoping05.lean: `subscribe` keeps a state, reads and writes signals, throws, and passes any values at any time to the functions that it
  received; it returns `undefined` or `null`, a function, or an object with any `unsubscribe` property. An operation runs in a mode (`Mode`): in a derived, in an
  effect, or outside every reaction; the model computes the dependencies that the reaction gets. The command `store-consumers` runs `runC`.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-bridges).
-/
import SvelteStdlib.Pkg03Scoping05Proofs

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace Sub

open Pkg03Scoping05

/-! ### The operations -/

/-- The call of `subscribe` begins: the function that the store `s` gets keeps the last value (`got`). -/
def opening (s : Nat) (st : St) : St := note (.peek st.nsub s) (newSub st 0 0 s true)

/-- SubscribeToStore(store, run) (sec-subscribetostore). The result is the function that ends the subscription: that of the call of `subscribe` with this number (`callUnsub`), or, for
    `undefined` and `null`, a function that does nothing. A value that is no object has no `subscribe`. -/
def subTo (cfg : Cfg) (md : Mode) (v : Val) (st : St) : Except Exn (Option Nat) × List Dep × St :=
  match v.object with
  | none => if v.nullish then (.ok none, [], st) else (.error .typeError, [], st)
  | some s =>
    match subscribeTo cfg md st.nsub (opening s st) with
    | (some e, ds, st') => (.error e, ds, st')
    | (none, ds, st') => (.ok (some st.nsub), ds, st')

/-- The variable that *run* sets: `undefined` before the first call, and after the call Call(run, undefined, « undefined ») that SubscribeToStore makes for `undefined` and `null`. -/
def value (st : St) : Option Nat → Val
  | none => .undef
  | some h => (st.sub h).got

/-- `get(store)` (sec-store-get). -/
def getStore (cfg : Cfg) (md : Mode) (v : Val) (st : St) : Pkg03Scoping05.Res × List Dep × St :=
  match subTo cfg md v st with
  | (.error e, ds, st) => (.err e, ds, st)
  | (.ok none, ds, st) => (.ok (value st none), ds, st)
  | (.ok (some h), ds, st) =>
    match callUnsub cfg md h st with
    | (some e, ds', st) => (.err e, ds ++ ds', st)
    | (none, ds', st) => (.ok (value st (some h)), ds ++ ds', st)

/-- Step 7 of DerivedStart (sec-derivedstart): SubscribeToStore for each dependency, in order; an exception ends it. -/
def openAll (cfg : Cfg) (md : Mode) : List Val → St → Except Exn (List (Option Nat)) × List Dep × St
  | [], st => (.ok [], [], st)
  | v :: vs, st =>
    match subTo cfg md v st with
    | (.error e, ds, st) => (.error e, ds, st)
    | (.ok u, ds, st) =>
      match openAll cfg md vs st with
      | (.error e, ds', st) => (.error e, ds ++ ds', st)
      | (.ok us, ds', st) => (.ok (u :: us), ds ++ ds', st)

/-- Step 10.a of DerivedStart: the unsubscribers are called in order; an exception ends it. -/
def closeAll (cfg : Cfg) (md : Mode) : List (Option Nat) → St → Option Exn × List Dep × St
  | [], st => (none, [], st)
  | none :: us, st => closeAll cfg md us st
  | some h :: us, st =>
    match callUnsub cfg md h st with
    | (some e, ds, st) => (some e, ds, st)
    | (none, ds, st) => let r := closeAll cfg md us st; (r.1, ds ++ r.2.1, r.2.2)

/-- A derived store with an automatic callback (sec-store-derived), as a function of the values of the dependencies. -/
structure DCfg where
  deps : List Val
  fn : List Val → Val
  init : Val

/-- What can be seen of a derived store: a call of the callback, and a value that its subscriber gets. -/
inductive Seen where
  | fn (args : List Val)
  | run (v : Val)
deriving DecidableEq, Repr

/-- The state of a derived store with at most one subscriber: whether it is started, the unsubscribers, `values`, and [[Value]]. -/
structure DSt where
  live : Bool
  subs : List (Option Nat)
  vals : List Val
  cur : Val
  seen : List Seen

/-- StoreSet (sec-storeset) of the derived store with the result of the callback. -/
def compute (dc : DCfg) (d : DSt) : DSt :=
  let v := dc.fn d.vals
  if safeEq d.cur v then { d with seen := d.seen ++ [.fn d.vals] } else { d with cur := v, seen := d.seen ++ [.fn d.vals, .run v] }

/-- *run* of the dependency `i` (step 7.a of DerivedStart), when a store has passed a value to the function that the `h`-th call of `subscribe` received. (The stores of the
    model do not call the function invalidate, so nothing is pending.) -/
def feed (dc : DCfg) (d : DSt) : Pkg03Scoping05.Ev → DSt
  | .got h v => if d.live then match d.subs.idxOf? (some h) with
      | some i => compute dc { d with vals := d.vals.set i v }
      | none => d
    else d
  | _ => d

/-- A program: the stores of the machine and the derived stores. -/
structure Sys where
  st : St
  ds : Nat → DSt

structure World extends Cfg where
  derived : Nat → DCfg

/-- The operations: `get(store)`, a subscription to the derived store `d` that is its first one, the end of this subscription, `store.set(v)`. -/
inductive Op where
  | get (md : Mode) (v : Val)
  | openD (md : Mode) (d : Nat)
  | closeD (md : Mode) (d : Nat)
  | set (s : Nat) (v : Val)

/-- What the started derived stores do with the values that were passed between the state `y.st` and the state `st`. -/
def deliver (W : World) (y : Sys) (st : St) : Sys :=
  { st := st, ds := fun d => ((st.log.take (st.log.length - y.st.log.length)).reverse).foldl (feed (W.derived d)) (y.ds d) }

/-- DerivedStart, and the call of the subscriber of the derived store with [[Value]] (step 5 of sec-storesubscribe). The values that the dependencies pass before all have been subscribed are only kept. -/
def openD (W : World) (md : Mode) (d : Nat) (y : Sys) : Pkg03Scoping05.Res × List Dep × Sys :=
  match openAll W.toCfg md (W.derived d).deps y.st with
  | (.error e, ds, st) => (.err e, ds, deliver W y st)
  | (.ok us, ds, st) =>
    let vals := us.map (value st)
    let v := (W.derived d).fn vals
    let cur := if safeEq (y.ds d).cur v then (y.ds d).cur else v
    (.ok .undef, ds, { st := st, ds := upd (deliver W y st).ds d ⟨true, us, vals, cur, (y.ds d).seen ++ [.fn vals, .run cur]⟩ })

/-- The function stop of DerivedStart (step 10). (What the derived store does after an unsubscriber threw is not modelled.) -/
def closeD (W : World) (md : Mode) (d : Nat) (y : Sys) : Pkg03Scoping05.Res × List Dep × Sys :=
  let r := closeAll W.toCfg md (y.ds d).subs y.st
  let y' := deliver W y r.2.2
  ((match r.1 with | some e => .err e | none => .ok .undef), r.2.1, { y' with ds := upd y'.ds d { y'.ds d with live := false, subs := [] } })

/-- One operation: its result and the dependencies that a reaction which performs it gets. -/
def stepC (W : World) (y : Sys) : Op → Pkg03Scoping05.Res × List Dep × Sys
  | .get md v => let r := getStore W.toCfg md v y.st; (r.1, r.2.1, deliver W y r.2.2)
  | .openD md d => if (y.ds d).live then (.ok .undef, [], y) else openD W md d y
  | .closeD md d => if (y.ds d).live then closeD W md d y else (.ok .undef, [], y)
  | .set s v => let r := callSet W.toCfg .handler s v y.st; (r.1, r.2.1, deliver W y r.2.2)

def startC (W : World) (sig mem : Nat → Val) : Sys := ⟨init sig mem, fun d => ⟨false, [], [], (W.derived d).init, []⟩⟩

/-- A program, with the results. -/
def runC (W : World) : Sys → List Op → List (Pkg03Scoping05.Res × List Dep) × Sys
  | y, [] => ([], y)
  | y, o :: os => let r := stepC W y o; let q := runC W r.2.2 os; ((r.1, r.2.1) :: q.1, q.2)

/-! ### What the log says -/

/-- The last value that the store passed to the function of the `h`-th call of `subscribe` (the newest event is the first). -/
def lastGot (h : Nat) (new : List Pkg03Scoping05.Ev) : Option Val := new.findSome? fun
  | .got h' v => if h' = h then some v else none
  | _ => none

/-- The calls that end subscriptions, oldest first: the number of the subscription, and the object that was passed as `this`. -/
def unsubs (new : List Pkg03Scoping05.Ev) : List (Nat × Option Nat) := (new.filterMap fun
  | .unsub h this => some (h, this)
  | _ => none).reverse

/-- The calls of `subscribe`, oldest first, with the store. -/
def opens (new : List Pkg03Scoping05.Ev) : List (Nat × Nat) := (new.filterMap fun
  | .peek h s => some (h, s)
  | _ => none).reverse

theorem unsubs_append (a b : List Pkg03Scoping05.Ev) : unsubs (a ++ b) = unsubs b ++ unsubs a := by simp [unsubs]
theorem opens_append (a b : List Pkg03Scoping05.Ev) : opens (a ++ b) = opens b ++ opens a := by simp [opens]

theorem fromStore_none {l : List Pkg03Scoping05.Ev} (h : ∀ e ∈ l, e.fromStore = true) : unsubs l = [] ∧ opens l = [] := by
  constructor
  all_goals
    simp only [unsubs, opens, List.reverse_eq_nil_iff, List.filterMap_eq_nil_iff]
    intro e he
    have := h e he
    cases e <;> simp [Ev.fromStore] at this ⊢

theorem lastGot_append (h : Nat) (a b : List Pkg03Scoping05.Ev) : lastGot h (a ++ b) = (lastGot h a).or (lastGot h b) := by
  simp [lastGot, List.findSome?_append]

/-- The state `b` comes after `a`: the subscriptions that `a` has are the same up to the last value and the number of calls of their unsubscriber, and the value kept for each is
    the last one passed. -/
structure After (a b : St) : Prop where
  nsub : a.nsub ≤ b.nsub
  sub : ∀ h, h < a.nsub → (b.sub h).s = (a.sub h).s ∧ (b.sub h).tmp = (a.sub h).tmp ∧ (b.sub h).res = (a.sub h).res
  log : ∃ new, b.log = new ++ a.log ∧ ∀ h, h < a.nsub → (a.sub h).tmp = true → (b.sub h).got = (lastGot h new).getD (a.sub h).got
  bound : ∀ new, b.log = new ++ a.log → ∀ h, b.nsub ≤ h → lastGot h new = none

theorem bound_nil {a b : St} (e : b.log = a.log) : ∀ new, b.log = new ++ a.log → ∀ h, b.nsub ≤ h → lastGot h new = none := fun new hn h _ => by
  have : new = [] := List.append_cancel_right (bs := a.log) (by rw [← hn, e]; rfl)
  subst this; rfl

theorem bound_one {a b : St} (e : Pkg03Scoping05.Ev) (he : b.log = e :: a.log) (h : ∀ h v, e = .got h v → h < b.nsub) :
    ∀ new, b.log = new ++ a.log → ∀ h, b.nsub ≤ h → lastGot h new = none := fun new hn g hg => by
  have : new = [e] := List.append_cancel_right (bs := a.log) (by rw [← hn, he]; rfl)
  subst this
  cases e <;> simp only [lastGot, List.findSome?_cons, List.findSome?_nil]
  next h' v => have : h' ≠ g := by have := h h' v rfl; omega
               simp [this]

theorem After.refl (a : St) : After a a := ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨[], rfl, fun _ _ _ => rfl⟩, bound_nil rfl⟩

theorem After.trans {a b c : St} (h : After a b) (k : After b c) : After a c := by
  obtain ⟨l1, e1, p1⟩ := h.log
  obtain ⟨l2, e2, p2⟩ := k.log
  refine ⟨Nat.le_trans h.nsub k.nsub, fun g hg => ?_, ⟨l2 ++ l1, by rw [e2, e1, List.append_assoc], fun g hg ht => ?_⟩, fun new hn g hg => ?_⟩
  · have h1 := h.sub g hg
    have h2 := k.sub g (Nat.lt_of_lt_of_le hg h.nsub)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  · rw [p2 g (Nat.lt_of_lt_of_le hg h.nsub) ((h.sub g hg).2.1.trans ht), p1 g hg ht, lastGot_append]
    cases lastGot g l2 <;> rfl
  · have : new = l2 ++ l1 := List.append_cancel_right (bs := a.log) (by rw [← hn, e2, e1, List.append_assoc])
    subst this
    rw [lastGot_append, k.bound l2 e2 g hg, h.bound l1 e1 g (Nat.le_trans k.nsub hg)]; rfl

theorem setSrc_after (md : Mode) (st : St) (x : Src) (v : Val) : After st (setSrc md st x v).2 := by
  obtain ⟨h1, h2⟩ := setSrc_sub md st x v
  refine ⟨Nat.le_of_eq (setSrc_frame md st x v).nsub.symm, fun h _ => by rw [h1]; exact ⟨rfl, rfl, rfl⟩, ⟨[], h2, fun h _ _ => by rw [h1]; rfl⟩, bound_nil h2⟩

theorem note_after (e : Pkg03Scoping05.Ev) (st : St) (h : ∀ h v, e ≠ .got h v) : After st (note e st) := by
  refine ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨[e], rfl, fun g _ _ => ?_⟩, bound_one e rfl fun g v he => absurd he (h g v)⟩
  have : lastGot g [e] = none := by cases e <;> simp [lastGot] at h ⊢
  rw [this]; rfl

variable {cfg : Cfg}

theorem passRun_after (md : Mode) (s h : Nat) (v : Val) (st : St) : After st (passRun cfg md s h v st).2 := by
  unfold passRun; dsimp only
  split
  · next hh =>
    split
    · refine ⟨Nat.le_refl _, fun g _ => ?_, ⟨[.got h v], rfl, fun g _ _ => ?_⟩, bound_one (.got h v) rfl fun g w he => by cases he; exact hh.1⟩
      · by_cases e : g = h
        · subst e; simp [note, setSub, upd]
        · simp [note, setSub, upd, e]
      · by_cases e : g = h
        · subst e; simp [note, setSub, upd, lastGot]
        · simp [note, setSub, upd, e, Ne.symm e, lastGot]
    · split
      · exact note_after _ _ (by simp)
      · split
        · refine After.trans ?_ (note_after _ _ (by simp))
          exact ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨[], rfl, fun _ _ _ => rfl⟩, bound_nil rfl⟩
        · have k := setSrc_after md st (.rcd (st.sub h).i (st.sub h).n) v
          split <;> rename_i heq <;> rw [heq] at k <;> exact k.trans (note_after _ _ (by simp))
  · exact .refl _

theorem sexec_after (md : Mode) (b : By) (s : Nat) (c : SCode) (st : St) : After st (sexec cfg md b s c st).2.2 :=
  sexec_ind (P := After st) (fun _ _ _ h => h.trans (setSrc_after _ _ _ _))
    (fun _ _ h => h.trans ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨[], rfl, fun _ _ _ => rfl⟩, bound_nil rfl⟩)
    (fun _ _ _ h => h.trans (passRun_after _ _ _ _ _)) c st (.refl st)

theorem opening_after (s : Nat) (st : St) : After st (opening s st) := by
  refine ⟨Nat.le_succ _, fun h hh => ?_, ⟨[.peek st.nsub s], rfl, fun h hh _ => ?_⟩, bound_one _ rfl (by simp)⟩
  · simp [opening, note, newSub, upd, Nat.ne_of_lt hh]
  · simp [opening, note, newSub, upd, Nat.ne_of_lt hh, lastGot]

theorem opening_sub (s : Nat) (st : St) : (opening s st).sub st.nsub = ⟨0, 0, s, true, true, .undef, none, 0⟩ ∧ (opening s st).nsub = st.nsub + 1 := by
  simp [opening, note, newSub, upd]

/-! ### `subscribe` -/

/-- The run of `subscribe` of the store `s` that SubscribeToStore makes: step 2 of sec-subscribetostore, in Untrack. -/
def subRun (cfg : Cfg) (md : Mode) (s : Nat) (st : St) : Except Exn Ret × List Dep × St :=
  sexec cfg md.untrack (.subscribe st.nsub) s ((cfg.sto s).subscribe st.nsub) (opening s st)

/-- What SubscribeToStore does for an object with a callable `subscribe`. `subscribe` is called once. If it returned an object `o`, the subscription is the one with the number `st.nsub`, its result is `o`,
    its value is the last one passed so far, and no unsubscriber has been called. -/
theorem subTo_object (md : Mode) {s : Nat} (hc : cfg.callable s = true) (st : St) :
    (match (subRun cfg md s st).1 with
      | .error e => (subTo cfg md (.obj s) st).1 = .error e
      | .ok .nullish => (subTo cfg md (.obj s) st).1 = .error .typeError
      | .ok (.obj o) => (subTo cfg md (.obj s) st).1 = .ok (some st.nsub) ∧ ((subTo cfg md (.obj s) st).2.2.sub st.nsub).res = some o) ∧
    After (opening s st) (subRun cfg md s st).2.2 ∧
    (∀ h, h ≠ st.nsub → (subTo cfg md (.obj s) st).2.2.sub h = (subRun cfg md s st).2.2.sub h) ∧
    ((subTo cfg md (.obj s) st).2.2.sub st.nsub).s = s ∧ ((subTo cfg md (.obj s) st).2.2.sub st.nsub).tmp = true ∧
    ((subTo cfg md (.obj s) st).2.2.sub st.nsub).got = ((subRun cfg md s st).2.2.sub st.nsub).got ∧
    (subTo cfg md (.obj s) st).2.2.nsub = st.nsub + 1 ∧ (subTo cfg md (.obj s) st).2.1 = [] ∧
    (subTo cfg md (.obj s) st).2.2.log = (subRun cfg md s st).2.2.log ∧
    ∃ new, (subRun cfg md s st).2.2.log = new ++ (.peek st.nsub s :: st.log) ∧ ∀ e ∈ new, e.fromStore = true := by
  obtain ⟨o1, o2⟩ := opening_sub s st
  have hs : ((opening s st).sub st.nsub).s = s := by rw [o1]
  have a1 : After (opening s st) (subRun cfg md s st).2.2 := sexec_after _ _ _ _ _
  have f1 := sexec_frame cfg md.untrack (.subscribe st.nsub) s ((cfg.sto s).subscribe st.nsub) (opening s st)
  have hlt : st.nsub < (opening s st).nsub := by rw [o2]; exact Nat.lt_succ_self _
  have b1 := a1.sub st.nsub hlt
  rw [o1] at b1
  have hd : (subRun cfg md s st).2.1 = [] := sexec_untracked cfg md.untrack rfl _ _ _ _
  have e0 : subscribeTo cfg md st.nsub (opening s st) = (match (subRun cfg md s st).1 with
      | .error e => (some e, (subRun cfg md s st).2.1, (subRun cfg md s st).2.2)
      | .ok .nullish => (some .typeError, (subRun cfg md s st).2.1, (subRun cfg md s st).2.2)
      | .ok (.obj o) => (none, (subRun cfg md s st).2.1, setSub (subRun cfg md s st).2.2 st.nsub { (subRun cfg md s st).2.2.sub st.nsub with res := some o, first := false })) := by
    unfold subscribeTo; dsimp only; rw [hs]; simp only [hc, ite_true]; rfl
  have hl : ∃ new, (subRun cfg md s st).2.2.log = new ++ (.peek st.nsub s :: st.log) ∧ ∀ e ∈ new, e.fromStore = true := f1.log
  have hn : (subRun cfg md s st).2.2.nsub = st.nsub + 1 := f1.nsub.trans o2
  unfold subTo
  simp only [Val.object, e0]
  generalize subRun cfg md s st = q at a1 b1 hd hl hn
  obtain ⟨r, ds, st1⟩ := q
  dsimp only at a1 b1 hd hl hn ⊢
  subst hd
  split <;> dsimp only
  · exact ⟨rfl, a1, fun _ _ => rfl, b1.1, b1.2.1, rfl, hn, rfl, rfl, hl⟩
  · exact ⟨rfl, a1, fun _ _ => rfl, b1.1, b1.2.1, rfl, hn, rfl, rfl, hl⟩
  · refine ⟨⟨rfl, by simp [setSub, upd]⟩, a1, fun h hh => by simp [setSub, upd, hh], ?_, ?_, ?_, hn, rfl, rfl, hl⟩
    · simp only [setSub, upd, ite_true]; exact b1.1
    · simp only [setSub, upd, ite_true]; exact b1.2.1
    · simp only [setSub, upd, ite_true]

/-- lib.store.untracked-subscribe, reads. Whatever store `get` or `derived` subscribes to, and wherever they are called, `subscribe` adds no dependency to the active reaction. -/
theorem subTo_deps (md : Mode) (v : Val) (st : St) : (subTo cfg md v st).2.1 = [] := by
  unfold subTo
  split
  · split <;> rfl
  · next s _ =>
    have := subscribe_untracked (cfg := cfg) md st.nsub (opening s st)
    split <;> next e => rw [e] at this; exact this

/-- The results of the writes of signals that the code of a store makes in a run. -/
def writes (cfg : Cfg) (md : Mode) (s : Nat) : SCode → St → List Pkg03Scoping05.Res
  | .ret _, _ | .throw _, _ => []
  | .cur k, st => writes cfg md s (k (st.mem s).cur) st
  | .keep v k, st => writes cfg md s k { st with mem := upd st.mem s { st.mem s with cur := v } }
  | .opens k, st => writes cfg md s (k (st.mem s).opens) st
  | .hold l k, st => writes cfg md s k { st with mem := upd st.mem s { st.mem s with opens := l } }
  | .read i k, st => writes cfg md s (k (readSrc md st (.sig i))) st
  | .write i v k, st => (setSrc md st (.sig i) v).1 :: writes cfg md s (k (setSrc md st (.sig i) v).1) (setSrc md st (.sig i) v).2
  | .run h v k, st => writes cfg md s (k (passRun cfg md s h v st).1) (passRun cfg md s h v st).2

theorem setSrc_ok {md : Mode} (hd : md.der = false) (st : St) (x : Src) (v : Val) : (setSrc md st x v).1 = .ok .undef := by
  unfold setSrc; rw [hd]; simp only [Bool.false_eq_true, ite_false]; split <;> rfl

theorem writes_ok {md : Mode} (hd : md.der = false) (s : Nat) (c : SCode) : ∀ st, ∀ r ∈ writes cfg md s c st, r = .ok .undef := by
  induction c with
  | ret r | throw v => simp [writes]
  | cur k ih | opens k ih | read i k ih => intro st; exact ih _ _
  | keep v k ih | hold l k ih => intro st; exact ih _
  | run h v k ih => intro st; exact ih _ _
  | write i v k ih =>
    intro st r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact setSrc_ok hd _ _ _
    · exact ih _ _ r hr

/-- lib.store.untracked-subscribe, writes. When `get` or `derived` calls `subscribe`, no write of a signal by its code, or by a start function that it calls, throws, in particular not `state_unsafe_mutation`, also
    while a derived is evaluated (`md.der`). -/
theorem subscribe_writes (md : Mode) (s : Nat) (st : St) : ∀ r ∈ writes cfg md.untrack s ((cfg.sto s).subscribe st.nsub) (opening s st), r = .ok .undef :=
  writes_ok rfl _ _ _

/-! ### `get` -/

/-- Steps 2 to 4 of the unsubscriber (sec-subscribetostore steps 3 to 5): the run of the function or the method. -/
def unsubRun (cfg : Cfg) (md : Mode) (h : Nat) (this : Option Nat) (st : St) : Except Exn Ret × List Dep × St :=
  sexec cfg md (.unsub h) (st.sub h).s ((cfg.sto (st.sub h).s).unsub h) (note (.unsub h this) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 }))

theorem bump_after (h : Nat) (st : St) : After st (setSub st h { st.sub h with closed := (st.sub h).closed + 1 }) := by
  refine ⟨Nat.le_refl _, fun g _ => ?_, ⟨[], rfl, fun g _ _ => ?_⟩, bound_nil rfl⟩ <;>
  · by_cases e : g = h
    · subst e; simp [setSub, upd, lastGot]
    · simp [setSub, upd, e, lastGot]

/-- The call of the unsubscriber of a subscription whose `subscribe` returned the object `o`: `target` says what is called, with which `this`. -/
theorem callUnsub_spec (md : Mode) (h : Nat) (st : St) {o : RObj} (ho : (st.sub h).res = some o) :
    match target h o with
    | none => (callUnsub cfg md h st).1 = some .typeError ∧ (callUnsub cfg md h st).2.2.log = st.log ∧ After st (callUnsub cfg md h st).2.2
    | some this => (callUnsub cfg md h st).1 = (match (unsubRun cfg md h this st).1 with | .error e => some e | .ok _ => none) ∧ After st (callUnsub cfg md h st).2.2 ∧
        ∃ new, (callUnsub cfg md h st).2.2.log = new ++ (.unsub h this :: st.log) ∧ ∀ e ∈ new, e.fromStore = true := by
  unfold callUnsub
  dsimp only
  rw [show (st.sub h).res.bind (target h) = target h o by rw [ho]; rfl]
  split
  · next e => rw [e]; exact ⟨rfl, rfl, bump_after h st⟩
  · next this e =>
    rw [e]
    exact ⟨rfl, ((bump_after h st).trans (note_after (.unsub h this) _ (by simp))).trans (sexec_after _ _ _ _ _), (sexec_frame cfg md (.unsub h) (st.sub h).s ((cfg.sto (st.sub h).s).unsub h) _).log⟩

/-- lib.store.get. For every store, every state and every mode: `get(store)` calls `subscribe` once (`opens`). If it throws, or returns `undefined` or `null`, `get` throws. Otherwise the subscription is ended at once
    (`unsubs`), once, in the way that lib.store.subscribe-to-store says (`target`: the method `unsubscribe` with the object as `this`, or the function itself), and `get` returns the last value that the store passed
    until then, or `undefined` if none (or the exception of the unsubscriber). `new` is what happens during the call. -/
theorem get_object (md : Mode) {s : Nat} (hc : cfg.callable s = true) (st : St) : ∃ new, (getStore cfg md (.obj s) st).2.2.log = new ++ st.log ∧ opens new = [(st.nsub, s)] ∧
    match (subRun cfg md s st).1 with
    | .error e => (getStore cfg md (.obj s) st).1 = .err e ∧ unsubs new = []
    | .ok .nullish => (getStore cfg md (.obj s) st).1 = .err .typeError ∧ unsubs new = []
    | .ok (.obj o) =>
      match target st.nsub o with
      | none => (getStore cfg md (.obj s) st).1 = .err .typeError ∧ unsubs new = []
      | some this => unsubs new = [(st.nsub, this)] ∧ (getStore cfg md (.obj s) st).1 =
          (match (unsubRun cfg md st.nsub this (subTo cfg md (.obj s) st).2.2).1 with
            | .error e => .err e
            | .ok _ => .ok ((lastGot st.nsub new).getD .undef)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h8, new, h9, h10⟩ := subTo_object (cfg := cfg) md hc st
  obtain ⟨u1, u2⟩ := fromStore_none h10
  obtain ⟨o1, o2⟩ := opening_sub s st
  -- the value after `subscribe`
  have hv : ((subTo cfg md (.obj s) st).2.2.sub st.nsub).got = (lastGot st.nsub new).getD .undef := by
    obtain ⟨new', k1, k2⟩ := h2.log
    have : new' = new := List.append_cancel_right (bs := .peek st.nsub s :: st.log) (by rw [← h9, k1]; rfl)
    subst this
    rw [h6, k2 st.nsub (by rw [o2]; exact Nat.lt_succ_self _) (by rw [o1]), o1]
  rw [h9] at h8
  unfold getStore
  generalize subTo cfg md (.obj s) st = q at h1 h3 h4 h5 h6 h7 h8 hv
  obtain ⟨r, ds, st1⟩ := q
  dsimp only at h1 h3 h4 h5 h6 h7 h8 hv ⊢
  have base : ∃ n, st1.log = n ++ st.log ∧ opens n = [(st.nsub, s)] ∧ unsubs n = [] ∧ lastGot st.nsub n = lastGot st.nsub new := by
    refine ⟨new ++ [.peek st.nsub s], by rw [h8]; simp, by rw [opens_append, u2]; rfl, by rw [unsubs_append, u1]; rfl, ?_⟩
    rw [lastGot_append]; cases lastGot st.nsub new <;> rfl
  obtain ⟨n, n1, n2, n3, n4⟩ := base
  split at h1
  · next e he => subst h1; exact ⟨n, n1, n2, rfl, n3⟩
  · next he => subst h1; exact ⟨n, n1, n2, rfl, n3⟩
  · next o he =>
    obtain ⟨h1, hres⟩ := h1
    subst h1
    dsimp only
    have hu := callUnsub_spec (cfg := cfg) md st.nsub st1 hres
    cases ht : target st.nsub o with
    | none =>
      rw [ht] at hu
      generalize callUnsub cfg md st.nsub st1 = q2 at hu
      obtain ⟨r2, ds2, st2⟩ := q2
      obtain ⟨rfl, hu2, _⟩ := hu
      exact ⟨n, by rw [← n1]; exact hu2, n2, rfl, n3⟩
    | some this =>
      rw [ht] at hu
      dsimp only at hu ⊢
      generalize callUnsub cfg md st.nsub st1 = q2 at hu
      obtain ⟨r2, ds2, st2⟩ := q2
      obtain ⟨hu1, hu2, new2, hu3, hu4⟩ := hu
      dsimp only at hu1 hu2 hu3
      obtain ⟨v1, v2⟩ := fromStore_none hu4
      refine ⟨new2 ++ (.unsub st.nsub this :: n), ?_, ?_, ?_, ?_⟩
      · cases r2 <;> (dsimp only; rw [hu3, n1]; simp)
      · rw [opens_append, v2, show opens (.unsub st.nsub this :: n) = opens n by simp [opens], n2]; rfl
      · rw [unsubs_append, v1, show unsubs (.unsub st.nsub this :: n) = unsubs n ++ [(st.nsub, this)] by simp [unsubs], n3]; rfl
      · cases hr : (unsubRun cfg md st.nsub this st1).1 with
        | error e => rw [hr] at hu1; subst hu1; rfl
        | ok x =>
          rw [hr] at hu1; subst hu1
          dsimp only [value]
          obtain ⟨new', k1, k2⟩ := hu2.log
          have e1 : new' = new2 ++ [.unsub st.nsub this] := List.append_cancel_right (bs := st1.log) (by rw [← k1, hu3]; simp)
          rw [k2 st.nsub (by rw [h7]; exact Nat.lt_succ_self _) h5, hv, e1, ← n4]
          congr 1
          rw [lastGot_append, lastGot_append]
          have e5 : lastGot st.nsub (.unsub st.nsub this :: n) = lastGot st.nsub n := by simp [lastGot]
          have e6 : lastGot st.nsub [.unsub st.nsub this] = none := by simp [lastGot]
          rw [e5, e6]
          cases lastGot st.nsub new2 <;> rfl

/-- lib.store.get, "when store is undefined or null it MUST return undefined": nothing is called, and nothing changes. -/
theorem get_nullish (md : Mode) {v : Val} (h : v.nullish = true) (st : St) : getStore cfg md v st = (.ok .undef, [], st) := by
  cases v <;> simp [Val.nullish] at h <;> simp [getStore, subTo, Val.object, Val.nullish, value]

/-- lib.store.untracked-subscribe for `get`: the dependencies that the active reaction gets come from the call that ends the subscription, never from `subscribe` or from a start function that it calls. -/
theorem get_deps (md : Mode) (v : Val) (st : St) : ∀ d ∈ (getStore cfg md v st).2.1, ∃ h, d.from_ = .unsub h := by
  have h0 := subTo_deps (cfg := cfg) md v st
  unfold getStore
  generalize subTo cfg md v st = q at h0
  obtain ⟨r, ds, st1⟩ := q
  dsimp only at h0; subst h0
  split <;> rename_i e <;> cases e
  · simp
  · simp
  · rename_i h
    have cb := callUnsub_by (cfg := cfg) (md := md) (h := h) (st := st1)
    split <;> rename_i e2 <;> rw [e2] at cb <;> intro d hd <;> exact ⟨_, cb d (by simpa using hd)⟩

/-! ### Derived stores -/

/-- Each unsubscriber of a started derived store belongs to a subscription whose `subscribe` returned an object. -/
def Held (st : St) (us : List (Option Nat)) : Prop := ∀ h, some h ∈ us → h < st.nsub ∧ (st.sub h).tmp = true ∧ ∃ o, (st.sub h).res = some o

theorem Held.after {a b : St} {us : List (Option Nat)} (h : Held a us) (k : After a b) : Held b us := fun g hg => by
  obtain ⟨h1, h2, h3⟩ := h g hg
  have := k.sub g h1
  exact ⟨Nat.lt_of_lt_of_le h1 k.nsub, this.2.1.trans h2, by rw [this.2.2]; exact h3⟩

theorem subTo_after (md : Mode) (v : Val) (st : St) : After st (subTo cfg md v st).2.2 := by
  cases hv : v.object with
  | none => unfold subTo; rw [hv]; dsimp only; split <;> exact .refl _
  | some s =>
    have hv' : v = .obj s := by cases v <;> simp [Val.object] at hv; subst hv; rfl
    subst hv'
    by_cases hc : cfg.callable s = true
    · obtain ⟨_, h2, h3, _, _, _, h7, _, h8, _⟩ := subTo_object (cfg := cfg) md hc st
      have h := (opening_after s st).trans h2
      obtain ⟨new, k1, k2⟩ := h.log
      refine ⟨by rw [h7]; exact Nat.le_succ _, fun g hg => by rw [h3 g (Nat.ne_of_lt hg)]; exact h.sub g hg, ⟨new, h8.trans k1, fun g hg ht => by rw [h3 g (Nat.ne_of_lt hg)]; exact k2 g hg ht⟩,
        fun new' hn g hg => h.bound new' (by rw [← h8]; exact hn) g (by rw [h7] at hg; rw [show (subRun cfg md s st).2.2.nsub = st.nsub + 1 from (sexec_frame cfg md.untrack (.subscribe st.nsub) s ((cfg.sto s).subscribe st.nsub) (opening s st)).nsub]; exact hg)⟩
    · have : subTo cfg md (.obj s) st = (.error .typeError, [], opening s st) := by
        unfold subTo subscribeTo
        simp only [Val.object, (opening_sub s st).1, hc, ite_false]
        rfl
      rw [this]; exact opening_after s st

/-- The value of the dependency with the unsubscriber `u`: the last one that its store passed in `new`; `undefined` for a dependency that is `undefined` or `null`. -/
def passed (new : List Pkg03Scoping05.Ev) : Option Nat → Val
  | none => .undef
  | some h => (lastGot h new).getD .undef

theorem subTo_new (md : Mode) {v : Val} {st : St} {u : Option Nat} (h : (subTo cfg md v st).1 = .ok u) : Held (subTo cfg md v st).2.2 [u] ∧
    ∃ new, (subTo cfg md v st).2.2.log = new ++ st.log ∧ unsubs new = [] ∧ value (subTo cfg md v st).2.2 u = passed new u ∧ (∀ h, u = some h → st.nsub ≤ h) ∧
      match (generalizing := false) v with
      | .obj s => u = some st.nsub ∧ opens new = [(st.nsub, s)]
      | _ => v.nullish = true ∧ u = none ∧ opens new = [] := by
  cases hv : v.object with
  | none =>
    have hn : v.nullish = true := by
      unfold subTo at h; rw [hv] at h; dsimp only at h
      split at h
      · assumption
      · cases h
    have e : subTo cfg md v st = (.ok none, [], st) := by unfold subTo; rw [hv]; simp [hn]
    rw [e] at h ⊢; cases h
    refine ⟨fun h hh => by simp at hh, [], rfl, rfl, rfl, by simp, ?_⟩
    cases v <;> simp [Val.nullish, Val.object] at hn hv ⊢ <;> simp [opens]
  | some s =>
    have hv' : v = .obj s := by cases v <;> simp [Val.object] at hv; subst hv; rfl
    subst hv'
    by_cases hc : cfg.callable s = true
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h8, new, h9, h10⟩ := subTo_object (cfg := cfg) md hc st
      obtain ⟨u1, u2⟩ := fromStore_none h10
      obtain ⟨o1, o2⟩ := opening_sub s st
      split at h1
      · rw [h1] at h; cases h
      · rw [h1] at h; cases h
      · next o _ =>
        obtain ⟨h1, hres⟩ := h1
        rw [h1] at h; cases h
        refine ⟨fun g hg => ?_, new ++ [.peek st.nsub s], by rw [h8, h9]; simp, by rw [unsubs_append, u1]; rfl, ?_, fun h e => by cases e; exact Nat.le_refl _, rfl, by rw [opens_append, u2]; rfl⟩
        · simp only [List.mem_singleton, Option.some.injEq] at hg; subst hg
          exact ⟨by rw [h7]; exact Nat.lt_succ_self _, h5, o, hres⟩
        · obtain ⟨new', k1, k2⟩ := h2.log
          have : new' = new := List.append_cancel_right (bs := .peek st.nsub s :: st.log) (by rw [← h9, k1]; rfl)
          subst this
          simp only [value, passed]
          rw [h6, k2 st.nsub (by rw [o2]; exact Nat.lt_succ_self _) (by rw [o1]), o1, lastGot_append]
          cases lastGot st.nsub new' <;> rfl
    · have e : subTo cfg md (.obj s) st = (.error .typeError, [], opening s st) := by
        unfold subTo subscribeTo
        simp only [Val.object, (opening_sub s st).1, hc, ite_false]
        rfl
      rw [e] at h; cases h

/-- The dependencies that are objects, with the numbers that their calls of `subscribe` get. -/
def numbered : Nat → List Val → List (Nat × Nat)
  | _, [] => []
  | n, .obj s :: vs => (n, s) :: numbered (n + 1) vs
  | n, _ :: vs => numbered n vs

theorem subTo_nsub (md : Mode) {v : Val} {st : St} {u : Option Nat} (h : (subTo cfg md v st).1 = .ok u) : (subTo cfg md v st).2.2.nsub = match (generalizing := false) v with | .obj _ => st.nsub + 1 | _ => st.nsub := by
  cases v with
  | obj s =>
    by_cases hc : cfg.callable s = true
    · obtain ⟨_, _, _, _, _, _, h7, _⟩ := subTo_object (cfg := cfg) md hc st
      exact h7
    · unfold subTo subscribeTo at h
      simp only [Val.object, (opening_sub s st).1, hc, ite_false] at h
      cases h
  | _ => unfold subTo; simp only [Val.object]; split <;> rfl

/-- lib.store.subscribe-to-store and lib.store.untracked-subscribe for the start of a derived store: if no `subscribe` throws, `subscribe` of each dependency is called once, in order; each subscription is held by one unsubscriber, no unsubscriber is
    called, the value of each dependency is the last one that its store has passed to the derived store when all have been subscribed (`undefined` for a dependency that is `undefined` or `null`), and the active
    reaction gets no dependency. -/
theorem openAll_spec (md : Mode) : ∀ (vs : List Val) (st : St) (us : List (Option Nat)), (openAll cfg md vs st).1 = .ok us →
    us.length = vs.length ∧ (openAll cfg md vs st).2.1 = [] ∧ Held (openAll cfg md vs st).2.2 us ∧ us.filterMap id = (numbered st.nsub vs).map (·.1) ∧ After st (openAll cfg md vs st).2.2 ∧
    ∃ new, (openAll cfg md vs st).2.2.log = new ++ st.log ∧ opens new = numbered st.nsub vs ∧ unsubs new = [] ∧ us.map (value (openAll cfg md vs st).2.2) = us.map (passed new)
  | [], st, us, h => by
    simp only [openAll, Except.ok.injEq] at h; subst h
    exact ⟨rfl, rfl, fun _ h => by simp at h, rfl, .refl _, [], rfl, rfl, rfl, rfl⟩
  | v :: vs, st, us, h => by
    have hd := subTo_deps (cfg := cfg) md v st
    have ha := subTo_after (cfg := cfg) md v st
    unfold openAll at h ⊢
    cases hr : (subTo cfg md v st).1 with
    | error e =>
      exfalso
      generalize subTo cfg md v st = q at h hr
      obtain ⟨r, ds, st1⟩ := q
      dsimp only at hr; subst hr; cases h
    | ok u =>
      obtain ⟨k1, new1, k2, k3, k4, k5, k6⟩ := subTo_new md hr
      have kn := subTo_nsub md hr
      generalize subTo cfg md v st = q at h hr hd ha k1 k2 k4 kn
      obtain ⟨r, ds, st1⟩ := q
      dsimp only at hr hd ha k1 k2 k4 kn; subst hr hd
      dsimp only at h ⊢
      have ih := openAll_spec md vs st1
      generalize openAll cfg md vs st1 = q2 at h ih
      obtain ⟨r2, ds2, st2⟩ := q2
      cases r2 with
      | error e => cases h
      | ok us2 =>
        simp only [Except.ok.injEq] at h; subst h
        obtain ⟨i1, i2, i3, i4, i5, new2, i6, i7, i8, i9⟩ := ih us2 rfl
        dsimp only at i2 i3 i5 i6 i9 ⊢; subst i2
        have hnum : numbered st.nsub (v :: vs) = (match (generalizing := false) u with | some h => [(h, (match (generalizing := false) v with | .obj s => s | _ => 0))] | none => []) ++ numbered st1.nsub vs := by
          cases v with
          | obj s => obtain ⟨rfl, _⟩ := k6; rw [kn]; rfl
          | _ => obtain ⟨_, rfl, _⟩ := k6; rw [kn]; rfl
        refine ⟨by simp [i1], rfl, fun g hg => ?_, ?_, ha.trans i5, new2 ++ new1, by rw [i6, k2, List.append_assoc], ?_, by rw [unsubs_append, k3, i8]; rfl, ?_⟩
        · rcases List.mem_cons.mp hg with hg | hg
          · exact (k1.after i5) g (by rw [hg]; exact List.mem_singleton.mpr rfl)
          · exact i3 g hg
        · rw [hnum, List.map_append, ← i4]; cases u <;> simp
        · rw [opens_append, i7, hnum]
          congr 1
          cases v with
          | obj s => obtain ⟨rfl, h2⟩ := k6; exact h2
          | _ => obtain ⟨_, rfl, h2⟩ := k6; exact h2
        · -- the values: the subscriptions of the rest are not older than `st1`
          have fresh : ∀ g, some g ∈ us2 → st1.nsub ≤ g := by
            intro g hg
            have h1 : g ∈ us2.filterMap id := List.mem_filterMap.mpr ⟨some g, hg, rfl⟩
            rw [i4] at h1
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
            have num : ∀ (l : List Val) (n : Nat), ∀ p ∈ numbered n l, n ≤ p.1 := by
              intro l
              induction l with
              | nil => simp [numbered]
              | cons a l ih =>
                intro n p hp
                cases a with
                | obj s =>
                  rcases List.mem_cons.mp hp with rfl | hp
                  · exact Nat.le_refl _
                  · exact Nat.le_of_succ_le (ih _ p hp)
                | _ => exact ih _ p hp
            exact num _ _ p hp
          -- the first subscription has got values since
          obtain ⟨new', l1, l2⟩ := i5.log
          have : new' = new2 := List.append_cancel_right (bs := st1.log) (by rw [← l1, i6])
          subst this
          refine List.cons_eq_cons.mpr ⟨?_, ?_⟩
          · cases u with
            | none => rfl
            | some h =>
              obtain ⟨m1, m2, _⟩ := k1 h (List.mem_singleton.mpr rfl)
              simp only [value, passed] at k4 ⊢
              rw [l2 h m1 m2, k4, lastGot_append]
              cases lastGot h new' <;> rfl
          · rw [i9]
            refine List.map_congr_left fun x hx => ?_
            cases x with
            | none => rfl
            | some g =>
              simp only [passed]
              rw [lastGot_append]
              -- before `st1` no store had the function of a later subscription
              have : lastGot g new1 = none := ha.bound new1 k2 g (fresh g hx)
              rw [this]; cases lastGot g new' <;> rfl

/-- What the unsubscriber of the subscription `h` passes as `this`: the object that `subscribe` returned, if the unsubscriber calls its method `unsubscribe`. -/
def thisOf (st : St) (h : Nat) : Nat × Option Nat := (h, ((st.sub h).res.bind (target h)).getD none)

/-- lib.store.subscribe-to-store: an object with a method `unsubscribe` gets this method called with the object as `this`, also if it is a function; a function without one is called without a
    `this` value. -/
theorem target_method (h : Nat) (fn : Bool) : target h ⟨fn, .method⟩ = some (some h) ∧ target h ⟨true, .falsy⟩ = some none := ⟨rfl, rfl⟩

/-- lib.store.subscribe-to-store for the stop of a derived store: the unsubscribers are called in the order of the dependencies, each once, with the `this` value of `thisOf`; if one throws, the rest are not
    called, and otherwise all are. `subscribe` is not called. -/
theorem closeAll_spec (md : Mode) : ∀ (us : List (Option Nat)) (st : St), Held st us → After st (closeAll cfg md us st).2.2 ∧ ∃ new done,
    (closeAll cfg md us st).2.2.log = new ++ st.log ∧ opens new = [] ∧ unsubs new = done.map (thisOf st) ∧ done <+: us.filterMap id ∧
    ((closeAll cfg md us st).1 = none → done = us.filterMap id)
  | [], st, _ => ⟨.refl st, [], [], rfl, rfl, rfl, List.prefix_rfl, fun _ => rfl⟩
  | none :: us, st, h => closeAll_spec md us st fun g hg => h g (List.mem_cons_of_mem _ hg)
  | some g :: us, st, h => by
    obtain ⟨_, _, o, ho⟩ := h g List.mem_cons_self
    have hu := callUnsub_spec (cfg := cfg) md g st ho
    unfold closeAll
    cases ht : target g o with
    | none =>
      rw [ht] at hu
      generalize callUnsub cfg md g st = q at hu
      obtain ⟨r, ds, st1⟩ := q
      obtain ⟨rfl, h2, h3⟩ := hu
      exact ⟨h3, [], [], h2, rfl, rfl, List.nil_prefix, fun h => by cases h⟩
    | some this =>
      rw [ht] at hu
      generalize callUnsub cfg md g st = q at hu
      obtain ⟨r, ds, st1⟩ := q
      obtain ⟨_, ha, new, h2, h3⟩ := hu
      dsimp only at ha h2
      obtain ⟨u1, u2⟩ := fromStore_none h3
      have ht' : thisOf st g = (g, this) := by simp [thisOf, ho, ht]
      have e1 : opens (new ++ [.unsub g this]) = [] := by rw [opens_append, u2]; rfl
      have e2 : unsubs (new ++ [.unsub g this]) = [thisOf st g] := by rw [unsubs_append, u1, ht']; rfl
      cases r with
      | some e => exact ⟨ha, new ++ [.unsub g this], [g], by rw [h2]; simp, e1, e2, by simp, fun h => by cases h⟩
      | none =>
        obtain ⟨i1, new2, done, i2, i3, i4, i5, i6⟩ := closeAll_spec md us st1 (Held.after (fun k hk => h k (List.mem_cons_of_mem _ hk)) ha)
        have hd : done.map (thisOf st1) = done.map (thisOf st) := List.map_congr_left fun k hk => by
          have hk : some k ∈ us := by
            obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp (i5.subset hk)
            rw [show x = some k from e] at hx; exact hx
          unfold thisOf
          rw [(ha.sub k (h k (List.mem_cons_of_mem _ hk)).1).2.2]
        refine ⟨ha.trans i1, new2 ++ (new ++ [.unsub g this]), g :: done, by dsimp only; rw [i2, h2]; simp, by rw [opens_append, e1, i3]; rfl, by rw [unsubs_append, e2, i4, hd]; rfl,
          by simpa using i5, fun hn => ?_⟩
        rw [i6 hn]; simp

theorem feed_live (dc : DCfg) (d : DSt) (e : Pkg03Scoping05.Ev) : (feed dc d e).live = d.live ∧ (feed dc d e).subs = d.subs := by
  unfold feed
  split
  · split
    · split
      · unfold compute; dsimp only; split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Different dependencies have different subscriptions. -/
def Uniq (us : List (Option Nat)) : Prop := ∀ (i j h : Nat), us[i]? = some (some h) → us[j]? = some (some h) → i = j

theorem uniq_of : ∀ (us : List (Option Nat)), (us.filterMap id).Nodup → Uniq us
  | [], _ => fun i j h h1 => by simp at h1
  | u :: us, hn => by
    have mem : ∀ {k h}, us[k]? = some (some h) → h ∈ us.filterMap id := fun hk => List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hk, rfl⟩
    have ih := uniq_of us (by
      cases u with
      | none => simpa using hn
      | some a => simp only [List.filterMap_cons_some (f := id) (a := some a) rfl, List.nodup_cons] at hn; exact hn.2)
    have hu : ∀ h k : Nat, u = some h → us[k]? ≠ some (some h) := by
      rintro h k rfl hk
      simp only [List.filterMap_cons_some (f := id) (a := some h) rfl, List.nodup_cons] at hn
      exact hn.1 (mem hk)
    intro i j h h1 h2
    cases i <;> cases j
    · rfl
    · simp at h1 h2; exact absurd h2 (hu h _ h1)
    · simp at h1 h2; exact absurd h1 (hu h _ h2)
    · simp at h1 h2; rw [ih _ _ h h1 h2]

/-- The value of a dependency after the events `new`. -/
def newer (new : List Pkg03Scoping05.Ev) (u : Option Nat) (x : Val) : Val :=
  match u with
  | none => x
  | some h => (lastGot h new).getD x

/-- The callback and [[Value]] agree: [[Value]] is the result of the callback for the values, or equal to it in the sense of SafeEquals, so that no subscriber had to be notified. -/
def Fits (dc : DCfg) (d : DSt) : Prop := d.cur = dc.fn d.vals ∨ safeEq d.cur (dc.fn d.vals) = true

theorem compute_fits (dc : DCfg) (d : DSt) : Fits dc (compute dc d) ∧ (compute dc d).vals = d.vals := by
  unfold compute; dsimp only
  split
  · next h => exact ⟨.inr h, rfl⟩
  · exact ⟨.inl rfl, rfl⟩

/-- A started derived store follows its dependencies: after its stores passed the values of `new`, `values` has the last one of each. -/
theorem feed_all (dc : DCfg) {d : DSt} (hl : d.live = true) (hu : Uniq d.subs) (hv : d.vals.length = d.subs.length) (hf : Fits dc d) : ∀ (new : List Pkg03Scoping05.Ev),
    (new.reverse.foldl (feed dc) d).live = true ∧ (new.reverse.foldl (feed dc) d).subs = d.subs ∧
    (new.reverse.foldl (feed dc) d).vals = List.zipWith (newer new) d.subs d.vals ∧ Fits dc (new.reverse.foldl (feed dc) d)
  | [] => by
    refine ⟨hl, rfl, ?_, hf⟩
    have : newer [] = fun _ x => x := by funext u x; cases u <;> rfl
    rw [this]
    refine List.ext_getElem? fun i => ?_
    simp only [List.reverse_nil, List.foldl_nil, List.getElem?_zipWith]
    by_cases hi : i < d.vals.length
    · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hv ▸ hi)]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (by rw [← hv]; exact Nat.le_of_not_lt hi)]
  | e :: new => by
    obtain ⟨i1, i2, i3, i4⟩ := feed_all dc hl hu hv hf new
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize new.reverse.foldl (feed dc) d = d1 at i1 i2 i3 i4
    obtain ⟨f1, f2⟩ := feed_live dc d1 e
    refine ⟨f1.trans i1, f2.trans i2, ?_, ?_⟩
    · have same : (∀ h, some h ∈ d.subs → lastGot h (e :: new) = lastGot h new) → List.zipWith (newer (e :: new)) d.subs d.vals = d1.vals := by
        intro h
        rw [i3]
        refine List.ext_getElem? fun i => ?_
        simp only [List.getElem?_zipWith]
        cases hs : d.subs[i]? with
        | none => rfl
        | some u =>
          cases u with
          | none => cases d.vals[i]? <;> rfl
          | some g => cases d.vals[i]? <;> simp only [newer, h g (List.mem_of_getElem? hs)]
      unfold feed
      split
      · next h v =>
        simp only [i1, ite_true, i2]
        cases hx : d.subs.idxOf? (some h) with
        | none =>
          refine (same fun g hg => ?_).symm
          have : h ≠ g := by rintro rfl; exact absurd hg (by simpa using hx)
          simp [lastGot, this]
        | some i =>
          dsimp only
          rw [(compute_fits dc _).2]
          dsimp only
          have hi : d.subs[i]? = some (some h) := by
            obtain ⟨hlt, he, _⟩ := List.idxOf?_eq_some_iff.mp hx
            rw [List.getElem?_eq_getElem hlt]; simpa using he
          rw [i3]
          refine List.ext_getElem? fun j => ?_
          simp only [List.getElem?_set, List.length_zipWith, List.getElem?_zipWith, hv, Nat.min_self]
          by_cases hj : i = j
          · subst hj
            have hlt := (List.getElem?_eq_some_iff.mp hi).1
            simp only [ite_true, hlt, hi, List.getElem?_eq_getElem (show i < d.vals.length by rw [hv]; exact hlt), newer, lastGot, List.findSome?_cons, Option.getD]
          · simp only [hj, ite_false]
            cases hs : d.subs[j]? with
            | none => rfl
            | some u =>
              cases u with
              | none => cases d.vals[j]? <;> rfl
              | some g =>
                have : h ≠ g := by rintro rfl; exact hj (hu _ _ h hi hs)
                cases d.vals[j]? <;> simp [newer, lastGot, this]
      · next hne =>
        refine (same fun g _ => ?_).symm
        cases e <;> first | rfl | exact absurd rfl (hne _ _)
    · unfold feed
      split
      · next h v =>
        simp only [i1, ite_true]
        cases d1.subs.idxOf? (some h) with
        | some i => exact (compute_fits dc _).1
        | none => exact i4
      · exact i4

/-! ### Programs -/

/-- A started derived store has one unsubscriber for each dependency, `values` has the last value that each store passed to it, and [[Value]] is the result of the callback for them. -/
structure Started (W : World) (y : Sys) (d : Nat) : Prop where
  held : Held y.st (y.ds d).subs
  uniq : ((y.ds d).subs.filterMap id).Nodup
  len : (y.ds d).subs.length = (W.derived d).deps.length
  vals : (y.ds d).vals = (y.ds d).subs.map (value y.st)
  fits : Fits (W.derived d) (y.ds d)

def OK (W : World) (y : Sys) : Prop := ∀ d, (y.ds d).live = true → Started W y d

theorem take_new {a b : List Pkg03Scoping05.Ev} : (b ++ a).take ((b ++ a).length - a.length) = b := by simp

theorem deliver_ok {W : World} {y : Sys} (h : OK W y) {st : St} (ha : After y.st st) : OK W (deliver W y st) := by
  obtain ⟨new, e, hg⟩ := ha.log
  intro d hl
  have hd : (deliver W y st).ds d = new.reverse.foldl (feed (W.derived d)) (y.ds d) := by
    unfold deliver; dsimp only; rw [e, take_new]
  have hl0 : (y.ds d).live = true := by
    rw [hd] at hl
    have : ∀ (l : List Pkg03Scoping05.Ev) (x : DSt), (l.foldl (feed (W.derived d)) x).live = x.live := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons e l ih => exact fun x => (ih _).trans (feed_live _ x e).1
    rw [this] at hl; exact hl
  have s := h d hl0
  obtain ⟨f1, f2, f3, f4⟩ := feed_all (W.derived d) hl0 (uniq_of _ s.uniq) (by rw [s.vals, List.length_map]) s.fits new
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hd]
  · rw [f2]; exact s.held.after ha
  · rw [f2]; exact s.uniq
  · rw [f2]; exact s.len
  · rw [f2, f3, s.vals]
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_zipWith, List.getElem?_map]
    cases hs : (y.ds d).subs[i]? with
    | none => rfl
    | some u =>
      cases u with
      | none => rfl
      | some g =>
        obtain ⟨k1, k2, _⟩ := s.held g (List.mem_of_getElem? hs)
        simp only [Option.map_some, newer, value]
        exact congrArg some (hg g k1 k2).symm
  · exact f4

theorem numbered_nodup : ∀ (vs : List Val) (n : Nat), ((numbered n vs).map (·.1)).Nodup ∧ ∀ p ∈ numbered n vs, n ≤ p.1
  | [], _ => ⟨by simp [numbered], by simp [numbered]⟩
  | v :: vs, n => by
    cases v with
    | obj s =>
      obtain ⟨h1, h2⟩ := numbered_nodup vs (n + 1)
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, h1⟩, fun p hp => ?_⟩
      · obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
        have := h2 p hp
        have e : p.1 = n := e
        omega
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Nat.le_refl _
        · exact Nat.le_of_succ_le (h2 p hp)
    | _ => exact numbered_nodup vs n

theorem openAll_after (md : Mode) : ∀ (vs : List Val) (st : St), After st (openAll cfg md vs st).2.2
  | [], st => .refl st
  | v :: vs, st => by
    have ha := subTo_after (cfg := cfg) md v st
    unfold openAll
    generalize subTo cfg md v st = q at ha
    obtain ⟨r, ds, st1⟩ := q
    cases r with
    | error e => exact ha
    | ok u =>
      dsimp only
      have ih := openAll_after md vs st1
      generalize openAll cfg md vs st1 = q2 at ih
      obtain ⟨r2, ds2, st2⟩ := q2
      cases r2 <;> exact ha.trans ih

theorem callUnsub_after (md : Mode) (h : Nat) (st : St) {o : RObj} (ho : (st.sub h).res = some o) : After st (callUnsub cfg md h st).2.2 := by
  have := callUnsub_spec (cfg := cfg) md h st ho
  split at this
  · exact this.2.2
  · exact this.2.1

/-- After every program, for any stores and any derived stores, each started derived store holds one subscription for each dependency, and its value is computed from the last value that each store passed. -/
theorem stepC_ok {W : World} {y : Sys} (h : OK W y) (o : Op) : OK W (stepC W y o).2.2 := by
  cases o with
  | get md v =>
    refine deliver_ok h ?_
    have h1 := subTo_after (cfg := W.toCfg) md v y.st
    unfold getStore
    cases hr : (subTo W.toCfg md v y.st).1 with
    | error e =>
      generalize subTo W.toCfg md v y.st = q at h1 hr
      obtain ⟨r, ds, st1⟩ := q
      dsimp only at hr; subst hr; exact h1
    | ok u =>
      obtain ⟨hh, _⟩ := subTo_new md hr
      generalize subTo W.toCfg md v y.st = q at h1 hr hh
      obtain ⟨r, ds, st1⟩ := q
      dsimp only at hr; subst hr
      cases u with
      | none => exact h1
      | some g =>
        obtain ⟨_, _, o, ho⟩ := hh g (List.mem_singleton.mpr rfl)
        have h2 := callUnsub_after (cfg := W.toCfg) md g st1 ho
        dsimp only
        generalize callUnsub W.toCfg md g st1 = q2 at h2
        obtain ⟨r2, ds2, st2⟩ := q2
        cases r2 <;> exact h1.trans h2
  | openD md d =>
    unfold stepC
    dsimp only
    split
    · exact h
    · have ha := openAll_after (cfg := W.toCfg) md (W.derived d).deps y.st
      have hs := openAll_spec (cfg := W.toCfg) md (W.derived d).deps y.st
      unfold openD
      generalize openAll W.toCfg md (W.derived d).deps y.st = q at ha hs
      obtain ⟨r, ds, st1⟩ := q
      cases r with
      | error e => exact deliver_ok h ha
      | ok us =>
        obtain ⟨s1, _, s3, s4, _⟩ := hs us rfl
        intro d' hl
        by_cases hd : d' = d
        · subst hd
          have e : ∀ x, upd (deliver W y st1).ds d' x d' = x := fun x => by simp [upd]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [e]
          · exact s3
          · rw [s4]; exact (numbered_nodup _ _).1
          · exact s1
          · unfold Fits
            dsimp only
            split
            · next h => exact .inr h
            · exact .inl rfl
        · have hx := deliver_ok h ha d'
          dsimp only at hl ⊢
          have e : ∀ x, upd (deliver W y st1).ds d x d' = (deliver W y st1).ds d' := fun x => by simp [upd, hd]
          rw [e] at hl
          obtain ⟨k1, k2, k3, k4, k5⟩ := hx hl
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [e] <;> assumption
  | closeD md d =>
    unfold stepC
    dsimp only
    split
    · next hl =>
      obtain ⟨ha, _⟩ := closeAll_spec (cfg := W.toCfg) md _ _ (h d hl).held
      unfold closeD
      dsimp only
      intro d' hl'
      by_cases hd : d' = d
      · subst hd; simp [upd] at hl'
      · have hx := deliver_ok h ha d'
        dsimp only at hl' ⊢
        have e : ∀ x, upd (deliver W y (closeAll W.toCfg md (y.ds d).subs y.st).2.2).ds d x d' = (deliver W y (closeAll W.toCfg md (y.ds d).subs y.st).2.2).ds d' := fun x => by simp [upd, hd]
        rw [e] at hl'
        obtain ⟨k1, k2, k3, k4, k5⟩ := hx hl'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [e] <;> assumption
    · exact h
  | set s v =>
    refine deliver_ok h ?_
    unfold callSet
    split
    · exact (note_after (.setCall s v) _ (by simp)).trans (sexec_after _ _ _ _ _)
    · exact .refl _

theorem runC_ok (W : World) (sig mem : Nat → Val) (os : List Op) : OK W (runC W (startC W sig mem) os).2 := by
  have : ∀ (os : List Op) (y : Sys), OK W y → OK W (runC W y os).2 := by
    intro os
    induction os with
    | nil => exact fun _ h => h
    | cons o os ih => exact fun y h => ih _ (stepC_ok h o)
  exact this os _ fun d h => by cases h

/-- lib.store.subscribe-to-store, `derived` accepts such a store: in every program and for any stores, a started derived store has for each dependency the last value that its store passed (whatever `subscribe` returned), and
    its value is the result of the callback for these values. -/
theorem derived_current (W : World) (sig mem : Nat → Val) (os : List Op) (d : Nat) (hl : ((runC W (startC W sig mem) os).2.ds d).live = true) :
    let y := (runC W (startC W sig mem) os).2
    (y.ds d).vals = (y.ds d).subs.map (value y.st) ∧ (y.ds d).subs.length = (W.derived d).deps.length ∧
      ((y.ds d).cur = (W.derived d).fn ((y.ds d).subs.map (value y.st)) ∨ safeEq (y.ds d).cur ((W.derived d).fn ((y.ds d).subs.map (value y.st))) = true) := by
  have s := runC_ok W sig mem os d hl
  refine ⟨s.vals, s.len, ?_⟩
  have := s.fits
  unfold Fits at this
  rwa [s.vals] at this

/-- lib.store.subscribe-to-store, the end: in every program, when the subscription to a started derived store ends and no unsubscriber throws, the unsubscriber of each dependency is called once, in order; a store whose `subscribe` returned
    an object with a method `unsubscribe` gets this method called with the object as `this` (`thisOf`, `target_method`). Afterwards the derived store is not started. -/
theorem derived_stop (W : World) (sig mem : Nat → Val) (os : List Op) (d : Nat) (md : Mode) (hl : ((runC W (startC W sig mem) os).2.ds d).live = true)
    (hr : (stepC W (runC W (startC W sig mem) os).2 (.closeD md d)).1 = .ok .undef) :
    let y := (runC W (startC W sig mem) os).2
    ∃ new, (stepC W y (.closeD md d)).2.2.st.log = new ++ y.st.log ∧ opens new = [] ∧ unsubs new = ((y.ds d).subs.filterMap id).map (thisOf y.st) ∧ ((stepC W y (.closeD md d)).2.2.ds d).live = false := by
  have s := runC_ok W sig mem os d hl
  generalize (runC W (startC W sig mem) os).2 = y at hl hr s
  obtain ⟨_, new, done, h1, h2, h3, _, h5⟩ := closeAll_spec (cfg := W.toCfg) md _ _ s.held
  simp only [stepC, hl, ite_true, closeD] at hr ⊢
  refine ⟨new, h1, h2, ?_, by simp [upd]⟩
  rw [h3, h5]
  split at hr
  · cases hr
  · assumption

/-- The first part of the life of a derived store: when it gets its first subscriber and no `subscribe` throws, `subscribe` of every dependency that is not `undefined` or `null` was called once, in order, with no dependency for the active
    reaction, and the callback is called with the last value that each store passed until then. -/
theorem derived_start (W : World) (y : Sys) (d : Nat) (md : Mode) (hl : (y.ds d).live = false) (hr : (stepC W y (.openD md d)).1 = .ok .undef) :
    ∃ new us, (stepC W y (.openD md d)).2.2.st.log = new ++ y.st.log ∧ opens new = numbered y.st.nsub (W.derived d).deps ∧ unsubs new = [] ∧ (stepC W y (.openD md d)).2.1 = [] ∧
      us.length = (W.derived d).deps.length ∧ us.filterMap id = (numbered y.st.nsub (W.derived d).deps).map (·.1) ∧
      ((stepC W y (.openD md d)).2.2.ds d).live = true ∧ ((stepC W y (.openD md d)).2.2.ds d).subs = us ∧
      ((stepC W y (.openD md d)).2.2.ds d).seen = (y.ds d).seen ++ [.fn (us.map (passed new)), .run ((stepC W y (.openD md d)).2.2.ds d).cur] := by
  have hs := openAll_spec (cfg := W.toCfg) md (W.derived d).deps y.st
  simp only [stepC, hl, Bool.false_eq_true, ite_false, openD] at hr ⊢
  generalize openAll W.toCfg md (W.derived d).deps y.st = q at hr hs
  obtain ⟨r, ds, st1⟩ := q
  cases r with
  | error e => cases hr
  | ok us =>
    obtain ⟨s1, s2, _, s4, _, new, s5, s6, s7, s8⟩ := hs us rfl
    dsimp only at s2 s5 s8 ⊢
    refine ⟨new, us, s5, s6, s7, s2, s1, s4, by simp [upd], by simp [upd], ?_⟩
    rw [← s8]; simp only [upd, ite_true]

/-- An exception of step 7 of DerivedStart is that of SubscribeToStore for one of the dependencies. -/
theorem openAll_error (md : Mode) {e : Exn} : ∀ (vs : List Val) (st : St), (openAll cfg md vs st).1 = .error e → ∃ v ∈ vs, ∃ st', (subTo cfg md v st').1 = .error e
  | [], st, h => by simp [openAll] at h
  | v :: vs, st, h => by
    unfold openAll at h
    cases hr : subTo cfg md v st with
    | mk r q =>
      obtain ⟨ds, st1⟩ := q
      rw [hr] at h
      cases r with
      | error e' => exact ⟨v, List.mem_cons_self, st, by rw [hr]; exact congrArg _ (Except.error.inj h)⟩
      | ok u =>
        dsimp only at h
        cases hr2 : openAll cfg md vs st1 with
        | mk r2 q2 =>
          obtain ⟨ds2, st2⟩ := q2
          rw [hr2] at h
          cases r2 with
          | error e' =>
            obtain ⟨v', h1, h2⟩ := openAll_error md vs st1 (e := e) (by rw [hr2]; exact h)
            exact ⟨v', List.mem_cons_of_mem _ h1, h2⟩
          | ok us => cases h

/-- lib.store.subscribe-to-store, `derived` accepts such a store: if `subscribe` of each dependency returns an object, a function or not, with or without a method `unsubscribe` (or the dependency is `undefined` or
    `null`), a derived store starts without an exception. So `derived_start` is about all these stores. -/
theorem derived_accepts (W : World) (y : Sys) (d : Nat) (md : Mode)
    (h : ∀ v ∈ (W.derived d).deps, v.nullish = true ∨ ∃ s, v = .obj s ∧ W.callable s = true ∧ ∀ st, ∃ o, (subRun W.toCfg md s st).1 = .ok (.obj o)) : (stepC W y (.openD md d)).1 = .ok .undef := by
  simp only [stepC]
  split
  · rfl
  · unfold openD
    cases hr : openAll W.toCfg md (W.derived d).deps y.st with
    | mk r q =>
      obtain ⟨ds, st1⟩ := q
      cases r with
      | ok us => rfl
      | error e =>
        exfalso
        obtain ⟨v, hv, st', h1⟩ := openAll_error (cfg := W.toCfg) (e := e) md _ y.st (by rw [hr])
        rcases h v hv with hn | ⟨s, rfl, hc, ho⟩
        · have : (subTo W.toCfg md v st').1 = .ok none := by cases v <;> simp [Val.nullish] at hn <;> simp [subTo, Val.object, Val.nullish]
          rw [this] at h1; cases h1
        · obtain ⟨o, ho⟩ := ho st'
          have := (subTo_object (cfg := W.toCfg) md hc st').1
          rw [ho] at this
          rw [this.1] at h1; cases h1

/-- The unsubscribers of a derived store do not throw if each has a function to call which does not throw. -/
theorem closeAll_ok (md : Mode) : ∀ (us : List (Option Nat)) (st : St), Held st us → (∀ h, some h ∈ us → ((st.sub h).res.bind (target h)).isSome) →
    (∀ h this st', some h ∈ us → ∃ r, (unsubRun cfg md h this st').1 = .ok r) → (closeAll cfg md us st).1 = none
  | [], _, _, _, _ => rfl
  | none :: us, st, h, h1, h2 => closeAll_ok md us st (fun g hg => h g (List.mem_cons_of_mem _ hg)) (fun g hg => h1 g (List.mem_cons_of_mem _ hg)) fun g t st' hg => h2 g t st' (List.mem_cons_of_mem _ hg)
  | some g :: us, st, h, h1, h2 => by
    obtain ⟨_, _, o, ho⟩ := h g List.mem_cons_self
    have hu := callUnsub_spec (cfg := cfg) md g st ho
    have ht := h1 g List.mem_cons_self
    rw [ho] at ht
    change (target g o).isSome = true at ht
    obtain ⟨this, ht⟩ := Option.isSome_iff_exists.mp ht
    rw [ht] at hu
    dsimp only at hu
    obtain ⟨r, hr⟩ := h2 g this st List.mem_cons_self
    obtain ⟨u1, u2, _⟩ := hu
    rw [hr] at u1
    unfold closeAll
    generalize callUnsub cfg md g st = q at u1 u2
    obtain ⟨r1, ds, st1⟩ := q
    dsimp only at u1 u2 ⊢
    subst u1
    exact closeAll_ok md us st1 (Held.after (fun g hg => h g (List.mem_cons_of_mem _ hg)) u2)
      (fun k hk => by rw [(u2.sub k (h k (List.mem_cons_of_mem _ hk)).1).2.2]; exact h1 k (List.mem_cons_of_mem _ hk)) fun k t st' hk => h2 k t st' (List.mem_cons_of_mem _ hk)

/-- lib.store.subscribe-to-store, the end, without the hypothesis of `derived_stop` on the result: in every program, if what `subscribe` of each dependency returned has a method `unsubscribe` or is a function (`target`), and
    these do not throw, the subscription to the derived store ends without an exception. -/
theorem derived_ends (W : World) (sig mem : Nat → Val) (os : List Op) (d : Nat) (md : Mode) (hl : ((runC W (startC W sig mem) os).2.ds d).live = true)
    (h1 : ∀ h, some h ∈ ((runC W (startC W sig mem) os).2.ds d).subs → (((runC W (startC W sig mem) os).2.st.sub h).res.bind (target h)).isSome)
    (h2 : ∀ h this st, some h ∈ ((runC W (startC W sig mem) os).2.ds d).subs → ∃ r, (unsubRun W.toCfg md h this st).1 = .ok r) :
    (stepC W (runC W (startC W sig mem) os).2 (.closeD md d)).1 = .ok .undef := by
  have s := runC_ok W sig mem os d hl
  have := closeAll_ok (cfg := W.toCfg) md _ _ s.held h1 h2
  simp only [stepC, hl, ite_true, closeD, this]

end Sub
end Pkg20StdlibReactivity08
end SvelteStdlib
