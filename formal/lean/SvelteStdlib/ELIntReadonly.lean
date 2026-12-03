/-
  Annex D (SvelteStdlib, sec-annex-d-stdlib-el-int): `readonly(store)` (sec-store-readonly,
  lib.store.readonly) over the store machine of SvelteStdlib/Store.lean (sec-svelte-store).

  `readonly(store)` returns an object whose only own property is `subscribe`, bound to the
  store (steps 1 to 5 of sec-store-readonly). A holder of such a handle can therefore only make
  the actions `subscribe`, `unsubscribe` (through the unsubscriber that `subscribe` returns) and
  `get` (sec-store-get) on the store; it has no `set` and no `update`
  (lib.store.writable.shape gives those only to the object returned by `writable`). The model
  of the handles is the set of programs and callbacks that contain no `set` action on the
  store: `NoSet` and `ROnly` below.

  The theorem `readonly_value_mem` is an invariant of every reachable state of the store
  machine (`Reach`, sec-svelte-store): while only readonly handles of a writable store are in
  user code, the value of the store is always its initial value or one of the values its own
  start function sets (sec-store-writable, step 4 of sec-storesubscribe, sec-storeset); no
  subscription, unsubscription, `get`, derived store over it, or start and stop of other stores
  changes it. `readonly_value_const` is the case of a start function that sets nothing
  (`readable(v)` without a start function, or `readonly(writable(v))` whose writable is not
  held).

  `Handle` models the objects themselves: a store as `writable` returns it, or the ordinary object
  that `readonly(x)` returns, whose only own property is `subscribe`, bound to `x` (steps 1 to 5).
  A program of calls on such objects (`HCall`) performs actions of the store machine (`lower`):
  `subscribe` and `get` through a readonly object perform those of the store (`lower_ro`), and
  `set` on it throws a TypeError, so a program that holds only readonly objects of `s0` performs
  no `set` on it (`lowerP_noSet`), and `readonly_objects` follows from `readonly_value_mem`.
-/
import SvelteStdlib.StoreProofs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace ELIntReadonly
open Store

variable {V : Type} [Inhabited V]

/-- A list of user actions makes no `set` on the store `s0`: every action on `s0` is one that a
    handle returned by `readonly` can make (sec-store-readonly, lib.store.readonly: the only own
    property is `subscribe`; `get` and the unsubscriber go through it, sec-store-get). -/
def NoSet (s0 : Nat) (as : List (Act V)) : Prop := ∀ v, Act.set s0 v ∉ as

/-- User code holds only readonly handles of `s0`: no run callback makes a `set` on it
    (lib.store.readonly). -/
def ROnly (c : Cfg V) (s0 : Nat) : Prop := ∀ cb v, NoSet s0 (c.cb cb v)

/-- No pending user action of the control stack is a `set` on `s0`. -/
def CtlNoSet (s0 : Nat) (k : List (Ctl V)) : Prop := ∀ v, Ctl.act (Act.set s0 v) ∉ k

/-- The configurations reachable from the initial state and the program `prog`
    (sec-svelte-store); a refinement of `Reach` that remembers the program (`reachP_reach`). -/
inductive ReachP (c : Cfg V) (prog : List (Act V)) : St V → List (Ctl V) → Prop
  | init : ReachP c prog (Store.init c) (prog.map .act)
  | step {σ k σ' k'} : ReachP c prog σ k → Store.step c σ k = some (σ', k') → ReachP c prog σ' k'

theorem reachP_reach {c : Cfg V} {prog : List (Act V)} {σ : St V} {k : List (Ctl V)}
    (h : ReachP c prog σ k) : Reach c σ k := by
  induction h with
  | init => exact Reach.init prog
  | step _ hs ih => exact Reach.step ih hs

/-- The value of `s0` is in `L` (sec-store-records, [[Value]]). -/
def G (s0 : Nat) (L : List V) (σ : St V) : Prop := (σ.store s0).value ∈ L

/-- The values a start function sets while the store is not started: the final value is the
    old one or one of them (StoreSet returns after step 2, sec-storeset). -/
theorem startValue_mem (c : Cfg V) : ∀ (v : V) (ws : List V), startValue c v ws = v ∨ startValue c v ws ∈ ws
  | _, [] => Or.inl rfl
  | v, w :: ws => by
    simp only [startValue]
    rcases startValue_mem c (if c.safeNeq v w then w else v) ws with h | h
    · rw [h]; split
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

section
variable (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool} (L : List V)

theorem G_congr {σ τ : St V} (h : (τ.store s0).value = (σ.store s0).value) (hg : G s0 L σ) : G s0 L τ := by
  unfold G; rw [h]; exact hg

theorem storeSet_G (σ : St V) (st : Nat) (v : V) (hst : st ≠ s0) (hg : G s0 L σ) : G s0 L (storeSet c σ st v).1 := by
  have := (storeSet_props c σ st v).2.2.2.2.2.2 s0 (Ne.symm hst)
  exact G_congr s0 L (by rw [this]) hg

theorem addSub_G (σ : St V) (st : Nat) (k : SubKind) (hg : G s0 L σ) : G s0 L (addSub σ st k) := by
  apply G_congr s0 L _ hg
  by_cases h : s0 = st
  · subst h; simp [addSub]
  · simp [addSub, h]

theorem startWritable_G (hk : c.kind s0 = .writable v0 start stop) (hL : ∀ w ∈ start, w ∈ L)
    (σ : St V) (st : Nat) (i : V) (vs : List V) (b : Bool) (hst : c.kind st = .writable i vs b)
    (hg : G s0 L σ) : G s0 L (startWritable c σ st vs) := by
  by_cases h : s0 = st
  · subst h
    rw [hk] at hst; cases hst
    unfold G; simp only [startWritable, upd_same]
    rcases startValue_mem c (σ.store s0).value start with h1 | h1
    · rw [h1]; exact hg
    · exact hL _ h1
  · apply G_congr s0 L _ hg; simp [startWritable, h]

theorem derived_ne (hk : c.kind s0 = .writable v0 start stop) {st : Nat} {deps : List Nat} {i : V}
    {fn : List V → V} (h : c.kind st = .derived deps i fn) : st ≠ s0 := by
  intro e; subst e; rw [hk] at h; cases h

/-- `sync` of DerivedStart sets only a derived store (sec-derivedstart, step 5). -/
theorem sync_G (hk : c.kind s0 = .writable v0 start stop) (σ : St V) (p : Nat) (hg : G s0 L σ) :
    G s0 L (sync c σ p).1 := by
  dsimp only [sync]
  split
  · split
    · rename_i deps i fn h
      exact storeSet_G c s0 L _ _ _ (derived_ne c s0 hk h) hg
    · exact hg
  · exact hg

theorem derivedLoop_G (sub : St V → Nat → SubKind → St V × Nat)
    (hsub : ∀ τ d k, G s0 L τ → G s0 L (sub τ d k).1) (st p : Nat) (deps : List Nat) (σ : St V)
    (hg : G s0 L σ) : G s0 L (derivedLoop sub st p deps σ) := by
  unfold derivedLoop
  apply foldl_inv (G s0 L) _ _ _ _ hg
  intro τ x hτ
  unfold depStep
  split
  · exact hsub τ x.1 _ hτ
  · exact hτ

theorem startDerived_G (hk : c.kind s0 = .writable v0 start stop) (sub : St V → Nat → SubKind → St V × Nat)
    (hsub : ∀ τ d k, G s0 L τ → G s0 L (sub τ d k).1) (σ : St V) (st : Nat) (deps : List Nat) (i : V)
    (fn : List V → V) (hst : c.kind st = .derived deps i fn) (hg : G s0 L σ) :
    G s0 L (startDerived c sub σ st deps fn) := by
  have hne := derived_ne c s0 hk hst
  simp only [startDerived]
  have h1 := derivedLoop_G s0 L sub hsub st σ.nPer deps (newPeriod σ st) (by simpa [G, newPeriod] using hg)
  generalize derivedLoop sub st σ.nPer deps (newPeriod σ st) = τ at h1
  have h2 := storeSet_G c s0 L (logFn (startPeriod τ σ.nPer) st (args ((startPeriod τ σ.nPer).per σ.nPer) deps)) st
    (fn (args ((startPeriod τ σ.nPer).per σ.nPer) deps)) hne (by simpa [G, logFn, startPeriod] using h1)
  generalize storeSet c _ st _ = r at h2
  unfold G at h2 ⊢; simp [finishStart, Ne.symm hne]; exact h2

/-- StoreSubscribe (sec-storesubscribe) keeps the invariant, whatever the fuel: it starts `s0`
    only with the values of its own start function. -/
theorem subscribe_G (hk : c.kind s0 = .writable v0 start stop) (hL : ∀ w ∈ start, w ∈ L) :
    ∀ (f : Nat) (σ : St V) (st : Nat) (k : SubKind), G s0 L σ → G s0 L (subscribe c f σ st k).1 := by
  intro f
  induction f with
  | zero => intro σ st k hg; exact addSub_G s0 L σ st k hg
  | succ f ih =>
    intro σ st k hg
    simp only [subscribe]
    have hA := addSub_G s0 L σ st k hg
    split
    · split
      · rename_i i vs b hst
        exact startWritable_G c s0 L hk hL _ st i vs b hst hA
      · rename_i deps i fn hst
        exact startDerived_G c s0 L hk (subscribe c f) (fun τ d k h => ih τ d k h) _ st deps i fn hst hA
    · exact hA

/-- The unsubscriber (step 6 of sec-storesubscribe, step 10 of sec-derivedstart) changes no
    value: it removes subscriptions and stops stores. -/
theorem unsubscribe_val : ∀ (f : Nat) (σ : St V) (sid x : Nat),
    ((unsubscribe c f σ sid).store x).value = (σ.store x).value := by
  intro f
  induction f with
  | zero =>
    intro σ sid x
    generalize hst : (σ.sub sid).store = st
    rw [unsubscribe]
    simp only [hst]
    by_cases hx : x = st
    · subst hx; split
      · split
        · split
          · split <;> simp
          · simp
        · simp
      · rfl
    · split
      · split
        · split
          · split <;> simp [hx]
          · simp [hx]
        · simp [hx]
      · rfl
  | succ f ih =>
    intro σ sid x
    generalize hst : (σ.sub sid).store = st
    rw [unsubscribe]
    simp only [hst]
    have h0 : ∀ s : SSt V, s.value = (σ.store st).value →
        ((upd σ.store st s) x).value = (σ.store x).value := by
      intro s hs; by_cases hx : x = st
      · subst hx; simp [hs]
      · simp [hx]
    split
    · split
      · split
        · split
          · exact h0 _ rfl
          · exact h0 _ rfl
        · simp only [stopDerived]
          let P : St V → Prop := fun τ => (τ.store x).value = (σ.store x).value
          apply foldl_inv P
          · intro τ sid' hτ
            show P _
            split
            · simp only [P]; rw [ih τ sid' x]; exact hτ
            · exact hτ
          · exact h0 _ rfl
      · exact h0 _ rfl
    · rfl

theorem unsubscribe_G (f : Nat) (σ : St V) (sid : Nat) (hg : G s0 L σ) : G s0 L (unsubscribe c f σ sid) :=
  G_congr s0 L (unsubscribe_val c f σ sid s0) hg

theorem callRun_G (σ : St V) (sid : Nat) (v : V) (hg : G s0 L σ) : G s0 L (callRun c σ sid v).1 := by
  unfold callRun
  split
  · exact hg
  · exact hg
  · exact hg

theorem callRun_noSet (hcb : ROnly c s0) (σ : St V) (sid : Nat) (v : V) : CtlNoSet s0 (callRun c σ sid v).2 := by
  intro w hw
  unfold callRun at hw
  split at hw
  · rename_i cb h _
    simp only [List.mem_map] at hw
    obtain ⟨a, ha, he⟩ := hw
    cases he; exact hcb cb v w ha
  · simp at hw
  · dsimp only at hw; split at hw <;> simp at hw

theorem execAct_G (hk : c.kind s0 = .writable v0 start stop) (hL : ∀ w ∈ start, w ∈ L)
    (σ : St V) (a : Act V) (ha : ∀ w, a ≠ .set s0 w) (hg : G s0 L σ) : G s0 L (execAct c σ a).1 := by
  cases a with
  | set st v =>
    simp only [execAct]
    split
    · exact storeSet_G c s0 L σ st v (fun e => ha v (by rw [e])) hg
    · exact hg
  | subscribe st cb =>
    simp only [execAct]
    apply callRun_G
    have := subscribe_G c s0 L hk hL (st + 1) σ st (.user cb σ.users.length) hg
    simpa [G] using this
  | unsubscribe h =>
    simp only [execAct]
    split
    · exact unsubscribe_G c s0 L _ σ _ hg
    · exact hg
  | get st =>
    simp only [execAct]
    have h1 := subscribe_G c s0 L hk hL (st + 1) σ st .getter hg
    have h2 := unsubscribe_G c s0 L
      (((subscribe c (st + 1) σ st .getter).1.sub (subscribe c (st + 1) σ st .getter).2).store + 1) _
      ((subscribe c (st + 1) σ st .getter).2) h1
    simpa [G] using h2

theorem execAct_noSet (hcb : ROnly c s0) (σ : St V) (a : Act V) : CtlNoSet s0 (execAct c σ a).2 := by
  intro w hw
  cases a with
  | set st v => simp only [execAct] at hw; split at hw <;> (try split at hw) <;> simp at hw
  | subscribe st cb =>
    simp only [execAct, List.mem_append] at hw
    rcases hw with hw | hw
    · exact callRun_noSet c s0 hcb _ _ _ w hw
    · simp at hw
  | unsubscribe h => simp only [execAct] at hw; split at hw <;> simp at hw
  | get st => simp [execAct] at hw

/-- The invariant of the reachable states: the value of `s0` is in `L`, and no pending action
    is a `set` on `s0`. -/
def Inv (σ : St V) (k : List (Ctl V)) : Prop := G s0 L σ ∧ CtlNoSet s0 k

theorem step_inv (hk : c.kind s0 = .writable v0 start stop) (hL : ∀ w ∈ start, w ∈ L) (hcb : ROnly c s0)
    (σ : St V) (k : List (Ctl V)) (σ' : St V) (k' : List (Ctl V)) (hi : Inv s0 L σ k)
    (hs : Store.step c σ k = some (σ', k')) : Inv s0 L σ' k' := by
  obtain ⟨hg, hn⟩ := hi
  cases k with
  | nil => simp [Store.step] at hs
  | cons o k =>
    have hk' : CtlNoSet s0 k := fun w hw => hn w (List.mem_cons_of_mem _ hw)
    cases o with
    | act a =>
      simp only [Store.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨execAct_G c s0 L hk hL σ a (fun w e => hn w (by rw [e]; exact List.mem_cons_self ..)) hg, ?_⟩
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact execAct_noSet c s0 hcb σ a w h
      · exact hk' w h
    | deliver =>
      simp only [Store.step] at hs
      split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨callRun_G c s0 L _ _ _ (by simpa [G] using hg), ?_⟩
        intro w hw
        rcases List.mem_append.mp hw with h | h
        · exact callRun_noSet c s0 hcb _ _ _ w h
        · rcases List.mem_cons.mp h with h | h
          · cases h
          · exact hk' w h
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨by simpa [G] using hg, hk'⟩
    | sync p =>
      simp only [Store.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨sync_G c s0 L hk σ p hg, ?_⟩
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · split at h <;> simp at h
      · exact hk' w h
    | bind h sid =>
      simp only [Store.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨by simpa [G] using hg, hk'⟩

end

/-- **readonly handles cannot change the value** (lib.store.readonly, sec-store-readonly, with
    sec-store-writable, sec-storesubscribe, sec-storeset, sec-store-get, sec-derivedstart): in
    every state reachable from a program in which user code holds only readonly handles of the
    writable store `s0` (no `set` on `s0` in the program nor in any run callback), the value of
    `s0` is its initial value or one of the values its own start function sets, whatever the
    subscriptions, unsubscriptions, `get` calls and derived stores over it. -/
theorem readonly_value_mem (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
    (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0) {prog : List (Act V)}
    (hp : NoSet s0 prog) {σ : St V} {k : List (Ctl V)} (h : ReachP c prog σ k) :
    (σ.store s0).value ∈ v0 :: start := by
  have hL : ∀ w ∈ start, w ∈ v0 :: start := fun w hw => List.mem_cons_of_mem _ hw
  suffices Inv s0 (v0 :: start) σ k from this.1
  induction h with
  | init =>
    refine ⟨?_, ?_⟩
    · simp [G, Store.init, hk]
    · intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨a, ha, he⟩ := hw
      cases he; exact hp w ha
  | step _ hs ih => exact step_inv c s0 (v0 :: start) hk hL hcb _ _ _ _ ih hs

/-- The case of a start function that sets nothing: the value never changes. -/
theorem readonly_value_const (c : Cfg V) (s0 : Nat) {v0 : V} {stop : Bool}
    (hk : c.kind s0 = .writable v0 [] stop) (hcb : ROnly c s0) {prog : List (Act V)}
    (hp : NoSet s0 prog) {σ : St V} {k : List (Ctl V)} (h : ReachP c prog σ k) :
    (σ.store s0).value = v0 := by
  have := readonly_value_mem c s0 hk hcb hp h
  simpa using this

/-! ## The objects that `readonly` returns -/

/-- A store object that user code holds (sec-store-readonly): a store of the machine itself, as
    `writable` returns it (an object with `set`, `update` and `subscribe`,
    lib.store.writable.shape), or the object that `readonly(x)` returns for such an object `x`
    (steps 3 to 5: an ordinary object whose only own property is `subscribe`). -/
inductive Handle where
  | store (st : Nat)
  | ro (x : Handle)
deriving DecidableEq, Repr

/-- The own properties of the object (lib.store.writable.shape; steps 3 and 4 of
    sec-store-readonly: only `subscribe`). -/
def Handle.props : Handle → List String
  | .store _ => ["set", "update", "subscribe"]
  | .ro _ => ["subscribe"]

/-- The store whose `subscribe` the `subscribe` of the object calls (steps 1 and 2 of
    sec-store-readonly: the `subscribe` of the argument, bound to the argument, so it calls
    `x.subscribe` with `x` as the this value and the same arguments, and returns its result). -/
def Handle.base : Handle → Nat
  | .store st => st
  | .ro x => x.base

/-- A call that user code makes with a store object (sec-annex-d-stdlib-el-int): `x.subscribe(cb)`,
    the unsubscriber of the `k`-th subscription, `get(x)` (sec-store-get, which calls
    `x.subscribe`), and `x.set(v)`. -/
inductive HCall (V : Type) where
  | subscribe (x : Handle) (cb : Nat)
  | unsubscribe (k : Nat)
  | get (x : Handle)
  | set (x : Handle) (v : V)

/-- The action of the store machine that a call performs, or `none` when it throws a TypeError
    because the object has no such property (its value is undefined, and calling it throws:
    [ECMA-262 Call](https://tc39.es/ecma262/#sec-call) step 2). The `subscribe` of an object that
    `readonly` returned performs the `subscribe` of the store it was made from (step 2 of
    sec-store-readonly). -/
def lower : HCall V → Option (Act V)
  | .subscribe x cb => if "subscribe" ∈ x.props then some (.subscribe x.base cb) else none
  | .unsubscribe k => some (.unsubscribe k)
  | .get x => if "subscribe" ∈ x.props then some (.get x.base) else none
  | .set x v => if "set" ∈ x.props then some (.set x.base v) else none

/-- The actions of the store machine that a program of calls performs (the calls that throw do
    nothing). -/
def lowerP (p : List (HCall V)) : List (Act V) := p.filterMap lower

/-- The store objects that a call uses. -/
def HCall.handle : HCall V → Option Handle
  | .subscribe x _ => some x
  | .unsubscribe _ => none
  | .get x => some x
  | .set x _ => some x

/-- Every store object of the program for the store `s0` was returned by `readonly`: user code
    holds only readonly objects of `s0`. -/
def ROProg (s0 : Nat) (p : List (HCall V)) : Prop :=
  ∀ c ∈ p, ∀ x, c.handle = some x → x.base = s0 → ∃ y, x = .ro y

/-- lib.store.readonly: the `subscribe` of the object that `readonly(x)` returns is the `subscribe`
    of `x` (the same action of the store machine, so the same subscriber and the same values), also
    for `get`. -/
theorem lower_ro (x : Handle) (cb : Nat) :
    lower (V := V) (.subscribe (.ro x) cb) = lower (.subscribe x cb) ∧
      lower (V := V) (.get (.ro x)) = lower (.get x) := by
  cases x <;> simp [lower, Handle.props, Handle.base]

/-- A program that holds only readonly objects of `s0` performs no `set` on `s0`: `x.set(v)` on an
    object that `readonly` returned throws a TypeError (its only own property is `subscribe`). -/
theorem lowerP_noSet (s0 : Nat) (p : List (HCall V)) (hp : ROProg s0 p) : NoSet s0 (lowerP p) := by
  intro v hv
  simp only [lowerP, List.mem_filterMap] at hv
  obtain ⟨c, hc, he⟩ := hv
  cases c with
  | subscribe x cb => simp only [lower] at he; split at he <;> simp at he
  | unsubscribe k => simp [lower] at he
  | get x => simp only [lower] at he; split at he <;> simp at he
  | set x w =>
    simp only [lower] at he
    split at he
    · simp only [Option.some.injEq, Act.set.injEq] at he
      obtain ⟨hb, _⟩ := he
      obtain ⟨y, rfl⟩ := hp _ hc x rfl hb
      rename_i hs
      simp [Handle.props] at hs
    · cases he

/-- **readonly** (lib.store.readonly, sec-store-readonly steps 1 to 5, with sec-store-writable,
    sec-storesubscribe, sec-storeset, sec-store-get and sec-derivedstart): in a configuration whose
    run callbacks are programs of calls (`cbs`), when the program and every callback hold only
    readonly objects of the writable store `s0`, every state that the store machine reaches from
    the program has as the value of `s0` its initial value or a value that its own start function
    sets: whatever the program calls on the objects, `x.set(v)` throws, and `subscribe` and `get`
    perform those of the store. -/
theorem readonly_objects (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
    (hk : c.kind s0 = .writable v0 start stop) (cbs : Nat → V → List (HCall V))
    (hc : ∀ cb v, c.cb cb v = lowerP (cbs cb v)) (hcb : ∀ cb v, ROProg s0 (cbs cb v))
    (p : List (HCall V)) (hp : ROProg s0 p) {σ : St V} {k : List (Ctl V)}
    (h : ReachP c (lowerP p) σ k) : (σ.store s0).value ∈ v0 :: start :=
  readonly_value_mem c s0 hk (fun cb v => by rw [hc]; exact lowerP_noSet s0 _ (hcb cb v))
    (lowerP_noSet s0 p hp) h

end ELIntReadonly
end SvelteStdlib
