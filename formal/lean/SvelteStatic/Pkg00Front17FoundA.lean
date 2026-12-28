/-
  Annex D.5 (SvelteStatic), work package 00-front-17: one operation for each runtime error that Clauses 3
  to 7 require. Each element of `foundA` contains the proof that it is a case of `Raises`, so none of the
  conditions of part 1 is empty, and the command of the package runs the same operations.
  (conformance.runtime.error, conformance.runtime.error-code)
-/
import SvelteStatic.Pkg00Front17Errors
import SvelteStdlib.Pkg03Scoping05Examples
import SvelteReactivity.Pkg04State05Examples
import SvelteReactivity.Pkg04State06Examples
import SvelteReactivity.Pkg04State08Examples
import SvelteReactivity.Pkg04State10Examples
import SvelteReactivity.Pkg05DerivedEffects02Examples
import SvelteReactivity.Pkg05DerivedEffects03Examples
import SvelteReactivity.Pkg05DerivedEffects06Examples
import SvelteReactivity.Pkg05DerivedEffects07Examples
import SvelteReactivity.Pkg06Props04Examples
import SvelteReactivity.Pkg06Props07Examples
import SvelteReactivity.Pkg06Props08Examples
import SvelteReactivity.Pkg06Props09Examples
import SvelteReactivity.Pkg07Reactivity04Examples
import SvelteReactivity.Pkg07Reactivity09Examples

namespace SvelteStatic.Pkg00Front17

open SvelteReactivity SvelteStdlib

/-- An operation that the document requires to fail, the code that it requires, how the error reaches the
    program, and the code that the model computed; with the proof. -/
structure Found where
  req : String
  code : String
  way : Way
  got : Option String
  raises : Raises req code way got

namespace FoundA

/-! ### Signals: the model of the state proxies -/

section
open StateExt

/-- The memory of the examples of package 04-state-08, in the run of a derived. -/
def hD : H StateExt.Cmd.XP := startRun .derived Pkg04State08.Examples.h
def hE : H StateExt.Cmd.XP := startRun .eager Pkg04State08.Examples.h
def EP := Pkg04State08.Examples.E
def eqP := Pkg04State08.Examples.eq
def σP := Pkg04State08.Examples.σ
def kP : PKey := .str "a"
def one : XJ StateExt.Cmd.XP := .prim (.int 1)

def var : Found := ⟨_, _, _, _, .state (.var EP hD 5 false one eqP σP rfl rfl (by decide))⟩
def setDerived : Found := ⟨_, _, _, _, .state (.setDerived EP hD 5 true one eqP σP (by decide) rfl rfl)⟩
def proxySet : Found := ⟨_, _, _, _, .state (.proxySet EP hD 0 Pkg04State08.Examples.r0 kP one eqP σP rfl rfl rfl (by decide))⟩
def proxyDelete : Found := ⟨_, _, _, _, .state (.proxyDelete EP hD 0 Pkg04State08.Examples.r0 kP eqP σP rfl rfl rfl (by decide))⟩
def eager : Found := ⟨_, _, _, _, .state (.eager EP hE 5 false one eqP σP rfl (by decide) _ (.inr rfl))⟩
def define : Found := ⟨_, _, _, _, .state (.define (E := EP) (h := Pkg04State08.Examples.h) (i := 0) (r := Pkg04State08.Examples.r0)
  kP (d := { value := some one, e := some false }) eqP σP rfl (.inr (.inr (.inl rfl))))⟩
def freeze : Found := ⟨_, _, _, _, .state (.freeze (E := EP) (eq := eqP) (h := Pkg04State08.Examples.h) (σ := σP) (i := 0)
  (r := Pkg04State08.Examples.r0) (k := .str "a") (ks := []) Pkg04State08.Examples.laws Pkg04State08.Examples.inv
  Pkg04State08.Examples.ok rfl Pkg04State08.Examples.uniq0 rfl rfl (fun d hd => by cases hd; rfl))⟩

def aBoolean : DIn StateExt.Cmd.XP := { value := none, e := some true }
/-- `Object.defineProperty(p, 'a', { enumerable: true })`. -/
def defineNoValue : Found := ⟨_, _, _, _, .state (.defineNoValue (E := EP) (h := Pkg04State08.Examples.h) (i := 0) (r := Pkg04State08.Examples.r0)
  kP (d := aBoolean) eqP σP rfl rfl)⟩
/-- `Object.defineProperty(p, 'a', { value: 1 })` in a derived. -/
def proxyDefine : Found := ⟨_, _, _, _, .state (.proxyDefine EP hD 0 Pkg04State08.Examples.r0 kP { value := some one } one eqP σP rfl rfl
  (by decide) rfl rfl (by decide))⟩
/-- `untrack(() => { p.a = 1 })` and `delete p.a` in an eager effect. -/
def eagerProxy : List Found :=
  [⟨_, _, _, _, .state (.eagerProxy EP hE 0 Pkg04State08.Examples.r0 kP eqP σP rfl rfl (by decide) _ (.inl ⟨one, rfl⟩) _ (.inr rfl))⟩,
   ⟨_, _, _, _, .state (.eagerProxy EP hE 0 Pkg04State08.Examples.r0 kP eqP σP rfl rfl (by decide) _ (.inr (.inl rfl)) _ (.inl rfl))⟩]

/-- `Object.setPrototypeOf(p, null)`. -/
def J7 : Pkg04State07.Js StateExt.Cmd.XP :=
  ⟨.bool, .int 0, fun _ => true, id, id, fun _ => "", fun _ => ""⟩
end

section
open Pkg04State05 Pkg04State05.Examples in
/-- `x &&= 1` in a derived, where `x` is `NaN`. -/
def logicShort : Found := ⟨_, _, _, _, .state (.logicShort (E := Pkg04State05.Cmd.E) (C := C) (n := 3) (eq := eq) (x := x)
  (op := .and) (val0 (num 1)) (sl := sl) (s := src x) (h := h) (σ := σ) (by decide +kernel) (by decide +kernel))⟩
end

section
open Pkg04State06 Pkg04State06.Examples Pkg04State06.Cmd in
theorem template_ : Raises "state.unsafe-mutation.template" "state_unsafe_mutation" .thrown
    (ofRes (StateExt.Prg.exec eq σ (evalT Pkg04State05.Cmd.E J false 6 writeVar ρ
      (beginRun (kindIn (runesFlag false (some .runes)) Place.blockExpr.kind) h))).1) := by
  obtain ⟨_, _, _, h1, h2⟩ := reaches_var .block
  exact .state (.template envOwn (p := .blockExpr) (by decide) (by decide) versions h1 h2)

open Pkg04State06 Pkg04State06.Examples Pkg04State06.Cmd in
/-- `{#if (() => { count; count = 5 })()}` -/
def template : Found := ⟨_, _, _, _, template_⟩

open Pkg04State06 Pkg04State06.Examples Pkg04State06.Cmd in
/-- `{(data.a = 5, f())}` -/
def memo : Found := ⟨_, _, _, _, .state (.memo (E := Pkg04State05.Cmd.E) (J := J) (loaded := false) (eq := eq) (c := some .runes)
  (n := 4) envOwn (by decide) rfl versions .here (foreign_prop .derived))⟩

open Pkg04State06 Pkg04State06.Examples Pkg04State06.Cmd in
/-- The same in a derived of a component in runes mode, next to legacy components. -/
def mode : Found := ⟨_, _, _, _, .state (.mode (E := Pkg04State05.Cmd.E) (J := J) (eq := eq) true (h0 := h) (σ := σ) (n := 4)
  (t := writeProp) (ρ := ρ) envOwn versions .here
  (.prop ⟨_, rfl⟩ rfl ⟨_, rfl⟩ ⟨_, rfl, by show (0 : Nat) ≠ 1; decide⟩))⟩
end

/-! ### Stores, rune variables, deriveds and effects -/

/-- `$x` where `x` is a number. -/
def storeShape : Found := ⟨_, _, _, _, .state (.storeShape (cfg := Pkg03Scoping05.Examples.cfg)
  (st := Pkg03Scoping05.Examples.start) (md := .effect) (i := 0) (n := 0) (v := .num 5) rfl (by decide) (by decide)
  (fun o h => by cases h))⟩

/-- `$state` in a module that Svelte does not compile, and after `$state = undefined`. -/
def runeOutside : Found := ⟨_, _, _, _, .state (.runeOutside (V := Nat) (w := []) (x := "$state") (l := [.load true, .assign "$state" none])
  (by decide) rfl (by simp) (.inr rfl))⟩

/-- `const a = $derived(a)`: the read during its first evaluation. -/
def selfReference : List Found :=
  ["derived.self-reference", "reactivity.derived.self-reference"].attach.map fun ⟨q, h⟩ =>
    ⟨_, _, _, _, .state (.selfReference (V := Nat) (X := String) q
      { Pkg05DerivedEffects03.Ex.c with dev := true, referencesSelf := "derived_references_self" } 3
      (stk := [0]) (chk := []) (d := 0) (st := Pkg05DerivedEffects03.Ex.st false false none 0) some rfl (by simpa using h) rfl
      (by simp) (by decide) rfl)⟩

abbrev cS : Pkg05DerivedEffects03.Cfg Nat String := { Pkg05DerivedEffects03.Ex.c with dev := true, referencesSelf := "derived_references_self" }

/-- A derived that has the value 0 and reads itself when `s0` has changed. -/
def selfAgain : List Found :=
  ["derived.self-reference", "reactivity.derived.self-reference"].attach.map fun ⟨q, h⟩ =>
    ⟨_, _, _, _, .state (.selfAgain (V := Nat) (X := String) q cS 3
      (stk := [0]) (chk := []) (d := 0) (st := Pkg05DerivedEffects03.Ex.st false false (some (.ok 0)) 2)
      (st' := Pkg05DerivedEffects03.Ex.st false false (some (.ok 0)) 2) some rfl (by simpa using h) rfl
      (by simp) (by decide) (by simp [Pkg05DerivedEffects03.Ex.st, SvelteReactivity.fset])
      (.inr ⟨⟨[], ⟨.src 0, 0⟩, [], _, rfl, .nil _, .inl ⟨0, rfl, rfl⟩, by decide⟩, rfl⟩))⟩

/-- A teardown function reads a derived that reads itself. -/
def selfTeardown : Found := ⟨_, _, _, _, .state (.selfTeardown (V := Nat) (X := String) cS 3
  (stk := [0]) (chk := []) (d := 0) (st := Pkg05DerivedEffects03.Ex.st true false none 0) some rfl rfl (by simp) (by decide) rfl (.inr (.inl rfl)))⟩

open Pkg05DerivedEffects02 Pkg05DerivedEffects02.Examples in
/-- `s1 = 3` when the evaluation of the derived 7 starts. -/
def derivedWrite : Found := ⟨_, _, _, _, .state (.derivedWrite (N := g.N) (upBelow g 7) (k := 7) (n := (after []).st.nsrc)
  (st := (after []).st) (r := {}) (Pre.start _ (Reachable.inv ⟨_, _, rfl⟩ : WInv g.N (after [])).st (Nat.le_refl _)) (.set 1 (n 3))
  (show 1 < (after []).st.nsrc by decide +kernel))⟩

abbrev cf : Pkg05DerivedEffects04.Cfg Nat := { undef := 0, eqv := fun a b => decide (a = b) }

def orphan : Found := ⟨_, _, _, _, .state (.orphan (cf := cf) (kind := .user) (by decide) false 2 (.ret 0) (Pkg05DerivedEffects04.init cf))⟩
def unowned : Found := ⟨_, _, _, _, .state (.unowned (cf := cf) (kind := .pre) (by decide) { ae := none, ar := none, td := false } 0 2 (.ret 0)
  (Pkg05DerivedEffects04.init cf))⟩
def inTeardown : Found := ⟨_, _, _, _, .state (.inTeardown (cf := cf) (kind := .user) (by decide) 0 none 2 (.ret 0)
  (Pkg05DerivedEffects04.init cf))⟩

open Pkg05DerivedEffects06 Pkg05DerivedEffects06.Examples in
/-- `$effect(() => { count++ })`. -/
def updateDepth : Found := ⟨_, _, _, _, .state (.updateDepth forever none' 4 5 (st := init forever (fun _ => 0))
  (by have h : ∀ j < 5, ¬ settled (at' forever j) ∧ (at' forever (j + 1)).exc = false := by decide +kernel
      exact h)
  (by have h : ¬ settled (at' forever 5) := by decide +kernel
      exact h) (e := 0) (by decide +kernel) (by decide +kernel) (forever_unhandled _ _))⟩

open Pkg05DerivedEffects07 Pkg05DerivedEffects07.Examples in
/-- `$effect.pending()` in an event handler. -/
def pending : Found := ⟨_, _, _, _, .state (.pending (n := 9) (st := steps 9 [.run (.pending fun _ => done)] init) ⟨_, rfl⟩
  (l1 := []) (l2 := []) (l3 := [.leave (.value false), .out none]) (f := .callback) (c := cl) (r := none) (by decide +kernel) .nil rfl rfl)⟩

/-! ### Props and `$inspect` -/

open Pkg06Props07.Examples in
/-- `rest.a = 7`. -/
def restReadonly : Found := ⟨_, _, _, _, .state (.restReadonly (Pkg15Components04.objOf Pkg15Components04.Examples.E Pkg15Components04.Examples.L) res t
  (Pkg15Components04.keyOf "a") (num 7) h0 (fun _ => StateExt.svEq StateExt.Cmd.O) σ1)⟩

open Pkg06Props09 Pkg06Props09.Examples in
def inspectOrphan : Found := ⟨_, _, _, _, .state (.inspectOrphan (U0 dev) rfl Cur.top Pkg06Props08.Examples.Ix s0.free rfl rfl)⟩

/-- The run of a derived whose owner is null, and a teardown function. -/
def inDerived : Pkg06Props09.S StateExt.Cmd.XP :=
  let s := Pkg06Props09.Examples.s0.free
  { s with w := { s.w with h := StateExt.startRun .derived s.w.h } }

open Pkg06Props09 Pkg06Props09.Examples in
def inspectUnowned : Found := ⟨_, _, _, _, .state (.inspectUnowned (U0 dev) rfl Cur.top Pkg06Props08.Examples.Ix inDerived rfl (by simp [inDerived, StateExt.startRun]))⟩
open Pkg06Props09 Pkg06Props09.Examples in
def inspectTeardown : Found := ⟨_, _, _, _, .state (.inspectTeardown (U0 dev) rfl ⟨some 0, true⟩ Pkg06Props08.Examples.Ix s0.free (by simp) rfl)⟩

/-! ### Blocks and batches -/

open Pkg07Reactivity09 Pkg07Reactivity09.Examples in
/-- `{#if (x = 1)}`: the first run of the block effect; and an eager effect, with the write in `untrack`. -/
def setRun : List Found :=
  [⟨_, _, _, _, .state (.setRun (cf := c) (n := 2) (m := 0) (fl := false) (e := s0.ne) (u := false) (i := 0) (v := 1)
      (st := newEff .block bad s0) (st' := beginE s0.ne (newEff .block bad s0)) "reactivity.set.unsafe-mutation.block"
      (.inl ⟨rfl, rfl, rfl⟩) ((Step.one (cf := c) (fl := false) (.newEff _ _)).inv s0_inv) rfl (.inr rfl) (k := thr) .here (by decide) (fun _ => rfl))⟩,
   ⟨_, _, _, _, .state (.setRun (cf := c) (n := 2) (m := 0) (fl := false) (e := s0.ne) (u := true) (i := 0) (v := 1)
      (st := newEff .eager (.write true 0 1 thr) s0) (st' := beginE s0.ne (newEff .eager (.write true 0 1 thr) s0))
      "reactivity.set.unsafe-mutation.eager" (.inr ⟨rfl, rfl⟩) ((Step.one (cf := c) (fl := false) (.newEff _ _)).inv s0_inv) rfl (.inr rfl) (k := thr) .here (by decide)
      (fun _ => rfl))⟩]

open Pkg07Reactivity04 Pkg07Reactivity04.Examples in
theorem depth_ : Raises "batch.depth-exceeded" "effect_update_depth_exceeded" .thrown
    (((runOp (gL 3) 400 (.flush .sync) stL).map (·.2)).bind ofObs) := by
  have hu : every (gL 3) rdB (pendingB (gL 3)) 20 (.flush, startBatch stL) = true := by decide +kernel
  have hr : (goB (gL 3) 200 .flush (startBatch stL)).isSome = true := by decide +kernel
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hr
  have ho : (runOp (gL 3) 400 (.flush .sync) stL).isSome = true := by decide +kernel
  obtain ⟨⟨s', o⟩, hs'⟩ := Option.isSome_iff_exists.1 ho
  rw [hs']
  exact .state (.depth (w := .sync) _ (.inl rfl) (acyclic _ _ _ _ _) (after_idle _) (by decide +kernel)
    (returns_of (run_goB _ hs)) (unsettled_of hu) 400 hs')

open Pkg07Reactivity04 Pkg07Reactivity04.Examples in
theorem depthMicro_ : Raises "reactivity.inv.termination" "effect_update_depth_exceeded" .reported
    (((runOp (gL 3) 400 (.flush .micro) stL).map (·.2)).bind ofObs) := by
  have hu : every (gL 3) rdB (pendingB (gL 3)) 20 (.flush, startBatch stL) = true := by decide +kernel
  have hr : (goB (gL 3) 200 .flush (startBatch stL)).isSome = true := by decide +kernel
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hr
  have ho : (runOp (gL 3) 400 (.flush .micro) stL).isSome = true := by decide +kernel
  obtain ⟨⟨s', o⟩, hs'⟩ := Option.isSome_iff_exists.1 ho
  rw [hs']
  exact .state (.depth (w := .micro) _ (.inr (.inl rfl)) (acyclic _ _ _ _ _) (after_idle _) (by decide +kernel)
    (returns_of (run_goB _ hs)) (unsettled_of hu) 400 hs')

/-- Two operations that perform the flush, and the two requirements that name the error. -/
def depth : List Found :=
  [⟨_, _, _, _, depth_⟩, ⟨_, _, _, _, depthMicro_⟩]

open Pkg07Reactivity04 Pkg07Reactivity04.Examples in
/-- The start of a round between the limits, with six boundaries whose content never settles. -/
def between : Option (T Int Nat × BS Int Nat Unit) :=
  find (gL 3) rdB (fun c => (c.1 matches .flush) && 3 < c.2.m.count) 20 (.flush, startBatch stM)

open Pkg06Props08 Pkg06Props08.Examples in
theorem inspectUnsafe_ : Raises "inspect.unsafe-mutation" "state_unsafe_mutation" .thrown
    ((inspRun Cw 0 I true (w0.enter .eager) w0.σ).exc.bind ofSt) := by
  obtain ⟨p, hp⟩ := completes_of (C := Cw) (I := I) (h := w0.enter .eager) (σ := w0.σ) (by decide +kernel)
  have hf : p.f = 2 := by
    have h1 := hp.expr.1
    have h2 := hp.fn
    have : ((StateExt.untrack (Cw.E.fns I.inspector .undef []) p.h2).exec (eqs Cw.E) p.σ2).1 =
      .ok (.ext 2) { p.h2 with untrack := p.h2.untrack } := rfl
    rw [this] at h1
    injection h1 with h1 _
    rw [← h1] at h2
    exact (Option.some.inj h2).symm
  have q : Performs (eqs Cw.E) (setX 5) { p.h3 with untrack := true } p.σ3
      (StateExt.untrack (Cw.E.fns p.f .undef (typeOf I true :: p.cs))) p.h3 p.σ3 := by
    rw [hf]
    exact .untracked _ _ _ (.first _ _ _ _ .here)
  exact .state (.inspectUnsafe Cw keepsW 0 I (StateExt.Keeps.pure _) true w0 p hp (.var 2 false _ (by decide)) q)
/-- `$inspect((x = 5))`. -/
def inspectThunk : Found := ⟨_, _, _, _, .state (.inspectThunk Pkg06Props08.Examples.C
  { Pkg06Props08.Examples.I with thunk := StateExt.M.bind (Pkg06Props08.Examples.setX 5) fun _ => StateExt.M.pure [] }
  Pkg06Props08.Examples.w0 (.var 2 false _ (by decide)) (.first _ _ _ _ .here))⟩

/-- `$inspect(o).with((x = 5, cb))`. -/
def Ie : StateExt.Inspect StateExt.Cmd.XP := { Pkg06Props08.Examples.I with inspector := 2 }

open Pkg06Props08 Pkg06Props08.Examples in
theorem inspectExpression_ : Raises "inspect.unsafe-mutation" "state_unsafe_mutation" .thrown
    ((inspRun Cw 0 Ie true (w0.enter .eager) w0.σ).exc.bind ofSt) := by
  have hs : (match ((snapC Cw [.prx 0] (w0.enter .eager)).exec (eqs Cw.E) w0.σ).1 with | .ok _ _ => true | .err _ _ => false) = true := by
    decide +kernel
  obtain ⟨cs, h2, hs⟩ : ∃ cs h2, ((snapC Cw [.prx 0] (w0.enter .eager)).exec (eqs Cw.E) w0.σ).1 = .ok cs h2 := by
    revert hs
    cases ((snapC Cw [.prx 0] (w0.enter .eager)).exec (eqs Cw.E) w0.σ).1 with
    | ok a b => exact fun _ => ⟨a, b, rfl⟩
    | err a b => intro h; cases h
  exact .state (.inspectExpression Cw keepsW 0 Ie rfl (StateExt.Keeps.pure _) true w0 (vals := [.prx 0]) (h1 := w0.enter .eager) rfl hs
    (.var 2 false _ (by decide)) (.untracked _ _ _ (.first (setX 5) _ _ _ .here)))

def inspectExpression : Found := ⟨_, _, _, _, inspectExpression_⟩

/-- `$inspect(o).with(() => { x = 5 })` -/
def inspectUnsafe : Found := ⟨_, _, _, _, inspectUnsafe_⟩

/-- `Object.setPrototypeOf(p, null)` for the state proxy `p`. -/
def prototype : Found := ⟨_, _, _, _, .state (.prototype (K := fun _ => { }) J7 false (o := .prx 0) (i := 0) (v := .prim (.int 0))
  Pkg04State08.Examples.h eqP σP rfl (.inr rfl))⟩

open Pkg05DerivedEffects02 Pkg06Props04 Pkg06Props04.Cmd Pkg06Props04.Examples in
theorem bindUndefined_ : Raises "bindable.bind-undefined" "props_invalid_value" .thrown
    (ofOut (initProp g.N (Pkg05DerivedEffects02.upd g) .effect u Rb' false (after [setOp 2 .undef]).st {}).out) := by
  have h : (match (exec g.N (Pkg05DerivedEffects02.upd g) .effect (fallbackRead Rb')
      (exec g.N (Pkg05DerivedEffects02.upd g) .effect (Rb'.get u) (makeD Rb'.fd (after [setOp 2 .undef]).st) {}).st
      (exec g.N (Pkg05DerivedEffects02.upd g) .effect (Rb'.get u) (makeD Rb'.fd (after [setOp 2 .undef]).st) {}).run).res with
    | .ok _ => true | _ => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    exact .state (.bindUndefined false (x := x) (hb := rfl) (hv := rfl) (hf := rfl) (hx := hx))
  · cases h
/-- `<Child bind:c={x} />` with `let { c = $bindable({ ... }) } = $props()`, where `x` is `undefined`. -/
def bindUndefined : Found := ⟨_, _, _, _, bindUndefined_⟩

open Pkg04State10 Pkg04State10.Examples in
theorem mem_ : st.src.val StateExt.cell = .mem h := by
  have hb : (match st.src.val StateExt.cell with | .mem _ => true | _ => false) = true := by decide +kernel
  split at hb
  · rename_i h' he; exact hmem ⟨h', he⟩
  · cases hb

open Pkg04State10 Pkg04State10.Examples in
theorem lit_ (eq) (n : Nat) (fr) (h : StateExt.H Pkg04State05.Cmd.PV) (σ) :
    Runs Pkg04State05.Cmd.E C eq n fr (lit 1) h σ (num 1) h [] σ := rfl

open Pkg04State10 Pkg04State10.Examples in
theorem gvar_ (eq) (n : Nat) (fr) (h : StateExt.H Pkg04State05.Cmd.PV) (σ) {v}
    (hv : (match recAt h C.envAt with | some ⟨.env, _, els⟩ => (StateExt.propOf els (.idx 0)).getD .undef | _ => .undef) = v) :
    Runs Pkg04State05.Cmd.E C eq n fr (.gvar 0) h σ v h [] σ := by
  subst hv
  obtain ⟨v, e⟩ : ∃ v, getG C 0 h = .ret (.ok v h) ∧ v = (match recAt h C.envAt with
    | some ⟨.env, _, els⟩ => (StateExt.propOf els (.idx 0)).getD .undef | _ => .undef) := ⟨_, rfl, by split <;> simp_all⟩
  rw [← e.2]
  show StateExt.Prg.exec eq σ (getG C 0 h) = _
  rw [e.1]; rfl

open Pkg04State10 Pkg04State10.Examples in
/-- `x.count = 1` in a derived, where `count` is a state field of `x`. -/
def field : Found := ⟨_, _, _, _, .state (.field (E := Pkg04State05.Cmd.E) (C := C) (eq := g.srcEquals) (n := 9) (fr := ⟨.undef, .undef⟩)
  (o := .gvar 0) (e := lit 1) (h := StateExt.endRun h) (σ := st.src.val) (a := x) (d := 0) (s := slot x 0) (r := .pub count)
  envObj noHide ((freach_mem module reach mem_).endRun) (by decide +kernel) (gvar_ _ _ _ _ _ (by decide +kernel)) (fieldB_sound (by decide +kernel)) (lit_ _ _ _ _ _))⟩

open Pkg07Reactivity04 Pkg07Reactivity04.Examples in
/-- The conditions of batch.depth-exceeded-boundary for a configuration and a boundary. -/
def betweenB (c : T Int Nat × BS Int Nat Unit) (b : Nat) : Bool :=
  (c.1 matches .flush) && (gL 3).limit < c.2.m.count && !((gL 3).hard < c.2.m.count) &&
    (match c.2.m.sched.getLast? with
      | some e => !c.2.m.dead e && near (gL 3) c.2 100 (some e) == some b
      | none => false) && ranB c.2.m b

open Pkg07Reactivity04 Pkg07Reactivity04.Examples in
/-- The error that the boundary `b` gets in the rest of the flush. -/
def passed (c : T Int Nat × BS Int Nat Unit) (b : Nat) : Option String :=
  (goB (gL 3) 200 .flush c.2).bind fun s => s.log[c.2.log.length + 2]?.bind (ofPass b)

open Pkg07Reactivity04 Pkg07Reactivity04.Examples in
theorem idleM : Idle (gL 3) stM := after_idle _

open Pkg07Reactivity04 Pkg07Reactivity04.Examples in
theorem depthBoundary_ : Raises "batch.depth-exceeded-boundary" "effect_update_depth_exceeded" .reported
    (between.bind fun c => ((List.range 40).find? (betweenB c)).bind (passed c)) := by
  have h : (between.any fun c => ((List.range 40).find? (betweenB c)).any fun _ => (goB (gL 3) 200 .flush c.2).isSome) = true := by
    decide +kernel
  cases hc : between with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    obtain ⟨hp, -⟩ := find_path (A := Rounds) (fun x y h => (rdB_iff x y).1 h) _ hc
    simp only [Option.any_some] at h
    cases hb : (List.range 40).find? (betweenB c) with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
      have hB := List.find?_some hb
      simp only [betweenB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hB
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hB
      cases hl : c.2.m.sched.getLast? with
      | none => rw [hl] at h4; cases h4
      | some e =>
        rw [hl] at h4
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h4
        have hne : c.2.m.sched ≠ [] := by intro h0; rw [h0] at hl; cases hl
        have he : c.2.m.sched.getLast hne = e := by rw [List.getLast?_eq_some_getLast hne] at hl; exact Option.some.inj hl
        have hbs : Bs (gL 3) c.2 := (path_pre (gL 3) (J := fun t st => Bs (gL 3) st ∧ Pre t st) (K := Post (gL 3))
          (step_ok (acyclic _ _ _ _ _)) hp ⟨start_bs idleM.bs .micro, trivial⟩).1
        have hr := RaisesA.depthBoundary (q := _) (.inl rfl) (g := gL 3) (st := c.2) (s := s) (acyclic _ _ _ _ _) hbs hne h2 h3 (b := b) (by rw [he]; exact h4.1)
          (by rw [he]; exact near_nearest _ h4.2) h5 200 hs
        have e : (Option.some c).bind (fun c => ((List.range 40).find? (betweenB c)).bind (passed c)) =
            s.log[c.2.log.length + 2]?.bind (ofPass b) := by
          rw [Option.bind_some, hb, Option.bind_some, passed, hs, Option.bind_some]
        rw [e]; exact .state hr

/-- Six boundaries whose content never settles: the error of a round above the limit. -/
def depthBoundary : Found := ⟨_, _, _, _, depthBoundary_⟩

end FoundA

open FoundA in
/-- One operation for each requirement of Clauses 3 to 7. -/
def foundA : List Found :=
  [storeShape, runeOutside, logicShort, field, template, memo, mode, eager, define, defineNoValue, prototype, freeze] ++ eagerProxy ++ selfReference ++ selfAgain ++
  [selfTeardown, var, setDerived, proxySet, proxyDelete, proxyDefine, derivedWrite, orphan, unowned, inTeardown, updateDepth, pending, restReadonly,
    bindUndefined, inspectUnsafe, inspectThunk, inspectExpression, inspectOrphan, inspectUnowned, inspectTeardown] ++ setRun ++ depth ++ [depthBoundary]

end SvelteStatic.Pkg00Front17
