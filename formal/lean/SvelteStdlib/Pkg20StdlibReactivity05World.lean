/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-05: programs over one `SvelteDate`
  (sec-sveltedate): the constructor with its arguments, reactions (effects, and deriveds read by an
  effect) that call reading methods or convert the date to a primitive, calls outside every reaction,
  writing methods with their results, the destruction of reactions, and flushes. The command
  `date-world` of `svelte-model` runs `runW`.

  JavaScript enters as the parameter `Host` (sec-annex-d-core-javascript): the time value of
  `new Date(...values)`, the results of the methods of `Date.prototype`, and IsStrictlyEqual.

  `Rule.written` is the earlier algorithm of step 5 of sec-sveltedate-reading, which the reference still
  has: the derived of a reading method was created with ActiveReaction set to that of the construction;
  CreateDerived (sec-createderived) also recorded ActiveEffect as [[Owner]] and appended the derived to
  the owned sources of the running reaction when ActiveReaction was a derived. It contradicts
  lib.reactivity.date.shared (`written_destroyed` and `written_created_in_derived` of
  Pkg20StdlibReactivity05Proofs.lean). `Rule.fixed` is the algorithm of sec-sveltedate-reading: the
  derived has no [[Owner]], and it is an owned source only of the creation run of the date, as the
  sources of CreateInstanceSource are (sec-createinstancesource). The reactions of this model are not
  the creation run: the constructor has returned and the run that called it, if any, has ended.
  Reading methods return a value: `toISOString` of an invalid date, which throws, is not modelled.
  Under `Rule.written`, the result of a method is that of the host also when a method that it calls
  goes inert.
-/
import SvelteStdlib.Pkg20StdlibReactivity05

namespace SvelteStdlib
namespace Pkg20StdlibReactivity05

open SDate

/-- The host's `Date` (ECMA-262 Date objects), extending the oracle of `SDate`: `resA m a t` is the
    result of the method `m` called with the arguments `a`; `inner m t` lists the methods without
    arguments that the built-in method `m` calls on its `this` value when the time value is `t`
    (`Date.prototype.toJSON` calls `valueOf` and `toISOString`), which are those of
    `SvelteDate.prototype`; `dateOf` gives the time value of
    `new Date(...values)`, or the exception (sec-sveltedate-constructor step 2); `setter n as t` calls
    the writing method `n` on a date with time value `t` and gives the new [[DateValue]] and the return
    value, or the exception (sec-sveltedate-writing step 4); `typeError` is a TypeError exception;
    `mStr`, `mVal`, `mTime` are the names `toString`, `valueOf`, `getTime`; `isObj` tells whether a
    result is an Object, and `noPrim` is the TypeError of OrdinaryToPrimitive as a result. -/
structure Host (T R M A N X : Type) extends Oracle T R M where
  resA : M → A → T → R
  inner : M → T → List M
  dateOf : List A → Except X T
  setter : N → List A → T → Except X (T × R)
  typeError : X
  mStr : M
  mVal : M
  mTime : M
  isObj : R → Bool
  noPrim : R

/-- How the derived of a reading method is created (module comment). -/
inductive Rule where
  | written
  | fixed
deriving DecidableEq, Repr

/-- The kind of a reaction (sec-reactivity-reactions): an effect or a derived. -/
inductive Kind where
  | eff
  | der
deriving DecidableEq, Repr

/-- The hint of ToPrimitive (ECMA-262 ToPrimitive): `number` for unary `+`, `string` for a template
    literal, `default` for `date + ''` (lib.reactivity.date.coercion). -/
inductive Hint where
  | string
  | number
  | default
deriving DecidableEq, Repr

/-- A read of the date by user code: a reading method without arguments, one with arguments
    (sec-sveltedate-reading), or a conversion to a primitive (lib.reactivity.date.coercion). -/
inductive Rd (M A : Type) where
  | meth (m : M)
  | args (m : M) (a : A)
  | coerce (h : Hint)
deriving DecidableEq, Repr

/-- The state of the agent at a call (sec-reactivity-agent-state): ActiveEffect (the number of the
    effect of a reaction of the program; a derived runs with its owner as ActiveEffect,
    sec-executederived step 4) and ActiveReaction, or null. -/
structure Agent where
  ae : Option Nat
  ar : Option Kind

/-- A `SvelteDate` (sec-sveltedate): `base` holds [[DateValue]], [[TimeSource]] and
    [[MethodDeriveds]]; `owner m` is the [[Owner]] of the derived of `m`; `cre` is the kind of
    the active reaction of the construction, or none; `gone` lists the effects that were destroyed; `inert` tells
    whether a `derived_inert` warning was emitted (sec-executederived step 2.a). `past` is a record of the
    writes and evaluating calls so far, which no operation reads. -/
structure DSt (T R M : Type) where
  base : St T R M
  owner : M → Option Nat
  cre : Option Kind
  gone : List Nat
  inert : Bool
  past : List (Op T M)

/-- What a read of a reaction recorded (sec-adddependency): the read, its dependency with the version
    it saw, its result, and the length of `past` right after it. -/
structure Rec (R M A : Type) where
  rd : Rd M A
  dep : DDep M
  val : R
  pre : Nat

/-- The result of a read: the date after it, the value, the dependencies recorded, and the methods
    whose deriveds are owned sources of the current run (sec-reactivity-owned-sources). -/
structure RdOut (T R M A : Type) where
  st : DSt T R M
  val : R
  recs : List (Rec R M A)
  own : List M

variable {T R M A N X : Type} [DecidableEq M]

/-- `new SvelteDate(...values)` or, if `nt` is false, `SvelteDate(...values)`
    (sec-sveltedate-constructor), called while the reaction `cre` is active. -/
def construct (H : Host T R M A N X) (nt : Bool) (args : List A) (cre : Option Kind) : Except X (DSt T R M) :=
  if nt = false then .error H.typeError
  else match H.dateOf args with
    | .error x => .error x
    | .ok t => .ok { base := create t, owner := fun _ => none, cre, gone := [], inert := false, past := [] }

/-- Whether ExecuteDerived does not evaluate the derived of `m` because its owner was destroyed
    (sec-executederived step 2). -/
def frozen (σ : DSt T R M) (m : M) : Bool :=
  match σ.owner m with
  | some e => σ.gone.contains e
  | none => false

/-- Steps 5 and 6 of a reading method called without arguments (sec-sveltedate-reading), without the
    calls that the built-in method makes: the state after the call, and the derived. The first call creates the derived, whose [[Owner]] is given by
    the rule; a derived whose owner was destroyed keeps its value. -/
def callFlat (H : Host T R M A N X) (ru : Rule) (σ : DSt T R M) (a : Agent) (m : M) : DSt T R M × DCell R :=
  match σ.base.ders m with
  | none =>
    let r := refresh H.toOracle σ.base m
    ({ σ with base := r.1, past := σ.past ++ [.read m],
              owner := fun m' => if m' = m then (if ru = .written then a.ae else none) else σ.owner m' }, r.2)
  | some c =>
    if frozen σ m then ({ σ with inert := σ.inert || c.seen ≠ σ.base.tver }, c)
    else
      let r := refresh H.toOracle σ.base m
      ({ σ with base := r.1, past := σ.past ++ [.read m] }, r.2)

/-- The methods that the built-in method `m` calls on the date when a call of `m` evaluates its derived
    (step 5.a.ii of sec-sveltedate-reading); none if it does not evaluate it. -/
def innerCalls (H : Host T R M A N X) (σ : DSt T R M) (m : M) : List M :=
  match σ.base.ders m with
  | none => H.inner m σ.base.time
  | some c => if frozen σ m || c.seen = σ.base.tver then [] else H.inner m σ.base.time

/-- Steps 5 and 6 of a reading method called without arguments (sec-sveltedate-reading): the state after
    the call, and the derived. The calls that the built-in method makes during the evaluation are calls
    of the reading methods of the date, with the owner of the derived as ActiveEffect
    (sec-executederived step 4). -/
def callNo (H : Host T R M A N X) (ru : Rule) (σ : DSt T R M) (a : Agent) (m : M) : DSt T R M × DCell R :=
  let e : Agent := match σ.base.ders m with
    | none => ⟨if ru = .written then a.ae else none, some .der⟩
    | some _ => ⟨σ.owner m, some .der⟩
  callFlat H ru ((innerCalls H σ m).foldl (fun s k => (callFlat H ru s e k).1) σ) a m

/-- Whether a call of `m` makes its derived an owned source of the current run (sec-createderived
    step 3 with the active reaction of the construction, under `Rule.written`; module comment). -/
def ownsIt (ru : Rule) (σ : DSt T R M) (m : M) : Bool :=
  ru = .written && σ.cre = some .der && (σ.base.ders m).isNone

/-- A reading method without arguments called on behalf of the read `rd`: Get of the derived records a
    dependency if a reaction is active and the derived is not an owned source of its run (sec-get). -/
def readM (H : Host T R M A N X) (ru : Rule) (σ : DSt T R M) (a : Agent) (own : List M) (rd : Rd M A) (m : M) :
    RdOut T R M A :=
  let r := callNo H ru σ a m
  let own' := if ownsIt ru σ m then m :: own else own
  { st := r.1, val := r.2.val, own := own',
    recs := if a.ar.isSome && !own'.contains m then [⟨rd, .der m r.2.ver, r.2.val, r.1.past.length⟩] else [] }

/-- The method names of OrdinaryToPrimitive in order (ECMA-262 `Date.prototype[@@toPrimitive]`: the hint
    `default` is `string`; OrdinaryToPrimitive step 1). -/
def order (H : Host T R M A N X) : Hint → M × M
  | .number => (H.mVal, H.mStr)
  | _ => (H.mStr, H.mVal)

/-- A read (sec-sveltedate-reading). With arguments: Get of [[TimeSource]], then the host's method (step
    4). A conversion calls the methods of OrdinaryToPrimitive until one returns no Object. -/
def doRead (H : Host T R M A N X) (ru : Rule) (σ : DSt T R M) (a : Agent) (own : List M) : Rd M A → RdOut T R M A
  | .meth m => readM H ru σ a own (.meth m) m
  | .args m x =>
    { st := σ, val := H.resA m x σ.base.time, own,
      recs := if a.ar.isSome then [⟨.args m x, .time σ.base.tver, H.resA m x σ.base.time, σ.past.length⟩] else [] }
  | .coerce h =>
    let r1 := readM H ru σ a own (.coerce h) (order H h).1
    if H.isObj r1.val then
      let r2 := readM H ru r1.st a r1.own (.coerce h) (order H h).2
      { r2 with recs := r1.recs ++ r2.recs, val := if H.isObj r2.val then H.noPrim else r2.val }
    else r1

/-- The reads of one run of a reaction, in order (sec-updatereaction): the state, the results and the
    recorded dependencies. -/
def doReads (H : Host T R M A N X) (ru : Rule) (a : Agent) :
    DSt T R M → List M → List (Rd M A) → DSt T R M × List R × List (Rec R M A)
  | σ, _, [] => (σ, [], [])
  | σ, own, rd :: rds =>
    let r := doRead H ru σ a own rd
    let q := doReads H ru a r.st r.own rds
    (q.1, r.val :: q.2.1, r.recs ++ q.2.2)

/-- IsDirty of a reaction (sec-isdirty): the recorded dependencies in order, each method derived
    brought up to date first, until one has another version. -/
def isDirty (H : Host T R M A N X) (ru : Rule) : DSt T R M → List (Rec R M A) → Bool × DSt T R M
  | σ, [] => (false, σ)
  | σ, r :: rs =>
    match r.dep with
    | .time n => if σ.base.tver ≠ n then (true, σ) else isDirty H ru σ rs
    | .der m n =>
      let g := callNo H ru σ ⟨none, none⟩ m
      if g.2.ver ≠ n then (true, g.1) else isDirty H ru g.1 rs

/-- A reaction of the program: an effect in a root of its own (`eff`) or a derived created in such a
    root and read by an effect there (`der`); its reads; whether it was not destroyed; whether it ran;
    and what its last run recorded. A run returns a new object, so an effect that reads the derived
    runs again whenever the derived does (sec-setderivedvalue). -/
structure Rx (R M A : Type) where
  kind : Kind
  reads : List (Rd M A)
  live : Bool
  ran : Bool
  recs : List (Rec R M A)

/-- One reaction in a flush (sec-flush, sec-runeffect): it runs if it is live and has not run yet or is
    dirty. Gives the results of the run, if any. -/
def flushOne (H : Host T R M A N X) (ru : Rule) (σ : DSt T R M) (i : Nat) (ρ : Rx R M A) :
    DSt T R M × Rx R M A × Option (List R) :=
  if ρ.live then
    let d := if ρ.ran then isDirty H ru σ ρ.recs else (true, σ)
    if d.1 then
      let q := doReads H ru ⟨some i, some ρ.kind⟩ d.2 [] ρ.reads
      (q.1, { ρ with ran := true, recs := q.2.2 }, some q.2.1)
    else (d.2, ρ, none)
  else (σ, ρ, none)

/-- The reactions of a flush in order (sec-flush), from number `i` on: the date, the reactions and the
    result of `flushOne` for each. -/
def flushAll (H : Host T R M A N X) (ru : Rule) :
    DSt T R M → Nat → List (Rx R M A) → DSt T R M × List (Rx R M A) × List (Option (List R))
  | σ, _, [] => (σ, [], [])
  | σ, i, ρ :: ρs =>
    let r := flushOne H ru σ i ρ
    let q := flushAll H ru r.1 (i + 1) ρs
    (q.1, r.2.1 :: q.2.1, r.2.2 :: q.2.2)

/-- An observation: the runs of a flush (for each reaction, the results of its run, if it ran), the
    result of a call outside every reaction, the return value of a writing method, or its exception. -/
inductive Ev (R X : Type) where
  | flush (runs : List (Option (List R)))
  | call (v : R)
  | ret (v : R)
  | throws (x : X)
deriving DecidableEq, Repr

/-- A program state: the date, the reactions in order of creation, and the observations. -/
structure W (T R M A X : Type) where
  d : DSt T R M
  rxs : List (Rx R M A)
  log : List (Ev R X)

/-- An operation of the program: a writing method called with arguments, a read outside every reaction,
    the creation of a reaction (which first runs in the next flush), its destruction, and a flush. -/
inductive WOp (M A N : Type) where
  | set (n : N) (as : List A)
  | call (rd : Rd M A)
  | start (k : Kind) (reads : List (Rd M A))
  | destroy (i : Nat)
  | flush

/-- A writing method (sec-sveltedate-writing): step 4 may throw, and then the date is unchanged;
    otherwise step 5 is `SDate.write`, and step 6 returns the result of the host's method. CheckMutation
    (step 3) does not throw outside every reaction. -/
def setW (H : Host T R M A N X) (σ : DSt T R M) (n : N) (as : List A) : Except X (DSt T R M × R) :=
  match H.setter n as σ.base.time with
  | .error x => .error x
  | .ok (t', r) => .ok ({ σ with base := write H.toOracle σ.base t', past := σ.past ++ [.write t'] }, r)

/-- One operation. -/
def stepW (H : Host T R M A N X) (ru : Rule) (w : W T R M A X) : WOp M A N → W T R M A X
  | .set n as =>
    match setW H w.d n as with
    | .error x => { w with log := w.log ++ [.throws x] }
    | .ok (d, r) => { w with d, log := w.log ++ [.ret r] }
  | .call rd =>
    let r := doRead H ru w.d ⟨none, none⟩ [] rd
    { w with d := r.st, log := w.log ++ [.call r.val] }
  | .start k reads => { w with rxs := w.rxs ++ [⟨k, reads, true, false, []⟩] }
  | .destroy i =>
    { w with d := { w.d with gone := i :: w.d.gone },
             rxs := w.rxs.mapIdx fun j ρ => if j = i then { ρ with live := false } else ρ }
  | .flush =>
    let q := flushAll H ru w.d 0 w.rxs
    { d := q.1, rxs := q.2.1, log := w.log ++ [.flush q.2.2] }

/-- A program over a date (`stepW` for each operation). -/
def runW (H : Host T R M A N X) (ru : Rule) (w : W T R M A X) (ops : List (WOp M A N)) : W T R M A X :=
  ops.foldl (stepW H ru) w

/-- The program state right after the constructor. -/
def startW (σ : DSt T R M) : W T R M A X := ⟨σ, [], []⟩

/-- The method that a read without arguments depends on: the method itself, or the first method of
    OrdinaryToPrimitive (lib.reactivity.date.coercion); none for a read with arguments. -/
def target (H : Host T R M A N X) : Rd M A → Option M
  | .meth m => some m
  | .args _ _ => none
  | .coerce h => some (order H h).1

/-- The result of the same read of a plain `Date` with time value `t` (ECMA-262), when `toString` and
    `valueOf` return no Object. -/
def hostRes (H : Host T R M A N X) (t : T) : Rd M A → R
  | .meth m => H.res m t
  | .args m a => H.resA m a t
  | .coerce h => H.res (order H h).1 t

end Pkg20StdlibReactivity05
end SvelteStdlib
