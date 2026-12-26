/-
  Annex D.1, package 14-element-directives-06: DeepReadState and DeepRead (sec-deepreadstate,
  sec-deepread) as programs over the memory of state proxies of `StateExtCore.lean`, and operations
  on that memory as code of a page.

  The values of the page are the values of the sources of that memory (`SV P`), and the memory is the
  value of source 0, the memory cell. `op m k` runs the operation `m` (a read or a write of state
  proxies) and continues with its result: it looks at the memory cell without tracking, performs
  the Gets, looks and Sets of `m` on the sources of the page, and writes the memory back.

  Clause references: sec-deepreadstate, sec-deepread, sec-state-proxies, sec-get, sec-updatereaction.
-/
import SvelteReactivity.Pkg14ElementDirectives06Attach
import SvelteReactivity.StateIntQuiet

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P] {X R : Type}

/-! ### Operations on the memory of state proxies as code -/

/-- The memory in which code of the page operates: a new run of an effect (steps 2 and 3 of
  sec-updatereaction), or, outside effects, no reaction. -/
def enter (rx : Bool) (hp : H P) : H P := if rx then startRun .effect hp else endRun hp

/-- A program over the sources as code: each Get is a Get of the page, each look is a Get inside
  `untrack`, each Set is a Set. At the end the memory is written back to the memory cell; the
  exceptions of the runtime are exceptions of the page by `ex`. -/
def lift (ex : Err → X) {α : Type} (k : α → Code (SV P) X) : Prg (SV P) (Res P α) → Code (SV P) X
  | .ret (.ok a hp) => .set cell (.mem (endRun hp)) (k a)
  | .ret (.err e hp) => .set cell (.mem (endRun hp)) (.throw (ex e))
  | .get s f => .get (.src s) (fun r => lift ex k (f (match r with | .ok v => v | .error _ => default)))
  | .peek s f => .peek (.src s) (fun r => lift ex k (f (match r with | .ok v => v | .error _ => default)))
  | .set s v p => .set s v (lift ex k p)

/-- An empty memory, for a page whose memory cell holds none. -/
def noMem : H P := ⟨[], [], 1, none, 0, false, [], [], [], []⟩

/-- The memory that a value of the memory cell is. -/
def memOf : SV P → H P
  | .mem hp => hp
  | _ => noMem

/-- An operation as code: `rx` tells whether an effect runs it. -/
def op (ex : Err → X) (rx : Bool) {α : Type} (m : M P α) (k : α → Code (SV P) X) : Code (SV P) X :=
  .peek (.src cell) (fun r => lift ex k (m (enter rx (match r with | .ok v => memOf v | .error _ => noMem))))

/-! ### DeepReadState -/

/-- What DeepRead asks of ECMAScript about the objects outside the runtime, besides `TOracle`:
  * `callable a`: IsCallable(a);
  * `inhKeys a`: the enumerable String keys that a `for-in` statement over `a` finds on its prototype
    chain, after the own ones;
  * `getTime a`: the function `a.getTime`, for a Date whose method is a user function that reads
    state (`SvelteDate`, sec-svelte-reactivity); a Date of ECMAScript reads none;
  * `getters a`: the getters of the own accessor properties of the prototype of `a`, if it is not one of
    the prototypes that step 5 of sec-deepread excludes. -/
structure DOracle where
  callable : Nat → Bool
  inhKeys : Nat → List PKey
  getTime : Nat → Option Nat
  getters : Nat → List Nat

variable (E : Env P) (D : DOracle)

/-- Whether step 1 of sec-deepread applies: the value is not an Object, is callable or is an
  EventTarget. -/
def skips (hp : H P) (v : XJ P) : Bool :=
  match v with
  | .undef => true
  | .prim _ => true
  | .ext a => D.callable a || decide (kindOf E hp.objs v = some .eventTarget)
  | _ => false

/-- Completion(m) (step 4 of sec-deepread): an exception is caught. -/
def tryM {α : Type} (m : M P α) : M P (Option α) := fun hp =>
  (m hp).bind (fun r => match r with
    | .ok a hp' => .ret (.ok (some a) hp')
    | .err _ hp' => .ret (.ok none hp'))

/-- The String keys that a `for-in` statement enumerates, in order: the own enumerable ones (for a state
  proxy, by its internal methods), then those of the prototype chain. -/
def forIn (v : XJ P) : M P (List PKey) :=
  M.bind (vKeys E v) (fun ks => M.pure (ks ++ match v with | .ext a => D.inhKeys a | _ => []))

/-- Step 4 of sec-deepread, for the keys of a list; `rec` is DeepRead. The result is `visited`. -/
def readKeys (rec : XJ P → List (XJ P) → M P (List (XJ P))) (v : XJ P) : List PKey → List (XJ P) → M P (List (XJ P))
  | [], vis => M.pure vis
  | k :: ks, vis =>
    M.bind (tryM (vGet E v k)) (fun r =>
      M.bind (match r with | some x => rec x vis | none => M.pure vis) (fun vis' => readKeys rec v ks vis'))

/-- Calls functions with `v` as this value, ignoring exceptions (step 5 of sec-deepread). -/
def callAll (v : XJ P) : List Nat → M P Unit
  | [] => M.pure ()
  | f :: fs => M.bind (tryM (E.fns f v [])) (fun _ => callAll v fs)

/-- The functions that step 3 of sec-deepread calls. -/
def timeFns : XJ P → List Nat
  | .ext a => (D.getTime a).toList
  | _ => []

/-- The functions that step 5 of sec-deepread calls. The prototypes of state proxies, and of the objects
  that the runtime creates, are excluded ones. -/
def protoFns : XJ P → List Nat
  | .ext a => D.getters a
  | _ => []

/-- DeepRead(value, visited) (sec-deepread), to the depth `n`; the result is `visited`. A deeper
  structure throws the RangeError of a call stack that is too deep. Simplification: an exception of a
  nested deep read ends the whole deep read, where step 4 of sec-deepread ignores it; the theorems are
  about a deep read that completes, for which the two are the same. -/
def deepRead : Nat → XJ P → List (XJ P) → M P (List (XJ P))
  | 0, v, vis => fun hp => if skips E D hp v || decide (v ∈ vis) then M.pure vis hp else M.throw .rangeError hp
  | n + 1, v, vis => fun hp =>
    if skips E D hp v || decide (v ∈ vis) then M.pure vis hp else
      M.bind (callAll E v (timeFns D v)) (fun _ =>
        M.bind (forIn E D v) (fun ks =>
          M.bind (readKeys E (deepRead n) v ks (vis ++ [v])) (fun vis' =>
            M.bind (callAll E v (protoFns D v)) (fun _ => M.pure vis')))) hp

/-- Step 3 of sec-deepreadstate, for the keys of a list: each value is read, and read deeply if it is a
  state proxy. The result is the values visited (instrumentation). -/
def readTop (n : Nat) (v : XJ P) : List PKey → List (XJ P) → M P (List (XJ P))
  | [], all => M.pure all
  | k :: ks, all =>
    M.bind (vGet E v k) (fun x =>
      M.bind (if isStateProxy E x then deepRead E D n x [] else M.pure []) (fun vis => readTop n v ks (all ++ vis)))

/-- DeepReadState(value) (sec-deepreadstate). The result is the values visited (instrumentation). -/
def deepReadState (n : Nat) (v : XJ P) : M P (List (XJ P)) := fun hp =>
  if skips E D hp v then M.pure [] hp
  else if isStateProxy E v then deepRead E D n v [] hp
  else if kindOf E hp.objs v = some .array then M.pure [] hp
  else M.bind (forIn E D v) (fun ks => readTop E D n v ks []) hp

/-- DeepReadState as the oracle `deep` of a page (`Host.deep`). -/
def deepOf (ex : Err → X) (n : Nat) : SV P → Code (SV P) X
  | .js v => op ex true (deepReadState E D n v) (fun _ => .ret .missing)
  | v => .ret v

end SvelteReactivity.Pkg14ElementDirectives06
