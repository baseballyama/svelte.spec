/-
  Annex D (SvelteStdlib, area "full"): the parts of `SvelteMap` that SvelteStdlib/Map.lean leaves
  out: `getOrInsert` and `getOrInsertComputed` (sec-sveltemap-getorinsert,
  sec-sveltemap-getorinsertcomputed) and the server variant (lib.reactivity.variants.server-builtins),
  on the model of SvelteStdlib/Map.lean.
-/
import SvelteStdlib.MapTrack

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace SMap

variable {K V : Type} [DecidableEq K]

/-- `getOrInsert(key, value)` (sec-sveltemap-getorinsert): if the built-in `has` is false, `set`
    (with the implementation-defined flag `bump` of step 8.b), then `get` (a read that records
    its dependencies). Returns the result of `get`, its dependencies and the state. -/
def getOrInsert (seq : V → V → Bool) (m : St K V) (k : K) (v : V) (bump : Bool) :
    Res K V × List Dep × St K V :=
  let m := if k ∈ akeys m.data then m else write seq m (.set k v bump)
  read m (.get k)

/-- `getOrInsertComputed(key, callbackfn)` (sec-sveltemap-getorinsertcomputed): the callback is
    called (once, with the key) only when the key is absent; `f` gives its result. Returns also the
    number of calls of the callback. CheckMutation (step 2.b) is not modelled. -/
def getOrInsertComputed (seq : V → V → Bool) (m : St K V) (k : K) (f : K → V) (bump : Bool) :
    (Res K V × List Dep × St K V) × Nat :=
  if k ∈ akeys m.data then (read m (.get k), 0)
  else (read (write seq m (.set k (f k) bump)) (.get k), 1)

/-- `getOrInsertComputed(key, callbackfn)` with any second argument
    (sec-sveltemap-getorinsertcomputed step 2): `f` is `none` when the argument is not callable, and
    the call then throws a TypeError before it reads or changes anything. Returns the result (`none`
    when it throws), the recorded dependencies and the state. -/
def getOrInsertComputedArg (seq : V → V → Bool) (m : St K V) (k : K) (f : Option (K → V)) (bump : Bool) :
    Option (Res K V) × List Dep × St K V :=
  match f with
  | none => (none, [], m)
  | some f =>
    let r := (getOrInsertComputed seq m k f bump).1
    (some r.1, r.2.1, r.2.2)

/-! ### Eager effects (lib.reactivity.map.write-one-change) -/

/-- The run of an `$inspect` callback (sec-inspect) whose expressions are the given reads: the
    results, the recorded dependencies and the state after them. -/
def readAll (m : St K V) : List (Read K) → List (Res K V) × List Dep × St K V
  | [] => ([], [], m)
  | r :: rs =>
    let x := read m r
    let y := readAll x.2.2 rs
    (x.1 :: y.1, x.2.1 ++ y.2.1, y.2.2)

/-- An eager effect over a map: the dependencies of its last run and the calls of its callback,
    each with the values it was given. (sec-inspect) -/
structure Eager (K V : Type) where
  map : St K V
  deps : List Dep
  calls : List (List (Res K V))

/-- One call of `set`, `delete` or `clear`, with an eager effect that depends on the reads `rs`:
    the writes that the call makes to the sources are one change, so the eager effect runs after
    all of them, if a version that it recorded has changed (lib.reactivity.map.write-one-change). -/
def eagerWrite (seq : V → V → Bool) (rs : List (Read K)) (σ : Eager K V) (w : Write K V) : Eager K V :=
  let m := write seq σ.map w
  if (σ.deps.all (fun d => decide (m.heap.ver d.src = d.ver))) then { σ with map := m }
  else
    let r := readAll m rs
    ⟨r.2.2, r.2.1, σ.calls ++ [r.1]⟩

/-- The effect after its first run (sec-inspect), which is not counted among the calls. -/
def eagerInit (m : St K V) (rs : List (Read K)) : Eager K V :=
  let r := readAll m rs
  ⟨r.2.2, r.2.1, []⟩

/-- A sequence of calls of the writing methods. (lib.reactivity.map.write-one-change) -/
def eagerRun (seq : V → V → Bool) (rs : List (Read K)) (σ : Eager K V) : List (Write K V) → Eager K V
  | [] => σ
  | w :: ws => eagerRun seq rs (eagerWrite seq rs σ w) ws

/-- The built-in `Map.prototype` writing methods on [[MapData]]: the server variant, in which
    `SvelteMap` behaves as `Map` (lib.reactivity.variants.server-builtins). -/
def builtinWrite : List (K × V) → Write K V → List (K × V)
  | d, .set k v _ => aset d k v
  | d, .delete k => aerase d k
  | _, .clear => []

/-- The server variant of a sequence of operations: the reads return the built-in results and the
    writes are the built-in writes; returns the results of the reads. (lib.reactivity.variants.server-builtins) -/
def serverRun : List (K × V) → List (Op K V) → List (Res K V)
  | _, [] => []
  | d, .read r :: os => builtin r d :: serverRun d os
  | d, .write w :: os => serverRun (builtinWrite d w) os

/-- The client variant of a sequence of operations: the results of the reads. (sec-sveltemap) -/
def clientRun (seq : V → V → Bool) : St K V → List (Op K V) → List (Res K V)
  | _, [] => []
  | m, .read r :: os => (read m r).1 :: clientRun seq (read m r).2.2 os
  | m, .write w :: os => clientRun seq (write seq m w) os

end SMap
end SvelteStdlib
