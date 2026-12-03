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
