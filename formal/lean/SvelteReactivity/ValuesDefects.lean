/-
  Annex D.1, reactivity values: the truncation of an array state proxy and the readers of its
  keys (sec-annex-d-lean-values-ext).

  Step 5.g of sec-stateproxyset removes the indices at or above a new, smaller `length` by setting
  their sources to ~missing~, and step 5.h increments P.[[Version]] when it removed an index, as
  sec-stateproxydelete does. sec-stateproxyownkeys reads only P.[[Version]] (`pownKeys_gets`), so
  a reaction whose only read of an array state proxy is `Reflect.ownKeys(a)` (or
  `Object.getOwnPropertyNames(a)`) depends only on the version; step 5.h is what makes
  req state.proxy.ownkeys hold for it. An earlier version of the algorithm had no step 5.h, as the
  reference implementation does not (sec-annex-f-array-truncate-keys); this file then proved
  that such a reader is not notified.
  * `truncate_ownKeys_notified` (a concrete check): for `a = $state([10, 20, 30])`, `a.length = 1`
    changes the result of OwnPropertyKeys from `0,1,2,length` to `0,length`, and the value of
    the version.
  * `truncate_absent_no_bump`: a truncation that removes no index (the indices are holes) leaves
    the version unchanged.
  * `pop_bumps_version`: `a.pop()` deletes with sec-stateproxydelete, which writes the version.
-/
import SvelteReactivity.ValuesExamples
import SvelteReactivity.ValuesProofs

namespace SvelteReactivity.Values

/-- The check of `truncate_ownKeys_notified`: for `a = $state([10, 20, 30])`, the reads of
  `Reflect.ownKeys(a)` are the version only, and `a.length = 1` changes its result (`0,1,2,length`
  to `0,length`) and the value of the version (sec-stateproxyownkeys, steps 5.g and 5.h of
  sec-stateproxyset). -/
def truncateNotified : Bool :=
  let c := c2.2
  let n := c.acts.length
  let (k0, c) := pownKeys E0 3 c
  match c.proxyAt 3, pset E0 3 Key.length (i 1) c with
  | some r, some c' =>
    decide (gets (c.acts.drop n) = [r.version]) &&
    decide ((pownKeys E0 3 c').1 ≠ k0) &&
    decide (c'.val E0 r.version ≠ c.val E0 r.version)
  | _, _ => false

theorem truncate_ownKeys_notified : truncateNotified = true := by decide

/-- The check of `truncate_absent_no_bump`: for `a = $state([10, 20, 30])`, `a.length = 5` adds
  two holes, and `a.length = 3` then removes no index (step 5.h does not apply), so the version
  is unchanged and so are the keys (sec-stateproxyset). -/
def truncateHolesSame : Bool :=
  let c := c2.2
  match c.proxyAt 3, pset E0 3 Key.length (i 5) c with
  | some r, some c1 =>
    match pset E0 3 Key.length (i 3) c1 with
    | some c' =>
      decide (c'.val E0 r.version = c1.val E0 r.version) &&
      decide ((pownKeys E0 3 c').1 = (pownKeys E0 3 c1).1)
    | none => false
  | _, _ => false

theorem truncate_absent_no_bump : truncateHolesSame = true := by decide

/-- By contrast with the reference implementation's truncation, `a.pop()`, which deletes the last
  index with sec-stateproxydelete, changes the value of the version. -/
def popBumps : Bool :=
  let c := c2.2
  match c.proxyAt 3, ppop E0 3 c with
  | some r, some c' => decide (c'.val E0 r.version ≠ c.val E0 r.version)
  | _, _ => false

theorem pop_bumps_version : popBumps = true := by decide

end SvelteReactivity.Values
