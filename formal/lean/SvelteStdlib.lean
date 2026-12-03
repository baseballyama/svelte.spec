import SvelteCore
import SvelteStdlib.Sources
import SvelteStdlib.Assoc
import SvelteStdlib.Map
import SvelteStdlib.MapProofs
import SvelteStdlib.MapTrack
import SvelteStdlib.MapReq
import SvelteStdlib.Store
import SvelteStdlib.Command

/-!
  Annex D: the library SvelteStdlib of the Lean models of the language, for the standard library
  (sec-annex-d-stdlib): `svelte/reactivity` (chapter 20, sec-stdlib-reactivity: `SvelteMap`,
  `SvelteSet`, `createSubscriber`), `svelte/store` (sec-svelte-store) and `svelte/motion` and
  `svelte/easing` (chapter 21, sec-stdlib-motion).

  JavaScript enters only as parameters (IsStrictlyEqual, SafeNotEqual, the callbacks of user
  code), never as axioms (sec-annex-d-core-javascript).
-/

namespace SvelteStdlib

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable,
    sec-annex-d-stdlib-executable): `store` and `map`. -/
def commands : List SvelteCore.Command :=
  [{ name := "store", summary := "run a program of svelte/store stores (writable, derived, get) and log the callbacks",
     run := Cmd.storeCmd },
   { name := "map", summary := "run reactions over a SvelteMap and report which ones re-run after each write",
     run := Cmd.mapCmd }]

end SvelteStdlib
