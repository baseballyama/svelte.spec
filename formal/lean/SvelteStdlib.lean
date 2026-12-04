import SvelteCore
import SvelteStdlib.Sources
import SvelteStdlib.Assoc
import SvelteStdlib.Map
import SvelteStdlib.MapProofs
import SvelteStdlib.MapTrack
import SvelteStdlib.MapReq
import SvelteStdlib.SetReq
import SvelteStdlib.Date
import SvelteStdlib.Subscriber
import SvelteStdlib.Store
import SvelteStdlib.StoreProofs
import SvelteStdlib.StoreGlitch
import SvelteStdlib.Motion
import SvelteStdlib.SpringConv
import SvelteStdlib.Command
import SvelteStdlib.CommandMotion
import SvelteStdlib.CommandDate
import SvelteStdlib.Examples
import SvelteStdlib.Axioms
import SvelteStdlib.FullURL
import SvelteStdlib.FullURLProofs
import SvelteStdlib.FullTween
import SvelteStdlib.FullTweenProofs
import SvelteStdlib.FullInterp
import SvelteStdlib.FullInterpProofs
import SvelteStdlib.FullSpring
import SvelteStdlib.FullSpringProofs
import SvelteStdlib.FullEasing
import SvelteStdlib.FullStore
import SvelteStdlib.FullStoreProofs
import SvelteStdlib.FullMap
import SvelteStdlib.FullMapProofs
import SvelteStdlib.FullWindow
import SvelteStdlib.FullWindowProofs
import SvelteStdlib.FullEvents
import SvelteStdlib.FullEventsProofs
import SvelteStdlib.FullCommand
import SvelteStdlib.AxiomsFull
import SvelteStdlib.ExtURL
import SvelteStdlib.ExtServer
import SvelteStdlib.ExtToStore
import SvelteStdlib.ExtCommand
import SvelteStdlib.AxiomsExt
import SvelteStdlib.ELIntURL
import SvelteStdlib.ELIntReadonly
import SvelteStdlib.AxiomsELInt
import SvelteStdlib.R20URL
import SvelteStdlib.R20Iter
import SvelteStdlib.R20Readonly
import SvelteStdlib.R20Command
import SvelteStdlib.AxiomsR20
import SvelteStdlib.R1920BLoop
import SvelteStdlib.AxiomsR1920B
import SvelteStdlib.R1920BReact
import SvelteStdlib.AxiomsR1920BReact
import SvelteStdlib.R1920BReactMachine
import SvelteStdlib.R1920BReactCommand

/-!
  Annex D: the library SvelteStdlib of the Lean models of the language, for the standard library
  (sec-annex-d-stdlib): `svelte/reactivity` (chapter 20, sec-stdlib-reactivity: `SvelteMap`,
  `SvelteSet`, `SvelteDate`, `createSubscriber` and its uses by `MediaQuery` and `fromStore`),
  `svelte/store` (sec-svelte-store: `writable`, `readable`, `derived`, `get`) and `svelte/motion`
  and `svelte/easing` (chapter 21, sec-stdlib-motion: the easing functions, the frames of
  `Tween` and the steps of `Spring`). See spec/93-annex-d-formal/10-stdlib.md.

  JavaScript enters only as parameters (IsStrictlyEqual, SafeNotEqual, the host's `Date` and
  `Math` functions, the callbacks of user code), never as axioms (sec-annex-d-core-javascript).
-/

namespace SvelteStdlib

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable,
    sec-annex-d-stdlib-executable): `store`, `map`, `date`, `easing`, `tween` and `spring`. -/
def commands : List SvelteCore.Command :=
  [{ name := "store", summary := "run a program of svelte/store stores (writable, derived, get) and log the callbacks",
     run := Cmd.storeCmd },
   { name := "map", summary := "run reactions over a SvelteMap and report which ones re-run after each write",
     run := Cmd.mapCmd },
   { name := "date", summary := "run reactions over a SvelteDate and report which ones re-run after each batch of writes",
     run := Cmd.dateCmd },
   { name := "easing", summary := "exact values of the rational easing functions of svelte/easing",
     run := Cmd.easingCmd },
   { name := "tween", summary := "exact values of current after the frames of a Tween movement",
     run := Cmd.tweenCmd },
   { name := "spring", summary := "exact values of current after the frames of a Spring, and the frame at which it settles",
     run := Cmd.springCmd },
   { name := "stdlib-full", summary := "the models of SvelteStdlib/Full*.lean: tweens, easing, interpolation, springs, store callbacks, toStore, on, fromAction and svelte/reactivity/window",
     run := FullCmd.fullCmd }] ++ [ExtCmd.stdlibExt] ++ [R20Cmd.stdlibR20] ++ [R1920BReactCmd.stdlibReact]

end SvelteStdlib
