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
import SvelteStdlib.FullShape
import SvelteStdlib.FullShapeProofs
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
import SvelteStdlib.Pkg20StdlibReactivity05
import SvelteStdlib.Pkg20StdlibReactivity05World
import SvelteStdlib.Pkg20StdlibReactivity05Proofs
import SvelteStdlib.Pkg20StdlibReactivity05Observed
import SvelteStdlib.Pkg20StdlibReactivity05Command
import SvelteStdlib.Pkg20StdlibReactivity05Examples
import SvelteStdlib.Pkg20StdlibReactivity05Axioms
import SvelteStdlib.Pkg20StdlibReactivity01
import SvelteStdlib.Pkg20StdlibReactivity01Frame
import SvelteStdlib.Pkg20StdlibReactivity01Proofs
import SvelteStdlib.Pkg20StdlibReactivity01Contents
import SvelteStdlib.Pkg20StdlibReactivity01Calls
import SvelteStdlib.Pkg20StdlibReactivity01Program
import SvelteStdlib.Pkg20StdlibReactivity01Command
import SvelteStdlib.Pkg20StdlibReactivity01Examples
import SvelteStdlib.Pkg20StdlibReactivity01Axioms
import SvelteStdlib.Pkg21StdlibMotion01Double
import SvelteStdlib.Pkg21StdlibMotion01Tables
import SvelteStdlib.Pkg21StdlibMotion01Conform
import SvelteStdlib.Pkg21StdlibMotion01Elastic
import SvelteStdlib.Pkg21StdlibMotion01Bounce
import SvelteStdlib.Pkg21StdlibMotion01Error
import SvelteStdlib.Pkg21StdlibMotion01Exact
import SvelteStdlib.Pkg21StdlibMotion01ExactBounce
import SvelteStdlib.Pkg21StdlibMotion01Special
import SvelteStdlib.Pkg21StdlibMotion01Math
import SvelteStdlib.Pkg21StdlibMotion01
import SvelteStdlib.Pkg21StdlibMotion01Host
import SvelteStdlib.Pkg21StdlibMotion01Command
import SvelteStdlib.Pkg21StdlibMotion01Axioms
import SvelteStdlib.Pkg20StdlibReactivity02
import SvelteStdlib.Pkg20StdlibReactivity02Proofs
import SvelteStdlib.Pkg20StdlibReactivity02Table
import SvelteStdlib.Pkg20StdlibReactivity02URL
import SvelteStdlib.Pkg20StdlibReactivity02Command
import SvelteStdlib.Pkg20StdlibReactivity02Examples
import SvelteStdlib.Pkg20StdlibReactivity02Axioms
import SvelteStdlib.Pkg21StdlibMotion02Modules
import SvelteStdlib.Pkg21StdlibMotion02
import SvelteStdlib.Pkg21StdlibMotion02Frame
import SvelteStdlib.Pkg21StdlibMotion02Proofs
import SvelteStdlib.Pkg21StdlibMotion02Observed
import SvelteStdlib.Pkg21StdlibMotion02Command
import SvelteStdlib.Pkg21StdlibMotion02Examples
import SvelteStdlib.Pkg21StdlibMotion02Axioms
import SvelteStdlib.Pkg20StdlibReactivity03
import SvelteStdlib.Pkg20StdlibReactivity03Frame
import SvelteStdlib.Pkg20StdlibReactivity03Proofs
import SvelteStdlib.Pkg20StdlibReactivity03SetOps
import SvelteStdlib.Pkg20StdlibReactivity03Command
import SvelteStdlib.Pkg20StdlibReactivity03Examples
import SvelteStdlib.Pkg20StdlibReactivity03Axioms
import SvelteStdlib.Pkg03Scoping05
import SvelteStdlib.Pkg03Scoping05Steps
import SvelteStdlib.Pkg03Scoping05Inv
import SvelteStdlib.Pkg03Scoping05Proofs
import SvelteStdlib.Pkg03Scoping05Flush
import SvelteStdlib.Pkg03Scoping05Writable
import SvelteStdlib.Pkg03Scoping05Command
import SvelteStdlib.Pkg03Scoping05Examples
import SvelteStdlib.Pkg03Scoping05Axioms
import SvelteStdlib.Pkg20StdlibReactivity04
import SvelteStdlib.Pkg20StdlibReactivity04Frame
import SvelteStdlib.Pkg20StdlibReactivity04Methods
import SvelteStdlib.Pkg20StdlibReactivity04Proofs
import SvelteStdlib.Pkg20StdlibReactivity04Command
import SvelteStdlib.Pkg20StdlibReactivity04Examples
import SvelteStdlib.Pkg20StdlibReactivity04Axioms
import SvelteStdlib.Pkg20StdlibReactivity06
import SvelteStdlib.Pkg20StdlibReactivity06Steps
import SvelteStdlib.Pkg20StdlibReactivity06Inv
import SvelteStdlib.Pkg20StdlibReactivity06Keep
import SvelteStdlib.Pkg20StdlibReactivity06Proofs
import SvelteStdlib.Pkg20StdlibReactivity06Once
import SvelteStdlib.Pkg20StdlibReactivity06Command
import SvelteStdlib.Pkg20StdlibReactivity06Examples
import SvelteStdlib.Pkg20StdlibReactivity06Axioms
import SvelteStdlib.Pkg03Scoping06
import SvelteStdlib.Pkg03Scoping06Frame
import SvelteStdlib.Pkg03Scoping06Assign
import SvelteStdlib.Pkg03Scoping06Bind
import SvelteStdlib.Pkg03Scoping06Pattern
import SvelteStdlib.Pkg03Scoping06Legacy
import SvelteStdlib.Pkg03Scoping06Command
import SvelteStdlib.Pkg03Scoping06Examples
import SvelteStdlib.Pkg03Scoping06Axioms
import SvelteStdlib.Pkg20StdlibReactivity07Host
import SvelteStdlib.Pkg20StdlibReactivity07Query
import SvelteStdlib.Pkg20StdlibReactivity07
import SvelteStdlib.Pkg20StdlibReactivity07Inv
import SvelteStdlib.Pkg20StdlibReactivity07Rel
import SvelteStdlib.Pkg20StdlibReactivity07Proofs
import SvelteStdlib.Pkg20StdlibReactivity07Held
import SvelteStdlib.Pkg20StdlibReactivity07Command
import SvelteStdlib.Pkg20StdlibReactivity07Examples
import SvelteStdlib.Pkg20StdlibReactivity07Axioms
import SvelteStdlib.Pkg20StdlibReactivity08
import SvelteStdlib.Pkg20StdlibReactivity08Open
import SvelteStdlib.Pkg20StdlibReactivity08Inv
import SvelteStdlib.Pkg20StdlibReactivity08Rel
import SvelteStdlib.Pkg20StdlibReactivity08Held
import SvelteStdlib.Pkg20StdlibReactivity08Proofs
import SvelteStdlib.Pkg20StdlibReactivity08Sub
import SvelteStdlib.Pkg20StdlibReactivity08Objects
import SvelteStdlib.Pkg20StdlibReactivity08To
import SvelteStdlib.Pkg20StdlibReactivity08Command
import SvelteStdlib.Pkg20StdlibReactivity08Examples
import SvelteStdlib.Pkg20StdlibReactivity08Axioms
import SvelteStdlib.Pkg21StdlibMotion07
import SvelteStdlib.Pkg21StdlibMotion07Inv
import SvelteStdlib.Pkg21StdlibMotion07Proofs
import SvelteStdlib.Pkg21StdlibMotion07Frames
import SvelteStdlib.Pkg21StdlibMotion07Zero
import SvelteStdlib.Pkg21StdlibMotion07Reads
import SvelteStdlib.Pkg21StdlibMotion07Command
import SvelteStdlib.Pkg21StdlibMotion07Examples
import SvelteStdlib.Pkg21StdlibMotion07Axioms
import SvelteStdlib.Pkg20StdlibReactivity09
import SvelteStdlib.Pkg20StdlibReactivity09Inv
import SvelteStdlib.Pkg20StdlibReactivity09Keep
import SvelteStdlib.Pkg20StdlibReactivity09Run
import SvelteStdlib.Pkg20StdlibReactivity09Queue
import SvelteStdlib.Pkg20StdlibReactivity09Trace
import SvelteStdlib.Pkg20StdlibReactivity09Proofs
import SvelteStdlib.Pkg20StdlibReactivity09Notify
import SvelteStdlib.Pkg20StdlibReactivity09Command
import SvelteStdlib.Pkg20StdlibReactivity09Examples
import SvelteStdlib.Pkg20StdlibReactivity09Axioms
import SvelteStdlib.Pkg21StdlibMotion08
import SvelteStdlib.Pkg21StdlibMotion08Erase
import SvelteStdlib.Pkg21StdlibMotion08Walk
import SvelteStdlib.Pkg21StdlibMotion08Proofs
import SvelteStdlib.Pkg21StdlibMotion08Command
import SvelteStdlib.Pkg21StdlibMotion08Examples
import SvelteStdlib.Pkg21StdlibMotion08Axioms
import SvelteStdlib.Pkg00Front10Graph
import SvelteStdlib.Pkg00Front10
import SvelteStdlib.Pkg00Front10Command
import SvelteStdlib.Pkg00Front10Examples
import SvelteStdlib.Pkg00Front10Axioms
import SvelteStdlib.Pkg20StdlibReactivity10
import SvelteStdlib.Pkg20StdlibReactivity10Inv
import SvelteStdlib.Pkg20StdlibReactivity10Keep
import SvelteStdlib.Pkg20StdlibReactivity10Shape
import SvelteStdlib.Pkg20StdlibReactivity10Queue
import SvelteStdlib.Pkg20StdlibReactivity10Steps
import SvelteStdlib.Pkg20StdlibReactivity10Run
import SvelteStdlib.Pkg20StdlibReactivity10Proofs
import SvelteStdlib.Pkg20StdlibReactivity10Reqs
import SvelteStdlib.Pkg20StdlibReactivity10Quiet
import SvelteStdlib.Pkg20StdlibReactivity10Glitch
import SvelteStdlib.Pkg20StdlibReactivity10Command
import SvelteStdlib.Pkg20StdlibReactivity10Examples
import SvelteStdlib.Pkg20StdlibReactivity10Axioms
import SvelteStdlib.Pkg21StdlibMotion09Frames
import SvelteStdlib.Pkg21StdlibMotion09
import SvelteStdlib.Pkg21StdlibMotion09Inv
import SvelteStdlib.Pkg21StdlibMotion09Options
import SvelteStdlib.Pkg21StdlibMotion09Proofs
import SvelteStdlib.Pkg21StdlibMotion09Reqs
import SvelteStdlib.Pkg21StdlibMotion09Delay
import SvelteStdlib.Pkg21StdlibMotion09Command
import SvelteStdlib.Pkg21StdlibMotion09Examples
import SvelteStdlib.Pkg21StdlibMotion09Audit
import SvelteStdlib.Pkg21StdlibMotion09Axioms
import SvelteStdlib.Pkg11Bindings10
import SvelteStdlib.Pkg11Bindings10Examples
import SvelteStdlib.Pkg11Bindings10Axioms
import SvelteStdlib.Pkg21StdlibMotion10
import SvelteStdlib.Pkg21StdlibMotion10Proofs
import SvelteStdlib.Pkg21StdlibMotion10Tween
import SvelteStdlib.Pkg21StdlibMotion10Command
import SvelteStdlib.Pkg21StdlibMotion10Examples
import SvelteStdlib.Pkg21StdlibMotion10Axioms
import SvelteStdlib.Pkg21StdlibMotion11Store
import SvelteStdlib.Pkg21StdlibMotion11
import SvelteStdlib.Pkg21StdlibMotion11Inv
import SvelteStdlib.Pkg21StdlibMotion11Reqs
import SvelteStdlib.Pkg21StdlibMotion11Frames
import SvelteStdlib.Pkg21StdlibMotion11Class
import SvelteStdlib.Pkg21StdlibMotion11Tweened
import SvelteStdlib.Pkg21StdlibMotion11TweenedInv
import SvelteStdlib.Pkg21StdlibMotion11TweenedReqs
import SvelteStdlib.Pkg21StdlibMotion11Command
import SvelteStdlib.Pkg21StdlibMotion11Examples
import SvelteStdlib.Pkg21StdlibMotion11TweenedAudit
import SvelteStdlib.Pkg21StdlibMotion11Audit
import SvelteStdlib.Pkg21StdlibMotion11Axioms
import SvelteStdlib.Pkg21StdlibMotion12
import SvelteStdlib.Pkg21StdlibMotion12Exec
import SvelteStdlib.Pkg21StdlibMotion12Class
import SvelteStdlib.Pkg21StdlibMotion12Unsafe
import SvelteStdlib.Pkg21StdlibMotion12React
import SvelteStdlib.Pkg21StdlibMotion12Reqs
import SvelteStdlib.Pkg21StdlibMotion12Of
import SvelteStdlib.Pkg21StdlibMotion12Derived
import SvelteStdlib.Pkg21StdlibMotion12Server
import SvelteStdlib.Pkg21StdlibMotion12Expr
import SvelteStdlib.Pkg21StdlibMotion12Command
import SvelteStdlib.Pkg21StdlibMotion12Examples
import SvelteStdlib.Pkg21StdlibMotion12Axioms
import SvelteStdlib.Pkg21StdlibMotion15
import SvelteStdlib.Pkg21StdlibMotion15Rel
import SvelteStdlib.Pkg21StdlibMotion15Kept
import SvelteStdlib.Pkg21StdlibMotion15Reqs
import SvelteStdlib.Pkg21StdlibMotion15Command
import SvelteStdlib.Pkg21StdlibMotion15Examples
import SvelteStdlib.Pkg21StdlibMotion15Axioms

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
