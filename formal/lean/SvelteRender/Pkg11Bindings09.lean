/-
  Annex D.6 (SvelteRender), work package 11-bindings-09: the bindings of named properties: `open`, `indeterminate`, the natural size
  of images, the read-only and the two-way media bindings, and the dimension bindings (sec-bind-open, sec-bind-targets-table,
  sec-bind-image, sec-bind-media, sec-bind-dimensions).

  `BindEventsExtBindings.lean` has these bindings as functions of an event list, with the event table, the box option and the property
  as parameters. This model has one machine for all of them, which starts from the *name* of the binding: `kindOf` gives what the
  binding sets up (listeners, resize observers, an animation frame, a binding effect, an effect that runs once), and the steps are those of
  the program, of the host and of the runtime. Whatever other bindings or scripts do to the element is a step of the host (`Step.host`),
  and the program state is of any type `S` with any accessors (sec-bindingaccessors), so assignment and function bindings are both
  covered.

  The machine records what the binding does as a list of actions (`Act`): the calls of [[Set]] and the operations on the element.
  `step_replay` proves that the program state and the element are what these actions make of them, so the requirements
  (`Pkg11Bindings09Reqs.lean`) are statements about the actions of a step.
-/
import SvelteRender.BindEventsBindings

namespace SvelteRender.Pkg11Bindings09

open SvelteRender.BindEvents (Accessors)

/-! ## Time ranges (sec-bind-media-read-only) -/

/-- A TimeRanges object of HTML: its length, and the start and the end of each range, which are asked for by index. -/
structure TimeRanges (N : Type) where
  length : Nat
  start : Nat → N
  stop : Nat → N

/-- An ordinary object `{ start, end }`. (sec-bind-media-read-only) -/
structure Range (N : Type) where
  start : N
  stop : N
  deriving DecidableEq, Repr

/-- The loop that pushes the ranges from index `i` on, `k` of them. -/
def pushRanges {N : Type} (r : TimeRanges N) : Nat → Nat → List (Range N)
  | _, 0 => []
  | i, k + 1 => ⟨r.start i, r.stop i⟩ :: pushRanges r (i + 1) k

/-- The time range array of a TimeRanges object. (bind.media.time-ranges) -/
def toArray {N : Type} (r : TimeRanges N) : List (Range N) := pushRanges r 0 r.length

/-- Whether one of the ranges of an array, the first of which has index `i`, has another start or end than the object. -/
def someDiffers {N : Type} [DecidableEq N] (r : TimeRanges N) : Nat → List (Range N) → Bool
  | _, [] => false
  | i, x :: xs => decide (r.start i ≠ x.start) || decide (r.stop i ≠ x.stop) || someDiffers r (i + 1) xs

/-- The comparison of `bind:buffered`: by length, then by the start and the end of each range. (bind.media.event-table) -/
def differs {N : Type} [DecidableEq N] (l : List (Range N)) (r : TimeRanges N) : Bool :=
  decide (l.length ≠ r.length) || someDiffers r 0 l

/-- Whether the ranges are those of the last array, if there is one. -/
def unchanged {N : Type} [DecidableEq N] (last : Option (List (Range N))) (r : TimeRanges N) : Bool :=
  match last with
  | some l => !differs l r
  | none => false

/-! ## Values, the element and the host -/

/-- A value that a binding assigns: the value of a property as it is, a Number, a Boolean, or a new Array of ranges, whose identity
    is `id`. (bind.runtime.update, bind.media.time-ranges) -/
inductive Out (V N : Type) where
  | raw (v : V)
  | num (n : N)
  | bool (b : Bool)
  | ranges (id : Nat) (l : List (Range N))
  deriving DecidableEq

/-- The operations of JavaScript that the bindings use (an argument of the model): ToBoolean, ToNumber (`none` for NaN), whether a
    value is a Boolean, whether it is `undefined` or `null`, and the value of an `Out`. `N` is the type of the Numbers other than
    NaN, up to IsStrictlyEqual. -/
structure Js (V N : Type) where
  toBool : V → Bool
  toNum : V → Option N
  asBool : V → Option Bool
  nullish : V → Bool
  of : Out V N → V

/-- The element: the properties that a binding reads or writes. `raw`: a property by its name, with its JavaScript value; `ranges`: a
    TimeRanges property by its name. (sec-bind-media, sec-bind-dimensions) -/
structure El (V N : Type) where
  raw : String → V
  ranges : String → TimeRanges N
  time : N
  rate : N
  paused : Bool

/-- What the host does to the element (an argument of the model; HTML and CSSOM View): its insertion into the document, the setters
    of its properties, `play()` and `pause()`. -/
structure Host (V N : Type) where
  insert : El V N → El V N
  put : String → V → El V N → El V N
  setTime : N → El V N → El V N
  setRate : N → El V N → El V N
  play : El V N → El V N
  pause : El V N → El V N

/-- The program and the host around a binding. `acc`: the accessors, two functions on the program state (sec-bindingaccessors).
    `dep s s'`: a signal that [[Get]] read in the state `s` has changed in `s'`, so that the binding effect is due
    (sec-bind-runtime-two-way). -/
structure Sys (S V N : Type) where
  js : Js V N
  host : Host V N
  acc : Accessors S V
  dep : S → S → Bool

/-- What the reactivity machine guarantees (sec-reactivity, reactivity.inv.no-lost-updates): if no signal that [[Get]] read has
    changed, [[Get]] returns the same value. -/
def Sys.Tracks {S V N : Type} (Y : Sys S V N) : Prop := ∀ s s', Y.dep s s' = false → Y.acc.get s' = Y.acc.get s

/-! ## What a binding name sets up -/

/-- What a binding sets up. `twoWay`: BindProperty with a binding effect (sec-bindproperty); `read`: a read-only binding of one
    property (`keeps`: it is set up with BindProperty, whose listeners nothing removes); `ranges`: one that assigns time range arrays
    (`changed`: only if they differ); `time`, `paused` and `rate`: the two-way media bindings; `size`: a property of the element that
    a border box observer reports; `entry`: a property of the entry of an observer; `other`: the bindings of other clauses.
    (sec-bind-targets-table) -/
inductive Kind where
  | twoWay (prop event : String)
  | read (prop : String) (events : List String) (keeps : Bool)
  | ranges (prop : String) (events : List String) (changed : Bool)
  | time
  | paused
  | rate
  | size (prop : String)
  | entry (prop box : String)
  | other
  deriving DecidableEq, Repr

/-- The binding of a name. (sec-bind-targets-table, sec-bind-media, sec-bind-dimensions) -/
def kindOf : String → Kind
  | "open" => .twoWay "open" "toggle"
  | "indeterminate" => .twoWay "indeterminate" "change"
  | "naturalWidth" => .read "naturalWidth" ["load"] true
  | "naturalHeight" => .read "naturalHeight" ["load"] true
  | "duration" => .read "duration" ["durationchange"] true
  | "videoWidth" => .read "videoWidth" ["resize"] true
  | "videoHeight" => .read "videoHeight" ["resize"] true
  | "buffered" => .ranges "buffered" ["loadedmetadata", "progress", "timeupdate", "seeking"] true
  | "seekable" => .ranges "seekable" ["loadedmetadata"] false
  | "played" => .ranges "played" ["timeupdate"] false
  | "seeking" => .read "seeking" ["seeking", "seeked"] false
  | "ended" => .read "ended" ["timeupdate", "ended"] false
  | "readyState" =>
    .read "readyState" ["loadedmetadata", "loadeddata", "canplay", "canplaythrough", "playing", "waiting", "emptied"] false
  | "currentTime" => .time
  | "paused" => .paused
  | "playbackRate" => .rate
  | "clientWidth" => .size "clientWidth"
  | "clientHeight" => .size "clientHeight"
  | "offsetWidth" => .size "offsetWidth"
  | "offsetHeight" => .size "offsetHeight"
  | "contentRect" => .entry "contentRect" "content-box"
  | "contentBoxSize" => .entry "contentBoxSize" "content-box"
  | "borderBoxSize" => .entry "borderBoxSize" "border-box"
  | "devicePixelContentBoxSize" => .entry "devicePixelContentBoxSize" "device-pixel-content-box"
  | _ => .other

/-- The events that the binding listens to. -/
def Kind.events : Kind → List String
  | .twoWay _ e => [e]
  | .read _ es _ => es
  | .ranges _ es _ => es
  | .time => ["timeupdate"]
  | .paused => ["play", "pause", "canplay"]
  | .rate => ["ratechange"]
  | _ => []

/-- The box options of the resize observers with which the binding observes the element. -/
def Kind.boxes : Kind → List String
  | .size _ => ["border-box"]
  | .entry _ b => [b]
  | _ => []

/-- Whether the listeners stay when the binding is destroyed (sec-bindproperty step 2). -/
def Kind.keeps : Kind → Bool
  | .twoWay _ _ => true
  | .read _ _ k => k
  | _ => false

/-- The kind of the binding effect: a render effect (`some true`), an `$effect` that runs after the content is in the document
    (`some false`), or none. (sec-bind-runtime-two-way) -/
def Kind.effect : Kind → Option Bool
  | .twoWay _ _ | .time => some true
  | .paused | .rate => some false
  | _ => none

/-- Whether the binding has an effect that runs once, after the insertion. (bind.media.playback-rate, bind.dimensions.element-size) -/
def Kind.once : Kind → Bool
  | .rate | .size _ => true
  | _ => false

/-! ## The state -/

/-- What a binding does: [[Set]] with a value (`set`); a run of the binding effect, for which [[Get]] returned `v` (`run`); an
    assignment of a property of the element; `play()` and `pause()`; a rejection reason that is thrown again; and, for the order,
    the insertion of the element into the document. -/
inductive Act (V N : Type) where
  | set (o : Out V N)
  | run (v : V)
  | put (prop : String) (v : V)
  | putTime (n : N)
  | putRate (n : N)
  | play
  | pause
  | raise (reason : V)
  | insert
  deriving DecidableEq

/-- The state of a binding: the program state, the element, whether the element is in the document and the binding is set up; the
    events listened to, the box options observed, whether an animation frame is requested, whether the binding effect is due, whether
    the effect that runs once has not run; the variables of the binding (the last number read or written, the last known paused value,
    the last array), the next array identity, the promises of `play()` that are pending; and the actions so far. -/
structure St (S V N : Type) where
  s : S
  el : El V N
  inserted : Bool := false
  alive : Bool := true
  heard : List String := []
  obs : List String := []
  raf : Bool := false
  due : Bool := false
  once : Bool := false
  last : Option N := none
  known : Option Bool := none
  arr : Option (List (Range N)) := none
  fresh : Nat := 0
  plays : Nat := 0
  log : List (Act V N) := []

section
variable {S V N : Type} [DecidableEq N] (Y : Sys S V N)

/-- [[Set]] of the accessors. (sec-bindingaccessors, bind.runtime.update) -/
def assign (o : Out V N) (st : St S V N) : St S V N :=
  let s' := Y.acc.set (Y.js.of o) st.s
  { st with s := s', due := st.due || Y.dep st.s s', log := st.log ++ [.set o] }

/-- What the binding does after one of its events, or in its animation frame. (sec-bindproperty step 1, sec-bind-media) -/
def handler (k : Kind) (st : St S V N) : St S V N :=
  match k with
  | .twoWay p _ | .read p _ _ => assign Y (.raw (st.el.raw p)) st
  | .ranges p _ changed =>
    let r := st.el.ranges p
    if changed && unchanged st.arr r then st
    else assign Y (.ranges st.fresh (toArray r)) { st with arr := some (toArray r), fresh := st.fresh + 1 }
  | .time =>
    let st := { st with raf := !st.el.paused }
    if st.last = some st.el.time then st else assign Y (.num st.el.time) { st with last := some st.el.time }
  | .paused =>
    if st.known = some st.el.paused then st else assign Y (.bool st.el.paused) { st with known := some st.el.paused }
  | .rate => assign Y (.num st.el.rate) st
  | .size _ | .entry _ _ | .other => st

/-- The binding effect, if it is due. (sec-bind-runtime-two-way, sec-bindproperty step 3.a, sec-bind-media-two-way) -/
def runEffect (k : Kind) (st : St S V N) : St S V N :=
  if !st.due then st else
  let v := Y.acc.get st.s
  let st' := { st with due := false, log := st.log ++ [.run v] }
  match k with
  | .twoWay p _ => { st' with el := Y.host.put p v st.el, log := st'.log ++ [.put p v] }
  | .time =>
    match Y.js.toNum v with
    | some n =>
      if st.last = some n then st'
      else { st' with el := Y.host.setTime n st.el, last := some n, log := st'.log ++ [.putTime n] }
    | none => st'
  | .paused =>
    let b := Y.js.toBool v
    let st' := { st' with known := some b }
    if b = st.el.paused then st'
    else if b then { st' with el := Y.host.pause st.el, log := st'.log ++ [.pause] }
    else { st' with el := Y.host.play st.el, plays := st.plays + 1, log := st'.log ++ [.play] }
  | .rate =>
    match Y.js.toNum v with
    | some n =>
      if n = st.el.rate then st' else { st' with el := Y.host.setRate n st.el, log := st'.log ++ [.putRate n] }
    | none => st'
  | _ => st

/-- The effect that runs once: `playbackRate` assigns the property and starts to listen (bind.media.playback-rate); an element size
    binding assigns the property (bind.dimensions.element-size). -/
def runOnce (k : Kind) (st : St S V N) : St S V N :=
  if !st.once then st else
  match k with
  | .rate => { assign Y (.num st.el.rate) st with once := false, heard := k.events }
  | .size p => { assign Y (.raw (st.el.raw p)) st with once := false }
  | _ => st

/-- A binding before its first assignment and effect run: its listeners and observers, and its effects, which are due. -/
def base (k : Kind) (s : S) (el : El V N) : St S V N :=
  { s, el, obs := k.boxes, once := k.once, due := k.effect.isSome, heard := if k = .rate then [] else k.events }

/-- The setup of a binding: its listeners, observers and frame request, its first assignment, and the first run of its binding effect
    if that is a render effect; the others are scheduled. (sec-bind-runtime-setup) -/
def setup (k : Kind) (s : S) (el : El V N) : St S V N :=
  let st : St S V N := base k s el
  match k with
  | .twoWay _ _ => runEffect Y k st
  | .time => runEffect Y k { st with raf := true }
  | .read _ _ _ | .ranges _ _ _ => handler Y k st
  | .paused =>
    let st := { st with known := Y.js.asBool (Y.acc.get s) }
    if Y.js.nullish (Y.acc.get s) then handler Y k { st with known := none } else st
  | _ => st

/-- One traversal of a flush: render effects, then new content is put into the document, then the other effects in creation order.
    (sec-processbatch) -/
def pass (k : Kind) (st : St S V N) : St S V N :=
  let st := if k.effect = some true then runEffect Y k st else st
  let st := if st.inserted then st else { st with inserted := true, el := Y.host.insert st.el, log := st.log ++ [.insert] }
  let st := if k.effect = some false then runEffect Y k st else st
  runOnce Y k st

/-- A step. `prog`: the program changes its state (assignments, or anything that a script or another effect does); `host`: the
    properties of the element change in any way, without this binding; `event`: an event of a type is dispatched on the element;
    `frame`: the animation frame callbacks run; `report`: resize observers with a box option report the element with an entry;
    `resolve`, `reject`: a promise returned by `play()` is settled; `flush`; `destroy`: the binding is destroyed. -/
inductive Step (S V N : Type) where
  | prog (f : S → S)
  | host (f : El V N → El V N)
  | event (type : String)
  | frame
  | report (box : String) (entry : String → V)
  | resolve
  | reject (reason : V)
  | flush
  | destroy

/-- One step. (sec-bind-runtime, sec-bind-media, sec-bind-dimensions, bind.dimensions.unobserve) -/
def step (k : Kind) (st : St S V N) : Step S V N → St S V N
  | .prog f => { st with s := f st.s, due := st.due || Y.dep st.s (f st.s) }
  | .host f => { st with el := f st.el }
  | .event t => if t ∈ st.heard then handler Y k st else st
  | .frame => if st.raf then handler Y k { st with raf := false } else st
  | .report box entry =>
    if box ∈ st.obs then
      match k with
      | .size p => assign Y (.raw (st.el.raw p)) st
      | .entry p _ => assign Y (.raw (entry p)) st
      | _ => st
    else st
  | .resolve => { st with plays := st.plays - 1 }
  | .reject reason =>
    if st.plays = 0 then st else
    let st := assign Y (.bool true) { st with plays := st.plays - 1, known := some true }
    { st with log := st.log ++ [.raise reason] }
  | .flush => if st.alive then pass Y k (pass Y k st) else st
  | .destroy => { st with alive := false, heard := if k.keeps then k.events else [], obs := [], raf := false, once := false }

/-- A run of the binding of a name: the setup, then any steps. -/
def run (name : String) (s : S) (el : El V N) (steps : List (Step S V N)) : St S V N :=
  steps.foldl (step Y (kindOf name)) (setup Y (kindOf name) s el)

end

/-! ## What the actions say -/

section
variable {S V N : Type}

/-- The last action for which `f` gives something. -/
def lastOf {A B : Type} (f : A → Option B) (l : List A) : Option B := l.foldl (fun a x => (f x).or a) none

/-- The value that [[Get]] returned to a run of the binding effect. -/
def Act.ran : Act V N → Option V
  | .run v => some v
  | _ => none

/-- The value of a call of [[Set]]. -/
def Act.out : Act V N → Option (Out V N)
  | .set o => some o
  | _ => none

/-- The calls of [[Set]] among actions, in order. -/
def sets (l : List (Act V N)) : List (Out V N) := l.filterMap Act.out

/-- The program state after actions: each [[Set]] is a call of the setter. -/
def replayS (Y : Sys S V N) (l : List (Act V N)) (s : S) : S :=
  l.foldl (fun s a => match a with | .set o => Y.acc.set (Y.js.of o) s | _ => s) s

/-- The element after actions. -/
def replayE (Y : Sys S V N) (l : List (Act V N)) (el : El V N) : El V N :=
  l.foldl (fun el a => match a with
    | .put p v => Y.host.put p v el
    | .putTime n => Y.host.setTime n el
    | .putRate n => Y.host.setRate n el
    | .play => Y.host.play el
    | .pause => Y.host.pause el
    | .insert => Y.host.insert el
    | _ => el) el

end

end SvelteRender.Pkg11Bindings09
