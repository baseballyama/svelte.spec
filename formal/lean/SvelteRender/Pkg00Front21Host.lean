/-
  Annex D.6 (SvelteRender), package 00-front-21: an engine for the behavior trees, for the tests.

  The theorems hold for every interpretation of the operations. To compare a behavior with the reference, the
  command `pkg-00-front-21` needs one: this file performs the operations of ECMA-262 for the values that the tests use
  (numbers, strings, objects with prototypes, arrays, functions, classes, iterators, generators, promises, modules), and
  the functions of the runtime of Svelte with a small implementation of signals: a source or a derived has a version; a
  derived is computed when it is read and a version of what it read is not current; an effect is run again when it is
  flushed in the same case. No theorem is about this file; it is a part of the test harness. An operation that
  it does not know stops the run with a message.

  Clauses: sec-get, sec-set, sec-createderived, sec-assignderived, sec-createusereffect, sec-createeffectroot,
  sec-createstateproxy, sec-snapshot (as an implementation; Annex D.1 has the model).
-/
import SvelteRender.Pkg00Front21Module

namespace SvelteRender.Pkg00Front21.Host

open SvelteCore (JsLiteral)
open SvelteStatic.Pkg00Front14 (Imported)
open SvelteStatic.Es (MethodKind)

/-- The values: `ref` is an object, or something that only the engine sees (a binding, a list, an iterator). -/
inductive Val where
  | undef | null
  | bool (b : Bool)
  | num (x : Float)
  | str (s : String)
  | ref (n : Nat)
deriving Inhabited

def Val.isNullish : Val → Bool | .undef | .null => true | _ => false

def Val.truthy : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .num x => !(x == 0 || x.isNaN)
  | .str s => !s.isEmpty
  | .ref _ => true

instance : Dom Val := ⟨.undef, Val.truthy, Val.isNullish, fun | .undef => true | _ => false⟩

inductive Prop' where
  | data (v : Val) (enumerable : Bool)
  | acc (get set : Option Val) (enumerable : Bool)
deriving Inhabited

/-- A suspended behavior: what follows the completion of the operation at which it is suspended. -/
abbrev Cont := Ans Val → Tr Val

/-- What is performed when a promise is settled: a suspended behavior goes on, whose own promise is `p`; or a function
  that `then` got is called. -/
inductive Reaction where
  | resume (k : Cont) (p : Val)
  | handler (onOk onErr p : Val)
  | link (p : Val)

inductive PState where
  | pending | ok (v : Val) | err (v : Val)
deriving Inhabited

inductive GState where
  | start (k : Cont) | suspended (k : Cont) | running | done

structure Sig where
  val : Val := .undef
  ver : Nat := 0
  fn : Option Val := none
  deps : List (Nat × Nat) := []
  computed : Bool := false
  async : Bool := false
  assigned : Bool := false

inductive Body where
  | plain
  | array (es : Array (Option Val))
  | list (es : Array (Option Val))
  | cell (name : String) (v : Option Val)
  | importCell (m : Nat) (i : Imported)
  | priv (name : String)
  | fn (a : FnAttr) (sem : Call Val → Tr Val)
  | native (name : String) (bound : List Val)
  | cls (derived : Bool) (ctor : Option Val) (fields : List (Val × Val)) (statics : List (Val × Val × Bool))
      (methods : List (Nat × Prop'))
  | iter (next : Val) (it : Val) (done : Bool)
  | arrIter (a : Val) (i : Nat)
  | strIter (cs : List Char)
  | keyIter (ks : List String) (o : Val)
  | gen (s : GState)
  | promise (s : PState) (rs : List Reaction)
  | ns (m : Nat)
  | error
  | sig (s : Sig)

structure Obj where
  body : Body := .plain
  props : List (String × Prop') := []
  proto : Val := .null
  privs : List (Nat × Prop') := []
  /-- For a state proxy: the source of each key that was read, and that of the set of keys (`%keys`). -/
  sigs : Option (List (String × Nat)) := none
  /-- For a state proxy: the object of which it was made. -/
  origin : Option Val := none

instance : Inhabited Obj := ⟨{}⟩

structure Eff where
  fn : Val
  pre : Bool := false
  eager : Bool := false
  deps : List (Nat × Nat) := []
  ran : Bool := false
  alive : Bool := true
  parent : Option Nat := none
  teardown : Val := .undef
deriving Inhabited

structure Module where
  name : String
  code : Rec
  info : Info
  exports : List (String × Val) := []
  indirect : List (String × Request × Imported) := []
  stars : List Request := []
  requests : List Request := []
  rest : Option Cont := none
  linking : Bool := false
  evaluated : Bool := false

instance : Inhabited Info := ⟨Info.js⟩
instance : Inhabited Module := ⟨{ name := "", code := default, info := default }⟩

inductive Job where
  | react (r : Reaction) (s : PState)
  | flush

/-- What reads are recorded for: nothing, a derived or an effect. -/
structure Frame where
  tracking : Bool
  deps : List (Nat × Nat) := []
  effect : Option Nat := none
  inDerived : Bool := false
  teardown : Bool := false

structure H where
  objs : Array Obj := #[]
  effs : Array Eff := #[]
  mods : Array Module := #[]
  jobs : List Job := []
  log : Array String := #[]
  clock : Nat := 1
  frame : Frame := { tracking := false }
  dirty : Bool := false
  ctors : List Val := []
  bound : Nat := 1000
  /-- The program is compiled for the server. -/
  server : Bool := false
  /-- The warnings of development mode. -/
  warnings : List String := []
  /-- The values that the sources had before the writes that the next flush is for. -/
  old : List (Nat × Val) := []

inductive Stop where
  | thrown (v : Val)
  | bad (s : String)

abbrev E := ExceptT Stop (StateM H)

/-- How a behavior stops: with its value, or suspended. -/
inductive Res where
  | done (v : Val)
  | await (v : Val) (k : Cont)
  | yield (v : Val) (k : Cont)
  | start (k : Cont)
  | linked (k : Cont)

instance : Inhabited Res := ⟨.done .undef⟩
instance : Inhabited (Tr Val) := ⟨.stuck⟩
instance {α : Type} [Inhabited α] : Inhabited (E α) := ⟨throw (.bad "")⟩

def bad {α : Type} (s : String) : E α := throw (.bad s)

/-! ## Objects -/

/-- The objects that exist from the start. -/
def OBJECT := 0
def FUNCTION := 1
def ARRAY := 2
def ITERATOR := 3
def PROMISE := 4
def ERROR := 5
def STRING := 6
def GLOBAL := 7

def new (o : Obj) : E Val := do
  let h ← get
  set { h with objs := h.objs.push o }
  return .ref h.objs.size

def obj (v : Val) : E Obj := do
  match v with
  | .ref n => return (← get).objs[n]!
  | _ => bad "no object"

def upd (v : Val) (f : Obj → Obj) : E Unit := do
  match v with
  | .ref n => modify fun h => { h with objs := h.objs.modify n f }
  | _ => bad "no object"

def newError (name msg : String) : E Val := do
  let h ← get
  let proto := match h.objs[GLOBAL]!.props.lookup name with
    | some (.data (.ref c) _) => match h.objs[c]!.props.lookup "prototype" with
      | some (.data p _) => p
      | _ => .ref ERROR
    | _ => .ref ERROR
  new { body := .error, proto, props := [("name", .data (.str name) false), ("message", .data (.str msg) false)] }

def fail {α : Type} (name msg : String) : E α := do throw (.thrown (← newError name msg))

def newArray (es : Array (Option Val)) : E Val := new { body := .array es, proto := .ref ARRAY }

def native (name : String) (bound : List Val := []) : E Val :=
  new { body := .native name bound, proto := .ref FUNCTION }

def newPromise : E Val := new { body := .promise .pending [], proto := .ref PROMISE }

def isFn (v : Val) : E Bool := do
  match v with
  | .ref _ => match (← obj v).body with
    | .fn .. | .native .. | .cls .. => return true
    | _ => return false
  | _ => return false

def isObject (v : Val) : Bool := match v with | .ref _ => true | _ => false

def strictEq : Val → Val → Bool
  | .undef, .undef | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .ref a, .ref b => a == b
  | _, _ => false

/-! ## Texts -/

/-- Number::toString for the numbers of the tests: integers, and fractions with at most six digits. -/
def numText (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then (if x > 0 then "Infinity" else "-Infinity")
  else if x == x.floor && x.abs < 1e18 then
    let n := x.abs.toUInt64.toNat
    if x < 0 then "-" ++ toString n else toString n
  else (toString x).dropEndWhile (· == '0') |>.toString

def numOfText (s : String) : Float :=
  let s := (s.trimAscii.toString).replace "_" ""
  if s.isEmpty then 0 else
  let (neg, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  let r : Float := if s == "Infinity" then 1.0 / 0.0 else
    match s.splitOn "." with
    | [a] => match a.toNat? with | some n => n.toFloat | none => 0.0 / 0.0
    | [a, b] => match (if a.isEmpty then some 0 else a.toNat?), b.toNat? with
      | some n, some m => n.toFloat + m.toFloat / (10 ^ b.length).toFloat
      | _, _ => 0.0 / 0.0
    | _ => 0.0 / 0.0
  if neg then -r else r

def index? (k : String) : Option Nat := match k.toNat? with
  | some n => if toString n = k then some n else none
  | none => none

/-! ## Signals -/

def getSig (n : Nat) : E Sig := do
  match (← get).objs[n]!.body with
  | .sig s => return s
  | _ => bad "no signal"

def setSig (n : Nat) (s : Sig) : E Unit := upd (.ref n) fun o => { o with body := .sig s }

def tick : E Nat := do
  let h ← get
  set { h with clock := h.clock + 1 }
  return h.clock

def track (n : Nat) (ver : Nat) : E Unit := modify fun h =>
  if h.frame.tracking then { h with frame := { h.frame with deps := (n, ver) :: h.frame.deps.filter (·.1 != n) } } else h

/-- A source has changed. -/
def bump (n : Nat) : E Unit := do
  let s ← getSig n
  setSig n { s with ver := ← tick }
  modify fun h => if h.dirty then h else { h with dirty := true, jobs := h.jobs ++ [.flush] }

/-- The source of the key `k` of the state proxy `v` is read. -/
def trackKey (v : Val) (k : String) : E Unit := do
  let o ← obj v
  match o.sigs with
  | none => pure ()
  | some ss => match ss.find? (·.1 == k) with
    | some (_, n) => track n (← getSig n).ver
    | none =>
      if (← get).frame.tracking then
        if let .ref n ← new { body := .sig {} } then
          upd v fun o => { o with sigs := some ((k, n) :: ss) }
          track n 0

def bumpKey (v : Val) (k : String) : E Unit := do
  match (← obj v).sigs with
  | none => pure ()
  | some ss => match ss.find? (·.1 == k) with
    | some (_, n) => bump n
    | none => pure ()

/-- The state proxy of `v`: its properties are copied when it is made, so the host does not show a later write to the
  object that was given to `$state`. `seen` pairs the objects that are being converted with their proxies. -/
partial def proxyIn (seen : List (Nat × Nat)) (v : Val) : E Val := do
  let .ref n := v | return v
  if let some p := seen.lookup n then return .ref p
  let o ← obj v
  if o.sigs.isSome then return v
  let isPlain := match o.body, o.proto with
    | .plain, .ref 0 | .plain, .null | .array _, .ref 2 => true
    | _, _ => false
  if !isPlain then return v
  let p ← new { o with sigs := some [], origin := some v }
  let .ref m := p | return p
  let seen := (n, m) :: seen
  let ps ← o.props.mapM fun (k, q) => do
    match q with
    | .data w e => return (k, Prop'.data (← proxyIn seen w) e)
    | q => return (k, q)
  let body ← match o.body with
    | .array es => .array <$> es.mapM fun
      | some w => some <$> proxyIn seen w
      | none => pure none
    | body => pure body
  upd p fun x => { x with props := ps, body }
  return p

/-- Unwrap (sec-createstateproxy), and whether the value is a state proxy. -/
def unwrap (v : Val) : E (Val × Bool) := do
  match v with
  | .ref _ => match (← obj v).origin with
    | some w => return (w, true)
    | none => return (v, false)
  | v => return (v, false)

/-- A warning of development mode. -/
def warn (code : String) : E Unit := modify fun h => { h with warnings := h.warnings ++ [code] }

/-- CreateStateProxy: a plain object or an array gets a state proxy, whose properties are such values. -/
def proxy (v : Val) : E Val := proxyIn [] v

/-- The value of a JSON text (the default export of a JSON module, ECMA-262 16.2.1.8). -/
partial def ofJson : Lean.Json → E Val
  | .null => return .null
  | .bool b => return .bool b
  | .num n => return .num n.toFloat
  | .str s => return .str s
  | .arr xs => do new { body := .array (← xs.mapM fun x => some <$> ofJson x), proto := .ref ARRAY }
  | .obj ps => do
    let ps ← ps.toList.mapM fun (k, v) => do return (k, Prop'.data (← ofJson v) true)
    new { proto := .ref OBJECT, props := ps }

/-! ## The operations -/

/-- An own property. -/
def own (v : Val) (k : String) : E (Option Prop') := do
  let o ← obj v
  match o.body with
  | .array es =>
    if k = "length" then return some (.data (.num es.size.toFloat) false)
    match index? k with
    | some i => return (es[i]?.join).map fun v => .data v true
    | none => return o.props.lookup k
  | .fn a _ =>
    match o.props.lookup k with
    | some p => return some p
    | none => return if k = "name" then some (.data (.str a.name) false)
        else if k = "length" then some (.data (.num a.len.toFloat) false) else none
  | _ => return o.props.lookup k

def setProp (ps : List (String × Prop')) (k : String) (p : Prop') : List (String × Prop') :=
  if ps.any (·.1 == k) then ps.map fun q => if q.1 == k then (k, p) else q else ps ++ [(k, p)]

/-- Integer keys first and in order, then the others in the order of their creation. -/
def order (ks : List String) : List String :=
  let is := ks.filterMap index?
  (is.mergeSort).map toString ++ ks.filter fun k => (index? k).isNone

mutual

/-- Performs a behavior until its end or its suspension. -/
partial def exec (t : Tr Val) : E Res := do
  match t with
  | .done v => return .done v
  | .fail x => throw (.thrown x)
  | .stuck => bad "the bound of the loops"
  | .func a sem k =>
    let f ← new { body := .fn a sem, proto := .ref FUNCTION }
    if a.gen || a.role matches .normal then
      let p ← new { proto := .ref (if a.gen then ITERATOR else OBJECT) }
      if !a.gen then upd p fun o => { o with props := [("constructor", .data f false)] }
      upd f fun o => { o with props := [("prototype", .data p false)] }
    exec (k f)
  | .op o as k =>
    match o, as with
    | .await, [v] => return .await v k
    | .yield, [v] => return .yield v k
    | .yieldAll, [v] =>
      let it ← prim (.iterator false) [v]
      exec (yieldAll (← get).bound it k)
    | .start, _ => return .start k
    | .linked, _ => return .linked k
    | _, _ =>
      let r ← (fun h => match (prim o as).run h with
        | (.ok v, h) => (.ok (.ok v), h)
        | (.error (.thrown x), h) => (.ok (.thr x), h)
        | (.error e, h) => (.error e, h) : E (Ans Val))
      exec (k r)
where
  /-- `yield*`, with `next` only. -/
  yieldAll : Nat → Val → Cont → Tr Val
    | 0, _, _ => .stuck
    | n + 1, it, k => .op .iterNext [it] fun
      | .ok r => .op .iterDone [r] fun
        | .ok d => .op .iterValue [r] fun
          | .ok v => if d.truthy then k (.ok v) else .op .yield [v] fun
            | .ok _ => yieldAll n it k
            | a => k a
          | a => k a
        | a => k a
      | a => k a

/-- A call. -/
partial def call (f this : Val) (args : List Val) : E Val := do
  if !(← isFn f) then fail "TypeError" "not a function"
  let l ← new { body := .list (args.map some).toArray }
  match (← obj f).body with
  | .native n bound => nativeCall n bound this args
  | .cls .. => fail "TypeError" "a class without new"
  | .fn a sem => invoke f a sem (some this) l .undef
  | _ => bad "call"

/-- The behavior of a call of a function is performed: a generator is created, an async function gives a promise. -/
partial def invoke (f : Val) (a : FnAttr) (sem : Call Val → Tr Val) (this : Option Val) (l nt : Val) : E Val := do
  let t := sem ⟨f, this, l, nt⟩
  if a.gen then
    if a.async then bad "async generator"
    match ← exec t with
    | .start k =>
      let p ← getProp f "prototype"
      new { body := .gen (.start k), proto := p }
    | _ => bad "generator"
  else if a.async then
    let p ← newPromise
    let start : Tr Val := t
    settleBy p (do
      match ← exec start with
      | .start k => exec (k (.ok .undef))
      | r => return r)
    return p
  else match ← exec t with
    | .done v => return v
    | _ => bad "suspended"

/-- The promise `p` gets the result of `r`; if it is suspended at an `await`, the rest waits for the operand. -/
partial def settleBy (p : Val) (r : E Res) : E Unit := do
  let r : Except Val Res ← fun h => match r.run h with
    | (.ok v, h) => (.ok (.ok v), h)
    | (.error (.thrown x), h) => (.ok (.error x), h)
    | (.error e, h) => (.error e, h)
  match r with
  | .ok (.done v) => resolve p v
  | .ok (.await v k) => subscribe (← toPromise v) (.resume k p)
  | .ok _ => bad "suspended"
  | .error x => settle p (.err x)

partial def toPromise (v : Val) : E Val := do
  if let .ref _ := v then
    if let .promise .. := (← obj v).body then return v
  let p ← newPromise
  resolve p v
  return p

partial def resolve (p v : Val) : E Unit := do
  if let .ref _ := v then
    if let .promise .. := (← obj v).body then
      subscribe v (.link p)
      return
  settle p (.ok v)

partial def settle (p : Val) (s : PState) : E Unit := do
  if let .promise .pending rs := (← obj p).body then
    upd p fun o => { o with body := .promise s [] }
    modify fun h => { h with jobs := h.jobs ++ rs.map (.react · s) }

partial def subscribe (p : Val) (r : Reaction) : E Unit := do
  match (← obj p).body with
  | .promise .pending rs => upd p fun o => { o with body := .promise .pending (rs ++ [r]) }
  | .promise s _ => modify fun h => { h with jobs := h.jobs ++ [.react r s] }
  | _ => bad "no promise"

/-- [[Construct]]. -/
partial def construct (f : Val) (args : List Val) (nt : Val) : E Val := do
  if !(← isFn f) then fail "TypeError" "not a constructor"
  let l ← new { body := .list (args.map some).toArray }
  let fo ← obj f
  match fo.body with
  | .native n _ => do
    let o ← match n with
      | "Error" | "TypeError" =>
        let o ← newError n ""
        if let some v := args.head? then
          let m ← toStr v
          upd o fun x => { x with props := setProp x.props "message" (.data m false) }
        pure o
      | "Promise" =>
        let p ← newPromise
        let _ ← call (args.headD .undef) .undef [← native "resolve" [p], ← native "reject" [p]]
        pure p
      | "Array" => newArray (args.map some).toArray
      | "Object" => new { proto := .ref OBJECT }
      | _ => fail "TypeError" "not a constructor"
    if !strictEq nt f then upd o fun x => { x with proto := .undef }
    if !strictEq nt f then
      let p ← getProp nt "prototype"
      upd o fun x => { x with proto := p }
    return o
  | .fn a sem =>
    if !(a.role matches .normal) || a.async || a.gen then fail "TypeError" "not a constructor"
    let o ← new { proto := ← getProp nt "prototype" }
    let r ← invoke f a sem (some o) l nt
    return if isObject r then r else o
  | .cls derived c _ _ _ =>
    if derived then
      match c with
      | none =>
        let o ← construct fo.proto args nt
        initFields f o
        return o
      | some c =>
        modify fun h => { h with ctors := .undef :: h.ctors }
        let r ← runCtor c l
        let h ← get
        let o := h.ctors.headD .undef
        set { h with ctors := h.ctors.tail }
        if isObject r then return r
        if !isObject o then fail "ReferenceError" "this"
        return o
    else
      let o ← new { proto := ← getProp nt "prototype" }
      initFields f o
      match c with
      | none => return o
      | some c =>
        let .fn a sem := (← obj c).body | bad "constructor"
        let r ← invoke f a sem (some o) l nt
        return if isObject r then r else o
  | _ => bad "construct"
where
  runCtor (c l : Val) : E Val := do
    let .fn a sem := (← obj c).body | bad "constructor"
    invoke f a sem none l nt

/-- InitializeInstanceElements. -/
partial def initFields (f o : Val) : E Unit := do
  let .cls _ _ fields _ ms := (← obj f).body | pure ()
  upd o fun x => { x with privs := ms ++ x.privs }
  for (k, i) in fields do defField o k i

partial def defField (o k i : Val) : E Unit := do
  let v ← if i matches .undef then pure .undef else call i o []
  match k with
  | .str k => define o k (.data v true)
  | .ref n => upd o fun x => { x with privs := (n, .data v true) :: x.privs }
  | _ => bad "key"

partial def define (o : Val) (k : String) (p : Prop') : E Unit := do
  match (← obj o).body, index? k, p with
  | .array _, some _, .data v _ => setOwn o k v
  | _, _, _ => upd o fun x => { x with props := setProp x.props k p }

/-- The property `k` of an object, a string or a number, with the receiver `r`. -/
partial def lookup (v : Val) (k : String) (r : Val) : E Val := do
  match v with
  | .undef | .null => return .undef
  | .str s =>
    if k = "length" then return .num s.length.toFloat
    match index? k with
    | some i => return (s.toList[i]?).elim .undef fun c => .str c.toString
    | none => lookup (.ref STRING) k r
  | .num _ | .bool _ => lookup (.ref OBJECT) k r
  | .ref _ =>
    let o ← obj v
    if let .ns m := o.body then return ← readExport m k
    trackKey v k
    match ← own v k with
    | some (.data w _) => return w
    | some (.acc g _ _) => match g with | some g => call g r [] | none => return .undef
    | none => lookup o.proto k r

partial def getProp (v : Val) (k : String) : E Val := do
  if v.isNullish then fail "TypeError" s!"{k} of undefined"
  lookup v k v

/-- The own property `k` of `o`, without setters. The new values of a state proxy are proxied. -/
partial def setOwn (o : Val) (k : String) (v : Val) : E Unit := do
  let x ← obj o
  let v ← if x.sigs.isSome then proxy v else pure v
  let old ← own o k
  match x.body with
  | .array es =>
    if k = "length" then
      let .num n := v | bad "length"
      let n := n.toUInt64.toNat
      for i in [n:es.size] do bumpKey o (toString i)
      upd o fun x => { x with body := .array (if n ≤ es.size then es.extract 0 n else es ++ Array.replicate (n - es.size) none) }
      if n != es.size then bumpKey o "length"; bumpKey o "%keys"
    else match index? k with
      | some i =>
        let es' := if i < es.size then es.set! i (some v) else (es ++ Array.replicate (i - es.size) none).push (some v)
        upd o fun x => { x with body := .array es' }
        if es'.size != es.size then bumpKey o "length"
      | none => upd o fun x => { x with props := setProp x.props k (.data v true) }
  | _ => upd o fun x => { x with props := setProp x.props k (.data v (match old with | some (.data _ e) => e | _ => true)) }
  match old with
  | some (.data w _) => if !strictEq w v then bumpKey o k
  | _ => bumpKey o k; bumpKey o "%keys"

/-- [[Set]] on the receiver `r`, searched from `v` on. -/
partial def assign (v : Val) (k : String) (w r : Val) : E Unit := do
  match v with
  | .ref _ => match ← own v k with
    | some (.acc _ s _) => match s with
      | some s => let _ ← call s r [w]
      | none => fail "TypeError" s!"{k} has only a getter"
    | some (.data ..) => setOwn r k w
    | none => assign (← obj v).proto k w r
  | _ => setOwn r k w

/-- The own enumerable keys. -/
partial def keys (v : Val) : E (List String) := do
  match v with
  | .str s => return (List.range s.length).map toString
  | .ref _ =>
    let o ← obj v
    trackKey v "%keys"
    match o.body with
    | .ns m => return (← exportNames m).mergeSort (fun a b => a ≤ b)
    | .array es => return ((List.range es.size).filter fun i => (es[i]?.join).isSome).map toString ++ o.props.map (·.1)
    | _ => return order <| (o.props.filter fun p => !p.1.startsWith "@@" && match p.2 with
      | .data _ e | .acc _ _ e => e).map (·.1)
  | _ => return []

partial def toKey (v : Val) : E Val := do
  match v with
  | .str _ => return v
  | _ => toStr v

partial def keyText (v : Val) : E String := do
  match ← toKey v with
  | .str k => return k
  | _ => bad "key"

partial def toPrim (v : Val) (number : Bool := false) : E Val := do
  match v with
  | .ref _ =>
    for m in if number then ["valueOf", "toString"] else ["toString", "valueOf"] do
      let f ← lookup v m v
      if ← isFn f then
        let r ← call f v []
        if !isObject r then return r
    fail "TypeError" "no primitive"
  | v => return v

partial def toStr (v : Val) : E Val := do
  match v with
  | .undef => return .str "undefined"
  | .null => return .str "null"
  | .bool b => return .str (toString b)
  | .num x => return .str (numText x)
  | .str _ => return v
  | .ref _ => toStr (← toPrim v)

partial def text (v : Val) : E String := do
  match ← toStr v with
  | .str s => return s
  | _ => return ""

partial def toNum (v : Val) : E Float := do
  match v with
  | .undef => return 0.0 / 0.0
  | .null => return 0
  | .bool b => return if b then 1 else 0
  | .num x => return x
  | .str s => return numOfText s
  | .ref _ => toNum (← toPrim v true)

/-- The text of `log` in the tests: the entries of arrays and plain objects are written out. -/
partial def showVal (v : Val) : E String := do
  match v with
  | .ref _ =>
    if ← isFn v then return "[function]"
    let o ← obj v
    match o.body with
    | .promise .. => return "[promise]"
    | .error => return (← text (← getProp v "name")) ++ "!"
    | .array _ =>
      let n ← toNum (← getProp v "length")
      let ts ← (List.range n.toUInt64.toNat).mapM fun i => do showVal (← getProp v (toString i))
      return "[" ++ ", ".intercalate ts ++ "]"
    | _ =>
      let ts ← (← keys v).mapM fun k => do return k ++ ": " ++ (← showVal (← getProp v k))
      return "{" ++ ", ".intercalate ts ++ "}"
  | v => text v

partial def looseEq (a b : Val) : E Bool := do
  match a, b with
  | .undef, .null | .null, .undef => return true
  | .undef, _ | .null, _ | _, .undef | _, .null => return strictEq a b
  | .ref _, .ref _ => return strictEq a b
  | .str _, .str _ => return strictEq a b
  | _, _ => return (← toNum a) == (← toNum b)

partial def instanceOf (v f : Val) : E Bool := do
  if !(← isFn f) then fail "TypeError" "instanceof"
  let p ← getProp f "prototype"
  let rec up (v : Val) : E Bool := do
    match v with
    | .ref _ =>
      let q := (← obj v).proto
      if strictEq q p then return true
      up q
    | _ => return false
  up v

partial def binary (o : String) (a b : Val) : E Val := do
  let cmp (f : Float → Float → Bool) (g : String → String → Bool) : E Val := do
    match ← toPrim a true, ← toPrim b true with
    | .str x, .str y => return .bool (g x y)
    | x, y => return .bool (f (← toNum x) (← toNum y))
  let int (f : Int → Int → Int) : E Val := do
    let i (x : Float) : Int := if x < 0 then -(x.abs.toUInt64.toNat : Int) else (x.toUInt64.toNat : Int)
    let r := f (i (← toNum a)) (i (← toNum b))
    return .num (Float.ofInt r)
  match o with
  | "===" => return .bool (strictEq a b)
  | "!==" => return .bool (!strictEq a b)
  | "==" => return .bool (← looseEq a b)
  | "!=" => return .bool (!(← looseEq a b))
  | "+" => match ← toPrim a true, ← toPrim b true with
    | .str x, y => return .str (x ++ (← text y))
    | x, .str y => return .str ((← text x) ++ y)
    | x, y => return .num ((← toNum x) + (← toNum y))
  | "-" => return .num ((← toNum a) - (← toNum b))
  | "*" => return .num ((← toNum a) * (← toNum b))
  | "/" => return .num ((← toNum a) / (← toNum b))
  | "%" =>
    let x ← toNum a
    let y ← toNum b
    let q := (x / y)
    return .num (x - y * (if q < 0 then q.ceil else q.floor))
  | "**" => return .num (Float.pow (← toNum a) (← toNum b))
  | "<" => cmp (· < ·) (· < ·)
  | ">" => cmp (· > ·) (fun x y => y < x)
  | "<=" => cmp (· ≤ ·) (fun x y => !(y < x))
  | ">=" => cmp (· ≥ ·) (fun x y => !(x < y))
  | "|" => int fun x y => (x.toNat ||| y.toNat : Nat)
  | "&" => int fun x y => (x.toNat &&& y.toNat : Nat)
  | "^" => int fun x y => (x.toNat ^^^ y.toNat : Nat)
  | "<<" => int fun x y => x * 2 ^ y.toNat
  | ">>" => int fun x y => x / 2 ^ y.toNat
  | "instanceof" => return .bool (← instanceOf a b)
  | "in" =>
    let k ← keyText a
    let rec up (v : Val) : E Bool := do
      match v with
      | .ref _ =>
        trackKey v k
        if (← own v k).isSome then return true
        up (← obj v).proto
      | _ => return false
    return .bool (← up b)
  | _ => bad s!"operator {o}"

partial def listOf (l : Val) : E (List Val) := do
  match (← obj l).body with
  | .list es => return es.toList.map (·.getD .undef)
  | _ => bad "no list"

/-- The values of an iterable. -/
partial def drain (it : Val) : E (List Val) := do
  let r ← prim .iterNext [it]
  if (← prim .iterDone [r]).truthy then return []
  let v ← prim .iterValue [r]
  return v :: (← drain it)

partial def values (v : Val) : E (List Val) := do drain (← prim (.iterator false) [v])

/-- One step of a generator. -/
partial def resume (g : Val) (a : Ans Val) : E Val := do
  let result (v : Val) (d : Bool) : E Val :=
    new { proto := .ref OBJECT, props := [("value", .data v true), ("done", .data (.bool d) true)] }
  let .gen s := (← obj g).body | fail "TypeError" "no generator"
  let go (t : Tr Val) : E Val := do
    upd g fun o => { o with body := .gen .running }
    let r : Except Stop Res ← fun h => match (exec t).run h with
      | (.ok v, h) => (.ok (.ok v), h)
      | (.error e, h) => (.ok (.error e), h)
    match r with
    | .ok (.yield v k) => upd g fun o => { o with body := .gen (.suspended k) }; result v false
    | .ok (.done v) => upd g fun o => { o with body := .gen .done }; result v true
    | .ok _ => bad "suspended"
    | .error e => upd g fun o => { o with body := .gen .done }; throw e
  let over : E Val := do
    upd g fun o => { o with body := .gen .done }
    match a with
    | .ok _ => result .undef true
    | .rtn v => result v true
    | .thr x => throw (.thrown x)
  match s with
  | .running => fail "TypeError" "running"
  | .done => over
  | .start k => match a with | .ok _ => go (k (.ok .undef)) | _ => over
  | .suspended k => go (k a)

-- The runtime of Svelte

/-- `act` with the reads recorded in the frame `f`; the frame at the end. -/
partial def inFrame {α : Type} (f : Frame) (act : E α) : E (Except Stop α × Frame) := fun h =>
  let old := h.frame
  match act.run { h with frame := f } with
  | (r, h') => (.ok (r, h'.frame), { h' with frame := old })

/-- Whether something that was read has another version now. -/
partial def stale (deps : List (Nat × Nat)) : E Bool := do
  for (n, v) in deps.reverse do
    refresh n
    if (← getSig n).ver != v then return true
  return false

/-- The value of a derived is made current. -/
partial def refresh (n : Nat) : E Unit := do
  let s ← getSig n
  match s.fn with
  | none => pure ()
  | some f =>
    let h ← get
    if s.async || h.frame.teardown && s.computed then return
    if h.server then
      if s.assigned then return
    else if s.computed && !(← stale s.deps) then return
    let (r, fr) ← inFrame { tracking := true, inDerived := true } (call f .undef [])
    match r with
    | .error e => throw e
    | .ok v =>
      let s ← getSig n
      let ver ← if s.computed && strictEq s.val v then pure s.ver else tick
      setSig n { s with val := v, ver, deps := fr.deps, computed := true }

partial def getSignal (v : Val) : E Val := do
  let .ref n := v | bad "no signal"
  refresh n
  let s ← getSig n
  track n s.ver
  let h ← get
  return if h.frame.teardown then (h.old.lookup n).getD s.val else s.val

partial def newEffect (f : Val) (pre : Bool) (eager : Bool := false) : E Unit := do
  let h ← get
  match h.frame.effect with
  | none => fail "Error" "effect_orphan"
  | some p =>
    set { h with effs := h.effs.push { fn := f, pre, eager, parent := some p }
                 dirty := true, jobs := if h.dirty then h.jobs else h.jobs ++ [Job.flush] }

/-- The effects inside the effect `i` are destroyed, and its teardown function is called. -/
partial def clear (i : Nat) : E Unit := do
  for j in [0:(← get).effs.size] do
    let e := (← get).effs[j]!
    if e.parent == some i && e.alive then
      clear j
      modify fun h => { h with effs := h.effs.modify j fun e => { e with alive := false } }
  let t := (← get).effs[i]!.teardown
  modify fun h => { h with effs := h.effs.modify i fun e => { e with teardown := .undef } }
  if ← isFn t then
    let (r, _) ← inFrame { tracking := false, teardown := true } (call t .undef [])
    if let .error e := r then throw e

partial def runEffect (i : Nat) : E Unit := do
  clear i
  let e := (← get).effs[i]!
  modify fun h => { h with effs := h.effs.modify i fun e => { e with ran := true } }
  let (r, fr) ← inFrame { tracking := true, effect := some i } (call e.fn .undef [])
  modify fun h => { h with effs := h.effs.modify i fun e => { e with deps := fr.deps } }
  match r with
  | .error e => throw e
  | .ok v => modify fun h => { h with effs := h.effs.modify i fun e => { e with teardown := v } }

partial def flush : E Unit := do
  modify fun h => { h with dirty := false }
  for _ in [0:200] do
    let mut next : Option Nat := none
    for pre in [true, false] do
      for i in [0:(← get).effs.size] do
        let e := (← get).effs[i]!
        if next.isNone && e.alive && e.pre == pre && !(e.fn matches .undef) then
          if !e.ran || (← stale e.deps) then next := some i
    match next with
    | none => modify fun h => { h with old := [] }; return
    | some i => runEffect i
  bad "effect_update_depth_exceeded"

/-- The callbacks of `$inspect` run when a value has changed. -/
partial def runEager : E Unit := do
  for i in [0:(← get).effs.size] do
    let e := (← get).effs[i]!
    if e.eager && e.alive && (!e.ran || (← stale e.deps)) then runEffect i

partial def snapshot (v : Val) : E Val := do
  match v with
  | .ref _ => match (← obj v).body with
    | .array es => newArray (← (List.range es.size).toArray.mapM fun i => do
        return some (← snapshot (← getProp v (toString i))))
    | .plain => match (← obj v).proto with
      | .ref 0 | .null =>
        let ps ← (← keys v).mapM fun k => do return (k, Prop'.data (← snapshot (← getProp v k)) true)
        new { proto := .ref OBJECT, props := ps }
      | _ => return v
    | _ => return v
  | v => return v

partial def rtOp (o : RtOp) (as : List Val) : E Val := do
  let a := as.headD .undef
  let b := as.getD 1 .undef
  let sig (s : Sig) : E Val := new { body := .sig s }
  match o with
  | .source => sig { val := a }
  | .proxy => proxy a
  | .get => getSignal a
  | .set =>
    let .ref n := a | bad "no signal"
    let s ← getSig n
    if (← get).frame.inDerived then fail "Error" "state_unsafe_mutation"
    modify fun h => { h with old := if (h.old.lookup n).isSome then h.old else (n, s.val) :: h.old }
    if !strictEq s.val b then
      setSig n { s with val := b }
      bump n
      runEager
    return b
  | .derived => sig { fn := some a }
  | .assignDerived =>
    let .ref n := a | bad "no signal"
    refresh n
    let s ← getSig n
    setSig n { s with val := b, assigned := true }
    if !strictEq s.val b then
      bump n
      runEager
    return b
  | .asyncDerived =>
    -- the value of the promise of the function; the tests do not change what it reads
    -- a module is no step of an instance script (async.derived.orphan, async.derived.server-module)
    if !(← get).server then fail "Error" "async_derived_orphan"
    let s ← sig { fn := some a, async := true, computed := true }
    let p ← newPromise
    subscribe (← toPromise (← call a .undef [])) (.handler (← native "asyncValue" [s]) .undef p)
    return p
  | .save => return a
  | .restore | .tracked | .resumed | .trackedIter => return a
  | .effect => newEffect a false; return .undef
  | .effectPre => newEffect a true; return .undef
  | .effectRoot =>
    let h ← get
    set { h with effs := h.effs.push { fn := .undef, ran := true } }
    let i := h.effs.size
    let (r, _) ← inFrame { tracking := false, effect := some i } (call a .undef [])
    match r with
    | .error e => throw e
    | .ok v => modify fun h => { h with effs := h.effs.modify i fun e => { e with teardown := v } }
    native "destroy" [.num i.toFloat]
  | .noRoot => native "noop"
  | .tracking => return .bool (← get).frame.tracking
  | .pending =>
    let fr := (← get).frame
    if fr.effect.isNone && !fr.tracking then fail "Error" "effect_pending_outside_reaction"
    return .num 0
  | .snapshot _ => snapshot a
  | .eager => call a .undef []
  | .inspectWith =>
    newEffect (← native "inspect" [a, b, ← new { body := .cell "" none }]) false true
    runEager
    return .undef
  | .inspectServer true =>
    let _ ← call a .undef (.str "init" :: (← values b))
    return .undef
  | .trace => return .undef
  | .logged _ =>
    -- `a` is the list of the arguments
    let .list vs := (← obj a).body | bad "no list"
    if ← vs.anyM fun v => return (← unwrap (v.getD .undef)).2 then warn "console_log_state"
    return .undef
  | .equals o =>
    let r ← binary o a b
    if !strictEq r (← binary o (← unwrap a).1 (← unwrap b).1) then warn "state_proxy_equality_mismatch"
    return r
  | .assigned =>
    let k ← keyText b
    let v := as.getD 2 .undef
    assign a k v a
    runEager
    let now ← getProp a k
    if !strictEq now v && isObject now then
      if (← obj now).sigs.isSome then warn "assignment_value_stale"
    return .undef
  | .toList n rest =>
    let it ← prim (.iterator false) [a]
    let vs ← if rest then drain it else (List.range n).mapM fun _ => prim .iterItem [it]
    if !rest then let _ ← prim (.iterEnd false) [it]
    newArray (vs.map some).toArray
  | .item i => getProp a (toString i)
  | .slice i => newArray (((← values a).drop i).map some).toArray
  | _ => bad s!"runtime {repr o}"

-- Modules

partial def findModule (r : Request) : E (Option Nat) := do
  return (← get).mods.findIdx? (·.name == r.spec)

partial def exportNames (m : Nat) : E (List String) := do
  let x := (← get).mods[m]!
  let mut ns := x.exports.map (·.1) ++ x.indirect.map (·.1)
  for s in x.stars do
    if let some i ← findModule s then
      ns := ns ++ (← exportNames i).filter fun n => n != "default" && !ns.contains n
  return ns

partial def readImport (m : Nat) (i : Imported) : E Val := do
  match i with
  | .name n _ => readExport m n
  | .default_ => readExport m "default"
  | .namespace_ => new { body := .ns m }

partial def readExport (m : Nat) (n : String) : E Val := do
  let x := (← get).mods[m]!
  match x.exports.lookup n with
  | some f => call f .undef []
  | none => match x.indirect.lookup n with
    | some (s, i) => match ← findModule s with
      | some j => readImport j i
      | none => builtin s.spec i
    | none =>
      for s in x.stars do
        if let some j ← findModule s then
          if (← exportNames j).contains n then return ← readExport j n
      return .undef

/-- What `svelte` and `./log.js` export. -/
partial def builtin (m : String) (i : Imported) : E Val := do
  match m, i with
  | "svelte", .name n _ => if ["flushSync", "untrack"].contains n then native n else bad s!"import {n}"
  | "./log.js", .name "log" _ => native "log"
  | _, _ => bad s!"module {m}"

/-- The module `m` and the modules that it requests are linked. -/
partial def link (m : Nat) : E Unit := do
  let x := (← get).mods[m]!
  if x.linking then return
  modify fun h => { h with mods := h.mods.modify m fun x => { x with linking := true, requests := x.code.requests } }
  for r in x.code.requests do
    if let some i ← findModule r then link i
  modify fun h => { h with ctors := .num m.toFloat :: h.ctors }
  match ← exec (evMod x.info (← get).bound x.code) with
  | .linked k =>
    modify fun h => { h with ctors := h.ctors.tail, mods := h.mods.modify m fun x => { x with rest := some k } }
  | _ => bad "link"

partial def evaluate (m : Nat) : E Unit := do
  let x := (← get).mods[m]!
  if x.evaluated then return
  modify fun h => { h with mods := h.mods.modify m fun x => { x with evaluated := true } }
  for r in x.requests do
    if let some i ← findModule r then evaluate i
  let some k := x.rest | bad "evaluate"
  let p ← newPromise
  settleBy p (exec (k (.ok .undef)))
  -- a module that waits is completed before the modules that import it
  if let .promise .pending _ := (← obj p).body then drainJobs
  match (← obj p).body with
  | .promise (.err x) _ => throw (.thrown x)
  | .promise .pending _ => bad "a module that is never completed"
  | _ => pure ()

partial def drainJobs : E Unit := do
  match (← get).jobs with
  | [] => return
  | j :: js =>
    modify fun h => { h with jobs := js }
    match j with
    | .flush => flush
    | .react r s => match r, s with
      | .resume k p, .ok v => settleBy p (exec (k (.ok v)))
      | .resume k p, .err x => settleBy p (exec (k (.thr x)))
      | .link p, s => settle p s
      | .handler f _ p, .ok v => settleBy p (do if ← isFn f then return .done (← call f .undef [v]) else return .done v)
      | .handler _ f p, .err x => settleBy p (do if ← isFn f then return .done (← call f .undef [x]) else throw (.thrown x))
      | _, .pending => bad "pending"
    drainJobs

-- Built-in functions

partial def nativeCall (n : String) (bound : List Val) (this : Val) (args : List Val) : E Val := do
  let a := args.headD .undef
  let b := args.getD 1 .undef
  let elems : E (List Val) := do
    let n ← toNum (← getProp this "length")
    (List.range n.toUInt64.toNat).mapM fun i => getProp this (toString i)
  let rel (x : Val) (len : Nat) (d : Nat) : E Nat := do
    match x with
    | .undef => return d
    | _ =>
      let x ← toNum x
      return if x < 0 then len - min len x.abs.toUInt64.toNat else min len x.toUInt64.toNat
  match n with
  | "log" => do
    let ts ← args.mapM showVal
    modify fun h => { h with log := h.log.push (" ".intercalate ts) }
    return .undef
  | "noop" | "console.debug" | "console.info" => return .undef
  | "flushSync" =>
    let r ← if ← isFn a then call a .undef [] else pure .undef
    modify fun h => { h with jobs := h.jobs.filter fun | .flush => false | _ => true }
    flush
    return r
  | "untrack" =>
    let f := (← get).frame
    let (r, _) ← inFrame { f with tracking := false } (call a .undef [])
    match r with | .ok v => return v | .error e => throw e
  | "destroy" =>
    let .num i := bound.headD .undef | bad "destroy"
    clear i.toUInt64.toNat
    return .undef
  | "inspect" =>
    let vs ← values (← call (bound.headD .undef) .undef [])
    let vs ← vs.mapM snapshot
    let c := bound.getD 2 .undef
    let .cell _ ran := (← obj c).body | bad "inspect"
    upd c fun o => { o with body := .cell "" (some .undef) }
    let (r, _) ← inFrame { tracking := false } (do call (← call (bound.getD 1 .undef) .undef []) .undef (.str (if ran.isSome then "update" else "init") :: vs))
    match r with | .ok _ => return .undef | .error e => throw e
  | "asyncValue" =>
    let .ref n := bound.headD .undef | bad "async derived"
    setSig n { (← getSig n) with val := a, ver := ← tick }
    return bound.headD .undef
  | "asyncNext" =>
    -- CreateAsyncFromSyncIterator (ECMA-262 27.1.6)
    let r ← prim .iterNext [bound.headD .undef]
    let d ← prim .iterDone [r]
    let p ← newPromise
    subscribe (← toPromise (← prim .iterValue [r])) (.handler (← native "asyncResult" [d]) .undef p)
    return p
  | "asyncResult" => new { proto := .ref OBJECT, props := [("value", .data a true), ("done", .data (bound.headD .undef) true)] }
  | "value" => return bound.headD .undef
  | "resolve" => resolve (bound.headD .undef) a; return .undef
  | "reject" => settle (bound.headD .undef) (.err a); return .undef
  | "Promise.resolve" => toPromise a
  | "Promise.reject" =>
    let p ← newPromise
    settle p (.err a)
    return p
  | "then" =>
    let p ← newPromise
    subscribe this (.handler a b p)
    return p
  | "catch" => nativeCall "then" [] this [.undef, a]
  | "Object.keys" => do newArray ((← keys a).map fun k => some (.str k)).toArray
  | "Object.entries" => do
    let es ← (← keys a).mapM fun k => do return some (← newArray #[some (.str k), some (← getProp a k)])
    newArray es.toArray
  | "Object.is" => match a, b with
    | .num x, .num y => return .bool ((x.isNaN && y.isNaN) || (x == y && (1 / x == 1 / y)))
    | _, _ => return .bool (strictEq a b)
  | "Object.assign" => do
    for x in args.drop 1 do let _ ← prim .copyProps [a, x]
    return a
  | "Array.isArray" => match a with
    | .ref _ => return .bool ((← obj a).body matches .array _)
    | _ => return .bool false
  | "Array.from" => newArray ((← values a).map some).toArray
  | "String" => if args.isEmpty then return .str "" else toStr a
  | "Number" => return .num (← toNum a)
  | "Boolean" => return .bool a.truthy
  | "Error" | "TypeError" => construct (← native n) args (← native n)
  | "Math.max" => return .num ((← args.mapM toNum).foldl (fun x y => if y > x then y else x) (-1.0 / 0.0))
  | "toString" =>
    match this with
    | .ref _ => match (← obj this).body with
      | .array _ => nativeCall "join" [] this []
      | .error => return .str ((← text (← getProp this "name")) ++ ": " ++ (← text (← getProp this "message")))
      | .fn .. | .native .. | .cls .. => return .str "function"
      | _ => return .str "[object Object]"
    | v => toStr v
  | "valueOf" => return this
  | "call" => call this a (args.drop 1)
  | "next" => resume this (.ok a)
  | "return" => resume this (.rtn a)
  | "throw" => resume this (.thr a)
  | "iterator" => match this with
    | .str s => new { body := .strIter s.toList }
    | .ref _ => match (← obj this).body with
      | .array _ => new { body := .arrIter this 0 }
      | _ => return this
    | _ => return this
  | "push" => do
    let len := (← toNum (← getProp this "length")).toUInt64.toNat
    for (v, i) in args.zipIdx do assign this (toString (len + i)) v this
    runEager
    return .num (len + args.length).toFloat
  | "pop" => do
    let len := (← toNum (← getProp this "length")).toUInt64.toNat
    if len = 0 then return .undef
    let v ← getProp this (toString (len - 1))
    assign this "length" (.num (len - 1).toFloat) this
    return v
  | "map" => do
    let vs ← (← elems).zipIdx.mapM fun (v, i) => do return some (← call a b [v, .num i.toFloat, this])
    newArray vs.toArray
  | "forEach" => do
    for (v, i) in (← elems).zipIdx do let _ ← call a b [v, .num i.toFloat, this]
    return .undef
  | "filter" => do
    let vs ← (← elems).zipIdx.filterMapM fun (v, i) => do
      return if (← call a b [v, .num i.toFloat, this]).truthy then some (some v) else none
    newArray vs.toArray
  | "reduce" => do
    let mut r := b
    for (v, i) in (← elems).zipIdx do r ← call a .undef [r, v, .num i.toFloat, this]
    return r
  | "includes" => match this with
    | .str s => return .bool ((s.splitOn (← text a)).length > 1)
    | _ => return .bool ((← elems).any (strictEq a))
  | "join" =>
    let sep ← if a matches .undef then pure "," else text a
    return .str (sep.intercalate (← (← elems).mapM fun v => if v.isNullish then pure "" else text v))
  | "slice" => match this with
    | .str s =>
      let i ← rel a s.length 0
      let j ← rel b s.length s.length
      return .str (String.ofList ((s.toList.take j).drop i))
    | _ =>
      let es ← elems
      let i ← rel a es.length 0
      let j ← rel b es.length es.length
      newArray (((es.take j).drop i).map some).toArray
  | "concat" =>
    let mut r ← elems
    for x in args do
      r := r ++ (← if isObject x then values x else pure [x])
    newArray (r.map some).toArray
  | "toUpperCase" => match this with
    | .str s => return .str s.toUpper
    | _ => bad n
  | _ => bad s!"function {n}"

/-- The operations of ECMA-262. -/
partial def prim (o : Op) (as : List Val) : E Val := do
  match o, as with
  | .str s, _ => return .str s
  | .bool b, _ => return .bool b
  | .lit l, _ => match l with
    | .string s => return .str s
    | .number t => return .num (numOfText t)
    | .boolean b => return .bool b
    | .null => return .null
    | _ => bad "literal"
  | .newCell x, _ => new { body := .cell x none }
  | .newVar x, _ => new { body := .cell x (some .undef) }
  | .initCell, [b, v] | .initThis, [b, v] =>
    if o matches .initThis then
      if let .cell _ (some _) := (← obj b).body then fail "ReferenceError" "super() twice"
      modify fun h => { h with ctors := v :: h.ctors.tail }
    upd b fun x => { x with body := match x.body with | .cell n _ => .cell n (some v) | b => b }
    return .undef
  | .readCell, [b] => match (← obj b).body with
    | .cell _ (some v) => return v
    | .cell n none => fail "ReferenceError" s!"{n} is not initialized"
    | .importCell m i => readImport m i
    | _ => return b
  | .writeCell, [b, v] => match (← obj b).body with
    | .cell n none => fail "ReferenceError" s!"{n} is not initialized"
    | .cell n _ => upd b fun x => { x with body := .cell n (some v) }; return .undef
    | _ => fail "TypeError" "constant"
  | .getGlobal x, _ => match ← own (.ref GLOBAL) x with
    | some (.data v _) => return v
    | _ => fail "ReferenceError" s!"{x} is not defined"
  | .globalOrUndef x, _ => match ← own (.ref GLOBAL) x with
    | some (.data v _) => return v
    | _ => return .undef
  | .setGlobal x, _ => fail "ReferenceError" s!"{x} is not defined"
  | .get, [v, k] =>
    if v.isNullish then fail "TypeError" "property of undefined"
    getProp v (← keyText k)
  | .set, [v, k, w] =>
    if v.isNullish then fail "TypeError" "property of undefined"
    if isObject v then assign v (← keyText k) w v; runEager
    return .undef
  | .delete, [v, k] =>
    let k ← keyText k
    if (← own v k).isSome then
      match (← obj v).body, index? k with
      | .array es, some i => upd v fun x => { x with body := .array (es.set! i none) }
      | _, _ => upd v fun x => { x with props := x.props.filter (·.1 != k) }
      bumpKey v k
      bumpKey v "%keys"
      runEager
    return .bool true
  | .toKey, [v] => toKey v
  | .superGet, [h, k, this] => lookup (← obj h).proto (← keyText k) this
  | .superSet, [h, k, v, this] => assign (← obj h).proto (← keyText k) v this; return .undef
  | .privName n, _ => new { body := .priv n }
  | .privGet, [v, .ref p] =>
    if !isObject v then fail "TypeError" "private member"
    let some x := (← obj v).privs.lookup p | fail "TypeError" "private member"
    match x with
    | .data w _ => return w
    | .acc g _ _ => match g with | some g => call g v [] | none => fail "TypeError" "no getter"
  | .privSet, [v, .ref p, w] =>
    if !isObject v then fail "TypeError" "private member"
    let some x := (← obj v).privs.lookup p | fail "TypeError" "private member"
    match x with
    | .data .. => upd v fun o => { o with privs := o.privs.map fun q => if q.1 == p then (p, .data w true) else q }
    | .acc _ s _ =>
      let some s := s | fail "TypeError" "no setter"
      let _ ← call s v [w]
    return .undef
  | .privIn, [v, .ref p] =>
    if !isObject v then fail "TypeError" "in"
    return .bool ((← obj v).privs.lookup p).isSome
  | .unary t, [v] => match t with
    | "!" => return .bool (!v.truthy)
    | "-" => return .num (-(← toNum v))
    | "+" => return .num (← toNum v)
    | "~" => return .num (-(← toNum v) - 1)
    | _ => bad s!"operator {t}"
  | .binary t, [a, b] => binary t a b
  | .toNumeric, [v] => return .num (← toNum v)
  | .step inc, [v] => return .num ((← toNum v) + (if inc then 1 else -1))
  | .typeof, [v] => match v with
    | .undef => return .str "undefined"
    | .null => return .str "object"
    | .bool _ => return .str "boolean"
    | .num _ => return .str "number"
    | .str _ => return .str "string"
    | .ref _ => return .str (if ← isFn v then "function" else "object")
  | .toStr, [v] => toStr v
  | .listNew, _ => new { body := .list #[] }
  | .push, [l, v] => upd l (add #[some v]); return .undef
  | .pushHole, _ => upd as.head! (add #[none]); return .undef
  | .pushAll, [l, v] =>
    let vs ← values v
    upd l (add (vs.map some).toArray)
    return .undef
  | .call, [f, this, l] => call f this (← listOf l)
  | .new, [f, l] => construct f (← listOf l) f
  | .superCall, [f, nt, l] => construct (← obj f).proto (← listOf l) nt
  | .initFields, [f, o] => initFields f o; return .undef
  | .template qs, vs =>
    let ts ← vs.mapM text
    return .str (String.join (qs.zipIdx.map fun (q, i) => (q.cooked.getD "") ++ ts.getD i ""))
  | .tagObject qs _, _ =>
    let raw ← newArray (qs.map fun q => some (.str q.raw)).toArray
    let o ← newArray (qs.map fun q => some (q.cooked.elim .undef .str)).toArray
    upd o fun x => { x with props := [("raw", .data raw false)] }
    return o
  | .array, [l] =>
    let .list es := (← obj l).body | bad "list"
    newArray es
  | .object, _ => new { proto := .ref OBJECT }
  | .defProp kind _, [v, k, w] => match kind with
    | .proto => upd v fun x => { x with proto := w }; return .undef
    | .init | .method => define v (← keyText k) (.data w true); return .undef
    | .get => accessorProp v (← keyText k) (some w) none true; return .undef
    | .set => accessorProp v (← keyText k) none (some w) true; return .undef
  | .copyProps, [v, w] =>
    for k in ← keys w do define v k (.data (← getProp w k) true)
    return .undef
  | .copyRest, [v, l] =>
    let ks ← (← listOf l).mapM keyText
    let o ← new { proto := .ref OBJECT }
    for k in ← keys v do
      if !ks.contains k then define o k (.data (← getProp v k) true)
    return o
  | .classNew n, sup =>
    let up ← match sup with
      | [s] => if s matches .null then pure .null else do
        if !(← isFn s) then fail "TypeError" "class extends"
        getProp s "prototype"
      | _ => pure (.ref OBJECT)
    let f ← new { body := .cls (!sup.isEmpty) none [] [] [], proto := sup.headD (.ref FUNCTION) }
    let p ← new { proto := up, props := [("constructor", .data f false)] }
    upd f fun x => { x with props := [("name", .data (.str n) false), ("prototype", .data p false)] }
    return f
  | .protoOf, [f] => getProp f "prototype"
  | .setCtor, [f, c] =>
    upd f fun x => { x with body := match x.body with | .cls d _ a b m => .cls d (some c) a b m | b => b }
    return .undef
  | .method kind st, [f, k, g] =>
    let o ← if st then pure f else getProp f "prototype"
    match k with
    | .ref n => match kind with
      | .method => privMethod f st n fun _ => .data g true
      | .get => privMethod f st n fun | some (.acc _ s _) => .acc (some g) s true | _ => .acc (some g) none true
      | _ => privMethod f st n fun | some (.acc h _ _) => .acc h (some g) true | _ => .acc none (some g) true
    | _ => match kind with
      | .method => define o (← keyText k) (.data g false)
      | .get => accessorProp o (← keyText k) (some g) none false
      | _ => accessorProp o (← keyText k) none (some g) false
    return .undef
  | .field st _, [f, k, i] =>
    upd f fun x => { x with body := match x.body with
      | .cls d c fs ss m => if st then .cls d c fs (ss ++ [(k, i, true)]) m else .cls d c (fs ++ [(k, i)]) ss m
      | b => b }
    return .undef
  | .block, [f, g] =>
    upd f fun x => { x with body := match x.body with | .cls d c fs ss m => .cls d c fs (ss ++ [(.undef, g, false)]) m | b => b }
    return .undef
  | .classDone, [f] =>
    let .cls _ _ _ ss _ := (← obj f).body | bad "class"
    for (k, g, isField) in ss do
      if isField then defField f k g else let _ ← call g f []
    return .undef
  | .iterList, [l] => new { body := .arrIter l 0 }
  | .iterator async, [v] =>
    let f ← if v.isNullish then pure .undef else getProp v "@@iterator"
    if !(← isFn f) then fail "TypeError" "not iterable"
    let it ← call f v []
    let next ← if isObject it then lookup it "next" it else pure .undef
    let sync ← new { body := .iter next it false }
    if async then new { body := .iter (← native "asyncNext" [sync]) (← new {}) false } else return sync
  | .keys, [v] =>
    let rec up (v : Val) : E (List String) := do
      match v with
      | .ref _ => return (← keys v) ++ (← up (← obj v).proto)
      | v => keys v
    new { body := .keyIter (← up v).eraseDups v }
  | .iterNext, [i] => match (← obj i).body with
    | .iter next it _ =>
      if isObject it then
        match (← obj it).body with
        | .arrIter .. | .strIter .. => prim .iterNext [it]
        | _ =>
          let r ← call next it []
          if !isObject r then fail "TypeError" "iterator result"
          return r
      else bad "iterator"
    | .arrIter a n =>
      let (v, d) ← match (← obj a).body with
        | .list es => pure ((es[n]?.join).getD .undef, decide (es.size ≤ n))
        | _ =>
          let len := (← toNum (← getProp a "length")).toUInt64.toNat
          if n < len then pure (← getProp a (toString n), false) else pure (.undef, true)
      upd i fun x => { x with body := .arrIter a (n + 1) }
      step v d
    | .strIter cs =>
      upd i fun x => { x with body := .strIter cs.tail }
      match cs with
      | c :: _ => step (.str c.toString) false
      | [] => step .undef true
    | .keyIter ks o => match ks with
      | k :: ks =>
        upd i fun x => { x with body := .keyIter ks o }
        step (.str k) false
      | [] => step .undef true
    | _ => bad "iterator"
  | .iterDone, [r] => return .bool (← getProp r "done").truthy
  | .iterValue, [r] => getProp r "value"
  | .iterItem, [i] =>
    if let .iter _ _ true := (← obj i).body then return .undef
    let r ← prim .iterNext [i]
    if (← prim .iterDone [r]).truthy then
      upd i fun x => { x with body := match x.body with | .iter n it _ => .iter n it true | b => b }
      return .undef
    prim .iterValue [r]
  | .iterRest, [i] =>
    if let .iter _ _ true := (← obj i).body then return ← newArray #[]
    let vs ← drain i
    upd i fun x => { x with body := match x.body with | .iter n it _ => .iter n it true | b => b }
    newArray (vs.map some).toArray
  | .iterClose thrown, [i] => match (← obj i).body with
    | .iter _ it _ =>
      let f ← if isObject it then lookup it "return" it else pure .undef
      if !(← isFn f) then return .undef
      if thrown then
        let act : E Val := call f it []
        fun h => match act.run h with
          | (.error (.bad s), h) => (.error (.bad s), h)
          | (_, h) => (.ok .undef, h)
      else call f it []
    | _ => return .undef
  | .iterEnd thrown, [i] => match (← obj i).body with
    | .iter _ _ false => prim (.iterClose thrown) [i]
    | _ => return .undef
  | .coercible, [v] => if v.isNullish then fail "TypeError" "destructure" else return .undef
  | .arguments, [l, _] =>
    let .list es := (← obj l).body | bad "arguments"
    newArray es
  | .request r, _ =>
    let kind := "data:application/json,"
    if r.spec.startsWith kind then
      if r.attrs != [("type", "json")] then fail "TypeError" "import attribute"
      if (← findModule r).isNone then
        let .ok j := Lean.Json.parse (r.spec.drop kind.length).toString | bad "json"
        let f ← native "value" [← ofJson j]
        let x : Module := { name := r.spec, code := default, info := default }
        let x := { x with exports := [("default", f)], linking := true, evaluated := true }
        modify fun h => { h with mods := h.mods.push x }
      return .undef
    if (← findModule r).isNone && !["svelte", "./log.js"].contains r.spec then bad s!"module {r.spec}"
    return .undef
  | .importDyn, [l] =>
    let p ← newPromise
    settleBy p (do
      let s ← text ((← listOf l).headD .undef)
      let some m ← findModule ⟨s, []⟩ | bad s!"module {s}"
      link m
      evaluate m
      return .done (← new { body := .ns m }))
    return p
  | .importCell m i, _ => match ← findModule m with
    | some m => new { body := .importCell m i }
    | none => new { body := .cell "" (some (← builtin m.spec i)) }
  | .reexport m i n, _ => linking fun x => { x with indirect := x.indirect ++ [(n, m, i)] }; return .undef
  | .reexportAll m, _ => linking fun x => { x with stars := x.stars ++ [m] }; return .undef
  | .«export» n, [f] => linking fun x => { x with exports := x.exports ++ [(n, f)] }; return .undef
  | .rt o, as => rtOp o as
  | _, _ => bad s!"operation {repr o}"
where
  add (vs : Array (Option Val)) (x : Obj) : Obj :=
    { x with body := match x.body with | .list es => .list (es ++ vs) | b => b }
  step (v : Val) (d : Bool) : E Val :=
    new { proto := .ref OBJECT, props := [("value", .data v true), ("done", .data (.bool d) true)] }
  accessorProp (o : Val) (k : String) (g s : Option Val) (e : Bool) : E Unit := do
    match (← obj o).props.lookup k with
    | some (.acc g' s' _) => define o k (.acc (g <|> g') (s <|> s') e)
    | _ => define o k (.acc g s e)
  /-- A private method or accessor, of the class or of its instances. -/
  privMethod (f : Val) (st : Bool) (n : Nat) (p : Option Prop' → Prop') : E Unit := do
    if st then upd f fun x => { x with privs := (n, p (x.privs.lookup n)) :: x.privs.filter (·.1 != n) }
    else upd f fun x => { x with body := match x.body with
      | .cls d c fs ss m => .cls d c fs ss ((n, p (m.lookup n)) :: m.filter (·.1 != n))
      | b => b }
  /-- The module that is linked. -/
  linking (f : Module → Module) : E Unit := do
    match (← get).ctors with
    | .num m :: _ => modify fun h => { h with mods := h.mods.modify m.toUInt64.toNat f }
    | _ => bad "no module"

end

/-! ## A run -/

/-- The heap with the built-in objects. -/
def initial (mods : List Module) (bound : Nat) (server : Bool) : E Unit := do
  set { mods := mods.toArray, bound, server : H }
  for p in [Val.null, .ref OBJECT, .ref OBJECT, .ref OBJECT, .ref OBJECT, .ref OBJECT, .ref OBJECT, .null] do
    let _ ← new { proto := p }
  let methods (o : Nat) (ns : List String) : E Unit := do
    for n in ns do
      let f ← native n
      upd (.ref o) fun x => { x with props := x.props ++ [(if n = "iterator" then "@@iterator" else n, .data f false)] }
  methods OBJECT ["toString", "valueOf"]
  methods FUNCTION ["call"]
  methods ARRAY ["push", "pop", "map", "forEach", "filter", "reduce", "includes", "join", "slice", "concat", "iterator"]
  methods ITERATOR ["next", "return", "throw", "iterator"]
  methods PROMISE ["then", "catch"]
  methods STRING ["includes", "slice", "toUpperCase", "iterator"]
  let glob (n : String) (v : Val) : E Unit :=
    upd (.ref GLOBAL) fun x => { x with props := x.props ++ [(n, .data v false)] }
  let holder (n : String) (proto : Option Nat) (ms : List String) : E Unit := do
    let f ← native n
    let ps ← ms.mapM fun m => do return (m, Prop'.data (← native (n ++ "." ++ m)) false)
    let ps := match proto with
      | some p => ("prototype", Prop'.data (.ref p) false) :: ps
      | none => ps
    upd f fun x => { x with props := ps }
    if let some p := proto then upd (.ref p) fun x => { x with props := x.props ++ [("constructor", .data f false)] }
    glob n f
  -- a console whose methods write nothing that the tests read
  glob "console" (← new { proto := .ref OBJECT, props := [("debug", .data (← native "console.debug") true), ("info", .data (← native "console.info") true)] })
  holder "Object" (some OBJECT) ["keys", "entries", "is", "assign"]
  holder "Array" (some ARRAY) ["isArray", "from"]
  holder "Promise" (some PROMISE) ["resolve", "reject"]
  holder "Error" (some ERROR) []
  let te ← new { proto := .ref ERROR }
  let .ref te := te | bad "no object"
  holder "TypeError" (some te) []
  holder "Math" none ["max"]
  for n in ["String", "Number", "Boolean"] do holder n none []
  glob "undefined" .undef
  glob "NaN" (.num (0.0 / 0.0))
  glob "Infinity" (.num (1.0 / 0.0))
  let sym ← new { proto := .ref OBJECT, props := [("iterator", .data (.str "@@iterator") false)] }
  glob "Symbol" sym

/-- An operation of a test: a call of an exported function of the entry with literals, or a flush. -/
inductive TestOp where
  | call (name : String) (args : List JsLiteral)
  | flush
deriving Lean.FromJson

/-- The lines of the output so far; the output is empty then. -/
def takeLog : E (List String) := do
  let h ← get
  set { h with log := #[] }
  return h.log.toList

/-- The entry is linked and evaluated, and the operations are performed; the output of each. A line with `throws` is the
  name of an error that is not caught. -/
def run (ops : List TestOp) : E (List (List String) × List String × List String) := do
  let guarded (act : E Unit) : E Unit := do
    let r : Except Val Unit ← fun h => match act.run h with
      | (.ok _, h) => (.ok (.ok ()), h)
      | (.error (.thrown x), h) => (.ok (.error x), h)
      | (.error e, h) => (.error e, h)
    if let .error x := r then
      let t ← showVal x
      modify fun h => { h with log := h.log.push ("throws " ++ t) }
  guarded do
    link 0
    evaluate 0
  guarded drainJobs
  let mut out := [← takeLog]
  for o in ops do
    match o with
    | .flush => guarded do let _ ← nativeCall "flushSync" [] .undef []
    | .call n args => guarded do
      let vs ← args.mapM fun l => prim (.lit l) []
      let r ← call (← readExport 0 n) .undef vs
      if let .ref _ := r then
        if let .promise .. := (← obj r).body then
          drainJobs
          match (← obj r).body with
          | .promise (.err x) _ => throw (.thrown x)
          | _ => pure ()
    guarded drainJobs
    out := out ++ [← takeLog]
  return (out, (← exportNames 0).mergeSort (fun a b => a ≤ b), (← get).warnings)

/-- The run of the program with the modules `mods`, the entry first: the output, or why the run stopped. -/
def runProgram (mods : List Module) (bound : Nat) (server : Bool) (ops : List TestOp) : Except String (List (List String) × List String × List String) :=
  match (do initial mods bound server; run ops : E _).run {} with
  | (.ok r, _) => .ok r
  | (.error (.bad s), _) => .error s
  | (.error (.thrown _), _) => .error "an error"

end SvelteRender.Pkg00Front21.Host
