/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: the commands `from-store` (Pkg20StdlibReactivity08.lean), `store-consumers` (Pkg20StdlibReactivity08Sub.lean),
  `store-objects` (Pkg20StdlibReactivity08Objects.lean) and `to-store` (Pkg20StdlibReactivity08To.lean), which run the functions that the theorems are about on programs given as JSON.

  The generator tools/lean-packages/20-stdlib-reactivity-08.js runs the same programs against an implementation.
-/
import SvelteStdlib.Pkg03Scoping05Command
import SvelteStdlib.Pkg20StdlibReactivity06Command
import SvelteStdlib.Pkg20StdlibReactivity08
import SvelteStdlib.Pkg20StdlibReactivity08Sub
import SvelteStdlib.Pkg20StdlibReactivity08Objects
import SvelteStdlib.Pkg20StdlibReactivity08To

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08

open Lean (Json)

def natAt (j : Json) (i : Nat) : Except String Nat := do (← j.getArrVal? i).getNat?
def strAt (j : Json) (i : Nat) : Except String String := do (← j.getArrVal? i).getStr?
def listAt {α : Type} (f : Json → Except String α) (j : Json) (i : Nat) : Except String (List α) := do (← (← j.getArrVal? i).getArr?).toList.mapM f
def fieldList {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String (List α) := do (← j.getObjValAs? (List Json) k).mapM f
def texts (l : List String) : Json := .arr (l.map Json.str).toArray

/-! ### fromStore -/

namespace From

open Pkg20StdlibReactivity06 (Val Err Res Variant Ev St Stmt step flush init showRes showErr)

/-- A value in the code of a store: a constant, a variable, or the argument of `set`. -/
inductive Expr where
  | const (v : Val)
  | ext (x : Nat)
  | arg

/-- An instruction of a method of a store. -/
inductive SInstr where
  | run (e : Expr)
  | deliver (e : Expr)
  | state (x : Nat)
  | write (x n : Nat)
  | assign (x : Nat) (e : Expr)
  | throw (n : Nat)

def Expr.code (arg : Val) (k : Val → SCode) : Expr → SCode
  | .const v => k v
  | .ext x => .ext x k
  | .arg => k arg

def SInstr.code (arg : Val) (k : SCode) : SInstr → SCode
  | .run e => e.code arg fun v => .run v k
  | .deliver e => e.code arg fun v => .deliver v fun _ => k
  | .state x => .state x fun _ => k
  | .write x n => .write x (.num n) fun | .ok _ => k | .error _ => .throw 1
  | .assign x e => e.code arg fun v => .assign x v k
  | .throw n => .throw n

def scode (arg : Val) : List SInstr → SCode
  | [] => .ret
  | i :: l => i.code arg (scode arg l)

/-- An instruction of a function of the program: reads of a state variable, a derived, a variable that is not reactive; writes of such variables; `when x n b` performs `b` if the variable `x` is `n`;
    `untrack(b)`; a read of and an assignment to `current`; `get(store)`; `store.set(v)`. -/
inductive Instr where
  | state (x : Nat)
  | derived (d : Nat)
  | ext (x : Nat)
  | set (x n : Nat)
  | assign (x n : Nat)
  | when (x n : Nat) (b : List Instr)
  | untrack (b : List Instr)
  | current (i : Nat)
  | setCurrent (i : Nat) (v : Val)
  | get (t : Nat)
  | store (t : Nat) (v : Val)

mutual
/-- The code of an instruction, with the text so far and what follows. -/
def Instr.code (stores : Nat → Store) (acc : String) (k : String → UCode) : Instr → UCode
  | .state x => .state x fun v => k (acc ++ v.show ++ ";")
  | .derived d => .derived d fun r => k (acc ++ showRes r ++ ";")
  | .ext x => .ext x fun v => k (acc ++ v.show ++ ";")
  | .set x n => .write x (.num n) fun r => k (acc ++ showErr r)
  | .assign x n => .assign x (.num n) (k acc)
  | .when x n b => .ext x fun v => if v = .num n then codeOf stores acc k b else k acc
  | .untrack b => .untrack (codeOf stores acc (fun s => .ret (.str s)) b) fun r => match r with
      | .ok (.str s) => k s
      | .ok _ => k acc
      | .error e => k (acc ++ e.show)
  | .current i => .current i fun r => k (acc ++ showRes r ++ ";")
  | .setCurrent i v => .setCurrent i v fun r => k (acc ++ showErr r)
  | .get t => .get t fun r => k (acc ++ showRes r ++ ";")
  | .store t v => .store t (((stores t).set.getD fun _ => .ret) v) fun r => k (acc ++ showErr r)
/-- The code of a list of instructions. -/
def codeOf (stores : Nat → Store) (acc : String) (k : String → UCode) : List Instr → UCode
  | [] => k acc
  | i :: l => i.code stores acc (fun s => codeOf stores s k l)
end

/-- A function that returns what it observed. -/
def body (stores : Nat → Store) (b : List Instr) : UCode := codeOf stores "" (fun s => .ret (.str s)) b

def parseVal : Json → Except String Val
  | .null => pure .undef
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | j => .num <$> j.getNat?

def parseExpr (j : Json) : Except String Expr := do
  if let .ok x := j.getObjValAs? Nat "ext" then return .ext x
  if (j.getObjVal? "arg").isOk then return .arg
  return .const (← parseVal j)

def parseSInstr (j : Json) : Except String SInstr := do
  match ← strAt j 0 with
  | "run" => return .run (← parseExpr (← j.getArrVal? 1))
  | "deliver" => return .deliver (← parseExpr (← j.getArrVal? 1))
  | "state" => return .state (← natAt j 1)
  | "set" => return .write (← natAt j 1) (← natAt j 2)
  | "assign" => return .assign (← natAt j 1) (← parseExpr (← j.getArrVal? 2))
  | "throw" => return .throw (← natAt j 1)
  | s => throw s!"unknown store instruction {s}"

def parseStore (j : Json) : Except String Store := do
  if let .ok x := j.getObjValAs? Nat "writable" then return writable x
  let subscribe ← fieldList parseSInstr j "subscribe"
  let set ← match j.getObjVal? "set" with
    | .ok _ => some <$> fieldList parseSInstr j "set"
    | .error _ => pure none
  return ⟨scode .undef subscribe, set.map fun l v => scode v l⟩

partial def parseInstr (j : Json) : Except String Instr := do
  match ← strAt j 0 with
  | "state" => return .state (← natAt j 1)
  | "derived" => return .derived (← natAt j 1)
  | "ext" => return .ext (← natAt j 1)
  | "set" => return .set (← natAt j 1) (← natAt j 2)
  | "assign" => return .assign (← natAt j 1) (← natAt j 2)
  | "when" => return .when (← natAt j 1) (← natAt j 2) (← listAt parseInstr j 3)
  | "untrack" => return .untrack (← listAt parseInstr j 1)
  | "current" => return .current (← natAt j 1)
  | "setCurrent" => return .setCurrent (← natAt j 1) (← parseVal (← j.getArrVal? 2))
  | "get" => return .get (← natAt j 1)
  | "store" => return .store (← natAt j 1) (← parseVal (← j.getArrVal? 2))
  | o => throw s!"unknown instruction {o}"

/-- What a program shows of an event: the ends of the runs of effects, of the evaluations of deriveds and of the code outside, and the subscriptions to the stores that begin and end. -/
def showEv : Ev → List String
  | .ended (.eff e) r => [s!"e{e} {showRes r}"]
  | .ended (.der d) r => [s!"d{d} {showRes r}"]
  | .acted r => [s!"act {showRes r}"]
  | .overflow => ["overflow"]
  | .hosted _ (.listen (.list t) _) => [s!"subscribe {t}"]
  | .hosted pre (.remove ids) => (pre.host.regs.filter (ids.contains ·.id)).filterMap fun r => match r.target with
    | .list t => some s!"unsubscribe {t}"
    | _ => none
  | _ => []

/-- The subcommand `from-store` (sec-annex-d-stdlib-executable): the events of each statement and the flush after it, and whether the flush ended. -/
def main (j : Json) : Except String Json := do
  let variant ← match ← j.getObjValAs? String "variant" with
    | "client" => pure Variant.client
    | "server" => pure Variant.server
    | v => throw s!"unknown variant {v}"
  let ss ← fieldList parseStore j "stores"
  let stores := fun t => ss.getD t ⟨.ret, none⟩
  let bodyOf := fun (j : Json) => do return body stores (← (← j.getArr?).toList.mapM parseInstr)
  let ds ← fieldList bodyOf j "deriveds"
  let ofs ← fieldList Json.getNat? j "of"
  let p ← fieldList (fun o => do
    match ← strAt o 0 with
    | "act" => return UStmt.act (← bodyOf (← o.getArrVal? 1))
    | "effect" => return .effect (← bodyOf (← o.getArrVal? 1))
    | "destroy" => return .destroy (← natAt o 1)
    | s => throw s!"unknown statement {s}") j "program"
  let P : Prog := { variant, stores, of := fun i => ofs.getD i 0, nd := ds.length, depth := 12, limit := 40, der := fun d => (true, ds.getD d (.ret .undef)) }
  -- the statements of `P.stmts p`, each with a flush after it: the result is the state `runP P` of that program
  let r := (P.stmts p).foldl (init := ((init, []) : St × List Json)) fun (w, out) o =>
    let w1 := step P.env w o
    let w2 := step P.env w1 .flush
    let ends := match variant with
      | .client => (flush P.env P.limit w1).1
      | .server => true
    (w2, out ++ [Json.mkObj [("events", texts ((w2.tr.drop w.tr.length).flatMap showEv)), ("ends", .bool ends)]])
  return .arr r.2.toArray

end From

/-! ### get and derived -/

namespace Sub

open Pkg03Scoping05
open Pkg03Scoping05.Cmd (valOf valJson exnVal optList listOf retOf)

/-- A store given by data: `subscribe` keeps the callback, reads and writes signals, passes values, throws, and returns; the function that ends the subscription reads and writes signals; `set` passes the value to all callbacks. -/
structure Data where
  reads : List Nat
  writes : List (Nat × Val)
  first : Option (List Val)
  throws : Option Val
  ret : Ret
  unsubReads : List Nat
  unsubThrows : Option Val

def readAll (k : SCode) : List Nat → SCode
  | [] => k
  | i :: is => .read i fun _ => readAll k is
def writeAll (k : SCode) : List (Nat × Val) → SCode
  | [] => k
  | (i, v) :: ws => .write i v fun
    | .ok _ => writeAll k ws
    | .err e => .throw (exnVal e)
def passAll (k : SCode) (h : Nat) : List Val → SCode
  | [] => k
  | v :: vs => .run h v fun _ => passAll k h vs

def Data.store (d : Data) : Store where
  subscribe h := .opens fun l => .hold (l ++ [h]) (readAll (writeAll (.cur fun c => passAll (match d.throws with | some v => .throw v | none => .ret d.ret) h (d.first.getD [c])) d.writes) d.reads)
  unsub h := .opens fun l => .hold (l.filter (· ≠ h)) (readAll (match d.unsubThrows with | some v => .throw v | none => .ret .nullish) d.unsubReads)
  set v := .keep v (.opens fun l => callAll v l)

def optVal (j : Json) (k : String) : Except String (Option Val) := match j.getObjVal? k with
  | .ok v => some <$> valOf v
  | .error _ => pure none

def parseStore (j : Json) : Except String (Val × Data) := do
  let writes ← optList (fun w => do return (← natAt w 0, ← valOf (← w.getArrVal? 1))) j "writes"
  let first ← match j.getObjVal? "first" with
    | .ok l => some <$> listOf valOf l
    | .error _ => pure none
  return (← valOf (← j.getObjVal? "init"), ⟨← optList Json.getNat? j "reads", writes, first, ← optVal j "throws", ← retOf ((j.getObjValAs? String "ret").toOption.getD "function"), ← optList Json.getNat? j "unsubReads", ← optVal j "unsubThrows"⟩)

/-- The text of a value; `obj` is an object. -/
def text : Val → String
  | .undef => "u"
  | .null => "null"
  | .bool b => toString b
  | .num n => toString n
  | .negz => "-0"
  | .nan => "NaN"
  | .str s => s!"({s})"
  | .obj n => s!"obj{n}"

def fnOf : String → Except String (List Val → Val)
  | "join" => pure fun l => .str (",".intercalate (l.map text))
  | "first" => pure fun l => l.headD .undef
  | "count" => pure fun l => .num (l.countP (· ≠ .undef))
  | s => throw s!"unknown callback {s}"

def modeOf : String → Except String Mode
  | "outside" => pure .handler
  | "effect" => pure .effect
  | "derived" => pure .derived
  | s => throw s!"unknown mode {s}"

def parseOp (j : Json) : Except String Op := do
  match ← strAt j 0 with
  | "get" => return .get (← modeOf (← strAt j 1)) (← valOf (← j.getArrVal? 2))
  | "open" => return .openD (← modeOf (← strAt j 1)) (← natAt j 2)
  | "close" => return .closeD (← modeOf (← strAt j 1)) (← natAt j 2)
  | "set" => return .set (← natAt j 1) (← valOf (← j.getArrVal? 2))
  | s => throw s!"unknown operation {s}"

def showEv (sub : Nat → Pkg03Scoping05.Sub) : Pkg03Scoping05.Ev → Option String
  | .peek _ s => some s!"subscribe {s}"
  | .unsub h this => some s!"unsubscribe {(sub h).s}{if this.isSome then " with the object as this" else ""}"
  | _ => none

def showSeen (d : Nat) : Seen → String
  | .fn args => s!"d{d} callback {",".intercalate (args.map text)}"
  | .run v => s!"d{d} run {text v}"

/-- The subcommand `store-consumers`: for each operation its result, the calls of the methods of the stores and what the derived stores do, and the signals that the reaction which performs it depends on afterwards. -/
def main (j : Json) : Except String Json := do
  let sigs ← fieldList valOf j "signals"
  let stores ← fieldList parseStore j "stores"
  let ds ← fieldList (fun d => do return (⟨← fieldList valOf d "deps", ← fnOf (← d.getObjValAs? String "fn"), ← valOf (← d.getObjVal? "init")⟩ : DCfg)) j "derived"
  let none' : Data := ⟨[], [], none, none, .nullish, [], none⟩
  let W : World := {
    dev := true, fixed := true, eager := true, callable := fun o => o < stores.length
    sto := fun o => ((stores[o]?).map (·.2)).getD none' |>.store
    nDer := 0, der := fun _ => .ret .undef, nEff := 0, eff := fun _ => .ret .undef, tear := fun _ => none, life := fun _ _ => [], limit := 1
    derived := fun d => ds.getD d ⟨[], fun _ => .undef, .undef⟩ }
  let ops ← fieldList parseOp j "ops"
  let start := startC W (fun i => sigs.getD i .undef) (fun s => ((stores[s]?).map (·.1)).getD .undef)
  -- the steps of `runC W start ops`
  let (out, _) := ops.foldl (init := (#[], start)) fun (out, y) o =>
    let (r, deps, y') := stepC W y o
    let new := (y'.st.log.take (y'.st.log.length - y.st.log.length)).reverse
    let seen := (List.range ds.length).flatMap fun d => (((y'.ds d).seen).drop (y.ds d).seen.length).map (showSeen d)
    let on := (deps.filterMap fun d => match d.on with | .src (.sig i) => some i | _ => none).eraseDups
    (out.push (Json.mkObj [("result", .str (match r with | .ok v => text v | .err e => "!" ++ text (exnVal e))), ("calls", texts (new.filterMap (showEv y'.st.sub))),
      ("derived", texts seen), ("deps", .arr (on.map fun (n : Nat) => Lean.toJson n).toArray)]), y')
  return .arr out

end Sub

/-! ### Objects -/

namespace Objects

open Pkg03Scoping05 (Val Exn)
open Pkg03Scoping05.Cmd (valOf exnVal)

/-- What a function of user code returns. -/
inductive Out where
  | const (v : Val)
  | arg (i : Nat)
  | this
  | append (i : Nat) (s : String)
  | throw (v : Val)

/-- User code: the function `n` notes its number, its `this` value and its arguments, and returns `outs n`. -/
def userCode (outs : Nat → Out) (n : Nat) (this : Val) (args : List Val) : Run Val := fun w =>
  let w := { w with user := w.user ++ [(n, this, args)] }
  match outs n with
  | .const v => (.ok v, w)
  | .arg i => (.ok (args.getD i .undef), w)
  | .this => (.ok this, w)
  | .append i s => (.ok (.str (Sub.text (args.getD i .undef) ++ s)), w)
  | .throw v => (.error (.user v), w)

/-- Names of the objects: functions, other objects, and the results of the operations. -/
def ref (nf : Nat) (rs : Array Val) (j : Json) : Except String Val := do
  if let .ok n := j.getObjValAs? Nat "fn" then return .obj (3 + n)
  if let .ok n := j.getObjValAs? Nat "ob" then return .obj (3 + nf + n)
  if let .ok n := j.getObjValAs? Nat "ref" then return rs.getD n .undef
  valOf j

/-- The text of a value: an object is shown by its first name. -/
def text (nf no : Nat) (rs : Array Val) (v : Val) : String := match v with
  | .obj o =>
    if o < 3 then "intrinsic" else if o < 3 + nf then s!"fn{o - 3}" else if o < 3 + nf + no then s!"ob{o - 3 - nf}"
    else match rs.findIdx? (· == v) with | some i => s!"ref{i}" | none => "object"
  | v => Sub.text v

def parseOut (nf : Nat) (j : Json) : Except String Out := do
  if let .ok i := j.getObjValAs? Nat "arg" then return .arg i
  if (j.getObjVal? "this").isOk then return .this
  if let .ok a := j.getObjVal? "append" then return .append (← natAt a 0) (← strAt a 1)
  if let .ok v := j.getObjVal? "throw" then return .throw (← valOf v)
  return .const (← ref nf #[] j)

def parseObj (nf : Nat) (j : Json) : Except String Obj := do
  let proto ← match j.getObjVal? "proto" with
    | .ok p => match ← ref nf #[] p with | .obj o => pure (some o) | _ => throw "bad prototype"
    | .error _ => pure (some objectProto)
  let props ← fieldList (fun p => do
    let key ← strAt p 0
    let d ← p.getArrVal? 1
    match d.getObjVal? "getter" with
    | .ok g => return (key, Prop'.accessor (← ref nf #[] g) .undef)
    | .error _ => return (key, Prop'.data (← ref nf #[] d))) j "props"
  return ⟨proto, props, none⟩

/-- The result of an operation: a value to keep, or a text. -/
def runOp (H : Nat → Val → List Val → Run Val) (nf : Nat) (rs : Array Val) (j : Json) : Except String (Run (Val ⊕ String)) := do
  let v : Nat → Except String Val := fun i => do ref nf rs (← j.getArrVal? i)
  let k := 20
  let keep := fun (r : Run Val) => (do let x ← r; Run.pure (Sum.inl x) : Run (Val ⊕ String))
  match ← strAt j 0 with
  | "readonly" => return keep (readonly H k (← v 1))
  | "toStore" =>
    let get ← v 1
    let set ← v 2
    -- `subscribe` of the store of `toStore` stands for itself: no operation calls it
    return keep do let _ ← call H k get .undef []; let s ← alloc ⟨some functionProto, [], some .bind⟩; toStoreObject get set s
  | "fromStore" =>
    let store ← v 1
    -- so does the getter
    return keep do let g ← alloc ⟨some functionProto, [], some .bind⟩; fromStoreObject store g
  | "call" => let f ← v 1; let this ← v 2; let args ← listAt (ref nf rs) j 3; return keep (call H k f this args)
  | "invoke" => let o ← v 1; let key ← strAt j 2; let args ← listAt (ref nf rs) j 3; return keep (invoke H k o key args)
  | "get" => let o ← v 1; let key ← strAt j 2; return keep (getV H k o key)
  | "assign" => match ← v 1 with
    | .obj o => let key ← strAt j 2; let x ← v 3; return keep (setV H k o key x)
    | _ => throw "not an object"
  | "keys" => let o ← v 1; return fun w => (.ok (.inr (",".intercalate (w.keys o))), w)
  | "own" =>
    let o ← v 1
    let key ← strAt j 2
    return fun w => (.ok (.inr (match w.own o key with
      | some (.data _) => "data"
      | some (.accessor g s) => s!"getter {g != .undef} setter {s != .undef}"
      | none => "none")), w)
  | s => throw s!"unknown operation {s}"

/-- The subcommand `store-objects`: for each operation its result and the calls of functions of user code. -/
def main (j : Json) : Except String Json := do
  let fs ← fieldList pure j "functions"
  let nf := fs.length
  let outs ← fs.mapM (parseOut nf)
  let obs ← fieldList (parseObj nf) j "objects"
  let no := obs.length
  let heap : List Obj := [⟨none, [], none⟩, ⟨some objectProto, [("bind", .data (.obj bindFn))], none⟩, ⟨some functionProto, [], some .bind⟩] ++
    (List.range nf).map (fun n => ⟨some functionProto, [], some (.user n)⟩) ++ obs
  let H := userCode fun n => outs.getD n (.const .undef)
  let ops ← fieldList pure j "ops"
  let r ← ops.foldlM (init := ((#[], #[], ⟨fun i => heap[i]?, heap.length, []⟩) : Array Json × Array Val × World)) fun (out, rs, w) o => do
    let (r, w') := (← runOp H nf rs o) w
    let rs := rs.push (match r with | .ok (.inl v) => v | _ => .undef)
    let show' := text nf no rs
    let res := match r with
      | .ok (.inl v) => show' v
      | .ok (.inr s) => s
      | .error e => "!" ++ show' (exnVal e)
    let calls := (w'.user.drop w.user.length).map fun (n, this, args) => s!"fn{n} this {show' this} args {",".intercalate (args.map show')}"
    return (out.push (Json.mkObj [("result", .str res), ("calls", texts calls)]), rs, w')
  return .arr r.1

end Objects

/-! ### toStore -/

namespace To

open Pkg03Scoping05 (Val)
open Pkg03Scoping05.Cmd (valOf)

/-- The function: the text of the values of signals, read in order. -/
def join : List Sig → List Val → Get
  | [], vs => .ret (.str (",".intercalate (vs.map Sub.text)))
  | x :: l, vs => .read x fun v => join l (vs ++ [v])

/-- A signal: the number of a source, or `{"derived": d}`. -/
def parseSig (j : Json) : Except String Sig := do
  if let .ok d := j.getObjValAs? Nat "derived" then return .der d
  return .src (← j.getNat?)

instance : Nonempty Get := ⟨.ret .undef⟩

/-- The function get, or that of a derived: a constant; a signal; a choice by a signal; `join`, the text of the values of signals; `ignore`, which reads a signal and goes on. -/
partial def parseGet (j : Json) : Except String Get := do
  let sig := do parseSig (← j.getArrVal? 1)
  match ← strAt j 0 with
  | "const" => return .ret (← valOf (← j.getArrVal? 1))
  | "signal" => return .read (← sig) .ret
  | "if" =>
    let a ← parseGet (← j.getArrVal? 2)
    let b ← parseGet (← j.getArrVal? 3)
    return .read (← sig) fun v => if Objects.toBool v then a else b
  | "join" => return join (← listAt parseSig j 1) []
  | "ignore" => let g ← parseGet (← j.getArrVal? 2); return .read (← sig) fun _ => g
  | s => throw s!"unknown function {s}"

def parseOp (j : Json) : Except String Op := do
  match ← strAt j 0 with
  | "sub" => return .sub (← natAt j 1)
  | "unsub" => return .unsub (← natAt j 1)
  | "write" => return .write (← natAt j 1) (← valOf (← j.getArrVal? 2))
  | "flush" => return .flush
  | "rerun" => return .parent false
  | "destroy" => return .parent true
  | s => throw s!"unknown operation {s}"

def showEv : Ev → Option String
  | .get rs => some s!"get {",".intercalate (rs.map fun | .src s => toString s | .der d => s!"d{d}")}"
  | .changed _ => none
  | .run i v => some s!"run {i} {Sub.text v}"

/-- The subcommand `to-store`: the calls of get, with the signals that it reads, and of the subscribers, during the call of `toStore` and each operation. -/
def main (j : Json) : Except String Json := do
  let sigs ← fieldList valOf j "signals"
  let ds ← fieldList parseGet j "deriveds"
  let P : Prg := { nd := ds.length, der := fun d => ds.getD d (.ret .undef), get := ← parseGet (← j.getObjVal? "get") }
  let ops ← fieldList parseOp j "ops"
  let start := init P fun i => sigs.getD i .undef
  -- the steps of `run P start ops`
  let (out, _) := ops.foldl (init := (#[texts (start.log.filterMap showEv)], start)) fun (out, σ) o =>
    let σ' := step P σ o
    (out.push (texts ((σ'.log.drop σ.log.length).filterMap showEv)), σ')
  return .arr out

end To

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "from-store", summary := "run a program over fromStore and get: effects, deriveds, outside code and stores, with a flush after each statement", run := From.main },
   { name := "store-consumers", summary := "run get and derived over stores with any subscribe method, in a derived, an effect or outside, with the dependencies that they add", run := Sub.main },
   { name := "store-objects", summary := "the objects that readonly, toStore and fromStore return, their properties, and the calls that they make", run := Objects.main },
   { name := "to-store", summary := "run a program over the store of toStore: subscriptions, writes of sources, deriveds, flushes, and the parent effect", run := To.main }]

end Pkg20StdlibReactivity08
end SvelteStdlib
