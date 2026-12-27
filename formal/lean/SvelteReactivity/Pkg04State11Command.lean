/-
  Annex D.1, package 04-state-11: the executable (`svelte-model pkg-04-state-11`).

  It runs a component or a module that takes snapshots: its script (`setup`), its effects (`reactions`) and its event handlers (`ops`); the machine flushes after the script and after each handler.

  Input: {"dev"?: true, "host": [H...], "realm": {"map": a, "set": a, "date": a, "event": a}, "fns": [F...], "setup": [S...], "reactions": [[S...]...], "ops": [[S...]...]}, where
    H ::= an object of `Pkg04State07Command.lean`, whose `props` can have accessors {"acc": f}, with "hidden"?: [[key, V]...] (properties that are not enumerable), "frozen"?: true,
          "date"?: V | "sdate"?: n | "map"?: [[V, V]...] | "set"?: [V...] | "blob"?: text | "closed"?: true (the internal slots; `text` is what is printed of a clone),
          "iter"?: f, "getTime"?: f (its own methods), "code"?: f (what a function runs)
    F ::= {"log"?: text, "ret"?: E, "throws"?: name}: a function that prints a line, and returns a value, where the variable 0 is `this`, or throws
    S ::= a statement of `Pkg04State07Command.lean` | {"newMap": [x, [[E, E]...]]} | {"newSet": [x, [E...]]} | {"snap": [x, E]} | {"dump": [E, [[name, E]...]]} | {"comment": [text, S]} | {"block": [S...]} | {"try": S}
    V ::= a value of `Pkg04State07Command.lean`; a string that starts with "@@" is a Symbol with the rest as its description
  Output: {"log": [[...]...], "warnings": [...]}: the lines printed by the script with the first flush and by each handler with its flush, and the warnings.
-/
import SvelteReactivity.Pkg04State11
import SvelteReactivity.Pkg04State07Command

namespace SvelteReactivity.Pkg04State11.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07 SvelteReactivity.Pkg04State11
open SvelteReactivity.Pkg04State05.Cmd (PV show1 memOf inv)
open SvelteReactivity.Pkg04State07.Cmd (arr natOf valOf hostOf exOf smOf h0 σ0)

/-- An object of the input: its structure, its internal slots, its own methods, and what is printed of its clone. -/
structure Obj where
  host : Host PV
  slot : Slot PV := .none
  iter : Option Nat := none
  getTime : Option Nat := none
  code : Nat := 0
  text : String := ""

/-- A function of the input. -/
structure Fn where
  log : Option String
  ret : Ex PV
  throws : Option String

/-- The primitives, with Symbols: strings that start with `@@`. -/
def O : POracle PV := { Pkg04State05.Cmd.O with isSymbol := fun p => match p with | .str s => s.startsWith "@@" | _ => false }

/-- An object refers only to earlier objects as its prototype or target. -/
def normal (a : Nat) (o : Host PV) : Host PV :=
  { o with
    proto := match o.proto with | some (.ext b) => if b < a then some (.ext b) else none | _ => none
    pxy := match o.pxy with | some (.ext b, t) => if b < a then some (.ext b, t) else none | _ => none }

/-- The objects that a program makes, from the address `n` on: `new Proxy(p, {})` and `Object.create(p)` of the state proxy `i`, and the clones of the objects of the input. -/
def outer (n : Nat) : Host PV := if n % 3 = 0 then { pxy := some (.prx (n / 3), none) } else if n % 3 = 1 then { proto := some (.prx (n / 3)) } else {}

/-- The objects of a program. -/
def heapOf (l : List Obj) : Heap PV := fun a => match l[a]? with
  | some o => normal a o.host
  | none => outer (a - l.length)

/-- The address of the clone number `n` of the object `a`. -/
def twin (l : List Obj) (a n : Nat) : Nat := l.length + (3 * (a + l.length * n) + 2)

/-- What Clone uses of the objects. `m`, `s`, `d`, `e` are the prototypes of Map, Set, Date and EventTarget. -/
def sideOf (l : List Obj) (m s d e : Nat) : Side PV where
  slot := fun a => match l[a]? with | some o => o.slot | none => if (a - l.length) % 3 = 2 then .blob else .none
  mapP := m
  setP := s
  dateP := d
  evtP := e
  iter := fun a => (l[a]?).bind (·.iter)
  getTime := fun a => (l[a]?).bind (·.getTime)
  code := fun a => ((l[a]?).map (·.code)).getD 0
  twin := twin l

/-- ECMAScript for the executable. -/
def jsOf (l : List Obj) : Js PV where
  bool := .bool
  null := .null
  isNull := fun p => decide (p = .null)
  wrapper := fun i => l.length + 3 * i
  create := fun i => l.length + (3 * i + 1)
  show_ := fun v => match v with | .prim (.str s) => s | v => Json.compress (show1 v)
  thrown := fun x => match x with | .typeError => "TypeError" | .rangeError => "RangeError" | .rt c => c

/-- The environment without functions. -/
def base (l : List Obj) (dev : Bool) : Env PV :=
  { O := O, T := (heapOf l).toT, dev := dev, fns := fun _ _ _ => M.throw (.rt "depth"), toPrim := fun _ => M.throw .typeError, inv := inv }

/-- A function call: the line is printed, and the value of the expression is returned, or the exception thrown. -/
def callOf (E : Env PV) (l : List Obj) (f : Fn) (this : XJ PV) : M PV (XJ PV) :=
  M.bind (match f.log with | some s => printL s | none => M.pure ()) (fun _ => match f.throws with
    | some e => M.throw (.rt e)
    | none => evalE E (heapOf l) (jsOf l) [(0, .js this)] f.ret)

/-- The environment of a program, whose functions call functions to the depth `n`. -/
def envOf (l : List Obj) (dev : Bool) (fs : List Fn) : Nat → Env PV
  | 0 => base l dev
  | n + 1 => { base l dev with fns := fun f this _ => match fs[f]? with
      | some f => callOf (envOf l dev fs n) l f this
      | none => M.pure .undef }

/-! ### Printing a value with its structure -/

/-- A primitive. -/
def showP : XJ PV → String
  | .undef => "undefined"
  | .prim .nan => "NaN"
  | .prim .nzero => "-0"
  | .prim (.str s) => if s.startsWith "@@" then s!"Symbol({s.drop 2})" else Json.compress (.str s)
  | v => Json.compress (show1 v)

/-- A property key. -/
def showK : PKey → String
  | .idx n => toString n
  | .str s => s
  | .sym n => s!"Symbol({n})"

/-- The value `v`: `=x` if it is the value of the name `x`; `#n` if it is the object that was printed as the number `n`; and otherwise its content. `_` is a hole. -/
def dump (l : List Obj) (h : H PV) (known : List (String × XJ PV)) : Nat → XJ PV → StateM (List (XJ PV)) String
  | 0, _ => pure "..."
  | fuel + 1, v => do
    if let some (x, _) := known.find? (fun q => decide (q.2 = v)) then return s!"={x}"
    if !isObj v then return showP v
    let seen ← MonadState.get
    if let some n := seen.idxOf? v then return s!"#{n}"
    MonadStateOf.set (seen ++ [v])
    let go := dump l h known fuel
    match v with
    | .ho i => match h.objs[i]? with
      | some (.ord true ps len) => do
        let es ← (List.range len).mapM (fun n => match propOf ps (.idx n) with | some x => go x | none => pure "_")
        let ks ← (ps.filter (fun q => match q.1 with | .idx _ => false | _ => true)).mapM (fun q => do pure s!"{showK q.1}: {← go q.2}")
        pure s!"[{", ".intercalate (es ++ ks)}]"
      | some (.ord false ps _) => do
        let es ← ps.mapM (fun q => do pure s!"{showK q.1}: {← go q.2}")
        pure ("{" ++ ", ".intercalate es ++ "}")
      | some (.mapOf _) => do
        let es ← ((mapData h.objs v).getD []).mapM (fun q => do let a ← go q.1; pure s!"{a} => {← go q.2}")
        pure ("Map{" ++ ", ".intercalate es ++ "}")
      | some (.setOf _) => do
        let es ← ((setData h.objs v).getD []).mapM go
        pure ("Set{" ++ ", ".intercalate es ++ "}")
      | some (.dateOf _) => pure s!"Date({showP ((dateData h.objs v).getD .undef)})"
      | none => pure "none"
    | .prx _ => pure "proxy"
    | .ext a => pure (if a < l.length then "original" else match l[((a - l.length) / 3) % l.length]? with | some o => o.text | none => "none")
    | _ => pure ""

/-! ### Input -/

/-- An object of the input. -/
def objOf (j : Json) : Obj :=
  let f (k : String) : Option Json := (j.getObjVal? k).toOption
  let has (k : String) : Bool := (f k).isSome
  let list (k : String) : List Json := arr ((f k).getD .null)
  let h := hostOf j
  let prop (e : Bool) (p : Json) : Option (PKey × Desc PV) := match arr p with
    | [k, v] =>
      let k := StateExt.Cmd.keyOf k
      let c := !(h.arr && decide (k = PKey.length)) && !has "frozen"
      some (k, match (v.getObjVal? "acc").toOption with | some g => .acc (some (natOf g)) none e c | none => .data (valOf v) (!has "frozen") (e && !(h.arr && decide (k = PKey.length))) c)
    | _ => none
  { host := { h with props := (list "props").filterMap (prop true) ++ (list "hidden").filterMap (prop false), ext := !has "frozen" }
    slot := match f "date", f "sdate", f "map", f "set", f "blob", f "closed" with
      | some t, _, _, _, _, _ => (match valOf t with | .prim p => .date p | _ => .date .nan)
      | _, some n, _, _, _, _ => .sdate (natOf n)
      | _, _, some l, _, _, _ => .map ((arr l).filterMap (fun e => match arr e with | [k, v] => some (valOf k, valOf v) | _ => none))
      | _, _, _, some l, _, _ => .set ((arr l).map valOf)
      | _, _, _, _, some _, _ => .blob
      | _, _, _, _, _, some _ => .closed
      | _, _, _, _, _, _ => .none
    iter := (f "iter").map natOf, getTime := (f "getTime").map natOf, code := natOf ((f "code").getD .null)
    text := ((f "blob").bind (·.getStr?.toOption)).getD "" }

/-- A function of the input. -/
def fnOf (j : Json) : Fn :=
  { log := (j.getObjValAs? String "log").toOption, ret := ((j.getObjVal? "ret").toOption.map exOf).getD .undef, throws := (j.getObjValAs? String "throws").toOption }

instance : Inhabited (Stm PV) := ⟨.skip⟩

/-- Statements in order. -/
def seqOf : List (Stm PV) → Stm PV
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqOf ss)

/-- A statement of the input. -/
partial def stmOf (j : Json) : Stm PV :=
  match j with
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := arr a
      let x : Nat := natOf (l.getD 0 .null)
      let snd := l.getD 1 .null
      match op with
      | "newMap" => .newMap x ((arr snd).filterMap (fun e => match arr e with | [k, v] => some (exOf k, exOf v) | _ => none))
      | "newSet" => .newSet x ((arr snd).map exOf)
      | "snap" => .snap x (exOf snd)
      | "dump" => .dump (exOf (l.getD 0 .null)) ((arr snd).filterMap (fun e => match arr e with | [k, v] => some (k.getStr?.toOption.getD "", exOf v) | _ => none))
      | "comment" => .comment ((l.getD 0 .null).getStr?.toOption.getD "") (stmOf snd)
      | "block" => seqOf (l.map stmOf)
      | "try" => .attempt (stmOf a)
      | _ => .base (smOf j)
    | _ => .skip
  | _ => .skip

/-- The context of a program. -/
def ctxOf (l : List Obj) (dev : Bool) (fs : List Fn) (m s d e : Nat) : Ctx PV := ⟨envOf l dev fs 8, heapOf l, sideOf l m s d e, 200⟩

/-- [[Equals]] of every source. -/
def eq0 : Nat → SV PV → SV PV → Bool := fun _ => svEq O

/-- The subcommand: runs the input on the machine and returns the log and the warnings (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let field (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let l := (arr (field "host")).map objOf
  let realm (k : String) : Nat := natOf (((field "realm").getObjVal? k).toOption.getD .null)
  let stms (j : Json) : Stm PV := seqOf ((arr j).map stmOf)
  let setup := stms (field "setup")
  let reactions := (arr (field "reactions")).map stms
  let ops := (arr (field "ops")).map stms
  let C := ctxOf l ((field "dev").getBool?.toOption.getD false) ((arr (field "fns")).map fnOf) (realm "map") (realm "set") (realm "date") (realm "event")
  let J := jsOf l
  let print : H PV → List (String × XJ PV) → XJ PV → String := fun h known v => ((dump l h known 60 v).run []).1
  let ρ : Bds PV ← match ((evalStm C J print [] setup [] (endRun h0)).exec eq0 σ0).1 with
    | .ok ρ _ => .ok ρ
    | .err _ _ => .error "the script throws"
  let g : Graph (SV PV) := ⟨fun _ => .pure .missing, fun e => effectOf C J print ((reactions[e]?).getD .skip) ρ, reactions.length, fun _ => none, fun _ => .user, fun _ _ => none, some eq0, none, fun _ => false, .spec⟩
  let step (st : St (SV PV)) : Except String (St (SV PV)) := match flush g 2000 st with
    | .ok st' => .ok st'
    | .error _ => .error "an effect throws"
    | .depthExceeded _ => .error "the flush did not complete"
  let mark : M PV Unit := printL "\n"
  let st ← step (topRun g (top (script C J print setup [])) (init g σ0))
  let st ← ops.foldlM (fun (st : St (SV PV)) s => step (topRun g (top (script C J print s ρ)) (topRun g (top mark) st))) st
  let steps := (memOf st).log.foldl (fun (acc : List (List String)) s => if s = "\n" then [] :: acc else match acc with
    | x :: xs => (s :: x) :: xs
    | [] => [[s]]) [[]]
  let strs (l : List String) : Json := .arr (l.map Json.str).toArray
  pure (Json.mkObj [("log", .arr (steps.reverse.map (fun s => strs s.reverse)).toArray), ("warnings", strs (memOf st).warns)])

/-- The commands of the package (`svelte-model pkg-04-state-11`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-11", summary := "run a component or a module that takes snapshots with $state.snapshot (Annex D.1, package 04-state-11)", run := run }]

end SvelteReactivity.Pkg04State11.Cmd
