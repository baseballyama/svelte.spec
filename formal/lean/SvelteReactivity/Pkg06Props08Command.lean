/-
  Annex D.1, package 06-props-08: the subcommand `pkg-06-props-08` of `svelte-model`
  (sec-annex-d-core-executable). It runs a component whose script contains `$inspect(...)` and
  `$inspect(...).with(...)`, and its event handlers, on the system of `Pkg06Props08.lean`.

  Input (JSON):
    { "objs": [<obj>...],        the objects outside the runtime, as in `state-ext`
                                 (0: %Object.prototype%, 1: %Array.prototype%)
      "cbs": [<cb>...],          the callbacks: what they do after they have been called
      "iter": [[address, source]...],  the signals that iterating over a reactive Map or Set reads
      "script": [<stmt>...],     the instance script; a flush follows it
      "handlers": [[<stmt>...]...] }  the event handlers, called in order, each followed by a flush
    <stmt> ::= {"state": [name, <expr>]} | {"raw": [name, <expr>]} | {"derived": [name, <expr>]}
             | {"inspect": [<expr>...], "with": <pick>, "label": string?}
             | {"set": [name, <expr>]} | {"put": [<expr>, key, <expr>]} | {"delete": [<expr>, key]}
             | {"call": [<expr>, method, [<expr>...]], "also": [name, <expr>]?, "untracked": bool?}
             | {"say": [<expr>...]} | {"effect": [<stmt>...]} | {"flush": true}
             | {"try": [<stmt>...]}
    <pick> ::= number | {"if": [<expr>, number, number]}
    <cb> ::= list of <act>
    <act> ::= {"mutate": [argument number, path, <expr>]} | {"set": [name, <expr>]} | {"throw": true}
            | {"same": [argument number, argument number]} | {"read": name}
    <expr> ::= a JSON value | {"v": name} | {"get": [<expr>, key]} | {"ext": address} | {"lit": json}
             | {"obj": [[key, <expr>]...]} | {"arr": [<expr>...]} | {"add": [<expr>, <expr>]}
             | {"mod": [<expr>, number]} | {"eq": [<expr>, <expr>]} | {"fail": <expr>}
             | {"assign": [name, <expr>]}
             | {"attempt": <expr>}     its value, or the code of the exception that it throws
  Output: {"log": [...]}: `["init" or "update", callback, arguments...]` for each call of a callback,
    `["expr", label]` for each evaluation of a labelled callback expression, `["say", ...]`, and
    `["error", code]` for an exception that `try` or the end of a handler catches.
-/
import SvelteReactivity.Pkg06Props08
import SvelteReactivity.StateExtCommand

namespace SvelteReactivity.Pkg06Props08.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.Cmd

/-- A field of a JSON object (sec-annex-d-core-executable). -/
def fld (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A String of the input (sec-annex-d-core-executable). -/
def strOf (j : Json) : String := (j.getStr?).toOption.getD ""

/-- A natural number of the input (sec-annex-d-core-executable). -/
def natOf (j : Json) : Nat := (j.getNat?).toOption.getD 0

/-- The source of the variable `x`: the variables are the entries `name:number` of the log of the
  memory, so that functions find them (instrumentation, sec-annex-d-core-executable). -/
def srcVar (h : H XP) (x : String) : Nat :=
  (h.log.reverse.findSome? (fun l => match l.splitOn ":" with
    | [a, b] => if a = x then b.toNat? else none
    | _ => none)).getD 0

/-- Declares the variable `x` with the source `s` (instrumentation, sec-annex-d-core-executable). -/
def bindVar (x : String) (s : Nat) : M XP Unit := logLine s!"{x}:{s}"

/-- `a + b` for integers and Strings (sec-annex-d-core-executable). -/
def addX : XJ XP → XJ XP → XJ XP
  | .prim (.int a), .prim (.int b) => .prim (.int (a + b))
  | .prim (.str a), .prim (.str b) => .prim (.str (a ++ b))
  | _, _ => .undef

/-- `a % n` for integers (sec-annex-d-core-executable). -/
def modX : XJ XP → Nat → XJ XP
  | .prim (.int a), n => .prim (.int (a % n))
  | _, _ => .undef

/-- The code of an exception as the generated tests print it (Annex C). -/
def errCode : Err → String
  | .typeError => "TypeError"
  | .rangeError => "RangeError"
  | .rt c => c

/-- An operation exists (sec-annex-d-core-executable). -/
instance {α : Type} [Inhabited α] : Inhabited (M XP α) := ⟨M.pure default⟩

instance : Inhabited (XJ XP) := ⟨.undef⟩

instance : Inhabited (Code XP) := ⟨.done (.ok .undef)⟩

/-- An expression of the input (sec-annex-d-core-executable). -/
partial def ev (E : Env XP) (j : Json) : M XP (XJ XP) :=
  match j with
  | .obj _ =>
    if let some x := fld j "v" then fun h => getVar (srcVar h (strOf x)) h
    else if let some p := fld j "get" then
      match arrOf p with
      | [o, k] => do
        let v ← ev E o
        match v with
        | .undef => M.throw .typeError
        | _ => vGet E v (keyOf k)
      | _ => pure .undef
    else if let some p := fld j "obj" then do
      let ps ← (arrOf p).mapM (fun q => match arrOf q with
        | [k, e] => do let x ← ev E e; pure (keyOf k, x)
        | _ => pure (.str "", .undef))
      allocObj (.ord false ps 0)
    else if let some p := fld j "arr" then do
      let vs ← (arrOf p).mapM (ev E)
      allocObj (.ord true ((List.range vs.length).zip vs |>.map (fun (i, v) => (PKey.idx i, v))) vs.length)
    else if let some p := fld j "add" then
      match arrOf p with
      | [a, b] => do let x ← ev E a; let y ← ev E b; pure (addX x y)
      | _ => pure .undef
    else if let some p := fld j "mod" then
      match arrOf p with
      | [a, n] => do let x ← ev E a; pure (modX x (natOf n))
      | _ => pure .undef
    else if let some p := fld j "eq" then
      match arrOf p with
      | [a, b] => do let x ← ev E a; let y ← ev E b; pure (.prim (.bool (decide (x = y))))
      | _ => pure .undef
    else if let some e := fld j "fail" then do
      let x ← ev E e
      match x with
      | .prim (.bool true) => M.throw (.rt "failed")
      | _ => pure x
    else if let some p := fld j "assign" then
      match arrOf p with
      | [x, e] => do
        let v ← ev E e
        fun h => (M.bind (setVar E (srcVar h (strOf x)) false v) (fun _ => M.pure v)) h
      | _ => pure .undef
    else if let some e := fld j "untracked" then untrack (ev E e)
    else if let some e := fld j "attempt" then fun h =>
      (ev E e h).bind (fun r => match r with
        | .ok v h' => .ret (.ok v h')
        | .err x h' => .ret (.ok (.prim (.str (errCode x))) h'))
    else valIn j
  | _ => valIn j

/-- What a callback does after the call (sec-annex-d-core-executable). -/
def act (E : Env XP) (args : List (XJ XP)) (a : Json) : M XP Unit :=
  if let some p := fld a "mutate" then
    match arrOf p with
    | [n, path, e] => do
      let ks := (arrOf path).map keyOf
      let mut o := args.getD (natOf n) .undef
      for k in ks.dropLast do o ← vGet E o k
      let v ← ev E e
      putOrd o (ks.getLastD (.str "")) v
    | _ => pure ()
  else if let some p := fld a "set" then
    match arrOf p with
    | [x, e] => do
      let v ← ev E e
      fun h => setVar E (srcVar h (strOf x)) false v h
    | _ => pure ()
  else if let some x := fld a "read" then do
    let _ ← ev E (Json.mkObj [("v", x)])
    pure ()
  else if (fld a "throw").isSome then M.throw (.rt "thrown")
  else pure ()

/-- The number of the function that evaluates the callback expression `n` of the input; the callbacks
  are the functions before it (sec-annex-d-core-executable). -/
def exprBase : Nat := 100

/-- The environment: the functions of the input (getters and setters), the callbacks and the callback
  expressions (sec-annex-d-core-executable). -/
def env (objs : List ObjD) (gets : List FnD) (cbs : List (List Json)) (picks : List Json) : Env XP :=
  let E := envN objs gets 8
  { E with fns := fun f this args =>
      if f < exprBase then M.bind ((cbs.getD f []).forM (act E args)) (fun _ => M.pure .undef)
      else if f < 2 * exprBase then
        match picks.getD (f - exprBase) .null with
        | .obj o => match arrOf ((fld (.obj o) "if").getD .null) with
          | [c, a, b] => do
            let x ← ev E c
            pure (.prim (.int (if x = .prim (.bool true) then natOf a else natOf b)))
          | _ => pure .undef
        | j => pure (.prim (.int (natOf j)))
      else E.fns (f - 2 * exprBase) this args }

/-- The address of the structured clone of the object `a` that is the object `j` (sec-snapshot-clone). -/
def cloneAt (a j : Nat) : Nat := 1000 * (j + 1) + a

/-- A list of statements as a program (sec-annex-d-core-executable). `picks` are the callback
  expressions of the input, in order, and `bodies` the functions of the user effects. -/
partial def stmts (E : Env XP) (picks bodies : List Json) :
    List Json → (Except Err (XJ XP) → Code XP) → Code XP
  | [], k => k (.ok .undef)
  | s :: ss, k =>
    let next : Except Err (XJ XP) → Code XP := fun r => match r with
      | .ok _ => stmts E picks bodies ss k
      | .error e => k (.error e)
    let nextU : Except Err Unit → Code XP := fun r => next (r.map (fun _ => .undef))
    let value (e : Json) (f : XJ XP → Code XP) : Code XP := .op (ev E e) (fun r => match r with
      | .ok v => f v
      | .error e => k (.error e))
    let state (raw : Bool) (p : Json) : Code XP :=
      match arrOf p with
      | [x, e] => value e (fun v => .op (M.bind (stateVar E raw v) (fun s => bindVar (strOf x) s)) nextU)
      | _ => next (.ok .undef)
    if let some p := fld s "state" then state false p
    else if let some p := fld s "raw" then state true p
    else if let some p := fld s "derived" then
      match arrOf p with
      | [x, e] => .op M.getH (fun r => match r with
        | .ok h =>
          let f : (Nat → SV XP) → SV XP := fun cur =>
            match ((ev E e h).exec (fun _ => svEq O) cur).1 with
            | .ok v _ => .js v
            | .err _ _ => .js .undef
          .derived f (fun n => .op (bindVar (strOf x) n) nextU)
        | .error e => k (.error e))
      | _ => next (.ok .undef)
    else if let some es := fld s "inspect" then
      let I : Inspect XP :=
        { thunk := (arrOf es).mapM (ev E)
          inspector := exprBase + picks.findIdx (fun p => p == ((fld s "with").getD .null))
          withType := true
          fnOf := fun v => match v with | .prim (.int n) => some n.toNat | _ => none
          tInit := .str "init"
          tUpdate := .str "update" }
      .inspect I next
    else if let some p := fld s "set" then
      match arrOf p with
      | [x, e] => value e (fun v => .op (fun h => setVar E (srcVar h (strOf x)) false v h) nextU)
      | _ => next (.ok .undef)
    else if let some p := fld s "put" then
      match arrOf p with
      | [o, key, e] => value o (fun o => value e (fun v => match proxyOf E o with
        | some i => assignProp E i (keyOf key) v nextU
        | none => .op (putOrd o (keyOf key) v) nextU))
      | _ => next (.ok .undef)
    else if let some p := fld s "delete" then
      match arrOf p with
      | [o, key] => value o (fun o => match proxyOf E o with
        | some i => deleteProp E i (keyOf key) nextU
        | none => next (.ok .undef))
      | _ => next (.ok .undef)
    else if let some p := fld s "call" then
      match arrOf p with
      | [o, name, as] =>
        let un {α : Type} (m : M XP α) : M XP α := if (fld s "untracked").isSome then untrack m else m
        value (if (fld s "untracked").isSome then Json.mkObj [("untracked", o)] else o) (fun o => .op (un ((arrOf as).mapM (ev E))) (fun r => match r with
        | .error e => k (.error e)
        | .ok vs =>
          let run : Code XP := .op (un (Cmd.callMethod E o (strOf name) vs)) (fun r => .done (r.map (fun _ => .undef)))
          .defer (match (fld s "also").map arrOf with
            | some [x, e] => .op (M.bind (ev E e) (fun v => fun h => setVar E (srcVar h (strOf x)) false v h)) (fun r => match r with
                | .ok _ => run
                | .error e => .done (.error e))
            | _ => run) next))
      | _ => next (.ok .undef)
    else if let some es := fld s "say" then
      .op ((arrOf es).mapM (ev E)) (fun r => match r with
        | .ok vs => .say vs (next (.ok .undef))
        | .error e => k (.error e))
    else if (fld s "effect").isSome then .effect (bodies.findIdx (fun b => b == (fld s "effect").getD .null)) (next (.ok .undef))
    else if (fld s "flush").isSome then .flush (next (.ok .undef))
    else if let some b := fld s "try" then
      stmts E picks bodies (arrOf b) (fun r => match r with
        | .ok _ => next (.ok .undef)
        | .error e => .say [.prim (.str "@error"), .prim (.str (errCode e))] (next (.ok .undef)))
    else next (.ok .undef)

/-- A value as the generated tests print it: `undefined`, a hole, the entries of a `Map` or `Set` and a
  `Date` are tagged, and a structured clone is a plain object (sec-snapshot-clone). -/
partial def showV (objs : List ObjD) (h : H XP) (v : XJ XP) : Json :=
  match v with
  | .undef => Json.mkObj [("$", .str "undefined")]
  | .prim p => primJson p
  | .prx _ => .str "[state proxy]"
  | .ho i => match h.objs[i]? with
    | some (.ord true props len) => .arr ((List.range len).map (fun n =>
        match lookupKey props (.idx n) with
        | some x => showV objs h x
        | none => Json.mkObj [("$", .str "hole")])).toArray
    | some (.ord false props _) => Json.mkObj (props.map (fun (k, x) =>
        (match keyJson k with | .str s => s | _ => "", showV objs h x)))
    | some (.mapOf v) => Json.mkObj [("$", .str "Map"), ("entries", ents v)]
    | some (.setOf v) => Json.mkObj [("$", .str "Set"), ("entries", ents v)]
    | some (.dateOf _) => Json.mkObj [("$", .str "Date")]
    | none => .null
  | .ext a =>
    let fresh := a ≥ 1000
    match objs[a % 1000]? with
    | none => .null
    | some o => match o.kind with
      | .eventTarget => Json.mkObj [("$", .str "EventTarget")]
      | .plain | .array | .other =>
        let ps := o.props.filterMap (fun (k, d) => match d with
          | .data x _ true _ => some (match keyJson k with | .str s => s | _ => "", showV objs h x)
          | _ => none)
        if fresh || o.kind = .plain then Json.mkObj ps else Json.mkObj [("$", .str "original")]
      | _ => Json.mkObj [("$", .str "original")]
where
  /-- The entries of a `Map` or `Set` outside the runtime (sec-snapshot-clone). -/
  ents (v : XJ XP) : Json := match v with
    | .ext a => .arr (((objs[a]?).elim [] (·.entries)).map (showV objs h)).toArray
    | _ => .arr #[]

/-- An event as a line of the log of the generated tests (sec-annex-d-core-executable). -/
def line (objs : List ObjD) (cbs : List (List Json)) (labels : List (Option String)) : Ev XP → List Json
  | .thunk _ => []
  | .cbExpr i => match labels.getD i none with
    | some l => [.arr #[.str "expr", .str l]]
    | none => []
  | .call _ f args h =>
    .arr (((args.head?.map (showV objs h)).getD .null) :: .num f :: args.tail.map (showV objs h)).toArray ::
      (cbs.getD f []).filterMap (fun a => (fld a "same").map (fun p => match arrOf p with
        | [m, n] => .arr #[.str "same", .bool (decide (args.getD (natOf m) .undef = args.getD (natOf n) .undef))]
        | _ => .null))
  | .say [.prim (.str "@error"), .prim (.str c)] _ => [.arr #[.str "error", .str c]]
  | .say vs h => [.arr (.str "say" :: vs.map (showV objs h)).toArray]
  | .effect _ => []

/-- All the statements of a list, those of effects and `try` included (sec-annex-d-core-executable). -/
partial def allStmts (l : List Json) : List Json :=
  l.flatMap (fun s => s :: (allStmts (arrOf ((fld s "effect").getD .null)) ++ allStmts (arrOf ((fld s "try").getD .null))))

/-- The signals that iterating over the Map or Set `v` reads, from the pairs of the input
  (sec-annex-d-core-executable). -/
def iterOf (l : List (List Json)) (_ : List (HObj XP)) (v : XJ XP) : List Nat :=
  l.filterMap (fun p => match p, v with
    | [a, s], .ext b => if natOf a = b then some (natOf s) else none
    | _, _ => none)

/-- The subcommand `pkg-06-props-08` (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let lst (k : String) : List Json := arrOf ((fld j k).getD (.arr #[]))
  let objs := (lst "objs").map objOf
  let gets := (lst "fns").map fnOf
  let cbs := (lst "cbs").map arrOf
  let script := lst "script"
  let handlers := (lst "handlers").map arrOf
  let all := allStmts (script ++ handlers.flatten)
  let picks := all.filterMap (fun s => fld s "with")
  let bodies := all.filterMap (fun s => fld s "effect")
  let labels := (allStmts script).filterMap (fun s => (fld s "inspect").map (fun _ => (fld s "label").map strOf))
  let E := env objs gets cbs picks
  let C : Ctx XP := ⟨E, cloneAt, 64, iterOf ((lst "iter").map arrOf)⟩
  let B : Nat → Code XP := fun b => stmts E picks bodies (arrOf (bodies.getD b .null)) .done
  let say (r : Except Err (XJ XP)) (k : Code XP) : Code XP := match r with
    | .ok _ => k
    | .error e => .say [.prim (.str "@error"), .prim (.str (errCode e))] k
  let whole : Code XP := stmts E picks bodies script (fun r => say r (.flush
    (handlers.foldr (fun hd k => stmts E picks bodies hd (fun r => say r (.flush k))) (.done (.ok .undef)))))
  let w0 : W XP := ⟨⟨[], [], 1, none, 0, false, [], [], [], []⟩, fun _ => .unset, [], [], [], false, 0, [], []⟩
  let w := (runCode C (flushN C B 100) whole w0).2
  pure (Json.mkObj [("log", .arr ((w.trace.flatMap (line objs cbs labels)).toArray))])

/-- The commands of package 06-props-08 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-06-props-08",
     summary := "run a component with $inspect and its event handlers, and list the calls of the callbacks (Annex D.1, package 06-props-08)",
     run := run }]

end SvelteReactivity.Pkg06Props08.Cmd
