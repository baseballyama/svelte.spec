/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): the subcommand
  `component-props` of `svelte-model` (sec-annex-d-core-executable). It runs, on the machine of
  `Lifecycle.lean`, the instance of a child component whose props object is the one that `createProps`
  gives for the attributes of a component element of a parsed component (or `mountObj` for `mount`), the
  effects of the child that read it, the effect of the wrapper element of the custom properties, and the
  operations of the parent, each followed by a flush. The definitions that it runs are those of the
  theorems (`createProps`, `propsGet`, `propsHas`, `propsKeys`, `access`, `wrapperDecls`, `objProps`).

  Input (JSON):
    { "component": <SvelteCore.Component>?,  its first component element is instantiated
      "exprs": [[text, <op>]...],            what the expressions of the element do, by source text
      "objs": [...], "fns": [...],           as in `state-ext`
      "vars": [[name, kind, <val>]...],      variables of the parent; kind: "state", "raw" or "plain"
      "mount": {"props": <op>?}?,            `mount` instead of a component element
      "declared": [name...]?,                the props that the child declares, if it reads no others
      "reads": [<read>...],                  one effect each
      "steps": [[<act>...]...] }             each followed by a flush
    <op> ::= {"var": x} | {"path": [x, key...]} | {"val": <val>} | {"log": [label, <op>]}
    <read> ::= {"get": k} | {"has": k} | {"keys": true} | {"same": [k, k]} | {"parent": <op>}
    <act> ::= {"assign": [x, <val>]} | {"set": [x, [key...], key, <val>]} | {"del": [x, [key...], key]}
            | {"handler": <read>}            a read outside effects, whose result is logged
  <val> is as in `state-ext`, or {"props": [[key, <val>]...]}, an object literal with its keys in order.
  Output: { "views": [[<result>...]...],     the last result of each read, after the mount and each step
            "logs": [[...]...],              the console lines of the mount and of each step
            "decls": [[[name, value]...]...] the declarations of the wrapper element }
  The console line "init" is logged by each creation of an instance of the child.
-/
import SvelteReactivity.StateExtCommand
import SvelteReactivity.Pkg15Components04

namespace SvelteReactivity.Pkg15Components04.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.Cmd
open SvelteCore (Js AttrItem)

/-- A field of a JSON object of the input (sec-annex-d-core-executable). -/
def fld (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A variable of the parent: a source, or the value of a variable without a rune (sec-state-variables). -/
inductive Var where
  | src (n : Nat) (raw : Bool)
  | plain (v : XJ XP)

/-- The scope of the parent (sec-annex-d-core-executable). -/
abbrev Scope := List (String × Var)

/-- A value of the input: `{"props": [[key, <val>]...]}` allocates an ordinary object with these properties in
  this order (an object literal, which `lit` would sort), any other is `valIn` (sec-annex-d-core-executable). -/
def valIn' : Nat → Json → M XP (XJ XP)
  | 0, _ => M.pure .undef
  | fuel + 1, j =>
    match fld j "props" with
    | some ps => M.bind ((arrOf ps).mapM (fun p => match arrOf p with
        | [k, v] => M.bind (valIn' fuel v) (fun v => M.pure (StateExt.Cmd.keyOf k, v))
        | _ => M.pure (.str "", .undef))) (fun ps => allocObj (.ord false ps 0))
    | none => StateExt.Cmd.valIn j

/-- `valIn'` to the depth of the inputs (sec-annex-d-core-executable). -/
def valIn (j : Json) : M XP (XJ XP) := valIn' 8 j

/-- A read of a variable (sec-state-variables). -/
def readVar (sc : Scope) (x : String) : M XP (XJ XP) :=
  match sc.lookup x with
  | some (.src n _) => getVar n
  | some (.plain v) => M.pure v
  | none => M.throw .typeError

/-- What an expression of the parent does (sec-annex-d-core-executable). -/
def evalOp (E : Env XP) (sc : Scope) : Nat → Json → M XP (XJ XP)
  | 0, _ => M.pure .undef
  | fuel + 1, j =>
    if let some x := fld j "var" then readVar sc (x.getStr?.toOption.getD "")
    else if let some p := fld j "path" then
      match arrOf p with
      | x :: ks => M.bind (readVar sc (x.getStr?.toOption.getD "")) (fun v => walk E v ks)
      | [] => M.pure .undef
    else if let some p := fld j "log" then
      match arrOf p with
      | [l, o] => M.bind (logLine (l.getStr?.toOption.getD "")) (fun _ => evalOp E sc fuel o)
      | _ => M.pure .undef
    else valIn ((fld j "val").getD .null)

/-- Whether an expression reads no variable with a rune: the reference implementation evaluates it once
  (Annex E). -/
def constOp (sc : Scope) : Nat → Json → Bool
  | 0, _ => true
  | fuel + 1, j =>
    let isPlain (x : Json) : Bool := match sc.lookup (x.getStr?.toOption.getD "") with
      | some (.src _ _) => false
      | _ => true
    if let some x := fld j "var" then isPlain x
    else if let some p := fld j "path" then (arrOf p).head?.elim true isPlain
    else if let some p := fld j "log" then (arrOf p).all (constOp sc fuel)
    else true

/-- ToString of a primitive (ECMA-262 7.1.17), for the primitives of the executable model (sec-annex-d-core-executable). -/
def primStr : XP → String
  | .int n => toString n
  | .str s => s
  | .bool b => toString b
  | .null => "null"
  | .sym _ => ""

/-- An assignment of a variable of the parent (sec-state-variables). -/
def writeVar (E : Env XP) (sc : Scope) (x : String) (v : XJ XP) : M XP Unit :=
  match sc.lookup x with
  | some (.src n raw) => setVar E n raw v
  | _ => M.throw .typeError

/-- The host that the input gives (`Host`) (sec-annex-d-core-executable). -/
def hostOf (E : Env XP) (sc : Scope) (exprs : List (String × Json)) : Host XP where
  ev e := match exprs.lookup e.text with
    | some o => evalOp E sc 8 o
    | none => M.throw .typeError
  once e := (exprs.lookup e.text).elim true (constOp sc 8)
  str := .str
  tt := .bool true
  isNull p := decide (p = .null)
  toStr v := match v with
    | .prim p => M.pure (primStr p)
    | .undef => M.pure "undefined"
    | v => M.bind (E.toPrim v) (fun p => M.pure (primStr p))
  bget e := match exprs.lookup e.text with
    | some o => evalOp E sc 8 o
    | none => M.throw .typeError
  bset e v := writeVar E sc e.text v
  att _ := 0

/-- The first component element of a list of nodes (sec-annex-d-core-executable). -/
def firstElement : List SvelteCore.Node → Option (List AttrItem)
  | [] => none
  | .element e :: ns => if e.form = .component then some e.attributes else firstElement ns
  | _ :: ns => firstElement ns

/-- The props of the child: the three operations, and [[Get]] through the declared names (sec-annex-d-core-executable). -/
structure Access' where
  obj : PropsObj XP
  get : PKey → M XP (XJ XP)

/-- A read of the child, as a JSON result (sec-component-props-layers). -/
def readOf (E : Env XP) (sc : Scope) (A : Access') (r : Json) : M XP Json :=
  if let some k := fld r "get" then M.bind (A.get (StateExt.Cmd.keyOf k)) (fun v => M.pure (valJson v))
  else if let some k := fld r "has" then M.bind (A.obj.has (StateExt.Cmd.keyOf k)) (fun b => M.pure (.bool b))
  else if (fld r "keys").isSome then
    M.bind A.obj.keys (fun ks => M.pure (.arr (ks.map StateExt.Cmd.keyJson).toArray))
  else if let some p := fld r "same" then
    match arrOf p with
    | [a, b] => M.bind (A.get (StateExt.Cmd.keyOf a)) (fun x => M.bind (A.get (StateExt.Cmd.keyOf b)) (fun y =>
        M.pure (.bool (decide (x = y)))))
    | _ => M.pure .null
  else if let some o := fld r "parent" then M.bind (evalOp E sc 8 o) (fun v => M.pure (valJson v))
  else M.pure .null

/-- A line that the command reads back: the result `j` of the effect `e` (sec-annex-d-core-executable). -/
def outLine (e : Nat) (j : Json) : String := "#" ++ Json.compress (.arr #[.num e, j])

/-- An assignment to a property of an object that is not a state proxy: the object is changed, and nothing
  is a signal (ECMA-262 OrdinarySet, for the ordinary objects of the runtime) (sec-annex-d-core-executable). -/
def plainSet (i : Nat) (k : PKey) (v : Option (XJ XP)) : M XP Unit := fun h =>
  let upd (ps : List (PKey × XJ XP)) : List (PKey × XJ XP) :=
    match v with
    | none => ps.filter (fun p => p.1 ≠ k)
    | some x => if ps.any (fun p => p.1 = k) then ps.map (fun p => if p.1 = k then (k, x) else p) else ps ++ [(k, x)]
  .ret (.ok () { h with objs := match h.objs[i]? with
    | some (.ord arr ps len) => lset h.objs i (.ord arr (upd ps) len)
    | _ => h.objs })

/-- An operation of the parent, or a read of the child in an event handler (sec-reactivity-agent-state). -/
def actOf (E : Env XP) (sc : Scope) (A : Access') (a : Json) : M XP Unit :=
  if let some p := fld a "assign" then
    match arrOf p with
    | [x, v] => M.bind (valIn v) (writeVar E sc (x.getStr?.toOption.getD ""))
    | _ => M.pure ()
  else if let some p := fld a "set" then
    match arrOf p with
    | [x, ks, k, v] => M.bind (readVar sc (x.getStr?.toOption.getD "")) (fun o => M.bind (walk E o (arrOf ks)) (fun o =>
        M.bind (valIn v) (fun v => match o with
          | .ho i => plainSet i (StateExt.Cmd.keyOf k) (some v)
          | o => vSet E o (StateExt.Cmd.keyOf k) v)))
    | _ => M.pure ()
  else if let some p := fld a "del" then
    match arrOf p with
    | [x, ks, k] => M.bind (readVar sc (x.getStr?.toOption.getD "")) (fun o => M.bind (walk E o (arrOf ks)) (fun o =>
        match o with
          | .ho i => plainSet i (StateExt.Cmd.keyOf k) none
          | o => vDelete E o (StateExt.Cmd.keyOf k)))
    | _ => M.pure ()
  else if let some r := fld a "handler" then
    M.bind (readOf E sc A r) (fun j => logLine j.compress)
  else M.pure ()

/-- Creates the variables of the parent, in order (sec-state-variables). -/
def initVars (E : Env XP) : List Json → Scope → M XP Scope
  | [], sc => M.pure sc
  | d :: ds, sc =>
    match arrOf d with
    | [x, k, v] => M.bind (valIn v) (fun v =>
        let name := x.getStr?.toOption.getD ""
        match k.getStr?.toOption.getD "" with
        | "state" => M.bind (stateVar E false v) (fun n => initVars E ds (sc ++ [(name, .src n false)]))
        | "raw" => M.bind (stateVar E true v) (fun n => initVars E ds (sc ++ [(name, .src n true)]))
        | _ => initVars E ds (sc ++ [(name, .plain v)]))
    | _ => initVars E ds sc

/-- The result of a program from a memory, with nothing written to the machine (sec-annex-d-core-executable). -/
def resultOf {α : Type} (m : M XP α) (h : H XP) : Except String (α × H XP) :=
  match ((m h).exec (fun _ => svEq O) (fun i => if i = cell then .mem h else .unset)).1 with
  | .ok a h => .ok (a, h)
  | .err _ _ => .error "an exception at the creation of the props object"

/-- The subcommand `component-props` (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let objs := (arrOf ((fld j "objs").getD (.arr #[]))).map StateExt.Cmd.objOf
  let fns := (arrOf ((fld j "fns").getD (.arr #[]))).map fnOf
  let E := envN objs fns 8
  let exprs := (arrOf ((fld j "exprs").getD (.arr #[]))).filterMap (fun p => match arrOf p with
    | [t, o] => t.getStr?.toOption.map (·, o)
    | _ => none)
  let reads := arrOf ((fld j "reads").getD (.arr #[]))
  let steps := (arrOf ((fld j "steps").getD (.arr #[]))).map arrOf
  let vars := arrOf ((fld j "vars").getD (.arr #[]))
  let h0 : H XP := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
  let (sc, h1) ← resultOf (initVars E vars []) h0
  let I := hostOf E sc exprs
  -- the props object: the operations that the instance effect performs when it is created, and its layers
  let (items, create, A) ← match fld j "mount" with
    | some m => do
      let o : Option (M XP (XJ XP)) := (fld m "props").map (evalOp E sc 8)
      let prog : M XP (XJ XP) := match o with
        | some o => M.bind o (fun v => mountObj (some v))
        | none => mountObj none
      let (v, _) ← resultOf prog h1
      let P := objProps E v
      pure (([] : List AttrItem), M.bind prog (fun _ => M.pure ()), (⟨P, P.get⟩ : Access'))
    | none => do
      let c : SvelteCore.Component ← fromJson? ((fld j "component").getD .null)
      let some items := firstElement c.fragment | throw "no component element"
      let (L, _) ← resultOf (createProps I items []) h1
      let get := match fld j "declared" with
        | some d => (access E ((arrOf d).map StateExt.Cmd.keyOf) L).get
        | none => propsGet E L
      pure (items, M.bind (createProps I items []) (fun _ => M.pure ()), (⟨Pkg15Components04.objOf E L, get⟩ : Access'))
  let customs := customAttrs items
  let n := reads.length
  let body (e : Nat) : M XP Unit :=
    if e = 0 then untrack (M.bind create (fun _ => logLine "init"))
    else if e ≤ n then M.bind (readOf E sc A (reads.getD (e - 1) .null)) (fun r => logLine (outLine e r))
    else M.bind (wrapperDecls I customs) (fun ds => logLine (outLine e
      (.arr (ds.map (fun d => Json.arr #[.str d.1, .str d.2])).toArray)))
  let g : Graph (SV XP) := ⟨fun _ => .pure .missing, fun e => react .effect (body e), n + 2,
    fun e => if e = 0 then none else some 0, fun e => if e = 0 then .branch else .user, fun _ _ => none,
    some (fun _ => svEq O), none, fun _ => false, .spec⟩
  let flushed (st : St (SV XP)) : Except String (St (SV XP)) :=
    match flush g 2000 st with
    | .ok st' => .ok st'
    | .depthExceeded _ => .error "effect_update_depth_exceeded"
    | .error _ => .error "an exception in an effect"
  let st0 := init g (fun i => if i = cell then .mem h0 else .unset)
  let st1 ← flushed (topRun g (top (M.bind (initVars E vars []) (fun _ => M.pure ()))) st0)
  let (_, states) ← steps.foldlM (fun (acc : St (SV XP) × List (St (SV XP))) acts => do
    let st ← flushed (acts.foldl (fun st a => topRun g (top (actOf E sc A a)) st) acc.1)
    pure (st, acc.2 ++ [st])) (st1, [st1])
  -- the last result of each effect, and the console lines of each step
  let empty : List Json := List.replicate (n + 1) .null
  let (views, logs, _, _) := states.foldl (fun (acc : List (List Json) × List (List Json) × List Json × Nat) st =>
    let (views, logs, cur, at_) := acc
    let lines := (memOf st).log
    let (cur, out) := (lines.drop at_).foldl (fun (acc : List Json × List Json) l =>
      match l.toList with
      | '#' :: r => match Json.parse (String.ofList r) with
        | .ok (.arr #[.num e, v]) => (acc.1.set (e.mantissa.toNat - 1) v, acc.2)
        | _ => acc
      | _ => (acc.1, acc.2 ++ [.str l])) (cur, [])
    (views ++ [cur], logs ++ [out], cur, lines.length)) ([], [], empty, 0)
  let arr2 (x : List (List Json)) : Json := .arr (x.map (fun l => Json.arr l.toArray)).toArray
  pure (Json.mkObj [("views", arr2 (views.map (·.take n))), ("logs", arr2 logs),
    ("decls", .arr (views.map (fun v => v.getD n .null)).toArray)])

/-- The command over a list of inputs (sec-annex-d-core-executable). -/
def runAll' (j : Json) : Except String Json := do
  let xs ← j.getArr?
  let ys ← xs.mapM run
  pure (.arr ys)

/-- The commands of the package (`svelte-model component-props`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "component-props",
     summary := "the props object of a component element or of mount: what the child reads on creation and after each change of the parent's state (chapter 15)",
     run := runAll' }]

end SvelteReactivity.Pkg15Components04.Cmd
