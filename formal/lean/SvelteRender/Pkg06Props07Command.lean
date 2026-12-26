/-
  Annex D.6 (SvelteRender), package 06-props-07: the subcommand `pkg-06-props-07` of `svelte-model` (sec-annex-d-core-executable). It runs, on the machine of `Lifecycle.lean`, the instance of a child component with a props declaration whose
  target binds an object (the identifier form, or a pattern with a rest property), the effects of the child that read the object through the variable, and the operations of the parent and of the child, each step followed by a flush. The
  definitions that it runs are those of the theorems: `restOf`, `getOf`, `hasOf`, `keysOf`, `copyRest`, `writeOf`, `declareVar`, `readVar`, `assignVar`, `createProps`, `objProps`, `contentEntries`, `contentNames`.

  Input (JSON): the fields "component", "exprs", "objs", "fns", "vars", "mount" and "steps" of `component-props`, and
    { "target": "identifier" | [["name" | "string" | "number", text]...],   the target; the keys of the other properties of the pattern
      "dev": b,                                                              development mode
      "reads": [<read>...] }                                                 one effect each
    <read> ::= {"get": k} | {"has": k} | {"keys": true}                      through the variable
             | {"desc": k} | {"copy": true}                                  of the object that the declaration created
             | {"alias": <read>}                                             of that object through another variable
             | {"parent": <op>}                                              an expression of the parent
    <act> ::= the acts of the parent of `component-props`, or, in an event handler of the child,
              {"write": [k, <val>]} | {"add": [k, n]}                        `x[k] = v` and `x[k] += n`, which log the exception that they throw
            | {"reassign": <val>} | {"handler": <read>}                      `x = v`, and a read whose result is logged
  The layers of the props object include those that the implementation adds (sec-props-conventions): `reservedNames`, which are hidden (`reserved_get`, `reserved_has`, `reserved_keys`). The content of the element gives snippets, shown as "[object]".
  Output: { "views": [[<result>...]...], "logs": [[...]...] }, as `component-props`.
-/
import SvelteReactivity.Pkg15Components04Command
import SvelteReactivity.Pkg06Props07Reqs
import SvelteRender.Pkg06Props07Children

namespace SvelteRender.Pkg06Props07.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.Cmd SvelteReactivity.Pkg15Components04 SvelteReactivity.Pkg06Props07
open SvelteReactivity.Pkg15Components04.Cmd hiding readOf readVar run Scope valIn
open SvelteStatic.Pkg06Props03 (PropKey)
open SvelteCore (AttrItem)

/-- The reserved keys of the reference implementation (Annex E). -/
def reservedNames : List String := ["$$slots", "$$events", "$$legacy"]

/-- They start with `$$` (sec-props-conventions): the hypothesis of `identifier_exposes` and `children_exposed`. -/
theorem reservedNames_ok : ∀ n ∈ reservedNames, SvelteStatic.Pkg06Props03.reserved n = true := by decide

/-- The first component element of a list of nodes (sec-annex-d-core-executable). -/
def componentOf : List SvelteCore.Node → Option SvelteCore.Element
  | [] => none
  | .element e :: ns => if e.form = .component then some e else componentOf ns
  | _ :: ns => componentOf ns

/-- The target of the input (sec-props-rune-syntax). -/
def targetOf (j : Json) : Target :=
  match j with
  | .arr ks => .pattern (ks.toList.filterMap (fun p => match arrOf p with
      | [.str "name", .str s] => some (PropKey.name s)
      | [.str "string", .str s] => some (.string s)
      | [.str "number", .str s] => some (.number s)
      | _ => none))
  | _ => .identifier

/-- What the child reads: the props object that the declaration created, and the variable (sec-props-rune-client). -/
structure Child where
  obj : RestObj XP
  var : Nat

/-- A read (props.rest.contents, props.identifier.contents), as a JSON result: through the variable, or, below "alias", of the object that the declaration created. -/
def readOf (E : Env XP) (sc : Pkg15Components04.Cmd.Scope) (C : Child) : Nat → M XP (Val XP) → Json → M XP Json
  | 0, _, _ => M.pure .null
  | fuel + 1, var, r =>
    if let some k := fld r "get" then M.bind var (fun x => M.bind (getOf E C.obj (Cmd.keyOf k) x) (fun v => M.pure (valJson v)))
    else if let some k := fld r "has" then M.bind var (fun x => M.bind (hasOf E C.obj (Cmd.keyOf k) x) (fun b => M.pure (.bool b)))
    else if (fld r "keys").isSome then M.bind var (fun x => M.bind (keysOf E C.obj x) (fun ks => M.pure (.arr (ks.map keyJson).toArray)))
    else if let some k := fld r "desc" then M.bind (C.obj.gop (Cmd.keyOf k)) (fun d => match d with
      | some (.data v _ e c) => M.pure (.arr #[valJson v, .bool e, .bool c])
      | _ => M.pure .null)
    else if (fld r "copy").isSome then M.bind (copyRest C.obj) (fun ps => M.pure (.arr (ps.map (fun p => Json.arr #[keyJson p.1, valJson p.2])).toArray))
    else if let some a := fld r "alias" then readOf E sc C fuel (M.pure .rest) a
    else if let some o := fld r "parent" then M.bind (evalOp E sc 8 o) (fun v => M.pure (valJson v))
    else M.pure .null

/-- `try { ... } catch (e) { console.log(...) }`: the code of the runtime error, or the name of the exception (sec-annex-d-core-executable). -/
def caught (m : M XP Unit) : M XP Unit := fun h => (m h).bind fun r => match r with
  | .ok _ h' => .ret (.ok () h')
  | .err e h' => logLine (match e with | .rt c => c | .typeError => "TypeError" | .rangeError => "RangeError") h'

/-- An operation of the child in an event handler (props.rest.readonly, props.rest.reassign), or one of the parent. -/
def childAct (E : Env XP) (sc : Pkg15Components04.Cmd.Scope) (C : Child) (a : Json) : M XP Unit :=
  if let some p := fld a "write" then
    match arrOf p with
    | [k, v] => M.bind (Pkg15Components04.Cmd.valIn v) (fun v => caught (M.bind (Pkg06Props07.readVar C.var) (writeOf E C.obj (Cmd.keyOf k) (.assign v))))
    | _ => M.pure ()
  else if let some p := fld a "add" then
    match arrOf p with
    | [k, .num n] => caught (M.bind (Pkg06Props07.readVar C.var) (writeOf E C.obj (Cmd.keyOf k) (.update (fun old => match old with
        | .prim (.int m) => M.pure (.prim (.int (m + n.mantissa)))
        | _ => M.throw .typeError))))
    | _ => M.pure ()
  else if let some v := fld a "reassign" then M.bind (Pkg15Components04.Cmd.valIn v) (fun v => assignVar C.var (.js v))
  else if let some r := fld a "handler" then M.bind (readOf E sc C 4 (Pkg06Props07.readVar C.var) r) (fun j => logLine j.compress)
  else actOf E sc ⟨⟨fun _ => M.pure .undef, fun _ => M.pure false, M.pure []⟩, fun _ => M.pure .undef⟩ a

/-- The subcommand `pkg-06-props-07` (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let objs := (arrOf ((fld j "objs").getD (.arr #[]))).map Cmd.objOf
  let fns := (arrOf ((fld j "fns").getD (.arr #[]))).map fnOf
  let dev := ((fld j "dev").bind (·.getBool?.toOption)).getD false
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
  -- the props object, the operations that create it, and the declaration of the variable
  let (create, Q) ← match fld j "mount" with
    | some m => do
      let prog : M XP (XJ XP) := match (fld m "props").map (evalOp E sc 8) with
        | some o => M.bind o (fun v => mountObj (some v))
        | none => mountObj none
      let (v, _) ← resultOf prog h1
      pure (M.bind prog (fun _ => declareVar), objProps E v)
    | none => do
      let c : SvelteCore.Component ← fromJson? ((fld j "component").getD .null)
      let some e := componentOf c.fragment | throw "no component element"
      let content := SvelteRender.Pkg15Components05.contentEntries (fun _ => .ext 0) (SvelteRender.Pkg15Components05.contentNames false e.attributes e.children) ++
        reservedNames.map (fun n => .prop (Pkg15Components04.keyOf n) ⟨M.pure (.prim (.bool true)), none⟩)
      let (L, _) ← resultOf (createProps I e.attributes content) h1
      pure (M.bind (createProps I e.attributes content) (fun _ => declareVar), Pkg15Components04.objOf E L)
  let (b, _) ← resultOf create h1
  let C : Child := ⟨restOf Q reservedNames (targetOf ((fld j "target").getD .null)) dev, b⟩
  let n := reads.length
  let body (e : Nat) : M XP Unit :=
    if e = 0 then untrack (M.bind create (fun _ => M.pure ()))
    else M.bind (readOf E sc C 4 (Pkg06Props07.readVar b) (reads.getD (e - 1) .null)) (fun r => logLine (outLine e r))
  let g : Graph (SV XP) := ⟨fun _ => .pure .missing, fun e => react .effect (body e), n + 1,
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
    let st ← flushed (acts.foldl (fun st a => topRun g (top (childAct E sc C a)) st) acc.1)
    pure (st, acc.2 ++ [st])) (st1, [st1])
  -- the last result of each effect, and the console lines of each step
  let (views, logs, _, _) := states.foldl (fun (acc : List (List Json) × List (List Json) × List Json × Nat) st =>
    let (views, logs, cur, at_) := acc
    let lines := (memOf st).log
    let (cur, out) := (lines.drop at_).foldl (fun (acc : List Json × List Json) l =>
      match l.toList with
      | '#' :: r => match Json.parse (String.ofList r) with
        | .ok (.arr #[.num e, v]) => (acc.1.set (e.mantissa.toNat - 1) v, acc.2)
        | _ => acc
      | _ => (acc.1, acc.2 ++ [.str l])) (cur, [])
    (views ++ [cur], logs ++ [out], cur, lines.length)) ([], [], List.replicate n .null, 0)
  let arr2 (x : List (List Json)) : Json := .arr (x.map (fun l => Json.arr l.toArray)).toArray
  pure (Json.mkObj [("views", arr2 views), ("logs", arr2 logs)])

/-- The command over a list of inputs (sec-annex-d-core-executable). -/
def runAll (j : Json) : Except String Json := do
  let xs ← j.getArr?
  let ys ← xs.mapM run
  pure (.arr ys)

/-- The commands of the package (`svelte-model pkg-06-props-07`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-06-props-07",
     summary := "the rest object and the identifier-form object of a props declaration: what the child reads, and assignments to properties and to the variable (chapter 6)",
     run := runAll }]

end SvelteRender.Pkg06Props07.Cmd
