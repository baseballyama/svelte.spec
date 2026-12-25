/-
  Annex D.1, package 06-props-05: the command `svelte-model pkg-06-props-05` (sec-annex-d-core-executable), which
  runs the definitions of the theorems of the package on a parent and a child component that assigns its props, given as JSON:

    { "src": [E...], "der": [D...], "props": O, "pattern": [P...], "script": [S...], "eff": [[S...]...], "ops": [Op...] }

  * E, D, S and P are those of `svelte-model pkg-06-props-04`. A definition {"bind": [S...], "set": [S...]} of the props object has a setter,
    whose code has the assigned value as its first value. The props object O may also be {"own": [[key, F]...], "protos": [[[key, F]...]...]}: an ordinary
    object with a prototype chain (`JsObj`).
  * The statements of the child may also be {"assignProp": [local, E]} (WritePropReference), {"assignLit": [local, L]} (the assignment of an object or array
    literal), {"assignObj": [local, E, L]} (the assignment of an object that exists already and has the keys of L at each depth), {"update": [local, op]} with op one of `++x`, `x++`, `--x` and `x--`, {"forHead": [local, [E...], [S...]]} (a `for` statement whose head is the prop,
    the values of the iteration, and its body), {"same": [E, E]} (IsStrictlyEqual) and {"has": i} (whether a state proxy has the property of source i).
  * `script` runs in the instance script of the child, after its props were initialized, before the effects.
  * An operation is {"run": [S...]}, {"input": [local, E]} (an event of an element with `bind:` on the prop) or {"flush": true}.

  Output: "setters", for each prop whether it has a [[Setter]]; "script", the completion of the script; and for each operation its completion, the number of runs of
  each effect ("eff") and the value that each effect recorded last ("seen").
-/
import SvelteReactivity.Pkg06Props05Bound
import SvelteReactivity.Pkg06Props04Command

namespace SvelteReactivity.Pkg06Props05.Cmd

open Lean SvelteReactivity SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02 (W)
open SvelteReactivity.Pkg05DerivedEffects02.Cmd (Prim N arr idx nat evalE actOf valJ)
open SvelteReactivity.Pkg06Props04 (PropsObj PropDecl HOp literal pushC actV start fallbackFn)
open SvelteReactivity.Pkg06Props04.Cmd (u str cellsOf layerOf patternOf litOf sources)

/-- What the statements of a function mean: the props that they name, and the source that records the values of the running effect. -/
structure Scope where
  refs : String → Option (PRef Prim) := fun _ => none
  out : Nat := 0

instance : Inhabited (Code Prim) := ⟨.ret .undef⟩

/-- The code of a function (sec-updatereaction). -/
partial def codeOf (s : Scope) (code : List Json) (env : List (JV Prim)) : Code Prim :=
  match code with
  | [] => .ret .undef
  | j :: rest =>
    let e := evalE env
    let push : JV Prim → Code Prim := fun v => codeOf s rest (env ++ [v])
    let on (l : Json) (f : PRef Prim → Code Prim) : Code Prim := match s.refs (str l) with
      | some p => (f p).andThen push
      | none => typeError
    if let .ok v := j.getObjVal? "ret" then .ret (e v)
    else if let .ok l := j.getObjVal? "read" then on l (fun p => p.ref.read u)
    else if let .ok a := j.getObjVal? "assignProp" then on (idx a 0) (fun p => p.write u (e (idx a 1)))
    else if let .ok a := j.getObjVal? "assignLit" then on (idx a 0) (fun p => match litOf (idx a 1) with
      | .obj fs => p.assignLiteral u fs
      | .val v => p.write u v)
    else if let .ok a := j.getObjVal? "assignObj" then on (idx a 0) (fun p => match litOf (idx a 2) with
      | .obj fs => p.assignObject u fs (e (idx a 1))
      | .val _ => p.write u (e (idx a 1)))
    else if let .ok a := j.getObjVal? "update" then
      let op := str (idx a 1)
      on (idx a 0) (fun p => p.update N u (op = "++x" ∨ op = "--x") (op = "++x" ∨ op = "x++"))
    else if let .ok a := j.getObjVal? "forHead" then
      on (idx a 0) (fun p => forHead u p (codeOf s (arr (idx a 2)) env) ((arr (idx a 1)).map e))
    else if let .ok a := j.getObjVal? "same" then push (.prim (.bool (jsEq N.toPrimOracle (e (idx a 0)) (e (idx a 1)))))
    else if let .ok i := j.getObjVal? "has" then (Pkg06Props04.getC (.src (nat i))).andThen (fun v => push (.prim (.bool (v ≠ .prim u))))
    else if let .ok a := j.getObjVal? "push" then pushC (fun n => .num n) (e (idx a 0)) (nat (idx a 1)) (e (idx a 2)) push
    else if let .ok v := j.getObjVal? "see" then actV (.set s.out (e v)) push
    else match actOf env j with
      | some a => actV a push
      | none => codeOf s rest env

def defOf (j : Json) : Pkg06Props04.Def Prim :=
  if let .ok c := j.getObjVal? "get" then .getter (codeOf {} (arr c) [])
  else if let .ok c := j.getObjVal? "bind" then .accessor (codeOf {} (arr c) []) (fun v => codeOf {} (arr (j.getObjValD "set")) [v])
  else .val (evalE [] (j.getObjValD "val"))

def defsOf (j : Json) : List (String × Pkg06Props04.Def Prim) := (arr j).map (fun p => (str (idx p 0), defOf (idx p 1)))

def propsOf (absent : Nat) (j : Json) : PropsObj Prim :=
  if let .ok c := j.getObjVal? "proxy" then .proxy (cellsOf absent c)
  else if let .ok o := j.getObjVal? "own" then JsObj.toProps ⟨defsOf o, (arr (j.getObjValD "protos")).map defsOf⟩
  else .layers ((arr (j.getObjValD "layers")).map (fun l =>
    if let .ok ds := l.getObjVal? "static" then .static (defsOf ds) else layerOf absent l))

/-- The deriveds: those of the program, and those of the props. -/
def declsOf (j : Json) (O : PropsObj Prim) (pat : List (PropDecl Prim)) (d : Nat) : Decl Prim :=
  let ders := arr (j.getObjValD "der")
  let nd := ders.length
  if d < nd then .expr (codeOf {} (arr ((ders.getD d Json.null).getObjValD "expr")) [])
  else match pat[(d - nd) / 2]? with
    | some p =>
      if (d - nd) % 2 = 0 then .expr (fallbackFn p.bindable (p.fallback.getD (.ret .undef)))
      else .expr ((p.ref O).value u)
    | none => .expr (.ret .undef)

/-- A completion as JSON. -/
def compJ (w : W Prim) : Cmp Prim → String × Json
  | .ok v => ("ok", valJ w.st v)
  | .error x => ("throw", valJ w.st x)

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  let absent := (arr (j.getObjValD "src")).length
  let O := propsOf absent (j.getObjValD "props")
  let nd := (arr (j.getObjValD "der")).length
  let pat := patternOf nd j
  let effs := (arr (j.getObjValD "eff")).toArray
  let g0 : Graph Prim := { N := N, decl := declsOf j O (pat.map (·.1)), eff := fun _ => .ret .undef, nEff := 0 }
  -- InitializeProp for each property of the pattern, in order
  let init := pat.foldl (fun (acc : Except (JV Prim) (List (String × PRef Prim)) × W Prim) (p : PropDecl Prim × Bool) =>
    match acc.1 with
    | .error x => (.error x, acc.2)
    | .ok ps =>
      let i := initRef g0 .effect u (p.1.ref O) p.2 acc.2.st {}
      (match i.2.res with
        | .error x => .error x
        | .ok _ => .ok (ps ++ [(p.1.name, i.1)]),
       { acc.2 with st := i.2.st })) (.ok [], start (sources j) (fun _ => true))
  match init with
  | (.error x, w) => .ok (Json.mkObj [("init", Json.mkObj [("throw", valJ w.st x)])])
  | (.ok ps, w) =>
    let scope : Scope := { refs := fun l => ps.lookup l }
    let g : Graph Prim := { g0 with
      eff := fun e => codeOf { scope with out := absent + 1 + e } (arr (effs.getD e Json.null)) []
      nEff := effs.size }
    let script := codeOf scope (arr (j.getObjValD "script")) []
    let w1 := after g .effect script w {}
    let step := fun (acc : List Json × W Prim) (o : Json) =>
      let r : W Prim × Cmp Prim :=
        if let .ok c := o.getObjVal? "run" then (Pkg05DerivedEffects02.Op.handler (codeOf scope (arr c) [])).run g acc.2
        else if let .ok a := o.getObjVal? "input" then
          match scope.refs (str (idx a 0)) with
          | some p => ((inputEvent (elementBinding u p) (evalE [] (idx a 1))).run g u acc.2, .ok .undef)
          | none => (acc.2, .ok .undef)
        else (Pkg05DerivedEffects02.Op.flush 100).run g acc.2
      (acc.1 ++ [Json.mkObj [compJ r.1 r.2,
        ("eff", Json.arr ((List.range g.nEff).map (fun e => toJson (r.1.eruns e))).toArray),
        ("seen", Json.arr ((List.range g.nEff).map (fun e => valJ r.1.st (r.1.st.d.sval (absent + 1 + e)))).toArray)]], r.1)
    .ok (Json.mkObj [("setters", Json.arr (ps.map (fun p => Json.bool p.2.setter)).toArray),
      ("script", Json.mkObj [compJ w1 (exec g.N (upd g) .effect script w.st {}).res]),
      ("steps", Json.arr ((arr (j.getObjValD "ops")).foldl step ([], w1)).1.toArray)])

/-- The command of the package 06-props-05 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-06-props-05",
     summary := "run a child component that assigns its props, bound or not, while the state of the parent changes (Annex D.1, package 06-props-05)",
     run := run }]

end SvelteReactivity.Pkg06Props05.Cmd
