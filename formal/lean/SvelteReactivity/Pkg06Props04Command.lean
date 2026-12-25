/-
  Annex D.1, package 06-props-04: the command `svelte-model pkg-06-props-04` (sec-annex-d-core-executable), which
  runs the definitions of the theorems of the package on a parent and a child component given as JSON:

    { "src": [E...], "der": [D...], "setup": [S...], "props": O, "pattern": [P...], "cder": [D...], "eff": [[S...]...],
      "ops": [Op...] }

  * E, D and S are the expressions, deriveds and statements of `svelte-model pkg-05-derived-effects-02`. `src` and `der` are the state variables
    and deriveds of the program; {"absent": true} is the value of the source of a property that a state proxy does not have. `setup` runs as a
    handler before the child is initialized. `null` stands for `undefined`; a program that needs the value null uses a string that nothing else is.
  * The props object O is {"layers": [L...]} or {"proxy": {key: i}} (a state proxy passed to `mount`, with the source of each key). A layer L is
    {"static": [[key, F]...]}, {"cells": {key: i}} (the spread of a state proxy), or {"plain": {key: E}} (the spread of another object), and a definition
    F is {"val": E}, {"get": [S...]} (an expression attribute) or {"bind": [S...]} (`bind:`, or an own accessor, with this getter).
  * A property P of the pattern is {"key": K, "name": local, "fallback": B, "bindable": bool, "written": bool}, where K is {"id": k}, {"str": k} or
    {"num": k} (the source text k), and B is {"code": [S...]} or {"lit": L}, where L is {key: value or L} or an array literal [value or L...], or absent.
  * The deriveds of the child (`cder`), its effects and the handlers (`ops`) may also use {"read": local} (a read of the local binding),
    {"assignProp": [local, E]} (an assignment to a written prop that is not bound), {"get": {"c": j}} (a derived of the child) {"push": [E, n, E]} (`push` on an array of length n) and, in an effect,
    {"see": E}, which records the value.
  * An operation is {"run": [S...]} or {"flush": true}.

  Output: "init", the completion of the initialization of the child; and for each operation its completion, the number of evaluations of each
  fallback expression ("fb"), the number of runs of each effect ("eff") and the value that each effect recorded last ("seen").
-/
import SvelteReactivity.Pkg06Props04Reqs
import SvelteReactivity.Pkg05DerivedEffects02Command

namespace SvelteReactivity.Pkg06Props04.Cmd

open Lean SvelteReactivity SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02 (W)
open SvelteReactivity.Pkg05DerivedEffects02.Cmd (Prim N arr idx nat evalE actOf valJ)
open SvelteStatic.Pkg06Props03 (PropKey)

/-- The marker of an absent property. -/
def u : Prim := .sym

def fields (j : Json) : List (String × Json) := match j with | .obj m => m.toList | _ => []
def str (j : Json) : String := j.getStr?.toOption.getD ""
def flag (j : Json) (k : String) : Bool := (j.getObjValD k).getBool?.toOption.getD false

/-- What the statements of a function mean: the read of a local binding, the [[Local]] of a prop, the number of the first derived of the child, and
  the source that records the values of the running effect. -/
structure Scope where
  read : String → Code Prim := fun _ => .ret .undef
  loc : String → Nat := fun _ => 0
  child : Nat := 0
  out : Nat := 0

/-- The code of a function (sec-updatereaction). -/
def codeOf (s : Scope) : List Json → List (JV Prim) → Code Prim
  | [], _ => .ret .undef
  | j :: rest, env =>
    let e := evalE env
    let push : JV Prim → Code Prim := fun v => codeOf s rest (env ++ [v])
    if let .ok v := j.getObjVal? "ret" then .ret (e v)
    else if let .ok v := j.getObjVal? "throw" then .throw (e v)
    else if let .ok l := j.getObjVal? "read" then (s.read (str l)).andThen push
    else if let .ok a := j.getObjVal? "assignProp" then actV (.assign (s.loc (str (idx a 0))) (e (idx a 1))) push
    else if let .ok a := j.getObjVal? "push" then pushC (fun n => .num n) (e (idx a 0)) (nat (idx a 1)) (e (idx a 2)) push
    else if let .ok v := j.getObjVal? "see" then actV (.set s.out (e v)) push
    else if let .ok k := (j.getObjValD "get").getObjVal? "c" then actV (.get true (.der (s.child + nat k))) push
    else match actOf env j with
      | some a => actV a push
      | none => codeOf s rest env

instance : Inhabited (Lit Prim) := ⟨.val .undef⟩

/-- The indices after the last element of an array literal that have a source (`array`): a program pushes at most this many elements. -/
def spareSlots : Nat := 3

partial def litOf (j : Json) : Lit Prim :=
  match j with
  | .obj m => .obj (m.toList.foldr (fun p fs => .cons p.1 (litOf p.2) fs) .nil)
  | .arr es => .obj (array (fun n => .num n) (es.toList.map litOf) spareSlots)
  | _ => .val (evalE [] j)

def fallbackOf (s : Scope) (bindable : Bool) (j : Json) : Option (Code Prim) :=
  if let .ok c := j.getObjVal? "code" then some (codeOf s (arr c) [])
  else if let .ok l := j.getObjVal? "lit" then
    match litOf l with
    | .obj fs => some (literal bindable fs)
    | .val v => some (.ret v)
  else none

def defOf (j : Json) : Def Prim :=
  if let .ok c := j.getObjVal? "get" then .getter (codeOf {} (arr c) [])
  else if let .ok c := j.getObjVal? "bind" then .accessor (codeOf {} (arr c) []) (fun _ => .ret .undef)
  else .val (evalE [] (j.getObjValD "val"))

def cellsOf (absent : Nat) (j : Json) (key : String) : Nat :=
  match j.getObjVal? key with | .ok i => nat i | .error _ => absent

def layerOf (absent : Nat) (j : Json) : Layer Prim :=
  if let .ok ds := j.getObjVal? "static" then .static ((arr ds).map (fun p => (str (idx p 0), defOf (idx p 1))))
  else if let .ok c := j.getObjVal? "cells" then .spread (lookCells (cellsOf absent c))
  else .spread (lookPlain u ((fields (j.getObjValD "plain")).map (fun p => (p.1, evalE [] p.2))))

def propsOf (absent : Nat) (j : Json) : PropsObj Prim :=
  if let .ok c := j.getObjVal? "proxy" then .proxy (cellsOf absent c)
  else .layers ((arr (j.getObjValD "layers")).map (layerOf absent))

def keyOf (j : Json) : PropKey :=
  if let .ok k := j.getObjVal? "id" then .name (str k)
  else if let .ok k := j.getObjVal? "str" then .string (str k)
  else .number (str (j.getObjValD "num"))

/-- The sources of the program, then the source of the absent properties, then one source for each effect. -/
def sources (j : Json) : List (JV Prim) :=
  (arr (j.getObjValD "src")).map (fun e => if (e.getObjVal? "absent").isOk then .prim u else evalE [] e) ++ [.prim u] ++
    (arr (j.getObjValD "eff")).map (fun _ => .undef)

/-- The properties of the pattern: the deriveds of property `k` are `nd + 2k` and `nd + 2k + 1`. -/
def patternOf (nd : Nat) (j : Json) : List (PropDecl Prim × Bool) :=
  (arr (j.getObjValD "pattern")).zipIdx.map (fun (p, k) =>
    ({ key := keyOf (p.getObjValD "key"), name := str (p.getObjValD "name"), bindable := flag p "bindable",
       fallback := fallbackOf {} (flag p "bindable") (p.getObjValD "fallback"), fd := nd + 2 * k, loc := some (nd + 2 * k + 1) },
     flag p "written"))

def exprOf (s : Scope) (j : Json) : Decl Prim := .expr (codeOf s (arr (j.getObjValD "expr")) [])

/-- The deriveds: those of the program, those of the props, and those of the child. -/
def declsOf (j : Json) (O : PropsObj Prim) (pat : List (PropDecl Prim)) (s : Scope) (d : Nat) : Decl Prim :=
  let ders := arr (j.getObjValD "der")
  let nd := ders.length
  if d < nd then exprOf {} (ders.getD d Json.null)
  else match pat[(d - nd) / 2]? with
    | some p =>
      if (d - nd) % 2 = 0 then .expr (fallbackFn p.bindable (p.fallback.getD (.ret .undef)))
      else .expr ((p.ref O).value u)
    | none => exprOf s ((arr (j.getObjValD "cder")).getD (d - s.child) Json.null)

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  let absent := (arr (j.getObjValD "src")).length
  let O := propsOf absent (j.getObjValD "props")
  let nd := (arr (j.getObjValD "der")).length
  let pat := patternOf nd j
  let child := nd + 2 * pat.length
  let effs := (arr (j.getObjValD "eff")).toArray
  -- the initialization of the child: InitializeProp for each property of the pattern, in order
  let g0 : Graph Prim := { N := N, decl := declsOf j O (pat.map (·.1)) { child := child }, eff := fun _ => .ret .undef, nEff := 0 }
  let w0 := (HOp.op (.handler (codeOf {} (arr (j.getObjValD "setup")) []))).run g0 u (start (sources j) (fun _ => true))
  let st := pat.foldl (fun (acc : Except (JV Prim) (List (PropDecl Prim)) × W Prim) (p : PropDecl Prim × Bool) =>
    match acc.1 with
    | .error x => (.error x, acc.2)
    | .ok ps =>
      let i := initProp g0.N (upd g0) .effect u (p.1.ref O) p.2 acc.2.st {}
      (match i.out.res with
        | .error x => .error x
        | .ok _ => .ok (ps ++ [{ p.1 with loc := ((p.1.ref O).after i).loc }]),
       (HOp.init (p.1.ref O) p.2).run g0 u acc.2)) (.ok [], w0)
  match st with
  | (.error x, w) => .ok (Json.mkObj [("init", Json.mkObj [("throw", valJ w.st x)])])
  | (.ok ps, w) =>
    let scope : Scope := {
      read := fun l => (readLocal u O ps l).getD (.ret .undef)
      loc := fun l => ((ps.find? (fun d => d.name == l)).bind (·.loc)).getD 0
      child := child }
    let g : Graph Prim := {
      N := N
      decl := declsOf j O (pat.map (·.1)) scope
      eff := fun e => codeOf { scope with out := absent + 1 + e } (arr (effs.getD e Json.null)) []
      nEff := effs.size }
    let step := fun (acc : List Json × W Prim) (o : Json) =>
      let op : Op Prim := match o.getObjVal? "run" with
        | .ok c => .handler (codeOf scope (arr c) [])
        | .error _ => .flush 100
      let r := op.run g acc.2
      let c := match r.2 with
        | .ok v => ("ok", valJ r.1.st v)
        | .error x => ("throw", valJ r.1.st x)
      (acc.1 ++ [Json.mkObj [c,
        ("fb", Json.arr (ps.map (fun d => toJson (r.1.st.d.runs d.fd))).toArray),
        ("eff", Json.arr ((List.range g.nEff).map (fun e => toJson (r.1.eruns e))).toArray),
        ("seen", Json.arr ((List.range g.nEff).map (fun e => valJ r.1.st (r.1.st.d.sval (absent + 1 + e)))).toArray)]], r.1)
    .ok (Json.mkObj [("init", Json.mkObj [("ok", Json.arr (ps.map (fun d => toJson (w.st.d.runs d.fd))).toArray)]),
      ("steps", Json.arr ((arr (j.getObjValD "ops")).foldl step ([], w)).1.toArray)])

/-- The command of the package 06-props-04 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-06-props-04",
     summary := "run a child component that reads its props, with their fallback values, while the state of the parent changes (Annex D.1, package 06-props-04)",
     run := run }]

end SvelteReactivity.Pkg06Props04.Cmd
