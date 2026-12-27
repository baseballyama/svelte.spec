/-
  Annex D.6 (SvelteRender), work package 11-bindings-11: the command `bindings-setup` of `svelte-model`.

    { "src": [V...], "der": [D...], "objs": [{key: V}...], "legacy": b, "prod": b, "els": [El...], "effs": [{"block": b, "code": [S...]}...],
      "steps": [{"names": [sig...], "code": [S...]}...], "script": [S...], "ops": [O...] }

  * Values V, statements S, deriveds D and signals are those of `pkg-05-derived-effects-02`, with these additions: {"o": k} is the ordinary object `k` of `objs` and {"el": e} the element `e` (in `src`,
    `objs`, "ret" and "lit"), {"lit": V} appends a value to those of the function, {"tracking": true} appends `$effect.tracking()`, {"fire": [e, type]} dispatches an event on
    element `e`, and {"log": V} is `console.log(V)`.
  * An element El is {"items": [I...], "init": {prop: V}, "path": [enclosing, ...], "comp": b}. An item I is {"attr": name, "names": [sig...], "code": [S...]} (the code returns the value),
    {"spread": [S...], "names": [...]}, {"on": type, "code": [S...]}, or {"bind": K, "expr": X} or {"bind": K, "names": [...], "get": [S...] | null, "set": [S...]} (the value is the first value of
    the function), with "ignored": b. K is "value", "checked", "this", or {"prop": [property, event, twoWay]}.
  * An expression X is {"val": V}, {"var": i}, {"der": d}, {"store": i}, {"item": [X, i]}, {"prop": [X, bound]} or {"mem": [X, X]}.
  * An operation O is {"code": [S...]}, {"user": [e, {prop: V}, type]}, {"settle": true} (the next step of the script completes) or {"flush": true}.

  Output: after the instantiation and after each operation, the new entries of the log, the properties of the elements, the values of the sources, and whether the instantiation failed.
-/
import SvelteRender.Pkg11Bindings11Events
import SvelteReactivity.Pkg05DerivedEffects02Command

namespace SvelteRender.Pkg11Bindings11.Exe

open Lean SvelteReactivity SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02
open SvelteReactivity.Pkg05DerivedEffects02.Cmd (Prim evalE actOf sigOf arr idx nat valJ declOf)

/-- A value; `nE`: the number of elements, which are the first objects. -/
def valOf (nE : Nat) (env : List (JV Prim)) (j : Json) : JV Prim :=
  match j.getObjVal? "o", j.getObjVal? "el" with
  | .ok k, _ => .obj (nE + nat k)
  | _, .ok e => .obj (nat e)
  | _, _ => evalE env j

def strOf (j : Json) : String := j.getStr?.toOption.getD ""
def boolOf (j : Json) : Bool := j.getBool?.toOption.getD false

/-- The code of a function. -/
def cmdOf (nE : Nat) : List Json → List (JV Prim) → Cmd Prim
  | [], _ => .ret .undef
  | j :: rest, env =>
    let e := valOf nE env
    let push : Cmp Prim → Cmd Prim := fun r => match r with | .ok v => cmdOf nE rest (env ++ [v]) | .error x => .throw x
    if let .ok v := j.getObjVal? "ret" then .ret (e v)
    else if let .ok v := j.getObjVal? "throw" then .throw (e v)
    else if let .ok a := j.getObjVal? "retIf" then (if e (idx a 0) = .prim (.bool true) then .ret (e (idx a 1)) else cmdOf nE rest env)
    else if let .ok v := j.getObjVal? "lit" then cmdOf nE rest (env ++ [e v])
    else if (j.getObjVal? "tracking").isOk then .tracking (fun b => cmdOf nE rest (env ++ [.prim (.bool b)]))
    else if let .ok a := j.getObjVal? "fire" then .fire (nat (idx a 0)) (strOf (idx a 1)) (cmdOf nE rest env)
    else if let .ok v := j.getObjVal? "log" then .log (e v) (cmdOf nE rest env)
    else match actOf env j with
      | some a => .act a push
      | none => cmdOf nE rest env

instance : Inhabited (Expr Prim) := ⟨.val .undef⟩

partial def exprOf (nE : Nat) (j : Json) : Expr Prim :=
  if let .ok i := j.getObjVal? "var" then .var (nat i)
  else if let .ok i := j.getObjVal? "der" then .der (nat i)
  else if let .ok i := j.getObjVal? "store" then .store (nat i)
  else if let .ok a := j.getObjVal? "item" then .item (exprOf nE (idx a 0)) (nat (idx a 1))
  else if let .ok a := j.getObjVal? "prop" then .prop (exprOf nE (idx a 0)) (boolOf (idx a 1))
  else if let .ok a := j.getObjVal? "mem" then .mem (exprOf nE (idx a 0)) (exprOf nE (idx a 1))
  else .val (valOf nE [] (j.getObjValD "val"))

def namesOf (j : Json) : List Sig := (arr (j.getObjValD "names")).map sigOf
def codeAt (nE : Nat) (j : Json) (k : String) (env : List (JV Prim) := []) : Cmd Prim := cmdOf nE (arr (j.getObjValD k)) env

def itemOf (nE : Nat) (j : Json) : Item Prim :=
  if let .ok n := j.getObjVal? "attr" then .attr (strOf n) (namesOf j) (codeAt nE j "code")
  else if (j.getObjVal? "spread").isOk then .spread (namesOf j) (codeAt nE j "spread")
  else if let .ok t := j.getObjVal? "on" then .on (strOf t) (codeAt nE j "code")
  else
    let b := j.getObjValD "bind"
    let kind : Kind := match b.getStr?.toOption with
      | some "checked" => .checked
      | some "this" => .this
      | some _ => .value
      | none => let a := b.getObjValD "prop"; .prop (strOf (idx a 0)) (strOf (idx a 1)) (boolOf (idx a 2))
    let target : Target Prim := match j.getObjVal? "expr" with
      | .ok x => .expr (exprOf nE x)
      | .error _ => .fn (namesOf j) (match j.getObjValD "get" with | .null => none | _ => some (codeAt nE j "get")) (fun v => codeAt nE j "set" [v])
    .bind ⟨kind, target, boolOf (j.getObjValD "ignored")⟩

def encOf (s : String) : Enc :=
  match s with
  | "if" => .ifB | "each" => .eachB | "await" => .awaitB | "key" => .keyB | "snippet" => .snippet | "boundary" => .boundary | "component" => .component | _ => .element

def propsOf (nE : Nat) (j : Json) : List (String × JV Prim) :=
  match j with
  | .obj m => m.toList.map (fun p => (p.1, valOf nE [] p.2))
  | _ => []

/-- ToPropertyKey, on the keys of the tests. -/
def keyOf : JV Prim → String
  | .prim (.str s) => s
  | .prim (.num n) => toString n
  | .prim (.bool b) => toString b
  | _ => "undefined"

/-- ToString of the values of the tests. -/
def textOf (v : JV Prim) : JV Prim := match v with
  | .undef => .prim (.str "")
  | v => .prim (.str (keyOf v))

/-- The setters of the properties of the tests (HTML): Strings, `type`, which is `text` when it is not given, and Booleans. -/
def conv (p : String) (v : JV Prim) : JV Prim :=
  if p = "value" ∨ p = "title" ∨ p = "textContent" then textOf v
  else if p = "type" then (match v with | .undef => .prim (.str "text") | v => textOf v)
  else if p = "checked" ∨ p = "open" ∨ p = "indeterminate" then
    .prim (.bool (match v with | .undef => false | .prim (.bool b) => b | .prim (.str s) => s ≠ "" | .prim (.num n) => n ≠ 0 | _ => true))
  else v

def elemOf (nE : Nat) (j : Json) : Elem Prim :=
  { items := (arr (j.getObjValD "items")).map (itemOf nE), init := propsOf nE (j.getObjValD "init"),
    path := (arr (j.getObjValD "path")).map (fun x => encOf (strOf x)), comp := boolOf (j.getObjValD "comp") }

def sysOf (j : Json) : Sys Prim :=
  let els := arr (j.getObjValD "els")
  let nE := els.length
  let ders := (arr (j.getObjValD "der")).toArray
  { N := Pkg05DerivedEffects02.Cmd.N, K := keyOf, ix := fun i => .prim (.num i), acc := fun _ _ => none, nd := ders.size,
    decl := fun d => declOf (ders.getD d Json.null), vals := (arr (j.getObjValD "src")).map (valOf nE []), objs := (arr (j.getObjValD "objs")).map (propsOf nE),
    conv := conv,
    toNum := fun v => match v with | .prim (.str s) => (if s = "" then .undef else match s.toInt? with | some n => .prim (.num n) | none => .prim .nan) | v => v,
    numLike := fun v => v = .prim (.str "number") ∨ v = .prim (.str "range"), nullish := fun v => v = .undef, empty := .prim (.str ""),
    runes := !boolOf (j.getObjValD "legacy"), dev := !boolOf (j.getObjValD "prod"), els := els.map (elemOf nE),
    effs := (arr (j.getObjValD "effs")).map (fun x => (boolOf (x.getObjValD "block"), codeAt nE x "code")),
    steps := (arr (j.getObjValD "steps")).map (fun x => (namesOf x, codeAt nE x "code")), script := codeAt nE j "script" }

def opOf (nE : Nat) (j : Json) : Op Prim :=
  if (j.getObjVal? "code").isOk then .code (codeAt nE j "code")
  else if let .ok a := j.getObjVal? "user" then .user (nat (idx a 0)) (propsOf nE (idx a 1)) (strOf (idx a 2))
  else if (j.getObjVal? "settle").isOk then .settle
  else .flush

def evJ (g : G Prim) : Ev Prim → Json
  | .step k => .arr #["step", toJson k]
  | .attr e p v => .arr #["attr", toJson e, toJson p, valJ g.st v]
  | .attrs e => .arr #["attrs", toJson e]
  | .setup e i => .arr #["setup", toJson e, toJson i]
  | .bound e i v _ => .arr #["bound", toJson e, toJson i, valJ g.st v]
  | .get e i (.ok v) => .arr #["get", toJson e, toJson i, valJ g.st v]
  | .get e i (.error _) => .arr #["get-throws", toJson e, toJson i]
  | .set e i v => .arr #["set", toJson e, toJson i, valJ g.st v]
  | .handler e i => .arr #["handler", toJson e, toJson i]
  | .tracking b => .arr #["tracking", toJson b]
  | .print v => .arr #["print", valJ g.st v]
  | .warn e i => .arr #["warn", toJson e, toJson i]

def obsJ (nE nS n : Nat) (g : G Prim) : Json :=
  Json.mkObj [("log", .arr ((g.log.drop n).map (evJ g)).toArray),
    ("els", .arr ((List.range nE).map (fun e => match g.st.heap[e]? with
      | some (.plain ps) => Json.mkObj (ps.map (fun p => (p.1, valJ g.st p.2)))
      | _ => .null)).toArray),
    ("src", .arr ((List.range nS).map (fun i => valJ g.st (g.st.d.sval i))).toArray), ("dead", toJson g.dead)]

/-- `svelte-model bindings-setup`. The nesting of calls is at most 20. -/
def runSetup (j : Json) : Except String Json :=
  let S := sysOf j
  let nE := S.els.length
  let call := callN S 20
  let g0 := mount S call
  let step := fun (a : G Prim × List Json) (o : Json) => let g := G.step S call a.1 (opOf nE o); (g, a.2 ++ [obsJ nE S.vals.length a.1.log.length g])
  .ok (.arr ((arr (j.getObjValD "ops")).foldl step (g0, [obsJ nE S.vals.length 0 g0])).2.toArray)

/-- The command (sec-annex-d-core-executable). -/
def command : SvelteCore.Command :=
  { name := "bindings-setup",
    summary := "set up elements with attributes, spread attributes, event attributes and bindings, run events and flushes, and log what the bindings do and the development mode warnings (Annex D.6, package 11-bindings-11)",
    run := runSetup }

end SvelteRender.Pkg11Bindings11.Exe
