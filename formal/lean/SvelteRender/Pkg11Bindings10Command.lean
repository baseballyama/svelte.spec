/-
  Annex D.6, package 11-bindings-10: the command `svelte-model pkg-11-bindings-10` (sec-annex-d-core-executable), which runs `Page.run`, the function of the
  theorems of the package, on a page given as JSON:

    { "vals": [E...], "ders": [[S...]...], "objs": [{key: E}...], "script": [S...], "els": [{"prop", "init": E, "twoWay": boolean, "target": T}...], "effs": [[S...]...],
      "comp": {"which": X, "table": {name: [PROP...]}, "items": [ITEM...], "this": T | null} | null, "watch": [X...], "ops": [OP...] }

  * E, S: the expressions and statements of `svelte-model pkg-05-derived-effects-02`. The values {"v": 0}, {"v": 1}, ... of a function start with the objects "objs"; a setter has the assigned value after them. There are also the statements {"log": [tag, E]} (a call
    is recorded) and {"view": [key, E]} (the text `key` of the page is written, by an effect).
  * X, a binding expression: {"val": E} | {"obj": n} (the constant that holds the object n) | {"var": i} | {"der": d} | {"mem": [X, X]}.
  * T, the target of a directive: {"expr": X} | {"get": [S...] | null, "set": [S...]} (null: the getter is the expression `null`).
  * PROP, a prop of a child: {"key", "fallback": E (optional), "bindable": boolean, "written": boolean}. The child has the text `key` with the value of each of its props.
  * ITEM: {"attr": [name, E]} | {"spread": [[key, X]...]} (`{...{key: X}}`) | {"bind": [name, T]}.
  * OP: {"code": [S...]} | {"child": [k, E]} | {"read": k} | {"event": [e, E]} | "flush".

  Output: the state after the creation, after the first flush, and after each operation: "res", the completion of the operation; "log", the calls recorded since the last state; "els", the values of the properties of the elements; "view", the texts, those of the child only while
  there is one; "watch", the values of the expressions; and "comp", the name of the current component. A component instance object is {"instance": "current"} or {"instance": "old"}.
-/
import SvelteRender.Pkg11Bindings10
import SvelteReactivity.Pkg06Props04Command

namespace SvelteRender.Pkg11Bindings10.Cmd

open Lean (Json toJson)
open SvelteReactivity.Values SvelteReactivity.Pkg06Props04
open SvelteReactivity.Pkg05DerivedEffects02 hiding round
open SvelteReactivity.Pkg05DerivedEffects02.Cmd (Prim N arr idx nat evalE actOf valJ)
open SvelteReactivity.Pkg06Props04.Cmd (u str)
open SvelteReactivity.Pkg06Props05 (typeError PRef)

instance : Inhabited (Code Prim) := ⟨.ret .undef⟩
instance : Inhabited (Expr Prim) := ⟨.val .undef⟩

/-- ToPropertyKey of the values of the executable. -/
def keyOf : JV Prim → String
  | .prim (.num n) => toString n
  | .prim .nzero => "0"
  | .prim .nan => "NaN"
  | .prim (.big n) => toString n
  | .prim (.str s) => s
  | .prim (.bool b) => toString b
  | .prim .sym => "Symbol()"
  | .undef => "undefined"
  | .obj _ => "[object Object]"

/-- `null`, which the values of the machine do not have. -/
def nul : JV Prim := .prim (.str "null")

/-- The code of a function; `view` is the address of the object with the texts. -/
def codeOf (view : Nat) : List Json → List (JV Prim) → Code Prim
  | [], _ => .ret .undef
  | j :: rest, env =>
    let e := evalE env
    if let .ok v := j.getObjVal? "ret" then .ret (e v)
    else if let .ok v := j.getObjVal? "throw" then .throw (e v)
    else if let .ok a := j.getObjVal? "log" then actV (.obj [("log:" ++ str (idx a 0), e (idx a 1))]) (fun _ => codeOf view rest env)
    else if let .ok a := j.getObjVal? "view" then actV (.setProp (.obj view) (str (idx a 0)) (e (idx a 1))) (fun _ => codeOf view rest env)
    else match actOf env j with
      | some a => actV a (fun v => codeOf view rest (env ++ [v]))
      | none => codeOf view rest env

/-- What the JSON of a page refers to: the address of the texts, and the objects. -/
structure Ctx where
  view : Nat
  objs : List (JV Prim)

partial def exprOf (c : Ctx) (j : Json) : Expr Prim :=
  if let .ok i := j.getObjVal? "var" then .var (nat i)
  else if let .ok d := j.getObjVal? "der" then .der (nat d)
  else if let .ok a := j.getObjVal? "mem" then .mem (exprOf c (idx a 0)) (exprOf c (idx a 1))
  else if let .ok n := j.getObjVal? "obj" then .val (c.objs.getD (nat n) .undef)
  else .val (evalE [] (j.getObjValD "val"))

def targetOf (c : Ctx) (j : Json) : Target Prim :=
  if let .ok x := j.getObjVal? "expr" then .expr (exprOf c x)
  else .fn (match j.getObjValD "get" with
    | .arr a => some (codeOf c.view a.toList c.objs)
    | _ => none) (fun v => codeOf c.view (arr (j.getObjValD "set")) (c.objs ++ [v]))

def itemOf (c : Ctx) (j : Json) : Item Prim :=
  if let .ok a := j.getObjVal? "attr" then .attr (str (idx a 0)) (.val (evalE [] (idx a 1)))
  else if let .ok a := j.getObjVal? "spread" then
    let ps := (arr a).map (fun p => (str (idx p 0), exprOf c (idx p 1)))
    .spread (fun k => match ps.lookup k with
      | some x => x.get keyOf
      | none => .ret (.prim u))
  else let a := j.getObjValD "bind"; .bind (str (idx a 0)) (targetOf c (idx a 1))

def boolOf (j : Json) (k : String) : Bool := (j.getObjValD k).getBool?.toOption.getD false

/-- A child component: the effect of each prop writes its text. -/
def compOf (view : Nat) (j : Json) : Comp Prim :=
  let ds := (arr j).map (fun d : Json =>
    ({ key := str (d.getObjValD "key"), fallback := (d.getObjVal? "fallback").toOption.map (fun e => .ret (evalE [] e)), bindable := boolOf d "bindable", written := boolOf d "written" } : Decl' Prim))
  { decls := ds
    effs := fun qs => qs.map (fun q => (q.ref.read u).andThen (fun v => actV (.setProp (.obj view) ("child:" ++ q.ref.key) v) .ret)) }

def pageOf (j : Json) : Page Prim :=
  let els := arr (j.getObjValD "els")
  let objs := arr (j.getObjValD "objs")
  let c : Ctx := ⟨els.length, (List.range objs.length).map (fun n => .obj (els.length + 1 + n))⟩
  let ders := arr (j.getObjValD "ders")
  { N := N, K := keyOf, u := u, nd := ders.length
    decl := fun d => .expr (codeOf c.view (arr (ders.getD d Json.null)) c.objs)
    vals := (arr (j.getObjValD "vals")).map (evalE [])
    els := els.map (fun e => ⟨str (e.getObjValD "prop"), evalE [] (e.getObjValD "init"), boolOf e "twoWay", targetOf c (e.getObjValD "target")⟩)
    effs := (arr (j.getObjValD "effs")).map (fun s => codeOf c.view (arr s) c.objs)
    objs := objs.map (fun o => match o with
      | .obj m => m.toList.map (fun p => (p.1, evalE [] p.2))
      | _ => [])
    script := codeOf c.view (arr (j.getObjValD "script")) c.objs
    comp := match j.getObjVal? "comp" with
      | .ok (.obj m) =>
        let cj := Json.obj m
        some { which := (exprOf c (cj.getObjValD "which")).get keyOf
               table := fun v => match v with
                | .prim (.str n) => ((cj.getObjValD "table").getObjVal? n).toOption.map (compOf c.view)
                | _ => none
               items := (arr (cj.getObjValD "items")).map (itemOf c)
               this := match cj.getObjValD "this" with
                | .obj t => some (targetOf c (.obj t))
                | _ => none }
      | _ => none }

def opOf (objs : List (JV Prim)) (view : Nat) (j : Json) : POp Prim :=
  if let .ok c := j.getObjVal? "code" then .code (codeOf view (arr c) objs)
  else if let .ok a := j.getObjVal? "child" then .child (nat (idx a 0)) (evalE objs (idx a 1))
  else if let .ok k := j.getObjVal? "read" then .childRead (nat k)
  else if let .ok a := j.getObjVal? "event" then .event (nat (idx a 0)) (evalE objs (idx a 1))
  else .flush

def valueJ (s : PSt Prim) (v : JV Prim) : Json :=
  if s.cur.any (fun i => i.self = v) then Json.mkObj [("instance", "current")]
  else match v with
    | .obj a => match s.w.st.heap[a]? with
      | some (.err _) => Json.mkObj [("instance", "old")]
      | _ => valJ s.w.st v
    | _ => valJ s.w.st v

def compJ (s : PSt Prim) : Cmp Prim → Json
  | .ok v => Json.mkObj [("ok", valueJ s v)]
  | .error (.obj _) => Json.mkObj [("throw", "Error")]
  | .error x => Json.mkObj [("throw", valueJ s x)]

/-- The observation of the state `s`; the objects from the address `from` on may be records of calls. -/
def seen (p : Page Prim) (watch : List (Expr Prim)) (start : Nat) (s : PSt Prim) (res : Json) : Json :=
  let logs := (s.w.st.heap.drop start).filterMap (fun o => match o with
    | .plain [(k, v)] => if k.startsWith "log:" then some (Json.arr #[(k.drop 4).toString, valueJ s v]) else none
    | _ => none)
  let texts : List (String × JV Prim) := match s.w.st.heap[p.els.length]? with
    | some (.plain ps) => ps.filter (fun x : String × JV Prim => !x.1.startsWith "child:" || (s.cur.any (fun i : Inst Prim => i.refs.any (fun q : PRef Prim => "child:" ++ q.ref.key == x.1))))
    | _ => []
  Json.mkObj [("res", res), ("log", Json.arr logs.toArray),
    ("els", Json.arr ((p.els.zipIdx.map (fun x => match s.w.st.heap[x.2]? with
      | some (.plain ps) => valueJ s ((ps.lookup x.1.prop).getD .undef)
      | _ => Json.null)).toArray)),
    ("view", Json.mkObj (texts.map (fun x => (x.1, valueJ s x.2)))),
    ("watch", Json.arr (watch.map (fun x => compJ s (exec p.N (upd (s.graph p)) .none (x.get keyOf) s.w.st {}).res)).toArray),
    ("comp", match s.cur with | some i => valueJ s i.comp | none => Json.null)]

/-- The command (sec-annex-d-core-executable): the states of `Page.run` for the operations, one after the other. -/
def run (j : Json) : Except String Json :=
  let p := pageOf j
  let c : Ctx := ⟨p.els.length, (List.range p.objs.length).map (fun n => .obj (p.els.length + 1 + n))⟩
  let watch := (arr (j.getObjValD "watch")).map (exprOf c)
  let ops : List (POp Prim) := .flush :: (arr (j.getObjValD "ops")).map (opOf c.objs c.view)
  let s0 := p.run nul []
  let step := fun (acc : List Json × List (POp Prim)) (o : POp Prim) =>
    let s := p.run nul acc.2
    let t := p.run nul (acc.2 ++ [o])
    let r := exec p.N (upd (s.graph p)) .none (o.run p s) s.w.st {}
    (acc.1 ++ [seen p watch s.w.st.heap.length t (compJ t r.res)], acc.2 ++ [o])
  .ok (Json.mkObj [("start", seen p watch 0 s0 (Json.mkObj [])), ("steps", Json.arr (ops.foldl step ([], [])).1.toArray)])

/-- The command of the package 11-bindings-10 (sec-annex-d-core-executable). -/
def command : SvelteCore.Command :=
  { name := "pkg-11-bindings-10"
    summary := "run a page with bindings on elements and on a component element whose component may change (Annex D.6, package 11-bindings-10)"
    run := run }

end SvelteRender.Pkg11Bindings10.Cmd
