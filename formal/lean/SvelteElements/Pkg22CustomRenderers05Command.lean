/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": the subcommand
  `elements-pkg-22-custom-renderers-05` of `svelte-model`
  (tools/lean-packages/22-custom-renderers-05.js).

  An input is a run, a context or a program.

  A run has the components of package 04, what the functions of actions and attachments do, and for each step
  the values of the state (null: the component is unmounted), the functions of `on` to call after it, and the
  arguments of the calls of the listeners. The output for each step: the tree of the store after the calls,
  the listener calls for each element, and for every element and every listener that is attached (by the calls so
  far, `attachedNow`) the handler calls that a call of the listener makes (`callL`).

  A context is code that reads signals and then makes the renderer call a listener, in an effect, in a
  derived or outside, with a handler that is a list of operations: the output is what `callH` leaves.

  A program is a list of turns (`Turn`): code that calls `on` anywhere, and runs of the effects that it created. The
  output for each turn: the listener calls with their renderers (`OSt.turn`), and for each listener that is attached
  after it what a call of it does (`callO`).
-/
import SvelteElements.Pkg22CustomRenderers05On
import SvelteElements.Pkg22CustomRenderers04Command

namespace SvelteElements.Pkg22CustomRenderers05.Cmd

open Lean SvelteCore SvelteRender SvelteElements
open SvelteRender.Tiny (TV)
open SvelteElements.Pkg22CustomRenderers03
open SvelteElements.Pkg22CustomRenderers03.Cmd (scOf valJson jsonVal runT marksOf)
open SvelteElements.Pkg22CustomRenderers04
open SvelteElements.Pkg22CustomRenderers04.Cmd (Src Src.own rdOf rdJson nodeJson nsOf tinyX)

/-! ## The configuration -/

/-- What a function does as an action or attachment: from a table by the number of the function. -/
def userOf (us : List (Nat × List (UOp TV) × List Nat)) : TV → List (UOp TV) × List Nat
  | .host n => (us.lookup n).getD ([], [])
  | _ => ([], [])

/-- The configuration of the command. -/
def tinyE (srcs : List Src) (us : List (Nat × List (UOp TV) × List Nat)) : CfgE TV where
  x := tinyX srcs { bareTrue := false, keepStyle := true, svgName := "g", svgDisplay := false }
  user := userOf us
  sameFn := Tiny.strictEq

/-- The functions of a run: a function returns, and a call of another value is a TypeError. -/
def fns : Fns TV where
  body v _ _ := match v with
    | .host _ => .ret .undef
    | _ => .throw (.js (.str "TypeError"))
  unsafeMutation := .str "state_unsafe_mutation"
  effectOrphan := .str "effect_orphan"

/-- The state outside any reaction. -/
def world (vals : Nat → TV) : World TV := ⟨vals, none, none, [], [], []⟩

/-! ## Attached listeners -/

/-- The listeners of an element that its calls leave attached, in order. -/
def attachedNow : List (LOp TV) → List (LOp TV) → List (LOp TV)
  | [], l => l
  | .add x t o f :: ops, l => attachedNow ops (l ++ [.add x t o f])
  | .rem _ _ _ f :: ops, l => attachedNow ops (l.filter fun a => a.lis != f)

/-! ## JSON -/

/-- The number of a listener of an element. -/
def lisJson : Lis → Json
  | .attr k => .arr #["attr", toJson k]
  | .user g i => .arr #["on", toJson g, toJson i]

/-- The options of a call. -/
def optsJson : Opts TV → Json
  | .capture b => Json.mkObj [("capture", .bool b)]
  | .given v => Json.mkObj [("given", valJson v)]

/-- A listener call: `[op, type, options, listener]`. -/
def lopJson : LOp TV → Json
  | .add _ t o f => .arr #["add", .str t, optsJson o, lisJson f]
  | .rem _ t o f => .arr #["remove", .str t, optsJson o, lisJson f]

/-- An error of a call. -/
def errJson : Err TV → Json
  | .js v => valJson v
  | .model m => .str ("model: " ++ m)

/-- The handler calls of a call of a listener: `[[function, arguments], …]` and the error. -/
def callJson (r : Option (World TV × Except (Err TV) TV)) : Json := match r with
  | none => .str "too deep"
  | some (w, r) => Json.mkObj [("log", .arr (w.log.map fun h => Json.arr #[valJson h.fn, valJson h.this,
      .arr (h.args.map valJson).toArray]).toArray), ("error", match r with | .ok _ => .null | .error e => errJson e)]

/-- An operation of an action or attachment. -/
def uopOf (j : Json) : Except String (UOp TV) := do
  match ← j.getArr? with
  | #[.str "on", .str t, h, o] => return .on t (← jsonVal h) (← jsonVal o)
  | #[.str "off", i] => return .off (← fromJson? i)
  | _ => .error "operation of an action"

/-- The listeners of an element: its calls so far, those of this step, and a call of each attached one. -/
def elJson (c : CfgE TV) (this : TV) (args : List TV) (tr new : List (Step TV)) (e : El TV) (mounted : Bool) : Json :=
  let all := (lisOn e.x (callsOf c tr)).map (·.2)
  let now := lisOn e.x (callsOf c new)
  Json.mkObj [("x", toJson e.x), ("r", rdJson e.r), ("mounted", .bool mounted),
    ("calls", .arr (now.map fun a => lopJson a.2).toArray), ("on", .arr (now.map fun a => rdJson a.1).toArray),
    ("attached", .arr (if mounted then ((attachedNow all []).map fun a => .arr #[lopJson a,
      callJson (callL c.x.base.C fns 100 e.st a.lis this args (world fun _ => .undef))]).toArray else #[]))]

/-- The run: `stepR` for each step, and the store after the calls about nodes. -/
def steps (c : CfgE TV) (r : Rd) (o : Own) (root : List Node) (this : TV) (args : List TV) :
    List (Option (List (String × TV)) × List (Nat × Nat × Nat)) → RunSt TV → Store Nat TV → List Nat → Except String (List Json)
  | [], _, _, _ => .ok []
  | (s, offs) :: ss, st, store, marks => do
    let ts ← match s with
      | none => pure []
      | some s => match evRootE c 200 r o root (scOf s) with
        | .error (.model m) => .error m
        | .error (.js v) => .error s!"exception {(valJson v).compress}"
        | .ok ts => pure ts
    let st1 := (Inp.show ts :: offs.map fun (x, g, i) => Inp.off x g i).foldl (stepR c r 0) st
    let new := st1.tr.drop st.tr.length
    let nodes := (callsOf c new).filterMap fun a => match a.2 with
      | .node b => some b
      | .lis _ => none
    match runT nodes store st.len with
    | none => .error "invalid calls"
    | some (store', _) => do
      let marks := marks ++ marksOf st.len nodes
      let rest ← steps c r o root this args ss st1 store' marks
      return Json.mkObj [("tree", .arr (nodeJson store' marks r 0).toArray),
        ("elements", .arr (((eltsL r st1.lay).map fun e => elJson c this args st1.tr new e true) ++
          (st1.dead.filter fun e => !(lisOn e.x (callsOf c new)).isEmpty || (eltsL r st.lay).any (·.x == e.x)).map
            fun e => elJson c this args st1.tr new e false).toArray)] :: rest

/-- One run. -/
def runRun (j : Json) : Except String Json := do
  let cs ← j.getObjValAs? (List Json) "comps"
  let srcs ← cs.mapM fun k => do
    let c : Component ← k.getObjValAs? Component "component"
    return ({ name := ← k.getObjValAs? String "name", props := ← k.getObjValAs? _ "props",
              rd := ← rdOf (← k.getObjVal? "renderer"), ns := nsOf (← k.getObjValAs? String "namespace"),
              component := c, stop := ← k.getObjValAs? Nat "stop" } : Src)
  let r ← rdOf (← j.getObjVal? "mount")
  let us ← (← j.getObjValAs? (List (Nat × List Json × List Nat)) "users").mapM fun (n, ops, tear) => do
    return (n, ← ops.mapM uopOf, tear)
  let this ← jsonVal (← j.getObjVal? "this")
  let args ← (← j.getObjValAs? (List Json) "args").mapM jsonVal
  let ss ← (← j.getObjValAs? (List (Option (List (String × Json)) × List (Nat × Nat × Nat))) "steps").mapM
    fun (s, offs) => do
      return (← s.mapM fun s => s.mapM fun ((k, v) : String × Json) => do return (k, ← jsonVal v), offs)
  match srcs with
  | [] => .error "no component"
  | m :: _ =>
    let out ← steps (tinyE srcs us) r m.own m.component.fragment this args ss ⟨[], 1, [], []⟩ (Store.empty.alloc 0 .fragment) []
    return Json.arr out.toArray

/-- A handler of a context: `["read", s]`, `["write", s, value]`, `["tracking", s]` (writes the answer to `s`),
    `["effect"]`. -/
def prgOf : List Json → Except String (Prg TV)
  | [] => return .ret .undef
  | j :: js => do
    let k ← prgOf js
    match ← j.getArr? with
    | #[.str "read", s] => let s : Nat ← fromJson? s; return .read s fun _ => k
    | #[.str "write", s, v] => let s : Nat ← fromJson? s; return .write s (← jsonVal v) k
    | #[.str "tracking", s] => let s : Nat ← fromJson? s; return .tracking fun b => .write s (.bool b) k
    | #[.str "effect"] => return .effect k
    | _ => .error "operation of a handler"

/-- One context. -/
def runContext (j : Json) : Except String Json := do
  let n ← j.getObjValAs? Nat "signals"
  let reads ← j.getObjValAs? (List Nat) "reads"
  let body ← prgOf (← j.getObjValAs? (List Json) "handler")
  let w0 := world fun _ => .num 0
  let w := match j.getObjVal? "in" with
    | .ok (.str "effect") => { w0 with act := some (0, false), eff := some 0 }
    | .ok (.str "derived") => { w0 with act := some (0, true) }
    | _ => w0
  let F : Fns TV := { fns with body := fun _ _ _ => body }
  let caller : Prg TV := reads.foldr (fun s k => .read s fun _ => k)
    (.fire (.val (.host 0)) .null [] fun r => match r with
      | .ok v => .ret v
      | .error e => .throw e)
  match execP Tiny.ctx F 100 caller w with
  | none => .error "too deep"
  | some (w', r) => return Json.mkObj [("vals", .arr ((List.range n).map fun s => valJson (w'.vals s)).toArray),
      ("deps", toJson ((List.range n).filter fun s => w'.deps.any (·.2 == s))), ("calls", toJson w'.log.length),
      ("effects", toJson w'.effs.length), ("error", match r with | .ok _ => .null | .error e => errJson e)]

/-- Code, as a list of operations: `["on", element, type, handler, options]`, `["off", i]`,
    `["under", renderer, code]`, `["effect", code]`. The first argument bounds the depth. -/
def codeJ : Nat → List Json → Except String (Code TV)
  | 0, _ => .error "too deep"
  | _ + 1, [] => return .done
  | n + 1, j :: js => do
    let k ← codeJ n js
    match ← j.getArr? with
    | #[.str "on", x, .str t, h, o] => let x : Nat ← fromJson? x; return .on x t (← jsonVal h) (← jsonVal o) k
    | #[.str "off", i] => let i : Nat ← fromJson? i; return .off i k
    | #[.str "under", r, b] => return .under (← rdOf r) (← codeJ n (← fromJson? b)) k
    | #[.str "effect", b] => return .effect (← codeJ n (← fromJson? b)) k
    | _ => .error "operation of a program"

/-- A turn: `["code", code]` or `["effect", i]`. -/
def turnOf (j : Json) : Except String (Turn TV) := do
  match ← j.getArr? with
  | #[.str "code", b] => return .code (← codeJ 1000 (← fromJson? b))
  | #[.str "effect", i] => return .effect (← fromJson? i)
  | _ => .error "turn of a program"

/-- One program: `runO` for each prefix of the turns. -/
def runProgram (j : Json) : Except String Json := do
  let ts ← (← j.getObjValAs? (List Json) "program").mapM turnOf
  let this ← jsonVal (← j.getObjVal? "this")
  let args ← (← j.getObjValAs? (List Json) "args").mapM jsonVal
  return .arr ((List.range ts.length).map fun n =>
    let s0 := runO (ts.take n)
    let s := runO (ts.take (n + 1))
    Json.mkObj [("calls", .arr ((s.tr.drop s0.tr.length).map fun a => .arr #[rdJson a.1, toJson a.2.x, lopJson a.2]).toArray),
      ("effects", toJson s.effs.length),
      ("attached", .arr ((attachedNow (s.tr.map (·.2)) []).map fun a => .arr #[lisJson a.lis, match a.lis with
        | .user _ i => callJson (callO Tiny.ctx fns 100 s i this args (world fun _ => .undef))
        | .attr _ => .null]).toArray)]).toArray

/-- One input of the command. -/
def runOne (j : Json) : Except String Json := match j.getObjVal? "context", j.getObjVal? "program" with
  | .ok _, _ => runContext j
  | _, .ok _ => runProgram j
  | _, _ => runRun j

/-- The subcommand `elements-pkg-22-custom-renderers-05` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-05"
  summary := "event listeners of custom renderer components: the calls of addEventListener and removeEventListener of a mount, its updates and its unmount, and what a call of a listener does (SvelteElements/Pkg22CustomRenderers05*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg22CustomRenderers05.Cmd
