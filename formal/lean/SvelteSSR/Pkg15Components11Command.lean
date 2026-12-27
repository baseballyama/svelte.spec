/-
  Annex D.7 (SvelteSSR), package 15-components-11: the command `component-entries`, which renders a program on
  the server (`renderOf`), calls it on the client and performs events (`pageOf`, `play`), and prints the log
  and what can be observed (sec-annex-d-core-executable).
-/
import SvelteCore.Command
import SvelteRender.Pkg15Components06Command
import SvelteSSR.Pkg15Components11

namespace SvelteSSR.Pkg15Components11.Cmd

open Lean (Json FromJson ToJson fromJson? toJson)
open SvelteRender.Pkg15Components06 (Lit Val Out)
open SvelteRender.Pkg15Components06.Cmd (outJson valJson)

/-- `n`, `{"var": i}`, `"prop"` or `{"add": [a, b]}`. -/
partial def exOf (j : Json) : Except String Ex := do
  if let .str "prop" := j then return .prop
  if let .ok n := (fromJson? j : Except String Nat) then return .lit n
  if let .ok i := j.getObjVal? "var" then return .var (← fromJson? i)
  match ← j.getObjVal? "add" with
  | .arr #[a, b] => return .add (← exOf a) (← exOf b)
  | _ => throw "not an expression"

/-- The entries of a `context` option, or null. -/
def optOf (j : Json) : Except String (Option (List (Lit × Lit))) := fromJson? j

/-- An optional member. -/
def member (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null

/-- A program: an array is a sequence, `"undefined"` and `"null"` are values, and an object has one member, the
    name of the constructor of `Code`. -/
partial def codeOf (j : Json) : Except String Code := do
  match j with
  | .str "undefined" => return .undef
  | .str "null" => return .null
  | .arr xs => xs.foldrM (fun a k => do return .seq (← codeOf a) k) .skip
  | .obj _ =>
    let nat (a : Json) (k : String) : Except String Nat := do fromJson? (← a.getObjVal? k)
    let hook : String → Except String Hook
      | "onMount" => .ok .onMount | "onDestroy" => .ok .onDestroy | "effect" => .ok .effect
      | _ => .error "not a hook"
    let fn : String → Except String Fn
      | "mount" => .ok .mount | "hydrate" => .ok .hydrate | "unmount" => .ok .unmount
      | _ => .error "not a function"
    let str (a : Json) (k : String) : Except String String := do fromJson? (← a.getObjVal? k)
    let sub (a : Json) (k : String) : Except String Code := do codeOf (← a.getObjVal? k)
    let ex (a : Json) (k : String) : Except String Ex := do exOf (← a.getObjVal? k)
    let tried (a : Json) : Bool := member a "tried" == .bool true
    if let .ok a := j.getObjVal? "say" then return .say (← nat a "l") (← ex a "e")
    if let .ok a := j.getObjVal? "get" then return .get (← nat a "l") (← fromJson? (← a.getObjVal? "k"))
    if let .ok a := j.getObjVal? "all" then return .all (← nat a "l")
    if let .ok a := j.getObjVal? "set" then
      return .set (← fromJson? (← a.getObjVal? "k")) (← fromJson? (← a.getObjVal? "v"))
    if let .ok a := j.getObjVal? "api" then
      return .api (← nat a "l") (← fn (← str a "f")) (tried a) (← sub a "c") (← ex a "e") (← optOf (member a "opt"))
    if let .ok a := j.getObjVal? "render" then
      return .render (← nat a "l") (tried a) (← sub a "c") (← ex a "e") (← optOf (member a "opt"))
    if let .ok a := j.getObjVal? "reg" then return .reg (← hook (← str a "h")) (← nat a "l") (← sub a "fn")
    if let .ok a := j.getObjVal? "text" then return .text (← fromJson? a)
    if let .ok a := j.getObjVal? "live" then return .live (← exOf a)
    if let .ok a := j.getObjVal? "el" then return .el (← codeOf a)
    if let .ok a := j.getObjVal? "elem" then
      return .elem (← fromJson? (member a "ref")) (← sub a "c") (← ex a "e")
    if let .ok a := j.getObjVal? "dyn" then
      let cs ← (← (fromJson? (← a.getObjVal? "cs") : Except String (Array Json))).mapM codeOf
      unless cs.all (fun c => c.nullish || c.isComp) do throw "a value of a name expression is no component"
      return .dyn (← nat a "l") (← nat a "i") (fun n => cs.getD n .undef) (← ex a "e")
    if let .ok a := j.getObjVal? "comp" then
      let exp ← match member a "exp" with | .null => pure none | e => some <$> exOf e
      return .comp (← sub a "script") (← sub a "body") exp
    if let .ok a := j.getObjVal? "wrap" then return .wrap (← sub a "w") (← sub a "c")
    throw s!"unknown code {j.compress}"
  | _ => throw "not code"

/-- `"flush"`, `"unmount"` or `{"write": [i, n]}`. -/
def eventOf : Json → Except String Event
  | .str "flush" => .ok .flush
  | .str "unmount" => .ok .unmount
  | j => do
    let (i, n) ← (fromJson? (← j.getObjVal? "write") : Except String (Nat × Nat))
    return .write i n

/-- The name of a lifecycle function. -/
def hookName : Hook → String
  | .onMount => "onMount" | .onDestroy => "onDestroy" | .effect => "$effect"

/-- An entry of the log: its kind, its label, and its values. -/
def evJson : Ev → Json
  | .say l n => Json.arr #["say", toJson l, toJson n]
  | .got l _ h v => Json.arr #["get", toJson l, outJson h, outJson v]
  | .all l r => Json.arr #["all", toJson l, outJson r]
  | .called h l => Json.arr #["called", toJson l, Json.str (hookName h)]
  | .pick l => Json.arr #["pick", toJson l]
  | .err l c => Json.arr #["err", toJson l, Json.str c]
  | .ret l v => Json.arr #["ret", toJson l, toJson v]
  | .html l s => Json.arr #["html", toJson l, Json.str s]

/-- The log in JSON. -/
def logJson (es : List Ev) : Json := Json.arr (es.map evJson).toArray

/-- The mounted trees with the numbers of their root contexts. -/
def rootsOf : Nd → List (Nat × Nat)
  | .seq a b => rootsOf a ++ rootsOf b
  | .el k | .comp _ _ k | .slot _ k => rootsOf k
  | .tree l c _ k => (l, c) :: rootsOf k
  | .job _ ts => rootsOf ts
  | _ => []

/-- The entries of the Map of the `context` option of each tree that has one (context.mount-option). -/
def optionMaps (g : Page) : List (Nat × List (Val × Val)) :=
  (rootsOf g.ts).filterMap fun r => match g.s.x.recs[r.2]? with
    | some c => if c.given.isSome then c.map.map fun m => (r.1, m) else none
    | none => none

/-- These Maps in JSON. -/
def mapsJson (g : Page) : Json :=
  Json.arr ((optionMaps g).map fun m => Json.arr #[toJson m.1, outJson (.map m.2)]).toArray

/-- A page: the log, the targets, the bound instances, the Maps of the options. -/
def pageJson (g : Page) : Json :=
  Json.mkObj [("log", logJson g.obs.log), ("targets", toJson g.obs.targets), ("refs", toJson g.obs.refs),
    ("maps", mapsJson g)]

/-- The number of further rounds of a flush that the command performs. -/
def fuel : Nat := 64

/-- The command on one program: `c`, the prop `p`, the option `opt`, the state `vars`, the `events`. The main
    component of a test calls `render`, so that a component context is current there; the first call on the client
    is made outside of a component. -/
def runProgram (j : Json) : Except String Json := do
  let c ← codeOf (← j.getObjVal? "c")
  unless c.isComp do throw "not a component"
  let p ← (fromJson? (← j.getObjVal? "p") : Except String Nat)
  let opt ← optOf (member j "opt")
  let vars ← (fromJson? (← j.getObjVal? "vars") : Except String (Array Nat))
  let evs ← (← (fromJson? (← j.getObjVal? "events") : Except String (List Json))).mapM eventOf
  let s : St := { vars := fun i => vars.getD i 0 }
  let outer : St := { s with x := enter s.x none none }
  let r := renderOf 0 c (.lit p) opt outer
  let rs := (run true (.render 0 false c (.lit p) opt) (.lit 0) outer.alone).2
  let first := pageOf (.api 0 .mount false c (.lit p) opt) (.lit 0) s
  let pages := evs.foldl (fun gs ev => gs ++ [step fuel (gs.getLast?.getD first) ev]) [first]
  if pages.any fun g => g.pend.isEmpty && g.ts.fresh && !(pages.head?.any fun f => f.s.log.length == g.s.log.length) then
    throw "a flush has not ended"
  return Json.mkObj [("server", Json.mkObj [("error", toJson r.1), ("log", logJson r.2),
      ("maps", mapsJson { ts := rs.out, s := rs })]),
    ("client", Json.arr (pages.map pageJson).toArray)]

/-- `svelte-model component-entries` (sec-annex-d-core-executable): an array of programs. -/
def command : SvelteCore.Command where
  name := "component-entries"
  summary := "components, wrappers and dynamic component elements under mount, hydrate and render, with lifecycle functions and the context option (run, step; Annex D.7); input an array of programs"
  run j := do
    let ps ← (fromJson? j : Except String (List Json))
    return Json.arr (← ps.mapM runProgram).toArray

end SvelteSSR.Pkg15Components11.Cmd
