/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": the subcommand
  `elements-pkg-22-custom-renderers-06` of `svelte-model` (tools/lean-packages/22-custom-renderers-06.js).

  Input: the components of a program, each with its renderer and its template; what the renderers answer to
  the calls of `embed` and `host`, by the number of the call; the component to mount and the renderer of the
  mount; and the names of the if blocks to show, one after the other. Output for the mount and each update:
  the exception, the new entries of the log, and the tree of the target, with the content of each container.
-/
import SvelteElements.Pkg22CustomRenderers06
import SvelteSSR.Exe

namespace SvelteElements.Pkg22CustomRenderers06.Cmd

open Lean SvelteElements SvelteElements.Pkg22CustomRenderers06

/-- An expression: null, `"name"`, `["raw", tag, text]`, `["fn"]`, `["other", truthy]` or `["or", a, b]`. -/
partial def exOf : Json → Except String Ex
  | .null => .ok .nul
  | .str x => .ok (.var x)
  | .arr #["raw", .str t, .str x] => .ok (.raw t x)
  | .arr #["fn"] => .ok .fn
  | .arr #["other", .bool b] => .ok (.other b)
  | .arr #["or", a, b] => return .or (← exOf a) (← exOf b)
  | j => .error s!"expression {j.compress}"

mutual
/-- A node of a template: a String is a text; the others are arrays with the name of the kind first. -/
partial def tmOf : Json → Except String Tm
  | .str s => .ok (.text s)
  | .arr #["el", .str n, ks] => return .elem n (← tmsOf ks)
  | .arr #["comp", .str c, .arr ps, ks] => do
    let ps ← ps.toList.mapM fun p => match p with
      | .arr #[.str x, e] => return (x, ← exOf e)
      | j => .error s!"prop {j.compress}"
    return .comp c ps (← tmsOf ks)
  | .arr #["snippet", .str n, ks] => return .snippet n (← tmsOf ks)
  | .arr #["render", e, .bool o] => return .render (← exOf e) o
  | .arr #["if", .str i, .bool b, ks] => return .when_ i b (← tmsOf ks)
  | .arr #["each", k, ks] => return .each (← k.getNat?) (← tmsOf ks)
  | .arr #["key", ks] => return .key (← tmsOf ks)
  | .arr #["boundary", e, .null, ks] => return .boundary (← exOf e) none (← tmsOf ks)
  | .arr #["boundary", e, .str on, ks] => return .boundary (← exOf e) (some on) (← tmsOf ks)
  | .arr #["oops", .str m] => .ok (.oops m)
  | j => .error s!"node {j.compress}"
partial def tmsOf : Json → Except String (List Tm)
  | .arr ks => ks.toList.mapM tmOf
  | j => .error s!"nodes {j.compress}"
end

/-- A renderer: null for the DOM, `[id, embed, host]` for a custom renderer. -/
def rdOf : Json → Except String Rd
  | .null => .ok .dom
  | .arr #[i, .bool e, .bool h] => return .custom (← i.getNat?) e h
  | j => .error s!"renderer {j.compress}"

def rdJson : Rd → Json
  | .dom => "dom"
  | .custom i _ _ => toJson i

/-- The kind of a node of a connection: null for no node, `["el", name]`, `["text", data]` or `["fragment"]`. -/
def kindOf : Json → Except String NewKind
  | .arr #["el", .str n] => .ok (.element n)
  | .arr #["text", .str s] => .ok (.text s)
  | .arr #["fragment"] => .ok .fragment
  | j => .error s!"kind {j.compress}"

/-- An answer: `{"error": message}` or `{"node": kind, "box": kind}`. -/
def connOf (j : Json) : Except String (Except String Conn) :=
  match j.getObjValAs? String "error" with
  | .ok m => .ok (.error m)
  | .error _ => do
    let n ← match ← j.getObjVal? "node" with
      | .null => pure none
      | n => some <$> kindOf n
    return .ok ⟨n, ← kindOf (← j.getObjVal? "box")⟩

def errJson : Option Err → Json
  | none => .null
  | some (.code c) => Json.mkObj [("code", .str c)]
  | some (.user m) => Json.mkObj [("message", .str m)]
  | some (.model m) => Json.mkObj [("model", .str m)]

def whoJson : Who → Json
  | .comp c => .str s!"component {c}"
  | .snip d n => .str s!"snippet {n} of {d}"

/-- An entry of the log. A call has the name of the element that is its `parent`, or null when `parent` is a
    fragment, and whether the anchor is a child of the parent. -/
def evJson (w : World) : Ev → Json
  | .handled on e => Json.mkObj [("handled", .str on), ("error", errJson (some e))]
  | .enter who r => Json.mkObj [("enter", whoJson who), ("in", rdJson r)]
  | .connect c =>
    let host := match c.method with
      | .host => c.this
      | .embed => (c.args.findSome? fun x => match x with
        | ("host", .rd r) => some r
        | _ => none).getD .dom
    let node (k : String) := c.args.findSome? fun x => if x.1 == k then (match x.2 with
      | .node n => n
      | _ => none) else none
    Json.mkObj [("call", .str (match c.method with
      | .embed => "embed"
      | .host => "host")), ("this", rdJson c.this),
      ("args", .arr (c.args.map fun (k, a) => Json.arr #[.str k, match a with
        | .rd r => rdJson r
        | .node _ => .null]).toArray),
      ("parent", match (node "parent").bind (w.st host) with
        | some ⟨.element n _, _, _⟩ => .str n
        | _ => .null),
      ("anchor", .bool (((node "anchor").map c.around.contains).getD false))]

/-- A node of the store of `r` as JSON: a text; `{"el", "r", "kids"}` for an element; and for the node of a
    crossing `{"cross", "host", "node", "kids"}` with the content of its container. The other markers are left
    out. -/
partial def nodeJson (w : World) (r : Rd) (x : Nat) : List Json :=
  match w.reg.find? fun c => c.host == r && c.node == x with
  | some c =>
    let kind := match (w.st r x).map (·.kind) with
      | some (.element n _) => Json.arr #["el", .str n]
      | some (.text s) => Json.arr #["text", .str s]
      | some (.comment _) => Json.arr #["comment"]
      | _ => .null
    [Json.mkObj [("cross", rdJson c.guest), ("host", rdJson r), ("node", kind),
      ("kids", .arr ((((w.st c.guest c.box).map (·.children)).getD []).flatMap (nodeJson w c.guest)).toArray)]]
  | none => match w.st r x with
    | none => ["missing"]
    | some n => match n.kind with
      | .text s => if s == "" then [] else [.str s]
      | .comment _ => []
      | .fragment => n.children.flatMap (nodeJson w r)
      | .element s _ => [Json.mkObj [("el", .str s), ("r", rdJson r), ("kids", .arr (n.children.flatMap (nodeJson w r)).toArray)]]

/-- The result of a step after the world `w0`. -/
def stepJson (r : Rd) (w0 : World) (res : Res) : Except String Json :=
  match res.2 with
  | some (.model m) => .error m
  | e => .ok (Json.mkObj [("error", errJson e), ("log", .arr ((res.1.log.drop w0.log.length).map (evJson res.1)).toArray),
      ("current", rdJson res.1.cur), ("tree", .arr ((((res.1.st r 0).map (·.children)).getD []).flatMap (nodeJson res.1 r)).toArray)])

/-- The start: the target, the node 0 of the renderer of the mount (a fragment, or an element of the DOM), has a
    text; the DOM is current. -/
def start (r : Rd) : World where
  st := fun q => if q = r then fun n => match n with
    | 0 => some ⟨match r with
      | .dom => .element "main" []
      | _ => .fragment, [1], none⟩
    | 1 => some ⟨.text "old", [], some 0⟩
    | _ => none else fun _ => none
  next := 2
  cur := .dom
  log := []
  calls := 0
  reg := []
  pend := []

/-- The updates, one after the other, up to an exception that nothing handles. The condition of a block that is not
    in the tree any more, because a boundary removed it, changes nothing. -/
def updates (P : Prog) (r : Rd) : List String → World → Except String (List Json)
  | [], _ => .ok []
  | i :: is, w => do
    let res := if w.pend.any (·.id == i) then show_ P 1000 i w else (w, none)
    let out ← stepJson r w res
    if res.2.isSome then return [out]
    return out :: (← updates P r is res.1)

/-- One run of the command. -/
def runOne (j : Json) : Except String Json := do
  let cs ← j.getObjValAs? (List Json) "comps"
  let cs ← cs.mapM fun k => do
    return (← k.getObjValAs? String "name", (⟨← rdOf (← k.getObjVal? "renderer"), ← tmsOf (← k.getObjVal? "body")⟩ : Comp))
  let answers ← (← j.getObjValAs? (List Json) "answers").mapM connOf
  let P : Prog := ⟨fun c => cs.lookup c, fun c => (answers[c.nth]?).getD (.ok ⟨some (.element "link"), .fragment⟩), ← j.getObjValAs? Bool "buf"⟩
  let r ← rdOf (← j.getObjVal? "mount")
  let c ← j.getObjValAs? String "component"
  let res := mount P 1000 r c [] 0 (start r)
  let first ← stepJson r (start r) res
  let rest ← if res.2.isSome then pure [] else updates P r (← j.getObjValAs? (List String) "show") res.1
  return .arr (first :: rest).toArray

/-- The subcommand `elements-pkg-22-custom-renderers-06` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-06"
  summary := "components and snippets of several renderers: the calls of embed and host, the instances, the exceptions and the trees of a mount and its updates (SvelteElements/Pkg22CustomRenderers06*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg22CustomRenderers06.Cmd
