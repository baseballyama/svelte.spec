/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-01": the subcommand
  `elements-pkg-22-custom-renderers-01` of `svelte-model`
  (tools/lean-packages/22-custom-renderers-01.js).

  Modes: `project` compiles and mounts a project (`Project.compileClient`, `Project.mountComp`),
  `server` renders a program on the server (`Srv.renderPage`) and `call` calls `createRenderer`
  (`callRendererExport`). The components are given as small trees, from which the abstract syntax of
  `SvelteCore.Template` and its syntax oracle table are built.
-/
import SvelteElements.Pkg22CustomRenderers01Server

namespace SvelteElements.Pkg22CustomRenderers01.Cmd

open Lean SvelteCore SvelteStatic
open SvelteStatic.A11y (RendererModule)

/-! ## Input -/

def field (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null | .error _ => none
  | .ok v => some v

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k

def list (j : Json) (k : String) : Except String (List Json) :=
  match field j k with
  | some v => do return (← v.getArr?).toList
  | none => return []

/-- A JavaScript value of an option: `{"kind": "string", "value": s}`, `{"kind": "null"}`, ... -/
partial def optValue (j : Json) : Except String OptValue := do
  match ← str j "kind" with
  | "undefined" => return .undefined
  | "null" => return .null
  | "true" => return .bool true
  | "false" => return .bool false
  | "number" => return .number (← str j "value")
  | "string" => return .string (← str j "value")
  | "array" => return .array
  | "object" => return .object []
  | "function" => return .function .undefined
  | k => throw s!"unknown value {k}"

/-- The option: a value, or a function given by the results for some `filename`s and for the other
    ones. An argument without a String `filename` gives the other result. -/
def ropt (j : Json) : Except String ROpt := do
  match field j "fn" with
  | some t =>
    let rows ← t.getArr?
    let rows ← rows.toList.mapM fun r => do return (← str r "filename", ← optValue (← r.getObjVal? "result"))
    let rest ← optValue (← j.getObjVal? "other")
    return .fn fun arg => match arg.get "filename" with
      | .string s => (rows.lookup s).getD rest
      | _ => rest
  | none => return .value (← optValue j)

/-! ## The abstract syntax of a component -/

/-- The next position and the literals of the component so far. -/
abbrev Build := StateT (Nat × List FragmentEntry) (Except String)

def pos : Build Span := do
  let (n, es) ← get
  set (n + 1, es)
  return ⟨n, n + 1⟩

/-- An expression that is a literal. -/
def literal (l : JsLiteral) (text : String) : Build Js := do
  let sp ← pos
  modify fun (n, es) => (n, es ++ [⟨.expression, sp, .literal l, [], [], false, []⟩])
  return ⟨.expression, sp, text⟩

def special : String → Option SpecialKind
  | "svelte:head" => some .head
  | "svelte:window" => some .window
  | "svelte:document" => some .document
  | "svelte:body" => some .body
  | _ => none

def directive : String → Option DirectiveKind
  | "transition" => some .transition
  | "in" => some .in_
  | "out" => some .out
  | "on" => some .on
  | _ => none

/-- A node: `{"text": s}`, `{"html": s}`, `{"use": name}`, or
    `{"el": name, "children": [...], "dirs": [[kind, name]], "selfClosing": b}`. -/
partial def node (j : Json) : Build Node := do
  if let some (.str s) := field j "text" then return .text ⟨s, s, ← pos⟩
  if let some (.str s) := field j "html" then
    return .htmlTag ⟨← literal (.string s) (toString (Json.str s)), ← pos⟩
  if let some (.str n) := field j "use" then
    return .element { form := .component, name := n, nameSpan := ← pos, attributes := [], children := [],
                      ending := .selfClosing, span := ← pos }
  let n ← str j "el"
  let dirs ← (← list j "dirs").mapM fun d => match d with
    | .arr #[.str k, .str x] => match directive k with
      | some kind => do
        return AttrItem.directive { kind, name := x, modifiers := [], value := none, nameSpan := ← pos, span := ← pos }
      | none => throw s!"unknown directive {k}"
    | _ => throw "bad directive"
  let cs ← (← list j "children").mapM node
  let self := field j "selfClosing" == some (.bool true)
  return .element { form := (match special n with | some k => .special k | none => .regular), name := n,
                    nameSpan := ← pos, attributes := dirs, children := cs,
                    ending := if self then .selfClosing else .endTag, span := ← pos }

/-- The `customRenderer` attribute: `{"text": s}`, `{"expr": s}` for `{"s"}`, `{"null": true}`,
    `{"number": s}` or `{"boolean": true}`. -/
def optionAttr (j : Json) : Build Attribute := do
  let value : AttrValue ← do
    if let some (.str s) := field j "text" then pure (.chunks .double [.text s s (← pos)])
    else if let some (.str s) := field j "expr" then
      pure (.expression (← literal (.string s) (toString (Json.str s))) false (← pos))
    else if let some (.str s) := field j "number" then
      pure (.expression (← literal (.number s) s) false (← pos))
    else if (field j "boolean").isSome then pure .boolean
    else pure (.expression (← literal .null "null") false (← pos))
  return { name := "customRenderer", nameSpan := ← pos, value, span := ← pos }

/-- An import declaration of the script: `{"source": s, "default": x}` or
    `{"source": s, "named": n, "as": x}`. -/
def importItem (j : Json) : Build TopLevelItem := do
  let src ← str j "source"
  let spec : ImportSpecifier ← match field j "default" with
    | some (.str x) => pure (.defaultImport ⟨x, ← pos⟩)
    | _ => pure (.named (← str j "named") ⟨← str j "as", ← pos⟩ false)
  return .importDecl src [spec] false ⟨.statement, ← pos, ""⟩

/-- A component: `{"attr": attribute, "imports": [...], "nodes": [...]}`. -/
def component (j : Json) : Build Component := do
  let options ← match field j "attr" with
    | some a => do
      let at' ← optionAttr a
      pure [({ form := .options, name := "svelte:options", nameSpan := ← pos, attributes := [.attribute at'],
               children := [], ending := .selfClosing, span := ← pos } : Element)]
    | none => pure []
  let imports ← (← list j "imports").mapM importItem
  let scripts ← if imports.isEmpty then pure [] else do
    pure [({ span := ← pos, attributes := [], content := ⟨.program, ← pos, ""⟩, body := imports } : Script)]
  let nodes ← (← list j "nodes").mapM node
  return { source := "", ts := false, scripts, styles := [], options, fragment := nodes }

/-! ## Projects -/

def rd (j : Json) : Except String Rd := do
  let some (.str id) := field j "id" | throw "renderer without id"
  let some n := id.toNat? | throw "bad renderer id"
  return .custom n (field j "embed" != some (.bool false)) (field j "host" != some (.bool false))

def pathOf (s : String) : Path := s.splitOn "/"

def project (j : Json) : Except String Project := do
  let files ← (← list j "files").mapM fun f => do
    let p := pathOf (← str f "path")
    match field f "exports" with
    | some es => do
      let es ← (← es.getArr?).toList.mapM fun e => do
        let v ← match field e "renderer" with
          | some r => do pure (ExportExpr.renderer (field e "created" == some (.bool true)) (← rd r))
          | none => pure .other
        return (← str e "name", v)
      return ((p, File.js es), (p, ([] : List FragmentEntry)))
    | none => do
      let (c, _, frs) ← (component f).run (0, [])
      return ((p, File.component c), (p, frs))
  let bare ← (← list j "bare").mapM fun b => do
    return (pathOf (← str b "scope"), ← str b "specifier", pathOf (← str b "target"))
  let base ← (← list j "base").mapM fun b => do
    return (⟨← str b "key", ← optValue (← b.getObjVal? "value")⟩ : OptProp)
  let tables := files.map (·.2)
  return { files := files.map (·.1),
           host := fun p s => (bare.find? fun (d, x, _) => d.isPrefixOf p && x == s).map (·.2.2),
           opt := ← ropt (← j.getObjVal? "option"), base, async := .undefined,
           syn := fun p => (SyntaxTable.mk [] ((tables.lookup p).getD [])).toJsSyntax,
           st := fun _ => { boundNames := fun _ => [], site := fun _ => default },
           jc := fun _ => {} }

mutual
/-- The mounted trees as the test helper serializes them: DOM elements as HTML, an element made by
    the renderer `n` as `<n:name>`, the content of a crossing as `{how guest|...}`. -/
partial def showT : HTree → String
  | .text s => s
  | .raw s => s
  | .el .dom n ks => s!"<{n}>{showL ks}</{n}>"
  | .el (.custom i _ _) n ks => s!"<{i}:{n}>{showL ks}</{i}:{n}>"
  | .cross how g ks =>
    let h := match how with | .embed => "embed" | .host => "host" | _ => "?"
    let r := match g with | .dom => "dom" | .custom i _ _ => toString i
    "{" ++ h ++ " " ++ r ++ "|" ++ showL ks ++ "}"
partial def showL (ts : List HTree) : String := String.join (ts.map showT)
end

def moduleJson : Except AnyCode RendererModule → Json
  | .ok .unset => "unset"
  | .ok .null => .null
  | .ok (.module s) => Json.mkObj [("module", .str s)]
  | .error e => Json.mkObj [("error", .str e.name)]

/-- The `project` mode: for each component its compile errors and warnings, the calls of the
    function option and its renderer module, and the mount of `main` into the DOM. -/
def runProject (j : Json) : Except String Json := do
  let P ← project j
  let comps := P.files.filterMap fun (p, f) => match f with | .component c => some (p, c) | _ => none
  let main := pathOf (← str j "main")
  let out := comps.map fun (p, c) =>
    let ds := checkAll (P.syn p) (P.st p) (P.jc p) (P.options p) [] c
    let (calls, m) := P.rendererModule p c
    Json.mkObj [("path", .str (fileName p)),
      ("errors", toJson ((ds.filter (·.severity == .error)).map (·.code.name))),
      ("warnings", toJson ((ds.filter (·.severity == .warning)).map (·.code.name))),
      ("calls", toJson (calls.map fun a => match a.get "filename" with | .string s => s | _ => "?")),
      ("renderer", moduleJson m)]
  let mounted := match P.mountComp 200 .dom main with
    | .ok ts => Json.mkObj [("html", .str (showL ts))]
    | .error (.compile _) => Json.mkObj [("error", "compile")]
    | .error .cannotCross => Json.mkObj [("error", "renderer_cannot_cross")]
    | .error (.link m) => Json.mkObj [("error", .str s!"link {m}")]
    | .error .unsupported => Json.mkObj [("error", "unsupported")]
    | .error .fuel => Json.mkObj [("error", "fuel")]
  return Json.mkObj [("components", Json.arr out.toArray), ("mount", mounted)]

/-! ## Server programs -/

open SvelteRender in
/-- A node of the server language: `{"text": [parts]}` with parts that are Strings or
    `{"e": expression}`, `{"el": name, "attrs": [[name, expression]], "children"}`, `{"if": e, "then",
    "else"}`, `{"each": e, "as": x, "children", "else"}`, `{"key": e, "children"}`,
    `{"boundary": [...]}`, `{"html": e}`, `{"render": name}`, and `{"use": name, "props": [[name,
    expression | {"text": s}]], "children"}` (`children` as the snippet prop of that name). The state
    is the snippet table. -/
partial def rnode (j : Json) : StateT (List (Nat × SnipDef)) (Except String) RNode := do
  let js (s : String) : Js := ⟨.expression, ⟨0, 0⟩, s⟩
  let nodes (k : String) := do (← list j k).mapM rnode
  let aval : Json → Except String AVal := fun v => match v with
    | .str s => pure (.expr (js s))
    | v => return .text (← str v "text")
  let pairs (k : String) : Except String (List (String × AVal)) := do
    (← list j k).mapM fun a => match a with
      | .arr #[.str n, v] => return (n, ← aval v)
      | _ => throw "bad attribute"
  if let some t := field j "text" then
    return .text (← (← t.getArr?).toList.mapM fun p => match p with
      | .str s => return .text s
      | p => return .expr (js (← str p "e")))
  if let some (.str e) := field j "html" then return .html (js e)
  if let some (.str n) := field j "el" then
    return .element .html n ((← pairs "attrs").map fun (n, v) => .attr n v) (← nodes "children")
  if let some (.str e) := field j "if" then return .ifb (js e) (← nodes "then") (← nodes "else")
  if let some (.str e) := field j "each" then
    let x ← str j "as"
    return .each (js e) (some ⟨.pattern, ⟨0, 0⟩, x⟩) none none (← nodes "children") (← nodes "else")
  if let some (.str e) := field j "key" then return .key (js e) (← nodes "children")
  if (field j "boundary").isSome then return .boundary none (← nodes "boundary")
  if let some (.str n) := field j "render" then return .render n [] true
  let n ← str j "use"
  let props ← pairs "props"
  let snips ← if (field j "children").isSome then do
      let body ← nodes "children"
      let sid := (← get).length
      modify (· ++ [(sid, { params := none, body, group := [] })])
      pure [("children", sid)]
    else pure []
  return .comp n props snips

/-- The `server` mode: the body, the head, the logs and the style sheets of the page whose content is
    the component `main`; the custom renderer components are those of `customNames`. `pruned` tells
    whether the program without them gives the same result (`Srv.render_prune`), and `threw` the custom
    renderer components whose props threw in their parent (the hypothesis `ht`). -/
def runServer (j : Json) : Except String Json := do
  let P ← project j
  let names ← (← list j "components").mapM fun c => do return (← str c "name", pathOf (← str c "path"))
  let custom := Srv.customNames P names
  let build : StateT (List (Nat × SvelteRender.SnipDef)) (Except String) (List (String × Srv.SComp)) :=
    do (← list j "components").mapM fun c => do
      let body ← (← list c "nodes").mapM rnode
      let js (s : String) : Js := ⟨.expression, ⟨0, 0⟩, s⟩
      let props ← (← list c "props").mapM fun p => do
        return (← str p "name", match field p "default" with | some (.str d) => some (js d) | _ => none)
      let script ← (← list c "script").mapM fun s => s.getStr?
      let css := match field c "css" with | some (.str s) => some s | _ => none
      return (← str c "name", ({ defn := { props, body }, script := script.map js, css } : Srv.SComp))
  let (comps, snippets) ← build.run []
  let prog : Srv.SProg := { snippets, comps }
  let page : List SvelteRender.RNode := [.comp (← str j "root") [] []]
  let run (p : Srv.SProg) (ns : List SvelteRender.RNode) :=
    Srv.renderPage (L := Unit) p SvelteSSR.Cmd.tinyS SvelteSSR.Cmd.modelMarkers 100 [] ns
  let (es, r) := run (Srv.compileServer custom prog) page
  let (es', r') := run (Srv.pruneProg custom prog) (Srv.pruneL custom page)
  let text (ns : List (SvelteSSR.DNode Unit)) : String :=
    String.ofList (SvelteSSR.serList (SvelteSSR.normList ns : List (SvelteSSR.DNode Unit)))
  let out (r : SvelteRender.R SvelteRender.Tiny.TV (List (SvelteSSR.DNode Unit) × List (SvelteSSR.DNode Unit))) :
      Json := match r with
    | .ok (b, h) => Json.mkObj [("body", .str (text b)), ("head", .str (text h))]
    | .error (.js v) => Json.mkObj [("throws", .str (SvelteRender.Tiny.toStr v))]
    | .error (.model m) => Json.mkObj [("model", .str m)]
  return Json.mkObj [("result", out r), ("logs", toJson (Srv.logsOf es)),
    ("sheets", toJson ((Srv.sheetsOf es).map (·.2))),
    ("custom", toJson ((names.map (·.1)).filter custom)),
    ("threw", toJson (es.filterMap fun | .threw n => if custom n then some n else none | _ => none)),
    ("pruned", .bool (out r == out r' && es == es'))]

/-- The `call` mode: `createRenderer` of `svelte/renderer` with the export conditions `conditions`,
    called with the values `args` (named by Strings; undefined is `"undefined"`). -/
def runCall (j : Json) : Except String Json := do
  let conds ← (← list j "conditions").mapM fun s => s.getStr?
  let args ← (← list j "args").mapM fun s => s.getStr?
  match callRendererExport conds (← str j "name") "undefined" args with
  | some (.ok v) => return Json.mkObj [("returns", .str v)]
  | some (.error c) => return Json.mkObj [("throws", .str c)]
  | none => return Json.mkObj [("missing", .bool true)]

/-- The subcommand `elements-pkg-22-custom-renderers-01` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-01"
  summary := "selection of the renderer of a component, its renderer module, svelte/renderer and server output (modes project, server, call; SvelteElements/Pkg22CustomRenderers01*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch fun j => match j.getObjVal? "mode" with
    | .ok (.str "project") => runProject j
    | .ok (.str "server") => runServer j
    | .ok (.str "call") => runCall j
    | _ => .error "expected mode project, server or call"

end SvelteElements.Pkg22CustomRenderers01.Cmd
