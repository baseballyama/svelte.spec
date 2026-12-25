/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-01": the client module of a component,
  the import of its renderer module, and the renderer of an instance
  (sec-custom-renderer-module, sec-custom-renderer-component-instantiation).

  * `RendererPkg` is the module `svelte/renderer`: the implementation that the export conditions
    select, its exports, and what a call of them does (sec-custom-renderer-module-resolution).
  * `compileClient` compiles a component of a project: it fails with the errors of
    `SvelteStatic.checkAll`, and otherwise gives a `ClientModule`: the renderer module that
    ComponentRendererModule returns, the import declarations (the one of the renderer module first,
    then those of the scripts) and the template.
  * `Host` resolves module specifiers (ECMA-262 HostLoadImportedModule): a relative specifier
    against the directory of the importing module, any other one by a host-defined function.
    `link` gives the value of an imported binding.
  * `mountComp` mounts a component in a project of components and renderer modules: the renderer of
    the instance is the value imported by the client module, compared with the current renderer
    (`SvelteElements.place`). The result shows which renderer created each element.
-/
import SvelteElements.Pkg22CustomRenderers01Select
import SvelteElements.Full.Server

namespace SvelteElements.Pkg22CustomRenderers01

open SvelteCore SvelteStatic
open SvelteStatic.A11y (RendererModule)

set_option linter.unusedSimpArgs false

/-! ## `svelte/renderer` -/

/-- What a function exported by `svelte/renderer` does (sec-custom-renderer-module-resolution): it
    returns one of its arguments, or throws an error with a code. -/
inductive Fn where
  | returnArg (i : Nat)
  | throwCode (code : String)

/-- The call of a function with arguments (undefined for a missing one), for any type of JavaScript
    values: the function has no other access to them. -/
def Fn.call {V : Type} (undef : V) (args : List V) : Fn → Except String V
  | .returnArg i => .ok ((args[i]?).getD undef)
  | .throwCode c => .error c

/-- The `exports` of the package for `./renderer`: export conditions with the module that they
    select, in order; the last one applies to every environment. -/
def rendererEntry : List (String × Full.Impl) :=
  [("browser", .client), ("svelte-custom-renderer", .client), ("default", .server)]

/-- The selection of an entry by export conditions: the first entry whose condition is set. -/
def selectEntry (conds : List String) : List (String × Full.Impl) → Option Full.Impl
  | [] => none
  | (c, i) :: es => if c == "default" || conds.contains c then some i else selectEntry conds es

/-- The exports of the two implementations of `svelte/renderer` (renderer.module.create-renderer,
    renderer.server.module-stub). -/
def rendererExports : Full.Impl → List (String × Fn)
  | .client => [("createRenderer", .returnArg 0)]
  | .server => [("createRenderer", .throwCode "custom_renderer_unavailable_on_server")]

/-- `import { name } from 'svelte/renderer'` and a call of it, in an environment with the export
    conditions `conds`; `none` when there is no such export. -/
def callRendererExport {V : Type} (conds : List String) (name : String) (undef : V)
    (args : List V) : Option (Except String V) :=
  (selectEntry conds rendererEntry).bind fun i =>
    ((rendererExports i).lookup name).map (·.call undef args)

/-! ## Client modules -/

/-- The path of a module: its segments from the root of the project. -/
abbrev Path := List String

/-- An import declaration of a compiled module (ECMA-262 ImportDeclaration): the specifier, and the
    imported names with their local names. -/
structure ImportDecl where
  source : String
  names : List (String × String)
deriving Repr, DecidableEq, Lean.ToJson

/-- The local name under which the client module imports its renderer. -/
def rendererLocal : String := "$renderer"

/-- An import specifier as an imported name and a local name. -/
def specName : ImportSpecifier → Option (String × String)
  | .defaultImport l => some ("default", l.name)
  | .named i l t => if t then none else some (i, l.name)
  | .namespaceImport l => some ("*", l.name)

/-- The import declarations of the scripts of a component (sec-script-imports), without type-only
    imports. -/
def ownImports (c : Component) : List ImportDecl :=
  (itemsOf (moduleScript c) ++ itemsOf (instanceScript c)).filterMap fun
    | .importDecl s specs false _ => some ⟨s, specs.filterMap specName⟩
    | _ => none

/-- The import declarations of the client module of a component with the renderer module `m`
    (renderer.select.resolution, renderer.select.default-export): the default export of the renderer
    module, imported with the String as the specifier, and the imports of its scripts. -/
def clientImports (m : RendererModule) (c : Component) : List ImportDecl :=
  (match m with
   | .module s => [⟨s, [("default", rendererLocal)]⟩]
   | _ => []) ++ ownImports c

/-- A compiled client module: its path, the renderer module, the import declarations, the
    template. -/
structure ClientModule where
  path : Path
  renderer : RendererModule
  imports : List ImportDecl
  template : List Node

/-! ## Specifiers -/

/-- Whether a specifier is relative (it is resolved against the URL of the importing module). -/
def relSpecifier (s : String) : Bool :=
  match s.toList with
  | '.' :: '/' :: _ => true
  | '.' :: '.' :: '/' :: _ => true
  | _ => false

/-- The segments of a specifier: `cur` is the segment read so far. -/
def segments : List Char → List Char → List String
  | cur, [] => [String.ofList cur]
  | cur, c :: cs => if c == '/' then String.ofList cur :: segments [] cs else segments (cur ++ [c]) cs

/-- The path that relative segments lead to from the directory `d`. -/
def walkSegs : Path → List String → Option Path
  | d, [] => some d
  | d, x :: xs =>
    if x == "." then walkSegs d xs
    else if x == ".." then (if d.isEmpty then none else walkSegs d.dropLast xs)
    else walkSegs (d ++ [x]) xs

/-- The host (ECMA-262 HostLoadImportedModule): how a specifier that is not relative is resolved
    for an importing module. -/
abbrev Host := Path → String → Option Path

/-- The module that the specifier `s` denotes in the module `p`. -/
def resolve (H : Host) (p : Path) (s : String) : Option Path :=
  if relSpecifier s then walkSegs p.dropLast (segments [] s.toList) else H p s

/-! ## Projects -/

/-- An expression that a JavaScript module exports: a renderer, passed to `createRenderer` or not,
    or another value. -/
inductive ExportExpr where
  | renderer (created : Bool) (r : Rd)
  | other

/-- A file of a project: a component, or a JavaScript module with its exports. -/
inductive File where
  | component (c : Component)
  | js (exports : List (String × ExportExpr))

/-- The value of an imported binding. -/
inductive Value where
  | renderer (r : Rd)
  | component (p : Path)
  | other

/-- A project (sec-custom-renderer-option): its files, the host, the option
    `experimental.customRenderer`, the other compile options and the syntax oracles of the
    components. -/
structure Project where
  files : List (Path × File)
  host : Host
  opt : ROpt
  base : List OptProp
  async : OptValue
  syn : Path → JsSyntax
  st : Path → JsStatic
  jc : Path → JsCodes

/-- The `filename` compile option of a component: its path. -/
def fileName (p : Path) : String := "/".intercalate p

/-- The file of a path. -/
def Project.file (P : Project) (p : Path) : Option File := P.files.lookup p

/-- The value of an exported expression in a browser: `createRenderer` is the one of
    `svelte/renderer` (renderer.module.create-renderer). -/
def exportValue : ExportExpr → Value
  | .renderer false r => .renderer r
  | .renderer true r =>
    match callRendererExport ["browser"] "createRenderer" Value.other [Value.renderer r] with
    | some (.ok v) => v
    | _ => .other
  | .other => .other

/-- The export `n` of the module at `p`; the default export of a component module is the
    component. -/
def Project.exportOf (P : Project) (p : Path) (n : String) : Option Value :=
  match P.file p with
  | some (.component _) => if n == "default" then some (.component p) else none
  | some (.js es) => (es.lookup n).map exportValue
  | none => none

/-- `import { n } from s` in the module at `p` (ECMA-262 ResolveExport in the module that the host
    resolves). -/
def Project.importValue (P : Project) (p : Path) (s n : String) : Option Value :=
  (resolve P.host p s).bind fun q => P.exportOf q n

/-- The declaration that binds a local name: its specifier and the imported name. -/
def bindingOf (is : List ImportDecl) (x : String) : Option (String × String) :=
  is.findSome? fun d => (d.names.find? (·.2 == x)).map fun n => (d.source, n.1)

/-- The value of the local name `x` in a module at `p` with the import declarations `is`. -/
def Project.link (P : Project) (p : Path) (is : List ImportDecl) (x : String) : Option Value :=
  (bindingOf is x).bind fun (s, n) => P.importValue p s n

/-! ## Compilation -/

/-- The project with another value of `experimental.customRenderer`. -/
def Project.withOpt (P : Project) (o : ROpt) : Project := { P with opt := o }

/-- The compile options object of the component at `p`. -/
def Project.options (P : Project) (p : Path) : OptValue :=
  compileOptions P.base P.async P.opt (fileName p)

/-- The compile errors of a component (sec-diagnostic-codes-compile-errors). -/
def Project.errors (P : Project) (p : Path) (c : Component) : List XDiagnostic :=
  (checkAll (P.syn p) (P.st p) (P.jc p) (P.options p) [] c).filter (·.severity == .error)

/-- ComponentRendererModule of a component of the project. -/
def Project.rendererModule (P : Project) (p : Path) (c : Component) :
    List OptValue × Except AnyCode RendererModule :=
  rendererModuleOf (P.syn p) P.opt (fileName p) c

/-- The client module that a component with the renderer module `m` compiles to. -/
def clientModule (p : Path) (c : Component) (m : RendererModule) : ClientModule :=
  ⟨p, m, clientImports m c, c.fragment⟩

/-- The compilation of a component for the client: its errors, or its client module. -/
def Project.compileClient (P : Project) (p : Path) (c : Component) :
    Except (List AnyCode) ClientModule :=
  match P.errors p c with
  | [] => match (P.rendererModule p c).2 with
    | .ok m => .ok (clientModule p c m)
    | .error e => .error [e]
  | d :: ds => .error ((d :: ds).map (·.code))

/-! ## Mounting -/

/-- What a mount leaves in a host tree: text, the markup of an HTML tag, an element with the
    renderer whose `createElement` made it (the DOM for `document.createElement`), or the
    content of a crossing with its guest renderer (sec-crossrenderers). -/
inductive HTree where
  | text (s : String)
  | raw (s : String)
  | el (maker : Rd) (name : String) (children : List HTree)
  | cross (how : Placement) (guest : Rd) (content : List HTree)

/-- Why a mount fails: a compile error, `renderer_cannot_cross`, an import that does not give what
    the module needs, a construct that this model does not render, or the exhausted fuel. -/
inductive MErr where
  | compile (codes : List AnyCode)
  | cannotCross
  | link (msg : String)
  | unsupported
  | fuel

/-- The renderer of an instance (renderer.select.default-export): none when the component is
    compiled without the feature, the DOM for null, else the value that the client module imports
    from its renderer module. -/
def Project.instanceRenderer (P : Project) (m : ClientModule) : Except MErr (Option Rd) :=
  match m.renderer with
  | .unset => .ok none
  | .null => .ok (some .dom)
  | .module _ => match P.link m.path m.imports rendererLocal with
    | some (.renderer r) => .ok (some r)
    | _ => .error (.link "renderer")

/-- Rendering content with its renderer while `cur` is the current renderer
    (sec-custom-renderer-component-instantiation, sec-custom-renderer-mixing-disabled): in place, or
    across a crossing. -/
def enter (cur : Rd) (guest : Option Rd) (body : Rd → Except MErr (List HTree)) :
    Except MErr (List HTree) :=
  match guest with
  | none => body cur
  | some g => match place cur g with
    | .inPlace => body g
    | .cannotCross => .error .cannotCross
    | how => (body g).bind fun ks => .ok [.cross how g ks]

/-- The string of an HTML tag whose expression is a string literal. -/
def htmlString (syn : JsSyntax) (e : Js) : Option String :=
  match syn.shape e with
  | .literal (.string s) => some s
  | _ => none

/-- Mounts the component at `p` with the current renderer `cur`, with `rec` for the nodes of its
    template: it is compiled, and its content is rendered with its renderer. -/
def Project.mountWith (P : Project) (rec : ClientModule → Rd → List Node → Except MErr (List HTree))
    (cur : Rd) (p : Path) : Except MErr (List HTree) :=
  match P.file p with
  | some (.component c) => match P.compileClient p c with
    | .error ds => .error (.compile ds)
    | .ok m => (P.instanceRenderer m).bind fun g => enter cur g fun r => rec m r m.template
  | _ => .error (.link "component")

/-- Mounts one node of the template of the client module `m` with the current renderer `cur`: a
    text, an HTML tag with a string literal, an element without attributes, or a component without
    props. -/
def Project.mountNode (P : Project) (rec : ClientModule → Rd → List Node → Except MErr (List HTree))
    (m : ClientModule) (cur : Rd) : Node → Except MErr (List HTree)
  | .text t => .ok [.text t.data]
  | .htmlTag t => match htmlString (P.syn m.path) t.expr with
    | some s => .ok [.raw s]
    | none => .error .unsupported
  | .element e =>
    if !e.attributes.isEmpty then .error .unsupported
    else match e.form with
    | .regular => (rec m cur e.children).bind fun ks => .ok [.el cur e.name ks]
    | .component =>
      if !e.children.isEmpty then .error .unsupported
      else match P.link m.path m.imports e.name with
      | some (.component p) => P.mountWith rec cur p
      | _ => .error (.link "component")
    | _ => .error .unsupported
  | _ => .error .unsupported

/-- Mounts the nodes of the template of the client module `m` with the current renderer `cur`, in
    order. `fuel` bounds the depth and the length. -/
def Project.mountNodes (P : Project) : Nat → ClientModule → Rd → List Node →
    Except MErr (List HTree)
  | 0, _, _, _ => .error .fuel
  | _ + 1, _, _, [] => .ok []
  | n + 1, m, cur, x :: xs =>
    (P.mountNode (P.mountNodes n) m cur x).bind fun a =>
      (P.mountNodes n m cur xs).bind fun b => .ok (a ++ b)

/-- Mounts the component at `p` with the current renderer `cur` (sec-mount). -/
def Project.mountComp (P : Project) (fuel : Nat) (cur : Rd) (p : Path) :
    Except MErr (List HTree) :=
  P.mountWith (P.mountNodes fuel) cur p

end SvelteElements.Pkg22CustomRenderers01
