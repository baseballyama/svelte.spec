/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-01": server rendering of programs with
  custom renderer components (sec-custom-renderer-server-rendering).

  * `SProg` is a program of the server model `SvelteSSR` (`SvelteRender.Prog`: templates with
    blocks, snippets, elements, components and `svelte:head`) whose components also have an
    instance script (the expressions that it logs, in order) and a style sheet that the server adds
    to the head (`css: "injected"`).
  * `compileServer custom` compiles the program: a custom renderer component becomes a component
    without props, script, style sheet and template; the other components are unchanged. The renderer
    itself (`lNode`) does not know about custom renderers.
  * `lRender` is `SvelteSSR.sRender` with a trace of the logs and of the style sheets, which
    also records what ran before an exception; `renderPage` gives the body and the head.
  * `pruneProg custom` is the program without the custom renderer components: their uses are deleted
    from every template, with their props and children.

  The theorems are in `SvelteElements/Pkg22CustomRenderers01ServerProofs.lean`.
-/
import SvelteElements.Pkg22CustomRenderers01Client
import SvelteSSR

namespace SvelteElements.Pkg22CustomRenderers01.Srv

open SvelteCore SvelteRender SvelteSSR

/-! ## Programs -/

/-- A component on the server: its props and template (`CompDef`), the expressions that its instance
    script logs (one `console.log` each), and its style sheet when it is injected
    (css.injected.server). -/
structure SComp where
  defn : CompDef
  script : List Js := []
  css : Option String := none

/-- A program: the snippet table and the components, by name. -/
structure SProg where
  snippets : List (Nat × SnipDef)
  comps : List (String × SComp)

/-- The component with a name. -/
def SProg.comp (P : SProg) (name : String) : Option SComp := P.comps.lookup name

/-- The snippet with an id. -/
def SProg.snip (P : SProg) (sid : Nat) : Option SnipDef := P.snippets.lookup sid

/-- The program of `SvelteSSR`, without scripts and style sheets. -/
def SProg.toProg (P : SProg) : SvelteRender.Prog :=
  { snippets := P.snippets, comps := P.comps.map fun (n, d) => (n, d.defn) }

/-- What a custom renderer component compiles to for the server
    (sec-custom-renderer-server-rendering): a component that does nothing. -/
def emptyComp : SComp := { defn := { props := [], body := [] } }

/-- The compilation for the server: `custom name` tells whether the component is a custom renderer
    component (its renderer module is a String). -/
def compileServer (custom : String → Bool) (P : SProg) : SProg :=
  { P with comps := P.comps.map fun (n, d) => (n, if custom n then emptyComp else d) }

/-- The custom renderer components of a project (sec-custom-renderers-terms), for components used
    under the names of `paths`: those to which ComponentRendererModule gives a String. -/
def customNames (P : Project) (paths : List (String × Path)) (name : String) : Bool :=
  match (paths.lookup name).bind fun p => (P.file p).map fun f => (p, f) with
  | some (p, .component c) => match (P.rendererModule p c).2 with
    | .ok m => isCustom m
    | .error _ => false
  | _ => false

/-! ## Rendering with a trace -/

/-- An event of a render besides its output: a log of the instance script of a component, the style
    sheet that a rendered component adds, or that the parent of a component threw while it evaluated
    the props that it passes to it (which is the parent's code, not the one of the component). -/
inductive Ev where
  | log (comp : String) (text : String)
  | css (comp : String) (sheet : String)
  | threw (comp : String)
deriving Repr, DecidableEq

/-- The component of an event. -/
def Ev.comp : Ev → String
  | .log n _ => n
  | .css n _ => n
  | .threw n => n

/-- Whether an event is a log or a style sheet, which a component gives, and not a failed evaluation
    of its props in the parent. -/
def Ev.own : Ev → Bool
  | .threw _ => false
  | _ => true

variable {V : Type}

/-- The result of rendering with the events so far, which an exception does not undo. -/
abbrev W (V α : Type) := List Ev × R V α

/-- A computation without events. -/
def lift {α : Type} (r : R V α) : W V α := ([], r)

/-- Sequencing. -/
def W.bind {α β : Type} (x : W V α) (f : α → W V β) : W V β :=
  match x.2 with
  | .ok a => (x.1 ++ (f a).1, (f a).2)
  | .error e => (x.1, .error e)

/-- `f` for each element, in order. -/
def mapW {α β : Type} (f : α → W V β) : List α → W V (List β)
  | [] => lift (.ok [])
  | a :: as => (f a).bind fun b => (mapW f as).bind fun bs => lift (.ok (b :: bs))

/-- The instance script of a component: it logs the String of each expression, in order. -/
def runScript (S : SCtx V) (name : String) (s : Scope V) : List Js → W V Unit
  | [] => lift (.ok ())
  | e :: es =>
    match (do let v ← S.srv.eval s e; S.srv.text v : R V String) with
    | .ok t => W.bind ([.log name t], .ok ()) fun (_ : Unit) => runScript S name s es
    | .error x => ([], .error x)

/-- The style sheet of a rendered component. -/
def addCss (name : String) : Option String → W V Unit
  | some s => ([.css name s], .ok ())
  | none => lift (.ok ())

section server
variable (P : SProg) (S : SCtx V) (M : Markers) {L : Type}
  (call : Scope V → List RNode → W V (List (DNode L)))

/-- An instance of the component `d` (sec-component-instantiation-server): its style sheet, its
    props, its instance script, its template. -/
def runComp (sc : Scope V) (name : String) (d : SComp) (vals : List (String × V))
    (snips : List (String × Nat)) : W V (List (DNode L)) :=
  (addCss name d.css).bind fun _ =>
  (lift (propScope S.srv sc d.defn vals snips)).bind fun s =>
  (runScript S name s d.script).bind fun _ =>
  (call s d.defn.body).bind fun c => lift (.ok (blk1 M .comp c))

/-- The values of the props of a component element. -/
def propVals (sc : Scope V) (props : List (String × AVal)) : R V (List (String × V)) :=
  props.mapM fun (n, a) => do
    let v ← attrValue S.srv sc a
    pure (n, v)

/-- `propVals` for a use of the component `name`, with an event when it throws. -/
def propsW (sc : Scope V) (name : String) (props : List (String × AVal)) :
    W V (List (String × V)) :=
  match propVals S sc props with
  | .ok vals => lift (.ok vals)
  | .error e => ([.threw name], .error e)

mutual
/-- `SvelteSSR.sList` with events: the server output of the nodes of a fragment, in order. -/
def lList (sc : Scope V) : List RNode → W V (List (DNode L))
  | [] => lift (.ok [])
  | n :: ns => (lNode sc n).bind fun a => (lList sc ns).bind fun b => lift (.ok (a ++ b))

/-- `SvelteSSR.sNode` with events: the server output of one node. A component element renders an
    instance of the component of that name, whatever its renderer is. -/
def lNode (sc : Scope V) : RNode → W V (List (DNode L))
  | .text parts => lift (sNode (P.toProg) S M (fun _ _ => .ok []) sc (.text parts))
  | .html e => lift (sNode (P.toProg) S M (fun _ _ => .ok []) sc (.html e))
  | .element ns tag as cs =>
    (lift (srvData S ns tag false sc as)).bind fun d =>
    (lift (fragScope S.srv sc cs)).bind fun s =>
    (lList s cs).bind fun kids => lift (.ok [.element ns tag.toList (dAttrs d) [] kids])
  | .dynamic ns te as cs =>
    (lift (S.srv.eval sc te)).bind fun v =>
    if S.srv.truthy v then
      match S.srv.string? v with
      | some t =>
        (lift (srvData S (creationNs ns t) (normTag (creationNs ns t) t) true sc as)).bind fun d =>
        (lift (fragScope S.srv sc cs)).bind fun s =>
        (lList s cs).bind fun kids => lift (.ok (blk1 M .dynSome
          [.element (creationNs ns t) (normTag (creationNs ns t) t).toList (dAttrs d) [] kids]))
      | none => lift (.error (.model "svelte:element: the tag is not a String"))
    else lift (.ok (blk1 M .dynNone []))
  | .ifb t c a =>
    (lift (S.srv.eval sc t)).bind fun v =>
    if S.srv.truthy v then
      (lift (fragScope S.srv sc c)).bind fun s =>
      (lList s c).bind fun k => lift (.ok (blk1 M .ifT k))
    else
      (lift (fragScope S.srv sc a)).bind fun s =>
      (lList s a).bind fun k => lift (.ok (blk1 M .ifF k))
  | .each coll ctx idx _ body fb =>
    (lift (S.srv.eval sc coll)).bind fun v =>
    (lift (S.srv.list v)).bind fun xs =>
    (lift ((indexed xs 0).mapM (fun (x, i) => itemScope S.srv sc ctx idx x i))).bind fun scs =>
    if xs.isEmpty then
      (lift (fragScope S.srv sc fb)).bind fun s =>
      (lList s fb).bind fun f => lift (.ok (blk1 M .eachElse f))
    else
      (mapW (fun s0 => (lift (fragScope S.srv s0 body)).bind fun s => lList s body) scs).bind
        fun parts => lift (.ok (rootOut M .each (itemsOut M parts)))
  | .key _ body =>
    (lift (fragScope S.srv sc body)).bind fun s =>
    (lList s body).bind fun c => lift (.ok (blk1 M .key c))
  | .await e pend tp tb cp cb hasCatch =>
    (lift (S.srv.eval sc e)).bind fun v =>
    (lift (S.srv.awaitState v)).bind fun st =>
    match st with
    | .pending =>
      (lift (fragScope S.srv sc pend)).bind fun s =>
      (lList s pend).bind fun c => lift (.ok (blk1 M .await0 c))
    | .value w =>
      (lift (match tp with | none => .ok [] | some p => S.srv.bind sc p w)).bind fun bs =>
      (lift (fragScope S.srv (valBinds bs ++ sc) tb)).bind fun s =>
      (lList s tb).bind fun c => lift (.ok (blk1 M .await1 c))
    | .rejected w =>
      if hasCatch then
        (lift (match cp with | none => .ok [] | some p => S.srv.bind sc p w)).bind fun bs =>
        (lift (fragScope S.srv (valBinds bs ++ sc) cb)).bind fun s =>
        (lList s cb).bind fun c => lift (.ok (blk1 M .await2 c))
      else lift (.error (.js w))
  | .snippet _ _ => lift (.ok [])
  | .constTag _ _ => lift (.ok [])
  | .render f args opt =>
    match sc.lookup f with
    | some (.snip sid clo) =>
      (lift (args.mapM (S.srv.eval sc))).bind fun vs =>
      match P.snip sid with
      | some d =>
        (lift (snippetScope S.srv clo d vs)).bind fun s =>
        (call s d.body).bind fun c => lift (.ok (blk1 M .call c))
      | none => lift (.error (.model "unknown snippet"))
    | some (.val v) =>
      if opt && S.srv.nullish v then lift (.ok [])
      else lift (.error (.model "render tag: not a snippet"))
    | none => if opt then lift (.ok []) else lift (.error (.model "render tag: unknown snippet"))
  | .comp name props snips =>
    (propsW S sc name props).bind fun vals =>
    match P.comp name with
    | some d => runComp S M call sc name d vals snips
    | none => lift (.error (.model "unknown component"))
  | .boundary failed cs =>
    let x := (lift (fragScope S.srv sc cs)).bind fun s => lList s cs
    match x.2 with
    | .ok f => (x.1, .ok (blk1 M .boundary f))
    | .error (.js e) =>
      match failed, S.transformError with
      | some sid, some tf => match P.snip sid with
        | some d =>
          W.bind (x.1, .ok ()) fun (_ : Unit) =>
          (lift (tf e)).bind fun e' =>
          (lift (snippetScope S.srv sc d [e', S.noop])).bind fun s =>
          (call s d.body).bind fun c => lift (.ok (blk1 M .boundaryFailed c))
        | none => (x.1, .error (.model "unknown snippet"))
      | _, _ => (x.1, .error (.js e))
    | .error (.model m) => (x.1, .error (.model m))
end

end server

/-- The error of an exhausted recursion bound, as `SvelteSSR.sRender` gives it. -/
def fuelErr : Err V := .model "recursion bound exhausted"

/-- `SvelteSSR.sRender` with events: the server output of a fragment, expanding components and
    snippets at most `fuel` levels deep (sec-renderinstance). -/
def lRender (P : SProg) (S : SCtx V) (M : Markers) {L : Type} :
    Nat → Scope V → List RNode → W V (List (DNode L))
  | 0, _, _ => lift (.error fuelErr)
  | n + 1, sc, ns =>
    (lift (fragScope S.srv sc ns)).bind fun s => lList P S M (lRender P S M n) s ns

/-- The body and the head of a render of the fragment `ns` (sec-rendercomponent), as
    `SvelteSSR.ssrTree`, with the events. The style sheets of the head are the `css` events. -/
def renderPage (P : SProg) (S : SCtx V) (M : Markers) {L : Type} (fuel : Nat) (sc : Scope V)
    (ns : List RNode) : W V (List (DNode L) × List (DNode L)) :=
  (lRender P S M fuel sc ns).bind fun out =>
    lift (.ok (rootOut M .root (dStripL out), dHeadL M out))

/-- The style sheets that the events add to the head: one for each component, in order
    (css.injected.server). -/
def sheetsOf (es : List Ev) : List (String × String) :=
  (es.filterMap fun | .css n s => some (n, s) | _ => none).eraseDups

/-- The logs of the events. -/
def logsOf (es : List Ev) : List String :=
  es.filterMap fun | .log _ t => some t | _ => none

/-! ## The program without the custom renderer components -/

mutual
/-- The node without the custom renderer components in it: a use of one is deleted, with its props
    and children. -/
def pruneN (custom : String → Bool) : RNode → List RNode
  | .element ns tag as cs => [.element ns tag as (pruneL custom cs)]
  | .dynamic ns te as cs => [.dynamic ns te as (pruneL custom cs)]
  | .ifb t c a => [.ifb t (pruneL custom c) (pruneL custom a)]
  | .each coll ctx idx key body fb =>
    [.each coll ctx idx key (pruneL custom body) (pruneL custom fb)]
  | .key e body => [.key e (pruneL custom body)]
  | .await e pend tp tb cp cb hc =>
    [.await e (pruneL custom pend) tp (pruneL custom tb) cp (pruneL custom cb) hc]
  | .boundary f cs => [.boundary f (pruneL custom cs)]
  | .comp name props snips => if custom name then [] else [.comp name props snips]
  | .text parts => [.text parts]
  | .html e => [.html e]
  | .snippet n sid => [.snippet n sid]
  | .constTag p e => [.constTag p e]
  | .render f args o => [.render f args o]

/-- `pruneN` for each node of a fragment. -/
def pruneL (custom : String → Bool) : List RNode → List RNode
  | [] => []
  | n :: ns => pruneN custom n ++ pruneL custom ns
end

/-- The program with `pruneL` in the template of every component and snippet. -/
def pruneProg (custom : String → Bool) (P : SProg) : SProg :=
  { snippets := P.snippets.map fun (i, d) => (i, { d with body := pruneL custom d.body }),
    comps := P.comps.map fun (n, d) =>
      (n, { d with defn := { d.defn with body := pruneL custom d.defn.body } }) }

mutual
/-- The uses of custom renderer components in a node: the name and the props of each. -/
def usesN (custom : String → Bool) : RNode → List (String × List (String × AVal))
  | .element _ _ _ cs => usesL custom cs
  | .dynamic _ _ _ cs => usesL custom cs
  | .ifb _ c a => usesL custom c ++ usesL custom a
  | .each _ _ _ _ body fb => usesL custom body ++ usesL custom fb
  | .key _ body => usesL custom body
  | .await _ pend _ tb _ cb _ => usesL custom pend ++ usesL custom tb ++ usesL custom cb
  | .boundary _ cs => usesL custom cs
  | .comp name props _ => if custom name then [(name, props)] else []
  | .text _ => []
  | .html _ => []
  | .snippet _ _ => []
  | .constTag _ _ => []
  | .render _ _ _ => []

/-- `usesN` for each node of a fragment. -/
def usesL (custom : String → Bool) : List RNode → List (String × List (String × AVal))
  | [] => []
  | n :: ns => usesN custom n ++ usesL custom ns
end

end SvelteElements.Pkg22CustomRenderers01.Srv
