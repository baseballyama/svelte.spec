/-
  Annex D.7 (SvelteSSR), work package 00-front-15: the server renderer (conformance.profile.ssr, sec-rendercomponent).

  Unlike `Spec`, the renderer writes text. Its state (`Mem`) has a buffer for the body and one for the head, to which the
  steps append, the text of the last title, the value of the current `select`, and whether the output is a content that the
  HTML parser reads as text; blocks save and restore them. In such a content the buffer has the text itself, which is escaped
  when its element is written; otherwise the renderer escapes at once, and writes hydration markers (sec-hydration-markers). When a boundary handles an exception, it goes back to the lengths that the buffers had. `exec n`
  runs a step with at most `n` nested steps. `component` makes it a component for `Api.renderComponent`, and `render` is
  the function `render` of `svelte/server`.
-/
import SvelteSSR.Pkg00Front15Spec

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx Start Sel childSel)

set_option autoImplicit false

variable {V σ : Type}

/-! ## The state of the renderer -/

/-- The state of the renderer. -/
structure Mem (V σ : Type) where
  w : World σ
  out : Str := []
  head : Str := []
  title : Str := []
  sel : Option (Sel V) := none
  rc : Bool := false

/-- How a step of the renderer ends: normally or with an error, and the state. -/
abbrev Ret (V σ : Type) := Option (Err V) × Mem V σ

/-- Append to the body. -/
def Mem.emit (m : Mem V σ) (s : Str) : Mem V σ := { m with out := m.out ++ s }

/-- Write a text (text.server.escape). -/
def Mem.text (m : Mem V σ) (s : Str) : Mem V σ := m.emit (if m.rc then s else escText s)

/-- Write a hydration marker, but not in a content that is text (svelte-element.server.rcdata). -/
def Mem.mark (m : Mem V σ) (d : Str) : Mem V σ :=
  if m.rc then m else m.emit (['<', '!', '-', '-'] ++ d ++ ['-', '-', '>'])

/-- The store after JavaScript code ran. -/
def Mem.put (m : Mem V σ) (s : σ) : Mem V σ := { m with w := m.w.put s }

/-- Run JavaScript code. -/
def js {α : Type} (x : Mo σ V α) (m : Mem V σ) (f : α → Mem V σ → Ret V σ) : Ret V σ :=
  match x m.w.st with
  | (.ok a, s) => f a (m.put s)
  | (.error e, s) => (some e, m.put s)

/-- Go on after a step that ended normally. -/
def next (r : Ret V σ) (f : Mem V σ → Ret V σ) : Ret V σ :=
  match r with
  | (none, m) => f m
  | (some e, m) => (some e, m)

/-- The end of a step. -/
def done (m : Mem V σ) : Ret V σ := (none, m)

/-- A situation that the document does not specify, or the bound on the number of nested steps. -/
def stuck (s : String) (m : Mem V σ) : Ret V σ := (some (.model s), m)

/-- Write the markup `s` of `{@html}` or of a raw snippet: in a content that is text, the text that it shows. -/
def Mem.markup (m : Mem V σ) (pl : Str → Str) (s : Str) : Mem V σ :=
  m.emit (if s.isEmpty then [] else if m.rc then pl s else s)

/-- An element with the content `k`, written as HTML text; in a content that is text only its content. -/
def Mem.element (m : Mem V σ) (ns : Ns) (n : Str) (as : List (Str × Str)) (k : Str) : Mem V σ :=
  if m.rc then m.emit k
  else (m.emit (openTag n as)).emit (if voidIn ns n then [] else k ++ closeTag n)

/-- The nodes of a fragment in the server evaluation order, in one pass: `svelte:head` goes first, titles last
    (sec-ssr-execution). -/
def hoist : List Nd → List Nd → List Nd → List Nd → List Nd
  | hs, ns, ts, [] => hs.reverse ++ ns.reverse ++ ts.reverse
  | hs, ns, ts, .head k :: r => hoist (.head k :: hs) ns ts r
  | hs, ns, ts, .title p :: r => hoist hs ns (.title p :: ts) r
  | hs, ns, ts, n :: r => hoist hs (n :: ns) ts r

/-! ## The steps -/

variable (P : Prog) (H : Host V σ) (M : Markers)

/-- Write a block: its opening marker, the content that `go` renders, and its end marker. -/
def block (b : Branch) (m : Mem V σ) (go : Mem V σ → Ret V σ) : Ret V σ :=
  next (go (m.mark (M.opening b))) fun m => done (m.mark M.close)

/-- Render the content of an element into a buffer of its own; `f` gets the text of the content and the state in which
    the element is written. -/
def inBuffer (sel : Option (Sel V)) (rc : Bool) (m : Mem V σ) (go : Mem V σ → Ret V σ)
    (f : Str → Mem V σ → Ret V σ) : Ret V σ :=
  next (go { m with out := [], sel := sel, rc := rc }) fun m' =>
    f m'.out { m' with out := m.out, sel := m.sel, rc := m.rc }

/-- One node, where `rec` renders the steps in it. -/
def node (rec : Job V → Mem V σ → Ret V σ) (own : Nat) (sc : Scope V) (m : Mem V σ) : Nd → Ret V σ
  | .text ps => js (run H sc ps) m fun t m => done (m.text t.toList)
  | .comment d => done (m.mark d)
  | .html e => js (run H sc [.expr e]) m fun t m =>
    done (((m.mark (M.opening .html)).markup H.plain t.toList).mark M.close)
  | .elem ns name items hash kids => rec (.elem own sc ns name false items hash kids) m
  | .dyn ns e items hash kids => js (H.ev sc e) m fun v m =>
    if H.S.truthy v then
      js (tagName H v) m fun t m => block M .dynSome m
        (rec (.elem own sc (creationNs ns t) (normTag (creationNs ns t) t) true items hash kids))
    else block M .dynNone m done
  | .ifb e a b => js (H.ev sc e) m fun v m =>
    if H.S.truthy v then block M .ifT m (rec (.frag own sc a)) else block M .ifF m (rec (.frag own sc b))
  | .each e c i _ b f => js (H.ev sc e) m fun v m => js (H.list v) m fun xs m =>
    match xs with
    | [] => block M .eachElse m (rec (.frag own sc f))
    | x :: xs => block M .each m (rec (.rows own sc c i b (x :: xs) 0))
  | .key _ b => block M .key m (rec (.frag own sc b))
  | .await e p tp tb _ _ => js (H.ev sc e) m fun v m =>
    if H.S.isThenable v then js (H.ignore v) m fun _ m => block M .await0 m (rec (.frag own sc p))
    else js (patSc H sc tp v) m fun s m => block M .await1 m (rec (.frag own s tb))
  | .snippet _ _ | .const _ _ | .decl _ | .silent _ => done m
  | .debug es => js (evs H sc es) m fun vs m => js (H.log vs) m fun _ m => done m
  | .render f as o => js (target H sc f as o) m fun t m =>
    match t with
    | none => done (m.mark M.sep)
    | some (v, vs) => block M .call m (rec (.call v vs))
  | .comp c d is ss k => js (callee H sc c d) m fun t m =>
    match t with
    | none => done (m.mark M.sep)
    | some cid => js (props H own sc is ss k) m fun q m => block M .comp m (rec (.inst cid q.1 own sc q.2))
  | .slot n is fb => js (attrProps H sc is []) m fun ps m =>
    match H.slotOf sc n with
    | some c => block M .call m (rec (.call c [H.obj ps]))
    | none => block M .call m (rec (.frag own sc fb))
  | .wrap g ps ks => js (customProps H sc ps) m fun ds m =>
    inBuffer m.sel m.rc m (rec (.nodes own sc ks)) fun k m =>
      done (m.element (wrapper g ds).1 (wrapper g ds).2.1 (wrapper g ds).2.2 k)
  | .boundary p f ks => js (sprop H own sc f) m fun fv m => js (sprop H own sc p) m fun pv m =>
    match rec (inner H own sc ks pv) (m.mark (M.opening .boundary)) with
    | (none, m1) => done (m1.mark M.close)
    | (some (.js e), m1) =>
      -- the buffers of the content are dropped, the effects of its code stay
      let back := { m with w := m1.w }
      match handler H fv with
      | none => (some (.js e), back)
      | some (g, tr) => js (tr e) back fun u m =>
        block M .boundaryFailed m (rec (.call g [u, H.S.noop]))
    | (some e, m1) => (some e, m1)
  | .head ks =>
    next (rec (.frag own sc ks) { m with out := [], head := [], sel := none, rc := false }) fun m' =>
      done { m' with
        out := m.out, sel := m.sel, rc := m.rc
        head := m.head ++ serL [.comment (M.opening .head)] ++ m'.out ++ serL [.comment M.close] ++ m'.head }
  | .title ps => js (run H sc ps) m fun t m =>
    done { m with title := "<title>".toList ++ escText t.toList ++ "</title>".toList }

/-- The content `s` of an element, which is a text. -/
def Mem.shown (m : Mem V σ) (ns : Ns) (n : Str) (s : Str) : Str :=
  if m.rc || rawIn ns n then s else guard ns n (escText s)

/-- An element with a known name. -/
def elemStep (rec : Job V → Mem V σ → Ret V σ) (own : Nat) (sc : Scope V) (ns : Ns) (name : String) (dyn : Bool)
    (items : List Item) (hash : Option String) (kids : List Nd) (m : Mem V σ) : Ret V σ :=
  js (tag H ns name dyn items sc) m fun t m =>
    let as := attrsOf name hash t (chosen H.S name m.sel t none)
    match kidsOf ns name t kids with
    | .void => done (m.element ns name.toList as [])
    | .given c =>
      let s := givenText name c
      done (m.element ns name.toList as (if c.2 then m.shown ns name.toList s
        else if m.rc then (if s.isEmpty then s else H.plain s) else if rawIn ns name.toList then []
        else guard ns name.toList s))
    | .parts ps => js (runVal H sc ps) m fun u m =>
      done (m.element ns name.toList (attrsOf name hash t (chosen H.S name m.sel t (some u.2)))
        (m.shown ns name.toList u.1.toList))
    | .plain => inBuffer m.sel true m (rec (.frag own sc kids)) fun k m =>
      done (m.element ns name.toList as (m.shown ns name.toList k))
    | .nodes => inBuffer (childSel H.S name t m.sel) m.rc m (rec (.frag own sc kids)) fun k m =>
      done (m.element ns name.toList as (if m.rc then k else guard ns name.toList k))

/-- One step, where `rec` runs the steps in it. -/
def step (rec : Job V → Mem V σ → Ret V σ) : Job V → Mem V σ → Ret V σ
  | .frag own sc ns, m => js (fragSc H own sc ns) m fun s m => rec (.nodes own s (hoist [] [] [] ns)) m
  | .nodes _ _ [], m => done m
  | .nodes own sc (n :: ns), m => next (rec (.node own sc n) m) (rec (.nodes own sc ns))
  | .node own sc n, m => node H M rec own sc m n
  | .rows _ _ _ _ _ [] _, m => done m
  | .rows own sc c i b (x :: xs) j, m => js (itemSc H sc c i x j) m fun s m =>
    next (rec (.frag own s b) m) fun m => rec (.rows own sc c i b xs (j + 1)) (m.mark M.sep)
  | .elem own sc ns name dyn items hash kids, m => elemStep H rec own sc ns name dyn items hash kids m
  | .call v vs, m =>
    match H.snip? v with
    | some (sid, own, clo) =>
      match P.snips[sid]? with
      | some d => js (snipSc H own clo d vs) m fun s m => rec (.frag own s d.body) m
      | none => stuck "unknown snippet" m
    | none =>
      match H.raw? v with
      | some f => js (rawHtml f vs) m fun t m => done (((m.mark (M.opening .html)).markup H.plain t).mark M.close)
      | none => (some (.js (H.notFn v)), m)
  | .inst cid ps own psc bs, m =>
    match P.comps[cid]? with
    | some d =>
      js (H.script cid m.w.next ps) { m with w := m.w.enter cid d.css.isSome } fun s m' =>
        next (rec (.tmpl m.w.next s d.body) m') fun m =>
          js (after H cid s psc bs) m fun on m => done { m with w := m.w.assigned own on }
    | none => stuck "unknown component" m
  | .tmpl own sc b, m =>
    next (rec (.frag own sc b) { m with w := m.w.fresh own }) fun m1 =>
      -- the output of the rendering is dropped when a child has assigned a binding of the instance during it
      if m1.w.dirty.contains own then rec (.tmpl own sc b) { m with w := m1.w } else done m1

/-- Run a step with at most `n` nested steps. -/
def exec : Nat → Job V → Mem V σ → Ret V σ
  | 0 => fun _ => stuck "too many nested steps"
  | n + 1 => step P H M (exec n)

/-! ## RenderComponent -/

/-- The `style` element of an injected style sheet (css.injected.server). -/
def styleTag (css : Str) : Str := "<style>".toList ++ css ++ "</style>".toList

/-- The style sheet of the component `cid`. -/
def cssOf (cid : Nat) : Str := ((P.comps[cid]?).bind (·.css)).getD []

/-- What a call of `render` needs besides a host for each mode: the store in which it starts, the `onDestroy` callbacks that
    are registered in a store, each with the exception that it throws, the hydratable table of a store, and whether
    asynchronous work was started outside a boundary with a `pending` snippet (async.ssr.sync-invalid): the host records it
    where an `await` expression is evaluated. -/
structure Start0 (V σ T : Type) where
  init : σ
  callbacks : σ → List (Option V)
  table : σ → T
  started : σ → Bool

variable {T : Type} (Hm : Api.Mode → Host V σ) (S0 : Start0 V σ T)

/-- The end of the rendering of the root instance of the component `cid` with the props `ps`. -/
def content (fuel : Nat) (cid : Nat) (ps : List (String × V)) (mo : Api.Mode) : Ret V σ :=
  exec P (Hm mo) M fuel (.inst cid ps 0 [] []) { w := { st := S0.init } }

/-- The component `cid` with the props `ps` as `Api.renderComponent` sees it. In mode sync, asynchronous work makes
    the render fail with `await_invalid`, also when a boundary handled the exception of the `await` expression
    (sec-rendercomponent step 6). -/
def component (fuel : Nat) (cid : Nat) (ps : List (String × V)) : Api.Component (Err V) T where
  run mo := match content P M Hm S0 fuel cid ps mo with
    | (none, m) => .ok {
        head := [String.ofList m.head]
        body := [String.ofList (serL [.comment (M.opening .root)] ++ m.out ++ serL [.comment M.close])]
        title := String.ofList m.title
        styles := m.w.styles.map fun c => String.ofList (styleTag (cssOf P c))
        hydratables := S0.table m.w.st }
    | (some e, _) => .error (.user e)
  started mo := S0.started (content P M Hm S0 fuel cid ps mo).2.w.st
  callbacks mo := (S0.callbacks (content P M Hm S0 fuel cid ps mo).2.w.st).map (·.map .js)

/-- `render(component, options)` of `svelte/server` (sec-render). -/
def render (Y : Api.Hydr T) (fuel : Nat) (cid : Nat) (ps : List (String × V)) (o : Api.RenderOpts) :
    Except (Api.Exc (Err V)) (Api.ResultObj (Err V)) :=
  Api.renderApi Y (component P M Hm S0 fuel cid ps) o

end SvelteSSR.Pkg00Front15
