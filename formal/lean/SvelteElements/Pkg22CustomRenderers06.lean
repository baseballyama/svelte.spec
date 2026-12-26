/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": the instantiation of components and
  snippets that belong to several renderers (sec-crossrenderers, sec-custom-renderer-component-instantiation,
  sec-custom-renderer-snippets).

  A program is a list of components, each with a renderer (`Rd` of `Crossing.lean`) and a template of a
  core language: texts, elements, components with props and content, snippets, render tags, blocks and
  boundaries. The machine `run` instantiates a template before an anchor, in a world that has one node
  store (`Store` of `Store.lean`) for each renderer and a current renderer. Where content belongs to
  another renderer than the current one it performs CrossRenderers: it calls `embed` or `host`, inserts
  the node of the connection or a marker (`markerKind`), makes the guest current, and renders the
  content between two markers at the end of the container. The calls and the instances are recorded in
  a log, in order.

  What the renderers answer to `embed` and `host` is a parameter (`Prog.conn`): a connection, with or
  without a node, or an exception. Where the content of a fragment is built is a parameter too
  (`Prog.buf`): in a fragment that is inserted when it is complete, as the reference implementation does,
  or directly at its position (the `parent` of a crossing outside an element is implementation-defined).
-/
import SvelteElements.Crossing
import SvelteElements.RendererExt

namespace SvelteElements.Pkg22CustomRenderers06

open SvelteElements

set_option autoImplicit false

/-- The node store of one renderer. Attributes play no role here, so their values are of type `Unit`. -/
abbrev S := Store Nat Unit

/-! ## Programs -/

/-- The expression of a render tag, a prop or the `failed` attribute: null, a name of the scope, a snippet
    created with `createRawSnippet` whose HTML is one element with a text, a function that is not a snippet
    (sec-custom-renderer-foreign-snippets), a value that is neither nullish nor a function, truthy (`1`) or
    falsy (`0`), and `a ?? b`, a value computed at runtime. -/
inductive Ex where
  | nul
  | var (x : String)
  | raw (tag text : String)
  | fn
  | other (truthy : Bool)
  | or (a b : Ex)
deriving Repr, Inhabited

/-- A node of a template: a text; an element; a component element with its props and its content; a snippet
    block; a render tag, with optional chaining or not; an if block that has a name, by which a later
    update can make its condition true; an each block over `k` items; a key block; a boundary with the
    value of `failed` and, when it has an `onerror` function, a name by which the log refers to it; and an
    expression tag that throws. -/
inductive Tm where
  | text (s : String)
  | elem (name : String) (kids : List Tm)
  | comp (c : String) (props : List (String × Ex)) (kids : List Tm)
  | snippet (name : String) (body : List Tm)
  | render (e : Ex) (opt : Bool)
  | when_ (id : String) (now : Bool) (kids : List Tm)
  | each (k : Nat) (kids : List Tm)
  | key (kids : List Tm)
  | boundary (failed : Ex) (on : Option String) (kids : List Tm)
  | oops (msg : String)
deriving Repr, Inhabited

/-- A value: nullish; a raw snippet; a function that is not a snippet; a truthy or falsy value that is neither
    nullish nor a function; or a snippet value, which records
    the component that declared it, its name there, the renderer of that component
    (sec-custom-renderer-snippets), its scope and its content. -/
inductive Val where
  | nul
  | raw (tag text : String)
  | fn
  | other (truthy : Bool)
  | snip (decl name : String) (rd : Rd) (vars : List (String × Val)) (body : List Tm)

/-- Whether a value is truthy. -/
def Val.truthy : Val → Bool
  | .nul => false
  | .other b => b
  | _ => true

/-- Whether a boundary is able to handle exceptions (svelte-boundary.able): it has an `onerror` function, or its
    `failed` is truthy. -/
def able (on : Option String) (failed : Val) : Bool := on.isSome || failed.truthy

/-- The scope of a part of a template: the component whose template it is in, the renderer of that
    component, and the values of the names. -/
structure Env where
  me : String
  rd : Rd
  vars : List (String × Val)

/-- A component: its renderer (sec-custom-renderer-module) and its template. -/
structure Comp where
  rd : Rd
  body : List Tm

/-- The value of an expression; a name without a value is `undefined`. -/
def eval (env : Env) : Ex → Val
  | .nul => .nul
  | .var x => (env.vars.lookup x).getD .nul
  | .raw t x => .raw t x
  | .fn => .fn
  | .other b => .other b
  | .or a b => match eval env a with
    | .nul => eval env b
    | v => v

/-- The snippets that a fragment declares, as values: each records the component of the fragment and its
    renderer (sec-custom-renderer-snippets). A snippet sees the names around its fragment. -/
def decl (env : Env) (ts : List Tm) : List (String × Val) := ts.filterMap fun t => match t with
  | .snippet n b => some (n, .snip env.me n env.rd env.vars b)
  | _ => none

/-- The scope inside a fragment: that around it with the snippets that it declares. -/
def scope (env : Env) (ts : List Tm) : Env := { env with vars := decl env ts ++ env.vars }

/-- Whether a node is a snippet block. -/
def isSnip : Tm → Bool
  | .snippet _ _ => true
  | _ => false

/-- The props of a component element (sec-component-props, sec-snippets-children): the written ones, the
    snippets declared in its content, and `children`, an implicit snippet of the component that contains
    the element, when there is other content. -/
def propVals (env : Env) (props : List (String × Ex)) (kids : List Tm) : List (String × Val) :=
  props.map (fun p => (p.1, eval env p.2)) ++ decl env kids ++
    (if kids.all isSnip then [] else [("children", .snip env.me "children" env.rd env.vars kids)])

/-! ## Connections -/

/-- The method that a crossing calls (sec-crossrenderers steps 3 and 4). -/
inductive Method where
  | embed
  | host
deriving DecidableEq, Repr

/-- The value of a property of the argument of `embed` or `host`: a renderer or a node. -/
inductive Arg where
  | rd (r : Rd)
  | node (n : Option Nat)
deriving DecidableEq, Repr

/-- A call of `embed` or `host`: the method, the this value, the properties of the argument, in order; and
    two things for the statements: how many calls came before it, and the children that `parent` had when it
    was made. -/
structure Call where
  method : Method
  this : Rd
  args : List (String × Arg)
  nth : Nat
  around : List Nat
deriving Repr

/-- A connection as the renderer returns it (sec-renderer-crossings): the kind of its `node`, if it has one,
    and the kind of its `container`. Both are new nodes. -/
structure Conn where
  node : Option NewKind
  box : NewKind

/-- A program: its components; what the renderers answer to a call of `embed` or `host`, a connection or
    an exception; and whether the content of a fragment is built in a fragment of its own. -/
structure Prog where
  comp : String → Option Comp
  conn : Call → Except String Conn
  buf : Bool

/-! ## Worlds -/

/-- An error: a runtime error with a code, an exception of the program or of a renderer, or a run that the
    model does not finish (`model`: the recursion bound, an unknown component). -/
inductive Err where
  | code (c : String)
  | user (m : String)
  | model (m : String)
deriving DecidableEq, Repr

/-- Whether an error is a limit of the model and not an exception. -/
def Err.isModel : Err → Bool
  | .model _ => true
  | _ => false

/-- What is rendered: an instance of a component, or a snippet by the component that declares it. -/
inductive Who where
  | comp (c : String)
  | snip (decl name : String)
deriving DecidableEq, Repr

/-- An entry of the log: a call of `embed` or `host`; the start of the content of a component or a snippet, with
    the renderer that is current in it; or a call of the `onerror` function `on` of a boundary with the exception
    that the boundary handles. -/
inductive Ev where
  | connect (c : Call)
  | enter (who : Who) (rd : Rd)
  | handled (on : String) (e : Err)

/-- The call of `onerror`, if the boundary has one. -/
def onEv (on : Option String) (e : Err) : List Ev := on.toList.map (.handled · e)

/-- A boundary around a position (sec-svelte-boundary): the renderer of its content, the markers around the
    content, the value of `failed` and the name of `onerror`. -/
structure H where
  rd : Rd
  s : Nat
  m : Nat
  failed : Val
  on : Option String

/-- An if block whose condition is false: its name, the renderer that is current in it, the boundaries
    around it, its scope, its content and its marker. -/
structure Pend where
  id : String
  rd : Rd
  hs : List H
  env : Env
  kids : List Tm
  anchor : Nat

/-- A crossing: the host, the guest, the node in the host, the container and the two markers in it
    (sec-crossrenderers steps 6 to 10). -/
structure Cr where
  host : Rd
  guest : Rd
  node : Nat
  box : Nat
  start : Nat
  stop : Nat

/-- The state of a run: a node store for each renderer, the next new node, the current renderer, the log,
    the number of calls of `embed` and `host`, the crossings created so far and the if blocks to show. -/
structure World where
  st : Rd → S
  next : Nat
  cur : Rd
  log : List Ev
  calls : Nat
  reg : List Cr
  pend : List Pend

/-- The stores `old` with the store of the renderer `c` replaced by `s`, whose records are read from the table `t`
    where it has them. -/
def look (t : Array (Option (Rec Nat Unit))) (c : Rd) (s : S) (old : Rd → S) : Rd → S := fun q n =>
  if q = c then (match t[n]? with
    | some v => v
    | none => s n)
  else old q n

/-- An operation of the current renderer: it changes the store of this renderer only (`on_st`). The records of the
    store are computed once and kept in a table, so that a long run does not compute them again for every read. -/
def World.on (w : World) (f : S → S) : World :=
  let s := f (w.st w.cur)
  let t := Array.ofFn (n := w.next + 1) fun i => s i.val
  { w with st := look t w.cur s w.st }

theorem look_eq (k : Nat) (c : Rd) (s : S) (old : Rd → S) :
    look (Array.ofFn (n := k) fun i => s i.val) c s old = fun q => if q = c then s else old q := by
  funext q n
  unfold look
  by_cases h : q = c
  · simp only [h, ite_true]
    by_cases hn : n < k
    · simp [hn]
    · simp [hn]
  · simp only [h, ite_false]

theorem on_st (w : World) (f : S → S) : (w.on f).st = fun q => if q = w.cur then f (w.st w.cur) else w.st q :=
  look_eq _ _ _ _

/-- Create a node with the current renderer; it is the node `w.next`. -/
def World.new (w : World) (k : NewKind) : World := { w.on (·.alloc w.next k.kind) with next := w.next + 1 }

/-- `getParent` of the current renderer. -/
def World.parent (w : World) (a : Nat) : Nat := ((w.st w.cur a).bind (·.parent)).getD 0

/-- The children of a node of the current renderer. -/
def World.kids (w : World) (p : Nat) : List Nat := ((w.st w.cur p).map (·.children)).getD []

/-- Insert the node `c` before `a` with the current renderer. -/
def World.before (w : World) (a c : Nat) : World := w.on (·.insert (w.parent a) c (some a))

/-- Create a node and insert it before `a`. -/
def World.add (w : World) (k : NewKind) (a : Nat) : World := (w.new k).before a w.next

/-- Insert the node `c` at the end of `p`. -/
def World.app (w : World) (p c : Nat) : World := w.on (·.insert p c none)

/-- `insert` of the fragment `f` before `a` with the current renderer: its children are inserted one after the other
    (`Store.insertX`, `flush_st`). -/
def World.flush (w : World) (f a : Nat) : World :=
  let p := w.parent a
  (w.kids f).foldl (fun w c => w.on (·.insert p c (some a))) w

/-- The marker of a block, a component or a render tag. -/
def cm : NewKind := .comment ""

/-! ## The machine -/

/-- What is rendered before an anchor: the nodes of a fragment in their scope; one node; a fragment, which
    declares its snippets; a fragment `k` times; the content of a component or a snippet that belongs to the
    renderer `g`; and a value: by a render tag of a component of a renderer, with optional chaining or not,
    or by other means (`none`, for the `failed` snippet). -/
inductive Goal where
  | nodes (env : Env) (ts : List Tm)
  | node (env : Env) (t : Tm)
  | frag (env : Env) (ts : List Tm)
  | reps (env : Env) (k : Nat) (ts : List Tm)
  | content (who : Who) (g : Rd) (env : Env) (ts : List Tm)
  | value (tag : Option (Rd × Bool)) (v : Val)

/-- The result of a run: the world, also when it throws, and the error. -/
abbrev Res := World × Option Err

/-- Continue when nothing was thrown. -/
def Res.seq (r : Res) (f : World → Res) : Res := match r.2 with
  | none => f r.1
  | some _ => r

/-- Whether a render tag is in a custom renderer component. -/
def foreign : Option (Rd × Bool) → Bool
  | some (.custom _ _ _, _) => true
  | _ => false

/-- The call of `embed` of the guest (sec-crossrenderers step 3). -/
def embedCall (w : World) (g : Rd) (a : Nat) : Call where
  method := .embed
  this := g
  args := [("host", .rd w.cur), ("parent", .node (some (w.parent a))), ("anchor", .node (some a))]
  nth := w.calls
  around := w.kids (w.parent a)

/-- The call of `host` of the host (sec-crossrenderers step 4). -/
def hostCall (w : World) (g : Rd) (a : Nat) : Call where
  method := .host
  this := w.cur
  args := [("guest", .rd g), ("parent", .node (some (w.parent a))), ("anchor", .node (some a))]
  nth := w.calls
  around := w.kids (w.parent a)

/-- **CrossRenderers** (sec-crossrenderers) with the call `c`: steps 3 to 15 without the delegation root and
    the teardown. The node of the connection, or a marker of the host, is inserted before the anchor `a`;
    two markers of the guest are appended to the container; `go` renders the content before the second one,
    while the guest is current; the host is current again afterwards, also when `go` throws. When the
    renderer throws, nothing is inserted. -/
def cross (P : Prog) (go : Nat → World → Res) (who : Who) (g : Rd) (c : Call) (a : Nat) (w : World) : Res :=
  let w0 := { w with log := w.log ++ [.connect c], calls := w.calls + 1 }
  match P.conn c with
  | .error e => (w0, some (.user e))
  | .ok k =>
    let w1 := w0.add (k.node.getD (markerKind w.cur)) a
    let b := w1.next
    let w2 := ((({ w1 with cur := g } : World).new k.box).new (markerKind g)).app b (b + 1)
    let w3 := (w2.new (markerKind g)).app b (b + 2)
    let r := go (b + 2) { w3 with log := w3.log ++ [.enter who g], reg := w3.reg ++ [⟨w.cur, g, w.next, b, b + 1, b + 2⟩] }
    ({ r.1 with cur := w.cur }, r.2)

/-- The nodes between `s` and `m` in a list. -/
def between (s m : Nat) (ks : List Nat) : List Nat :=
  (((ks.dropWhile (· != s)).drop 1).takeWhile (· != m))

/-- Remove the nodes `X` with the current renderer. -/
def World.drop (w : World) (X : List Nat) : World := X.foldl (fun w x => w.on (·.remove x)) w

/-- Remove the content of a boundary: its nodes and its if blocks. -/
def World.cut (w : World) (h : H) : World :=
  let w := { w with cur := h.rd, pend := w.pend.filter fun q => !(q.hs.any (·.m == h.m)) }
  w.drop (between h.s h.m (w.kids (w.parent h.m)))

/-- A boundary takes the exception `e` (svelte-boundary.remove-content, svelte-boundary.onerror): its content is
    removed, and `onerror` is called. -/
def World.take (w : World) (h : H) (e : Err) : World := { w.cut h with log := (w.cut h).log ++ onEv h.on e }

/-- What a boundary does with an exception (sec-svelte-boundary): when it is able to handle one, its content is
    removed, `onerror` is called and the `failed` snippet, if there is one, is rendered in place of the content,
    with the renderer of the boundary; otherwise it changes nothing and the exception goes to the next boundary
    (svelte-boundary.no-handler, svelte-boundary.no-handler-update). -/
def recover (go : Goal → Nat → World → Res) (h : H) (e : Err) (w : World) : Res :=
  if able h.on h.failed then go (.value none h.failed) h.m (w.take h e) else (w, some e)

/-- **Rendering before the anchor `a`** (sec-instantiatefragment, sec-custom-renderer-component-instantiation).
    The first argument bounds the depth; `hs` are the boundaries around the position. -/
def run (P : Prog) : Nat → List H → Goal → Nat → World → Res
  | 0, _, _, _, w => (w, some (.model "recursion bound exhausted"))
  | _ + 1, _, .nodes _ [], _, w => (w, none)
  | n + 1, hs, .nodes env (t :: ts), a, w =>
    Res.seq (run P n hs (.node env t) a w) (run P n hs (.nodes env ts) a)
  | _ + 1, _, .reps _ 0 _, _, w => (w, none)
  | n + 1, hs, .reps env (k + 1) ts, a, w =>
    Res.seq (run P n hs (.frag env ts) a w) (run P n hs (.reps env k ts) a)
  | n + 1, hs, .frag env ts, a, w =>
    if P.buf then
      let f := w.next
      let w1 := ((w.new .fragment).new cm).app f (f + 1)
      Res.seq (run P n hs (.nodes (scope env ts) ts) (f + 1) w1) fun w2 =>
        ((w2.on (·.remove (f + 1))).flush f a, none)
    else run P n hs (.nodes (scope env ts) ts) a w
  | n + 1, hs, .node env t, a, w =>
    let m := w.next
    let w1 := w.add cm a
    match t with
    | .text s => (w.add (.text s) a, none)
    | .elem name kids =>
      let w1 := ((w.new (.element name)).new cm).app m (m + 1)
      Res.seq (run P n hs (.nodes (scope env kids) kids) (m + 1) w1) fun w2 => (w2.before a m, none)
    | .comp c props kids => match P.comp c with
      | none => (w, some (.model "unknown component"))
      | some C => run P n hs (.content (.comp c) C.rd ⟨c, C.rd, propVals env props kids⟩ C.body) m w1
    | .snippet _ _ => (w, none)
    | .render e opt => run P n hs (.value (some (env.rd, opt)) (eval env e)) m w1
    | .when_ id now kids =>
      if now then run P n hs (.frag env kids) m w1
      else ({ w1 with pend := w1.pend ++ [⟨id, w.cur, hs, env, kids, m⟩] }, none)
    | .each k kids => run P n hs (.reps env k kids) m w1
    | .key kids => run P n hs (.frag env kids) m w1
    | .boundary f on kids =>
      let w2 := w1.add cm a
      let h : H := ⟨w.cur, m, m + 1, eval env f, on⟩
      let r := run P n (h :: hs) (.frag env kids) (m + 1) w2
      match r.2 with
      | none => r
      | some e => if e.isModel then r else recover (run P n hs) h e r.1
    | .oops msg => (w, some (.user msg))
  | n + 1, hs, .content who g env ts, a, w =>
    match place w.cur g with
    | .inPlace => run P n hs (.frag env ts) a { w with log := w.log ++ [.enter who g] }
    | .cannotCross => (w, some (.code "renderer_cannot_cross"))
    | .embed => cross P (run P n hs (.frag env ts)) who g (embedCall w g a) a w
    | .host => cross P (run P n hs (.frag env ts)) who g (hostCall w g a) a w
  | n + 1, hs, .value tag v, a, w => match v with
    | .nul => match tag with
      | some (_, false) => (w, some (.user "TypeError"))
      | _ => (w, none)
    | .snip d name rd vars body => run P n hs (.content (.snip d name) rd ⟨d, rd, vars⟩ body) a w
    | .fn => if foreign tag then (w, some (.code "snippet_renderer_mismatch")) else (w, none)
    | .other b =>
      if foreign tag then (w, some (.code "snippet_renderer_mismatch"))
      else if b then (w, some (.user "TypeError")) else (w, none)
    | .raw t x =>
      if foreign tag then (w, some (.code "snippet_renderer_mismatch"))
      else if w.cur = .dom then
        (((((w.new (.element t)).new (.text x)).app w.next (w.next + 1)).before a w.next), none)
      else (w, some (.code "invalid_snippet_in_custom_renderer"))

/-! ## Mounts and updates -/

/-- **`mount`** of the component `c` with the renderer `r` (the DOM without the `renderer` option) at the end
    of `target` (sec-custom-renderer-mount), before a marker. When it throws, the nodes that it inserted into the
    target and its if blocks are removed (api.mount.throw). The renderer that was current is current again
    afterwards. -/
def mount (P : Prog) (n : Nat) (r : Rd) (c : String) (props : List (String × Val)) (target : Nat) (w : World) : Res :=
  match P.comp c with
  | none => (w, some (.model "unknown component"))
  | some C =>
    let w1 := (({ w with cur := r } : World).new cm).app target w.next
    let res := run P n [] (.content (.comp c) C.rd ⟨c, C.rd, props⟩ C.body) w.next w1
    match res.2 with
    | none => ({ res.1 with cur := w.cur }, none)
    | some e =>
      let w2 := { res.1 with cur := r, pend := w.pend }
      let X := ((w2.kids target).drop (({ w with cur := r } : World).kids target).length).takeWhile (· != w.next)
      ({ w2.drop X with cur := w.cur }, some e)

/-- Whether `a` is at a place in a tree of the current renderer: a child of its parent, with nodes that
    exist. -/
def World.placed (w : World) (a : Nat) : Bool :=
  let p := w.parent a
  decide ((w.st w.cur a).bind (·.parent) = some p ∧ a ∈ w.kids p ∧ p ≠ a ∧ p < w.next ∧ a < w.next ∧
    ∀ x ∈ (w.kids p).takeWhile (· != a), x < w.next)

/-- Whether the markers of a boundary are in a tree of its renderer, with its content between them. -/
def World.bounded (w : World) (h : H) : Bool :=
  let w := { w with cur := h.rd }
  let p := w.parent h.m
  let pre := (w.kids p).takeWhile (· != h.s)
  let X := between h.s h.m (w.kids p)
  let post := (((w.kids p).dropWhile (· != h.m)).drop 1)
  decide ((w.st w.cur h.m).bind (·.parent) = some p ∧ w.kids p = pre ++ h.s :: (X ++ h.m :: post) ∧ p ≠ h.m ∧
    p < w.next ∧ h.m < w.next ∧ h.s < w.next ∧ h.s ≠ h.m ∧ h.s ∉ pre ∧ h.m ∉ X ∧ X.Nodup ∧ (∀ x ∈ pre, x < w.next ∧ x ≠ h.m) ∧
    ∀ x ∈ X, x ≠ p ∧ x ∉ pre ∧ x ≠ h.s ∧ (w.st w.cur x).bind (·.parent) = some p)

/-- An exception of an update goes to the boundaries around the position, the nearest first
    (sec-svelte-boundary). -/
def handle (P : Prog) (n : Nat) : List H → Err → World → Res
  | [], e, w => (w, some e)
  | h :: hs, e, w =>
    if e.isModel then (w, some e)
    else if w.bounded h then
      let r := recover (run P n hs) h e w
      match r.2 with
      | none => r
      | some e' => handle P n hs e' r.1
    else (w, some (.model "the boundary is not in the tree"))

/-- **An update** that makes the condition of the if block `id` true: its content is rendered before its
    marker, with the renderer that is current in the block. -/
def show_ (P : Prog) (n : Nat) (id : String) (w : World) : Res :=
  match w.pend.find? (·.id == id) with
  | none => (w, some (.model "no such block"))
  | some q =>
    let w1 := { w with cur := q.rd, pend := w.pend.filter (·.id != id) }
    if w1.placed q.anchor then
      let r := run P n q.hs (.frag q.env q.kids) q.anchor w1
      let r := match r.2 with
        | none => r
        | some e => handle P n q.hs e r.1
      ({ r.1 with cur := w.cur }, r.2)
    else (w, some (.model "the block is not in the tree"))

end SvelteElements.Pkg22CustomRenderers06
