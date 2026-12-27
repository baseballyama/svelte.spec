/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: `<svelte:boundary>` on the client: its
  content, its properties, and which boundary takes an exception (sec-svelte-boundary-client).

  * `Tm` is a template as it is written: a boundary has attributes and children, some of which are snippet
    blocks. `lower` resolves the properties of the boundaries and gives a `Cm`
    (sec-svelte-boundary-static-semantics).
  * `mkN` instantiates a template; `stepN` walks over an instance in tree order and performs one phase: the
    template effects, blocks and `$effect.pre` effects of a flush (`render`), its user effects (`effects`),
    a boundary task (`task`), or code that runs outside the rendering process (`code`): an event handler or a
    callback of a timer.
  * An exception (`Exn`) unwinds the walk to the boundary that takes it. An instance is returned next to the
    exception, so the document after an uncaught exception is defined.
  * Deriveds are declared in the scripts of components. They are evaluated lazily and keep their value; an
    exception of their function goes through HandleError with their owner (`evalD`, sec-handleerror). A
    reaction whose dependencies are deriveds is checked before it runs (`dirty`).
  * `settle` is Flush, `run` a mount and the operations after it.
  * `srvN` is server rendering.

  Exceptions, values and the functions of reactions (`Ex`) are arbitrary. See
  spec/93-annex-d-formal/06-render.md for the simplifications.
-/
import SvelteCore

namespace SvelteRender.Pkg16SpecialElements11

/-! ## Templates -/

/-- What a function reads: a source, or a derived in scope, by its distance: 0 is the one declared last. -/
inductive Sig where
  | src (i : Nat)
  | der (n : Nat)
  deriving DecidableEq, Repr

/-- The function of a reaction, or other user code: it reads signals and returns a value or throws. -/
inductive Ex (V X : Type) where
  | ret (v : V)
  | throw (x : X)
  | read (g : Sig) (k : V → Ex V X)

/-- The value of a property of a boundary: undefined or null; another falsy value; a truthy value that is no
    function; or a function: a handler or a snippet, by its name. -/
inductive PV where
  | nullish
  | falsy
  | junk
  | fn (name : String)
  deriving DecidableEq, Repr

/-- ToBoolean. -/
def PV.truthy : PV → Bool
  | .nullish | .falsy => false
  | .junk | .fn _ => true

/-- The values of the sources. -/
abbrev Env (V : Type) := Nat → V

/-- The attributes of a boundary (sec-svelte-boundary-static-semantics): the value of each expression in the
    current state, or none if there is no such attribute. -/
structure Attrs (V : Type) where
  onerror : Option (Env V → PV)
  failed : Option (Env V → PV)
  pending : Option (Env V → PV)

/-- A statement of the script of a component: `$derived`, code that runs once, `$effect.pre`, `$effect`, and a
    callback given to a timer. -/
inductive Decl (V X : Type) where
  | derived (e : Ex V X)
  | run (e : Ex V X)
  | pre (e : Ex V X)
  | effect (e : Ex V X)
  | later (e : Ex V X)

/-- A node of a template as it is written: a text; the parameter of the enclosing failed snippet, as text; an
    expression tag; an expression with an `await` that never settles; a regular element with an optional
    event handler; an `{#if}` block with its else branch; a component with its script and template; a snippet
    block; and a boundary with its attributes, the snippet blocks declared next to it, which its
    attributes can name, and its children. -/
inductive Tm (V X : Type) where
  | lit (s : String)
  | err
  | text (e : Ex V X)
  | wait
  | elem (tag : String) (on : Option (Ex V X)) (cs : List (Tm V X))
  | ife (e : Ex V X) (a b : List (Tm V X))
  | comp (ds : List (Decl V X)) (cs : List (Tm V X))
  | snip (name : String) (cs : List (Tm V X))
  | bnd (as : Attrs V) (outer cs : List (Tm V X))

/-- A template with resolved boundaries: `onerr`, `fuse` and `puse` are the values of the properties
    `onerror`, `failed` and `pending`, `ftbl` and `ptbl` the snippets that the last two can name, and `cs` the
    content. -/
inductive Cm (V X : Type) where
  | lit (s : String)
  | err
  | text (e : Ex V X)
  | wait
  | elem (tag : String) (on : Option (Ex V X)) (cs : List (Cm V X))
  | ife (e : Ex V X) (a b : List (Cm V X))
  | comp (ds : List (Decl V X)) (cs : List (Cm V X))
  | snip (name : String) (cs : List (Cm V X))
  | bnd (onerr fuse : Env V → PV) (ftbl : List (Cm V X)) (puse : Env V → PV) (ptbl : List (Cm V X))
      (cs : List (Cm V X))

section
variable {V X : Type}

/-- Whether a node is a snippet block with this name. -/
def Cm.isSnip (n : String) : Cm V X → Bool
  | .snip m _ => m == n
  | _ => false

/-- The value of a property (sec-svelte-boundary-static-semantics): the snippet block with its name among the
    children, else the attribute, else undefined. -/
def use (n : String) (a : Option (Env V → PV)) (cs : List (Cm V X)) : Env V → PV :=
  if cs.any (Cm.isSnip n) then fun _ => .fn n else a.getD fun _ => .nullish

/-- The snippets that the value of a property can be. -/
def tbl (n : String) (a : Option (Env V → PV)) (outer cs : List (Cm V X)) : List (Cm V X) :=
  if cs.any (Cm.isSnip n) then cs.filter (Cm.isSnip n) else if a.isSome then outer else []

/-- The content of a boundary: its children without the snippet blocks `failed` and `pending`. -/
def content (cs : List (Cm V X)) : List (Cm V X) :=
  cs.filter fun c => !(c.isSnip "failed" || c.isSnip "pending")

mutual
/-- The template with the properties of its boundaries resolved. -/
def lower : Tm V X → Cm V X
  | .lit s => .lit s
  | .err => .err
  | .text e => .text e
  | .wait => .wait
  | .elem t on cs => .elem t on (lowerL cs)
  | .ife e a b => .ife e (lowerL a) (lowerL b)
  | .comp ds cs => .comp ds (lowerL cs)
  | .snip n cs => .snip n (lowerL cs)
  | .bnd as o cs =>
    .bnd (as.onerror.getD fun _ => .nullish)
      (use "failed" as.failed (lowerL cs)) (tbl "failed" as.failed (lowerL o) (lowerL cs))
      (use "pending" as.pending (lowerL cs)) (tbl "pending" as.pending (lowerL o) (lowerL cs))
      (content (lowerL cs))
def lowerL : List (Tm V X) → List (Cm V X)
  | [] => []
  | t :: ts => lower t :: lowerL ts
end

/-- The body of the snippet with this name. -/
def lookup (n : String) : List (Cm V X) → List (Cm V X)
  | [] => []
  | .snip m cs :: ts => if m = n then cs else lookup n ts
  | _ :: ts => lookup n ts

/-! ## Exceptions and boundaries -/

/-- A boundary, as an exception sees it: its number, `onerror` and `failed`. -/
structure B (V : Type) where
  id : Nat
  onerr : Env V → PV
  fuse : Env V → PV

/-- Whether a boundary is able to handle errors in the current state (sec-svelte-boundary-client). -/
def B.able (env : Env V) (b : B V) : Bool := (b.onerr env).truthy || (b.fuse env).truthy

/-- The first boundary of the list, from the innermost one, that is able to handle errors, and the number of
    boundaries around it: the loop of InvokeErrorBoundary (sec-invokeerrorboundary step 2). -/
def firstAble (env : Env V) : List (B V) → Option (B V × Nat)
  | [] => none
  | b :: bs => if b.able env then some (b, bs.length) else firstAble env bs

/-- An exception that unwinds: `up x` goes to the next enclosing boundary that is able to handle errors;
    `to n x` to the boundary with `n` boundaries around it; `out x` to no boundary: it leaves the
    flush, or is reported as an uncaught exception of an event handler or a timer. -/
inductive Exn (X : Type) where
  | up (x : X)
  | to (n : Nat) (x : X)
  | out (x : X)

/-- The JavaScript exception. -/
def Exn.val : Exn X → X
  | .up x | .to _ x | .out x => x

/-- Which function threw: a template expression, the condition of a block, the script of a component, an
    `$effect.pre`, an `$effect`, a derived, or an operation of a boundary task (a call of a value that is no
    function). -/
inductive Kind where
  | text
  | block
  | script
  | pre
  | effect
  | derived
  | task
  deriving DecidableEq, Repr

/-- The events of a run. `ran v`: a script, an effect, a handler or a callback ran to its end with `v`;
    `onerror b f x`: the handler `f` of boundary `b` is called with `x`; these are observable. The others are
    instrumentation: `threw k x bs`: `x` was thrown by a function of kind `k`, and `bs` are the boundaries that
    are asked to handle it, the innermost first; `unhandled x bs`: none of the boundaries `bs` around the
    owner of a derived handles its exception; `took b x`: boundary `b` takes `x`; `pend b`: `b` creates
    its pending snippet. -/
inductive Ev (V X : Type) where
  | ran (v : V)
  | onerror (b : Nat) (f : String) (x : X)
  | threw (k : Kind) (x : X) (bs : List (B V))
  | unhandled (x : X) (bs : List (B V))
  | took (b : Nat) (x : X)
  | pend (b : Nat)

/-- What a function read, with the values; `none` for a read that threw. -/
abbrev Seen (V : Type) := List (Sig × Option V)

/-- The state of a derived that was evaluated: its value, or the exception of its function. -/
structure Memo (V X : Type) where
  val : Except X V
  seen : Seen V

/-- The state of a run next to the instance: the numbers of the next node, boundary, and derived or timer;
    the evaluated deriveds; the boundaries with a queued boundary task; and the events. -/
structure St (V X : Type) where
  nid : Nat
  nb : Nat
  nd : Nat
  memo : Nat → Option (Memo V X)
  tasks : List Nat
  log : List (Ev V X)

/-- The state before a mount. -/
def St.init : St V X := ⟨0, 0, 0, fun _ => none, [], []⟩

/-- Record an event. -/
def St.emit (s : St V X) (e : Ev V X) : St V X := { s with log := s.log ++ [e] }

/-- Store the result of a derived. -/
def St.put (s : St V X) (id : Nat) (m : Memo V X) : St V X :=
  { s with memo := fun i => if i = id then some m else s.memo i }

/-! ## Deriveds and reactions -/

/-- A derived in scope: its number and function, the boundaries around its owner (the effect that was active
    when the script of its component ran), and whether the owner has completed its first run. -/
structure D (V X : Type) where
  id : Nat
  body : Ex V X
  stk : List (B V)
  ran : Bool

/-- Run a function: `rd` reads a signal. The result has the signals read. -/
def runEx (rd : Sig → St V X → St V X × Except (Exn X) V) :
    Ex V X → St V X → St V X × Seen V × Except (Exn X) V
  | .ret v, s => (s, [], .ok v)
  | .throw x, s => (s, [], .error (.up x))
  | .read g k, s =>
    match rd g s with
    | (s, .error e) => (s, [(g, none)], .error e)
    | (s, .ok v) =>
      let r := runEx rd (k v) s
      (r.1, (g, some v) :: r.2.1, r.2.2)

/-- Bring a derived up to date: its value or the exception that it holds, or an exception of the evaluation. -/
abbrev Touch (V X : Type) := Nat → St V X → St V X × Except (Exn X) (Except X V)

/-- Read a signal in a function (sec-get): a derived that holds an exception throws it. -/
def readSig (env : Env V) (t : Touch V X) : Sig → St V X → St V X × Except (Exn X) V
  | .src i, s => (s, .ok (env i))
  | .der n, s =>
    match t n s with
    | (s, .error e) => (s, .error e)
    | (s, .ok (.ok v)) => (s, .ok v)
    | (s, .ok (.error x)) => (s, .error (.up x))

/-- UpdateReaction for a derived (sec-updatereaction) with HandleError (sec-handleerror): when the owner has
    completed its first run, an exception goes to the innermost boundary around the owner that is able to
    handle errors. Without one, and while the owner runs for the first time, the derived holds the
    exception, which is thrown to the code that reads or checks the derived. -/
def evalD (env : Env V) (rd : Sig → St V X → St V X × Except (Exn X) V) (d : D V X) (s : St V X) :
    St V X × Except (Exn X) (Except X V) :=
  match runEx rd d.body s with
  | (s, seen, .ok v) => (s.put d.id ⟨.ok v, seen⟩, .ok (.ok v))
  | (s, seen, .error (.up x)) =>
    if d.ran then
      match firstAble env d.stk with
      | some (_, n) => (s.emit (.threw .derived x d.stk), .error (.to n x))
      | none => ((s.emit (.unhandled x d.stk)).put d.id ⟨.error x, seen⟩, .error (.up x))
    else (s.put d.id ⟨.error x, seen⟩, .error (.up x))
  | (s, _, .error e) => (s, .error e)

/-- What the default value and equality of values are used for: a derived that is not in scope has the default value;
    values are compared as signals compare them. -/
class Vals (V : Type) where
  dflt : V
  eq : DecidableEq V

instance [h : Vals V] : Inhabited V := ⟨h.dflt⟩
instance [h : Vals V] : DecidableEq V := h.eq

/-- Whether a source that was read has another value now. -/
def srcChanged [Vals V] (env : Env V) : Sig × Option V → Bool
  | (.src i, v) => v ≠ some (env i)
  | _ => false

/-- The loop of IsDirty over the dependencies (sec-isdirty): each derived is brought up to date. -/
def chk [Vals V] (t : Touch V X) : Seen V → St V X → St V X × Except (Exn X) Bool
  | [], s => (s, .ok false)
  | (.src _, _) :: r, s => chk t r s
  | (.der n, v) :: r, s =>
    match t n s with
    | (s, .error e) => (s, .error e)
    | (s, .ok (.ok w)) => if v = some w then chk t r s else (s, .ok true)
    | (s, .ok (.error _)) => (s, .ok true)

/-- Whether a reaction must run again (sec-isdirty): it is dirty when a source that it read was written, and is
    checked otherwise. -/
def dirty [Vals V] (env : Env V) (t : Touch V X) (l : Seen V) (s : St V X) : St V X × Except (Exn X) Bool :=
  if l.any (srcChanged env) then (s, .ok true) else chk t l s

/-- Bring the derived at this distance up to date (sec-updatederived). A derived reads those declared before it. -/
def touch [Vals V] (env : Env V) : List (D V X) → Touch V X
  | [], _, s => (s, .ok (.ok default))
  | d :: ds, 0, s =>
    match s.memo d.id with
    | none => evalD env (readSig env (touch env ds)) d s
    | some m =>
      match dirty env (touch env ds) m.seen s with
      | (s, .error e) => (s, .error e)
      | (s, .ok false) => (s, .ok m.val)
      | (s, .ok true) => evalD env (readSig env (touch env ds)) d s
  | _ :: ds, n + 1, s => touch env ds n s

/-- Run user code in a scope. -/
def call [Vals V] (env : Env V) (ds : List (D V X)) (e : Ex V X) (s : St V X) :
    St V X × Seen V × Except (Exn X) V :=
  runEx (readSig env (touch env ds)) e s

/-- Run a function of the rendering process of kind `k` inside the boundaries `S`. -/
def runR [Vals V] (env : Env V) (k : Kind) (ds : List (D V X)) (S : List (B V)) (e : Ex V X) (s : St V X) :
    St V X × Except (Exn X) (V × Seen V) :=
  match call env ds e s with
  | (s, seen, .ok v) => (s, .ok (v, seen))
  | (s, _, .error (.up x)) => (s.emit (.threw k x S), .error (.up x))
  | (s, _, .error e) => (s, .error e)

/-- A visit of a reaction by a flush (sec-traverseeffecttree, sec-runusereffects): it is checked, if it has run
    before, and runs if it is dirty. An exception that is thrown to the check is in no function: no boundary
    around the reaction is asked, and it leaves the flush (svelte-boundary.catch.update-outside-derived). -/
def react [Vals V] (env : Env V) (k : Kind) (ds : List (D V X)) (S : List (B V)) (e : Ex V X) (l : Option (Seen V))
    (s : St V X) : St V X × Except (Exn X) (Option (V × Seen V)) :=
  let go (s : St V X) : St V X × Except (Exn X) (Option (V × Seen V)) :=
    match runR env k ds S e s with
    | (s, .ok r) => (s, .ok (some r))
    | (s, .error e) => (s, .error e)
  match l with
  | none => go s
  | some l =>
    match dirty env (touch env ds) l s with
    | (s, .error (.up x)) => (s, .error (.out x))
    | (s, .error e) => (s, .error e)
    | (s, .ok false) => (s, .ok none)
    | (s, .ok true) => go s

/-! ## Instances -/

/-- A statement of a script that stays: a derived; an effect with what it read; a callback of a timer. -/
inductive Item (V X : Type) where
  | derived (id : Nat) (e : Ex V X)
  | pre (e : Ex V X) (seen : Seen V)
  | effect (e : Ex V X) (seen : Option (Seen V))
  | later (id : Nat) (e : Ex V X)

/-- What a boundary shows: its content; its pending snippet, while the content is not in the document; nothing,
    after it took the exception `x` with the value `f` of `failed` at that time; or its failed snippet. -/
inductive Mode (X : Type) where
  | content
  | pending
  | hold (x : X) (f : PV)
  | failed (x : X)

/-- The instance of a node. Nodes of the document have numbers, their identity. An `{#if}` block keeps its
    condition with what it read, which branch it shows, both branches, and the parameter of the failed
    snippet around it; a boundary has the instances of its content (`main`) and of the pending or the
    failed snippet (`alt`). -/
inductive Inst (V X : Type) where
  | none
  | lit (id : Nat) (s : String)
  | err (id : Nat) (x : X)
  | text (id : Nat) (e : Ex V X) (seen : Seen V) (v : V)
  | wait
  | elem (id : Nat) (tag : String) (on : Option (Ex V X)) (kids : List (Inst V X))
  | ife (e : Ex V X) (seen : Seen V) (c : Bool) (a b : List (Cm V X)) (ev : Option X) (kids : List (Inst V X))
  | comp (its : List (Item V X)) (kids : List (Inst V X))
  | bnd (b : B V) (ftbl : List (Cm V X)) (m : Mode X) (main alt : List (Inst V X))

mutual
/-- Whether content has a pending await expression that holds up the boundary around it: one in a boundary that
    has a pending snippet of its own holds up only that boundary (sec-async-pending). -/
def Inst.waits : Inst V X → Bool
  | .wait => true
  | .elem _ _ _ ks | .ife _ _ _ _ _ _ ks | .comp _ ks => waitsL ks
  | .bnd _ _ .content main _ => waitsL main
  | _ => false
def waitsL : List (Inst V X) → Bool
  | [] => false
  | i :: is => i.waits || waitsL is
end

/-- The configuration: async mode, ToBoolean, and the TypeError of a call of a value that is no function. -/
structure Cfg (V X : Type) where
  async : Bool
  truthy : V → Bool
  typeErr : X

/-- Whether a boundary takes an exception that reaches it from inside, and the state in which it has taken it: its
    boundary task is queued (sec-boundaryhandleerror, sec-boundaryhandleerrornow). `n` is the number of
    boundaries around it. -/
def catches (env : Env V) (b : B V) (n : Nat) : Exn X → Option X
  | .up x => if b.able env then some x else none
  | .to m x => if m = n then some x else none
  | .out _ => none

/-- The state after boundary `b` took `x`. -/
def St.take (s : St V X) (b : B V) (x : X) : St V X :=
  { s with tasks := s.tasks ++ [b.id], log := s.log ++ [.took b.id x] }

variable [Vals V] (cfg : Cfg V X) (env : Env V)

/-- The script of a component (sec-instantiatecomponent): the statements that stay, and the scope of its
    template. The owner of its deriveds has not completed its first run. -/
def mkS (S : List (B V)) : List (Decl V X) → List (D V X) → St V X →
    St V X × Except (Exn X) (List (Item V X) × List (D V X))
  | [], ds, s => (s, .ok ([], ds))
  | .derived e :: r, ds, s =>
    match mkS S r (⟨s.nd, e, S, false⟩ :: ds) { s with nd := s.nd + 1 } with
    | (s', .ok (is, ds)) => (s', .ok (.derived s.nd e :: is, ds))
    | (s', .error e) => (s', .error e)
  | .run e :: r, ds, s =>
    match runR env .script ds S e s with
    | (s, .ok (v, _)) => mkS S r ds (s.emit (.ran v))
    | (s, .error e) => (s, .error e)
  | .pre e :: r, ds, s =>
    match runR env .pre ds S e s with
    | (s, .ok (v, seen)) =>
      match mkS S r ds (s.emit (.ran v)) with
      | (s, .ok (is, ds)) => (s, .ok (.pre e seen :: is, ds))
      | (s, .error e) => (s, .error e)
    | (s, .error e) => (s, .error e)
  | .effect e :: r, ds, s =>
    match mkS S r ds s with
    | (s, .ok (is, ds)) => (s, .ok (.effect e none :: is, ds))
    | (s, .error e) => (s, .error e)
  | .later e :: r, ds, s =>
    match mkS S r ds { s with nd := s.nd + 1 } with
    | (s', .ok (is, ds)) => (s', .ok (.later s.nd e :: is, ds))
    | (s', .error e) => (s', .error e)

/-- What a boundary is after its content was created (sec-createboundarycontent), when `r` is the result of that and
    `p` instantiates the pending snippet: in async mode, content with a pending await expression is not shown and
    the pending snippet is. An exception of the content, or of the pending snippet while it is created, is one
    that the boundary itself is asked to handle (sec-createboundary step 3). -/
def mkB (b : B V) (ftbl : List (Cm V X)) (puse : PV) (n : Nat)
    (r : St V X × Except (Exn X) (List (Inst V X))) (p : St V X → St V X × Except (Exn X) (List (Inst V X))) :
    St V X × Except (Exn X) (Inst V X) :=
  let stop (s : St V X) (e : Exn X) : St V X × Except (Exn X) (Inst V X) :=
    match catches env b n e with
    | some x => (s.take b x, .ok (.bnd b ftbl (.hold x (b.fuse env)) [] []))
    | none => (s, .error e)
  match r with
  | (s, .error e) => stop s e
  | (s, .ok main) =>
    if cfg.async && waitsL main && puse.truthy then
      match p (s.emit (.pend b.id)) with
      | (s, .ok alt) => (s, .ok (.bnd b ftbl .pending main alt))
      | (s, .error e) => stop s e
    else (s, .ok (.bnd b ftbl .content main []))

mutual
/-- Instantiate a node in a scope inside the boundaries `S`; `ev` is the parameter of the failed snippet around it. -/
def mkN : Cm V X → List (D V X) → List (B V) → Option X → St V X → St V X × Except (Exn X) (Inst V X)
  | .lit t, _, _, _, s => ({ s with nid := s.nid + 1 }, .ok (.lit s.nid t))
  | .err, _, _, some x, s => ({ s with nid := s.nid + 1 }, .ok (.err s.nid x))
  | .err, _, _, .none, s => (s, .ok .none)
  | .text e, ds, S, _, s =>
    match runR env .text ds S e s with
    | (s, .ok (v, seen)) => ({ s with nid := s.nid + 1 }, .ok (.text s.nid e seen v))
    | (s, .error e) => (s, .error e)
  | .wait, _, _, _, s => (s, .ok .wait)
  | .elem t on cs, ds, S, ev, s =>
    match mkL cs ds S ev { s with nid := s.nid + 1 } with
    | (s', .ok ks) => (s', .ok (.elem s.nid t on ks))
    | (s', .error e) => (s', .error e)
  | .ife e a b, ds, S, ev, s =>
    match runR env .block ds S e s with
    | (s, .ok (v, seen)) =>
      match (match cfg.truthy v with | true => mkL a ds S ev s | false => mkL b ds S ev s) with
      | (s, .ok ks) => (s, .ok (.ife e seen (cfg.truthy v) a b ev ks))
      | (s, .error e) => (s, .error e)
    | (s, .error e) => (s, .error e)
  | .comp dl cs, ds, S, ev, s =>
    match mkS env S dl ds s with
    | (s, .ok (is, ds)) =>
      match mkL cs ds S ev s with
      | (s, .ok ks) => (s, .ok (.comp is ks))
      | (s, .error e) => (s, .error e)
    | (s, .error e) => (s, .error e)
  | .snip _ _, _, _, _, s => (s, .ok .none)
  | .bnd onerr fuse ftbl puse ptbl cs, ds, S, ev, s =>
    let b : B V := ⟨s.nb, onerr, fuse⟩
    mkB cfg env b ftbl (puse env) S.length (mkL cs ds (b :: S) ev { s with nb := s.nb + 1 }) fun s =>
      match puse env with
      | .fn n => mkT n ptbl ds (b :: S) ev s
      | _ => (s.emit (.threw .task cfg.typeErr (b :: S)), .error (.up cfg.typeErr))
/-- Instantiate the nodes of a fragment in order. -/
def mkL : List (Cm V X) → List (D V X) → List (B V) → Option X → St V X →
    St V X × Except (Exn X) (List (Inst V X))
  | [], _, _, _, s => (s, .ok [])
  | c :: cs, ds, S, ev, s =>
    match mkN c ds S ev s with
    | (s, .ok i) =>
      match mkL cs ds S ev s with
      | (s, .ok is) => (s, .ok (i :: is))
      | (s, .error e) => (s, .error e)
    | (s, .error e) => (s, .error e)
/-- Instantiate the snippet with this name (`lookup`). -/
def mkT (n : String) : List (Cm V X) → List (D V X) → List (B V) → Option X → St V X →
    St V X × Except (Exn X) (List (Inst V X))
  | [], _, _, _, s => (s, .ok [])
  | .snip m cs :: ts, ds, S, ev, s => if m = n then mkL cs ds S ev s else mkT n ts ds S ev s
  | .lit _ :: ts, ds, S, ev, s | .err :: ts, ds, S, ev, s | .text _ :: ts, ds, S, ev, s | .wait :: ts, ds, S, ev, s
  | .elem _ _ _ :: ts, ds, S, ev, s | .ife _ _ _ :: ts, ds, S, ev, s | .comp _ _ :: ts, ds, S, ev, s
  | .bnd _ _ _ _ _ _ :: ts, ds, S, ev, s => mkT n ts ds S ev s
end

/-! ## Walks over an instance -/

/-- Code that runs outside the rendering process: the event handler of an element, or a callback of a timer. -/
inductive Code where
  | node (id : Nat)
  | timer (id : Nat)
  deriving DecidableEq, Repr

/-- What a walk over the instance does: the effects of the traversal of a flush (template effects, blocks and
    `$effect.pre`), its user effects, the boundary task of a boundary, or code outside the rendering process. -/
inductive Phase where
  | render
  | effects
  | task (b : Nat)
  | code (c : Code)
  deriving DecidableEq, Repr

/-- The result of a walk: the instance reached, the state, and the exception that ended the walk, if any. -/
abbrev Walk (V X α : Type) := α × St V X × Option (Exn X)

/-- Run code outside the rendering process if it is the code that this walk runs: an exception that it throws is
    reported, and no boundary is asked (svelte-boundary.not-caught). -/
def codeAt (p : Phase) (c : Code) (e : Ex V X) (ds : List (D V X)) (s : St V X) : St V X × Option (Exn X) :=
  if p = .code c then
    match call env ds e s with
    | (s, _, .ok v) => (s.emit (.ran v), none)
    | (s, _, .error (.up x)) => (s, some (.out x))
    | (s, _, .error e) => (s, some e)
  else (s, none)

/-- The event handler of an element, if this walk runs it. -/
def handlerAt (p : Phase) (id : Nat) (on : Option (Ex V X)) (ds : List (D V X)) (s : St V X) : St V X × Option (Exn X) :=
  match on with
  | some e => codeAt env p (.node id) e ds s
  | none => (s, none)

/-- The scope of the template of a component whose instance is complete. -/
def scopeOf (S : List (B V)) : List (Item V X) → List (D V X) → List (D V X)
  | [], ds => ds
  | .derived id e :: r, ds => scopeOf S r (⟨id, e, S, true⟩ :: ds)
  | _ :: r, ds => scopeOf S r ds

/-- A visit of an effect of a script: its new state, if it ran. -/
def visit (k : Kind) (ds : List (D V X)) (S : List (B V)) (e : Ex V X) (l : Option (Seen V)) (s : St V X) :
    St V X × Except (Exn X) (Option (Seen V)) :=
  match react env k ds S e l s with
  | (s, .ok (some (v, seen))) => (s.emit (.ran v), .ok (some seen))
  | (s, .ok none) => (s, .ok none)
  | (s, .error e) => (s, .error e)

/-- A walk over the statements of a script. -/
def stepS (p : Phase) (S : List (B V)) : List (Item V X) → List (D V X) → St V X → Walk V X (List (Item V X))
  | [], _, s => ([], s, none)
  | .derived id e :: r, ds, s =>
    let q := stepS p S r (⟨id, e, S, true⟩ :: ds) s
    (.derived id e :: q.1, q.2)
  | .pre e seen :: r, ds, s =>
    match (if p = .render then visit env .pre ds S e (some seen) s else (s, .ok none)) with
    | (s, .error x) => (.pre e seen :: r, s, some x)
    | (s, .ok o) =>
      let q := stepS p S r ds s
      (.pre e (o.getD seen) :: q.1, q.2)
  | .effect e seen :: r, ds, s =>
    match (if p = .effects then visit env .effect ds S e seen s else (s, .ok none)) with
    | (s, .error x) => (.effect e seen :: r, s, some x)
    | (s, .ok o) =>
      let q := stepS p S r ds s
      (.effect e (o.or seen) :: q.1, q.2)
  | .later id e :: r, ds, s =>
    match codeAt env p (.timer id) e ds s with
    | (s, some x) => (.later id e :: r, s, some x)
    | (s, none) =>
      let q := stepS p S r ds s
      (.later id e :: q.1, q.2)

/-- The call of `onerror` in the boundary task of `b` (sec-boundaryfail steps 3 and 4), with the current value of the
    property. -/
def callOnerror (b : B V) (x : X) (S : List (B V)) (s : St V X) : St V X × Option (Exn X) :=
  match b.onerr env with
  | .nullish => (s, none)
  | .fn f => (s.emit (.onerror b.id f x), none)
  | _ => (s.emit (.threw .task cfg.typeErr S), some (.up cfg.typeErr))

/-- The boundary task of a boundary that took `x` when `failed` was `f` (sec-boundaryfail): `onerror` is called, and
    the failed snippet is rendered with the exception. Exceptions go to the boundaries `S` around it. -/
def failB (b : B V) (ftbl : List (Cm V X)) (x : X) (f : PV) (main alt : List (Inst V X)) (ds : List (D V X)) (S : List (B V)) (s : St V X) :
    Walk V X (Inst V X) :=
  match callOnerror cfg env b x S s with
  | (s, some e) => (.bnd b ftbl (.hold x f) main alt, s, some e)
  | (s, none) =>
    match f with
    | .nullish | .falsy => (.bnd b ftbl (.hold x f) main alt, s, none)
    | .junk => (.bnd b ftbl (.hold x f) main alt, s.emit (.threw .task cfg.typeErr S), some (.up cfg.typeErr))
    | .fn n =>
      match mkL cfg env (lookup n ftbl) ds S (some x) s with
      | (s, .ok ks) => (.bnd b ftbl (.failed x) [] ks, s, none)
      | (s, .error e) => (.bnd b ftbl (.hold x f) main alt, s, some e)

/-- What a boundary is after a walk over what it shows, with the result `(i, s, e)`: it takes the exception, and what
    it shows is destroyed (sec-boundaryhandleerrornow step 1); or the exception goes on, and what it shows stays. -/
def guardB (b : B V) (ftbl : List (Cm V X)) (n : Nat) (r : Walk V X (Inst V X)) : Walk V X (Inst V X) :=
  match r with
  | (i, s, none) => (i, s, none)
  | (i, s, some e) =>
    match catches env b n e with
    | some x => (.bnd b ftbl (.hold x (b.fuse env)) [] [], s.take b x, none)
    | none => (i, s, some e)

mutual
/-- A walk over the instance of a node in tree order. The effects of a component come after those of its template,
    which are created first. An exception that no boundary takes ends the walk. -/
def stepN (p : Phase) : Inst V X → List (D V X) → List (B V) → St V X → Walk V X (Inst V X)
  | .none, _, _, s => (.none, s, none)
  | .lit id t, _, _, s => (.lit id t, s, none)
  | .err id x, _, _, s => (.err id x, s, none)
  | .wait, _, _, s => (.wait, s, none)
  | .text id e seen v, ds, S, s =>
    if p = .render then
      match react env .text ds S e (some seen) s with
      | (s, .ok (some (v', seen'))) => (.text id e seen' v', s, none)
      | (s, .ok none) => (.text id e seen v, s, none)
      | (s, .error x) => (.text id e seen v, s, some x)
    else (.text id e seen v, s, none)
  | .elem id t on ks, ds, S, s =>
    match handlerAt env p id on ds s with
    | (s, some x) => (.elem id t on ks, s, some x)
    | (s, none) =>
      let r := stepL p ks ds S s
      (.elem id t on r.1, r.2)
  | .ife e seen c a b ev ks, ds, S, s =>
    match (if p = .render then react env .block ds S e (some seen) s else (s, .ok none)) with
    | (s, .error x) => (.ife e seen c a b ev ks, s, some x)
    | (s, .ok none) =>
      let r := stepL p ks ds S s
      (.ife e seen c a b ev r.1, r.2)
    | (s, .ok (some (v, seen'))) =>
      if cfg.truthy v = c then
        let r := stepL p ks ds S s
        (.ife e seen' c a b ev r.1, r.2)
      else
        match mkL cfg env (if cfg.truthy v then a else b) ds S ev s with
        | (s, .ok ks') => (.ife e seen' (cfg.truthy v) a b ev ks', s, none)
        | (s, .error x) => (.ife e seen c a b ev ks, s, some x)
  | .comp its ks, ds, S, s =>
    if p = .effects then
      match stepL p ks (scopeOf S its ds) S s with
      | (ks, s, some x) => (.comp its ks, s, some x)
      | (ks, s, none) =>
        let r := stepS env p S its ds s
        (.comp r.1 ks, r.2)
    else
      match stepS env p S its ds s with
      | (its', s, some x) => (.comp its' ks, s, some x)
      | (its', s, none) =>
        let r := stepL p ks (scopeOf S its ds) S s
        (.comp its' r.1, r.2)
  | .bnd b ftbl m main alt, ds, S, s =>
    match m with
    | .content =>
      let r := stepL p main ds (b :: S) s
      guardB env b ftbl S.length (.bnd b ftbl .content r.1 alt, r.2)
    | .failed x =>
      let r := stepL p alt ds (b :: S) s
      guardB env b ftbl S.length (.bnd b ftbl (.failed x) main r.1, r.2)
    | .pending =>
      match (if p = .effects then (main, s, none) else stepL p main ds (b :: S) s) with
      | (main, s, some e) => guardB env b ftbl S.length (.bnd b ftbl .pending main alt, s, some e)
      | (main, s, none) =>
        let r := stepL p alt ds S s
        (.bnd b ftbl .pending main r.1, r.2)
    | .hold x f =>
      if p = .task b.id then failB cfg env b ftbl x f main alt ds S s
      else (.bnd b ftbl (.hold x f) main alt, s, none)
/-- A walk over a fragment. -/
def stepL (p : Phase) : List (Inst V X) → List (D V X) → List (B V) → St V X → Walk V X (List (Inst V X))
  | [], _, _, s => ([], s, none)
  | i :: is, ds, S, s =>
    match stepN p i ds S s with
    | (i, s, some x) => (i :: is, s, some x)
    | (i, s, none) =>
      let r := stepL p is ds S s
      (i :: r.1, r.2)
end

/-! ## Runs -/

/-- How an operation ends: normally; an exception left `mount`, or the flush; an exception of an event handler
    or of a timer is reported; or the fuel for the rounds of the flush is used up. -/
inductive Out (X : Type) where
  | ok
  | mountThrew (x : X)
  | flushThrew (x : X)
  | reported (x : X)
  | stuck

/-- Flush (sec-flush): the boundary tasks in the order queued, then the effects of the traversal and the user effects
    (sec-processbatch), until nothing is left. The first argument bounds the number of rounds and tasks. -/
def settle : Nat → List (Inst V X) → St V X → List (Inst V X) × St V X × Out X
  | 0, k, s => (k, s, .stuck)
  | n + 1, k, s =>
    match s.tasks with
    | t :: ts =>
      match stepL cfg env (.task t) k [] [] { s with tasks := ts } with
      | (k, s, some e) => (k, s, .flushThrew e.val)
      | (k, s, none) => settle n k s
    | [] =>
      match stepL cfg env .render k [] [] s with
      | (k, s, some e) => (k, s, .flushThrew e.val)
      | (k, s, none) =>
        match stepL cfg env .effects k [] [] s with
        | (k, s, some e) => (k, s, .flushThrew e.val)
        | (k, s, none) => if s.tasks.isEmpty then (k, s, .ok) else settle n k s

/-- A page: the instance, the state, the values of the sources, and the outcome of each operation so far, the last one
    first. -/
structure Page (V X : Type) where
  kids : List (Inst V X)
  st : St V X
  env : Env V
  outs : List (Out X)

/-- An operation on a page: the sources get values and the page is flushed; or code outside the rendering process
    runs, and the page is flushed. -/
inductive Op (V : Type) where
  | set (env : Env V)
  | code (c : Code)

/-- `mount` and the flush after it. After an exception that leaves `mount` the page is empty. -/
def mount (n : Nat) (cs : List (Cm V X)) : Page V X :=
  match mkL cfg env cs [] [] none St.init with
  | (s, .error e) => ⟨[], s, env, [.mountThrew e.val]⟩
  | (s, .ok k) =>
    let r := settle cfg env n k s
    ⟨r.1, r.2.1, env, [r.2.2]⟩

/-- Whether an exception left a flush, or the fuel is used up: the model ends there. -/
def Out.over : Out X → Bool
  | .ok | .reported _ => false
  | _ => true

/-- Whether the run of a page has ended. -/
def Page.over (p : Page V X) : Bool := (p.outs.head?.map Out.over).getD false

/-- An operation. -/
def Page.step (cfg : Cfg V X) (n : Nat) (p : Page V X) (o : Op V) : Page V X :=
  if p.over then p else
  match o with
  | .set env =>
    let r := settle cfg env n p.kids p.st
    ⟨r.1, r.2.1, env, r.2.2 :: p.outs⟩
  | .code c =>
    match stepL cfg p.env (.code c) p.kids [] [] p.st with
    | (k, s, some e) => ⟨k, s, p.env, .reported e.val :: p.outs⟩
    | (k, s, none) =>
      let r := settle cfg p.env n k s
      ⟨r.1, r.2.1, p.env, r.2.2 :: p.outs⟩

/-- A run: a mount and operations. -/
def run (cfg : Cfg V X) (n : Nat) (env : Env V) (cs : List (Cm V X)) (ops : List (Op V)) : Page V X :=
  ops.foldl (Page.step cfg n) (mount cfg env n cs)

/-! ## The document -/

/-- A node of the document: a text, or an element with its content. -/
inductive DN where
  | text (id : Nat) (s : String)
  | elem (id : Nat) (tag : String) (kids : List DN)
  deriving Repr

mutual
/-- The nodes that an instance has in the document. The content of a boundary that shows its pending snippet is not
    in the document (sec-async-pending). -/
def dom (sv : V → String) (sx : X → String) : Inst V X → List DN
  | .none | .wait => []
  | .lit id s => [.text id s]
  | .err id x => [.text id (sx x)]
  | .text id _ _ v => [.text id (sv v)]
  | .elem id t _ ks => [.elem id t (domL sv sx ks)]
  | .ife _ _ _ _ _ _ ks | .comp _ ks => domL sv sx ks
  | .bnd _ _ m main alt =>
    match m with
    | .content => domL sv sx main
    | _ => domL sv sx alt
def domL (sv : V → String) (sx : X → String) : List (Inst V X) → List DN
  | [] => []
  | i :: is => dom sv sx i ++ domL sv sx is
end

/-! ## Server rendering -/

/-- A node of the server output. -/
inductive SN where
  | text (s : String)
  | elem (tag : String) (kids : List SN)
  deriving Repr

/-- Run code on the server: a derived in scope has the value, or the exception, of its function. -/
def srvEx (env : Env V) (ds : List (Except X V)) : Ex V X → Except X V
  | .ret v => .ok v
  | .throw x => .error x
  | .read (.src i) k => srvEx env ds (k (env i))
  | .read (.der n) k =>
    match (ds[n]?).getD (.ok default) with
    | .ok v => srvEx env ds (k v)
    | .error x => .error x

/-- The script of a component on the server: effects do not run. -/
def srvS : List (Decl V X) → List (Except X V) → Except X (List (Except X V))
  | [], ds => .ok ds
  | .derived e :: r, ds => srvS r (srvEx env ds e :: ds)
  | .run e :: r, ds =>
    match srvEx env ds e with
    | .ok _ => srvS r ds
    | .error x => .error x
  | _ :: r, ds => srvS r ds

/-- Call the value of a property as a snippet. -/
def srvCall (f : PV) (body : String → Except X (List SN)) : Except X (List SN) :=
  match f with
  | .fn n => body n
  | _ => .error cfg.typeErr

variable (sv : V → String) (sx : X → String) (tf : Option (X → X))

mutual
/-- Server rendering of a node (sec-svelte-boundary-server); `tf` is the option `transformError`. A boundary with
    a `pending` property that is not nullish renders it. An exception in the content of a boundary whose `failed`
    property is truthy is replaced by the failed snippet if there is a `transformError`. -/
def srvN : Cm V X → List (Except X V) → Option X → Except X (List SN)
  | .lit s, _, _ => .ok [.text s]
  | .err, _, ev => .ok ((ev.map fun x => SN.text (sx x)).toList)
  | .text e, ds, _ =>
    match srvEx env ds e with
    | .ok v => .ok [.text (sv v)]
    | .error x => .error x
  | .wait, _, _ | .snip _ _, _, _ => .ok []
  | .elem t _ cs, ds, ev =>
    match srvL cs ds ev with
    | .ok l => .ok [.elem t l]
    | .error x => .error x
  | .ife e a b, ds, ev =>
    match srvEx env ds e with
    | .ok v => match cfg.truthy v with | true => srvL a ds ev | false => srvL b ds ev
    | .error x => .error x
  | .comp dl cs, ds, ev =>
    match srvS env dl ds with
    | .ok ds => srvL cs ds ev
    | .error x => .error x
  | .bnd _ fuse ftbl puse ptbl cs, ds, ev =>
    match puse env with
    | .nullish =>
      match srvL cs ds ev with
      | .ok l => .ok l
      | .error x =>
        match (fuse env).truthy, tf with
        | true, some f => srvCall cfg (fuse env) fun n => srvT n ftbl ds (some (f x))
        | _, _ => .error x
    | p => srvCall cfg p fun n => srvT n ptbl ds ev
def srvL : List (Cm V X) → List (Except X V) → Option X → Except X (List SN)
  | [], _, _ => .ok []
  | c :: cs, ds, ev =>
    match srvN c ds ev with
    | .ok l =>
      match srvL cs ds ev with
      | .ok r => .ok (l ++ r)
      | .error x => .error x
    | .error x => .error x
/-- Render the snippet with this name (`lookup`). -/
def srvT (n : String) : List (Cm V X) → List (Except X V) → Option X → Except X (List SN)
  | [], _, _ => .ok []
  | .snip m cs :: ts, ds, ev => if m = n then srvL cs ds ev else srvT n ts ds ev
  | .lit _ :: ts, ds, ev | .err :: ts, ds, ev | .text _ :: ts, ds, ev | .wait :: ts, ds, ev
  | .elem _ _ _ :: ts, ds, ev | .ife _ _ _ :: ts, ds, ev | .comp _ _ :: ts, ds, ev
  | .bnd _ _ _ _ _ _ :: ts, ds, ev => srvT n ts ds ev
end

end

end SvelteRender.Pkg16SpecialElements11
