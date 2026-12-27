/-
  Annex D.7 (SvelteSSR), package 16-special-elements-14: boundaries in server rendering
  (sec-svelte-boundary-server, sec-rendercomponent, sec-async-server).

  A template (`T`) has text, expression tags and `{#if}` blocks whose expression may be awaited, elements,
  `svelte:head` and `title`, components with an instance script, and boundaries with the properties
  `onerror`, `failed` and `pending`, each given by an attribute with any value or by a snippet.

  A render has two parts, as in sec-rendercomponent:

  * `create` runs the template from top to bottom. An exception ends it, unless a boundary handles it. What
    it makes is a `Piece`: HTML that is there, and work that waits for a promise;
  * `collect` waits for that work in document order. An exception (`Out.threw`) goes to the boundaries that
    are still around it (`Piece.guard`).

  So an exception of the content of a boundary comes in one of two phases, which step 4 of the algorithm of
  sec-svelte-boundary-server distinguishes. `render` runs both parts and composes the head and the body.

  JavaScript enters as arbitrary functions (`Host`). The theorems are in
  `Pkg16SpecialElements14Server.lean`; hydration is in `Pkg16SpecialElements14Client.lean`.

  Reused: DOM nodes (`DNode`), `Mode` (sec-rendercomponent).
-/
import SvelteSSR.FullApi

namespace SvelteSSR.Pkg16SpecialElements14

open SvelteSSR (DNode Str)
open SvelteSSR.Api (Mode)

set_option linter.unusedSectionVars false

/-! ## JavaScript -/

/-- How a promise or another thenable settles: never, or with a completion. -/
inductive Settle (V : Type) where
  | never
  | done (r : Except V V)

/-- What `await` and the test `instanceof Promise` see of a value (sec-svelte-boundary-server step 4): no thenable,
    a Promise, or another thenable. -/
inductive Thn (V : Type) where
  | none
  | promise (s : Settle V)
  | other (s : Settle V)

/-- What JavaScript and the implementation provide. `X` are the expressions of the program: `eval` gives what
    the code that an expression runs logs, and its completion, in an environment. `text` is StringifyTextValue.
    `snip?` says which snippet of the program a function value is; `notFn v` is the TypeError of a call of a value
    that is no function; `err code` is a runtime error of Svelte. `noop` is the function that does nothing that a `failed`
    snippet receives on the server, and `reset n` is the reset function number `n` of the client; `call` is a call of `onerror` with two arguments, if the value is a function: what it logs, and the exception that it throws, if any. `marker v` is the data of the
    comment that opens a `failed` snippet shown with `v`, which serializes `v`; when `v` cannot be serialized, what
    happens is implementation-defined (Annex E, sec-annex-e-special-elements-list), here an exception that this
    function chooses. `parse` is what hydration reads from such a comment, if it is one. -/
structure Host (X V : Type) where
  undef : V
  nullish : V → Bool
  truthy : V → Bool
  eval : X → (Nat → V) → List String × Except V V
  text : V → Except V String
  thn : V → Thn V
  snip? : V → Option Nat
  notFn : V → V
  err : String → V
  noop : V
  reset : Nat → V
  call : V → Option (V → V → List String × Option V)
  marker : V → Except V Str
  parse : Str → Option V

/-- What user code does that can be observed: what it logs, the calls of `transformError` with their argument, and
    the calls of `onerror`, with the function, its first argument, and the number of the reset function that is its second. -/
inductive Ev (V : Type) where
  | say (s : String)
  | transform (e : V)
  | onerror (f v : V) (r : Nat)
deriving DecidableEq

/-! ## Templates -/

/-- How a boundary gets `failed` or `pending` (sec-svelte-boundary-static-semantics): not at all, by an attribute, or by a
    direct child snippet, which is a number in the table of snippets of the boundary. A snippet wins over an attribute
    (svelte-boundary.snippet-wins), so there is one source. -/
inductive Source (X : Type) where
  | none
  | attr (x : X)
  | own (i : Nat)

/-- The properties of a boundary, and the names of the two parameters of its `failed` snippets. -/
structure Props (X : Type) where
  onerror : Option X := Option.none
  failed : Source X := .none
  pending : Source X := .none
  x : Nat := 0
  r : Nat := 1

/-- What contains content and adds to it: an element, `svelte:head`, or a `title` element. -/
inductive Box where
  | el (tag : Str)
  | head
  | title

/-- A template. `expr aw x` is `{x}` or `{await x}`; `ifb aw x c a` is `{#if x}c{:else}a{/if}`, with `await x` when `aw`. `comp ss t` is a component
    with the instance script `ss` (`let n = x;` for each pair) and the template `t`. In `bnd b snips cs`, `snips` are
    the snippets that the properties of the boundary can be (its own and those that its attributes name), and `cs` is its content.
    The names of all parameters and variables of a program are different, so the environment of a snippet can be the
    one at the boundary. -/
inductive T (X : Type) where
  | nil
  | seq (a b : T X)
  | text (s : Str)
  | expr (aw : Bool) (x : X)
  | ifb (aw : Bool) (x : X) (c a : T X)
  | box (w : Box) (cs : T X)
  | comp (ss : List (Nat × X)) (t : T X)
  | bnd (b : Props X) (snips : Nat → T X) (cs : T X)

/-! ## HTML -/

/-- What a piece of content adds to the output (sec-ssr-construct-output): nodes of the body, nodes of the head, and the
    contents of `title` elements. -/
structure Html where
  body : List (DNode Unit) := []
  head : List (DNode Unit) := []
  titles : List (List (DNode Unit)) := []

/-- Two pieces of output, one after the other (async.ssr.order). -/
def Html.app (a b : Html) : Html := ⟨a.body ++ b.body, a.head ++ b.head, a.titles ++ b.titles⟩

/-- The output of an element, a `svelte:head` or a `title` with the content `h` (svelte-head.server, svelte-head.title.server). -/
def Box.apply : Box → Html → Html
  | .el t, h => { h with body := [.element .html t [] [] h.body] }
  | .head, h => { h with body := [], head := h.head ++ h.body }
  | .title, h => { h with body := [], titles := h.titles ++ [h.body] }

/-- The data of the hydration markers of this model (sec-hydration-markers; implementation-defined): the content of a
    boundary or a block, its other branch or a `pending` snippet, and the end. -/
def mC : Str := ['[']
/-- The marker of a `pending` snippet or of an else branch. -/
def mP : Str := ['[', '!']
/-- The marker of the end. -/
def mE : Str := [']']

/-- Output between hydration markers. -/
def Html.mark (o : Str) (h : Html) : Html := { h with body := .comment o :: h.body ++ [.comment mE] }

/-! ## Pieces of content -/

/-- Content that `create` has made: HTML; two pieces in document order; a piece in an element, `svelte:head` or `title`, or between markers; code that
    ran after a wait (`act`), which may have failed (`fail`); work that waits for a promise and goes on with its
    value; and the content of a boundary that can handle an exception. -/
inductive Piece (V : Type) where
  | done (h : Html)
  | join (a b : Piece V)
  | box (w : Box) (a : Piece V)
  | mark (o : Str) (a : Piece V)
  | act (l : List (Ev V)) (a : Piece V)
  | fail (e : V)
  | wait (s : Settle V) (k : V → Piece V)
  | guard (a : Piece V) (h : V → Piece V)

variable {X V : Type}

/-- What `create` gives: what happened, and the piece or the exception. -/
abbrev Made (V : Type) := List (Ev V) × Except V (Piece V)

/-- What runs after a wait: an exception is then one of the piece. -/
def Made.late (m : Made V) : Piece V :=
  match m with
  | (l, .ok p) => .act l p
  | (l, .error e) => .act l (.fail e)

/-- The piece in something. -/
def Made.map (f : Piece V → Piece V) (m : Made V) : Made V :=
  match m with
  | (l, .ok p) => (l, .ok (f p))
  | (l, .error e) => (l, .error e)

/-- First what is logged, then the rest. -/
def Made.after (l : List (Ev V)) (m : Made V) : Made V := (l ++ m.1, m.2)

/-- The value of a property of a boundary (sec-svelte-boundary-static-semantics): it has none (also when the value is falsy),
    it is a snippet, or it is a truthy value that is no snippet. -/
inductive PVal (V : Type) where
  | absent
  | snip (i : Nat)
  | junk (v : V)

/-- The property that a value gives (svelte-boundary.server.pending-nullish: undefined and null give none). -/
def Host.prop (H : Host X V) (v : V) : PVal V :=
  if H.nullish v || !H.truthy v then .absent
  else match H.snip? v with
    | some i => .snip i
    | none => .junk v

/-- The events of what user code logs. -/
def says (l : List String) : List (Ev V) := l.map .say

/-- The evaluation of a property. -/
def Host.source (H : Host X V) (ρ : Nat → V) : Source X → List (Ev V) × Except V (PVal V)
  | .none => ([], .ok .absent)
  | .own i => ([], .ok (.snip i))
  | .attr x => (says (H.eval x ρ).1, (H.eval x ρ).2.map H.prop)

/-- `x` is bound to `v`. -/
def upd (ρ : Nat → V) (x : Nat) (v : V) : Nat → V := fun y => if y = x then v else ρ y

/-- The instance script of a component: what it logs, and the environment after it or its exception. -/
def script (H : Host X V) : List (Nat × X) → (Nat → V) → List (Ev V) × Except V (Nat → V)
  | [], ρ => ([], .ok ρ)
  | (n, x) :: ss, ρ => match H.eval x ρ with
    | (l, .ok v) => (says l ++ (script H ss (upd ρ n v)).1, (script H ss (upd ρ n v)).2)
    | (l, .error e) => (says l, .error e)

/-- Work that depends on a value that is awaited: `v` as `await v` gives it. -/
def Host.await (H : Host X V) (v : V) (k : V → Piece V) : Piece V :=
  match H.thn v with
  | .none => k v
  | .promise s => .wait s k
  | .other s => .wait s k

/-- Content that depends on an expression. With `await`, reading the result synchronously throws `await_invalid` at this point
    (async.ssr.sync-invalid), and awaiting it goes on when the value is there. -/
def Host.node (H : Host X V) (m : Mode) (aw : Bool) (x : X) (ρ : Nat → V) (k : V → Made V) : Made V :=
  match aw, m, H.eval x ρ with
  | false, _, (l, .ok v) => (k v).after (says l)
  | false, _, (l, .error e) => (says l, .error e)
  | true, .sync, (l, _) => (says l, .error (H.err "await_invalid"))
  | true, .async, (l, .ok v) => (says l, .ok (H.await v fun u => (k u).late))
  | true, .async, (l, .error e) => (says l, .ok (.fail e))

/-- The text of a value (sec-expression-tag). -/
def Host.textOf (H : Host X V) (v : V) : Made V :=
  match H.text v with
  | .ok t => ([], .ok (.done { body := if t = "" then [] else [.text t.toList] }))
  | .error e => ([], .error e)

/-- `transformError`, the option of `render` (sec-render-options). -/
abbrev Transform (V : Type) := Option (V → Except V V)

/-- Step 5 (sec-svelte-boundary-server): the `failed` snippet with the value `v`, between markers. -/
def showFailed (H : Host X V) (snip : Nat → V → Made V) (fv : PVal V) (v : V) : Made V :=
  match H.marker v, fv with
  | .error e, _ => ([], .error e)
  | .ok o, .snip i => (snip i v).map (.mark o)
  | .ok _, .junk f => ([], .error (H.notFn f))
  | .ok _, .absent => ([], .error (H.notFn H.undef))

/-- A boundary with the value `fv` of `failed` whose content is `c` (sec-svelte-boundary-server). Without a `failed` property or without
    `transformError` (step 1) it handles nothing. An exception that `create` throws is handled at once: `transformError` is
    called (step 2), the content is discarded (step 3), a Promise is an `await_invalid` error or is awaited, another thenable is a value (step 4),
    and the snippet is rendered (step 5). Later exceptions are those of asynchronous content, and any thenable is
    awaited for them. -/
def handled (H : Host X V) (m : Mode) (tf : Transform V) (snip : Nat → V → Made V) (fv : PVal V) (c : Made V) : Made V :=
  match fv, tf with
  | .absent, _ => c
  | _, none => c
  | fv, some f =>
    match c with
    | (l, .ok p) => (l, .ok (.guard p fun e => .act [.transform e] (match f e with
        | .error e' => .fail e'
        | .ok v => H.await v fun u => (showFailed H snip fv u).late)))
    | (l, .error e) => Made.after (l ++ [.transform e]) (match f e with
        | .error e' => ([], .error e')
        | .ok v => match H.thn v, m with
          | .promise _, .sync => ([], .error (H.err "await_invalid"))
          | .promise s, .async => ([], .ok (.wait s fun u => (showFailed H snip fv u).late))
          | _, _ => showFailed H snip fv v)

/-- What is inside a boundary (svelte-boundary.server.content, svelte-boundary.server.pending): the `pending` snippet, if it has one, and
    otherwise its content. The content is not evaluated in the first case. -/
def inside (H : Host X V) (snip : Nat → Made V) (pv : PVal V) (cs : Made V) : Made V :=
  match pv with
  | .absent => cs.map (.mark mC)
  | .snip i => (snip i).map (.mark mP)
  | .junk v => ([], .error (H.notFn v))

/-- The environment of a `failed` snippet (sec-svelte-boundary-server step 5). -/
def params (b : Props X) (ρ : Nat → V) (v r : V) : Nat → V := upd (upd ρ b.x v) b.r r

/-- The first part of a render: the template runs from top to bottom (sec-ssr-construct-output). -/
def create (H : Host X V) (m : Mode) (tf : Transform V) : T X → (Nat → V) → Made V
  | .nil, _ => ([], .ok (.done {}))
  | .seq a b, ρ => match create H m tf a ρ with
    | (l, .ok p) => Made.after l ((create H m tf b ρ).map (.join p))
    | (l, .error e) => (l, .error e)
  | .text s, _ => ([], .ok (.done { body := [.text s] }))
  | .expr aw x, ρ => H.node m aw x ρ H.textOf
  | .ifb aw x c a, ρ => H.node m aw x ρ fun v =>
      if H.truthy v then (create H m tf c ρ).map (.mark mC) else (create H m tf a ρ).map (.mark mP)
  | .box w cs, ρ => (create H m tf cs ρ).map (.box w)
  | .comp ss t, ρ => match script H ss ρ with
    | (l, .ok ρ') => Made.after l (create H m tf t ρ')
    | (l, .error e) => (l, .error e)
  | .bnd b snips cs, ρ => match H.source ρ b.failed with
    | (l, .error e) => (l, .error e)
    | (l, .ok fv) => Made.after l (handled H m tf (fun i v => create H m tf (snips i) (params b ρ v H.noop)) fv
        (match H.source ρ b.pending with
          | (l', .error e) => (l', .error e)
          | (l', .ok pv) => Made.after l' (inside H (fun i => create H m tf (snips i) ρ) pv (create H m tf cs ρ))))

/-! ## The end of a render -/

/-- How a render or a piece of it ends: with HTML, with an exception, or never. -/
inductive Out (V : Type) where
  | ok (h : Html)
  | threw (e : V)
  | never

/-- The rest after a piece that has ended well. -/
def Out.andThen (o : Out V) (f : Html → Out V) : Out V :=
  match o with
  | .ok h => f h
  | .threw e => .threw e
  | .never => .never

/-- The same with what happened. -/
def thenC (a : List (Ev V) × Out V) (f : Html → List (Ev V) × Out V) : List (Ev V) × Out V :=
  match a with
  | (l, .ok h) => (l ++ (f h).1, (f h).2)
  | (l, .threw e) => (l, .threw e)
  | (l, .never) => (l, .never)

/-- The second part of a render: it waits for the work in document order (sec-rendercomponent step 6). The log has the
    events of the work that decides how the render ends, in document order; which other work has run by then depends on
    the order in which promises settle. -/
def collect : Piece V → List (Ev V) × Out V
  | .done h => ([], .ok h)
  | .join a b => thenC (collect a) fun h => thenC (collect b) fun h' => ([], .ok (h.app h'))
  | .box w a => thenC (collect a) fun h => ([], .ok (w.apply h))
  | .mark o a => thenC (collect a) fun h => ([], .ok (h.mark o))
  | .act l a => (l ++ (collect a).1, (collect a).2)
  | .fail e => ([], .threw e)
  | .wait .never _ => ([], .never)
  | .wait (.done (.ok v)) k => collect (k v)
  | .wait (.done (.error e)) _ => ([], .threw e)
  | .guard a h => match collect a with
    | (l, .threw e) => (l ++ (collect (h e)).1, (collect (h e)).2)
    | r => r

/-- The result of a render (sec-rendercomponent steps 12 to 14): the nodes of the body and of the head, in which the last title
    comes after the rest. -/
inductive Result (V : Type) where
  | done (head body : List (DNode Unit))
  | threw (e : V)
  | never

/-- The name of a title element. -/
def titleName : Str := ['t', 'i', 't', 'l', 'e']

/-- The nodes of the head of the output `h` (svelte-head.title.server). -/
def Html.headNodes (h : Html) : List (DNode Unit) :=
  h.head ++ (h.titles.getLast?.map fun t => .element .html titleName [] [] t).toList

/-- The result that an end gives. -/
def Out.result : Out V → Result V
  | .ok h => .done h.headNodes h.body
  | .threw e => .threw e
  | .never => .never

/-- `render` (sec-rendercomponent): reading the result (`sync`) or awaiting it (`async`). -/
def render (H : Host X V) (m : Mode) (tf : Transform V) (t : T X) : List (Ev V) × Result V :=
  match create H m tf t fun _ => H.undef with
  | (l, .ok p) => (l ++ (collect p).1, (collect p).2.result)
  | (l, .error e) => (l, .threw e)

end SvelteSSR.Pkg16SpecialElements14
