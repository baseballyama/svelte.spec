/-
  Annex D.7 (SvelteSSR), package 08-async-09: what reading and awaiting the result of `render()` do
  with async content, with errors, and with the functions that depend on the runtime
  (sec-async-server-runtime, sec-async-abort-signal-server, sec-fork).

  A template `T` (text, expression tags, elements, `{#if}`, `{#each}`, `{#await}`, components with an
  instance script, boundaries with `pending` and `failed` snippets) is given a meaning `den` once, as a
  process `Proc`: a tree of pieces of content that evaluate, call functions of the program, wait for
  promises, end with HTML nodes or fail. The two ways to use a render result are two ways to run this
  same process:

  * `sync` (reading `body`): from top to bottom, without waiting; when it reaches something for which
    it would have to wait, that is the exception `await_invalid` of the content being rendered. Only the script of a component may wait: it is
    left there (`Proc.bg`);
  * `adv` (awaiting): every piece of content goes on as far as the promises that have settled allow,
    also when the ones before it wait or have failed.

  A name that a script step declares or assigns is bound in the template to the computation of its value
  (`Fut.step`), and content that reads it waits for that computation. Boundaries do not appear in the
  process as such: the content of a boundary with a `pending` snippet is not in it at all, and a boundary
  that can handle an exception (`failed` snippet and `transformError`) is a `Proc.guard`.

  `Pkg08Async09World.lean` runs renders side by side and gives each its abort signal.

  Reused: the DOM nodes and the serialization of the library (`DNode`, `serList`) and RenderComponent
  (`Api.renderComponent`). JavaScript enters through `Host`.
-/
import SvelteSSR.FullApi

namespace SvelteSSR.Pkg08Async09

open SvelteSSR

set_option linter.unusedSectionVars false

/-! ## JavaScript -/

/-- What JavaScript and the implementation provide (sec-annex-d-ssr): `undefined`, the number 0, the
    functions of the program (`op`: a value or an exception), ToBoolean, StringifyTextValue
    (sec-stringifytextvalue), the elements of a collection (sec-eachcollectiontolist), promises and
    their identities, `running`, the promise of the run of an async function (for which `promise?` gives an
    identity), Svelte's runtime errors by code, the abort signals, and which of two exceptions of
    concurrent pieces of content the render ends with (`pick`; the document does not say). -/
structure Host (V : Type) where
  undef : V
  zero : V
  op : Nat → V → V → Except V V
  truthy : V → Bool
  text : V → Except V String
  items : V → Except V (List V)
  promise : Nat → V
  promise? : V → Option Nat
  running : V
  err : String → V
  signal : Nat → V
  pick : V → V → Bool

/-- The functions of the module `svelte` that depend on the runtime (sec-async-abort-signal-server,
    async.fork.server). -/
inductive Fn where
  | getAbortSignal | fork | mount | hydrate | unmount | flushSync
deriving Repr, DecidableEq

/-- The functions that the server does not have (async.fork.server; sec-reactivity-server). -/
def Fn.unavailable : Fn → Bool
  | .fork | .mount | .hydrate | .unmount => true
  | _ => false

/-- An expression: a constant, a variable, a function of the program applied to two arguments, a
    conditional expression, `say(e)` (a function of the program that can be observed and returns its
    argument), `load(p)` (one that starts the external work `p` and returns its promise), `await e`, a
    call of a function of the module `svelte`, `$effect.pending()`, and `run e`, the promise of a run of `e`:
    what the expression of an `{#await}` block with a suspending `await` stands for (async.expr.await-block). -/
inductive Expr (V : Type) where
  | lit (v : V)
  | var (x : Nat)
  | op (f : Nat) (a b : Expr V)
  | cond (c a b : Expr V)
  | say (a : Expr V)
  | load (p : Nat)
  | await (a : Expr V)
  | call (f : Fn)
  | pending
  | run (a : Expr V)

namespace Expr
variable {V : Type}

/-- Whether the expression contains a suspending `await`, so that it is an async expression
    (sec-async-expressions), or its statement begins a step (sec-async-script-steps). -/
def hasAwait : Expr V → Bool
  | op _ a b => a.hasAwait || b.hasAwait
  | cond c a b => c.hasAwait || a.hasAwait || b.hasAwait
  | say a => a.hasAwait
  | await _ => true
  | run a => a.hasAwait
  | _ => false

/-- The names that the expression reads (sec-async-script-steps: "template nodes that read a binding"). -/
def reads : Expr V → List Nat
  | var x => [x]
  | op _ a b => a.reads ++ b.reads
  | cond c a b => c.reads ++ a.reads ++ b.reads
  | say a => a.reads
  | await a => a.reads
  | run a => a.reads
  | _ => []

/-- The expression of an `{#await}` block (async.expr.await-block): when it contains a suspending `await`, the promise
    of its run is the thenable of the block. -/
def operand (e : Expr V) : Expr V := if e.hasAwait then .run e else e

end Expr

/-! ## Computations -/

/-- What a piece of code does that can be observed: `say`, `load`, and a call of `getAbortSignal`. -/
inductive Act (V : Type) where
  | say (v : V)
  | load (p : Nat)
  | signal

/-- The evaluation of code: it returns, throws, does something that can be observed, or waits for a
    promise (`some p`) or for a microtask (`none`) and goes on with the outcome. -/
inductive Comp (V A : Type) where
  | ret (a : A)
  | throw (e : V)
  | await (p : Option Nat) (k : Except V V → Comp V A)
  | act (a : Act V) (k : Comp V A)

/-- The outcomes of the promises that have settled. -/
abbrev Store (V : Type) := Nat → Option (Except V V)

namespace Comp
variable {V A B : Type}

/-- First `c`, then `f` with its value; an exception of `c` ends the whole. -/
def bind (c : Comp V A) (f : A → Comp V B) : Comp V B :=
  match c with
  | ret a => f a
  | throw e => throw e
  | await p k => await p fun r => (k r).bind f
  | act a k => act a (k.bind f)

/-- A run of the computation as an async function, whose promise is `v`: it does what it does before it first waits,
    and the caller goes on. An exception rejects the promise. What the run does later is left out here. -/
def detach (v : B) : Comp V A → Comp V B
  | ret _ => ret v
  | throw _ => ret v
  | await _ _ => ret v
  | act a k => act a (k.detach v)

/-- The same computation without what can be observed of it. -/
def mute : Comp V A → Comp V A
  | ret a => ret a
  | throw e => throw e
  | await p k => await p fun r => (k r).mute
  | act _ k => k.mute

end Comp

variable {V : Type}

/-- The outcome that a computation waits for, once it is there. -/
def ready (H : Host V) (σ : Store V) : Option Nat → Option (Except V V)
  | none => some (.ok H.undef)
  | some p => σ p

/-- The computation after the promises of `σ` have settled, and what it did (sec-runscriptsteps). -/
def Comp.adv {A : Type} (H : Host V) (σ : Store V) : Comp V A → Comp V A × List (Act V)
  | .ret a => (.ret a, [])
  | .throw e => (.throw e, [])
  | .await p k => match ready H σ p with
    | some r => (k r).adv H σ
    | none => (.await p k, [])
  | .act a k => ((k.adv H σ).1, a :: (k.adv H σ).2)

/-- What a computation does before it first waits, and the exception that it throws there, if any. -/
def Comp.start {A : Type} : Comp V A → List (Act V) × Option V
  | .ret _ => ([], none)
  | .throw e => ([], some e)
  | .await _ _ => ([], none)
  | .act a k => (a :: k.start.1, k.start.2)

/-- `x` is bound to `a` (sec-scopes-runtime). -/
def upd {A : Type} (ρ : Nat → A) (x : Nat) (a : A) : Nat → A := fun y => if y = x then a else ρ y

/-- The evaluation of an expression in the environment `ρ`, during the render whose abort signal is `s`.
    `$effect.pending()` is 0 (async.ssr.effect-pending); `getAbortSignal()` returns the signal of the render
    (async.ssr.abort-signal); `fork` and the other functions that the server does not have throw
    (async.fork.server); an `await` waits for a promise, and throws the reason of its rejection. -/
def evalE (H : Host V) (s : Nat) (ρ : Nat → V) : Expr V → Comp V V
  | .lit v => .ret v
  | .var x => .ret (ρ x)
  | .op f a b => (evalE H s ρ a).bind fun u => (evalE H s ρ b).bind fun v =>
      match H.op f u v with
      | .ok w => .ret w
      | .error e => .throw e
  | .cond c a b => (evalE H s ρ c).bind fun u => if H.truthy u then evalE H s ρ a else evalE H s ρ b
  | .say a => (evalE H s ρ a).bind fun v => .act (.say v) (.ret v)
  | .load p => .act (.load p) (.ret (H.promise p))
  | .await a => (evalE H s ρ a).bind fun v =>
      .await (H.promise? v) fun r =>
        match H.promise? v, r with
        | none, _ => .ret v
        | some _, .ok u => .ret u
        | some _, .error e => .throw e
  | .call .getAbortSignal => .act .signal (.ret (H.signal s))
  | .call .flushSync => .ret H.undef
  | .call _ => .throw (H.err "lifecycle_function_unavailable")
  | .pending => .ret H.zero
  | .run a => (evalE H s ρ a).detach H.running

/-! ## Scripts -/

/-- A top-level statement of an instance script: `let x = e` or `x = e` (`some x`), or `e;`. -/
abbrev Stmt (V : Type) := Option Nat × Expr V

/-- The environment after a statement whose expression has the value `v`. -/
def assign (ρ : Nat → V) : Option Nat → V → Nat → V
  | none, _ => ρ
  | some x, v => upd ρ x v

/-- The statements before the first one that contains a suspending `await`: they are not part of any step
    (sec-async-script-steps). -/
def before (ss : List (Stmt V)) : List (Stmt V) := ss.takeWhile fun st => !st.2.hasAwait

/-- The statements of the steps (sec-async-script-steps). -/
def steps (ss : List (Stmt V)) : List (Stmt V) := ss.dropWhile fun st => !st.2.hasAwait

/-- Whether one of the statements declares or assigns `x`. -/
def sets (ss : List (Stmt V)) (x : Nat) : Bool := ss.any fun st => st.1 == some x

/-- The statements in order (sec-runscriptsteps, async.ssr.script): the environment after the last. -/
def runStmts (H : Host V) (s : Nat) : List (Stmt V) → (Nat → V) → Comp V (Nat → V)
  | [], ρ => .ret ρ
  | st :: ss, ρ => (evalE H s ρ st.2).bind fun v => runStmts H s ss (assign ρ st.1 v)

/-- The value of `x` after the last statement that sets it: what content that reads `x` waits for
    (sec-async-script-runtime: "created only after that step's promise has fulfilled"). -/
def valueOf (H : Host V) (s : Nat) (x : Nat) : List (Stmt V) → (Nat → V) → Comp V V
  | [], ρ => .ret (ρ x)
  | st :: ss, ρ =>
    if sets (st :: ss) x then (evalE H s ρ st.2).bind fun v => valueOf H s x ss (assign ρ st.1 v)
    else .ret (ρ x)

/-! ## Templates -/

/-- What a name of the template stands for: a value, or a binding that a script step declares or assigns
    (sec-async-script-steps), with the computation of its value. -/
inductive Fut (V : Type) where
  | val (v : V)
  | step (c : Comp V V)

/-- Whether the name depends on a script step. -/
def Fut.isStep : Fut V → Bool
  | .val _ => false
  | .step _ => true

abbrev Env (V : Type) := Nat → Fut V

/-- The names in the template of a component (sec-async-script-steps), when the statements before the steps
    have left `ρ`. -/
def scope (H : Host V) (s : Nat) (ss : List (Stmt V)) (ρ : Nat → V) : Env V := fun x =>
  if sets (steps ss) x then .step (valueOf H s x (steps ss) ρ).mute else .val (ρ x)

/-- A template. `el tag attr cs`: an element with at most one attribute with an expression. `await e pend x thn`:
    `{#await e}pend{:then x}thn{/await}` (a thenable `e` is rendered as `pend`: await.server.pending). `comp x e ss t`: a component element with the prop `x={e}`; the
    component has the instance script `ss` and the template `t`. `boundary hasF x f hasP p cs`: a boundary with
    the content `cs`, with `{#snippet failed(x)}f{/snippet}` if `hasF` and `{#snippet pending()}p{/snippet}` if
    `hasP`. -/
inductive T (V : Type) where
  | nil
  | seq (a b : T V)
  | text (s : String)
  | expr (e : Expr V)
  | el (tag : String) (attr : Option (String × Expr V)) (cs : T V)
  | ifb (e : Expr V) (t f : T V)
  | each (e : Expr V) (x : Nat) (t : T V)
  | await (e : Expr V) (pend : T V) (x : Nat) (thn : T V)
  | comp (x : Nat) (e : Expr V) (ss : List (Stmt V)) (t : T V)
  | boundary (hasF : Bool) (x : Nat) (f : T V) (hasP : Bool) (p : T V) (cs : T V)

/-- The HTML of a piece of content: nodes, without hydration markers. -/
abbrev Html := List (DNode Unit)

/-- How the HTML of two pieces is put together: one after the other in document order (async.ssr.order), or
    as the value of an attribute and the content of an element. -/
inductive Shape where
  | seq
  | el (tag : String) (attr : Option String)

/-- The text of the value of an attribute. -/
def attrText : Html → Str
  | [.text d] => d
  | _ => []

/-- The HTML of the two pieces together. -/
def Shape.apply : Shape → Html → Html → Html
  | .seq, a, b => a ++ b
  | .el tag none, _, b => [.element .html tag.toList [] [] b]
  | .el tag (some n), a, b => [.element .html tag.toList [(n.toList, attrText a)] [] b]

/-- A piece of content being rendered: it is complete, has failed, waits, does something that can be
    observed, contains an async expression of which nothing has been evaluated yet (`asyn`), consists of two
    pieces that are rendered concurrently (`join`, async.ssr.concurrent), is the content of a boundary that can
    handle an exception (`guard`), or is a script, which has no HTML (`bg`). -/
inductive Proc (V : Type) where
  | done (h : Html)
  | fail (e : V)
  | await (p : Option Nat) (k : Except V V → Proc V)
  | act (a : Act V) (k : Proc V)
  | asyn (p : Proc V)
  | join (s : Shape) (a b : Proc V)
  | guard (a : Proc V) (h : V → Proc V)
  | bg (c : Comp V (Nat → V))

/-- The content `k` of the value of a computation. -/
def Comp.toProc {A : Type} (c : Comp V A) (k : A → Proc V) : Proc V :=
  match c with
  | .ret a => k a
  | .throw e => .fail e
  | .await p f => .await p fun r => (f r).toProc k
  | .act a c => .act a (c.toProc k)

/-- Waits for the bindings of script steps among the names, and gives the environment with the values. -/
def deps (env : Env V) : List Nat → (Nat → V) → Comp V (Nat → V)
  | [], ρ => .ret ρ
  | x :: xs, ρ => match env x with
    | .val v => deps env xs (upd ρ x v)
    | .step c => c.bind fun v => deps env xs (upd ρ x v)

/-- The evaluation of an expression of the template: after the script steps on which it depends
    (sec-async-script-runtime). -/
def exprC (H : Host V) (s : Nat) (env : Env V) (e : Expr V) : Comp V V :=
  (deps env e.reads fun _ => H.undef).bind fun ρ => evalE H s ρ e

/-- Whether the expression reads a binding of a script step. -/
def blocked (env : Env V) (e : Expr V) : Bool := e.reads.any fun x => (env x).isStep

/-- Whether the rendering of what contains the expression is asynchronous: it is an async expression, or depends
    on a script step (async.ssr.sync-invalid). -/
def isAsync (env : Env V) (e : Expr V) : Bool := blocked env e || e.hasAwait

/-- Content that depends on the value of an expression. -/
def node (H : Host V) (s : Nat) (env : Env V) (e : Expr V) (k : V → Proc V) : Proc V :=
  if blocked env e then .asyn (.await none fun _ => (exprC H s env e).toProc k)
  else if e.hasAwait then .asyn ((exprC H s env e).toProc k)
  else (exprC H s env e).toProc k

/-- The text of a value (text.server.escape: the serialization escapes it). -/
def textP (H : Host V) (v : V) : Proc V :=
  match H.text v with
  | .ok t => .done [.text t.toList]
  | .error e => .fail e

/-- Pieces of content in document order. -/
def seqs : List (Proc V) → Proc V
  | [] => .done []
  | p :: ps => .join .seq p (seqs ps)

/-- The content `a` of a boundary without a `pending` snippet (sec-svelte-boundary-server): the boundary handles the
    exceptions of its content only if it has a `failed` snippet and `transformError` is given. It is then the snippet `f`,
    called with the value that `transformError` returns, or fails with what `transformError` throws. -/
def handled (hasF : Bool) (tf : Option (V → Except V V)) (a : Proc V) (f : V → Proc V) : Proc V :=
  match hasF, tf with
  | true, some g => .guard a fun e =>
      match g e with
      | .ok v => f v
      | .error e' => .fail e'
  | _, _ => a

/-- The rendering of a template (sec-ssr-construct-output, sec-async-server-runtime) in the render with the
    signal `s` and the option `transformError` `tf`. A boundary with a `pending` snippet is the snippet, and its
    content is not evaluated (async.ssr.pending). -/
def den (H : Host V) (s : Nat) (tf : Option (V → Except V V)) : T V → Env V → Proc V
  | .nil, _ => .done []
  | .seq a b, env => .join .seq (den H s tf a env) (den H s tf b env)
  | .text t, _ => .done [.text t.toList]
  | .expr e, env => node H s env e (textP H)
  | .el tag none cs, env => .join (.el tag none) (.done []) (den H s tf cs env)
  | .el tag (some a) cs, env => .join (.el tag (some a.1)) (node H s env a.2 (textP H)) (den H s tf cs env)
  | .ifb e t f, env => node H s env e fun v =>
      if H.truthy v then den H s tf t env else den H s tf f env
  | .each e x t, env => node H s env e fun v =>
      match H.items v with
      | .ok vs => seqs (vs.map fun u => den H s tf t (upd env x (.val u)))
      | .error r => .fail r
  | .await e pend x thn, env => node H s env e.operand fun v =>
      if (H.promise? v).isSome then den H s tf pend env else den H s tf thn (upd env x (.val v))
  | .comp x e ss t, env => node H s env e fun v =>
      (runStmts H s (before ss) (upd (fun _ => H.undef) x v)).toProc fun ρ =>
        .join .seq (.bg (runStmts H s (steps ss) ρ)) (den H s tf t (scope H s ss ρ))
  | .boundary hasF x f hasP p cs, env =>
      if hasP then den H s tf p env
      else handled hasF tf (den H s tf cs env) fun v => den H s tf f (upd env x (.val v))

/-! ## Reading the result -/

/-- How a synchronous render ends: with nodes, with an exception, or with the runtime error `await_invalid` that the
    renderer itself throws (`invalid`, kept apart from the exceptions of the program). -/
inductive Out (V : Type) where
  | ok (h : Html)
  | threw (e : V)
  | invalid

/-- What an asynchronous piece of content does before it first waits. -/
def Proc.upto : Proc V → List (Act V)
  | .act a k => a :: k.upto
  | _ => []

/-- The synchronous render (sec-rendercomponent with mode `sync`): from top to bottom; the first exception that no
    boundary handles ends it. When it reaches content for which it would have to wait, `await_invalid` is thrown there
    (step 6 of sec-rendercomponent; async.ssr.sync-invalid): `w` is that error as an exception, which a boundary with a
    `failed` snippet handles like any other. With `w = none` no boundary handles it; the theorems use this to say that
    a rendering reaches no such content at all (`strict_sync`). A script that waits is left there
    (async.ssr.sync-independent-step). -/
def Proc.sync (w : Option V) : Proc V → List (Act V) × Out V
  | .done h => ([], .ok h)
  | .fail e => ([], .threw e)
  | .await _ _ => ([], .invalid)
  | .act a k => (a :: (k.sync w).1, (k.sync w).2)
  | .asyn p => (p.upto, .invalid)
  | .join s a b => match a.sync w with
    | (l, .ok x) => match b.sync w with
      | (l', .ok y) => (l ++ l', .ok (s.apply x y))
      | (l', o) => (l ++ l', o)
    | (l, o) => (l, o)
  | .guard a h => match a.sync w with
    | (l, .ok x) => (l, .ok x)
    | (l, .threw e) => (l ++ ((h e).sync w).1, ((h e).sync w).2)
    | (l, .invalid) => match w with
      | some e => (l ++ ((h e).sync w).1, ((h e).sync w).2)
      | none => (l, .invalid)
  | .bg c => (c.start.1, match c.start.2 with
    | some e => .threw e
    | none => .ok [])

/-! ## Awaiting the result -/

/-- Two concurrent pieces when each has gone on as far as it can: they are complete when both are, and have
    failed when none of them waits any more and one has failed. -/
def joined (H : Host V) (s : Shape) (a b : Proc V) : Proc V :=
  match a, b with
  | .done x, .done y => .done (s.apply x y)
  | .fail e, .fail e' => .fail (if H.pick e e' then e else e')
  | .fail e, .done _ => .fail e
  | .done _, .fail e => .fail e
  | _, _ => .join s a b

/-- The asynchronous render after the promises of `σ` have settled, and what it did: every piece goes on as far as
    it can (async.ssr.concurrent). When the content of a boundary that handles exceptions has failed, the boundary
    is its `failed` snippet (async.ssr.error-failed). -/
def Proc.adv (H : Host V) (σ : Store V) : Proc V → Proc V × List (Act V)
  | .done h => (.done h, [])
  | .fail e => (.fail e, [])
  | .await p k => match ready H σ p with
    | some r => (k r).adv H σ
    | none => (.await p k, [])
  | .act a k => ((k.adv H σ).1, a :: (k.adv H σ).2)
  | .asyn p => p.adv H σ
  | .join s a b => (joined H s (a.adv H σ).1 (b.adv H σ).1, (a.adv H σ).2 ++ (b.adv H σ).2)
  | .guard a h => match a.adv H σ with
    | (.done x, l) => (.done x, l)
    | (.fail e, l) => (((h e).adv H σ).1, l ++ ((h e).adv H σ).2)
    | (a', l) => (.guard a' h, l)
  | .bg c => (match (c.adv H σ).1 with
    | .ret _ => .done []
    | .throw e => .fail e
    | c' => .bg c', (c.adv H σ).2)

/-- How the render has ended, if it has. -/
def Proc.result : Proc V → Option (Except V Html)
  | .done h => some (.ok h)
  | .fail e => some (.error e)
  | _ => none

end SvelteSSR.Pkg08Async09
