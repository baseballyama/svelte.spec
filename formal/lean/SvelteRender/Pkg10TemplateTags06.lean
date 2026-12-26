/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: rendered snippets with the state and the
  effects of their instances (sec-rendersnippet, sec-renderrendertag).

  The core semantics (`SvelteRender/Semantics.lean`) gives the DOM of a render tag whose callee is an
  identifier, and has no effects and no state in a snippet body. This model has them, and snippets as
  values:

  * `Rd V α`: a JavaScript expression, as the reads of names that it performs and its completion. Any
    expression without side effects is one, so the callee of a render tag is any expression.
  * `Bnd`, `Env`: a scope binds a name to a state cell, to a snippet, or to a reactive read
    (step 3.b of sec-rendersnippet): an expression with the scope in which it is evaluated. So a
    parameter is the argument expression in the scope of the render tag.
  * `Nd`: the template: text, elements with an attachment and handlers, if blocks, each blocks, render
    tags, and the declarations of a fragment: snippet blocks, const tags and declaration tags
    `{let x = $state(e)}`.
  * `In`: the instance: DOM nodes and effects with an identity, and for each fragment its scope and
    the state cells that its declaration tags created.
  * `mL`, `mN`, `mF`: instantiation; `uL`, `uN`, `uF`: the run of the effects of an instance in a flush;
    `stops`: the teardowns of a destroyed instance.
  * `sL`, `sN`, `sF`: the same template on the server (render.server, snippet.server).

  An attachment is an effect: it runs when it is created, and again when a signal that its expression
  read has another value.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Identity

namespace SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

/-! ## Expressions -/

/-- An expression (sec-algorithm-runtime-semantics): it completes with a value, throws, or reads a
    name and goes on with the value of the name. -/
inductive Rd (V α : Type) where
  | ret (a : α)
  | err (e : V)
  | read (x : String) (k : V → Rd V α)

/-- An expression followed by another one that uses its value. -/
def Rd.bind {V α β : Type} : Rd V α → (α → Rd V β) → Rd V β
  | .ret a, f => f a
  | .err e, _ => .err e
  | .read x k, f => .read x (fun v => (k v).bind f)

instance {V : Type} : Monad (Rd V) where
  pure := .ret
  bind := Rd.bind

/-- What the read of one signal yields (sec-get): the value of a state cell, the value of a derived, or
    the exception that a derived throws. -/
abbrev Sg (V : Type) := Except V V

/-- The result of an evaluation: what the signals that it read yielded, in order, and its completion
    (sec-get). -/
abbrev Res (V α : Type) := List (Sg V) × Except V α

/-- Evaluate an expression, where `ρ` gives what reading a name reads and yields. -/
def Rd.run {V α : Type} (ρ : String → Res V V) : Rd V α → Res V α
  | .ret a => ([], .ok a)
  | .err e => ([], .error e)
  | .read x k => match ρ x with
    | (t, .ok v) => (t ++ ((k v).run ρ).1, ((k v).run ρ).2)
    | (t, .error e) => (t, .error e)

/-! ## Scopes -/

/-- A binding of a scope (sec-scopes-runtime): the state cell number `n` (a `$state` variable of a
    script or of a declaration tag); the snippet number `n` (sec-snippet-values); or a reactive read
    of an expression in a scope: a parameter of a snippet (sec-rendersnippet step 3.b), or with `memo`
    a derived: a const tag or the item of an each block. -/
inductive Bnd (V : Type) where
  | cell (n : Nat)
  | snip (n : Nat)
  | thunk (memo : Bool) (e : Rd V V) (env : List (String × Bnd V))

/-- A scope, innermost binding first (sec-resolvebinding). -/
abbrev Env (V : Type) := List (String × Bnd V)

/-- What the model needs of JavaScript values: `undefined`, the exception for a name without a binding
    and for a callee that is no snippet, ToBoolean, whether a value is nullish, the text of a value
    (sec-stringifytextvalue), the list of a collection, snippets as values, and the index of an item. -/
structure Ops (V : Type) where
  undef : V
  unbound : String → V
  notSnippet : V
  truthy : V → Bool
  nullish : V → Bool
  text : V → String
  list : V → List V
  snip? : V → Option Nat
  ofSnip : Nat → V
  index : Nat → V

/-- Snippets are values: a render tag finds the snippet of a snippet value (sec-snippet-values). -/
def Ops.Lawful {V : Type} (O : Ops V) : Prop := ∀ n, O.snip? (O.ofSnip n) = some n

section scopes
variable {V : Type} (O : Ops V) (σ : List V)

mutual
/-- Read a binding, where `σ` are the current values of the state cells (sec-get). A derived is one
    signal, a parameter reads what its argument reads. -/
def bndVal : Bnd V → Res V V
  | .cell n => ([.ok ((σ[n]?).getD O.undef)], .ok ((σ[n]?).getD O.undef))
  | .snip n => ([], .ok (O.ofSnip n))
  | .thunk memo e env =>
    let r := e.run (envLook env)
    if memo then ([r.2], r.2) else r
/-- Read a name in a scope: the innermost binding of the name (sec-resolvebinding). -/
def envLook : List (String × Bnd V) → String → Res V V
  | [], x => ([], .error (O.unbound x))
  | (y, b) :: env, x => if y = x then bndVal b else envLook env x
end

/-- Evaluate(e) in the scope `env` (sec-algorithm-runtime-semantics). -/
def eval {α : Type} (env : Env V) (e : Rd V α) : Res V α := e.run (envLook O σ env)

end scopes

/-! ## Templates and stores -/

/-- A parameter of a snippet block (sec-snippet-block-syntax): the names that it binds, each with the
    expression that takes its value from the argument (the name `""`), applying the default value and
    the destructuring pattern. `ident x` is a parameter that is an identifier. -/
abbrev Param (V : Type) := List (String × Rd V V)

/-- The parameter `x`. -/
def ident {V : Type} (x : String) : Param V := [(x, .read "" .ret)]

/-- A node of a template (sec-annex-d-render-core). `el tag att acts kids` is an element with
    `{@attach f(e)}` when `att` is `e`, and with an `onclick` handler that performs the assignments
    `acts`. -/
inductive Nd (V : Type) where
  | text (e : Rd V V)
  | el (tag : String) (att : Option (Rd V V)) (acts : List (String × Rd V V)) (kids : List (Nd V))
  | ifb (test : Rd V V) (cons alt : List (Nd V))
  | each (coll : Rd V V) (ctx : String) (idx : Option String) (body : List (Nd V))
  | render (callee : Rd V V) (opt : Bool) (args : List (Rd V V))
  | snippet (name : String) (params : List (Param V)) (body : List (Nd V))
  | const (x : String) (e : Rd V V)
  | state (x : String) (e : Rd V V)

/-- A snippet (sec-snippet-values): the parameters and the body of its block, and the scope that it
    closes over (sec-rendersnippet step 2). -/
structure Sn (V : Type) where
  params : List (Param V)
  body : List (Nd V)
  env : Env V

/-- What the server and the client have: the values of the state cells, and the snippets. -/
structure Hp (V : Type) where
  cells : List V
  snips : List (Sn V)

/-- What an effect does (sec-runeffect): the attachment `id` runs with a value, or its teardown runs. -/
inductive Ev (V : Type) where
  | run (id : Nat) (v : V)
  | stop (id : Nat) (v : V)

/-- The state of the client: `next` is the next identity of a DOM node or an effect. -/
structure St (V : Type) extends Hp V where
  next : Nat
  log : List (Ev V)

/-- An instance of a node or of a fragment:
    * `text id s`: a text node;
    * `el id tag att env acts kids`: an element, with the identity, the last reads and the last value of
      its attachment, the scope of its start tag, and the fragment of its children;
    * `blk key frs`: the branch slot of a block (sec-createbranchslot): the branch `key` with its
      fragments. For a render tag the key is 0 without a snippet and `n + 1` for the snippet `n`;
    * `fr env own kids`: a fragment with its scope and the state cells of its declaration tags;
    * `none`: a declaration. -/
inductive In (V : Type) where
  | text (id : Nat) (s : String)
  | el (id : Nat) (tag : String) (att : Option (Nat × List (Sg V) × V)) (env : Env V)
      (acts : List (String × Rd V V)) (kids : In V)
  | blk (key : Nat) (frs : List (In V))
  | fr (env : Env V) (own : List Nat) (kids : List (In V))
  | none

/-! ## Fragments and snippets -/

section
variable {V : Type} (O : Ops V)

/-- The snippet blocks of a fragment, at any position (snippet.scope.hoisting). -/
def snipsOf : List (Nd V) → List (String × List (Param V) × List (Nd V))
  | [] => []
  | .snippet x ps b :: ns => (x, ps, b) :: snipsOf ns
  | _ :: ns => snipsOf ns

/-- The bindings of the snippet blocks of a fragment, numbered from `i`. -/
def groupBinds : Nat → List (String × List (Param V) × List (Nd V)) → Env V
  | _, [] => []
  | i, (x, _) :: l => (x, .snip i) :: groupBinds (i + 1) l

/-- The const tags and declaration tags of a fragment, in order (sec-const-tag, sec-declaration-tag):
    a const tag is a derived, and `{let x = $state(e)}` creates a state cell with the value of `e`. -/
def declare : Env V → List (Nd V) → List V → R V (Env V × List V)
  | env, [], σ => .ok (env, σ)
  | env, .const x e :: ns, σ => declare ((x, .thunk true e env) :: env) ns σ
  | env, .state x e :: ns, σ => match (eval O σ env e).2 with
    | .ok v => declare ((x, .cell σ.length) :: env) ns (σ ++ [v])
    | .error err => .error (.js err)
  | env, _ :: ns, σ => declare env ns σ

/-- The scope of a new instance of the fragment `ns` in the scope `env`, with the state cells that it
    creates (sec-instantiatefragment step 1): every snippet block of the fragment closes over this
    whole scope. -/
def openF (env : Env V) (ns : List (Nd V)) (h : Hp V) : R V (Env V × List Nat × Hp V) := do
  let (env', σ) ← declare O (groupBinds h.snips.length (snipsOf ns) ++ env) ns h.cells
  pure (env', List.range' h.cells.length (σ.length - h.cells.length),
    ⟨σ, h.snips ++ (snipsOf ns).map (fun (_, ps, b) => ⟨ps, b, env'⟩)⟩)

/-- The snippet scope of a render tag (sec-rendersnippet steps 2 and 3): `args` are the arguments, in
    the scope `tag` of the render tag; a parameter without an argument has the argument `undefined`.
    The expressions of a parameter see its argument, the parameters before it, and the scope `clo` that
    the snippet closes over. -/
def paramScope (tag : Env V) : List (Param V) → List (Rd V V) → Env V → Env V
  | [], _, clo => clo
  | p :: ps, args, clo =>
    let arg : Bnd V := .thunk false (args.headD (.ret O.undef)) tag
    paramScope tag ps args.tail (p.map (fun (x, sel) => (x, .thunk false sel (("", arg) :: clo))) ++ clo)

/-- The element number `i` of a collection. -/
def nth (coll : Rd V V) (i : Nat) : Rd V V :=
  coll.bind fun v => .ret (((O.list v)[i]?).getD O.undef)

/-- The scopes of the items of an each block (sec-createeachblock step 3.d.vi.2): the context name is
    the element at the position of the item, whenever it is read. -/
def itemEnvs (env : Env V) (coll : Rd V V) (ctx : String) (idx : Option String) (n : Nat) : List (Env V) :=
  (List.range n).map fun i =>
    (ctx, .thunk true (nth O coll i) env) ::
      (match idx with | some x => [(x, .thunk true (.ret (O.index i)) [])] | .none => []) ++ env

/-- The snippet that a render tag renders (sec-renderrendertag step 3): the one that its callee evaluates
    to; none when the tag is optional and the callee is nullish. -/
def target (h : Hp V) (env : Env V) (callee : Rd V V) (opt : Bool) : R V (Option (Nat × Sn V)) :=
  match (eval O h.cells env callee).2 with
  | .error e => .error (.js e)
  | .ok v => match O.snip? v with
    | some n => match h.snips[n]? with
      | some s => .ok (some (n, s))
      | .none => .error (.model "unknown snippet")
    | .none => if opt && O.nullish v then .ok .none else .error (.js O.notSnippet)

/-- An evaluation as a step of rendering: an exception propagates. -/
def lift {α : Type} (r : Res V α) : R V α := match r.2 with
  | .ok a => .ok a
  | .error e => .error (.js e)

/-! ## Instantiation -/

/-- Create the attachment of an element (sec-createeffect): its first run. -/
def attach (env : Env V) : Option (Rd V V) → St V → R V (Option (Nat × List (Sg V) × V) × St V)
  | .none, st => .ok (.none, st)
  | some e, st => do
    let v ← lift (eval O st.cells env e)
    pure (some (st.next, (eval O st.cells env e).1, v),
      { st with next := st.next + 1, log := st.log ++ [.run st.next v] })

mutual
/-- Instantiate the nodes of a fragment, in order, in its scope `env` (sec-instantiatefragment). -/
def mL : Nat → Env V → List (Nd V) → St V → R V (List (In V) × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, _, [], st => .ok ([], st)
  | n + 1, env, nd :: ns, st => do
    let (x, st) ← mN n env nd st
    let (xs, st) ← mL n env ns st
    pure (x :: xs, st)
/-- Instantiate one node. -/
def mN : Nat → Env V → Nd V → St V → R V (In V × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, nd, st => match nd with
    | .text e => do
      let v ← lift (eval O st.cells env e)
      pure (.text st.next (O.text v), { st with next := st.next + 1 })
    | .el tag att acts kids => do
      let (a, st1) ← attach O env att { st with next := st.next + 1 }
      let (k, st2) ← mF n env kids st1
      pure (.el st.next tag a env acts k, st2)
    | .ifb t c a => do
      let v ← lift (eval O st.cells env t)
      let (k, st) ← mF n env (if O.truthy v then c else a) st
      pure (.blk (if O.truthy v then 1 else 0) [k], st)
    | .each coll ctx idx body => do
      let v ← lift (eval O st.cells env coll)
      let (ks, st) ← mFs n (itemEnvs O env coll ctx idx (O.list v).length) body st
      pure (.blk 0 ks, st)
    | .render callee opt args => do
      match ← target O st.toHp env callee opt with
      | .none => pure (.blk 0 [], st)
      | some (i, s) => do
        -- sec-rendersnippet
        let (k, st) ← mF n (paramScope O env s.params args s.env) s.body st
        pure (.blk (i + 1) [k], st)
    | .snippet _ _ _ | .const _ _ | .state _ _ => pure (.none, st)
/-- Instantiate a fragment in the scope around it (sec-instantiatefragment). -/
def mF : Nat → Env V → List (Nd V) → St V → R V (In V × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, ns, st => do
    let (env', own, h) ← openF O env ns st.toHp
    let (ks, st) ← mL n env' ns { st with toHp := h }
    pure (.fr env' own ks, st)
/-- Instantiate a fragment in each of the scopes, in order (sec-createeachblock). -/
def mFs : Nat → List (Env V) → List (Nd V) → St V → R V (List (In V) × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], _, st => .ok ([], st)
  | n + 1, e :: es, ns, st => do
    let (x, st) ← mF n e ns st
    let (xs, st) ← mFs n es ns st
    pure (x :: xs, st)
end

/-! ## Flushes -/

mutual
/-- The teardowns that the destruction of an instance runs (sec-destroyeffect). -/
def stops : In V → List (Ev V)
  | .text _ _ => []
  | .el _ _ att _ _ k => (match att with | some (i, _, v) => [.stop i v] | .none => []) ++ stops k
  | .blk _ ks => stopsL ks
  | .fr _ _ ks => stopsL ks
  | .none => []
/-- `stops` for each instance of a list, in order. -/
def stopsL : List (In V) → List (Ev V)
  | [] => []
  | x :: xs => stops x ++ stopsL xs
end

/-- Destroy instances. -/
def St.destroy (st : St V) (xs : List (In V)) : St V := { st with log := st.log ++ stopsL xs }

/-- Decidable equality of what signals yield. -/
instance [DecidableEq V] : DecidableEq (Sg V)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

variable [DecidableEq V]

/-- The attachment of an element in a flush (sec-runeffect): when a signal that its expression reads has
    another value, its teardown runs, and then the effect again. -/
def reattach (env : Env V) : Option (Rd V V) → Option (Nat × List (Sg V) × V) → St V →
    R V (Option (Nat × List (Sg V) × V) × St V)
  | some e, some (i, t, w), st => do
    let v ← lift (eval O st.cells env e)
    if (eval O st.cells env e).1 = t then pure (some (i, t, w), st)
    else pure (some (i, (eval O st.cells env e).1, v), { st with log := st.log ++ [.stop i w, .run i v] })
  | _, a, st => .ok (a, st)

mutual
/-- Run the effects of the nodes of a fragment in a flush, in its scope `env` (sec-flush). -/
def uL : Nat → Env V → List (Nd V) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, nd :: ns, x :: xs, st => do
    let (x, st) ← uN n env nd x st
    let (xs, st) ← uL n env ns xs st
    pure (x :: xs, st)
  | _ + 1, _, [], [], st => .ok ([], st)
  | _ + 1, _, _, _, _ => .error (.model "instance mismatch")
/-- Run the effects of one node (sec-updatebranchslot for blocks and render tags): the branch with the
    same key is kept, and its effects run; another branch is destroyed and the new one created. -/
def uN : Nat → Env V → Nd V → In V → St V → R V (In V × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, nd, x, st => match nd, x with
    | .text e, .text id _ => do
      let v ← lift (eval O st.cells env e)
      pure (.text id (O.text v), st)
    | .el _ att _ kids, .el id tag a env0 acts k => do
      let (a, st) ← reattach O env att a st
      let (k, st) ← uF n kids k st
      pure (.el id tag a env0 acts k, st)
    | .ifb t c a, .blk key ks => do
      let v ← lift (eval O st.cells env t)
      uSlot n key ks (if O.truthy v then 1 else 0) env (if O.truthy v then c else a) st
    | .each coll ctx idx body, .blk _ ks => do
      let v ← lift (eval O st.cells env coll)
      let (ks, st) ← uFs n (itemEnvs O env coll ctx idx (O.list v).length) body ks st
      pure (.blk 0 ks, st)
    | .render callee opt args, .blk key ks => do
      match ← target O st.toHp env callee opt with
      | .none => pure (.blk 0 [], if key = 0 then st else st.destroy ks)
      | some (i, s) => uSlot n key ks (i + 1) (paramScope O env s.params args s.env) s.body st
    | .snippet _ _ _, .none | .const _ _, .none | .state _ _, .none => pure (.none, st)
    | _, _ => .error (.model "instance mismatch")
/-- UpdateBranchSlot(slot, key, fn) (sec-updatebranchslot): the slot shows `ks` under `key`, and shall
    show the fragment `ns` in the scope `env` under `key'`. -/
def uSlot : Nat → Nat → List (In V) → Nat → Env V → List (Nd V) → St V → R V (In V × St V)
  | 0, _, _, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, key, ks, key', env, ns, st => match ks with
    | [k] => if key = key' then do
        let (k, st) ← uF n ns k st
        pure (.blk key' [k], st)
      else do
        let (k', st) ← mF O n env ns (st.destroy ks)
        pure (.blk key' [k'], st)
    | _ => do
      let (k', st) ← mF O n env ns (st.destroy ks)
      pure (.blk key' [k'], st)
/-- Run the effects of a fragment: it keeps its scope and its state cells. -/
def uF : Nat → List (Nd V) → In V → St V → R V (In V × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, ns, .fr env own ks, st => do
    let (ks, st) ← uL n env ns ks st
    pure (.fr env own ks, st)
  | _ + 1, _, _, _ => .error (.model "instance mismatch")
/-- The items of an unkeyed each block (each.unkeyed.positional): the item at each position is kept,
    new positions are created, and the others destroyed. -/
def uFs : Nat → List (Env V) → List (Nd V) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], _, xs, st => .ok ([], st.destroy xs)
  | n + 1, e :: es, ns, [], st => mFs O (n + 1) (e :: es) ns st
  | n + 1, _ :: es, ns, x :: xs, st => do
    let (x, st) ← uF n ns x st
    let (xs, st) ← uFs n es ns xs st
    pure (x :: xs, st)
end

/-! ## Runs of a component -/

/-- Assign values to state cells, outside a flush (sec-set). -/
def St.write (st : St V) (ws : List (Nat × V)) : St V :=
  { st with cells := ws.foldl (fun σ (n, v) => σ.set n v) st.cells }

/-- The instances of the template `ns` in the scope `env` that a run of a component reaches: its
    instantiation, and then steps that each assign any values to any state cells and flush
    (sec-term-mount, sec-term-flush). The assignments can be those of any event handler. -/
inductive Reach (env : Env V) (ns : List (Nd V)) (st0 : St V) : In V → St V → Prop
  | mount {n : Nat} {x : In V} {st : St V} : mF O n env ns st0 = .ok (x, st) → Reach env ns st0 x st
  | flush {n : Nat} {x x' : In V} {st st' : St V} (ws : List (Nat × V)) : Reach env ns st0 x st →
      uF O n ns x (st.write ws) = .ok (x', st') → Reach env ns st0 x' st'

end

/-! ## The DOM -/

/-- The HTML of an instance or of the server output (sec-ssr): text and elements. -/
inductive Ht where
  | text (s : String)
  | el (tag : String) (kids : List Ht)

section
variable {V : Type}

mutual
/-- The DOM of an instance, in document order, without identities. -/
def view : In V → List Ht
  | .text _ s => [.text s]
  | .el _ tag _ _ _ k => [.el tag (view k)]
  | .blk _ ks => viewL ks
  | .fr _ _ ks => viewL ks
  | .none => []
/-- `view` for a list of instances. -/
def viewL : List (In V) → List Ht
  | [] => []
  | x :: xs => view x ++ viewL xs
end

mutual
/-- The identities of the DOM nodes and of the effects of an instance. -/
def ids : In V → List Nat
  | .text id _ => [id]
  | .el id _ att _ _ k => id :: ((match att with | some (i, _, _) => [i] | .none => []) ++ ids k)
  | .blk _ ks => idsL ks
  | .fr _ _ ks => idsL ks
  | .none => []
/-- `ids` for a list of instances. -/
def idsL : List (In V) → List Nat
  | [] => []
  | x :: xs => ids x ++ idsL xs
end

mutual
/-- The state cells that the declaration tags of an instance created. -/
def owned : In V → List Nat
  | .text _ _ => []
  | .el _ _ _ _ _ k => owned k
  | .blk _ ks => ownedL ks
  | .fr _ own ks => own ++ ownedL ks
  | .none => []
/-- `owned` for a list of instances. -/
def ownedL : List (In V) → List Nat
  | [] => []
  | x :: xs => owned x ++ ownedL xs
end

/-! ## The server -/

variable (O : Ops V)

mutual
/-- The server output of the nodes of a fragment, in order (sec-ssr-construct-output). State cells and
    snippets are created as on the client; attachments and handlers are not evaluated
    (attach.server, event.server.omitted). -/
def sL : Nat → Env V → List (Nd V) → Hp V → R V (List Ht × Hp V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, _, [], h => .ok ([], h)
  | n + 1, env, nd :: ns, h => do
    let (a, h) ← sN n env nd h
    let (b, h) ← sL n env ns h
    pure (a ++ b, h)
/-- The server output of one node (render.server for a render tag). -/
def sN : Nat → Env V → Nd V → Hp V → R V (List Ht × Hp V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, nd, h => match nd with
    | .text e => do
      let v ← lift (eval O h.cells env e)
      pure ([.text (O.text v)], h)
    | .el tag _ _ kids => do
      let (k, h) ← sF n env kids h
      pure ([.el tag k], h)
    | .ifb t c a => do
      let v ← lift (eval O h.cells env t)
      sF n env (if O.truthy v then c else a) h
    | .each coll ctx idx body => do
      let v ← lift (eval O h.cells env coll)
      sFs n (itemEnvs O env coll ctx idx (O.list v).length) body h
    | .render callee opt args => do
      match ← target O h env callee opt with
      | .none => pure ([], h)
      | some (_, s) => sF n (paramScope O env s.params args s.env) s.body h
    | .snippet _ _ _ | .const _ _ | .state _ _ => pure ([], h)
/-- The server output of a fragment in the scope around it. -/
def sF : Nat → Env V → List (Nd V) → Hp V → R V (List Ht × Hp V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, ns, h => do
    let (env', _, h) ← openF O env ns h
    sL n env' ns h
/-- The server output of a fragment in each of the scopes, in order (each.server). -/
def sFs : Nat → List (Env V) → List (Nd V) → Hp V → R V (List Ht × Hp V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], _, h => .ok ([], h)
  | n + 1, e :: es, ns, h => do
    let (a, h) ← sF n e ns h
    let (b, h) ← sFs n es ns h
    pure (a ++ b, h)
end

end

end SvelteRender.Pkg10TemplateTags06
