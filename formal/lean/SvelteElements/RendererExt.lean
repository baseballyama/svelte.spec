/-
  Annex D.12 (SvelteElements): the renderer model extended with events, connections,
  exceptions, boundaries, inserted fragments and an anchor equal to the node
  (sec-annex-d-elements-rext).

  `SvelteElements/Renderer.lean` leaves out of the programs of a renderer the methods
  `addEventListener` and `removeEventListener`, the calls of `embed` and `host`, the exceptions
  of a renderer, the boundaries that catch them, the insertion of a fragment and an `insert` whose
  anchor is the node itself (sec-annex-d-elements-simplifications). This file adds them:

  * `XRenderer` is a renderer (`Renderer`) with `addEventListener`, `removeEventListener` and a
    connection call `connect` (the `embed` or `host` method that CrossRenderers calls, seen from
    the host renderer, sec-crossrenderers steps 3 to 6), each of which may throw;
  * the contract `XLawful` adds to `Lawful` an abstraction of the registered listeners and the
    behavior of the new methods, and requires `insert` to insert fragments and to leave a node in
    place when the anchor is the node (`Store.insertX`, sec-renderer-objects);
  * `XProg` adds to the calls of `Prog` the listener calls, `connect`, an exception thrown by the
    implementation (`raise`, for example `renderer_cannot_cross`, renderer.cross.error) and a
    boundary (`boundary`, sec-svelte-boundary) that catches the exceptions thrown in its content
    and runs a handler (for `svelte:boundary`, `svBoundary` of `RendererExtBoundary.lean`: remove
    the content, then render the `failed` snippet, renderer.construct.boundary,
    renderer.cross.boundary);
  * `execX` runs a program with a renderer and records the outcomes that depend on the renderer
    alone (`Out`: whether a listener call or a connection threw, and the kind of the node of a
    connection); `execRefX` runs it on the reference store driven by such outcomes.

  The proofs are in `SvelteElements/RendererExtProofs.lean`.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-rext).
-/
import SvelteElements.Independence

namespace SvelteElements.Ext

open SvelteElements

/-! ## Inserting fragments, and an anchor equal to the node -/

section store
variable {N V : Type} [DecidableEq N]

/-- `insert(parent, node, anchor)` as the table of sec-renderer-objects describes it, for every
    valid call (sec-annex-d-elements-rext): inserting a fragment inserts its children, in order,
    before the anchor (each one is moved, so the fragment is left empty); a node whose anchor is
    the node itself stays where it is (the node is inserted before itself; the DOM's
    `insertBefore` does the same); any other node is moved before the anchor, or to the end. -/
def _root_.SvelteElements.Store.insertX (st : Store N V) (p c : N) (a : Option N) : Store N V :=
  match st c with
  | some r =>
    match r.kind with
    | .fragment => r.children.foldl (fun t ch => t.insert p ch a) st
    | _ => if a = some c then st else st.insert p c a
  | none => st

/-- The condition of a valid `insert` on the node (sec-renderer-objects, "Called with";
    sec-annex-d-elements-rext): it exists, and when it is a fragment, the parent and the anchor are
    not among its children (the DOM rejects the first, and the second cannot be a child of the
    parent). -/
def _root_.SvelteElements.Store.fragOK (st : Store N V) (p c : N) (a : Option N) : Bool :=
  match st c with
  | some r => match r.kind with
    | .fragment => !(decide (p ∈ r.children)) &&
      (match a with
       | none => true
       | some x => !(decide (x ∈ r.children)))
    | _ => true
  | none => false

/-- The condition of a valid `insert` on the anchor (sec-renderer-objects, "Called with"): null or
    a child of the parent. -/
def _root_.SvelteElements.Store.anchorOK (st : Store N V) (p : N) (a : Option N) : Bool :=
  match a with
  | none => true
  | some x => match st p with
    | some r => decide (x ∈ r.children)
    | none => false

/-- A valid `insert(parent, node, anchor)` of the extended model (sec-renderer-objects, "Called
    with"; sec-annex-d-elements-rext): parent is an element-or-fragment, node is any node other than
    the parent, anchor is null or a child of parent (possibly the node itself); for a fragment, the
    parent and the anchor are not among its children (`fragOK`). -/
def _root_.SvelteElements.Store.okInsertX (st : Store N V) (p c : N) (a : Option N) : Bool :=
  st.hasType p [.element, .fragment] && st.hasType c [.fragment, .element, .text, .comment] &&
    !(decide (c = p)) && st.fragOK p c a && st.anchorOK p a

/-- A valid call of `embed` or `host` with a parent and an anchor (sec-crossrenderers steps 2 to
    4, renderer.cross.parent): the anchor is a node, and the parent is null or an
    element-or-fragment (sec-annex-d-elements-rext). -/
def okConnect (st : Store N V) (pa : Option N) (a : N) : Bool :=
  st.hasType a [.fragment, .element, .text, .comment] &&
    match pa with
    | none => true
    | some p => st.hasType p [.element, .fragment]

end store

/-! ## Listeners -/

/-- A registered listener (sec-custom-renderer-events): the element, the event type, the
    `capture` option and the listener function, by identity. -/
abbrev Reg (N : Type) := N × String × Bool × Nat

/-- `removeEventListener` on the registered listeners: every registration with the same element,
    type, `capture` option and listener is removed (sec-renderer-objects: "stop calling handler",
    sec-custom-renderer-events). -/
def eraseReg {N : Type} [DecidableEq N] (r : Reg N) (rs : List (Reg N)) : List (Reg N) :=
  rs.filter (fun x => !(decide (x = r)))

/-! ## Renderers with events and connections -/

/-- What a renderer decides by itself at a call that may throw (sec-annex-d-elements-rext): the
    call returned (`ok`), a connection returned a node of the given kind (`node`), or the call
    threw (`err`). Two renderers that satisfy the contract may differ only in these outcomes: a
    renderer may reject a position by throwing from `embed` or `host`
    (renderer.cross.connection-error), and chooses the node of a connection
    (renderer.cross.node). -/
inductive Out (V E : Type) where
  | ok
  | node (k : Kind V)
  | err (e : E)

/-- A renderer with the methods that `Renderer` leaves out (sec-renderer-objects,
    sec-annex-d-elements-rext): `addEventListener(element, type, listener, { capture })` and
    `removeEventListener`, with the listener by identity, and `connect`, the call of `embed` (of
    the guest) or `host` (of the host) that CrossRenderers makes with the parent and the anchor of
    the position (sec-crossrenderers steps 2 to 4), seen from the host renderer: it returns the
    `node` of the connection, if any (step 6). Each of them may throw an exception of type
    `E`. -/
structure XRenderer (V S N E : Type) extends Renderer V S N where
  addEventListener : N → String → Bool → Nat → S → Except E S
  removeEventListener : N → String → Bool → Nat → S → Except E S
  connect : Option N → N → S → Except E (Option N × S)

/-- The contract of an extended renderer (sec-renderer-objects, sec-custom-renderer-events,
    sec-crossrenderers; sec-annex-d-elements-rext): the contract `Lawful` of its renderer, an
    abstraction `labs` of its states to the registered listeners, and, for every state that
    satisfies the invariant and every valid call:

    * the methods of `Renderer` leave the listeners as they are, and `insert` also inserts
      fragments and leaves a node in place when the anchor is the node (`Store.insertX`);
    * `addEventListener` that returns registers the listener, `removeEventListener` that returns
      removes it, and neither changes the nodes;
    * `connect` that returns no node changes nothing, and `connect` that returns a node returns a
      node that is not in the store, which is added with some kind, without parent or children.

    A call that throws returns no state: the state is the one before the call. -/
structure XLawful {V S N E : Type} [DecidableEq N] (R : XRenderer V S N E) extends
    Lawful R.toRenderer where
  labs : S → List (Reg N)
  create_lis : ∀ s k, inv s → labs (R.create k s).2 = labs s
  setText_lis : ∀ s n t, inv s → (abs s).hasType n [.text] → labs (R.setText n t s) = labs s
  setAttribute_lis : ∀ s n k v, inv s → (abs s).hasType n [.element] →
    labs (R.setAttribute n k v s) = labs s
  removeAttribute_lis : ∀ s n k, inv s → (abs s).hasType n [.element] →
    labs (R.removeAttribute n k s) = labs s
  insertX : ∀ s p c a, inv s → (abs s).okInsertX p c a →
    abs (R.insert p c a s) = (abs s).insertX p c a ∧ labs (R.insert p c a s) = labs s ∧
      inv (R.insert p c a s)
  remove_lis : ∀ s n, inv s → (abs s).hasType n [.fragment, .element, .text, .comment] →
    labs (R.remove n s) = labs s
  add : ∀ s n t c l s', inv s → (abs s).hasType n [.element] →
    R.addEventListener n t c l s = .ok s' →
    abs s' = abs s ∧ labs s' = labs s ++ [(n, t, c, l)] ∧ inv s'
  rem : ∀ s n t c l s', inv s → (abs s).hasType n [.element] →
    R.removeEventListener n t c l s = .ok s' →
    abs s' = abs s ∧ labs s' = eraseReg (n, t, c, l) (labs s) ∧ inv s'
  connectNone : ∀ s pa a s', inv s → okConnect (abs s) pa a = true → R.connect pa a s = .ok (none, s') →
    abs s' = abs s ∧ labs s' = labs s ∧ inv s'
  connectSome : ∀ s pa a n s', inv s → okConnect (abs s) pa a = true →
    R.connect pa a s = .ok (some n, s') →
    abs s n = none ∧ (∃ k, abs s' = (abs s).alloc n k) ∧ labs s' = labs s ∧ inv s'

/-! ## Programs -/

/-- What the implementation does with an extended renderer (sec-custom-renderer-rendering,
    renderer.interface.operations; sec-annex-d-elements-rext): the calls of `Prog`, where `insert`
    may now insert a fragment or name the node as its anchor, and

    * `addListener` and `removeListener`: `addEventListener` and `removeEventListener` with an
      element, a type, the `capture` option and a listener (sec-custom-renderer-events);
    * `connect`: the call of `embed` or `host` with a parent (or null) and an anchor; when the
      connection has a node, the node is bound to the next variable and the continuation receives
      true (sec-crossrenderers steps 3 to 6);
    * `raise`: an exception thrown by the implementation itself (renderer.cross.error);
    * `boundary body handler next`: the catching of a `svelte:boundary` (sec-svelte-boundary):
      `body` runs; when it throws, `handler` runs with the exception and the number of variables
      bound so far; then `next` runs. An exception of `handler` propagates. What the handler does
      is the program's: `svBoundary` (`RendererExtBoundary.lean`) is the handler that removes the
      content and renders the `failed` snippet (renderer.construct.boundary,
      renderer.cross.boundary). -/
inductive XProg (V E : Type) where
  | done
  | create (k : NewKind) (next : XProg V E)
  | setText (x : Nat) (s : String) (next : XProg V E)
  | setAttribute (x : Nat) (k : String) (v : V) (next : XProg V E)
  | removeAttribute (x : Nat) (k : String) (next : XProg V E)
  | insert (p x : Nat) (a : Option Nat) (next : XProg V E)
  | remove (x : Nat) (next : XProg V E)
  | getNodeType (x : Nat) (next : NodeType → XProg V E)
  | getText (x : Nat) (next : Option String → XProg V E)
  | getAttribute (x : Nat) (k : String) (next : Option V → XProg V E)
  | hasAttribute (x : Nat) (k : String) (next : Bool → XProg V E)
  | getFirstChild (x : Nat) (next : Option Nat → XProg V E)
  | getLastChild (x : Nat) (next : Option Nat → XProg V E)
  | getNextSibling (x : Nat) (next : Option Nat → XProg V E)
  | getParent (x : Nat) (next : Option Nat → XProg V E)
  | addListener (x : Nat) (t : String) (c : Bool) (l : Nat) (next : XProg V E)
  | removeListener (x : Nat) (t : String) (c : Bool) (l : Nat) (next : XProg V E)
  | connect (pa : Option Nat) (a : Nat) (next : Bool → XProg V E)
  | raise (e : E)
  | boundary (body : XProg V E) (handler : E → Nat → XProg V E) (next : XProg V E)

/-- Why a run stopped (sec-annex-d-elements-rext): an exception that propagates (`thrown`), or a
    variable that is not bound (`stuck`, which no valid program reaches). -/
inductive Stop (E : Type) where
  | thrown (e : E)
  | stuck

/-- The result of a run (sec-annex-d-elements-rext): the state, the nodes of the variables, why
    it stopped (none: it completed) and the outcomes of the calls that may throw, in order. -/
structure XRes (S N V E : Type) where
  st : S
  env : List N
  stop : Option (Stop E)
  tr : List (Out V E)

/-- The node of an optional variable: none when the variable is not bound, `some none` for null
    (sec-annex-d-elements-rext). -/
def optNode {N : Type} (env : List N) : Option Nat → Option (Option N)
  | none => some none
  | some p => env[p]?.map some

section exec
variable {V S N E : Type} [DecidableEq N] (R : XRenderer V S N E) (ko : S → N → Kind V)

/-- Run a program with an extended renderer from state `s`, with `env` the nodes of the
    variables bound so far (sec-annex-d-elements-rext). It is `exec` for the calls of `Prog`;
    a call that throws stops the run with its exception, which the nearest enclosing `boundary`
    catches. `ko` gives the kind of the node of a connection, which is recorded in the outcomes
    (it is the abstraction of the contract in the theorems). -/
def execX : XProg V E → S → List N → XRes S N V E
  | .done, s, env => ⟨s, env, none, []⟩
  | .create k next, s, env => execX next (R.create k s).2 (env ++ [(R.create k s).1])
  | .setText x t next, s, env =>
    match env[x]? with
    | some n => execX next (R.setText n t s) env
    | none => ⟨s, env, some .stuck, []⟩
  | .setAttribute x k v next, s, env =>
    match env[x]? with
    | some n => execX next (R.setAttribute n k v s) env
    | none => ⟨s, env, some .stuck, []⟩
  | .removeAttribute x k next, s, env =>
    match env[x]? with
    | some n => execX next (R.removeAttribute n k s) env
    | none => ⟨s, env, some .stuck, []⟩
  | .insert p x a next, s, env =>
    match env[p]?, env[x]?, optNode env a with
    | some np, some nx, some na => execX next (R.insert np nx na s) env
    | _, _, _ => ⟨s, env, some .stuck, []⟩
  | .remove x next, s, env =>
    match env[x]? with
    | some n => execX next (R.remove n s) env
    | none => ⟨s, env, some .stuck, []⟩
  | .getNodeType x next, s, env =>
    match env[x]? with
    | some n => execX (next (R.getNodeType s n)) s env
    | none => ⟨s, env, some .stuck, []⟩
  | .getText x next, s, env =>
    match env[x]? with
    | some n => execX (next (R.getText s n)) s env
    | none => ⟨s, env, some .stuck, []⟩
  | .getAttribute x k next, s, env =>
    match env[x]? with
    | some n => execX (next (R.getAttribute s n k)) s env
    | none => ⟨s, env, some .stuck, []⟩
  | .hasAttribute x k next, s, env =>
    match env[x]? with
    | some n => execX (next (R.hasAttribute s n k)) s env
    | none => ⟨s, env, some .stuck, []⟩
  | .getFirstChild x next, s, env =>
    match env[x]? with
    | some n => execX (next ((R.getFirstChild s n).bind (indexIn · env))) s env
    | none => ⟨s, env, some .stuck, []⟩
  | .getLastChild x next, s, env =>
    match env[x]? with
    | some n => execX (next ((R.getLastChild s n).bind (indexIn · env))) s env
    | none => ⟨s, env, some .stuck, []⟩
  | .getNextSibling x next, s, env =>
    match env[x]? with
    | some n => execX (next ((R.getNextSibling s n).bind (indexIn · env))) s env
    | none => ⟨s, env, some .stuck, []⟩
  | .getParent x next, s, env =>
    match env[x]? with
    | some n => execX (next ((R.getParent s n).bind (indexIn · env))) s env
    | none => ⟨s, env, some .stuck, []⟩
  | .addListener x t c l next, s, env =>
    match env[x]? with
    | some n =>
      match R.addEventListener n t c l s with
      | .ok s' => let r := execX next s' env; { r with tr := .ok :: r.tr }
      | .error e => ⟨s, env, some (.thrown e), [.err e]⟩
    | none => ⟨s, env, some .stuck, []⟩
  | .removeListener x t c l next, s, env =>
    match env[x]? with
    | some n =>
      match R.removeEventListener n t c l s with
      | .ok s' => let r := execX next s' env; { r with tr := .ok :: r.tr }
      | .error e => ⟨s, env, some (.thrown e), [.err e]⟩
    | none => ⟨s, env, some .stuck, []⟩
  | .connect pa a next, s, env =>
    match env[a]?, optNode env pa with
    | some na, some npa =>
      match R.connect npa na s with
      | .ok (some n, s') =>
        let r := execX (next true) s' (env ++ [n]); { r with tr := .node (ko s' n) :: r.tr }
      | .ok (none, s') => let r := execX (next false) s' env; { r with tr := .ok :: r.tr }
      | .error e => ⟨s, env, some (.thrown e), [.err e]⟩
    | _, _ => ⟨s, env, some .stuck, []⟩
  | .raise e, s, env => ⟨s, env, some (.thrown e), []⟩
  | .boundary body h next, s, env =>
    let r1 := execX body s env
    match r1.stop with
    | none => let r := execX next r1.st r1.env; { r with tr := r1.tr ++ r.tr }
    | some .stuck => r1
    | some (.thrown e) =>
      let r2 := execX (h e r1.env.length) r1.st r1.env
      match r2.stop with
      | none => let r := execX next r2.st r2.env; { r with tr := r1.tr ++ r2.tr ++ r.tr }
      | some _ => { r2 with tr := r1.tr ++ r2.tr }

end exec

/-- The state of the reference: the node store with the variables as handles, and the registered
    listeners (sec-annex-d-elements-rext). -/
abbrev XRef (V : Type) := Store Nat V × List (Reg Nat)

/-- Run a program on the reference, with the outcomes of the calls that may throw taken in order
    from `τ` (sec-annex-d-elements-rext). The result is none when a call is not valid (the "Called
    with" column of sec-renderer-objects, `okInsertX`, `okConnect`) or `τ` has no fitting
    outcome; otherwise it is the reference, the number of variables, the exception that
    propagates, if any, and the outcomes not used. -/
def execRefX {V E : Type} : XProg V E → XRef V → Nat → List (Out V E) →
    Option (XRef V × Nat × Option E × List (Out V E))
  | .done, B, len, τ => some (B, len, none, τ)
  | .create k next, B, len, τ => execRefX next (B.1.alloc len k.kind, B.2) (len + 1) τ
  | .setText x t next, B, len, τ =>
    if B.1.hasType x [.text] then execRefX next (B.1.setText x t, B.2) len τ else none
  | .setAttribute x k v next, B, len, τ =>
    if B.1.hasType x [.element] then execRefX next (B.1.setAttribute x k v, B.2) len τ else none
  | .removeAttribute x k next, B, len, τ =>
    if B.1.hasType x [.element] then execRefX next (B.1.removeAttribute x k, B.2) len τ else none
  | .insert p x a next, B, len, τ =>
    if B.1.okInsertX p x a then execRefX next (B.1.insertX p x a, B.2) len τ else none
  | .remove x next, B, len, τ =>
    if B.1.hasType x [.fragment, .element, .text, .comment] then
      execRefX next (B.1.remove x, B.2) len τ
    else none
  | .getNodeType x next, B, len, τ =>
    match B.1 x with
    | some r => execRefX (next r.kind.type) B len τ
    | none => none
  | .getText x next, B, len, τ =>
    if B.1.hasType x [.text, .comment] then
      match B.1 x with
      | some r => execRefX (next r.kind.text?) B len τ
      | none => none
    else none
  | .getAttribute x k next, B, len, τ =>
    if B.1.hasType x [.element] then
      match B.1 x with
      | some r => execRefX (next (r.kind.attrs?.bind (getAttr k))) B len τ
      | none => none
    else none
  | .hasAttribute x k next, B, len, τ =>
    if B.1.hasType x [.element] then
      match B.1 x with
      | some r => execRefX (next (r.kind.attrs?.bind (getAttr k)).isSome) B len τ
      | none => none
    else none
  | .getFirstChild x next, B, len, τ =>
    if B.1.hasType x [.element, .fragment] then
      match B.1 x with
      | some r => execRefX (next r.children.head?) B len τ
      | none => none
    else none
  | .getLastChild x next, B, len, τ =>
    if B.1.hasType x [.element, .fragment] then
      match B.1 x with
      | some r => execRefX (next r.children.getLast?) B len τ
      | none => none
    else none
  | .getNextSibling x next, B, len, τ =>
    match B.1 x with
    | some _ => execRefX (next (B.1.nextSibling x)) B len τ
    | none => none
  | .getParent x next, B, len, τ =>
    match B.1 x with
    | some r => execRefX (next r.parent) B len τ
    | none => none
  | .addListener x t c l next, B, len, τ =>
    if B.1.hasType x [.element] then
      match τ with
      | .ok :: τ' => execRefX next (B.1, B.2 ++ [(x, t, c, l)]) len τ'
      | .err e :: τ' => some (B, len, some e, τ')
      | _ => none
    else none
  | .removeListener x t c l next, B, len, τ =>
    if B.1.hasType x [.element] then
      match τ with
      | .ok :: τ' => execRefX next (B.1, eraseReg (x, t, c, l) B.2) len τ'
      | .err e :: τ' => some (B, len, some e, τ')
      | _ => none
    else none
  | .connect pa a next, B, len, τ =>
    if okConnect B.1 pa a then
      match τ with
      | .ok :: τ' => execRefX (next false) B len τ'
      | .node k :: τ' => execRefX (next true) (B.1.alloc len k, B.2) (len + 1) τ'
      | .err e :: τ' => some (B, len, some e, τ')
      | [] => none
    else none
  | .raise e, B, len, τ => some (B, len, some e, τ)
  | .boundary body h next, B, len, τ =>
    match execRefX body B len τ with
    | some (B1, len1, none, τ1) => execRefX next B1 len1 τ1
    | some (B1, len1, some e, τ1) =>
      match execRefX (h e len1) B1 len1 τ1 with
      | some (B2, len2, none, τ2) => execRefX next B2 len2 τ2
      | some (B2, len2, some e2, τ2) => some (B2, len2, some e2, τ2)
      | none => none
    | none => none

/-! ## The DOM as an extended renderer -/

/-- The DOM idealized as an extended renderer (sec-custom-renderers-terms, the renderer null;
    sec-annex-d-elements-rext): the node store with a counter, as `domRenderer`, with `insert` as
    `Store.insertX`, and the registered listeners; its listener methods never throw, and its
    connections never throw and return no node (the implementation then inserts a marker,
    renderer.cross.no-node). -/
def domX {V E : Type} : XRenderer V ((Store Nat V × Nat) × List (Reg Nat)) Nat E where
  createFragment s := (s.1.2, ((s.1.1.alloc s.1.2 .fragment, s.1.2 + 1), s.2))
  createElement name s := (s.1.2, ((s.1.1.alloc s.1.2 (.element name []), s.1.2 + 1), s.2))
  createText t s := (s.1.2, ((s.1.1.alloc s.1.2 (.text t), s.1.2 + 1), s.2))
  createComment d s := (s.1.2, ((s.1.1.alloc s.1.2 (.comment d), s.1.2 + 1), s.2))
  getNodeType s n := domRenderer.getNodeType s.1 n
  getText s n := domRenderer.getText s.1 n
  setText n t s := ((s.1.1.setText n t, s.1.2), s.2)
  getAttribute s n k := domRenderer.getAttribute s.1 n k
  setAttribute n k v s := ((s.1.1.setAttribute n k v, s.1.2), s.2)
  removeAttribute n k s := ((s.1.1.removeAttribute n k, s.1.2), s.2)
  hasAttribute s n k := domRenderer.hasAttribute s.1 n k
  getFirstChild s n := domRenderer.getFirstChild s.1 n
  getLastChild s n := domRenderer.getLastChild s.1 n
  getNextSibling s n := domRenderer.getNextSibling s.1 n
  getParent s n := domRenderer.getParent s.1 n
  insert p c a s := ((s.1.1.insertX p c a, s.1.2), s.2)
  remove n s := ((s.1.1.remove n, s.1.2), s.2)
  addEventListener n t c l s := .ok (s.1, s.2 ++ [(n, t, c, l)])
  removeEventListener n t c l s := .ok (s.1, eraseReg (n, t, c, l) s.2)
  connect _ _ s := .ok (none, s)

end SvelteElements.Ext
