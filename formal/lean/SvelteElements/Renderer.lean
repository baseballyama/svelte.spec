/-
  Annex D.12 (SvelteElements): renderers, their contract, and renderer-generic programs.

  A renderer (sec-renderer-objects) is a structure of operations on a state `S` with node handles
  `N`, generic in the type `V` of the attribute values that the implementation passes to it. The
  contract (`Lawful`) says that, for every valid call, the renderer behaves as the node store of
  `SvelteElements/Store.lean`: there is an abstraction of its state to a store that commutes
  with every operation, and the nodes it creates are new. The DOM renderer (`domRenderer`) is the
  store itself, with handles allocated by a counter, and satisfies the contract (`domLawful`).

  What the implementation does with a renderer is a `Prog`: a sequence of calls whose arguments
  are the nodes the implementation obtained before, as variables (the results of creations and
  reads), and whose continuation may depend on what the reads return. A program does not see
  handles: it sees only variables (renderer.interface.operations: the implementation reads no
  other property of a renderer and never inspects its nodes). `exec` runs a program with a
  renderer; `execRef` runs it on the reference store.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-renderers).
-/
import SvelteElements.Store

namespace SvelteElements

/-- What a creation call creates: `createFragment()`, `createElement(name)`, `createText(data)`,
    `createComment(data)` (sec-renderer-objects). -/
inductive NewKind where
  | fragment
  | element (name : String)
  | text (data : String)
  | comment (data : String)
deriving Repr, Inhabited

/-- The kind of the node that a creation call creates (sec-renderer-objects). -/
def NewKind.kind {V : Type} : NewKind → Kind V
  | .fragment => .fragment
  | .element name => .element name []
  | .text s => .text s
  | .comment d => .comment d

/-- A custom renderer (sec-renderer-objects), as state-passing functions on a state `S`, with
    node handles `N` and attribute values `V`. Reads take the state and return a result;
    mutations return the new state. `embed` and `host` are in `SvelteElements/Crossing.lean`. -/
structure Renderer (V S N : Type) where
  createFragment : S → N × S
  createElement : String → S → N × S
  createText : String → S → N × S
  createComment : String → S → N × S
  getNodeType : S → N → NodeType
  getText : S → N → Option String
  setText : N → String → S → S
  getAttribute : S → N → String → Option V
  setAttribute : N → String → V → S → S
  removeAttribute : N → String → S → S
  hasAttribute : S → N → String → Bool
  getFirstChild : S → N → Option N
  getLastChild : S → N → Option N
  getNextSibling : S → N → Option N
  getParent : S → N → Option N
  insert : N → N → Option N → S → S
  remove : N → S → S

/-- The creation call of a renderer for a `NewKind` (sec-renderer-objects). -/
def Renderer.create {V S N : Type} (R : Renderer V S N) : NewKind → S → N × S
  | .fragment => R.createFragment
  | .element name => R.createElement name
  | .text s => R.createText s
  | .comment d => R.createComment d

/-- The contract of a renderer (sec-renderer-objects: "The implementation relies on these
    methods behaving as described (a tree of nodes in which each node has at most one parent, and
    in which children are ordered)"): an abstraction `abs` of its states to node stores and an
    invariant `inv` of its states such that, for every state satisfying the invariant and every
    valid call (the "Called with" column of the table),

    * a creation call returns a node that is not in the store and adds it with its kind;
    * a mutation changes the abstract store as the store operation does;
    * a read returns what the store operation reads;

    and the invariant is preserved. The contract constrains only states that satisfy `inv`, so
    it is a statement about a renderer together with its invariant: `Lawful R` exists for every
    `R` (with `inv := fun _ => False`), and every theorem on lawful renderers assumes a start
    state that satisfies `inv`. -/
structure Lawful {V S N : Type} [DecidableEq N] (R : Renderer V S N) where
  abs : S → Store N V
  inv : S → Prop
  create : ∀ s k, inv s →
    abs s (R.create k s).1 = none ∧ abs (R.create k s).2 = (abs s).alloc (R.create k s).1 (k.kind) ∧
      inv (R.create k s).2
  setText : ∀ s n t, inv s → (abs s).hasType n [.text] →
    abs (R.setText n t s) = (abs s).setText n t ∧ inv (R.setText n t s)
  setAttribute : ∀ s n k v, inv s → (abs s).hasType n [.element] →
    abs (R.setAttribute n k v s) = (abs s).setAttribute n k v ∧ inv (R.setAttribute n k v s)
  removeAttribute : ∀ s n k, inv s → (abs s).hasType n [.element] →
    abs (R.removeAttribute n k s) = (abs s).removeAttribute n k ∧ inv (R.removeAttribute n k s)
  insert : ∀ s p c a, inv s → (abs s).okInsert p c a →
    abs (R.insert p c a s) = (abs s).insert p c a ∧ inv (R.insert p c a s)
  remove : ∀ s n, inv s → (abs s).hasType n [.fragment, .element, .text, .comment] →
    abs (R.remove n s) = (abs s).remove n ∧ inv (R.remove n s)
  getNodeType : ∀ s n r, inv s → abs s n = some r → R.getNodeType s n = r.kind.type
  getText : ∀ s n r, inv s → abs s n = some r → r.kind.type = .text ∨ r.kind.type = .comment →
    R.getText s n = r.kind.text?
  getAttribute : ∀ s n r k, inv s → abs s n = some r → r.kind.type = .element →
    R.getAttribute s n k = (r.kind.attrs?.bind (getAttr k))
  hasAttribute : ∀ s n r k, inv s → abs s n = some r → r.kind.type = .element →
    R.hasAttribute s n k = (r.kind.attrs?.bind (getAttr k)).isSome
  getFirstChild : ∀ s n r, inv s → abs s n = some r → r.kind.type = .element ∨ r.kind.type = .fragment →
    R.getFirstChild s n = r.children.head?
  getLastChild : ∀ s n r, inv s → abs s n = some r → r.kind.type = .element ∨ r.kind.type = .fragment →
    R.getLastChild s n = r.children.getLast?
  getNextSibling : ∀ s n r, inv s → abs s n = some r → R.getNextSibling s n = (abs s).nextSibling n
  getParent : ∀ s n r, inv s → abs s n = some r → R.getParent s n = r.parent

/-! ## Programs -/

/-- What the implementation does with a renderer (sec-custom-renderer-rendering,
    renderer.interface.operations): a tree of calls. A creation call binds the next variable
    (variables are numbered from 0 in the order of creation); every other call refers to nodes by
    variable; a read passes its result to a continuation, so the following calls may depend on
    it. A read that returns a node returns its variable. -/
inductive Prog (V : Type) where
  | done
  | create (k : NewKind) (next : Prog V)
  | setText (x : Nat) (s : String) (next : Prog V)
  | setAttribute (x : Nat) (k : String) (v : V) (next : Prog V)
  | removeAttribute (x : Nat) (k : String) (next : Prog V)
  | insert (p x : Nat) (a : Option Nat) (next : Prog V)
  | remove (x : Nat) (next : Prog V)
  | getNodeType (x : Nat) (next : NodeType → Prog V)
  | getText (x : Nat) (next : Option String → Prog V)
  | getAttribute (x : Nat) (k : String) (next : Option V → Prog V)
  | hasAttribute (x : Nat) (k : String) (next : Bool → Prog V)
  | getFirstChild (x : Nat) (next : Option Nat → Prog V)
  | getLastChild (x : Nat) (next : Option Nat → Prog V)
  | getNextSibling (x : Nat) (next : Option Nat → Prog V)
  | getParent (x : Nat) (next : Option Nat → Prog V)

/-- The variable of a node: its position in the environment (sec-annex-d-elements-renderers). -/
def indexIn {N : Type} [DecidableEq N] (m : N) : List N → Option Nat
  | [] => none
  | x :: xs => if x = m then some 0 else (indexIn m xs).map (· + 1)

/-- Run a program with a renderer, from state `s`, with `env` the nodes of the variables bound so
    far (sec-annex-d-elements-renderers). The result is none only when the program refers to a
    variable that is not bound. -/
def exec {V S N : Type} [DecidableEq N] (R : Renderer V S N) : Prog V → S → List N → Option (S × List N)
  | .done, s, env => some (s, env)
  | .create k next, s, env =>
    exec R next (R.create k s).2 (env ++ [(R.create k s).1])
  | .setText x t next, s, env =>
    match env[x]? with
    | some n => exec R next (R.setText n t s) env
    | none => none
  | .setAttribute x k v next, s, env =>
    match env[x]? with
    | some n => exec R next (R.setAttribute n k v s) env
    | none => none
  | .removeAttribute x k next, s, env =>
    match env[x]? with
    | some n => exec R next (R.removeAttribute n k s) env
    | none => none
  | .insert p x a next, s, env =>
    match env[p]?, env[x]?, a with
    | some np, some nx, none => exec R next (R.insert np nx none s) env
    | some np, some nx, some a => match env[a]? with
      | some na => exec R next (R.insert np nx (some na) s) env
      | none => none
    | _, _, _ => none
  | .remove x next, s, env =>
    match env[x]? with
    | some n => exec R next (R.remove n s) env
    | none => none
  | .getNodeType x next, s, env =>
    match env[x]? with
    | some n => exec R (next (R.getNodeType s n)) s env
    | none => none
  | .getText x next, s, env =>
    match env[x]? with
    | some n => exec R (next (R.getText s n)) s env
    | none => none
  | .getAttribute x k next, s, env =>
    match env[x]? with
    | some n => exec R (next (R.getAttribute s n k)) s env
    | none => none
  | .hasAttribute x k next, s, env =>
    match env[x]? with
    | some n => exec R (next (R.hasAttribute s n k)) s env
    | none => none
  | .getFirstChild x next, s, env =>
    match env[x]? with
    | some n => exec R (next ((R.getFirstChild s n).bind (indexIn · env))) s env
    | none => none
  | .getLastChild x next, s, env =>
    match env[x]? with
    | some n => exec R (next ((R.getLastChild s n).bind (indexIn · env))) s env
    | none => none
  | .getNextSibling x next, s, env =>
    match env[x]? with
    | some n => exec R (next ((R.getNextSibling s n).bind (indexIn · env))) s env
    | none => none
  | .getParent x next, s, env =>
    match env[x]? with
    | some n => exec R (next ((R.getParent s n).bind (indexIn · env))) s env
    | none => none

/-- Run a program on the reference store, whose handles are the variables themselves
    (sec-annex-d-elements-renderers). `len` is the number of variables bound so far. The result
    is none when a call is not valid (the "Called with" column of sec-renderer-objects). -/
def execRef {V : Type} : Prog V → Store Nat V → Nat → Option (Store Nat V × Nat)
  | .done, B, len => some (B, len)
  | .create k next, B, len => execRef next (B.alloc len k.kind) (len + 1)
  | .setText x t next, B, len =>
    if B.hasType x [.text] then execRef next (B.setText x t) len else none
  | .setAttribute x k v next, B, len =>
    if B.hasType x [.element] then execRef next (B.setAttribute x k v) len else none
  | .removeAttribute x k next, B, len =>
    if B.hasType x [.element] then execRef next (B.removeAttribute x k) len else none
  | .insert p x a next, B, len =>
    if B.okInsert p x a then execRef next (B.insert p x a) len else none
  | .remove x next, B, len =>
    if B.hasType x [.fragment, .element, .text, .comment] then execRef next (B.remove x) len else none
  | .getNodeType x next, B, len =>
    match B x with
    | some r => execRef (next r.kind.type) B len
    | none => none
  | .getText x next, B, len =>
    if B.hasType x [.text, .comment] then
      match B x with
      | some r => execRef (next r.kind.text?) B len
      | none => none
    else none
  | .getAttribute x k next, B, len =>
    if B.hasType x [.element] then
      match B x with
      | some r => execRef (next (r.kind.attrs?.bind (getAttr k))) B len
      | none => none
    else none
  | .hasAttribute x k next, B, len =>
    if B.hasType x [.element] then
      match B x with
      | some r => execRef (next (r.kind.attrs?.bind (getAttr k)).isSome) B len
      | none => none
    else none
  | .getFirstChild x next, B, len =>
    if B.hasType x [.element, .fragment] then
      match B x with
      | some r => execRef (next r.children.head?) B len
      | none => none
    else none
  | .getLastChild x next, B, len =>
    if B.hasType x [.element, .fragment] then
      match B x with
      | some r => execRef (next r.children.getLast?) B len
      | none => none
    else none
  | .getNextSibling x next, B, len =>
    match B x with
    | some _ => execRef (next (B.nextSibling x)) B len
    | none => none
  | .getParent x next, B, len =>
    match B x with
    | some r => execRef (next r.parent) B len
    | none => none

/-! ## The DOM renderer -/

/-- The DOM as a renderer (sec-custom-renderers-terms: the renderer null): its state is a node
    store with natural-number handles and the next free handle, and every operation is the
    operation of the store. -/
def domRenderer {V : Type} : Renderer V (Store Nat V × Nat) Nat where
  createFragment s := (s.2, (s.1.alloc s.2 .fragment, s.2 + 1))
  createElement name s := (s.2, (s.1.alloc s.2 (.element name []), s.2 + 1))
  createText t s := (s.2, (s.1.alloc s.2 (.text t), s.2 + 1))
  createComment d s := (s.2, (s.1.alloc s.2 (.comment d), s.2 + 1))
  getNodeType s n := match s.1 n with
    | some r => r.kind.type
    | none => .fragment
  getText s n := (s.1 n).bind (·.kind.text?)
  setText n t s := (s.1.setText n t, s.2)
  getAttribute s n k := (s.1 n).bind fun r => r.kind.attrs?.bind (getAttr k)
  setAttribute n k v s := (s.1.setAttribute n k v, s.2)
  removeAttribute n k s := (s.1.removeAttribute n k, s.2)
  hasAttribute s n k := ((s.1 n).bind fun r => r.kind.attrs?.bind (getAttr k)).isSome
  getFirstChild s n := (s.1 n).bind (·.children.head?)
  getLastChild s n := (s.1 n).bind (·.children.getLast?)
  getNextSibling s n := s.1.nextSibling n
  getParent s n := (s.1 n).bind (·.parent)
  insert p c a s := (s.1.insert p c a, s.2)
  remove n s := (s.1.remove n, s.2)

/-- The invariant of the DOM renderer: no node has a handle at or above the counter
    (sec-annex-d-elements-renderers). -/
def domInv {V : Type} (s : Store Nat V × Nat) : Prop := ∀ m, s.2 ≤ m → s.1 m = none

end SvelteElements
