/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-07): the values of legacy props
  (sec-legacy-prop-values): defaults, updates by the parent, local assignment and mutation by the
  child, `bind:` (sec-bind-component-props), and immutable components (sec-legacy-immutable).

  A program (`Prog`) is a legacy parent with state bindings and one child component, legacy or in
  runes mode. The parent passes each prop as an expression or with `bind:`, or not at all. The
  observers of both components are entries (`Entry`): reactive statements, `beforeUpdate` and
  `afterUpdate` callbacks, and template expressions, which log the values that they read.

  A binding of the parent is a source: its value and the number of its invalidations, written by
  `LegacyFull.jsSet` (InternalSet step 1, sec-internalset, with the equality of the component). A
  prop is a derived (sec-createderived) of the getter of CreateLegacyProp (sec-createlegacyprop,
  `propGet`), which is evaluated again when a source that it reads was invalidated, and changes when
  its equality function says so. An assignment by the child calls the setter of the parent when the
  prop is bound, and otherwise overrides the derived (AssignDerived, sec-assignderived). A flush
  (sec-flush) runs, in tree order, the entries for which some signal that they read has changed since
  their last run, and then performs step 5 of CreateLegacyProp.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Props
import SvelteLegacy.LegacyFullProps

namespace SvelteLegacy.Pkg91AnnexBLegacy07

open SvelteCore SvelteLegacy.LegacyFull

/-! ## Values and objects -/

/-- The values of the model: undefined, NaN, integers, and references to objects of the heap. -/
inductive Val where
  | undef
  | nan
  | num (n : Int)
  | obj (a : Nat)
deriving DecidableEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- ECMA-262 Type of the values of the model. -/
def valTypeOf : Val → JsType
  | .undef => .undefined
  | .obj _ => .object
  | _ => .number

/-- ECMA-262 IsStrictlyEqual on the values of the model: identity of objects; NaN is not equal to
    itself. -/
def seq (a b : Val) : Bool := decide (a = b) && decide (a ≠ .nan)

/-- The runtime oracle of the model's values. Only `undefined`, `typeOf` and `isStrictlyEqual`,
    which SafeEquals, StrictEquals (sec-safeequals, sec-strictequals) and CreateLegacyProp use, are
    used; every operation that would run JavaScript throws. -/
def O : JsOracle Val Unit where
  undefined := .undef
  null := .undef
  ofBool b := .num (if b then 1 else 0)
  ofString _ := .undef
  ofNat n := .num n
  ofHost _ := .undef
  toHost? _ := none
  intrinsic _ := .undef
  typeOf := valTypeOf
  toBoolean v := decide (v ≠ .undef)
  isStrictlyEqual := seq
  sameValue a b := decide (a = b)
  sameValueZero a b := decide (a = b)
  isCallable _ _ := false
  isArray _ _ := false
  evaluate _ _ := throwThe Val .undef
  execute _ _ := throwThe Val .undef
  instantiate _ _ := throwThe Val .undef
  bindPattern _ _ _ := throwThe Val .undef
  bindParameters _ _ _ := throwThe Val .undef
  call _ _ _ _ := throwThe Val .undef
  get _ _ _ := throwThe Val .undef
  set _ _ _ _ := throwThe Val .undef
  toStr _ _ := throwThe Val .undef
  listFromArrayLike _ _ := throwThe Val .undef
  ownEntries _ _ := throwThe Val .undef

/-- The objects: the properties of each address. -/
abbrev Heap := Nat → String → Val

/-- The value of the member expression `v.k1.k2...` (optional chaining: a member of a value that is
    not an object is undefined). -/
def getPath (h : Heap) : Val → List String → Val
  | v, [] => v
  | .obj a, k :: ks => getPath h (h a k) ks
  | _, _ :: _ => .undef

/-- The object that the assignment `v.k1...kn = w` changes and the name of the property: the value
    of `v.k1...k(n-1)`, and `kn`. `none` if it is not an object (the assignment throws or does
    nothing). -/
def holder (h : Heap) : Val → List String → Option (Nat × String)
  | .obj a, [k] => some (a, k)
  | .obj a, k :: k' :: ks => holder h (h a k) (k' :: ks)
  | _, _ => none

/-- The heap with property `k` of the object at address `a` set to `w`. -/
def putProp (h : Heap) (a : Nat) (k : String) (w : Val) : Heap :=
  fun b l => if b = a ∧ l = k then w else h b l

/-! ## Programs -/

/-- An expression of the parent's template (`p={e}`) as a function of the bindings and of the heap,
    with the bindings that it references, on which alone it depends. -/
structure PExpr where
  deps : List Nat
  fn : (Nat → Val) → Heap → Val
  ok : ∀ s s' h, (∀ x ∈ deps, s x = s' x) → fn s h = fn s' h

/-- How the parent passes a prop (sec-createcomponentprops): not at all, as an expression, or with
    `bind:p={x}` or `bind:p={x.k}` (sec-bind-component-props). -/
inductive Passed where
  | absent
  | expr (e : PExpr)
  | bind (x : Nat) (key : Option String)

/-- The bindings that the getter of the prop reads. -/
def Passed.deps : Passed → List Nat
  | .absent => []
  | .expr e => e.deps
  | .bind x _ => [x]

/-- The value of the property of the props object (Get(props, key), sec-createlegacyprop). -/
def Passed.val (s : Nat → Val) (h : Heap) : Passed → Val
  | .absent => .undef
  | .expr e => e.fn s h
  | .bind x key => getPath h (s x) key.toList

/-- Whether the prop is bound: the props object has a setter for it. -/
def Passed.isBind : Passed → Bool
  | .bind _ _ => true
  | _ => false

/-- A declared prop: how it is passed, and the value of its initializer, if it has one. -/
structure PropDecl where
  passed : Passed
  fallback : Option Val

/-- The kinds of entries: a reactive statement, the `beforeUpdate` callbacks, a template
    expression, the `afterUpdate` callbacks (in a runes-mode child, `pre` is `$effect.pre` and `user`
    is `$effect`). -/
inductive Kind where
  | reactive
  | pre
  | template
  | user
deriving DecidableEq, Repr, Lean.ToJson, Lean.FromJson

/-- An observer of the parent (`child = false`) or of the child: it logs the values of the member
    expressions `reads`, each one rooted at a binding of the parent, respectively at a prop of the
    child, given by its index. -/
structure Entry where
  child : Bool
  kind : Kind
  reads : List (Nat × List String)
deriving Repr, Lean.ToJson, Lean.FromJson

/-- The two kinds of child component: legacy, immutable or not (sec-legacy-immutable), or in runes
    mode, with every prop declared with `$bindable()`. -/
inductive Child where
  | legacy (immutable : Bool)
  | runes
deriving DecidableEq, Repr, Lean.ToJson, Lean.FromJson

/-- A program. `parentImmutable`: whether the parent is immutable; `nsrc`: the number of its
    bindings, with the initial values `env`; `heap`: the objects; `props`: the props of the child;
    `before`: the entries created before the child (reactive statements and `beforeUpdate` of the
    parent); `after`: the others, in tree order (sec-legacy-lifecycle-client).

    `boundDerived`: whether a bound prop is read through the derived of step 6 of CreateLegacyProp.
    If it is false, each read of a bound prop evaluates the binding expression, as svelte 5.59.2
    does. The specification allows both (implementation-defined); they differ only in how often
    an entry runs. In a runes-mode child, a bound prop is always read directly (sec-props-rune). -/
structure Prog where
  parentImmutable : Bool
  child : Child
  boundDerived : Bool
  nsrc : Nat
  env : Nat → Val
  heap : Heap
  props : List PropDecl
  before : List Entry
  after : List Entry

namespace Prog
variable (P : Prog)

/-- The declaration of prop `j`. -/
def prop (j : Nat) : PropDecl := (P.props[j]?).getD ⟨.absent, none⟩

/-- The entries, in tree order. -/
def entries : List Entry := P.before ++ P.after

/-- Whether the derived of a prop compares with StrictEquals instead of SafeEquals (step 6 of
    CreateLegacyProp, sec-createlegacyprop; the props of a runes-mode component, sec-props-rune). -/
def strict : Bool := match P.child with
  | .legacy i => i
  | .runes => true

/-- Whether a read of prop `j` evaluates the binding expression of the parent, with no derived. -/
def direct (j : Nat) : Bool := (P.prop j).passed.isBind && (decide (P.child = .runes) || !P.boundDerived)

end Prog

/-! ## States -/

/-- The signals: the source of a binding of the parent; the derived of a prop; and, for the update
    signals of an immutable child (sec-legacy-lifecycle-client, last paragraph), the value of a
    property of the props object compared with StrictEquals. The raw values of all props are evaluated
    again together, when a binding that one of them reads was invalidated. -/
inductive Sig where
  | src (x : Nat)
  | prop (j : Nat)
  | raw (j : Nat)
deriving DecidableEq, Repr

/-- A derived of a property of the props object: its value with the number of its changes, the
    versions of the sources at its last evaluation, and `fallbackValue` of CreateLegacyProp. -/
structure Cell where
  val : Val × Nat
  seen : Nat → Nat
  fb : Val

/-- The events of a run: the evaluation of the initializer of prop `j`, a run of entry `i` with the
    values that it logs, and a read of prop `j` by an event handler. -/
inductive Ev where
  | fallback (j : Nat)
  | run (i : Nat) (vs : List Val)
  | read (j : Nat) (v : Val)
deriving DecidableEq, Repr, Lean.ToJson, Lean.FromJson

/-- The state: the heap, the sources of the parent (value and number of invalidations), the cells
    of the props (`cells false j` is the prop, `cells true j` its raw value), the versions of the
    signals at the last run of each entry, and the log. -/
structure St where
  heap : Heap
  srcs : Nat → Val × Nat
  cells : Bool → Nat → Cell
  last : Nat → Option (Sig → Nat)
  log : List Ev

/-- The version of a signal. -/
def ver (st : St) : Sig → Nat
  | .src x => (st.srcs x).2
  | .prop j => (st.cells false j).val.2
  | .raw j => (st.cells true j).val.2

section
variable (P : Prog)

/-- The value that the parent passes for prop `j` now: Get(props, key). -/
def passedVal (st : St) (j : Nat) : Val := (P.prop j).passed.val (fun x => (st.srcs x).1) st.heap

/-- The bindings on which a cell depends: those that the getter of prop `j` reads; for the raw
    values, those of all props (sec-legacy-lifecycle-client, last paragraph). -/
@[reducible] def cellDeps : Bool → Nat → List Nat
  | false, j => (P.prop j).passed.deps
  | true, _ => P.props.flatMap fun p => p.passed.deps

/-- Whether a source on which the cell depends was invalidated since its last evaluation. -/
def cellStale (st : St) (r : Bool) (j : Nat) : Bool :=
  (cellDeps P r j).any fun x => (st.srcs x).2 != (st.cells r j).seen x

/-- The result of the getter of prop `j` (step 4 of CreateLegacyProp, `propGet`) and the new
    `fallbackValue`; a raw cell has the passed value. -/
def getter (st : St) (r : Bool) (j : Nat) : Val × Val :=
  if r then (passedVal P st j, .undef) else propGet O (st.cells false j).fb (passedVal P st j)

/-- Evaluation of the derived of prop `j` (sec-evaluatederived), with the equality function of step
    6 of CreateLegacyProp. -/
def evalCell (st : St) (r : Bool) (j : Nat) : Cell :=
  { val := jsSet O (r || P.strict) (st.cells r j).val (getter P st r j).1
    seen := fun x => (st.srcs x).2
    fb := (getter P st r j).2 }

/-- The cell of prop `j` brought up to date (Get of a derived, sec-get). -/
def freshCell (st : St) (r : Bool) (j : Nat) : Cell :=
  if cellStale P st r j then evalCell P st r j else st.cells r j

/-- All cells brought up to date. The cells do not depend on each other. -/
def settle (st : St) : St := { st with cells := fun r j => freshCell P st r j }

/-- The derived of prop `j` alone brought up to date: a read of the prop outside a flush. -/
def refresh (st : St) (j : Nat) : St :=
  { st with cells := fun r i => if r = false ∧ i = j then freshCell P st false j else st.cells r i }

/-- The value of prop `j` in the child: the current value of the derived, or, for a direct read, the
    result of the getter. -/
def propVal (st : St) (j : Nat) : Val :=
  if P.direct j then (getter P st false j).1 else (st.cells false j).val.1

/-! ## Writes -/

/-- An assignment by the parent to its binding `x` (`path` empty: LegacyAssign, sec-legacyassign) or
    to a member expression rooted at it (LegacyMutate, sec-legacymutate). A member assignment on a
    value that is not an object changes nothing. -/
def writeSrc (st : St) (x : Nat) (path : List String) (w : Val) : St :=
  match path with
  | [] => { st with srcs := fun y => if y = x then jsSet O P.parentImmutable (st.srcs x) w else st.srcs y }
  | _ :: _ =>
    match holder st.heap (st.srcs x).1 path with
    | none => st
    | some (a, k) =>
      { st with
        heap := putProp st.heap a k w
        srcs := fun y => if y = x then jsSet O P.parentImmutable (st.srcs x) (st.srcs x).1 else st.srcs y }

/-- The setter of the props object for prop `j` (sec-bind-component-props): the assignment of the
    binding expression in the parent. -/
def setter (st : St) (j : Nat) (w : Val) : St :=
  match (P.prop j).passed with
  | .bind x key => writeSrc P st x key.toList w
  | _ => st

/-- The derived of prop `j` with a value assigned by the child (AssignDerived, sec-assignderived,
    steps 3 to 5, with the equality function of the derived). -/
def override (st : St) (j : Nat) (w : Val) : St :=
  { st with cells := fun r i =>
      if r = false ∧ i = j then { st.cells false j with val := jsSet O P.strict (st.cells false j).val w }
      else st.cells r i }

/-- An assignment `p = w` in the child: the setter if the prop is bound, otherwise AssignDerived. -/
def assignProp (st : St) (j : Nat) (w : Val) : St :=
  if (P.prop j).passed.isBind then setter P st j w else override P (refresh P st j) j w

/-- A mutation `p.k1...kn = w` in the child: the member assignment on the object, and then the
    assignment of the current value of the prop to the prop, as in LegacyMutate (sec-legacymutate). -/
def mutateProp (st : St) (j : Nat) (path : List String) (w : Val) : St :=
  let s := refresh P st j
  match holder s.heap (propVal P s j) path with
  | none => s
  | some (a, k) =>
    let s' := { s with heap := putProp s.heap a k w }
    if (P.prop j).passed.isBind then setter P s' j (getter P s' false j).1
    else override P s' j (s'.cells false j).val.1

/-! ## Entries and flushes -/

/-- The signals that a read of prop `j` depends on. -/
def propSigs (j : Nat) : List Sig :=
  if P.direct j then (P.prop j).passed.deps.map .src else [.prop j]

/-- The update signals of the component of a lifecycle entry (sec-legacy-lifecycle-client): the state
    of the parent; for a legacy child, the signals that the properties of its props object read, or
    their raw cells if it is immutable, and the deriveds of the props that the parent did not bind
    (`ownSigs`), which an assignment by the child itself changes. An `$effect` of a runes-mode child has
    none. -/
def ownSigs : List Sig :=
  ((List.range P.props.length).filter fun j => !(P.prop j).passed.isBind).map .prop

@[inherit_doc ownSigs]
def updateSigs (child : Bool) : List Sig :=
  if !child then (List.range P.nsrc).map .src
  else match P.child with
    | .legacy false => ((List.range P.props.length).flatMap fun j => (P.prop j).passed.deps.map .src) ++ ownSigs P
    | .legacy true => (List.range P.props.length).map .raw ++ ownSigs P
    | .runes => []

/-- The signals that an entry depends on: the roots of the expressions that it reads, and for a
    `beforeUpdate` or `afterUpdate` entry the update signals. -/
def sigs (e : Entry) : List Sig :=
  (e.reads.flatMap fun r => if e.child then propSigs P r.1 else [.src r.1]) ++
    (if e.kind = .pre ∨ e.kind = .user then updateSigs P e.child else [])

/-- The values that an entry logs. -/
def vals (st : St) (e : Entry) : List Val :=
  e.reads.map fun r => getPath st.heap (if e.child then propVal P st r.1 else (st.srcs r.1).1) r.2

/-- Whether entry `i` must run: it has not run yet, or a signal that it reads has changed since its
    last run (IsDirty, sec-isdirty). -/
def stale (st : St) (i : Nat) (e : Entry) : Bool :=
  match st.last i with
  | none => true
  | some f => (sigs P e).any fun s => ver st s != f s

/-- A run of entry `i`. -/
def runEntry (st : St) (i : Nat) (e : Entry) : St :=
  { st with
    last := fun k => if k = i then some (ver st) else st.last k
    log := st.log ++ [.run i (vals P st e)] }

/-- A step of the traversal (`user = false`) or of RunUserEffects (`user = true`): entry `i` runs if
    it is of that phase and must run (sec-traverseeffecttree, sec-runusereffects). -/
def visit (user : Bool) (st : St) (i : Nat) : St :=
  match P.entries[i]? with
  | none => st
  | some e => if decide (e.kind = .user) = user ∧ stale P st i e = true then runEntry P st i e else st

/-- Step 5 of CreateLegacyProp at the end of a flush: a prop whose passed value is not undefined loses
    its default value. -/
def endFlush (st : St) : St :=
  { st with cells := fun r j =>
      if r = false ∧ isUndefined O (passedVal P st j) = false then { st.cells r j with fb := .undef }
      else st.cells r j }

/-- A flush (sec-flush): the deriveds are up to date when the entries are checked, the entries that
    are not user effects run in tree order, then the user effects. -/
def flush (st : St) : St :=
  let idx := List.range P.entries.length
  endFlush P (idx.foldl (visit P true) (idx.foldl (visit P false) (settle P st)))

/-! ## Mounting, and event handlers -/

/-- CreateLegacyProp for prop `j` (sec-createlegacyprop, `createLegacyProp`): the evaluation of the
    initializer, the call of the setter of a bound prop, and the first evaluation of the derived. A
    prop of a runes-mode child has no default here. -/
def initProp (st : St) (j : Nat) : St :=
  let fb := if P.child = .runes then none else (P.prop j).fallback
  let p := createLegacyProp O (passedVal P st j) fb (P.prop j).passed.isBind
  let s := p.setterCalls.foldl (fun s w => setter P s j w) st
  let g := propGet O p.fallbackValue (passedVal P s j)
  { s with
    cells := fun r i =>
      if i = j then
        { val := (if r then passedVal P s j else g.1, 0), seen := fun x => (s.srcs x).2, fb := g.2 }
      else s.cells r i
    log := s.log ++ List.replicate p.evaluations (.fallback j) }

/-- The creation of the entry at position `i`: it runs unless it is a user effect
    (sec-legacy-lifecycle-client). Its reads bring the deriveds up to date: the default of a later
    prop may have been written to a binding that an earlier prop reads. -/
def create (st : St) (i : Nat) : St :=
  match P.entries[i]? with
  | none => st
  | some e => if e.kind = .user then st else runEntry P (settle P st) i e

/-- The state before `mount`. -/
def start : St :=
  { heap := P.heap
    srcs := fun x => (P.env x, 0)
    cells := fun _ _ => ⟨(.undef, 0), fun _ => 0, .undef⟩
    last := fun _ => none
    log := [] }

/-- The state when the first `j` props of the child have been created. -/
def initState (j : Nat) : St :=
  (List.range j).foldl (initProp P) ((List.range P.before.length).foldl (create P) (start P))

/-- `mount` (sec-mount) followed by a flush: the entries of the parent before the child, the props of
    the child, the other entries. -/
def mount : St :=
  flush P (((List.range P.after.length).map (P.before.length + ·)).foldl (create P)
    (initState P P.props.length))

/-- What event handlers do: an assignment or a mutation in the parent (`x = w`, `x.k = w`) or in the
    child (`p = w`, `p.k = w`), a read of a prop in the child, and a flush. -/
inductive Op where
  | write (x : Nat) (path : List String) (w : Val)
  | assign (j : Nat) (w : Val)
  | mutate (j : Nat) (path : List String) (w : Val)
  | read (j : Nat)
  | flush
deriving DecidableEq, Repr, Lean.ToJson, Lean.FromJson

/-- One operation. -/
def step (st : St) : Op → St
  | .write x path w => writeSrc P st x path w
  | .assign j w => assignProp P st j w
  | .mutate j path w => mutateProp P st j path w
  | .read j => let s := refresh P st j; { s with log := s.log ++ [.read j (propVal P s j)] }
  | .flush => flush P st

/-- A sequence of operations. -/
def steps (st : St) (ops : List Op) : St := ops.foldl (step P) st

/-- A whole execution: `mount`, then the operations. -/
def exec (ops : List Op) : St := steps P (mount P) ops

end

end SvelteLegacy.Pkg91AnnexBLegacy07
