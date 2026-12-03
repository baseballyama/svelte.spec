/-
  Annex D (SvelteLegacy): reactive statements (sec-legacy-reactive-declarations): their
  dependencies and assignments (sec-legacy-reactive-dependencies), implicit declarations
  (sec-legacy-reactive-implicit), and OrderReactiveStatements (sec-orderreactivestatements).
  See spec/93-annex-d-formal/11-legacy.md.
-/
import Lean.Data.Json
import SvelteLegacy.Graph

namespace SvelteLegacy

/-! ## Dependencies and assignments -/

/-- What the syntax oracle reports about the body of a reactive statement
    (sec-legacy-reactive-dependencies). JavaScript is not modelled: these are the ECMAScript
    facts the clause reads, a parameter of the model.

* `refs`: every identifier reference of the body (including inside nested functions), in source
  order, with whether it is **excluded**: the left-hand side of an assignment with `=`, or
  contained in it through a chain of member expressions only.
* `targets`: the names that are targets of assignment or update expressions of the body: the
  identifiers of the left-hand side pattern of an assignment, and the identifier operand or the
  root identifier of a member expression operand of an update expression. -/
structure ReactiveRefs where
  refs : List (String × Bool)
  targets : List String
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A reactive statement as OrderReactiveStatements sees it (sec-orderreactivestatements): its
    position in source order (`id`), its dependencies and its assignments
    (sec-legacy-reactive-dependencies), bindings being identified by their names. -/
structure RStmt where
  id : Nat
  deps : List String
  assigns : List String
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The first occurrences of the elements of a list, in order (sec-legacy-reactive-dependencies). -/
def dedup : List String → List String
  | [] => []
  | a :: t => a :: (dedup t).filter (· != a)

/-- The reactive statement with source position `id` whose body the oracle describes by `refs`
    (sec-legacy-reactive-dependencies). `declared n` is whether `n` resolves to a declared
    binding of the component (not a global, ResolveBinding, sec-resolvebinding). A binding is a
    dependency if one of its references is not excluded; it counts once. The dependencies are
    ordered by the first reference of each binding in the body, of any kind, excluded references
    included: the order that step 5.b of OrderReactiveStatements (sec-orderreactivestatements)
    follows, which the specification does not define yet (spec defect reported in
    sec-annex-d-legacy-simplifications) and which this transcribes from the reference
    implementation. -/
def stmtOf (id : Nat) (declared : String → Bool) (r : ReactiveRefs) : RStmt where
  id := id
  deps := (dedup ((r.refs.filter fun p => declared p.1).map Prod.fst)).filter
    fun n => r.refs.any fun p => p.1 == n && !p.2
  assigns := dedup r.targets

/-- The dependencies of `r` that are not assignments of `r`, in order (sec-orderreactivestatements
    steps 2 and 5.b). -/
def RStmt.pdeps (r : RStmt) : List String :=
  r.deps.filter fun d => !r.assigns.contains d

/-- The implicitly declared names of `$: lhs = e` (sec-legacy-reactive-implicit,
    legacy.reactive.implicit-declaration): the identifiers of the left-hand side that do not
    start with `$` and do not resolve to a binding (`declared`). -/
def implicitDeclarations (lhs : List String) (declared : String → Bool) : List String :=
  dedup (lhs.filter fun n => !n.startsWith "$" && !declared n)

/-! ## OrderReactiveStatements -/

/-- The edges of step 2 of OrderReactiveStatements (sec-orderreactivestatements): `(a, d)` for
    each statement `r`, each assignment `a` of `r` and each dependency `d` of `r` that is not an
    assignment of `r`. -/
def edges (stmts : List RStmt) : List (String × String) :=
  stmts.flatMap fun r => r.assigns.flatMap fun a => r.pdeps.map fun d => (a, d)

/-- The statements that step 5.b of OrderReactiveStatements visits from `r`
    (sec-orderreactivestatements): for each dependency `d` of `r` that is not an assignment of
    `r`, in order, the statements of `stmts` (in source order) that assign a binding named `d`. -/
def prereqs (stmts : List RStmt) (r : RStmt) : List RStmt :=
  r.pdeps.flatMap fun d => stmts.filter fun s => s.assigns.contains d

/-- `Visit(r)` of step 5 of OrderReactiveStatements (sec-orderreactivestatements), with `ordered`
    passed explicitly and a fuel argument: the specification's Visit terminates on the graphs that
    pass step 3, and `orderReactiveStatements` gives it enough fuel for those
    (`order_ok_iff`). `none` means the fuel ran out. -/
def visit (stmts : List RStmt) : Nat → RStmt → List RStmt → Option (List RStmt)
  | 0, _, _ => none
  | n + 1, r, ordered =>
    if r ∈ ordered then some ordered
    else
      match (prereqs stmts r).foldlM (fun acc s => visit stmts n s acc) ordered with
      | some acc => some (acc ++ [r])
      | none => none

/-- The fuel given to Visit: more than the number of edges of the graph of step 3 (sec-orderreactivestatements). -/
def reactiveFuel (stmts : List RStmt) : Nat := (edges stmts).length + 2

/-- OrderReactiveStatements (sec-orderreactivestatements, legacy.reactive.topological,
    legacy.reactive.cycle): the reactive statements in the order in which they run, or the compile
    error `reactive_declaration_cycle` when the graph of step 3 contains a cycle. -/
def orderReactiveStatements (stmts : List RStmt) : Except String (List RStmt) :=
  if hasCycle (edges stmts) then .error "reactive_declaration_cycle"
  else
    match stmts.foldlM (fun acc r => visit stmts (reactiveFuel stmts) r acc) [] with
    | some o => .ok o
    | none => .error "reactive_declaration_cycle"

/-! ## Relations -/

/-- `Prereq stmts r s`: step 5.b of OrderReactiveStatements visits `s` from `r`
    (sec-orderreactivestatements): `s` assigns a binding named `d` that is a dependency of `r`
    and not an assignment of `r`. -/
def Prereq (stmts : List RStmt) (r s : RStmt) : Prop :=
  ∃ d, d ∈ r.deps ∧ d ∉ r.assigns ∧ s ∈ stmts ∧ d ∈ s.assigns

/-- `Above stmts r s`: `s` is reached from `r` by one or more `Prereq` steps (`s` is a transitive
    prerequisite of `r`, sec-orderreactivestatements). -/
inductive Above (stmts : List RStmt) : RStmt → RStmt → Prop where
  | single {r s : RStmt} : Prereq stmts r s → Above stmts r s
  | cons {r s t : RStmt} : Prereq stmts r s → Above stmts s t → Above stmts r t

/-- The reactive statements that are visited when `r` is visited, `r` included
    (sec-orderreactivestatements). -/
def AboveEq (stmts : List RStmt) (r s : RStmt) : Prop := s = r ∨ Above stmts r s

/-- `Good stmts acc`: `acc` can be built by appending statements of `stmts`, each one not yet in
    the list and after every statement that it visits in step 5.b
    (sec-orderreactivestatements, legacy.reactive.topological). -/
inductive Good (stmts : List RStmt) : List RStmt → Prop where
  | nil : Good stmts []
  | snoc {acc : List RStmt} {r : RStmt} : Good stmts acc → r ∉ acc → r ∈ stmts →
      (∀ s, Prereq stmts r s → s ∈ acc) → Good stmts (acc ++ [r])

end SvelteLegacy
