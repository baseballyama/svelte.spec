/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-07): the subcommand `legacy-prop-values` of
  `svelte-model` (sec-annex-d-core-executable). It runs `mount` and `step` of `Pkg91AnnexBLegacy07`,
  on which the theorems are stated (`runSegs_state`).

  Input: a list of { "prog": SynProg, "ops": [Op, ...] }.
  Output: a list of { "segments": [[Ev, ...], ...], "ok": Bool }: the events of `mount` and of each
  operation, and whether no access or assignment of a member of a value that is not an object
  occurs (it would throw in JavaScript, and does nothing in the model).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy07Run

namespace SvelteLegacy.Pkg91AnnexBLegacy07

open Lean (Json FromJson ToJson toJson)

/-! ## The syntax of passed expressions -/

/-- The expressions that the generated parents pass: a value, `x` or `x.k`, and `x ? a : b`. -/
inductive Syn where
  | lit (v : Val)
  | path (x : Nat) (key : Option String)
  | cond (x : Nat) (a b : Syn)
deriving Repr, FromJson, ToJson

/-- The bindings that an expression references. -/
def Syn.deps : Syn → List Nat
  | .lit _ => []
  | .path x _ => [x]
  | .cond x a b => x :: (a.deps ++ b.deps)

/-- ECMA-262 ToBoolean. -/
def Val.truthy : Val → Bool
  | .undef | .nan => false
  | .num n => n ≠ 0
  | .obj _ => true

/-- The value of an expression. -/
def Syn.eval (s : Nat → Val) (h : Heap) : Syn → Val
  | .lit v => v
  | .path x key => getPath h (s x) key.toList
  | .cond x a b => if (s x).truthy then a.eval s h else b.eval s h

/-- The value of an expression depends only on the bindings that it references. -/
theorem Syn.eval_congr (s s' : Nat → Val) (h : Heap) : ∀ e : Syn, (∀ x ∈ e.deps, s x = s' x) →
    e.eval s h = e.eval s' h
  | .lit _, _ => rfl
  | .path x key, hs => by simp only [eval, hs x (by simp [deps])]
  | .cond x a b, hs => by
    simp only [eval, hs x (by simp [deps]),
      eval_congr s s' h a (fun y hy => hs y (by simp [deps, hy])),
      eval_congr s s' h b (fun y hy => hs y (by simp [deps, hy]))]

/-- The expression of the machine. -/
def Syn.toPExpr (e : Syn) : PExpr := ⟨e.deps, fun s h => e.eval s h, fun s s' h hs => e.eval_congr s s' h hs⟩

/-- How a prop is passed. -/
inductive SynPassed where
  | absent
  | expr (e : Syn)
  | bind (x : Nat) (key : Option String)
deriving Repr, FromJson, ToJson

def SynPassed.toPassed : SynPassed → Passed
  | .absent => .absent
  | .expr e => .expr e.toPExpr
  | .bind x key => .bind x key

/-- A program in JSON: `env` are the initial values of the bindings, `heap` the properties of the
    objects. -/
structure SynProg where
  parentImmutable : Bool
  child : Child
  boundDerived : Bool
  env : List Val
  heap : List (List (String × Val))
  props : List (SynPassed × Option Val)
  before : List Entry
  after : List Entry
deriving Repr, FromJson, ToJson

/-- The program of the machine. -/
def SynProg.toProg (s : SynProg) : Prog where
  parentImmutable := s.parentImmutable
  child := s.child
  boundDerived := s.boundDerived
  nsrc := s.env.length
  env x := (s.env[x]?).getD .undef
  heap a k := (((s.heap[a]?).getD []).lookup k).getD .undef
  props := s.props.map fun p => ⟨p.1.toPassed, p.2⟩
  before := s.before
  after := s.after

/-! ## Execution with stored tables -/

/-- The first `n` values of a function. -/
def table {α : Type} (n : Nat) (f : Nat → α) : Array α := ((List.range n).map f).toArray

/-- A function that reads a table. -/
def lookup {α : Type} (t : Array α) (f : Nat → α) (i : Nat) : α :=
  match t[i]? with
  | some v => v
  | none => f i

/-- Storing values in a table does not change a function. -/
theorem lookup_table {α : Type} (n : Nat) (f : Nat → α) : lookup (table n f) f = f := by
  funext i
  unfold lookup table
  by_cases h : i < n
  · simp [h]
  · simp [Nat.not_lt.mp h]

/-- The state with its values stored in tables, so that the evaluation of a long execution does not
    repeat the evaluation of the states before it. -/
def store (P : Prog) (st : St) : St :=
  let srcs := table P.nsrc st.srcs
  let props := table P.props.length (st.cells false)
  let raws := table P.props.length (st.cells true)
  let last := table P.entries.length st.last
  { st with
    srcs := lookup srcs st.srcs
    cells := fun r => if r then lookup raws (st.cells true) else lookup props (st.cells false)
    last := lookup last st.last }

theorem store_eq (P : Prog) (st : St) : store P st = st := by
  unfold store
  simp only [lookup_table]
  have : (fun r => if r = true then st.cells true else st.cells false) = st.cells := by
    funext r; cases r <;> simp
  rw [this]

/-- Whether every member access of the passed expressions, and the member assignments of `op`, are on
    objects. -/
def okState (P : Prog) (st : St) : Bool :=
  P.props.all fun p => match p.passed with
    | .bind x (some _) => (st.srcs x).1.isObj
    | _ => true

def okOp (P : Prog) (st : St) : Op → Bool
  | .write x path _ => path.isEmpty || (holder st.heap (st.srcs x).1 path).isSome
  | .mutate j path _ => (holder st.heap (propVal P (refresh P st j) j) path).isSome
  | _ => true

/-- An execution: the last state, the events of each operation, and whether nothing threw. -/
def runSegs (P : Prog) : St → List Op → St × List (List Ev) × Bool
  | st, [] => (st, [], okState P st)
  | st, op :: ops =>
    let st' := store P (step P st op)
    let r := runSegs P st' ops
    (r.1, st'.log.drop st.log.length :: r.2.1, okState P st && okOp P st op && r.2.2)

/-- The command runs the machine on which the theorems are stated. -/
theorem runSegs_state (P : Prog) : ∀ (ops : List Op) (st : St), (runSegs P st ops).1 = steps P st ops
  | [], _ => rfl
  | op :: ops, st => by
    simp only [runSegs, store_eq]
    exact runSegs_state P ops (step P st op)

/-- An input of the command. -/
structure Input where
  prog : SynProg
  ops : List Op
deriving FromJson

def Input.run (i : Input) : Json :=
  let P := i.prog.toProg
  let m := store P (mount P)
  let r := runSegs P m i.ops
  Json.mkObj [("segments", toJson (m.log :: r.2.1)), ("ok", toJson r.2.2)]

/-- The subcommand `legacy-prop-values`. -/
def legacyPropValues : SvelteCore.Command :=
  { name := "legacy-prop-values",
    summary := "values of legacy props: defaults, updates, local assignment, mutation, bind:, immutable (sec-legacy-prop-values)",
    run := fun j => do
      let is ← (FromJson.fromJson? j : Except String (List Input))
      pure (Json.arr (is.map Input.run).toArray) }

end SvelteLegacy.Pkg91AnnexBLegacy07
