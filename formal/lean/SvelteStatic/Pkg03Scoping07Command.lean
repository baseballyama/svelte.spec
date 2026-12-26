/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the subcommand `scopes-run` of `svelte-model`, which
  runs a program of components with `run`, the function that the theorems of the package are about.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Render
import Lean.Data.Json

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore Lean

deriving instance FromJson for Lit

mutual

/-- Reads an expression, an array with the name of its form and its parts. -/
partial def exprOf (j : Json) : Except String Expr := do
  let .arr a := j | throw "expression"
  let str (i : Nat) : Except String String := (a[i]?.getD .null).getStr?
  let sub (i : Nat) : Except String Expr := exprOf (a[i]?.getD .null)
  match ← str 0 with
  | "lit" => return .lit (← fromJson? (a[1]?.getD .null))
  | "list" => return .list (← fromJson? (a[1]?.getD .null))
  | "ref" => return .ref (← str 1)
  | "typeof" => return .typeof_ (← str 1)
  | "assign" => return .assign (← str 1) (← sub 2)
  | "compound" => return .compound (← str 1) (← sub 2)
  | "update" => return .update (← str 1) (← fromJson? (a[2]?.getD .null)) (← fromJson? (a[3]?.getD .null))
  | "add" => return .add (← sub 1) (← sub 2)
  | "eq" => return .eq (← sub 1) (← sub 2)
  | "cond" => return .cond (← sub 1) (← sub 2) (← sub 3)
  | "seq" => return .seq (← sub 1) (← sub 2)
  | "arrow" => return .arrow (← fromJson? (a[1]?.getD .null)) (← stmtOf (a[2]?.getD .null))
  | "call" => match a[2]? with
    | some x => return .call1 (← sub 1) (← exprOf x)
    | none => return .call0 (← sub 1)
  | "log" => return .log (← sub 1)
  | t => throw s!"expression {t}"

/-- Reads a statement. -/
partial def stmtOf (j : Json) : Except String Stmt := do
  let .arr a := j | throw "statement"
  let str (i : Nat) : Except String String := (a[i]?.getD .null).getStr?
  match ← str 0 with
  | "block" => (a.toList.drop 1).foldrM (fun x s => return .seq (← stmtOf x) s) .skip
  | "expr" => return .expr (← exprOf (a[1]?.getD .null))
  | "decl" => return .decl (← fromJson? (a[1]?.getD .null)) (← str 2) (← exprOf (a[3]?.getD .null))
  | "func" => return .func (← str 1) (← fromJson? (a[2]?.getD .null)) (← stmtOf (a[3]?.getD .null))
  | "return" => return .ret (← exprOf (a[1]?.getD .null))
  | "try" => return .attempt (← stmtOf (a[1]?.getD .null))
  | t => throw s!"statement {t}"

end

instance : FromJson Expr := ⟨exprOf⟩
instance : FromJson Stmt := ⟨stmtOf⟩
deriving instance FromJson for Op

/-- The code of the fragment at a span. -/
structure CodeEntry (α : Type) where
  span : Span
  code : α
deriving FromJson

/-- One component of the input. -/
structure UnitInput where
  component : Component
  «static» : StaticTable
  exprs : List (CodeEntry Expr)
  stmts : List (CodeEntry Stmt)
  imports : List (String × Nat)
  name : String
deriving FromJson

/-- The input of `scopes-run`. -/
structure RunInput where
  units : List UnitInput
  globals : List (String × Lit)
  ops : List Op
deriving FromJson

/-- The component of an input. -/
def UnitInput.toUnit (i : UnitInput) : CompUnit where
  comp := i.component
  st := i.«static».toJsStatic
  codes := {
    expr := fun js => (i.exprs.find? (fun e => e.span == js.span)).map (·.code)
    stmt := fun js => (i.stmts.find? (fun e => e.span == js.span)).map (·.code) }
  imports := fun s => i.imports.lookup s
  name := i.name

/-- A logged value. -/
def Lit.toJson : Lit → Json
  | .str s => .str s
  | .num n => .num (JsonNumber.fromInt n)
  | .bool b => .bool b
  | .null => .null
  | .undef => .mkObj [("undef", .bool true)]

/-- A logged value: a primitive or an array; anything else by its type. -/
def Value.toJson : Value → Json
  | .lit l => l.toJson
  | .list ls => .arr (ls.map Lit.toJson).toArray
  | v => .mkObj [("typeof", .str (typeOf v))]

mutual

/-- A rendered node. -/
def Tree.toJson : Tree → Json
  | .node (.text s) _ _ _ => .mkObj [("text", .str s)]
  | .node (.elem tag ats) _ _ ks => .mkObj [("tag", .str tag),
      ("attributes", .arr (ats.map (fun (n, v) => .arr #[.str n, .str v])).toArray),
      ("children", .arr (Tree.listJson ks).toArray)]
  | .node .group _ _ ks => .arr (Tree.listJson ks).toArray

/-- The nodes of a list. -/
def Tree.listJson : List Tree → List Json
  | [] => []
  | t :: ts => t.toJson :: Tree.listJson ts

end

/-- The reason why a run stops. -/
def Err.toJson : Err → Json
  | .js n => .mkObj [("throws", .str n)]
  | .crash => .str "crash"
  | .unsupported w => .mkObj [("unsupported", .str w)]
  | .fuel => .str "fuel"

/-- The result of a run. -/
def runJson (r : List (Res Tree × Nat) × St) : Json :=
  .mkObj [
    ("steps", .arr (r.1.map (fun (t, n) => .mkObj [
      (match t with | .ok t => ("tree", t.toJson) | .err e => ("error", e.toJson)),
      ("logged", .num (JsonNumber.fromNat n))])).toArray),
    ("logs", .arr (r.2.out.map Value.toJson).toArray)]

/-- The subcommand `scopes-run` for one input. -/
def runOne (j : Json) : Except String Json := do
  let i : RunInput ← fromJson? j
  let p : Program := i.units.map UnitInput.toUnit
  let tables := p.zipIdx.map (fun (u, m) => nameTable m u)
  return .mkObj [
    ("run", runJson (run (genOf tables) p 200 i.globals i.ops)),
    ("reserved", .bool (p.any (fun u => (userNames u).any reserved))),
    ("naive", runJson (run (emitNaive p) p 200 i.globals i.ops))]

/-- The subcommand `scopes-run` (sec-annex-d-core-executable). -/
def scopesRunCommand : SvelteCore.Command where
  name := "scopes-run"
  summary := "run a program of components with the variables of its scopes, one set for each instance, and " ++
    "the names of the emitted code (input: { units, globals, ops })"
  run := runOne

/-- The subcommands of `svelte-model` that this package provides. -/
def commands : List SvelteCore.Command := [scopesRunCommand]

end SvelteStatic.Pkg03Scoping07
