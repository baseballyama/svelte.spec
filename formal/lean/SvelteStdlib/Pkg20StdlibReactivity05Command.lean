/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-05: the subcommand `date-world` of
  `svelte-model` (sec-annex-d-core-executable): it runs `runW` of Pkg20StdlibReactivity05World.lean,
  the function that the theorems are about, with a host given by tables (`tableHost`). `tableHost_laws`
  proves that every such host satisfies the hypothesis `HLaws` of the theorems.

  Input: { "args": [a, ...], "ctor": {"time": t} | {"throws": x}, "new": bool, "creator": null | "eff" | "der" | "run",
           "res": [[m, t, v], ...], "resA": [[m, a, t, v], ...],
           "set": [[n, [a, ...], t, t', v] | [n, [a, ...], t, {"throws": x}], ...], "ops": [op, ...] }
    t  a time value: an integer, or null for NaN
    v  a result: an integer, a string, null, or {"nan": true}
    a  an argument, as the JavaScript source text of its expression
    creator  the reaction that created the date: an effect that has ended, a derived, or ("run") an effect that
       is still running when the date is first read; the last two make a derived created with them as
       ActiveReaction an owned source of the current run (`push_reaction_value` of the reference), so the
       model runs both as `Kind.der`
    op { "op": "set", "n": n, "args": [a, ...] }, { "op": "call", "rd": rd },
       { "op": "start", "kind": "eff" | "der", "reads": [rd, ...] }, { "op": "destroy", "i": i }, { "op": "flush" }
    rd { "m": m }, { "m": m, "a": a }, { "coerce": "number" | "string" | "default" }
  Output: { "throws": x } if the constructor throws, and otherwise { "log": [...], "written": [...],
    "inert": bool, "ret": bool }: the observations under `Rule.fixed` and under `Rule.written`,
    whether the program emits a `derived_inert` warning under `Rule.written`, and whether every
    writing method of the table returns what `getTime` returns for the time value it leaves (the
    hypothesis `hret` of `setter_returns`). An observation is { "flush": [null | [v, ...], ...] }
    (per reaction, the results of its run), { "call": v }, { "ret": v } or { "throws": x }.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteStdlib.Pkg20StdlibReactivity05Proofs

namespace SvelteStdlib
namespace Pkg20StdlibReactivity05

open Lean SDate

/-- A result of a method of `Date.prototype`: a Number (an integer or NaN), a String or null. -/
inductive V where
  | num (n : Int)
  | nan
  | str (s : String)
  | null
deriving DecidableEq, Repr

/-- Whether a new evaluation with result `b` keeps the version of a derived that holds `a`
    (sec-setderivedvalue step 2): IsStrictlyEqual, which is false for NaN. -/
def V.seq : V → V → Bool
  | .nan, _ => false
  | a, b => decide (a = b)

/-- IsStrictlyEqual on time values, NaN being `none`. -/
def tseq : Option Int → Option Int → Bool
  | some a, some b => decide (a = b)
  | _, _ => false

/-- The tables of the host's `Date` that a program needs. -/
structure Tables where
  ctor : Except String (Option Int)
  res : List (String × Option Int × V)
  resA : List (String × String × Option Int × V)
  set : List (String × List String × Option Int × Except String (Option Int × V))

/-- The host given by tables. The results have no Object; `toJSON` calls `valueOf` and, if
    the time value is not NaN, `toISOString` (ECMA-262 Date.prototype.toJSON). -/
def tableHost (tb : Tables) : Host (Option Int) V String String String String where
  seqT := tseq
  seqR := V.seq
  res m t := ((tb.res.find? fun p => p.1 = m ∧ p.2.1 = t).map fun p => p.2.2).getD (.str "missing")
  inner m t := if m = "toJSON" then "valueOf" :: (if t.isSome then ["toISOString"] else []) else []
  resA m a t := ((tb.resA.find? fun p => p.1 = m ∧ p.2.1 = a ∧ p.2.2.1 = t).map fun p => p.2.2.2).getD (.str "missing")
  dateOf _ := tb.ctor
  setter n as t := ((tb.set.find? fun p => p.1 = n ∧ p.2.1 = as ∧ p.2.2.1 = t).map fun p => p.2.2.2).getD (.error "missing")
  typeError := "TypeError"
  mStr := "toString"
  mVal := "valueOf"
  mTime := "getTime"
  isObj _ := false
  noPrim := .str "TypeError"

theorem V.seq_iff (a b : V) : V.seq a b = true ↔ a = b ∧ a ≠ .nan := by
  cases a <;> simp [V.seq]

/-- Every host given by tables satisfies the laws that the theorems assume. -/
theorem tableHost_laws (tb : Tables) : HLaws (tableHost tb) where
  timeId a b h := by
    cases a <;> cases b <;> simp_all [tableHost, tseq]
  symm a b h := by
    have ⟨h1, _⟩ := (V.seq_iff a b).mp h
    subst h1; exact h
  trans a b c h h' := by
    have ⟨h1, _⟩ := (V.seq_iff a b).mp h
    subst h1; exact h'
  strPrim _ := rfl
  valPrim _ := rfl

/-! ## JSON -/

/-- A time value (sec-sveltedate, [[DateValue]]); null is NaN. -/
def parseT (j : Json) : Except String (Option Int) :=
  if j.isNull then .ok none else some <$> j.getInt?

/-- A result of a reading or writing method (sec-sveltedate-reading). -/
def parseV (j : Json) : Except String V :=
  match j with
  | .null => .ok .null
  | .str s => .ok (.str s)
  | .num _ => .num <$> j.getInt?
  | _ => match j.getObjVal? "nan" with
    | .ok _ => .ok .nan
    | .error e => .error e

/-- The JSON form of a result, the inverse of `parseV`. -/
def V.json : V → Json
  | .num n => .num n
  | .nan => Json.mkObj [("nan", .bool true)]
  | .str s => .str s
  | .null => .null

/-- A read of the program (sec-sveltedate-reading). -/
def parseRd (j : Json) : Except String (Rd String String) := do
  match j.getObjValAs? String "coerce" with
  | .ok "number" => return .coerce .number
  | .ok "string" => return .coerce .string
  | .ok "default" => return .coerce .default
  | .ok h => throw s!"unknown hint {h}"
  | .error _ =>
    let m ← j.getObjValAs? String "m"
    match j.getObjValAs? String "a" with
    | .ok a => return .args m a
    | .error _ => return .meth m

/-- The kind of a reaction (sec-reactivity-reactions). -/
def parseKind (s : String) : Except String Kind :=
  match s with
  | "eff" => .ok .eff
  | "der" => .ok .der
  | _ => .error s!"unknown kind {s}"

/-- An operation of the program (`WOp`). -/
def parseOp (j : Json) : Except String (WOp String String String) := do
  match ← j.getObjValAs? String "op" with
  | "set" => return .set (← j.getObjValAs? String "n") (← j.getObjValAs? (List String) "args")
  | "call" => return .call (← parseRd (← j.getObjVal? "rd"))
  | "start" =>
    return .start (← parseKind (← j.getObjValAs? String "kind")) (← (← j.getObjValAs? (List Json) "reads").mapM parseRd)
  | "destroy" => return .destroy (← j.getObjValAs? Nat "i")
  | "flush" => return .flush
  | o => throw s!"unknown op {o}"

/-- The tables of the host (`Tables`). -/
def parseTables (j : Json) : Except String Tables := do
  let c ← j.getObjVal? "ctor"
  let ctor ← match c.getObjValAs? String "throws" with
    | .ok x => pure (.error x)
    | .error _ => .ok <$> parseT (← c.getObjVal? "time")
  let res ← (← j.getObjValAs? (List Json) "res").mapM fun p => do
    pure (← (← p.getArrVal? 0).getStr?, ← parseT (← p.getArrVal? 1), ← parseV (← p.getArrVal? 2))
  let resA ← (← j.getObjValAs? (List Json) "resA").mapM fun p => do
    pure (← (← p.getArrVal? 0).getStr?, ← (← p.getArrVal? 1).getStr?, ← parseT (← p.getArrVal? 2), ← parseV (← p.getArrVal? 3))
  let set ← (← j.getObjValAs? (List Json) "set").mapM fun p => do
    let as ← (← (← p.getArrVal? 1).getArr?).toList.mapM (·.getStr?)
    let r ← p.getArrVal? 3
    let q ← match r.getObjValAs? String "throws" with
      | .ok x => pure (.error x)
      | .error _ => do pure (.ok (← parseT r, ← parseV (← p.getArrVal? 4)))
    pure (← (← p.getArrVal? 0).getStr?, as, ← parseT (← p.getArrVal? 2), q)
  return { ctor, res, resA, set }

/-- The JSON form of an observation (`Ev`). -/
def evJson : Ev V String → Json
  | .flush runs => Json.mkObj [("flush", .arr (runs.map fun
      | none => Json.null
      | some vs => .arr (vs.map V.json).toArray).toArray)]
  | .call v => Json.mkObj [("call", v.json)]
  | .ret v => Json.mkObj [("ret", v.json)]
  | .throws x => Json.mkObj [("throws", .str x)]

/-- The subcommand `date-world` (sec-annex-d-stdlib-executable). -/
def dateWorldCmd (j : Json) : Except String Json := do
  let tb ← parseTables j
  let H := tableHost tb
  let args ← j.getObjValAs? (List String) "args"
  let nt ← j.getObjValAs? Bool "new"
  let cre ← match ← j.getObjVal? "creator" with
    | .null => pure none
    | .str "run" => pure (some .der)
    | c => some <$> (parseKind (← c.getStr?))
  let ops ← (← j.getObjValAs? (List Json) "ops").mapM parseOp
  match construct H nt args cre with
  | .error x => return Json.mkObj [("throws", .str x)]
  | .ok σ =>
    let log := fun ru => Json.arr ((runW H ru (startW σ) ops).log.map evJson).toArray
    let ret := tb.set.all fun p => match p.2.2.2 with
      | .ok (t', r) => decide (r = H.res H.mTime t')
      | .error _ => true
    return Json.mkObj [("log", log .fixed), ("written", log .written),
      ("inert", .bool (runW H .written (startW σ) ops).d.inert), ("ret", .bool ret)]

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "date-world",
     summary := "run a program over a SvelteDate: constructor arguments, effects and deriveds, outside calls, conversions, writing methods, destruction, flushes",
     run := dateWorldCmd }]

end Pkg20StdlibReactivity05
end SvelteStdlib
