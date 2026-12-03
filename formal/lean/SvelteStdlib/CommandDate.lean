/-
  Annex D (SvelteStdlib): the subcommand `date` of `svelte-model` (sec-annex-d-core-executable,
  sec-annex-d-stdlib-executable): reactions over a `SvelteDate` (sec-sveltedate).

  `date` input: { "init": t, "methods": [name, ...], "readers": [m, ...], "batches": [[t, ...], ...],
                  "res": [[[t, r], ...], ...] }
    Time values `t` are JSON numbers, with `null` for NaN. Reader `i` is an effect that calls the
    reading method `methods[m]` without arguments, or, for `m` = -1, a reading method with
    arguments whose result is the time value (`getTime(0)`). Each batch is a sequence of writes,
    given by the time value each write leaves in [[DateValue]], followed by a flush. `res[m]`
    is the oracle of the host: the result of method `m` for each time value that occurs (JSON
    values, `null` for NaN). IsStrictlyEqual is equality of the JSON values, except that `null`
    (NaN) is not equal to itself.
  `date` output: { "runs": [[batch index or -1, reader, result], ...] }: the initial run of each
    reader, then, after each batch, the readers that the model notifies, in order, with what they
    read again.
-/
import SvelteCore.Command
import SvelteStdlib.Date

namespace SvelteStdlib.Cmd

open Lean SDate

/-- IsStrictlyEqual on the JSON encoding (`null` is NaN). -/
def jseq (a b : Json) : Bool := a != Json.null && a == b

/-- A read by reader `r` (method index, or -1 for a method called with arguments). -/
def dateRead (O : Oracle Json Json Nat) (σ : St Json Json Nat) (r : Int) : Json × DDep Nat × St Json Json Nat :=
  if r < 0 then (σ.time, readArgs σ, σ) else readNo O σ r.toNat

def dateSim (O : Oracle Json Json Nat) (init : Json) (readers : List Int) (batches : List (List Json)) :
    List (Int × Nat × Json) := Id.run do
  let mut σ : St Json Json Nat := create init
  let mut deps : Array (DDep Nat) := #[]
  let mut out : Array (Int × Nat × Json) := #[]
  for (r, i) in readers.zip (List.range readers.length) do
    let (x, d, σ') := dateRead O σ r
    σ := σ'; deps := deps.push d; out := out.push (-1, i, x)
  for (b, bi) in batches.zip (List.range batches.length) do
    σ := writes O σ b
    for (r, i) in readers.zip (List.range readers.length) do
      if notifiedB O σ (deps.getD i (.time 0)) then
        let (x, d, σ') := dateRead O σ r
        σ := σ'; deps := deps.set! i d; out := out.push ((bi : Int), i, x)
  return out.toList

/-- The subcommand `date` (sec-annex-d-stdlib-executable). -/
def dateCmd (j : Json) : Except String Json := do
  let init ← j.getObjVal? "init"
  let readers ← (← j.getObjValAs? (Array Json) "readers").toList.mapM fun r => r.getInt?
  let batches ← (← j.getObjValAs? (Array Json) "batches").toList.mapM fun b => do
    pure (← b.getArr?).toList
  let res ← (← j.getObjValAs? (Array Json) "res").toList.mapM fun tbl => do
    (← tbl.getArr?).toList.mapM fun p => do pure (← p.getArrVal? 0, ← p.getArrVal? 1)
  let lookup := fun (m : Nat) (t : Json) =>
    ((res.getD m []).find? (fun p => p.1 == t)).map Prod.snd |>.getD (Json.str "missing")
  let O : Oracle Json Json Nat := ⟨jseq, jseq, lookup⟩
  let runs := dateSim O init readers batches
  return Json.mkObj [("runs", Json.arr (runs.map fun (b, i, x) =>
    Json.arr #[Json.num b, Json.num (i : Int), x]).toArray)]

end SvelteStdlib.Cmd
