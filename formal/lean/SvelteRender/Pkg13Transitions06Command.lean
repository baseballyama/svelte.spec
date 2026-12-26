/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: the subcommand `transition-styles` of `svelte-model`
  (sec-annex-d-core-executable), which runs the machine of `Pkg13Transitions05.lean` over the rationals and gives the
  styles that `elValue` computes after `mount` and after each step.

  Input: that of `transition-log` with
    "texts": [[piece, ...], ...]   for each configuration the text that its `css` function returns: the pieces are
                                   strings, {"t": k} for the number k * t and {"u": k} for the number k * u
  Output: { "ops": ..., "runs": ..., "failed": ... } of `transition-log`, and
    "styles": [[[label, [[prop, value], ...]], ...], ...]   for `mount` and each step, the elements that are in the
                                   document in order, with the properties that have a value from the runs;
    "plays": [[[run, q, t1, target], ...], ...]   the runs with a `css` that play then: the elapsed fraction of the
                                   duration, and the progress at the two ends
  A number in a value is written as "a" or "a/b".
-/
import SvelteRender.Pkg13Transitions06
import SvelteRender.Pkg13Transitions05Command
import SvelteRender.Pkg13Transitions03Tree

namespace SvelteRender.Pkg13Transitions06

open Lean
open SvelteRender.Motion.Cmd (ratJ)
open SvelteRender.MotionU.Cmd (getNode getWrites getFn label)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (itsL It)

/-- A number of a value. -/
def showNum (q : Rat) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

/-- The number at the beginning of a value, and what follows it. -/
def readNum (s : String) : Option (Rat × String) :=
  let cs := s.toList
  let (neg, cs) := match cs with | '-' :: cs => (true, cs) | cs => (false, cs)
  let a := cs.takeWhile Char.isDigit
  let rest := cs.dropWhile Char.isDigit
  let nat (l : List Char) : Nat := l.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  if a.isEmpty then none else
  let (q, rest) : Rat × List Char := match rest with
    | '/' :: r =>
      let b := r.takeWhile Char.isDigit
      if b.isEmpty then ((nat a : Rat), rest) else ((nat a : Rat) / (nat b : Rat), r.dropWhile Char.isDigit)
    | _ => ((nat a : Rat), rest)
  some (if neg then -q else q, String.ofList rest)

/-- The interpolation of two values of the tests: a number followed by the same unit in both is interpolated linearly, and other values
    change in the middle. -/
def mixV (a b : Option String) (q : Rat) : Option String :=
  if q = 0 then a else if q = 1 then b else if a = b then a else
  match a.bind readNum, b.bind readNum with
  | some (x, s), some (y, s') => if s = s' then some (showNum (x + (y - x) * q) ++ s) else if q < 1/2 then a else b
  | _, _ => if q < 1/2 then a else b

/-- A piece of the text that a `css` function returns. -/
inductive Piece where
  | str (s : String)
  | t (k : Rat)
  | u (k : Rat)

/-- The text for the arguments `t` and `u`. -/
def Piece.text (t u : Rat) : Piece → String
  | .str s => s
  | .t k => showNum (k * t)
  | .u k => showNum (k * u)

/-- The `css` functions and the interpolation of an input. -/
def host (texts : List (List Piece)) : Host Rat where
  css c t u := String.join ((texts.getD c []).map (Piece.text t u))
  mix _ a b q := mixV a b q
  mix_zero _ a b := by simp [mixV]
  mix_one _ a b := by simp [mixV]

/-- Reads a piece. -/
def getPiece (j : Json) : Except String Piece :=
  match j with
  | .str s => pure (.str s)
  | _ => match j.getObjVal? "t" with
    | .ok k => do return .t (← SvelteStdlib.Cmd.getRat k)
    | .error _ => do return .u (← SvelteStdlib.Cmd.getRat (← j.getObjVal? "u"))

/-- The properties that the calls of `css` in the log of a state set. -/
def propsOf (H : Host Rat) (S : St Rat) : List String :=
  (S.log.flatMap (fun e => match S.u.run? e.run with
    | some x => ((cssOf H (fun _ => true) x.cfg e).getD []).map (·.1)
    | none => [])).eraseDups

/-- The styles of the elements in the document. -/
def stylesJ (H : Host Rat) (S : St Rat) : Json :=
  let ps := propsOf H S
  Json.arr ((itsL S.u.tree).filterMap (fun it => match it with
    | .node iid _ => some (Json.arr #[Json.str (label S.u iid), Json.arr (ps.filterMap (fun p =>
        (elValue H S none iid p).map (fun v => Json.arr #[Json.str p, Json.str v]))).toArray])
    | .lv _ => none)).toArray

/-- The runs with a `css` that play. -/
def playsJ (C : Ctx Rat) (S : St Rat) : Json :=
  Json.arr (((List.range S.u.runs.length).zip S.u.runs).filterMap (fun (r, x) => match x.phase with
    | .play tm => if x.aborted || !(C.cfg x.cfg).css then none else
        some (Json.arr #[toJson r, ratJ ((S.u.now - tm.start) / tm.dur), ratJ tm.t1, ratJ tm.target])
    | _ => none)).toArray

/-- The output of `transition-styles` for one input. -/
def runStyles (j : Json) : Except String Json := do
  let arr {α : Type} (k : String) (f : Json → Except String α) : Except String (List α) :=
    match j.getObjValAs? (Array Json) k with
    | .ok a => a.toList.mapM f
    | .error _ => pure []
  let C : Ctx Rat := {
    prog := ← arr "prog" (getNode 64)
    raws := ← arr "raws" Pkg13Transitions03.getRaw
    fns := ← arr "fns" getFn
    kf := fun d => ((d * 60 / 1000).ceil - 1).toNat }
  let H := host (← arr "texts" (fun j => do (← j.getArr?).toList.mapM getPiece))
  let env ← match j.getObjValAs? (Array Json) "env" with
    | .ok a => getWrites a
    | .error _ => pure []
  let mut S := mount C env true
  let mut styles := #[stylesJ H S]
  let mut plays := #[playsJ C S]
  for st in (← arr "steps" pure) do
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      S := flush C S (← getWrites a)
    else
      let T ← SvelteStdlib.Cmd.getRat (← st.getObjVal? "frame")
      if T < S.u.now then throw "time goes backwards"
      S := frame C S T
    styles := styles.push (stylesJ H S)
    plays := plays.push (playsJ C S)
  return (← runLog j).setObjVal! "styles" (Json.arr styles) |>.setObjVal! "plays" (Json.arr plays)

/-- The subcommand `transition-styles` (sec-annex-d-core-executable). -/
def stylesCommand : SvelteCore.Command where
  name := "transition-styles"
  summary := "the styles that the transition runs of a template give to its elements on a fake clock, with the calls " ++
    "of transition-log (input: that of transition-log with texts, or an array)"
  run j := match j with
    | .arr xs => do return Json.arr (← xs.toList.mapM runStyles).toArray
    | _ => runStyles j

end SvelteRender.Pkg13Transitions06
