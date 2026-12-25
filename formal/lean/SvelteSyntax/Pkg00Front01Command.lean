/-
  Annex D.4 (SvelteSyntax), work package 00-front-01: the command `svelte-model white-space`,
  which writes the white space code points of a range as the interpreter of Match finds them on
  the nonterminal `__` of the generated grammar (sec-white-space-syntax). `mem_points` states what
  it writes. The generator tools/lean-packages/00-front-01.js takes its cases from it.
-/
import SvelteSyntax.Pkg00Front01

namespace SvelteSyntax.Pkg00Front01

open Lean

/-- `svelte-model white-space` (sec-annex-d-core-executable): input `{from, count}`, output the
    array `points from count` (sec-white-space). -/
def whiteSpaceCommand : SvelteCore.Command where
  name := "white-space"
  summary := "the code points of a range that __ matches (sec-white-space, Annex D.4); input {from, count}"
  run j := do
    let lo ← j.getObjValAs? Nat "from"
    let n ← j.getObjValAs? Nat "count"
    return toJson (points lo n)

end SvelteSyntax.Pkg00Front01
