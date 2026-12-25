/-
  Annex D.4 (SvelteSyntax), work package 00-front-02: the command `svelte-model identifier`, which
  runs the interpreter of Match on the nonterminal `Identifier` of the generated grammar
  (sec-identifier-syntax). `accepts_iff` states what it writes. The generator
  tools/lean-packages/00-front-02.js takes its cases from it.
-/
import SvelteSyntax.Pkg00Front02Sites

namespace SvelteSyntax.Pkg00Front02

open Lean

/-- `svelte-model identifier` (sec-annex-d-core-executable): input `{names, idStart, idContinue}`,
    the UTF-16 code units of each source text and the code points outside ASCII that have the
    properties `ID_Start` and `ID_Continue` (sec-external-unicode); output `{words, names}`, the words
    of `IdentifierReservedWord` and, for each source text, whether it is an identifier (`accepts`) and
    where the match of `Identifier` ends (`stopOf`), or null if it fails. -/
def identifierCommand : SvelteCore.Command where
  name := "identifier"
  summary := "Match of Identifier on source texts (sec-identifier, Annex D.4); input {names, idStart, idContinue}"
  run j := do
    let names ← j.getObjValAs? (List (List Nat)) "names"
    let U := Unicode.ofLists (← j.getObjValAs? (List Nat) "idStart")
      (← j.getObjValAs? (List Nat) "idContinue")
    return Json.mkObj [("words", toJson words),
      ("names", toJson (names.map fun us =>
        Json.mkObj [("accepted", toJson (accepts U us)), ("stop", toJson (stopOf U us))]))]

end SvelteSyntax.Pkg00Front02
