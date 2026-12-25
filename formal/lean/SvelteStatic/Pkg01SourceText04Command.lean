/-
  Annex D.5 (SvelteStatic), package 01-source-text-04: the subcommand `module-source` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-static-modules).

  Input: one object, or an array of objects, with `source` (the code points of the source text of a
  Svelte module), `js` and `ts` (the answers of the ECMAScript parser for the text without a leading
  U+FEFF, with [TS] false and true: `null`, or `{statements, span, side}`), `compileOptions` and
  `filtered` (the codes that warningFilter removes).

  Output: `result`, that of `earlyModule`: `{"optionsError"}`, `{"syntaxError"}` or `{"checked"}`;
  and, for a module that is checked, the hypotheses and the statements of the theorems evaluated
  on the input:
  `refsApart`, `declsApart` (`RefsApart`, `DeclsApart`); `exports`, for each export its name, its
  span, and whether its binding is a derived or a reassigned state (`BadExport`);
  `runesIgnored` (`runes_option`), `labelsIgnored` (`label_ordinary`), `plainKept` (`export_neutral`
  for all statements at once, when no export is bad), `derivedAwait` (whether a call of `$derived` has
  an `await`) and `awaitsKept` (`await_accepted`).
-/
import SvelteStatic.Pkg01SourceText04
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg01SourceText04

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y
open SvelteStatic.Pkg01SourceText01 (Strip)

/-- Evaluates `RefsApart` (source.module.dollar-global). -/
def refsApart (s : ModuleSyntax) : Bool :=
  let A := analyze s.roots
  decide ((refs A).map (·.sp)).Nodup && A.all fun
    | .classExpr _ sp _ => (refs A).all fun r => r.sp != sp
    | _ => true

theorem refsApart_iff (s : ModuleSyntax) : refsApart s = true ↔ RefsApart s := by
  unfold refsApart RefsApart
  dsimp only
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun _ => ⟨fun h r hr n cx hm => ?_, fun h it hit => ?_⟩
  · have := h _ hm
    simp only [List.all_eq_true, bne_iff_ne] at this
    exact this r hr rfl
  · split
    · rename_i n sp cx
      simp only [List.all_eq_true, bne_iff_ne]
      exact fun r hr e => h r hr n cx (e ▸ hit)
    · rfl

/-- Evaluates `BadExport` (source.module.derived-invalid-export, source.module.state-invalid-export). -/
def badExport (s : ModuleSyntax) (i : Ident) : Bool := (exportDiag s.roots i).isSome

theorem badExport_iff (s : ModuleSyntax) (i : Ident) : badExport s i = true ↔ BadExport s i.name := by
  unfold badExport
  constructor
  · intro h
    refine Classical.byContradiction fun hb => ?_
    rw [exportDiag_none hb] at h; cases h
  · rintro ⟨d, h1, h2 | ⟨h2, h3⟩⟩
    · rw [(exportDiag_derived s i i.span).mpr ⟨rfl, d, h1, h2⟩]; rfl
    · rw [(exportDiag_state s i i.span).mpr ⟨rfl, d, h1, h2, h3⟩]; rfl

/-- A module of the parser oracle in JSON (sec-annex-d-core-executable). -/
def ModuleSyntax.ofJson (j : Lean.Json) : Except String ModuleSyntax := do
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  return ⟨← j.getObjValAs? (List ModuleStatement) "statements", ← j.getObjValAs? Span "span", side⟩

/-- An answer of the parser oracle: `null` for a text that it rejects. -/
def answer (j : Lean.Json) (key : String) : Except String (Option ModuleSyntax) :=
  match j.getObjVal? key with
  | .ok Lean.Json.null | .error _ => .ok none
  | .ok v => some <$> ModuleSyntax.ofJson v

/-- The output of `module-source` for one input (sec-annex-d-static-modules). -/
def runModuleSource (j : Lean.Json) : Except String Lean.Json := do
  let source : List Nat ← j.getObjValAs? (List Nat) "source"
  let js ← answer j "js"
  let ts ← answer j "ts"
  let co : OptValue ← fieldD j "compileOptions" (.object [])
  let filtered : List String ← fieldD j "filtered" []
  let text := if source.head? = some 0xFEFF then source.tail else source
  let parse : ModuleParser := fun t input => if input == text then (if t then ts else js) else none
  let str (l : List UDiag) := l.map fun d => d.toJson.compress
  let res (r : EarlyModule) : Lean.Json := match r with
    | .optionsError e => Lean.Json.mkObj [("optionsError", Lean.toJson (AnyCode.ext e).name)]
    | .syntaxError c => Lean.Json.mkObj [("syntaxError", Lean.toJson c)]
    | .checked ds => Lean.Json.mkObj [("checked", Lean.Json.arr (ds.map UDiag.toJson).toArray)]
  let r := earlyModule parse source co filtered
  let withRunes (b : Bool) : OptValue := match co with
    | .object ps => .object (⟨"runes", .bool b⟩ :: ps)
    | v => v
  let runesIgnored := [true, false].all fun b =>
    (res (earlyModule parse source (withRunes b) filtered)).compress == (res r).compress
  let more : List (String × Lean.Json) := match r, js with
    | .checked _, some s =>
      let base := str (s.check co filtered)
      let ids := s.input.exports
      let anyBad := ids.any (badExport s)
      let plain : ModuleSyntax := { s with statements := s.statements.map fun st => .plain st.tree }
      let unlabelled : ModuleSyntax := { s with statements := s.statements.map (·.unlabel) }
      let hasAwait := !(derivedAwaitSpans s.roots).isEmpty
      let asyncOn := (co.get "experimental").get "async" == .bool true
      let kept (k : Strip) := str ((s.strip k).check co filtered) == base
      [("refsApart", Lean.toJson (refsApart s)),
       ("declsApart", Lean.toJson (decide ((decls (analyze s.roots)).map (·.sp)).Nodup)),
       ("exports", Lean.Json.arr (ids.map fun i => Lean.Json.mkObj [("name", Lean.toJson i.name),
         ("start", Lean.toJson i.span.start), ("bad", Lean.toJson (badExport s i))]).toArray),
       ("labelsIgnored", Lean.toJson (str (unlabelled.check co filtered) == base)),
       ("plainKept", Lean.toJson (anyBad || str (plain.check co filtered) == base)),
       ("derivedAwait", Lean.toJson hasAwait),
       ("awaitsKept", Lean.toJson ((hasAwait && !asyncOn) || (kept .all && kept .forAwait)))]
    | _, _ => []
  return Lean.Json.mkObj ([("result", res r), ("runesIgnored", Lean.toJson runesIgnored)] ++ more)

/-- The subcommand `module-source` (sec-annex-d-static-modules). -/
def moduleSourceCommand : Command where
  name := "module-source"
  summary := "the early phase of a Svelte module, from its source text, the answers of the " ++
    "ECMAScript parser and the compile options to the result (Annex D.5, package 01-source-text-04)"
  run := runEach runModuleSource

end SvelteStatic.Pkg01SourceText04
