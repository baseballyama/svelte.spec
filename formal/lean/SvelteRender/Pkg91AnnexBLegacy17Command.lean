/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-17: the subcommand `let-modes` of `svelte-model`
  (sec-annex-d-core-executable): components with `let:` directives, compiled and run in their modes.

  Input: an object, or an array of objects, `{"comps": [Component, ...], "clicks": [n, ...]}`. A component is
  `{"check": CheckInput, "props": [name, ...], "state": [[name, expression], ...], "uses": [[name, number], ...],
  "fragment": [Node, ...]}`: the input of `check` for its source text; the names of its props, the state variables
  of its script and the numbers of its components as for `slot-lets`; and, optionally, another template for the
  run, in which a mutation `o.n = 2` is written as the assignment of an object with the other property (the model
  has values, not references).

  `compile` rejects a component with a compile error (`check`), gives it the mode of DetermineComponentMode, and
  marks its scopes with it (`mark`). The run is the implementation with signals (`step`), which runs only the
  effects that are dirty.

  Output: `modes`, whether each component is in runes mode; `warnings`, the codes of the compile warnings of all
  components; `server` and `steps` as for `slot-lets`.
-/
import SvelteRender.Pkg91AnnexBLegacy17Reqs
import SvelteRender.Pkg91AnnexBLegacy12Command
import SvelteStatic.Command

namespace SvelteRender.Pkg91AnnexBLegacy17.Cmd

open Lean SvelteCore SvelteRender.Tiny
open Pkg91AnnexBLegacy12
open Pkg91AnnexBLegacy12.Cmd (ops frag buttonsL htmlL errOut fuel)
open Pkg10TemplateTags06.Cmd (rdText assignments)

/-- The equality of the values of the tiny language, which have no identity: every object is another one, so who
    reads an object is told of every evaluation. -/
def eqs : Eqs TV where
  strict a b := match a, b with
    | .undef, .undef | .null, .null => true
    | .bool x, .bool y => x == y
    | .num x, .num y => x == y
    | .str x, .str y => x == y
    | _, _ => false
  isObj v := match v with | .arr _ | .obj _ | .host _ | .intr _ => true | _ => false
  nan _ := false
  inner _ _ := false

theorem eqs_strict (a b : TV) (h : eqs.strict a b = true) : a = b := by
  unfold eqs at h
  dsimp only at h
  split at h <;> simp_all

/-- `eqs` satisfies the hypotheses of the theorems. -/
theorem eqs_lawful : eqs.Lawful := ⟨fun a b h _ => eqs_strict a b h, fun _ _ h => by simp [eqs] at h⟩

/-- A component of the input. -/
structure CompIn where
  «check» : SvelteStatic.CheckInput
  props : List String := []
  state : List (String × String) := []
  uses : List (String × Nat) := []
  fragment : Option Fragment := none
deriving FromJson

/-- The input of `let-modes`. -/
structure Input where
  comps : List CompIn
  clicks : List Nat := []
deriving FromJson

/-- The mode of a component (sec-determinecomponentmode). -/
def CompIn.runes (c : CompIn) : Bool :=
  SvelteStatic.determineMode c.check.syntax.toJsSyntax c.check.static.toJsStatic c.check.options
    c.check.component == .runes

/-- The diagnostics of a component. -/
def CompIn.diags (c : CompIn) : List SvelteStatic.Diagnostic :=
  SvelteStatic.check c.check.syntax.toJsSyntax c.check.static.toJsStatic c.check.options c.check.component

/-- A template without the white space at its start and at its end, which is removed
    (markup.whitespace.trim-edges). -/
def trimEnds (ns : List (Nd TV)) : List (Nd TV) :=
  let ws : Nd TV → Bool := fun | .text s => blank s | _ => false
  ((ns.dropWhile ws).reverse.dropWhile ws).reverse

/-- Compile a component: it has no compile error; its scopes have the mark of its mode. -/
def compile (c : CompIn) : Except String (Comp TV) :=
  if !(SvelteStatic.errors c.diags).isEmpty then
    throw s!"compile errors: {(SvelteStatic.errors c.diags).map (·.code.name)}"
  else do
    let state ← c.state.mapM (fun (x, s) => do pure (x, ← rdText s))
    let tmpl ← frag c.uses fuel true (c.fragment.getD c.check.component.fragment)
    pure (mark ⟨c.runes, c.props, state, trimEnds tmpl⟩)

/-- **legacy.let.runes-mode**: a component that compiles has no compile error, and the generated component is marked
    with the mode of its source text; so (`mark_mode`) the deriveds of its `let:` directives have the equality of
    this mode. -/
theorem compile_mode {c : CompIn} {C : Comp TV} (h : compile c = .ok C) :
    SvelteStatic.errors c.diags = [] ∧ ∃ D : Comp TV, C = mark D ∧
      (D.runes = true ↔ SvelteStatic.determineMode c.check.syntax.toJsSyntax c.check.static.toJsStatic
        c.check.options c.check.component = .runes) := by
  unfold compile at h
  split at h
  · cases h
  · rename_i he
    refine ⟨by simpa using he, ?_⟩
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        refine ⟨_, rfl, ?_⟩
        simp only [CompIn.runes]
        cases SvelteStatic.determineMode c.check.syntax.toJsSyntax c.check.static.toJsStatic c.check.options
          c.check.component <;> decide

/-- Compile the program, mount it (`mL`), and for each click assign and flush (`step`); and the server output. -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let P ← inp.comps.mapM compile
  let codes := inp.comps.flatMap fun c => (SvelteStatic.warnings c.diags).map (Json.str ·.code.name)
  let out (server : Json) (steps : Array Json) := Json.mkObj
    [("modes", Json.arr (inp.comps.map (Json.bool ·.runes)).toArray), ("warnings", Json.arr codes.toArray),
      ("server", server), ("steps", Json.arr steps)]
  let server := match sL ops P fuel Sc.top (root []) [] with
    | .ok (o, _) => Json.str (htmlL o)
    | .error e => errOut e
  match mL ops P fuel Sc.top (root []) ⟨[], 0⟩ with
  | .error e => return out server #[errOut e]
  | .ok (xs0, st0) =>
    let mut xs := xs0
    let mut st := st0
    let mut steps := #[Json.str (htmlL (viewL xs))]
    for c in inp.clicks do
      let some (env, acts) := (buttonsL xs)[c]? | throw s!"there is no button {c}"
      let ws ← assignments env acts st.cells
      match step ops P eqs fuel (fun _ => false) Sc.top (root []) xs st ws with
      | .ok (xs', st') =>
        steps := steps.push (Json.str (htmlL (viewL xs')))
        xs := xs'
        st := st'
      | .error e =>
        steps := steps.push (errOut e)
        break
    return out server steps

/-- The hypothesis `Intact` holds for every step of the command. -/
theorem cmd_intact {P : List (Comp TV)} {props : List (Attr TV)} (xs : List (In TV)) (σ0 σ1 : List TV) :
    Intact ops P eqs props xs σ0 σ1 := intact_of eqs_strict xs σ0 σ1

/-- The subcommand `let-modes`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "let-modes"
  summary := "components with let: directives, compiled in the mode of their source text and run with signals " ++
    "whose equality depends on the mode (input: {comps, clicks}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteRender.Pkg91AnnexBLegacy17.Cmd
