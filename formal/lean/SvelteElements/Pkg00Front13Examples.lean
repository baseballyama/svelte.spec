/-
  Annex D.12 (SvelteElements), work package 00-front-13: the hypotheses of the theorems can be satisfied, and what
  `session` gives for small sources. The component is

    <p is="a"></p><p is="a" className="b"></p>
    <style>p { } q { }</style>

  without and with a comment before the style element that ignores `css_unused_selector`, and the module is
  `let a = $state(1); let b = a;`.
-/
import SvelteElements.Pkg00Front13

namespace SvelteElements.Pkg00Front13.Examples

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg00Front13
open SvelteElements.Pkg01SourceText11 (PVal)

def attr (name value : String) (a : Nat) : AttrItem :=
  .attribute { name, nameSpan := ⟨a, a + name.length⟩, span := ⟨a, a + name.length + value.length + 3⟩
               value := .chunks .double [.text value value ⟨a + name.length + 2, a + name.length + 2 + value.length⟩] }

def p (as : List AttrItem) (a b : Nat) : Node :=
  .element { form := .regular, name := "p", nameSpan := ⟨a + 1, a + 2⟩, attributes := as, children := [],
             ending := .endTag, span := ⟨a, b⟩ }

/-- The rule of one type selector at `a`. -/
def rule (name : String) (a : Nat) : CssNode :=
  .rule (.mk (.mk [.mk [.mk none [.type name none ⟨a, a + 1⟩] ⟨a, a + 1⟩] ⟨a, a + 1⟩] ⟨a, a + 1⟩) [] ⟨a, a + 5⟩)

def comment (data : String) : Node := .comment { data, span := ⟨43, 50⟩ }

def comp (before : List Node) : Component :=
  { source := "", ts := false, scripts := [], options := []
    styles := [{ span := ⟨50, 80⟩, attributes := [], content := ⟨57, 70⟩, sheet := ⟨[rule "p" 57, rule "q" 63], ⟨57, 70⟩⟩ }]
    fragment := [p [attr "is" "a" 3] 0 14, p [attr "is" "a" 17, attr "className" "b" 24] 14 43] ++ before }

def options (ps : List (String × PVal)) : PVal := .object (ps.map fun p => ⟨p.1, p.2⟩)

def u : UInput :=
  { «syntax» := { externals := [], fragments := [] }, «static» := { bound := [], sites := [] }
    codes := ({} : CodesTable).toJsCodes, compileOptions := .undefined }

def job (o : PVal) (before : List Node := []) : Job :=
  .component { input := { u, options := o, filename := "main.svelte" }, js := {}, component := comp before }

def modul (o : PVal) : Job :=
  let init : Es := .call (.ident "$state" ⟨8, 14⟩) [.lit (.number "1") ⟨15, 16⟩] false ⟨8, 17⟩
  let decl (n : String) (a : Nat) (i : Es) (s : Span) : Es :=
    .varDecl .let_ [.declarator (.ident n ⟨a, a + 1⟩) [i] ⟨a, s.stop⟩] s
  .module { input := { m := { roots := [decl "a" 4 init ⟨0, 18⟩, decl "b" 23 (.ident "a" ⟨27, 28⟩) ⟨19, 29⟩]
                              span := ⟨0, 29⟩, exports := [] }
                       side := {}, options := o, filename := "main.svelte.js" }
            source := "let a = $state(1); let b = a;", js := {} }

def accessors : PVal := options [("accessors", .value (.bool false)), ("hydratable", .value (.bool true))]

/-- The codes of the accepted sources of a compiler instance. -/
def codes (once : Bool) (jobs : List Job) : List (Option (List String)) :=
  (session { once } [] jobs).map fun
    | .accepted ws => some (ws.map (·.1))
    | _ => none

/-- One warning for each of the two attributes `is`, one for `className`, and one for the selector `q`. -/
def expected : List String :=
  ["attribute_avoid_is", "attribute_invalid_property_name", "attribute_avoid_is", "css_unused_selector"]

#guard (codes true [job (options [])]).map (·.map (·.mergeSort)) = [some (expected.mergeSort)]

/-! css.unused.ignore: the comment before the style element. -/
#guard (codes true [job (options []) [comment "svelte-ignore css_unused_selector"]]).map (·.map (·.contains "css_unused_selector")) =
  [some false]

/-! A compiler instance that emits the warnings about compile options once, and one that emits them for every
compilation. A module compilation has no warning about these options. -/
#guard ((codes true [modul accessors, job accessors, job accessors]).map (·.map (·.length))) = [some 1, some 6, some 4]
#guard ((codes false [modul accessors, job accessors, job accessors]).map (·.map (·.length))) = [some 1, some 6, some 6]
#guard codes true [modul accessors] = [some ["state_referenced_locally"]]

/-- options.compile.warning-filter -/
def filter (k : String) : PVal := options [("warningFilter", .fn fun v => match v.get "code" with
  | .string s => .bool (s ≠ k)
  | _ => .bool true)]
#guard codes true [job (filter "attribute_avoid_is")] =
  [some ["attribute_invalid_property_name", "css_unused_selector"]]

/-- An options object with a fault. -/
def bad : PVal := options [("nonsense", .value (.bool true))]
#guard codes true [job bad, modul bad] = [none, none]

/-! An occurrence that is not reported, because the options are invalid or `warningFilter` rejects the warning, counts
or not (`Policy.counts`). -/
def fails : PVal := options [("accessors", .value (.string "yes"))]
def quietly : PVal := options [("accessors", .value (.bool true)), ("warningFilter", .fn fun _ => .bool false)]
def onlyAccessors : PVal := options [("accessors", .value (.bool true))]
def warned (counts : Bool) (first : PVal) : List (Option Bool) :=
  (session ⟨true, fun _ _ => counts⟩ [] [job first, job onlyAccessors]).map fun
    | .accepted ws => some (ws.any (·.1 = "options_deprecated_accessors"))
    | _ => none
#guard warned false fails = [none, some true]
#guard warned true fails = [none, some false]
#guard warned false quietly = [some false, some true]
#guard warned true quietly = [some false, some false]
#guard warned false onlyAccessors = [some true, some false]

/-! ## The hypotheses of the theorems -/

/-- `wellFormed` and `Distinct` (`raw_times`, `css_times`). -/
example : wellFormed u (comp []) = true := by decide +kernel
#guard decide (SvelteStyle.Pkg17Styling05.Distinct (sheetOf (comp [])))

/-- `Used`, and an accepted compilation (`session_warnings`, `no_other`, `options_once`, `options_reported`). -/
theorem occurs : noSpan ∈ optionOcc false (job accessors).object "options_deprecated_accessors" :=
  mem_occ.mpr ⟨("accessors", "options_deprecated_accessors"), by simp [optionRules],
    ⟨rfl, .inr ⟨by decide, by intro h; cases h⟩⟩, rfl⟩
#guard (job accessors).accepts
example : Used ⟨true, fun _ _ => true⟩ (job accessors) "options_deprecated_accessors" := ⟨occurs, .inr rfl⟩
example : Passes (job accessors).options (job accessors).extra ("options_deprecated_accessors", noSpan) := by
  intro f h; cases h
/-- Whether the source `n` of a compiler instance is accepted. -/
def accepts (jobs : List Job) (n : Nat) : Bool :=
  match (session { once := true } [] jobs)[n]? with | some (.accepted _) => true | _ => false
#guard accepts [modul (options [])] 0
#guard accepts [job accessors, job (options [])] 1

end SvelteElements.Pkg00Front13.Examples
