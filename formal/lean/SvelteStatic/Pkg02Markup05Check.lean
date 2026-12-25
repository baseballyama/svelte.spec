/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: **the check of a component with its
  `svelte-ignore` comments** (sec-svelte-ignore, sec-svelte-ignore-scope,
  sec-svelte-ignore-evaluation, sec-text-warnings).

  `checkIgnores u js c` is what `svelte-model check-ignores` runs:

  * `rulesRaw`: the diagnostics that the rules give for `mute c`, the component whose comments are all
    empty (`rulesRaw_no_ignores`: no comment has an effect on them);
  * `bidiDiags`: `bidirectional_control_characters`, from the texts of the template and the literals of
    the JavaScript (text.warning.bidi, text.warning.bidi-js);
  * `wordWarnings`: `unknown_code` and `legacy_code` of the evaluated comments;
  * of these diagnostics, those that `suppressedB` does not suppress. Errors and the warnings of the
    parser are never suppressed (markup.ignore.parse-warnings).

  The theorems are in Pkg02Markup05Scope, Pkg02Markup05Bidi and Pkg02Markup05Reqs.
-/
import SvelteStatic.LateCommand
import SvelteStatic.Pkg02Markup05Js
import SvelteStatic.Pkg02Markup05Codes
import SvelteStatic.Pkg02Markup05Mute

namespace SvelteStatic.Pkg02Markup05

open SvelteCore SvelteStatic.Unified

/-! ## The warnings before suppression -/

/-- The input of the unified check without the answers of the oracle about `svelte-ignore` comments
    and string literals: this package decides them itself, from `JsFacts`. -/
def mutedInput (u : UInput) : UInput :=
  { u with
    «static» := { u.static with ignores := [] }
    codes := { u.codes with stringLiterals := fun _ => [], ignoreComments := fun _ => [] } }

/-- The codes that this package computes itself: `bidirectional_control_characters`
    (sec-text-warnings), `unknown_code` and `legacy_code` (sec-svelteignorecodes). -/
def ownCode (k : UCode) : Bool :=
  k == .ext .bidirectional_control_characters || k == .ext .unknown_code || k == .ext .legacy_code

/-- The diagnostics of the rules for the component without its comments (sec-diagnostic-codes). -/
def rulesRaw (u : UInput) (c : Component) : List UDiag :=
  (unifiedLate (mutedInput u) (mute c)).filter (fun d => !ownCode d.code)

/-- The static oracle of the component (sec-annex-d-static-es). -/
def stOf (u : UInput) : JsStatic := uSt u.groups u.syntax u.static

/-- The text of a chunk of a value, with its span (sec-attribute-values). -/
def chunkText : Chunk → Option (String × Span)
  | .text _ d sp => some (d, sp)
  | .expression _ _ => none

/-- The text parts of the value of an attribute or a directive, decoded (sec-attribute-values). -/
def itemTexts : AttrItem → List (String × Span)
  | .attribute a => a.value.chunkList.filterMap chunkText
  | .directive d => (d.value.elim [] AttrValue.chunkList).filterMap chunkText
  | _ => []

/-- The values that text.warning.bidi reads in a node: that of a text node, and the text parts of the
    values of the attributes of an element. -/
def nodeTexts : Node → List (String × Span)
  | .text t => [(t.data, t.span)]
  | .element e => e.attributes.flatMap itemTexts
  | _ => []

/-- The values of the template that text.warning.bidi reads. -/
def textValues (st : JsStatic) (c : Component) : List (String × Span) :=
  (fragVisits st c).flatMap (fun v => v.nodes.flatMap nodeTexts)

/-- A warning `bidirectional_control_characters` (sec-text-warnings). -/
def bidiAt (sp : Span) : UDiag := ⟨.ext .bidirectional_control_characters, sp⟩

/-- Whether text.warning.bidi-js reports a literal: a string literal or a template literal element whose
    value has one of the code points. -/
def bidiLiteral (l : JsText) : Bool :=
  (l.kind == .string || l.kind == .template) && l.value.toList.any XCtx.isBidi

/-- The warnings `bidirectional_control_characters` before suppression: one for each maximal run of the
    code points in a value of the template (text.warning.bidi), and one for each literal that has one of
    them (text.warning.bidi-js). -/
def bidiDiags (st : JsStatic) (js : JsFacts) (c : Component) : List UDiag :=
  (textValues st c).flatMap (fun p => List.replicate (XCtx.bidiRuns p.1) (bidiAt p.2)) ++
    (js.literals.filter bidiLiteral).map (fun l => bidiAt l.span)

/-- The context of the rules for the words of the HTML comments (sec-svelte-ignore-evaluation). -/
def wordCtx (u : UInput) (c : Component) : XCtx := ⟨u.ctx c, (mutedInput u).codes, u.compileOptions⟩

/-- The source text as an array, for the positions of the JavaScript comments. -/
def srcOf (c : Component) : Array Char := c.source.toList.toArray

/-- Whether SvelteIgnoreCodes is evaluated for a JavaScript comment (sec-svelte-ignore-evaluation): it
    is a `svelte-ignore` comment, and precedes a node. -/
def evaluatedB (src : Array Char) (js : JsFacts) (k : JsComment) : Bool :=
  isIgnoreComment k.data && js.targets.any (precedesB src js k)

/-- The warnings `unknown_code` and `legacy_code` before suppression (sec-svelteignorecodes): those of
    the evaluated HTML comments (`XCtx.checkIgnoreWords`) and of the evaluated JavaScript comments. -/
def wordWarnings (u : UInput) (js : JsFacts) (c : Component) : List UDiag :=
  (wordCtx u c).checkIgnoreWords.map UDiag.ofX ++
    (js.comments.filter (evaluatedB (srcOf c) js)).flatMap
      (fun k => ((wordCtx u c).wordDiags k.data k.span).map UDiag.ofX)

/-- Every diagnostic before `svelte-ignore` comments suppress some of them. The `warningFilter` option
    has been applied (options.compile.warning-filter). -/
def rawCheck (u : UInput) (js : JsFacts) (c : Component) : List UDiag :=
  rulesRaw u c ++ (bidiDiags (stOf u) js c ++ wordWarnings u js c).filter
    (fun d => !u.filtered.contains d.code.name)

/-! ## Suppression -/

/-- The codes of the warnings that the compiler emits while it parses (markup.ignore.parse-warnings). -/
def parseCode (k : UCode) : Bool :=
  k == .ext .element_implicitly_closed || k == .base .svelte_element_invalid_this ||
    k == .base .script_unknown_attribute

/-- Whether a comment with the data `data` is a `svelte-ignore` comment that ignores `code`. -/
def namesB (runes : Bool) (code data : String) : Bool :=
  isIgnoreComment data && (Ctx.ignoreCodes runes data).contains code

/-- Whether a node is a comment or a text node (sec-svelte-ignore-scope). -/
def triviaB : Node → Bool
  | .comment _ | .text _ => true
  | _ => false

/-- Whether an HTML comment suppresses `code` for a warning at `sp`, by markup.ignore.suppress: `sp` lies
    within a node that has the code among its ignored or inherited codes (`Ctx.nodeIgnores`). -/
def nodeB (x : Ctx) (code : String) (sp : Span) : Bool :=
  x.visits.any (fun v => v.nodes.zipIdx.any (fun p =>
    !triviaB p.1 && (nodeSpan p.1).contains sp && (x.nodeIgnores v p.2).contains code))

/-- Whether an HTML comment suppresses the bidirectional characters of the text node at `sp`
    (text.warning.bidi-ignore): any comment before the text node in its fragment. -/
def textB (x : Ctx) (code : String) (sp : Span) : Bool :=
  code == "bidirectional_control_characters" &&
    x.visits.any (fun v => v.nodes.zipIdx.any (fun p =>
      (match p.1 with | .text t => t.span == sp | _ => false) &&
        (XCtx.commentsBefore v p.2).any (namesB x.runes code)))

/-- Whether the comment before a top-level `script` element suppresses `code` for a warning at `sp`
    (markup.ignore.script-element, ScriptIgnoreComment). -/
def scriptB (x : Ctx) (code : String) (sp : Span) : Bool :=
  x.c.scripts.any (fun s => s.content.span.contains sp &&
    (scriptIgnoreComment x.c s).any (namesB x.runes code))

/-- Whether a JavaScript comment suppresses `code` for a warning at `sp` (markup.ignore.script): the
    comment precedes a node that contains `sp`. -/
def jsB (runes : Bool) (src : Array Char) (js : JsFacts) (code : String) (sp : Span) : Bool :=
  js.comments.any (fun k => namesB runes code k.data &&
    js.targets.any (fun n => n.contains sp && precedesB src js k n))

/-- Whether a `svelte-ignore` comment suppresses `code` at `sp` (sec-svelte-ignore-scope). -/
def suppressedB (u : UInput) (js : JsFacts) (c : Component) (code : String) (sp : Span) : Bool :=
  nodeB (u.ctx c) code sp || textB (u.ctx c) code sp || scriptB (u.ctx c) code sp ||
    jsB (u.ctx c).runes (srcOf c) js code sp

/-- Whether a diagnostic is reported: an error, a warning of the parser
    (markup.ignore.parse-warnings), or a warning that no `svelte-ignore` comment suppresses. -/
def keptB (u : UInput) (js : JsFacts) (c : Component) (d : UDiag) : Bool :=
  d.severity == .error || parseCode d.code || !suppressedB u js c (codeName d.code) d.span

/-- **The check of a component with its `svelte-ignore` comments** (sec-svelte-ignore,
    sec-text-warnings, sec-diagnostic-codes). -/
def checkIgnores (u : UInput) (js : JsFacts) (c : Component) : List UDiag :=
  (rawCheck u js c).filter (keptB u js c)

/-! ## The rules see no comment -/

theorem uSt_muted (u : UInput) (sp : Span) : (uSt u.groups u.syntax (mutedInput u).static).ignores sp = [] := by
  rfl

/-- **`rulesRaw` has the warnings before any suppression**: in the context that its rules use, no node
    has ignored or inherited codes, and no comment of the scripts suppresses a code
    (sec-svelte-ignore-scope). -/
theorem rulesRaw_no_ignores (u : UInput) (c : Component) :
    (∀ v ∈ ((mutedInput u).ctx (mute c)).visits, v.ignores = [] ∧
      ∀ i, ((mutedInput u).ctx (mute c)).nodeIgnores v i = []) ∧
    ∀ sp, ((mutedInput u).ctx (mute c)).scriptIgnoreCodes sp = [] :=
  ⟨fun _ hv => ⟨(mute_visits hv).1, fun i => (mute_visits hv).2.2 _ i⟩,
    mute_scriptCodes rfl (fun sp => uSt_muted u sp)⟩

/-- **What a comment says has no effect on `rulesRaw`**: two components that differ only in the data of
    the comments of their templates have the same diagnostics before suppression. -/
theorem rulesRaw_comments (u : UInput) {c c' : Component} (h : mute c = mute c') :
    rulesRaw u c = rulesRaw u c' := by
  unfold rulesRaw; rw [h]

end SvelteStatic.Pkg02Markup05
