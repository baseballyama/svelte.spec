/-
  Annex D.5 (SvelteStatic): the subcommand `check-es` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-es): `check` with the answers about the
  inside of JavaScript fragments computed by the scope analysis of `SvelteStatic/EsScope.lean`
  from the ECMAScript syntax trees of the fragments, instead of being read from the oracle tables.

  Input: one object, or an array of objects, with the fields of the input of `check`
  (`component`, `syntax`, `static`, `options`) and `es`: the groups of the analysis, each
  `{"roots": [Es], "span": Span}` (the syntax trees of a script, or of one template expression,
  pattern, parameter list or declaration, and the span they cover). For every fragment of the
  syntax table that a group covers, the declarations, references and top-level `await` of
  `JsSyntax`, and the scopes of declarations, names of class expressions, `for await`
  statements, assignment targets, labelled statements and arrow functions with `await` of
  `JsStatic`, are those of the analysis; the other answers (shapes, top-level items, sites,
  bound names, comments, Unicode) stay those of the tables. Output: `{"mode", "diagnostics",
  "covered", "syntax", "static"}`: the result of `check` on the derived oracle, the number of
  fragments covered, and the derived answers for the covered fragments.
-/
import SvelteStatic.EsScope
import SvelteStatic.Command

namespace SvelteStatic

open SvelteCore

namespace Es

/-- A group of the analysis: the syntax trees that share one outer scope and the span they
    cover (sec-annex-d-static-es). -/
structure Group where
  roots : List Es
  span : Span
deriving Lean.FromJson, Lean.ToJson

/-- Whether the fragment with span `f` belongs to the group with span `g`: one span contains the
    other, or they overlap (the span of a parenthesized template expression includes the
    parentheses around the root of its group). (sec-annex-d-static-javascript) -/
def covers (g f : Span) : Bool :=
  within g f || within f g || (g.start < f.stop && f.start < g.stop)

/-- The analysed group that covers a fragment, with its items. (sec-annex-d-static-javascript) -/
def groupFor (gs : List (Group × List Item)) (f : Span) : Option (Group × List Item) :=
  gs.find? (fun (g, _) => covers g.span f)

/-- The answers of `JsSyntax` for one fragment from the analysis (sec-annex-d-static-es). -/
def fragmentEntry (A : List Item) (e : FragmentEntry) : FragmentEntry :=
  { e with declarations := fragDeclarations A e.span, references := fragReferences A e.span,
           topLevelAwait := fragAwait A e.span false }

/-- The answers of `JsSyntax` for one fragment with the conventions of
    tools/lean-check/convert.js (`fragDeclarationsConvert`, `fragReferencesConvert`), only to
    report those deviations in the differential test (sec-annex-d-static-es-differential). -/
def fragmentEntryConvert (A : List Item) (e : FragmentEntry) : FragmentEntry :=
  { e with declarations := fragDeclarationsConvert A e.span,
           references := fragReferencesConvert A e.span, topLevelAwait := fragAwait A e.span false }

/-- The syntax table with the answers of the analysis for the covered fragments
    (sec-annex-d-static-es). -/
def deriveSyntax (gs : List (Group × List Item)) (t : SyntaxTable) : SyntaxTable :=
  { t with fragments := t.fragments.map (fun e =>
      match groupFor gs e.span with
      | some (_, A) => fragmentEntry A e
      | none => e) }

/-- Whether the store name of `n` (`n` without its `$`) resolves from the context `c` to a binding
    declared inside the fragments (`RefSite.storeNameLocal`, store.sub.scoped). -/
def storeLocal (A : List Item) (n : String) (c : Ctx) : Bool :=
  (resolveIn (decls A) c.chain (dropChars n 1)).any (fun d => d.scope.tag != .outer)

/-- The syntactic context of the name of a class expression as a reference
    (scope.dollar.class-expression: "a reference with that name at that position"): no member
    access or call is around it, and `storeLocal` says whether its store name is a local binding. -/
def classSites (A : List Item) : List SiteEntry :=
  A.filterMap fun
    | .classExpr n sp c => some ⟨sp, ⟨[], .other, storeLocal A n c, false⟩⟩
    | _ => none

/-- The static table with the answers of the analysis for the covered fragments
    (sec-annex-d-static-es): the contexts of the names of class expressions, the scope of every declaration of a group (numbered apart for each
    group), the names of class expressions, `for await` statements, assignment targets and `$`
    labels of each covered fragment, and the arrow functions of the groups whose body has an
    `await`. -/
def deriveStatic (gs : List (Group × List Item)) (t : SyntaxTable) (s : StaticTable) :
    StaticTable :=
  let covered := t.fragments.filter (fun e => (groupFor gs e.span).isSome)
  let inGroups (sp : Span) := (groupFor gs sp).isSome
  -- the scopes of group `k` are numbered after those of the groups before it
  let offsets := (gs.map (fun (_, A) => (scopeList A).length)).foldl
    (fun (acc : List Nat) n => acc ++ [acc.getLastD 0 + n]) [0]
  let scopes := (gs.zipIdx.flatMap fun ((_, A), k) =>
    (decls A).map (fun d => ScopeEntry.mk d.sp (offsets.getD k 0 + scopeNumber A d.scope)))
  let perFrag {α : Type} (f : List Item → Span → α) : List (FragmentEntry × α) :=
    covered.filterMap (fun e => (groupFor gs e.span).map (fun (_, A) => (e, f A e.span)))
  { s with
    sites := gs.flatMap (fun (_, A) => classSites A) ++ s.sites
    scopes := s.scopes.filter (fun e => !inGroups e.span) ++ scopes
    classNames := s.classNames.filter (fun e => !inGroups e.span) ++
      (perFrag fragClassNames).filterMap (fun (e, ns) =>
        if ns.isEmpty then none else some ⟨e.kind, e.span, ns⟩)
    forAwaits := s.forAwaits.filter (fun e => !inGroups e.span) ++
      (perFrag (fun A f => fragAwait A f true)).filterMap (fun (e, b) =>
        if b then some ⟨e.kind, e.span⟩ else none)
    assigns := s.assigns.filter (fun e => !inGroups e.span) ++
      (perFrag fragAssignTargets).filterMap (fun (e, ns) =>
        if ns.isEmpty then none else some ⟨e.kind, e.span, ns⟩)
    labels := s.labels.filter (fun e => !inGroups e.span) ++
      (perFrag fragLabels).filterMap (fun (e, ls) =>
        if ls.isEmpty then none else some ⟨e.kind, e.span, ls⟩)
    arrowAwaits := s.arrowAwaits.filter (fun e => !inGroups e.span) ++
      (gs.flatMap (fun (_, A) => arrowAwaits A)).map (fun sp => ⟨.expression, sp⟩) }

/-- `check` on the oracle derived from the analysis of the groups (sec-annex-d-static-es). -/
def checkEs (gs : List Group) (t : SyntaxTable) (s : StaticTable) (o : CheckOptions)
    (c : Component) : List Diagnostic :=
  let an := gs.map (fun g => (g, analyze g.roots))
  check (deriveSyntax an t).toJsSyntax (deriveStatic an t s).toJsStatic o c

/-- The output of `check-es` for one input, with the diagnostics of `diags` (`checkScoped`,
    ScopedCommand.lean, or `check`). (sec-annex-d-static-es) -/
def runEsOne (diags : JsSyntax → JsStatic → CheckOptions → Component → List Diagnostic) (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let gs : List Group ← match j.getObjVal? "es" with
    | .ok Lean.Json.null | .error _ => pure []
    | .ok v => Lean.fromJson? v
  let an := gs.map (fun g => (g, analyze g.roots))
  let t := deriveSyntax an i.«syntax»
  let s := deriveStatic an i.«syntax» i.«static»
  let syn := t.toJsSyntax
  let st := s.toJsStatic
  let ds := diags syn st i.options i.component ++
    localConstDiags (an.flatMap fun (_, A) => localConstSpans A)
  let covered := i.«syntax».fragments.filter (fun e => (groupFor an e.span).isSome)
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st i.options i.component)),
     ("diagnostics", Lean.Json.arr (ds.map Diagnostic.toJson).toArray),
     ("covered", Lean.toJson covered.length),
     ("syntax", Lean.toJson (t.fragments.filter (fun e => (groupFor an e.span).isSome))),
     ("syntaxConvert", Lean.toJson (i.«syntax».fragments.filterMap (fun e =>
        (groupFor an e.span).map (fun (_, A) => fragmentEntryConvert A e)))),
     ("static", Lean.toJson s)]

end Es

end SvelteStatic
