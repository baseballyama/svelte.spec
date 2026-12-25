/-
  Annex D.3 (SvelteStatic), package 01-source-text-03: the hypotheses of the theorems of the package
  can be satisfied together, on one component:

    <script module>
      export const d = $derived(1);
      let s = $state(1);
      export { s, a as b, nope };
      export { d } from './x.js';
      export var v = 1;
    </script>
    <script>
      s = 2;
      export let p = 1;
      import 'svelte/internal/client';
      import { afterUpdate as u } from 'svelte';
    </script>
    {#snippet a()}{/snippet}

  Every example applies a theorem of the package, so that it also shows what the theorem decides.
-/
import SvelteStatic.Pkg01SourceText03Scope
import SvelteStatic.Pkg01SourceText03Targets

namespace SvelteStatic.Pkg01SourceText03.Examples

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg01SourceText01 (componentMode)

/-! ## The component -/

/-- A fragment at `[i, i + 9)` (sec-annex-d-core). -/
def js (k : JsKind) (i : Nat) (text : String) : Js := ⟨k, ⟨i, i + 9⟩, text⟩
/-- `NAME(1)`, the initializer of a declaration, whose callee is at `i + 100` (sec-getrunename). -/
def init (i : Nat) : Js := js .expression i "$name(1)"
/-- A variable declaration of one name, at `i` (sec-script-content). -/
def decl (k : VarKind) (n : String) (i : Nat) (e : Option Js) (x : Bool) : TopLevelItem :=
  .variableDecl k [⟨js .pattern (i + 1) n, [⟨n, ⟨i + 1, i + 2⟩⟩], e⟩] x (js .statement i n)
/-- An export specifier at `i` (sec-script-exports-early-errors). -/
def spec (l e : String) (i : Nat) : ExportSpecifier := ⟨l, e, false, ⟨i, i + 5⟩⟩

/-- `export const d = $derived(1)` (source.export.derived). -/
def dItem : TopLevelItem := decl .const_ "d" 20 (some (init 1000)) true
/-- `let s = $state(1)` (source.export.state-module-specifier). -/
def sItem : TopLevelItem := decl .let_ "s" 40 (some (init 2000)) false
/-- `export { s, a as b, nope }` (source.export.snippet, source.export.undefined). -/
def locals : TopLevelItem :=
  .exportNamed [spec "s" "s" 60, spec "a" "b" 70, spec "nope" "nope" 80] none (js .statement 60 "e")
/-- `export { d } from './x.js'` (source.export.reexport-not-local). -/
def reexport : TopLevelItem :=
  .exportNamed [spec "d" "d" 90] (some "./x.js") (js .statement 88 "f")
/-- `export var v = 1` (source.export.instance-var). -/
def vItem : TopLevelItem := decl .var_ "v" 100 none true
/-- `export let p = 1` (source.export.let-runes). -/
def pItem : TopLevelItem := decl .let_ "p" 220 none true
/-- `import 'svelte/internal/client'` (source.import.internal-forbidden). -/
def internal : TopLevelItem := .importDecl "svelte/internal/client" [] false (js .statement 240 "i")
/-- `import { afterUpdate as u } from 'svelte'` (source.import.before-after-update). -/
def hook : TopLevelItem :=
  .importDecl "svelte" [.named "afterUpdate" ⟨"u", ⟨262, 263⟩⟩ false] false (js .statement 260 "h")
/-- `s = 2;` (source.export.state-reassigned). -/
def write : TopLevelItem := .statement (js .statement 210 "s = 2;")

/-- The snippet block `a` (source.export.snippet). -/
def snippetA : SnippetBlock := ⟨⟨"a", ⟨401, 402⟩⟩, none, js .parameters 403 "", [], ⟨400, 430⟩⟩

/-- The component with the statements `m` of the module script and `i` of the instance script. -/
def comp (m i : List TopLevelItem) : Component :=
  { source := "", ts := false,
    scripts := [⟨⟨0, 200⟩, [⟨"module", none, ⟨1, 2⟩⟩], ⟨.program, ⟨10, 190⟩, "m"⟩, m⟩,
      ⟨⟨200, 390⟩, [], ⟨.program, ⟨205, 380⟩, "i"⟩, i⟩],
    styles := [], options := [], fragment := [.snippetBlock snippetA] }

/-- The entry of a fragment in the syntax table (sec-annex-d-static-executable). -/
def entry (f : Js) (s : ExprShape) : FragmentEntry := ⟨f.kind, f.span, s, [], [], false, []⟩
/-- The callee of an initializer (sec-getrunename). -/
def callee (i : Nat) : Js := js .expression (i + 100) "$name"
/-- The syntax table: the two rune calls (sec-annex-d-static-executable). -/
def table : SyntaxTable := ⟨[], [entry (init 1000) (.call (callee 1000) [] false),
  entry (callee 1000) (.identifier "$derived"), entry (init 2000) (.call (callee 2000) [] false),
  entry (callee 2000) (.identifier "$state"), entry (js .statement 210 "s = 2;") .other]⟩

/-- The syntax tree of `s = 2;` in the instance script (source.export.state-reassigned). -/
def trees : List PlacedGroup :=
  [⟨[.assign "=" (.ident "s" ⟨210, 211⟩) (.lit (.number "2") ⟨214, 215⟩) ⟨210, 219⟩], ⟨205, 380⟩,
    .instanceScript⟩]

/-- The input with the compile option `runes` (sec-annex-d-static-unified). -/
def input (gs : List PlacedGroup) (runes : Bool) : UInput :=
  { groups := gs, «syntax» := table, «static» := { bound := [], sites := [] },
    codes := CodesTable.toJsCodes {}, compileOptions := .object [⟨"runes", .bool runes⟩] }

/-- The whole component. -/
def all : Component := comp [dItem, sItem, locals, reexport, vItem] [write, pItem, internal, hook]

/-- The binding `s` (source.export.state-module-specifier). -/
def sBinding : Binding :=
  { name := "s", span := ⟨41, 42⟩, form := .let_, scope := .module, init := some (init 2000) }
/-- The binding `d` (source.export.derived). -/
def dBinding : Binding :=
  { name := "d", span := ⟨21, 22⟩, form := .const_, scope := .module, init := some (init 1000),
    exported := true }

theorem runes : modeOf (input trees true) all = .runes := by decide +kernel
theorem runes' : modeOf (input [] true) all = .runes := by decide +kernel
theorem legacy : componentMode (uSyn (input trees false).groups (input trees false).syntax)
    (uSt (input trees false).groups (input trees false).syntax (input trees false).static)
    (CheckOptions.ofCompile (input trees false).compileOptions) all = .legacy := by decide +kernel

theorem module_items : itemsOf (moduleScript all) = [dItem, sItem, locals, reexport, vItem] := rfl
theorem instance_items : itemsOf (instanceScript all) = [write, pItem, internal, hook] := rfl

/-- The export specifiers of the module script without a `from` clause. -/
theorem specifiers {s : ExportSpecifier} (h : ModuleSpecifier all s) :
    s = spec "s" "s" 60 ∨ s = spec "a" "b" 70 ∨ s = spec "nope" "nope" 80 := by
  obtain ⟨specs, code, h1, h2, _⟩ := h
  rw [module_items] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with h1 | h1 | h1 | h1 | h1
  · cases h1
  · cases h1
  · cases h1
    simpa using h2
  · cases h1
  · cases h1

/-- The bindings that exported variable declarations declare: `d`, `v` and `p`. -/
theorem exported {b : Binding} (h : ExportedVariable all b) :
    b = dBinding ∨ (b.name = "v" ∧ b.init = none ∧ b.span = ⟨101, 102⟩) ∨
      (b.name = "p" ∧ b.init = none ∧ b.span = ⟨221, 222⟩) := by
  obtain ⟨k, ds, code, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · rw [module_items] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    have h2 := (Pkg03Scoping01.itemDeclares_iff _ _ _).mpr h2
    rcases h1 with h1 | h1 | h1 | h1 | h1
    · rw [h1] at h2; exact .inl (List.mem_singleton.mp h2)
    · cases h1
    · cases h1
    · cases h1
    · rw [h1] at h2
      have := List.mem_singleton.mp h2
      subst this; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · rw [instance_items] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    have h2 := (Pkg03Scoping01.itemDeclares_iff _ _ _).mpr h2
    rcases h1 with h1 | h1 | h1 | h1
    · cases h1
    · rw [h1] at h2
      have := List.mem_singleton.mp h2
      subst this; exact .inr (.inr ⟨rfl, rfl, rfl⟩)
    · cases h1
    · cases h1

theorem spec_s : ModuleSpecifier all (spec "s" "s" 60) :=
  ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    List.mem_cons_self, rfl⟩
theorem spec_a : ModuleSpecifier all (spec "a" "b" 70) :=
  ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
theorem spec_nope : ModuleSpecifier all (spec "nope" "nope" 80) :=
  ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩

/-! ## The theorems on the component -/

/-- `default_declaration`, `default_specifier` and `star_as_default`
    (source.export.default-declaration, source.export.default-specifier,
    source.export.star-as-default): each statement alone in the module script. -/
example : ReportedAt (input [] false)
      (comp [.exportDefault (js .expression 20 "1") (js .statement 20 "e")] [])
      .module_illegal_default_export ⟨20, 29⟩ ∧
    ReportedAt (input [] true)
      (comp [] [.exportNamed [spec "s" "default" 230] (some "./x.js") (js .statement 220 "e")])
      .module_illegal_default_export ⟨220, 229⟩ ∧
    ReportedAt (input [] true) (comp [.exportAll "./x.js" (some "default") (js .statement 20 "e")] [])
      .module_illegal_default_export ⟨20, 29⟩ :=
  ⟨default_declaration _ _ (js .expression 20 "1") (js .statement 20 "e") (.inl List.mem_cons_self),
    default_specifier _ _ [spec "s" "default" 230] (some "./x.js") (js .statement 220 "e")
      (.inr List.mem_cons_self) _ List.mem_cons_self rfl rfl,
    star_as_default _ _ "./x.js" (js .statement 20 "e") (.inl List.mem_cons_self)⟩

/-- `derived_iff` (source.export.derived): the exported derived `d` is an error. -/
example : ReportedAt (input trees true) all .derived_invalid_export ⟨21, 22⟩ :=
  (derived_iff _ _ _ runes).mpr (.inl ⟨dBinding, ⟨_, _, _, .inl ⟨List.mem_cons_self,
    (Pkg03Scoping01.itemDeclares_iff _ _ _).mp (List.mem_singleton.mpr rfl)⟩⟩,
    by decide +kernel, rfl⟩)

/-- `derived_iff` (source.export.derived-module-specifier): `export { d }` after
    `const d = $derived(1)`. -/
example : ReportedAt (input [] true) (comp [decl .const_ "d" 20 (some (init 1000)) false,
      .exportNamed [spec "d" "e" 60] none (js .statement 60 "e")] [])
    .derived_invalid_export ⟨60, 65⟩ :=
  (derived_iff _ _ _ (by decide +kernel)).mpr (.inr ⟨spec "d" "e" 60,
    { dBinding with exported := false }, ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_self, rfl⟩, by decide +kernel, by decide +kernel, rfl⟩)

/-- `state_iff` (source.export.state-module-specifier): `export { s }` is an error, because the
    instance script assigns `s`. -/
example : ReportedAt (input trees true) all .state_invalid_export ⟨60, 65⟩ :=
  (state_iff _ _ _ runes).mpr (.inr ⟨_, sBinding, spec_s, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl⟩)

/-- `state_iff` (source.export.state-reassigned): `export let s = $state(1)` in the module script. -/
example : ReportedAt (input trees true)
    (comp [decl .let_ "s" 40 (some (init 2000)) true] [write]) .state_invalid_export ⟨41, 42⟩ :=
  (state_iff _ _ _ (by decide +kernel)).mpr (.inl ⟨{ sBinding with exported := true },
    ⟨_, _, _, .inl ⟨List.mem_cons_self,
      (Pkg03Scoping01.itemDeclares_iff _ _ _).mp (List.mem_singleton.mpr rfl)⟩⟩,
    by decide +kernel, by decide +kernel, rfl⟩)

/-- `state_not_reassigned` (source.export.state-not-reassigned): the hypotheses hold when nothing
    assigns `s`. -/
example (sp : Span) : ¬ ReportedAt (input [] true) all .state_invalid_export sp := by
  have h1 : ((input [] true).ctx all).refs = [] := by
    rw [← List.isEmpty_iff]; decide +kernel
  have h2 : ((input [] true).ctx all).binds = [] := by
    rw [← List.isEmpty_iff]; decide +kernel
  refine state_not_reassigned _ _ runes' (fun b _ _ => ⟨fun r hr => ?_, fun d hd => ?_⟩) sp
  · rw [h1] at hr; cases hr
  · rw [h2] at hd; cases hd

theorem trees_ok : TreesOk (input trees true) all := (treesOk_iff _ _).mp (by decide +kernel)

/-- `reassigned_trees` and `state_trees_iff` (source.export.state-module-specifier): the statement
    `s = 2;` of the instance script assigns the binding `s` of the module script. -/
example : AssignedIn (input trees true) all sBinding ∨ BoundIn (input trees true) all sBinding :=
  (reassigned_trees _ _ trees_ok _).mp (by decide +kernel)

/-- The syntax tree of `s.a = 2;` in the instance script (source.export.state-not-reassigned). -/
def mutation : List PlacedGroup :=
  [⟨[.assign "=" (.member (.ident "s" ⟨210, 211⟩) [] (.name "a") ⟨210, 213⟩)
    (.lit (.number "2") ⟨216, 217⟩) ⟨210, 219⟩], ⟨205, 380⟩, .instanceScript⟩]

/-- `mutated_accepted` (source.export.state-not-reassigned): `s.a = 2;` next to `export { s }`. The
    hypotheses hold although the component has a reference to `s`. -/
example (sp : Span) : ¬ ReportedAt (input mutation true) all .state_invalid_export sp := by
  have hw : ∀ r i, r ∈ ((toGroups (input mutation true).groups).flatMap (·.roots)) →
      ¬ Writes false r i := by
    intro r i hr h
    cases List.mem_singleton.mp hr
    rcases ((writes_member _ _ _ _ _ _ _ i).1).mp h with h | ⟨_, h, _⟩ | h
    · exact writes_ident _ _ _ h
    · cases h
    · rw [writes_step] at h; simp [Pkg03Scoping01.parts, targets] at h
  have hb : ((input mutation true).ctx all).binds = [] := by
    rw [← List.isEmpty_iff]; decide +kernel
  refine mutated_accepted _ _ (by decide +kernel) ((treesOk_iff _ _).mp (by decide +kernel))
    (fun b _ _ => ⟨?_, ?_⟩) sp
  · rintro ⟨f, _, g, ⟨e, A, _, hg⟩, r, hr, n, s, h, _⟩
    exact hw r _ (List.mem_flatMap.mpr ⟨g, (Pkg03Scoping01.groupFor_analysed hg).1, hr⟩) h
  · rintro ⟨d, hd, _⟩; rw [hb] at hd; cases hd

/-- `undefined_iff` (source.export.undefined): `nope` names nothing. -/
example : ReportedAt (input trees true) all .export_undefined ⟨80, 85⟩ := by
  refine (reportedAt_iff _ _ _ rfl (by decide) (.inl rfl)).mpr
    (.undefined (x := (input trees true).ctx all) (spec "nope" "nope" 80) spec_nope (by decide +kernel) (fun h => ?_) (fun h => ?_))
  · exact absurd ((templateSnippet_iff _ _).mpr h) (by decide +kernel)
  · exact absurd ((moduleSnippet_iff _ _).mpr h) (by decide +kernel)

theorem a_ok : SnippetOk ((input trees true).ctx all).syn ((input trees true).ctx all).st all
    snippetA := (snippetExportable_iff _ _ _ _).mp (by decide +kernel)

/-- `snippet_named_export` (source.export.snippet): `export { a as b }` makes the snippet `a` the
    named export `b`. -/
example : ("b", ExportTarget.binding (Pkg03Scoping01.binds .snippet .module ⟨"a", ⟨401, 402⟩⟩)) ∈
    componentExports ((input trees true).ctx all).syn ((input trees true).ctx all).st all :=
  (snippet_named_export (input trees true) all _ spec_a snippetA List.mem_cons_self rfl
    (by decide +kernel) (by decide +kernel) a_ok
    (fun t ht _ => by
      have ht : Node.snippetBlock t ∈ [Node.snippetBlock snippetA] := ht
      cases List.mem_singleton.mp ht; rfl)
    (fun s' hs he => by rcases specifiers hs with rfl | rfl | rfl <;> first | rfl | cases he)).2.2

/-- `isExportable_iff` (source.export.snippet): a snippet that references the variable `x` of the
    instance script is not exportable, nor is one that uses it. -/
def user (n : String) (i : Nat) : SnippetBlock :=
  ⟨⟨n, ⟨i, i + 1⟩⟩, none, js .parameters i "", [], ⟨i, i + 20⟩⟩
/-- A reference at `i` in the template that resolves to `b` (sec-identifier-resolution). -/
def refTo (i : Nat) (b : Binding) : RefOcc :=
  ⟨⟨b.name, ⟨i, i + 1⟩, .read, 0, false⟩, ⟨js .expression i b.name, [⟨b.scope, [b]⟩], .template,
    .expression, []⟩⟩
/-- The references `x` in the snippet `t`, and `t` and `s` in the snippet `s`. -/
def someRefs : List RefOcc :=
  [refTo 510 { name := "x", span := ⟨30, 31⟩, form := .let_, scope := .instance },
    refTo 610 { name := "t", span := ⟨500, 501⟩, form := .snippet, scope := .template },
    refTo 612 { name := "s", span := ⟨600, 601⟩, form := .snippet, scope := .template }]
example : ¬ Exportable someRefs [user "t" 500, user "s" 600] (user "s" 600) := by
  rw [← isExportable_iff]; decide +kernel
/-- Without the reference to `x`, both are exportable, although `s` uses itself. -/
example : Exportable (someRefs.drop 1) [user "t" 500, user "s" 600] (user "s" 600) := by
  rw [← isExportable_iff]; decide +kernel

/-- `snippet_iff` (source.export.snippet): the name of a snippet that starts with `$` cannot be
    exported. -/
example : ReportedAt (input [] true)
    { comp [.exportNamed [spec "$a" "a" 60] none (js .statement 60 "e")] [] with
      fragment := [.snippetBlock (user "$a" 500)] } .snippet_invalid_export ⟨60, 65⟩ :=
  (snippet_iff _ _ _).mpr ⟨_, ⟨_, _, List.mem_cons_self, List.mem_cons_self, rfl⟩, rfl,
    by decide +kernel, (templateSnippet_iff _ _).mp (by decide +kernel), .inl (by decide +kernel)⟩

/-- `let_runes_iff`, `internal_iff` and `hooks_iff` (source.export.let-runes,
    source.import.internal-forbidden, source.import.before-after-update). -/
example : ReportedAt (input trees true) all .legacy_export_invalid ⟨220, 229⟩ ∧
    ReportedAt (input trees true) all .import_svelte_internal_forbidden ⟨240, 249⟩ ∧
    ReportedAt (input trees true) all .runes_mode_invalid_import ⟨260, 269⟩ :=
  ⟨(let_runes_iff _ _ _ runes).mpr ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
    (internal_iff _ _ _ runes).mpr ⟨"/client", [], false, js .statement 240 "i",
      .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, rfl⟩,
    (hooks_iff _ _ _ runes).mpr ⟨_, js .statement 260 "h",
      .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))), ⟨"afterUpdate", _, List.mem_cons_self, .inr rfl⟩, rfl⟩⟩

/-- `string_import_allowed` (source.import.before-after-update): `import { "afterUpdate" as u }`. -/
example : ¬ ImportsHook [.named "\"afterUpdate\"" ⟨"u", ⟨262, 263⟩⟩ false] :=
  string_import_allowed _ (fun n i t h => by
    cases List.mem_singleton.mp h; exact ⟨"afterUpdate", rfl⟩)

/-- `internal_legacy` and `legacy_not_reported` (source.import.internal-legacy,
    source.export.let-runes): the same component in legacy mode. -/
example (sp : Span) : ¬ ReportedAt (input trees false) all .import_svelte_internal_forbidden sp ∧
    ¬ ReportedAt (input trees false) all .legacy_export_invalid sp :=
  ⟨internal_legacy _ _ legacy sp, legacy_not_reported _ _ sp rfl rfl legacy⟩

/-- `reexport_accepted` (source.export.instance-reexport): the re-export of the component becomes
    an ordinary statement, and the component without it is another one. -/
example : itemsOf (moduleScript (strip false all)) =
    [dItem, sItem, locals, .statement (js .statement 88 "f"), vItem] := by decide +kernel

/-- `reexport_not_local` (source.export.reexport-not-local): `export { d } from './x.js'` next to the
    derived `d`. -/
example : ¬ ReportedAt (input trees true) all .derived_invalid_export ⟨90, 95⟩ :=
  (reexport_not_local (input trees true) all runes (spec "d" "d" 90)
    (fun s' hs he => by rcases specifiers hs with rfl | rfl | rfl <;> cases he)
    (fun b hb he => by
      rcases exported hb with rfl | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases he
      · rw [h] at he; cases he
      · rw [h] at he; cases he)).1

/-- `export_var_accepted` (source.export.instance-var): `export var v = 1`. -/
example : checkUnifiedFull (input trees true) (strip true all) =
    checkUnifiedFull (input trees true) all :=
  export_var_accepted _ _ runes (fun b hb hf => by
    have hn : bindingRune ((input trees true).ctx all).syn ((input trees true).ctx all).c b = none := by
      rcases exported hb with rfl | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · cases hf
      · unfold bindingRune; rw [h]; rfl
      · unfold bindingRune; rw [h]; rfl
    unfold IsDerived IsState
    rw [hn]
    exact ⟨by rw [Bool.and_eq_false_iff]; exact .inr rfl, fun h => by
      rw [Bool.and_eq_true] at h; exact absurd h.2 (by decide)⟩)

/-- `module_script_scope` (source.module-script.scope): the reference to `s` in the instance script
    resolves to the binding of the module script. -/
example : ∀ r ∈ refOccs ((input trees true).ctx all).syn ((input trees true).ctx all).st all,
    r.occ.place = .instanceScript → r.name = "s" → r.binding = some sBinding := by
  obtain ⟨b', _, _, h1, _, h2, _⟩ := (module_script_scope
    (syn := ((input trees true).ctx all).syn) (st := ((input trees true).ctx all).st) (o := {})
    (c := all)).1 sBinding
    ⟨sItem, List.mem_cons_of_mem _ List.mem_cons_self,
      (Pkg03Scoping01.itemDeclares_iff _ _ _).mp (List.mem_singleton.mpr rfl), by decide⟩
  cases h1 (by decide +kernel)
  exact h2 (by decide +kernel) (by decide +kernel)

/-! ## A Svelte module -/

/-- Compile options without properties are valid for a module (sec-validatecompileoptions). -/
theorem valid : ∃ ws, validateModule (.object []) = .ok ws := ⟨_, rfl⟩

/-- `module_internal_iff` and `module_hooks_iff` (source.import.internal-forbidden,
    source.import.before-after-update). -/
example : (⟨.es .import_svelte_internal_forbidden, ⟨0, 9⟩⟩ : UDiag) ∈ checkModuleFull
      ⟨[.importDecl "svelte/internal/client" [] [] ⟨0, 9⟩], ⟨0, 9⟩, []⟩ {} (.object []) [] ∧
    (⟨.es .runes_mode_invalid_import, ⟨0, 9⟩⟩ : UDiag) ∈ checkModuleFull
      ⟨[.importDecl "svelte" [] ["beforeUpdate"] ⟨0, 9⟩], ⟨0, 9⟩, []⟩ {} (.object []) [] :=
  have ⟨_, hv⟩ := valid
  ⟨(module_internal_iff _ _ _ _ hv _).mpr ⟨"/client", _, _, List.mem_cons_self⟩,
    (module_hooks_iff _ _ _ _ hv _).mpr ⟨_, _, List.mem_cons_self, .inl List.mem_cons_self⟩⟩

/-- `module_reexport` (source.export.reexport-not-local): the exported bindings of the module script
    of the component are not those of the re-export. -/
example : (moduleExports ((input trees true).ctx all).syn [dItem, sItem, locals, reexport, vItem]).map
    (·.name) = ["d", "s", "a", "nope", "v"] ∧ Reexport reexport :=
  ⟨by decide +kernel, .named _ _ _⟩

end SvelteStatic.Pkg01SourceText03.Examples
