/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: the hypotheses of the theorems of the
  package can be satisfied together, on one component

    <svelte:options accessors immutable={false} />
    <script module>
      let m = 0;  $: 1;  export { s };
    </script>
    <script>
      $: m;  export let p;  m = 2;  { $: 1; }  export { p as q };
    </script>
    {#snippet s()}{$$props}{/snippet}

  in legacy mode and in runes mode. Every example applies a theorem of the package, so that it also shows
  what the theorem decides.
-/
import SvelteStatic.Pkg91AnnexBLegacy03Command

namespace SvelteStatic.Pkg91AnnexBLegacy03.Examples

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg01SourceText03 (TreesOk treesOk_iff BoundIn ReportedAt)
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val)

/-! ## The component -/

/-- A fragment at `[i, i + 9)` (sec-annex-d-core). -/
def js (k : JsKind) (i : Nat) (text : String) : Js := ⟨k, ⟨i, i + 9⟩, text⟩
/-- A `let` declaration of one name at `i` (sec-script-content). -/
def decl (n : String) (i : Nat) (x : Bool) : TopLevelItem :=
  .variableDecl .let_ [⟨js .pattern (i + 1) n, [⟨n, ⟨i + 1, i + 2⟩⟩], none⟩] x (js .statement i n)
/-- `$: 1;` at `i` (sec-legacy-reactive-statements). -/
def label (i : Nat) : TopLevelItem := .labeled "$" (js .statement i "1") (js .statement i "$: 1")
/-- `export { l as e }` at `i` (sec-script-exports-early-errors). -/
def exports (l e : String) (i : Nat) : TopLevelItem :=
  .exportNamed [⟨l, e, false, ⟨i, i + 5⟩⟩] none (js .statement i "e")
/-- `{$$props}` (sec-legacy-props-objects). -/
def propsJs : Js := js .expression 410 "$$props"
/-- The snippet block `s` (snippet.export.invalid). -/
def snippetS : SnippetBlock :=
  ⟨⟨"s", ⟨401, 402⟩⟩, none, ⟨.parameters, ⟨402, 404⟩, ""⟩, [.expressionTag ⟨propsJs, ⟨409, 420⟩⟩], ⟨400, 430⟩⟩

/-- The value `false` of the attribute `immutable` (sec-staticoptionvalue). -/
def falseJs : Js := js .expression 520 "false"
/-- `<svelte:options accessors immutable={false} />` (sec-svelte-options). -/
def optionsElement : Element :=
  ⟨.options, "svelte:options", ⟨501, 510⟩, [.attribute ⟨"accessors", ⟨511, 515⟩, .boolean, ⟨511, 515⟩⟩,
    .attribute ⟨"immutable", ⟨516, 518⟩, .expression falseJs false ⟨519, 530⟩, ⟨516, 530⟩⟩], [],
    .selfClosing, ⟨500, 540⟩⟩

/-- The component. -/
def comp : Component :=
  { source := "", ts := false,
    scripts := [⟨⟨0, 200⟩, [⟨"module", none, ⟨1, 2⟩⟩], ⟨.program, ⟨10, 190⟩, "m"⟩,
        [decl "m" 20 false, label 40, exports "s" "s" 60]⟩,
      ⟨⟨200, 390⟩, [], ⟨.program, ⟨205, 380⟩, "i"⟩,
        [label 220, decl "p" 240 true, .statement (js .statement 260 "m = 2"),
          .statement (js .statement 280 "{ $: 1 }"), exports "p" "q" 300]⟩],
    styles := [], options := [optionsElement], fragment := [.snippetBlock snippetS] }

/-- The identifier `n` at `i` as a syntax tree (sec-annex-d-static-es). -/
def id' (n : String) (i : Nat) : Es := .ident n ⟨i, i + 2⟩
/-- The syntax trees (sec-annex-d-static-es). -/
def trees : List PlacedGroup :=
  [⟨[.varDecl .let_ [.declarator (id' "m" 21) [] ⟨21, 22⟩] ⟨20, 29⟩,
      .labeled true (.lit (.number "1") ⟨45, 46⟩) ⟨40, 49⟩, .exportNamed [id' "s" 60] ⟨60, 69⟩],
    ⟨10, 190⟩, .moduleScript⟩,
   ⟨[.labeled true (id' "m" 225) ⟨220, 229⟩,
      .varDecl .let_ [.declarator (id' "p" 241) [] ⟨241, 242⟩] ⟨240, 249⟩,
      .assign "=" (id' "m" 260) (.lit (.number "2") ⟨265, 266⟩) ⟨260, 269⟩,
      .block [.labeled true (.lit (.number "1") ⟨284, 285⟩) ⟨281, 287⟩] ⟨280, 289⟩,
      .exportNamed [id' "p" 300] ⟨300, 309⟩], ⟨205, 380⟩, .instanceScript⟩,
   ⟨[.ident "$$props" ⟨410, 419⟩], ⟨410, 419⟩, .template⟩]

/-- The entry of a fragment in the syntax table (sec-annex-d-static-executable). -/
def entry (f : Js) (s : ExprShape) : FragmentEntry := ⟨f.kind, f.span, s, [], [], false, []⟩
/-- The input with the compile option `runes` (sec-annex-d-static-unified). -/
def input (runes : Bool) : UInput :=
  { groups := trees,
    «syntax» := ⟨[], [entry falseJs (.literal (.boolean false)), entry propsJs .other] ++
      ([20, 40, 60, 220, 240, 260, 280, 300].map (fun i => entry (js .statement i "") .other)) ++
      [entry ⟨.program, ⟨10, 190⟩, ""⟩ .other, entry ⟨.program, ⟨205, 380⟩, ""⟩ .other]⟩,
    «static» := { bound := [], sites := [] },
    codes := CodesTable.toJsCodes {},
    compileOptions := .object [⟨"runes", .bool runes⟩, ⟨"immutable", .bool true⟩] }

theorem legacy : modeOf (input false) comp = .legacy := by decide +kernel
theorem runes : modeOf (input true) comp = .runes := by decide +kernel
theorem fit : Fit (input false).groups (input false).syntax (input false).static comp := by
  decide +kernel
theorem trees_ok : TreesOk (input false) comp := (treesOk_iff _ _).mp (by decide +kernel)

/-! ## The warnings of legacy mode -/

/-- No comment and no filter drops a warning of the example. -/
theorem kept (k : Code) (sp : Span) : Kept (input false) comp k sp := by
  have h : ∀ sp, ((input false).ctx comp).scriptIgnoreCodes sp = [] := fun sp => by
    unfold Ctx.scriptIgnoreCodes
    have h1 : ((input false).ctx comp).st.ignores sp = [] := rfl
    have h2 : ∀ s ∈ ((input false).ctx comp).c.scripts,
        scriptIgnoreComment ((input false).ctx comp).c s = none := by
      intro s hs
      have key : ∀ s ∈ comp.scripts, (comp.fragment ++ comp.options.map Node.element).filter
          (fun n => decide ((nodeSpan n).stop ≤ s.span.start)) = [] := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · rfl
        · cases List.mem_singleton.mp hs; rfl
      unfold scriptIgnoreComment
      rw [show ((input false).ctx comp).c = comp from rfl]
      simp only [key s hs, List.mergeSort_nil, List.getLast?_nil]
    dsimp only
    rw [h1, List.flatMap_nil, List.nil_append]
    refine List.flatMap_eq_nil_iff.mpr fun s hs => ?_
    rw [h2 s (List.mem_filter.mp hs).1]
    rfl
  exact ⟨by rw [h]; exact List.not_mem_nil, List.not_mem_nil⟩

/-- No comment of the template covers a place of the example: it has no comment. -/
theorem not_covered (k : Code) : ¬Covered (input false) comp k ⟨40, 49⟩ := by
  rw [← covered_iff, show templateIgnores ((input false).ctx comp) ⟨40, 49⟩ = [] from by decide +kernel]
  exact List.not_mem_nil

/-- `placement_iff` (legacy.reactive.invalid-placement): `Fit` holds, and the label in
    the block and the one of the module script are reported. -/
example : Misplaced (input false) comp ⟨281, 287⟩ ∧
    Reported (input false) comp .reactive_declaration_invalid_placement ⟨40, 49⟩ :=
  ⟨((placement_iff _ _ _ fit).mp (by unfold Reported; decide +kernel)).2.1,
    (placement_iff _ _ _ fit).mpr ⟨legacy, .moduleTop (b := js .statement 40 "1")
      (code := js .statement 40 "$: 1") (List.mem_cons_of_mem _ List.mem_cons_self), kept _ _,
      not_covered _⟩⟩

/-- `moduleDependency_iff` (legacy.reactive.module-dependency): `TreesOk` holds, and the reference to
    `m` in `$: m`, which `m = 2` reassigns, is reported. -/
example : ∃ b, ReactiveRead (input false) comp ⟨225, 227⟩ b ∧ b.scope = .module ∧
    (AssignedByExpr (input false) comp b ∨ BoundIn (input false) comp b) :=
  ((moduleDependency_iff _ _ _ trees_ok).mp
    ((mem_recomputed _ _ _ _ (.inr rfl)).mpr ⟨.inl (by decide +kernel), kept _ _⟩)).2.1

/-- The trees with `for (m of 2);` in place of `m = 2;`. -/
def headTrees : List PlacedGroup := trees.map (fun g => { g with roots := g.roots.map (fun
  | .assign _ t v sp => .forInOf false t v (.node "EmptyStatement" [] ⟨268, 269⟩) sp
  | e => e) })

/-- `never_reassigned_quiet` (legacy.reactive.module-dependency): the head of a `for` statement is no
    reassignment in the sense of Annex B, so the reference to `m` is not reported. -/
example : HeadTarget headTrees ⟨260, 262⟩ ∧
    ¬Reported { input false with groups := headTrees } comp
      .reactive_declaration_module_script_dependency ⟨225, 227⟩ :=
  ⟨(mem_headSpans _ _).mp (by decide +kernel), fun h => absurd ((mem_recomputed _ _ _ _ (.inr rfl)).mp h).1
    (by decide +kernel)⟩

/-- The binding `p` of the instance script. -/
def pBinding : Binding :=
  { name := "p", span := ⟨241, 242⟩, form := .let_, scope := .instance, exported := true }

/-- `unused_iff` (legacy.props.unused): `p` is declared by `export let` and by a specifier, has no other
    reference, and is reported once. -/
example : (checkReported (input false) comp).count ⟨.base .export_let_unused, ⟨241, 242⟩⟩ = 1 := by
  have h : Reported (input false) comp .export_let_unused ⟨241, 242⟩ :=
    (unused_iff _ _ _).mpr ⟨legacy, ⟨pBinding, (mem_declaredProps ((input false).ctx comp) _).mp (by decide +kernel),
      fun hu => absurd ((usesProp_iff _ _ _).mpr hu) (by decide +kernel), rfl⟩, kept _ _⟩
  exact Nat.le_antisymm (unused_once _ _ _) (List.count_pos_iff.mpr h)

/-! ## Runes mode -/

/-- `accessors_deprecated_iff`, `immutable_deprecated_iff` (legacy.accessors.deprecated,
    legacy.immutable.deprecated): the attributes have a place in the source. -/
example : OptionAttribute comp "accessors" ⟨511, 515⟩ ∧ OptionAttribute comp "immutable" ⟨516, 530⟩ :=
  ⟨((accessors_deprecated_iff (input true) comp _ (by decide)).mp
      (by unfold Reported; decide +kernel)).2.1,
    ((immutable_deprecated_iff (input true) comp _ (by decide)).mp
      (by unfold Reported; decide +kernel)).2.1⟩

/-- `label_no_error`, `specifier_no_error`, `no_legacy_warning` (legacy.reactive.runes-invalid,
    legacy.props.runes-invalid): the hypothesis holds for a component that `ordinary` changes, and that
    has errors, which stay. -/
example : ordinary comp ≠ comp ∧
    (⟨.base .legacy_reactive_statement_invalid, ⟨220, 229⟩⟩ : UDiag) ∈
      checkReported (input true) (ordinary comp) ∧
    ¬Reported (input true) comp .reactive_declaration_invalid_placement ⟨40, 49⟩ :=
  ⟨fun h => absurd (congrArg (fun c => (itemsOf (moduleScript c))[1]?) h) (by decide +kernel),
    (label_no_error _ _ runes _ (by decide)).mpr (by decide +kernel),
    no_legacy_warning _ _ runes _ (.inl rfl) _⟩

/-- The number of the labels `$` in the blocks of the trees `gs`. -/
def labelled (gs : List PlacedGroup) : Nat :=
  ((gs.flatMap (·.roots)).filter (fun
    | .block [.labeled true _ _] _ => true
    | _ => false)).length

/-- `nested_label_no_error` (legacy.reactive.runes-invalid): `relabelGroups` changes the trees of the
    example. -/
example : (⟨.base .legacy_export_invalid, ⟨240, 249⟩⟩ : UDiag) ∈ checkReported
      { input true with groups := Pkg01SourceText02.relabelGroups (input true).groups } comp ∧
    (labelled (Pkg01SourceText02.relabelGroups trees) = 0 ∧ labelled trees = 1) :=
  ⟨(nested_label_no_error _ _ runes _ (.inl rfl)).mpr (by decide +kernel),
    by decide +kernel⟩

/-! ## `$$props` -/

/-- The reference `$$props` in the snippet. -/
def propsRefOcc : Option RefOcc :=
  (templateRefOccs (uSyn trees (input false).syntax) (uSt trees (input false).syntax
    (input false).static) comp).head?

/-- `dollar_props_resolves`, `exportable_agrees`, `dollar_props_not_exportable`
    (legacy.props.dollar-props-scope): the hypotheses hold for the reference in the snippet. -/
example : ∃ r, propsRefOcc = some r ∧ r.name ∈ propsNames ∧ r.binding = none ∧
    r.occ.place ≠ .moduleScript ∧ snippetS.span.contains r.ref.span = true ∧ NoDollarProps comp ∧
    (propsRef comp r).binding = some (propsBinding comp "$$props") := by
  cases h : propsRefOcc with
  | none => revert h; decide +kernel
  | some r =>
    have key : propsRefOcc.all (fun r => decide (r.name ∈ propsNames) && r.binding.isNone &&
        decide (r.occ.place ≠ .moduleScript) && snippetS.span.contains r.ref.span &&
        decide ((propsRef comp r).binding = some (propsBinding comp "$$props"))) = true := by
      decide +kernel
    rw [h] at key
    simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at key
    exact ⟨r, rfl, key.1.1.1.1, key.1.1.1.2, key.1.1.2, key.1.2, by decide +kernel, key.2⟩

/-- `dollar_props_snippet_rejected`: the specifier `export { s }` is reported. -/
example : ReportedAt (input false) comp .snippet_invalid_export ⟨60, 65⟩ := by
  unfold ReportedAt; decide +kernel

/-! ## The options -/

/-- `view_attribute`, `legacy_attribute` (legacy.immutable.svelte-options, legacy.accessors.svelte-options):
    the attributes have Boolean values, and win over the compile option `immutable: true`. -/
example : (∃ v, optionAttribute comp "immutable" = some v ∧
      Pkg01SourceText01.staticBool (uSyn (input false).groups (input false).syntax) v = some false) ∧
    (view (input false) comp).immutable = false ∧ (view (input false) comp).accessors = true ∧
    effectiveImmutable (input false) (withoutAttribute comp "immutable") = true :=
  ⟨⟨_, rfl, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `same_object_immutable`, `same_object_mutable`: one variable `o` that holds an object, whose
    field is 1; `Settled` holds after the creation. -/
example (i : Bool) :
    let v : View := ⟨i, false, [], [], ["o"]⟩
    let s := run v (fun _ => 1) (fun _ => .ref 0) [] []
    Settled v s ∧ (s.src "o").1 = .ref 0 ∧
      (step v s (.sameObject "o" 2)).shown "o" = if i then 1 else 2 := by
  cases i
  · exact ⟨run_settled _ _ _ _ _, rfl, by decide +kernel⟩
  · exact ⟨run_settled _ _ _ _ _, rfl, by decide +kernel⟩

/-- `accessor_write`, `no_accessor_key`: the props of the component are distinct; with accessors a
    write to `q` changes `p`. -/
example : Distinct (view (input false) comp).props ∧
    ("q", "p") ∈ (view (input false) comp).props ∧ "p" ∈ (view (input false) comp).reactive ∧
    ((run (view (input false) comp) (fun _ => 0) (fun _ => .num 1) [] [.write "q" 5]).src "p").1 =
      .num 5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `runes_specifier_is_export`: `export { p as q }` in runes mode; the exports are distinct. -/
example : readKey (view (input true) comp)
    (run (view (input true) comp) (fun _ => 0) (fun _ => .num 1) [("q", .num 9)] []) "q" =
      some (.num 1) :=
  (runes_specifier_is_export (input true) comp runes (l := "p") (n := "q")
    ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))), _, List.mem_cons_self, rfl, rfl, rfl⟩
    (by decide +kernel) (fun _ => 0) (fun _ => .num 1) [("q", .num 9)] []).2.2.1

end SvelteStatic.Pkg91AnnexBLegacy03.Examples
