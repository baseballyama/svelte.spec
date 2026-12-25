/-
  Annex D.3 (SvelteStatic), package 03-scoping-02: the subcommand `scope-errors` of `svelte-model`
  (sec-annex-d-core-executable): the errors of a component or of a Svelte module, with the
  hypotheses of the theorems of the package evaluated on the input.

  Input: one object, or an array of objects.

  * A component: the fields of the input of `check-ext` (`component`, `syntax`, `static`,
    `options`, and `es`, the groups of ECMAScript syntax trees). Output: `mode`; `errors`, the
    codes and spans of the errors of `checkEs`; `references`, the names of `refOccs` with their
    spans and the span of the binding that each resolves to (`at`, null when it is unresolved),
    which `instance_shadows_module` is about; and `hypotheses`: `distinct` (`DistinctSpans`),
    `templateApart` (`TemplateNamesApart`), `classApart` (`ClassNameApart` and `OnlyClassNameAt` for
    every name of a class expression), `classSpans` (`ClassSpans`), `classCovered`
    (`ClassNamesCovered`), `covering` (`Covering`), `inside` (`Inside`) and
    `treesWellFormed` (`TreesWF`).
  * A module: `{"module": ...}`, the input of `check-module-unified`. Output: `errors`, the codes
    and spans of the errors of `checkModuleU`; and `hypotheses`: `distinct`, that the names of the
    trees are at distinct positions (the hypothesis of `module_exempt_accepted`).
-/
import SvelteStatic.Pkg03Scoping02ClassEs
import SvelteStatic.Pkg03Scoping02Module
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

instance (r : Role) : Decidable (r = .pattern) := by
  cases r <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

instance (f : BindingForm) : Decidable (f = .declLet) := by
  cases f <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

instance (f : BindingForm) : Decidable (f = .declConst) := by
  cases f <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

instance (syn : JsSyntax) (st : JsStatic) (c : Component) :
    Decidable (TemplateNamesApart syn st c) := by
  unfold TemplateNamesApart NoClassNameAt; infer_instance

instance (gs : List Group) (st : JsStatic) (c : Component) : Decidable (Inside gs st c) := by
  unfold Inside; infer_instance

instance (gs : List Group) : Decidable (ClassSpans gs) := by
  unfold ClassSpans; infer_instance

instance (gs : List Group) (s : StaticTable) : Decidable (ClassNamesCovered gs s) := by
  unfold ClassNamesCovered; infer_instance

/-- `Covering` as evaluated by `scope-errors`. -/
def covering (gs : List Group) (t : SyntaxTable) (st : JsStatic) (c : Component) : Bool :=
  (fragOccs st c).all fun f => match t.fragment? f.js with
    | some e => (groupFor (analysed gs) e.span).isSome ||
        ((dSyn gs t).declarations f.js).isEmpty && ((dSyn gs t).references f.js).isEmpty
    | none => true

theorem covering_iff (gs : List Group) (t : SyntaxTable) (st : JsStatic) (c : Component) :
    covering gs t st c = true ↔ Covering gs t st c := by
  unfold covering Covering
  rw [List.all_eq_true]
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  cases h : t.fragment? f.js with
  | none => simp
  | some e => simp [List.isEmpty_iff]

/-- `ClassNameApart` and `OnlyClassNameAt` for every name of a class expression, as evaluated by
    `scope-errors`: no error of the component is at the name, and the names are at distinct
    positions. -/
def classApart (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : Bool :=
  let names := classRefOccs syn st c
  let errs := (mkCtx syn st o c).base.filter (·.severity == .error)
  decide (names.map (·.ref.span)).Nodup && names.all fun r =>
    errs.all (·.span != r.ref.span) &&
    (fragOccs st c).all fun f => (syn.declarations f.js).all fun b =>
      b.span != r.ref.span || b.form == .className

theorem classApart_sound {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (h : classApart syn st o c = true) {r : RefOcc} (hr : r ∈ classRefOccs syn st c) :
    ClassNameApart syn st o c r ∧ OnlyClassNameAt syn st c r.ref.span := by
  unfold classApart at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hnd, h⟩ := h
  obtain ⟨h1, h2⟩ := h r hr
  refine ⟨⟨fun d hd hs hsp => ?_, fun r' hr' hs => ?_⟩, fun f hf b hb hs => ?_⟩
  · have := h1 d (List.mem_filter.mpr ⟨hd, by rw [hs]; rfl⟩)
    rw [hsp] at this; simp at this
  · rw [Unified.nodup_map_inj (fun r : RefOcc => r.ref.span) hnd hr' hr hs]
  · have := h2 f hf b hb
    rw [hs] at this
    simp only [bne_self_eq_false, Bool.false_or] at this
    revert this; cases b.form <;> intro this <;> first | rfl | exact absurd this (by decide)

/-- The output of `scope-errors` for a component. -/
def runComponent (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let gs : List Group := toGroups (← fieldD j "es" [])
  let (t, s, o, c) := (i.«syntax», i.«static», i.options, i.component)
  let (syn, st) := (dSyn gs t, dSt gs t s)
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st o c)),
     ("errors", Lean.Json.arr ((errors (checkEs gs t s o c)).map Diagnostic.toJson).toArray),
     ("references", Lean.Json.arr ((refOccs syn st c).map fun r => Lean.Json.mkObj
       [("name", Lean.Json.str r.name), ("span", Lean.toJson r.ref.span),
        ("at", match r.binding with | some b => Lean.toJson b.span | none => .null)]).toArray),
     ("hypotheses", Lean.Json.mkObj
       [("distinct", Lean.toJson (decide (DistinctSpans syn st c))),
        ("templateApart", Lean.toJson (decide (TemplateNamesApart syn st c))),
        ("classApart", Lean.toJson (classApart syn st o c)),
        ("classSpans", Lean.toJson (decide (ClassSpans gs))),
        ("classCovered", Lean.toJson (decide (ClassNamesCovered gs s))),
        ("covering", Lean.toJson (covering gs t st c)),
        ("inside", Lean.toJson (decide (Inside gs st c))),
        ("treesWellFormed", Lean.toJson (treesWF gs))])]

/-- The output of `scope-errors` for a module. -/
def runModule (j : Lean.Json) : Except String Lean.Json := do
  let m : ModuleInput ← Lean.fromJson? j
  let a : Bool ← fieldD j "experimentalAsync" false
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  return Lean.Json.mkObj
    [("errors", Lean.Json.arr
       (((checkModuleU m a side).filter (·.severity == .error)).map UDiag.toJson).toArray),
     ("hypotheses", Lean.Json.mkObj
       [("distinct", Lean.toJson (decide (nameSpansL m.roots).Nodup))])]

/-- The subcommand `scope-errors` (sec-annex-d-core-executable). -/
def scopeErrorsCommand : Command where
  name := "scope-errors"
  summary := "the errors of a component or of a Svelte module, with the hypotheses of the " ++
    "theorems about names and duplicate declarations (input: the fields of check-ext, or " ++
    "{module: the fields of check-module-unified}, or an array of them)"
  run := runEach fun j => match j.getObjVal? "module" with
    | .ok m => runModule m
    | .error _ => runComponent j

/-- The subcommands of `svelte-model` that this package provides. -/
def commands : List Command := [scopeErrorsCommand]

end SvelteStatic.Pkg03Scoping02
