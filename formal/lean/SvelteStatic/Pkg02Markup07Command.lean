/-
  Annex D.3 (SvelteStatic), work package 02-markup-07: the subcommand `check-attrs` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: one object, or an array of objects, with the fields of the input of `check-codes`
  (`component`, `syntax`, `static`, `options`, `codes`, `compileOptions`, `filtered`).
  Output: `diagnostics`, the diagnostics of `checkMarkup` with the codes of the package
  (`mem_attrDiags`; the theorems of `Pkg02Markup07Reqs.lean` say where each code is reported) and with
  the codes about slot elements; and `slots`, the elements named `slot` with their spans and whether they
  are regular elements (`mem_slotElements`, markup.classify.slot-shadowroot).
-/
import SvelteStatic.Pkg02Markup07Reqs
import SvelteStatic.LateCommand

namespace SvelteStatic.Pkg02Markup07

open SvelteCore
open SvelteStatic.Pkg02Markup06 (ancOf)
open SvelteStatic.Pkg16SpecialElements02 (Regular)

/-- The codes that the command reports: those of the package and those about slot elements
    (sec-attributes-early-errors, sec-attributes-warnings, sec-element-classification,
    markup.classify.slot-shadowroot). -/
def shownCode (k : AnyCode) : Bool :=
  markupCode k || k == .base .attribute_duplicate || (slotCodes.map AnyCode.base).contains k

/-- The diagnostics of `checkMarkup` that the command reports (sec-attributes-early-errors,
    sec-attributes-warnings, sec-element-classification). -/
def attrDiags (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    (c : Component) : List XDiagnostic :=
  (checkMarkup syn st jc co filtered c).filter fun d => shownCode d.code

/-- The command reports a code of the package exactly where `checkMarkup` does
    (sec-attributes-early-errors, sec-attributes-warnings, sec-element-classification). -/
theorem mem_attrDiags (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    (c : Component) (d : XDiagnostic) :
    d ∈ attrDiags syn st jc co filtered c ↔ d ∈ checkMarkup syn st jc co filtered c ∧
      (markupCode d.code = true ∨ d.code = .base .attribute_duplicate ∨ ∃ k ∈ slotCodes, d.code = .base k) := by
  unfold attrDiags shownCode
  rw [List.mem_filter, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_map, or_assoc]
  simp only [eq_comm (b := d.code)]

/-- The elements named `slot` of the template, with whether they are regular elements
    (markup.classify.slot-shadowroot). -/
def slotElements (st : JsStatic) (c : Component) : List (Span × Bool) :=
  (fragVisits st c).flatMap fun v => v.nodes.filterMap fun
    | .element e =>
      if e.form == .regular && e.name == "slot" then some (e.span, !Ctx.isSlotElement v.ancestors e) else none
    | _ => none

/-- **markup.classify.slot-shadowroot, the output**: the command says of an element named `slot` that it is
    a regular element exactly when it is one (`Regular`; by `slot_regular_iff`: when a regular element
    with an attribute named `shadowrootmode` is around it). -/
theorem mem_slotElements (st : JsStatic) (c : Component) (s : Span) (b : Bool) :
    (s, b) ∈ slotElements st c ↔ ∃ anc e, At c anc e ∧ e.form = .regular ∧ e.name = "slot" ∧ e.span = s ∧
      (b = true ↔ Regular (ancOf (.element e)) anc) := by
  have hr : ∀ (anc : List Anc) (e : Element), e.form = .regular → e.name = "slot" →
      ((!Ctx.isSlotElement anc e) = true ↔ Regular (ancOf (.element e)) anc) := by
    intro anc e hf hn
    rw [regular_iff, Bool.not_eq_true', and_iff_right hf, Bool.or_eq_false_iff, and_iff_left]
    unfold Ctx.isTitleElement; rw [hn]; simp
  unfold slotElements
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, n, hn, h⟩
    split at h
    · rename_i e
      split at h
      · rename_i hc
        rw [Bool.and_eq_true, Pkg02Markup06.form_beq, beq_iff_eq] at hc
        cases h
        exact ⟨_, e, ⟨_, (Pkg02Markup06.visits_iff st c _ _).mp ⟨v, hv, rfl, rfl⟩, hn⟩, hc.1, hc.2, rfl, hr _ _ hc.1 hc.2⟩
      · cases h
    · cases h
  · rintro ⟨anc, e, ⟨l, hF, he⟩, hf, hn, rfl, hb⟩
    obtain ⟨v, hv, rfl, rfl⟩ := (Pkg02Markup06.visits_iff st c _ _).mpr hF
    refine ⟨v, hv, _, he, ?_⟩
    have : (e.form == .regular && e.name == "slot") = true := by
      rw [Bool.and_eq_true, Pkg02Markup06.form_beq, beq_iff_eq]; exact ⟨hf, hn⟩
    simp only [this, ite_true, Option.some.injEq, Prod.mk.injEq, true_and]
    exact Bool.eq_iff_iff.mpr ((hr _ _ hf hn).trans hb.symm)

/-- The output of `check-attrs` for one input (sec-annex-d-core-executable). -/
def runAttrsOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← match j.getObjVal? "codes" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => Lean.fromJson? v
  let co : OptValue ← match j.getObjVal? "compileOptions" with
    | .ok Lean.Json.null | .error _ => pure i.options.toCompile
    | .ok v => Lean.fromJson? v
  let filtered : List String ← match j.getObjVal? "filtered" with
    | .ok Lean.Json.null | .error _ => pure []
    | .ok v => Lean.fromJson? v
  let ds := attrDiags i.«syntax».toJsSyntax i.«static».toJsStatic codes.toJsCodes co filtered i.component
  let slots := (slotElements i.«static».toJsStatic i.component).map fun (s, r) =>
    Lean.Json.mkObj [("span", Lean.toJson s), ("regular", Lean.Json.bool r)]
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (ds.map XDiagnostic.toJson).toArray),
    ("slots", Lean.Json.arr slots.toArray)]

/-- The subcommand `check-attrs` (sec-annex-d-core-executable). -/
def checkAttrsCommand : Command where
  name := "check-attrs"
  summary := "the errors and warnings of the elements and attributes of a component (names, colons, quoted " ++
    "values, sequences, duplicates, self-closing tags, textarea, unused imports, svelte: names), and which " ++
    "slot elements are regular elements (input: the input of check-codes, or an array of them)"
  run := Es.runEach runAttrsOne

end SvelteStatic.Pkg02Markup07
