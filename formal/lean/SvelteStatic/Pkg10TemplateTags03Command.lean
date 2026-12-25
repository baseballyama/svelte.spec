/-
  Annex D.3 (SvelteStatic), package 10-template-tags-03: the subcommand `check-template-tags` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: one object, or an array of objects, with the fields of the input of `check-unified`.
  Output: `mode`; `diagnostics`, the list `checkTemplateTags`; and `openings`, for every render tag,
  HTML tag, const tag, debug tag and snippet block of the template, its span, the number of
  white-space characters between `{` and `@` or `#` (`Opened`; null if the source text at the span
  has another form), and whether no other node and no class name has the span (`Alone`): the
  hypotheses of the theorems about the white space, for the input.
-/
import SvelteStatic.Pkg10TemplateTags03Rules
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg10TemplateTags03

open SvelteCore SvelteStatic.Unified SvelteStatic.Es SvelteStatic.A11y
open SvelteStatic.Pkg15Components02 (NoClassNameAt)
open SvelteStatic.Pkg91AnnexBLegacy02 (InTree)

/-- The nodes of the template, at any depth (sec-fragments). -/
def allNodes (u : UInput) (c : Component) : List Node :=
  (fragVisits (uSt u.groups u.syntax u.static) c).flatMap (·.nodes)

theorem mem_allNodes (u : UInput) (c : Component) (n : Node) : n ∈ allNodes u c ↔ InTree c n := by
  unfold allNodes; rw [List.mem_flatMap]; exact inTree_iff _ c n

/-- `Alone` as evaluated by `check-template-tags`, for a node of the template. -/
def aloneAt (u : UInput) (c : Component) (sp : Span) : Bool :=
  ((allNodes u c).filter (fun m => decide (nodeSpan m = sp))).length == 1 &&
    (classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c).all
      (fun r => decide (r.ref.span ≠ sp))

theorem aloneAt_sound {u : UInput} {c : Component} {n : Node} (hn : InTree c n)
    (h : aloneAt u c (nodeSpan n) = true) : Alone u c n := by
  unfold aloneAt at h
  rw [Bool.and_eq_true, beq_iff_eq, List.length_eq_one_iff, List.all_eq_true] at h
  obtain ⟨⟨x, hx⟩, hc⟩ := h
  have hone : ∀ m, InTree c m → nodeSpan m = nodeSpan n → m = x := by
    intro m hm hs
    have : m ∈ (allNodes u c).filter (fun m => decide (nodeSpan m = nodeSpan n)) :=
      List.mem_filter.mpr ⟨(mem_allNodes u c m).mpr hm, by simpa using hs⟩
    rw [hx] at this
    exact List.mem_singleton.mp this
  exact ⟨hn, fun m hm hs => (hone m hm hs).trans (hone n hn rfl).symm,
    fun r hr => by simpa using hc r hr⟩

/-- The white space of `Opened`, if the source text at the span has this form. -/
def openedWith (src : String) (sp : Span) (sigil : Char) : Option (List Char) :=
  match src.toList.drop sp.start with
  | '{' :: l =>
    if (l.dropWhile isJsWhitespace).head? = some sigil then some (l.takeWhile isJsWhitespace) else none
  | _ => none

theorem openedWith_sound {src : String} {sp : Span} {sigil : Char} {ws : List Char}
    (h : openedWith src sp sigil = some ws) : Opened src sp sigil ws := by
  unfold openedWith at h
  split at h
  · rename_i l hl
    split at h
    · rename_i hs
      cases h
      obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp hs
      refine ⟨src.toList.take sp.start, rest, ?_, ?_, fun ch hc => ?_⟩
      · rw [← hr, List.takeWhile_append_dropWhile, ← hl, List.take_append_drop]
      · rw [List.length_take]
        have : (src.toList.drop sp.start).length ≠ 0 := by rw [hl]; simp
        rw [List.length_drop] at this
        omega
      · have := List.all_takeWhile (p := isJsWhitespace) (l := l)
        exact List.all_eq_true.mp this ch hc
    · cases h
  · cases h

/-- The span and the character after `{` of the tags of render.special.opening-whitespace and
    snippet.opening-whitespace. -/
def openingOf : Node → Option (Span × Char)
  | .renderTag t => some (t.span, '@')
  | .htmlTag t => some (t.span, '@')
  | .constTag t => some (t.span, '@')
  | .debugTag t => some (t.span, '@')
  | .snippetBlock b => some (b.span, '#')
  | _ => none

/-- The output of `check-template-tags` for one input. -/
def runTemplateTagsOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let renderer : RendererOption ← fieldD j "renderer" .unset
  let text : TextTable ← match j.getObjVal? "text" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => Lean.fromJson? v
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let u : UInput :=
    ⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, renderer, text, side⟩
  let openings := (allNodes u i.component).filterMap openingOf
  return Lean.Json.mkObj
    [("mode", Lean.toJson (u.ctx i.component).mode),
     ("diagnostics", Lean.Json.arr ((checkTemplateTags u i.component).map UDiag.toJson).toArray),
     ("openings", Lean.Json.arr (openings.map (fun (sp, ch) => Lean.Json.mkObj
       [("span", Lean.toJson sp),
        ("space", match openedWith i.component.source sp ch with
          | some ws => Lean.toJson ws.length
          | none => Lean.Json.null),
        ("alone", Lean.toJson (aloneAt u i.component sp))])).toArray)]

/-- The subcommand `check-template-tags` (sec-annex-d-core-executable). -/
def checkTemplateTagsCommand : Command where
  name := "check-template-tags"
  summary := "check-unified with the early errors of render tags, debug tags and the placement " ++
    "of const tags as the requirements define them, and the hypotheses about the white space " ++
    "after `{` (input: the fields of check-unified, or an array of them)"
  run := runEach runTemplateTagsOne

end SvelteStatic.Pkg10TemplateTags03
