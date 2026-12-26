/-
  Annex D.3 (SvelteStatic), work package 12-events-06: **event.attr.quoted**, the static half, and
  **event.attr.shorthand** on the abstract syntax.

  * `unquote c` is the component `c` in which every attribute `name="{e}"` or `name='{e}'` whose
    name starts with `on` is `name={e}`. `checkEvents_unquoted` and `check_unquoted` state that both
    components have the same early errors and warnings, at the same positions, in the same order, in
    every mode and for all answers of the oracles, although the two walk different components.
  * The runtime half is in SvelteRender/Pkg12Events06.lean (`lowerFrag_unquoted`).
-/
import SvelteStatic.Pkg12Events06QuotedElement

namespace SvelteStatic.Pkg12Events06

open SvelteCore Ctx
open SvelteStatic.Pkg12Events06.Quoted

/-- The value `{e}` for a quoted value `"{e}"` or `'{e}'`; every other value unchanged. -/
def unquoteValue : AttrValue → AttrValue
  | .chunks _ [.expression e sp] => .expression e false sp
  | v => v

/-- An attribute without the quotes around a single expression. -/
def unquoteAttr (a : Attribute) : Attribute := { a with value := unquoteValue a.value }

/-- **The component without the quotes** around the value of every attribute, at any depth of the
    template, whose name starts with `on` and whose quoted value consists of exactly one expression
    (event.attr.quoted). -/
def unquote (c : Component) : Component := mapOn unquoteAttr c

theorem unquote_keeps : Keeps unquoteAttr := by
  have h : ∀ v, (unquoteValue v).singleExpression? = v.singleExpression? ∧
      valueExprs (unquoteValue v) = valueExprs v ∧
      severalUnquoted (unquoteValue v) = severalUnquoted v := by
    intro v
    unfold unquoteValue
    split
    · rename_i q e sp
      cases q <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun a _ => (h a.value).1,
    fun a _ => (h a.value).2.1, fun a _ => (h a.value).2.2⟩

section
variable {f : Attribute → Attribute}

theorem isElement_map (v : FragVisit) (e : Element) :
    isElement (mapVisit f v).ancestors (mapElement f e) = isElement v.ancestors e := by
  unfold isElement
  rw [isSlotElement_map', isTitleElement_map', form_map]

theorem attrsOf_map (e : Element) : attrsOf (mapElement f e) = (attrsOf e).map (mapA f) := by
  unfold attrsOf
  rw [attributes_map]
  exact attrs_map (fun a => by cases a <;> rfl) _

theorem onSpans_map (e : Element) : onSpans (mapElement f e) = onSpans e := by
  unfold onSpans
  rw [attributes_map]
  exact filterMap_inv (f := f) (item_inv (fun _ _ => rfl)) _

theorem nodeEnv_map (hk : Keeps f) (st : JsStatic) (v : FragVisit) (e : Element) :
    Pkg91AnnexBLegacy01.nodeEnv st (mapVisit f v) (.element (mapElement f e)) =
      Pkg91AnnexBLegacy01.nodeEnv st v (.element e) := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  simp only [mapElement, Pkg91AnnexBLegacy01.nodeEnv, Pkg91AnnexBLegacy01.tagLets,
    attrNames_map hk, letBindings_map, hasSlotAttr_map hk]
  rfl

theorem attributeRules_map (hk : Keeps f) (x : Ctx) (v : FragVisit) (i : Nat) (e : Element)
    (a : Attribute) : attributeRules (mapCtx f x) (mapVisit f v) i (mapElement f e) (mapA f a) =
      attributeRules x v i e a := by
  unfold attributeRules invalidHandler globalReference isTarget
  rw [isElement_map, nodeIgnores_map, nodeEnv_map hk, form_map]
  unfold mapA
  split
  · rename_i h
    simp only [hk.name a h, hk.single a h, hk.span a h, isEvent_map hk a h, hk.several a h]
    rfl
  · rfl

theorem elementsOf_map (x : Ctx) :
    elementsOf (mapCtx f x) = (elementsOf x).map (mapElement f) := by
  unfold elementsOf
  simp only [mapCtx, List.map_flatMap]
  refine flatMap_visits (fun v => ?_) x.visits
  rw [List.map_filterMap]
  refine filterMap_nodes (fun n => ?_) v.nodes
  cases n with
  | element e => simp only [mapNode, isElement_map]; split <;> rfl
  | _ => rfl

theorem templateRules_map (hk : Keeps f) (x : Ctx) :
    templateRules (mapCtx f x) = templateRules x := by
  unfold templateRules
  refine flatMap_visits (fun v => ?_) x.visits
  have hz : (mapVisit f v).nodes.zipIdx = v.nodes.zipIdx.map (fun p => (mapNode f p.1, p.2)) := by
    simp only [mapVisit, mapNodes_eq, List.zipIdx_map]; rfl
  rw [hz, List.flatMap_map]
  congr 1
  funext ⟨n, i⟩
  cases n with
  | element e =>
    simp only [mapNode, attrsOf_map, List.flatMap_map]
    congr 1
    funext a
    exact attributeRules_map hk x v i e a
  | _ => rfl

theorem mixedRule_map (hk : Keeps f) (x : Ctx) : mixedRule (mapCtx f x) = mixedRule x := by
  unfold mixedRule
  simp only [elementsOf_map, List.any_map, List.flatMap_map, onSpans_map]
  have h : (fun e => (attrsOf e).any isEventAttribute) ∘ mapElement f =
      fun e => (attrsOf e).any isEventAttribute := by
    funext e
    simp only [Function.comp, attrsOf_map]
    exact any_attrs (fun a h => isEvent_map hk a h) _
  rw [h]

/-- `checkEvents` is the same for a component and for the component whose attributes with an `on`
    name are rewritten by a function that keeps what `Keeps` names. -/
theorem checkEvents_mapOn (hk : Keeps f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : checkEvents syn st o (mapOn f c) = checkEvents syn st o c := by
  unfold checkEvents
  rw [check_mapOn hk, mkCtx_map hk, templateRules_map hk, mixedRule_map hk]
  congr 2
  funext d
  rw [suppressed_map]

end

/-- **event.attr.quoted, the static semantics**: with and without the quotes, a component has the
    same early errors and warnings, at the same positions and in the same order: the errors of
    event attributes, the warning for a global reference, and every other code of `check`. -/
theorem checkEvents_unquoted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    checkEvents syn st o (unquote c) = checkEvents syn st o c :=
  checkEvents_mapOn unquote_keeps syn st o c

/-- event.attr.quoted, for the subcommand `check`. -/
theorem check_unquoted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    check syn st o (unquote c) = check syn st o c :=
  check_mapOn unquote_keeps syn st o c

/-- event.attr.quoted: the two components have the same mode. -/
theorem mode_unquoted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    determineMode syn st o (unquote c) = determineMode syn st o c :=
  determineMode_map unquote_keeps syn st o c

/-- event.attr.quoted, "whose quoted value consists of exactly one expression": the quoted form is
    an event attribute exactly when the unquoted form is one, with the same handler expression. -/
theorem quoted_event (n : String) (nsp sp : Span) (q : Quote) (e : Js) (esp : Span) :
    (EventAttribute ⟨n, nsp, .chunks q [.expression e esp], sp⟩ ↔
      EventAttribute ⟨n, nsp, .expression e false esp, sp⟩) ∧
    ∀ ex, HandlerExpression (.chunks q [.expression e esp]) ex ↔
      HandlerExpression (.expression e false esp) ex := by
  constructor
  · rw [← isEvent_iff, ← isEvent_iff]; exact Iff.rfl
  · intro ex; rw [← handler_iff, ← handler_iff]; exact Iff.rfl

end SvelteStatic.Pkg12Events06
