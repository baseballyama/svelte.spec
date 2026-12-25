/-
  Annex D.3 (SvelteStatic), work package 11-bindings-01: the hypotheses of the theorems of
  Pkg11Bindings01.lean hold for concrete oracles: `bind:value={(obj! as T).a as string}`,
  `bind:value={value!}` and the shorthand `bind:value`.
-/
import SvelteStatic.Pkg11Bindings01Shorthand

namespace SvelteStatic.Pkg11Bindings01.Examples

open SvelteCore

/-- An expression fragment with the text `s`. -/
def e (s : String) : Js := { kind := .expression, span := ⟨0, s.length⟩, text := s }

/-- A syntax oracle for the expressions of the examples, by their texts. -/
def syn : JsSyntax where
  external := fun _ _ _ _ => none
  shape j :=
    if j.text = "value!" then .tsWrapper (e "value")
    else if j.text = "value" then .identifier "value"
    else if j.text = "obj! as T" then .tsWrapper (e "obj!")
    else if j.text = "obj!" then .tsWrapper (e "obj")
    else if j.text = "obj" then .identifier "obj"
    else if j.text = "(obj! as T).a" then .member (e "obj! as T") (.name "a") false
    else if j.text = "(obj! as T).a as string" then .tsWrapper (e "(obj! as T).a")
    else if j.text = "obj.a" then .member (e "obj") (.name "a") false
    else .other
  declarations := fun _ => []
  references j := if j.text = "value" ∨ j.text = "obj" then
    [⟨j.text, j.span, .read, 0, false⟩] else []
  topLevelAwait := fun _ => false
  topLevel := fun _ => []

/-- The static oracle of the examples. -/
def st : JsStatic where
  boundNames := fun _ => []
  site := fun _ => { steps := [], parent := .other }

/-- A context with the oracles of the examples and an empty component. -/
def x : Ctx := mkCtx syn st {} default

/-- A `bind:value` directive with the value `v`. -/
def d (v : Option AttrValue) : Directive :=
  { kind := .bind, name := "value", modifiers := [], value := v, nameSpan := ⟨0, 5⟩, span := ⟨0, 9⟩ }

/-- `{s}` as a value. -/
def braces (s : String) : Option AttrValue := some (.expression (e s) false ⟨0, 0⟩)

/-- The tree of `value!`. -/
theorem reads_value : Reads x (e "value!") (.ts (.ident "value")) :=
  .ts (e' := e "value") rfl (by decide) (.ident rfl)

/-- The tree of `(obj! as T).a as string`. -/
theorem reads_member :
    Reads x (e "(obj! as T).a as string") (.ts (.member (.ts (.ts (.ident "obj"))) "a")) :=
  .ts (e' := e "(obj! as T).a") rfl (by decide)
    (.member (o := e "obj! as T") (p := .name "a") rfl (fun _ h => by cases h) (by decide)
      (.ts (e' := e "obj!") rfl (by decide)
        (.ts (e' := e "obj") rfl (by decide) (.ident rfl))))

/-- `ErasesTo` holds for `bind:value={value!}` and `bind:value={value}`. -/
theorem erases_value : ErasesTo x (d (braces "value!")) (d (braces "value")) :=
  ⟨rfl, rfl, rfl, rfl, _, _, _, rfl, rfl, reads_value, .ident rfl⟩

/-- `ErasesTo` holds for `bind:value={(obj! as T).a as string}` and `bind:value={obj.a}`. -/
theorem erases_member :
    ErasesTo x (d (braces "(obj! as T).a as string")) (d (braces "obj.a")) :=
  ⟨rfl, rfl, rfl, rfl, _, _, _, rfl, rfl, reads_member,
    .member (o := e "obj") (p := .name "a") rfl (fun _ h => by cases h) (by decide) (.ident rfl)⟩

/-- The hypothesis of `ts_erasure_rules` holds for a function that removes the wrappers of
    `bind:value={value!}`, which is not the identity. -/
example : ∃ f : Directive → Directive, f (d (braces "value!")) = d (braces "value") ∧
    ∀ d, d.kind = .bind → f d = d ∨ ErasesTo x d (f d) := by
  refine ⟨fun d' => if d' = d (braces "value!") then d (braces "value") else d', ite_eq_left rfl, ?_⟩
  intro d' _
  dsimp only
  split
  · rename_i h; rw [h]; exact .inr erases_value
  · exact .inl rfl

/-- The hypotheses of `ts_erasure_ident` and `ts_erasure_member`. -/
example (σ : BStore) : accessGet x.syn (d (braces "value!")) σ = σ.vars.lookup "value" :=
  (ts_erasure_ident rfl reads_value rfl σ .undef).2.1

example (σ : BStore) : accessGet x.syn (d (braces "(obj! as T).a as string")) σ =
    (σ.vars.lookup "obj").bind (σ.getProp · "a") :=
  (ts_erasure_member rfl reads_member rfl σ .undef).2.1

/-- The oracles of the examples answer like a parser (`Parts`). -/
theorem parts : Parts x := by
  constructor <;> intros <;> rename_i h <;> simp only [x, mkCtx, syn] at h <;>
    repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rename_i ht; rw [ht]; decide)

/-- The hypotheses of `shorthand_place` and `shorthand_reference` hold for `bind:value`, whose
    longhand is another directive. -/
example : longhand syn (d none) ≠ d none ∧ syn.shape (nameJs (d none)) = .identifier "value" ∧
    syn.references (nameJs (d none)) = [⟨"value", ⟨0, 5⟩, .read, 0, false⟩] := by
  refine ⟨?_, rfl, rfl⟩
  unfold longhand
  rw [ite_eq_left ⟨rfl, rfl, by decide⟩]
  intro h; cases h

/-- The rewritings of the modifiers and of the quotes are not the identity. -/
example : withModifiers (fun _ => ["m"]) (d none) ≠ d none ∧
    unquote (d (some (.chunks .double [.expression (e "value") ⟨0, 0⟩]))) ≠
      d (some (.chunks .double [.expression (e "value") ⟨0, 0⟩])) := by
  constructor <;> intro h <;> cases h

/-- The oracles of the examples answer like a parser for an identifier reference. -/
theorem identAnswers : IdentAnswers syn st where
  this e h := by
    simp only [syn] at h
    repeat' split at h
    all_goals simp at h
  references e _ h := by
    have ht : e.text = "value" ∨ e.text = "obj" := by
      simp only [syn] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (rename_i ht; exact .inl ht)
        | (rename_i ht; exact .inr ht)
    exact ite_eq_left ht
  declarations _ _ _ := rfl
  await _ _ _ := rfl
  classes _ _ _ := rfl
  labels _ _ _ := rfl

/-- The component `{#if value}<input bind:value />{/if}`. -/
def shortComponent : Component :=
  { (default : Component) with
    fragment := [.ifBlock { branches := [{ test := e "value", body := [.element
      { form := .regular, name := "input", nameSpan := ⟨0, 0⟩, attributes := [.directive (d none)],
        children := [], ending := .selfClosing, span := ⟨0, 0⟩ }], span := ⟨0, 0⟩ }], alternate := none, span := ⟨0, 0⟩ }] }

/-- The hypotheses of `check_shorthand` hold, and the longhand is another component. -/
example (o : CheckOptions) : mapBind (longhand syn) shortComponent ≠ shortComponent ∧
    SameDiags (check syn st o (mapBind (longhand syn) shortComponent))
      (check syn st o shortComponent) := by
  have hc : classRefOccs syn st shortComponent = [] :=
    List.flatMap_eq_nil_iff.2 (fun f _ => rfl)
  refine ⟨?_, check_shorthand identAnswers o shortComponent hc⟩
  have h : longhand syn (d none) = d (some (.expression (nameJs (d none)) false ⟨0, 5⟩)) := by
    unfold longhand
    exact ite_eq_left ⟨rfl, rfl, by decide⟩
  intro hc
  simp [mapBind, shortComponent, mapNodes, mapNode, mapIf, mapBranches, mapBranch, mapElement,
    mapItem, h] at hc
  exact absurd (hc.2.1 rfl) (by intro h; cases h)

end SvelteStatic.Pkg11Bindings01.Examples
