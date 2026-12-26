/-
  Annex D.7 (SvelteSSR), work package 92-annex-c-diagnostics-05: **a11y.warning-only**, "a component for
  which warnings of this clause are reported MUST compile successfully, and MUST render, hydrate and
  update exactly as it would if no such warning were reported".

  `outcome` is the whole way of a program from its components to its DOM, which the subcommand
  `compile-run` runs:

  * the diagnostics of every component, with all its compile options and its comments
    (`checkIgnores`, the function of the subcommand `check-ignores`); one of severity error rejects
    the program (sec-diagnostic-codes);
  * the lowering of every template with the compile options (`lowerComponentCo`);
  * the behavior of the program for a list of root scopes (`behave`): the client mounts it with the
    first one and updates it for each of the others (`mount`, `update`), the server renders it with
    each of them (`ssrTree`), and the client hydrates each server output (`hydrate`).

  "If no such warning were reported" is said in the two ways in which a program can have the same
  components without the warnings: `silent`, the same components with a `warningFilter` that rejects
  every code of the clause; and `SameButSilence`, any other `warningFilter` and any other text of the
  comments, `svelte-ignore` comments among them. `warning_only` and `outcome_silence` prove that the
  outcome is equal: the acceptance, the errors, and the behavior in every step.
-/
import SvelteSSR.Exe
import SvelteSSR.Pkg92AnnexCDiagnostics05Lower
import SvelteStatic.Pkg92AnnexCDiagnostics05Options
import SvelteStatic.Pkg02Markup05Reqs

namespace SvelteSSR.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteRender
open SvelteStatic (Severity OptValue unifiedLate)
open SvelteStatic.A11y (A11yCode)
open SvelteStatic.Unified (UDiag UCode UInput)
open SvelteStatic.Pkg02Markup05 (JsFacts checkIgnores rawCheck rulesRaw mutedInput mute muteNodes
  ownCode bidiDiags wordWarnings mem_checkIgnores)
open SvelteStatic.Pkg92AnnexCDiagnostics05 (noFilter passes passes_error filter_exact)

/-! ## The compiler -/

/-- A component of a program: its name, the props that it declares with their defaults, the input
    of its check (all its compile options, the answers of the oracles about its JavaScript), and the
    abstract syntax of its source text. -/
structure Source where
  name : String
  props : List (String × Option Js) := []
  input : UInput
  facts : JsFacts := {}
  component : Component

/-- The diagnostics that the compiler reports for a component (sec-diagnostic-codes). -/
def diagnostics (s : Source) : List UDiag := checkIgnores s.input s.facts s.component

/-- Whether a diagnostic is a compile error (sec-diagnostics-catalogue-compile-errors). -/
def isError (d : UDiag) : Bool := d.severity == .error

/-- The compile errors of a component. -/
def errors (s : Source) : List UDiag := (diagnostics s).filter isError

/-- The compile options that change the DOM (options.namespace, options.preserve-whitespace), from the
    options object. -/
def runOptions (o : OptValue) : Rows.CompileRun where
  ns := match o.get "namespace" with
    | .string "html" => some .html
    | .string "svg" => some .svg
    | .string "mathml" => some .mathml
    | _ => none
  preserveWhitespace := match o.get "preserveWhitespace" with
    | .bool b => some b
    | _ => none

/-- The output of the compiler for a component: its template lowered with its compile options. -/
def lowered (names : List String) (rc : Js → Option (String × List Js × Bool)) (s : Source) :
    Lower.LM (String × CompDef) := do
  let body ← Rows.lowerComponentCo (runOptions s.input.compileOptions) names rc s.component.fragment
  pure (s.name, { props := s.props, body := body })

/-- The program of the components: the components and the table of their snippets
    (sec-annex-d-render-core), or what the model does not cover. -/
def program (rc : Js → Option (String × List Js × Bool)) (ss : List Source) : Except String Prog := do
  let (comps, st) ← (ss.mapM (lowered (ss.map (·.name)) rc)).run {}
  pure { snippets := st.snippets, comps := comps }

/-! ## The behavior of a program -/

section
variable {V : Type} (S : SCtx V) (M : Markers) (P : Prog) (body : List RNode) (fuel : Nat)

/-- The instances of the client after the mount and after each update (sec-mount,
    sec-annex-d-render-operational): `cur` is the instance before the step, if there is one. -/
def clientSteps : Nat → Option (List (Inst V)) → List (Scope V) → List (R V (List (Inst V)))
  | _, _, [] => []
  | g, cur, sc :: scs =>
    let r := match cur with
      | none => mount P S.toRCtx g fuel [] sc body
      | some is => update P S.toRCtx g fuel [] sc body is
    r :: clientSteps (g + 1) (match r with | .ok is => some is | .error _ => none) scs

/-- The server output for a root scope: the nodes of the body and of the head (sec-rendercomponent). -/
def serverOut (sc : Scope V) : R V (List (DNode (Lis V)) × List (DNode (Lis V))) :=
  ssrTree P S M fuel sc body

/-- The hydration of the server output for a root scope, parsed as HTML (sec-hydrate). -/
def hydrated (sc : Scope V) : R V (Outcome V) :=
  (serverOut S M P body fuel sc).map fun out =>
    hydrate P S M 0 fuel sc body (parseHtml (serList out.1)) out.2 true

/-- What a program does for a list of root scopes: it renders and updates on the client, renders on
    the server, and hydrates. -/
structure Behavior (V : Type) where
  client : List (R V (List (Inst V)))
  server : List (R V (List (DNode (Lis V)) × List (DNode (Lis V))))
  hydration : List (R V (Outcome V))

/-- The behavior of the component `body` of the program `P` for the root scopes `scs`. -/
def behave (scs : List (Scope V)) : Behavior V where
  client := clientSteps S P body fuel 0 none scs
  server := scs.map (serverOut S M P body fuel)
  hydration := scs.map (hydrated S M P body fuel)

end

section
variable {V : Type} (S : SCtx V) (M : Markers) (rc : Js → Option (String × List Js × Bool))
  (main : String) (fuel : Nat) (scs : List (Scope V))

/-- **The outcome of a program** (sec-diagnostic-codes, sec-mount, sec-rendercomponent, sec-hydrate):
    its compile errors, when a component has one; otherwise the behavior of the compiled program (or
    what the model does not cover). The warnings are reported (`diagnostics`), next to this. -/
def outcome (ss : List Source) : Except (List UDiag) (Except String (Behavior V)) :=
  match ss.flatMap errors with
  | [] => .ok (do
      let P ← program rc ss
      match P.comp main with
      | some d => pure (behave S M P d.body fuel scs)
      | none => throw s!"unknown main component {main}")
  | es => .error es

/-! ## What the compile errors depend on -/

/-- The compile errors of a component are those of the rules for the component with its comments
    emptied and without a filter. -/
theorem errors_eq (s : Source) : errors s =
    (unifiedLate (noFilter (mutedInput s.input)) (mute s.component)).filter
      (fun d => isError d && !ownCode d.code) := by
  have hw : ∀ l : List UDiag, (∀ d ∈ l, isError d = false) → l.filter isError = [] := fun l h =>
    List.filter_eq_nil_iff.mpr (fun d hd => by rw [h d hd]; simp)
  have hk : ∀ l : List UDiag, (l.filter (SvelteStatic.Pkg02Markup05.keptB s.input s.facts s.component)).filter
      isError = l.filter isError := by
    intro l
    rw [List.filter_filter]
    refine List.filter_congr fun d _ => ?_
    unfold SvelteStatic.Pkg02Markup05.keptB isError
    cases d.severity == Severity.error <;> simp
  unfold errors diagnostics checkIgnores
  rw [hk]
  unfold rawCheck
  rw [List.filter_append, hw (List.filter _ (bidiDiags _ _ _ ++ _)) ?_, List.append_nil]
  · unfold rulesRaw
    rw [filter_exact, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun d _ => ?_
    cases he : isError d with
    | false => simp
    | true =>
      have : d.severity = .error := by
        unfold isError at he
        cases h : d.severity with
        | error => rfl
        | warning => rw [h] at he; cases he
      rw [passes_error _ d this]; simp
  · intro d hd
    have hd := (List.mem_filter.mp hd).1
    have : d.code = .ext .bidirectional_control_characters ∨ d.code = .ext .unknown_code ∨
        d.code = .ext .legacy_code := by
      rcases List.mem_append.mp hd with h | h
      · refine .inl ?_
        unfold bidiDiags at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
          rw [(List.mem_replicate.mp h).2]; rfl
        · obtain ⟨l, _, rfl⟩ := List.mem_map.mp h; rfl
      · exact .inr (word_code h)
    unfold isError UDiag.severity
    rcases this with h | h | h <;> rw [h] <;> rfl
where
  word_code {d : UDiag} (h : d ∈ wordWarnings s.input s.facts s.component) :
      d.code = .ext .unknown_code ∨ d.code = .ext .legacy_code :=
    SvelteStatic.Pkg02Markup05.wordWarnings_code _ _ _ h

/-- An accessibility diagnostic is not a compile error. -/
theorem a11y_not_error (d : UDiag) (k : A11yCode) (h : d.code = .a11y k) : isError d = false := by
  unfold isError UDiag.severity; rw [h]; rfl

/-- **a11y.warning-only, "MUST compile successfully"**: when no component of a program has a
    diagnostic besides warnings and accessibility diagnostics, the program compiles; and when a
    program is rejected, none of the reported errors is an accessibility diagnostic, so there is one
    that would reject it without them. -/
theorem compiles (ss : List Source) :
    ((∀ s ∈ ss, ∀ d ∈ diagnostics s, d.severity = .warning ∨ ∃ k, d.code = .a11y k) →
      ∃ b, outcome S M rc main fuel scs ss = .ok b) ∧
    (∀ es, outcome S M rc main fuel scs ss = .error es →
      es ≠ [] ∧ ∀ d ∈ es, d.severity = .error ∧ ∀ k, d.code ≠ .a11y k) := by
  constructor
  · intro h
    have : ss.flatMap errors = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro s hs
      unfold errors
      rw [List.filter_eq_nil_iff]
      intro d hd he
      rcases h s hs d hd with h | ⟨k, h⟩
      · unfold isError at he; rw [h] at he; cases he
      · rw [a11y_not_error d k h] at he; cases he
    unfold outcome
    rw [this]
    exact ⟨_, rfl⟩
  · intro es h
    unfold outcome at h
    split at h
    · cases h
    · rename_i hne
      cases h
      refine ⟨hne, fun d hd => ?_⟩
      obtain ⟨s, _, hd⟩ := List.mem_flatMap.mp hd
      have he := (List.mem_filter.mp hd).2
      constructor
      · unfold isError at he
        cases hs : d.severity with
        | error => rfl
        | warning => rw [hs] at he; cases he
      · intro k hk
        rw [a11y_not_error d k hk] at he; cases he

/-! ## The same program without the warnings -/

/-- The components `s` and `s'` are the same but for what suppresses warnings: the `warningFilter`
    option (`filtered`) and the text of the comments of the template and of the JavaScript (`mute`,
    `mutedInput`: the comments, `svelte-ignore` comments or others, are at the same places). -/
structure SameButSilence (s s' : Source) : Prop where
  name : s.name = s'.name
  props : s.props = s'.props
  input : noFilter (mutedInput s.input) = noFilter (mutedInput s'.input)
  component : mute s.component = mute s'.component

theorem lowered_silence {s s' : Source} (h : SameButSilence s s') (names : List String) :
    lowered names rc s = lowered names rc s' := by
  have ho := congrArg UInput.compileOptions h.input
  change s.input.compileOptions = s'.input.compileOptions at ho
  have hf : muteNodes s.component.fragment = muteNodes s'.component.fragment :=
    congrArg Component.fragment h.component
  unfold lowered
  rw [← lowerCo_mute names rc _ s.component.fragment, hf, lowerCo_mute, ho, h.name, h.props]

/-- The components of two programs correspond, in order. -/
inductive AllSame : List Source → List Source → Prop where
  | nil : AllSame [] []
  | cons {s s' : Source} {ss ss' : List Source} : SameButSilence s s' → AllSame ss ss' →
      AllSame (s :: ss) (s' :: ss')

theorem allSame_eqs {ss ss' : List Source} (h : AllSame ss ss') :
    ss.flatMap errors = ss'.flatMap errors ∧ ss.map (·.name) = ss'.map (·.name) ∧
      ∀ names, ss.mapM (lowered names rc) = ss'.mapM (lowered names rc) := by
  induction h with
  | nil => exact ⟨rfl, rfl, fun _ => rfl⟩
  | cons h _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, fun names => ?_⟩
    · rw [List.flatMap_cons, List.flatMap_cons, h1, errors_eq, errors_eq, h.input, h.component]
    · rw [List.map_cons, List.map_cons, h2, h.name]
    · rw [List.mapM_cons, List.mapM_cons, h3, lowered_silence rc h]

/-- **The outcome does not depend on what suppresses warnings** (a11y.warning-only): two programs whose
    components are the same but for the `warningFilter` option and the text of their comments have the
    same outcome: both are rejected, with the same errors, or both compile, and then the client
    creates the same instances at the mount and in every update, the server the same body and head,
    and the hydration gives the same result, for all root scopes, every oracle of JavaScript and
    all compile options. So a component whose accessibility warnings are reported and the same
    component with `svelte-ignore` comments that suppress them do the same. -/
theorem outcome_silence {ss ss' : List Source} (h : AllSame ss ss') :
    outcome S M rc main fuel scs ss = outcome S M rc main fuel scs ss' := by
  obtain ⟨h1, h2, h3⟩ := allSame_eqs rc h
  unfold outcome program
  rw [h1, h2, h3]

/-- The names of the codes of the clause (sec-a11y-diagnostics). -/
def a11yNames : List String :=
  ([.a11y_accesskey, .a11y_aria_activedescendant_has_tabindex, .a11y_aria_attributes,
    .a11y_autocomplete_valid, .a11y_autofocus, .a11y_click_events_have_key_events,
    .a11y_consider_explicit_label, .a11y_distracting_elements, .a11y_figcaption_index,
    .a11y_figcaption_parent, .a11y_hidden, .a11y_img_redundant_alt,
    .a11y_incorrect_aria_attribute_type, .a11y_incorrect_aria_attribute_type_boolean,
    .a11y_incorrect_aria_attribute_type_id, .a11y_incorrect_aria_attribute_type_idlist,
    .a11y_incorrect_aria_attribute_type_integer, .a11y_incorrect_aria_attribute_type_token,
    .a11y_incorrect_aria_attribute_type_tokenlist, .a11y_incorrect_aria_attribute_type_tristate,
    .a11y_interactive_supports_focus, .a11y_invalid_attribute,
    .a11y_label_has_associated_control, .a11y_media_has_caption, .a11y_misplaced_role,
    .a11y_misplaced_scope, .a11y_missing_attribute, .a11y_missing_content,
    .a11y_mouse_events_have_key_events, .a11y_no_abstract_role,
    .a11y_no_interactive_element_to_noninteractive_role,
    .a11y_no_noninteractive_element_interactions,
    .a11y_no_noninteractive_element_to_interactive_role, .a11y_no_noninteractive_tabindex,
    .a11y_no_redundant_roles, .a11y_no_static_element_interactions, .a11y_positive_tabindex,
    .a11y_role_has_required_aria_props, .a11y_role_supports_aria_props,
    .a11y_role_supports_aria_props_implicit, .a11y_unknown_aria_attribute,
    .a11y_unknown_role] : List A11yCode).map A11yCode.name

theorem mem_a11yNames (k : A11yCode) : k.name ∈ a11yNames := by
  unfold a11yNames
  refine List.mem_map_of_mem ?_
  cases k <;> decide

/-- The same component, compiled with a `warningFilter` that also rejects every code of the clause. -/
def silent (s : Source) : Source :=
  { s with input := { s.input with filtered := a11yNames ++ s.input.filtered } }

theorem silent_same (s : Source) : SameButSilence s (silent s) := ⟨rfl, rfl, rfl, rfl⟩

theorem allSame_silent : ∀ ss : List Source, AllSame ss (ss.map silent)
  | [] => .nil
  | s :: ss => .cons (silent_same s) (allSame_silent ss)

theorem silent_reports_none (s : Source) : ∀ d ∈ diagnostics (silent s), ∀ k, d.code ≠ .a11y k := by
  intro d hd k hk
  have hr := ((mem_checkIgnores _ _ _ d).mp hd).1
  unfold rawCheck at hr
  rcases List.mem_append.mp hr with h | h
  · have h1 := (List.mem_filter.mp h).1
    rw [filter_exact] at h1
    have h2 := (List.mem_filter.mp h1).2
    have h3 : d.severity = .warning := by unfold UDiag.severity; rw [hk]; rfl
    have h4 : d.code.name = k.name := by rw [hk]; rfl
    have h5 : (mutedInput (silent s).input).filtered.contains d.code.name = true := by
      rw [h4, List.contains_iff_mem]
      exact List.mem_append_left _ (mem_a11yNames k)
    simp only [passes, h3, h5] at h2
    cases h2
  · have h1 := (List.mem_filter.mp h).2
    have h4 : d.code.name = k.name := by rw [hk]; rfl
    have h5 : (silent s).input.filtered.contains d.code.name = true := by
      rw [h4, List.contains_iff_mem]
      exact List.mem_append_left _ (mem_a11yNames k)
    rw [h5] at h1
    cases h1

/-- **a11y.warning-only**: for every program, all compile options, all root scopes and every oracle of
    JavaScript, the program with the same components for which no accessibility warning is reported
    (`silent`) has the same outcome: it is accepted exactly when the program is, and then the client
    renders and updates the same instances, the server gives the same body and head, and the hydration
    of the server output gives the same result. -/
theorem warning_only (ss : List Source) :
    (∀ s ∈ ss.map silent, ∀ d ∈ diagnostics s, ∀ k, d.code ≠ .a11y k) ∧
      outcome S M rc main fuel scs ss = outcome S M rc main fuel scs (ss.map silent) := by
  refine ⟨fun s hs => ?_, outcome_silence S M rc main fuel scs (allSame_silent ss)⟩
  obtain ⟨s', _, rfl⟩ := List.mem_map.mp hs
  exact silent_reports_none s'

end

end SvelteSSR.Pkg92AnnexCDiagnostics05
