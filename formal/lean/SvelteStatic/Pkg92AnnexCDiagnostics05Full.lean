/-
  Annex D.5 (SvelteStatic), work package 92-annex-c-diagnostics-05, part 4: the accessibility warnings of
  `checkIgnores`, the function of the subcommand `check-ignores`, from which the tests of the package are
  generated and with which `outcome` (a11y.warning-only) decides about a program.

  Parts 1 to 3 are about `a11yCheck` and `unifiedLate`. `checkIgnores` is another function: it runs the
  rules on the component without its comments and decides from the spans of the nodes which warnings the
  comments suppress. The theorems here state for it a11y.mode-independent (`check_mode_independent`),
  a11y.warning-filter (`check_filter_exact`, `check_warning_filter`), a11y.scope.custom-renderer
  (`check_custom_renderer`), and the part of a11y.ignore that needs no fact about the spans
  (`check_ignore`).
-/
import SvelteStatic.Pkg92AnnexCDiagnostics05Options
import SvelteStatic.Pkg02Markup05Reqs

namespace SvelteStatic.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteStatic.A11y SvelteStatic.Unified SvelteStatic.Pkg02Markup05

theorem a11yOf_filter (p : UDiag → Bool) : ∀ l : List UDiag,
    a11yOf (l.filter p) = (a11yOf l).filter (fun d => p (UDiag.ofA11y d))
  | [] => rfl
  | ⟨k, sp⟩ :: l => by
    have ih := a11yOf_filter p l
    unfold a11yOf at ih ⊢
    cases h : p ⟨k, sp⟩ <;> cases k <;> simp_all [UDiag.ofA11y]

theorem filterMap_mem_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α},
    (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (.head _),
      filterMap_mem_congr fun b hb => h b (.tail _ hb)]

/-- The codes that `checkIgnores` computes itself are no accessibility codes. -/
theorem a11yOf_own (u : UInput) (js : JsFacts) (c : Component) (p : UDiag → Bool) :
    a11yOf ((bidiDiags (stOf u) js c ++ wordWarnings u js c).filter p) = [] := by
  refine a11yOf_none fun d hd k hk => ?_
  rcases List.mem_append.mp (List.mem_filter.mp hd).1 with h | h
  · rw [bidiDiags_code js c h] at hk; cases hk
  · rcases wordWarnings_code u js c h with h | h <;> rw [h] at hk <;> cases hk

/-- The mode has no effect on the warnings of a component whose comments are emptied. -/
theorem warnings_mute (r r' : Bool) (orc : A11y.JsText) (m : RendererModule) (c : Component) :
    a11yWarnings r orc m (mute c) = a11yWarnings r' orc m (mute c) := by
  have hr : ∀ r, (a11yRaw orc (mute c)).filterMap (fun w =>
      if ignored r w.ignores w.rule.code then none else some (⟨w.rule.code, w.span⟩ : A11yDiag)) =
        (a11yRaw orc (mute c)).filterMap (fun w => some ⟨w.rule.code, w.span⟩) := by
    intro r
    refine filterMap_mem_congr fun w hw => ?_
    rw [(a11yRaw_mute orc c).2 w hw]
    rfl
  cases m with
  | module s => rfl
  | null => exact (hr r).trans (hr r').symm
  | unset => exact (hr r).trans (hr r').symm

/-- The accessibility warnings before `svelte-ignore` comments suppress some of them, for any renderer. -/
theorem raw_a11y (u : UInput) (js : JsFacts) (c : Component) :
    a11yOf (rawCheck u js c) =
      (a11yOn u (mute c)).filter (fun d => !u.filtered.contains d.code.name) := by
  have h1 : a11yOf (rulesRaw u c) = a11yOf (unifiedLate (mutedInput u) (mute c)) := by
    unfold rulesRaw
    rw [a11yOf_filter]
    exact List.filter_eq_self.mpr fun d _ => by simp [ownCode, UDiag.ofA11y]
  have h2 : a11yOn (mutedInput u) (mute c) = a11yOn u (mute c) := by
    unfold a11yOn
    rw [a11yCheck_eq, a11yCheck_eq]
    exact warnings_mute _ _ _ _ c
  unfold rawCheck
  rw [a11yOf_append, a11yOf_own, List.append_nil, h1, a11yOf_unifiedLate, h2]
  rfl

/-- For a component that renders to the DOM, they are the warnings of the checks (`a11yRaw`), without
    those that `warningFilter` rejects. -/
theorem raw_a11y_dom (u : UInput) (js : JsFacts) (c : Component) (h : ToDom u c) :
    a11yOf (rawCheck u js c) = ((a11yRaw u.text.toJsText c).map rawDiag).filter
      (fun d => !u.filtered.contains d.code.name) := by
  have h' := before_suppression u c h
  rw [a11yOf_unifiedLate] at h'
  have h2 : a11yOn (noFilter u) (mute c) = a11yOn u (mute c) := rfl
  rw [raw_a11y, ← h2, ← h']
  congr 1
  exact (List.filter_eq_self.mpr fun d _ => rfl).symm

/-- **a11y.mode-independent, for `check-ignores`**: before comments (`rawCheck`) and without a
    `warningFilter`, the accessibility warnings are the same list for any two inputs with which the
    component renders to the DOM: any compile options, answers about the JavaScript, and comments and
    literals of the JavaScript (`js`). -/
theorem check_mode_independent (u u' : UInput) (js js' : JsFacts) (c : Component)
    (ht : u.text = u'.text) (h : ToDom u c) (h' : ToDom u' c) :
    a11yOf (rawCheck (noFilter u) js c) = a11yOf (rawCheck (noFilter u') js' c) := by
  rw [raw_a11y_dom (noFilter u) js c h, raw_a11y_dom (noFilter u') js' c h']
  show ((a11yRaw u.text.toJsText c).map rawDiag).filter _ = _
  rw [ht]
  rfl

/-- **a11y.warning-filter, for `check-ignores`**: the diagnostics with a `warningFilter` are those without
    it, in the same order, without the warnings that it rejects. -/
theorem check_filter_exact (u : UInput) (js : JsFacts) (c : Component) :
    checkIgnores u js c = (checkIgnores (noFilter u) js c).filter (passes u.filtered) := by
  have hk : keptB (noFilter u) js c = keptB u js c := rfl
  have hw : ∀ d ∈ bidiDiags (stOf u) js c ++ wordWarnings u js c,
      (!u.filtered.contains d.code.name) = passes u.filtered d := by
    intro d hd
    have : d.severity = .warning := by
      unfold UDiag.severity
      rcases List.mem_append.mp hd with h | h
      · rw [bidiDiags_code js c h]; rfl
      · rcases wordWarnings_code u js c h with h | h <;> rw [h] <;> rfl
    simp [passes, this]
  have hr : rawCheck u js c = (rawCheck (noFilter u) js c).filter (passes u.filtered) := by
    unfold rawCheck
    conv => rhs; rw [List.filter_append]
    refine app_congr ?_ ?_
    · unfold rulesRaw
      rw [filter_exact (mutedInput u), List.filter_filter, List.filter_filter]
      exact List.filter_congr fun d _ => Bool.and_comm _ _
    · rw [List.filter_filter]
      refine List.filter_congr fun d hd => ?_
      rw [hw d hd]
      simp [noFilter]
  unfold checkIgnores
  rw [hk, hr, List.filter_filter, List.filter_filter]
  exact List.filter_congr fun d _ => Bool.and_comm _ _

/-- **a11y.warning-filter, for `check-ignores`**: an accessibility warning whose code the filter rejects is
    not reported; every other diagnostic is reported as often as without the filter. -/
theorem check_warning_filter (u : UInput) (js : JsFacts) (c : Component) :
    (∀ d ∈ checkIgnores u js c, ∀ k, d.code = .a11y k → k.name ∉ u.filtered) ∧
    (∀ d, d.severity = .error ∨ d.code.name ∉ u.filtered →
      (checkIgnores u js c).countP (· = d) = (checkIgnores (noFilter u) js c).countP (· = d)) := by
  constructor
  · intro d hd k hk hf
    rw [check_filter_exact u js c] at hd
    have := (List.mem_filter.mp hd).2
    have hs : d.severity = .warning := by unfold UDiag.severity; rw [hk]; rfl
    have hn : d.code.name = k.name := by rw [hk]; rfl
    simp [passes, hs, hn, hf] at this
  · intro d hd
    rw [check_filter_exact u js c, count_filter_eq, ite_eq_left]
    rcases hd with h | h
    · exact passes_error _ d h
    · simp [passes, h]

/-- **a11y.scope.custom-renderer, for the full checks**: when ComponentRendererModule returns a String,
    neither `check-unified` nor `check-ignores` reports an accessibility warning, whatever the filter
    and the comments are. When it returns null or unset, `ToDom` holds, the hypothesis of `suppression`,
    `raw_a11y_dom` and `mode_independent`. -/
theorem check_custom_renderer (u : UInput) (js : JsFacts) (c : Component) (m : RendererModule)
    (h : Selects (uSyn u.groups u.syntax) u.renderer c m) :
    (∀ s, m = .module s → a11yOf (unifiedLate u c) = [] ∧ a11yOf (checkIgnores u js c) = []) ∧
    (m = .null ∨ m = .unset → ToDom u c) := by
  have hm := selects_sound h
  constructor
  · rintro s rfl
    have h0 : ∀ c', rendererModule (uSyn u.groups u.syntax) u.renderer c' = .module s →
        a11yOn u c' = [] := fun c' h => by unfold a11yOn; rw [a11yCheck_eq, h]; rfl
    constructor
    · rw [a11yOf_unifiedLate, h0 c hm]; rfl
    · unfold checkIgnores
      rw [a11yOf_filter, raw_a11y, h0 (mute c) hm]; rfl
  · intro hn s hs
    rw [hm] at hs
    subst hs
    rcases hn with h | h <;> cases h

/-- **ComponentRendererModule is total on the components that the compiler accepts**: without a
    `customRenderer` attribute, or with an option that is set, one `<svelte:options>` element and an
    attribute whose value is a String or null, `Selects` gives the result of `rendererModule`, and no
    other. So the hypothesis of `custom_renderer` leaves out no accepted component. -/
theorem selects_total (syn : JsSyntax) (opt : RendererOption) (c : Component)
    (h : NoCustom c ∨ opt ≠ .unset ∧ ∃ e a m, c.options = [e] ∧ FirstCustom e.attributes a ∧
      CustomValue syn a.value m) :
    ∀ m, Selects syn opt c m ↔ m = rendererModule syn opt c := by
  have ex : ∃ m, Selects syn opt c m := by
    rcases h with h | ⟨ho, e, a, m, hc, ha, hv⟩
    · cases opt with
      | unset => exact ⟨_, .unset c⟩
      | true_ => exact ⟨_, .true h⟩
      | module s => exact ⟨_, .string s h⟩
      | function r => cases r with
        | none => exact ⟨_, .returnsNull h⟩
        | some s => exact ⟨_, .returnsString s h⟩
    · exact ⟨_, .attribute ho hc ha hv⟩
  obtain ⟨m, hm⟩ := ex
  intro m'
  constructor
  · intro h; exact (selects_sound h).symm
  · rintro rfl; rw [selects_sound hm]; exact hm

/-! ## a11y.ignore for `check-ignores` -/

/-- **What `check-ignores` reports for the checked elements**: of the warnings of the checks, in order, the
    ones that neither the filter nor a comment removes; the comments enter only by the code and the
    span of the element whose checks give the warning, never by an attribute or a child of it. -/
theorem check_a11y (u : UInput) (js : JsFacts) (c : Component) (h : ToDom u c) :
    a11yOf (checkIgnores u js c) = ((a11yRaw u.text.toJsText c).map rawDiag).filter fun d =>
      !u.filtered.contains d.code.name && !suppressedB u js c (codeName (.a11y d.code)) d.span := by
  unfold checkIgnores
  rw [a11yOf_filter, raw_a11y_dom u js c h, List.filter_filter]
  refine List.filter_congr fun d _ => ?_
  have h1 : keptB u js c (UDiag.ofA11y d) = !suppressedB u js c (codeName (.a11y d.code)) d.span := by
    have hs : (UDiag.ofA11y d).severity = .warning := rfl
    have hp : parseCode (UDiag.ofA11y d).code = false := by simp [parseCode, UDiag.ofA11y]
    unfold keptB
    rw [hs, hp]
    rfl
  rw [h1, Bool.and_comm]

/-- **a11y.ignore, for `check-ignores`**: let `e` be a checked element with the rule `r` at a site `s` (an
    attribute, a token or the element itself) that occurs in the template of a component that renders to the
    DOM, and that is not within the JavaScript of the component (`hj`, `hs`: no element of a source text
    is). If the comments name the code of `r` nowhere for a node that has `e` in its span, the
    warning is reported, unless the filter rejects it; if one of them does, no warning with the code is
    reported at `e`. `Applies` (sec-svelte-ignore-scope) is the relation between a comment and the one node
    that it applies to: it mentions neither the site nor a comment for another element, such as one
    directly before the `figcaption` of a `figure`. -/
theorem check_ignore (u : UInput) (js : JsFacts) (c : Component) (h : ToDom u c)
    (hn : SpansNested c) {e : Element} {anc : List Anc} {cs : List String} {r : Rule} {s : Site}
    (hc : isChecked anc e = true) (ho : Occurs [] [] c.fragment e anc cs)
    (he : Emits u.text.toJsText ⟨e, anc⟩ r s) (hf : r.code.name ∉ u.filtered)
    (hj : ∀ n ∈ js.targets, ¬ Within e.span n)
    (hs : ∀ x ∈ c.scripts, ¬ Within e.span x.content.span) :
    (⟨.a11y r.code, e.span⟩ : UDiag) ∈ checkIgnores u js c ↔
      ¬ ∃ cm n, Applies c cm n ∧ Within e.span (nodeSpan n) ∧
        Ignoring (u.ctx c).runes cm.data (codeName (.a11y r.code)) := by
  have hraw : (⟨.a11y r.code, e.span⟩ : UDiag) ∈ rawCheck u js c := by
    have h1 : (⟨r.code, e.span⟩ : A11yDiag) ∈ a11yOf (rawCheck u js c) := by
      rw [raw_a11y_dom u js c h, List.mem_filter]
      refine ⟨List.mem_map.mpr ?_, by simp [hf]⟩
      have hx := (mem_checkedElements c ⟨⟨e, anc⟩, cs⟩).mpr ⟨hc, ho⟩
      exact ⟨⟨r, s, e.span, cs⟩, List.mem_flatMap.mpr ⟨_, hx,
        List.mem_map.mpr ⟨(r, s), (mem_elementWarnings _ _ _ _).mpr he, rfl⟩⟩, rfl⟩
    obtain ⟨d, hd, hk⟩ := List.mem_filterMap.mp h1
    obtain ⟨k, sp⟩ := d
    cases k <;> simp at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact hd
  have hb : codeName (.a11y r.code) ≠ "bidirectional_control_characters" := by
    cases r <;> decide +kernel
  rw [mem_checkIgnores, ← nodeIgnored_iff hn]
  constructor
  · rintro ⟨_, h | h | h⟩ hi
    · cases h
    · simp [parseCode] at h
    · exact h (.inl hi)
  · intro hi
    refine ⟨hraw, .inr (.inr ?_)⟩
    rintro (h | h | ⟨x, hx, h, _⟩ | ⟨_, _, n, hm, _, h, _⟩)
    · exact hi h
    · exact hb h.1
    · exact hs x hx h
    · exact hj n hm h

end SvelteStatic.Pkg92AnnexCDiagnostics05
