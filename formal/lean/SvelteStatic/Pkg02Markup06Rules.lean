/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: the requirements about placement and about the
  warnings for implicitly closed elements, for the whole of `checkAll` on a component:
  html.text-placement, html.placement.ancestor, html.placement.block-warning,
  html.placement.custom-elements, html.placement.template, html.placement.top-level,
  html.placement.boundary, html.template.no-placement-check, html.autoclose.warning-start and
  html.autoclose.warning-end.
-/
import SvelteStatic.Pkg02Markup06Placement

namespace SvelteStatic.Pkg02Markup06

open SvelteCore SvelteStatic.XCtx

variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String) (c : Component)

/-- What `checkAll` checks: the component with the answers of the oracles and the options. -/
def checked : XCtx := ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩

/-! ## From the rules to `checkAll` -/

theorem mem_rules {d : XDiagnostic} (hd : Clean.ok d.code = false) (y : XCtx) :
    d ∈ y.rules ↔ d ∈ y.checkPlacement ∨ d ∈ y.checkAutoClosed := by
  have no : ∀ {l : List XDiagnostic}, Clean.XClean l → d ∈ l → False := fun h hm => by
    have := h _ hm; rw [hd] at this; cases this
  constructor
  · intro h
    unfold rules at h
    simp only [List.mem_append] at h
    rcases h with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact (no (Clean.checkCompileOptions_clean _) h).elim
    · exact (no (Clean.checkOptionsAttributes_clean _) h).elim
    · exact (no (Clean.checkCustomElementProps_clean _) h).elim
    · exact (no (Clean.checkStructure_clean _) h).elim
    · exact .inl h
    · exact .inr h
    · exact (no (Clean.checkElements_clean _) h).elim
    · exact (no (Clean.checkBindings_clean _) h).elim
    · exact (no (Clean.checkTags_clean _) h).elim
    · exact (no (Clean.checkCustomRenderer_clean _) h).elim
    · exact (no (Clean.checkRuneUsage_clean _) h).elim
    · exact (no (Clean.checkTypeScript_clean _) h).elim
    · exact (no (Clean.checkBidi_clean _) h).elim
    · exact (no (Clean.checkIgnoreWords_clean _) h).elim
    · exact (no (Clean.flatMap (fun _ => Clean.nodesDiags_clean _ _ _)) h).elim
  · intro h
    unfold rules
    simp only [List.mem_append]
    rcases h with h | h <;> simp [h]

/-- A diagnostic with one of the three codes is reported when `checkPlacement` or `checkAutoClosed`
    gives it, except that a component of a custom renderer is exempt from the placement codes and that
    a warning can be ignored or filtered out (markup.ignore.suppress, options.compile.warning-filter). -/
theorem mem_checkAll {k : XCode} {s : Span} (hd : Clean.ok (.ext k) = false) :
    xdiag k s ∈ checkAll syn st jc co filtered c ↔
      (xdiag k s ∈ (checked syn st jc co c).checkPlacement ∨ xdiag k s ∈ (checked syn st jc co c).checkAutoClosed) ∧
      ((checked syn st jc co c).isCustomRenderer = true → rendererExempt (.ext k) = false) ∧
      (k.severity = .warning → k.name ∉ (checked syn st jc co c).x.scriptIgnoreCodes s ∧ k.name ∉ filtered) := by
  have base : xdiag k s ∉ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  have sev : ((xdiag k s).severity == .warning) = true ↔ k.severity = .warning := by
    show (k.severity == .warning) = true ↔ _
    cases k.severity <;> simp <;> rfl
  have gate : ∀ (l : List String), (!((xdiag k s).severity == .warning && l.contains (xdiag k s).code.name)) = true ↔
      (k.severity = .warning → k.name ∉ l) := by
    intro l
    rw [Bool.not_eq_true', Bool.and_eq_false_iff, ← Bool.not_eq_true, sev, ← Bool.not_eq_true, List.contains_iff_mem]
    show (_ ∨ k.name ∉ l) ↔ _
    by_cases h : k.severity = .warning <;> simp [h]
  rw [← mem_rules hd]
  unfold checkAll
  dsimp only
  rw [List.mem_filter, gate]
  have inner : xdiag k s ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ++
      (checked syn st jc co c).rules.filter (fun d => !(d.severity == .warning &&
        ((checked syn st jc co c).x.scriptIgnoreCodes d.span).contains d.code.name)) ↔
      xdiag k s ∈ (checked syn st jc co c).rules ∧
        (k.severity = .warning → k.name ∉ (checked syn st jc co c).x.scriptIgnoreCodes s) := by
    rw [List.mem_append, List.mem_filter]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact absurd h base
      · exact ⟨h, (gate _).mp h'⟩
    · rintro ⟨h, h'⟩
      exact .inr ⟨h, (gate _).mpr h'⟩
  show _ ∈ (if (checked syn st jc co c).isCustomRenderer = true then _ else _) ∧ _ ↔ _
  cases hr : (checked syn st jc co c).isCustomRenderer with
  | true =>
    simp only [ite_true, List.mem_filter]
    refine Iff.trans (and_congr_left' (and_congr_left' inner)) ?_
    show (_ ∧ (!rendererExempt (.ext k)) = true) ∧ _ ↔ _
    rw [Bool.not_eq_true']
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, fun _ => h3, fun h => ⟨h2 h, h4 h⟩⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h1, fun h => (h3 h).1⟩, h2 trivial⟩, fun h => (h3 h).2⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine Iff.trans (and_congr_left' inner) ?_
    constructor
    · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨h1, fun h => h.elim, fun h => ⟨h2 h, h4 h⟩⟩
    · rintro ⟨h1, -, h3⟩; exact ⟨⟨h1, fun h => (h3 h).1⟩, fun h => (h3 h).2⟩

theorem not_autoClosed {k : XCode} (h : k ≠ .element_implicitly_closed) (s : Span) (y : XCtx) :
    xdiag k s ∉ y.checkAutoClosed := by
  intro hm
  unfold checkAutoClosed at hm
  obtain ⟨_, _, hm⟩ := List.mem_map.mp hm
  cases hm; exact h rfl

theorem not_placement (s : Span) (y : XCtx) : xdiag .element_implicitly_closed s ∉ y.checkPlacement := by
  rw [mem_checkPlacement]
  rintro ⟨v, _, i, n, _, ⟨e, _, _, h⟩ | ⟨sp, _, h⟩⟩
  · obtain ⟨b, _, h⟩ := (mem_elementPlacement _ _ _ _ _).mp h
    unfold placementDiag XCtx.warn at h
    split at h
    · split at h <;> simp [xdiag] at h
    · simp [xdiag] at h
  · obtain ⟨_, h⟩ := (textPlacement_iff _ _ _).mp h
    simp [xdiag] at h

/-! ## Placement -/

/-- **The error `node_invalid_placement` for the whole of `checkAll`** (html.placement.parent,
    html.placement.ancestor, html.text-placement): for every component, all options and all answers of
    the oracles, it is reported at `s` exactly when some node of the template with the span `s` is
    misplaced. Components of a custom renderer are exempt. -/
theorem node_invalid_placement_iff (s : Span) :
    xdiag .node_invalid_placement s ∈ checkAll syn st jc co filtered c ↔
      (checked syn st jc co c).isCustomRenderer = false ∧
        ∃ anc l n, FragAt c anc l ∧ n ∈ l ∧ Misplaced anc n s := by
  rw [mem_checkAll _ _ _ _ _ _ rfl, placement_error]
  constructor
  · rintro ⟨⟨v, hv, n, hn, h⟩ | h, h2, -⟩
    · refine ⟨?_, v.ancestors, v.nodes, n, (visits_iff st c _ _).mp ⟨v, hv, rfl, rfl⟩, hn, h⟩
      cases hr : (checked syn st jc co c).isCustomRenderer with
      | false => rfl
      | true => exact absurd (h2 hr) (by decide)
    · exact absurd h (not_autoClosed (by decide) _ _)
  · rintro ⟨hr, anc, l, n, hF, hn, h⟩
    obtain ⟨v, hv, rfl, rfl⟩ := (visits_iff st c _ _).mpr hF
    exact ⟨.inl ⟨v, hv, n, hn, h⟩, by rw [hr]; exact nofun, nofun⟩

/-- **The warning `node_invalid_placement_ssr` for the whole of `checkAll`**
    (html.placement.block-warning): it is reported at `s` exactly when some regular element with the
    span `s` has an offending element behind a block, the code is not ignored for it
    (markup.ignore.suppress), and the `warningFilter` option does not remove it
    (options.compile.warning-filter). Components of a custom renderer are exempt. -/
theorem node_invalid_placement_ssr_iff (s : Span) :
    xdiag .node_invalid_placement_ssr s ∈ checkAll syn st jc co filtered c ↔
      (checked syn st jc co c).isCustomRenderer = false ∧
      "node_invalid_placement_ssr" ∉ (checked syn st jc co c).x.scriptIgnoreCodes s ∧
      "node_invalid_placement_ssr" ∉ filtered ∧
      ∃ v ∈ fragVisits st c, FragAt c v.ancestors v.nodes ∧ ∃ i e, v.nodes[i]? = some (.element e) ∧
        ElementOffends v.ancestors e true ∧ e.span = s ∧
        "node_invalid_placement_ssr" ∉ (checked syn st jc co c).x.nodeIgnores v i := by
  rw [mem_checkAll _ _ _ _ _ _ rfl, placement_warning]
  constructor
  · rintro ⟨⟨v, hv, h⟩ | h, h2, h3⟩
    · obtain ⟨h3, h4⟩ := h3 rfl
      refine ⟨?_, h3, h4, v, hv, (visits_iff st c _ _).mp ⟨v, hv, rfl, rfl⟩, h⟩
      cases hr : (checked syn st jc co c).isCustomRenderer with
      | false => rfl
      | true => exact absurd (h2 hr) (by decide)
    · exact absurd h (not_autoClosed (by decide) _ _)
  · rintro ⟨hr, h3, h4, v, hv, -, h⟩
    exact ⟨.inl ⟨v, hv, h⟩, by rw [hr]; exact nofun, fun _ => ⟨h3, h4⟩⟩

/-- An element is misplaced only as an element (sec-content-restrictions-errors). -/
theorem misplaced_element {anc : List Anc} {e : Element} {s : Span} :
    Misplaced anc (.element e) s ↔ ElementOffends anc e false ∧ s = e.span := by
  constructor
  · intro h
    cases h with
    | element h => exact ⟨h, rfl⟩
    | text h _ _ => cases h
  · rintro ⟨h, rfl⟩; exact .element h

/-- The names of html.text-placement. -/
theorem mem_textParents (a : String) : a ∈ textParents ↔ a = "table" ∨ a = "tbody" ∨ a = "thead" ∨
    a = "tfoot" ∨ a = "tr" ∨ a = "colgroup" ∨ a = "head" ∨ a = "html" ∨ a = "frameset" := by
  simp [textParents]

/-- **html.text-placement**: a text node that contains a code point other than space, tab, carriage
    return and line feed, or an expression tag, is misplaced exactly when its nearest enclosing regular
    element is one of the nine elements; a text node of white space never is. Blocks between them make
    no difference (`Nearest`). -/
theorem text_placement {anc : List Anc} {n : Node} {s : Span} (hn : ∀ e, n ≠ .element e) :
    Misplaced anc n s ↔ TextLike n s ∧ ∃ a, Nearest anc a ∧ (a = "table" ∨ a = "tbody" ∨ a = "thead" ∨
      a = "tfoot" ∨ a = "tr" ∨ a = "colgroup" ∨ a = "head" ∨ a = "html" ∨ a = "frameset") := by
  constructor
  · intro h
    cases h with
    | element h => exact absurd rfl (hn _)
    | text h1 h2 h3 => exact ⟨h1, _, h2, (mem_textParents _).mp h3⟩
  · rintro ⟨h1, a, h2, h3⟩
    exact .text h1 h2 ((mem_textParents a).mpr h3)

/-- **html.placement.ancestor**: the regular element `e` in a fragment enclosed by `anc`; the walk
    reaches, without a block, the regular element `a` beyond the parent `p` and the elements `ns`; if
    IsValidDescendant is false for the names from `p` to `a`, the compiler reports
    `node_invalid_placement` at `e`. -/
theorem ancestor_error {anc : List Anc} {l : List Node} {e : Element} {p a : String} {ns : List String}
    (hF : FragAt c anc l) (he : .element e ∈ l) (hr : e.form = .regular) (hs : Ctx.isSlotElement anc e = false)
    (hw : Reach anc (p :: ns) false a) (hv : isValidDescendant e.name (p :: ns ++ [a]) = false)
    (hc : (checked syn st jc co c).isCustomRenderer = false) :
    xdiag .node_invalid_placement e.span ∈ checkAll syn st jc co filtered c :=
  (node_invalid_placement_iff ..).mpr ⟨hc, anc, l, _, hF, he, .element ⟨hr, hs, _, _, hw, hv⟩⟩

/-- **html.placement.block-warning**: if every offending element of `e` lies behind a block, then `e`
    has no error, and if there is one, it has the warning (see `node_invalid_placement_ssr_iff` for the
    whole component). -/
theorem block_downgrades {anc : List Anc} {e : Element}
    (h : ∀ ns a b, Reach anc ns b a → Violates e.name ns a → b = true) :
    (∀ s, ¬ Misplaced anc (.element e) s) ∧
      (e.form = .regular → Ctx.isSlotElement anc e = false → (∃ ns a b, Reach anc ns b a ∧ Violates e.name ns a) →
        ElementOffends anc e true) := by
  constructor
  · intro s hm
    obtain ⟨⟨-, -, ns, a, hw, hv⟩, -⟩ := misplaced_element.mp hm
    cases h _ _ _ hw hv
  · rintro hr hs ⟨ns, a, b, hw, hv⟩
    cases h _ _ _ hw hv
    exact ⟨hr, hs, ns, a, hw, hv⟩

/-! ### Custom elements -/

/-- **html.placement.custom-elements**, a child whose name contains `-`: it has no offending element,
    neither the parent nor an element further outwards. -/
theorem custom_child {anc : List Anc} {e : Element} (h : e.name.contains '-' = true) (b : Bool) :
    ¬ ElementOffends anc e b := by
  rintro ⟨-, -, ns, a, -, hv⟩
  cases ns with
  | nil => simp only [Violates, isValidChild_custom_child _ _ h] at hv; cases hv
  | cons p ns => simp only [Violates, isValidDescendant_custom _ _ h] at hv; cases hv

/-- **html.placement.custom-elements**, a parent whose name contains `-`: it is no offending element
    for its children. -/
theorem custom_parent (n a : String) (h : a.contains '-' = true) : ¬ Violates n [] a := by
  simp [Violates, isValidChild_custom_parent _ _ h]

/-- Only the entries of `dt` and `dd` have a reset list (sec-content-model-table). -/
theorem reset_entries {a : String} {r : ContentRule} (h : contentRule a = some r) :
    if a = "dt" ∨ a = "dd" then r.reset = ["dl"] ∧ r.descendant = ["dt", "dd"] else r.reset = [] := by
  have h := lookup_mem _ _ _ h
  have key : ∀ x ∈ contentTable, if x.1 = "dt" ∨ x.1 = "dd" then x.2.reset = ["dl"] ∧ x.2.descendant = ["dt", "dd"]
      else x.2.reset = [] := by
    simp [contentTable]
  exact key _ h

/-- **html.placement.custom-elements**, the elements `p :: ns` between an element named `n` and its
    ancestor `a`: a name with `-` (or `dl`) among them keeps `a` from being an offending element only if
    `a` is `dt` or `dd`; for every other `a` they make no difference. -/
theorem custom_between (n p : String) (ns : List String) (a : String) :
    Violates n (p :: ns) a ↔ n.contains '-' = false ∧
      ((a = "dt" ∨ a = "dd") ∧ (n = "dt" ∨ n = "dd") ∧ (∀ m ∈ p :: ns, m.contains '-' = false ∧ m ≠ "dl") ∨
       (a ≠ "dt" ∧ a ≠ "dd") ∧ ∃ r, contentRule a = some r ∧ n ∈ r.descendant) := by
  have h1 : (p :: ns ++ [a]).getLast? = some a := List.getLast?_concat
  have h2 : (p :: ns ++ [a]).dropLast = p :: ns := List.dropLast_concat
  simp only [Violates, isValidDescendant, h1, h2]
  cases n.contains '-' with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_and]
    cases hr : contentRule a with
    | none =>
      constructor
      · intro h; cases h
      · rintro (⟨h | h, -⟩ | ⟨-, _, h, -⟩)
        · subst h; exact absurd hr (by decide +kernel)
        · subst h; exact absurd hr (by decide +kernel)
        · cases h
    | some r =>
      have he := reset_entries hr
      by_cases ha : a = "dt" ∨ a = "dd"
      · rw [ite_eq_left ha] at he
        simp only [he.1, he.2, ha, true_and]
        have : ¬ (a ≠ "dt" ∧ a ≠ "dd") := by rcases ha with h | h <;> simp [h]
        simp only [this, false_and, or_false]
        cases hm : (p :: ns).any (fun m => m.contains '-' || ["dl"].contains m) with
        | true =>
          simp only [List.any_eq_true, Bool.or_eq_true] at hm
          obtain ⟨m, hm, hm'⟩ := hm
          constructor
          · intro h; simp at h
          · rintro ⟨-, h⟩
            obtain ⟨h3, h4⟩ := h m hm
            rcases hm' with h5 | h5
            · rw [h3] at h5; cases h5
            · simp at h5; exact absurd h5 h4
        | false =>
          simp only [List.any_eq_false, Bool.or_eq_true, not_or, Bool.not_eq_true] at hm
          have : ∀ m ∈ p :: ns, m.contains '-' = false ∧ m ≠ "dl" := fun m h => by
            obtain ⟨h1, h2⟩ := hm m h
            exact ⟨h1, by simpa using h2⟩
          constructor
          · intro h
            have h : ["dt", "dd"].contains n = true := by
              cases h' : ["dt", "dd"].contains n with
              | true => rfl
              | false => rw [h'] at h; simp at h
            exact ⟨by simpa using List.contains_iff_mem.mp h, this⟩
          · rintro ⟨h, -⟩
            rcases h with rfl | rfl <;> simp
      · rw [ite_eq_right ha] at he
        have ha' : a ≠ "dt" ∧ a ≠ "dd" := not_or.mp ha
        simp [he, ha']

/-! ### Template, top level and boundaries -/

/-- **html.placement.template, html.template.no-placement-check**: a `template` element is never the
    offending parent, whatever is between the child and it. -/
theorem template_parent (n : String) : ¬ Violates n [] "template" := by
  simp [Violates, isValidChild_template]

/-- **html.placement.template, html.template.no-placement-check**: a child of a `template` element is
    checked only against the elements around the `template`, by the ancestor check. -/
theorem template_children {rest : List Anc} {at_ : List String} {e : Element} {b : Bool} :
    ElementOffends (.element .regular "template" at_ :: rest) e b ↔
      e.form = .regular ∧ Ctx.isSlotElement (.element .regular "template" at_ :: rest) e = false ∧
        ∃ ns a, Reach rest ns b a ∧ isValidDescendant e.name ("template" :: ns ++ [a]) = false := by
  unfold ElementOffends Offends
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ns, a, h, hv⟩
    cases h with
    | here h =>
      obtain ⟨_, h, -⟩ := h
      cases h
      exact absurd hv (template_parent _)
    | regular h h' =>
      obtain ⟨_, h, -⟩ := h
      cases h
      exact ⟨_, _, h', hv⟩
    | block h _ => obtain ⟨_, h, _⟩ := h; cases h
    | other _ _ h _ => exact absurd ⟨_, rfl, nofun⟩ (h _)
  · rintro ⟨ns, a, h, hv⟩
    exact ⟨_, a, .regular ⟨_, rfl, nofun⟩ h, hv⟩

/-- **html.placement.template**: a child of a `template` element without an enclosing regular element
    has neither diagnostic. -/
theorem template_only {rest : List Anc} {at_ : List String} (h : ∀ a, ¬ Nearest rest a) (e : Element) (b : Bool) :
    ¬ ElementOffends (.element .regular "template" at_ :: rest) e b := by
  rw [template_children]
  rintro ⟨-, -, ns, a, hr, -⟩
  exact (reach_nearest hr).elim h

/-- **html.placement.top-level**: an element without a nearest enclosing regular element has neither
    diagnostic. -/
theorem top_level {anc : List Anc} (h : ∀ a, ¬ Nearest anc a) (e : Element) (b : Bool) :
    ¬ ElementOffends anc e b := by
  rintro ⟨-, -, ns, a, hr, -⟩
  exact (reach_nearest hr).elim h

/-- **html.placement.top-level**: a regular element at the top level of the component is not misplaced. -/
theorem root_element (e : Element) (s : Span) : ¬ Misplaced [] (.element e) s := by
  rw [misplaced_element]
  exact fun h => top_level (fun a => by rintro ⟨_, h⟩; cases h) e false h.1

/-- **html.placement.boundary**: an element with no regular element between it and a boundary `x` has
    neither diagnostic, whatever encloses `x`. -/
theorem boundary_ends {inner outer : List Anc} {x : Anc} (hx : Boundary x)
    (hi : ∀ y ∈ inner, ∀ n at_, y ≠ .element .regular n at_) (e : Element) (b : Bool) :
    ¬ ElementOffends (inner ++ x :: outer) e b := by
  rintro ⟨-, -, ns, a, hr, -⟩
  obtain ⟨pre, y, post, rfl, at_, rfl, -⟩ := reach_boundary hx hr
  exact hi (.element .regular a at_) (by simp) _ _ rfl

/-- **html.placement.boundary**: every offending element of an element inside a boundary `x` is inside
    `x` too: the walk arrives at an entry of `inner`. -/
theorem boundary_inside {inner outer : List Anc} {x : Anc} (hx : Boundary x) {n : String} {b : Bool}
    (h : Offends (inner ++ x :: outer) n b) :
    ∃ pre y post a, inner = pre ++ y :: post ∧ RegularAnc y (post ++ x :: outer) a ∧
      ∃ ns, Reach (inner ++ x :: outer) ns b a ∧ Violates n ns a := by
  obtain ⟨ns, a, hr, hv⟩ := h
  obtain ⟨pre, y, post, h1, h2⟩ := reach_boundary hx hr
  exact ⟨pre, y, post, a, h1, h2, ns, hr, hv⟩

/-- **html.placement.boundary**: the text and the expression tags inside a boundary are not checked
    against the elements outside it either. -/
theorem boundary_text {inner outer : List Anc} {x : Anc} (hx : Boundary x)
    (hi : ∀ y ∈ inner, ∀ n at_, y ≠ .element .regular n at_) (n : Node) (s : Span) :
    ¬ Misplaced (inner ++ x :: outer) n s := by
  intro h
  cases h with
  | element h => exact boundary_ends hx hi _ _ h
  | @text _ _ a _ h _ =>
    obtain ⟨_, hr⟩ := h
    obtain ⟨pre, y, post, rfl, at_, rfl, -⟩ := reach_boundary hx hr
    exact hi (.element .regular a at_) (by simp) _ _ rfl

/-! ## The warnings for implicitly closed elements -/

/-- The warnings of a nested fragment are among those of the template (sec-closed-by-end-tag). -/
theorem nested_warnings (src : String) {anc : List Anc} {l : List Node} (h : FragAt c anc l) :
    ∃ depth last, ∀ w ∈ (autoClosed src depth last l).1, w ∈ (autoClosed src 1 none c.fragment).1 := by
  have cons : ∀ (l : List Node) (n : Node), n ∈ l → ∀ depth last, ∃ last',
      ∀ w ∈ (innerClosed src (depth + 1) last' (childFragments n)).1, w ∈ (autoClosed src depth last l).1 := by
    intro l n
    induction l with
    | nil => intro h; cases h
    | cons m l ih =>
      intro hn depth last
      rw [autoClosed_cons]
      dsimp only
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ⟨last, fun w hw => List.mem_append_left _ (List.mem_append_left _ hw)⟩
      · obtain ⟨last', h⟩ := ih hn depth _
        exact ⟨last', fun w hw => List.mem_append_right _ (h w hw)⟩
  have inner : ∀ (fs : List (List Node)) (f : List Node), f ∈ fs → ∀ depth last, ∃ last',
      ∀ w ∈ (autoClosed src depth last' f).1, w ∈ (innerClosed src depth last fs).1 := by
    intro fs f
    induction fs with
    | nil => intro h; cases h
    | cons g fs ih =>
      intro hf depth last
      rw [inner_cons]
      dsimp only
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨last, fun w hw => List.mem_append_left _ hw⟩
      · obtain ⟨last', h⟩ := ih hf depth _
        exact ⟨last', fun w hw => List.mem_append_right _ (h w hw)⟩
  induction h with
  | root => exact ⟨1, none, fun _ h => h⟩
  | inside _ hn hf ih =>
    obtain ⟨depth, last, ih⟩ := ih
    obtain ⟨last1, h1⟩ := cons _ _ hn depth last
    obtain ⟨last2, h2⟩ := inner _ _ hf (depth + 1) last1
    exact ⟨depth + 1, last2, fun w hw => ih w (h1 w (h2 w hw))⟩

/-- What an element adds in its fragment: the warnings of the nodes after `l1` are among those of the
    fragment (sec-closed-by-end-tag). -/
theorem own_warnings (src : String) (l1 : List Node) (n : Node) (l2 : List Node) (depth : Nat)
    (last : Option (String × Nat)) : ∃ last1,
      ∀ w ∈ (ownWarnings src depth last1 n l2).1, w ∈ (autoClosed src depth last (l1 ++ n :: l2)).1 := by
  induction l1 generalizing last with
  | nil =>
    rw [List.nil_append, autoClosed_cons]
    exact ⟨_, fun w hw => List.mem_append_left _ (List.mem_append_right _ hw)⟩
  | cons m l1 ih =>
    rw [List.cons_append, autoClosed_cons]
    obtain ⟨last1, h⟩ := ih _
    exact ⟨last1, fun w hw => List.mem_append_right _ (h w hw)⟩

/-- **html.autoclose.warning-start**: an element that a start tag closes (its content is closed
    implicitly, and the next node is an element whose name closes it) has the warning. -/
theorem start_tag_warning (y : XCtx) {anc : List Anc} {l1 l2 : List Node} {e f : Element}
    (hF : FragAt y.x.c anc (l1 ++ .element e :: .element f :: l2)) (hi : Implicit e)
    (hc : closesByStartTag e.name f.name = true) :
    xdiag .element_implicitly_closed e.span ∈ y.checkAutoClosed := by
  obtain ⟨depth, last, h⟩ := nested_warnings y.x.c y.x.c.source hF
  obtain ⟨last1, h1⟩ := own_warnings y.x.c.source l1 (.element e) (.element f :: l2) depth last
  refine List.mem_map.mpr ⟨e.span, h _ (h1 _ ?_), rfl⟩
  simp [ownWarnings, hi.1, hi.2, hc, regular_beq]

/-- A node adds a warning of its own only if it is an implicitly closed element, at its span
    (sec-implicitly-closed-elements). -/
theorem own_implicit (src : String) (depth : Nat) (last : Option (String × Nat)) (e : Element)
    (ns : List Node) {w : Span} (h : w ∈ (ownWarnings src depth last (.element e) ns).1) :
    Implicit e ∧ e.span = w := by
  unfold ownWarnings at h
  dsimp only at h
  generalize Option.any (closesByStartTag e.name) _ = b1 at h
  generalize (!Option.any (fun x => x.1 == endTagName src e.span.stop) last) = b2 at h
  cases hf : e.form == .regular with
  | false =>
    cases he : e.ending <;> simp only [he, hf, Bool.false_and, Bool.false_eq_true, ite_false] at h <;> cases h
  | true =>
    cases he : e.ending <;> simp only [he, hf, Bool.true_and] at h
    case implicit =>
      refine ⟨⟨form_beq.mp hf, he⟩, ?_⟩
      cases b1 <;> cases b2 <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, List.not_mem_nil, List.mem_singleton] at h
      all_goals exact h.symm
    all_goals cases h

/-- The warning is only given for an element that is closed implicitly
    (html.autoclose.warning-start, html.autoclose.warning-end). -/
theorem warning_implicit (src : String) : ∀ (k : Nat) (l : List Node), sizeOf l ≤ k →
    ∀ anc, FragAt c anc l → ∀ depth last, ∀ w ∈ (autoClosed src depth last l).1,
      ∃ anc' l' e, FragAt c anc' l' ∧ .element e ∈ l' ∧ Implicit e ∧ e.span = w := by
  -- the nodes of `l` are among those of a fragment
  suffices H : ∀ (k : Nat) (l : List Node), sizeOf l ≤ k → ∀ anc m, FragAt c anc m → (∀ n ∈ l, n ∈ m) →
      ∀ depth last, ∀ w ∈ (autoClosed src depth last l).1,
        ∃ anc' l' e, FragAt c anc' l' ∧ .element e ∈ l' ∧ Implicit e ∧ e.span = w from
    fun k l hk anc hF => H k l hk anc l hF fun _ h => h
  intro k
  induction k with
  | zero => intro l hk; cases l <;> simp at hk
  | succ k ih =>
    intro l hk anc m hF hs depth last w hw
    cases l with
    | nil => rw [autoClosed] at hw; cases hw
    | cons n l =>
      rw [autoClosed_cons] at hw
      dsimp only at hw
      have hn := hs n List.mem_cons_self
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · have : ∀ (fs : List (List Node)), (∀ f ∈ fs, f ∈ childFragments n) → ∀ last,
              w ∈ (innerClosed src (depth + 1) last fs).1 →
                ∃ anc' l' e, FragAt c anc' l' ∧ .element e ∈ l' ∧ Implicit e ∧ e.span = w := by
            intro fs
            induction fs with
            | nil => intro _ _ h; cases h
            | cons f fs ih2 =>
              intro hfs last hw
              rw [inner_cons] at hw
              rcases List.mem_append.mp hw with hw | hw
              · have hf := hfs f List.mem_cons_self
                have := childFragments_size hf
                refine ih f ?_ _ f (.inside hF hn hf) (fun _ h => h) _ _ w hw
                simp at hk; omega
              · exact ih2 (fun f h => hfs f (List.mem_cons_of_mem _ h)) _ hw
          exact this _ (fun _ h => h) _ hw
        · cases n with
          | element e =>
            obtain ⟨h1, h2⟩ := own_implicit src depth _ e l hw
            exact ⟨anc, m, e, hF, hn, h1, h2⟩
          | _ => cases hw
      · refine ih l ?_ anc m hF (fun n h => hs n (List.mem_cons_of_mem _ h)) _ _ w hw
        simp at hk; omega

/-- **`element_implicitly_closed` for the whole of `checkAll`** (html.autoclose.warning-start,
    html.autoclose.warning-end): it is reported exactly for the warnings of `checkAutoClosed`, unless
    the `warningFilter` option removes it. -/
theorem element_implicitly_closed_iff (s : Span) :
    xdiag .element_implicitly_closed s ∈ checkAll syn st jc co filtered c ↔
      xdiag .element_implicitly_closed s ∈ (checked syn st jc co c).checkAutoClosed ∧
      "element_implicitly_closed" ∉ (checked syn st jc co c).x.scriptIgnoreCodes s ∧
      "element_implicitly_closed" ∉ filtered := by
  rw [mem_checkAll _ _ _ _ _ _ rfl]
  constructor
  · rintro ⟨h | h, -, h3⟩
    · exact absurd h (not_placement _ _)
    · exact ⟨h, h3 rfl⟩
  · rintro ⟨h, h3⟩
    exact ⟨.inr h, fun _ => by decide, fun _ => h3⟩

end SvelteStatic.Pkg02Markup06
