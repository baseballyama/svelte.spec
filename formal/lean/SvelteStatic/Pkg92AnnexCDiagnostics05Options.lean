/-
  Annex D.5 (SvelteStatic), work package 92-annex-c-diagnostics-05, part 3: the accessibility
  warnings and the compile options (a11y.mode-independent, a11y.warning-filter), on `unifiedLate`,
  the function that the subcommand `check-unified` runs with all the compile options of a component.

  "The warnings that the checks produce, before `svelte-ignore` comments and the `warningFilter`
  option are applied" are stated without a list that the options could not reach by its type: they are
  the warnings that the compiler reports for the same component when its comments say nothing
  (`mute`, SvelteStatic/Pkg02Markup05Mute.lean: the data of every comment is emptied) and no filter is
  given. `mode_independent` proves that these are the same for any two inputs of the check that
  have the same template, whatever the other compile options. `before_suppression` connects them to
  the warnings of the component itself.

  `filter_exact` proves that `warningFilter` removes from the diagnostics of a component exactly the
  warnings that it rejects, and nothing else, in place.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics05Scope
import SvelteStatic.LateCommand
import SvelteStatic.Pkg02Markup05Mute

namespace SvelteStatic.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteStatic.A11y SvelteStatic.Unified SvelteStatic.Pkg02Markup05

/-! ## The checks do not read comments -/

theorem muteElement_eq (e : Element) : muteElement e = { e with children := muteNodes e.children } := by
  cases e; rfl

mutual

theorem contentNodes_mute (orc : JsText) (anc : List Anc) : ∀ ns : List Node,
    contentNodes orc anc (muteNodes ns) = contentNodes orc anc ns
  | [] => rfl
  | n :: ns => by
    simp only [muteNodes, contentNodes, contentNode_mute orc anc n, contentNodes_mute orc anc ns]

theorem contentNode_mute (orc : JsText) (anc : List Anc) : ∀ n : Node,
    contentNode orc anc (muteNode n) = contentNode orc anc n
  | .element e => by simp only [muteNode, contentNode]; exact contentElement_mute orc anc e
  | .comment _ | .text _ | .ifBlock _ | .eachBlock _ | .awaitBlock _ | .keyBlock _ | .snippetBlock _
  | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _ | .debugTag _ | .declarationTag _ => rfl

theorem contentElement_mute (orc : JsText) (anc : List Anc) : ∀ e : Element,
    contentElement orc anc (muteElement e) = contentElement orc anc e
  | ⟨form, name, nsp, attrs, children, ending, sp⟩ => by
    simp only [muteElement, contentElement, contentNodes_mute orc _ children]
    rfl

end

theorem labelable_mute (n : Node) : labelableNode (muteNode n) = labelableNode n := by
  cases n with
  | element e => cases e; rfl
  | _ => rfl

mutual

theorem anyDesc_mute : ∀ ns : List Node,
    anyDesc labelableNode (muteNodes ns) = anyDesc labelableNode ns
  | [] => rfl
  | n :: ns => by
    simp only [muteNodes, anyDesc, labelable_mute, anyIn_mute n, anyDesc_mute ns]

theorem anyIn_mute : ∀ n : Node, anyIn labelableNode (muteNode n) = anyIn labelableNode n
  | .element ⟨_, _, _, _, children, _, _⟩ => by
    simp only [muteNode, muteElement, anyIn, anyInElement, anyDesc_mute children]
  | .ifBlock ⟨bs, alt, _⟩ => by
    simp only [muteNode, muteIf, anyIn, anyInIf, anyInBranches_mute bs, anyInOpt_mute alt]
  | .eachBlock ⟨_, _, _, _, body, fb, _⟩ => by
    simp only [muteNode, muteEach, anyIn, anyInEach, anyDesc_mute body, anyInOpt_mute fb]
  | .awaitBlock ⟨_, p, th, ca, _⟩ => by
    simp only [muteNode, muteAwait, anyIn, anyInAwait, anyInOpt_mute p, anyInClause_mute th,
      anyInClause_mute ca]
  | .keyBlock ⟨_, body, _⟩ => by simp only [muteNode, muteKey, anyIn, anyInKey, anyDesc_mute body]
  | .snippetBlock ⟨_, _, _, body, _⟩ => by
    simp only [muteNode, muteSnippet, anyIn, anyInSnippet, anyDesc_mute body]
  | .comment _ | .text _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _ | .debugTag _
  | .declarationTag _ => rfl

theorem anyInBranches_mute : ∀ bs : List IfBranch,
    anyInBranches labelableNode (muteBranches bs) = anyInBranches labelableNode bs
  | [] => rfl
  | ⟨_, body, _⟩ :: bs => by
    simp only [muteBranches, muteBranch, anyInBranches, anyInBranch, anyDesc_mute body,
      anyInBranches_mute bs]

theorem anyInOpt_mute : ∀ o : Option (List Node),
    anyInOpt labelableNode (muteOpt o) = anyInOpt labelableNode o
  | none => rfl
  | some ns => by simp only [muteOpt, anyInOpt, anyDesc_mute ns]

theorem anyInClause_mute : ∀ o : Option AwaitClause,
    anyInClause labelableNode (muteClause o) = anyInClause labelableNode o
  | none => rfl
  | some ⟨_, body, _, _⟩ => by simp only [muteClause, anyInClause, anyDesc_mute body]

end

theorem firstTrack_mute (e : Element) :
    firstTrack (muteElement e) = (firstTrack e).map muteElement := by
  rw [muteElement_eq]
  unfold firstTrack
  simp only [muteNodes_eq]
  induction e.children with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, ih]
    cases n with
    | element c =>
      obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := c
      simp only [muteNode, muteElement]
      cases h : (form == ElementForm.regular && name == "track") <;> simp [muteElement]
    | _ => rfl

theorem figureChildren_mute (e : Element) :
    figureChildren (muteElement e) = (figureChildren e).map muteNode := by
  rw [muteElement_eq]
  unfold figureChildren
  simp only [muteNodes_eq, List.filter_map]
  congr 1
  congr 1
  funext n
  cases n <;> rfl

theorem figcaption_mute (n : Node) : isFigcaption (muteNode n) = isFigcaption n := by
  cases n with
  | element e => cases e; rfl
  | _ => rfl

theorem elementHolds_mute (orc : JsText) (E : Elem) (r : Rule) :
    elementHolds orc ⟨muteElement E.e, E.anc⟩ r = elementHolds orc E r := by
  obtain ⟨⟨form, name, nsp, attrs, children, ending, sp⟩, anc⟩ := E
  cases r with
  | considerExplicitLabel | missingContent =>
    have : hasContent orc ⟨muteElement ⟨form, name, nsp, attrs, children, ending, sp⟩, anc⟩ =
        hasContent orc ⟨⟨form, name, nsp, attrs, children, ending, sp⟩, anc⟩ :=
      contentNodes_mute orc _ children
    simp only [elementHolds, this]
    rfl
  | labelControl =>
    have : hasLabelableDescendant ⟨muteElement ⟨form, name, nsp, attrs, children, ending, sp⟩, anc⟩ =
        hasLabelableDescendant ⟨⟨form, name, nsp, attrs, children, ending, sp⟩, anc⟩ :=
      anyDesc_mute children
    simp only [elementHolds, this]
    rfl
  | mediaCaption =>
    simp only [elementHolds, firstTrack_mute]
    cases firstTrack ⟨form, name, nsp, attrs, children, ending, sp⟩ with
    | none => rfl
    | some t => cases t; rfl
  | figcaptionIndex =>
    simp only [elementHolds, figureChildren_mute, List.findIdx?_map, List.length_map]
    have : isFigcaption ∘ muteNode = isFigcaption := funext figcaption_mute
    rw [this]
    rfl
  | _ => rfl

/-- **No rule reads a comment**: the warnings of the checks of an element do not change when the
    data of every comment in it is emptied (sec-a11y-per-attribute, sec-a11y-element-checks). -/
theorem elementWarnings_mute (orc : JsText) (E : Elem) :
    elementWarnings orc ⟨muteElement E.e, E.anc⟩ = elementWarnings orc E := by
  have h1 : attrHolds orc ⟨muteElement E.e, E.anc⟩ = attrHolds orc E := by cases E with | mk e _ => cases e; rfl
  have h2 : tokenHolds ⟨muteElement E.e, E.anc⟩ = tokenHolds E := by cases E with | mk e _ => cases e; rfl
  have h3 : elementHolds orc ⟨muteElement E.e, E.anc⟩ = elementHolds orc E :=
    funext (elementHolds_mute orc E)
  have h4 : Elem.plain ⟨muteElement E.e, E.anc⟩ = E.plain := by cases E with | mk e _ => cases e; rfl
  unfold elementWarnings
  rw [h1, h2, h3, h4]

/-! ## The checked elements of a component without its comments -/

/-- A checked element of the component whose comments are emptied: no comment applies to it. -/
def muteOcc (o : Occ) : Occ := ⟨⟨muteElement o.elem.e, o.elem.anc⟩, []⟩

theorem isChecked_mute (anc : List Anc) (e : Element) :
    isChecked anc (muteElement e) = isChecked anc e := by cases e; rfl

/-- The walk of the model lists the same elements, in the same order, for the component whose
    comments are emptied, and no comment applies to any of them. -/
theorem occNodes_mute (anc : List Anc) (ign pend : List String) (ns : List Node) :
    occNodes anc [] [] (muteNodes ns) = (occNodes anc ign pend ns).map muteOcc := by
  revert anc ign pend ns
  apply occNodes.induct
    (motive_1 := fun anc ign pend ns => occNodes anc [] [] (muteNodes ns) = (occNodes anc ign pend ns).map muteOcc)
    (motive_2 := fun anc ign n => occNode anc [] (muteNode n) = (occNode anc ign n).map muteOcc)
    (motive_3 := fun anc ign b => occSnippet anc [] (muteSnippet b) = (occSnippet anc ign b).map muteOcc)
    (motive_4 := fun anc ign b => occKey anc [] (muteKey b) = (occKey anc ign b).map muteOcc)
    (motive_5 := fun anc ign b => occAwait anc [] (muteAwait b) = (occAwait anc ign b).map muteOcc)
    (motive_6 := fun anc ign b => occClause anc [] (muteClause b) = (occClause anc ign b).map muteOcc)
    (motive_7 := fun anc ign b => occOpt anc [] (muteOpt b) = (occOpt anc ign b).map muteOcc)
    (motive_8 := fun anc ign b => occEach anc [] (muteEach b) = (occEach anc ign b).map muteOcc)
    (motive_9 := fun anc ign b => occIf anc [] (muteIf b) = (occIf anc ign b).map muteOcc)
    (motive_10 := fun anc ign b => occBranches anc [] (muteBranches b) = (occBranches anc ign b).map muteOcc)
    (motive_11 := fun anc ign b => occBranch anc [] (muteBranch b) = (occBranch anc ign b).map muteOcc)
    (motive_12 := fun anc ign b => occElement anc [] (muteElement b) = (occElement anc ign b).map muteOcc)
  all_goals intros
  all_goals first
    | (rename_i form name nsp attrs children ending sp ih
       have hc := isChecked_mute ‹List Anc› ⟨form, name, nsp, attrs, children, ending, sp⟩
       simp only [muteElement] at hc
       simp only [muteElement, occElement, ih, hc, List.map_append]
       congr 1
       split <;> rfl)
    | (simp only [muteNodes, muteNode, muteIf, muteBranches, muteBranch, muteOpt, muteEach, muteAwait,
        muteClause, muteKey, muteSnippet, occNodes, occNode, occIf, occBranches, occBranch, occOpt,
        occEach, occAwait, occClause, occKey, occSnippet, not_ignore_empty, List.map_append,
        List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte] at *
       try simp_all
       done)
    | (rename_i n _ _ _ _ _
       cases n <;> simp_all [muteNodes, muteNode, occNodes]
       done)
    | (rename_i t _ _ _ _ _ _ _ _
       cases t <;> simp_all [muteNode, occNode]
       done)

/-- The checked elements of `mute c` are those of `c`, with their comments emptied and no comment
    that applies. -/
theorem checkedElements_mute (c : Component) :
    checkedElements (mute c) = (checkedElements c).map muteOcc :=
  occNodes_mute [] [] [] c.fragment

/-! ## The accessibility warnings of the full check -/

/-- The accessibility warnings among the diagnostics of a component, in order (sec-a11y-diagnostics). -/
def a11yOf (ds : List UDiag) : List A11yDiag :=
  ds.filterMap fun d => match d.code with
    | .a11y k => some ⟨k, d.span⟩
    | _ => none

/-- The function of the subcommand `a11y` on the input of the full check. -/
def a11yOn (u : UInput) (c : Component) : List A11yDiag :=
  a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
    (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer c

/-- The component is not compiled for a renderer module (sec-componentrenderermodule returns null or
    unset). -/
def ToDom (u : UInput) (c : Component) : Prop :=
  ∀ m, rendererModule (uSyn u.groups u.syntax) u.renderer c ≠ .module m

/-- The mode of the component is runes mode (sec-determinecomponentmode). -/
def runesOf (u : UInput) (c : Component) : Bool :=
  determineMode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
    (CheckOptions.ofCompile u.compileOptions) c == .runes

theorem a11yOf_append (a b : List UDiag) : a11yOf (a ++ b) = a11yOf a ++ a11yOf b :=
  List.filterMap_append

/-- Diagnostics without an accessibility code. -/
theorem a11yOf_none {l : List UDiag} (h : ∀ d ∈ l, ∀ k, d.code ≠ .a11y k) : a11yOf l = [] := by
  unfold a11yOf
  rw [List.filterMap_eq_nil_iff]
  intro d hd
  split
  · rename_i k hk; exact absurd hk (h d hd k)
  · rfl

theorem a11yOf_map (l : List A11yDiag) : a11yOf (l.map UDiag.ofA11y) = l := by
  unfold a11yOf
  rw [List.filterMap_map]
  exact List.filterMap_some

/-- **The accessibility warnings of the full check** (`check-unified`) are those of `a11yCheck` whose
    code `warningFilter` does not reject, in the same order and as often. -/
theorem a11yOf_unifiedLate (u : UInput) (c : Component) :
    a11yOf (unifiedLate u c) =
      (a11yOn u c).filter (fun d => !u.filtered.contains d.code.name) := by
  have key : a11yOf ((checkUnifiedFull u c).filter (fun d => !uLateCode d.code)) =
      a11yOf (checkUnifiedFull u c) := by
    unfold a11yOf
    rw [List.filterMap_filter]
    congr 1
    funext d
    cases hd : d.code <;> simp [uLateCode]
  unfold unifiedLate
  rw [a11yOf_append, key]
  have h2 : ∀ l : List Diagnostic,
      a11yOf (l.map (fun d => (⟨.base d.code, d.span⟩ : UDiag))) = [] := fun l =>
    a11yOf_none (fun d hd k => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; simp)
  rw [h2, List.append_nil]
  unfold checkUnifiedFull
  rw [a11yOf_append, a11yOf_none (l := List.map _ (tagInvalidSpans _ _)), List.append_nil]
  · unfold checkUnified
    dsimp only
    rw [a11yOf_append, a11yOf_append, a11yOf_append, a11yOf_map, a11yOf_none, a11yOf_none, a11yOf_none]
    · rfl
    · intro d hd k; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; simp
    · intro d hd k
      rcases List.mem_append.mp (List.mem_filter.mp hd).1 with hd | hd
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; simp [UDiag.ofE]
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; simp
    · intro d hd k
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
      unfold UDiag.ofX; split <;> simp
  · intro d hd k; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; simp

/-! ## a11y.mode-independent -/

/-- The warning of a rule of a checked element as it is reported. -/
def rawDiag (w : RawWarning) : A11yDiag := ⟨w.rule.code, w.span⟩

theorem a11yRaw_mute (orc : JsText) (c : Component) :
    (a11yRaw orc (mute c)).map rawDiag = (a11yRaw orc c).map rawDiag ∧
      ∀ w ∈ a11yRaw orc (mute c), w.ignores = [] := by
  constructor
  · unfold a11yRaw
    rw [checkedElements_mute, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    congr 1
    funext o
    have h1 : (muteOcc o).elem = ⟨muteElement o.elem.e, o.elem.anc⟩ := rfl
    have h2 : (muteElement o.elem.e).span = o.elem.e.span := by cases o.elem.e; rfl
    simp only [h1, elementWarnings_mute, h2, List.map_map]
    rfl
  · intro w hw
    unfold a11yRaw at hw
    rw [checkedElements_mute, List.flatMap_map] at hw
    obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    rfl

theorem filterMap_ite {α β : Type} (p : α → Bool) (f : α → β) : ∀ l : List α,
    l.filterMap (fun a => if p a then none else some (f a)) = (l.filter (fun a => !p a)).map f
  | [] => rfl
  | a :: l => by
    have ih := filterMap_ite p f l
    cases h : p a <;> simp_all

/-- What the full check reports, from the warnings that the checks produce (`a11yRaw`): of these, in
    order, the ones that neither a comment that applies to their element nor the filter removes. The
    mode enters only by the reading of the comments (`ignored`). -/
theorem suppression (u : UInput) (c : Component) (h : ToDom u c) :
    a11yOf (unifiedLate u c) = ((a11yRaw u.text.toJsText c).filter fun w =>
      !ignored (runesOf u c) w.ignores w.rule.code && !u.filtered.contains w.rule.code.name).map
        rawDiag := by
  rw [a11yOf_unifiedLate]
  have : a11yOn u c = ((a11yRaw u.text.toJsText c).filter
      (fun w => !ignored (runesOf u c) w.ignores w.rule.code)).map rawDiag := by
    unfold a11yOn a11yCheck a11yWarnings
    split
    · rename_i m hm; exact absurd hm (h m)
    · rw [← filterMap_ite]; rfl
  rw [this, List.filter_map, List.filter_filter]
  congr 1
  congr 1
  funext w
  exact Bool.and_comm _ _

/-- The input without a `warningFilter`. -/
def noFilter (u : UInput) : UInput := { u with filtered := [] }

/-- **The warnings before suppression**: for the component with its comments emptied and without a
    `warningFilter`, the full check reports every warning that the checks produce for the component
    itself (`a11yRaw`). -/
theorem before_suppression (u : UInput) (c : Component) (h : ToDom u c) :
    a11yOf (unifiedLate (noFilter u) (mute c)) = (a11yRaw u.text.toJsText c).map rawDiag := by
  have h' : ToDom (noFilter u) (mute c) := h
  rw [suppression _ _ h', ← (a11yRaw_mute u.text.toJsText c).1]
  congr 1
  refine List.filter_eq_self.mpr fun w hw => ?_
  rw [(a11yRaw_mute u.text.toJsText c).2 w hw]
  rfl

/-- **a11y.mode-independent**: let `u` and `u'` be any two inputs of the full check: any compile
    options (`compileOptions` is the whole options object: `runes`, `dev`, `generate`,
    `customElement`, `experimental.async`, `css`, `compatibility` and all the others), any
    `experimental.customRenderer` with which the component renders to the DOM
    (a11y.scope.custom-renderer), any answers of the oracles about the JavaScript of the component,
    also those that decide its mode, and any `warningFilter`; only the oracle for the text of the
    template (`text`: ToNumber and String methods) is the same. Then the accessibility warnings before
    `svelte-ignore` comments and `warningFilter` are applied are the same list. There is no
    hypothesis on the comments of the component. -/
theorem mode_independent (u u' : UInput) (c : Component) (ht : u.text = u'.text)
    (h : ToDom u c) (h' : ToDom u' c) :
    a11yOf (unifiedLate (noFilter u) (mute c)) = a11yOf (unifiedLate (noFilter u') (mute c)) := by
  rw [before_suppression u c h, before_suppression u' c h', ht]

/-- a11y.mode-independent, the rest of the paragraph: the warnings that are reported for the component
    are some of the warnings before suppression, in the same order, and for two inputs with the same
    mode and the same filtered codes they are the same. -/
theorem suppressed_only (u : UInput) (c : Component) (h : ToDom u c) :
    (a11yOf (unifiedLate u c)).Sublist (a11yOf (unifiedLate (noFilter u) (mute c))) ∧
    ∀ u' : UInput, u'.text = u.text → ToDom u' c → runesOf u' c = runesOf u c →
      u'.filtered = u.filtered → a11yOf (unifiedLate u' c) = a11yOf (unifiedLate u c) := by
  constructor
  · rw [suppression u c h, before_suppression u c h]
    exact List.filter_sublist.map _
  · intro u' h1 h2 h3 h4
    rw [suppression u c h, suppression u' c h2, h1, h3, h4]

/-- The code with every `_` replaced by `-`, as in Svelte 4. -/
def dashed (k : A11yCode) : String :=
  String.ofList (k.name.toList.map (fun ch => if ch = '_' then '-' else ch))

set_option maxHeartbeats 2000000 in
theorem dashed_legacy (k : A11yCode) :
    ignored false [" svelte-ignore " ++ dashed k ++ " "] k = true := by
  cases k <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem dashed_runes (k : A11yCode) :
    ignored true [" svelte-ignore " ++ dashed k ++ " "] k = false := by
  cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem undashed (runes : Bool) (k : A11yCode) :
    ignored runes [" svelte-ignore " ++ k.name ++ " "] k = true := by
  cases runes <;> cases k <;> decide +kernel

/-- a11y.mode-independent, the parenthesis: in legacy mode a comment with the code written with dashes
    suppresses the code, and in runes mode it does not, for every code of the clause; written with
    underscores it does in both modes. -/
theorem dashed_code (k : A11yCode) :
    ignored false [" svelte-ignore " ++ dashed k ++ " "] k = true ∧
    ignored true [" svelte-ignore " ++ dashed k ++ " "] k = false ∧
    ∀ runes, ignored runes [" svelte-ignore " ++ k.name ++ " "] k = true :=
  ⟨dashed_legacy k, dashed_runes k, fun runes => undashed runes k⟩

/-! ## a11y.warning-filter -/

/-- Whether `warningFilter` lets a diagnostic pass: it is asked for warnings only, and the model
    gives the codes for which it returns false (options.compile.warning-filter). -/
def passes (filtered : List String) (d : UDiag) : Bool :=
  !(d.severity == .warning && filtered.contains d.code.name)

theorem filter_errors {p : UDiag → Bool} {l : List UDiag} (h : ∀ d ∈ l, d.severity = .error)
    (hp : ∀ d, d.severity = .error → p d = true) : l.filter p = l :=
  List.filter_eq_self.mpr (fun d hd => hp d (h d hd))

theorem passes_error (f : List String) (d : UDiag) (h : d.severity = .error) : passes f d = true := by
  simp only [passes, h]; rfl

theorem passes_nil (d : UDiag) : passes [] d = true := by simp [passes]

theorem app_congr {α : Type} {a a' b b' : List α} (h1 : a = a') (h2 : b = b') :
    a ++ b = a' ++ b' := by rw [h1, h2]

/-- **What `warningFilter` does to the diagnostics of a component** (a11y.warning-filter,
    options.compile.warning-filter): it removes, in place, the warnings that it rejects, and
    nothing else: the diagnostics are those that the component has without the filter, without the
    warnings for whose code it returns false. For every component, all other compile options and
    all answers of the oracles. -/
theorem filter_exact (u : UInput) (c : Component) :
    unifiedLate u c = (unifiedLate (noFilter u) c).filter (passes u.filtered) := by
  have hx : ∀ d : XDiagnostic, passes u.filtered (UDiag.ofX d) =
      !(d.severity == .warning && u.filtered.contains d.code.name) := by
    intro d
    unfold passes
    rw [UDiag.severity_ofX]
    unfold UDiag.ofX
    cases hd : d.code <;> simp [UCode.name, AnyCode.name]
  have hall : checkUnifiedFull u c =
      (checkUnifiedFull (noFilter u) c).filter (passes u.filtered) := by
    unfold checkUnifiedFull
    rw [List.filter_append, filter_errors (l := List.map _ (tagInvalidSpans _ _))
      (fun d hd => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; rfl) (passes_error _)]
    refine app_congr ?_ rfl
    unfold checkUnified
    dsimp only
    rw [List.filter_append (p := passes u.filtered), List.filter_append (p := passes u.filtered),
      List.filter_append (p := passes u.filtered)]
    refine app_congr (app_congr (app_congr ?_ ?_) ?_) ?_
    · unfold checkAll noFilter
      dsimp only
      rw [List.filter_map]
      congr 1
      rw [List.filter_filter]
      congr 1
      funext d
      simp only [Function.comp, hx, List.contains_nil, Bool.and_false, Bool.not_false, Bool.and_true]
    · rw [List.filter_filter]
      congr 1
      funext d
      simp only [keepW, passes, noFilter, List.contains_nil, Bool.or_false]
      cases d.severity == Severity.warning <;>
        cases u.filtered.contains d.code.name <;> simp
    · rw [filter_errors (fun d hd => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; rfl) (passes_error _)]
      rfl
    · rw [List.filter_map]
      congr 1
      unfold a11yReported
      rw [List.filter_filter]
      congr 1
      funext d
      simp only [noFilter, List.contains_nil, Bool.not_false, Bool.and_true, Function.comp]
      rfl
  unfold unifiedLate
  rw [hall, List.filter_append (p := passes u.filtered)]
  refine app_congr ?_ ?_
  · rw [List.filter_filter, List.filter_filter]
    congr 1
    funext d
    exact Bool.and_comm _ _
  · rw [List.filter_map]
    refine congrArg (List.map _) ?_
    rw [List.filter_filter]
    simp only [noFilter, List.contains_nil, Bool.and_false, Bool.not_false, Bool.and_true]
    refine List.filter_congr fun d _ => ?_
    rfl

theorem count_filter_eq (p : UDiag → Bool) (d : UDiag) : ∀ l : List UDiag,
    (l.filter p).countP (· = d) = if p d then l.countP (· = d) else 0
  | [] => by simp
  | x :: l => by
    have ih := count_filter_eq p d l
    by_cases hx : x = d
    · subst hx
      cases h : p x <;> simp_all
    · cases h : p x <;> simp_all

/-- **a11y.warning-filter**: an accessibility warning whose code `warningFilter` rejects is not
    reported, at no element; every other accessibility warning is reported exactly as often as
    without the filter, and so is every other diagnostic of the component (`d` of any code), except
    the other warnings that the filter rejects itself. -/
theorem warning_filter (u : UInput) (c : Component) :
    (∀ d ∈ unifiedLate u c, ∀ k, d.code = .a11y k → k.name ∉ u.filtered) ∧
    (∀ k s, A11yCode.name k ∉ u.filtered → (unifiedLate u c).countP (· = ⟨.a11y k, s⟩) =
      (unifiedLate (noFilter u) c).countP (· = ⟨.a11y k, s⟩)) ∧
    (∀ d, d.severity = .error ∨ d.code.name ∉ u.filtered →
      (unifiedLate u c).countP (· = d) = (unifiedLate (noFilter u) c).countP (· = d)) := by
  have h3 : ∀ d : UDiag, d.severity = .error ∨ d.code.name ∉ u.filtered →
      (unifiedLate u c).countP (· = d) = (unifiedLate (noFilter u) c).countP (· = d) := by
    intro d hd
    rw [filter_exact u c, count_filter_eq, ite_eq_left]
    rcases hd with h | h
    · exact passes_error _ d h
    · simp [passes, h]
  refine ⟨?_, fun k s hk => h3 _ (.inr hk), h3⟩
  intro d hd k hk hf
  rw [filter_exact u c] at hd
  have := (List.mem_filter.mp hd).2
  have hs : d.severity = .warning := by unfold UDiag.severity; rw [hk]; rfl
  have hn : d.code.name = k.name := by rw [hk]; rfl
  simp [passes, hs, hn, hf] at this

end SvelteStatic.Pkg92AnnexCDiagnostics05
