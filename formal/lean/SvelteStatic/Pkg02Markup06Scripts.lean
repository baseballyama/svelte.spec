/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: no comment of a script suppresses the warning
  `element_implicitly_closed` (html.autoclose.warning-start, html.autoclose.warning-end,
  markup.ignore.parse-warnings).

  `checkAll` drops a warning whose span lies in the content of a top-level `script` element with a
  `svelte-ignore` comment. The elements of the template never lie there
  (`element_outside_scripts`): the items of a component follow each other in the source text, and a
  `script` element has no element of the template among its parts. So `checkAll` reports every warning
  of `checkAutoClosed`, except for the `warningFilter` option (`warning_reported`).

  The module also writes out the two tables that the requirements refer to: `closes_table`
  (sec-closed-by-start-tag) and `violates_table` (the `descendant` entries of
  sec-content-model-table, html.placement.ancestor).
-/
import SvelteStatic.Pkg02Markup06Warnings
import SvelteSyntax.Pkg00Front03Tags

namespace SvelteStatic.Pkg02Markup06

open SvelteCore SvelteStatic.XCtx SvelteSyntax SvelteSyntax.Build SvelteSyntax.Generated
open SvelteSyntax.Pkg00Front03 (Tiled Tiled.le Tiled.append Tiled.split)
open SvelteSyntax.Pkg02Markup02 (Occurs Tree ref_some)
open SvelteSyntax.Pkg02Markup03 (Part Matched Good Source Items ref_vis matched_tree
  part_ok items_of root_nodes tails)
open SvelteSyntax.Pkg02Markup04 (elementNts matchT_strip)

variable {X : Ext} {C : SvelteSyntax.Build.Ctx}

/-! ## Positions in a parse tree -/

/-- The trees of a match follow each other between its two ends (sec-grammar-notation-goal). -/
theorem tiled_match {g : Grammar} {S : Array Nat} (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat}
    {Γ : SvelteSyntax.Env} {r : Option (Nat × SvelteSyntax.Env × Forest)} (h : MatchT g S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → Tiled i ts j := by
  have leaf : ∀ {o : Option Nat} {Γ : SvelteSyntax.Env} {j Γ' ts},
      (o.map (·, Γ, ([] : Forest))) = some (j, Γ', ts) → ts = [] ∧ o = some j := by
    intro o Γ j Γ' ts h
    cases o with
    | none => cases h
    | some k => cases h; exact ⟨rfl, rfl⟩
  induction h with
  | lit => intro j Γ' ts hr; obtain ⟨rfl, h⟩ := leaf hr; exact (litStep_le h).1
  | cls =>
    intro j Γ' ts hr
    obtain ⟨rfl, h⟩ := leaf hr
    have := (clsStep_eq h).1
    exact Nat.le_of_lt (by omega)
  | any =>
    intro j Γ' ts hr
    obtain ⟨rfl, h⟩ := leaf hr
    have := (anyStep_eq h).1
    exact Nat.le_of_lt (by omega)
  | backref => intro j Γ' ts hr; obtain ⟨rfl, h⟩ := leaf hr; exact backrefStep_le h
  | @ext x i Γ =>
    intro j Γ' ts hr
    cases ho : X x i with
    | none => rw [ho] at hr; cases hr
    | some k =>
      rw [ho] at hr; cases hr
      exact ⟨Nat.le_refl _, (hX _ _ _ ho).1, Nat.le_refl _⟩
  | @ref n b i Γ r hb _ ih =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      unfold Grammar.node
      split
      · exact ih rfl
      · exact ⟨Nat.le_refl _, (ih rfl).le, Nat.le_refl _⟩
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact (ih₁ rfl).append (ih₂ rfl)
  | choiceOk _ ih => exact ih
  | choiceNext _ _ _ ih₂ => exact ih₂
  | optOk _ ih => exact ih
  | optNone => intro _ _ _ hr; cases hr; exact Nat.le_refl _
  | starDone => intro _ _ _ hr; cases hr; exact Nat.le_refl _
  | @starStep _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact (ih₁ rfl).append (ih₂ rfl)
  | plus _ ih => exact ih
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact Nat.le_refl _
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr; exact Nat.le_refl _
    | some p => cases hr

/-- A tree of a tiled forest lies in its range (sec-grammar-notation-goal). -/
theorem tiled_mem {ts : Forest} {i j : Nat} (h : Tiled i ts j) {t : PNode} (ht : t ∈ ts) :
    i ≤ t.start ∧ t.stop ≤ j := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem ht
  obtain ⟨h1, -, h2⟩ := h.split
  exact ⟨h1.le, h2.le⟩

theorem part_trans {root t u : PNode} (h : Part root t) (h' : Part t u) : Part root u := by
  induction h' with
  | root => exact h
  | child _ hc ih => exact .child ih hc

/-- A part of a part of a tree lies in the latter (sec-grammar-notation-goal). -/
theorem part_within (hX : ExtSound External.mayBeEmpty C.S X) {root t u : PNode} (H : Good C.S X root)
    (ht : Part root t) (hu : Part t u) : t.start ≤ u.start ∧ u.stop ≤ t.stop := by
  induction hu with
  | root => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @child n i j cs c hp hc ih =>
    cases (H _ (part_trans ht hp)).1 with
    | node hm _ =>
      obtain ⟨b, Γ, Γ', -, hm⟩ := hm
      have := tiled_mem (tiled_match hX hm rfl) hc
      exact ⟨Nat.le_trans ih.1 this.1, Nat.le_trans this.2 ih.2⟩

/-- A part of a tree is the tree or a part of one of its children (sec-grammar-notation-goal). -/
theorem part_split {n i j : Nat} {cs : Forest} {u : PNode} (h : Part (.node n i j cs) u) :
    u = .node n i j cs ∨ ∃ t ∈ cs, Part t u := by
  generalize hr : PNode.node n i j cs = r at h
  induction h with
  | root => exact .inl rfl
  | child _ hc ih =>
    rcases ih with ih | ⟨t, ht, ih⟩
    · rw [← hr] at ih; cases ih; exact .inr ⟨_, hc, .root⟩
    · exact .inr ⟨t, ht, .child ih hc⟩

/-! ## What a `script` element is made of -/

/-- The nonterminals of a top-level `script` element: itself and its static attributes
    (sec-script-element). -/
def scriptNts : List Nat := [NT.ScriptElement, NT.ComponentStaticAttribute, NT.ComponentStaticAttributeName,
  NT.ComponentStaticAttributeValue]

/-- The labels of the other nonterminals (sec-script-element). -/
def otherLabels : List Label :=
  ((List.range grammar.rules.size).filter fun n => !scriptNts.contains n).map .nt

theorem script_closed : (scriptNts.all fun n =>
    Pkg02Markup02.avoids grammar otherLabels 1 (grammar.rules[n]?.getD .any)) = true := by
  decide +kernel

/-- Every nonterminal in a `script` element is one of `scriptNts`: a `script` element has no element of
    the template among its parts (sec-script-element). -/
theorem script_parts {root t : PNode} (H : Good C.S X root) (ht : Part root t)
    (hl : ∃ n ∈ scriptNts, t.label = .nt n) {n i j : Nat} {cs : Forest} (hu : Part t (.node n i j cs)) :
    n ∈ scriptNts := by
  suffices ∀ {u}, Part t u → ∀ n i j cs, u = .node n i j cs → n ∈ scriptNts from this hu _ _ _ _ rfl
  intro u hu
  induction hu with
  | root =>
    rintro n i j cs rfl
    obtain ⟨m, hm, h⟩ := hl
    cases h; exact hm
  | @child m a b us c hp hc ih =>
    rintro n i j cs rfl
    have hm := ih _ _ _ _ rfl
    cases (H _ (part_trans ht hp)).1 with
    | node h1 h2 =>
      obtain ⟨e, Γ, Γ', hb, hx⟩ := h1
      have h3 := List.all_eq_true.mp script_closed m hm
      rw [hb, Option.getD_some] at h3
      have h4 := Pkg02Markup02.MatchT.avoids hx 1 _ _ _ rfl h3
      cases h2 _ hc with
      | node h5 _ =>
        obtain ⟨_, _, _, hb', -⟩ := h5
        have hlt := (Array.getElem?_eq_some_iff.mp hb').1
        refine Classical.byContradiction fun hn => ?_
        have : hasLabel otherLabels us = true := by
          refine List.any_eq_true.mpr ⟨_, hc, List.contains_iff_mem.mpr ?_⟩
          refine List.mem_map.mpr ⟨n, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, rfl⟩
          simpa using hn
        rw [this] at h4; cases h4

/-! ## Elements are not empty -/

theorem nullable_closed : ((List.range grammar.rules.size).all fun n =>
    !nullableB External.mayBeEmpty certificate.nullable (grammar.rules[n]?.getD .any) ||
      certificate.nullable.contains n) = true := by
  decide +kernel

theorem element_not_nullable : (elementNts.all fun n =>
    !nullableB External.mayBeEmpty certificate.nullable (grammar.rules[n]?.getD .any)) = true := by
  decide +kernel

/-- An element has at least one code point (sec-elements-syntax). -/
theorem element_lt (hX : ExtSound External.mayBeEmpty C.S X) {k i j : Nat} {us : Forest} (hk : k ∈ elementNts)
    (h : Matched C.S X k i j us) : i < j := by
  obtain ⟨b, Γ, Γ', hb, hm⟩ := h
  refine Nat.lt_of_le_of_ne (tiled_match hX hm rfl).le ?_
  rintro rfl
  have h1 := (matchT_strip hm).nullable hX rfl
  have h2 := nullableB_sound (N := certificate.nullable) (fun n b hb h => by
    have := List.all_eq_true.mp nullable_closed n (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hb).1)
    rw [hb, Option.getD_some, h] at this
    simpa using this) h1
  have h3 := List.all_eq_true.mp element_not_nullable k hk
  rw [hb, Option.getD_some, h2] at h3
  cases h3

/-! ## The elements of the template and the scripts -/

/-- The parse tree of a component with its items (sec-grammar-notation-goal). -/
theorem construct_root {c : Component} (h : construct C X = some c) :
    ∃ us, ∃ hk : Ok (.node goal 0 C.S.size us), Source C X c (.node goal 0 C.S.size us) us ∧
      component C (.node goal 0 C.S.size us) hk = c := by
  obtain ⟨ts, hts, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Γ, hI⟩ := forestOf_some (len := C.S.size) hts
  have hm := interp_sound hI
  obtain ⟨us, rfl⟩ := ref_some goal_visible hm
  have ht := matched_tree hm _ (List.mem_singleton.mpr rfl)
  unfold build at hb
  simp only at hb
  split at hb
  · rename_i hk
    refine ⟨us, hk, ⟨?_, hk, fun t ht => .child .root ht, ?_, ?_, ?_⟩, Option.some.inj hb⟩
    · exact fun t hp => part_ok ht (by simp [PNode.label, tails]; decide) hp
    · obtain ⟨-, _, ks, he, hm⟩ := ref_vis (show grammar.rules[goal]? = some rule6 from Pkg09ControlFlow01.r6) goal_visible hm
      cases he
      exact items_of hm rfl
    · rw [← Option.some.inj hb, component]
      simp only
      rw [root_nodes hk]
    · intro e he
      rw [← Option.some.inj hb, component] at he
      simp only at he
      rw [root_nodes hk] at he
      obtain ⟨n, hn, he⟩ := List.mem_filterMap.mp he
      split at he
      · split at he
        · cases he; exact hn
        · cases he
      · cases he
  · cases hb

/-- The content of a top-level script lies in a `ScriptElement` of the component (sec-script-element). -/
theorem script_item (hX : ExtSound External.mayBeEmpty C.S X) {root : PNode} (H : Good C.S X root) {us : Forest}
    (hp : ∀ t ∈ us, Part root t) {i j : Nat} (hk : Ok (.node goal i j us)) {s : Script}
    (hs : s ∈ (component C (.node goal i j us) hk).scripts) :
    ∃ t ∈ us, t.label = .nt NT.ScriptElement ∧ t.start ≤ s.content.span.start ∧ s.content.span.stop ≤ t.stop := by
  unfold component at hs
  simp only at hs
  obtain ⟨⟨t, ht, _⟩, _, hf⟩ := List.mem_filterMap.mp hs
  split at hf
  case isFalse => cases hf
  rename_i hl
  cases hf
  refine ⟨t, ht, hl, ?_⟩
  cases t with
  | ext => cases hl
  | node n a b cs =>
    have hn : n = NT.ScriptElement := by simpa [PNode.label] using hl
    subst hn
    unfold script
    simp only [dite_true]
    exact part_within hX H (hp _ ht) (.child .root (need_mem' _ _ _))
where
  need_mem' {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) (ls : List Label) (hr : ls ∈ reqs n) :
      (need h ls hr).1 ∈ cs := (need h ls hr).2.1

/-- Two items of a component are the same or one ends before the other begins
    (sec-component-syntax). -/
theorem tiled_apart {ts : Forest} {i j : Nat} (h : Tiled i ts j) {t u : PNode} (ht : t ∈ ts) (hu : u ∈ ts) :
    t = u ∨ t.stop ≤ u.start ∨ u.stop ≤ t.start := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
  obtain ⟨h1, -, h2⟩ := h.split
  rcases List.mem_append.mp hu with hu | hu
  · exact .inr (.inr (tiled_mem h1 hu).2)
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact .inl rfl
    · exact .inr (.inl (tiled_mem h2 hu).1)

/-- **No element of the template lies in the content of a top-level script** (sec-component-syntax,
    sec-script-element). -/
theorem element_outside_scripts {c : Component} (h : construct C X = some c)
    (hX : ExtSound External.mayBeEmpty C.S X) {md : Pkg02Markup02.Mode} {e : Element} (ho : Occurs c md (.element e)) :
    ∀ s ∈ c.scripts, s.content.span.contains e.span = false := by
  obtain ⟨us, hk, H, hc⟩ := construct_root h
  intro s hs
  rw [← hc] at hs
  obtain ⟨t, ht, hl, h1, h2⟩ := script_item hX H.good H.part hk hs
  obtain ⟨k, i, j, vs, hke, hp, ho', he⟩ := Pkg02Markup04.occurs_tree H ho
  have hT := (H.good _ hp).1
  have hspan : e.span = ⟨i, j⟩ := by
    by_cases h44 : k = NT.RegularElementOmittedEnd
    · subst h44
      cases hT with
      | node hm _ =>
        obtain ⟨e', _, _, _, h3, -, h4, -⟩ := Pkg02Markup03.omitted_case (C := C) hm ho' hp
        rw [node.eq_def] at h3
        simp only at h3
        rw [dite_eq_right (by decide)] at h3
        rw [he, Node.element.inj h3]; exact h4
    · have hk4 : k ∈ [NT.SvelteOptionsElement, NT.SpecialElement, NT.ComponentElement, NT.RegularElement] := by
        simp only [elementNts, List.mem_cons, List.not_mem_nil, or_false] at hke ⊢
        rcases hke with h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
        · exact absurd h h44
      rw [he]
      exact Pkg02Markup03.case_span (Pkg02Markup03.element_case hk4 hT ho' hp)
  have hlt : i < j := by
    cases hT with
    | node hm _ => exact element_lt hX hke hm
  have hroot : Tiled 0 us C.S.size := by
    cases (H.good _ .root).1 with
    | node hm _ => obtain ⟨_, _, _, -, hm⟩ := hm; exact tiled_match hX hm rfl
  rcases part_split hp with hr | ⟨u, hu, hpu⟩
  · cases hr; exact absurd hke (by decide)
  have h3 := part_within hX H.good (H.part u hu) hpu
  rw [hspan]
  refine Bool.eq_false_iff.mpr fun hcon => ?_
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at hcon
  simp only [PNode.start, PNode.stop] at h3
  rcases tiled_apart hroot ht hu with rfl | h4 | h4
  · have := script_parts H.good (H.part _ ht) ⟨_, List.mem_cons_self .., hl⟩ hpu
    revert this
    simp only [elementNts, List.mem_cons, List.not_mem_nil, or_false] at hke
    rcases hke with rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [PNode.start, PNode.stop] at h1 h2 h4; omega
  · simp only [PNode.start, PNode.stop] at h1 h2 h4; omega

/-- No comment of a script or of an expression suppresses a warning at an element of the template
    (markup.ignore.script, markup.ignore.script-element). The hypothesis on the oracle `ignores` says
    that no JavaScript comment precedes an element of the template: it answers for the nodes of the
    scripts and expressions. -/
theorem element_not_ignored (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    {c : Component} (h : construct C X = some c) (hX : ExtSound External.mayBeEmpty C.S X)
    (hj : ∀ anc l e, FragAt c anc l → .element e ∈ l → st.ignores e.span = [])
    {anc : List Anc} {l : List Node} {e : Element} (hF : FragAt c anc l) (he : .element e ∈ l) :
    (checked syn st jc co c).x.scriptIgnoreCodes e.span = [] := by
  obtain ⟨md, ho⟩ := occurs_of_frag hF _ he
  have h1 := element_outside_scripts h hX ho
  have h2 : (c.scripts.filter fun s => s.content.span.contains e.span) = [] :=
    List.filter_eq_nil_iff.mpr fun s hs => by rw [h1 s hs]; exact Bool.false_ne_true
  unfold Ctx.scriptIgnoreCodes
  show List.flatMap _ (st.ignores e.span) ++ List.flatMap _ (c.scripts.filter fun s => s.content.span.contains e.span) = []
  rw [hj _ _ _ hF he, h2]; rfl

/-- **Every warning `element_implicitly_closed` is reported** (html.autoclose.warning-start,
    html.autoclose.warning-end, markup.ignore.parse-warnings): for every source text that the grammar
    matches, `checkAll` reports the warnings of `checkAutoClosed` (`source_warnings`), whatever the
    comments of the component say; only the `warningFilter` option removes them. (`hj`: see
    `element_not_ignored`.) -/
theorem warning_reported (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    {c : Component} (h : construct C X = some c) (hX : ExtSound External.mayBeEmpty C.S X)
    (hj : ∀ anc l e, FragAt c anc l → .element e ∈ l → st.ignores e.span = []) (s : Span) :
    xdiag .element_implicitly_closed s ∈ checkAll syn st jc co filtered c ↔
      xdiag .element_implicitly_closed s ∈ (checked syn st jc co c).checkAutoClosed ∧
        "element_implicitly_closed" ∉ filtered := by
  rw [element_implicitly_closed_iff]
  refine and_congr_right fun hs => and_iff_right ?_
  obtain ⟨w, hw, hws⟩ := List.mem_map.mp hs
  have : w = s := by simpa [xdiag] using hws
  subst this
  obtain ⟨anc, l, e, hF, he, -, rfl⟩ := warning_implicit _ _ _ _ (Nat.le_refl _) _ .root _ _ _ hw
  rw [element_not_ignored syn st jc co h hX hj hF he]; exact List.not_mem_nil

/-- **The warning `node_invalid_placement_ssr` for a source text** (html.placement.block-warning): it is
    reported at `s` exactly when some regular element with the span `s` has an offending element behind
    a block, unless an HTML comment ignores the code for it (markup.ignore.suppress), the
    `warningFilter` option removes it, or the component is one of a custom renderer. (`hj`: see
    `element_not_ignored`.) -/
theorem ssr_reported (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    {c : Component} (h : construct C X = some c) (hX : ExtSound External.mayBeEmpty C.S X)
    (hj : ∀ anc l e, FragAt c anc l → .element e ∈ l → st.ignores e.span = []) (s : Span) :
    xdiag .node_invalid_placement_ssr s ∈ checkAll syn st jc co filtered c ↔
      (checked syn st jc co c).isCustomRenderer = false ∧ "node_invalid_placement_ssr" ∉ filtered ∧
      ∃ v ∈ fragVisits st c, FragAt c v.ancestors v.nodes ∧ ∃ i e, v.nodes[i]? = some (.element e) ∧
        ElementOffends v.ancestors e true ∧ e.span = s ∧
        "node_invalid_placement_ssr" ∉ (checked syn st jc co c).x.nodeIgnores v i := by
  rw [node_invalid_placement_ssr_iff]
  refine and_congr_right fun _ => ⟨fun h => h.2, fun h' => ⟨?_, h'⟩⟩
  obtain ⟨-, v, -, hF, i, e, hi, -, rfl, -⟩ := h'
  rw [element_not_ignored syn st jc co h hX hj hF (List.mem_of_getElem? hi)]; exact List.not_mem_nil

/-! ## The tables -/

/-- The names that close `p` (sec-closed-by-start-tag). -/
def pClosers : List String := ["address", "article", "aside", "blockquote", "div", "dl", "fieldset", "footer",
  "form", "h1", "h2", "h3", "h4", "h5", "h6", "header", "hgroup", "hr", "main", "menu", "nav", "ol", "p", "pre",
  "section", "table", "ul"]

/-- **ClosesByStartTag, written out** (sec-closed-by-start-tag, sec-closesbystarttag): the elements of the
    table and the start tags that close them, and no others. -/
theorem closes_table (p c : String) : closesByStartTag p c = true ↔
    (p = "li" ∧ c = "li") ∨ ((p = "dt" ∨ p = "dd") ∧ (c = "dt" ∨ c = "dd")) ∨ (p = "p" ∧ c ∈ pClosers) ∨
    ((p = "rt" ∨ p = "rp") ∧ (c = "rt" ∨ c = "rp")) ∨ (p = "optgroup" ∧ c = "optgroup") ∨
    (p = "option" ∧ (c = "option" ∨ c = "optgroup")) ∨
    ((p = "thead" ∨ p = "tbody") ∧ (c = "tbody" ∨ c = "tfoot")) ∨ (p = "tfoot" ∧ c = "tbody") ∨
    (p = "tr" ∧ (c = "tr" ∨ c = "tbody")) ∨ ((p = "td" ∨ p = "th") ∧ (c = "td" ∨ c = "th" ∨ c = "tr")) := by
  constructor
  · intro h
    have h : c ∈ closers p := by simpa [closesByStartTag] using h
    unfold closers at h
    cases hl : closersTable.lookup p with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.getD_some] at h
      have hm := lookup_mem _ _ _ hl
      simp only [closersTable, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      case inr.inr.inr.inl => exact .inr (.inr (.inl ⟨rfl, h⟩))
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        simp [h]
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, h⟩ | ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl⟩
    case inr.inr.inl => exact List.contains_iff_mem.mpr h
    all_goals decide +kernel

/-- The descendants that an element forbids, except for `dt` and `dd` (sec-content-model-table). -/
def Forbids (a n : String) : Prop :=
  (a = "p" ∧ n ∈ pClosers) ∨ ((a = "rt" ∨ a = "rp") ∧ (n = "rt" ∨ n = "rp")) ∨
  (a = "optgroup" ∧ n = "optgroup") ∨ (a = "option" ∧ (n = "option" ∨ n = "optgroup")) ∨
  (a = "form" ∧ n = "form") ∨ (a = "a" ∧ n = "a") ∨ (a = "button" ∧ n = "button") ∨
  (a ∈ ["h1", "h2", "h3", "h4", "h5", "h6"] ∧ n ∈ ["h1", "h2", "h3", "h4", "h5", "h6"])

theorem forbids_iff {a n : String} (h1 : a ≠ "dt") (h2 : a ≠ "dd") :
    (∃ r, contentRule a = some r ∧ n ∈ r.descendant) ↔ Forbids a n := by
  constructor
  · rintro ⟨r, hr, hn⟩
    have hm := lookup_mem _ _ _ hr
    simp only [contentTable, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    unfold Forbids
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    case inr.inr.inr.inl => exact .inl ⟨rfl, hn⟩
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | cases hn; done
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; simp [hn])
  · rintro (⟨rfl, h⟩ | ⟨rfl | rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h', h⟩)
    case inl => exact ⟨_, rfl, h⟩
    case inr.inr.inr.inr.inr.inr.inr =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, h⟩
    all_goals exact ⟨_, rfl, by simp [h]⟩

/-- **IsValidDescendant, written out** (html.placement.ancestor, html.placement.custom-elements,
    sec-isvaliddescendant, sec-content-model-table): an element named `n` whose parent is `p` offends the
    element `a` beyond `p` and `ns` exactly when `n` has no `-` and `a` forbids it, where a name with
    `-` or `dl` in between lifts the prohibition of `dt` and `dd` only. -/
theorem violates_table (n p : String) (ns : List String) (a : String) :
    Violates n (p :: ns) a ↔ n.contains '-' = false ∧
      (((a = "dt" ∨ a = "dd") ∧ (n = "dt" ∨ n = "dd") ∧ ∀ m ∈ p :: ns, m.contains '-' = false ∧ m ≠ "dl") ∨
        ((a ≠ "dt" ∧ a ≠ "dd") ∧ Forbids a n)) := by
  rw [custom_between]
  refine and_congr_right fun _ => or_congr Iff.rfl (and_congr_right fun h => forbids_iff h.1 h.2)

end SvelteStatic.Pkg02Markup06
