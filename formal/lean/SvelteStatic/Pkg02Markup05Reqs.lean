/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: the requirements of sec-svelte-ignore and
  sec-text-warnings, stated for `checkIgnores`, the function that `svelte-model check-ignores` runs.
-/
import SvelteStatic.Pkg02Markup05Eval

namespace SvelteStatic.Pkg02Markup05

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg16SpecialElements01 (subFragments)
open SvelteStatic.Pkg91AnnexBLegacy02 (Step FragAt Trivia IgnoreData own_ignores)

section
variable (u : UInput) (js : JsFacts) (c : Component)

/-! ## Suppression by HTML comments -/

/-- **markup.ignore.suppress**: a warning within a node, or within any node nested in it (`s` is the node
    itself or an enclosing node, `up` lists them), is not reported when a `svelte-ignore` comment that
    applies to `s` ignores its code. The warnings of the parser are the exception
    (markup.ignore.parse-warnings). -/
theorem suppress {d : UDiag} (hw : d.severity = .warning) (hp : parseCode d.code = false)
    {up : List Step} {l r : List Node} {n : Node} (hf : FragAt c up (l ++ n :: r)) (hn : ¬ Trivia n)
    (hs : Within d.span (nodeSpan n)) {s : Step} (hm : s ∈ (⟨l, n⟩ :: up : List Step)) {data : String}
    (hd : IgnoreData s.before data) (hc : Ignoring (u.ctx c).runes data (codeName d.code)) :
    d ∉ checkIgnores u js c := by
  rw [mem_checkIgnores, hw, hp]
  rintro ⟨_, h | h | h⟩
  · cases h
  · cases h
  · exact h (.inl ⟨up, l, n, r, hf, hn, hs, s, hm, data, hd, hc⟩)

/-- **markup.ignore.text-between, the comment keeps its effect**: any text nodes and comments `b` may
    stand between the `svelte-ignore` comment and the node `n`. -/
theorem suppress_between {d : UDiag} (hw : d.severity = .warning) (hp : parseCode d.code = false)
    {up : List Step} {a b r : List Node} {cm : Comment} {n : Node}
    (hf : FragAt c up (a ++ .comment cm :: (b ++ n :: r))) (hb : ∀ m ∈ b, Trivia m) (hn : ¬ Trivia n)
    (hs : Within d.span (nodeSpan n)) (hc : Ignoring (u.ctx c).runes cm.data (codeName d.code)) :
    d ∉ checkIgnores u js c :=
  suppress u js c (l := a ++ .comment cm :: b) (r := r) hw hp (by simpa using hf) hn hs
    List.mem_cons_self (ignoreData_between hc.isIgnore a hb) hc

/-- **markup.ignore.text-between and markup.ignore.not-siblings, for the ignored codes of the model**: for
    a node `m` after a node `n` that is neither a comment nor a text node, `Ctx.nodeIgnores` has the
    inherited codes and those of the comments between `n` and `m`; the comments before `n` have no
    effect on `m`. -/
theorem nodeIgnores_after (x : Ctx) {v : FragVisit} {a b r : List Node} {n m : Node}
    (hv : v.nodes = a ++ n :: (b ++ m :: r)) (hn : ¬ Trivia n) (code : String) :
    code ∈ x.nodeIgnores v (a ++ n :: b).length ↔
      ∃ data, (data ∈ v.ignores ∨ IgnoreData b data) ∧ code ∈ Ctx.ignoreCodes x.runes data := by
  unfold Ctx.nodeIgnores
  dsimp only
  have : v.nodes = (a ++ n :: b) ++ m :: r := by rw [hv]; simp
  rw [List.mem_flatMap, this, List.take_left' rfl]
  refine exists_congr (fun d => and_congr_left (fun _ => ?_))
  rw [List.mem_append]
  exact or_congr Iff.rfl ((own_ignores _ d).trans (ignoreData_after hn a b d))

/-- **markup.ignore.not-siblings**: a warning is reported, whatever comments the template has, when no
    comment that applies to a node around the warning names its code and none of the other rules
    applies. A comment applies to the first node after it only (`Applies`, `applies_unique`), so a comment
    that applies to an earlier sibling, or that another node separates from the warning, does not suppress
    it. -/
theorem not_siblings (hnest : SpansNested c) {d : UDiag} (hd : d ∈ rawCheck u js c)
    (hc : ∀ cm n, Applies c cm n → Ignoring (u.ctx c).runes cm.data (codeName d.code) →
      ¬ Within d.span (nodeSpan n))
    (ht : ¬ TextIgnored c (u.ctx c).runes (codeName d.code) d.span)
    (hs : ¬ ScriptIgnored c (u.ctx c).runes (codeName d.code) d.span)
    (hj : ¬ JsIgnored (srcOf c) js (u.ctx c).runes (codeName d.code) d.span) :
    d ∈ checkIgnores u js c := by
  rw [mem_checkIgnores]
  refine ⟨hd, .inr (.inr ?_)⟩
  rintro (h | h | h | h)
  · obtain ⟨cm, n, ha, hw, hi⟩ := (nodeIgnored_iff hnest _ _ _).mp h
    exact hc cm n ha hi hw
  · exact ht h
  · exact hs h
  · exact hj h

/-- **markup.ignore.syntax**: when a comment suppresses a warning, its data (or the content of the
    JavaScript comment) is optional white space, `svelte-ignore`, a white space code point and more
    text. With any other code point after `svelte-ignore` it is an ordinary comment, which names no
    code. -/
theorem ordinary_comment {data : String} (h : ¬ ∃ text, IgnoreText data text) (runes : Bool)
    (code : String) : ¬ Ignoring runes data code := fun ⟨text, ht, _⟩ => h ⟨text, ht⟩

/-! ## Suppression by the comments of the scripts -/

/-- **markup.ignore.script**: a warning within a node of the JavaScript (a statement, a declaration or an
    expression) is not reported when a `svelte-ignore` comment precedes this node and ignores its code. -/
theorem script_suppress {d : UDiag} (hw : d.severity = .warning) (hp : parseCode d.code = false)
    {k : JsComment} (hk : k ∈ js.comments) {n : Span} (hn : n ∈ js.targets)
    (h : Precedes (srcOf c) js k n) (hs : Within d.span n)
    (hc : Ignoring (u.ctx c).runes k.data (codeName d.code)) : d ∉ checkIgnores u js c := by
  rw [mem_checkIgnores, hw, hp]
  rintro ⟨_, h' | h' | h'⟩
  · cases h'
  · cases h'
  · exact h' (.inr (.inr (.inr ⟨k, hk, n, hn, h, hs, hc⟩)))

/-- **markup.ignore.script-trailing**: a trailing comment precedes no node. -/
theorem trailing_precedes_nothing {src : Array Char} {k : JsComment} (h : Trailing src js.nodes k)
    (n : Span) : ¬ Precedes src js k n := fun h' => h'.2 h

/-- **markup.ignore.script-trailing, for the check**: if every JavaScript comment that names the code of a
    warning is a trailing comment, these comments do not suppress the warning: it is reported unless a
    comment of the template suppresses it. -/
theorem trailing_reported {d : UDiag} (hd : d ∈ rawCheck u js c)
    (ht : ∀ k ∈ js.comments, Ignoring (u.ctx c).runes k.data (codeName d.code) →
      Trailing (srcOf c) js.nodes k)
    (hn : ¬ NodeIgnored c (u.ctx c).runes (codeName d.code) d.span)
    (hx : ¬ TextIgnored c (u.ctx c).runes (codeName d.code) d.span)
    (hs : ¬ ScriptIgnored c (u.ctx c).runes (codeName d.code) d.span) : d ∈ checkIgnores u js c := by
  rw [mem_checkIgnores]
  refine ⟨hd, .inr (.inr ?_)⟩
  rintro (h | h | h | ⟨k, hk, n, _, hp, _, hi⟩)
  · exact hn h
  · exact hx h
  · exact hs h
  · exact trailing_precedes_nothing js (ht k hk hi) n hp

/-- **markup.ignore.script-element**: a warning within the content of a top-level `script` element is not
    reported when the comment `cm` ignores its code: the last comment among the nodes before the element,
    with only white-space text `b` between it and the start tag. -/
theorem script_element_suppress {d : UDiag} (hw : d.severity = .warning)
    (hp : parseCode d.code = false) {s : Script} (hs : s ∈ c.scripts)
    (hin : Within d.span s.content.span) {a b : List Node} {cm : Comment}
    (hl : nodesBefore c s = a ++ .comment cm :: b) (hb : ∀ n ∈ b, WhiteText n) {last : Node}
    (hlast : (nodesBefore c s).getLast? = some last) (hstop : (nodeSpan last).stop = s.span.start)
    (hc : Ignoring (u.ctx c).runes cm.data (codeName d.code)) : d ∉ checkIgnores u js c := by
  rw [mem_checkIgnores, hw, hp]
  rintro ⟨_, h' | h' | h'⟩
  · cases h'
  · cases h'
  · exact h' (.inr (.inr (.inl ⟨s, hs, hin, cm.data,
      (scriptComment_iff c s _).mpr ⟨a, cm, b, hl, hb, rfl, last, hlast, hstop⟩, hc⟩)))

theorem white_split {a a' b b' : List Node} {n n' : Node} (hb : ∀ m ∈ b, WhiteText m)
    (hb' : ∀ m ∈ b', WhiteText m) (hn : ¬ WhiteText n) (hn' : ¬ WhiteText n')
    (h : a ++ n :: b = a' ++ n' :: b') : a = a' ∧ n = n' ∧ b = b' := by
  rcases List.append_eq_append_iff.mp h with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
  · cases m with
    | nil => cases h2; simp at h1; exact ⟨h1.symm, rfl, rfl⟩
    | cons y m => cases h2; exact absurd (hb n' (by simp)) hn'
  · cases m with
    | nil => cases h2; simp at h1; exact ⟨h1, rfl, rfl⟩
    | cons y m => cases h2; exact absurd (hb' n (by simp)) hn

/-- **markup.ignore.script-element, what prevents it**: if the last node before the `script` element that is
    not white-space text is no comment (text that is not white space, or a node of another kind), the
    element has no comment; if it is a comment, that comment is the only one that counts, whatever
    comments stand before it. -/
theorem script_element_last {s : Script} {a b : List Node} {n : Node}
    (hl : nodesBefore c s = a ++ n :: b) (hb : ∀ m ∈ b, WhiteText m) (hn : ¬ WhiteText n) (data : String)
    (h : scriptIgnoreComment c s = some data) : ∃ cm, n = .comment cm ∧ cm.data = data := by
  obtain ⟨a', cm, b', h1, h2, h3, _⟩ := (scriptComment_iff c s data).mp h
  rw [hl] at h1
  obtain ⟨_, rfl, _⟩ := white_split hb h2 hn (by rintro ⟨_, h, _⟩; cases h) h1
  exact ⟨cm, rfl, h3⟩

/-- **markup.ignore.parse-warnings**: `element_implicitly_closed`, `svelte_element_invalid_this` and
    `script_unknown_attribute` are reported whatever the `svelte-ignore` comments say. -/
theorem parse_warnings {d : UDiag} (hd : d ∈ rawCheck u js c)
    (hp : d.code = .ext .element_implicitly_closed ∨ d.code = .base .svelte_element_invalid_this ∨
      d.code = .base .script_unknown_attribute) : d ∈ checkIgnores u js c := by
  rw [mem_checkIgnores]
  refine ⟨hd, .inr (.inl ?_)⟩
  rcases hp with h | h | h <;> rw [h] <;> rfl

/-! ## The warnings about the words of a comment -/

theorem ownCode_iff (k : UCode) : ownCode k = true ↔ k = .ext .bidirectional_control_characters ∨
    k = .ext .unknown_code ∨ k = .ext .legacy_code := by
  simp [ownCode, or_assoc]

theorem bidiDiags_code {st : JsStatic} {d : UDiag} (h : d ∈ bidiDiags st js c) :
    d.code = .ext .bidirectional_control_characters := by
  unfold bidiDiags at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
    rw [(List.mem_replicate.mp h).2]; rfl
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp h; rfl

theorem mem_evalDiags {data : String} {sp : Span} {d : UDiag} : d ∈ evalDiags u c data sp ↔
    (u.ctx c).runes = true ∧ ∃ w ∈ ignoreWords data, ∃ k, ignoreWordCode w = some k ∧ d = ⟨.ext k, sp⟩ := by
  rw [evalDiags_eq]
  cases (u.ctx c).runes with
  | false => simp
  | true =>
    simp only [↓reduceIte, List.mem_filterMap, Option.map_eq_some_iff, true_and]
    exact exists_congr (fun w => and_congr_right (fun _ => exists_congr (fun k =>
      and_congr_right (fun _ => eq_comm))))

theorem wordWarnings_code {d : UDiag} (h : d ∈ wordWarnings u js c) :
    d.code = .ext .unknown_code ∨ d.code = .ext .legacy_code := by
  obtain ⟨data, sp, _, _, h⟩ := evaluated_of_mem h
  obtain ⟨_, w, _, k, hk, rfl⟩ := (mem_evalDiags u c).mp h
  rcases ((ignoreWordCode_iff w k).mp hk).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact .inr rfl
  · exact .inl rfl

theorem mem_rawCheck_word {k : XCode} (hk : k = .unknown_code ∨ k = .legacy_code) (sp : Span) :
    (⟨.ext k, sp⟩ : UDiag) ∈ rawCheck u js c ↔ (UCode.ext k).name ∉ u.filtered ∧
      (⟨.ext k, sp⟩ : UDiag) ∈ wordWarnings u js c := by
  unfold rawCheck rulesRaw
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, ownCode_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h | h, hf⟩)
    · exact absurd (by rcases hk with rfl | rfl <;> simp) h
    · have := bidiDiags_code js c h
      rcases hk with rfl | rfl <;> cases this
    · exact ⟨hf, h⟩
  · rintro ⟨hf, h⟩; exact .inr ⟨.inr h, hf⟩

theorem word_reported {k : XCode} (hk : k = .unknown_code ∨ k = .legacy_code) (sp : Span) :
    (⟨.ext k, sp⟩ : UDiag) ∈ checkIgnores u js c ↔ (u.ctx c).runes = true ∧
      (UCode.ext k).name ∉ u.filtered ∧ ¬ Suppressed u js c (codeName (.ext k)) sp ∧
      ∃ data text w, Evaluated js c data sp ∧ IgnoreText data text ∧ Listed true text w ∧
        ignoreWordCode w = some k := by
  rw [mem_checkIgnores, mem_rawCheck_word u js c hk]
  have h1 : ¬ (UDiag.mk (.ext k) sp).severity = .error := by
    rcases hk with rfl | rfl <;> (intro h; cases h)
  have h2 : ¬ parseCode (.ext k) = true := by rcases hk with rfl | rfl <;> (intro h; cases h)
  simp only [h1, h2, false_or, Bool.false_eq_true]
  constructor
  · rintro ⟨⟨hf, h⟩, hs⟩
    obtain ⟨data, sp', he, hi, h⟩ := evaluated_of_mem h
    obtain ⟨hr, w, hw, k', hk', h⟩ := (mem_evalDiags u c).mp h
    cases h
    obtain ⟨text, ht⟩ := (isIgnoreComment_iff data).mp hi
    exact ⟨hr, hf, hs, data, text, w, he, ht, (mem_ignoreCodes_runes ht w).mp hw, hk'⟩
  · rintro ⟨hr, hf, hs, data, text, w, he, ht, hw, hk'⟩
    refine ⟨⟨hf, (evaluated_sublist he ((isIgnoreComment_iff data).mpr ⟨text, ht⟩)).subset ?_⟩, hs⟩
    exact (mem_evalDiags u c).mpr ⟨hr, w, (mem_ignoreCodes_runes ht w).mpr hw, k, hk', rfl⟩

/-- **markup.ignore.unknown-code**: `unknown_code` is reported exactly in runes mode, for a comment for
    which SvelteIgnoreCodes is evaluated, when a listed word is neither a warning code nor a legacy code
    (its replacement is no warning code). As every warning it is subject to `warningFilter` and to the
    `svelte-ignore` comments around it. -/
theorem unknown_code (sp : Span) : (⟨.ext .unknown_code, sp⟩ : UDiag) ∈ checkIgnores u js c ↔
    (u.ctx c).runes = true ∧ (UCode.ext .unknown_code).name ∉ u.filtered ∧
      ¬ Suppressed u js c "unknown_code" sp ∧
      ∃ data text w, Evaluated js c data sp ∧ IgnoreText data text ∧ Listed true text w ∧
        w ∉ warningCodes ∧ ignoreReplacement w ∉ warningCodes := by
  have h : codeName (.ext .unknown_code) = "unknown_code" := by decide +kernel
  rw [word_reported u js c (.inl rfl), h]
  simp only [ignoreWordCode_iff, reduceCtorEq, and_false, false_or, and_true]

/-- **markup.ignore.legacy-code**: `legacy_code` is reported exactly in runes mode, for a comment for which
    SvelteIgnoreCodes is evaluated, when a listed word is not a warning code but its replacement is. -/
theorem legacy_code (sp : Span) : (⟨.ext .legacy_code, sp⟩ : UDiag) ∈ checkIgnores u js c ↔
    (u.ctx c).runes = true ∧ (UCode.ext .legacy_code).name ∉ u.filtered ∧
      ¬ Suppressed u js c "legacy_code" sp ∧
      ∃ data text w, Evaluated js c data sp ∧ IgnoreText data text ∧ Listed true text w ∧
        w ∉ warningCodes ∧ ignoreReplacement w ∈ warningCodes := by
  have h : codeName (.ext .legacy_code) = "legacy_code" := by decide +kernel
  rw [word_reported u js c (.inr rfl), h]
  simp only [ignoreWordCode_iff, reduceCtorEq, and_false, or_false, and_true]

/-- **markup.ignore.unknown-code, markup.ignore.legacy-code, one warning for each listed word**: an
    evaluation of a comment with the code list `l` reports, in order, one warning for each word of `l`
    that is not a warning code. -/
theorem each_word {data : String} {text : List Char} {sp : Span} (he : Evaluated js c data sp)
    (ht : IgnoreText data text) {l : List String} (hl : CodeList text l) (hr : (u.ctx c).runes = true)
    (hf : ∀ k : XCode, k = .unknown_code ∨ k = .legacy_code →
      (UCode.ext k).name ∉ u.filtered ∧ ¬ Suppressed u js c (codeName (.ext k)) sp) :
    (l.filterMap (fun w => (ignoreWordCode w).map (fun k => (⟨.ext k, sp⟩ : UDiag)))).Sublist
      (checkIgnores u js c) := by
  have h := evaluated_sublist (u := u) he ((isIgnoreComment_iff data).mpr ⟨text, ht⟩)
  have h1 := (h.trans (List.sublist_append_right (bidiDiags (stOf u) js c) _)).filter
    (fun d => !u.filtered.contains d.code.name)
  have h2 := ((h1.trans (List.sublist_append_right (rulesRaw u c) _))).filter (keptB u js c)
  refine List.Sublist.trans ?_ h2
  rw [evalDiags_eq, hr, ite_eq_left rfl, (codeList_iff ht l).mp hl, List.filter_filter]
  have hkeep : ∀ d ∈ l.filterMap (fun w => (ignoreWordCode w).map (fun k => (⟨.ext k, sp⟩ : UDiag))),
      (keptB u js c d && !u.filtered.contains d.code.name) = true := by
    intro d hd
    obtain ⟨w, _, hd⟩ := List.mem_filterMap.mp hd
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
    have hk' : k = .unknown_code ∨ k = .legacy_code := by
      rcases ((ignoreWordCode_iff w k).mp hk).2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact .inr h
      · exact .inl h
    obtain ⟨h1, h2⟩ := hf k hk'
    have hsev : (UCode.ext k).severity = .warning := by rcases hk' with rfl | rfl <;> rfl
    rw [← suppressedB_iff u js c (warning_listed _ hsev), Bool.not_eq_true] at h2
    simp [keptB, h2, h1]
  rw [List.filter_eq_self.mpr hkeep]
  exact List.Sublist.refl _

/-- **markup.ignore.legacy-code, no suppression**: in runes mode a word that is not a warning code ignores
    nothing, whatever its replacement is: every code that a comment ignores is itself one of the listed
    words. -/
theorem legacy_word_suppresses_nothing {data : String} {code : String} (h : Ignoring true data code) :
    code ∈ warningCodes ∧ ∃ text, IgnoreText data text ∧ Listed true text code := by
  obtain ⟨text, ht, hi⟩ := h
  simp only [Ignores, ↓reduceIte] at hi
  exact ⟨hi.2, text, ht, hi.1⟩

/-- **markup.ignore.legacy-list**: in legacy mode a `svelte-ignore` comment ignores a warning code exactly
    when one of its words, wherever it is in the text and whatever separates the words, is the code or a
    word whose replacement is the code. -/
theorem legacy_list {data : String} {text : List Char} (ht : IgnoreText data text) {code : String}
    (hc : code ∈ warningCodes) : Ignoring false data code ↔
      ∃ ws w comma, Words text ws ∧ (w, comma) ∈ ws ∧ (w = code ∨ ignoreReplacement w = code) := by
  constructor
  · rintro ⟨text', ht', hi⟩
    cases ignoreText_unique ht ht'
    simp only [Ignores, Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨w, ⟨pre, comma, post, hw, _⟩, h⟩ := hi
    refine ⟨_, w, comma, hw, by simp, ?_⟩
    rcases h with rfl | ⟨_, h, _⟩
    · exact .inl rfl
    · exact .inr h
  · rintro ⟨ws, w, comma, hw, hm, h⟩
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
    refine ⟨text, ht, (ignoreCodes_iff ht false hc).mp ?_⟩
    rw [mem_ignoreCodes_legacy ht]
    exact ⟨w, ⟨pre, comma, post, hw, by simp⟩, h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)⟩

/-- **markup.ignore.legacy-table**: for every row of the table *legacyCodes*, the word is no warning code,
    its replacement is the code of the row, which is a warning code, and that code is not what replacing
    `-` by `_` gives. -/
theorem legacy_table : ∀ p ∈ Ctx.legacyCodes, p.1 ∉ warningCodes ∧ ignoreReplacement p.1 = p.2 ∧
    p.2 ∈ warningCodes ∧ String.ofList (p.1.toList.map (fun ch => if ch == '-' then '_' else ch)) ≠ p.2 := by
  decide +kernel

/-- The table *legacyCodes* of sec-svelteignorecodes, row by row. -/
inductive LegacyRow : String → String → Prop
  | placement : LegacyRow "non-top-level-reactive-declaration" "reactive_declaration_invalid_placement"
  | moduleScript :
      LegacyRow "module-script-reactive-declaration" "reactive_declaration_module_script_dependency"
  | emptyBlock : LegacyRow "empty-block" "block_empty"
  | avoidIs : LegacyRow "avoid-is" "attribute_avoid_is"
  | invalidAttribute : LegacyRow "invalid-html-attribute" "attribute_invalid_property_name"
  | structure : LegacyRow "a11y-structure" "a11y_figcaption_parent"
  | colon : LegacyRow "illegal-attribute-character" "attribute_illegal_colon"
  | rest : LegacyRow "invalid-rest-eachblock-binding" "bind_invalid_each_rest"
  | exportLet : LegacyRow "unused-export-let" "export_let_unused"

/-- **markup.ignore.legacy-table, the rows**: the table of the model has the rows of the clause, and no
    others. -/
theorem legacyRow_iff (w r : String) : (w, r) ∈ Ctx.legacyCodes ↔ LegacyRow w r := by
  constructor
  · intro h
    simp only [Ctx.legacyCodes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor
  · rintro ⟨⟩ <;> simp [Ctx.legacyCodes]

/-- **The replacement of a word** (sec-svelteignorecodes, markup.ignore.legacy-table): the code that its
    row gives. -/
theorem replacement_row {w r : String} (h : LegacyRow w r) : ignoreReplacement w = r :=
  (legacy_table (w, r) ((legacyRow_iff w r).mpr h)).2.1

/-- **The replacement of a word without a row** (sec-svelteignorecodes): the word with every `-` replaced
    by `_`, and every other code point kept. -/
theorem replacement_other {w : String} (h : ∀ r, ¬ LegacyRow w r) :
    (ignoreReplacement w).toList = w.toList.map (fun ch => if ch = '-' then '_' else ch) := by
  have hl : Ctx.legacyCodes.lookup w = none := by
    rw [List.lookup_eq_none_iff]
    rintro ⟨w', r⟩ hm
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact h r ((legacyRow_iff _ r).mp hm)
  unfold ignoreReplacement
  rw [hl]
  simp

/-- **markup.ignore.legacy-table, legacy mode**: a word of the table in the code list ignores the code of
    its row. -/
theorem legacy_table_ignores {p : String × String} (hp : p ∈ Ctx.legacyCodes) {data : String}
    {text : List Char} (ht : IgnoreText data text) {ws : List (String × Bool)} (hw : Words text ws)
    {comma : Bool} (hm : (p.1, comma) ∈ ws) : Ignoring false data p.2 :=
  (legacy_list ht (legacy_table p hp).2.2.1).mpr ⟨ws, p.1, comma, hw, hm, .inr (legacy_table p hp).2.1⟩

/-- **markup.ignore.legacy-table, runes mode**: a listed word of the table is reported with `legacy_code`
    for each comment that is evaluated. -/
theorem legacy_table_reported {p : String × String} (hp : p ∈ Ctx.legacyCodes) {data : String}
    {text : List Char} {sp : Span} (he : Evaluated js c data sp) (ht : IgnoreText data text)
    (hl : Listed true text p.1) (hr : (u.ctx c).runes = true)
    (hf : (UCode.ext .legacy_code).name ∉ u.filtered) (hs : ¬ Suppressed u js c "legacy_code" sp) :
    (⟨.ext .legacy_code, sp⟩ : UDiag) ∈ checkIgnores u js c :=
  (legacy_code u js c sp).mpr ⟨hr, hf, hs, data, text, p.1, he, ht, hl, (legacy_table p hp).1, by
    rw [(legacy_table p hp).2.1]; exact (legacy_table p hp).2.2.1⟩

/-- **markup.ignore.no-node**: no `unknown_code` and no `legacy_code` is reported for a comment for which no
    case of sec-svelte-ignore-evaluation applies. -/
theorem no_node {sp : Span} (h : ∀ data, ¬ Evaluated js c data sp) {k : XCode}
    (hk : k = .unknown_code ∨ k = .legacy_code) : (⟨.ext k, sp⟩ : UDiag) ∉ checkIgnores u js c := by
  rw [word_reported u js c hk]
  rintro ⟨_, _, _, data, _, _, he, _⟩
  exact h data he

/-- **markup.ignore.no-node, the examples of the requirement**: a comment at the end of a fragment, or
    followed only by comments and by text without the code points of text.warning.bidi, is not
    evaluated for its fragment; a comment that another node or such a text follows is. -/
theorem evaluatedAfter_iff (rest : List Node) : ¬ EvaluatedAfter rest ↔
    ∀ n ∈ rest, Trivia n ∧ ∀ t, n = .text t → ¬ HasBidi t.data := by
  unfold EvaluatedAfter
  rw [applies_exists]
  constructor
  · intro h n hn
    refine ⟨Classical.byContradiction fun hc => h (.inl ⟨n, hn, hc⟩), ?_⟩
    rintro t rfl hb
    exact h (.inr ⟨t, hn, hb⟩)
  · rintro h (⟨n, hn, hc⟩ | ⟨t, ht, hb⟩)
    · exact hc (h n hn).1
    · exact (h _ ht).2 t rfl hb

/-! ## Bidirectional control characters -/

theorem mem_rawCheck_bidi (sp : Span) : bidiAt sp ∈ rawCheck u js c ↔
    (UCode.ext .bidirectional_control_characters).name ∉ u.filtered ∧
      bidiAt sp ∈ bidiDiags (stOf u) js c := by
  unfold rawCheck rulesRaw bidiAt
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, ownCode_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h | h, hf⟩)
    · exact absurd (by simp) h
    · exact ⟨hf, h⟩
    · rcases wordWarnings_code u js c h with h | h <;> cases h
  · rintro ⟨hf, h⟩; exact .inr ⟨.inl h, hf⟩

theorem bidiLiteral_iff (l : JsText) : bidiLiteral l = true ↔
    (l.kind = .string ∨ l.kind = .template) ∧ HasBidi l.value := by
  have hk : ∀ a b : LitKind, (a == b) = true ↔ a = b := by
    intro a b; cases a <;> cases b <;> decide
  simp only [bidiLiteral, HasBidi, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, hk]

theorem mem_bidiDiags (st : JsStatic) (sp : Span) : bidiAt sp ∈ bidiDiags st js c ↔
    (∃ data, TextOf c data sp ∧ HasBidi data) ∨
      ∃ l ∈ js.literals, (l.kind = .string ∨ l.kind = .template) ∧ HasBidi l.value ∧ l.span = sp := by
  unfold bidiDiags
  rw [List.mem_append, List.mem_flatMap, List.mem_map]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨⟨data, s⟩, hm, h⟩
      obtain ⟨h0, h⟩ := List.mem_replicate.mp h
      cases h
      exact ⟨data, (mem_textValues st c data _).mp hm, (bidiRuns_pos data).mp (Nat.pos_of_ne_zero h0)⟩
    · rintro ⟨data, ht, hb⟩
      exact ⟨(data, sp), (mem_textValues st c data sp).mpr ht,
        List.mem_replicate.mpr ⟨Nat.pos_iff_ne_zero.mp ((bidiRuns_pos data).mpr hb), rfl⟩⟩
  · constructor
    · rintro ⟨l, hl, h⟩
      obtain ⟨hl, hb⟩ := List.mem_filter.mp hl
      cases h
      exact ⟨l, hl, ((bidiLiteral_iff l).mp hb).1, ((bidiLiteral_iff l).mp hb).2, rfl⟩
    · rintro ⟨l, hl, hk, hb, rfl⟩
      exact ⟨l, List.mem_filter.mpr ⟨hl, (bidiLiteral_iff l).mpr ⟨hk, hb⟩⟩, rfl⟩

/-- **text.warning.bidi, text.warning.bidi-js, where the warning is reported**:
    `bidirectional_control_characters` is reported exactly for a text of the template, and for a string
    literal or template literal element of the scripts and of the expressions of the markup, whose value
    has one of the code points; not for a regular expression or another literal. As every warning it is
    subject to `warningFilter` and to the `svelte-ignore` comments. -/
theorem bidi_iff (sp : Span) : bidiAt sp ∈ checkIgnores u js c ↔
    (UCode.ext .bidirectional_control_characters).name ∉ u.filtered ∧
      ¬ Suppressed u js c "bidirectional_control_characters" sp ∧
      ((∃ data, TextOf c data sp ∧ HasBidi data) ∨
        ∃ l ∈ js.literals, (l.kind = .string ∨ l.kind = .template) ∧ HasBidi l.value ∧ l.span = sp) := by
  have h : codeName (bidiAt sp).code = "bidirectional_control_characters" := by
    show codeName (.ext .bidirectional_control_characters) = _
    decide +kernel
  have h1 : ¬ (bidiAt sp).severity = .error := by intro h; cases h
  have h2 : ¬ parseCode (bidiAt sp).code = true := by intro h; cases h
  rw [mem_checkIgnores, mem_rawCheck_bidi, mem_bidiDiags, h]
  simp only [h1, h2, false_or, Bool.false_eq_true]
  show ((_ ∧ _) ∧ ¬ Suppressed u js c _ sp) ↔ _
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c, b⟩
  · rintro ⟨a, c, b⟩; exact ⟨⟨a, b⟩, c⟩

theorem count_flatMap_replicate (sp : Span) : ∀ l : List (String × Span),
    (l.flatMap (fun p => List.replicate (XCtx.bidiRuns p.1) (bidiAt p.2))).count (bidiAt sp) =
      ((l.filter (fun p => p.2 == sp)).map (fun p => XCtx.bidiRuns p.1)).sum
  | [] => rfl
  | p :: l => by
    rw [List.flatMap_cons, List.count_append, count_flatMap_replicate sp l, List.count_replicate,
      List.filter_cons]
    by_cases h : p.2 = sp
    · simp [h]
    · have : ¬ bidiAt p.2 = bidiAt sp := fun he => h (by cases he; rfl)
      simp [h, this]

theorem count_literals (sp : Span) : ∀ l : List JsText,
    (l.map (fun l => bidiAt l.span)).count (bidiAt sp) = (l.filter (fun x => x.span == sp)).length
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.count_cons, count_literals sp l, List.filter_cons]
    by_cases h : x.span = sp
    · simp [h]
    · have : ¬ bidiAt x.span = bidiAt sp := fun he => h (by cases he; rfl)
      simp [h, this]

/-- **text.warning.bidi, text.warning.bidi-js, how many warnings**: at a position where no comment and no
    filter suppresses the code, the number of warnings is the number of maximal runs (`bidiRuns_iff`) in
    the texts of the template at this position (`mem_textValues`), plus one for each string literal and
    template literal element at this position whose value has one of the code points. -/
theorem bidi_count (sp : Span) (hf : (UCode.ext .bidirectional_control_characters).name ∉ u.filtered)
    (hs : ¬ Suppressed u js c "bidirectional_control_characters" sp) :
    (checkIgnores u js c).count (bidiAt sp) =
      (((textValues (stOf u) c).filter (fun p => p.2 == sp)).map (fun p => XCtx.bidiRuns p.1)).sum +
        ((js.literals.filter bidiLiteral).filter (fun l => l.span == sp)).length := by
  have hname : codeName (bidiAt sp).code = "bidirectional_control_characters" := by
    show codeName (.ext .bidirectional_control_characters) = _
    decide +kernel
  have hsev : (bidiAt sp).code.severity = .warning := rfl
  have hsup : suppressedB u js c (codeName (bidiAt sp).code) (bidiAt sp).span = false := by
    rw [← Bool.not_eq_true, suppressedB_iff u js c (warning_listed _ hsev), hname]; exact hs
  have hkeep : keptB u js c (bidiAt sp) = true := by
    unfold keptB; rw [hsup]; simp
  have hraw : (rulesRaw u c).count (bidiAt sp) = 0 := by
    rw [List.count_eq_zero]
    intro h
    have := (List.mem_filter.mp h).2
    simp [ownCode, bidiAt] at this
  have hword : (wordWarnings u js c).count (bidiAt sp) = 0 := by
    rw [List.count_eq_zero]
    intro h
    rcases wordWarnings_code u js c h with h | h <;> cases h
  have hfil : (!u.filtered.contains (bidiAt sp).code.name) = true := by
    simpa [bidiAt] using hf
  unfold checkIgnores rawCheck
  rw [List.count_filter hkeep, List.count_append, hraw, List.count_filter (p := fun d : UDiag => !u.filtered.contains d.code.name) hfil, List.count_append, hword]
  unfold bidiDiags
  rw [List.count_append, count_flatMap_replicate, count_literals]
  omega

/-- **text.warning.bidi-ignore**: no `bidirectional_control_characters` is reported for a text node of a
    fragment when any comment before it in the fragment, whatever stands between them, is a
    `svelte-ignore` comment that lists the code; nor when a comment that applies to an enclosing element
    or block lists it. -/
theorem bidi_ignored {up : List Step} {l r : List Node} {t : Text}
    (hf : FragAt c up (l ++ .text t :: r)) (h : (∃ cm, Node.comment cm ∈ l ∧
        Ignoring (u.ctx c).runes cm.data "bidirectional_control_characters") ∨
      ∃ s ∈ up, Within t.span (nodeSpan s.node) ∧ ∃ data, IgnoreData s.before data ∧
        Ignoring (u.ctx c).runes data "bidirectional_control_characters") :
    bidiAt t.span ∉ checkIgnores u js c := by
  rw [bidi_iff]
  rintro ⟨_, hs, _⟩
  rcases h with ⟨cm, hm, hi⟩ | ⟨s, hs', hw, data, hd, hi⟩
  · exact hs (.inr (.inl ⟨rfl, up, l, t, r, cm, hf, rfl, hm, hi⟩))
  · obtain ⟨up', r', hp, ht⟩ : ∃ up' r', FragAt c up' (s.before ++ s.node :: r') ∧ ¬ Trivia s.node := by
      clear hs hw hd hi
      generalize l ++ Node.text t :: r = ns at hf
      induction hf with
      | root => cases hs'
      | @nested up l r ms n h hm ih =>
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact ⟨up, r, h, sub_not_trivia hm⟩
        · exact ih hs'
    exact hs (.inl ⟨up', s.before, s.node, r', hp, ht, hw, s, by simp, data, hd, hi⟩)

end

end SvelteStatic.Pkg02Markup05
