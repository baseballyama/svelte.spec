/-
  Annex D.3 (SvelteStatic), work package 01-source-text-07: `script` elements that are not at the top level
  (source.structure.nested-script), from the source text to the check.

  * `nested_script_element`: an element of the template that begins with `<script` is a regular element with one
    text node, at any depth; `nested_script_kept`: there is such an element wherever a child of a node begins with
    `<script`.
  * `scripts_outside`: the scripts of the component lie outside every node of the template. So the nested element is
    no script of the component.
  * `nested_script_accepted`: the check reports `script_duplicate` only for the scripts of the component.
  * `mismatched_context`: `<script context="module'>` is a module script (source.static-attribute.value-quotes).
  * `specifiers_syntax`, `instance_specifier_not_undefined`: an undeclared local name of an export specifier
    (source.script.export-undeclared).

  The proofs follow Pkg01SourceText06Nested.lean and Pkg01SourceText06Kept.lean, which do the same for `style`.
-/
import SvelteStatic.Pkg01SourceText06Kept
import SvelteStatic.Pkg01SourceText03
import SvelteSyntax.Pkg01SourceText07Req

namespace SvelteStatic.Pkg01SourceText07

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (Occurs fragmentsOf modeIn)
open SvelteSyntax.Pkg02Markup03 (TagAt StartAt NodeCase Listed Kids Good Ending RegCase Normal kids_split kids_case
  case_span nodeD closer_clash comment_start expression_start text_start construct_source occurs_sourced
  raw_text_element fragment_split item_case)
open SvelteSyntax.Pkg02Markup04 (Unicode Props IsComponentName)
open SvelteStatic.Pkg01SourceText06 (ContentStart startAt_unique items_node items_apart isModule_iff script_duplicate_count)

variable {C : Build.Ctx} {X : Ext} {P : Props} {c : Component} {root : PNode}

/-- `script` is no component name (sec-element-classification). -/
theorem script_not_component (hP : P.Ok) : ¬ IsComponentName P (stringToCps "script") := by
  have hw : stringToCps "script" = [115, 99, 114, 105, 112, 116] := by decide
  rw [hw]
  intro h
  generalize hl : [115, 99, 114, 105, 112, 116] = l at h
  cases h with
  | @capitalized a cs h1 h2 =>
    cases hl
    exact absurd ((hP.upper _ h1).2 (by decide)) (by decide)
  | @dotted a cs rest h1 h2 h3 h4 =>
    cases h4 with
    | nil => exact h3 rfl
    | cons =>
      have : (46 : Nat) ∈ [115, 99, 114, 105, 112, 116] := by rw [hl]; simp
      exact absurd this (by decide)

/-- **source.structure.nested-script, the tree**: wherever an element of the template begins with a start
    tag `<script`, at any depth (inside an element, `<svelte:head>` or a block), it is a regular element
    named `script`, and, unless it is self-closing, its only child is a text node with the source text
    between its tags. It is an element of the template, as `md` and `Occurs` say. -/
theorem nested_script_element (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    (h : construct C X = some c) {md : Pkg02Markup02.Mode} {e : Element} (ho : Occurs c md (.element e))
    (x : TagAt C.S e.span.start (stringToCps "script")) :
    e.form = .regular ∧ e.name = "script" ∧ (e.ending ≠ .selfClosing → ∃ a b,
      e.children = [.text { raw := C.str a b, data := C.str a b, span := ⟨a, b⟩ }] ∧
      litAt C.S false (stringToCps "</script>") b = true ∧
      (∀ k, a ≤ k → k < b → litAt C.S false (stringToCps "</script>") k = false)) := by
  have hf := Pkg02Markup04.regular hX hU hP h ho x (script_not_component hP) (by decide)
  have hn : e.name = "script" := by
    obtain ⟨w, m, h1, _⟩ := Pkg02Markup03.regular_element h ho hf
    cases x.unique h1.tag
    rw [h1.name]; decide
  refine ⟨hf, hn, fun hc => ?_⟩
  obtain ⟨m, t, _, _, _, h1, h2, h3, _⟩ := raw_text_element h ho hf (.inl rfl) hn hc
  exact ⟨m + 1, t, h3, by simpa using h1, by simpa using h2⟩

/-- **source.structure.nested-script, the scripts**: every top-level node of the template (with everything inside
    it) lies before or after each script of the component. So no `script` element inside a node is one of the
    scripts of the component. -/
theorem scripts_outside (hX : ExtSound External.mayBeEmpty C.S X) (h : construct C X = some c) {s : Script} (hs : s ∈ c.scripts) {n : Node}
    (hn : n ∈ c.fragment) : (nodeSpan n).stop ≤ s.span.start ∨ s.span.stop ≤ (nodeSpan n).start := by
  obtain ⟨root, cs, _, H, -, h1, -⟩ := SvelteSyntax.Pkg01SourceText07.component_items h
  obtain ⟨i, j, us, hk, hs', rfl⟩ := (h1 s).mp hs
  obtain ⟨u, k, i₀, -, -, -, -, -, -, -, h2⟩ := SvelteSyntax.Pkg01SourceText07.script_tree (H.good _ (H.part _ hs')).2.1 hk
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hn
  obtain ⟨t, cs1, cs2, hcs, ht, he, -⟩ := fragment_split H hl
  have htm : t ∈ cs := by rw [hcs]; simp
  have hsp := case_span (item_case H htm ht)
  rw [he, show Pkg02Markup03.nodeSpan n = nodeSpan n by cases n <;> rfl] at hsp
  have hle : ∀ t ∈ cs, t.start ≤ t.stop := by
    intro t ht
    have hg := (H.good t (H.part t ht)).2
    obtain ⟨n, i, j, vs, rfl⟩ := items_node H.items t ht
    obtain ⟨⟨b, Γ, Γ', _, hm⟩, _⟩ := hg
    exact Match.le hX hm.toMatch rfl
  rw [h2]
  rcases (items_apart hle H.items).2 _ hs' t htm with h | h | h
  · rw [← h] at ht; exact absurd ht (by simp [PNode.label]; decide)
  · right; rw [hsp]; exact h
  · left; rw [hsp]; exact h

/-- **source.structure.nested-script, the limit**: whatever `script` elements the nodes of the template contain, the check
    does not report `script_duplicate` for a component with at most one top-level instance script and one top-level module script. -/
theorem nested_script_accepted (u : Unified.UInput) (js : Pkg02Markup05.JsFacts)
    (h : (c.scripts.filter (!scriptIsModule ·)).length ≤ 1) (h' : (c.scripts.filter scriptIsModule).length ≤ 1) :
    ∀ d ∈ Pkg02Markup05.checkIgnores u js c, d.code ≠ .ext .script_duplicate := by
  intro d hd he
  obtain ⟨m, hm⟩ := (script_duplicate_count u js c).mp ⟨d, hd, he⟩
  have h1 : (c.scripts.filter (!scriptIsModule ·)) = c.scripts.filter (fun s => scriptIsModule s == false) :=
    congrArg (List.filter · _) (funext fun s => by cases scriptIsModule s <;> rfl)
  have h2 : (c.scripts.filter scriptIsModule) = c.scripts.filter (fun s => scriptIsModule s == true) :=
    congrArg (List.filter · _) (funext fun s => by cases scriptIsModule s <;> rfl)
  rw [h1] at h; rw [h2] at h'
  cases m <;> omega

/-- The node that begins at `<script` is an element. -/
theorem case_script {i j : Nat} {n : Node} (h : NodeCase C X root i j n) (x : TagAt C.S i (stringToCps "script")) :
    ∃ e, n = .element e ∧ e.span.start = i := by
  cases h with
  | text h => exact absurd x.lt (text_start h).1
  | comment h =>
    have h1 := (Pkg09ControlFlow01.litAt_cons.mp (Pkg09ControlFlow01.litAt_cons.mp (comment_start h)).2).1
    have h2 := (Pkg09ControlFlow01.litAt_cons.mp x.name).1
    rw [h1] at h2; exact absurd h2 (by decide)
  | expressionTag h => have := expression_start h; rw [x.lt] at this; cases this
  | @regular e _ _ _ h => exact ⟨e, rfl, by rw [h]⟩
  | @other e _ h => exact ⟨e, rfl, by rw [h]⟩
  | tag _ _ h => rw [x.lt] at h; cases h
  | block _ h => rw [x.lt] at h; cases h

/-- The nodes of a list follow each other without a gap: where a node of the list ends, or the list begins,
    and `<script` begins there too, the next node of the list begins there. -/
theorem listed_script (H : Good C.S X root) (hk : Ok root) {w : List Nat} {a b p : Nat} {l1 l2 : List Node}
    (h : Listed C X root w a b (l1 ++ l2)) (hb : ¬ TagAt C.S b (stringToCps "script"))
    (hp : (l1 = [] ∧ p = a) ∨ ∃ l n, l1 = l ++ [n] ∧ p = (Pkg02Markup03.nodeSpan n).stop)
    (x : TagAt C.S p (stringToCps "script")) : ∃ e l3, l2 = .element e :: l3 ∧ e.span.start = p := by
  obtain ⟨ts, h1, h2, hl⟩ := h
  obtain ⟨ts1, ts2, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hl.symm
  obtain ⟨q, k, h3, h4, h5⟩ := kids_split h1
  have hkp : k = p := by
    rcases hp with ⟨h, rfl⟩ | ⟨l, n, h, rfl⟩
    · exact (h4 (List.map_eq_nil_iff.mp h)).2
    · obtain ⟨as, bs, rfl, rfl, hn⟩ := List.map_eq_append_iff.mp h
      obtain ⟨t, bs, rfl, rfl, hbs⟩ := List.map_eq_cons_iff.mp hn
      cases List.map_eq_nil_iff.mp hbs
      obtain ⟨i, j, -, h7, hc⟩ := kids_case H hk h1 h2 t (by simp)
      rw [case_span hc, (h5 t as rfl).1, h7]
  subst hkp
  cases ts2 with
  | nil => cases h3; exact absurd x hb
  | cons t ts2 =>
    obtain ⟨i, j, h6, -, hc⟩ := kids_case H hk h1 h2 t (by simp)
    have h7 : t.start = k := by cases h3 <;> rfl
    rw [← h6, h7] at hc
    obtain ⟨e, h8, h9⟩ := case_script hc x
    exact ⟨e, ts2.map (nodeD C), by rw [List.map_cons, h8], h9⟩

theorem no_script_end {b : Nat} (h : C.S[b + 1]? = some 47) : ¬ TagAt C.S b (stringToCps "script") :=
  fun x => x.second h

/-- **source.structure.nested-script, nothing is left out**: let `n` be a node of a component at any depth,
    other than a `textarea`, `script` or `style` element, and `l1 ++ l2` the nodes of one of its fragments.
    If `<script` begins where `l1` ends (`p`; for an empty `l1`, where the content of the element `n`
    begins), then `l2` begins with the regular element `script` of that start tag. -/
theorem nested_script_kept (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    (h : construct C X = some c) {md : Pkg02Markup02.Mode} {n : Node} (ho : Occurs c md n)
    (hm : modeIn n = .fragment) {l1 l2 : List Node} (hl : l1 ++ l2 ∈ fragmentsOf n) {p : Nat}
    (hp : (l1 = [] ∧ ContentStart C X n p) ∨ ∃ l k, l1 = l ++ [k] ∧ p = (Pkg02Markup03.nodeSpan k).stop)
    (x : TagAt C.S p (stringToCps "script")) :
    ∃ e l3, l2 = .element e :: l3 ∧ e.span.start = p ∧ e.form = .regular ∧ e.name = "script" := by
  have key : ∃ e l3, l2 = .element e :: l3 ∧ e.span.start = p := by
    obtain ⟨root, cs, H⟩ := construct_source h
    have some_child : l1 ++ l2 = [] → ¬ ContentStart C X n p → False := by
      intro h0 hn
      obtain ⟨h1, -⟩ := List.append_eq_nil_iff.mp h0
      rcases hp with ⟨-, h⟩ | ⟨l, k, h, -⟩
      · exact hn h
      · rw [h1] at h; simp at h
    rcases occurs_sourced H ho with ⟨i, j, hc⟩ | ⟨hc, -⟩
    · cases hc with
      | text | comment | expressionTag => cases hl
      | tag _ h => rw [h] at hl; cases hl
      | block _ _ _ _ he _ hf =>
        obtain ⟨a, b, h1, h2⟩ := hf _ hl
        refine listed_script H.good H.ok h1 (fun x => by rw [x.lt] at h2; cases h2) ?_ x
        rcases hp with ⟨_, e, _, _, h, _⟩ | h
        · exact absurd h (he e)
        · exact .inr h
      | @other e hr hs _ hf =>
        have hl := List.mem_singleton.mp hl
        have hn : ¬ ContentStart C X (.element e) p := by
          rintro ⟨e', _, _, h, h', _⟩; cases h; exact hr h'
        rcases hf with hf | ⟨a, t, w, g, h1, h2, -⟩
        · exact (some_child (hl.trans hf) hn).elim
        · refine listed_script H.good H.ok (hl ▸ h1) (no_script_end h2.slash) ?_ x
          rcases hp with ⟨_, h⟩ | h
          · exact absurd h hn
          · exact .inr h
      | @regular e w m hr hs h1 h2 =>
        have hl := List.mem_singleton.mp hl
        rw [show i = e.span.start by rw [hs]] at h1
        have start : ContentStart C X (.element e) p → Normal w ∧ C.S[m]? = some 62 ∧ p = m + 1 := by
          rintro ⟨e', w', m', h, -, h3, h4, h5, h6⟩
          cases h
          obtain ⟨rfl, rfl⟩ := startAt_unique h1 h3
          exact ⟨h4, h5, h6⟩
        cases h2 with
        | self h3 _ _ h4 =>
          exact (some_child (hl.trans h4) (fun h => by rw [(start h).2.1] at h3; cases h3)).elim
        | void h3 _ _ h4 =>
          exact (some_child (hl.trans h4) (fun h => by rw [(start h).1.1] at h3; cases h3)).elim
        | raw h3 =>
          exfalso
          have := Pkg02Markup03.isRaw_name w
          rw [h3, ← h1.name] at this
          have hr' : Pkg02Markup02.isRawText e = true := by
            unfold Pkg02Markup02.isRawText; rw [hr, this]; rfl
          rw [modeIn, ite_eq_left hr'] at hm; cases hm
        | area h3 =>
          exfalso
          have : e.name = "textarea" := by rw [h1.name, h3]; decide
          have h1' : Pkg02Markup02.isRawText e = false := by simp [Pkg02Markup02.isRawText, this]
          have h2' : Pkg02Markup02.isTextarea e = true := by unfold Pkg02Markup02.isTextarea; rw [hr, this]; rfl
          rw [modeIn, ite_eq_right (by rw [h1']; simp), ite_eq_left h2'] at hm
          split at hm <;> cases hm
        | @content t _ h3 h4 h5 h6 =>
          generalize e.ending = en at h6
          refine listed_script H.good H.ok (hl ▸ h5) (fun y => ?_) ?_ x
          · cases h6 with
            | endTag h => exact y.second h.slash
            | otherEndTag _ h => exact y.second h
            | startTag h7 h8 =>
              have := closer_clash h8 h7 (v := [115, 99, 114, 105, 112, 116]) (by simp)
              have hy : litAt C.S false (60 :: [115, 99, 114, 105, 112, 116]) _ = true :=
                Pkg09ControlFlow01.litAt_cons.mpr ⟨y.lt, y.name⟩
              rw [this] at hy; cases hy
          · rcases hp with ⟨h, h'⟩ | h
            · exact .inl ⟨h, (start h').2.2⟩
            · exact .inr h
    · rw [hc] at hl; cases hl
  obtain ⟨e, l3, rfl, rfl⟩ := key
  obtain ⟨h1, h2, -⟩ := nested_script_element hX hU hP h (.inside ho hl (by simp)) x
  exact ⟨e, l3, rfl, rfl, h1, h2⟩


/-! ## `context="module'` -/

/-- **source.static-attribute.value-quotes, the example**: in a component that is accepted, a top-level start tag `<script` has
    an attribute `context=` whose value begins with a quote that does not occur again in the source text, and is
    `module` between its first and its last code point, whatever the last one is (`<script context="module'>`). Then that script has a
    `context` attribute with the value `module`, and it is a module script. -/
theorem mismatched_context (h : construct C (SvelteSyntax.Pkg01SourceText07.bounded C.S X) = some c) {t i n v w q : Nat}
    (ht : SvelteSyntax.Pkg17Styling01.ItemsTo C.S (SvelteSyntax.Pkg01SourceText07.bounded C.S X) 0 t)
    (hh : SvelteSyntax.Pkg01SourceText07.Head C.S .script t i)
    (hn : SvelteSyntax.Pkg01SourceText07.NameAt C.S i n) (h1 : C.cps i n = stringToCps "context") (he : C.S[n]? = some 61)
    (hv : SvelteSyntax.Pkg00Front01.WsRun C.S (n + 1) v) (hq : q = 34 ∨ q = 39) (hvq : C.S[v]? = some q)
    (hl : ∀ k, v < k → C.S[k]? ≠ some q) (hw : SvelteSyntax.Pkg01SourceText07.Longest SvelteSyntax.Pkg01SourceText07.BareChar C.S v w)
    (h2 : C.cps (v + 1) (w - 1) = stringToCps "module") :
    ∃ s ∈ c.scripts, s.span.start = t ∧ (∃ a ∈ s.attributes, a.name = "context" ∧ a.value = some "module") ∧ scriptIsModule s = true := by
  obtain ⟨s, hs, h3, a, ha, h4, h5⟩ := SvelteSyntax.Pkg01SourceText07.static_value_mismatched h ht hh hn he hv hq hvq hl hw
    (by rw [h2]; decide)
  have h4' : a.name = "context" := by rw [h4, Ctx.str, h1]; decide
  have h5' : a.value = some "module" := by rw [h5, Ctx.str, h2]; decide
  exact ⟨s, hs, h3, ⟨a, ha, h4', h5'⟩, (isModule_iff s).mpr ⟨a, ha, .inr ⟨h4', h5'⟩⟩⟩

/-! ## Export specifiers -/

open SvelteStatic.Pkg01SourceText03 (ReportedAt ModuleSpecifier undefined_iff)

/-- **source.script.export-undeclared, the module script instead**: where the check reports `export_undefined`, there is an
    export specifier of the module script (when exactly: source.export.undefined, `Pkg01SourceText03.undefined_iff`). No export
    specifier of the instance script is reported, whether its local name is declared or not. -/
theorem instance_specifier_not_undefined (u : Unified.UInput) (c : Component) {sp : Span}
    (h : ∀ s, ModuleSpecifier c s → s.span ≠ sp) : ¬ ReportedAt u c .export_undefined sp := fun hr => by
  obtain ⟨s, h1, h2, -⟩ := (undefined_iff u c sp).mp hr
  exact h s h1 h2

/-- **source.script.export-undeclared, the scope of the name**: an identifier `i` of a statement of the instance script (the local
    names of `export { x }` are among them, `Pkg03Scoping01.uses`) is a reference of the analysis, resolved in the scope of the
    instance script; a name that this scope and the root snippets do not declare gets the binding of the module scope, if any. -/
theorem instance_name_resolved (syn : JsSyntax) (st : JsStatic) (c : Component) {it : TopLevelItem} {i : JsReference}
    (hi : it ∈ itemsOf (instanceScript c)) (hr : i ∈ syn.references (fragOccs.itemCode it)) :
    ∃ r ∈ refOccs syn st c, r.ref = i ∧ r.occ.place = .instanceScript ∧ r.binding = resolve [topSnippetFrame c, instanceFrame st c, moduleFrame c] i.name :=
  ⟨⟨i, ⟨fragOccs.itemCode it, instanceEnv st c, .instanceScript, .statement, []⟩⟩,
    ((Pkg03Scoping01.script_references (syn := syn) (st := st) (c := c) _).2.mpr ⟨it, hi, hr, rfl⟩).1, rfl, rfl, rfl⟩

/-- **source.script.export-undeclared, the binding of the name**: a name `n` in the instance script that no root snippet declares has the
    binding of the instance scope when that scope declares it, also when the module script declares the same name; otherwise it has
    the binding of the module scope; and a name that neither declares is unresolved (a global), which is no error by
    `instance_specifier_not_undefined`. With `instance_name_resolved` this is the binding of the reference in `export { n }`. -/
theorem instance_name_binding (st : JsStatic) (c : Component) {n : String} (h : (topSnippetFrame c).lookup n = none) :
    (∀ b, (instanceFrame st c).lookup n = some b → resolve [topSnippetFrame c, instanceFrame st c, moduleFrame c] n = some b) ∧
    ((instanceFrame st c).lookup n = none → ∀ b, (moduleFrame c).lookup n = some b →
      resolve [topSnippetFrame c, instanceFrame st c, moduleFrame c] n = some b) ∧
    ((instanceFrame st c).lookup n = none → (moduleFrame c).lookup n = none →
      resolve [topSnippetFrame c, instanceFrame st c, moduleFrame c] n = none) := by
  refine ⟨fun b h1 => ?_, fun h1 b h2 => ?_, fun h1 h2 => ?_⟩
  · simp only [resolve, h, h1]
  · simp only [resolve, h, h1, h2]
  · simp only [resolve, h, h1, h2]

end SvelteStatic.Pkg01SourceText07
