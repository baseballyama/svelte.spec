/-
  Annex D.3 (SvelteStatic), package 01-source-text-06: `style` elements that are not at the top level
  (source.structure.nested-style), from the source text to the check.

  `Build.construct` (SvelteSyntax) gives the abstract syntax of a source text. A `style` element inside
  another node is a regular element of the template with one text node (`nested_style_element`); the styles
  of the component are the `StyleElement` items of the root (`styles_items`), outside every top-level node
  (`styles_outside`); and the check counts these alone (`nested_style_accepted`, `nested_style_no_count`
  in Pkg01SourceText06Reqs.lean).
-/
import SvelteStatic.Pkg01SourceText06Reqs
import SvelteSyntax.Pkg02Markup04

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (Occurs ref_some)
open SvelteSyntax.Pkg02Markup03 (TagAt Source Items construct_source case_span item_case fragment_split
  StartAt raw_text_element nodeD Matched matched_tree part_ok ref_vis items_of root_nodes
  itemLabels Part)
open SvelteSyntax.Pkg09ControlFlow01 (r6)
open SvelteSyntax.Pkg02Markup04 (Unicode Props IsComponentName kSvelte Tails)

variable {C : Build.Ctx} {X : Ext} {P : Props} {c : Component}

/-- `style` is no component name (sec-element-classification). -/
theorem style_not_component (hP : P.Ok) : ¬ IsComponentName P (stringToCps "style") := by
  have hw : stringToCps "style" = [115, 116, 121, 108, 101] := by decide
  rw [hw]
  intro h
  generalize hl : [115, 116, 121, 108, 101] = l at h
  cases h with
  | @capitalized a cs h1 h2 =>
    cases hl
    exact absurd ((hP.upper _ h1).2 (by decide)) (by decide)
  | @dotted a cs rest h1 h2 h3 h4 =>
    cases h4 with
    | nil => exact h3 rfl
    | cons =>
      have : (46 : Nat) ∈ [115, 116, 121, 108, 101] := by rw [hl]; simp
      exact absurd this (by decide)

/-- **source.structure.nested-style, the tree**: wherever an element of the template begins with a start
    tag `<style`, at any depth (inside an element, `<svelte:head>` or a block), it is a regular element
    named `style`, and, unless it is self-closing, its only child is a text node with the source text
    between its tags. It is an element of the template, as `md` and `Occurs` say. -/
theorem nested_style_element (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    (h : construct C X = some c) {md : Pkg02Markup02.Mode} {e : Element} (ho : Occurs c md (.element e))
    (x : TagAt C.S e.span.start (stringToCps "style")) :
    e.form = .regular ∧ e.name = "style" ∧ (e.ending ≠ .selfClosing → ∃ a b,
      e.children = [.text { raw := C.str a b, data := C.str a b, span := ⟨a, b⟩ }] ∧
      litAt C.S false (stringToCps "</style>") b = true ∧
      (∀ k, a ≤ k → k < b → litAt C.S false (stringToCps "</style>") k = false)) := by
  have hf := Pkg02Markup04.regular hX hU hP h ho x (style_not_component hP) (by decide)
  have hn : e.name = "style" := by
    obtain ⟨w, m, h1, _⟩ := Pkg02Markup03.regular_element h ho hf
    cases x.unique h1.tag
    rw [h1.name]; decide
  refine ⟨hf, hn, fun hc => ?_⟩
  obtain ⟨m, t, _, _, _, h1, h2, h3, _⟩ := raw_text_element h ho hf (.inr rfl) hn hc
  exact ⟨m + 1, t, h3, h1, h2⟩

/-- The styles of a component are, in order, the `StyleElement` items of the root of the parse tree
    (sec-component-syntax): for each style there is an item at its span. -/
theorem styles_items (h : construct C X = some c) : ∃ root cs, Source C X c root cs ∧
    ∀ s ∈ c.styles, ∃ us, PNode.node NT.StyleElement s.span.start s.span.stop us ∈ cs := by
  obtain ⟨ts, hts, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Γ, hI⟩ := forestOf_some (len := C.S.size) hts
  have hm := interp_sound hI
  obtain ⟨us, rfl⟩ := ref_some goal_visible hm
  have ht := matched_tree hm _ (List.mem_singleton.mpr rfl)
  unfold build at hb
  simp only at hb
  split at hb
  · rename_i hk
    refine ⟨.node goal 0 C.S.size us, us, ⟨?_, hk, fun t ht => .child .root ht, ?_, ?_, ?_⟩, ?_⟩
    · exact fun t hp => part_ok ht (by simp [PNode.label, Pkg02Markup03.tails]; decide) hp
    · obtain ⟨-, _, ks, he, hm⟩ := ref_vis (show grammar.rules[goal]? = some rule6 from r6) goal_visible hm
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
    · intro s hs
      rw [← Option.some.inj hb, component] at hs
      simp only [List.mem_filterMap] at hs
      obtain ⟨⟨t, hmem, _⟩, _, hs⟩ := hs
      split at hs
      · rename_i hl
        cases hs
        cases t with
        | ext => cases hl
        | node n i j vs =>
          have : n = NT.StyleElement := by simpa [PNode.label] using hl
          subst this
          exact ⟨vs, by simpa [style] using hmem⟩
      · cases hs
  · cases hb

theorem items_node {a b : Nat} {cs : Forest} (h : Items a b cs) : ∀ t ∈ cs, ∃ n i j us, t = PNode.node n i j us := by
  induction h with
  | nil => intro t ht; cases ht
  | cons _ _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨_, _, _, _, rfl⟩
    · exact ih t ht

/-- The items of a component do not overlap (sec-component-syntax). -/
theorem items_apart {cs : List PNode} (hle : ∀ t ∈ cs, t.start ≤ t.stop) : ∀ {a b : Nat}, Items a b cs →
    (∀ t ∈ cs, a ≤ t.start) ∧ ∀ t ∈ cs, ∀ t' ∈ cs, t = t' ∨ t.stop ≤ t'.start ∨ t'.stop ≤ t.start := by
  induction cs with
  | nil => intro a b _; simp
  | cons c cs ih =>
    intro a b h
    cases h with
    | @cons n _ k _ us _ _ h =>
      obtain ⟨h1, h2⟩ := ih (fun t ht => hle t (List.mem_cons_of_mem _ ht)) h
      have h0 : a ≤ k := hle _ List.mem_cons_self
      refine ⟨fun t ht => ?_, fun t ht t' ht' => ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact Nat.le_refl a
        · exact Nat.le_trans h0 (h1 t ht)
      · rcases List.mem_cons.mp ht with rfl | ht <;> rcases List.mem_cons.mp ht' with rfl | ht'
        · exact .inl rfl
        · exact .inr (.inl (h1 t' ht'))
        · exact .inr (.inr (h1 t ht))
        · exact h2 t ht t' ht'

/-- **source.structure.nested-style, the style sheets**: every top-level node of the template (with
    everything inside it) lies before or after each style of the component. So no `style` element inside a
    node is one of the styles of the component. -/
theorem styles_outside (hX : ExtSound External.mayBeEmpty C.S X) (h : construct C X = some c) {s : Style} (hs : s ∈ c.styles) {n : Node}
    (hn : n ∈ c.fragment) : (nodeSpan n).stop ≤ s.span.start ∨ s.span.stop ≤ (nodeSpan n).start := by
  obtain ⟨root, cs, H, hst⟩ := styles_items h
  obtain ⟨us, hs⟩ := hst s hs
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
  rcases (items_apart hle H.items).2 _ hs t htm with h | h | h
  · rw [← h] at ht; exact absurd ht (by simp [PNode.label]; decide)
  · right; rw [hsp]; exact h
  · left; rw [hsp]; exact h

/-- **source.structure.nested-style, the limit, from the source text**: whatever `style` elements the
    nodes of the template contain, the check reports `style_duplicate` exactly when the root has two
    top-level `style` elements. -/
theorem nested_style_accepted (u : Unified.UInput) (js : Pkg02Markup05.JsFacts) (h : c.styles.length ≤ 1) :
    ∀ d ∈ Pkg02Markup05.checkIgnores u js c, d.code ≠ .ext .style_duplicate := fun d hd he =>
  absurd ((style_duplicate_count u js c).mp ⟨d, hd, he⟩) (Nat.not_lt.mpr h)

end SvelteStatic.Pkg01SourceText06
