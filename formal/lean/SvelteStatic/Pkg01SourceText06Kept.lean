/-
  Annex D.3 (SvelteStatic), package 01-source-text-06: a `style` element inside another node is kept in the
  template (source.structure.nested-style).

  `nested_style_element` (Pkg01SourceText06Nested.lean) says what an element is that begins with `<style`.
  `nested_style_kept` says that there is one: wherever the content of a node has a start tag `<style` where
  a child begins (after the start tag of the element around it, or after another child), the next child is
  that element. A construction that leaves such an element out, or moves it to the styles of the component,
  does not have this property.
-/
import SvelteStatic.Pkg01SourceText06Nested

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (Occurs fragmentsOf modeIn)
open SvelteSyntax.Pkg02Markup03 (TagAt StartAt NodeCase Listed Kids Good Ending RegCase Normal kids_split kids_case
  case_span nodeD closer_clash comment_start expression_start text_start construct_source occurs_sourced)
open SvelteSyntax.Pkg02Markup04 (Unicode Props)

variable {C : Build.Ctx} {X : Ext} {P : Props} {c : Component} {root : PNode}

/-- The node that begins at `<style` is an element. -/
theorem case_style {i j : Nat} {n : Node} (h : NodeCase C X root i j n) (x : TagAt C.S i (stringToCps "style")) :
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
    and `<style` begins there too, the next node of the list begins there. -/
theorem listed_style (H : Good C.S X root) (hk : Ok root) {w : List Nat} {a b p : Nat} {l1 l2 : List Node}
    (h : Listed C X root w a b (l1 ++ l2)) (hb : ¬ TagAt C.S b (stringToCps "style"))
    (hp : (l1 = [] ∧ p = a) ∨ ∃ l n, l1 = l ++ [n] ∧ p = (Pkg02Markup03.nodeSpan n).stop)
    (x : TagAt C.S p (stringToCps "style")) : ∃ e l3, l2 = .element e :: l3 ∧ e.span.start = p := by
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
    obtain ⟨e, h8, h9⟩ := case_style hc x
    exact ⟨e, ts2.map (nodeD C), by rw [List.map_cons, h8], h9⟩

/-- `p` is where the content of the regular element `n` begins: right after the `>` of its start tag. Its
    name is not that of a void element, `script`, `style` or `textarea`. -/
def ContentStart (C : Build.Ctx) (X : Ext) (n : Node) (p : Nat) : Prop :=
  ∃ e w m, n = .element e ∧ e.form = .regular ∧ StartAt C X e e.span.start w m ∧ Normal w ∧
    C.S[m]? = some 62 ∧ p = m + 1

theorem startAt_unique {e : Element} {i : Nat} {w w' : List Nat} {m m' : Nat} (h : StartAt C X e i w m)
    (h' : StartAt C X e i w' m') : w = w' ∧ m = m' := by
  cases h.tag.unique h'.tag
  obtain ⟨_, _, h1, _⟩ := h.start
  obtain ⟨_, _, h2, _⟩ := h'.start
  have := (h1 []).det (h2 [])
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨rfl, this.1⟩

theorem no_style_end {b : Nat} (h : C.S[b + 1]? = some 47) : ¬ TagAt C.S b (stringToCps "style") :=
  fun x => x.second h

/-- **source.structure.nested-style, nothing is left out**: let `n` be a node of a component at any depth,
    other than a `textarea`, `script` or `style` element, and `l1 ++ l2` the nodes of one of its fragments.
    If `<style` begins where `l1` ends (`p`; for an empty `l1`, where the content of the element `n`
    begins), then `l2` begins with the regular element `style` of that start tag. -/
theorem nested_style_kept (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    (h : construct C X = some c) {md : Pkg02Markup02.Mode} {n : Node} (ho : Occurs c md n)
    (hm : modeIn n = .fragment) {l1 l2 : List Node} (hl : l1 ++ l2 ∈ fragmentsOf n) {p : Nat}
    (hp : (l1 = [] ∧ ContentStart C X n p) ∨ ∃ l k, l1 = l ++ [k] ∧ p = (Pkg02Markup03.nodeSpan k).stop)
    (x : TagAt C.S p (stringToCps "style")) :
    ∃ e l3, l2 = .element e :: l3 ∧ e.span.start = p ∧ e.form = .regular ∧ e.name = "style" := by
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
        refine listed_style H.good H.ok h1 (fun x => by rw [x.lt] at h2; cases h2) ?_ x
        rcases hp with ⟨_, e, _, _, h, _⟩ | h
        · exact absurd h (he e)
        · exact .inr h
      | @other e hr hs _ hf =>
        have hl := List.mem_singleton.mp hl
        have hn : ¬ ContentStart C X (.element e) p := by
          rintro ⟨e', _, _, h, h', _⟩; cases h; exact hr h'
        rcases hf with hf | ⟨a, t, w, g, h1, h2, -⟩
        · exact (some_child (hl.trans hf) hn).elim
        · refine listed_style H.good H.ok (hl ▸ h1) (no_style_end h2.slash) ?_ x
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
          refine listed_style H.good H.ok (hl ▸ h5) (fun y => ?_) ?_ x
          · cases h6 with
            | endTag h => exact y.second h.slash
            | otherEndTag _ h => exact y.second h
            | startTag h7 h8 =>
              have := closer_clash h8 h7 (v := [115, 116, 121, 108, 101]) (by simp)
              have hy : litAt C.S false (60 :: [115, 116, 121, 108, 101]) _ = true :=
                Pkg09ControlFlow01.litAt_cons.mpr ⟨y.lt, y.name⟩
              rw [this] at hy; cases hy
          · rcases hp with ⟨h, h'⟩ | h
            · exact .inl ⟨h, (start h').2.2⟩
            · exact .inr h
    · rw [hc] at hl; cases hl
  obtain ⟨e, l3, rfl, rfl⟩ := key
  obtain ⟨h1, h2, -⟩ := nested_style_element hX hU hP h (.inside ho hl (by simp)) x
  exact ⟨e, l3, rfl, rfl, h1, h2⟩

end SvelteStatic.Pkg01SourceText06
