/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: the elements that are closed implicitly
  (sec-implicitly-closed-elements), in the abstract syntax of a component (`Build.construct`), at every
  depth: by a start tag (`closed_by_start_tag`, `no_closing_child`), only as a direct child
  (`nested_whole`), and by the end tag of another element (`closed_by_end_tag`).
-/
import SvelteSyntax.Pkg02Markup03Syntax

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_ref Tree Occurs fragmentsOf Mode)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName)
open SvelteSyntax.Pkg09ControlFlow01 (r16)

variable {X : Ext} {C : Ctx} {root : PNode} {c : Component}

/-- A list of nodes of a component: its template, or a fragment inside a node (sec-fragments-syntax). -/
def ListOf (c : Component) (l : List Node) : Prop :=
  l = c.fragment ∨ ∃ m p, Occurs c m p ∧ l ∈ fragmentsOf p

/-- What is known of a list inside a node. -/
theorem list_case {p : Node} (hp : Sourced C X root p) {l : List Node}
    (hl : l ∈ fragmentsOf p) (hx : ∃ e, .element e ∈ l) :
    ∃ w a b, Listed C X root w a b l ∧
      ((C.S[b]? = some 123 ∧ w = []) ∨ (∃ e, p = .element e ∧ l = e.children ∧
        ((w = [] ∧ e.form ≠ .regular ∧ ∃ v g, EndTagAt C.S b v g ∧ e.name = cpsToString v ∧ e.span.stop = g + 1 ∧ e.ending = .endTag) ∨
          (e.form = .regular ∧ TagAt C.S e.span.start w ∧ e.name = cpsToString w ∧ Normal w ∧
            EndAt C.S w b e.span.stop e.ending)))) := by
  obtain ⟨x, hx⟩ := hx
  rcases hp with ⟨i, j, hp⟩ | ⟨hp, -⟩
  · cases hp with
    | text => cases hl
    | comment => cases hl
    | expressionTag => cases hl
    | tag _ h => rw [h] at hl; cases hl
    | block _ _ _ _ _ _ h =>
      obtain ⟨a, b, h, h'⟩ := h l hl
      exact ⟨[], a, b, h, .inl ⟨h', rfl⟩⟩
    | @other e h1 h2 _ h =>
      cases List.mem_singleton.mp hl
      rcases h with h | ⟨a, t, w, g, h, h3, h4, h5, h6⟩
      · rw [h] at hx; cases hx
      · exact ⟨[], a, t, h, .inr ⟨e, rfl, rfl, .inl ⟨rfl, h1, w, g, h3, h4, by rw [h2]; exact h5, h6⟩⟩⟩
    | @regular e w m h1 h2 h3 h =>
      cases List.mem_singleton.mp hl
      cases h with
      | self _ _ _ h => rw [h] at hx; cases hx
      | void _ _ _ h => rw [h] at hx; cases hx
      | raw _ _ _ _ _ _ h => rw [h] at hx; cases List.mem_singleton.mp hx
      | area _ _ _ _ _ h =>
        obtain ⟨h, he⟩ := h
        obtain ⟨chs, -, h2, -⟩ := Pkg02Markup02.textareaContent_ok (C := C) h
        rw [he, h2] at hx
        obtain ⟨c, -, hc⟩ := List.mem_map.mp hx
        cases c <;> cases hc
      | @content t _ g1 _ h g2 =>
        refine ⟨w, m + 1, t, h, .inr ⟨e, rfl, rfl, .inr ⟨h1, by rw [h2]; exact h3.tag, h3.name, g1, ?_⟩⟩⟩
        rw [h2]
        generalize e.ending = en at g2 ⊢
        cases g2 with
        | endTag h => exact .endTag h
        | otherEndTag h1 h2 h3 => exact .otherEndTag h1 h2 h3
        | startTag h1 h2 => exact .startTag h1 h2
  · rw [hp] at hl; cases hl

/-- The end of a regular element that is closed implicitly. -/
theorem implicit_end (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e))
    (hr : e.form = .regular) (hi : e.ending = .implicit) : ∃ w m, StartAt C X e e.span.start w m ∧
      Tiles (m + 1) e.span.stop e.children ∧
      ((C.S[e.span.stop]? = some 60 ∧ C.S[e.span.stop + 1]? = some 47 ∧ endName C.S e.span.stop ≠ w) ∨
        ∃ q, Closed C e w q) := by
  obtain ⟨w, m, h1, h2⟩ := regular_element h ho hr
  refine ⟨w, m, h1, ?_⟩
  cases h2 with
  | self _ _ _ h => rw [hi] at h; cases h
  | void _ _ _ h => rw [hi] at h; cases h
  | raw _ _ _ _ _ _ h => rw [hi] at h; cases h
  | area _ _ _ h => rw [hi] at h; cases h
  | content _ _ ht h =>
    rw [hi] at h
    generalize hs : e.span.stop = s at h
    cases h with
    | otherEndTag a b d => exact ⟨ht, .inl ⟨a, b, d⟩⟩
    | @startTag q a b => exact ⟨ht, .inr ⟨q, hr, hi, h1.tag, by rw [hs]; exact a, b⟩⟩

/-- **html.autoclose.start-tag** (the element that is closed): an element with the name `v` that a start
    tag with the name `q` closes ends immediately in front of that start tag (`Closed`), which is listed
    for `v` in the table of sec-closed-by-start-tag, and the next node of the same list, its next
    sibling, is the element of that start tag. This holds in the template, in the content of every
    element and in the fragments of blocks. -/
theorem closed_by_start_tag (h : construct C X = some c) {l l1 l2 : List Node} (hl : ListOf c l) {e : Element}
    (he : l = l1 ++ .element e :: l2) {v q : List Nat} (hc : Closed C e v q) :
    ∃ e' l3, l2 = .element e' :: l3 ∧ e'.name = cpsToString q ∧ e'.span.start = e.span.stop := by
  obtain ⟨root, cs, H⟩ := construct_source h
  rcases hl with rfl | ⟨m, p, hp, hl⟩
  · exact root_next H hc he
  · obtain ⟨w, a, b, h1, h2⟩ := list_case (occurs_sourced H hp) hl ⟨e, by rw [he]; simp⟩
    refine next_of_closed H.good H.ok h1 ?_ hc he
    rcases h2 with ⟨h2, -⟩ | ⟨e', -, -, ⟨-, -, v, g, h2, -⟩ | ⟨-, -, -, -, h2⟩⟩
    · exact .inl h2
    · exact .inr (.inl ⟨h2.lt, h2.slash⟩)
    · generalize e'.span.stop = s at h2
      generalize e'.ending = en at h2
      cases h2 with
      | endTag h => exact .inr (.inl ⟨h.lt, h.slash⟩)
      | otherEndTag h1 h2 => exact .inr (.inl ⟨h1, h2⟩)
      | startTag _ h => exact .inr (.inr (closes_closable h))

/-- **html.autoclose.start-tag** (no closing start tag is a child): among the direct children `l` of a
    regular element `p` with the name `w`, none begins with a start tag that closes `p`, except directly
    after a child that ended in front of that same start tag, which closes the innermost element only
    (sec-implicitly-closed-elements): in `<tr><td>a<tr>`, the second `tr` closes the `td`. -/
theorem no_closing_child (h : construct C X = some c) {md : Mode} {p : Element} (ho : Occurs c md (.element p))
    (hr : p.form = .regular) {w : List Nat} (hw : TagAt C.S p.span.start w) {l1 l2 : List Node} {n : Node}
    (hl : p.children = l1 ++ n :: l2) {q : List Nat} (hn : TagAt C.S (nodeSpan n).start q) (hc : closesByStartTag w q = true) :
    ∃ l3 e v, l1 = l3 ++ [.element e] ∧ Closed C e v q ∧ e.span.stop = (nodeSpan n).start := by
  obtain ⟨root, cs, H⟩ := construct_source h
  rcases occurs_sourced H ho with ⟨i, j, hp⟩ | ⟨-, hp, -⟩
  · cases hp with
    | other h => exact absurd hr h
    | tag _ _ _ _ _ h _ => exact absurd rfl (h p)
    | block _ _ _ _ h _ _ => exact absurd rfl (h p)
    | @regular _ w' m _ hs h1 h2 =>
      rw [hs] at hw
      cases h1.tag.unique hw
      cases h2 with
      | self _ _ _ h => rw [h] at hl; simp at hl
      | void _ _ _ h => rw [h] at hl; simp at hl
      | raw a =>
        have : closable w = true := closes_closable hc
        have h3 := closable_isOwn this
        rw [isWord_plain (by decide +kernel)] at a
        have := List.all_eq_true.mp (show rawWords.all (fun p => !closable p.1) = true by decide +kernel) _ a
        simp [closes_closable hc] at this
      | area a =>
        have := closes_closable hc
        rw [a, show closable Pkg02Markup02.textarea = false by decide +kernel] at this; cases this
      | content _ _ h => exact no_closer H.good H.ok h hn hc hl
  · exact absurd rfl (hp p)

/-! ## Only direct children close an element -/

theorem kids_prefix (H : Good C.S X root) (hk : Ok root) {w : List Nat} {b : Nat} {ts2 : Forest} : ∀ {ts1 : Forest} {p a},
    Kids C.S X w p a b (ts1 ++ ts2) → (∀ c ∈ ts1 ++ ts2, Part root c) →
    ∃ q k, Kids C.S X w q k b ts2 ∧ Tiles a k (ts1.map (nodeD C)) := by
  intro ts1
  induction ts1 with
  | nil => intro p a h _; exact ⟨p, a, h, .nil⟩
  | cons c ts1 ih =>
    intro p a h hp
    have hq := hp c (by simp)
    cases h with
    | omitted _ h =>
      obtain ⟨q, k, h1, h2⟩ := ih h fun c hc => hp c (List.mem_cons_of_mem _ hc)
      refine ⟨q, k, h1, .cons ?_ h2⟩
      rw [nodeD_eq (part_complete hk hq)]; exact case_span (node_case H hq (.inr rfl) _)
    | node _ _ h =>
      obtain ⟨q, k, h1, h2⟩ := ih h fun c hc => hp c (List.mem_cons_of_mem _ hc)
      refine ⟨q, k, h1, .cons ?_ h2⟩
      rw [nodeD_eq (part_complete hk hq)]; exact case_span (node_case H hq (.inl rfl) _)

/-- **html.autoclose.direct-only**: a node inside an element is read as a whole, whatever start tags are
    inside it. Let `p` be a regular element with the name `w` and content, and let its children up to
    `k` be `l1`. If a `Node` (sec-fragments-syntax), such as an element, a block or a component, matches
    the text from `k` to `k'`, in any context, then

    - the text at `k` itself is a start tag that closes `p`, and `p` ends at `k`, or
    - the next child of `p` begins at `k`, and it ends at `k'`, or is an element that is itself closed
      by a start tag.

    So `p` never ends inside a node at the start tag of an element that is nested in it. -/
theorem nested_whole (h : construct C X = some c) {md : Mode} {p : Element} (ho : Occurs c md (.element p))
    (hr : p.form = .regular) (hc : p.ending ≠ .selfClosing ∧ p.ending ≠ .void)
    (hn : p.name ≠ "script" ∧ p.name ≠ "style" ∧ p.name ≠ "textarea") :
    ∃ w m, StartAt C X p p.span.start w m ∧ ∀ l1 l2 k, p.children = l1 ++ l2 → Tiles (m + 1) k l1 →
      ∀ Γ k' Γ' ts, MatchT grammar C.S X (.ref NT.Node) k Γ (some (k', Γ', ts)) →
        (l2 = [] ∧ ∃ q, TagAt C.S k q ∧ closesByStartTag w q = true ∧ p.span.stop = k) ∨
        ∃ n l3, l2 = n :: l3 ∧ (nodeSpan n).start = k ∧
          ((nodeSpan n).stop = k' ∨ ∃ e v q, n = .element e ∧ Closed C e v q) := by
  obtain ⟨root, cs, H⟩ := construct_source h
  rcases occurs_sourced H ho with ⟨i, j, hp⟩ | ⟨-, hp, -⟩
  · cases hp with
    | other h => exact absurd hr h
    | tag _ _ _ _ _ h _ => exact absurd rfl (h p)
    | block _ _ _ _ h _ _ => exact absurd rfl (h p)
    | @regular _ w m _ hs h1 h2 =>
      have hname := h1.name
      refine ⟨w, m, by rw [hs]; exact h1, ?_⟩
      cases h2 with
      | self _ _ h => exact absurd h hc.1
      | void _ _ h => exact absurd h hc.2
      | raw a =>
        rw [← isRaw_name, ← hname] at a
        simp only [Bool.or_eq_true, beq_iff_eq] at a
        rcases a with a | a
        · exact absurd a hn.1
        · exact absurd a hn.2.1
      | area a => rw [a] at hname; exact absurd hname hn.2.2
      | @content t _ _ _ a b =>
        intro l1 l2 k hl ht Γ k' Γ' us hm
        obtain ⟨ts, a1, a2, a3⟩ := a
        rw [a3] at hl
        obtain ⟨ts1, ts2, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hl
        obtain ⟨q, k0, h3, h4⟩ := kids_prefix H.good H.ok a1 a2
        have hk : k0 = k := h4.unique ht
        subst hk
        cases h3 with
        | nil h3 =>
          refine .inl ⟨rfl, ?_⟩
          have hno : ∀ q, TagAt C.S t q → ∃ q, TagAt C.S t q ∧ closesByStartTag w q = true ∧ p.span.stop = t := by
            intro q x
            rw [hs]
            generalize p.ending = en at b
            cases b with
            | endTag b => exact absurd b.slash x.second
            | otherEndTag _ b => exact absurd b x.second
            | startTag b1 b2 => exact ⟨_, b1, b2, rfl⟩
          rcases h3 with h3 | ⟨q, x⟩ | h3
          · unfold Open at h3
            simp only [Classical.not_forall] at h3
            obtain ⟨q, x, -⟩ := h3
            exact hno q x
          · exact hno q x
          · cases (h3 Γ).det hm
        | @omitted _ _ k1 _ us ts _ _ =>
          have hq := a2 (.node NT.RegularElementOmittedEnd k0 k1 us) (by simp)
          have hok := part_complete H.ok hq
          obtain ⟨e, v, m, c', he, g1, g2, g3, -, -, -, g4, g5, g6, -⟩ := (match (H.good _ hq).1 with
            | .node hm _ => omitted_case (C := C) hm hok hq)
          refine .inr ⟨_, _, rfl, ?_, .inr ⟨e, v, c', by rw [nodeD_eq hok, he], g1, g4, by rw [g2]; exact g3.tag, by rw [g2]; exact g5, g6⟩⟩
          rw [nodeD_eq hok, he]; show e.span.start = k0; rw [g2]
        | @node _ _ k1 _ us ts _ _ _ =>
          have hq := a2 (.node NT.Node k0 k1 us) (by simp)
          have hok := part_complete H.ok hq
          have hsp := case_span (node_case H.good hq (.inl rfl) hok)
          refine .inr ⟨_, _, rfl, by rw [nodeD_eq hok, hsp], .inl ?_⟩
          rw [nodeD_eq hok, hsp]
          obtain ⟨e, Δ, Δ', hb, hx⟩ := (H.good _ hq).2.1
          have h6 := ref_env (by decide) (MatchT.ref hb hx) Γ
          have h7 := congrArg (Option.map (·.1)) (h6.det hm)
          simpa using h7
  · exact absurd rfl (hp p)

/-! ## Elements that are closed by an end tag -/

/-- **The end tag at `t` closes an open element around `e`** (html.autoclose.end-tag): `e` is the last
    child of an element `p`, and the end tag at `t` is that of `p`, or `p` is a regular element whose
    name is not that of the end tag, which ends at `t` too, and the same holds for `p`. -/
inductive ClosedAround (C : Ctx) (c : Component) (t : Nat) : Element → Prop
  | own {m p l e w g} : Occurs c m (.element p) → p.children = l ++ [.element e] → p.ending = .endTag →
      p.name = cpsToString w → EndTagAt C.S t w g → p.span.stop = g + 1 → ClosedAround C c t e
  | outer {m p l e w} : Occurs c m (.element p) → p.children = l ++ [.element e] → p.form = .regular →
      p.ending = .implicit → p.span.stop = t → TagAt C.S p.span.start w → endName C.S t ≠ w →
      ClosedAround C c t p → ClosedAround C c t e

/-- **html.autoclose.end-tag**: a regular element that ends in front of an end tag, without including it,
    has another name than that end tag, and is the last child of its parent; the end tag then applies to
    the parent, and so on, up to an element with exactly the name of the end tag, whose end tag it is
    (`ClosedAround`). Neither a block nor the root of the component comes in between. -/
theorem closed_by_end_tag (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e))
    (hr : e.form = .regular) (hi : e.ending = .implicit) (h1 : C.S[e.span.stop]? = some 60)
    (h2 : C.S[e.span.stop + 1]? = some 47) :
    (∃ w, TagAt C.S e.span.start w ∧ endName C.S e.span.stop ≠ w) ∧ ClosedAround C c e.span.stop e := by
  have names : ∀ {md} {e : Element}, Occurs c md (.element e) → e.form = .regular → e.ending = .implicit →
      C.S[e.span.stop + 1]? = some 47 → ∃ w, TagAt C.S e.span.start w ∧ endName C.S e.span.stop ≠ w := by
    intro md e ho hr hi h2
    obtain ⟨w, m, h3, -, ⟨-, -, h4⟩ | ⟨q, h4⟩⟩ := implicit_end h ho hr hi
    · exact ⟨w, h3.tag, h4⟩
    · exact absurd h2 h4.next.second
  refine ⟨names ho hr hi h2, ?_⟩
  obtain ⟨root, cs, H⟩ := construct_source h
  generalize hn : Node.element e = n at ho
  induction ho generalizing e with
  | template hm => subst hn; exact (root_noEnd H hm h1 h2).elim
  | @options e' hm =>
    cases hn
    exfalso
    have := H.options _ hm
    obtain ⟨t, ht, he⟩ := List.mem_map.mp this
    obtain ⟨ht, hl⟩ := List.mem_filter.mp ht
    have : Node.element e' ∈ c.fragment := by
      rw [H.fragment]
      refine List.mem_filter.mpr ⟨this, ?_⟩
      simp only [isOptions, hr]
      rfl
    exact root_noEnd H this h1 h2
  | @inside m p l n hp hl hnl ih =>
    subst hn
    obtain ⟨w, a, b, h3, h4⟩ := list_case (occurs_sourced H hp) hl ⟨e, hnl⟩
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hnl
    obtain ⟨rfl, rfl⟩ := last_of_closed H.good H.ok h3 (n := .element e) h1 h2 rfl
    simp only [nodeSpan] at h4
    rcases h4 with ⟨h4, -⟩ | ⟨p', rfl, hch, ⟨-, -, v, g, h5, h6, h7, h8⟩ | ⟨h5, h6, h7, -, h8⟩⟩
    · rw [h1] at h4; cases h4
    · exact .own hp hch.symm h8 h6 h5 h7
    · generalize hj : p'.span.stop = j at h8
      generalize hen : p'.ending = en at h8
      cases h8 with
      | endTag h8 => exact .own hp hch.symm hen h7 h8 hj
      | startTag h8 => exact absurd h2 h8.second
      | otherEndTag _ _ h8 =>
        refine .outer hp hch.symm h5 hen hj h6 h8 ?_
        have := ih h5 hen (by rw [hj]; exact h1) (by rw [hj]; exact h2) rfl
        rw [hj] at this; exact this

end SvelteSyntax.Pkg02Markup03
