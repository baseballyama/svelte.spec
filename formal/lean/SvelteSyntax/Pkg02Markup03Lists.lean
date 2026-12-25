/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: the nodes of a component and their neighbours
  (sec-implicitly-closed-elements): what `Build.construct` gives comes from the parse tree
  (`construct_source`, `occurs_sourced`), an element that is closed by a start tag is followed in its
  list by the element of that start tag (`next_of_closed`), and one that is closed by the end tag of
  another element is the last of its list (`last_of_closed`).
-/
import SvelteSyntax.Pkg02Markup03Nodes

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_ref inv_seq inv_choice inv_not inv_seq_some lit_some lit1_some ref_some
  Tree Occurs fragmentsOf litAt_get)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName)
open SvelteSyntax.Pkg09ControlFlow01 (r6 r9 r13 r16 r18 r19)

variable {X : Ext} {C : Ctx} {root : PNode}

/-! ## Names that begin with other text -/

/-- Two texts differ at some place. -/
def clash (a b : List Nat) : Bool := (List.range (min a.length b.length)).any fun k => a[k]? != b[k]?

theorem clash_sound {S : Array Nat} {a b : List Nat} {i : Nat} (h : clash a b = true) (ha : litAt S false a i = true) :
    litAt S false b i = false := by
  cases hb : litAt S false b i with
  | false => rfl
  | true =>
    obtain ⟨k, hk, hne⟩ := List.any_eq_true.mp h
    have hk := List.mem_range.mp hk
    rw [← litAt_get.mp ha k (by omega), ← litAt_get.mp hb k (by omega)] at hne
    simp at hne

/-- No start tag that closes an element begins like `<!--`, `<script`, `<style` or `<svelte:options`. -/
theorem closers_check : (closingTable.all fun r => r.2.all fun c =>
    [[33, 45, 45], [115, 99, 114, 105, 112, 116], [115, 116, 121, 108, 101],
      [115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]].all fun v => clash (stringToCps c) v) = true := by
  decide +kernel

theorem closer_mem {p c : List Nat} (h : closesByStartTag p c = true) : ∃ r ∈ closingTable, ∃ s ∈ r.2, c = stringToCps s := by
  unfold closesByStartTag closers at h
  rw [List.contains_iff_mem, List.mem_flatMap] at h
  obtain ⟨r, hr, h⟩ := h
  split at h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h; exact ⟨r, hr, s, hs, rfl⟩
  · cases h

theorem closer_clash {S : Array Nat} {p c v : List Nat} {t : Nat} (h : closesByStartTag p c = true) (x : TagAt S t c)
    (hv : v ∈ [[33, 45, 45], [115, 99, 114, 105, 112, 116], [115, 116, 121, 108, 101],
      [115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]]) : litAt S false (60 :: v) t = false := by
  obtain ⟨r, hr, s, hs, rfl⟩ := closer_mem h
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp closers_check r hr) s hs) v hv
  have := clash_sound this x.name
  cases hh : litAt S false (60 :: v) t with
  | false => rfl
  | true => rw [(Pkg09ControlFlow01.litAt_cons.mp hh).2] at this; cases this

theorem TagAt.second {S : Array Nat} {t : Nat} {w : List Nat} (x : TagAt S t w) : S[t + 1]? ≠ some 47 := by
  intro h
  have hl := List.length_pos_iff.mpr x.ne
  have := litAt_get.mp x.name 0 hl
  rw [Nat.add_zero, h, List.getElem?_eq_getElem hl] at this
  have h2 := x.chars _ (List.getElem_mem hl)
  rw [← Option.some.inj this] at h2; cases h2

/-! ## The first code points of a node -/

theorem comment_start {i j us} (hm : Matched C.S X NT.Comment i j us) : litAt C.S false [60, 33, 45, 45] i = true := by
  obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
  rw [show grammar.rules[NT.Comment]? = some rule18 from r18] at hb; cases hb
  obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some hx
  exact (lit_some h1).1

theorem expression_start {i j us} (hm : Matched C.S X NT.ExpressionTag i j us) : C.S[i]? = some 123 := by
  obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
  rw [show grammar.rules[NT.ExpressionTag]? = some rule19 from r19] at hb; cases hb
  obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some hx
  exact (lit1_some h1).1

theorem text_start {i j us} (hm : Matched C.S X NT.Text i j us) : C.S[i]? ≠ some 60 ∧ C.S[i]? ≠ some 123 := by
  obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
  rw [show grammar.rules[NT.Text]? = some rule17 from Pkg09ControlFlow01.r17] at hb; cases hb
  obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some (Pkg02Markup02.inv_plus hx)
  obtain ⟨-, -, c, hc, hn⟩ := Pkg02Markup02.cls_some h1
  rw [hc]
  constructor <;> rintro ⟨⟩ <;> revert hn <;> decide

theorem case_span {i j : Nat} {n : Node} (h : NodeCase C X root i j n) : nodeSpan n = ⟨i, j⟩ := by
  cases h with
  | text | comment | expressionTag => rfl
  | regular _ h => exact h
  | other _ h => exact h
  | tag h => exact h
  | block h => exact h

/-- No node begins at `</`. -/
theorem case_noEnd {i j : Nat} {n : Node} (h : NodeCase C X root i j n) : ¬ (C.S[i]? = some 60 ∧ C.S[i + 1]? = some 47) := by
  rintro ⟨h1, h2⟩
  cases h with
  | text h => exact (text_start h).1 h1
  | comment h =>
    have := (Pkg09ControlFlow01.litAt_cons.mp (Pkg09ControlFlow01.litAt_cons.mp (comment_start h)).2).1
    rw [h2] at this; cases this
  | expressionTag h => rw [expression_start h] at h1; cases h1
  | regular _ _ h => exact h.tag.second h2
  | other _ _ h =>
    rcases h with ⟨-, w, x, -⟩ | h
    · exact x.second h2
    · have := (Pkg09ControlFlow01.litAt_cons.mp (Pkg09ControlFlow01.litAt_cons.mp h).2).1
      rw [h2] at this; cases this
  | tag _ _ h => rw [h] at h1; cases h1
  | block _ h => rw [h] at h1; cases h1

/-- The node that begins at a start tag that closes an element is the element of that start tag. -/
theorem case_closer {i j : Nat} {n : Node} (h : NodeCase C X root i j n) {p c : List Nat} (hc : closesByStartTag p c = true)
    (x : TagAt C.S i c) : ∃ e, n = .element e ∧ e.name = cpsToString c ∧ e.form ≠ .options ∧ e.span.start = i := by
  cases h with
  | text h => exact absurd x.lt (text_start h).1
  | comment h => have := comment_start h; rw [closer_clash hc x (by simp)] at this; cases this
  | expressionTag h => have := expression_start h; rw [x.lt] at this; cases this
  | @regular e w m h1 h2 h3 h4 =>
    exact ⟨e, rfl, by rw [h3.name, h3.tag.unique x], by rw [h1]; simp, by rw [h2]⟩
  | @other e h1 h2 h3 =>
    rcases h3 with ⟨h3, w, y, h4⟩ | h
    · exact ⟨e, rfl, by rw [h4, y.unique x], h3, by rw [h2]⟩
    · rw [closer_clash hc x (by simp)] at h; cases h
  | tag _ _ h => rw [x.lt] at h; cases h
  | block _ h => rw [x.lt] at h; cases h

/-! ## Neighbours in a list -/

/-- The rest of the content of an element from one of its items on. -/
theorem kids_split {S : Array Nat} {w : List Nat} {b : Nat} {ts2 : Forest} : ∀ {ts1 : Forest} {p a}, Kids S X w p a b (ts1 ++ ts2) →
    ∃ q k, Kids S X w q k b ts2 ∧ (ts1 = [] → q = p ∧ k = a) ∧
      ∀ t ts, ts1 = ts ++ [t] → k = t.stop ∧ (q = true → t.label = .nt NT.RegularElementOmittedEnd) := by
  intro ts1
  induction ts1 with
  | nil => intro p a h; exact ⟨p, a, h, fun _ => ⟨rfl, rfl⟩, by simp⟩
  | cons c ts1 ih =>
    intro p a h
    have last : ∀ {q k}, (ts1 = [] → q = decide (c.label = .nt NT.RegularElementOmittedEnd) ∧ k = c.stop) →
        (∀ t ts, ts1 = ts ++ [t] → k = t.stop ∧ (q = true → t.label = .nt NT.RegularElementOmittedEnd)) →
        ∀ t ts, c :: ts1 = ts ++ [t] → k = t.stop ∧ (q = true → t.label = .nt NT.RegularElementOmittedEnd) := by
      intro q k h1 h2 t ts he
      cases ts with
      | nil =>
        cases he
        obtain ⟨rfl, rfl⟩ := h1 rfl
        exact ⟨rfl, by simp⟩
      | cons d ts => cases he; exact h2 t ts rfl
    cases h with
    | omitted _ h =>
      obtain ⟨q, k, h1, h2, h3⟩ := ih h
      refine ⟨q, k, h1, by simp, last (fun h => ?_) h3⟩
      obtain ⟨rfl, rfl⟩ := h2 h; exact ⟨by simp [PNode.label], rfl⟩
    | node _ _ h =>
      obtain ⟨q, k, h1, h2, h3⟩ := ih h
      refine ⟨q, k, h1, by simp, last (fun h => ?_) h3⟩
      obtain ⟨rfl, rfl⟩ := h2 h; exact ⟨by simp [PNode.label]; decide, rfl⟩

/-- What follows the content of an element with the name `w`, or a fragment (`w` empty): `{`, an end tag,
    or a start tag that closes the element. -/
def Follow (S : Array Nat) (w : List Nat) (b : Nat) : Prop :=
  S[b]? = some 123 ∨ (S[b]? = some 60 ∧ S[b + 1]? = some 47) ∨ closable w = true

/-- A regular element that ends in front of a start tag that closes it (sec-closed-by-start-tag). -/
structure Closed (C : Ctx) (e : Element) (v c : List Nat) : Prop where
  regular : e.form = .regular
  implicit : e.ending = .implicit
  tag : TagAt C.S e.span.start v
  next : TagAt C.S e.span.stop c
  closes : closesByStartTag v c = true

theorem case_closed {i j : Nat} {e : Element} (h : NodeCase C X root i j (.element e)) {v c} (hc : Closed C e v c) :
    e.span = ⟨i, j⟩ ∧ Omits C.S X i := by
  cases h with
  | other h => exact absurd hc.regular h
  | regular h1 h2 h3 h4 =>
    refine ⟨h2, ?_⟩
    have hi := hc.implicit
    cases h4 with
    | self _ _ h => rw [hi] at h; cases h
    | void _ _ h => rw [hi] at h; cases h
    | raw _ _ _ _ _ h => rw [hi] at h; cases h
    | area _ _ _ _ h => rw [hi] at h; cases h
    | content _ _ _ h =>
      rw [hi] at h
      cases h with
      | otherEndTag _ h =>
        have := hc.next.second
        rw [h2] at this
        exact absurd h this
      | startTag _ _ h => exact h
  | tag _ _ _ _ _ h _ => exact absurd rfl (h e)
  | block _ _ _ _ h _ _ => exact absurd rfl (h e)

/-- **An element that is closed by a start tag is followed by the element of that start tag**
    (html.autoclose.start-tag), in the content of an element and in the fragment of a block. -/
theorem next_of_closed (H : Good C.S X root) (hk : Ok root) {w : List Nat} {a b : Nat} {l : List Node}
    (h : Listed C X root w a b l) (hf : Follow C.S w b) {e : Element} {v c : List Nat} (hc : Closed C e v c)
    {l1 l2 : List Node} (hl : l = l1 ++ .element e :: l2) :
    ∃ e' l3, l2 = .element e' :: l3 ∧ e'.name = cpsToString c ∧ e'.span.start = e.span.stop := by
  obtain ⟨ts, h1, h2, rfl⟩ := h
  obtain ⟨ts1, ts2, rfl, -, hl'⟩ := List.map_eq_append_iff.mp hl
  obtain ⟨t, ts2, rfl, ht, rfl⟩ := List.map_eq_cons_iff.mp hl'
  obtain ⟨i, j, rfl, rfl, hcase⟩ := kids_case H hk h1 h2 t (by simp)
  rw [ht] at hcase
  obtain ⟨hs, ho⟩ := case_closed hcase hc
  obtain ⟨q, k, h3, -, -⟩ := kids_split h1
  have h4 := kids_split (ts1 := ts1 ++ [t]) (ts2 := ts2) (by simpa using h1)
  obtain ⟨q', k', h4, -, h5⟩ := h4
  obtain ⟨rfl, h5⟩ := h5 t ts1 rfl
  have hn := hc.next
  rw [hs] at hn
  cases ts2 with
  | nil =>
    exfalso
    cases h4 with
    | nil hst =>
    -- the content ends at the start tag
    rcases hf with hf | hf | hf
    · rw [hn.lt] at hf; cases hf
    · exact hn.second hf.2
    · cases h3 with
      | omitted _ h => cases h
      | node _ h _ => exact ho [] (h hf [])
  | cons t' ts3 =>
    obtain ⟨i', j', h6, rfl, hcase'⟩ := kids_case H hk h1 h2 t' (by simp)
    have h7 : t'.start = t.stop := by cases h4 <;> rfl
    rw [← h6, h7] at hcase'
    obtain ⟨e', h8, h9, -, h10⟩ := case_closer hcase' hc.closes hn
    exact ⟨e', ts3.map (nodeD C), by rw [List.map_cons, h8], h9, by rw [h10, hs]⟩

/-- **No child of an element is a start tag that closes the element** (html.autoclose.start-tag), except
    directly after a child that this start tag closed. -/
theorem no_closer (H : Good C.S X root) (hk : Ok root) {w : List Nat} {a b : Nat} {l : List Node}
    (h : Listed C X root w a b l) {n : Node} {c : List Nat} (hn : TagAt C.S (nodeSpan n).start c) (hc : closesByStartTag w c = true)
    {l1 l2 : List Node} (hl : l = l1 ++ n :: l2) :
    ∃ l3 e v, l1 = l3 ++ [.element e] ∧ Closed C e v c ∧ e.span.stop = (nodeSpan n).start := by
  obtain ⟨ts, h1, h2, rfl⟩ := h
  obtain ⟨ts1, ts2, rfl, rfl, hl'⟩ := List.map_eq_append_iff.mp hl
  obtain ⟨t, ts2, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hl'
  obtain ⟨i, j, h3, -, hcase⟩ := kids_case H hk h1 h2 t (by simp)
  rw [case_span hcase, ← h3] at hn ⊢
  simp only at hn ⊢
  obtain ⟨q, k, h4, h5, h6⟩ := kids_split h1
  have hq : q = true ∧ k = t.start := by
    cases q with
    | true => cases h4 <;> exact ⟨rfl, rfl⟩
    | false =>
      exfalso
      have : Open C.S w t.start := by cases h4 with
        | omitted h => exact h rfl
        | node h => exact h rfl
      rw [this c hn] at hc; cases hc
  obtain ⟨rfl, rfl⟩ := hq
  rcases List.eq_nil_or_concat ts1 with rfl | ⟨ts3, u, rfl⟩
  · have := (h5 rfl).1; cases this
  · obtain ⟨h7, h8⟩ := h6 u ts3 (by simp)
    have h8 := h8 rfl
    have hu := h2 u (by simp)
    cases u with
    | ext => cases h8
    | node n' i' j' us =>
      have : n' = NT.RegularElementOmittedEnd := by simpa [PNode.label] using h8
      subst this
      have hok := part_complete hk hu
      obtain ⟨e, v, m, c', he, g1, g2, g3, -, -, -, g4, g5, g6, -⟩ := (match (H _ hu).1 with
        | .node hm _ => omitted_case (C := C) hm hok hu)
      rw [show (PNode.node NT.RegularElementOmittedEnd i' j' us).stop = j' from rfl] at h7
      rw [h7] at hn
      cases g5.unique hn
      refine ⟨ts3.map (nodeD C), e, v, by rw [List.concat_eq_append, List.map_append, List.map_cons, nodeD_eq hok, he]; rfl,
        ⟨g1, g4, by rw [g2]; exact g3.tag, by rw [g2]; exact hn, g6⟩, by rw [g2, h7]⟩

/-- A node that ends at an end tag, which it does not include, is the last of its list
    (html.autoclose.end-tag). -/
theorem last_of_closed (H : Good C.S X root) (hk : Ok root) {w : List Nat} {a b : Nat} {l : List Node}
    (h : Listed C X root w a b l) {n : Node} (h1 : C.S[(nodeSpan n).stop]? = some 60) (h2 : C.S[(nodeSpan n).stop + 1]? = some 47)
    {l1 l2 : List Node} (hl : l = l1 ++ n :: l2) : l2 = [] ∧ (nodeSpan n).stop = b := by
  obtain ⟨ts, h3, h4, rfl⟩ := h
  obtain ⟨ts1, ts2, rfl, rfl, hl'⟩ := List.map_eq_append_iff.mp hl
  obtain ⟨t, ts2, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hl'
  obtain ⟨i, j, -, h5, hcase⟩ := kids_case H hk h3 h4 t (by simp)
  rw [case_span hcase, ← h5] at h1 h2 ⊢
  simp only at h1 h2 ⊢
  obtain ⟨q, k, h6, -, h7⟩ := kids_split (ts1 := ts1 ++ [t]) (ts2 := ts2) (by simpa using h3)
  obtain ⟨rfl, -⟩ := h7 t ts1 rfl
  cases ts2 with
  | nil => cases h6; exact ⟨rfl, rfl⟩
  | cons t' ts3 =>
    exfalso
    obtain ⟨i', j', h8, -, hcase'⟩ := kids_case H hk h3 h4 t' (by simp)
    have h7 : t'.start = t.stop := by cases h6 <;> rfl
    rw [← h8, h7] at hcase'
    exact case_noEnd hcase' ⟨h1, h2⟩

/-! ## The root -/

/-- What an item of a component matches (sec-component-syntax): a `script` or `style` element, or a
    node. -/
def itemLabels : List Nat := [NT.ScriptElement, NT.StyleElement, NT.Node]

/-- The items of a component, one after the other (sec-component-syntax). -/
inductive Items : Nat → Nat → Forest → Prop
  | nil {a} : Items a a []
  | cons {n a k b us ts} : n ∈ itemLabels → Items k b ts → Items a b (.node n a k us :: ts)

theorem items_of {S : Array Nat} {a Γ r} (h : MatchT grammar S X rule6 a Γ r) :
    ∀ {b Γ' cs}, r = some (b, Γ', cs) → Items a b cs := by
  unfold rule6 at h
  generalize he : Expr.star _ = e at h
  induction h with
  | starDone => intro b Γ' cs hr; cases hr; exact .nil
  | @starStep _ _ _ _ _ _ r' h _ _ ih =>
    cases he
    intro b Γ' cs hr
    cases r' with
    | none => cases hr
    | some p =>
      cases hr
      have ih := ih rfl rfl
      rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨-, h1⟩
      · obtain ⟨q1, q2, q3⟩ := q
        cases hq
        obtain ⟨us, rfl⟩ := ref_some (by decide +kernel) h1
        exact .cons (by decide) ih
      · rcases inv_choice h1 with ⟨q, h1, hq⟩ | ⟨-, h1⟩
        · obtain ⟨q1, q2, q3⟩ := q
          cases hq
          obtain ⟨us, rfl⟩ := ref_some (by decide +kernel) h1
          exact .cons (by decide) ih
        · obtain ⟨_, _, _, _, h2, h3, rfl⟩ := inv_seq_some h1
          obtain ⟨rfl, rfl⟩ := Pkg02Markup02.not_some h2
          obtain ⟨us, rfl⟩ := ref_some (by decide +kernel) h3
          exact .cons (by decide) ih
  | _ => cases he

/-- **The source of a component** (sec-grammar-notation-goal): a complete parse tree, whose items cover
    the source text, and whose nodes are its template and its `<svelte:options>` elements. -/
structure Source (C : Ctx) (X : Ext) (c : Component) (root : PNode) (cs : Forest) : Prop where
  good : Good C.S X root
  ok : Ok root
  part : ∀ t ∈ cs, Part root t
  items : Items 0 C.S.size cs
  fragment : c.fragment = ((cs.filter fun t => t.label == .nt NT.Node).map (nodeD C)).filter (!isOptions ·)
  options : ∀ e ∈ c.options, .element e ∈ (cs.filter fun t => t.label == .nt NT.Node).map (nodeD C)

theorem filterMap_same {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ x, f x = g x) : l.filterMap f = l.filterMap g := by
  rw [show f = g from funext h]

theorem root_nodes {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) :
    ((picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs).filterMap fun c =>
      if c.1.label = .nt NT.Node then some (node C c.1 (child_ok h c.2.1)) else none) =
    (cs.filter fun t => t.label == .nt NT.Node).map (nodeD C) := by
  have h1 : (picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs).filterMap (fun c =>
      if c.1.label = .nt NT.Node then some (node C c.1 (child_ok h c.2.1)) else none) =
      ((picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs).map (·.1)).filterMap fun t =>
        if t.label = .nt NT.Node then some (nodeD C t) else none := by
    rw [List.filterMap_map]
    apply filterMap_same
    intro c
    simp only [Function.comp]
    split
    · rw [nodeD_eq (child_ok h c.2.1)]
    · rfl
  rw [h1, picks_map _ (fun t => t) cs, List.map_id']
  clear h1 h
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hc : c.label = .nt NT.Node
    · rw [ite_eq_left (by rw [hc]; rfl), ite_eq_left (by rw [hc]; rfl), List.filterMap_cons, ite_eq_left hc, ih]; rfl
    · rw [ite_eq_right (c := (c.label == .nt NT.Node) = true) (by simpa using hc), ← ih]
      split
      · rw [List.filterMap_cons, ite_eq_right hc]
      · rfl

theorem construct_source {c : Component} (h : construct C X = some c) : ∃ root cs, Source C X c root cs := by
  obtain ⟨ts, hts, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Γ, hI⟩ := forestOf_some (len := C.S.size) hts
  have hm := interp_sound hI
  obtain ⟨us, rfl⟩ := ref_some goal_visible hm
  have ht := matched_tree hm _ (List.mem_singleton.mpr rfl)
  unfold build at hb
  simp only at hb
  split at hb
  · rename_i hk
    refine ⟨.node goal 0 C.S.size us, us, ?_, hk, fun t ht => .child .root ht, ?_, ?_, ?_⟩
    · exact fun t hp => part_ok ht (by simp [PNode.label, tails]; decide) hp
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
  · cases hb

theorem item_case {c : Component} {cs : Forest} (H : Source C X c root cs) {t : PNode} (ht : t ∈ cs) (hl : t.label = .nt NT.Node) :
    NodeCase C X root t.start t.stop (nodeD C t) := by
  have hp := H.part t ht
  cases t with
  | ext => cases hl
  | node n i j us =>
    have : n = NT.Node := by simpa [PNode.label] using hl
    subst this
    rw [nodeD_eq (part_complete H.ok hp)]
    exact node_case H.good hp (.inl rfl) _

/-- Every node of a component comes from a match of its production, or is a text or an expression tag of
    a raw text element or a `textarea`. -/
theorem occurs_sourced {c : Component} {cs : Forest} (H : Source C X c root cs) {m : Pkg02Markup02.Mode} {n : Node}
    (h : Occurs c m n) : Sourced C X root n := by
  have top : ∀ {n}, n ∈ (cs.filter fun t => t.label == .nt NT.Node).map (nodeD C) → Sourced C X root n := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    exact .inl ⟨_, _, item_case H h1 (by simpa using h2)⟩
  induction h with
  | template h => rw [H.fragment] at h; exact top (List.mem_filter.mp h).1
  | options h => exact top (H.options _ h)
  | inside _ hl hn ih => exact inside_case H.good H.ok ih hl hn

theorem items_split {b : Nat} {ts2 : Forest} : ∀ {ts1 : Forest} {a} {t : PNode}, Items a b (ts1 ++ t :: ts2) → Items t.stop b ts2 := by
  intro ts1
  induction ts1 with
  | nil => intro a t h; cases h with | cons _ h => exact h
  | cons c ts1 ih => intro a t h; cases h with | cons _ h => exact ih h

/-- A top-level `script` or `style` element begins with `<s`. -/
theorem raw_start {S : Array Nat} {n i j us} (hn : n = NT.ScriptElement ∨ n = NT.StyleElement) (hm : Matched S X n i j us) :
    ∃ v ∈ [[115, 99, 114, 105, 112, 116], [115, 116, 121, 108, 101]], litAt S false (60 :: v) i = true := by
  obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
  rcases hn with rfl | rfl
  · rw [show grammar.rules[NT.ScriptElement]? = some rule9 from r9] at hb; cases hb
    obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some hx
    exact ⟨_, by simp, (lit_some h1).1⟩
  · rw [show grammar.rules[NT.StyleElement]? = some rule13 from r13] at hb; cases hb
    obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some hx
    exact ⟨_, by simp, (lit_some h1).1⟩

/-- The items of a component around a node of its template. -/
theorem fragment_split {c : Component} {cs : Forest} (H : Source C X c root cs) {n : Node} {l1 l2 : List Node}
    (hl : c.fragment = l1 ++ n :: l2) : ∃ t cs1 cs2, cs = cs1 ++ t :: cs2 ∧ t.label = .nt NT.Node ∧ nodeD C t = n ∧
      l2 = ((cs2.filter fun t => t.label == .nt NT.Node).map (nodeD C)).filter (!isOptions ·) := by
  rw [H.fragment] at hl
  obtain ⟨as1, bs1, h1, -, h2⟩ := List.filter_eq_append_iff.mp hl
  obtain ⟨as2, bs2, rfl, h3, -, h4⟩ := List.filter_eq_cons_iff.mp h2
  rw [← List.append_assoc] at h1
  obtain ⟨as3, bs3, h5, -, h6⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨t, bs4, rfl, h7, rfl⟩ := List.map_eq_cons_iff.mp h6
  obtain ⟨as5, bs5, rfl, -, h8⟩ := List.filter_eq_append_iff.mp h5
  obtain ⟨as6, bs6, rfl, h9, h10, h11⟩ := List.filter_eq_cons_iff.mp h8
  exact ⟨t, as5 ++ as6, bs6, by simp, by simpa using h10, h7, by rw [h11, h4]⟩

theorem size_none {S : Array Nat} {t : Nat} (h : S[t]? = some 60) : t ≠ S.size := by
  rintro rfl; simp at h

/-- `next_of_closed` for the template of a component. -/
theorem root_next {c : Component} {cs : Forest} (H : Source C X c root cs) {e : Element} {v q : List Nat} (hc : Closed C e v q)
    {l1 l2 : List Node} (hl : c.fragment = l1 ++ .element e :: l2) :
    ∃ e' l3, l2 = .element e' :: l3 ∧ e'.name = cpsToString q ∧ e'.span.start = e.span.stop := by
  obtain ⟨t, cs1, cs2, rfl, ht, he, rfl⟩ := fragment_split H hl
  have h1 := item_case H (by simp) ht
  rw [he] at h1
  obtain ⟨hs, -⟩ := case_closed h1 hc
  have h2 := items_split H.items
  have hn := hc.next
  rw [hs] at hn
  simp only at hn
  generalize hk : t.stop = k at h2 hn
  cases h2 with
  | nil => exact absurd rfl (size_none hn.lt)
  | @cons n _ k' _ us ts hq h2 =>
    have hp := H.part (.node n k k' us) (by simp)
    have hm : Matched C.S X n k k' us := (H.good _ hp).2.1
    have hq : n = NT.Node := by
      simp only [itemLabels, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h
      · obtain ⟨v, hv, h⟩ := raw_start (.inl h) hm
        rw [closer_clash hc.closes hn (by simp at hv; rcases hv with rfl | rfl <;> simp)] at h; cases h
      · obtain ⟨v, hv, h⟩ := raw_start (.inr h) hm
        rw [closer_clash hc.closes hn (by simp at hv; rcases hv with rfl | rfl <;> simp)] at h; cases h
      · exact h
    subst hq
    have h3 := item_case H (t := .node NT.Node k k' us) (by simp) rfl
    obtain ⟨e', h4, h5, h6, h7⟩ := case_closer h3 hc.closes hn
    refine ⟨e', ((ts.filter fun t => t.label == .nt NT.Node).map (nodeD C)).filter (!isOptions ·), ?_, h5, ?_⟩
    · rw [List.filter_cons, ite_eq_left (by rfl), List.map_cons, h4, List.filter_cons, ite_eq_left]
      simp only [isOptions, Bool.not_eq_true']
      cases hf : e'.form <;> first | rfl | exact absurd hf h6
    · rw [h7, hs]; exact hk.symm

/-- No node of the template ends at an end tag that it does not include. -/
theorem root_noEnd {c : Component} {cs : Forest} (H : Source C X c root cs) {n : Node} (hn : n ∈ c.fragment)
    (h1 : C.S[(nodeSpan n).stop]? = some 60) (h2 : C.S[(nodeSpan n).stop + 1]? = some 47) : False := by
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hn
  obtain ⟨t, cs1, cs2, rfl, ht, rfl, -⟩ := fragment_split H hl
  rw [case_span (item_case H (by simp) ht)] at h1 h2
  simp only at h1 h2
  have h3 := items_split H.items
  generalize t.stop = k at h1 h2 h3
  cases h3 with
  | nil => exact absurd rfl (size_none h1)
  | @cons n _ k' _ us ts hq h3 =>
    have hp := H.part (.node n k k' us) (by simp)
    have hm : Matched C.S X n k k' us := (H.good _ hp).2.1
    have raw : ¬ (n = NT.ScriptElement ∨ n = NT.StyleElement) := by
      intro h
      obtain ⟨v, hv, h⟩ := raw_start h hm
      have h := (Pkg09ControlFlow01.litAt_cons.mp h).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> (rw [(Pkg09ControlFlow01.litAt_cons.mp h).1] at h2; cases h2)
    have hq : n = NT.Node := by
      simp only [itemLabels, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h
      · exact absurd (.inl h) raw
      · exact absurd (.inr h) raw
      · exact h
    subst hq
    exact case_noEnd (item_case H (t := .node NT.Node k k' us) (by simp) rfl) ⟨h1, h2⟩

end SvelteSyntax.Pkg02Markup03
