/-
  Annex D.4 (SvelteSyntax), work package 16-special-elements-03: the special elements in the abstract
  syntax (sec-tree-construction).

  `node_shape`: what `Build.node` constructs for the parse tree that `node_some` gives.
  `occurs_special`: every special element of a component that `Build.construct` gives comes from such a
  tree, so its text has the form `SpecialText`, and it has no children where its start tag ends in `/>`.
-/
import SvelteSyntax.Pkg16SpecialElements03

namespace SvelteSyntax.Pkg16SpecialElements03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (fragmentsOf Occurs Mode Tree)
open SvelteSyntax.Pkg02Markup03
open SvelteSyntax.Pkg15Components01 (EndTagAt)
open SvelteSyntax.Pkg09ControlFlow01 (r14 r16 r17 r18 r19 r21 r25 r65 r86 r117 r118 r125 r126)
open SvelteSyntax.Pkg10TemplateTags01 (noStart_sound toT toT_none)

variable {C : Ctx} {X : Ext} {root : PNode} {Γ : Env} {i j : Nat}

/-- The parse tree of a special element that is a node of a fragment. -/
abbrev tree (k i j : Nat) (F : Forest) : PNode :=
  .node NT.Node i j [.node NT.Element i j [.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j F]]]]

/-- The nonterminals of the special elements, with that of an unknown name. -/
def kinds : List Nat := [119, 120, 121, 122, 123, 124, 127, 128, 129, 125]

theorem kind_mem (n : Name) : n.nt ∈ kinds := by cases n <;> decide

theorem kind_eq (n : Name) : specialKind n.nt = n.kind := by cases n <;> decide

/-- The kind says which name the element has (sec-special-elements-syntax-grammar). -/
theorem kind_nt {n : Name} {k : Nat} (hk : k ∈ kinds) (h : specialKind k = n.kind) : k = n.nt := by
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases n <;> first | rfl | exact absurd h (by decide)

/-- The construction gives an element of the kind of the nonterminal (sec-tree-construction). -/
theorem node_eq {k : Nat} (hk : k ∈ kinds) {F : Forest} (h : Ok (tree k i j F)) :
    ∃ hi, node C (tree k i j F) h = .element (tagged C (.node NT.SpecialElementTag i j F) hi (.special (specialKind k))) := by
  have h1 : Ok (.node NT.Element i j [.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j F]]]) :=
    child_ok h (List.mem_singleton.mpr rfl)
  have h2 : Ok (.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j F]]) := child_ok h1 (List.mem_singleton.mpr rfl)
  obtain ⟨hi, he⟩ := special_eq (C := C) hk h2
  refine ⟨hi, ?_⟩
  rw [← he]
  unfold tree
  rw [node.eq_def]
  simp only
  rw [dite_eq_left trivial]
  have e1 : ∀ hr, (need h nodeAlts hr).1 = .node NT.Element i j [.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j F]]] :=
    fun hr => Pkg02Markup02.need_first h hr (by rfl)
  have in_eq : ∀ (c : PNode) (hc : Ok c), c = .node NT.Element i j [.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j F]]] →
      inner C c hc = .element (element C (.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j F]]) h2) := by
    rintro c hc rfl
    rw [inner.eq_def]
    simp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left (by decide)]
    have key : ∀ (c : PNode) (hck : Ok c), c = .node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j F]] →
        element C c hck = element C (.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j F]]) h2 := by
      rintro c hck rfl; rfl
    exact congrArg Node.element (key _ _ (Pkg02Markup02.need_first hc _ (by rfl)))
  exact in_eq _ _ (e1 _)

/-- What is known of a special element in the abstract syntax with the name `w`: its text, its name, and
    its children and end where the start tag ends (`SpecialText`). -/
structure Shape (C : Ctx) (X : Ext) (Γ : Env) (w : List Nat) (e : Element) : Prop where
  text : SpecialText C.S X Γ w e.span.start e.span.stop
  name : e.name = cpsToString w
  tag : ∀ m, Match grammar C.S X (.ref NT.StartTag) (e.span.start + 1 + w.length) ((0, w) :: Γ) (some (m, (0, w) :: Γ)) →
    (C.S[m]? = some 47 → e.children = [] ∧ e.ending = .selfClosing ∧ e.span.stop = m + 2) ∧
      (C.S[m]? = some 62 → e.ending = .endTag)

theorem Shape.env {w : List Nat} {e : Element} (h : Shape C X Γ w e) (Δ : Env) : Shape C X Δ w e :=
  ⟨h.text.env Δ, h.name, fun m h' => h.tag m (match_env (by decide) h' _)⟩

/-- **The element that is constructed from a match of `SpecialElementTag`** (sec-tree-construction). -/
theorem tag_shape {F : Forest} {Γ'} {form : ElementForm} (hf : form ≠ .regular)
    (h : MatchT grammar C.S X rule126 i Γ (some (j, Γ', F))) (hi : Ok (.node NT.SpecialElementTag i j F)) :
    ∃ w, Shape C X Γ w (tagged C (.node NT.SpecialElementTag i j F) hi form) ∧
      (tagged C (.node NT.SpecialElementTag i j F) hi form).form = form ∧
      (tagged C (.node NT.SpecialElementTag i j F) hi form).span = ⟨i, j⟩ := by
  have hf' : (form == .regular) = false := by cases form <;> first | rfl | exact absurd rfl hf
  obtain ⟨-, w, hw⟩ := tag_iff.mp (Match.ref (r := some (j, Γ')) r126 h.toMatch)
  obtain ⟨v, m, ts, us, x, rfl, h1, h2⟩ := opening_match (tail := selfOr (.seq (.ref 15) (.ref 24))) h
  obtain rfl : v = w := x.unique hw.1
  obtain ⟨hs, he⟩ := tagged_eq (C := C) (form := form) hi
  have hm : ∀ m', Match grammar C.S X (.ref NT.StartTag) (i + 1 + v.length) ((0, v) :: Γ) (some (m', (0, v) :: Γ)) → m' = m := by
    intro m' h'
    have := h'.det (h1 ((0, v) :: Γ)).toMatch
    simpa [strip] using this
  refine ⟨v, ?_⟩
  rw [he]
  simp only [hf', Bool.false_and, Bool.false_eq_true, ite_false]
  rcases selfOr_match h2 with ⟨h3, h4, rfl, rfl⟩ | ⟨h3, h4⟩
  · rw [ite_eq_left (starts_slash.mpr ⟨h3, h4⟩)]
    refine ⟨⟨hw, name_str x, ?_⟩, rfl, rfl⟩
    intro m' h'
    cases hm m' h'
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => (by rw [h3] at h; cases h)⟩
  · rw [ite_eq_right (by rw [no_slash h3]; exact Bool.false_ne_true)]
    refine ⟨⟨hw, name_str x, ?_⟩, rfl, rfl⟩
    intro m' h'
    cases hm m' h'
    exact ⟨fun h => (by rw [h3] at h; cases h), fun _ => by simp⟩

/-- **A special element read by `Node` in the abstract syntax** (sec-tree-construction): the element of
    its name, with the text from `i` to `j`. -/
theorem node_shape {n : Name} {F : Forest} {Γ' : Env} (h : MatchT grammar C.S X (.ref NT.Node) i Γ (some (j, Γ', [tree n.nt i j F])))
    (hk : Ok (tree n.nt i j F)) :
    ∃ e, node C (tree n.nt i j F) hk = .element e ∧ e.form = .special n.kind ∧ e.span = ⟨i, j⟩ ∧ Shape C X Γ n.word e := by
  have ht := matched_tree h _ (List.mem_singleton.mpr rfl)
  obtain ⟨hi, he⟩ := node_eq (C := C) (kind_mem n) hk
  have down : ∀ {k : Nat} {c : PNode} {b : Expr}, Tree (Matched C.S X) (.node k i j [c]) → Tree (Matched C.S X) c := by
    intro k c b h; cases h with | node _ hc => exact hc _ (List.mem_singleton.mpr rfl)
  have h1 := down (b := .any) (down (b := .any) (down (b := .any) ht))
  have hnt : SpecialText C.S X Γ n.word i j := by
    cases h1 with
    | node hm _ =>
      obtain ⟨b, Δ, Δ', hb, hx⟩ := hm
      have := (nt_iff (S := C.S) (X := X) (Γ := Δ) (Γ' := Δ) n).mp (Match.ref (r := some (j, Δ')) hb hx.toMatch)
      exact this.2.env Γ
  have h2 := down (b := .any) h1
  cases h2 with
  | node hm _ =>
    obtain ⟨b, Δ, Δ', hb, hx⟩ := hm
    rw [r126] at hb; cases hb
    obtain ⟨w, h3, h4, h5⟩ := tag_shape (form := .special (specialKind n.nt)) (by simp) hx hi
    refine ⟨_, he, by rw [h4, kind_eq], h5, ?_⟩
    have hw : w = n.word := by
      have := h3.text.1
      rw [h5] at this
      exact this.unique hnt.1
    subst hw
    exact h3.env Γ

/-! ## The special elements of a component -/

/-- The nodes of a list of the parse tree are nodes and elements with an omitted end tag. -/
theorem kids_kind {S : Array Nat} {w p a b ts} (h : Kids S X w p a b ts) :
    ∀ c ∈ ts, ∃ i j us, c = .node NT.Node i j us ∨ c = .node NT.RegularElementOmittedEnd i j us := by
  induction h with
  | nil => intro c hc; cases hc
  | omitted _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, _, .inr rfl⟩
    · exact ih c hc
  | node _ _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, _, .inl rfl⟩
    · exact ih c hc

/-- A node that is an element is constructed from a node of the parse tree. -/
def Origin (C : Ctx) (root : PNode) (n : Node) : Prop :=
  (∀ e, n ≠ .element e) ∨ ∃ t, Part root t ∧ n = nodeD C t ∧
    ∃ i j us, t = .node NT.Node i j us ∨ t = .node NT.RegularElementOmittedEnd i j us

theorem listed_origin {w a b l} (h : Listed C X root w a b l) {n : Node} (hn : n ∈ l) : Origin C root n := by
  obtain ⟨ts, h1, h2, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
  exact .inr ⟨c, h2 c hc, rfl, kids_kind h1 c hc⟩

theorem occurs_origin {c : Component} {cs : Forest} (H : Source C X c root cs) {m : Mode} {n : Node}
    (h : Occurs c m n) : Origin C root n := by
  have top : ∀ {n}, n ∈ (cs.filter fun t => t.label == .nt NT.Node).map (nodeD C) → Origin C root n := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    refine .inr ⟨t, H.part t h1, rfl, ?_⟩
    cases t with
    | ext => cases h2
    | node k i j us =>
      have : k = NT.Node := by simpa [PNode.label] using h2
      subst this
      exact ⟨i, j, us, .inl rfl⟩
  cases h with
  | template h => rw [H.fragment] at h; exact top (List.mem_filter.mp h).1
  | options h => exact top (H.options _ h)
  | @inside _ p l _ hp hl hn =>
    rcases occurs_sourced H hp with ⟨i, j, hp⟩ | ⟨hp, -⟩
    · cases hp with
      | text => cases hl
      | comment => cases hl
      | expressionTag => cases hl
      | tag _ h => rw [h] at hl; cases hl
      | block _ _ _ _ _ _ h =>
        obtain ⟨a, b, h, -⟩ := h l hl
        exact listed_origin h hn
      | other _ _ _ h =>
        cases List.mem_singleton.mp hl
        rcases h with h | ⟨a, t, w, g, h, -⟩
        · rw [h] at hn; cases hn
        · exact listed_origin h hn
      | regular _ _ _ h =>
        cases List.mem_singleton.mp hl
        cases h with
        | self _ _ _ h => rw [h] at hn; cases hn
        | void _ _ _ h => rw [h] at hn; cases hn
        | raw _ _ _ _ _ _ h =>
          rw [h] at hn
          cases List.mem_singleton.mp hn
          exact .inl (by simp)
        | area _ _ _ _ _ h =>
          obtain ⟨h, he⟩ := h
          obtain ⟨chs, -, h2, -⟩ := Pkg02Markup02.textareaContent_ok (C := C) h
          rw [he, h2] at hn
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp hn
          cases c <;> exact .inl (by simp [Pkg02Markup02.chunkNode])
        | content _ _ h => exact listed_origin h hn
    · rw [hp] at hl; cases hl

/-- The form of an element that `Build.tagged` constructs. -/
theorem tagged_form {n i j a m : Nat} {ts us : Forest} {form : ElementForm}
    (h : Ok (.node n i j (.node NT.ElementName (i + 1) a [] :: .node NT.StartTag a m ts :: us))) :
    (tagged C (.node n i j (.node NT.ElementName (i + 1) a [] :: .node NT.StartTag a m ts :: us)) h form).form = form := by
  obtain ⟨_, he⟩ := tagged_eq (C := C) (form := form) h
  rw [he]
  simp only
  repeat' split
  all_goals rfl

theorem tagged_form_of {n i j a m : Nat} {vs ts us : Forest} {form : ElementForm} (h : Ok (.node n i j vs))
    (he : vs = .node NT.ElementName (i + 1) a [] :: .node NT.StartTag a m ts :: us) :
    (tagged C (.node n i j vs) h form).form = form := by
  subst he; exact tagged_form h

/-- A node of the parse tree whose element is special has the shape of `tree` (sec-tree-construction). -/
theorem special_tree (H : Good C.S X root) {i j : Nat} {us : Forest} (hp : Part root (.node NT.Node i j us))
    (h : Ok (.node NT.Node i j us)) {e : Element} (he : node C (.node NT.Node i j us) h = .element e) {k : SpecialKind}
    (hk : e.form = .special k) :
    ∃ n F, n ∈ kinds ∧ us = [.node NT.Element i j [.node NT.SpecialElement i j [.node n i j [.node NT.SpecialElementTag i j F]]]] := by
  have hcase := node_case H hp (.inl rfl) h
  rw [he] at hcase
  have hlt : C.S[i]? = some 60 := by
    cases hcase with
    | regular h1 => rw [h1] at hk; cases hk
    | other _ _ h => exact h.lt
    | tag _ _ _ _ _ h _ => exact absurd rfl (h e)
    | block _ _ _ _ h _ _ => exact absurd rfl (h e)
  have no : ∀ {k i' j' us'}, Pkg10TemplateTags01.noStart 60 5 (.ref k) = true → Tree (Matched C.S X) (.node k i' j' us') → i' = i → False := by
    rintro k i' j' us' hno ht rfl
    cases ht with
    | node hm _ =>
      obtain ⟨b, Δ, Δ', hb, hx⟩ := hm
      cases (Match.ref (r := some (j', Δ')) hb hx.toMatch).det (noStart_sound hlt 5 _ Δ hno)
  cases (H _ hp).1 with
  | node hm hc =>
  obtain ⟨b, Γ, Γ', hb, hx⟩ := hm
  rw [r16] at hb; cases hb
  obtain ⟨k1, us, hk1, rfl⟩ := refs_some node_refs.1 hx
  have ht1 := hc _ (List.mem_singleton.mpr rfl)
  rw [node.eq_def] at he
  simp only at he
  rw [dite_eq_left trivial] at he
  have hneed : ∀ hr, (need h nodeAlts hr).1 = .node k1 i j us := by
    intro hr
    refine Pkg02Markup02.need_first h hr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1
    rcases hk1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hok : Ok (.node k1 i j us) := child_ok h (List.mem_singleton.mpr rfl)
  have key : ∀ (c : PNode) (hc : Ok c), inner C c hc = .element e → c = .node k1 i j us → inner C (.node k1 i j us) hok = .element e := by
    rintro c hc h rfl; exact h
  replace he := key _ _ he (hneed _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1
  rcases hk1 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (no (by decide +kernel) ht1 rfl).elim
  · rw [inner.eq_def] at he
    simp only at he
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at he
    cases he
  · cases ht1 with
    | node hm hc =>
    obtain ⟨b, Γ, Γ', hb, hx⟩ := hm
    rw [r21] at hb; cases hb
    obtain ⟨k2, vs, hk2, rfl⟩ := refs_some node_refs.2.1 hx
    have ht2 := hc _ (List.mem_singleton.mpr rfl)
    have hok2 : Ok (.node k2 i j vs) := child_ok hok (List.mem_singleton.mpr rfl)
    rw [inner.eq_def] at he
    simp only at he
    rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left (by decide)] at he
    have hneed : ∀ hr, (need hok (elementAlts.take 4) hr).1 = .node k2 i j vs := by
      intro hr
      refine Pkg02Markup02.need_first hok hr ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
      rcases hk2 with rfl | rfl | rfl | rfl <;> rfl
    have key : ∀ (c : PNode) (hc : Ok c), Node.element (element C c hc) = .element e → c = .node k2 i j vs → element C (.node k2 i j vs) hok2 = e := by
      rintro c hc h rfl; exact Node.element.inj h
    replace he := key _ _ he (hneed _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
    cases ht2 with
    | node hm hc2 =>
    obtain ⟨b, Γ, Γ', hb, hx⟩ := hm
    rcases hk2 with rfl | rfl | rfl | rfl
    · rw [element.eq_def] at he
      simp only at he
      rw [dite_eq_left trivial] at he
      rw [← he] at hk; cases hk
    · rw [r118] at hb; cases hb
      have hs := special_rules
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨n, vs, hn, rfl⟩ := refs_some hs.2 hx
      cases hc2 _ (List.mem_singleton.mpr rfl) with
      | node hq _ =>
      obtain ⟨b, Γ, Γ', hb, hx⟩ := hq
      have hr := List.all_eq_true.mp hs.1 n hn
      unfold specialRule at hr
      rw [hb] at hr
      split at hr
      · rename_i m heq
        cases heq
        simp only [beq_iff_eq] at hr
        subst hr
        obtain ⟨_, _, _, _, h1, h2, rfl⟩ := Pkg02Markup02.inv_seq_some hx
        obtain ⟨rfl, rfl, rfl⟩ := and_some h1
        obtain ⟨ws, rfl⟩ := Pkg02Markup02.ref_some (by decide +kernel) h2
        exact ⟨n, ws, hn, rfl⟩
      · cases hr
    · rw [element.eq_def] at he
      simp only at he
      rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_left trivial] at he
      rw [r117] at hb; cases hb
      obtain ⟨_, _, _, _, h1, h2, rfl⟩ := Pkg02Markup02.inv_seq_some hx
      obtain ⟨_, _, _, _, h3, h4, rfl⟩ := Pkg02Markup02.inv_seq_some h2
      obtain ⟨rfl, rfl, rfl⟩ := and_some h3
      obtain ⟨w, m, ts, us, _, hcs, -⟩ := opening_match (tail := selfOr (.seq (.ref 15) (.ref 24))) (MatchT.seqOk h1 h4)
      rw [← he, tagged_form_of (C := C) (form := .component) hok2 hcs] at hk; cases hk
    · rw [element.eq_def] at he
      simp only at he
      rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide)] at he
      rw [r25] at hb; cases hb
      obtain ⟨w, m, ts, us, x, rfl, -⟩ := regular_body hx
      rw [← he, tagged_form] at hk; cases hk
  · exact (no (by decide +kernel) ht1 rfl).elim
  · exact (no (by decide +kernel) ht1 rfl).elim
  · exact (no (by decide +kernel) ht1 rfl).elim

/-- **Every special element of a component** (sec-tree-construction, sec-special-elements-syntax-grammar):
    an element of the kind of `n`, at any depth of the abstract syntax of an accepted source text, has the
    name of `n`; its text is a `SpecialText`; and where its start tag ends in `/>` it has no children. -/
theorem occurs_special {c : Component} (h : construct C X = some c) {md : Mode} {e : Element}
    (ho : Occurs c md (.element e)) {n : Name} (hf : e.form = .special n.kind) (Γ : Env) : Shape C X Γ n.word e := by
  obtain ⟨root, cs, H⟩ := construct_source h
  rcases occurs_origin H ho with h | ⟨t, hp, he, i, j, us, rfl | rfl⟩
  · exact absurd rfl (h e)
  · have hk := part_complete H.ok hp
    rw [nodeD_eq hk] at he
    obtain ⟨k, F, hn, rfl⟩ := special_tree H.good hp hk he.symm hf
    have hp' : Part root (.node NT.SpecialElementTag i j F) :=
      .child (.child (.child (.child hp (List.mem_singleton.mpr rfl)) (List.mem_singleton.mpr rfl)) (List.mem_singleton.mpr rfl)) (List.mem_singleton.mpr rfl)
    have hpk : Part root (.node k i j [.node NT.SpecialElementTag i j F]) :=
      .child (.child (.child hp (List.mem_singleton.mpr rfl)) (List.mem_singleton.mpr rfl)) (List.mem_singleton.mpr rfl)
    obtain ⟨hi, he'⟩ := node_eq (C := C) hn hk
    have he2 := Node.element.inj (he.trans he')
    cases (H.good _ hp').1 with
    | node hm _ =>
    obtain ⟨b, Δ, Δ', hb, hx⟩ := hm
    rw [r126] at hb; cases hb
    obtain ⟨w, h1, h2, h3⟩ := tag_shape (form := .special (specialKind k)) (by simp) hx hi
    rw [← he2] at h1 h2 h3
    have hkn : k = n.nt := kind_nt hn (by rw [h2] at hf; exact ElementForm.special.inj hf)
    subst hkn
    cases (H.good _ hpk).1 with
    | node hm _ =>
    obtain ⟨b, Δ₂, Δ₂', hb, hx⟩ := hm
    have hw := ((nt_iff (S := C.S) (X := X) (Γ := Δ₂) (Γ' := Δ₂) n).mp (Match.ref (r := some (j, Δ₂')) hb hx.toMatch)).2.1
    have hw' := h1.text.1
    rw [h3] at hw'
    cases hw'.unique hw
    exact h1.env Γ
  · have hk := part_complete H.ok hp
    rw [nodeD_eq hk] at he
    have hc := node_case H.good hp (.inr rfl) hk
    rw [← he] at hc
    exfalso
    rw [node.eq_def] at he
    simp only at he
    rw [dite_eq_right (by decide)] at he
    cases (H.good _ hp).1 with
    | node hm _ =>
    obtain ⟨e', _, _, _, he', h1, -⟩ := omitted_case hm hk hp
    rw [node.eq_def] at he'
    simp only at he'
    rw [dite_eq_right (by decide)] at he'
    rw [Node.element.inj (he.trans he'), h1] at hf; cases hf

end SvelteSyntax.Pkg16SpecialElements03
