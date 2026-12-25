/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: the shape of a regular element in the source
  text (sec-elements-syntax). `Kids` are the nodes of the content of an element, `Body` is everything
  after its start tag; `regular_body` and `omitted_body` prove them for every node of the parse tree
  that `RegularElement` and `RegularElementOmittedEnd` match.
-/
import SvelteSyntax.Pkg02Markup03Shape

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_cls inv_any inv_ref inv_capture inv_seq inv_choice
  inv_plus inv_and inv_not inv_seq_some litAt_get slice_get NameAt nameEnds name_match end_match
  alts alts_some lit_some lit1_some cls_some not_some ref_some)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName nameFrom)
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)
open SvelteSyntax.Pkg09ControlFlow01 (r15 r16 r24 r25 r26 r27 r28 r31 r32 r33 r44 r55 r64)

variable {S : Array Nat} {X : Ext}

/-! ## The content of an element -/

/-- No start tag that closes an element with the name `w` begins at `a` (sec-closed-by-start-tag). -/
def Open (S : Array Nat) (w : List Nat) (a : Nat) : Prop := ∀ c, TagAt S a c → closesByStartTag w c = false

/-- Why the content of an element with the name `w` ends at `a`: a start tag that closes the element
    begins there; or no `Node` matches there, in the content of any element (or a start tag begins there
    and does not read as a node). -/
def Stop (S : Array Nat) (X : Ext) (w : List Nat) (a : Nat) : Prop :=
  ¬ Open S w a ∨ (∃ c, TagAt S a c) ∨ ∀ Γ, MatchT grammar S X (.ref NT.Node) a Γ none

/-- **The nodes of the content of an element with the name `w`** (sec-implicitly-closed-elements), from
    `a` to `b`, one after the other. An item is a `Node`, or an element that ends in front of a start
    tag that closes it (`RegularElementOmittedEnd`). `prev` says that the item before `a` is of the
    second kind. Where it is not, no start tag that closes `w` begins; after it, there is always a
    next item: the start tag that closed it begins a node of the same content. -/
inductive Kids (S : Array Nat) (X : Ext) (w : List Nat) : Bool → Nat → Nat → Forest → Prop
  | nil {a} : Stop S X w a → Kids S X w false a a []
  | omitted {prev a k b ts cs} : (prev = false → Open S w a) → Kids S X w true k b cs →
      Kids S X w prev a b (.node NT.RegularElementOmittedEnd a k ts :: cs)
  | node {prev a k b ts cs} : (prev = false → Open S w a) →
      (closable w = true → ∀ Γ, MatchT grammar S X (.ref NT.RegularElementOmittedEnd) a Γ none) →
      Kids S X w false k b cs → Kids S X w prev a b (.node NT.Node a k ts :: cs)

theorem open_of_not_closable {w : List Nat} (h : closable w = false) (a : Nat) : Open S w a := by
  intro c _
  cases hc : closesByStartTag w c with
  | false => rfl
  | true => rw [closes_closable hc] at h; cases h

theorem ref_none_env {n a Γ} (hn : n ≠ NT.EndTag ∧ n ≠ NT.RegularElementMismatchedEnd)
    (h : MatchT grammar S X (.ref n) a Γ none) : ∀ Δ, MatchT grammar S X (.ref n) a Δ none :=
  fun Δ => ref_env hn h Δ

/-- The content of an element that no start tag closes, and of a block (sec-fragments-syntax). -/
theorem fragment_kids {w : List Nat} (hw : closable w = false) {a Γ r}
    (h : MatchT grammar S X (.star (.ref 16)) a Γ r) : ∀ {b Γ' cs}, r = some (b, Γ', cs) → Kids S X w false a b cs := by
  generalize he : Expr.star (.ref 16) = e at h
  induction h with
  | starDone h =>
    cases he
    intro b Γ' cs hr; cases hr; exact .nil (.inr (.inr (ref_none_env (by decide) h)))
  | @starStep _ _ _ _ _ _ r' h _ _ ih =>
    cases he
    intro b Γ' cs hr
    cases r' with
    | none => cases hr
    | some p =>
      cases hr
      obtain ⟨ts, rfl⟩ := ref_some (by decide +kernel) h
      exact .node (fun _ => open_of_not_closable hw _) (fun h => by rw [hw] at h; cases h) (ih rfl rfl)
  | _ => cases he

/-- The elements that are closed by start tags, one after the other, and the node after them. -/
theorem omitted_kids {w : List Nat} {a Γ r} (h : MatchT grammar S X (.star (.ref 44)) a Γ r) :
    ∀ {prev a' Γ' ts k us b cs}, r = some (a', Γ', ts) → (prev = false → Open S w a) →
      Kids S X w false k b cs → Kids S X w prev a b (ts ++ .node 16 a' k us :: cs) := by
  generalize he : Expr.star (.ref 44) = e at h
  induction h with
  | starDone h =>
    cases he
    intro prev a' Γ' ts k us b cs hr ho hk
    cases hr
    exact .node ho (fun _ => ref_none_env (by decide) h) hk
  | @starStep _ _ _ _ _ _ r' h _ _ ih =>
    cases he
    intro prev a' Γ' ts k us b cs hr ho hk
    cases r' with
    | none => cases hr
    | some p =>
      cases hr
      obtain ⟨ts, rfl⟩ := ref_some (by decide +kernel) h
      exact .omitted ho (ih rfl rfl (by simp) hk)
  | _ => cases he

theorem env_lit {cs ci i Γ j Γ' ts} (h : MatchT grammar S X (.lit cs ci) i Γ (some (j, Γ', ts))) : Γ' = Γ :=
  (lit_some h).2.2.1

/-- A nonterminal with a node of its own matches its production. -/
theorem ref_vis {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) (hv : grammar.hidden n = false)
    {i Γ j Γ' cs} (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', cs))) :
    Γ' = Γ ∧ ∃ Γ₁ ts, cs = [.node n i j ts] ∧ MatchT grammar S X b i Γ (some (j, Γ₁, ts)) := by
  obtain ⟨e, r', hb', hm, hr⟩ := inv_ref h
  rw [hb] at hb'; cases hb'
  cases r' with
  | none => cases hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    subst h1 h2
    exact ⟨rfl, p2, p3, by rw [h3, Grammar.node, hv]; rfl, hm⟩

/-- `<`, the tag name and the start tag (sec-elements-syntax). -/
theorem opening_match {tail : Expr} {i Γ j Γ' cs} (h : MatchT grammar S X (opening tail) i Γ (some (j, Γ', cs))) :
    ∃ w m ts us, TagAt S i w ∧
      cs = .node NT.ElementName (i + 1) (i + 1 + w.length) [] :: .node NT.StartTag (i + 1 + w.length) m ts :: us ∧
      (∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ
        (some (m, Δ, [.node NT.StartTag (i + 1 + w.length) m ts]))) ∧
      MatchT grammar S X tail m ((0, w) :: Γ) (some (j, Γ', us)) := by
  obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some h
  obtain ⟨hlt, rfl, rfl⟩ := lit1_some h1
  cases env_lit h1
  obtain ⟨n, _, _, _, h3, h4, rfl⟩ := inv_seq_some h2
  obtain ⟨r', h5, h6⟩ := inv_capture h3
  cases r' with
  | none => cases h6
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases h6
    obtain ⟨rfl, h7, h8, h9⟩ := name_match h5
    cases env_ref h5
    obtain ⟨x, hl⟩ := tagAt_of_run hlt h7 h8 h9
    have hn : p1 = i + 1 + (slice S (i + 1) p1).length := by omega
    obtain ⟨m, _, _, us, h10, h11, rfl⟩ := inv_seq_some h4
    obtain ⟨ts, rfl⟩ := ref_some (by decide +kernel) h10
    cases env_ref h10
    generalize slice S (i + 1) p1 = w at x hn h10 h11
    subst hn
    exact ⟨w, m, ts, us, x, rfl, fun Δ => ref_env (by decide) h10 Δ, h11⟩

theorem and_some {e : Expr} {i Γ j Γ' ts} (h : MatchT grammar S X (.and e) i Γ (some (j, Γ', ts))) :
    j = i ∧ Γ' = Γ ∧ ts = [] := by
  obtain ⟨r, -, h2⟩ := inv_and h
  cases r with
  | none => cases h2
  | some p => cases h2; exact ⟨rfl, rfl, rfl⟩

theorem star_total {e : Expr} {a Γ} (h : MatchT grammar S X (.star e) a Γ none) : False := by
  generalize he : Expr.star e = e' at h
  generalize hr : (none : Option (Nat × Env × Forest)) = r at h
  induction h with
  | starDone => cases hr
  | @starStep _ _ _ _ _ _ r' _ _ _ ih =>
    cases r' with
    | none => exact ih he rfl
    | some _ => cases hr
  | _ => cases he

/-- Where the elements that are closed by start tags are not followed by a node. -/
theorem stop_star {a Γ k Γ' ts} (h : MatchT grammar S X (.star (.ref 44)) a Γ (some (k, Γ', ts)))
    (hn : MatchT grammar S X (.ref 16) k Γ' none) :
    (∃ c, TagAt S a c) ∨ ∀ Γ, MatchT grammar S X (.ref 16) a Γ none := by
  generalize he : Expr.star (.ref 44) = e at h
  generalize hr : some (k, Γ', ts) = r at h
  cases h with
  | starDone => cases he; cases hr; exact .inr (ref_none_env (by decide) hn)
  | starStep h _ =>
    cases he
    obtain ⟨b, r', hb, hm, hr'⟩ := inv_ref h
    rw [r44] at hb; cases hb
    cases r' with
    | none => cases hr'
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      obtain ⟨x, hx, hm⟩ := alts_some hm
      rw [omitted_alts, List.mem_map] at hx
      obtain ⟨f, _, rfl⟩ := hx
      obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some hm
      obtain ⟨rfl, rfl, rfl⟩ := and_some h1
      obtain ⟨w, _, _, _, x, _⟩ := opening_match h2
      exact .inl ⟨w, x⟩
  | _ => cases he

/-- The content of a closable element (sec-implicitly-closed-elements). -/
theorem closable_kids {f : Expr × Nat × Nat} (hf : f ∈ fams) {w : List Nat}
    (hw : isWord w ((words f.1).getD []) = true) {a Γ r}
    (h : MatchT grammar S X (.star (.seq (.not (.ref f.2.2)) (.seq (.star (.ref 44)) (.ref 16)))) a Γ r) :
    ∀ {b Γ' cs}, r = some (b, Γ', cs) → Kids S X w false a b cs := by
  generalize he : Expr.star (.seq (.not (.ref f.2.2)) (.seq (.star (.ref 44)) (.ref 16))) = e at h
  induction h with
  | starDone h =>
    cases he
    intro b Γ' cs hr; cases hr
    refine .nil ?_
    rcases inv_seq h with ⟨h1, -⟩ | ⟨_, _, _, r', h1, h2, hr⟩
    · obtain ⟨r₁, h3, h4⟩ := inv_not h1
      cases r₁ with
      | none => cases h4
      | some p =>
        obtain ⟨c, hc, hx⟩ := (closedBy_iff hf hw h3).mp rfl
        exact .inl fun ho => by rw [ho c hc] at hx; cases hx
    · cases r' with
      | some _ => cases hr
      | none =>
        obtain ⟨r₁, -, h4⟩ := inv_not h1
        cases r₁ with
        | some _ => cases h4
        | none =>
          cases h4
          rcases inv_seq h2 with ⟨h5, -⟩ | ⟨_, _, _, r₂, h5, h6, hr⟩
          · exact (star_total h5).elim
          · cases r₂ with
            | some _ => cases hr
            | none => exact .inr (stop_star h5 h6)
  | @starStep _ _ _ _ _ _ r' h _ _ ih =>
    cases he
    intro b Γ' cs hr
    cases r' with
    | none => cases hr
    | some p =>
      cases hr
      obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some h
      obtain ⟨r₁, h3, h4⟩ := inv_not h1
      cases r₁ with
      | some _ => cases h4
      | none =>
        cases h4
        obtain ⟨_, _, _, _, h5, h6, rfl⟩ := inv_seq_some h2
        obtain ⟨ts, rfl⟩ := ref_some (by decide +kernel) h6
        have ho : Open S w _ := fun c hc => by
          cases hx : closesByStartTag w c with
          | false => rfl
          | true => have := (closedBy_iff hf hw h3).mpr ⟨c, hc, hx⟩; cases this
        simpa using omitted_kids h5 (prev := false) rfl (fun _ => ho) (ih rfl rfl)
  | _ => cases he

/-! ## The content of a `textarea` -/

/-- The end tag of a `textarea` is at `b` and ends at `j` (sec-raw-text-elements, markup.textarea.content):
    a match of the regular expression `</textarea(\s[^>]*)?>` with flag `i`. -/
def AreaEndAt (S : Array Nat) (b j : Nat) : Prop :=
  litAt S false [60, 47] b = true ∧ litAt S true Pkg02Markup02.textarea (b + 2) = true ∧
    ((S[b + 10]? = some 62 ∧ j = b + 11) ∨
     (WsAt S (b + 10) ∧ ∃ g, b + 10 < g ∧ (∀ m, b + 10 < m → m < g → S[m]? ≠ some 62) ∧ S[g]? = some 62 ∧ j = g + 1))

/-- At `m` there is text of a `textarea`: a code point that is not `{`, where no end tag begins. -/
def AreaText (S : Array Nat) (m : Nat) : Prop := (∃ c, S[m]? = some c ∧ c ≠ 123) ∧ ∀ j, ¬ AreaEndAt S m j

theorem ext_answer {x : External} {i Γ j Γ' ts} (h : MatchT grammar S X (.ext x) i Γ (some (j, Γ', ts))) :
    X x i = some j := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | ext =>
    cases hx : X x i with
    | none => rw [hx] at hr; cases hr
    | some q => rw [hx] at hr; cases hr; rfl

/-- `{` expression `}` from `x` to `y`, with white space around the expression
    (sec-expression-tag-syntax, sec-attribute-values): the expression is the answer of `@Expression` at
    `a`. -/
def ExprAt (S : Array Nat) (X : Ext) (x y : Nat) : Prop :=
  ∃ a b z, S[x]? = some 123 ∧ WsRun S (x + 1) a ∧ X .expression a = some b ∧ WsRun S b z ∧ S[z]? = some 125 ∧ y = z + 1

theorem exprAt_of {x y Γ Γ' cs} (h : MatchT grammar S X (.ref 64) x Γ (some (y, Γ', cs))) : ExprAt S X x y := by
  obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h
  rw [r64] at hb; cases hb
  cases r' with
  | none => cases hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases hr
    obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some hm
    obtain ⟨h1', rfl, -⟩ := lit1_some h1
    obtain ⟨_, _, _, _, h3, h4, -⟩ := inv_seq_some h2
    obtain ⟨_, _, _, _, h5, h6, -⟩ := inv_seq_some h4
    obtain ⟨_, _, _, _, h7, h8, -⟩ := inv_seq_some h6
    obtain ⟨h8', rfl, -⟩ := lit1_some h8
    exact ⟨_, _, _, h1', (Pkg09ControlFlow01.ws_some h3.toMatch).1, ext_answer h5, (Pkg09ControlFlow01.ws_some h7.toMatch).1, h8', rfl⟩

/-- The content of a `textarea` from `a` to `b` (sec-raw-text-elements): expression tags, and text
    between them. -/
inductive Area (S : Array Nat) (X : Ext) : Nat → Nat → Forest → Prop
  | nil {a b} : a ≤ b → (∀ m, a ≤ m → m < b → AreaText S m) → Area S X a b []
  | cons {a x y b ts cs} : a ≤ x → (∀ m, a ≤ m → m < x → AreaText S m) → ExprAt S X x y → Area S X y b cs →
      Area S X a b (.node NT.AttributeValueExpression x y ts :: cs)

theorem ws_iff {i Γ r} (h : MatchT grammar S X (.ref 1) i Γ r) :
    (r.isSome = true ↔ WsAt S i) ∧ ∀ p, r = some p → WsRun S i p.1 ∧ i < p.1 := by
  rcases (Pkg00Front01.required_iff i Γ _).mp h.toMatch with ⟨k, hk, hlt, hw⟩ | ⟨hk, hn⟩
  · cases r with
    | none => cases hk
    | some p =>
      simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact ⟨by simp only [Option.isSome_some, true_iff]; exact hw.lt_iff.mp hlt,
        by rintro q ⟨⟩; exact ⟨hw, hlt⟩⟩
  · cases r with
    | none => exact ⟨by simpa using hn, by simp⟩
    | some p => cases hk

theorem gt_not_ws : ¬ Pkg00Front01.WhiteSpace 62 := fun h => by
  have := Pkg09ControlFlow01.isWs_iff.mpr h
  revert this; decide

/-- The rest of the end tag of a `textarea` after its name: `(__ [^>]*)? ">"`. -/
theorem areaEnd_tail {i Γ r} (h : MatchT grammar S X (.seq (.opt (.seq (.ref 1)
    (.star (.cls true [(62, 62)])))) (.lit [62] false)) i Γ r) :
    let P := fun j => (S[i]? = some 62 ∧ j = i + 1) ∨
      (WsAt S i ∧ ∃ g, i < g ∧ (∀ m, i < m → m < g → S[m]? ≠ some 62) ∧ S[g]? = some 62 ∧ j = g + 1)
    (r.isSome = true ↔ ∃ j, P j) ∧ ∀ p, r = some p → P p.1 := by
  intro P
  have inv_opt : ∀ {e i Γ r}, MatchT grammar S X (.opt e) i Γ r →
      (∃ p, MatchT grammar S X e i Γ (some p) ∧ r = some p) ∨ (MatchT grammar S X e i Γ none ∧ r = some (i, Γ, [])) := by
    intro e i Γ r h
    cases h with
    | optOk h => exact .inl ⟨_, h, rfl⟩
    | optNone h => exact .inr ⟨h, rfl⟩
  have gt : ∀ {i Γ r}, MatchT grammar S X (.lit [62] false) i Γ r →
      r = if S[i]? = some 62 then some (i + 1, Γ, []) else none := by
    intro i Γ r h
    rw [inv_lit h, Pkg02Markup02.lit1]; split <;> rfl
  have ngt : ¬ WsAt S i ∨ S[i]? ≠ some 62 := by
    apply Classical.byContradiction
    intro h
    simp only [not_or, Classical.not_not] at h
    obtain ⟨⟨c, hc, hw⟩, h2⟩ := h
    rw [h2] at hc; cases hc; exact gt_not_ws hw
  rcases inv_seq h with ⟨h1, -⟩ | ⟨k, Γ₁, ts, r', h1, h2, rfl⟩
  · rcases inv_opt h1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  have h2 := gt h2
  rcases inv_opt h1 with ⟨p, h3, h4⟩ | ⟨h3, h4⟩
  · cases h4
    obtain ⟨j, Γ₂, t₁, t₂, h5, h6, -⟩ := inv_seq_some h3
    obtain ⟨g1, g2⟩ := ws_iff h5
    have hw : WsAt S i := g1.mp rfl
    obtain ⟨g3, g4⟩ := g2 _ rfl
    obtain ⟨-, g5, g6, g7⟩ := Pkg02Markup02.star_cls h6
    simp only at g4
    have hno : ∀ m, i < m → m < k → S[m]? ≠ some 62 := by
      intro m hm1 hm2
      rcases Nat.lt_or_ge m j with hj | hj
      · obtain ⟨c, hc, hw'⟩ := g3.2.1 m (by omega) hj
        rw [hc]; rintro ⟨⟩; exact gt_not_ws hw'
      · obtain ⟨c, hc, hw'⟩ := g6 m hj hm2
        rw [hc]; rintro ⟨⟩; revert hw'; decide
    subst h2
    by_cases hk : S[k]? = some 62
    · rw [ite_eq_left hk]
      have hP : P (k + 1) := .inr ⟨hw, k, by omega, hno, hk, rfl⟩
      exact ⟨by simpa using ⟨_, hP⟩, by rintro p hp; cases hp; exact hP⟩
    · rw [ite_eq_right hk]
      refine ⟨?_, by simp⟩
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨j', h | ⟨-, g, l1, l2, l3, -⟩⟩
      · exact ngt.elim (fun h' => h' hw) (fun h' => h' h.1)
      · -- the repetition ends at the end of the source text or in front of `>`
        have hkg : k ≤ g := by
          apply Classical.byContradiction
          intro hh; exact hno g l1 (by omega) l3
        rcases Nat.lt_or_eq_of_le hkg with hlt | rfl
        · have := (Array.getElem?_eq_some_iff.mp l3).1
          have hc : S[k]? = some S[k] := Array.getElem?_eq_getElem (by omega)
          have hr := g7 _ hc
          have : S[k] = 62 := by simpa [inRanges, Nat.le_antisymm_iff, and_comm] using hr
          rw [this] at hc; exact hk hc
        · exact hk l3
  · cases h4
    have hw : ¬ WsAt S i := by
      rcases inv_seq h3 with ⟨h5, -⟩ | ⟨j, Γ₂, t₁, r₂, h5, h6, hr⟩
      · intro h; have := (ws_iff h5).1.mpr h; cases this
      · exfalso
        cases r₂ with
        | some _ => cases hr
        | none =>
          generalize hx : Expr.star (.cls true [(62, 62)]) = e at h6
          generalize hy : (none : Option (Nat × Env × Forest)) = r at h6
          clear hr h5 h3 h1 h
          induction h6 with
          | starDone => cases hy
          | starStep _ _ _ ih =>
            rename_i r'' _ _ _
            cases r'' with
            | none => exact ih hx rfl
            | some _ => cases hy
          | _ => cases hx
    subst h2
    by_cases hk : S[i]? = some 62
    · rw [ite_eq_left hk]
      have hP : P (i + 1) := .inl ⟨hk, rfl⟩
      exact ⟨by simpa using ⟨_, hP⟩, by rintro p hp; cases hp; exact hP⟩
    · rw [ite_eq_right hk]
      refine ⟨?_, by simp⟩
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨j', h | ⟨h, -⟩⟩
      · exact hk h.1
      · exact hw h

/-- **The end tag of a `textarea`** (markup.textarea.content): `RegularElementTextareaEnd` matches exactly
    where the regular expression does. -/
theorem areaEnd_iff {b Γ r} (h : MatchT grammar S X (.ref 33) b Γ r) :
    (r.isSome = true ↔ ∃ j, AreaEndAt S b j) ∧ ∀ p, r = some p → AreaEndAt S b p.1 := by
  obtain ⟨e, r₁, hb, hm, rfl⟩ := inv_ref h
  rw [r33] at hb; cases hb
  rw [Option.isSome_map]
  have key : (r₁.isSome = true ↔ ∃ j, AreaEndAt S b j) ∧ ∀ p, r₁ = some p → AreaEndAt S b p.1 := by
    clear h
    rcases inv_seq hm with ⟨h1, rfl⟩ | ⟨k, Γ₁, ts, r₂, h1, h2, rfl⟩
    · refine ⟨?_, by simp⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨j, h2, -⟩
      have := inv_lit h1
      unfold litStep at this; rw [h2] at this; cases this
    · obtain ⟨g1, rfl, rfl, rfl⟩ := lit_some h1
      rcases inv_seq h2 with ⟨h3, rfl⟩ | ⟨k, Γ₁, ts, r₃, h3, h4, rfl⟩
      · refine ⟨?_, by simp⟩
        simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨j, -, h5, -⟩
        have := inv_lit h3
        unfold litStep at this
        rw [show litAt S true [116, 101, 120, 116, 97, 114, 101, 97] (b + [60, 47].length) = true from h5] at this
        cases this
      · obtain ⟨g2, rfl, rfl, rfl⟩ := lit_some h3
        obtain ⟨t1, t2⟩ := areaEnd_tail h4
        rw [Option.isSome_map, Option.isSome_map, t1]
        constructor
        · constructor
          · rintro ⟨j, h⟩; exact ⟨j, g1, g2, h⟩
          · rintro ⟨j, -, -, h⟩; exact ⟨j, h⟩
        · intro p hp
          cases r₃ with
          | none => cases hp
          | some q => cases hp; exact ⟨g1, g2, t2 _ rfl⟩
  refine ⟨key.1, ?_⟩
  intro p hp
  cases r₁ with
  | none => cases hp
  | some q => cases hp; exact key.2 q rfl

theorem area_star {a Γ r} (h : MatchT grammar S X (.star (.choice (.ref 64) (.seq (.not (.ref 33))
    (.cls true [(123, 123)])))) a Γ r) : ∀ {b Γ' cs}, r = some (b, Γ', cs) → Area S X a b cs := by
  generalize he : Expr.star (.choice (.ref 64) (.seq (.not (.ref 33)) (.cls true [(123, 123)]))) = e at h
  induction h with
  | starDone => intro b Γ' cs hr; cases hr; exact .nil (Nat.le_refl _) fun m _ _ => by omega
  | @starStep _ i _ _ _ _ r' h _ _ ih =>
    cases he
    intro b Γ' cs hr
    cases r' with
    | none => cases hr
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      cases hr
      have ih := ih rfl rfl
      rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨-, h1⟩
      · cases hq
        obtain ⟨ts, rfl⟩ := ref_some (by decide +kernel) h1
        exact .cons (Nat.le_refl _) (fun m _ _ => by omega) (exprAt_of h1) ih
      · obtain ⟨_, _, _, _, h2, h3, rfl⟩ := inv_seq_some h1
        obtain ⟨r₁, h4, h5⟩ := inv_not h2
        cases r₁ with
        | some _ => cases h5
        | none =>
          cases h5
          obtain ⟨rfl, rfl, c, hc, hn⟩ := cls_some h3
          have ht : AreaText S i := by
            refine ⟨⟨c, hc, ?_⟩, fun j hj => ?_⟩
            · rintro rfl; revert hn; decide
            · have := (areaEnd_iff h4).1.mpr ⟨j, hj⟩; cases this
          have ext : ∀ {x}, i + 1 ≤ x → (∀ m, i + 1 ≤ m → m < x → AreaText S m) →
              ∀ m, i ≤ m → m < x → AreaText S m := by
            intro x _ h m h1 h2
            rcases Nat.lt_or_ge i m with hk | hk
            · exact h m hk h2
            · rw [show m = i by omega]; exact ht
          cases ih with
          | nil h1 h2 => exact .nil (by omega) (ext h1 h2)
          | cons h1 h2 h3 h4 => exact .cons (by omega) (ext h1 h2) h3 h4
  | _ => cases he

/-! ## The rest of an element -/

/-- Why the content of an element with the name `w` ends at `t`, and where the element ends
    (sec-elements-syntax, sec-implicitly-closed-elements): its own end tag; or, without consuming it,
    the end tag of another element; or a start tag that closes it. In the last case `O` holds, which says
    that `RegularElementOmittedEnd` matches the element too. -/
inductive End (O : Prop) (S : Array Nat) (w : List Nat) (t : Nat) : Nat → Forest → Prop
  | endTag {g us} : EndTagAt S t w g → End O S w t (g + 1) [.node NT.EndTag t (g + 1) us]
  | otherEndTag : S[t]? = some 60 → S[t + 1]? = some 47 → endName S t ≠ w →
      End O S w t t [.node NT.RegularElementMismatchedEnd t t []]
  | startTag {c} : TagAt S t c → closesByStartTag w c = true → O → End O S w t t []

/-- A name of an element whose content is read as nodes (sec-elements-syntax): not that of a void
    element, a raw text element or a `textarea`. -/
def Normal (w : List Nat) : Prop :=
  isWord w voidWords = false ∧ isWord w rawWords = false ∧ w ≠ Pkg02Markup02.textarea

/-- **What follows the start tag of a regular element** with the name `w`, where the start tag ends in
    front of `/>` or `>` at `m`, up to the end `j` of the element; the forest is that of the children of
    its node after the tag name and the start tag. -/
inductive Body (O : Prop) (S : Array Nat) (X : Ext) (w : List Nat) (m : Nat) : Nat → Forest → Prop
  /-- a self-closing element (sec-self-closing-tags) -/
  | self : S[m]? = some 47 → S[m + 1]? = some 62 → Body O S X w m (m + 2) []
  /-- a void element (sec-void-elements) -/
  | void : isWord w voidWords = true → S[m]? = some 62 → Body O S X w m (m + 1) []
  /-- a nested raw text element (sec-raw-text-elements) -/
  | raw {t} : isWord w rawWords = true → S[m]? = some 62 → m + 1 ≤ t → litAt S false (rawClose w) t = true →
      (∀ x, m + 1 ≤ x → x < t → litAt S false (rawClose w) x = false) → Body O S X w m (t + w.length + 3) []
  /-- a `textarea` (sec-raw-text-elements) -/
  | area {t j ts us} : w = Pkg02Markup02.textarea → S[m]? = some 62 → Area S X (m + 1) t ts → AreaEndAt S t j →
      Body O S X w m j [.node NT.RegularElementTextareaContent (m + 1) t ts, .node NT.RegularElementTextareaEnd t j us]
  /-- every other element -/
  | content {k t j ts us} : Normal w → S[m]? = some 62 → contentAlts.contains (.nt k) = true →
      Kids S X w false (m + 1) t ts → End O S w t j us → Body O S X w m j (.node k (m + 1) t ts :: us)

/-! ## The theorems on the productions -/

/-- `"/>" / ">" body` (sec-self-closing-tags). -/
theorem selfOr_match {body : Expr} {m Γ j Γ' cs} (h : MatchT grammar S X (selfOr body) m Γ (some (j, Γ', cs))) :
    (S[m]? = some 47 ∧ S[m + 1]? = some 62 ∧ j = m + 2 ∧ cs = []) ∨
      (S[m]? = some 62 ∧ MatchT grammar S X body (m + 1) Γ (some (j, Γ', cs))) := by
  rcases inv_choice h with ⟨p, h1, hp⟩ | ⟨-, h1⟩
  · cases hp
    obtain ⟨h2, rfl, -, rfl⟩ := lit_some h1
    obtain ⟨h3, h4⟩ := Pkg09ControlFlow01.litAt_cons.mp h2
    exact .inl ⟨h3, (Pkg09ControlFlow01.litAt_cons.mp h4).1, rfl, rfl⟩
  · obtain ⟨_, _, _, _, h2, h3, rfl⟩ := inv_seq_some h1
    obtain ⟨h4, rfl, rfl⟩ := lit1_some h2
    cases env_lit h2
    exact .inr ⟨h4, h3⟩

/-- The name in a lookahead of an alternative is that of the element. -/
theorem guard_at {L : Expr} {ls} (hL : words L = some ls) (hok : wordsOk ls = true) {i Γ j Γ' ts} {w : List Nat}
    (h : MatchT grammar S X (.and (tagGuard L)) i Γ (some (j, Γ', ts))) (x : TagAt S i w) :
    isWord w ls = true ∧ j = i ∧ Γ' = Γ ∧ ts = [] := by
  obtain ⟨r, h1, h2⟩ := inv_and h
  cases r with
  | none => cases h2
  | some p => cases h2; exact ⟨(tag_guard_at hL hok h1 x).mp rfl, rfl, rfl, rfl⟩

/-- The same where the literals are a nonterminal of their own (`RegularElementVoidName`,
    `RegularElementRawTextName`). -/
theorem guard_ref {k : Nat} {L : Expr} {ls} (hk : grammar.rules[k]? = some (.seq L (.ref 23)))
    (hL : words L = some ls) (hok : wordsOk ls = true) {i Γ j Γ' ts} {w : List Nat}
    (h : MatchT grammar S X (.and (.seq (.lit [60] false) (.ref k))) i Γ (some (j, Γ', ts))) (x : TagAt S i w) :
    isWord w ls = true ∧ j = i ∧ Γ' = Γ ∧ ts = [] := by
  obtain ⟨r, h1, h2⟩ := inv_and h
  cases r with
  | none => cases h2
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases h2
    obtain ⟨_, _, _, _, h3, h4, -⟩ := inv_seq_some h1
    obtain ⟨-, rfl, -⟩ := lit1_some h3
    obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h4
    rw [hk] at hb; cases hb
    cases r' with
    | none => cases hr
    | some q => exact ⟨((word_guard hL hok hm).1 w x.name x.chars x.stop).mp rfl, rfl, rfl, rfl⟩

theorem fam_facts {f : Expr × Nat × Nat} (hf : f ∈ fams) : ∃ ps, words f.1 = some ps ∧ wordsOk ps = true ∧
    grammar.rules[f.2.1]? = some (.star (.seq (.not (.ref f.2.2)) (.seq (.star (.ref 44)) (.ref 16)))) ∧
    grammar.hidden f.2.1 = false ∧ contentAlts.contains (.nt f.2.1) = true := by
  have hk := List.all_eq_true.mp fams_ok f hf
  unfold famOk at hk
  split at hk
  · rename_i ps cs hps _
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
    exact ⟨ps, hps, hk.1.1.1.1.1.1, hk.1.1.1.2, hk.1.1.2, hk.1.2⟩
  · cases hk

theorem fam_normal {f : Expr × Nat × Nat} (hf : f ∈ fams) {w : List Nat}
    (hw : isWord w ((words f.1).getD []) = true) : Normal w := by
  have h := List.all_eq_true.mp closable_own.2.1 f hf
  have hk := List.all_eq_true.mp fams_ok f hf
  unfold famOk at hk
  split at hk
  · rename_i ps cs hps _
    rw [hps, Option.getD_some] at hw h
    simp only [Bool.and_eq_true] at hk
    have hw := (isWord_plain (List.all_eq_true.mpr fun x hx => by
      have := List.all_eq_true.mp hk.2 x hx; simp only [Bool.and_eq_true] at this; exact this.1.1)).mp hw
    have := List.all_eq_true.mp h _ hw
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · cases hk

/-- The content of a closable element and its nodes. -/
theorem fam_content {f : Expr × Nat × Nat} (hf : f ∈ fams) {w : List Nat}
    (hw : isWord w ((words f.1).getD []) = true) {a Γ b Γ' cs}
    (h : MatchT grammar S X (.ref f.2.1) a Γ (some (b, Γ', cs))) :
    ∃ ts, cs = [.node f.2.1 a b ts] ∧ Kids S X w false a b ts := by
  obtain ⟨ps, -, -, h3, h4, -⟩ := fam_facts hf
  obtain ⟨e, r', hb, hm, hr⟩ := inv_ref h
  rw [h3] at hb; cases hb
  cases r' with
  | none => cases hr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    cases hr
    exact ⟨p3, by simp [Grammar.node, h4], closable_kids hf hw hm rfl⟩

/-- The element ends in front of a start tag that closes it. -/
theorem closed_end {f : Expr × Nat × Nat} (hf : f ∈ fams) {w : List Nat}
    (hw : isWord w ((words f.1).getD []) = true) {t Γ j Γ' cs}
    (h : MatchT grammar S X (.and (.ref f.2.2)) t Γ (some (j, Γ', cs))) :
    j = t ∧ cs = [] ∧ ∃ c, TagAt S t c ∧ closesByStartTag w c = true := by
  obtain ⟨r, h1, h2⟩ := inv_and h
  cases r with
  | none => cases h2
  | some p => cases h2; exact ⟨rfl, rfl, (closedBy_iff hf hw h1).mp rfl⟩

theorem otherEnd {O : Prop} {t : Nat} {w : List Nat} (hw : ∀ c ∈ w, isNameEnd c = false) {Γ j Γ' cs}
    (h : MatchT grammar S X (.ref 31) t ((0, w) :: Γ) (some (j, Γ', cs))) : End O S w t j cs := by
  obtain ⟨h1, h2⟩ := mismatch_iff hw h
  cases h2 _ rfl
  obtain ⟨h3, h4, h5⟩ := h1.mp rfl
  exact .otherEndTag h3 h4 h5

theorem ownEnd {O : Prop} {t : Nat} {w : List Nat} (hw : ∀ c ∈ w, isNameEnd c = false) {Γ j Γ' cs}
    (h : MatchT grammar S X (.ref 24) t ((0, w) :: Γ) (some (j, Γ', cs))) : End O S w t j cs := by
  obtain ⟨g, h1, rfl, us, rfl⟩ := endTag_match hw h
  exact .endTag h1

/-- The names of the last alternative of `RegularElement` have no alternative of their own. -/
theorem excluded_none {i : Nat} {w : List Nat} (x : TagAt S i w) {Γ : Env}
    (h : MatchT grammar S X (.ref 28) (i + 1) Γ none) : Normal w ∧ closable w = false := by
  obtain ⟨e, r', hb, hm, hr⟩ := inv_ref h
  rw [r28, excluded_rule.1] at hb; cases hb
  cases r' with
  | some _ => cases hr
  | none =>
    have nx : ∀ {x y : Expr} {i Γ}, MatchT grammar S X (.choice x y) i Γ none →
        MatchT grammar S X x i Γ none ∧ MatchT grammar S X y i Γ none := by
      intro x y i Γ h
      rcases inv_choice h with ⟨_, _, h⟩ | h
      · cases h
      · exact h
    have ref : ∀ {k : Nat} {e}, grammar.rules[k]? = some e → MatchT grammar S X (.ref k) (i + 1) Γ none →
        MatchT grammar S X e (i + 1) Γ none := by
      intro k e he h
      obtain ⟨e', r', hb, hm, hr⟩ := inv_ref h
      rw [he] at hb; cases hb
      cases r' with
      | none => exact hm
      | some _ => cases hr
    have h1 := (nx (nx (nx hm).2).2).2
    have h2 := (nx h1).1
    have h3 := (nx (nx h1).2).1
    have h4 := (nx (nx h1).2).2
    have g : ∀ {L ls}, words L = some ls → wordsOk ls = true →
        MatchT grammar S X (.seq L (.ref 23)) (i + 1) Γ none → isWord w ls = false := by
      intro L ls hL hok h
      have := (word_guard hL hok h).1 w x.name x.chars x.stop
      cases hh : isWord w ls with
      | false => rfl
      | true => have := this.mpr hh; cases this
    have h5 := g excluded_rule.2.1 excluded_rule.2.2 h4
    refine ⟨⟨g void_rule.2.1 void_rule.2.2 (ref (by rw [r26, void_rule.1]) h2),
      g raw_rule.2.1 raw_rule.2.2 (ref (by rw [r27, raw_rule.1]) h3), ?_⟩, ?_⟩
    · rintro rfl
      have : isWord Pkg02Markup02.textarea ownWords = true := by decide +kernel
      rw [this] at h5; cases h5
    · cases hc : closable w with
      | false => rfl
      | true => rw [closable_isOwn hc] at h5; cases h5

/-- `RegularElementOmittedEnd` does not fail at `i`. -/
def Omits (S : Array Nat) (X : Ext) (i : Nat) : Prop := ∀ Γ, ¬ MatchT grammar S X (.ref NT.RegularElementOmittedEnd) i Γ none

/-- The tag name is read by `ElementName` (sec-elements-syntax). -/
theorem name_of {i : Nat} {w : List Nat} (x : TagAt S i w) (Δ : Env) : ∃ ts,
    MatchT grammar S X (.capture 0 (.ref 22)) (i + 1) Δ (some (i + 1 + w.length, (0, w) :: Δ, ts)) := by
  have hr : Pkg15Components01.Run S (isNameEnd · = false) (i + 1) (i + 1 + w.length) := by
    intro r h1 h2
    have := litAt_get.mp x.name (r - (i + 1)) (by omega)
    rw [show i + 1 + (r - (i + 1)) = r by omega, List.getElem?_eq_getElem (by omega)] at this
    exact ⟨_, this, x.chars _ (List.getElem_mem _)⟩
  have hl := List.length_pos_iff.mpr x.ne
  have h := Pkg15Components01.name_of_run (X := X) (Γ := Δ) (by omega) hr x.stop
  obtain ⟨r', h1, h2⟩ := (Match.capture (x := 0) h).toMatchT
  cases r' with
  | none => cases h2
  | some p =>
    obtain ⟨p1, p2, p3⟩ := p
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have : slice S (i + 1) (i + 1 + w.length) = w := Pkg02Markup02.slice_lit x.name rfl
    rw [this] at h1
    exact ⟨p3, h1⟩

theorem lit1_ok {c i : Nat} (h : S[i]? = some c) (Δ : Env) : MatchT grammar S X (.lit [c] false) i Δ (some (i + 1, Δ, [])) := by
  have hm : MatchT grammar S X (.lit [c] false) i Δ _ := .lit
  rw [Pkg02Markup02.lit1, ite_eq_left h] at hm; exact hm

/-- `opening tail` does at an element what `tail` does after its start tag. -/
theorem opening_of {tail : Expr} {i m : Nat} {w : List Nat} {ts : Forest} (x : TagAt S i w)
    (hs : ∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, ts)))
    {Δ : Env} {r} (h : MatchT grammar S X tail m ((0, w) :: Δ) r) :
    ∃ r', MatchT grammar S X (opening tail) i Δ r' ∧ strip r' = strip r := by
  obtain ⟨us, hn⟩ := name_of (X := X) x Δ
  refine ⟨_, .seqOk (lit1_ok x.lt Δ) (.seqOk hn (.seqOk (hs _) h)), ?_⟩
  cases r <;> rfl

theorem guard_of {L : Expr} {ls} (hL : words L = some ls) (hok : wordsOk ls = true) {i Δ} {w : List Nat}
    (x : TagAt S i w) (hw : isWord w ls = true) {r} (h : MatchT grammar S X (tagGuard L) i Δ r) : r.isSome = true :=
  (tag_guard_at hL hok h x).mpr hw

theorem alts_none {e : Expr} : ∀ {i Γ}, MatchT grammar S X e i Γ none → ∀ a ∈ alts e, MatchT grammar S X a i Γ none := by
  induction e with
  | choice a b _ ih =>
    intro i Γ h x hx
    rcases inv_choice h with ⟨_, _, h⟩ | ⟨h1, h2⟩
    · cases h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact ih h2 x hx
  | _ => intro i Γ h x hx; cases List.mem_singleton.mp hx; exact h

/-- An element that ends in front of a start tag that closes it is matched by
    `RegularElementOmittedEnd` (sec-implicitly-closed-elements). -/
theorem omits {f : Expr × Nat × Nat} (hf : f ∈ fams) {i m t : Nat} {w : List Nat}
    (hw : isWord w ((words f.1).getD []) = true) (x : TagAt S i w) {ts : Forest}
    (hs : ∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, ts)))
    (hg : S[m]? = some 62) {Γ₁ Γ₂ Γ₃ us j Γ₄ vs} (hc : MatchT grammar S X (.ref f.2.1) (m + 1) Γ₁ (some (t, Γ₂, us)))
    (hl : MatchT grammar S X (.and (.ref f.2.2)) t Γ₃ (some (j, Γ₄, vs))) {Δ}
    (hn : MatchT grammar S X (.ref NT.RegularElementOmittedEnd) i Δ none) : False := by
  obtain ⟨b, r', hb, hm, hr⟩ := inv_ref hn
  rw [show grammar.rules[NT.RegularElementOmittedEnd]? = some rule44 from r44] at hb; cases hb
  cases r' with
  | some _ => cases hr
  | none =>
    have h1 := alts_none hm (omitAlt f) (by rw [omitted_alts]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
    have hlt : f.2.1 ≠ NT.EndTag ∧ f.2.1 ≠ NT.RegularElementMismatchedEnd ∧ f.2.2 ≠ NT.EndTag ∧ f.2.2 ≠ NT.RegularElementMismatchedEnd := by
      have := List.all_eq_true.mp (show fams.all (fun f => f.2.1 != 24 && f.2.1 != 31 && f.2.2 != 24 && f.2.2 != 31) = true by decide) f hf
      simp only [Bool.and_eq_true, bne_iff_ne] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    have h2 := ref_env ⟨hlt.1, hlt.2.1⟩ hc ((0, w) :: Δ)
    obtain ⟨r₁, h3, h4⟩ := inv_and hl
    cases r₁ with
    | none => cases h4
    | some p =>
      have h5 := ref_env ⟨hlt.2.2.1, hlt.2.2.2⟩ h3 ((0, w) :: Δ)
      obtain ⟨r₂, h6, h7⟩ := opening_of x hs (MatchT.seqOk (lit1_ok hg ((0, w) :: Δ)) (.seqOk h2 (.and h5)))
      obtain ⟨ps, f1, f2, -⟩ := fam_facts hf
      rcases inv_seq h1 with ⟨h8, -⟩ | ⟨_, _, _, r₃, h8, h9, hr⟩
      · obtain ⟨r₄, h10, h11⟩ := inv_and h8
        cases r₄ with
        | some _ => cases h11
        | none => have := guard_of f1 f2 x (by rw [f1] at hw; exact hw) h10; cases this
      · obtain ⟨rfl, rfl, rfl⟩ := and_some h8
        cases r₃ with
        | some _ => cases hr
        | none =>
          cases h9.det h6
          cases h7

/-- **Regular elements** (sec-elements-syntax, markup.element.syntax): what `RegularElement` matches from
    `i` to `j` is `<`, a tag name, a start tag and the rest of the element as `Body` describes it. -/
theorem regular_body {i Γ j Γ' cs} (h : MatchT grammar S X rule25 i Γ (some (j, Γ', cs))) :
    ∃ w m ts us, TagAt S i w ∧
      cs = .node NT.ElementName (i + 1) (i + 1 + w.length) [] :: .node NT.StartTag (i + 1 + w.length) m ts :: us ∧
      (∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ
        (some (m, Δ, [.node NT.StartTag (i + 1 + w.length) m ts]))) ∧ Body (Omits S X i) S X w m j us := by
  obtain ⟨a, ha, hm⟩ := alts_some h
  rw [regular_alts] at ha
  clear h
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | ⟨f, hf, rfl⟩ | rfl
  · obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hm
    obtain ⟨rfl, rfl, rfl⟩ := and_some h1
    obtain ⟨w, m, ts, us, x, rfl, h3, h4⟩ := opening_match h2
    refine ⟨w, m, ts, us, x, rfl, h3, ?_⟩
    have hw := (guard_ref (by rw [r26, void_rule.1]) void_rule.2.1 void_rule.2.2 h1 x).1
    obtain ⟨_, _, _, _, h5, h6, rfl⟩ := inv_seq_some h4
    obtain ⟨h7, rfl, rfl⟩ := lit1_some h6
    generalize hr : some (_, _, _) = r at h5
    cases h5 with
    | optOk h =>
      cases hr
      obtain ⟨h8, rfl, rfl⟩ := lit1_some h
      exact .self h8 h7
    | optNone h => cases hr; exact .void hw h7
  · obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hm
    obtain ⟨rfl, rfl, rfl⟩ := and_some h1
    obtain ⟨w, m, ts, us, x, rfl, h3, h4⟩ := opening_match h2
    refine ⟨w, m, ts, us, x, rfl, h3, ?_⟩
    have hw := (guard_ref (by rw [r27, raw_rule.1]) raw_rule.2.1 raw_rule.2.2 h1 x).1
    rcases selfOr_match h4 with ⟨h5, h6, rfl, rfl⟩ | ⟨h5, h6⟩
    · exact .self h5 h6
    · obtain ⟨t, _, _, _, h7, h8, rfl⟩ := inv_seq_some h6
      obtain ⟨h9, rfl, rfl, h10⟩ := star_until h7 rfl
      obtain ⟨h11, h12⟩ := rawEnd_iff h8
      obtain ⟨h13, h14⟩ := h12 _ rfl
      simp only at h13 h14
      subst h13 h14
      refine .raw hw h5 h9 (h11.mp rfl) fun y h15 h16 => ?_
      cases hl : litAt S false (rawClose w) y with
      | false => rfl
      | true => have := (rawEnd_iff (h10 y h15 h16)).1.mpr hl; cases this
  · obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hm
    obtain ⟨rfl, rfl, rfl⟩ := and_some h1
    obtain ⟨w, m, ts, us, x, rfl, h3, h4⟩ := opening_match h2
    refine ⟨w, m, ts, us, x, rfl, h3, ?_⟩
    have hw := (guard_at (ls := [(Pkg02Markup02.textarea, false)]) rfl (by decide) h1 x).1
    have hw : w = Pkg02Markup02.textarea := by simpa [isWord] using hw
    rcases selfOr_match h4 with ⟨h5, h6, rfl, rfl⟩ | ⟨h5, h6⟩
    · exact .self h5 h6
    · obtain ⟨t, _, _, _, h7, h8, rfl⟩ := inv_seq_some h6
      obtain ⟨u, rfl⟩ := ref_some (by decide +kernel) h8
      have h9 := (areaEnd_iff h8).2 _ rfl
      obtain ⟨e, r', hb, hm', hr⟩ := inv_ref h7
      rw [r32] at hb; cases hb
      cases r' with
      | none => cases hr
      | some p =>
        obtain ⟨p1, p2, p3⟩ := p
        cases hr
        rw [show grammar.node 32 (m + 1) p1 p3 = [.node 32 (m + 1) p1 p3] by
          simp [Grammar.node, show grammar.hidden 32 = false by decide +kernel]]
        exact .area hw h5 (area_star hm' rfl) h9
  · obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hm
    obtain ⟨rfl, rfl, rfl⟩ := and_some h1
    obtain ⟨w, m, ts, us, x, rfl, h3, h4⟩ := opening_match h2
    refine ⟨w, m, ts, us, x, rfl, h3, ?_⟩
    obtain ⟨ps, f1, f2, -, -, f5⟩ := fam_facts hf
    have hw := (guard_at f1 f2 h1 x).1
    have hw : isWord w ((words f.1).getD []) = true := by rw [f1]; exact hw
    rcases selfOr_match h4 with ⟨h5, h6, rfl, rfl⟩ | ⟨h5, h6⟩
    · exact .self h5 h6
    · obtain ⟨t, _, _, _, h7, h8, rfl⟩ := inv_seq_some h6
      cases env_ref h7
      obtain ⟨ks, rfl, h9⟩ := fam_content hf hw h7
      refine .content (fam_normal hf hw) h5 f5 h9 ?_
      rcases inv_choice h8 with ⟨p, h, hp⟩ | ⟨-, h⟩
      · cases hp; exact ownEnd x.chars h
      · rcases inv_choice h with ⟨p, h, hp⟩ | ⟨-, h⟩
        · cases hp
          obtain ⟨rfl, rfl, c, h10, h11⟩ := closed_end hf hw h
          refine .startTag h10 h11 fun Δ hn => ?_
          exact omits hf hw x h3 h5 h7 h hn
        · exact otherEnd x.chars h
  · obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hm
    have h1' := h1
    obtain ⟨hlt, rfl, rfl⟩ := lit1_some h1
    cases env_lit h1
    obtain ⟨_, _, _, _, h3, h4, rfl⟩ := inv_seq_some h2
    obtain ⟨r₁, h5, h6⟩ := inv_not h3
    cases r₁ with
    | some _ => cases h6
    | none =>
      cases h6
      have hop := opening_match (MatchT.seqOk h1' h4)
      obtain ⟨w, m, ts, us, x, h7, h8, h9⟩ := hop
      refine ⟨w, m, ts, us, x, h7, h8, ?_⟩
      obtain ⟨g1, g2⟩ := excluded_none x h5
      rcases selfOr_match h9 with ⟨h10, h11, rfl, rfl⟩ | ⟨h10, h11⟩
      · exact .self h10 h11
      · obtain ⟨t, _, _, _, h12, h13, rfl⟩ := inv_seq_some h11
        cases env_ref h12
        obtain ⟨-, _, ks, rfl, hm⟩ := ref_vis r15 (by decide +kernel) h12
        refine .content g1 h10 (by decide +kernel) (fragment_kids g2 hm rfl) ?_
        rcases inv_choice h13 with ⟨p, h, hp⟩ | ⟨-, h⟩
        · cases hp; exact ownEnd x.chars h
        · exact otherEnd x.chars h

/-- **Elements whose end tag is omitted in front of a start tag that closes them**
    (sec-implicitly-closed-elements): what `RegularElementOmittedEnd` matches from `i` to `t`. -/
theorem omitted_body {i Γ j Γ' cs} (h : MatchT grammar S X rule44 i Γ (some (j, Γ', cs))) :
    ∃ w m ts k ks c, TagAt S i w ∧
      cs = [.node NT.ElementName (i + 1) (i + 1 + w.length) [], .node NT.StartTag (i + 1 + w.length) m ts,
        .node k (m + 1) j ks] ∧
      (∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ
        (some (m, Δ, [.node NT.StartTag (i + 1 + w.length) m ts]))) ∧
      Normal w ∧ S[m]? = some 62 ∧ contentAlts.contains (.nt k) = true ∧ Kids S X w false (m + 1) j ks ∧
      TagAt S j c ∧ closesByStartTag w c = true := by
  obtain ⟨a, ha, hm⟩ := alts_some h
  rw [omitted_alts, List.mem_map] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hm
  obtain ⟨rfl, rfl, rfl⟩ := and_some h1
  obtain ⟨w, m, ts, us, x, rfl, h3, h4⟩ := opening_match h2
  obtain ⟨ps, f1, f2, -, -, f5⟩ := fam_facts hf
  have hw := (guard_at f1 f2 h1 x).1
  have hw : isWord w ((words f.1).getD []) = true := by rw [f1]; exact hw
  obtain ⟨_, _, _, _, h5, h6, rfl⟩ := inv_seq_some h4
  obtain ⟨h5', rfl, rfl⟩ := lit1_some h5
  obtain ⟨t, _, _, _, h7, h8, rfl⟩ := inv_seq_some h6
  obtain ⟨ks, rfl, h9⟩ := fam_content hf hw h7
  obtain ⟨rfl, rfl, c, h10, h11⟩ := closed_end hf hw h8
  exact ⟨w, m, ts, f.2.1, ks, c, x, rfl, h3, fam_normal hf hw, h5', f5, h9, h10, h11⟩

end SvelteSyntax.Pkg02Markup03
