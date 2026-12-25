/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: which source texts are read as elements with
  their whole content (sec-elements-syntax, sec-raw-text-elements, sec-implicitly-closed-elements), and
  which are components. `ElementAt` and `NodesAt` describe elements and contents by their text and by
  the nodes in them, one inside the other; `elementAt_accepted` proves that the grammar reads each of
  them so, and `component_accepted` that a source text of such nodes has an abstract syntax. This is the
  converse of `regular_element`, without a hypothesis about a content that the grammar has to match.
-/
import SvelteSyntax.Pkg02Markup03Accept
import SvelteSyntax.Pkg02Markup03Place

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_ref inv_seq inv_choice inv_seq_some inv_not inv_and lit_some lit1_some ref_some
  cls_some alts alts_some end_match TextPlace NameAt)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName)
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)
open SvelteSyntax.Pkg02Markup01 (ReservedStart)
open SvelteSyntax.Errors (hasAt)
open SvelteSyntax.Pkg09ControlFlow01 (r15 r16 r25 r32 r33 r44 r64)

variable {S : Array Nat} {X : Ext}

/-! ## Elements and contents, by their text -/

/-- A `Node` is read from `a` to `k`, wherever it is (sec-fragments-syntax). -/
def Whole (S : Array Nat) (X : Ext) (a k : Nat) : Prop :=
  ∀ Γ, ∃ us, MatchT grammar S X (.ref NT.Node) a Γ (some (k, Γ, us))

/-- The start tag of a regular element with the name `w`, from `i` up to `/>` or `>` at `m`
    (sec-elements-syntax). -/
structure Opens (S : Array Nat) (X : Ext) (i : Nat) (w : List Nat) (m : Nat) : Prop where
  tag : TagAt S i w
  regular : RegularTag S X i
  start : ∃ ts, ∀ Δ, MatchT grammar S X (.ref NT.StartTag) (i + 1 + w.length) Δ (some (m, Δ, ts))

/-- The content of a `textarea` from `a` to `b` (markup.textarea.content): code points other than `{`
    where no end tag begins, and expression tags. -/
inductive AreaTo (S : Array Nat) (X : Ext) (b : Nat) : Nat → Prop
  | done : AreaTo S X b b
  | text {a} : AreaText S a → AreaTo S X b (a + 1) → AreaTo S X b a
  | tag {a k} : ExprAt S X a k → AreaTo S X b k → AreaTo S X b a

mutual
/-- **A regular element from `i` to `j`** (sec-elements-syntax). The last argument says whether a start
    tag that closes the element ends it (sec-closed-by-start-tag). -/
inductive ElementAt (S : Array Nat) (X : Ext) : Nat → Nat → Bool → Prop
  /-- markup.self-closing.empty -/
  | self {i w m} : Opens S X i w m → S[m]? = some 47 → S[m + 1]? = some 62 → ElementAt S X i (m + 2) false
  /-- markup.void.no-content -/
  | void {i w m} : Opens S X i w m → isWord w voidWords = true → S[m]? = some 62 → ElementAt S X i (m + 1) false
  /-- markup.raw-text.content -/
  | raw {i w m t} : Opens S X i w m → isWord w rawWords = true → S[m]? = some 62 → m + 1 ≤ t →
      litAt S false (rawClose w) t = true →
      (∀ x, m + 1 ≤ x → x < t → litAt S false (rawClose w) x = false) → ElementAt S X i (t + w.length + 3) false
  /-- markup.textarea.content -/
  | area {i m t j} : Opens S X i Pkg02Markup02.textarea m → S[m]? = some 62 → AreaTo S X t (m + 1) →
      AreaEndAt S t j → ElementAt S X i j false
  /-- markup.element.syntax, markup.element.end-tag-whitespace: an element with its end tag -/
  | ended {i w m t g} : Opens S X i w m → Normal w → S[m]? = some 62 → NodesAt S X w false (m + 1) t →
      EndTagAt S t w g → ElementAt S X i (g + 1) false
  /-- html.autoclose.end-tag: the element ends in front of an end tag with another name -/
  | other {i w m t} : Opens S X i w m → Normal w → S[m]? = some 62 → NodesAt S X w false (m + 1) t →
      S[t]? = some 60 → S[t + 1]? = some 47 → endName S t ≠ w → ElementAt S X i t false
  /-- html.autoclose.start-tag: the element ends in front of a start tag that closes it -/
  | closed {i w m t c} : Opens S X i w m → Normal w → S[m]? = some 62 → NodesAt S X w false (m + 1) t →
      TagAt S t c → closesByStartTag w c = true → ElementAt S X i t true
/-- **Nodes from `a` to `b` in the content of an element with the name `w`** (sec-implicitly-closed-elements;
    `[]` for a block or the component). At `a`, no start tag that closes `w` may begin, unless the node
    before was itself closed by the start tag at `a` (`prev`); that node is then followed by the element
    of that start tag (html.autoclose.start-tag, html.autoclose.direct-only). -/
inductive NodesAt (S : Array Nat) (X : Ext) : List Nat → Bool → Nat → Nat → Prop
  | done {w a} : NodesAt S X w false a a
  /-- a text, a comment, a tag, a block, a component or a special element -/
  | node {w prev a k b} : (prev = false → Open S w a) → Whole S X a k →
      (∀ v, TagAt S a v → closable v = false) → NodesAt S X w false k b → NodesAt S X w prev a b
  /-- a regular element -/
  | element {w prev a k c b} : (prev = false → Open S w a) → ElementAt S X a k c →
      NodesAt S X w c k b → NodesAt S X w prev a b
end

/-! ## The leaves -/

theorem whole_of {a k : Nat} (h : ∀ Γ, Match grammar S X (.ref NT.Node) a Γ (some (k, Γ))) : Whole S X a k := by
  intro Γ
  obtain ⟨r, h1, h2⟩ := (h Γ).toMatchT
  cases r with
  | none => cases h2
  | some p => obtain ⟨p1, p2, p3⟩ := p; cases h2; exact ⟨_, h1⟩

/-- **text.syntax.delimiters**: a longest run without `<` and `{` is a node (`text_accepted`). -/
theorem whole_text {a k : Nat} (h : TextPlace S a k) : Whole S X a k := whole_of fun Γ => text_accepted h Γ

/-- **markup.comment.syntax**: `<!--` up to the first `-->` is a node (`comment_accepted`). -/
theorem whole_comment {i k : Nat} (h1 : hasAt S i "<!--" = true) (h2 : i + 4 ≤ k) (h3 : hasAt S k "-->" = true)
    (h4 : ∀ m, i + 4 ≤ m → m < k → hasAt S m "-->" = false) : Whole S X i (k + 3) :=
  whole_of fun Γ => comment_accepted h1 h2 h3 h4 Γ

/-- **markup.expression-tag.syntax**: an expression in braces is a node (`expressionTag_accepted`). -/
theorem whole_expression (hX : ExtSound External.mayBeEmpty S X) {i a b z : Nat} (hi : S[i]? = some 123)
    (hw : WsRun S (i + 1) a) (hr : ¬ ReservedStart S a) (he : X .expression a = some b) (hw' : WsRun S b z)
    (hz : S[z]? = some 125) (hd : ∀ b' z', X .lexicalDeclaration a = some b' → WsRun S b' z' → S[z']? ≠ some 125) :
    Whole S X i (z + 1) := fun Γ => ⟨_, expressionTag_accepted hX hi hw hr he hw' hz hd Γ⟩

theorem matchT_none {e : Expr} {i : Nat} {Γ : Env} (h : Match grammar S X e i Γ none) : MatchT grammar S X e i Γ none := by
  obtain ⟨r, h, hr⟩ := h.toMatchT
  cases r with
  | none => exact h
  | some _ => cases hr

/-- No node begins at `</`. -/
theorem no_node_end (hX : ExtSound External.mayBeEmpty S X) {t : Nat} (h1 : S[t]? = some 60) (h2 : S[t + 1]? = some 47)
    (Γ : Env) : MatchT grammar S X (.ref 16) t Γ none := by
  have fails : ∀ {e : Expr}, Pkg02Markup01.evalKnown grammar (fun _ _ => false) (Pkg02Markup01.knownText [60, 47] false) 60 e 0 = some none →
      MatchT grammar S X e t Γ none := fun h =>
    matchT_none (Pkg02Markup01.fails_of_text hX (Pkg02Markup01.text_two h1 h2) 60 h Γ)
  have ht := Nat.le_of_lt (size_of h1)
  have component : MatchT grammar S X (.ref 117) t Γ none := by
    obtain ⟨r, hr⟩ := ref_total hX Pkg09ControlFlow01.r117 ht Γ
    cases r with
    | none => exact hr
    | some p =>
      obtain ⟨b, r', hb, hm, hr'⟩ := inv_ref hr
      rw [Pkg09ControlFlow01.r117] at hb; cases hb
      cases r' with
      | none => cases hr'
      | some q =>
        obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨_, _, _, _, g1, g2, -⟩ := inv_seq_some hm
        obtain ⟨-, rfl, -⟩ := lit1_some g1
        obtain ⟨_, _, _, _, g3, g4, -⟩ := inv_seq_some g2
        obtain ⟨rfl, -, -⟩ := and_some g3
        obtain ⟨_, _, _, _, g5, -, -⟩ := inv_seq_some g4
        obtain ⟨r, g6, g7⟩ := Pkg02Markup02.inv_capture g5
        cases r with
        | none => cases g7
        | some p =>
          obtain ⟨p1, p2, p3⟩ := p
          obtain ⟨-, g8, g9, -⟩ := Pkg02Markup02.name_match g6
          obtain ⟨d, hd, hn⟩ := g9 (t + 1) (Nat.le_refl _) g8
          rw [h2] at hd; cases hd; exact absurd hn (by decide)
  have regular : MatchT grammar S X (.ref 25) t Γ none := by
    obtain ⟨r, hr⟩ := ref_total hX r25 ht Γ
    cases r with
    | none => exact hr
    | some p =>
      obtain ⟨b, r', hb, hm, hr'⟩ := inv_ref hr
      rw [r25] at hb; cases hb
      cases r' with
      | none => cases hr'
      | some q =>
        obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨w, _, _, _, x, _⟩ := regular_body hm
        exact absurd h2 x.second
  exact .ref (r := none) r16 (.choiceNext (fails (by decide +kernel)) (.choiceNext (fails (by decide +kernel))
    (.choiceNext (.ref (r := none) Pkg09ControlFlow01.r21 (.choiceNext (fails (by decide +kernel)) (.choiceNext (fails (by decide +kernel))
      (.choiceNext component regular)))) (.choiceNext (fails (by decide +kernel)) (.choiceNext (fails (by decide +kernel))
        (fails (by decide +kernel)))))))

/-- What fails at the end of the source text. -/
theorem fails_out (hX : ExtSound External.mayBeEmpty S X) {i : Nat} (hi : S.size ≤ i) {e : Expr} (n : Nat)
    (h : Pkg02Markup01.evalKnown grammar (fun _ _ => false) (Pkg02Markup01.knownText [] true) n e 0 = some none) (Γ : Env) :
    MatchT grammar S X e i Γ none := by
  have hK : Pkg02Markup01.Agrees S i (Pkg02Markup01.knownText [] true) := by
    intro o
    exact Array.getElem?_eq_none (by omega)
  exact matchT_none (Pkg02Markup01.evalKnown_sound hX hK (by simp) n e 0 Γ none h)

/-- An element that a start tag closes begins with a start tag of a closable element. -/
theorem omitted_tag {a : Nat} {Γ : Env} {p} (h : MatchT grammar S X (.ref 44) a Γ (some p)) :
    ∃ f ∈ fams, ∃ v m k, TagAt S a v ∧ isWord v ((words f.1).getD []) = true ∧
      (∃ ts, ∀ Δ, MatchT grammar S X (.ref NT.StartTag) (a + 1 + v.length) Δ (some (m, Δ, ts))) ∧ S[m]? = some 62 ∧
      (∃ ts Δ Δ', MatchT grammar S X (.ref f.2.1) (m + 1) Δ (some (k, Δ', ts))) ∧ p.1 = k ∧
      ∃ c, TagAt S k c ∧ closesByStartTag v c = true := by
  obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h
  rw [r44] at hb; cases hb
  cases r' with
  | none => cases hr
  | some q =>
    obtain ⟨q1, q2, q3⟩ := q
    obtain ⟨x, hx, hm⟩ := alts_some hm
    rw [omitted_alts, List.mem_map] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some hm
    obtain ⟨rfl, rfl, rfl⟩ := and_some h1
    obtain ⟨v, m, ts, _, x, -, hs, h3⟩ := opening_match h2
    obtain ⟨ps, f1, f2, -⟩ := fam_facts hf
    have hv : isWord v ((words f.1).getD []) = true := by rw [f1]; exact (guard_at f1 f2 h1 x).1
    obtain ⟨_, _, _, _, h4, h5, -⟩ := inv_seq_some h3
    obtain ⟨h4', rfl, -⟩ := lit1_some h4
    obtain ⟨k, _, _, _, h6, h7, -⟩ := inv_seq_some h5
    obtain ⟨r, h8, h9⟩ := inv_and h7
    cases r with
    | none => cases h9
    | some _ =>
      cases h9
      cases hr
      exact ⟨f, hf, v, m, _, x, hv, ⟨_, hs⟩, h4', ⟨_, _, _, h6⟩, rfl, (closedBy_iff hf hv h8).mp rfl⟩

theorem no_omitted (hX : ExtSound External.mayBeEmpty S X) {a : Nat} (ha : a ≤ S.size)
    (h : ∀ v, TagAt S a v → closable v = false) (Γ : Env) : MatchT grammar S X (.ref 44) a Γ none := by
  obtain ⟨r, hr⟩ := ref_total hX r44 ha Γ
  cases r with
  | none => exact hr
  | some p =>
    obtain ⟨f, hf, v, _, _, x, hv, _⟩ := omitted_tag hr
    have := h v x
    rw [(fam_word hf hv).1] at this; cases this

/-! ## The contents -/

/-- The content of an element with the name `w` can end at `b`: a start tag that closes the element is
    there, or no start tag and no node. -/
def Halts (S : Array Nat) (X : Ext) (w : List Nat) (b : Nat) : Prop :=
  b ≤ S.size ∧ (¬ Open S w b ∨ ((∀ c, ¬ TagAt S b c) ∧ ∀ Γ, MatchT grammar S X (.ref 16) b Γ none))

/-- One step of the content of the closable elements `f` (sec-elements-syntax). -/
def step (f : Expr × Nat × Nat) : Expr := .seq (.not (.ref f.2.2)) (.seq (.star (.ref 44)) (.ref 16))

/-- What the grammar does with nodes from `a` to `b`. -/
def Read (S : Array Nat) (X : Ext) (w : List Nat) (prev : Bool) (a b : Nat) : Prop :=
  Halts S X w b →
    (closable w = false → ∀ Γ, ∃ ts, MatchT grammar S X (.star (.ref 16)) a Γ (some (b, Γ, ts))) ∧
    ∀ f ∈ fams, isWord w ((words f.1).getD []) = true →
      (prev = false → ∀ Γ, ∃ ts, MatchT grammar S X (.star (step f)) a Γ (some (b, Γ, ts))) ∧
      (prev = true → ∀ Γ, ∃ k ts us, MatchT grammar S X (.seq (.star (.ref 44)) (.ref 16)) a Γ (some (k, Γ, ts)) ∧
        MatchT grammar S X (.star (step f)) k Γ (some (b, Γ, us)))

theorem closedBy_rule {f : Expr × Nat × Nat} (hf : f ∈ fams) : ∃ b, grammar.rules[f.2.2]? = some b := by
  have hk := List.all_eq_true.mp fams_ok f hf
  unfold famOk at hk
  split at hk
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact ⟨_, hk.1.1.1.1.2⟩
  · cases hk

theorem open_not (hX : ExtSound External.mayBeEmpty S X) {f : Expr × Nat × Nat} (hf : f ∈ fams) {w : List Nat}
    (hw : isWord w ((words f.1).getD []) = true) {a : Nat} (ha : a ≤ S.size) (ho : Open S w a) (Γ : Env) :
    MatchT grammar S X (.ref f.2.2) a Γ none := by
  obtain ⟨b, hb⟩ := closedBy_rule hf
  obtain ⟨r, hr⟩ := ref_total hX hb ha Γ
  cases r with
  | none => exact hr
  | some p =>
    obtain ⟨c, x, hc⟩ := (closedBy_iff hf hw hr).mp rfl
    rw [ho c x] at hc; cases hc

theorem read_done (hX : ExtSound External.mayBeEmpty S X) {w : List Nat} {a : Nat} : Read S X w false a a := by
  rintro ⟨ha, h⟩
  refine ⟨fun hw Γ => ⟨_, .starDone ?_⟩, fun f hf hw => ⟨fun _ Γ => ⟨_, .starDone ?_⟩, fun h => by cases h⟩⟩
  · rcases h with h | h
    · exact absurd (open_of_not_closable hw a) h
    · exact h.2 Γ
  · obtain ⟨b, hb⟩ := closedBy_rule hf
    obtain ⟨r, hr⟩ := ref_total hX hb ha Γ
    cases r with
    | some p => exact .seqFail (.not hr)
    | none =>
      rcases h with h | h
      · refine absurd (fun c x => ?_) h
        cases hc : closesByStartTag w c with
        | false => rfl
        | true => have := (closedBy_iff hf hw hr).mpr ⟨c, x, hc⟩; cases this
      · exact .seqOk (.not hr) (.seqOk (.starDone (no_omitted hX ha (fun v x => absurd x (h.1 v)) Γ)) (h.2 Γ))

/-- One more item in front of nodes: it is a node, and either no start tag closes it, or
    `RegularElementOmittedEnd` matches it too. -/
theorem read_item (hX : ExtSound External.mayBeEmpty S X) {w : List Nat} {prev c : Bool} {a k b : Nat} (ha : a ≤ S.size)
    (ho : prev = false → Open S w a) (h : Whole S X a k)
    (h1 : c = false → ∀ Γ, MatchT grammar S X (.ref 44) a Γ none)
    (h2 : c = true → ∀ Γ, ∃ ts, MatchT grammar S X (.ref 44) a Γ (some (k, Γ, ts)))
    (ih : Read S X w c k b) : Read S X w prev a b := by
  intro hb
  obtain ⟨g1, g2⟩ := ih hb
  refine ⟨fun hw Γ => ?_, fun f hf hw => ?_⟩
  · obtain ⟨us, h⟩ := h Γ
    obtain ⟨ts, g⟩ := g1 hw Γ
    exact ⟨_, .starStep h g⟩
  · have key : ∀ Γ, ∃ k ts us, MatchT grammar S X (.seq (.star (.ref 44)) (.ref 16)) a Γ (some (k, Γ, ts)) ∧
        MatchT grammar S X (.star (step f)) k Γ (some (b, Γ, us)) := by
      intro Γ
      obtain ⟨g3, g4⟩ := g2 f hf hw
      cases c with
      | false =>
        obtain ⟨us, h⟩ := h Γ
        obtain ⟨ts, g⟩ := g3 rfl Γ
        exact ⟨k, _, _, .seqOk (.starDone (h1 rfl Γ)) h, g⟩
      | true =>
        obtain ⟨ts, h⟩ := h2 rfl Γ
        obtain ⟨k', us, vs, g5, g6⟩ := g4 rfl Γ
        obtain ⟨_, _, _, _, g7, g8, -⟩ := inv_seq_some g5
        exact ⟨k', _, _, .seqOk (.starStep h g7) g8, g6⟩
    refine ⟨fun hp Γ => ?_, fun _ => key⟩
    obtain ⟨k', ts, us, h3, h4⟩ := key Γ
    exact ⟨_, .starStep (.seqOk (.not (open_not hX hf hw ha (ho hp) Γ)) h3) h4⟩

/-- The content of an element is read by the nonterminal for its name. -/
theorem read_content {w : List Nat} {a b : Nat} (h : Read S X w false a b) (hb : Halts S X w b) :
    ∃ k, ContentOf w k ∧ (∀ f ∈ fams, isWord w ((words f.1).getD []) = true → k = f.2.1) ∧
      ∀ Γ, ∃ ts, MatchT grammar S X (.ref k) a Γ (some (b, Γ, ts)) := by
  obtain ⟨h1, h2⟩ := h hb
  by_cases hf : ∃ f ∈ fams, isWord w ((words f.1).getD []) = true
  · obtain ⟨f, hf, hw⟩ := hf
    obtain ⟨_, -, -, hr, -⟩ := fam_facts hf
    refine ⟨f.2.1, .inl ⟨f, hf, hw, rfl⟩, fun g hg hw' => by rw [(fam_word hf hw).2 g hg hw'], fun Γ => ?_⟩
    obtain ⟨ts, h⟩ := (h2 f hf hw).1 rfl Γ
    exact ⟨_, MatchT.ref hr h⟩
  · have hc : closable w = false := by
      cases hc : closable w with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp ownWords_split.1 _ ((isWord_plain ownWords_split.2).mp (closable_isOwn hc))
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
        rcases this with rfl | this
        · revert hc; decide +kernel
        · exact absurd this hf
    refine ⟨NT.Fragment, .inr ⟨hc, rfl⟩, fun f hf' hw => absurd ⟨f, hf', hw⟩ hf, fun Γ => ?_⟩
    obtain ⟨ts, h⟩ := h1 hc Γ
    exact ⟨_, MatchT.ref r15 h⟩

/-! ## The content of a `textarea` -/

theorem ws_ok {i j : Nat} (h : WsRun S i j) (Γ : Env) : ∃ ts, MatchT grammar S X (.ref 0) i Γ (some (j, Γ, ts)) := by
  obtain ⟨r, h1, h2⟩ := (Pkg02Markup01.match_ws (X := X) h Γ).toMatchT
  cases r with
  | none => cases h2
  | some p => obtain ⟨p1, p2, p3⟩ := p; cases h2; exact ⟨_, h1⟩

theorem expr_ok {x y : Nat} (h : ExprAt S X x y) (Γ : Env) : ∃ ts, MatchT grammar S X (.ref 64) x Γ (some (y, Γ, ts)) := by
  obtain ⟨a, b, z, h1, h2, h3, h4, h5, rfl⟩ := h
  obtain ⟨_, g1⟩ := ws_ok (X := X) h2 Γ
  obtain ⟨_, g2⟩ := ws_ok (X := X) h4 Γ
  have g3 : MatchT grammar S X (.ext .expression) a Γ _ := .ext
  rw [h3] at g3
  exact ⟨_, .ref r64 (.seqOk (lit1_ok h1 Γ) (.seqOk g1 (.seqOk g3 (.seqOk g2 (lit1_ok h5 Γ)))))⟩

/-- **markup.textarea.content** (acceptance): texts and expression tags up to an end tag are the content
    of a `textarea`. -/
theorem area_accepted (hX : ExtSound External.mayBeEmpty S X) {a b j : Nat} (hj : AreaEndAt S b j) (h : AreaTo S X b a) (Γ : Env) :
    ∃ ts, MatchT grammar S X (.ref NT.RegularElementTextareaContent) a Γ (some (b, Γ, ts)) := by
  have hend : ∀ {i}, i ≤ S.size → ∃ r, MatchT grammar S X (.ref 33) i Γ r := fun hi => ref_total hX r33 hi Γ
  have no_expr : ∀ {i}, i ≤ S.size → S[i]? ≠ some 123 → MatchT grammar S X (.ref 64) i Γ none := by
    intro i _ hc
    exact .ref (r := none) r64 (.seqFail (lit1_no hc Γ))
  have star : ∃ ts, MatchT grammar S X rule32 a Γ (some (b, Γ, ts)) := by
    unfold rule32
    induction h with
    | done =>
      have hb : S[b]? = some 60 := (Pkg09ControlFlow01.litAt_cons.mp hj.1).1
      have hs := Nat.le_of_lt (size_of hb)
      obtain ⟨r, hr⟩ := hend hs
      obtain ⟨p, rfl⟩ := some_of ((areaEnd_iff hr).1.mpr ⟨j, hj⟩)
      exact ⟨_, .starDone (.choiceNext (no_expr hs (by rw [hb]; simp)) (.seqFail (.not hr)))⟩
    | @text i ht _ ih =>
      obtain ⟨ts, ih⟩ := ih
      obtain ⟨⟨c, hc, hn⟩, ht⟩ := ht
      have hs := Nat.le_of_lt (size_of hc)
      obtain ⟨r, hr⟩ := hend hs
      cases r with
      | some p => obtain ⟨j', hj'⟩ := (areaEnd_iff hr).1.mp rfl; exact absurd hj' (ht j')
      | none =>
        have hm : MatchT grammar S X (.cls true [(123, 123)]) i Γ _ := .cls
        have : clsStep S true [(123, 123)] i = some (i + 1) := by simp [clsStep, hc, inRanges]; omega
        rw [this] at hm
        exact ⟨_, .starStep (.choiceNext (no_expr hs (by rw [hc]; simpa using hn)) (.seqOk (.not hr) hm)) ih⟩
    | tag he _ ih =>
      obtain ⟨ts, ih⟩ := ih
      obtain ⟨_, he⟩ := expr_ok he Γ
      exact ⟨_, .starStep (.choiceOk he) ih⟩
  obtain ⟨ts, h⟩ := star
  exact ⟨_, .ref r32 h⟩

/-! ## The elements -/

/-- What the grammar does with an element from `i` to `j`. -/
structure ElementRead (S : Array Nat) (X : Ext) (i j : Nat) (c : Bool) : Prop where
  size : i ≤ S.size
  whole : Whole S X i j
  openEnd : c = false → ∀ Γ, MatchT grammar S X (.ref 44) i Γ none
  closed : c = true → ∀ Γ, ∃ ts, MatchT grammar S X (.ref 44) i Γ (some (j, Γ, ts))

theorem Opens.size {i m : Nat} {w : List Nat} (h : Opens S X i w m) : i ≤ S.size := Nat.le_of_lt (size_of h.tag.lt)

/-- Where `RegularElementOmittedEnd` matches a start tag, it is that of a closable element, which has a
    content that ends in front of a start tag that closes it. -/
theorem omitted_at {i m : Nat} {w : List Nat} (h : Opens S X i w m) {Γ p} (ho : MatchT grammar S X (.ref 44) i Γ (some p)) :
    ∃ f ∈ fams, isWord w ((words f.1).getD []) = true ∧ S[m]? = some 62 ∧
      (∃ ts Δ Δ', MatchT grammar S X (.ref f.2.1) (m + 1) Δ (some (p.1, Δ', ts))) ∧
      ∃ c, TagAt S p.1 c ∧ closesByStartTag w c = true := by
  obtain ⟨f, hf, v, m', k, x, hv, ⟨ts, hs⟩, h1, h2, rfl, h3⟩ := omitted_tag ho
  cases h.tag.unique x
  obtain ⟨us, hs'⟩ := h.start
  have := (hs []).det (hs' [])
  cases this
  exact ⟨f, hf, hv, h1, h2, h3⟩

/-- An element of a kind that no start tag closes. -/
theorem read_plain (hX : ExtSound External.mayBeEmpty S X) {i m j : Nat} {w : List Nat} (h : Opens S X i w m)
    (hr : Reads S X w m j) (hn : ∀ f ∈ fams, isWord w ((words f.1).getD []) = true → S[m]? ≠ some 62) :
    ElementRead S X i j false := by
  obtain ⟨ts, hs⟩ := h.start
  refine ⟨h.size, fun Γ => element_accepted hX h.tag hs hr h.regular Γ, fun _ Γ => ?_, fun h => by cases h⟩
  obtain ⟨r, ho⟩ := ref_total hX r44 h.size Γ
  cases r with
  | none => exact ho
  | some p => obtain ⟨f, hf, hv, h1, -⟩ := omitted_at h ho; exact absurd h1 (hn f hf hv)

/-- An element that ends at an end tag. -/
theorem read_ended (hX : ExtSound External.mayBeEmpty S X) {i m t j : Nat} {w : List Nat} {en} (h : Opens S X i w m)
    (hw : Normal w) (h1 : S[m]? = some 62) (hc : Read S X w false (m + 1) t) (h2 : S[t]? = some 60) (h3 : S[t + 1]? = some 47)
    (he : EndAt S w t j en) : ElementRead S X i j false := by
  have hno : ∀ c, ¬ TagAt S t c := fun c x => x.second h3
  obtain ⟨k, hk, hk', hm⟩ := read_content hc ⟨Nat.le_of_lt (size_of h2), .inr ⟨hno, no_node_end hX h2 h3⟩⟩
  obtain ⟨ts, hs⟩ := h.start
  refine ⟨h.size, fun Γ => ?_, fun _ Γ => ?_, fun h => by cases h⟩
  · obtain ⟨us, hm⟩ := hm Γ
    exact element_accepted hX h.tag hs (.content hw h1 hk hm he) h.regular Γ
  · obtain ⟨r, ho⟩ := ref_total hX r44 h.size Γ
    cases r with
    | none => exact ho
    | some p =>
      obtain ⟨f, hf, hv, -, ⟨_, Δ, Δ', g⟩, c, x, -⟩ := omitted_at h ho
      rw [← hk' f hf hv] at g
      obtain ⟨us, hm⟩ := hm Δ
      cases g.det hm
      exact absurd x (hno c)

/-- An element that ends in front of a start tag that closes it. -/
theorem read_closed (hX : ExtSound External.mayBeEmpty S X) {i m t : Nat} {w c : List Nat} (h : Opens S X i w m)
    (hw : Normal w) (h1 : S[m]? = some 62) (hc : Read S X w false (m + 1) t) (x : TagAt S t c)
    (hx : closesByStartTag w c = true) : ElementRead S X i t true := by
  have ht := Nat.le_of_lt (size_of x.lt)
  obtain ⟨k, hk, hk', hm⟩ := read_content hc ⟨ht, .inl fun ho => by rw [ho c x] at hx; cases hx⟩
  obtain ⟨ts, hs⟩ := h.start
  refine ⟨h.size, fun Γ => ?_, fun h => by (cases h), fun _ Γ => ?_⟩
  · obtain ⟨us, hm⟩ := hm Γ
    exact element_accepted hX h.tag hs (.content hw h1 hk hm (.startTag x hx)) h.regular Γ
  · rcases hk with ⟨f, hf, hv, rfl⟩ | ⟨hv, -⟩
    · -- the alternative for the name of the element
      obtain ⟨ps, f1, f2, -⟩ := fam_facts hf
      obtain ⟨b, hb⟩ := closedBy_rule hf
      have halt : Ends S X (omitAlt f) i Γ t := by
        refine .seq (guard_some hX f1 f2 h.tag (by rw [f1] at hv; exact hv) Γ) (opening_ends h.tag hs ?_)
        obtain ⟨us, hm⟩ := hm ((0, w) :: Γ)
        obtain ⟨r, hr⟩ := ref_total hX hb ht ((0, w) :: Γ)
        obtain ⟨p, rfl⟩ := some_of ((closedBy_iff hf hv hr).mpr ⟨c, x, hx⟩)
        exact ⟨_, _, .seqOk (lit1_ok h1 _) (.seqOk hm (.and hr))⟩
      obtain ⟨Δ, us, halt⟩ := halt
      obtain ⟨r, ho⟩ := ref_total hX r44 h.size Γ
      cases r with
      | none =>
        obtain ⟨b, r', hb', hm', hr'⟩ := inv_ref ho
        rw [r44] at hb'; cases hb'
        cases r' with
        | some _ => cases hr'
        | none =>
          have := alts_none hm' (omitAlt f) (by rw [omitted_alts]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
          cases this.det halt
      | some p =>
        obtain ⟨g, hg, hv', -, ⟨_, Δ₁, Δ₂, g1⟩, -⟩ := omitted_at h ho
        cases (fam_word hf hv).2 g hg hv'
        obtain ⟨us, hm⟩ := hm Δ₁
        have := g1.det hm
        obtain ⟨p1, p2, p3⟩ := p
        cases this
        cases env_ref ho
        exact ⟨_, ho⟩
    · rw [closes_closable hx] at hv; cases hv

theorem element_read (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {c : Bool} (h : ElementAt S X i j c) :
    ElementRead S X i j c := by
  have fam_no : ∀ {w : List Nat} {P : Prop}, (Normal w → False) → ∀ f ∈ fams, isWord w ((words f.1).getD []) = true → P :=
    fun hn f hf hv => (hn (fam_normal hf hv)).elim
  refine ElementAt.rec (motive_1 := fun i j c _ => ElementRead S X i j c) (motive_2 := fun w p a b _ => Read S X w p a b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i w m h h1 h2
    exact read_plain hX h (.self h1 h2) fun _ _ _ h => by rw [h1] at h; cases h
  · intro i w m h h1 h2
    exact read_plain hX h (.void h1 h2) (fam_no fun hn => by rw [hn.1] at h1; cases h1)
  · intro i w m t h h1 h2 h3 h4 h5
    exact read_plain hX h (.raw h1 h2 h3 h4 h5) (fam_no fun hn => by rw [hn.2.1] at h1; cases h1)
  · intro i m t j h h1 h2 h3
    obtain ⟨ts, h4⟩ := area_accepted hX h3 h2 []
    exact read_plain hX h (.area rfl h1 h4 h3) (fam_no fun hn => hn.2.2 rfl)
  · intro i w m t g h h1 h2 _ h4 ih
    exact read_ended hX h h1 h2 ih h4.lt h4.slash (.endTag h4)
  · intro i w m t h h1 h2 _ h4 h5 h6 ih
    exact read_ended hX h h1 h2 ih h4 h5 (.otherEndTag h4 h5 h6)
  · intro i w m t c h h1 h2 _ h4 h5 ih
    exact read_closed hX h h1 h2 ih h4 h5
  · intro w a
    exact read_done hX
  · intro w prev a k b h1 h2 h3 _ ih
    have ha : a ≤ S.size := by
      obtain ⟨us, h⟩ := h2 []
      apply Classical.byContradiction
      intro hs
      cases (fails_out hX (Nat.le_of_lt (Nat.lt_of_not_le hs)) (e := .ref 16) 60 (by decide +kernel) []).det h
    exact read_item hX ha h1 h2 (fun _ => no_omitted hX ha h3) (fun h => by cases h) ih
  · intro w prev a k c b h1 _ _ ih1 ih2
    exact read_item hX ih1.size h1 ih1.whole ih1.openEnd ih1.closed ih2

/-- **Which source text is a regular element, with its content** (markup.element.syntax,
    markup.element.end-tag-whitespace, markup.void.no-content, markup.self-closing.empty,
    markup.raw-text.content, markup.textarea.content, html.autoclose.start-tag, html.autoclose.end-tag):
    wherever a node is read, an element as `ElementAt` describes it is a node, up to its end `j`. -/
theorem elementAt_accepted (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {c : Bool} (h : ElementAt S X i j c) :
    Whole S X i j := (element_read hX h).whole

/-! ## End tags that are not well formed -/

/-- **markup.element.end-tag-whitespace** (what is not an end tag): where the content of a regular
    element of a component ends at `</` and its own name, there is a whole end tag, with only white space
    up to `>`. So a source text in which the name is followed by an attribute, an expression or a `/`, as
    in `<p>a</p b>` and `<p>a</p/>`, is not a component with this element. -/
theorem own_end_tag {C : Ctx} {c : Component} (h : construct C X = some c) {md : Pkg02Markup02.Mode} {e : Element}
    (ho : Pkg02Markup02.Occurs c md (.element e)) (hr : e.form = .regular) (hc : e.ending ≠ .selfClosing ∧ e.ending ≠ .void)
    (hn : e.name ≠ "script" ∧ e.name ≠ "style" ∧ e.name ≠ "textarea") :
    ∃ w m t, StartAt C X e e.span.start w m ∧ Tiles (m + 1) t e.children ∧
      (C.S[t]? = some 60 → C.S[t + 1]? = some 47 → endName C.S t = w → ∃ g, EndTagAt C.S t w g ∧ e.span.stop = g + 1) := by
  obtain ⟨w, m, h1, h2⟩ := regular_element h ho hr
  have hname := h1.name
  cases h2 with
  | self _ _ _ f => exact absurd f hc.1
  | void _ _ _ f => exact absurd f hc.2
  | raw a =>
    rw [← isRaw_name, ← hname] at a
    simp only [Bool.or_eq_true, beq_iff_eq] at a
    rcases a with a | a
    · exact absurd a hn.1
    · exact absurd a hn.2.1
  | area a => rw [a] at hname; exact absurd hname hn.2.2
  | @content t _ _ a b =>
    refine ⟨w, m, t, h1, a, ?_⟩
    intro g1 g2 g3
    generalize e.span.stop = q at b ⊢
    generalize e.ending = en at b
    cases b with
    | endTag b => exact ⟨_, b, rfl⟩
    | otherEndTag _ _ b => exact absurd g3 b
    | startTag b => exact absurd g2 b.second

/-! ## Components -/

/-- The source text from `a` consists of nodes (sec-component-syntax): elements, and nodes of other
    kinds, none of which begins like a top-level `script` or `style` element. -/
inductive TopAt (S : Array Nat) (X : Ext) : Nat → Prop
  | done : TopAt S X S.size
  | node {a k} : (∀ v, TagAt S a v → isWord v rawWords = false) → Whole S X a k → TopAt S X k → TopAt S X a
  | element {a k c} : (∀ v, TagAt S a v → isWord v rawWords = false) → ElementAt S X a k c → TopAt S X k → TopAt S X a

/-- A name that is read as a literal without a code point of names after it. -/
theorem raw_tag {a : Nat} {cs : List Nat} (hc : ∀ c ∈ cs, isNameEnd c = false) (hne : cs ≠ [])
    (h : litAt S false (60 :: cs) a = true) {Γ : Env} (h8 : MatchT grammar S X (.ref 8) (a + 1 + cs.length) Γ none) : TagAt S a cs := by
  obtain ⟨h1, h2⟩ := Pkg09ControlFlow01.litAt_cons.mp h
  refine ⟨h1, hne, h2, hc, nameStop_iff.mpr ?_⟩
  rintro ⟨d, hd, hn⟩
  obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h8
  rw [show grammar.rules[8]? = some (.cls true Pkg02Markup02.nameEnds) by decide +kernel] at hb; cases hb
  have := Pkg02Markup02.inv_cls hm
  rw [show clsStep S true Pkg02Markup02.nameEnds (a + 1 + cs.length) = some (a + 1 + cs.length + 1) by simp [clsStep, hd, hn]] at this
  subst this; cases hr

theorem no_raw (hX : ExtSound External.mayBeEmpty S X) {a : Nat} (ha : a ≤ S.size)
    (h : ∀ v, TagAt S a v → isWord v rawWords = false) (Γ : Env) :
    MatchT grammar S X (.ref 9) a Γ none ∧ MatchT grammar S X (.ref 13) a Γ none ∧ MatchT grammar S X (.ref 7) a Γ none := by
  have w1 : isWord (stringToCps "script") rawWords = true := by decide +kernel
  have w2 : isWord (stringToCps "style") rawWords = true := by decide +kernel
  have key : ∀ {cs : List Nat}, isWord cs rawWords = true → (∀ c ∈ cs, isNameEnd c = false) → cs ≠ [] →
      litAt S false (60 :: cs) a = true → ∀ {Γ p}, MatchT grammar S X (.not (.ref 8)) (a + 1 + cs.length) Γ (some p) → False := by
    intro cs hw hc hne hl Γ p hm
    obtain ⟨r, h1, h2⟩ := inv_not hm
    cases r with
    | some _ => cases h2
    | none => have := h _ (raw_tag hc hne hl h1); rw [hw] at this; cases this
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := ref_total hX (show grammar.rules[9]? = some rule9 by decide +kernel) ha Γ
    cases r with
    | none => exact hr
    | some p =>
      obtain ⟨b, r', hb, hm, hr'⟩ := inv_ref hr
      rw [show grammar.rules[9]? = some rule9 by decide +kernel] at hb; cases hb
      cases r' with
      | none => cases hr'
      | some q =>
        obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some hm
        obtain ⟨g, rfl, -⟩ := lit_some h1
        obtain ⟨_, _, _, _, h3, -, -⟩ := inv_seq_some h2
        exact (key (cs := stringToCps "script") w1 (by decide) (by decide) g h3).elim
  · obtain ⟨r, hr⟩ := ref_total hX (show grammar.rules[13]? = some rule13 by decide +kernel) ha Γ
    cases r with
    | none => exact hr
    | some p =>
      obtain ⟨b, r', hb, hm, hr'⟩ := inv_ref hr
      rw [show grammar.rules[13]? = some rule13 by decide +kernel] at hb; cases hb
      cases r' with
      | none => cases hr'
      | some q =>
        obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some hm
        obtain ⟨g, rfl, -⟩ := lit_some h1
        obtain ⟨_, _, _, _, h3, -, -⟩ := inv_seq_some h2
        exact (key (cs := stringToCps "style") w2 (by decide) (by decide) g h3).elim
  · obtain ⟨r, hr⟩ := ref_total hX (show grammar.rules[7]? = some rule7 by decide +kernel) ha Γ
    cases r with
    | none => exact hr
    | some p =>
      obtain ⟨b, r', hb, hm, hr'⟩ := inv_ref hr
      rw [show grammar.rules[7]? = some rule7 by decide +kernel] at hb; cases hb
      cases r' with
      | none => cases hr'
      | some q =>
        obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some hm
        obtain ⟨h1', rfl, -⟩ := lit1_some h1
        obtain ⟨_, _, _, _, h3, h4, -⟩ := inv_seq_some h2
        rcases inv_choice h3 with ⟨⟨_, _, _⟩, h3, hq⟩ | ⟨-, h3⟩
        · cases hq
          obtain ⟨g, rfl, -⟩ := lit_some h3
          exact (key (cs := stringToCps "script") w1 (by decide) (by decide) (Pkg09ControlFlow01.litAt_cons.mpr ⟨h1', g⟩) h4).elim
        · obtain ⟨g, rfl, -⟩ := lit_some h3
          exact (key (cs := stringToCps "style") w2 (by decide) (by decide) (Pkg09ControlFlow01.litAt_cons.mpr ⟨h1', g⟩) h4).elim

/-- **Which source texts are components** (sec-component-syntax, markup.element.syntax): a source text
    that consists of nodes, with elements as `ElementAt` describes them, has an abstract syntax. So the
    theorems on the elements of a component, such as `regular_element`, are about every such text. -/
theorem component_accepted {C : Ctx} (hX : ExtSound External.mayBeEmpty C.S X) (h : TopAt C.S X 0) :
    ∃ c, construct C X = some c := by
  have star : ∀ {a}, TopAt C.S X a → ∃ ts, MatchT grammar C.S X rule6 a [] (some (C.S.size, [], ts)) := by
    have one : ∀ {a k}, (∀ v, TagAt C.S a v → isWord v rawWords = false) → Whole C.S X a k →
        (∃ ts, MatchT grammar C.S X rule6 k [] (some (C.S.size, [], ts))) →
        ∃ ts, MatchT grammar C.S X rule6 a [] (some (C.S.size, [], ts)) := by
      rintro a k h1 h2 ⟨ts, h3⟩
      obtain ⟨us, h2⟩ := h2 []
      have ha : a ≤ C.S.size := by
        apply Classical.byContradiction
        intro hs
        cases (fails_out hX (Nat.le_of_lt (Nat.lt_of_not_le hs)) (e := .ref 16) 60 (by decide +kernel) []).det h2
      obtain ⟨g1, g2, g3⟩ := no_raw hX ha h1 []
      exact ⟨_, .starStep (.choiceNext g1 (.choiceNext g2 (.seqOk (.not g3) h2))) h3⟩
    intro a h
    induction h with
    | done => exact ⟨_, .starDone (fails_out hX (Nat.le_refl _) 60 (by decide +kernel) [])⟩
    | node h1 h2 _ ih => exact one h1 h2 ih
    | element h1 h2 _ ih => exact one h1 (elementAt_accepted hX h2) ih
  obtain ⟨ts, h⟩ := star h
  exact construct_total C X hX (Γ := []) (MatchT.ref (show grammar.rules[goal]? = some rule6 by decide +kernel) h).toMatch

end SvelteSyntax.Pkg02Markup03
