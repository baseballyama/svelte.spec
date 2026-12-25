/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-02: **render.special.unknown-tag** and
  **render.special.name-whitespace** (sec-special-tags), for every source text, inside every open
  construct (`Open`, sec-blocks-syntax-errors): the special tag that is not read, with every failure
  of Match on the way (`Pkg09ControlFlow01.J`), and the code that `syntaxErrorBlk` gives.
-/
import SvelteSyntax.Pkg10TemplateTags02

namespace SvelteSyntax.Pkg10TemplateTags02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {i j j₀ k n pm t u : Nat} {c : String} {Γ : Env}
  {fs s : Stk} {ex : Expected} {ts : Bool} {XTs : Option Ext} {κ : Kind} {L : Level} {R : Expected → Prop}

/-! ## From the tag to the source text -/

/-- What is known of a failure at the farthest position `pm`: it is inside the special tag at `t`
    (`Inner`), in a node that begins at `t` (sec-special-tags). -/
def InTag (t pm : Nat) (R : Expected → Prop) : FailProp := fun fs _ ex =>
  Around pm fs ∧ Inner pm t fs ex ∧ R ex ∧ ∃ s₁ s₂, fs = s₁ ++ (16, t) :: s₂ ∧ ∀ f ∈ s₁, f.1 ∈ cleanNTs

/-- The failures that are allowed: before `pm`, or at `pm` inside the tag. -/
def Allow (S : Array Nat) (X : Ext) (D : DeclOracle) (t pm : Nat) (R : Expected → Prop) : FailProp :=
  fun fs p ex => (p < pm ∨ p = pm ∧ InTag t pm R fs p ex) ∧ DeclOk S X D ex

/-- A failure at `pm`. -/
def Hit (pm : Nat) : FailProp := fun _ p _ => p = pm ∧ True

theorem allow_low : Low S X D pm (Allow S X D t pm R) := ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩

/-- **From the failures to the classifier** (sec-grammar-notation-syntax-errors): if the grammar does
    not match the source text and the farthest failures are inside the special tag, the source text is
    rejected at `pm`, with the code that the classifier gives for such failures. -/
theorem rejected_of_root (hA : Answers S X) (ht : AtTag S t u pm)
    (x : RootDead S X (Allow S X D t pm R) (Hit pm))
    (hc : ∀ fl, Farthest S X D t u pm fl → (∀ y ∈ fl.fails, R y.fail.expected) →
      classifyBlk S X XTs.isNone D fl = c) : Rejected S X XTs D c pm := by
  obtain ⟨e, he, x⟩ := x
  obtain ⟨r', fl, h1, h2, h3, h4, ⟨y, hy, -⟩, h6⟩ := run_of_J hA.sound x
  have hrec := runL_recorded S X (fuel S.size)
  rw [h1] at hrec
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h2.1]; exact he
  have hfar : Farthest S X D t u pm fl := by
    refine ⟨ht, h3, ?_, List.ne_nil_of_mem hy, fun z hz => ?_⟩
    · unfold Int.declCodeInt
      rw [List.findSome?_eq_none_iff]
      intro d hd
      obtain ⟨fs, p, h⟩ := h6 d hd
      exact h d rfl
    · obtain ⟨g1, g2, -, s₁, s₂, g3, g4⟩ := h4 z hz
      refine ⟨g1, ?_, g2⟩
      obtain ⟨s, a, q, Δ, hs, hch, -⟩ := hrec z hz
      rw [List.append_nil] at hs
      have g5 := outer_frames hch s₁ s₂ t (hs ▸ g3)
      intro f hf
      rw [g3] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact g4 f hf
      · rcases List.mem_cons.mp hf with rfl | hf
        · simp [cleanNTs, nodeNTs]
        · exact List.mem_append_left _ (g5 f hf)
  have hcl := hc fl hfar fun z hz => (h4 z hz).2.2.1
  refine ⟨{ code := tsRetry S X XTs (fuel S.size) c, pos := fl.pos,
            expected := fl.fails.map (·.fail.expected.describe),
            stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }, ?_, h3, rfl⟩
  unfold syntaxErrorBlk syntaxErrorBlkWith
  rw [h1]
  simp only [hr, hcl, Bool.false_eq_true, ite_false]

/-- **A tag that no open construct reads** (sec-blocks-syntax-errors): at `t`, `{`, optional white space
    and a code point that is not `:`, `/`, where the node does not match: nothing else of the open
    construct matches, so the source text does not. -/
theorem root_of_node {P T : FailProp} (hA : Answers S X) (hG : Good S X D t pm P) (hx : At S X D t L Γ j₀ t t)
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (h58 : S[u]? ≠ some 58) (h47 : S[u]? ≠ some 47)
    (hu : u < pm) (node : ∀ s, Around pm s → J S X P T s (.ref 16) t Γ none true) : RootDead S X P T := by
  have htu := hw.1
  have hL := hG.low
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  refine (dead_of_at hA hG hx).2.2.2 (Nat.le_refl _) ?_
  intro s₁ s₂ s₃ h1 h2 h3
  refine ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega)) (fun s hs _ => node s hs) h1, ?_, rfl⟩
  by_cases hk : L.kind.isBlock = true
  · refine ⟨t, false, false, clauses_no hL hb hw hu h58 s₂, ?_, rfl⟩
    rw [close_eq hk]
    obtain ⟨cs, hcs⟩ : ∃ cs, (closerOf L.kind).2 = 47 :: cs := by
      cases L <;> first | exact ⟨_, rfl⟩ | cases hk
    exact .refN (hcs ▸ closer_rule hk) (tag_marker hL hb hw h47 hu)
  · exact element_end (by simpa using hk) hne (fun _ => by have := (Array.getElem?_eq_some_iff.mp hb).1; omega)
      (fun _ _ => hL.here (by omega)) h3

/-! ## The special tags at `{ @` -/

/-- `@html` -/
def kHtml : List Nat := [64, 104, 116, 109, 108]
/-- `@render` -/
def kRender : List Nat := [64, 114, 101, 110, 100, 101, 114]
/-- `@const` -/
def kConst : List Nat := [64, 99, 111, 110, 115, 116]
/-- `@debug` -/
def kDebug : List Nat := [64, 100, 101, 98, 117, 103]

/-- `ExpressionTagReservedStart` matches at `@` (sec-expression-tag-syntax). -/
theorem reserved_at (h : S[u]? = some 64) : ∃ p, Match grammar S X (.ref 20) u Γ (some p) :=
  ⟨_, .ref r20 (.choiceNext (lit_norun (litAt_head (by rw [h]; simp))) (.choiceNext
    (lit_norun (litAt_head (by rw [h]; simp))) (.choiceOk (lit1_run h))))⟩

/-- **A node at `{ @`** (sec-fragments, sec-special-tags): no text, comment, element, block, declaration
    tag or expression tag is read there, and their failures are at `@` or before it. What is left are
    the four productions of the special tags with a name. -/
theorem node_special {P T : FailProp} (hA : Answers S X) (hL : Low S X D pm P) (ht : Tag S t u 64) (hu : u < pm)
    {s : Stk} {h1 h2 h3 h4 : Bool}
    (x1 : J S X P T ((86, t) :: (16, t) :: s) (.ref 90) t Γ none h1)
    (x2 : J S X P T ((86, t) :: (16, t) :: s) (.ref 89) t Γ none h2)
    (x3 : J S X P T ((86, t) :: (16, t) :: s) (.ref 91) t Γ none h3)
    (x4 : J S X P T ((86, t) :: (16, t) :: s) (.ref 93) t Γ none h4) :
    J S X P T s (.ref 16) t Γ none (h1 || h2 || h3 || h4) := by
  have hb := ht.brace
  have hw := ht.space
  have htu := hw.1
  have h35 : S[u]? ≠ some 35 := by rw [ht.marker]; simp
  obtain ⟨hd1, hd2⟩ := decl_marker (D := D) hA ht.marker (by omega)
  obtain ⟨p, hp⟩ := reserved_at (X := X) (Γ := Γ) ht.marker
  have bl : ∀ {k : Nat} {cs : List Nat} {e : Expr} {s' : Stk},
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (35 :: cs) false) e))) →
      J S X P T s' (.ref k) t Γ none false := fun hk => .refN hk (tag_marker hL hb hw h35 hu)
  have x5 : J S X P T ((86, t) :: (16, t) :: s) (.ref 92) t Γ none false := by
    refine .refN r92 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (hL.cls hu) (by simp)) (.seqNo (.extNo hd1 ?_ (by simp))))).flag (by simp))
    simp only [parserExternal, ite_true, extFail_eq ht.marker rfl]
    exact hL.low _ _ _ hu hd2
  have x6 : J S X P T ((16, t) :: s) (.ref 19) t Γ none false :=
    .refN r19 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (hL.cls hu) (by simp)) (.seqNo (.notNo hp (hL.not hu) (by simp))))).flag (by simp))
  refine (node_of_block (h₁ := false) (h₂ := h1 || h2 || h3 || h4) hL (by omega) hb
    (.choiceR (h₁ := false) (h₂ := false) (bl r66) (.choiceR (h₁ := false) (h₂ := false) (bl r71)
      (.choiceR (h₁ := false) (h₂ := false) (bl r79) (.choiceR (h₁ := false) (h₂ := false) (bl r77) (bl r87)))))
    ((J.choiceR (h₁ := h1 || h2 || h3 || h4) (h₂ := false) (.refN r86 ((J.choiceR x1 (.choiceR x2 (.choiceR x3
      (.choiceR x4 x5)))).flag ?_)) x6).flag (by simp))).flag (by simp)
  simp only [Bool.or_false, Bool.or_assoc]; exact id

/-- A frame of a special tag may be around a failure (sec-special-tags). -/
theorem special_around {s : Stk} (hs : Around pm s) (ht : t < pm) (hk : k ∈ [89, 90, 91, 93]) :
    Around pm ((k, t) :: (86, t) :: (16, t) :: s) := by
  have h := (hs.push (f := (16, t)) (okFrame_lt rfl ht) rfl).push (f := (86, t)) (okFrame_other rfl) rfl
  have h2 : ∀ k ∈ [89, 90, 91, 93], (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true ∧
      (blockTags.contains k && !contents.contains k) = false := by decide
  exact h.push (okFrame_other (h2 k hk).1) (h2 k hk).2

theorem special_in {s : Stk} {R : Expected → Prop} (hs : Around pm s) (ht : t < pm) (hk : k ∈ [89, 90, 91, 93])
    {cs : List Nat} {m p : Nat} (hR : R (.lit cs m)) :
    InTag t pm R ((k, t) :: (86, t) :: (16, t) :: s) p (.lit cs m) := by
  refine ⟨special_around hs ht hk, .lit hk, hR, [(k, t), (86, t)], s, rfl, ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hk
  rcases hf with rfl | rfl
  · rcases hk with rfl | rfl | rfl | rfl <;> simp [cleanNTs]
  · simp [cleanNTs]

/-! ## render.special.unknown-tag -/

/-- Up to where a literal that does not match agrees with the text, the text is that of the literal
    (sec-match step 1). -/
theorem agree {w : List Nat} (hl : litAt S false w u = false) : ∀ m, m < litFailAt S w false u →
    ∃ hw : m < w.length, S[u + m]? = some w[m] := by
  obtain ⟨h1, h2, -⟩ := litFailAt_first (litStep_none hl)
  intro m hm
  refine ⟨by omega, ?_⟩
  have := litAt_get h2 m (by rw [List.length_take]; omega)
  rw [this, List.getElem_take]

/-- **render.special.unknown-tag**: in every open construct, `{`, optional white space and `@` that is
    not immediately followed by `html`, `render`, `const` or `debug` is rejected with
    `expected_tag`, whatever follows and whatever the ECMAScript parser answers. -/
theorem unknown_tag (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 64)
    (hn : ["html", "render", "const", "debug"].any (hasAt S (u + 1)) = false) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_tag" := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  have hb := ht.brace
  have hw := ht.space
  have htu := hw.1
  have hu := ht.marker
  have nm : ∀ (w : String), w ∈ ["html", "render", "const", "debug"] → (w.toList.map Char.toNat).all (· < 0x110000) = true →
      litAt S false (64 :: w.toList.map Char.toNat) u = false := by
    intro w h1 h2
    cases hl : litAt S false (64 :: w.toList.map Char.toNat) u with
    | false => rfl
    | true =>
      rw [List.any_eq_false] at hn
      have := hn w h1
      rw [hasAt_litAt _ h2, (litAt_cons.mp hl).2] at this
      exact absurd rfl this
  have l1 : litAt S false kHtml u = false := nm "html" (by decide) (by decide)
  have l2 : litAt S false kRender u = false := nm "render" (by decide) (by decide)
  have l3 : litAt S false kConst u = false := nm "const" (by decide) (by decide)
  have l4 : litAt S false kDebug u = false := nm "debug" (by decide) (by decide)
  have pos : ∀ {cs : List Nat}, litAt S false (64 :: cs) u = false → 1 ≤ litFailAt S (64 :: cs) false u := by
    intro cs hl
    obtain ⟨h1, h2, h3⟩ := litFailAt_first (litStep_none hl)
    apply Classical.byContradiction
    intro h
    have h0 : litFailAt S (64 :: cs) false u = 0 := by omega
    rw [h0] at h3
    rw [Nat.zero_add, List.take_succ_cons, List.take_zero,
      show litAt S false [64] u = true from litAt_cons.mpr ⟨hu, rfl⟩] at h3
    cases h3
  generalize hpm : max (litFailAt S kHtml false u) (max (litFailAt S kRender false u)
    (max (litFailAt S kConst false u) (litFailAt S kDebug false u))) = m
  have p1 : 1 ≤ litFailAt S kHtml false u := pos l1
  have e1 : litFailAt S kHtml false u ≤ m := by omega
  have e2 : litFailAt S kRender false u ≤ m := by omega
  have e3 : litFailAt S kConst false u ≤ m := by omega
  have e4 : litFailAt S kDebug false u ≤ m := by omega
  have ha : AtTag S t u (u + m) := by
    refine ⟨ht, by omega, fun q h1 h2 => ?_⟩
    have key : ∀ w : List Nat, litAt S false w u = false → (∀ c ∈ w.tail, isAsciiLetter c = true) →
        q < u + litFailAt S w false u → isAsciiLetter (cpAt S q) = true := by
      intro w hl hw hq
      obtain ⟨h3, h4⟩ := agree hl (q - u) (by omega)
      rw [show u + (q - u) = q by omega] at h4
      rw [cpAt_some h4]
      refine hw _ ?_
      obtain ⟨d, hd⟩ : ∃ d, q - u = d + 1 := ⟨q - u - 1, by omega⟩
      simp only [hd, ← List.getElem_tail (l := w) (i := d) (by rw [List.length_tail]; omega)]
      exact List.getElem_mem _
    have : q < u + litFailAt S kHtml false u ∨ q < u + litFailAt S kRender false u ∨
        q < u + litFailAt S kConst false u ∨ q < u + litFailAt S kDebug false u := by omega
    rcases this with h | h | h | h
    · exact key _ l1 (by decide) h
    · exact key _ l2 (by decide) h
    · exact key _ l3 (by decide) h
    · exact key _ l4 (by decide) h
  have hL : Low S X D (u + m) (Allow S X D t (u + m) fun _ => True) := allow_low
  have tg : ∀ {k : Nat} {cs : List Nat} {e : Expr} {s : Stk}, k ∈ [89, 90, 91, 93] → Around (u + m) s →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit cs false) e))) →
      litAt S false cs u = false → litFailAt S cs false u ≤ m →
      J S X (Allow S X D t (u + m) fun _ => True) (Hit (u + m)) ((86, t) :: (16, t) :: s) (.ref k) t Γ none
        (decide (litFailAt S cs false u = m)) := by
    intro k cs e s hk hs hr hl hle
    have hst := (special_around (t := t) hs (by omega) hk).base.style
    have hK : litK S ((k, t) :: (86, t) :: (16, t) :: s) cs false u = litFailAt S cs false u := by simp [litK, hst]
    refine .refN hr (tag_no hb hw hl (hL.cls (by omega)) ?_ ?_) <;> rw [hK]
    · rcases Nat.lt_or_eq_of_le hle with h | h
      · exact hL.lit (by omega)
      · rw [h]; exact ⟨.inr ⟨rfl, special_in hs (by omega) hk trivial⟩, declOk_of fun _ h => by cases h⟩
    · intro h; rw [of_decide_eq_true h]; exact ⟨rfl, trivial⟩
  have hr : Rejected S X XTs D "expected_tag" (u + m) := by
    refine rejected_of_root hA ha (root_of_node hA ⟨hL, by omega, fun h => by omega⟩ hx hb hw
      (by rw [hu]; simp) (by rw [hu]; simp) (by omega) fun s hs => ?_)
      fun fl h1 _ => special_unknown h1 hn
    refine (node_special hA hL ht (by omega) (tg (by simp) hs r90 l1 e1) (tg (by simp) hs r89 l2 e2)
      (tg (by simp) hs r91 l3 e3) (tg (by simp) hs r93 l4 e4)).flag ?_
    intro _
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    show ((litFailAt S kHtml false u = m ∨ litFailAt S kRender false u = m) ∨ litFailAt S kConst false u = m) ∨
      litFailAt S kDebug false u = m
    omega
  exact hr.code (by simp) (by simp)

/-! ## render.special.name-whitespace -/

/-- The names of the special tags that need white space after them (render.special.name-whitespace), each
    with the nonterminal of the tag. -/
inductive Spaced : Nat → String → Prop
  | html : Spaced 90 "html"
  | render : Spaced 89 "render"
  | const : Spaced 91 "const"

/-- **render.special.name-whitespace**: in every open construct, `{`, optional white space and `@html`,
    `@render` or `@const` that no white space follows is rejected with `expected_whitespace`,
    whatever follows, also at the end of the source text. -/
theorem name_whitespace (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 64) {w : String}
    (hk : Spaced k w) (hw : hasAt S (u + 1) w = true) (hs : ¬ WsAt S (u + 1 + w.length)) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_whitespace" := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  have hb := ht.brace
  have hsp := ht.space
  have htu := hsp.1
  have hu := ht.marker
  -- the text of the name
  have hkw : ∃ c1 cs e, 64 :: w.toList.map Char.toNat = 64 :: c1 :: cs ∧ w.length = cs.length + 1 ∧
      (∀ c ∈ c1 :: cs, isAsciiLetter c = true) ∧ (w.toList.map Char.toNat).all (· < 0x110000) = true ∧
      ((k = 90 ∧ c1 = 104) ∨ (k = 89 ∧ c1 = 114) ∨ (k = 91 ∧ c1 = 99)) ∧
      w ∈ ["html", "render", "const", "debug"] ∧
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (64 :: c1 :: cs) false)
        (.seq (.ref 1) e)))) := by
    cases hk with
    | html => exact ⟨104, [116, 109, 108], _, rfl, rfl, by decide, by decide, by simp, by simp, r90⟩
    | render => exact ⟨114, [101, 110, 100, 101, 114], _, rfl, rfl, by decide, by decide, by simp, by simp, r89⟩
    | const => exact ⟨99, [111, 110, 115, 116], _, rfl, rfl, by decide, by decide, by simp, by simp, r91⟩
  obtain ⟨c1, cs, e, h1, h2, h3, h4, hkc, h5, hrk⟩ := hkw
  have hl : litAt S false (64 :: c1 :: cs) u = true := by
    rw [← h1, litAt_cons, ← hasAt_litAt _ h4]; exact ⟨hu, hw⟩
  have hu1 := (litAt_cons.mp (litAt_cons.mp hl).2).1
  rw [h2] at hs
  have hs : ¬ WsAt S (u + (cs.length + 2)) := by rwa [show u + (cs.length + 2) = u + 1 + (cs.length + 1) by omega]
  generalize hpm : u + (cs.length + 2) = pm at hs
  have ha : AtTag S t u pm := by
    refine ⟨ht, by omega, fun q g1 g2 => ?_⟩
    have g3 := litAt_get hl (q - u) (by simp only [List.length_cons]; omega)
    rw [show u + (q - u) = q by omega] at g3
    rw [cpAt_some g3]
    obtain ⟨d, hd⟩ : ∃ d, q - u = d + 1 := ⟨q - u - 1, by omega⟩
    simp only [hd, List.getElem_cons_succ]
    exact h3 _ (List.getElem_mem _)
  have hL : Low S X D pm (Allow S X D t pm (· = .cls)) := allow_low
  have hk4 : k ∈ [89, 90, 91, 93] := by rcases hkc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  -- the tag itself: `__` fails after the name
  have main : ∀ s, Around pm s → J S X (Allow S X D t pm (· = .cls)) (Hit pm) ((86, t) :: (16, t) :: s)
      (.ref k) t Γ none true := by
    intro s hs'
    have hat := special_around (t := t) hs' (by omega) hk4
    refine .refN hrk ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
      (jws hsp (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := true) (jlit hl) (.seqNo ?_)))).flag (by simp))
    rw [show u + (64 :: c1 :: cs).length = pm by simp only [List.length_cons]; omega]
    refine jreqNo hs ⟨.inr ⟨rfl, hat.push (okFrame_other rfl) rfl, .space hk4, rfl, [(1, pm), (k, t), (86, t)], s, rfl, ?_⟩,
      declOk_of fun _ h => by cases h⟩ (fun _ => ⟨rfl, trivial⟩)
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · simp [cleanNTs]
    · rcases hkc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [cleanNTs]
    · simp [cleanNTs]
  -- the other tags: their names differ at the first letter
  have no : ∀ {k' c' : Nat} {cs' : List Nat} {e' : Expr} {s : Stk},
      grammar.rules[k']? = some (.seq (.lit [123] false) (.seq (.ref 0)
        (.seq (.lit (64 :: c' :: cs') false) e'))) → c' ≠ c1 →
      J S X (Allow S X D t pm (· = .cls)) (Hit pm) s (.ref k') t Γ none false := by
    intro k' c' cs' e' s hk hn
    exact keyword_no hL hk hb hsp (by rw [hu1]; simpa using fun h => hn h.symm) (by omega)
  have hr : Rejected S X XTs D "expected_whitespace" pm := by
    refine rejected_of_root hA ha (root_of_node hA ⟨hL, by omega, fun h => by omega⟩ hx hb hsp
      (by rw [hu]; simp) (by rw [hu]; simp) (by omega) fun s hs' => ?_)
      fun fl g1 g2 => special_space g1 (List.any_eq_true.mpr ⟨w, h5, hw⟩) g2
    have hm := main s hs'
    rcases hkc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (node_special hA hL ht (by omega) hm (no r89 (by omega)) (no r91 (by omega)) (no r93 (by omega))).flag (by simp)
    · exact (node_special hA hL ht (by omega) (no r90 (by omega)) hm (no r91 (by omega)) (no r93 (by omega))).flag (by simp)
    · exact (node_special hA hL ht (by omega) (no r90 (by omega)) (no r89 (by omega)) hm (no r93 (by omega))).flag (by simp)
  exact hr.code (by simp) (by simp)

/-- **`@debug` needs no white space** (render.special.name-whitespace, sec-debug-tag-syntax): in every
    environment, `{`, optional white space and `@debug` directly followed by `}`, or directly followed
    by a text that `@Expression` reads, optional white space and `}`, is matched as a node. -/
theorem debug_tight (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hu : S[u]? = some 64)
    (hd : hasAt S (u + 1) "debug" = true) :
    (S[u + 6]? = some 125 → Match grammar S X (.ref 86) t Γ (some (u + 7, Γ))) ∧
    ∀ e v, ¬ WsAt S (u + 6) → S[u + 6]? ≠ some 125 → X .expression (u + 6) = some e → WsRun S e v →
      S[v]? = some 125 → Match grammar S X (.ref 86) t Γ (some (v + 1, Γ)) := by
  have hl : litAt S false kDebug u = true := by
    show litAt S false (64 :: "debug".toList.map Char.toNat) u = true
    rw [litAt_cons, ← hasAt_litAt _ (by decide)]; exact ⟨hu, hd⟩
  have h1 : S[u + 1]? = some 100 := (litAt_cons.mp (litAt_cons.mp hl).2).1
  have hL : Low S X (fun _ => none) (u + 2) (fun _ _ _ => True) := ⟨fun _ _ _ _ _ => trivial⟩
  have run : ∀ {r}, J S X (fun _ _ _ => True) (fun _ _ _ => True) [(93, t), (86, t)]
      (.choice (.seq (.ref 0) (.lit [125] false)) (.seq (.ext .expression) (.seq (.ref 0) (.lit [125] false))))
      (u + 6) Γ (some (r, Γ)) false → Match grammar S X (.ref 86) t Γ (some (r, Γ)) := by
    intro r x
    have no : ∀ {k' c' : Nat} {cs' : List Nat} {e' : Expr},
        grammar.rules[k']? = some (.seq (.lit [123] false) (.seq (.ref 0)
          (.seq (.lit (64 :: c' :: cs') false) e'))) → c' ≠ 100 →
        J S X (fun _ _ _ => True) (fun _ _ _ => True) [(86, t)] (.ref k') t Γ none false :=
      fun hk hn => keyword_no hL hk hb hw (by rw [h1]; simpa using fun h => hn h.symm) (by omega)
    have x4 : J S X (fun _ _ _ => True) (fun _ _ _ => True) [(86, t)] (.ref 93) t Γ (some (r, Γ)) false :=
      .refS r93 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false) (jws hw trivial (by simp))
        (.seq (h₁ := false) (h₂ := false) (jlit hl) x))).flag (by simp))
    exact (J.refS (stk := []) (h := false) r86 ((J.choiceR (h₁ := false) (h₂ := false) (no r90 (by omega))
      (.choiceR (h₁ := false) (h₂ := false) (no r89 (by omega)) (.choiceR (h₁ := false) (h₂ := false)
        (no r91 (by omega)) (.choiceL x4)))).flag (by simp))).run
  refine ⟨fun h => run (.choiceL ?_), fun e v h h' hx hv h125 => run ?_⟩
  · have hn : WsRun S (u + 6) (u + 6) := ⟨Nat.le_refl _, fun _ _ _ => by omega, not_ws h rfl⟩
    exact (J.seq (h₁ := false) (h₂ := false) (jws hn trivial (by simp)) (jlit1 h)).flag (by simp)
  · have hn : WsRun S (u + 6) (u + 6) := ⟨Nat.le_refl _, fun _ _ _ => by omega, h⟩
    refine (J.choiceR (h₁ := false) (h₂ := false) ((J.seq (h₁ := false) (h₂ := false) (jws hn trivial (by simp))
      (.litNo (litStep_none (litAt_head h')) trivial (by simp))).flag (by simp)) ?_).flag (by simp)
    exact (J.seq (h₁ := false) (h₂ := false) (.ext hx) (.seq (h₁ := false) (h₂ := false)
      (jws hv trivial (by simp)) (jlit1 h125))).flag (by simp)

end SvelteSyntax.Pkg10TemplateTags02
