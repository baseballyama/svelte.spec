/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the requirements of sec-white-space about
  the white space that the productions match with `_` and `__`, as theorems on the interpreter of
  Match, the generated grammar and the construction of the abstract syntax that `svelte-model ast`
  runs: `ws_everywhere` and `in_tags` (notation.ws.in-tags), `line_terminators`
  (notation.ws.line-terminators-in-tags), `optional_parts`, `optional_same` and `same_meaning`
  (notation.ws.optional).
-/
import SvelteSyntax.Pkg00Front03Meaning

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build

/-! ## notation.ws.in-tags -/

/-- **The white space code points are the same in every production** (notation.ws.in-tags): in the
    parse tree of any source text, every match of `_` and `__`, in whatever production it stands,
    is the longest run of code points of the one table of sec-white-space. -/
theorem ws_everywhere {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {Γ : Env}
    {ts : Forest} (h : MatchT visible S X (.ref goal) 0 [] (some (S.size, Γ, ts))) :
    ∀ s t, (s, t) ∈ runsL ts → t ≤ S.size ∧ WsRun S s t := by
  intro s t hm
  obtain ⟨-, h1, h2⟩ := runs_of_match hX h rfl s t hm
  exact ⟨h1, h2⟩

/-- **The kind and the amount of white space do not matter in any production that uses `_` or
    `__`** (notation.ws.in-tags, notation.ws.optional): let the grammar match the first text, and
    let its match give the replaced runs to `_` or `__` (`Covered`): between the parts of a tag,
    between the name, the attributes, `=` and the value of a start tag, before its `>` or `/>`,
    before the `>` of an end tag, `</script>` or `</style>`. Then the grammar matches the second
    text, with the same skeleton, and both have the same abstract syntax up to positions. -/
theorem in_tags {segs : List Seg} (hs : Swap segs) {C₁ C₂ : Ctx} {X₁ X₂ : Ext}
    (h₁ : C₁.S = srcL segs) (h₂ : C₂.S = srcR segs) (hX : ExtRel segs X₁ X₂)
    (E : Inputs C₁ X₁ C₂ X₂) {Γ : Env} {ts : Forest}
    (h : MatchT visible C₁.S X₁ (.ref goal) 0 [] (some (C₁.S.size, Γ, ts)))
    (hc : Covered segs 0 C₁.S.size ts) :
    SameUpToWs C₁.S X₁ C₂.S X₂ ∧
      ∃ c₁ c₂, construct C₁ X₁ = some c₁ ∧ construct C₂ X₂ = some c₂ ∧ erase c₁ = erase c₂ := by
  have hsame : SameUpToWs C₁.S X₁ C₂.S X₂ := by
    have e := E.ext₁
    rw [h₁] at h hc e ⊢
    rw [h₂]
    exact transfer hs hX e h hc
  exact ⟨hsame, same_meaning E hsame⟩

/-! ## Checking the hypotheses

`replaceable` decides conditions that imply those of `in_tags`, for given pieces; the command
`white-space-runs` runs it on the source texts of the generated tests. -/

/-- The runs of the pieces, each with the pieces before and after it (notation.ws.in-tags). -/
def runsOf : List Seg → List Seg → List (List Seg × List Nat × List Nat × List Seg)
  | _, [] => []
  | pre, .c n :: post => runsOf (pre ++ [.c n]) post
  | pre, .w a b :: post => (pre, a, b, post) :: runsOf (pre ++ [.w a b]) post

/-- `runsOf` has every run (notation.ws.in-tags). -/
theorem mem_runsOf {a b : List Nat} {post : List Seg} : ∀ {l pre p : List Seg},
    l = p ++ .w a b :: post → (pre ++ p, a, b, post) ∈ runsOf pre l
  | _, pre, [], rfl => by simp [runsOf]
  | _, pre, .c n :: p, rfl => by
    have := mem_runsOf (a := a) (b := b) (post := post) (pre := pre ++ [.c n]) (p := p) rfl
    simpa [runsOf] using this
  | _, pre, .w x y :: p, rfl => by
    have := mem_runsOf (a := a) (b := b) (post := post) (pre := pre ++ [.w x y]) (p := p)
      rfl
    simp only [runsOf, List.cons_append]
    refine List.mem_cons_of_mem _ ?_
    simpa using this

/-- Whether a sequence of pieces contains `<style` (sec-style-element). -/
def hasStyle : List Seg → Bool
  | [] => false
  | s :: l => (styleOpen.map Seg.c).isPrefixOf (s :: l) || hasStyle l

/-- `hasStyle` finds every `<style` (sec-style-element). -/
theorem hasStyle_of {q : List Seg} : ∀ {p : List Seg},
    hasStyle (p ++ styleOpen.map .c ++ q) = true
  | [] => by simp [styleOpen, hasStyle, List.isPrefixOf]
  | s :: p => by
    have := hasStyle_of (q := q) (p := p)
    simp only [List.cons_append, hasStyle, this, Bool.or_true]

/-- Whether the last line of the pieces contains `//` (sec-attributes-syntax, `StartTagComment`). -/
def inLineComment : List Seg → Bool
  | [] => false
  | s :: l => ([Seg.c 47, .c 47].isPrefixOf (s :: l) && !(left (l.drop 1)).contains 10) ||
      inLineComment l

/-- `inLineComment` finds every `//` of the last line (sec-attributes-syntax). -/
theorem inLineComment_of {m : List Seg} (hm : 10 ∉ left m) : ∀ {p : List Seg},
    inLineComment (p ++ .c 47 :: .c 47 :: m) = true
  | [] => by simp [inLineComment, List.isPrefixOf, hm]
  | s :: p => by
    have := inLineComment_of hm (p := p)
    simp only [List.cons_append, inLineComment, this, Bool.or_true]

/-- Conditions that imply `Swap` (notation.ws.in-tags): runs of white space with a code point that
    is not white space after them; on a line with `//` before the run, no
    line feed on either side or one at the start of both; after
    `<style`, only code points before U+00A0, and no `\\` before them. -/
def replaceable (segs : List Seg) : Bool :=
  (runsOf [] segs).all fun (pre, a, b, post) =>
    !a.isEmpty && !b.isEmpty && a.all (inRanges · wsRanges) && b.all (inRanges · wsRanges) &&
    (match post with
      | [] => true
      | .c n :: _ => !inRanges n wsRanges
      | .w _ _ :: _ => false) &&
    ((!a.contains 10 && !b.contains 10) || (a.head? == some 10 && b.head? == some 10) ||
      !inLineComment pre) &&
    (!hasStyle pre || (a.all (· < 0xA0) && b.all (· < 0xA0) && !pre.contains (.c 92)))

/-- **`replaceable` implies `Swap`** (notation.ws.in-tags). -/
theorem replaceable_sound {segs : List Seg} (h : replaceable segs = true) : Swap segs := by
  have key : ∀ pre a b post, segs = pre ++ .w a b :: post → _ := fun pre a b post hp =>
    List.all_eq_true.mp h _ (by simpa using mem_runsOf (pre := []) hp)
  constructor
  · intro pre a b post hp
    have := key pre a b post hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, inRanges_iff,
      List.isEmpty_eq_false_iff] at this
    exact ⟨this.1.1.1.1.1.1, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2⟩
  · intro pre a b post hp
    have := key pre a b post hp
    simp only [Bool.and_eq_true] at this
    have := this.1.1.2
    cases post with
    | nil => exact .inl rfl
    | cons s post =>
      cases s with
      | c n =>
        refine .inr ⟨n, post, rfl, fun hw => ?_⟩
        dsimp only at this
        rw [(inRanges_iff n).mpr hw] at this; cases this
      | w => cases this
  · intro pre a b post p m hp hpre hm
    have := key pre a b post hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.contains_eq_mem, decide_eq_false_iff_not] at this
    rcases this.1.2 with (h | h) | h
    · exact .inl h
    · exact .inr h
    · rw [hpre, inLineComment_of hm] at h; cases h
  · intro pre a b post hp ⟨p, q, hq⟩
    have := key pre a b post hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
      decide_eq_true_eq, List.contains_eq_mem, decide_eq_false_iff_not] at this
    rcases this.2 with h | h
    · rw [hq, hasStyle_of] at h; cases h
    · refine ⟨h.1.1, h.1.2, ?_⟩
      rintro ⟨p, hs, -, -, h' | h'⟩
      · exact h.2 (by rw [h']; simp)
      · exact h.2 (by rw [h']; simp)

/-- Whether `_` or `__` matched every replaced run (notation.ws.in-tags). -/
def coveredBy (segs : List Seg) (rs : List (Nat × Nat)) : Bool :=
  (runsOf [] segs).all fun (pre, _, _, _) => rs.any (·.1 == (left pre).length)

/-- **`coveredBy` implies `Covered`** (notation.ws.in-tags). -/
theorem coveredBy_sound {segs : List Seg} {ts : Forest} {i j : Nat}
    (h : coveredBy segs (runsL ts) = true) : Covered segs i j ts := by
  intro pre a b post hp _ _
  have := List.all_eq_true.mp h _ (by simpa using mem_runsOf (pre := []) hp)
  obtain ⟨⟨s, t⟩, hm, hs⟩ := List.any_eq_true.mp this
  have hs : s = (left pre).length := by simpa using hs
  exact ⟨t, hs ▸ hm⟩

/-! ## notation.ws.line-terminators-in-tags -/

/-- A line terminator of ECMA-262 12.3 (notation.ws.line-terminators-in-tags): LINE FEED, CARRIAGE
    RETURN, LINE SEPARATOR or PARAGRAPH SEPARATOR. -/
def LineTerminator (c : Nat) : Prop := c = 0x000A ∨ c = 0x000D ∨ c = 0x2028 ∨ c = 0x2029

/-- **Line terminators are white space like any other** (notation.ws.line-terminators-in-tags). -/
theorem lineTerminator_ws {c : Nat} (h : LineTerminator c) : WhiteSpace c := by
  rcases h with rfl | rfl | rfl | rfl
  · exact .lineFeed
  · exact .carriageReturn
  · exact .lineSeparator
  · exact .paragraphSeparator

/-- **A tag or start tag may span several lines wherever its production uses `_` or `__`**
    (notation.ws.line-terminators-in-tags): in a source text that the grammar matches, any runs of
    white space that its match gives to `_` or `__` may be replaced by line terminators, with any
    white space around them; the new source text is matched, with the same abstract syntax up to
    positions. The conditions are those of `Swap` that are not about the code points themselves. -/
theorem line_terminators {segs : List Seg}
    (hrun : ∀ pre a b post, segs = pre ++ .w a b :: post → a ≠ [] ∧ (∀ c ∈ a, WhiteSpace c) ∧
      (∃ c ∈ b, LineTerminator c) ∧ ∀ c ∈ b, LineTerminator c ∨ WhiteSpace c)
    (hmax : ∀ pre a b post, segs = pre ++ .w a b :: post →
      post = [] ∨ ∃ n rest, post = .c n :: rest ∧ ¬ WhiteSpace n)
    (hcomment : ∀ pre a b post p m, segs = pre ++ .w a b :: post →
      pre = p ++ .c 47 :: .c 47 :: m → 10 ∉ left m →
        (10 ∉ a ∧ 10 ∉ b) ∨ (a.head? = some 10 ∧ b.head? = some 10))
    (hstyle : ∀ pre a b post, segs = pre ++ .w a b :: post → StyleBefore pre →
      (∀ c ∈ a, c < 0xA0) ∧ (∀ c ∈ b, c < 0xA0) ∧ ¬ EscBefore pre)
    {C₁ C₂ : Ctx} {X₁ X₂ : Ext} (h₁ : C₁.S = srcL segs) (h₂ : C₂.S = srcR segs)
    (hX : ExtRel segs X₁ X₂) (E : Inputs C₁ X₁ C₂ X₂) {Γ : Env} {ts : Forest}
    (h : MatchT visible C₁.S X₁ (.ref goal) 0 [] (some (C₁.S.size, Γ, ts)))
    (hc : Covered segs 0 C₁.S.size ts) :
    SameUpToWs C₁.S X₁ C₂.S X₂ ∧
      ∃ c₁ c₂, construct C₁ X₁ = some c₁ ∧ construct C₂ X₂ = some c₂ ∧ erase c₁ = erase c₂ := by
  refine in_tags ⟨?_, hmax, hcomment, hstyle⟩ h₁ h₂ hX E h hc
  intro pre a b post hp
  obtain ⟨h1, h2, ⟨d, hd, -⟩, h4⟩ := hrun pre a b post hp
  have h3 : b ≠ [] := by intro h; rw [h] at hd; cases hd
  refine ⟨h1, h3, h2, fun c hc => ?_⟩
  rcases h4 c hc with h | h
  · exact lineTerminator_ws h
  · exact h

/-! ## notation.ws.optional -/

/-- The match of `_` at any position (notation.ws.optional): it never fails, and its tree is the
    longest run, which may be empty. -/
theorem optional_match {S : Array Nat} {X : Ext} {j k : Nat} (h : WsRun S j k) (Γ : Env) :
    ∃ cs, MatchT visible S X (.ref NT.OptionalWhiteSpace) j Γ
      (some (k, Γ, [.node NT.OptionalWhiteSpace j k cs])) := by
  have hm := (optional_iff (S := S) (X := X) j Γ (some (k, Γ))).mpr ⟨k, rfl, h⟩
  obtain ⟨r, h1, h2⟩ := (match_visible hm).toMatchT
  cases r with
  | none => simp [strip] at h2
  | some p =>
    obtain ⟨k', Γ', ts⟩ := p
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨_, _, cs, _, rfl, _, _⟩ := visible_ref h1
    exact ⟨cs, h1⟩

/-- **Where a production uses `_`, any number of white space code points, including none, may
    appear** (notation.ws.optional): a part `e₁` of a production, followed by any run of white
    space, followed by the next part `e₂`, is a match of `e₁ _ e₂`, and every match of `e₁ _ e₂` is
    of this form. -/
theorem optional_parts {S : Array Nat} {X : Ext} {e₁ e₂ : Expr} {i l : Nat} {Γ Γ' : Env}
    {ts : Forest} :
    MatchT visible S X (.seq e₁ (.seq (.ref NT.OptionalWhiteSpace) e₂)) i Γ (some (l, Γ', ts)) ↔
      ∃ j k Γ₁ u v cs, MatchT visible S X e₁ i Γ (some (j, Γ₁, u)) ∧ WsRun S j k ∧
        MatchT visible S X (.ref NT.OptionalWhiteSpace) j Γ₁
          (some (k, Γ₁, [.node NT.OptionalWhiteSpace j k cs])) ∧
        MatchT visible S X e₂ k Γ₁ (some (l, Γ', v)) ∧
        ts = u ++ .node NT.OptionalWhiteSpace j k cs :: v := by
  constructor
  · intro h
    obtain ⟨j, Γ₁, u, w, h1, h2, rfl⟩ := seq_inv h
    obtain ⟨k, Γ₂, x, v, h4, h3, rfl⟩ := seq_inv h2
    obtain ⟨_, _, cs, _, rfl, rfl, _⟩ := visible_ref h4
    have := (optional_iff (S := S) (X := X) j Γ₂ _).mp (hide_match h4).toMatch
    obtain ⟨k', h6, h5⟩ := this
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true] at h6
    subst h6
    exact ⟨j, _, _, u, v, cs, h1, h5, h4, h3, rfl⟩
  · rintro ⟨j, k, Γ₁, u, v, cs, h1, -, h2, h3, rfl⟩
    exact .seqOk h1 (.seqOk h2 h3)

/-- **The presence and the number of the white space code points do not change the construct**
    (notation.ws.optional): if, in two source texts, `e₁` matches with the same items, and after
    a run of white space, of any length in each text and perhaps empty, `e₂` matches with the same
    items, then `e₁ _ e₂` matches in both texts, with the same items. -/
theorem optional_same {S₁ S₂ : Array Nat} {X₁ X₂ : Ext}
    (hX₁ : ExtSound External.mayBeEmpty S₁ X₁) (hX₂ : ExtSound External.mayBeEmpty S₂ X₂)
    {e₁ e₂ : Expr} {i₁ j₁ k₁ l₁ i₂ j₂ k₂ l₂ : Nat} {Γ Γ₁ Γ' Δ Δ₁ Δ' : Env} {u₁ v₁ u₂ v₂ : Forest}
    (a₁ : MatchT visible S₁ X₁ e₁ i₁ Γ (some (j₁, Γ₁, u₁))) (w₁ : WsRun S₁ j₁ k₁)
    (b₁ : MatchT visible S₁ X₁ e₂ k₁ Γ₁ (some (l₁, Γ', v₁)))
    (a₂ : MatchT visible S₂ X₂ e₁ i₂ Δ (some (j₂, Δ₁, u₂))) (w₂ : WsRun S₂ j₂ k₂)
    (b₂ : MatchT visible S₂ X₂ e₂ k₂ Δ₁ (some (l₂, Δ', v₂)))
    (ha : items S₁ i₁ j₁ u₁ = items S₂ i₂ j₂ u₂) (hb : items S₁ k₁ l₁ v₁ = items S₂ k₂ l₂ v₂) :
    ∃ ts₁ ts₂,
      MatchT visible S₁ X₁ (.seq e₁ (.seq (.ref NT.OptionalWhiteSpace) e₂)) i₁ Γ
        (some (l₁, Γ', ts₁)) ∧
      MatchT visible S₂ X₂ (.seq e₁ (.seq (.ref NT.OptionalWhiteSpace) e₂)) i₂ Δ
        (some (l₂, Δ', ts₂)) ∧
      items S₁ i₁ l₁ ts₁ = items S₂ i₂ l₂ ts₂ := by
  obtain ⟨cs₁, m₁⟩ := optional_match (X := X₁) w₁ Γ₁
  obtain ⟨cs₂, m₂⟩ := optional_match (X := X₂) w₂ Δ₁
  refine ⟨_, _, .seqOk a₁ (.seqOk m₁ b₁), .seqOk a₂ (.seqOk m₂ b₂), ?_⟩
  have one : ∀ {S : Array Nat} {X : Ext} (_ : ExtSound External.mayBeEmpty S X)
      {i j k l : Nat} {Γ Γ₁ Γ' : Env} {u v cs : Forest},
      MatchT visible S X e₁ i Γ (some (j, Γ₁, u)) →
      MatchT visible S X (.ref NT.OptionalWhiteSpace) j Γ₁
        (some (k, Γ₁, [.node NT.OptionalWhiteSpace j k cs])) →
      MatchT visible S X e₂ k Γ₁ (some (l, Γ', v)) →
      items S i l (u ++ ([.node NT.OptionalWhiteSpace j k cs] ++ v)) =
        items S i j u ++ .ws :: items S k l v := by
    intro S X hX i j k l Γ Γ₁ Γ' u v cs a m b
    have ta := tiled_of_match visible_hidden hX a rfl
    have tm := tiled_of_match visible_hidden hX m rfl
    have tb := tiled_of_match visible_hidden hX b rfl
    rw [items_append S ta (tm.append tb), items_append S tm tb, items_node]
    simp [itemT]
  rw [one hX₁ a₁ m₁ b₁, one hX₂ a₂ m₂ b₂, ha, hb]

end SvelteSyntax.Pkg00Front03
