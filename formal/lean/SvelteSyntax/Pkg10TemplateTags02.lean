/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-02: the code of a source text whose
  farthest failures are inside a special tag `{@...}` (sec-special-tags,
  sec-grammar-notation-syntax-errors).

  `Pkg09ControlFlow01.syntaxErrorBlk` reads the failures at a block tag by its own rules, and gives
  the other failures to `Int.classifyInt`. The rules of `Int.classifyInt` (style sheets, start tags,
  end tags, attribute values and so on) read the whole stack of a failure, so this file first shows
  which nonterminals can be around a node: those from which `Node` can be reached
  (`nodeNTs`, `outer_frames`). None of those rules applies to them (`Clean`), so what decides is the
  tag itself: `tagAt` finds it (`tagAt_special`), and its code is that of render.special.unknown-tag
  (`special_unknown`) or, after a name, that of `__` (`special_space`).
-/
import SvelteSyntax.Pkg09ControlFlow01Theorems

namespace SvelteSyntax.Pkg10TemplateTags02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {i j k n pm t u : Nat} {c : String} {Γ : Env}
  {fs s : Stk} {ex : Expected} {ts : Bool}

/-! ## What can be around a node -/

/-- The nonterminals from which `Node` can be reached outside lookaheads
    (sec-grammar-notation-productions, sec-fragments): the component, the contents, the elements and
    the blocks with their clauses. -/
def nodeNTs : List Nat :=
  [6, 14, 15, 16, 21, 25, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 65, 66, 67, 68, 69, 71, 75, 77,
    79, 80, 82, 83, 87, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]

/-- Whether an expression refers to no nonterminal of `R` outside lookaheads, whose failures are not
    recorded (sec-grammar-notation-syntax-errors). -/
def avoids (R : List Nat) : Expr → Bool
  | .ref k => !R.contains k
  | .seq a b | .choice a b => avoids R a && avoids R b
  | .opt a | .star a | .plus a | .capture _ a => avoids R a
  | _ => true

/-- A production outside `nodeNTs` refers to nonterminals outside `nodeNTs` only
    (sec-grammar-notation-productions). -/
theorem nodeNTs_closed : (List.range grammar.rules.size).all (fun k => nodeNTs.contains k ||
    (grammar.rules[k]?).any (avoids nodeNTs)) = true := by decide +kernel

/-- A path from an expression that does not refer to `nodeNTs` never invokes one of them
    (sec-match). -/
theorem avoids_frames {e a : Expr} {i q : Nat} {Γ Δ : Env} {s : Stk}
    (h : Chain grammar S X e i Γ s a q Δ) : avoids nodeNTs e = true → ∀ f ∈ s, f.1 ∉ nodeNTs := by
  induction h with
  | here => exact fun _ => by simp
  | capture _ ih | opt _ ih | starIn _ ih | starNext _ _ ih => exact fun h => ih h
  | seqL _ ih | choiceL _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).1
  | seqR _ _ ih | choiceR _ _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).2
  | plus _ ih => exact fun h => ih (by simpa [avoids] using h)
  | @call k b i Γ s t q Δ hk _ ih =>
    intro h
    have hn : nodeNTs.contains k = false := by simpa [avoids] using h
    have hb := (List.all_eq_true.mp nodeNTs_closed) k
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
    rw [hn, hk] at hb
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ih (by simpa using hb) f hf
    · rw [List.mem_singleton.mp hf]
      exact fun hm => by rw [List.contains_iff_mem.mpr hm] at hn; cases hn

/-- **The frames around a node** (sec-match, sec-fragments): on every path of Match, each invocation
    around an invocation of `Node` is one of `nodeNTs`. -/
theorem outer_frames {e a : Expr} {i q : Nat} {Γ Δ : Env} {s : Stk}
    (h : Chain grammar S X e i Γ s a q Δ) :
    ∀ (s₁ s₂ : Stk) (j : Nat), s = s₁ ++ (16, j) :: s₂ → ∀ f ∈ s₂, f.1 ∈ nodeNTs := by
  induction h with
  | here => intro s₁ s₂ j h; simp at h
  | capture _ ih | seqL _ ih | seqR _ _ ih | choiceL _ ih | choiceR _ _ ih | opt _ ih | starIn _ ih
    | starNext _ _ ih | plus _ ih => exact ih
  | @call k b i Γ s t q Δ hk hc ih =>
    intro s₁ s₂ j h f hf
    rcases List.eq_nil_or_concat s₂ with rfl | ⟨s₃, g, rfl⟩
    · cases hf
    · have h' : s ++ [(k, i)] = (s₁ ++ (16, j) :: s₃) ++ [g] := by simpa using h
      obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      rw [List.concat_eq_append] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact ih _ _ _ h1 f hf
      · rw [List.mem_singleton.mp hf]
        apply Classical.byContradiction
        intro hn
        have hb := (List.all_eq_true.mp nodeNTs_closed) k
          (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
        have hn' : nodeNTs.contains k = false := by
          cases hc : nodeNTs.contains k with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hn
        rw [hn', hk] at hb
        exact avoids_frames hc (by simpa using hb) (16, j) (by rw [h1]; simp) (by simp [nodeNTs])

/-! ## Stacks without a frame that the other rules read -/

/-- The nonterminals that can be on the stack of a failure inside a special tag
    (sec-special-tags): those around the node, and those of the special tags. -/
def cleanNTs : List Nat := nodeNTs ++ [1, 86, 89, 90, 91, 93]

/-- Every frame of the stack is one of `cleanNTs` (sec-grammar-notation-syntax-errors). -/
def Clean (fs : Stk) : Prop := ∀ f ∈ fs, f.1 ∈ cleanNTs

theorem Clean.find (h : Clean fs) (hk : cleanNTs.contains k = false) : fs.find? (·.1 == k) = none := by
  rw [List.find?_eq_none]
  intro f hf hc
  rw [beq_iff_eq] at hc
  have := List.contains_iff_mem.mpr (h f hf)
  rw [hc, hk] at this; cases this

theorem Clean.any {p : Nat × Nat → Bool} (h : Clean fs) (hp : ∀ f : Nat × Nat, f.1 ∈ cleanNTs → p f = false) :
    fs.any p = false := List.any_eq_false.mpr fun f hf => by rw [hp f (h f hf)]; simp

theorem Clean.filter {p : Nat × Nat → Bool} (h : Clean fs) : Clean (fs.filter p) :=
  fun f hf => h f (List.mem_filter.mp hf).1

theorem Clean.cons {f : Nat × Nat} (h : Clean fs) (hf : f.1 ∈ cleanNTs) : Clean (f :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact h g hg

/-- No nonterminal of a start tag or of an attribute value is in `cleanNTs` (sec-start-tags). -/
theorem clean_start : ∀ k ∈ cleanNTs, startTagParts.contains k = false ∧ (k == NT.AttributeValue) = false ∧
    (k == NT.RegularElementTextareaContent) = false ∧ (k == NT.Css) = false := by decide

/-! ## The tag -/

/-- A run of code points that satisfy `p` ends, backwards, at its first one. -/
theorem backWhile_eq {p : Nat → Bool} {a : Nat} : ∀ (n i : Nat), a ≤ i → i - a ≤ n →
    (∀ m, a ≤ m → m < i → p (cpAt S m) = true) → (a = 0 ∨ p (cpAt S (a - 1)) = false) →
    backWhile S p n i = a := by
  intro n
  induction n with
  | zero => intro i h1 h2 _ _; unfold backWhile; omega
  | succ n ih =>
    intro i h1 h2 h3 h4
    unfold backWhile
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · have hi : (decide (i > 0) && p (cpAt S (i - 1))) = true := by
        rw [h3 (i - 1) (by omega) (by omega)]; simp; omega
      rw [ite_eq_left hi]
      exact ih (i - 1) (by omega) (by omega) (fun m hm hm' => h3 m hm (by omega)) h4
    · have hi : (decide (a > 0) && p (cpAt S (a - 1))) = false := by
        rcases h4 with h | h
        · simp [h]
        · simp [h]
      rw [ite_eq_right (by simp [hi])]

/-- The farthest position `pm` is after the marker `@` at `u` of the tag at `t`, and only letters are
    between them (sec-special-tags). -/
structure AtTag (S : Array Nat) (t u pm : Nat) : Prop where
  tag : Tag S t u 64
  lt : u < pm
  letters : ∀ m, u < m → m < pm → isAsciiLetter (cpAt S m) = true

theorem AtTag.size (h : AtTag S t u pm) : pm ≤ S.size := by
  apply Classical.byContradiction
  intro hn
  have h1 := (Array.getElem?_eq_some_iff.mp h.tag.marker).1
  have := h.letters (pm - 1) (by omega) (by have := h.lt; omega)
  have h2 : cpAt S (pm - 1) = 0x110000 := cpAt_end (by omega)
  rw [h2] at this; cases this

/-- The code point before `pm` is `@` or a letter. -/
theorem AtTag.before (h : AtTag S t u pm) : ∀ d, d = 60 ∨ d = 47 ∨ d = 123 → (cpAt S (pm - 1) == d) = false := by
  intro d hd
  have hlt := h.lt
  rcases Nat.lt_or_eq_of_le (show u ≤ pm - 1 by omega) with hu | hu
  · have := h.letters (pm - 1) hu (by omega)
    rw [beq_eq_false_iff_ne]
    intro hc
    rw [hc] at this
    rcases hd with rfl | rfl | rfl <;> cases this
  · rw [← hu, cpAt_some h.tag.marker]
    rcases hd with rfl | rfl | rfl <;> rfl

theorem AtTag.notWs (h : AtTag S t u pm) : isWs (cpAt S (pm - 1)) = false := by
  have hlt := h.lt
  rcases Nat.lt_or_eq_of_le (show u ≤ pm - 1 by omega) with hu | hu
  · have hl := h.letters (pm - 1) hu (by omega)
    generalize cpAt S (pm - 1) = c at hl
    simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [isWs, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne,
      decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · rw [← hu, cpAt_some h.tag.marker]; rfl

/-- **The tag of a failure inside a special tag** (render.special.unknown-tag): `tagAt` finds the `{`
    and the `@`. -/
theorem tagAt_special (h : AtTag S t u pm) : tagAt S pm = some (t, u) := by
  have hsz := h.size
  have hlt := h.lt
  have hu : cpAt S u = 64 := cpAt_some h.tag.marker
  have hb : backWhile S isWs S.size pm = pm :=
    backWhile_eq _ _ (Nat.le_refl _) (by omega) (fun _ _ _ => by omega) (.inr h.notWs)
  have hk : backWhile S isAsciiLetter S.size pm = u + 1 :=
    backWhile_eq _ _ (by omega) (by omega) (fun m h1 h2 => h.letters m (by omega) h2)
      (.inr (by rw [Nat.add_sub_cancel, hu]; rfl))
  have hw := h.tag.space
  have h1 := hw.1
  have ht : backWhile S isWs S.size u = t + 1 := by
    refine backWhile_eq _ _ h1 (by omega) (fun m h2 h3 => isWs_cpAt.mpr (hw.2.1 m h2 h3)) (.inr ?_)
    rw [Nat.add_sub_cancel, cpAt_some h.tag.brace]; rfl
  unfold tagAt
  simp only [hb, h.before 123 (by simp), hk, Nat.add_sub_cancel, hu]
  simp [ht, hu, cpAt_some h.tag.brace]

/-- The position is not in a continuation tag (sec-blocks-syntax-errors). -/
theorem no_cont (h : AtTag S t u pm) (x : Failure) : contContext S pm x = none := by
  unfold contContext
  simp only [tagAt_special h, cpAt_some h.tag.marker]
  repeat' split
  all_goals first | rfl | contradiction

/-- **The code of the tag** (render.special.unknown-tag): `expected_tag` when `@` is not followed by
    `html`, `render`, `const` or `debug`, and none otherwise. -/
theorem tagCode_special (h : AtTag S t u pm) (hc : Clean fs) : tagCode S pm ⟨ex, fs⟩ =
    if ["html", "render", "const", "debug"].any (hasAt S (u + 1)) then none else some "expected_tag" := by
  have h1 : (fs.any fun (k, s) => decide (s ≤ t) &&
      (k == NT.AttributeValue || k == NT.RegularElementTextareaContent)) = false :=
    hc.any fun f hf => by simp only [(clean_start _ hf).2.1, (clean_start _ hf).2.2.1, Bool.or_self, Bool.and_false]
  have h2 : ((fs.filter (·.2 < t)).any fun (k, _) => startTagParts.contains k) = false :=
    hc.filter.any fun f hf => (clean_start _ hf).1
  unfold tagCode
  simp only [tagAt_special h, cpAt_some h.tag.marker, h1, h2]
  simp

/-! ## The specific codes -/

/-- The frames that `specificCode` looks for at a position before the end of the source text
    (sec-grammar-notation-syntax-errors). -/
theorem clean_frames (hc : Clean fs) : ∀ k ∈ [NT.CssNth, NT.CssPseudoArguments, NT.CssComplexSelector,
    NT.CssPseudoComplexSelector, NT.CssPercentage, NT.CssSelectorList, NT.CssValueItem, NT.CssIdentifier,
    NT.EndTag, NT.StartTagItem, NT.Attribute, NT.ComponentStaticAttribute, NT.Css, NT.IdentifierStart],
    fs.find? (·.1 == k) = none := by
  intro k hk
  refine hc.find ?_
  revert k
  decide

/-- What the head of the stack of a failure inside a special tag is (sec-special-tags): the production
    of the tag, for one of its literals, or `__` after the name. -/
inductive Inner (pm t : Nat) : Stk → Expected → Prop
  | lit {k m : Nat} {cs : List Nat} {s : Stk} : k ∈ [89, 90, 91, 93] →
      Inner pm t ((k, t) :: s) (.lit cs m)
  | space {k : Nat} {s : Stk} : k ∈ [89, 90, 91, 93] → Inner pm t ((1, pm) :: (k, t) :: s) .cls

/-- **Inside a special tag, the specific code is that of the tag**
    (sec-grammar-notation-syntax-errors). -/
theorem specific_special (h : AtTag S t u pm) (hc : Clean fs) (hi : Inner pm t fs ex) :
    specificCode S X pm ⟨ex, fs⟩ = tagCode S pm ⟨ex, fs⟩ := by
  have hlt := h.lt
  have h60 := h.before 60 (by simp)
  have h47 := h.before 47 (by simp)
  have hf := clean_frames hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -⟩ := hf
  have hk : ∀ k ∈ [89, 90, 91, 93], (k == NT.Comment) = false ∧ (k == NT.RegularElement) = false ∧
      (k == NT.ScriptElement) = false ∧ (k == NT.StyleElement) = false ∧ (k == NT.Identifier) = false ∧
      contents.contains k = false ∧ tags.contains k = true ∧ startTagParts.contains k = false ∧
      (k == NT.RegularElementTextareaContent) = false := by decide
  have h1 : (1 == NT.Comment) = false ∧ (1 == NT.RegularElement) = false ∧
      (1 == NT.ScriptElement) = false ∧ (1 == NT.StyleElement) = false ∧ (1 == NT.Identifier) = false ∧
      contents.contains 1 = false ∧ tags.contains 1 = false ∧ startTagParts.contains 1 = false ∧
      (1 == NT.RegularElementTextareaContent) = false ∧ (1 == NT.Css) = false := by decide
  by_cases he : pm ≥ S.size
  · cases hi with
    | @lit k m cs s hm =>
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hk k hm
      have hw : specificCode.openWalk ((k, t) :: s) = none := by
        unfold specificCode.openWalk; simp only [g6, g7]; rfl
      unfold specificCode
      simp only [he, ite_true, List.head?_cons, List.map_cons, Option.any_some, g1, Bool.false_and,
        Option.some_beq_some, g2, g3, g4, h60, Bool.and_false, Bool.or_self, Bool.false_eq_true, ite_false, hw]
      rw [List.find?_cons_of_pos (by simp only [g7, Bool.or_true])]
      simp only [Option.any_some, g8, g9, Bool.or_self, Bool.false_eq_true, ite_false]
    | @space k s hm =>
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hk k hm
      obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := h1
      have hw : specificCode.openWalk ((1, pm) :: (k, t) :: s) = none := by
        unfold specificCode.openWalk; simp only [l6, l7, l8, l1, l9, l10]
        unfold specificCode.openWalk; simp only [g6, g7]; rfl
      unfold specificCode
      simp only [he, ite_true, List.head?_cons, List.map_cons, Option.any_some, l1, Bool.false_and,
        Option.some_beq_some, l2, l3, l4, h60, Bool.and_false, Bool.or_self, Bool.false_eq_true, ite_false, hw]
      rw [List.find?_cons_of_neg (by simp only [l6, l7, l8, l9, Bool.or_self]; simp),
        List.find?_cons_of_pos (by simp only [g7, Bool.or_true])]
      simp only [Option.any_some, g8, g9, Bool.or_self, Bool.false_eq_true, ite_false]
  · have hnm : (ex == Expected.notMatched) = false := by cases hi <;> rfl
    unfold specificCode
    simp only [he, Bool.false_eq_true, ite_false, hnm, Bool.false_and, f1, f2, f3, f4, f5,
      f6, f7, f8, f9, f10, f11, f12, f13, h60, h47, Bool.and_false, Option.map_none, Option.any_none, Option.isSome_none,
      Bool.or_self]
    cases hi <;> simp

/-! ## The code of the source text -/

/-- No rule of sec-blocks-syntax-errors reads a failure inside a special tag. -/
theorem no_block (ha : Around pm fs) (hi : Inner pm t fs ex) :
    blockCode S X ts pm ⟨ex, fs⟩ = none ∧ tagWeak S pm ⟨ex, fs⟩ = none ∧
      inCommentTag S pm ⟨ex, fs⟩ = false := by
  refine ⟨ha.code (.inl (by cases hi <;> simp)), ?_, ?_⟩
  · unfold tagWeak eofInClause
    rw [ha.outside.inTag]
    simp only
    cases hr : readTag fs with
    | none => simp
    | some f =>
      have h : ∀ k ∈ contents, [NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse, NT.AwaitBlockThen,
        NT.AwaitBlockCatch].contains k = false := by decide
      simp only [h _ (List.contains_iff_mem.mp (ha.outside _ hr))]
      simp
  · unfold inCommentTag
    simp only
    cases hr : readTag fs with
    | none => rfl
    | some f => simp only [(content_not_tag (ha.outside _ hr)).2.1, Bool.false_and]

/-- What is known of the failures of the run of a source text whose farthest failures are inside the
    special tag at `t` (sec-grammar-notation-syntax-errors). -/
structure Farthest (S : Array Nat) (X : Ext) (D : DeclOracle) (t u pm : Nat) (fl : FarthestL) : Prop where
  tag : AtTag S t u pm
  pos : fl.pos = pm
  decls : Int.declCodeInt S X D fl.decls = none
  some : fl.fails ≠ []
  fails : ∀ y ∈ fl.fails, Around pm y.fail.stack ∧ Clean y.fail.stack ∧ Inner pm t y.fail.stack y.fail.expected

theorem findSome_const {α : Type} {f : α → Option String} {l : List α} (hl : l ≠ []) (h : ∀ x ∈ l, f x = some c) :
    l.findSome? f = some c := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => rw [List.findSome?_cons, h a List.mem_cons_self]

/-- No style sheet is read (css.syntax.expected-token-eof). -/
theorem css_none {fl : FarthestL} (h : Farthest S X D t u pm fl) : cssEof S fl.toFarthest = none := by
  have : (fl.toFarthest.fails.any fun x => x.stack.any (·.1 == NT.Css)) = false := by
    rw [List.any_eq_false]
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ fl.fails, y.fail = x := by
      simpa [FarthestL.toFarthest] using hx
    rw [(h.fails y hy).2.1.any fun f hf => (clean_start _ hf).2.2.2]
    simp
  unfold cssEof
  simp only [this, Bool.not_false, Bool.or_true, ite_true]

/-- The rules before the specific codes give no code (sec-blocks-syntax-errors, css.syntax.expected-token-eof,
    each.continuation-precedence). -/
theorem classify_rest {fl : FarthestL} (h : Farthest S X D t u pm fl) :
    classifyBlk S X ts D fl = Int.classifyRest S X ts fl := by
  have hpos := h.pos
  subst hpos
  rw [classifyBlk_eq_int S X ts D fl fun y hy =>
    no_block (h.fails y hy).1 (h.fails y hy).2.2]
  have h2 : fl.fails.findSome? (fun x => Int.contPrecedence S X fl.pos x.fail) = none := by
    rw [List.findSome?_eq_none_iff]
    intro y _
    unfold Int.contPrecedence
    rw [no_cont h.tag]
  unfold Int.classifyInt
  rw [h.decls, css_none h, h2]

/-- The specific code of a failure inside the tag, in the classifier. -/
theorem specific_step {fl : FarthestL} (h : Farthest S X D t u pm fl) {y : FailureL} (hy : y ∈ fl.fails) :
    (fixCont S fl.toFarthest.pos y.fail (specificCode S X fl.toFarthest.pos y.fail)).map
        (refineAuto S fl.toFarthest.pos y) =
      if ["html", "render", "const", "debug"].any (hasAt S (u + 1)) then none else some "expected_tag" := by
  obtain ⟨h1, h2, h3⟩ := h.fails y hy
  have hp : fl.toFarthest.pos = pm := h.pos
  have hs : specificCode S X pm y.fail = _ := (specific_special h.tag h2 h3).trans (tagCode_special h.tag h2)
  rw [hp, hs]
  have hf : ∀ c, fixCont S pm y.fail c = c := by
    intro c
    unfold fixCont
    rw [no_cont h.tag]
  rw [hf]
  split <;> rfl

/-- **An unknown special tag** (render.special.unknown-tag): when no name of a special tag follows `@`, the
    code of the source text is `expected_tag`. -/
theorem special_unknown {fl : FarthestL} (h : Farthest S X D t u pm fl)
    (hn : ["html", "render", "const", "debug"].any (hasAt S (u + 1)) = false) :
    classifyBlk S X ts D fl = "expected_tag" := by
  have h1 : fl.fails.findSome? (fun x => (fixCont S fl.toFarthest.pos x.fail
      (specificCode S X fl.toFarthest.pos x.fail)).map (refineAuto S fl.toFarthest.pos x)) = some "expected_tag" :=
    findSome_const h.some fun y hy => by rw [specific_step h hy, hn]; rfl
  rw [classify_rest h]
  unfold Int.classifyRest
  simp only [css_none h, h1]

/-- **A special tag without white space after its name** (render.special.name-whitespace): when the name is
    there and the farthest failures are those of `__` after it, the code is `expected_whitespace`. -/
theorem special_space {fl : FarthestL} (h : Farthest S X D t u pm fl)
    (hn : ["html", "render", "const", "debug"].any (hasAt S (u + 1)) = true)
    (hx : ∀ y ∈ fl.fails, y.fail.expected = .cls) :
    classifyBlk S X ts D fl = "expected_whitespace" := by
  have h1 : fl.fails.findSome? (fun x => (fixCont S fl.toFarthest.pos x.fail
      (specificCode S X fl.toFarthest.pos x.fail)).map (refineAuto S fl.toFarthest.pos x)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro y hy
    rw [specific_step h hy, hn]; rfl
  have h2 : fl.toFarthest.fails.findSome? (defaultCode S X ts fl.toFarthest.pos true) =
      some "expected_whitespace" := by
    refine findSome_const (by simpa [FarthestL.toFarthest] using h.some) fun x hx' => ?_
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ fl.fails, y.fail = x := by
      simpa [FarthestL.toFarthest] using hx'
    obtain ⟨-, g2, g3⟩ := h.fails y hy
    rw [show fl.toFarthest.pos = pm from h.pos]
    have g4 := clean_frames g2 NT.IdentifierStart (by simp)
    have hc := hx y hy
    generalize y.fail = z at g3 g4 hc
    obtain ⟨ex, fs⟩ := z
    simp only at g3 g4 hc
    subst hc
    cases g3 with
    | space => simp [defaultCode, g4]
  rw [classify_rest h]
  unfold Int.classifyRest
  simp only [css_none h, h1, h2]

end SvelteSyntax.Pkg10TemplateTags02
