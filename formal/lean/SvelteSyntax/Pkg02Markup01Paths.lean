/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: the failures that the run of a source text
  records are **exactly** the failures of the paths of Match at the position where it stops being
  matchable (sec-grammar-notation-syntax-errors, sec-match).

  `RowsFailures.lean` proves that every recorded failure ends a path of Match and that no path
  fails after the farthest position. This file adds the converse at that position, and the state of
  HandleStartTag and HandleEndTag (sec-closed-by-end-tag) as the sequence of the elements closed by
  a start tag and of the end tags that the path has read:

  * `MatchE` is a successful Match (`MatchE.toMatch`, `Match.toMatchE`) with those events, and
    `Path` a path of Match (`RowsFail.Chain`, `Path.toChain`, `Path.ofChain`) with the events of the
    text before its end;
  * `Fails S X p y` says that the end of a path of the match of the source text fails at `p`, and
    `StopsAt S X p` that this happens at `p` and nowhere after `p`: the source text stops being
    matchable at `p`;
  * `mem_fails_iff`: if the source text stops being matchable at `p`, the run records exactly the
    failures of the paths at `p`. `farthest_eq` and `stops_end` give that position;
  * `lastOf_iff`: lastAutoClosed after the events of a path is the last element closed by a start
    tag, unless a later end tag closed its parent (or a node around it).
-/
import SvelteSyntax.Pkg02Markup01

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Errors SvelteSyntax.Full SvelteSyntax.RowsFail

/-! ## Events -/

/-- What HandleStartTag and HandleEndTag see of the text that a path has read
    (sec-closed-by-end-tag): an element closed by a start tag, with the number of entries of the
    stack of open nodes after it is popped (HandleStartTag step 2.c), and an end tag, with the
    number of entries after its element is popped (HandleEndTag step 4). -/
inductive Ev where
  | closed (a : AutoClosed)
  | ended (depth : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

/-- lastAutoClosed after one event (HandleStartTag step 2.c, HandleEndTag step 5,
    sec-closed-by-end-tag). -/
def Ev.apply : Option AutoClosed → Ev → Option AutoClosed
  | _, .closed a => some a
  | some a, .ended d => if d < a.depth then none else some a
  | none, .ended _ => none

/-- lastAutoClosed after a sequence of events, from `L` (sec-closed-by-end-tag). -/
def lastOf (L : Option AutoClosed) (es : List Ev) : Option AutoClosed := es.foldl Ev.apply L

/-- The event of a positive lookahead `&e` that matches (html.autoclose.start-tag): the
    nonterminals `RegularElementClosedBy...` close the innermost element. -/
def andEvs (S : Array Nat) (e : Expr) (stk : List (Nat × Nat)) : List Ev :=
  match e with
  | .ref k =>
    if closedByNTs.contains k then
      match innerElement stk with
      | some ((_, t), outer) => [.closed { tag := startTagName S t, depth := depthOf outer }]
      | none => []
    else []
  | _ => []

/-- The event of a nonterminal that matched (sec-closed-by-end-tag): `EndTag` closes the innermost
    element. -/
def refEvs (k : Nat) (stk : List (Nat × Nat)) : List Ev :=
  if k = Generated.NT.EndTag then
    match innerElement stk with
    | some (_, outer) => [.ended (depthOf outer)]
    | none => []
  else []

theorem afterAnd_eq (S : Array Nat) (e : Expr) (stk : List (Nat × Nat)) (L : Option AutoClosed) :
    afterAnd S e stk L = lastOf L (andEvs S e stk) := by
  cases e <;> try rfl
  rename_i k
  simp only [afterAnd, andEvs]
  cases closedByNTs.contains k
  · rfl
  · simp only [ite_true]
    cases innerElement stk <;> rfl

theorem afterRef_eq (k : Nat) (stk : List (Nat × Nat)) (L : Option AutoClosed) :
    afterRef k stk L = lastOf L (refEvs k stk) := by
  unfold afterRef refEvs
  split
  · cases L <;> cases innerElement stk <;> rfl
  · rfl

theorem lastOf_append (L : Option AutoClosed) (a b : List Ev) :
    lastOf L (a ++ b) = lastOf (lastOf L a) b := by simp [lastOf, List.foldl_append]

/-- **lastAutoClosed in terms of the text read** (html.autoclose.end-tag-error-autoclosed,
    sec-closed-by-end-tag): from an empty lastAutoClosed, after the events `es` it is `a` exactly
    when `a` is the last element of `es` that a start tag closed, and no end tag after it left fewer
    open nodes than there were when `a` was closed, that is, there was no end tag after which the
    parent of `a` was no longer open. The end of a block is no event: if it closed the parent, the next
    end tag of any element clears lastAutoClosed. -/
theorem lastOf_iff (es : List Ev) (a : AutoClosed) :
    lastOf none es = some a ↔ ∃ pre post, es = pre ++ .closed a :: post ∧
      ∀ e ∈ post, ∃ d, e = .ended d ∧ a.depth ≤ d := by
  suffices h : ∀ (es : List Ev) (L : Option AutoClosed), lastOf L es = some a ↔
      (∃ pre post, es = pre ++ .closed a :: post ∧ ∀ e ∈ post, ∃ d, e = .ended d ∧ a.depth ≤ d) ∨
      (L = some a ∧ ∀ e ∈ es, ∃ d, e = .ended d ∧ a.depth ≤ d) by
    simpa using h es none
  intro es
  induction es with
  | nil => intro L; simp [lastOf]
  | cons e es ih =>
    intro L
    show lastOf (Ev.apply L e) es = some a ↔ _
    rw [ih]
    constructor
    · rintro (⟨pre, post, rfl, h⟩ | ⟨h1, h2⟩)
      · exact .inl ⟨e :: pre, post, rfl, h⟩
      · cases e with
        | closed b =>
          simp only [Ev.apply, Option.some.injEq] at h1
          subst h1
          exact .inl ⟨[], es, rfl, h2⟩
        | ended d =>
          cases L with
          | none => simp [Ev.apply] at h1
          | some b =>
            simp only [Ev.apply] at h1
            split at h1
            · cases h1
            · rename_i hd
              simp only [Option.some.injEq] at h1
              subst h1
              refine .inr ⟨rfl, ?_⟩
              intro e' he'
              rcases List.mem_cons.mp he' with rfl | he'
              · exact ⟨d, rfl, Nat.not_lt.mp hd⟩
              · exact h2 e' he'
    · rintro (⟨pre, post, he, h⟩ | ⟨rfl, h⟩)
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .inr ⟨rfl, h⟩
        | cons b pre =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .inl ⟨pre, post, rfl, h⟩
      · obtain ⟨d, rfl, hd⟩ := h e (List.mem_cons_self ..)
        refine .inr ⟨?_, fun e' he' => h e' (List.mem_cons_of_mem _ he')⟩
        simp [Ev.apply, Nat.not_lt.mpr hd]

/-! ## Successful matches with their events, and paths -/

/-- `MatchE g S X stk e i Γ j Δ es`: Match(e, i, Γ) succeeds with the end `j` and the environment
    `Δ` (sec-match), inside the invocations `stk`, and `es` are the events of that match
    (sec-closed-by-end-tag). The constructors are the successful steps of `Match`. -/
inductive MatchE (g : Grammar) (S : Array Nat) (X : Ext) :
    List (Nat × Nat) → Expr → Nat → Env → Nat → Env → List Ev → Prop
  | lit {stk cps ci i Γ j} : litStep S cps ci i = some j → MatchE g S X stk (.lit cps ci) i Γ j Γ []
  | cls {stk neg rs i Γ j} : clsStep S neg rs i = some j → MatchE g S X stk (.cls neg rs) i Γ j Γ []
  | any {stk i Γ j} : anyStep S i = some j → MatchE g S X stk .any i Γ j Γ []
  | ext {stk x i Γ j} : X x i = some j → MatchE g S X stk (.ext x) i Γ j Γ []
  | backref {stk x i Γ j} : backrefStep S Γ x i = some j → MatchE g S X stk (.backref x) i Γ j Γ []
  | ref {stk n b i Γ j Δ es} : g.rules[n]? = some b → MatchE g S X ((n, i) :: stk) b i Γ j Δ es →
      MatchE g S X stk (.ref n) i Γ j Γ (es ++ refEvs n stk)
  | capture {stk x e i Γ j Δ es} : MatchE g S X stk e i Γ j Δ es →
      MatchE g S X stk (.capture x e) i Γ j ((x, slice S i j) :: Δ) es
  | seq {stk e₁ e₂ i Γ j Γ₁ k Δ es fs} : MatchE g S X stk e₁ i Γ j Γ₁ es →
      MatchE g S X stk e₂ j Γ₁ k Δ fs → MatchE g S X stk (.seq e₁ e₂) i Γ k Δ (es ++ fs)
  | choiceL {stk e₁ e₂ i Γ j Δ es} : MatchE g S X stk e₁ i Γ j Δ es →
      MatchE g S X stk (.choice e₁ e₂) i Γ j Δ es
  | choiceR {stk e₁ e₂ i Γ j Δ es} : Match g S X e₁ i Γ none → MatchE g S X stk e₂ i Γ j Δ es →
      MatchE g S X stk (.choice e₁ e₂) i Γ j Δ es
  | opt {stk e i Γ j Δ es} : MatchE g S X stk e i Γ j Δ es → MatchE g S X stk (.opt e) i Γ j Δ es
  | optNone {stk e i Γ} : Match g S X e i Γ none → MatchE g S X stk (.opt e) i Γ i Γ []
  | starDone {stk e i Γ} : Match g S X e i Γ none → MatchE g S X stk (.star e) i Γ i Γ []
  | starStep {stk e i Γ j Γ₁ k Δ es fs} : MatchE g S X stk e i Γ j Γ₁ es →
      MatchE g S X stk (.star e) j Γ₁ k Δ fs → MatchE g S X stk (.star e) i Γ k Δ (es ++ fs)
  | plus {stk e i Γ j Δ es} : MatchE g S X stk (.seq e (.star e)) i Γ j Δ es →
      MatchE g S X stk (.plus e) i Γ j Δ es
  | and {stk e i Γ p} : Match g S X e i Γ (some p) → MatchE g S X stk (.and e) i Γ i Γ (andEvs S e stk)
  | not {stk e i Γ} : Match g S X e i Γ none → MatchE g S X stk (.not e) i Γ i Γ []

/-- `Path g S X stk e i Γ es s t q Δ`: a path of Match (`RowsFail.Chain`, sec-match) from the match of
    `e` at `i` in `Γ`, inside the invocations `stk`, to the match of `t` at `q` in `Δ`, inside the
    invocations `s` (innermost first), where `es` are the events of the matches before `q` along the
    path (sec-closed-by-end-tag). -/
inductive Path (g : Grammar) (S : Array Nat) (X : Ext) :
    List (Nat × Nat) → Expr → Nat → Env → List Ev → List (Nat × Nat) → Expr → Nat → Env → Prop
  | here {stk e i Γ} : Path g S X stk e i Γ [] stk e i Γ
  | capture {stk x a i Γ es s t q Δ} : Path g S X stk a i Γ es s t q Δ →
      Path g S X stk (.capture x a) i Γ es s t q Δ
  | seqL {stk a b i Γ es s t q Δ} : Path g S X stk a i Γ es s t q Δ →
      Path g S X stk (.seq a b) i Γ es s t q Δ
  | seqR {stk a b i Γ j Γ₁ es fs s t q Δ} : MatchE g S X stk a i Γ j Γ₁ es →
      Path g S X stk b j Γ₁ fs s t q Δ → Path g S X stk (.seq a b) i Γ (es ++ fs) s t q Δ
  | choiceL {stk a b i Γ es s t q Δ} : Path g S X stk a i Γ es s t q Δ →
      Path g S X stk (.choice a b) i Γ es s t q Δ
  | choiceR {stk a b i Γ es s t q Δ} : Match g S X a i Γ none → Path g S X stk b i Γ es s t q Δ →
      Path g S X stk (.choice a b) i Γ es s t q Δ
  | opt {stk a i Γ es s t q Δ} : Path g S X stk a i Γ es s t q Δ →
      Path g S X stk (.opt a) i Γ es s t q Δ
  | starIn {stk a i Γ es s t q Δ} : Path g S X stk a i Γ es s t q Δ →
      Path g S X stk (.star a) i Γ es s t q Δ
  | starNext {stk a i Γ j Γ₁ es fs s t q Δ} : MatchE g S X stk a i Γ j Γ₁ es →
      Path g S X stk (.star a) j Γ₁ fs s t q Δ → Path g S X stk (.star a) i Γ (es ++ fs) s t q Δ
  | plus {stk a i Γ es s t q Δ} : Path g S X stk (.seq a (.star a)) i Γ es s t q Δ →
      Path g S X stk (.plus a) i Γ es s t q Δ
  | call {stk k b i Γ es s t q Δ} : g.rules[k]? = some b →
      Path g S X ((k, i) :: stk) b i Γ es s t q Δ → Path g S X stk (.ref k) i Γ es s t q Δ

section
variable {g : Grammar} {S : Array Nat} {X : Ext}

/-- A match with events is a successful match (sec-match). -/
theorem MatchE.toMatch {stk e i Γ j Δ es} (h : MatchE g S X stk e i Γ j Δ es) :
    Match g S X e i Γ (some (j, Δ)) := by
  induction h with
  | @lit _ cps ci i Γ _ h => have := @Match.lit g S X cps ci i Γ; rwa [h] at this
  | @cls _ neg rs i Γ _ h => have := @Match.cls g S X neg rs i Γ; rwa [h] at this
  | @any _ i Γ _ h => have := @Match.any g S X i Γ; rwa [h] at this
  | @ext _ x i Γ _ h => have := @Match.ext g S X x i Γ; rwa [h] at this
  | @backref _ x i Γ _ h => have := @Match.backref g S X x i Γ; rwa [h] at this
  | ref hk _ ih => exact .ref hk ih
  | capture _ ih => exact .capture ih
  | seq _ _ ih1 ih2 => exact .seqOk ih1 ih2
  | choiceL _ ih => exact .choiceOk ih
  | choiceR h _ ih => exact .choiceNext h ih
  | opt _ ih => exact .optOk ih
  | optNone h => exact .optNone h
  | starDone h => exact .starDone h
  | starStep _ _ ih1 ih2 => exact .starStep ih1 ih2
  | plus _ ih => exact .plus ih
  | and h => exact .and h
  | not h => simpa using (Match.not h)

/-- Every successful match has events (sec-match, sec-closed-by-end-tag). -/
theorem Match.toMatchE {e i Γ r} (h : Match g S X e i Γ r) :
    ∀ j Δ, r = some (j, Δ) → ∀ stk, ∃ es, MatchE g S X stk e i Γ j Δ es := by
  induction h with
  | @lit cps ci i Γ =>
    intro j Δ hr stk
    cases hl : litStep S cps ci i <;> simp [hl] at hr
    obtain ⟨rfl, rfl⟩ := hr; exact ⟨_, .lit hl⟩
  | @cls neg rs i Γ =>
    intro j Δ hr stk
    cases hl : clsStep S neg rs i <;> simp [hl] at hr
    obtain ⟨rfl, rfl⟩ := hr; exact ⟨_, .cls hl⟩
  | @any i Γ =>
    intro j Δ hr stk
    cases hl : anyStep S i <;> simp [hl] at hr
    obtain ⟨rfl, rfl⟩ := hr; exact ⟨_, .any hl⟩
  | @ext x i Γ =>
    intro j Δ hr stk
    cases hl : X x i <;> simp [hl] at hr
    obtain ⟨rfl, rfl⟩ := hr; exact ⟨_, .ext hl⟩
  | @backref x i Γ =>
    intro j Δ hr stk
    cases hl : backrefStep S Γ x i <;> simp [hl] at hr
    obtain ⟨rfl, rfl⟩ := hr; exact ⟨_, .backref hl⟩
  | @ref n b i Γ r hk _ ih =>
    intro j Δ hr stk
    cases r <;> simp at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨es, he⟩ := ih _ _ rfl ((n, i) :: stk)
    exact ⟨_, .ref hk he⟩
  | @capture x e i Γ r _ ih =>
    intro j Δ hr stk
    cases r <;> simp at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨es, he⟩ := ih _ _ rfl stk
    exact ⟨_, .capture he⟩
  | seqFail _ _ => intro j Δ hr; cases hr
  | seqOk _ _ ih1 ih2 =>
    intro j Δ hr stk
    obtain ⟨es, he⟩ := ih1 _ _ rfl stk
    obtain ⟨fs, hf⟩ := ih2 _ _ hr stk
    exact ⟨_, .seq he hf⟩
  | choiceOk _ ih =>
    intro j Δ hr stk
    obtain ⟨es, he⟩ := ih _ _ hr stk
    exact ⟨_, .choiceL he⟩
  | choiceNext h1 _ _ ih =>
    intro j Δ hr stk
    obtain ⟨es, he⟩ := ih _ _ hr stk
    exact ⟨_, .choiceR h1 he⟩
  | optOk _ ih =>
    intro j Δ hr stk
    obtain ⟨es, he⟩ := ih _ _ hr stk
    exact ⟨_, .opt he⟩
  | optNone h _ => intro j Δ hr stk; cases hr; exact ⟨_, .optNone h⟩
  | starDone h _ => intro j Δ hr stk; cases hr; exact ⟨_, .starDone h⟩
  | starStep _ _ ih1 ih2 =>
    intro j Δ hr stk
    obtain ⟨es, he⟩ := ih1 _ _ rfl stk
    obtain ⟨fs, hf⟩ := ih2 _ _ hr stk
    exact ⟨_, .starStep he hf⟩
  | plus _ ih =>
    intro j Δ hr stk
    obtain ⟨es, he⟩ := ih _ _ hr stk
    exact ⟨_, .plus he⟩
  | @and e i Γ r h _ =>
    intro j Δ hr stk
    cases r <;> simp at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨_, .and h⟩
  | @not e i Γ r h _ =>
    intro j Δ hr stk
    cases r <;> simp at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨_, .not h⟩

/-- A path with events is a path of `RowsFail.Chain` (sec-match). -/
theorem Path.toChain {stk e i Γ es s t q Δ} (h : Path g S X stk e i Γ es s t q Δ) :
    ∃ s', s = s' ++ stk ∧ Chain g S X e i Γ s' t q Δ := by
  induction h with
  | here => exact ⟨[], rfl, .here⟩
  | capture _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .capture hc⟩
  | seqL _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .seqL hc⟩
  | seqR hm _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .seqR hm.toMatch hc⟩
  | choiceL _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .choiceL hc⟩
  | choiceR hm _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .choiceR hm hc⟩
  | opt _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .opt hc⟩
  | starIn _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .starIn hc⟩
  | starNext hm _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .starNext hm.toMatch hc⟩
  | plus _ ih => obtain ⟨s', h, hc⟩ := ih; exact ⟨s', h, .plus hc⟩
  | @call stk k b i _ _ _ _ _ _ hk _ ih =>
    obtain ⟨s', h, hc⟩ := ih
    exact ⟨s' ++ [(k, i)], by rw [h, List.append_assoc]; rfl, .call hk hc⟩

/-- Every path of `RowsFail.Chain` has events (sec-match, sec-closed-by-end-tag). -/
theorem Path.ofChain {e i Γ s t q Δ} (h : Chain g S X e i Γ s t q Δ) :
    ∀ stk, ∃ es, Path g S X stk e i Γ es (s ++ stk) t q Δ := by
  induction h with
  | here => exact fun stk => ⟨_, .here⟩
  | capture _ ih => intro stk; obtain ⟨es, h⟩ := ih stk; exact ⟨es, .capture h⟩
  | seqL _ ih => intro stk; obtain ⟨es, h⟩ := ih stk; exact ⟨es, .seqL h⟩
  | seqR hm _ ih =>
    intro stk; obtain ⟨es, h⟩ := ih stk
    obtain ⟨fs, hf⟩ := Match.toMatchE hm _ _ rfl stk
    exact ⟨_, .seqR hf h⟩
  | choiceL _ ih => intro stk; obtain ⟨es, h⟩ := ih stk; exact ⟨es, .choiceL h⟩
  | choiceR hm _ ih => intro stk; obtain ⟨es, h⟩ := ih stk; exact ⟨es, .choiceR hm h⟩
  | opt _ ih => intro stk; obtain ⟨es, h⟩ := ih stk; exact ⟨es, .opt h⟩
  | starIn _ ih => intro stk; obtain ⟨es, h⟩ := ih stk; exact ⟨es, .starIn h⟩
  | starNext hm _ ih =>
    intro stk; obtain ⟨es, h⟩ := ih stk
    obtain ⟨fs, hf⟩ := Match.toMatchE hm _ _ rfl stk
    exact ⟨_, .starNext hf h⟩
  | plus _ ih => intro stk; obtain ⟨es, h⟩ := ih stk; exact ⟨es, .plus h⟩
  | @call k b i _ _ _ _ _ hk _ ih =>
    intro stk; obtain ⟨es, h⟩ := ih ((k, i) :: stk)
    refine ⟨es, .call hk ?_⟩
    simpa using h

/-- Two paths that follow each other are a path (sec-match). -/
theorem Path.trans {stk e i Γ es s t q Δ} (h : Path g S X stk e i Γ es s t q Δ) :
    ∀ {fs s' t' q' Δ'}, Path g S X s t q Δ fs s' t' q' Δ' →
      ∃ hs, Path g S X stk e i Γ hs s' t' q' Δ' := by
  induction h with
  | here => exact fun h => ⟨_, h⟩
  | capture _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .capture h⟩
  | seqL _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .seqL h⟩
  | seqR hm _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .seqR hm h⟩
  | choiceL _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .choiceL h⟩
  | choiceR hm _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .choiceR hm h⟩
  | opt _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .opt h⟩
  | starIn _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .starIn h⟩
  | starNext hm _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .starNext hm h⟩
  | plus _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .plus h⟩
  | call hk _ ih => intro _ _ _ _ _ h; obtain ⟨_, h⟩ := ih h; exact ⟨_, .call hk h⟩

/-! ## The state of the run is lastAutoClosed after the events -/

theorem traceLStar_state (step : Nat → St → FarthestL → Option ResL × FarthestL) (e : Expr)
    (stk : List (Nat × Nat))
    (hstep : ∀ i σ f r f' j Δ es, step i σ f = (some r, f') → MatchE g S X stk e i σ.1 j Δ es →
      r = some (j, (Δ, lastOf σ.2 es)))
    (hnone : ∀ i σ f r f', step i σ f = (some r, f') → Match g S X e i σ.1 none → r = none) :
    ∀ b i σ f r f' j Δ es, traceLStar step b i σ f = (some r, f') →
      MatchE g S X stk (.star e) i σ.1 j Δ es → r = some (j, (Δ, lastOf σ.2 es)) := by
  intro b
  induction b with
  | zero => intro i σ f r f' j Δ es h; simp [traceLStar] at h
  | succ b ih =>
    intro i σ f r f' j Δ es h hm
    simp only [traceLStar] at h
    rcases hs : step i σ f with ⟨r1, f1⟩
    rw [hs] at h
    cases r1 with
    | none => simp at h
    | some r1 =>
      cases hm with
      | starDone hn =>
        have := hnone _ _ _ _ _ hs hn
        subst this
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact h.1.symm
      | starStep h1 h2 =>
        have := hstep _ _ _ _ _ _ _ _ hs h1
        subst this
        simp only at h
        rw [ih _ _ _ _ _ _ _ _ h h2, lastOf_append]

/-- **The state of the run** (sec-closed-by-end-tag): when the run of `e` outside lookaheads has a
    result and Match of `e` succeeds with the events `es`, the result of the run is that match, and
    lastAutoClosed after it is `lastOf` of the events. -/
theorem traceL_state : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (f : FarthestL) (r : ResL) (f' : FarthestL) (j : Nat) (Δ : Env) (es : List Ev),
    traceL g S X n e i σ stk false f = (some r, f') → MatchE g S X stk e i σ.1 j Δ es →
      r = some (j, (Δ, lastOf σ.2 es)) := by
  intro n
  induction n with
  | zero => intro e i σ stk f r f' j Δ es h; simp [traceL] at h
  | succ n ih =>
    have hdet : ∀ {e i σ stk f r f'}, traceL g S X n e i σ stk false f = (some r, f') →
        Match g S X e i σ.1 none → r = none := by
      intro e i σ stk f r f' h hn
      have := (traceL_match (r := r) (by rw [h])).det hn
      simpa using this
    intro e i σ stk f r f' j Δ es h hm
    cases hm with
    | lit hl => simp only [traceL, hl, Prod.mk.injEq, Option.some.injEq] at h; exact h.1.symm
    | cls hl => simp only [traceL, hl, Prod.mk.injEq, Option.some.injEq] at h; exact h.1.symm
    | any hl => simp only [traceL, hl, Prod.mk.injEq, Option.some.injEq] at h; exact h.1.symm
    | ext hl => simp only [traceL, hl, Prod.mk.injEq, Option.some.injEq] at h; exact h.1.symm
    | backref hl => simp only [traceL, hl, Prod.mk.injEq, Option.some.injEq] at h; exact h.1.symm
    | @ref _ _ b _ _ _ _ es' hk hm =>
      rw [traceL_ref, hk] at h
      simp only at h
      rcases hI : traceL g S X n b i σ ((_, i) :: stk) false f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have := ih _ _ _ _ _ _ _ _ _ _ hI hm
        subst this
        simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1, afterRef_eq, lastOf_append]
    | capture hm =>
      rw [traceL_capture] at h
      rcases hI : traceL g S X n _ i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have := ih _ _ _ _ _ _ _ _ _ _ hI hm
        subst this
        simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
        exact h.1.symm
    | seq h1 h2 =>
      rw [traceL_seq] at h
      rcases hI : traceL g S X n _ i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have := ih _ _ _ _ _ _ _ _ _ _ hI h1
        subst this
        simp only at h
        rw [ih _ _ _ _ _ _ _ _ _ _ h h2, lastOf_append]
    | choiceL h1 =>
      rw [traceL_choice] at h
      rcases hI : traceL g S X n _ i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have := ih _ _ _ _ _ _ _ _ _ _ hI h1
        subst this
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact h.1.symm
    | choiceR hn h2 =>
      rw [traceL_choice] at h
      rcases hI : traceL g S X n _ i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have := hdet hI hn
        subst this
        simp only at h
        exact ih _ _ _ _ _ _ _ _ _ _ h h2
    | opt h1 =>
      rw [traceL_opt] at h
      rcases hI : traceL g S X n _ i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have := ih _ _ _ _ _ _ _ _ _ _ hI h1
        subst this
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact h.1.symm
    | optNone hn =>
      rw [traceL_opt] at h
      rcases hI : traceL g S X n _ i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have := hdet hI hn
        subst this
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact h.1.symm
    | starDone hn =>
      rw [traceL_star] at h
      exact traceLStar_state _ _ stk (fun i σ f r f' j Δ es h hm => ih _ i σ stk f r f' j Δ es h hm)
        (fun i σ f r f' h hn => hdet h hn) n i σ f r f' _ _ _ h (.starDone hn)
    | starStep h1 h2 =>
      rw [traceL_star] at h
      exact traceLStar_state _ _ stk (fun i σ f r f' j Δ es h hm => ih _ i σ stk f r f' j Δ es h hm)
        (fun i σ f r f' h hn => hdet h hn) n i σ f r f' _ _ _ h (.starStep h1 h2)
    | plus h1 =>
      rw [traceL_plus] at h
      exact ih _ _ _ _ _ _ _ _ _ _ h h1
    | and h1 =>
      rw [traceL_and] at h
      rcases hI : traceL g S X n _ i σ stk true f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have hm := (traceL_match (r := r0) (by rw [hI])).det h1
        cases r0 with
        | none => simp at hm
        | some r0 =>
          simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
          rw [← h.1, afterAnd_eq]
    | not h1 =>
      rw [traceL_not] at h
      rcases hI : traceL g S X n _ i σ stk true f with ⟨r0, f0⟩
      rw [hI] at h
      cases r0 with
      | none => simp at h
      | some r0 =>
        have hm := (traceL_match (r := r0) (by rw [hI])).det h1
        cases r0 with
        | some r0 => simp at hm
        | none =>
          simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
          exact h.1.symm

/-! ## The failures of the run are the failures of the paths -/

/-- `Cov f p y`: the failure `y` at `p` is recorded in `f`, or `f` is already farther than `p`
    (sec-grammar-notation-syntax-errors). -/
def Cov (f : FarthestL) (p : Nat) (y : FailureL) : Prop := p < f.pos ∨ (p = f.pos ∧ y ∈ f.fails)

/-- `Step f f' P Q`: from `f` to `f'` exactly the failures `P` were recorded, and only declarations
    in `Q` (sec-grammar-notation-syntax-errors). -/
structure Step (f f' : FarthestL) (P : Nat → FailureL → Prop) (Q : Nat → Prop) : Prop where
  wf : Wf f'
  mono : ∀ p y, Cov f p y → Cov f' p y
  all : ∀ p y, P p y → Cov f' p y
  only : ∀ y ∈ f'.fails, (y ∈ f.fails ∧ f'.pos = f.pos) ∨ P f'.pos y
  decls : ∀ q ∈ f'.decls, q ∈ f.decls ∨ Q q

theorem Step.trans {f f₁ f₂ P₁ P₂ Q₁ Q₂} (h₁ : Step f f₁ P₁ Q₁) (h₂ : Step f₁ f₂ P₂ Q₂) :
    Step f f₂ (fun p y => P₁ p y ∨ P₂ p y) (fun q => Q₁ q ∨ Q₂ q) where
  wf := h₂.wf
  mono p y h := h₂.mono p y (h₁.mono p y h)
  all p y h := h.elim (fun h => h₂.mono p y (h₁.all p y h)) (h₂.all p y)
  only y hy := by
    rcases h₂.only y hy with ⟨h, hp⟩ | h
    · rcases h₁.only y h with ⟨h, hp'⟩ | h
      · exact .inl ⟨h, hp.trans hp'⟩
      · exact .inr (.inl (hp ▸ h))
    · exact .inr (.inr h)
  decls q hq := by
    rcases h₂.decls q hq with h | h
    · rcases h₁.decls q h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem Step.congr {f f' P P' Q Q'} (h : Step f f' P Q) (hP : ∀ p y, P p y ↔ P' p y)
    (hQ : ∀ q, Q q → Q' q) : Step f f' P' Q' where
  wf := h.wf
  mono := h.mono
  all p y hp := h.all p y ((hP p y).mpr hp)
  only y hy := (h.only y hy).imp id (hP _ _).mp
  decls q hq := (h.decls q hq).imp id (hQ q)

theorem Step.same {f f' : FarthestL} (hw : Wf f) (h : f'.fails = f.fails ∧ f'.pos = f.pos)
    (hd : ∀ q ∈ f'.decls, q ∈ f.decls) : Step f f' (fun _ _ => False) (fun _ => False) where
  wf := wf_of_eq h hw
  mono p y hc := by unfold Cov at *; rw [h.1, h.2]; exact hc
  all _ _ h := h.elim
  only y hy := .inl ⟨h.1 ▸ hy, h.2⟩
  decls q hq := .inl (hd q hq)

theorem Step.add {f : FarthestL} (hw : Wf f) (p : Nat) (x : FailureL) :
    Step f (f.add p x) (fun p' y => p' = p ∧ y = x) (fun _ => False) := by
  obtain ⟨h1, h2, h3⟩ := add_far (p := p) (x := x) hw
  have hdecls : (f.add p x).decls = f.decls := by
    unfold FarthestL.add; split
    · rfl
    · split <;> rfl
  refine ⟨h3, ?_, ?_, ?_, fun q hq => .inl (hdecls ▸ hq)⟩
  · intro p' y hc
    unfold Cov at *
    rcases hc with hc | ⟨rfl, hc⟩
    · exact .inl (Nat.lt_of_lt_of_le hc h1)
    · unfold FarthestL.add
      split
      · rename_i h
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
        rcases h with h | h
        · exact .inl h
        · rw [h] at hc; cases hc
      · split
        · exact .inr ⟨rfl, List.mem_append_left _ hc⟩
        · exact .inr ⟨rfl, hc⟩
  · rintro p' y ⟨rfl, rfl⟩
    unfold Cov FarthestL.add
    split
    · exact .inr ⟨rfl, List.mem_singleton.mpr rfl⟩
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, not_or] at h
      split
      · rename_i hp
        exact .inr ⟨beq_iff_eq.mp hp, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
      · rename_i hp
        simp only [beq_iff_eq] at hp
        exact .inl (by omega)
  · intro y hy
    unfold FarthestL.add at hy ⊢
    split
    · rename_i h; rw [ite_eq_left h] at hy
      exact .inr ⟨rfl, List.mem_singleton.mp hy⟩
    · rename_i h; rw [ite_eq_right h] at hy
      split
      · rename_i hp; rw [ite_eq_left hp] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact .inl ⟨hy, rfl⟩
        · exact .inr ⟨(beq_iff_eq.mp hp).symm, List.mem_singleton.mp hy⟩
      · rename_i hp; rw [ite_eq_right hp] at hy
        exact .inl ⟨hy, rfl⟩

/-- `PathFails g S X stk e i σ p y`: a path of Match from `e` at `i` in the state `σ` fails at `p`
    with the failure `y`: `y` has the invocations around the end of the path, what was expected there
    (`TermFail`), and lastAutoClosed after the events of the path
    (sec-grammar-notation-syntax-errors, sec-closed-by-end-tag). -/
def PathFails (g : Grammar) (S : Array Nat) (X : Ext) (stk : List (Nat × Nat)) (e : Expr) (i : Nat)
    (σ : St) (p : Nat) (y : FailureL) : Prop :=
  ∃ es t q Δ, Path g S X stk e i σ.1 es y.fail.stack t q Δ ∧
    TermFail g S X y.fail.stack Δ t q p y.fail.expected ∧ y.last = lastOf σ.2 es

/-- A path of Match from `e` at `i` reaches `@LexicalDeclaration` at `q`, where it fails
    (sec-externallexicaldeclaration). -/
def DeclFails (g : Grammar) (S : Array Nat) (X : Ext) (stk : List (Nat × Nat)) (e : Expr) (i : Nat)
    (Γ : Env) (q : Nat) : Prop :=
  ∃ es s Δ, Path g S X stk e i Γ es s (.ext .lexicalDeclaration) q Δ ∧ X .lexicalDeclaration q = none

theorem pathFails_term {stk e i σ ex x} (hp : ∀ es s t q Δ, Path g S X stk e i σ.1 es s t q Δ →
      es = [] ∧ s = stk ∧ t = e ∧ q = i ∧ Δ = σ.1)
    (ht : ∀ p ex', TermFail g S X stk σ.1 e i p ex' ↔ p = x ∧ ex' = ex) (p : Nat) (y : FailureL) :
    (p = x ∧ y = { fail := { expected := ex, stack := stk }, last := σ.2 }) ↔
      PathFails g S X stk e i σ p y := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], e, i, σ.1, .here, (ht _ _).mpr ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨es, t, q, Δ, h1, h2, h3⟩
    obtain ⟨y1, y2⟩ := y
    obtain ⟨y1, y3⟩ := y1
    simp only at h1 h2 h3
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp _ _ _ _ _ h1
    obtain ⟨rfl, rfl⟩ := (ht _ _).mp h2
    exact ⟨rfl, by rw [h3]; rfl⟩

theorem pathFails_ok {stk e i σ} (hp : ∀ es s t q Δ, Path g S X stk e i σ.1 es s t q Δ →
      es = [] ∧ s = stk ∧ t = e ∧ q = i ∧ Δ = σ.1)
    (ht : ∀ p ex', ¬ TermFail g S X stk σ.1 e i p ex') (p : Nat) (y : FailureL) :
    False ↔ PathFails g S X stk e i σ p y := by
  constructor
  · exact False.elim
  · rintro ⟨es, t, q, Δ, h1, h2, h3⟩
    obtain ⟨-, hs, rfl, rfl, rfl⟩ := hp _ _ _ _ _ h1
    rw [hs] at h2
    exact ht _ _ h2

theorem traceLStar_step (step : Nat → St → FarthestL → Option ResL × FarthestL) (e : Expr)
    (stk : List (Nat × Nat))
    (hstep : ∀ i σ f r f', step i σ f = (some r, f') → Wf f →
      Step f f' (PathFails g S X stk e i σ) (DeclFails g S X stk e i σ.1))
    (hsome : ∀ i σ f r f' j Δ es, step i σ f = (some r, f') → MatchE g S X stk e i σ.1 j Δ es →
      r = some (j, (Δ, lastOf σ.2 es)))
    (hmatch : ∀ i σ f r f', step i σ f = (some r, f') →
      Match g S X e i σ.1 (r.map fun p => (p.1, p.2.1))) :
    ∀ b i σ f r f', traceLStar step b i σ f = (some r, f') → Wf f →
      Step f f' (PathFails g S X stk (.star e) i σ) (DeclFails g S X stk (.star e) i σ.1) := by
  intro b
  induction b with
  | zero => intro i σ f r f' h; simp [traceLStar] at h
  | succ b ih =>
    intro i σ f r f' h hw
    simp only [traceLStar] at h
    rcases hs : step i σ f with ⟨r1, f1⟩
    rw [hs] at h
    cases r1 with
    | none => simp at h
    | some r1 =>
      have h1 := hstep _ _ _ _ _ hs hw
      have hm := hmatch _ _ _ _ _ hs
      cases r1 with
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine h1.congr (fun p y => ⟨?_, ?_⟩) ?_
        · rintro ⟨es, t, q, Δ, a, b, c⟩; exact ⟨es, t, q, Δ, .starIn a, b, c⟩
        · rintro ⟨es, t, q, Δ, a, b, c⟩
          cases a with
          | here => cases b
          | starIn a => exact ⟨es, t, q, Δ, a, b, c⟩
          | starNext hm' _ => have := hm'.toMatch.det hm; simp at this
        · rintro q ⟨es, s, Δ, a, b⟩; exact ⟨es, s, Δ, .starIn a, b⟩
      | some p1 =>
        obtain ⟨j, τ⟩ := p1
        have h2 := ih _ _ _ _ _ h h1.wf
        obtain ⟨es1, he1⟩ := Match.toMatchE hm _ _ rfl stk
        have hst := hsome _ _ _ _ _ _ _ _ hs he1
        simp only [Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨-, hst⟩ := hst
        have hτ : τ.2 = lastOf σ.2 es1 := by rw [hst]
        refine (h1.trans h2).congr (fun p y => ⟨?_, ?_⟩) ?_
        · rintro (⟨es, t, q, Δ, a, b, c⟩ | ⟨es, t, q, Δ, a, b, c⟩)
          · exact ⟨es, t, q, Δ, .starIn a, b, c⟩
          · exact ⟨es1 ++ es, t, q, Δ, .starNext he1 a, b, by rw [c, hτ, lastOf_append]⟩
        · rintro ⟨es, t, q, Δ, a, b, c⟩
          cases a with
          | here => cases b
          | starIn a => exact .inl ⟨es, t, q, Δ, a, b, c⟩
          | starNext hm' a =>
            have hst' := hsome _ _ _ _ _ _ _ _ hs hm'
            simp only [Option.some.injEq, Prod.mk.injEq] at hst'
            obtain ⟨rfl, hst'⟩ := hst'
            subst hst'
            exact .inr ⟨_, t, q, Δ, a, b, by rw [c, lastOf_append]⟩
        · rintro q (⟨es, s, Δ, a, b⟩ | ⟨es, s, Δ, a, b⟩)
          · exact ⟨es, s, Δ, .starIn a, b⟩
          · exact ⟨_, s, Δ, .starNext he1 a, b⟩

/-- The declarations recorded are not changed inside a lookahead. -/
theorem traceLStar_look_decls (step : Nat → St → FarthestL → Option ResL × FarthestL)
    (hs : ∀ j τ f, (step j τ f).2.decls = f.decls) :
    ∀ b i σ f, (traceLStar step b i σ f).2.decls = f.decls := by
  intro b
  induction b with
  | zero => intro i σ f; rfl
  | succ b ih =>
    intro i σ f
    simp only [traceLStar]
    have h := hs i σ f
    rcases hst : step i σ f with ⟨r1, f1⟩
    rw [hst] at h
    simp only at h
    split
    · rename_i heq; cases heq; exact h
    · rename_i heq; cases heq; rw [ih]; exact h
    · rename_i heq; cases heq; exact h

theorem failL_look_decls (f : FarthestL) (p : Nat) (x : Failure) (L : Option AutoClosed) :
    (failL S true f p x L).decls = f.decls := by
  simp only [failL, ite_true]; unfold FarthestL.addLook; split <;> rfl

theorem traceL_look_decls : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (f : FarthestL), (traceL g S X n e i σ stk true f).2.decls = f.decls := by
  intro n
  induction n with
  | zero => intro e i σ stk f; rfl
  | succ n ih =>
    intro e i σ stk f
    cases e with
    | lit cps ci => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | cls neg rs => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | any => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | ext x => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | backref x => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | ref k =>
      rw [traceL_ref]
      cases g.rules[k]? with
      | none => rfl
      | some b => exact ih ..
    | capture x e => rw [traceL_capture]; exact ih ..
    | seq a b =>
      rw [traceL_seq]
      have h := ih a i σ stk f
      rcases hI : traceL g S X n a i σ stk true f with ⟨r0, f0⟩
      rw [hI] at h
      simp only at h
      cases r0 with
      | none => exact h
      | some r0 => cases r0 with
        | none => exact h
        | some r0 => simp only; rw [ih]; exact h
    | choice a b =>
      rw [traceL_choice]
      have h := ih a i σ stk f
      rcases hI : traceL g S X n a i σ stk true f with ⟨r0, f0⟩
      rw [hI] at h
      simp only at h
      cases r0 with
      | none => exact h
      | some r0 => cases r0 with
        | some r0 => exact h
        | none => simp only; rw [ih]; exact h
    | opt a =>
      rw [traceL_opt]
      have h := ih a i σ stk f
      rcases hI : traceL g S X n a i σ stk true f with ⟨r0, f0⟩
      rw [hI] at h
      simp only at h
      cases r0 with
      | none => exact h
      | some r0 => cases r0 <;> exact h
    | star a => rw [traceL_star]; exact traceLStar_look_decls _ (fun _ _ _ => ih ..) ..
    | plus a => rw [traceL_plus]; exact ih ..
    | and a => rw [traceL_and]; exact ih ..
    | not a =>
      rw [traceL_not]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih ..

/-- **The run records exactly the failures of the paths of Match** (sec-match,
    sec-grammar-notation-syntax-errors). When the run of `e` outside lookaheads has a result, then
    every failure of a path is recorded or lies before the farthest position, every new failure
    recorded is that of a path at the farthest position, with lastAutoClosed after the events of the
    path, and every declaration recorded is one that fails on a path. -/
theorem traceL_step : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (f : FarthestL) (r : ResL) (f' : FarthestL),
    traceL g S X n e i σ stk false f = (some r, f') → Wf f →
      Step f f' (PathFails g S X stk e i σ) (DeclFails g S X stk e i σ.1) := by
  intro n
  induction n with
  | zero => intro e i σ stk f r f' h; simp [traceL] at h
  | succ n ih =>
    intro e i σ stk f r f' h hw
    have noDecl : ∀ {e : Expr} {i Γ}, ∀ q, False → DeclFails g S X stk e i Γ q := fun _ h => h.elim
    cases e with
    | lit cps ci =>
      have hp : ∀ es s t q Δ, Path g S X stk (.lit cps ci) i σ.1 es s t q Δ →
        es = [] ∧ s = stk ∧ t = .lit cps ci ∧ q = i ∧ Δ = σ.1 := by
          intro es s t q Δ hp; cases hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [traceL] at h
      cases hl : litStep S cps ci i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.same hw ⟨rfl, rfl⟩ fun _ h => h).congr (pathFails_ok hp ?_) noDecl
        intro p ex ht; cases ht with | lit hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.add hw _ _).congr (pathFails_term (x := i + litK S stk cps ci i) hp ?_) noDecl
        intro p ex
        constructor
        · intro ht; cases ht; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact .lit hl
    | cls neg rs =>
      have hp : ∀ es s t q Δ, Path g S X stk (.cls neg rs) i σ.1 es s t q Δ →
        es = [] ∧ s = stk ∧ t = .cls neg rs ∧ q = i ∧ Δ = σ.1 := by
          intro es s t q Δ hp; cases hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [traceL] at h
      cases hl : clsStep S neg rs i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.same hw ⟨rfl, rfl⟩ fun _ h => h).congr (pathFails_ok hp ?_) noDecl
        intro p ex ht; cases ht with | cls hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.add hw _ _).congr (pathFails_term (x := i) hp ?_) noDecl
        intro p ex
        constructor
        · intro ht; cases ht; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact .cls hl
    | any =>
      have hp : ∀ es s t q Δ, Path g S X stk .any i σ.1 es s t q Δ →
        es = [] ∧ s = stk ∧ t = .any ∧ q = i ∧ Δ = σ.1 := by
          intro es s t q Δ hp; cases hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [traceL] at h
      cases hl : anyStep S i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.same hw ⟨rfl, rfl⟩ fun _ h => h).congr (pathFails_ok hp ?_) noDecl
        intro p ex ht; cases ht with | any hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.add hw _ _).congr (pathFails_term (x := i) hp ?_) noDecl
        intro p ex
        constructor
        · intro ht; cases ht; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact .any hl
    | backref x =>
      have hp : ∀ es s t q Δ, Path g S X stk (.backref x) i σ.1 es s t q Δ →
        es = [] ∧ s = stk ∧ t = .backref x ∧ q = i ∧ Δ = σ.1 := by
          intro es s t q Δ hp; cases hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [traceL] at h
      cases hl : backrefStep S σ.1 x i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.same hw ⟨rfl, rfl⟩ fun _ h => h).congr (pathFails_ok hp ?_) noDecl
        intro p ex ht; cases ht with | backref hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.add hw _ _).congr (pathFails_term (x := i) hp ?_) noDecl
        intro p ex
        constructor
        · intro ht; cases ht; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact .backref hl
    | ext x =>
      have hp : ∀ es s t q Δ, Path g S X stk (.ext x) i σ.1 es s t q Δ →
        es = [] ∧ s = stk ∧ t = .ext x ∧ q = i ∧ Δ = σ.1 := by
          intro es s t q Δ hp; cases hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [traceL] at h
      cases hl : X x i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.same hw ⟨rfl, rfl⟩ fun _ h => h).congr (pathFails_ok hp ?_) noDecl
        intro p ex ht; cases ht with | ext hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have h0 : Step f (if (!false && x == External.lexicalDeclaration) = true then f.addDecl i
            else f) (fun _ _ => False) (DeclFails g S X stk (.ext x) i σ.1) := by
          split
          · rename_i hx
            simp only [Bool.not_false, Bool.true_and] at hx
            have hx : x = .lexicalDeclaration := by revert hx; cases x <;> decide
            subst hx
            refine ⟨wf_of_eq (fails_addDecl _ _) hw, ?_, fun _ _ h => h.elim, ?_, ?_⟩
            · intro p y hc; unfold Cov at *; rw [(fails_addDecl f i).1, (fails_addDecl f i).2]; exact hc
            · intro y hy; exact .inl ⟨(fails_addDecl f i).1 ▸ hy, (fails_addDecl f i).2⟩
            · intro q hq
              unfold FarthestL.addDecl at hq
              split at hq
              · exact .inl hq
              · rcases List.mem_append.mp hq with hq | hq
                · exact .inl hq
                · have := List.mem_singleton.mp hq
                  subst this
                  exact .inr ⟨[], stk, σ.1, .here, hl⟩
          · exact (Step.same hw ⟨rfl, rfl⟩ fun _ h => h).congr (fun _ _ => Iff.rfl) noDecl
        refine (h0.trans (Step.add h0.wf _ _)).congr ?_ (fun q h => h.elim id False.elim)
        intro p y
        rw [false_or]
        refine pathFails_term (x := if parserExternal x then extFailPos S i else i) hp ?_ p y
        intro p ex
        constructor
        · intro ht; cases ht; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact .ext hl
    | ref k =>
      rw [traceL_ref] at h
      cases hb : g.rules[k]? with
      | none => rw [hb] at h; simp at h
      | some b =>
        rw [hb] at h
        simp only at h
        rcases hI : traceL g S X n b i σ ((k, i) :: stk) false f with ⟨r0, f0⟩
        rw [hI] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hr, rfl⟩ := h
        cases r0 with
        | none => simp at hr
        | some r0 =>
          refine (ih _ _ _ _ _ _ _ hI hw).congr (fun p y => ⟨?_, ?_⟩) ?_
          · rintro ⟨es, t, q, Δ, a, b, c⟩; exact ⟨es, t, q, Δ, .call hb a, b, c⟩
          · rintro ⟨es, t, q, Δ, a, b, c⟩
            cases a with
            | here => cases b
            | call hk a => rw [hb] at hk; cases hk; exact ⟨es, t, q, Δ, a, b, c⟩
          · rintro q ⟨es, s, Δ, a, b⟩; exact ⟨es, s, Δ, .call hb a, b⟩
    | capture x a =>
      rw [traceL_capture] at h
      rcases hI : traceL g S X n a i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      cases r0 with
      | none => simp at hr
      | some r0 =>
        refine (ih _ _ _ _ _ _ _ hI hw).congr (fun p y => ⟨?_, ?_⟩) ?_
        · rintro ⟨es, t, q, Δ, a, b, c⟩; exact ⟨es, t, q, Δ, .capture a, b, c⟩
        · rintro ⟨es, t, q, Δ, a, b, c⟩
          cases a with
          | here => cases b
          | capture a => exact ⟨es, t, q, Δ, a, b, c⟩
        · rintro q ⟨es, s, Δ, a, b⟩; exact ⟨es, s, Δ, .capture a, b⟩
    | seq e₁ e₂ =>
      rw [traceL_seq] at h
      rcases hL : traceL g S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have h1 := ih _ _ _ _ _ _ _ hL hw
        have hm := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | none =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          refine h1.congr (fun p y => ⟨?_, ?_⟩) ?_
          · rintro ⟨es, t, q, Δ, a, b, c⟩; exact ⟨es, t, q, Δ, .seqL a, b, c⟩
          · rintro ⟨es, t, q, Δ, a, b, c⟩
            cases a with
            | here => cases b
            | seqL a => exact ⟨es, t, q, Δ, a, b, c⟩
            | seqR hm' _ => have := hm'.toMatch.det hm; simp at this
          · rintro q ⟨es, s, Δ, a, b⟩; exact ⟨es, s, Δ, .seqL a, b⟩
        | some p1 =>
          obtain ⟨j, τ⟩ := p1
          have h2 := ih _ _ _ _ _ _ _ h h1.wf
          obtain ⟨es1, he1⟩ := Match.toMatchE hm _ _ rfl stk
          have hst := traceL_state _ _ _ _ _ _ _ _ _ _ _ hL he1
          simp only [Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨-, hst⟩ := hst
          have hτ : τ.2 = lastOf σ.2 es1 := by rw [hst]
          refine (h1.trans h2).congr (fun p y => ⟨?_, ?_⟩) ?_
          · rintro (⟨es, t, q, Δ, a, b, c⟩ | ⟨es, t, q, Δ, a, b, c⟩)
            · exact ⟨es, t, q, Δ, .seqL a, b, c⟩
            · exact ⟨es1 ++ es, t, q, Δ, .seqR he1 a, b, by rw [c, hτ, lastOf_append]⟩
          · rintro ⟨es, t, q, Δ, a, b, c⟩
            cases a with
            | here => cases b
            | seqL a => exact .inl ⟨es, t, q, Δ, a, b, c⟩
            | seqR hm' a =>
              have hst' := traceL_state _ _ _ _ _ _ _ _ _ _ _ hL hm'
              simp only [Option.some.injEq, Prod.mk.injEq] at hst'
              obtain ⟨rfl, hst'⟩ := hst'
              subst hst'
              exact .inr ⟨_, t, q, Δ, a, b, by rw [c, lastOf_append]⟩
          · rintro q (⟨es, s, Δ, a, b⟩ | ⟨es, s, Δ, a, b⟩)
            · exact ⟨es, s, Δ, .seqL a, b⟩
            · exact ⟨_, s, Δ, .seqR he1 a, b⟩
    | choice e₁ e₂ =>
      rw [traceL_choice] at h
      rcases hL : traceL g S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have h1 := ih _ _ _ _ _ _ _ hL hw
        have hm := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | some p1 =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          refine h1.congr (fun p y => ⟨?_, ?_⟩) ?_
          · rintro ⟨es, t, q, Δ, a, b, c⟩; exact ⟨es, t, q, Δ, .choiceL a, b, c⟩
          · rintro ⟨es, t, q, Δ, a, b, c⟩
            cases a with
            | here => cases b
            | choiceL a => exact ⟨es, t, q, Δ, a, b, c⟩
            | choiceR hm' _ => have := hm'.det hm; simp at this
          · rintro q ⟨es, s, Δ, a, b⟩; exact ⟨es, s, Δ, .choiceL a, b⟩
        | none =>
          have h2 := ih _ _ _ _ _ _ _ h h1.wf
          refine (h1.trans h2).congr (fun p y => ⟨?_, ?_⟩) ?_
          · rintro (⟨es, t, q, Δ, a, b, c⟩ | ⟨es, t, q, Δ, a, b, c⟩)
            · exact ⟨es, t, q, Δ, .choiceL a, b, c⟩
            · exact ⟨es, t, q, Δ, .choiceR hm a, b, c⟩
          · rintro ⟨es, t, q, Δ, a, b, c⟩
            cases a with
            | here => cases b
            | choiceL a => exact .inl ⟨es, t, q, Δ, a, b, c⟩
            | choiceR _ a => exact .inr ⟨es, t, q, Δ, a, b, c⟩
          · rintro q (⟨es, s, Δ, a, b⟩ | ⟨es, s, Δ, a, b⟩)
            · exact ⟨es, s, Δ, .choiceL a, b⟩
            · exact ⟨es, s, Δ, .choiceR hm a, b⟩
    | opt a =>
      rw [traceL_opt] at h
      rcases hL : traceL g S X n a i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have hf1 : f' = f1 := by cases r1 <;> simp_all
        subst hf1
        refine (ih _ _ _ _ _ _ _ hL hw).congr (fun p y => ⟨?_, ?_⟩) ?_
        · rintro ⟨es, t, q, Δ, a, b, c⟩; exact ⟨es, t, q, Δ, .opt a, b, c⟩
        · rintro ⟨es, t, q, Δ, a, b, c⟩
          cases a with
          | here => cases b
          | opt a => exact ⟨es, t, q, Δ, a, b, c⟩
        · rintro q ⟨es, s, Δ, a, b⟩; exact ⟨es, s, Δ, .opt a, b⟩
    | star a =>
      rw [traceL_star] at h
      exact traceLStar_step _ a stk (fun i σ f r f' h hw => ih a i σ stk f r f' h hw)
        (fun i σ f r f' j Δ es h hm => traceL_state n a i σ stk f r f' j Δ es h hm)
        (fun i σ f r f' h => traceL_match (r := r) (by rw [h])) n i σ f r f' h hw
    | plus a =>
      rw [traceL_plus] at h
      refine (ih _ _ _ _ _ _ _ h hw).congr (fun p y => ⟨?_, ?_⟩) ?_
      · rintro ⟨es, t, q, Δ, a, b, c⟩; exact ⟨es, t, q, Δ, .plus a, b, c⟩
      · rintro ⟨es, t, q, Δ, a, b, c⟩
        cases a with
        | here => cases b
        | plus a => exact ⟨es, t, q, Δ, a, b, c⟩
      · rintro q ⟨es, s, Δ, a, b⟩; exact ⟨es, s, Δ, .plus a, b⟩
    | and a =>
      have hp : ∀ es s t q Δ, Path g S X stk (.and a) i σ.1 es s t q Δ →
        es = [] ∧ s = stk ∧ t = .and a ∧ q = i ∧ Δ = σ.1 := by
          intro es s t q Δ hp; cases hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [traceL_and] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine (Step.same hw (traceL_look (g := g) (S := S) (X := X) n a i σ stk f)
        (fun q hq => by rwa [traceL_look_decls] at hq)).congr (pathFails_ok hp ?_) noDecl
      intro p ex ht; cases ht
    | not a =>
      have hp : ∀ es s t q Δ, Path g S X stk (.not a) i σ.1 es s t q Δ →
        es = [] ∧ s = stk ∧ t = .not a ∧ q = i ∧ Δ = σ.1 := by
          intro es s t q Δ hp; cases hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [traceL_not] at h
      have he := traceL_look (g := g) (S := S) (X := X) n a i σ stk f
      have hd := traceL_look_decls (g := g) (S := S) (X := X) n a i σ stk f
      rcases hL : traceL g S X n a i σ stk true f with ⟨r0, f0⟩
      rw [hL] at h he hd
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      cases r0 with
      | none => simp at hr
      | some r0 =>
        have hm := traceL_match (r := r0) (by rw [hL])
        have hs : Step f f0 (fun _ _ => False) (fun _ => False) :=
          Step.same hw he (fun q hq => hd ▸ hq)
        cases r0 with
        | none =>
          simp only [Option.map_some, Option.isSome_none, beq_iff_eq, Bool.not_false,
            Bool.true_and, Option.some.injEq, Bool.false_eq_true, ite_false]
          refine hs.congr (pathFails_ok hp ?_) noDecl
          intro p ex ht; cases ht with | not hm' => have := hm'.det hm; simp at this
        | some q0 =>
          simp only [Option.map_some, Option.isSome_some, beq_self_eq_true, Bool.not_false,
            Bool.and_self, ite_true]
          refine (hs.trans (Step.add hs.wf _ _)).congr ?_ (fun q h => (h.elim id id).elim)
          intro p y
          rw [false_or]
          refine pathFails_term (x := i) hp ?_ p y
          intro p ex
          constructor
          · intro ht; cases ht; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact .not hm

end

/-! ## Where the source text stops being matchable -/

open Generated

/-- `Reads S X es s t q Δ`: a path of the match of the source text (Match(`Component`, 0, ∅),
    sec-grammar-notation-goal) reaches the match of `t` at `q` in the environment `Δ`, inside the
    invocations `s`, after the events `es`. -/
def Reads (S : Array Nat) (X : Ext) (es : List Ev) (s : List (Nat × Nat)) (t : Expr) (q : Nat)
    (Δ : Env) : Prop := Path grammar S X [] (.ref goal) 0 [] es s t q Δ

/-- `Fails S X p y`: a path of the match of the source text fails at `p`; `y` is what was expected,
    the invocations around it, and lastAutoClosed after the text that the path read
    (sec-grammar-notation-syntax-errors, sec-closed-by-end-tag). -/
def Fails (S : Array Nat) (X : Ext) (p : Nat) (y : FailureL) : Prop :=
  ∃ es t q Δ, Reads S X es y.fail.stack t q Δ ∧
    TermFail grammar S X y.fail.stack Δ t q p y.fail.expected ∧ y.last = lastOf none es

/-- **The source text stops being matchable at `p`** (sec-grammar-notation-syntax-errors): a path of
    its match fails at `p`, and none fails after `p`. -/
def StopsAt (S : Array Nat) (X : Ext) (p : Nat) : Prop :=
  (∃ y, Fails S X p y) ∧ ∀ q y, Fails S X q y → q ≤ p

/-- The run of a source text records exactly the failures of its paths (`traceL_step`). -/
theorem runL_step (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X) :
    Step {} (runL S X (fuel S.size)).2 (Fails S X)
      (DeclFails grammar S X [] (.ref goal) 0 []) := by
  obtain ⟨r, hr, -⟩ := runL_result S X hX
  generalize hR : runL S X (fuel S.size) = R at hr ⊢
  obtain ⟨r1, f1⟩ := R
  simp only at hr
  subst hr
  exact traceL_step _ _ _ _ _ _ _ _ hR (fun _ => rfl)

/-- **The farthest position is where the source text stops being matchable**
    (sec-grammar-notation-syntax-errors). -/
theorem farthest_eq (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X) {p : Nat}
    (h : StopsAt S X p) : (runL S X (fuel S.size)).2.pos = p := by
  have hs := runL_step S X hX
  obtain ⟨⟨y, hy⟩, hmax⟩ := h
  have hle : p ≤ (runL S X (fuel S.size)).2.pos := by
    rcases hs.all p y hy with h | ⟨h, -⟩ <;> omega
  have hne : (runL S X (fuel S.size)).2.fails ≠ [] := by
    intro he
    have h0 := hs.wf he
    rcases hs.all p y hy with h | ⟨-, h⟩
    · omega
    · rw [he] at h; cases h
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
  rcases hs.only z hz with ⟨h, -⟩ | h
  · cases h
  · exact Nat.le_antisymm (hmax _ _ h) hle

/-- **The failures of the run are the failures of the paths of Match** where the source text stops
    being matchable (sec-grammar-notation-syntax-errors, sec-match). -/
theorem mem_fails_iff (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X) {p : Nat}
    (h : StopsAt S X p) (y : FailureL) :
    y ∈ (runL S X (fuel S.size)).2.fails ↔ Fails S X p y := by
  have hs := runL_step S X hX
  have hp := farthest_eq S X hX h
  constructor
  · intro hy
    rcases hs.only y hy with ⟨h, -⟩ | h
    · cases h
    · rwa [hp] at h
  · intro hy
    rcases hs.all p y hy with h | ⟨-, h⟩
    · omega
    · exact h

/-- A path of Match does not fail after the end of the source text (sec-match). -/
theorem Fails.le {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {p : Nat}
    {y : FailureL} (h : Fails S X p y) : p ≤ S.size := by
  obtain ⟨⟨ex, st⟩, last⟩ := y
  obtain ⟨es, t, q, Δ, hc, ht, -⟩ := h
  simp only at hc ht
  have hq : ∀ {stk e i Γ es s t q Δ}, Path grammar S X stk e i Γ es s t q Δ → i ≤ S.size →
      q ≤ S.size := by
    intro stk e i Γ es s t q Δ hp
    induction hp with
    | here => exact id
    | capture _ ih | seqL _ ih | choiceL _ ih | choiceR _ _ ih | opt _ ih | starIn _ ih | plus _ ih
    | call _ _ ih => exact ih
    | seqR hm _ ih | starNext hm _ ih =>
      exact fun hi => ih (Match.bound hX hm.toMatch hi rfl)
  have hq := hq hc (Nat.zero_le _)
  cases ht with
  | lit hl =>
    unfold litK
    split
    · exact hq
    · obtain ⟨-, h2, -⟩ := litFailAt_first hl
      have := litAt_bound h2 hq
      simp only [List.length_take] at this
      obtain ⟨h1, -, -⟩ := litFailAt_first hl
      omega
  | cls _ | any _ | backref _ | not _ => exact hq
  | ext _ =>
    split
    · unfold extFailPos
      have : ((S.extract q S.size).toList.takeWhile isWs).length ≤ (S.extract q S.size).toList.length :=
        (List.takeWhile_sublist _).length_le
      simp only [Array.length_toList, Array.size_extract, Nat.min_self] at this
      omega
    · exact hq

/-- **At the end of the source text** (markup.error.unexpected-eof): if a path fails at the end of
    the source text, that is where the source text stops being matchable. -/
theorem stops_end {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {y : FailureL}
    (h : Fails S X S.size y) : StopsAt S X S.size :=
  ⟨⟨y, h⟩, fun _ _ h' => h'.le hX⟩

end SvelteSyntax.Pkg02Markup01
