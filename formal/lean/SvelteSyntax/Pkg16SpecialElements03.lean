/-
  Annex D.4 (SvelteSyntax), work package 16-special-elements-03: the texts of the special elements
  (sec-special-elements-syntax-grammar, sec-special-elements-legacy-syntax) and what the grammar does
  where one begins.

  `Name` are the nine special elements of svelte-head.syntax, svelte-element.syntax,
  svelte-boundary.syntax-self-closing and svelte-element.legacy-syntax (`<svelte:options>` has its own
  production and clause). `SpecialText S X Γ w t j` says in terms of the source text that a special
  element with the name `w` stands from `t` to `j`. `nt_iff` proves that the production of each name
  matches exactly these texts; `node_some` and `node_none` give the result of `Node` at such a tag,
  so nothing that `Node`, `Element` or `SpecialElement` try before or after the production changes it.
-/
import SvelteSyntax.Pkg02Markup03Compose
import SvelteSyntax.Pkg09ControlFlow03Theorems

namespace SvelteSyntax.Pkg16SpecialElements03

open SvelteCore SvelteSyntax SvelteSyntax.Generated
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)
open SvelteSyntax.Pkg02Markup03 (TagAt opening selfOr opening_match selfOr_match endTag_match no_raw fams closedBy_iff
  closesByStartTag env_ref ref_vis)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt ref24_iff)
open SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg09ControlFlow03 hiding Opened
open SvelteSyntax.Pkg10TemplateTags01 (noStart_sound toT toT_none)

variable {S : Array Nat} {X : Ext} {Γ Γ' : Env} {t j : Nat} {L : Level}

/-- The special elements of the requirements (sec-special-elements-syntax-grammar,
    sec-special-elements-legacy-syntax). -/
inductive Name where
  | head | window | document | body | element | boundary | component | self | fragment
deriving DecidableEq, Repr

/-- The part of the tag name after `svelte:`. -/
def Name.local : Name → List Nat
  | .head => [104, 101, 97, 100]
  | .window => [119, 105, 110, 100, 111, 119]
  | .document => [100, 111, 99, 117, 109, 101, 110, 116]
  | .body => [98, 111, 100, 121]
  | .element => [101, 108, 101, 109, 101, 110, 116]
  | .boundary => [98, 111, 117, 110, 100, 97, 114, 121]
  | .component => [99, 111, 109, 112, 111, 110, 101, 110, 116]
  | .self => [115, 101, 108, 102]
  | .fragment => [102, 114, 97, 103, 109, 101, 110, 116]

/-- The tag name, `svelte:` and the local part. -/
def Name.word (n : Name) : List Nat := kSvelte ++ n.local

/-- The names as text. -/
def Name.text : Name → String
  | .head => "svelte:head"
  | .window => "svelte:window"
  | .document => "svelte:document"
  | .body => "svelte:body"
  | .element => "svelte:element"
  | .boundary => "svelte:boundary"
  | .component => "svelte:component"
  | .self => "svelte:self"
  | .fragment => "svelte:fragment"

theorem word_text (n : Name) : n.word = stringToCps n.text := by cases n <;> decide +kernel

theorem text_word (n : Name) : cpsToString n.word = n.text := by cases n <;> decide +kernel

/-- The nonterminal of the element. -/
def Name.nt : Name → Nat
  | .head => NT.SvelteHead
  | .window => NT.SvelteWindow
  | .document => NT.SvelteDocument
  | .body => NT.SvelteBody
  | .element => NT.SvelteElement
  | .boundary => NT.SvelteBoundary
  | .component => NT.SvelteComponent
  | .self => NT.SvelteSelf
  | .fragment => NT.SvelteFragment

/-- The kind of the element in the abstract syntax. -/
def Name.kind : Name → SpecialKind
  | .head => .head
  | .window => .window
  | .document => .document
  | .body => .body
  | .element => .element
  | .boundary => .boundary
  | .component => .component
  | .self => .self
  | .fragment => .fragment

/-- **A special element with the name `w` stands from `t` to `j`** (`SpecialElementTag`): `<`, the name,
    and a start tag up to `m`; there either `/>` ends the element, or `>` begins the content, a
    `Fragment` up to `e`, and there stands the end tag: `</`, the same name, optional white space and `>`
    (`EndTagAt`). -/
def SpecialText (S : Array Nat) (X : Ext) (Γ : Env) (w : List Nat) (t j : Nat) : Prop :=
  TagAt S t w ∧ ∃ m, Match grammar S X (.ref NT.StartTag) (t + 1 + w.length) ((0, w) :: Γ) (some (m, (0, w) :: Γ)) ∧
    ((S[m]? = some 47 ∧ S[m + 1]? = some 62 ∧ j = m + 2) ∨
      (S[m]? = some 62 ∧ ∃ e g, Match grammar S X (.ref NT.Fragment) (m + 1) ((0, w) :: Γ) (some (e, (0, w) :: Γ)) ∧
        EndTagAt S e w g ∧ j = g + 1))

/-- `SpecialElementTag` matches these texts, for every name (sec-special-elements-syntax-grammar). -/
theorem tag_iff : Match grammar S X (.ref NT.SpecialElementTag) t Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ ∃ w, SpecialText S X Γ w t j := by
  constructor
  · intro h
    obtain ⟨rfl, Γ₁, h⟩ := ref_some r126 h
    obtain ⟨F, h⟩ := toT h
    obtain ⟨w, m, ts, us, x, -, h1, h2⟩ := opening_match (tail := selfOr (.seq (.ref 15) (.ref 24))) h
    refine ⟨rfl, w, x, m, (h1 _).toMatch, ?_⟩
    rcases selfOr_match h2 with ⟨h3, h4, h5, -⟩ | ⟨h3, h4⟩
    · exact .inl ⟨h3, h4, h5⟩
    · obtain ⟨e, Γ₂, h5, h6⟩ := seq_some h4.toMatch
      obtain ⟨rfl, -⟩ := ref_some r15 h5
      obtain ⟨-, g, h7, h8⟩ := (ref24_iff x.chars).mp h6
      exact .inr ⟨h3, e, g, h5, h7, h8⟩
  · rintro ⟨rfl, w, x, m, h1, h2⟩
    obtain ⟨us, hn⟩ := Pkg02Markup03.name_of (X := X) x Γ'
    refine mref r126 (.seqOk (lit1_run x.lt) (.seqOk hn.toMatch (.seqOk h1 (?_ : Match _ _ _ _ _ _ (some (j, (0, w) :: Γ'))))))
    rcases h2 with ⟨h3, h4, rfl⟩ | ⟨h3, e, g, h5, h6, rfl⟩
    · exact .choiceOk (lit_run (litAt_cons.mpr ⟨h3, litAt_cons.mpr ⟨h4, rfl⟩⟩))
    · exact .choiceNext (lit_norun (litAt_head (by rw [h3]; simp))) (.seqOk (lit1_run h3)
        (.seqOk h5 ((ref24_iff x.chars).mpr ⟨rfl, g, h6, rfl⟩)))

/-! ## The names -/

theorem word_chars : ∀ n : Name, ∀ c ∈ n.word, isNameEnd c = false := by
  intro n; cases n <;> decide

theorem word_length (n : Name) : n.word.length = 7 + n.local.length := by
  unfold Name.word; simp [kSvelte]; omega

/-- No name is the beginning of another. -/
theorem words_differ : ∀ n n' : Name, n ≠ n' → n.word.take n'.word.length ≠ n'.word.take n.word.length := by
  intro n n'; cases n <;> cases n' <;> decide

/-- No name begins with `svelte:options`, nor is a beginning of it. -/
theorem local_options : ∀ n : Name, n.local.take 7 ≠ [111, 112, 116, 105, 111, 110, 115].take n.local.length := by
  intro n; cases n <;> decide

theorem nt_rule (n : Name) : grammar.rules[n.nt]? = some (.seq (.and (.seq (.lit (60 :: n.word) false) (.ref 23))) (.ref 126)) := by
  cases n <;> decide +kernel

theorem nt_visible (n : Name) : grammar.hidden n.nt = false := by cases n <;> decide +kernel

theorem isSvelte {n : Name} (x : TagAt S t n.word) : litAt S false kSvelte (t + 1) = true ∧
    litAt S false n.local (t + 8) = true := lit_append.mp x.name

/-- At the tag of one name, the production of another name fails (sec-special-elements-syntax-grammar). -/
theorem other_nt {n n' : Name} (x : TagAt S t n.word) (h : n' ≠ n) : Match grammar S X (.ref n'.nt) t Γ none := by
  refine mref_no (nt_rule n') (mand_no (.seqFail (lit_norun ?_)))
  cases hl : litAt S false (60 :: n'.word) t with
  | false => rfl
  | true => exact absurd (litAt_agree (litAt_cons.mp hl).2 x.name) (words_differ _ _ h)

/-- **The texts of each special element** (sec-special-elements-syntax-grammar,
    sec-special-elements-legacy-syntax): the production of the name matches from `t` to `j` exactly when the
    element stands there. -/
theorem nt_iff (n : Name) : Match grammar S X (.ref n.nt) t Γ (some (j, Γ')) ↔ Γ' = Γ ∧ SpecialText S X Γ n.word t j := by
  constructor
  · intro h
    obtain ⟨rfl, Γ₁, h⟩ := ref_some (nt_rule n) h
    obtain ⟨_, _, h1, h2⟩ := seq_some h
    obtain ⟨rfl, rfl, p, h1⟩ := and_some' h1
    obtain ⟨k, _, h3, h4⟩ := seq_some h1
    obtain ⟨hl, rfl, rfl⟩ := lit_some h3
    obtain ⟨rfl, w, h5⟩ := tag_iff.mp h2
    have x : TagAt S t n.word := ⟨(litAt_cons.mp hl).1, by simp [Name.word, kSvelte], (litAt_cons.mp hl).2, word_chars n,
      by have := Pkg15Components01.ref23_stop h4
         rwa [show t + (60 :: n.word).length = t + 1 + n.word.length by simp; omega] at this⟩
    cases h5.1.unique x
    exact ⟨rfl, h5⟩
  · rintro ⟨rfl, h⟩
    have x := h.1
    obtain ⟨p, hp⟩ := Pkg15Components01.ref23_of_stop (X := X) (Γ := Γ') x.stop
    refine mref (nt_rule n) (mand (.seqOk (lit_run (litAt_cons.mpr ⟨x.lt, x.name⟩)) (?_ : Match _ _ _ _ _ _ (some p)))
      (tag_iff.mpr ⟨rfl, _, h⟩))
    rwa [show t + (60 :: n.word).length = t + 1 + n.word.length by simp; omega]
where
  and_some' {e : Expr} {i j : Nat} {Γ Γ' : Env} (h : Match grammar S X (.and e) i Γ (some (j, Γ'))) :
      i = j ∧ Γ' = Γ ∧ ∃ p, Match grammar S X e i Γ (some p) := by
    generalize hr : some (j, Γ') = r at h
    cases h with
    | @and _ _ _ r h => cases r <;> simp at hr; exact ⟨hr.1.symm, hr.2, _, h⟩

/-- An element has one end (sec-match). -/
theorem SpecialText.unique {n : Name} {j' : Nat} (h : SpecialText S X Γ n.word t j) (h' : SpecialText S X Γ n.word t j') : j = j' := by
  have := ((nt_iff (Γ' := Γ) n).mpr ⟨rfl, h⟩).det ((nt_iff n).mpr ⟨rfl, h'⟩)
  simpa using this

/-- A start tag and a fragment are read alike inside every element (sec-grammar-notation-captures). -/
theorem match_env {m i k : Nat} (hm : m ≠ NT.EndTag ∧ m ≠ NT.RegularElementMismatchedEnd)
    (h : Match grammar S X (.ref m) i Γ (some (k, Γ))) (Δ : Env) : Match grammar S X (.ref m) i Δ (some (k, Δ)) := by
  obtain ⟨F, hF⟩ := toT h
  exact (Pkg02Markup03.ref_env hm hF Δ).toMatch

/-- The texts of an element do not depend on the elements around it (sec-grammar-notation-captures). -/
theorem SpecialText.env {w : List Nat} (h : SpecialText S X Γ w t j) (Δ : Env) : SpecialText S X Δ w t j := by
  obtain ⟨x, m, h1, h2⟩ := h
  refine ⟨x, m, match_env (by decide) h1 _, h2.imp id ?_⟩
  rintro ⟨h3, e, g, h4, h5⟩
  exact ⟨h3, e, g, match_env (by decide) h4 _, h5⟩

/-! ## `Node` at a special element -/

/-- `<svelte:options` is not at the tag, and no comment is. -/
theorem no_options {n : Name} (x : TagAt S t n.word) :
    litAt S false [111, 112, 116, 105, 111, 110, 115] (t + 8) = false ∧ litAt S false [60, 33, 45, 45] t = false := by
  constructor
  · cases hl : litAt S false [111, 112, 116, 105, 111, 110, 115] (t + 8) with
    | false => rfl
    | true => exact absurd (litAt_agree (isSvelte x).2 hl) (local_options n)
  · cases hl : litAt S false [60, 33, 45, 45] t with
    | false => rfl
    | true =>
      have h1 := (litAt_cons.mp (litAt_cons.mp hl).2).1
      rw [(litAt_cons.mp (isSvelte x).1).1] at h1; cases h1

theorem no_svelteOptions {n : Name} (x : TagAt S t n.word) : Match grammar S X (.ref 14) t Γ none := by
  refine mref_no r14 (.seqFail (lit_norun ?_))
  cases hl : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] t with
  | false => rfl
  | true => have := (svelte_part hl).2; rw [(no_options x).1] at this; cases this

/-- The element of the abstract grammar at the tag is a special element (sec-elements-syntax). -/
theorem kind {n : Name} (x : TagAt S t n.word) : ElementKind S X t Γ .tagged :=
  .special (isSvelte x).1 (.seqFail (lit_norun (no_options x).1))

/-- An element with an omitted end tag does not begin there (sec-closed-by-start-tag). -/
theorem no_omitted {n : Name} (x : TagAt S t n.word) : Match grammar S X (.ref 44) t Γ none :=
  omitted_none x.lt (names_svelte (isSvelte x).1) (by simp)

/-- **An element that stands there is read as one node**, the special element of its name, and nothing else
    (sec-fragments-syntax, sec-elements-syntax, sec-special-elements-syntax-grammar). -/
theorem node_some {n : Name} (h : SpecialText S X Γ n.word t j) :
    ∃ F, MatchT grammar S X (.ref NT.Node) t Γ (some (j, Γ, [.node NT.Node t j [.node NT.Element t j
      [.node NT.SpecialElement t j [.node n.nt t j [.node NT.SpecialElementTag t j F]]]]])) := by
  have x := h.1
  have hc : ∀ {e₁ e₂ : Expr} {p}, Match grammar S X e₁ t Γ none → MatchT grammar S X e₂ t Γ (some p) →
      MatchT grammar S X (.choice e₁ e₂) t Γ (some p) := fun h1 h2 => .choiceNext (toT_none h1) h2
  have up : ∀ {m : Nat} {b : Expr} {Γ₁ : Env} {F : Forest}, grammar.rules[m]? = some b → grammar.hidden m = false →
      MatchT grammar S X b t Γ (some (j, Γ₁, F)) → MatchT grammar S X (.ref m) t Γ (some (j, Γ, [.node m t j F])) :=
    fun hb hv h => (Pkg10TemplateTags01.ref_iff hb hv).mpr ⟨rfl, _, _, h, rfl⟩
  obtain ⟨F, hF⟩ := toT ((nt_iff (Γ' := Γ) n).mpr ⟨rfl, h⟩)
  obtain ⟨-, Γ₁, ts, rfl, hb⟩ := ref_vis (nt_rule n) (nt_visible n) hF
  obtain ⟨_, _, _, _, h1, h2, rfl⟩ := Pkg02Markup02.inv_seq_some hb
  obtain ⟨he1, he2, rfl⟩ := Pkg02Markup03.and_some h1
  rw [he1, he2] at h2
  clear hb h1 he1 he2
  obtain ⟨-, Γ₂, us, rfl, -⟩ := ref_vis r126 (by decide +kernel) h2
  refine ⟨us, ?_⟩
  have hsp : MatchT grammar S X rule118 t Γ (some (j, Γ, [.node n.nt t j [.node NT.SpecialElementTag t j us]])) := by
    have o : ∀ n', n' ≠ n → Match grammar S X (.ref n'.nt) t Γ none := fun _ h => other_nt x h
    have take : ∀ {e : Expr} (n' : Name), (n' ≠ n → MatchT grammar S X e t Γ (some (j, Γ, [.node n.nt t j [.node NT.SpecialElementTag t j us]]))) →
        MatchT grammar S X (.choice (.ref n'.nt) e) t Γ (some (j, Γ, [.node n.nt t j [.node NT.SpecialElementTag t j us]])) := by
      intro e n' he
      by_cases hn : n' = n
      · subst hn; exact .choiceOk hF
      · exact hc (o n' hn) (he hn)
    refine take .head fun a1 => take .window fun a2 => take .document fun a3 => take .body fun a4 => take .element fun a5 =>
      take .boundary fun a6 => take .component fun a7 => take .self fun a8 => take .fragment fun a9 => ?_
    cases n <;> contradiction
  refine up (b := rule16) (Γ₁ := Γ) r16 (by decide +kernel) (hc (noStart_sound x.lt 4 _ _ (by decide +kernel))
    (hc (mref_no r18 (.seqFail (lit_norun (no_options x).2))) (.choiceOk ?_)))
  exact up (b := rule21) (Γ₁ := Γ) r21 (by decide +kernel) (hc (no_svelteOptions x) (.choiceOk (up r118 (by decide +kernel) hsp)))

/-- **Where no element of the name stands, no node is read at its tag** (sec-fragments-syntax,
    sec-elements-syntax, sec-special-elements-syntax-grammar): no other production of the grammar takes the
    text. -/
theorem node_none (hA : Answers S X) {n : Name} (x : TagAt S t n.word) (h : ∀ j, ¬ SpecialText S X Γ n.word t j) :
    Match grammar S X (.ref NT.Node) t Γ none := by
  have hi : t ≤ S.size := Nat.le_of_lt (Array.getElem?_eq_some_iff.mp x.lt).1
  have h126 : Match grammar S X (.ref 126) t Γ none := by
    refine ref_no hA (by decide +kernel) hi ?_
    rintro ⟨j, Γ₁⟩ hp
    obtain ⟨-, w, hw⟩ := tag_iff.mp hp
    cases hw.1.unique x
    exact h j hw
  have hsn := names_svelte (S := S) (X := X) (Γ := Γ) (isSvelte x).1
  -- a production whose match gives one of `SpecialElementTag` fails
  have sub : ∀ {m : Nat} {g : Expr}, m < grammar.rules.size → grammar.rules[m]? = some (.seq (.and g) (.ref 126)) →
      Match grammar S X (.ref m) t Γ none := by
    intro m g hm hr
    refine ref_no hA hm hi ?_
    rintro ⟨j, Γ₁⟩ hp
    obtain ⟨-, _, hp⟩ := ref_some hr hp
    obtain ⟨_, _, h1, h2⟩ := seq_some hp
    obtain ⟨rfl, rfl, -⟩ := nt_iff.and_some' h1
    cases h2.det h126
  have h118 : Match grammar S X (.ref 118) t Γ none :=
    mref_no r118 (.choiceNext (sub (by decide +kernel) r119) (.choiceNext (sub (by decide +kernel) r120)
      (.choiceNext (sub (by decide +kernel) r121) (.choiceNext (sub (by decide +kernel) r122) (.choiceNext (sub (by decide +kernel) r123)
      (.choiceNext (sub (by decide +kernel) r124) (.choiceNext (sub (by decide +kernel) r127) (.choiceNext (sub (by decide +kernel) r128)
      (.choiceNext (sub (by decide +kernel) r129) (sub (by decide +kernel) r125))))))))))
  have h117 : Match grammar S X (.ref 117) t Γ none := by
    refine ref_no hA (by decide +kernel) hi ?_
    rintro ⟨j, Γ₁⟩ hp
    obtain ⟨-, _, hp⟩ := ref_some r117 hp
    obtain ⟨_, _, h1, h2⟩ := seq_some hp
    obtain ⟨_, _, h3, h4⟩ := seq_some h2
    obtain ⟨rfl, rfl, -⟩ := nt_iff.and_some' h3
    have := (mref (Γ := Γ) r126 (.seqOk h1 h4)).det h126
    cases this
  have g1 : ∀ {g y : Expr}, Match grammar S X g (t + 1) Γ none →
      Match grammar S X (.seq (.and (.seq (.lit [60] false) g)) y) t Γ none :=
    fun h => mand_no (.seqOk (lit1_run x.lt) h)
  have f := fun m => hsn.fam m (by simp)
  have h28 : ∃ p, Match grammar S X (.ref 28) (t + 1) Γ (some p) :=
    ⟨_, mref r28 (.choiceNext (lit_norun (litAt_head (by rw [(litAt_cons.mp (isSvelte x).1).1]; simp)))
      (.choiceOk (lit_run (isSvelte x).1)))⟩
  have h25 : Match grammar S X (.ref 25) t Γ none := by
    obtain ⟨p, h28⟩ := h28
    exact mref_no r25 (.choiceNext (g1 hsn.void) (.choiceNext (g1 hsn.raw) (.choiceNext (g1 hsn.textarea)
      (.choiceNext (g1 (f 0)) (.choiceNext (g1 (f 1)) (.choiceNext (g1 (f 2)) (.choiceNext (g1 (f 3)) (.choiceNext (g1 (f 4))
      (.choiceNext (g1 (f 5)) (.choiceNext (g1 (f 6)) (.choiceNext (g1 (f 7)) (.choiceNext (g1 (f 8)) (.choiceNext (g1 (f 9))
      (.seqOk (lit1_run x.lt) (.seqFail (Match.not (r := some p) h28))))))))))))))))
  refine mref_no r16 (.choiceNext (noStart_sound x.lt 4 _ _ (by decide +kernel))
    (.choiceNext (mref_no r18 (.seqFail (lit_norun (no_options x).2))) (.choiceNext ?_
    (.choiceNext (noStart_sound x.lt 4 _ _ (by decide +kernel)) (.choiceNext (noStart_sound x.lt 4 _ _ (by decide +kernel))
      (noStart_sound x.lt 4 _ _ (by decide +kernel)))))))
  exact mref_no r21 (.choiceNext (no_svelteOptions x) (.choiceNext h118 (.choiceNext h117 h25)))

end SvelteSyntax.Pkg16SpecialElements03
