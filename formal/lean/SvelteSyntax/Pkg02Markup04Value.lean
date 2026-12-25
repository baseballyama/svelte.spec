/-
  Annex D.4 (SvelteSyntax), work package 02-markup-04: attribute values (sec-attribute-values).

  `Chunks` and `ValueAt` describe a value and its chunks by the source text, in the words of the clause:
  a text chunk is a maximal run of code points that do not end the value, and every `{` begins an
  expression chunk. `value_some` and `value_ok` prove that `AttributeValue` matches exactly these texts
  and that the construction of the abstract syntax gives exactly these values, for every source text and
  all answers of the external nonterminals: attr.value.quoted, attr.value.unquoted, attr.value.slash and
  attr.value.expression. See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg02Markup03Compose
import SvelteSyntax.Pkg00Front03Items
import SvelteSyntax.Pkg14ElementDirectives02

namespace SvelteSyntax.Pkg02Markup04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsRun WsAt)
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_cls inv_ref inv_seq inv_choice inv_plus inv_and inv_not
  inv_seq_some lit_some lit1_some ref_some)
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run NameChar Braced ValueEnd bracedNode exprLeaf quoteCp exprOf mt_ref
  mt_ws mt_lit_some mt_lit_none litAt_one litAt_head ws_run_exists mt_braced mt_braced_none endRanges
  endRanges_iff mt_end mt_not_brace)
open SvelteSyntax.Pkg00Front03 (valueOf exprsOf attrValue_eq picks_val)

variable {S : Array Nat} {X : Ext} {C : Ctx}

/-! ## The description of a value -/

/-- The chunks `cs` of the text `S[a, b)` of a value (sec-attribute-values), where `P` says which
    positions are text: a text chunk is a run of text up to the end or to a `{`, decoded with
    DecodeCharacterReferences(raw, true), and an expression chunk is `{`, the match of `@Expression` and
    the `}` after it, with white space around the expression. -/
inductive Chunks (C : Ctx) (X : Ext) (P : Nat → Prop) : Nat → Nat → List Chunk → Prop
  | nil {a} : Chunks C X P a a []
  | text {a t b cs} : a < t → (∀ k, a ≤ k → k < t → P k) → (t = b ∨ C.S[t]? = some 123) → Chunks C X P t b cs →
      Chunks C X P a b (.text (C.str a t) (C.decoded true a t) ⟨a, t⟩ :: cs)
  | expression {a x y p b cs} : Braced C.S X a x y p → Chunks C X P p b cs →
      Chunks C X P a b (.expression (exprOf C x y) ⟨a, p⟩ :: cs)

/-- The text of a value between the quotes `q` (attr.value.quoted): every code point but `q` and `{`;
    white space, `<`, `>`, `=` and the other quote are text. -/
def InQuotes (S : Array Nat) (q : Nat) (k : Nat) : Prop := ∃ c, S[k]? = some c ∧ c ≠ q ∧ c ≠ 123

/-- The text of an unquoted value (attr.value.unquoted): every code point but `{` at which the value does
    not end (`ValueEnd`: white space, `"`, `'`, `=`, `<`, `>`, the grave accent and `/>`). -/
def Bare (S : Array Nat) (k : Nat) : Prop := ∃ c, S[k]? = some c ∧ c ≠ 123 ∧ ¬ ValueEnd S k

/-- The value of an unquoted text with the chunks `cs` (sec-attributes-syntax): an expression value for a
    single expression chunk, and otherwise the chunks. -/
def bareValue : List Chunk → AttrValue
  | [.expression e sp] => .expression e false sp
  | cs => .chunks .unquoted cs

/-- The chunks of a quoted value (sec-attributes-syntax): a single empty text chunk when nothing is
    between the quotes. -/
def quotedChunks (a : Nat) (cs : List Chunk) : List Chunk := if cs.isEmpty then [.text "" "" ⟨a, a⟩] else cs

/-- **The value `v` on `S[i, j)`** (sec-attribute-values). -/
inductive ValueAt (C : Ctx) (X : Ext) (i j : Nat) : AttrValue → Prop
  /-- attr.value.slash: `/` in front of `>` is the text `/`, and `>` is not part of the value. -/
  | slash : C.S[i]? = some 47 → C.S[i + 1]? = some 62 → j = i + 1 →
      ValueAt C X i j (.chunks .unquoted [.text "/" "/" ⟨i, j⟩])
  /-- attr.value.quoted: from a quote to the next occurrence of the same quote outside an expression chunk. -/
  | quoted {q t cs} : q ≠ .unquoted → C.S[i]? = some (quoteCp q) → Chunks C X (InQuotes C.S (quoteCp q)) (i + 1) t cs →
      C.S[t]? = some (quoteCp q) → j = t + 1 → ValueAt C X i j (.chunks q (quotedChunks (i + 1) cs))
  /-- attr.value.unquoted: up to the first code point that ends an unquoted value, outside expression
      chunks. -/
  | unquoted {cs} : C.S[i]? ≠ some 34 → C.S[i]? ≠ some 39 → i < j → Chunks C X (Bare C.S) i j cs → ValueEnd C.S j →
      ValueAt C X i j (bareValue cs)

/-! ## The parts of a value -/

theorem ws_inv {i j : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X (.ref 0) i Γ (some (j, Γ', ts))) :
    WsRun S i j ∧ Γ' = Γ ∧ ts = [] := by
  obtain ⟨k, hk⟩ := ws_run_exists S i
  cases (mt_ws (X := X) Γ hk).det h
  exact ⟨hk, rfl, rfl⟩

theorem ext_inv {x : External} {i j : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X (.ext x) i Γ (some (j, Γ', ts))) :
    X x i = some j ∧ Γ' = Γ ∧ ts = [.ext x i j] := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | ext =>
    cases hx : X x i with
    | none => rw [hx] at hr; cases hr
    | some q => rw [hx] at hr; cases hr; exact ⟨rfl, rfl, rfl⟩

/-- `AttributeValueExpression` (attr.value.expression): `{`, white space, the extent of `@Expression`, white
    space and `}`. -/
theorem braced_inv {v p : Nat} {Γ Γ' : Env} {ts} (h : MatchT grammar S X (.ref 64) v Γ (some (p, Γ', ts))) :
    ∃ x y, Braced S X v x y p ∧ Γ' = Γ ∧ ts = [bracedNode v x y p] := by
  obtain ⟨hΓ, _, cs, rfl, h0⟩ := Pkg02Markup03.ref_vis Pkg09ControlFlow01.r64 (by decide +kernel) h
  subst hΓ
  obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some h0
  obtain ⟨g1, rfl, -, rfl⟩ := lit_some h1
  obtain ⟨_, _, _, _, h3, h4, rfl⟩ := inv_seq_some h2
  obtain ⟨g2, rfl, rfl⟩ := ws_inv h3
  obtain ⟨_, _, _, _, h5, h6, rfl⟩ := inv_seq_some h4
  obtain ⟨g3, rfl, rfl⟩ := ext_inv h5
  obtain ⟨_, _, _, _, h7, h8, rfl⟩ := inv_seq_some h6
  obtain ⟨g4, rfl, rfl⟩ := ws_inv h7
  obtain ⟨g5, rfl, -, rfl⟩ := lit_some h8
  exact ⟨_, _, ⟨litAt_one.mp g1, g2, g3, _, g4, litAt_one.mp g5, rfl⟩, rfl, rfl⟩

theorem Braced.unique {v x y p x' y' p' : Nat} (h : Braced S X v x y p) (h' : Braced S X v x' y' p') :
    x = x' ∧ y = y' ∧ p = p' := by
  have := (mt_braced (X := X) [] h).det (mt_braced [] h')
  simp only [bracedNode, exprLeaf, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, PNode.node.injEq, PNode.ext.injEq,
    true_and, and_true] at this
  exact ⟨this.2.2.1, this.2.2.2, this.1⟩

theorem Braced.lt (hX : ExtSound External.mayBeEmpty S X) {v x y p : Nat} (h : Braced S X v x y p) : v < p := by
  obtain ⟨-, h1, h2, c, h3, -, rfl⟩ := h
  have := h1.1; have := (hX _ _ _ h2).1; have := h3.1; omega

/-- The parts of a value as the grammar reads them: code points that satisfy `P`, one after the other, and
    expression chunks. -/
inductive Pieces (S : Array Nat) (X : Ext) (P : Nat → Prop) (b : Nat) : Nat → Forest → Prop
  | done : Pieces S X P b b []
  | char {a ts} : P a → Pieces S X P b (a + 1) ts → Pieces S X P b a ts
  | tag {a x y p ts} : Braced S X a x y p → Pieces S X P b p ts → Pieces S X P b a (bracedNode a x y p :: ts)

/-- An expression `E` that reads one code point where `P` holds. -/
def Reader (S : Array Nat) (X : Ext) (E : Expr) (P : Nat → Prop) : Prop :=
  (∀ k, P k → S[k]? ≠ some 123) ∧
    ∀ k Γ, (P k → MatchT grammar S X E k Γ (some (k + 1, Γ, []))) ∧ (¬ P k → MatchT grammar S X E k Γ none)

/-- The part of a value at `k`: an expression chunk or a code point of the text. -/
def piece (E : Expr) : Expr := .choice (.ref 64) E

variable {E : Expr} {P : Nat → Prop}

/-- The repetition stops where neither a text code point nor an expression chunk is. -/
theorem pieces_inv (hE : Reader S X E P) {a b : Nat} {Γ Γ' : Env} {ts}
    (h : MatchT grammar S X (.star (piece E)) a Γ (some (b, Γ', ts))) :
    Pieces S X P b a ts ∧ Γ' = Γ ∧ ¬ P b := by
  generalize he : Expr.star (piece E) = e at h
  generalize hr : some (b, Γ', ts) = r at h
  induction h generalizing ts with
  | @starDone _ i Γ h =>
    cases he; cases hr
    refine ⟨.done, rfl, fun hp => ?_⟩
    have : MatchT grammar S X (piece E) b Γ' _ := (mt_braced_none (X := X) Γ' (hE.1 _ hp)).choiceNext ((hE.2 b Γ').1 hp)
    cases h.det this
  | @starStep _ i Γ k Γ₁ us r' h _ _ ih =>
    cases he
    cases r' with
    | none => cases hr
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      cases hr
      obtain ⟨g1, rfl, g2⟩ := ih rfl rfl
      rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨-, h1⟩
      · cases hq
        obtain ⟨x, y, h2, rfl, rfl⟩ := braced_inv h1
        exact ⟨.tag h2 g1, rfl, g2⟩
      · by_cases hp : P i
        · cases h1.det ((hE.2 i Γ).1 hp)
          exact ⟨.char hp g1, rfl, g2⟩
        · cases h1.det ((hE.2 i Γ).2 hp)
  | _ => cases he

theorem pieces_ok (hE : Reader S X E P) {a b : Nat} {ts : Forest} (h : Pieces S X P b a ts) (h1 : S[b]? ≠ some 123)
    (h2 : ¬ P b) (Γ : Env) : MatchT grammar S X (.star (piece E)) a Γ (some (b, Γ, ts)) := by
  induction h with
  | done => exact .starDone (.choiceNext (mt_braced_none Γ h1) ((hE.2 b Γ).2 h2))
  | char hp _ ih =>
    exact .starStep (.choiceNext (mt_braced_none Γ (hE.1 _ hp)) ((hE.2 _ Γ).1 hp)) ih
  | tag hb _ ih => exact .starStep (.choiceOk (mt_braced Γ hb)) ih

/-! ## The two kinds of text -/

theorem quotes_reader (q : Nat) : Reader S X (.cls true [(q, q), (123, 123)]) (InQuotes S q) := by
  refine ⟨fun k ⟨c, hc, _, h⟩ h' => h (by rw [hc] at h'; exact Option.some.inj h'), fun k Γ => ?_⟩
  have hm : MatchT grammar S X (.cls true [(q, q), (123, 123)]) k Γ _ := .cls
  have key : ∀ c, S[k]? = some c → (inRanges c [(q, q), (123, 123)] = false ↔ c ≠ q ∧ c ≠ 123) := by
    intro c _
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    omega
  constructor
  · rintro ⟨c, hc, h⟩
    simpa [clsStep, hc, (key c hc).mpr h] using hm
  · intro h
    have : clsStep S true [(q, q), (123, 123)] k = none := by
      unfold clsStep
      split
      · rename_i c hc
        cases hr : inRanges c [(q, q), (123, 123)] with
        | true => rfl
        | false => exact absurd ⟨c, hc, (key c hc).mp hr⟩ h
      · rfl
    rw [this] at hm; exact hm

theorem end_brace {k : Nat} (h : ValueEnd S k) : S[k]? ≠ some 123 := by
  rcases h with h | h | ⟨c, h, hc⟩
  · simp [h]
  · simp [h.1]
  · rw [h]; intro he; cases he
    exact absurd ((endRanges_iff 123).mpr hc) (by decide)

/-- The text of an unquoted value: `!AttributeValueUnquotedEnd [^{]`. -/
def bareExpr : Expr := .seq (.not (.ref 63)) (.cls true [(123, 123)])

theorem bare_reader : Reader S X bareExpr (Bare S) := by
  refine ⟨fun k ⟨c, hc, h, _⟩ h' => h (by rw [hc] at h'; exact Option.some.inj h'), fun k Γ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨c, hc, h1, h2⟩
    have h63 : MatchT grammar S X (.ref 63) k Γ none := by
      refine mt_ref (n := 63) (b := rule63) (r := none) (by decide +kernel) (by decide +kernel) (.choiceNext (mt_lit_none Γ ?_) ?_)
      · cases hl : litAt S false [47, 62] k with
        | false => rfl
        | true =>
          obtain ⟨g1, g2⟩ := Pkg09ControlFlow01.litAt_cons.mp hl
          exact absurd (.inr (.inl ⟨g1, litAt_one.mp g2⟩)) h2
      · have hm : MatchT grammar S X (.cls false endRanges) k Γ _ := .cls
        have : inRanges c endRanges = false := by
          cases hr : inRanges c endRanges with
          | false => rfl
          | true => exact absurd (.inr (.inr ⟨c, hc, (endRanges_iff c).mp hr⟩)) h2
        rw [show clsStep S false endRanges k = none by simp [clsStep, hc, this]] at hm
        exact hm
    have hc' : MatchT grammar S X (.cls true [(123, 123)]) k Γ (some (k + 1, Γ, [])) := by
      have hm : MatchT grammar S X (.cls true [(123, 123)]) k Γ _ := .cls
      have : inRanges c [(123, 123)] = false := by
        simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simpa [clsStep, hc, this] using hm
    simpa [bareExpr] using MatchT.seqOk (MatchT.not h63) hc'
  · by_cases he : ValueEnd S k
    · rcases inv_choice (mt_end (X := X) Γ he) with ⟨_, _, h⟩ | ⟨-, h⟩
      · cases h
      · exact h
    · have hcls : MatchT grammar S X (.cls true [(123, 123)]) k Γ none := by
        have hm : MatchT grammar S X (.cls true [(123, 123)]) k Γ _ := .cls
        have : clsStep S true [(123, 123)] k = none := by
          unfold clsStep
          split
          · rename_i c hc
            have : c = 123 := Classical.byContradiction fun h' => h ⟨c, hc, h', he⟩
            subst this; rfl
          · rfl
        rw [this] at hm; exact hm
      have hk : k ≤ S.size := by
        apply Classical.byContradiction
        intro hk
        exact he (.inl (Array.getElem?_eq_none (by omega)))
      have ht : ∃ r, MatchT grammar S X (.ref 63) k Γ r := by
        by_cases hl : litAt S false [47, 62] k = true
        · exact ⟨_, .ref Pkg09ControlFlow01.r63 (.choiceOk (mt_lit_some Γ hl))⟩
        · exact ⟨_, .ref Pkg09ControlFlow01.r63 (.choiceNext (mt_lit_none Γ (by simpa using hl)) .cls)⟩
      obtain ⟨r, hr⟩ := ht
      cases r with
      | none => simpa [bareExpr] using MatchT.seqOk (MatchT.not hr) hcls
      | some p => exact .seqFail (by simpa using MatchT.not hr)

/-! ## The chunks that the construction gives -/

/-- The expression chunks of the parts of a value. -/
def exprPairs (C : Ctx) : Forest → List (Js × Span)
  | .node _ i j (.ext _ x y :: _) :: ts => (exprOf C x y, ⟨i, j⟩) :: exprPairs C ts
  | _ :: ts => exprPairs C ts
  | [] => []

theorem Pieces.le (hX : ExtSound External.mayBeEmpty S X) {a b : Nat} {ts : Forest} (h : Pieces S X P b a ts) : a ≤ b := by
  induction h with
  | done => exact Nat.le_refl _
  | char _ _ ih => omega
  | tag h _ ih => have := Braced.lt hX h; omega

theorem exprs_eq {n i j a b : Nat} {ts : Forest} (h : Pieces C.S X P b a ts) (hk : Ok (.node n i j ts)) :
    exprsOf C ts (fun _ hc => child_ok hk hc) = exprPairs C ts := by
  let g : PNode → Js × Span := fun t => if h : Ok t then aveExpr C t h else (C.js .expression 0 0, ⟨0, 0⟩)
  have h1 : exprsOf C ts (fun _ hc => child_ok hk hc) = ((picks [.nt NT.AttributeValueExpression] ts).map (·.1)).map g := by
    rw [List.map_map]
    unfold exprsOf
    exact List.map_congr_left fun c _ => (dite_eq_left (child_ok hk c.2.1)).symm
  rw [h1, picks_val]
  have hk' : ∀ t ∈ ts, Ok t := fun t ht => child_ok hk ht
  clear h1 hk
  induction h with
  | done => rfl
  | char _ _ ih => exact ih hk'
  | tag hb _ ih =>
    rw [List.filter_cons, ite_eq_left (by rfl), List.map_cons, ih fun t ht => hk' t (List.mem_cons_of_mem _ ht)]
    refine congrArg (· :: _) ?_
    exact (dite_eq_left (hk' _ (List.mem_cons_self ..))).trans rfl

/-- `chunksIn` gives the chunks of the clause. -/
theorem chunks_go {a b : Nat} {ts : Forest} (h : Pieces C.S X P b a ts) :
    ∀ a₀, a₀ ≤ a → (∀ k, a₀ ≤ k → k < a → P k) → Chunks C X P a₀ b (chunksIn C true a₀ b (exprPairs C ts)) := by
  induction h with
  | done =>
    intro a₀ h1 h2
    unfold chunksIn exprPairs
    simp only
    unfold chunksIn.go
    split
    · rename_i hlt; exact .text hlt h2 (.inl rfl) .nil
    · have : a₀ = b := by omega
      subst this; exact .nil
  | @char a ts hp _ ih =>
    intro a₀ h1 h2
    refine ih a₀ (by omega) fun k h3 h4 => ?_
    by_cases hk : k = a
    · subst hk; exact hp
    · exact h2 k h3 (by omega)
  | @tag a x y p ts hb _ ih =>
    intro a₀ h1 h2
    have ih := ih p (Nat.le_refl _) (fun k h1 h2 => by omega)
    show Chunks C X P a₀ b (chunksIn C true a₀ b ((exprOf C x y, ⟨a, p⟩) :: exprPairs C ts))
    unfold chunksIn at ih ⊢
    simp only at ih ⊢
    rw [chunksIn.go.eq_def]
    simp only
    split
    · rename_i hlt
      exact .text hlt h2 (.inr hb.opened) (.expression hb ih)
    · have : a₀ = a := by omega
      subst this; exact .expression hb ih

theorem Chunks.le (hX : ExtSound External.mayBeEmpty C.S X) {a b : Nat} {cs : List Chunk} (h : Chunks C X P a b cs) : a ≤ b := by
  induction h with
  | nil => exact Nat.le_refl _
  | text _ _ _ _ ih => omega
  | expression h _ ih => have := Braced.lt hX h; omega

/-- The text of a value determines its chunks. -/
theorem Chunks.unique (hX : ExtSound External.mayBeEmpty C.S X) (hP : ∀ k, P k → C.S[k]? ≠ some 123) {a b : Nat} {cs : List Chunk}
    (h : Chunks C X P a b cs) : ∀ {cs'}, Chunks C X P a b cs' → cs = cs' := by
  induction h with
  | nil =>
    intro cs' h'
    cases h' with
    | nil => rfl
    | text h1 _ _ h2 => have := h2.le hX; omega
    | expression h1 h2 => have := h2.le hX; have := Braced.lt hX h1; omega
  | @text a t b cs h1 h2 h3 h4 ih =>
    intro cs' h'
    cases h' with
    | nil => have := h4.le hX; omega
    | @text _ t' _ cs' g1 g2 g3 g4 =>
      have : t = t' := by
        have l1 := h4.le hX
        have l2 := g4.le hX
        rcases Nat.lt_trichotomy t t' with h | h | h
        · rcases h3 with h3 | h3
          · omega
          · exact absurd h3 (hP t (g2 t (by omega) h))
        · exact h
        · rcases g3 with h3 | h3
          · omega
          · exact absurd h3 (hP t' (h2 t' (by omega) h))
      subst this; rw [ih g4]
    | expression g1 _ => exact absurd g1.opened (hP a (h2 a (Nat.le_refl _) h1))
  | @expression a x y p b cs h1 h2 ih =>
    intro cs' h'
    cases h' with
    | nil => have := h2.le hX; have := Braced.lt hX h1; omega
    | text g1 g2 _ _ => exact absurd h1.opened (hP a (g2 a (Nat.le_refl _) g1))
    | expression g1 g2 =>
      obtain ⟨rfl, rfl, rfl⟩ := Braced.unique h1 g1
      rw [ih g2]

theorem Chunks.pieces {a b : Nat} {cs : List Chunk} (h : Chunks C X P a b cs) : ∃ ts, Pieces C.S X P b a ts := by
  induction h with
  | nil => exact ⟨[], .done⟩
  | @text a t b cs h1 h2 _ _ ih =>
    obtain ⟨ts, ih⟩ := ih
    refine ⟨ts, ?_⟩
    have key : ∀ n a, a + n = t → (∀ k, a ≤ k → k < t → P k) → Pieces C.S X P b a ts := by
      intro n
      induction n with
      | zero => rintro a rfl _; exact ih
      | succ n ihn =>
        intro a ha h2
        exact .char (h2 a (Nat.le_refl _) (by omega)) (ihn (a + 1) (by omega) fun k h3 h4 => h2 k (by omega) h4)
    exact key (t - a) a (by omega) h2
  | expression h _ ih => obtain ⟨ts, ih⟩ := ih; exact ⟨_, .tag h ih⟩

/-! ## `AttributeValue` -/

theorem quoteCp_eq {q : Quote} : quoteCp q = 34 ∨ quoteCp q = 39 := by cases q <;> simp [quoteCp]

theorem slash_text {i : Nat} (h : C.S[i]? = some 47) : C.str i (i + 1) = "/" ∧ C.decoded true i (i + 1) = "/" := by
  have hc : C.cps i (i + 1) = [47] := by
    apply List.ext_getElem?
    intro k
    have := Pkg02Markup02.slice_get (S := C.S) i (i + 1) k
    unfold slice at this
    rw [show C.cps i (i + 1) = (C.S.extract i (i + 1)).toList from rfl, this]
    cases k with
    | zero => rw [ite_eq_left (by omega)]; exact h
    | succ k => rw [ite_eq_right (by omega)]; rfl
  unfold Ctx.str Ctx.decoded
  rw [hc, decodeCharRefs_noAmp _ _ _ (by decide)]
  decide +kernel

theorem at_quote {q : Quote} (hq : q ≠ .unquoted) {i : Nat} (h : C.S[i]? = some (quoteCp q)) (j : Nat) (es : List (Js × Span)) :
    valueOf C i j es = if i + 1 + 1 ≥ j + 1 && es.isEmpty then .chunks q [.text "" "" ⟨i + 1, i + 1⟩]
      else .chunks q (if (chunksIn C true (i + 1) (j - 1) es).isEmpty then [.text "" "" ⟨i + 1, i + 1⟩]
        else chunksIn C true (i + 1) (j - 1) es) := by
  have hat : C.at? i = some (quoteCp q) := h
  unfold valueOf
  rw [hat]
  cases q with
  | unquoted => exact absurd rfl hq
  | double => rfl
  | single => rfl

theorem value_quoted {q : Quote} (hq : q ≠ .unquoted) {i t : Nat} {ts : Forest} (h1 : C.S[i]? = some (quoteCp q))
    (h2 : Pieces C.S X (InQuotes C.S (quoteCp q)) t (i + 1) ts) (h3 : C.S[t]? = some (quoteCp q))
    (hk : Ok (.node 62 i (t + 1) ts)) : ValueAt C X i (t + 1) (attrValue C (.node 62 i (t + 1) ts) hk) := by
  rw [attrValue_eq, exprs_eq h2 hk, at_quote hq h1]
  have hc := chunks_go h2 (i + 1) (Nat.le_refl _) (fun k h1 h2 => by omega)
  have hv := ValueAt.quoted (j := t + 1) hq h1 hc h3 rfl
  unfold quotedChunks at hv
  split
  · rename_i hh
    simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hh
    obtain ⟨hh, he⟩ := hh
    rw [he] at hv
    have : chunksIn C true (i + 1) t [] = [] := by
      unfold chunksIn; simp only; unfold chunksIn.go; exact ite_eq_right (by omega)
    rw [this] at hv; exact hv
  · rw [show t + 1 - 1 = t by omega]; exact hv

theorem value_bare (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat} {ts : Forest} (h1 : C.S[i]? ≠ some 34) (h2 : C.S[i]? ≠ some 39) (hlt : i < j)
    (h3 : Pieces C.S X (Bare C.S) j i ts) (h4 : ValueEnd C.S j)
    (hk : Ok (.node 62 i j ts)) : ValueAt C X i j (attrValue C (.node 62 i j ts) hk) := by
  rw [attrValue_eq, exprs_eq h3 hk]
  have hc := chunks_go h3 i (Nat.le_refl _) (fun k h1 h2 => by omega)
  have hv := ValueAt.unquoted h1 h2 hlt hc h4
  have hnat : ∀ es, valueOf C i j es = match es with
      | [(e, sp)] => if sp.start == i && sp.stop == j then .expression e false sp
                   else .chunks .unquoted (chunksIn C true i j es)
      | _ => .chunks .unquoted (chunksIn C true i j es) := by
    intro es
    unfold valueOf
    split
    · rename_i h; exact absurd h h1
    · rename_i h; exact absurd h h2
    · rfl
  rw [hnat]
  split
  · rename_i e sp heq
    rw [heq] at hv hc
    split
    · rename_i hh
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      have : chunksIn C true i j [(e, sp)] = [.expression e sp] := by
        unfold chunksIn; simp only
        repeat unfold chunksIn.go
        simp [hh.1, hh.2]
      rw [this] at hv; exact hv
    · rename_i hh
      have : ∀ e' sp', chunksIn C true i j [(e, sp)] ≠ [.expression e' sp'] := by
        intro e' sp' h'
        rw [h'] at hc
        have hm : (e', sp') ∈ [(e, sp)] := Pkg02Markup02.chunksIn_js.mp (by rw [h']; exact List.mem_singleton.mpr rfl)
        cases List.mem_singleton.mp hm
        cases hc with
        | expression _ h => cases h; exact hh (by simp)
      rw [heq]
      revert this hv
      generalize chunksIn C true i j [(e, sp)] = l
      intro hv this
      revert hv
      unfold bareValue
      split
      · exact absurd rfl (this _ _)
      · exact id
  · rename_i hne
    have this : ∀ e' sp', chunksIn C true i j (exprPairs C ts) ≠ [.expression e' sp'] := by
      intro e' sp' h'
      rw [h'] at hc
      cases h3 with
      | done => omega
      | char hp h =>
        cases hc with
        | expression hb _ => exact bare_reader (X := X) |>.1 _ hp hb.opened
      | @tag _ x y p us hb h =>
        cases hc with
        | expression hb' h'' =>
          cases h''
          obtain ⟨rfl, rfl, rfl⟩ := Braced.unique hb hb'
          cases h with
          | done => exact hne _ _ rfl
          | char hp h => have := h.le hX; omega
          | tag hb h => have := h.le hX; have := Braced.lt hX hb; omega
    show ValueAt C X i j (.chunks .unquoted (chunksIn C true i j (exprPairs C ts)))
    revert this hv
    generalize chunksIn C true i j (exprPairs C ts) = l
    intro hv this
    revert hv
    unfold bareValue
    split
    · exact absurd rfl (this _ _)
    · exact id

theorem value_slash {i : Nat} (h1 : C.S[i]? = some 47) (h2 : C.S[i + 1]? = some 62) (hk : Ok (.node 62 i (i + 1) [])) :
    ValueAt C X i (i + 1) (attrValue C (.node 62 i (i + 1) []) hk) := by
  have hv : attrValue C (.node 62 i (i + 1) []) hk = .chunks .unquoted [.text "/" "/" ⟨i, i + 1⟩] := by
    rw [attrValue_eq]
    show valueOf C i (i + 1) [] = _
    have hat : C.at? i = some 47 := h1
    unfold valueOf
    rw [hat]
    show AttrValue.chunks .unquoted (chunksIn C true i (i + 1) []) = _
    unfold chunksIn; simp only; unfold chunksIn.go
    rw [ite_eq_left (by omega), (slash_text h1).1, (slash_text h1).2]
  rw [hv]; exact .slash h1 h2 rfl

/-- **Every value that `AttributeValue` matches is one of the clause** (attr.value.quoted,
    attr.value.unquoted, attr.value.slash, attr.value.expression), for every source text and all answers of
    the external nonterminals: the text that is matched and the value that the construction gives for it
    are those of `ValueAt`. -/
theorem value_some (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat} {Γ Γ' : Env} {ts}
    (h : MatchT grammar C.S X (.ref NT.AttributeValue) i Γ (some (j, Γ', ts))) :
    ∃ cs, ts = [.node NT.AttributeValue i j cs] ∧ Γ' = Γ ∧ ∀ hk, ValueAt C X i j (attrValue C (.node NT.AttributeValue i j cs) hk) := by
  obtain ⟨hΓ, _, cs, rfl, h0⟩ := Pkg02Markup03.ref_vis Pkg09ControlFlow01.r62 (by decide +kernel) h
  subst hΓ
  refine ⟨cs, rfl, rfl, fun hk => ?_⟩
  have quoted : ∀ q : Quote, q ≠ .unquoted → ∀ {Δ}, MatchT grammar C.S X (.seq (.lit [quoteCp q] false)
      (.seq (.star (piece (.cls true [(quoteCp q, quoteCp q), (123, 123)]))) (.lit [quoteCp q] false))) i Γ' (some (j, Δ, cs)) →
      ValueAt C X i j (attrValue C (.node NT.AttributeValue i j cs) hk) := by
    intro q hq Δ h
    obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some h
    obtain ⟨g1, rfl, -, rfl⟩ := lit_some h1
    obtain ⟨_, _, _, _, h3, h4, rfl⟩ := inv_seq_some h2
    obtain ⟨g2, -, -⟩ := pieces_inv (quotes_reader _) h3
    obtain ⟨g3, rfl, -, rfl⟩ := lit_some h4
    revert hk
    rw [List.nil_append, List.append_nil]
    exact fun hk => value_quoted hq (litAt_one.mp g1) g2 (litAt_one.mp g3) hk
  rcases inv_choice h0 with ⟨q, k1, hq⟩ | ⟨-, h⟩
  · cases hq
    clear quoted
    obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some k1
    obtain ⟨g1, rfl, -, rfl⟩ := lit_some h1
    obtain ⟨rfl, -, rfl⟩ := Pkg02Markup03.and_some h2
    obtain ⟨r, h3, h4⟩ := inv_and h2
    cases r with
    | none => cases h4
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      exact value_slash (litAt_one.mp g1) (litAt_one.mp (lit_some h3).1) hk
  · rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨n1, h⟩
    · cases hq; exact quoted .double (by simp) h1
    · rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨n2, h⟩
      · cases hq; exact quoted .single (by simp) h1
      · -- an unquoted value; where it begins with a quote, it has no part
        clear quoted
        obtain ⟨b, _, _, _, h1, h2, rfl⟩ := inv_seq_some h
        obtain ⟨rfl, rfl⟩ := Pkg02Markup02.not_some h2
        have h3 := inv_plus h1
        obtain ⟨_, _, _, _, h4, h5, he⟩ := inv_seq_some h3
        have hs := MatchT.starStep h4 h5
        obtain ⟨g1, rfl, g2⟩ := pieces_inv (S := C.S) (X := X) (E := bareExpr) bare_reader (show MatchT grammar C.S X (.star (piece bareExpr)) i _ (some (_, _, _)) from hs)
        have hb : C.S[j]? ≠ some 123 := by
          intro hb
          obtain ⟨r, h6, h7⟩ := inv_not h2
          have := h6.det (mt_lit_some (X := X) _ (litAt_one.mpr hb))
          rw [this] at h7; cases h7
        have hend : ValueEnd C.S j := by
          apply Classical.byContradiction
          intro hn
          cases hj : C.S[j]? with
          | none => exact hn (.inl hj)
          | some c => exact g2 ⟨c, hj, fun h => hb (by rw [hj, h]), hn⟩
        have first : Bare C.S i ∨ C.S[i]? = some 123 := by
          rcases inv_choice h4 with ⟨q, h6, hq⟩ | ⟨-, h6⟩
          · obtain ⟨q1, q2, q3⟩ := q
            obtain ⟨_, _, h7, -⟩ := braced_inv h6
            exact .inr h7.opened
          · apply Classical.byContradiction
            intro hn
            cases h6.det ((bare_reader (S := C.S) (X := X)).2 i _ |>.2 fun h => hn (.inl h))
        have hne : i < j := by
          have := g1.le hX
          rcases Nat.lt_or_ge i j with h | h
          · exact h
          · have : i = j := by omega
            subst this
            rcases first with h | h
            · exact absurd h g2
            · exact absurd h hb
        have notq : ∀ c, c = 34 ∨ c = 39 → C.S[i]? ≠ some c := by
          intro c hc h
          rcases first with ⟨d, hd, -, h'⟩ | h'
          · rw [h] at hd; cases hd
            exact h' (.inr (.inr ⟨c, h, by omega⟩))
          · rw [h] at h'; cases h'; omega
        revert hk
        rw [List.append_nil, he]
        exact fun hk => value_bare hX (notq 34 (.inl rfl)) (notq 39 (.inr rfl)) hne g1 hend hk

/-- **Every value of the clause is matched** (attr.value.quoted, attr.value.unquoted, attr.value.slash,
    attr.value.expression): the text of `ValueAt` is an `AttributeValue`, and the construction gives this
    value for it. -/
theorem value_ok (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat} {v : AttrValue} (h : ValueAt C X i j v) :
    ∃ cs, (∀ Γ, MatchT grammar C.S X (.ref NT.AttributeValue) i Γ (some (j, Γ, [.node NT.AttributeValue i j cs]))) ∧
      ∀ hk, attrValue C (.node NT.AttributeValue i j cs) hk = v := by
  have nolit : ∀ {c}, C.S[i]? ≠ some c → ∀ {e : Expr} Γ, MatchT grammar C.S X (.seq (.lit [c] false) e) i Γ none :=
    fun h _ Γ => .seqFail (mt_lit_none Γ (litAt_head h))
  cases h with
  | slash h1 h2 hj =>
    subst hj
    refine ⟨[], fun Γ => ?_, fun hk => ?_⟩
    · have := mt_ref (n := NT.AttributeValue) (b := rule62) (by decide +kernel) (by decide +kernel)
        (.choiceOk (.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.and (mt_lit_some Γ (litAt_one.mpr h2)))))
      simpa using this
    · have h3 := value_slash (X := X) h1 h2 hk
      generalize attrValue C (.node NT.AttributeValue i (i + 1) []) hk = v at h3
      cases h3 with
      | slash => rfl
      | quoted _ h _ => rw [h1] at h; rcases quoteCp_eq (q := ‹Quote›) with h' | h' <;> rw [h'] at h <;> cases h
      | unquoted _ _ _ hc hend =>
        cases hc with
        | text h3 h4 _ _ => exact (h4 i (Nat.le_refl _) h3).elim fun _ h => absurd (.inr (.inl ⟨h1, h2⟩)) h.2.2
        | expression h _ => have := h.opened; rw [h1] at this; cases this
  | @quoted q t cs hq h1 h2 h3 hj =>
    subst hj
    obtain ⟨ts, hp⟩ := h2.pieces
    have hr := quotes_reader (S := C.S) (X := X) (quoteCp q)
    have ht : C.S[t]? ≠ some 123 := by rw [h3]; rcases quoteCp_eq (q := q) with h | h <;> simp [h]
    have hn : ¬ InQuotes C.S (quoteCp q) t := by rintro ⟨c, hc, h, -⟩; rw [h3] at hc; cases hc; exact h rfl
    have hm : ∀ Γ, MatchT grammar C.S X (.seq (.lit [quoteCp q] false)
        (.seq (.star (piece (.cls true [(quoteCp q, quoteCp q), (123, 123)]))) (.lit [quoteCp q] false))) i Γ
        (some (t + 1, Γ, ts)) := fun Γ => by
      simpa using MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h1)) (.seqOk (pieces_ok hr hp ht hn Γ) (mt_lit_some Γ (litAt_one.mpr h3)))
    refine ⟨ts, fun Γ => ?_, fun hk => ?_⟩
    · have hr : MatchT grammar C.S X rule62 i Γ (some (t + 1, Γ, ts)) := by
        have h47 : C.S[i]? ≠ some 47 := by rw [h1]; rcases quoteCp_eq (q := q) with h | h <;> simp [h]
        cases q with
        | unquoted => exact absurd rfl hq
        | double => exact .choiceNext (nolit h47 Γ) (.choiceOk (hm Γ))
        | single => exact .choiceNext (nolit h47 Γ) (.choiceNext (nolit (by rw [h1]; simp [quoteCp]) Γ) (.choiceOk (hm Γ)))
      simpa using mt_ref (n := NT.AttributeValue) (b := rule62) (by decide +kernel) (by decide +kernel) hr
    · rw [attrValue_eq, exprs_eq hp hk, at_quote hq h1]
      have hc := chunks_go hp (i + 1) (Nat.le_refl _) (fun k h1 h2 => by omega)
      rw [Chunks.unique hX hr.1 h2 hc]
      unfold quotedChunks
      split
      · rename_i hh
        simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hh
        have : chunksIn C true (i + 1) t [] = [] := by
          unfold chunksIn; simp only; unfold chunksIn.go; exact ite_eq_right (by omega)
        rw [hh.2, this]; rfl
      · rfl
  | @unquoted cs h1 h2 hlt h3 h4 =>
    obtain ⟨ts, hp⟩ := h3.pieces
    have hr := bare_reader (S := C.S) (X := X)
    have hn : ¬ Bare C.S j := fun ⟨_, _, _, h⟩ => h h4
    have hslash : ¬ (C.S[i]? = some 47 ∧ C.S[i + 1]? = some 62) := by
      intro hh
      cases h3 with
      | nil => omega
      | text g1 g2 _ _ => exact (g2 i (Nat.le_refl _) g1).elim fun _ h => h.2.2 (.inr (.inl hh))
      | expression g _ => have := g.opened; rw [hh.1] at this; cases this
    refine ⟨ts, fun Γ => ?_, fun hk => ?_⟩
    · have hs := pieces_ok hr hp (end_brace h4) hn Γ
      have h47 : MatchT grammar C.S X (.seq (.lit [47] false) (.and (.lit [62] false))) i Γ none := by
        by_cases h5 : C.S[i]? = some 47
        · have h6 : litAt C.S false [62] (i + 1) = false := litAt_head fun h => hslash ⟨h5, h⟩
          simpa using MatchT.seqOk (mt_lit_some (X := X) Γ (litAt_one.mpr h5)) (.and (mt_lit_none Γ h6))
        · exact nolit h5 Γ
      have plus : MatchT grammar C.S X (.plus (piece bareExpr)) i Γ (some (j, Γ, ts)) := by
        generalize he : Expr.star (piece bareExpr) = e at hs
        generalize hr' : some (j, Γ, ts) = r at hs
        cases hs with
        | starDone => cases hr'; omega
        | starStep h1 h2 => cases he; exact .plus (.seqOk h1 h2)
        | _ => cases he
      have := mt_ref (n := NT.AttributeValue) (b := rule62) (by decide +kernel) (by decide +kernel)
        (.choiceNext h47 (.choiceNext (nolit h1 Γ) (.choiceNext (nolit h2 Γ) (.seqOk plus (mt_not_brace Γ h4)))))
      simpa using this
    · have h5 := value_bare hX h1 h2 hlt hp h4 hk
      generalize attrValue C (.node NT.AttributeValue i j ts) hk = v at h5
      cases h5 with
      | slash g1 g2 _ => exact absurd ⟨g1, g2⟩ hslash
      | quoted _ h _ => rcases quoteCp_eq (q := ‹Quote›) with h' | h' <;> rw [h'] at h <;> first | exact absurd h h1 | exact absurd h h2
      | unquoted _ _ _ hc _ => rw [Chunks.unique hX hr.1 h3 hc]

/-- A position has at most one value (sec-attribute-values). -/
theorem ValueAt.unique (hX : ExtSound External.mayBeEmpty C.S X) {i j j' : Nat} {v v' : AttrValue} (h : ValueAt C X i j v)
    (h' : ValueAt C X i j' v') : j = j' ∧ v = v' := by
  obtain ⟨cs, h1, h2⟩ := value_ok hX h
  obtain ⟨cs', h3, h4⟩ := value_ok hX h'
  have := (h1 []).det (h3 [])
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, PNode.node.injEq, true_and, and_true] at this
  obtain ⟨rfl, -, rfl⟩ := this
  have hk : Ok (.node NT.AttributeValue i j cs) := completeL_mem (MatchT.complete reqs_sound (h1 []) rfl) _ (List.mem_singleton.mpr rfl)
  exact ⟨rfl, (h2 hk).symm.trans (h4 hk)⟩

theorem ValueAt.lt (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat} {v : AttrValue} (h : ValueAt C X i j v) : i < j := by
  cases h with
  | slash _ _ h => omega
  | quoted _ _ h _ hj => have := h.le hX; omega
  | unquoted _ _ h _ _ => exact h

end SvelteSyntax.Pkg02Markup04
