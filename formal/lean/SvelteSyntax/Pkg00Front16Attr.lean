/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: the positions of the attribute values of two
  source texts with the same skeleton (sec-attributes-syntax, notation.ws.in-tags,
  notation.tests.whitespace-insignificant).
-/
import SvelteSyntax.Pkg00Front16Pos
import SvelteSyntax.Pkg00Front16Map

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

/-- Two maps of positions that agree at corresponding positions (sec-white-space-syntax). -/
structure Agree (F₁ F₂ : List Tk) (m₁ m₂ : Pm) : Prop where
  st : ∀ p₁ p₂, SAt F₁ F₂ p₁ p₂ → m₁.st p₁ = m₂.st p₂
  en : ∀ p₁ p₂, EAt F₁ F₂ p₁ p₂ → m₁.en p₁ = m₂.en p₂

/-- The answers of the external nonterminals for an expression, a pattern or a declaration are not
    white space only (sec-external-nonterminals: each has a token). -/
def Visible (S : Array Nat) (X : Ext) : Prop :=
  ∀ x a b, x ≠ .program → x ≠ .snippetParameters → X x a = some b → ∃ c ∈ slice S a b, isWs c = false

/-- The statements of a program and their positions in it (sec-script-content): the syntax oracle
    gives for a text the same statements at the place where the text stands. -/
def TopAt (T : String → List TopLevelItem) (C : Ctx) : Prop :=
  ∀ a : Js, C.topLevel a = (T a.text).map (gTopLevel ⟨(a.span.start + ·), (a.span.start + ·), id⟩)

/-- The positions of the statements are in the program (sec-script-content). -/
def TopIn (T : String → List TopLevelItem) : Prop :=
  ∀ s, ∀ i ∈ T s, gTopLevel ⟨(min · s.length), (min · s.length), id⟩ i = i

/-- The inputs of two constructions that the theorems compare (sec-grammar-notation-abstract-syntax):
    those of package 00-front-03, and what is known about positions. `par₁`: after the type
    parameters of a snippet its match has the parameter list (sec-externalsnippetparameters). -/
structure In (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) (F₁ F₂ : List Tk) (m₁ m₂ : Pm) : Prop
    extends Inputs C₁ X₁ C₂ X₂ where
  agree : Agree F₁ F₂ m₁ m₂
  imp : ∀ p₁ p₂, EAt F₁ F₂ p₁ p₂ → Rst C₁.S C₂.S True p₁ p₂ → m₁.im p₁ = m₂.im p₂
  vis₁ : Visible C₁.S X₁
  vis₂ : Visible C₂.S X₂
  top : ∃ T, TopIn T ∧ TopAt T C₁ ∧ TopAt T C₂
  par₁ : ∀ a b, X₁ .snippetParameters a = some b → C₁.S[a]? = some 60 →
    C₁.skipWs (angleClose C₁.S a + 1) < b

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext} {F₁ F₂ : List Tk} {m₁ m₂ : Pm}

theorem Agree.span (A : Agree F₁ F₂ m₁ m₂) {a₁ a₂ b₁ b₂ : Nat} (hs : SAt F₁ F₂ a₁ a₂)
    (he : EAt F₁ F₂ b₁ b₂) : gSpan m₁ ⟨a₁, b₁⟩ = gSpan m₂ ⟨a₂, b₂⟩ := by
  simp only [gSpan, A.st _ _ hs, A.en _ _ he]

/-! ## The ends of corresponding trees -/

theorem hid_len {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {v : PNode}
    (d : DerT S X v) : (hid v).start + len (flatT v) = (hid v).stop := by
  have := der_le hX d
  rw [len_flatT hX d, hid_start, hid_stop]; omega

variable {p : Nat} {t₁ t₂ : PNode}

theorem K.s (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (hs : stT p t₁.label = true) :
    SAt F₁ F₂ t₁.start t₂.start := by
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, hi, hw, a₁, a₂, z₁, z₂, P, h1, h2, h3, h4, -⟩ := h
  exact ⟨a₁, a₂, _, _, P.f₁, P.f₂, P.a, P.l₁, P.l₂, h3 hs,
    (h3 hs).of_sh (by rw [sh_append, sh_append, P.m, P.z])⟩

theorem K.pv (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) (hs : pvT p t₁.label = true) :
    EAt F₁ F₂ t₁.start t₂.start := by
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, hi, hw, a₁, a₂, z₁, z₂, P, h1, h2, h3, h4, -⟩ := h
  exact ⟨a₁, a₂, _, _, P.f₁, P.f₂, P.a, P.l₁, P.l₂, h1 hs, (h1 hs).of_sh P.a⟩

theorem K.e (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hs : enT p t₁.label = true) : EAt F₁ F₂ t₁.stop t₂.stop := by
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, hi, hw, a₁, a₂, z₁, z₂, P, h1, h2, h3, h4, -⟩ := h
  have e : sh (a₁ ++ flatT v₁) = sh (a₂ ++ flatT v₂) := by rw [sh_append, sh_append, P.a, P.m]
  exact ⟨a₁ ++ flatT v₁, a₂ ++ flatT v₂, z₁, z₂, by rw [P.f₁]; simp, by rw [P.f₂]; simp, e,
    by rw [len_append, P.l₁, hid_len E.ext₁ d₁], by rw [len_append, P.l₂, hid_len E.ext₂ d₂],
    h2 hs, (h2 hs).of_sh e⟩

theorem K.nx (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hs : nxT p t₁.label = true) : SAt F₁ F₂ t₁.stop t₂.stop := by
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, hi, hw, a₁, a₂, z₁, z₂, P, h1, h2, h3, h4, -⟩ := h
  have e : sh (a₁ ++ flatT v₁) = sh (a₂ ++ flatT v₂) := by rw [sh_append, sh_append, P.a, P.m]
  exact ⟨a₁ ++ flatT v₁, a₂ ++ flatT v₂, z₁, z₂, by rw [P.f₁]; simp, by rw [P.f₂]; simp, e,
    by rw [len_append, P.l₁, hid_len E.ext₁ d₁], by rw [len_append, P.l₂, hid_len E.ext₂ d₂],
    h4 hs, (h4 hs).of_sh P.z⟩

/-- **The span of a child** (sec-grammar-notation-abstract-syntax). -/
theorem K.span (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    {ls : List Label} (hl : ls.contains t₁.label = true)
    (hs : ls.all (fun l => stT p l && enT p l) = true) :
    gSpan m₁ (spanOf t₁) = gSpan m₂ (spanOf t₂) := by
  have := List.all_eq_true.mp hs _ (List.contains_iff_mem.mp hl)
  rw [Bool.and_eq_true] at this
  exact E.agree.span (h.s this.1) (h.e E this.2)

/-- A table for the label that the construction asks for (sec-grammar-notation-abstract-syntax). -/
theorem K.tab {f : Label → Bool} {ls : List Label} (hl : ls.contains t₁.label = true)
    (hs : ls.all f = true) : f t₁.label = true :=
  List.all_eq_true.mp hs _ (List.contains_iff_mem.mp hl)

/-! ## Texts without runs -/

/-- A match without `_` and `__` is a sequence of code points (sec-white-space-syntax). -/
theorem solid_flat {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat}
    {Γ : Env} {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → solidE e = true → flatL i j ts = ch (j - i) := by
  induction h with
  | lit | cls | any | backref =>
    intro j Γ' ts hr _
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; rfl
  | ext =>
    intro j Γ' ts hr _
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h
    simp [flatL, flatT, PNode.start, PNode.stop, ch]
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr hs
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      have hw : ¬ (n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace) := by
        rintro (rfl | rfl) <;> exact absurd hs (by decide)
      show flatL i p.1 [.node n i p.1 p.2.2] = _
      simp only [flatL, flatT, ite_eq_right hw, PNode.start, PNode.stop, Nat.sub_self, ch,
        List.replicate_zero, List.nil_append, List.append_nil]
      exact ih rfl (solid_rule hb hs)
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr hs
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl hs
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr hs
    simp only [solidE, Bool.and_eq_true] at hs
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      have := t1.le
      have := t2.le
      rw [flatL_append t1 t2, ih₁ rfl hs.1, ih₂ rfl hs.2, ch_add]
      congr 1; omega
  | choiceOk _ ih =>
    intro j Γ' ts hr hs; simp only [solidE, Bool.and_eq_true] at hs; exact ih hr hs.1
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr hs; simp only [solidE, Bool.and_eq_true] at hs; exact ih₂ hr hs.2
  | optOk _ ih => exact ih
  | optNone => intro _ _ _ hr _; cases hr; simp [flatL]
  | starDone => intro _ _ _ hr _; cases hr; simp [flatL]
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr hs
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      have := t1.le
      have := t2.le
      rw [flatL_append t1 t2, ih₁ rfl hs, ih₂ rfl hs, ch_add]
      congr 1; omega
  | plus _ ih =>
    intro j Γ' ts hr hs
    exact ih hr (by simp only [solidE, Bool.and_eq_true] at hs ⊢; exact ⟨hs, hs⟩)
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr _
    cases r with
    | none => cases hr
    | some p => cases hr; simp [flatL]
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr _
    cases r with
    | none => cases hr; simp [flatL]
    | some p => cases hr

theorem solid_tree {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {v : PNode}
    (d : DerT S X v) (hs : solidLabel v.label = true) : flatT v = ch (v.stop - v.start) := by
  cases v with
  | ext => rfl
  | node n i j cs =>
    obtain ⟨⟨-, -, b, Γ, Δ, hb, hm⟩, -⟩ := d
    have hs : solidNts.contains n = true := hs
    have hw : ¬ (n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace) := by
      rintro (rfl | rfl) <;> exact absurd hs (by decide)
    simp only [flatT, ite_eq_right hw]
    exact solid_flat hX hm rfl (solid_rule hb hs)

/-- Positions in a tree without runs (sec-white-space-syntax): before a code point. -/
theorem K.char_s (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hs : solidLabel t₁.label = true) {k : Nat}
    (hk : t₁.start + k < t₁.stop ∨ t₁.start + k = t₁.stop ∧ nxT p t₁.label = true) :
    SAt F₁ F₂ (t₁.start + k) (t₂.start + k) := by
  have hT := h.h.text E.toInputs (fun n hn => by rw [hn] at hs; exact hs)
  have hl := len_eq hT.text hT.in₁ hT.in₂
  have := hT.le₁
  have := hT.le₂
  have hlab := h.h.label_eq
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, hi, hw, a₁, a₂, z₁, z₂, P, h1, h2, h3, h4, -⟩ := h
  rw [hid_label] at hs
  have s₂ : solidLabel v₂.label = true := by rw [hid_label, hid_label] at hlab; rw [← hlab]; exact hs
  have f₁ := solid_tree E.ext₁ d₁ hs
  have f₂ := solid_tree E.ext₂ d₂ s₂
  rw [← hid_start v₁, ← hid_stop v₁] at f₁
  rw [← hid_start v₂, ← hid_stop v₂, ← hl] at f₂
  have g := sat_ch (m := (hid v₁).stop - (hid v₁).start) (k := k) P.a P.z
    (hk.imp (by omega) (fun h => ⟨by omega, h4 h.2⟩))
  rw [P.l₁, P.l₂] at g
  rw [P.f₁, P.f₂, f₁, f₂]; exact g

/-- Positions in a tree without runs (sec-white-space-syntax): after a code point. -/
theorem K.char_e (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hs : solidLabel t₁.label = true) {k : Nat} (hle : t₁.start + k ≤ t₁.stop)
    (hk : 0 < k ∨ pvT p t₁.label = true) : EAt F₁ F₂ (t₁.start + k) (t₂.start + k) := by
  have hT := h.h.text E.toInputs (fun n hn => by rw [hn] at hs; exact hs)
  have hl := len_eq hT.text hT.in₁ hT.in₂
  have := hT.le₁
  have := hT.le₂
  have hlab := h.h.label_eq
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, hi, hw, a₁, a₂, z₁, z₂, P, h1, h2, h3, h4, -⟩ := h
  rw [hid_label] at hs
  have s₂ : solidLabel v₂.label = true := by rw [hid_label, hid_label] at hlab; rw [← hlab]; exact hs
  have f₁ := solid_tree E.ext₁ d₁ hs
  have f₂ := solid_tree E.ext₂ d₂ s₂
  rw [← hid_start v₁, ← hid_stop v₁] at f₁
  rw [← hid_start v₂, ← hid_stop v₂, ← hl] at f₂
  have g := eat_ch (z₁ := z₁) (z₂ := z₂) (m := (hid v₁).stop - (hid v₁).start) (k := k) P.a (by omega)
    (hk.imp id h1)
  rw [P.l₁, P.l₂] at g
  rw [P.f₁, P.f₂, f₁, f₂]; exact g

/-! ## Fragments of code -/

/-- The length of the white space at the start of a text (sec-white-space). -/
def lead (l : List Nat) : Nat := (l.takeWhile isWs).length

/-- **The span of a fragment depends on the start and the text of its leaf only**
    (sec-grammar-notation-abstract-syntax). -/
theorem jsOf_span (C : Ctx) {k : JsKind} (hk : k ≠ .program) (t : PNode) (h1 : t.start ≤ t.stop)
    (h2 : t.stop ≤ C.S.size) (hv : ∃ c ∈ slice C.S t.start t.stop, isWs c = false) :
    ∃ q : Nat, q = lead (slice C.S t.start t.stop).reverse ∧
      (C.jsOf k t).span = ⟨t.start + lead (slice C.S t.start t.stop), t.stop - q⟩ ∧
      lead (slice C.S t.start t.stop) + q < t.stop - t.start := by
  have hl := slice_length C.S (i := t.start) h2
  generalize hL : slice C.S t.start t.stop = L at hv hl
  have e1 : min (C.skipWs t.start) t.stop = t.start + lead L := by
    show min (t.start + ((slice C.S t.start C.S.size).takeWhile isWs).length) t.stop = _
    rw [slice_append C.S h1 h2, List.takeWhile_append, hL]
    have hle := (List.takeWhile_prefix isWs (l := L)).length_le
    unfold lead
    split
    · rename_i h3; rw [List.length_append, h3, hl]; omega
    · omega
  -- the text is white space, a part with a code point that is not, and white space
  have hsplit : ∃ c M, L = L.takeWhile isWs ++ c :: M ∧ isWs c = false ∧ L.dropWhile isWs = c :: M := by
    have h3 := List.takeWhile_append_dropWhile (p := isWs) (l := L)
    cases hd : L.dropWhile isWs with
    | nil =>
      exfalso
      obtain ⟨c, hc, hw⟩ := hv
      rw [hd, List.append_nil] at h3
      rw [← h3] at hc
      have := List.all_eq_true.mp (List.all_takeWhile (p := isWs) (l := L)) c hc
      rw [hw] at this; cases this
    | cons c M =>
      refine ⟨c, M, by rw [← hd, h3], ?_, rfl⟩
      have := List.head?_dropWhile_not isWs L
      rw [hd] at this; simpa using this
  obtain ⟨c, M, hM, hc, hd⟩ := hsplit
  have e2 : slice C.S (t.start + lead L) t.stop = c :: M := by
    have := slice_part C.S (i := t.start) (j := t.stop) (a := lead L) (b := t.stop - t.start) (by omega)
    rw [show t.start + (t.stop - t.start) = t.stop by omega, hL, List.take_of_length_le (by omega)] at this
    rw [this]
    unfold lead
    rw [drop_takeWhile, hd]
  have e3 : lead (slice C.S (t.start + lead L) t.stop).reverse = lead L.reverse := by
    rw [e2]; conv => rhs; rw [hM]
    unfold lead
    rw [List.reverse_append, List.takeWhile_append]
    split
    · rename_i h3
      exfalso
      have h4 := (List.takeWhile_prefix (p := isWs) (l := (c :: M).reverse)).eq_of_length h3
      have := List.all_eq_true.mp (List.all_takeWhile (p := isWs) (l := (c :: M).reverse)) c
        (by rw [h4]; simp)
      rw [hc] at this; cases this
    · rfl
  have hlt : lead L.reverse ≤ M.length := by
    rw [← e3, e2]
    unfold lead
    rcases Nat.lt_or_ge M.length ((c :: M).reverse.takeWhile isWs).length with h | h
    · exfalso
      have h5 := (List.takeWhile_prefix (p := isWs) (l := (c :: M).reverse))
      have h4 := h5.eq_of_length (by have := h5.length_le; simp only [List.length_reverse, List.length_cons] at this ⊢; omega)
      have := List.all_eq_true.mp (List.all_takeWhile (p := isWs) (l := (c :: M).reverse)) c
        (by rw [h4]; simp)
      rw [hc] at this; cases this
    · exact h
  have hlen : L.length = lead L + (M.length + 1) := by
    have := congrArg List.length hM; simpa [lead] using this
  refine ⟨_, rfl, ?_, by omega⟩
  have key : (C.js k (min (C.skipWs t.start) t.stop) (C.trimWsEnd (min (C.skipWs t.start) t.stop) t.stop)).span
      = ⟨t.start + lead L, t.stop - lead L.reverse⟩ := by
    rw [e1]
    show (⟨t.start + lead L, t.stop - lead (slice C.S (t.start + lead L) t.stop).reverse⟩ : Span) = _
    rw [e3]
  cases k <;> first | exact absurd rfl hk | exact key

/-- **A fragment of code with its position** (sec-external-nonterminals): corresponding matches of an
    external nonterminal give the same fragment at corresponding positions. -/
theorem K.js (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂) {k : JsKind}
    (hk : k ≠ .program) {ls : List Label} (hl : ls.contains t₁.label = true)
    (hs : ls.all solidLabel = true := by decide)
    (hv : (∃ c ∈ slice C₁.S t₁.start t₁.stop, isWs c = false)) :
    gJs m₁ (C₁.jsOf k t₁) = gJs m₂ (C₂.jsOf k t₂) := by
  have hT := h.h.text_of E.toInputs hl hs
  have hs := K.tab hl hs
  have he := hT.js k
  have hlen := len_eq hT.text hT.in₁ hT.in₂
  obtain ⟨q₁, r₁, s₁, l₁⟩ := jsOf_span C₁ hk t₁ hT.le₁ hT.in₁ hv
  obtain ⟨q₂, r₂, s₂, l₂⟩ := jsOf_span C₂ hk t₂ hT.le₂ hT.in₂ (by rw [← hT.text]; exact hv)
  rw [← hT.text] at r₂ s₂ l₂
  rw [← r₁] at r₂
  subst r₂
  simp only [eJs, Js.mk.injEq, true_and] at he
  simp only [gJs, he, s₁, s₂]
  have a1 := h.char_s E hs (k := lead (slice C₁.S t₁.start t₁.stop)) (.inl (by omega))
  have a2 := h.char_e E hs (k := t₁.stop - t₁.start - q₂) (by omega) (.inl (by omega))
  rw [show t₁.start + (t₁.stop - t₁.start - q₂) = t₁.stop - q₂ by omega,
    show t₂.start + (t₁.stop - t₁.start - q₂) = t₂.stop - q₂ by omega] at a2
  rw [E.agree.span a1 a2]

/-- An identifier (sec-identifier-syntax) with its position. -/
theorem K.ident (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    {ls : List Label} (hl : ls.contains t₁.label = true)
    (hs : ls.all solidLabel = true := by decide)
    (hs' : ls.all (fun l => stT p l && enT p l) = true := by decide +kernel) :
    gIdent m₁ (C₁.identOf t₁) = gIdent m₂ (C₂.identOf t₂) := by
  simp only [gIdent, Ctx.identOf, (h.h.text_of E.toInputs hl hs).textOf, h.span E hl hs']

end

end SvelteSyntax.Pkg00Front16
