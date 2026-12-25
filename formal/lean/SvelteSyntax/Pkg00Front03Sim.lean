/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: Match on two source texts that differ in
  white space (notation.ws.in-tags). `sim`: at corresponding positions of the two texts of a
  `Swap`, every expression of the grammar fails in both or matches corresponding ranges.
-/
import SvelteSyntax.Pkg00Front03Swap

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Behave

/-- The class says what Match does at white space, and the results in two texts correspond
    (sec-match). -/
def Behave.full (b : Behave) : Bool := b != one && b != bad

/-- The nonterminals that treat white space in their own way (sec-attributes-syntax,
    sec-style-sheet-syntax-identifiers): a comment of a start tag, which ends at a line feed, and
    the escapes of style sheets, which consume the code point after `\`. -/
def isSpecial (n : Nat) : Bool :=
  n == NT.StartTagComment || n == NT.CssValueEscape || n == NT.CssIdentifierEscape

/-- Whether `e` tells no white space code point from another where no replaced run stands
    (sec-match, sec-white-space): its literals contain no white space, a part that may meet a
    replaced run handles it, and it uses nonterminals only if `sp`. -/
def ready (sp css : Bool) : Expr → Bool
  | .lit cs _ => cs.all fun c => !(wsList false).contains c
  | .cls _ _ | .any | .ext _ | .backref _ => true
  | .ref n => sp && (css || !isCss n)
  | .capture _ e => sp && decide (e = .ref NT.ElementName)
  | .seq a b =>
    if a = .lit styleOpen false then ready sp true b && (behave true b).full
    else ready sp css a && ready sp css b && (keepsRun a || (behave css b).full)
  | .choice a b => ready sp css a && ready sp css b
  | .opt a | .and a | .not a => ready sp css a
  | .star a => ready sp css a && behave css a != bad && behave css a != eps
  | .plus a => ready sp css a && behave css a != bad && behave css a != eps &&
      decide (a ≠ .lit styleOpen false)

/-- **Every production of the grammar is `ready`**, except those of `isSpecial`
    (notation.ws.in-tags); evaluated by the kernel. -/
theorem ready_table : ((List.range grammar.rules.size).all fun n =>
    n < 2 || isSpecial n || ready true (isCss n) (grammar.rules[n]?.getD .any)) = true := by
  decide +kernel

/-- `ready_table` for one production (sec-grammar-notation-productions). -/
theorem ready_rule {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) (hn : ¬ n < 2)
    (hs : isSpecial n = false) : ready true (isCss n) b = true := by
  have h := ready_table
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have := (h n (lt_of_getElem? hb))
  simpa [hb, hn, hs] using this

/-- **Where a match ends** (sec-white-space-syntax): an expression that ends with `_` or `__` ends
    where no white space stands. -/
theorem ends_match {S : Array Nat} {X : Ext} {V : Nat → Prop} (hV : ∀ i, V i → WsAt S i)
    {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env)} (h : Match grammar S X e i Γ r) :
    ∀ {j Γ'}, r = some (j, Γ') →
      (endsRun e = true → ¬ V j) ∧ (keepsRun e = true → ¬ V i → ¬ V j) := by
  induction h with
  | lit | cls | any | ext | backref => intro j Γ' _; simp [endsRun, keepsRun]
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' hr
    have key : endsRun (.ref n) = true → ¬ V j := by
      intro he
      simp only [endsRun, Bool.or_eq_true, beq_iff_eq] at he
      have h0 : Match grammar S X (.ref n) i Γ (some (j, Γ')) := hr ▸ .ref hb hm
      rcases he with he | rfl
      · exact fun hv => (run_of_match he h0).2.2 (hV _ hv)
      · cases r with
        | none => cases hr
        | some p =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
          have : grammar.rules[NT.CssSeparator]? = some rule133 := by decide +kernel
          rw [this] at hb
          cases hb
          exact hr.1 ▸ (ih (j := p.1) (Γ' := p.2) rfl).1 (by decide)
    exact ⟨key, fun hk _ => key hk⟩
  | capture => intro j Γ' _; simp [endsRun, keepsRun]
  | seqFail => intro j Γ' hr; cases hr
  | seqOk _ _ ih₁ ih₂ =>
    intro j Γ' hr
    have h1 := ih₁ rfl
    have h2 := ih₂ hr
    simp only [endsRun, keepsRun, Bool.or_eq_true, Bool.and_eq_true]
    exact ⟨fun h => h.elim h2.1 (fun h => h2.2 h.2 (h1.1 h.1)),
      fun h hv => h.elim h2.1 (fun h => h2.2 h.2 (h1.2 h.1 hv))⟩
  | choiceOk | choiceNext | optOk | optNone => intro j Γ' _; simp [endsRun, keepsRun]
  | starDone => intro j Γ' hr; cases hr; simp [endsRun]
  | starStep _ _ ih₁ ih₂ =>
    intro j Γ' hr
    refine ⟨by simp [endsRun], fun hk hv => (ih₂ hr).2 hk ((ih₁ rfl).1 hk)⟩
  | plus => intro j Γ' _; simp [endsRun, keepsRun]
  | @and e i Γ r _ _ =>
    intro j Γ' hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact ⟨by simp [endsRun], fun _ h => h⟩
  | @not e i Γ r _ _ =>
    intro j Γ' hr
    cases r with
    | none => simp at hr; obtain ⟨rfl, _⟩ := hr; exact ⟨by simp [endsRun], fun _ h => h⟩
    | some p => simp at hr

/-- The captured texts have no white space (sec-grammar-notation-captures: the only capture is the
    name of an element, sec-elements-syntax). -/
def EnvOk (Γ : Env) : Prop := ∀ p ∈ Γ, ∀ c ∈ p.2, ¬ WhiteSpace c

/-- The results of Match in the two texts correspond (sec-match): both fail, or both match
    corresponding ranges, with the same environment. `mid` are the pieces matched. -/
def Rel (pre post : List Seg) : Option (Nat × Env) → Option (Nat × Env) → Prop
  | none, none => True
  | some (j₁, Γ₁), some (j₂, Γ₂) => Γ₁ = Γ₂ ∧ EnvOk Γ₁ ∧ ∃ mid post', post = mid ++ post' ∧
      j₁ = (left (pre ++ mid)).length ∧ j₂ = (right (pre ++ mid)).length
  | _, _ => False

/-- `ready` and `lowerAscii`: no code point of the literal is white space (sec-match step 1). -/
theorem not_ws_of_list {c : Nat} (h : (wsList false).contains c = false) : ¬ WhiteSpace c := by
  intro hw
  have := mem_wsList (css := false) ⟨hw, by simp⟩
  simp [this] at h

/-- Lower case does not change what is white space (sec-grammar-notation-expressions). -/
theorem lower_ws {c d : Nat} (hc : ¬ WhiteSpace c) (hd : WhiteSpace d) :
    lowerAscii d ≠ lowerAscii c := by
  have h1 : lowerAscii d = d := by
    have : ∀ y ∈ wsList false, lowerAscii y = y := by decide
    exact this d (mem_wsList ⟨hd, by simp⟩)
  rw [h1]
  intro h
  unfold lowerAscii at h
  split at h
  · have : ∀ y ∈ wsList false, y < 97 ∨ 122 < y := by decide
    have := this d (mem_wsList ⟨hd, by simp⟩)
    omega
  · exact hc (h ▸ hd)

section
variable {segs : List Seg} {X₁ X₂ : Ext}

/-- A literal without white space (sec-match step 1) matches in both texts or in neither, and what
    it matches is the same. -/
theorem lit_sim (hs : Swap segs) (ci : Bool) : ∀ (cps : List Nat), (∀ c ∈ cps, ¬ WhiteSpace c) →
    ∀ (pre post : List Seg), segs = pre ++ post →
    (litAt (srcL segs) ci cps (left pre).length = false ∧
      litAt (srcR segs) ci cps (right pre).length = false) ∨
    (litAt (srcL segs) ci cps (left pre).length = true ∧
      litAt (srcR segs) ci cps (right pre).length = true ∧
      ∃ ds post', post = ds.map .c ++ post' ∧ ds.length = cps.length ∧
        (ci = false → ds = cps)) := by
  intro cps
  induction cps with
  | nil => intro _ pre post _; exact .inr ⟨rfl, rfl, [], post, rfl, rfl, fun _ => rfl⟩
  | cons c cs ih =>
    intro hc pre post h
    have hc0 := hc c (List.mem_cons_self ..)
    cases post with
    | nil =>
      refine .inl ⟨?_, ?_⟩
      · unfold litAt; rw [getL0 h]; simp [left_nil]
      · unfold litAt; rw [getR0 h]; simp [right_nil]
    | cons s post =>
      cases s with
      | c n =>
        have e1 : (srcL segs)[(left pre).length]? = some n := by
          rw [getL0 h, left_cons]; rfl
        have e2 : (srcR segs)[(right pre).length]? = some n := by
          rw [getR0 h, right_cons]; rfl
        have l1 : (left (pre ++ [.c n])).length = (left pre).length + 1 := by
          simp [left_append, left_cons, left_nil, Seg.l]
        have l2 : (right (pre ++ [.c n])).length = (right pre).length + 1 := by
          simp [right_append, right_cons, right_nil, Seg.r]
        have := ih (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) (pre ++ [.c n]) post
          (by simp [h])
        rw [l1, l2] at this
        unfold litAt
        rw [e1, e2]
        dsimp only
        by_cases hq : (if ci then lowerAscii n == lowerAscii c else n == c) = true
        · rw [hq]
          simp only [Bool.true_and]
          rcases this with this | ⟨h1, h2, ds, post', hp, hl, he⟩
          · exact .inl this
          · refine .inr ⟨h1, h2, n :: ds, post', by simp [hp], by simp [hl], fun hci => ?_⟩
            subst hci
            simp at hq
            rw [he rfl, hq]
        · rw [Bool.not_eq_true] at hq
          rw [hq]
          exact .inl ⟨rfl, rfl⟩
      | w a b =>
        obtain ⟨ha, hb, hwa, hwb⟩ := hs.run _ _ _ _ h
        have e1 := hs.getA h (List.length_pos_iff.mpr ha)
        have e2 := hs.getB h (List.length_pos_iff.mpr hb)
        have key : ∀ d, WhiteSpace d →
            (if ci then lowerAscii d == lowerAscii c else d == c) = false := by
          intro d hd
          cases ci with
          | true => simpa using lower_ws hc0 hd
          | false => simp; rintro rfl; exact hc0 hd
        refine .inl ⟨?_, ?_⟩
        · unfold litAt
          rw [Nat.add_zero] at e1
          rw [e1]
          simp [key _ (hwa _ (List.getElem_mem _))]
        · unfold litAt
          rw [Nat.add_zero] at e2
          rw [e2]
          simp [key _ (hwb _ (List.getElem_mem _))]

/-- `lit_sim` for a step of Match (sec-match step 1). -/
theorem litStep_sim (hs : Swap segs) (ci : Bool) {cps : List Nat} (hc : ∀ c ∈ cps, ¬ WhiteSpace c)
    {pre post : List Seg} (h : segs = pre ++ post) {Γ : Env} (hΓ : EnvOk Γ) :
    Rel pre post ((litStep (srcL segs) cps ci (left pre).length).map (·, Γ))
      ((litStep (srcR segs) cps ci (right pre).length).map (·, Γ)) := by
  rcases lit_sim hs ci cps hc pre post h with ⟨h1, h2⟩ | ⟨h1, h2, ds, post', hp, hl, _⟩
  · simp [litStep, h1, h2, Rel]
  · simp only [litStep, h1, h2, ite_true, Option.map_some, Rel]
    refine ⟨trivial, hΓ, ds.map .c, post', hp, ?_, ?_⟩
    · simp [left_append, left_chars, hl]
    · simp [right_append, right_chars, hl]

/-- One code point that is the same in both texts (sec-match step 2). -/
theorem step_sim {pre post : List Seg} {n : Nat} (_h : segs = pre ++ .c n :: post) {Γ : Env}
    (hΓ : EnvOk Γ) : Rel pre (.c n :: post) (some ((left pre).length + 1, Γ))
      (some ((right pre).length + 1, Γ)) :=
  ⟨rfl, hΓ, [.c n], post, rfl, by simp [left_append, left_cons, left_nil, Seg.l],
    by simp [right_append, right_cons, right_nil, Seg.r]⟩

/-- A repetition goes through a run of which every code point is one match (sec-match step 10). -/
theorem star_through {S : Array Nat} {X : Ext} {e : Expr} {Γ : Env} {r : Option (Nat × Env)} :
    ∀ {n i : Nat}, (∀ k, k < n → Match grammar S X e (i + k) Γ (some (i + k + 1, Γ))) →
      Match grammar S X (.star e) (i + n) Γ r → Match grammar S X (.star e) i Γ r
  | 0, _, _, h => by simpa using h
  | n + 1, i, h, hr => by
    refine .starStep (by simpa using h 0 (by omega)) (star_through (n := n) (fun k hk => ?_) ?_)
    · have := h (k + 1) (by omega)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this
    · rwa [show i + 1 + n = i + (n + 1) by omega]

/-- The class of a part from the class of the whole (sec-match steps 7 to 13). -/
theorem Behave.full_of_ne {b : Behave} (h1 : b ≠ one) (h2 : b ≠ bad) : b.full = true := by
  cases b <;> simp_all [Behave.full]

/-- The class of a part from the class of the whole (sec-match step 7). -/
theorem full_seqL {css : Bool} {a b : Expr} (h : (behave css (.seq a b)).full = true)
    (h1 : behave css a ≠ one) : (behave css a).full = true := by
  refine Behave.full_of_ne h1 fun h2 => ?_
  simp [behave, h2, Behave.full] at h

/-- The class of a part from the class of the whole (sec-match step 8). -/
theorem full_choiceL {css : Bool} {a b : Expr} (h : (behave css (.choice a b)).full = true) :
    (behave css a).full = true := by
  refine Behave.full_of_ne (fun h2 => ?_) (fun h2 => ?_) <;>
    simp [behave, h2, Behave.full] at h

/-- The class of a part from the class of the whole (sec-match step 9). -/
theorem full_opt {css : Bool} {e : Expr} (h : (behave css (.opt e)).full = true) :
    (behave css e).full = true := by
  refine Behave.full_of_ne (fun h2 => ?_) (fun h2 => ?_) <;>
    simp [behave, h2, Behave.full] at h

/-- The class of a part from the class of the whole (sec-match step 12). -/
theorem full_and {css : Bool} {e : Expr} (h : (behave css (.and e)).full = true)
    (h1 : behave css e ≠ one) : (behave css e).full = true := by
  refine Behave.full_of_ne h1 fun h2 => ?_
  simp [behave, h2, Behave.full] at h

/-- The class of a part from the class of the whole (sec-match step 13). -/
theorem full_not {css : Bool} {e : Expr} (h : (behave css (.not e)).full = true)
    (h1 : behave css e ≠ one) : (behave css e).full = true := by
  refine Behave.full_of_ne h1 fun h2 => ?_
  simp [behave, h2, Behave.full] at h

/-- The class of a repetition (sec-match step 10). -/
theorem full_star {css : Bool} {e : Expr} (h : behave css e ≠ bad) (h' : behave css e ≠ eps) :
    (behave css (.star e)).full = true := by
  cases hB : behave css e <;> simp_all [behave, Behave.full]

/-- The class of `e e*` is the class of `e+` where it is known (sec-match step 11). -/
theorem behave_plus {css : Bool} {e : Expr} (h : behave css e ≠ bad) (h' : behave css e ≠ eps) :
    (behave css (.seq e (.star e))).full = true := by
  cases hB : behave css e <;> simp_all [behave, Behave.full]

/-- `e e*` is ready when `e+` is (sec-match step 11). -/
theorem ready_plus {sp css : Bool} {e : Expr} (h : ready sp css (.plus e) = true) :
    ready sp css (.seq e (.star e)) = true := by
  simp only [ready, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hne⟩ := h
  simp only [ready, hne, h1, ite_false, Bool.true_and, Bool.and_eq_true,
    bne_iff_ne, ne_eq, h2, h3, not_false_eq_true, and_self, Bool.or_eq_true, true_and]
  right
  cases hB : behave css e <;> simp_all [behave, Behave.full]

/-- `ElementName` matches no white space (sec-elements-syntax), so its match is the same text in
    both texts. -/
theorem elementName_noWs {S : Array Nat} {X : Ext} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match grammar S X (.ref NT.ElementName) i Γ r) :
    ∀ {j Γ'}, r = some (j, Γ') → ∀ k, i ≤ k → k < j → ¬ WsAt S k := by
  have key : ∀ {neg rs}, clsBehave false neg rs = fail → ∀ {i : Nat} {Γ : Env}
      {r : Option (Nat × Env)}, Match grammar S X (.star (.cls neg rs)) i Γ r →
      ∀ {j Γ'}, r = some (j, Γ') → ∀ k, i ≤ k → k < j → ¬ WsAt S k := by
    intro neg rs hf i Γ r h
    generalize he : Expr.star (.cls neg rs) = e at h
    induction h with
    | starDone => intro j Γ' hr k h1 h2; cases hr; omega
    | starStep h1 h2 _ ih2 =>
      cases he
      intro j Γ' hr k hk1 hk2
      generalize ho : some (_, _) = o at h1
      cases h1 with
      | @cls _ _ i' Γ₀ =>
        have h1' := ho.symm
        have h3 := map_pair_some h1'
        obtain ⟨rfl, hsz⟩ := clsStep_eq h3.1
        rcases Nat.lt_or_eq_of_le hk1 with hlt | rfl
        · exact ih2 rfl hr k hlt hk2
        · rintro ⟨c, hc, hw⟩
          have := h3.1
          simp only [clsBehave] at hf
          split at hf
          · rename_i hall
            simp only [List.all_eq_true, beq_iff_eq] at hall
            have := hall c (mem_wsList ⟨hw, by simp⟩)
            simp [clsStep, hc, this] at h3
          · split at hf <;> cases hf
    | _ => cases he
  have hrule : grammar.rules[NT.ElementName]? = some rule22 := by decide +kernel
  generalize he : Expr.ref NT.ElementName = e at h
  cases h with
  | @ref n b _ _ r' hb hm =>
    cases he
    rw [hrule] at hb
    cases hb
    intro j Γ' hr k h1 h2
    cases r' with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      cases hm with
      | plus hm =>
        generalize ho : some p = o at hm
        cases hm with
        | seqFail => cases ho
        | @seqOk _ _ _ _ _ _ _ h3 h4 =>
          exact key (by decide +kernel) (.starStep h3 h4) ho.symm k h1 h2
  | _ => cases he

/-- Pieces of which no code point in the first text is white space are the same in both texts
    (sec-white-space). -/
theorem plain_of_noWs (hs : Swap segs) : ∀ (mid pre post : List Seg), segs = pre ++ (mid ++ post) →
    (∀ k, (left pre).length ≤ k → k < (left (pre ++ mid)).length → ¬ WsAt (srcL segs) k) →
    ∃ ds : List Nat, mid = ds.map .c := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _; exact ⟨[], rfl⟩
  | cons s mid ih =>
    intro pre post h hk
    have e : pre ++ s :: mid = pre ++ [s] ++ mid := by simp
    obtain ⟨ds, rfl⟩ := ih (pre ++ [s]) post (by simp [h]) (fun k h1 h2 => by
      refine hk k ?_ (by rw [e]; exact h2)
      simp only [left_append, List.length_append] at h1
      omega)
    cases s with
    | c n => exact ⟨n :: ds, rfl⟩
    | w a b =>
      have hv := hs.varAt_ws ⟨pre, a, b, _, by simpa using h, rfl⟩
      have ha := (hs.run pre a b _ (by simpa using h)).1
      refine absurd hv (hk _ (Nat.le_refl _) ?_)
      simp only [left_append, left_cons, List.length_append, Seg.l]
      have := List.length_pos_iff.mpr ha
      omega

/-- The matched text, when it is the same in both texts (sec-grammar-notation-semantics). -/
theorem slice_plain {pre post : List Seg} {ds : List Nat} (h : segs = pre ++ (ds.map .c ++ post)) :
    slice (srcL segs) (left pre).length (left (pre ++ ds.map .c)).length = ds ∧
    slice (srcR segs) (right pre).length (right (pre ++ ds.map .c)).length = ds := by
  subst h
  constructor
  · simp [slice, srcL, left_append, left_chars, List.extract_eq_take_drop]
  · simp [slice, srcR, right_append, right_chars, List.extract_eq_take_drop]

/-- What `sim` states for one expression and one position of the first text (sec-match). -/
def SimAt (segs : List Seg) (X₂ : Ext) (css : Bool) (e : Expr) (i : Nat) (Γ : Env)
    (r₁ : Option (Nat × Env)) : Prop :=
  ∀ pre post, segs = pre ++ post → i = (left pre).length → EnvOk Γ →
    (css = true → StyleBefore pre) →
    ∃ r₂, Match grammar (srcR segs) X₂ e (right pre).length Γ r₂ ∧ Rel pre post r₁ r₂

/-- Corresponding results after more pieces (sec-match step 7). -/
theorem Rel.mono {pre mid post : List Seg} {r₁ r₂ : Option (Nat × Env)}
    (h : Rel (pre ++ mid) post r₁ r₂) : Rel pre (mid ++ post) r₁ r₂ := by
  cases r₁ with
  | none => cases r₂ with
    | none => trivial
    | some p => exact h
  | some p => cases r₂ with
    | none => exact h
    | some q =>
      obtain ⟨h1, h2, mid', post', rfl, h3, h4⟩ := h
      exact ⟨h1, h2, mid ++ mid', post', by simp, by simpa using h3, by simpa using h4⟩

/-- Failure corresponds to failure (sec-match). -/
theorem Rel.none {pre post : List Seg} {r₂ : Option (Nat × Env)} (h : Rel pre post none r₂) :
    r₂ = none := by
  cases r₂ with
  | none => rfl
  | some _ => cases h

/-- A match corresponds to a match (sec-match). -/
theorem Rel.some {pre post : List Seg} {p : Nat × Env} {r₂ : Option (Nat × Env)}
    (h : Rel pre post (some p) r₂) : ∃ j₂ mid post', r₂ = some (j₂, p.2) ∧ post = mid ++ post' ∧
      p.1 = (left (pre ++ mid)).length ∧ j₂ = (right (pre ++ mid)).length ∧ EnvOk p.2 := by
  cases r₂ with
  | none => cases h
  | some q =>
    obtain ⟨h1, h2, mid, post', h3, h4, h5⟩ := h
    exact ⟨q.1, mid, post', by rw [h1], h3, h4, h5, h2⟩

/-- `StyleBefore` holds from `<style` on (sec-style-element). -/
theorem StyleBefore.mono {pre : List Seg} (h : StyleBefore pre) (mid : List Seg) :
    StyleBefore (pre ++ mid) := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p, q ++ mid, by simp⟩

/-- A replaced run after `<style` is of the restricted white space (`Swap.style`). -/
theorem Swap.wsIn (hs : Swap segs) {css : Bool} {pre post : List Seg} {a b : List Nat}
    (h : segs = pre ++ .w a b :: post) (hst : css = true → StyleBefore pre) :
    (∀ c ∈ a, WsIn css c) ∧ (∀ c ∈ b, WsIn css c) := by
  obtain ⟨-, -, ha, hb⟩ := hs.run _ _ _ _ h
  exact ⟨fun c hc => ⟨ha c hc, fun hcss => (hs.style _ _ _ _ h (hst hcss)).1 c hc⟩,
    fun c hc => ⟨hb c hc, fun hcss => (hs.style _ _ _ _ h (hst hcss)).2.1 c hc⟩⟩

/-- The white space of a replaced run in the first text (sec-white-space). -/
theorem Swap.inRun (hs : Swap segs) {css : Bool} {pre post : List Seg} {a b : List Nat} {i : Nat}
    (h : segs = pre ++ .w a b :: post) (h1 : (left pre).length ≤ i)
    (h2 : i < (left pre).length + a.length) (hst : css = true → StyleBefore pre) :
    ∃ c, (srcL segs)[i]? = some c ∧ WsIn css c := by
  have hk : i - (left pre).length < a.length := by omega
  have := hs.getA h hk
  rw [show (left pre).length + (i - (left pre).length) = i by omega] at this
  exact ⟨_, this, (hs.wsIn h hst).1 _ (List.getElem_mem _)⟩

/-- The white space where a replaced run stands, in the first text (sec-white-space). -/
theorem Swap.varIn (hs : Swap segs) {css : Bool} {pre post : List Seg} {i : Nat}
    (h : segs = pre ++ post) (hi : i = (left pre).length) (hst : css = true → StyleBefore pre)
    (hv : VarAt segs i) : ∃ c, (srcL segs)[i]? = some c ∧ WsIn css c := by
  subst hi
  obtain ⟨a, b, rest, rfl⟩ := (hs.varAt_iff h).mp hv
  have := List.length_pos_iff.mpr (hs.run _ _ _ _ h).1
  exact hs.inRun h (Nat.le_refl _) (by omega) hst

/-- The white space where a replaced run stands, in the second text (sec-white-space). -/
theorem Swap.varIn' (hs : Swap segs) {css : Bool} {pre post : List Seg} {i : Nat}
    (h : segs = pre ++ post) (hi : i = (left pre).length) (hst : css = true → StyleBefore pre)
    (hv : VarAt segs i) : ∃ c, (srcR segs)[(right pre).length]? = some c ∧ WsIn css c := by
  subst hi
  obtain ⟨a, b, rest, rfl⟩ := (hs.varAt_iff h).mp hv
  have := List.length_pos_iff.mpr (hs.run _ _ _ _ h).2.1
  exact ⟨_, by simpa using hs.getB h this, (hs.wsIn h hst).2 _ (List.getElem_mem _)⟩

/-- A repetition of an expression that matches one white space code point, from the start of a
    replaced run of the second text (sec-match step 10). -/
theorem Swap.star_one (hs : Swap segs) (_hX : ExtRel segs X₁ X₂) {css : Bool} {e : Expr}
    {pre post : List Seg} {a b : List Nat} {i : Nat} {Γ : Env} {p r : Option (Nat × Env)}
    (h : segs = pre ++ .w a b :: post) (hi : i = (left pre).length)
    (hst : css = true → StyleBefore pre) (hone : behave css e = one)
    (hm : Match grammar (srcL segs) X₁ e i Γ p)
    (hr : Match grammar (srcR segs) X₂ (.star e) (right (pre ++ [.w a b])).length Γ r) :
    Match grammar (srcR segs) X₂ (.star e) (right pre).length Γ r ∧
    Match grammar (srcR segs) X₂ (.seq e (.star e)) (right pre).length Γ r := by
  obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst ⟨pre, a, b, post, h, hi⟩
  have hb := List.length_pos_iff.mpr (hs.run _ _ _ _ h).2.1
  have step : ∀ k, k < b.length →
      Match grammar (srcR segs) X₂ e ((right pre).length + k) Γ
        (some ((right pre).length + k + 1, Γ)) := by
    intro k hk
    have := local_ws hm hc hw (X' := X₂) (Γ' := Γ) (hs.getB h hk)
      ((hs.wsIn h hst).2 _ (List.getElem_mem _))
    rw [hone] at this
    exact this.2
  have e1 : (right (pre ++ [.w a b])).length = (right pre).length + 1 + (b.length - 1) := by
    simp only [right_append, right_cons, right_nil, Seg.r, List.length_append, List.length_nil]
    omega
  rw [e1] at hr
  have h2 : Match grammar (srcR segs) X₂ (.star e) ((right pre).length + 1) Γ r := by
    refine star_through (n := b.length - 1) (fun k hk => ?_) hr
    have := step (k + 1) (by omega)
    rwa [show (right pre).length + (k + 1) = (right pre).length + 1 + k by omega] at this
  have h1 := step 0 hb
  exact ⟨.starStep h1 h2, .seqOk h1 h2⟩

/-- After the first code point of a replaced run, a repetition goes on in the run or after it
    (sec-match step 10). -/
theorem Swap.after_one (_hs : Swap segs) {css : Bool} {e : Expr} {sp : Bool}
    {pre post : List Seg} {a b : List Nat} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : segs = pre ++ .w a b :: post) (hi : i = (left pre).length) (hΓ : EnvOk Γ)
    (hst : css = true → StyleBefore pre) (hr : ready sp css e = true) (hone : behave css e = one)
    (inside : (left pre).length ≤ i + 1 → i + 1 < (left pre).length + a.length → EnvOk Γ →
      (css = true → StyleBefore pre) → ready sp css e = true → behave css e = one →
      ∃ r₂, Match grammar (srcR segs) X₂ (.star e) (right (pre ++ [.w a b])).length Γ r₂ ∧
        Rel (pre ++ [.w a b]) post r r₂)
    (after : SimAt segs X₂ css (.star e) (i + 1) Γ r) (ha : a ≠ []) :
    ∃ r₂, Match grammar (srcR segs) X₂ (.star e) (right (pre ++ [.w a b])).length Γ r₂ ∧
      Rel (pre ++ [.w a b]) post r r₂ := by
  have := List.length_pos_iff.mpr ha
  rcases Nat.lt_or_ge (i + 1) ((left pre).length + a.length) with h7 | h7
  · exact inside (by omega) h7 hΓ hst hr hone
  · refine after (pre ++ [.w a b]) post (by simp [h]) ?_ hΓ (fun hc => (hst hc).mono _)
    simp only [left_append, left_cons, left_nil, Seg.l, List.length_append, List.length_nil]
    omega

/-- **Match on two texts that differ in white space** (sec-match, notation.ws.in-tags): at
    corresponding positions of the two texts of a `Swap`, an expression that is `ready` fails in
    both texts or matches corresponding ranges, for all corresponding answers of the external
    nonterminals. The hypothesis `hsp` is the same for the nonterminals of `isSpecial`
    (`special_sim`). The second part follows a repetition inside a run. -/
theorem sim_aux (hs : Swap segs) (hX : ExtRel segs X₁ X₂) (sp : Bool)
    (hsp : sp = true → ∀ n, isSpecial n = true → ∀ {i : Nat} {Γ : Env} {r : Option (Nat × Env)},
      Match grammar (srcL segs) X₁ (.ref n) i Γ r → SimAt segs X₂ (isCss n) (.ref n) i Γ r)
    {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match grammar (srcL segs) X₁ e i Γ r) :
    (∀ css, ready sp css e = true → (VarAt segs i → (behave css e).full = true) →
      SimAt segs X₂ css e i Γ r) ∧
    (∀ css e' pre a b post, e = .star e' → segs = pre ++ .w a b :: post →
      (left pre).length ≤ i → i < (left pre).length + a.length → EnvOk Γ →
      (css = true → StyleBefore pre) → ready sp css e' = true → behave css e' = one →
      ∃ r₂, Match grammar (srcR segs) X₂ (.star e') (right (pre ++ [.w a b])).length Γ r₂ ∧
        Rel (pre ++ [.w a b]) post r r₂) := by
  induction h with
  | @lit cps ci i Γ =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr _ pre post h hi hΓ _
    subst hi
    refine ⟨_, .lit, litStep_sim hs ci (fun c hc => ?_) h hΓ⟩
    simp only [ready, List.all_eq_true, Bool.not_eq_true'] at hr
    exact not_ws_of_list (hr c hc)
  | @cls neg rs i Γ =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css _ hv pre post h hi hΓ hst
    subst hi
    refine ⟨_, .cls, ?_⟩
    cases post with
    | nil =>
      have h1 := getL0 h
      have h2 := getR0 h
      simp only [left_nil, right_nil, List.getElem?_nil] at h1 h2
      simp [clsStep, h1, h2, Rel]
    | cons s post =>
      cases s with
      | c n =>
        have h1 := getL0 h
        have h2 := getR0 h
        simp only [left_cons, right_cons, Seg.l, Seg.r, List.cons_append,
          List.getElem?_cons_zero] at h1 h2
        simp only [clsStep, h1, h2]
        split
        · exact step_sim h hΓ
        · trivial
      | w a b =>
        have hfull := hv ⟨pre, a, b, post, h, rfl⟩
        obtain ⟨ha, hb, -, -⟩ := hs.run _ _ _ _ h
        have h1 := hs.getA h (List.length_pos_iff.mpr ha)
        have h2 := hs.getB h (List.length_pos_iff.mpr hb)
        rw [Nat.add_zero] at h1 h2
        have hw := hs.wsIn h hst
        simp only [behave, clsBehave] at hfull
        split at hfull
        · rename_i hall
          simp only [List.all_eq_true, beq_iff_eq] at hall
          simp [clsStep, h1, h2, hall _ (mem_wsList (hw.1 _ (List.getElem_mem _))),
            hall _ (mem_wsList (hw.2 _ (List.getElem_mem _))), Rel]
        · split at hfull <;> cases hfull
  | @any i Γ =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css _ hv pre post h hi hΓ hst
    subst hi
    refine ⟨_, .any, ?_⟩
    cases post with
    | nil =>
      have h1 := getL0 h
      have h2 := getR0 h
      simp only [left_nil, right_nil, List.getElem?_nil, Array.getElem?_eq_none_iff] at h1 h2
      simp [anyStep, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Rel]
    | cons s post =>
      cases s with
      | c n =>
        have h1 := getL0 h
        have h2 := getR0 h
        simp only [left_cons, right_cons, Seg.l, Seg.r, List.cons_append,
          List.getElem?_cons_zero] at h1 h2
        simp only [anyStep, lt_of_getElem? h1, lt_of_getElem? h2, ite_true]
        exact step_sim h hΓ
      | w a b => cases hv ⟨pre, a, b, post, h, rfl⟩
  | @ext x i Γ =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css _ _ pre post h hi hΓ _
    subst hi
    refine ⟨_, .ext, ?_⟩
    rcases hX x pre post h with ⟨h1, h2⟩ | ⟨mid, post', hp, h1, h2⟩
    · simp [h1, h2, Rel]
    · simp only [h1, h2, Option.map_some]
      exact ⟨rfl, hΓ, mid, post', hp, rfl, rfl⟩
  | @backref x i Γ =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css _ _ pre post h hi hΓ _
    subst hi
    refine ⟨_, .backref, ?_⟩
    unfold backrefStep
    split
    · trivial
    · rename_i t ht
      refine litStep_sim hs false (fun c hc => ?_) h hΓ
      have : (x, t) ∈ Γ := by
        clear hΓ
        induction Γ with
        | nil => cases ht
        | cons p Γ ih =>
          obtain ⟨y, u⟩ := p
          rw [List.lookup_cons] at ht
          split at ht
          · rename_i hy
            cases ht
            rw [beq_iff_eq.mp hy]
            exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih ht)
      exact hΓ _ this c hc
  | @ref n b i Γ r hb hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    have h1 : Match grammar (srcL segs) X₁ (.ref n) i Γ (r.map fun p => (p.1, Γ)) := .ref hb hm
    simp only [ready, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hr
    have hcc : isCss n = true → css = true := fun h1 => hr.2.resolve_right (by simp [h1])
    by_cases h0 : n < 2
    · subst hi
      obtain ⟨mid, post', hp, r1, r2, hlt⟩ := hs.run_sim post pre h
      have hrel : ∀ {j}, WsRun (srcL segs) (left pre).length j →
          Rel pre post (some (j, Γ)) (some ((right (pre ++ mid)).length, Γ)) := by
        intro j hj
        exact ⟨rfl, hΓ, mid, post', hp, hj.unique r1, rfl⟩
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · obtain ⟨j, hj, hrun⟩ := (optional_iff _ _ _).mp h1
        rw [hj]
        exact ⟨_, (optional_iff _ _ _).mpr ⟨_, rfl, r2⟩, hrel hrun⟩
      · rcases (required_iff _ _ _).mp h1 with ⟨j, hj, hlt', hrun⟩ | ⟨hj, hn⟩
        · rw [hj]
          have hne : mid ≠ [] := by
            rintro rfl
            have := hrun.unique r1
            simp at this
            omega
          exact ⟨_, (required_iff _ _ _).mpr (.inl ⟨_, rfl, (hlt hne).2, r2⟩), hrel hrun⟩
        · rw [hj]
          refine ⟨none, (required_iff _ _ _).mpr (.inr ⟨rfl, fun hw => ?_⟩), trivial⟩
          have h2 := r2.lt_iff.mpr hw
          have hne : mid ≠ [] := by rintro rfl; simp at h2
          exact hn (r1.lt_iff.mp (hlt hne).1)
    · by_cases hspn : isSpecial n = true
      · exact hsp hr.1 n hspn h1 pre post h hi hΓ
          (fun h1 => hst (hcc h1))
      · rw [Bool.not_eq_true] at hspn
        have hready := ready_rule hb h0 hspn
        rw [hr.1] at ih
        obtain ⟨r₂, h2, h3⟩ := ih.1 (isCss n) hready (fun hva => by
          have := hv hva
          simp only [behave] at this
          split at this
          · cases this
          · rwa [behave_rule hb h0]) pre post h hi hΓ (fun h1 => hst (hcc h1))
        refine ⟨_, .ref hb h2, ?_⟩
        cases r with
        | none => rw [h3.none]; trivial
        | some p =>
          obtain ⟨j₂, mid, post', rfl, hp, hj, hj2, -⟩ := h3.some
          exact ⟨rfl, hΓ, mid, post', hp, hj, hj2⟩
  | @capture x e i Γ r hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨r₂, h2, h3⟩ := ih.1 css (by cases css <;> decide)
      (fun _ => by cases css <;> decide +kernel) pre post h hi hΓ hst
    refine ⟨_, .capture h2, ?_⟩
    cases r with
    | none => rw [h3.none]; trivial
    | some p =>
      obtain ⟨j₂, mid, post', rfl, hp, hj, hj2, hΓ'⟩ := h3.some
      have hno := elementName_noWs hm (j := p.1) (Γ' := p.2) rfl
      subst hp
      obtain ⟨ds, rfl⟩ := plain_of_noWs hs mid pre post' h (fun k h1 h2 =>
        hno k (by omega) (by omega))
      obtain ⟨s1, s2⟩ := slice_plain h
      rw [← hi, ← hj] at s1
      rw [← hj2] at s2
      simp only [Option.map_some, s1, s2]
      refine ⟨rfl, ?_, ds.map .c, post', rfl, hj, hj2⟩
      intro q hq c hc
      rcases List.mem_cons.mp hq with rfl | hq
      · intro hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
        have hk : k < ds.length := hk
        have hlen : (left (pre ++ ds.map .c)).length = (left pre).length + ds.length := by
          simp [left_append, left_chars]
        refine hno ((left pre).length + k) (by omega) (by omega) ⟨ds[k], ?_, hw⟩
        rw [getL h, left_append, left_chars, List.getElem?_append_left hk,
          List.getElem?_eq_getElem hk]
      · exact hΓ' q hq c hc
  | @seqFail a b i Γ hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    simp only [ready] at hr
    split at hr
    · rename_i ha
      subst ha
      obtain ⟨r₂, h2, h3⟩ := ih.1 css (by simp only [ready]; decide)
        (fun _ => by simp only [styleOpen, behave]; decide) pre post h hi hΓ hst
      rw [h3.none] at h2
      exact ⟨_, .seqFail h2, trivial⟩
    · simp only [Bool.and_eq_true] at hr
      obtain ⟨r₂, h2, h3⟩ := ih.1 css hr.1.1 (fun hva => by
        refine full_seqL (hv hva) fun h1 => ?_
        obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst hva
        have h5 := local_ws hm hc hw (X' := X₁) (Γ' := Γ) hc hw
        rw [h1] at h5
        cases h5.1) pre post h hi hΓ hst
      rw [h3.none] at h2
      exact ⟨_, .seqFail h2, trivial⟩
  | @seqOk a b i Γ j Γ₁ r hm hm2 ih ih2 =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    have next : ∀ (r₂ : Option (Nat × Env)) (css' : Bool),
        Match grammar (srcR segs) X₂ a (right pre).length Γ r₂ → Rel pre post (some (j, Γ₁)) r₂ →
        ready sp css' b = true → (VarAt segs j → (behave css' b).full = true) →
        (css' = true → ∀ mid post', post = mid ++ post' → j = (left (pre ++ mid)).length →
          StyleBefore (pre ++ mid)) →
        ∃ r₂, Match grammar (srcR segs) X₂ (.seq a b) (right pre).length Γ r₂ ∧
          Rel pre post r r₂ := by
      intro r₂ css' h2 h3 hrb hvb hstb
      obtain ⟨j₂, mid, post', rfl, hp, hj, hj2, hΓ'⟩ := h3.some
      obtain ⟨r₃, h4, h5⟩ := ih2.1 css' hrb hvb (pre ++ mid) post' (by rw [h, hp]; simp) hj hΓ'
        (fun hc => hstb hc mid post' hp hj)
      subst hj2
      exact ⟨r₃, .seqOk h2 h4, hp ▸ h5.mono⟩
    simp only [ready] at hr
    split at hr
    · rename_i ha
      subst ha
      simp only [Bool.and_eq_true] at hr
      obtain ⟨r₂, h2, h3⟩ := ih.1 css (by simp only [ready]; decide)
        (fun _ => by simp only [styleOpen, behave]; decide) pre post h hi hΓ hst
      refine next r₂ true h2 h3 hr.1 (fun _ => hr.2) (fun _ mid post' hp hj => ?_)
      subst hi
      generalize ho : some (j, Γ₁) = o at hm
      cases hm with
      | lit =>
        have h4 := (map_pair_some ho.symm).1
        rcases lit_sim hs false styleOpen (by
          intro c hc
          exact not_ws_of_list ((by decide : ∀ c ∈ styleOpen, (wsList false).contains c = false)
            c hc)) pre post h with ⟨h5, -⟩ | ⟨-, -, ds, post'', hp', hl, he⟩
        · simp [litStep, h5] at h4
        · have he := he rfl
          subst he
          have hj' : j = (left (pre ++ styleOpen.map .c)).length := by
            unfold litStep at h4
            split at h4
            · cases h4; simp [left_append, left_chars]
            · cases h4
          have := (hs.split_unique (pre := pre ++ mid) (post := post')
            (pre' := pre ++ styleOpen.map .c) (post' := post'') (by rw [h, hp]; simp)
            (by rw [h, hp']; simp) (by rw [← hj, ← hj'])).1
          exact ⟨pre, [], by simp [this]⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hr
      obtain ⟨⟨hra, hrb⟩, hend⟩ := hr
      have hends := ends_match (V := VarAt segs) (fun _ h => hs.varAt_ws h) hm rfl
      by_cases hva : VarAt segs i
      · have h4 := hv hva
        obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst hva
        have h5 := local_ws hm hc hw (X' := X₁) (Γ' := Γ) hc hw
        simp only [behave] at h4
        by_cases hone : behave css a = one
        · rw [hone] at h4 h5
          dsimp only at h4
          split at h4
          · rename_i hb
            subst hb
            obtain ⟨h6, -⟩ := h5
            cases h6
            obtain ⟨a₁, b₁, rest, rfl⟩ := (hs.varAt_iff h).mp (hi ▸ hva)
            obtain ⟨r₂, h7, h8⟩ := hs.after_one h hi hΓ hst hra hone (ih2.2 css a pre a₁ b₁ rest rfl h)
              (ih2.1 css hrb (fun hv' => by simp [behave, hone, Behave.full]))
              (hs.run _ _ _ _ h).1
            obtain ⟨hs1, hs2⟩ := hs.star_one hX h hi hst hone hm h7
            exact ⟨r₂, hs2, h8.mono⟩
          · cases h4
        · obtain ⟨r₂, h2, h3⟩ := ih.1 css hra (fun _ => full_seqL (hv hva) hone) pre post h hi hΓ hst
          refine next r₂ css h2 h3 hrb (fun hvj => ?_) (fun hc mid _ _ _ => (hst hc).mono mid)
          cases hB : behave css a with
          | fail => rw [hB] at h5; cases h5.1
          | one => exact absurd hB hone
          | eps => rw [hB] at h4; exact h4
          | suc =>
            rw [hB] at h5
            obtain ⟨⟨j', h6, h7⟩, -⟩ := h5
            cases h6
            exact absurd (hs.varAt_ws hvj) h7.2.2
          | rel =>
            rw [hB] at h4
            dsimp only at h4
            split at h4
            · rename_i h6
              rw [Bool.or_eq_true] at h6
              rcases h6 with h6 | h6
              · exact absurd hvj (hends.1 h6)
              · exact h6
            · cases h4
          | bad => rw [hB] at h4; cases h4
      · obtain ⟨r₂, h2, h3⟩ := ih.1 css hra (fun h => absurd h hva) pre post h hi hΓ hst
        refine next r₂ css h2 h3 hrb (fun hvj => ?_) (fun hc mid _ _ _ => (hst hc).mono mid)
        rcases hend with h6 | h6
        · exact absurd hvj (hends.2 h6 hva)
        · exact h6
  | @choiceOk a b i Γ p hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    simp only [ready, Bool.and_eq_true] at hr
    obtain ⟨r₂, h2, h3⟩ := ih.1 css hr.1 (fun hva => full_choiceL (hv hva)) pre post h hi hΓ hst
    obtain ⟨j₂, mid, post', rfl, -⟩ := h3.some
    exact ⟨_, .choiceOk h2, h3⟩
  | @choiceNext a b i Γ r hm hm2 ih ih2 =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    simp only [ready, Bool.and_eq_true] at hr
    have hcl : VarAt segs i → (behave css a).full = true ∧ (behave css b).full = true := by
      intro hva
      have h4 := hv hva
      obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst hva
      have h5 := local_ws hm hc hw (X' := X₁) (Γ' := Γ) hc hw
      simp only [behave] at h4
      cases hB : behave css a with
      | fail => rw [hB] at h4; exact ⟨rfl, h4⟩
      | one => rw [hB] at h5; cases h5.1
      | eps => rw [hB] at h5; cases h5.1
      | suc => rw [hB] at h5; obtain ⟨⟨_, h6, _⟩, _⟩ := h5; cases h6
      | rel =>
        rw [hB] at h4
        dsimp only at h4
        split at h4
        · rename_i h6; exact ⟨rfl, h6⟩
        · cases h4
      | bad => rw [hB] at h4; cases h4
    obtain ⟨r₂, h2, h3⟩ := ih.1 css hr.1 (fun hva => (hcl hva).1) pre post h hi hΓ hst
    rw [h3.none] at h2
    obtain ⟨r₃, h4, h5⟩ := ih2.1 css hr.2 (fun hva => (hcl hva).2) pre post h hi hΓ hst
    exact ⟨_, .choiceNext h2 h4, h5⟩
  | @optOk e i Γ p hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    simp only [ready] at hr
    obtain ⟨r₂, h2, h3⟩ := ih.1 css hr (fun hva => full_opt (hv hva)) pre post h hi hΓ hst
    obtain ⟨j₂, mid, post', rfl, -⟩ := h3.some
    exact ⟨_, .optOk h2, h3⟩
  | @optNone e i Γ hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    simp only [ready] at hr
    obtain ⟨r₂, h2, h3⟩ := ih.1 css hr (fun hva => full_opt (hv hva)) pre post h hi hΓ hst
    rw [h3.none] at h2
    exact ⟨_, .optNone h2, rfl, hΓ, [], post, rfl, by simpa using hi, by simp⟩
  | @starDone e i Γ hm ih =>
    refine ⟨?_, ?_⟩
    · intro css hr hv pre post h hi hΓ hst
      simp only [ready, Bool.and_eq_true, bne_iff_ne] at hr
      obtain ⟨r₂, h2, h3⟩ := ih.1 css hr.1.1 (fun hva => by
        obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst hva
        have h5 := local_ws hm hc hw (X' := X₁) (Γ' := Γ) hc hw
        cases hB : behave css e with
        | one => rw [hB] at h5; cases h5.1
        | bad => exact absurd hB hr.1.2
        | _ => rfl) pre post h hi hΓ hst
      rw [h3.none] at h2
      exact ⟨_, .starDone h2, rfl, hΓ, [], post, rfl, by simpa using hi, by simp⟩
    · intro css e' pre a b post he h h1 h2 hΓ hst hr hone
      cases he
      obtain ⟨c, hc, hw⟩ := hs.inRun h h1 h2 hst
      have h5 := local_ws hm hc hw (X' := X₁) (Γ' := Γ) hc hw
      rw [hone] at h5
      cases h5.1
  | @starStep e i Γ j Γ₁ r hm hm2 ih ih2 =>
    refine ⟨?_, ?_⟩
    · intro css hr hv pre post h hi hΓ hst
      have hr' := hr
      simp only [ready, Bool.and_eq_true, bne_iff_ne] at hr'
      have hstar : (behave css (.star e)).full = true := full_star hr'.1.2 hr'.2
      by_cases hone : VarAt segs i ∧ behave css e = one
      · obtain ⟨hva, hone⟩ := hone
        obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst hva
        have h5 := local_ws hm hc hw (X' := X₁) (Γ' := Γ) hc hw
        rw [hone] at h5
        obtain ⟨h6, -⟩ := h5
        cases h6
        obtain ⟨a₁, b₁, rest, rfl⟩ := (hs.varAt_iff h).mp (hi ▸ hva)
        obtain ⟨r₂, h7, h8⟩ := hs.after_one h hi hΓ hst hr'.1.1 hone
          (ih2.2 css e pre a₁ b₁ rest rfl h) (ih2.1 css hr (fun _ => hstar))
          (hs.run _ _ _ _ h).1
        obtain ⟨hs1, hs2⟩ := hs.star_one hX h hi hst hone hm h7
        exact ⟨r₂, hs1, h8.mono⟩
      · obtain ⟨r₂, h2, h3⟩ := ih.1 css hr'.1.1 (fun hva =>
          Behave.full_of_ne (fun h => hone ⟨hva, h⟩) hr'.1.2) pre post h hi hΓ hst
        obtain ⟨j₂, mid, post', rfl, hp, hj, hj2, hΓ'⟩ := h3.some
        obtain ⟨r₃, h4, h5⟩ := ih2.1 css hr (fun _ => hstar) (pre ++ mid) post'
          (by rw [h, hp]; simp) hj hΓ' (fun hc => (hst hc).mono mid)
        subst hj2
        exact ⟨r₃, .starStep h2 h4, hp ▸ h5.mono⟩
    · intro css e' pre a b post he h h1 h2 hΓ hst hr hone
      cases he
      obtain ⟨c, hc, hw⟩ := hs.inRun h h1 h2 hst
      have h5 := local_ws hm hc hw (X' := X₁) (Γ' := Γ) hc hw
      rw [hone] at h5
      obtain ⟨h6, -⟩ := h5
      cases h6
      rcases Nat.lt_or_ge (i + 1) ((left pre).length + a.length) with h7 | h7
      · exact ih2.2 css e pre a b post rfl h (by omega) h7 hΓ hst hr hone
      · refine ih2.1 css (by simp [ready, hr, hone]) (fun _ => by simp [behave, hone, Behave.full])
          (pre ++ [.w a b]) post (by simp [h]) ?_ hΓ (fun hc => (hst hc).mono _)
        simp only [left_append, left_cons, left_nil, Seg.l, List.length_append, List.length_nil]
        omega
  | @plus e i Γ r hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    have hr' := hr
    simp only [ready, Bool.and_eq_true, bne_iff_ne] at hr'
    obtain ⟨r₂, h2, h3⟩ := ih.1 css (ready_plus hr)
      (fun _ => behave_plus hr'.1.1.2 hr'.1.2) pre post h hi hΓ hst
    exact ⟨_, .plus h2, h3⟩
  | @and e i Γ r hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    simp only [ready] at hr
    have hR : Rel pre post (some (i, Γ)) (some ((right pre).length, Γ)) :=
      ⟨rfl, hΓ, [], post, rfl, by simpa using hi, by simp⟩
    by_cases hone : VarAt segs i ∧ behave css e = one
    · obtain ⟨hva, hone⟩ := hone
      obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst hva
      obtain ⟨c', hc', hw'⟩ := hs.varIn' h hi hst hva
      have h5 := local_ws hm hc hw (X' := X₂) (Γ' := Γ) hc' hw'
      rw [hone] at h5
      obtain ⟨rfl, h6⟩ := h5
      exact ⟨_, .and h6, hR⟩
    · obtain ⟨r₂, h2, h3⟩ := ih.1 css hr (fun hva =>
        full_and (hv hva) (fun h => hone ⟨hva, h⟩)) pre post h hi hΓ hst
      refine ⟨_, .and h2, ?_⟩
      cases r with
      | none => rw [h3.none]; trivial
      | some p => obtain ⟨j₂, mid, post', rfl, -⟩ := h3.some; exact hR
  | @not e i Γ r hm ih =>
    refine ⟨?_, by intro _ _ _ _ _ _ h; cases h⟩
    intro css hr hv pre post h hi hΓ hst
    simp only [ready] at hr
    have hR : Rel pre post (some (i, Γ)) (some ((right pre).length, Γ)) :=
      ⟨rfl, hΓ, [], post, rfl, by simpa using hi, by simp⟩
    by_cases hone : VarAt segs i ∧ behave css e = one
    · obtain ⟨hva, hone⟩ := hone
      obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst hva
      obtain ⟨c', hc', hw'⟩ := hs.varIn' h hi hst hva
      have h5 := local_ws hm hc hw (X' := X₂) (Γ' := Γ) hc' hw'
      rw [hone] at h5
      obtain ⟨rfl, h6⟩ := h5
      exact ⟨_, .not h6, trivial⟩
    · obtain ⟨r₂, h2, h3⟩ := ih.1 css hr (fun hva =>
        full_not (hv hva) (fun h => hone ⟨hva, h⟩)) pre post h hi hΓ hst
      refine ⟨_, .not h2, ?_⟩
      cases r with
      | none => rw [h3.none]; exact hR
      | some p => obtain ⟨j₂, mid, post', rfl, -⟩ := h3.some; trivial

end

end SvelteSyntax.Pkg00Front03
