/-
  Annex D.8 (SvelteStyle), work package 17-styling-04: the analysis of simple selectors
  (sec-relativeselectormightapply, sec-attributemightmatch): type, class, id and attribute selectors,
  pseudo-classes and pseudo-elements, on one element of the template.

  `amm` is AttributeMightMatch, the loop of the library (`ammListP`) with PossibleAttributeValues for the
  values of literals. `clause` is the loop of the clause, step by step, and `amm_clause` proves that `amm`
  is that loop. `Gives` says what one attribute or directive provides, and `amm_iff` characterizes the
  result by it.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling04Words
import SvelteStyle.R17RootLead

namespace SvelteStyle.Pkg17Styling04

open SvelteStyle

/-! ## AttributeMightMatch -/

/-- The attributes that directives can also provide: `class` and `style`
    (steps 1.c, 1.d and 1.h of sec-attributemightmatch). -/
def shared (name : String) : Bool := ciEq name "class" || ciEq name "style"

/-! ### Names in ASCII lowercase -/

theorem toLower_idem (c : Char) : c.toLower.toLower = c.toLower := by
  unfold Char.toLower
  split
  · rename_i h
    split
    · rename_i h'
      exfalso
      simp only [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_add] at h h'
      have : 'Z'.val.toNat = 90 := rfl
      have : 'A'.val.toNat = 65 := rfl
      have : ('a'.val - 'A'.val).toNat = 32 := rfl
      omega
    · rfl
  · rfl

/-- ASCII lowercase is idempotent (sec-normative-references-infra). -/
theorem lower_lower (s : String) : lower (lower s) = lower s := by
  apply String.toList_inj.mp
  simp [lower, String.toList_map, toLower_idem]

theorem toLower_eq {c : Char} {n : Nat} (d : Char) (hd : d.toNat = n + 32) (hn : 65 ≤ n ∧ n ≤ 90) :
    c.toLower = d ↔ c = d ∨ c.toNat = n := by
  have h1 : ∀ a b : Char, a = b ↔ a.toNat = b.toNat := fun a b =>
    ⟨fun h => h ▸ rfl, fun h => Char.ext (UInt32.toNat_inj.mp h)⟩
  rw [h1, h1, hd]
  unfold Char.toLower
  have e1 : 'Z'.val.toNat = 90 := rfl
  have e2 : 'A'.val.toNat = 65 := rfl
  have e3 : ('a'.val - 'A'.val).toNat = 32 := rfl
  have e4 := c.val.toNat_lt
  split
  · rename_i h
    simp only [ge_iff_le, UInt32.le_iff_toNat_le] at h
    change (c.val + ('a'.val - 'A'.val)).toNat = n + 32 ↔ c.val.toNat = n + 32 ∨ c.val.toNat = n
    rw [UInt32.toNat_add]
    omega
  · rename_i h
    simp only [ge_iff_le, UInt32.le_iff_toNat_le] at h
    change c.val.toNat = n + 32 ↔ c.val.toNat = n + 32 ∨ c.val.toNat = n
    omega

/-- A lower-case letter `l` is in the ASCII lowercase of `s` exactly when `l` or its upper case `u` is in
    `s` (sec-normative-references-infra). -/
theorem mem_lower (s : String) (u l : Char) (h : l.toNat = u.toNat + 32) (hu : 65 ≤ u.toNat ∧ u.toNat ≤ 90) :
    l ∈ (lower s).toList ↔ l ∈ s.toList ∨ u ∈ s.toList := by
  simp only [lower, String.toList_map, List.mem_map, toLower_eq l h hu]
  constructor
  · rintro ⟨c, hc, rfl | h⟩
    · exact Or.inl hc
    · exact Or.inr (Char.ext (UInt32.toNat_inj.mp h) ▸ hc)
  · rintro (h | h)
    · exact ⟨l, h, Or.inl rfl⟩
    · exact ⟨u, h, Or.inr rfl⟩

/-- AttributeMightMatch(element, name, expected, operator, ci) (sec-attributemightmatch) for the
    attributes `as` of an element. `lits` gives the values of literals that are not strings. -/
def amm (lits : List (String × JsPrim)) (name : String) (exp : Option String) (op : Option Matcher)
    (ci : Bool) (as : List Attr) : Bool :=
  ammP (possibleValuesFixWith lits) name exp op ci as

/-- Steps 1.b to 1.j of AttributeMightMatch (sec-attributemightmatch) for the attribute or directive
    `a`; `rest` is the result of continuing with the next one. -/
def oneStep (lits : List (String × JsPrim)) (name : String) (exp : Option String) (op : Option Matcher)
    (ci : Bool) (rest : Bool) : Attr → Bool
  | .spread _ => true -- 1.a
  | .bind n => ciEq n name || rest -- 1.b
  | .styleDir _ => ciEq name "style" || rest -- 1.c
  | .classDir n _ => (ciEq name "class" && (op != some .incl || some n == exp)) || rest -- 1.d
  | .attr n v =>
    if !ciEq n name then rest -- 1.e
    else match exp, op with
    | some e, some m =>
      match v with
      | .none => shared name && rest -- 1.f
      | .text s => testAttribute m e ci s || (shared name && rest) -- 1.h
      | .chunks cs => -- 1.i, 1.j
        match possibleValuesFixWith lits (ciEq name "class") cs with
        | none => true
        | some vs => vs.any (testAttribute m e ci) || rest
    | _, _ => true -- 1.f, 1.g

/-- The loop of AttributeMightMatch, step by step (sec-attributemightmatch): step 1.a looks for a
    spread attribute among `a` and the attributes after it; the other steps are `oneStep`; step 2 returns false. -/
def clause (lits : List (String × JsPrim)) (name : String) (exp : Option String) (op : Option Matcher)
    (ci : Bool) : List Attr → Bool
  | [] => false
  | a :: as =>
    if a.isSpread || as.any Attr.isSpread then true
    else oneStep lits name exp op ci (clause lits name exp op ci as) a

theorem ciEq_trans {a b c : String} (h : ciEq a b = true) : ciEq a c = ciEq b c := by
  simp only [ciEq, beq_iff_eq] at h
  simp [ciEq, h]

theorem ciEq_symm (a b : String) : ciEq a b = ciEq b a := by
  simp only [ciEq]; exact Bool.beq_comm

theorem shared_eq {n name : String} (h : ciEq n name = true) : shared n = shared name := by
  simp [shared, ciEq_trans h]

theorem loop_clause (lits : List (String × JsPrim)) (name : String) (exp : Option String)
    (op : Option Matcher) (ci : Bool) (hop : op.isSome = exp.isSome) :
    ∀ as : List Attr, as.any Attr.isSpread = false →
      ammListP (possibleValuesFixWith lits) name exp op ci as = clause lits name exp op ci as := by
  intro as
  induction as with
  | nil => intro _; simp [ammListP, clause]
  | cons a as ih =>
    intro hs
    simp only [List.any_cons, Bool.or_eq_false_iff] at hs
    have ih' := ih hs.2
    rw [clause]
    simp only [hs.1, hs.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, oneStep]
    cases a with
    | spread _ => simp [Attr.isSpread] at hs
    | bind n => simp only [ammListP, ih']; cases ciEq n name <;> simp
    | styleDir _ => simp only [ammListP, ih']; cases ciEq name "style" <;> simp
    | classDir n _ =>
      simp only [ammListP, ih']
      cases ciEq name "class" <;> cases (op != some .incl || some n == exp) <;> simp
    | attr n v =>
      cases hn : ciEq n name
      · simp [ammListP, hn, ih']
      · cases v with
        | none =>
          cases exp <;> cases op <;> simp at hop <;> simp [ammListP, hn, ih', shared]
        | text s =>
          simp only [ammListP, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, shared]
          cases exp <;> cases op <;> simp_all
          rename_i e m
          cases testAttribute m e ci s <;> simp
        | chunks cs =>
          simp only [ammListP, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases exp <;> cases op <;> first | (simp at hop; done) | rfl | skip
          simp only [ih']
          cases possibleValuesFixWith lits (ciEq name "class") cs <;> rfl

/-- **AttributeMightMatch is the loop of the clause** (sec-attributemightmatch), for every element. A
    selector with a matcher always has a value (sec-style-sheet-syntax-selectors). -/
theorem amm_clause (lits : List (String × JsPrim)) (name : String) (exp : Option String)
    (op : Option Matcher) (ci : Bool) (hop : op.isSome = exp.isSome) (as : List Attr) :
    amm lits name exp op ci as = clause lits name exp op ci as := by
  rw [amm, ammP]
  cases h : as.any Attr.isSpread
  · rw [loop_clause lits name exp op ci hop as h]; simp
  · cases as with
    | nil => simp at h
    | cons a as => rw [clause]; rw [List.any_cons] at h; simp only [h, ↓reduceIte, Bool.true_or]

/-! ## What an attribute or directive provides -/

/-- `w` is a possible value of an attribute with the value `v` (steps 1.h to 1.j of
    sec-attributemightmatch, sec-possibleattributevalues). -/
def Value (lits : List (String × JsPrim)) (isClass : Bool) : AVal → String → Prop
  | .none, _ => False
  | .text s, w => w = s
  | .chunks cs, w => ∃ vs, possibleValuesFixWith lits isClass cs = some vs ∧ w ∈ vs

/-- The possible values of the attribute are unknown (step 1.i of sec-attributemightmatch). -/
def Unknown (lits : List (String × JsPrim)) (isClass : Bool) : AVal → Prop
  | .chunks cs => possibleValuesFixWith lits isClass cs = none
  | _ => False

/-- What a selector on the attribute `name` finds in one attribute or directive
    (sec-attributemightmatch): a spread attribute gives every attribute (css.analysis.spread), a
    directive the attribute that it stands for (css.analysis.attribute-directives,
    css.analysis.class-directive), and an attribute of that name satisfies a selector without a value, or
    one with a value if its possible values are unknown or one of them satisfies the matcher
    (css.analysis.attribute). -/
def Gives (lits : List (String × JsPrim)) (name : String) (exp : Option String) (op : Option Matcher)
    (ci : Bool) : Attr → Prop
  | .spread _ => True
  | .bind n => ciEq n name = true
  | .styleDir _ => ciEq name "style" = true
  | .classDir n _ => ciEq name "class" = true ∧ (op ≠ some .incl ∨ exp = some n)
  | .attr n v => ciEq n name = true ∧ (op = none ∨ Unknown lits (ciEq name "class") v ∨
      ∃ m e w, op = some m ∧ exp = some e ∧ Value lits (ciEq name "class") v w ∧
        Holds m (folded ci e) (folded ci w))

/-- An attribute that decides the result if it does not satisfy the selector: one of that name with a
    static value, or without a value, other than `class` and `style`
    (steps 1.f and 1.h of sec-attributemightmatch). -/
def Decides (name : String) : Attr → Prop
  | .attr n .none => ciEq n name = true ∧ shared name = false
  | .attr n (.text _) => ciEq n name = true ∧ shared name = false
  | _ => False

section
variable (lits : List (String × JsPrim)) (name : String) (exp : Option String) (op : Option Matcher)
  (ci : Bool)

theorem ne_incl (op : Option Matcher) : (op != some .incl) = true ↔ op ≠ some .incl := by
  cases op with
  | none => decide
  | some m => cases m <;> decide

theorem clause_gives (hop : op.isSome = exp.isSome) (a : Attr) (as : List Attr)
    (h : Gives lits name exp op ci a) : clause lits name exp op ci (a :: as) = true := by
  rw [clause]
  split
  · rfl
  unfold oneStep
  cases a with
  | spread _ => rfl
  | bind n => simp only [Gives] at h; simp [h]
  | styleDir _ => simp only [Gives] at h; simp [h]
  | classDir n _ =>
    simp only [Gives] at h
    rcases h with ⟨h1, h2 | h2⟩
    · simp [h1, (ne_incl op).mpr h2]
    · simp [h1, h2]
  | attr n v =>
    simp only [Gives] at h
    obtain ⟨hn, h⟩ := h
    simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases exp <;> cases op <;> simp at hop <;> simp only
    rename_i e m
    rcases h with h | h | ⟨m', e', w, h1, h2, hv, hw⟩
    · simp at h
    · cases v <;> simp only [Unknown] at h
      simp [h]
    · simp only [Option.some.injEq] at h1 h2
      subst h1; subst h2
      rw [← testAttribute_iff] at hw
      cases v with
      | none => exact absurd hv (by simp [Value])
      | text s => simp only [Value] at hv; subst hv; simp [hw]
      | chunks cs =>
        obtain ⟨vs, h1, h2⟩ := hv
        simp only [h1, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨w, h2, hw⟩

theorem clause_step (hop : op.isSome = exp.isSome) (a : Attr) (as : List Attr)
    (h : ¬ Gives lits name exp op ci a) (hs : as.any Attr.isSpread = false) :
    (Decides name a → clause lits name exp op ci (a :: as) = false) ∧
    (¬ Decides name a → clause lits name exp op ci (a :: as) = clause lits name exp op ci as) := by
  have h0 : a.isSpread = false := by cases a <;> simp_all [Attr.isSpread, Gives]
  rw [clause]
  simp only [h0, hs, Bool.or_self, Bool.false_eq_true, ↓reduceIte, oneStep]
  cases a with
  | spread _ => simp [Gives] at h
  | bind n => simp only [Gives] at h; simp [Decides, h]
  | styleDir _ => simp only [Gives] at h; simp [Decides, h]
  | classDir n _ =>
    simp only [Gives, not_and, not_or, ne_eq, Decidable.not_not] at h
    refine ⟨by simp [Decides], fun _ => ?_⟩
    cases hc : ciEq name "class"
    · simp
    · obtain ⟨h1, h2⟩ := h hc
      have : (some n == exp) = false := by simpa using fun h => h2 h.symm
      have h1' : (some Matcher.incl != some Matcher.incl) = false := by decide
      simp [h1, this, h1']
  | attr n v =>
    cases hn : ciEq n name
    · refine ⟨fun hd => ?_, fun _ => by simp only [hn, Bool.not_false, ↓reduceIte]⟩
      cases v <;> simp [Decides, hn] at hd
    · simp only [Gives, hn, true_and, not_or] at h
      obtain ⟨h1, h2, h3⟩ := h
      cases exp <;> cases op <;> simp at hop h1
      rename_i e m
      have hv : ∀ w, Value lits (ciEq name "class") v w → testAttribute m e ci w = false := by
        intro w hw
        cases ht : testAttribute m e ci w
        · rfl
        · exact absurd ⟨m, e, w, rfl, rfl, hw, (testAttribute_iff ..).mp ht⟩ h3
      cases v with
      | none => cases hsh : shared name <;> simp [Decides, hn, hsh]
      | text s =>
        have := hv s rfl
        cases hsh : shared name <;> simp [Decides, hn, hsh, this]
      | chunks cs =>
        refine ⟨by simp [Decides], fun _ => ?_⟩
        cases hp : possibleValuesFixWith lits (ciEq name "class") cs with
        | none => exact absurd hp h2
        | some vs =>
          have : vs.any (testAttribute m e ci) = false := by
            rw [List.any_eq_false]; intro w hw; simp [hv w ⟨vs, hp, hw⟩]
          simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp]
          simp only [this, Bool.false_or]

theorem spread_gives {a : Attr} (h : a.isSpread = true) : Gives lits name exp op ci a := by
  cases a <;> simp_all [Attr.isSpread, Gives]

/-- **What AttributeMightMatch answers** (sec-attributemightmatch): true exactly when the element has a
    spread attribute, or some attribute or directive provides the attribute (`Gives`) and no attribute before it decides (`Decides`). For every element, name, value,
    matcher and case-sensitivity. -/
theorem amm_iff (hop : op.isSome = exp.isSome) (as : List Attr) :
    amm lits name exp op ci as = true ↔ (∃ a ∈ as, a.isSpread = true) ∨
      ∃ pre a post, as = pre ++ a :: post ∧ Gives lits name exp op ci a ∧ ∀ b ∈ pre, ¬ Decides name b := by
  rw [amm_clause lits name exp op ci hop]
  induction as with
  | nil => simp [clause]
  | cons a as ih =>
    by_cases hg : Gives lits name exp op ci a
    · simp only [clause_gives lits name exp op ci hop a as hg, true_iff]
      exact Or.inr ⟨[], a, as, rfl, hg, by simp⟩
    · cases hs : as.any Attr.isSpread
      · have hns' : ¬ ∃ b ∈ as, b.isSpread = true := by
          rintro ⟨b, hb, h⟩; exact List.any_eq_false.mp hs b hb h
        have hns : ¬ ∃ b ∈ a :: as, b.isSpread = true := by
          rintro ⟨b, hb, h⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hg (spread_gives lits name exp op ci h)
          · exact hns' ⟨b, hb, h⟩
        obtain ⟨h1, h2⟩ := clause_step lits name exp op ci hop a as hg hs
        simp only [hns, hns', false_or] at ih ⊢
        by_cases hd : Decides name a
        · simp only [h1 hd, Bool.false_eq_true, false_iff]
          rintro ⟨pre, b, post, he, hb, hp⟩
          cases pre with
          | nil => simp only [List.nil_append, List.cons.injEq] at he; exact hg (he.1 ▸ hb)
          | cons c pre => simp only [List.cons_append, List.cons.injEq] at he; exact hp c (by simp) (he.1 ▸ hd)
        · rw [h2 hd, ih]
          constructor
          · rintro ⟨pre, b, post, rfl, hb, hp⟩
            refine ⟨a :: pre, b, post, rfl, hb, ?_⟩
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hd
            · exact hp c hc
          · rintro ⟨pre, b, post, he, hb, hp⟩
            cases pre with
            | nil => simp only [List.nil_append, List.cons.injEq] at he; exact absurd (he.1 ▸ hb) hg
            | cons c pre =>
              simp only [List.cons_append, List.cons.injEq] at he
              exact ⟨pre, b, post, he.2, hb, fun d hd => hp d (by simp [hd])⟩
      · obtain ⟨b, hb, hb'⟩ := List.any_eq_true.mp hs
        have : clause lits name exp op ci (a :: as) = true := by rw [clause]; simp [hs]
        exact ⟨fun _ => Or.inl ⟨b, List.mem_cons_of_mem _ hb, hb'⟩, fun _ => this⟩

/-- **Nothing else might match** (sec-attributemightmatch): if AttributeMightMatch answers true, some
    attribute or directive of the element provides the attribute (`Gives`). For every element, also with
    several attributes whose names differ only in letter case. -/
theorem amm_gives (hop : op.isSome = exp.isSome) (as : List Attr) (h : amm lits name exp op ci as = true) :
    ∃ a ∈ as, Gives lits name exp op ci a := by
  rcases (amm_iff lits name exp op ci hop as).mp h with ⟨a, ha, hp⟩ | ⟨pre, a, post, rfl, hg, _⟩
  · exact ⟨a, ha, spread_gives lits name exp op ci hp⟩
  · exact ⟨a, by simp, hg⟩

/-- An attribute or `bind:` directive of the name `name` (ASCII case-insensitively; attr.duplicate). -/
def Names (name : String) : Attr → Prop
  | .attr n _ => ciEq n name = true
  | .bind n => ciEq n name = true
  | _ => False

/-- At most one attribute or `bind:` directive has the name `name`. Two with the same name are a compile
    error (attr.duplicate); of two that differ in letter case, the first that is static decides. -/
def Once (name : String) (as : List Attr) : Prop := as.Pairwise fun a b => ¬ (Names name a ∧ Names name b)

/-- No `bind:` directive has the name `name` (ASCII case-insensitively). For `class` and `id` such a
    directive is a compile error (bind.early.invalid-name). -/
def NoBind (name : String) (as : List Attr) : Prop := ∀ n, .bind n ∈ as → ciEq n name = false

theorem once_unique (name : String) : ∀ {as : List Attr}, Once name as → ∀ {a b}, a ∈ as → b ∈ as →
    Names name a → Names name b → a = b
  | [], _, _, _, ha, _, _, _ => by simp at ha
  | c :: as, h, a, b, ha, hb, hna, hnb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd ⟨hna, hnb⟩ (h1 _ hb')
    · exact absurd ⟨hnb, hna⟩ (h1 _ ha')
    · exact once_unique name h2 ha' hb' hna hnb

/-- **AttributeMightMatch on an element without duplicate attributes** (sec-attributemightmatch): true
    exactly when some attribute or directive of the element provides the attribute; the order makes no
    difference. For `class` and `style` no hypothesis is needed (`amm_iff_shared`). -/
theorem amm_iff_once (hop : op.isSome = exp.isSome) (as : List Attr) (h1 : Once name as) :
    amm lits name exp op ci as = true ↔ ∃ a ∈ as, Gives lits name exp op ci a := by
  refine ⟨amm_gives lits name exp op ci hop as, ?_⟩
  · rw [amm_iff lits name exp op ci hop]
    rintro ⟨a, ha, hg⟩
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    by_cases hp : ∃ b ∈ pre, Decides name b
    · obtain ⟨b, hb, hd⟩ := hp
      have hn : Names name b ∧ shared name = false := by
        cases b with
        | attr n v => cases v <;> simp_all [Decides, Names]
        | _ => simp [Decides] at hd
      have hna : ¬ Names name a := fun h =>
        (List.pairwise_append.mp h1).2.2 b hb a (by simp) ⟨hn.1, h⟩
      simp only [shared, Bool.or_eq_false_iff] at hn
      cases a with
      | spread rt => exact Or.inl ⟨_, ha, rfl⟩
      | bind n => exact absurd hg hna
      | styleDir _ => simp [Gives, hn.2.2] at hg
      | classDir _ _ => simp [Gives, hn.2.1] at hg
      | attr n v => exact absurd hg.1 hna
    · exact Or.inr ⟨pre, a, post, rfl, hg, fun b hb hd => hp ⟨b, hb, hd⟩⟩

/-- **AttributeMightMatch for `class` and `style`** (sec-attributemightmatch): true exactly when some
    attribute or directive of the element provides the attribute, for every element. -/
theorem amm_iff_shared (hop : op.isSome = exp.isSome) (as : List Attr) (h1 : shared name = true) :
    amm lits name exp op ci as = true ↔ ∃ a ∈ as, Gives lits name exp op ci a := by
  refine ⟨amm_gives lits name exp op ci hop as, ?_⟩
  · rw [amm_iff lits name exp op ci hop]
    rintro ⟨a, ha, hg⟩
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    refine Or.inr ⟨pre, a, post, rfl, hg, fun b _ hd => ?_⟩
    cases b with
    | attr n v => cases v <;> simp_all [Decides]
    | _ => simp [Decides] at hd

end

/-! ## The requirements, on one element -/

/-- Whether an element's name is `t` (ASCII case-insensitively); a `svelte:element` has no name in
    the template (css.analysis.type). -/
def Named (e : TRef) (t : String) : Prop := ∃ i tag as k, e.node = .el i tag as k ∧ lower tag = lower t

/-- The element is a `svelte:element` (css.analysis.type). -/
def IsDynamic (e : TRef) : Prop := ∃ i rt as k, e.node = .dyn i rt as k

/-- Whether the simple selector `s` might match the element `e` (step 1 of
    sec-relativeselectormightapply): for a selector that depends on the element, the condition of
    its step; true for the others, which `flatSimple` and `plainSimple` describe. -/
def Might (lits : List (String × JsPrim)) (e : TRef) : Simple → Prop
  | .type n _ => n = "*" ∨ IsDynamic e ∨ Named e n
  | .cls x => amm lits "class" (some x) (some .incl) false e.node.attrs = true
  | .id x => amm lits "id" (some x) (some .eq) false e.node.attrs = true
  | .attr name m v flags => ((Named e "details" ∨ Named e "dialog") ∧ lower name = lower "open") ∨
      amm lits name v m (htmlAttrCi name flags) e.node.attrs = true
  | _ => True

theorem tagIs_iff (e : TRef) (t : String) : e.tagIs t = true ↔ Named e t := by
  obtain ⟨n, c⟩ := e
  cases n <;> simp [TRef.tagIs, Named, ciEq]
  rename_i i tag _ _
  exact ⟨fun h => ⟨i, tag, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨_, h1⟩, h2⟩ => h1 ▸ h2⟩

theorem isDyn_iff (e : TRef) : e.isDyn = true ↔ IsDynamic e := by
  obtain ⟨n, c⟩ := e
  cases n <;> simp [TRef.isDyn, IsDynamic]

/-- What the analysis computes for the simple selector `s`
    (sec-relativeselectormightapply). -/
def Raw (lits : List (String × JsPrim)) (e : TRef) (s : Simple) : Prop :=
  Integ.flatMight (possibleValuesFixWith lits) e s = true

/-- What the analysis computes for one simple selector is `Might` (sec-relativeselectormightapply). -/
theorem might_iff (lits : List (String × JsPrim)) (e : TRef) (s : Simple) :
    Raw lits e s ↔ Might lits e s := by
  cases s with
  | type n ns =>
    simp only [Raw, Integ.flatMight, Might, Bool.or_eq_true, beq_iff_eq, isDyn_iff, tagIs_iff, or_assoc]
  | attr n m v f =>
    simp only [Raw, Integ.flatMight, Might, amm, Bool.or_eq_true, Bool.and_eq_true, tagIs_iff]
    simp [ciEq]
  | _ => simp [Raw, Integ.flatMight, Might, amm]

/-- A type, class, id or attribute selector (sec-style-sheet-abstract-syntax). -/
def onElement : Simple → Bool
  | .type .. | .cls _ | .id _ | .attr .. => true
  | _ => false

/-- A pseudo-element selector, or a pseudo-class selector other than those of css.analysis.pseudo
    (`:global`, `:has`, `:is`, `:where`, `:not`, `:root`, `:host`), with or without arguments. -/
def ordinaryPseudo : Simple → Bool
  | .pe _ _ => true
  | .pc n _ => !["global", "has", "is", "where", "not", "root", "host"].contains n
  | _ => false

section
variable (P : AParams) (lits : List (String × JsPrim)) (hP : P.pav = possibleValuesFixWith lits)
  (env : Env) (fuel : Nat) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) (ss : List Simple)
include hP

theorem raw_step (s : Simple) (hs : onElement s = true) :
    (simplesApplyP P env (fuel + 1) r rc e dir (s :: ss)).1 = true ↔
      Raw lits e s ∧ (simplesApplyP P env fuel r rc e dir ss).1 = true := by
  rw [Raw, ← hP]
  cases s with
  | type n ns =>
    simp only [simplesApplyP, Integ.flatMight]
    split <;> rename_i h <;> simp [h]
  | cls x =>
    simp only [simplesApplyP, Integ.flatMight]
    split <;> rename_i h <;> simp [h]
  | id x =>
    simp only [simplesApplyP, Integ.flatMight]
    split <;> rename_i h <;> simp [h]
  | attr n m v f =>
    simp only [simplesApplyP, Integ.flatMight]
    split
    · rename_i h; simp [h]
    · rename_i h
      split <;> rename_i h' <;> simp [h, h']
  | _ => simp [onElement] at hs

/-- **A type, class, id or attribute selector in a compound selector** (steps 1.e to 1.h of
    sec-relativeselectormightapply): the loop over the simple selectors goes on after `s` if `s` might
    match the element, and answers false otherwise. For every element, rule, direction, and every rest
    `ss` of the compound selector, and for every version `P` of the analysis with this
    PossibleAttributeValues, among them the one that the executable runs. -/
theorem compound_step (s : Simple) (hs : onElement s = true) :
    (simplesApplyP P env (fuel + 1) r rc e dir (s :: ss)).1 = true ↔
      Might lits e s ∧ (simplesApplyP P env fuel r rc e dir ss).1 = true := by
  rw [← might_iff]
  exact raw_step P lits hP env fuel r rc e dir ss s hs

/-- **Type selectors** (css.analysis.type): a type selector might match exactly an element whose name is
    equal to its name (ASCII case-insensitively), every element if it is `*`, and every
    `svelte:element`; the namespace prefix makes no difference. -/
theorem type_iff (n : String) (ns : Option String) :
    (simplesApplyP P env (fuel + 1) r rc e dir (.type n ns :: ss)).1 = true ↔
      (n = "*" ∨ IsDynamic e ∨ ∃ i tag as k, e.node = .el i tag as k ∧ lower tag = lower n) ∧
        (simplesApplyP P env fuel r rc e dir ss).1 = true := by
  exact compound_step P lits hP env fuel r rc e dir ss (.type n ns) rfl

end

/-- **Ordinary pseudo-classes and pseudo-elements never prevent a match** (css.analysis.pseudo): at any
    place of a compound selector, whatever their arguments, the analysis goes on with the rest of the
    compound selector, with the same result and the same marks. For every version of the analysis, element, rule
    and direction. -/
theorem pseudo_skip (P : AParams) (env : Env) (fuel : Nat) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir)
    (s : Simple) (ss : List Simple) (hs : ordinaryPseudo s = true) :
    simplesApplyP P env (fuel + 1) r rc e dir (s :: ss) = simplesApplyP P env fuel r rc e dir ss := by
  have h0 : ∀ x : Bool × Marks, (x.1, ({} : Marks) ++ x.2) = x := fun ⟨_, _⟩ => rfl
  cases s with
  | pe n a => simp only [simplesApplyP]; exact h0 _
  | pc n a =>
    simp only [ordinaryPseudo, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_eq_eq_not,
      Bool.not_true, Bool.or_eq_false_iff] at hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
    have h2' : n ≠ "has" := by simpa using h2
    cases a <;>
      simp only [simplesApplyP, h1, h2', h3, h4, h5, h6, h7, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        false_implies, implies_true] <;> exact h0 _
  | _ => simp [ordinaryPseudo] at hs

section
variable (lits : List (String × JsPrim)) (as : List Attr)

/-! ### Class selectors -/

/-- A class selector `.x` might match an element with the attributes `as` (step 1.f of
    sec-relativeselectormightapply; `compound_step`). -/
def ClassMight (x : String) : Prop := amm lits "class" (some x) (some .incl) false as = true

/-- **Which elements a class selector might match**: those with a spread attribute, a directive
    `class:x`, or a `class` attribute whose possible values are unknown or contain the class `x`
    (css.analysis.class-static, css.analysis.class-dynamic, css.analysis.class-directive,
    css.analysis.spread). (`bind:class` is a compile error, bind.early.invalid-name.) -/
theorem class_iff (x : String) (hb : NoBind "class" as) :
    ClassMight lits as x ↔ (∃ rt, .spread rt ∈ as) ∨ (∃ on, .classDir x on ∈ as) ∨
      ∃ n v, .attr n v ∈ as ∧ ciEq n "class" = true ∧
        (Unknown lits true v ∨ ∃ w, Value lits true v w ∧ Word x w) := by
  have hcc : ciEq "class" "class" = true := by simp [ciEq]
  have hcs : ciEq "class" "style" = false := by decide +kernel
  rw [ClassMight, amm_iff_shared lits "class" (some x) (some .incl) false rfl as (by simp [shared, hcc])]
  constructor
  · rintro ⟨a, ha, hg⟩
    cases a with
    | spread rt => exact Or.inl ⟨rt, ha⟩
    | bind n => simp only [Gives] at hg; simp [hb n ha] at hg
    | styleDir _ => simp [Gives, hcs] at hg
    | classDir n on =>
      simp only [Gives, ne_eq, not_true_eq_false, Option.some.injEq, false_or] at hg
      exact Or.inr (Or.inl ⟨on, hg.2 ▸ ha⟩)
    | attr n v =>
      simp only [Gives, reduceCtorEq, Option.some.injEq, false_or, hcc] at hg
      refine Or.inr (Or.inr ⟨n, v, ha, hg.1, ?_⟩)
      rcases hg.2 with h | ⟨m, e, w, rfl, rfl, hv, hw⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, hv, hw⟩
  · rintro (⟨rt, h⟩ | ⟨on, h⟩ | ⟨n, v, h, hn, hv⟩)
    · exact ⟨_, h, trivial⟩
    · exact ⟨_, h, hcc, Or.inr rfl⟩
    · refine ⟨_, h, hn, Or.inr ?_⟩
      rw [hcc]
      rcases hv with hv | ⟨w, hv, hw⟩
      · exact Or.inl hv
      · exact Or.inr ⟨.incl, x, w, rfl, rfl, hv, hw⟩

/-- **Static classes** (css.analysis.class-static): a class selector `.x` does not match an element whose
    `class` attributes are static text without the class `x` (or have no value), and that has no
    `class:x` directive and no spread attribute. -/
theorem class_static (x : String) (hb : NoBind "class" as)
    (hc : ∀ n v, .attr n v ∈ as → ciEq n "class" = true → v = .none ∨ ∃ s, v = .text s ∧ ¬ Word x s)
    (hd : ∀ on, .classDir x on ∉ as) (hs : ∀ rt, .spread rt ∉ as) : ¬ ClassMight lits as x := by
  rw [class_iff lits as x hb]
  rintro (⟨rt, h⟩ | ⟨on, h⟩ | ⟨n, v, h, hn, hv⟩)
  · exact hs rt h
  · exact hd on h
  · rcases hc n v h hn with rfl | ⟨s, rfl, hw⟩
    · simp [Unknown, Value] at hv
    · rcases hv with hv | ⟨w, hv, hw'⟩
      · exact hv
      · simp only [Value] at hv; subst hv; exact hw hw'

/-- **Dynamic classes** (css.analysis.class-dynamic): a class selector `.x` might match an element with a
    `class` attribute whose possible values are unknown, or one of whose possible values has the class
    `x`. For every element, whatever its other attributes. -/
theorem class_dynamic (x : String) (n : String) (v : AVal) (h : .attr n v ∈ as) (hn : ciEq n "class" = true)
    (hv : Unknown lits true v ∨ ∃ w, Value lits true v w ∧ Word x w) : ClassMight lits as x := by
  have hcc : ciEq "class" "class" = true := by simp [ciEq]
  rw [ClassMight, amm_iff_shared lits "class" (some x) (some .incl) false rfl as (by simp [shared, hcc])]
  refine ⟨_, h, hn, Or.inr ?_⟩
  rw [hcc]
  rcases hv with hv | ⟨w, hv, hw⟩
  · exact Or.inl hv
  · exact Or.inr ⟨.incl, x, w, rfl, rfl, hv, hw⟩

/-- **`class:` directives** (css.analysis.class-directive): a class selector `.x` might match an element
    with a directive `class:x`, whatever its other attributes and wherever the directive is among
    them. -/
theorem class_directive (x : String) (on : Bool) (h : .classDir x on ∈ as) : ClassMight lits as x := by
  have hcc : ciEq "class" "class" = true := by simp [ciEq]
  rw [ClassMight, amm_iff_shared lits "class" (some x) (some .incl) false rfl as (by simp [shared, hcc])]
  exact ⟨_, h, hcc, Or.inr rfl⟩

/-! ### Id and attribute selectors -/

/-- **Spread attributes** (css.analysis.spread): AttributeMightMatch is true for an element with a spread
    attribute, for every name, value, matcher and case-sensitivity, wherever the spread attribute is;
    so class, id and attribute selectors might match it (`compound_step`). -/
theorem spread_might (name : String) (exp : Option String) (op : Option Matcher) (ci : Bool)
    (rt : List (String × String)) (h : .spread rt ∈ as) : amm lits name exp op ci as = true := by
  have : as.any Attr.isSpread = true := List.any_eq_true.mpr ⟨_, h, rfl⟩
  simp [amm, ammP, this]

/-- `spread_might` for the simple selectors: a class, id or attribute selector might match every
    element with a spread attribute (css.analysis.spread). -/
theorem spread_simple (e : TRef) (rt : List (String × String)) (h : .spread rt ∈ e.node.attrs) :
    (∀ x, Might lits e (.cls x)) ∧ (∀ x, Might lits e (.id x)) ∧
      ∀ n m v f, Might lits e (.attr n m v f) :=
  ⟨fun _ => spread_might lits _ _ _ _ _ rt h, fun _ => spread_might lits _ _ _ _ _ rt h,
    fun _ _ _ _ => Or.inr (spread_might lits _ _ _ _ _ rt h)⟩

/-- **Id selectors match nothing else** (css.analysis.id): if `#x` might match an element, a spread
    attribute might set its `id`, or an `id` attribute has the possible value `x` or unknown possible values.
    For every element, also with several attributes whose names differ from `id` only in letter case.
    (`bind:id` is a compile error, bind.early.invalid-name.) -/
theorem id_only (x : String) (hb : NoBind "id" as) (h : amm lits "id" (some x) (some .eq) false as = true) :
    (∃ rt, .spread rt ∈ as) ∨
      ∃ n v, .attr n v ∈ as ∧ ciEq n "id" = true ∧ (Unknown lits false v ∨ Value lits false v x) := by
  have hc : ciEq "id" "class" = false := by decide +kernel
  have hs : ciEq "id" "style" = false := by decide +kernel
  obtain ⟨a, ha, hg⟩ := amm_gives lits "id" (some x) (some .eq) false rfl as h
  cases a with
  | spread rt => exact Or.inl ⟨rt, ha⟩
  | bind n => simp only [Gives] at hg; simp [hb n ha] at hg
  | styleDir _ => simp [Gives, hs] at hg
  | classDir n on => simp [Gives, hc] at hg
  | attr n v =>
    simp only [Gives, reduceCtorEq, Option.some.injEq, false_or, hc] at hg
    refine Or.inr ⟨n, v, ha, hg.1, ?_⟩
    rcases hg.2 with h | ⟨m, e, w, rfl, rfl, hv, hw⟩
    · exact Or.inl h
    · simp only [Holds, folded, Bool.false_eq_true, ↓reduceIte] at hw
      exact Or.inr (hw ▸ hv)

/-- **Id selectors** (css.analysis.id): `#x` might match exactly the elements whose `id` attribute might
    equal `x`: by a spread attribute, by a possible value equal to `x`, or because its possible values are
    unknown. (`bind:id` is a compile error, bind.early.invalid-name.) -/
theorem id_iff (x : String) (h1 : Once "id" as) (hb : NoBind "id" as) :
    amm lits "id" (some x) (some .eq) false as = true ↔ (∃ rt, .spread rt ∈ as) ∨
      ∃ n v, .attr n v ∈ as ∧ ciEq n "id" = true ∧ (Unknown lits false v ∨ Value lits false v x) := by
  have hc : ciEq "id" "class" = false := by decide +kernel
  refine ⟨id_only lits as x hb, ?_⟩
  rw [amm_iff_once lits "id" (some x) (some .eq) false rfl as h1]
  rintro (⟨rt, h⟩ | ⟨n, v, h, hn, hv⟩)
  · exact ⟨_, h, trivial⟩
  · refine ⟨_, h, hn, Or.inr ?_⟩
    rw [hc]
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr ⟨.eq, x, x, rfl, rfl, hv, rfl⟩

/-- **Attribute selectors on an attribute without a value** (css.analysis.attribute): if the only
    attribute or directive of the element that can provide the attribute is an attribute without a
    value, exactly the selectors without a value might match. -/
theorem boolean_iff (name n : String) (exp : Option String) (op : Option Matcher) (ci : Bool)
    (hop : op.isSome = exp.isSome) (h1 : Once name as) (h : .attr n .none ∈ as) (hn : ciEq n name = true)
    (hs : ∀ rt, .spread rt ∉ as) (hb : NoBind name as) (hd : shared name = false) :
    amm lits name exp op ci as = true ↔ op = none := by
  rw [amm_iff_once lits name exp op ci hop as h1]
  simp only [shared, Bool.or_eq_false_iff] at hd
  constructor
  · rintro ⟨a, ha, hg⟩
    have hna : a = .attr n .none ∨ ¬ Names name a := by
      by_cases ha' : a = .attr n .none
      · exact Or.inl ha'
      · right; intro hx; exact ha' (once_unique name h1 ha h hx hn)
    rcases hna with rfl | hna
    · simpa [Gives, Unknown, Value] using hg.2
    · cases a with
      | spread rt => exact absurd ha (hs rt)
      | bind n => simp only [Gives] at hg; simp [hb n ha] at hg
      | styleDir _ => simp [Gives, hd.2] at hg
      | classDir _ _ => simp [Gives, hd.1] at hg
      | attr _ _ => exact absurd hg.1 hna
  · intro h0; exact ⟨_, h, hn, Or.inl h0⟩

/-- **Attribute selectors** (css.analysis.attribute): on an element without duplicate attributes, an
    attribute selector with the matcher `m` and the value `e` might match exactly when a spread
    attribute or a directive provides the attribute, or its possible values are unknown, or one of
    them satisfies the operator of the matcher (`Holds`); a boolean attribute has none. -/
theorem attribute_iff (name : String) (e : String) (m : Matcher) (ci : Bool)
    (h1 : Once name as ∨ shared name = true) :
    amm lits name (some e) (some m) ci as = true ↔ (∃ rt, .spread rt ∈ as) ∨ (∃ n, .bind n ∈ as ∧ ciEq n name = true) ∨
      (ciEq name "style" = true ∧ ∃ p, .styleDir p ∈ as) ∨
      (ciEq name "class" = true ∧ ∃ x on, .classDir x on ∈ as ∧ (m ≠ .incl ∨ e = x)) ∨
      ∃ n v, .attr n v ∈ as ∧ ciEq n name = true ∧ (Unknown lits (ciEq name "class") v ∨
        ∃ w, Value lits (ciEq name "class") v w ∧ Holds m (folded ci e) (folded ci w)) := by
  have hi : amm lits name (some e) (some m) ci as = true ↔ ∃ a ∈ as, Gives lits name (some e) (some m) ci a := by
    rcases h1 with h1 | h1
    · exact amm_iff_once lits name _ _ ci rfl as h1
    · exact amm_iff_shared lits name _ _ ci rfl as h1
  rw [hi]
  constructor
  · rintro ⟨a, ha, hg⟩
    cases a with
    | spread rt => exact Or.inl ⟨rt, ha⟩
    | bind n => exact Or.inr (Or.inl ⟨n, ha, hg⟩)
    | styleDir p => exact Or.inr (Or.inr (Or.inl ⟨hg, p, ha⟩))
    | classDir n on =>
      simp only [Gives, ne_eq, Option.some.injEq] at hg
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hg.1, n, on, ha, hg.2⟩)))
    | attr n v =>
      simp only [Gives, reduceCtorEq, Option.some.injEq, false_or] at hg
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨n, v, ha, hg.1, ?_⟩)))
      rcases hg.2 with h | ⟨m', e', w, rfl, rfl, hv, hw⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, hv, hw⟩
  · rintro (⟨rt, h⟩ | ⟨b, h, hb⟩ | ⟨hs, p, h⟩ | ⟨hc, x, on, h, hx⟩ | ⟨n, v, h, hn, hv⟩)
    · exact ⟨_, h, trivial⟩
    · exact ⟨_, h, hb⟩
    · exact ⟨_, h, hs⟩
    · exact ⟨_, h, hc, by simpa using hx⟩
    · refine ⟨_, h, hn, Or.inr ?_⟩
      rcases hv with hv | ⟨w, hv, hw⟩
      · exact Or.inl hv
      · exact Or.inr ⟨m, e, w, rfl, rfl, hv, hw⟩

/-- **Attribute selectors without a value** (css.analysis.attribute): `[name]` might match exactly an
    element with a spread attribute, a directive that provides the attribute, or the attribute, with or
    without a value. -/
theorem attribute_present (name : String) (ci : Bool) (h1 : Once name as ∨ shared name = true) :
    amm lits name none none ci as = true ↔ (∃ rt, .spread rt ∈ as) ∨ (∃ n, .bind n ∈ as ∧ ciEq n name = true) ∨
      (ciEq name "style" = true ∧ ∃ p, .styleDir p ∈ as) ∨
      (ciEq name "class" = true ∧ ∃ x on, .classDir x on ∈ as) ∨
      ∃ n v, .attr n v ∈ as ∧ ciEq n name = true := by
  have hi : amm lits name none none ci as = true ↔ ∃ a ∈ as, Gives lits name none none ci a := by
    rcases h1 with h1 | h1
    · exact amm_iff_once lits name _ _ ci rfl as h1
    · exact amm_iff_shared lits name _ _ ci rfl as h1
  rw [hi]
  constructor
  · rintro ⟨a, ha, hg⟩
    cases a with
    | spread rt => exact Or.inl ⟨rt, ha⟩
    | bind n => exact Or.inr (Or.inl ⟨n, ha, hg⟩)
    | styleDir p => exact Or.inr (Or.inr (Or.inl ⟨hg, p, ha⟩))
    | classDir n on => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hg.1, n, on, ha⟩)))
    | attr n v => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, v, ha, hg.1⟩)))
  · rintro (⟨rt, h⟩ | ⟨b, h, hb⟩ | ⟨hs, p, h⟩ | ⟨hc, x, on, h⟩ | ⟨n, v, h, hn⟩)
    · exact ⟨_, h, trivial⟩
    · exact ⟨_, h, hb⟩
    · exact ⟨_, h, hs⟩
    · exact ⟨_, h, hc, Or.inl (by simp)⟩
    · exact ⟨_, h, hn, Or.inl rfl⟩

/-- **`bind:` directives** (css.analysis.attribute-directives): `bind:n` provides the attribute `n`: every
    selector on it might match, in whatever letter case it writes the name, whatever its matcher and
    value, unless a static attribute of the name (in another letter case) comes before the directive and
    decides (`Decides`). -/
theorem bind_might (name n : String) (exp : Option String) (op : Option Matcher) (ci : Bool)
    (hop : op.isSome = exp.isSome) (hn : ciEq n name = true) (pre post : List Attr) (h : as = pre ++ .bind n :: post)
    (hp : ∀ b ∈ pre, ¬ Decides name b) : amm lits name exp op ci as = true :=
  (amm_iff lits name exp op ci hop as).mpr (Or.inr ⟨pre, _, post, h, hn, hp⟩)

/-- `bind_might` on an element without another attribute of the name (attr.duplicate): wherever the
    directive is (css.analysis.attribute-directives). -/
theorem bind_might_once (name n : String) (exp : Option String) (op : Option Matcher) (ci : Bool)
    (hop : op.isSome = exp.isSome) (hn : ciEq n name = true) (h1 : Once name as) (h : .bind n ∈ as) :
    amm lits name exp op ci as = true :=
  (amm_iff_once lits name exp op ci hop as h1).mpr ⟨_, h, hn⟩

/-- **`style:` directives** (css.analysis.attribute-directives): a directive `style:p` provides the
    `style` attribute: every selector on it might match, whatever its matcher and value, the other
    attributes of the element and the place of the directive. -/
theorem style_might (name p : String) (exp : Option String) (op : Option Matcher) (ci : Bool)
    (hop : op.isSome = exp.isSome) (hn : ciEq name "style" = true) (h : .styleDir p ∈ as) :
    amm lits name exp op ci as = true :=
  (amm_iff_shared lits name exp op ci hop as (by simp [shared, hn])).mpr ⟨_, h, hn⟩

/-! ### Case-sensitivity and `[open]` -/

/-- When an attribute selector compares values ASCII case-insensitively (css.analysis.attribute-case):
    with the flag `i`; or without the flag `s`, for an attribute of the list of the HTML Standard. The
    flags are ASCII case-insensitive, as keywords of CSS are. -/
def CaseInsensitive (name flags : String) : Prop :=
  ('i' ∈ flags.toList ∨ 'I' ∈ flags.toList) ∨
    (¬ ('s' ∈ flags.toList ∨ 'S' ∈ flags.toList) ∧ lower name ∈ htmlCiAttributes)

/-- The case-sensitivity with which AttributeMightMatch is called for the selector (step 1.e of
    sec-relativeselectormightapply) is `CaseInsensitive`. -/
theorem ci_iff (name flags : String) : htmlAttrCi name flags = true ↔ CaseInsensitive name flags := by
  have hi := mem_lower flags 'I' 'i' rfl (by decide)
  have hs := mem_lower flags 'S' 's' rfl (by decide)
  simp only [htmlAttrCi, CaseInsensitive, ← hi, ← hs]
  simp

/-- **The case-sensitivity of attribute values** (css.analysis.attribute-case): the selector
    `[name m "v" flags]`, on an element whose only attribute is `n="s"`, might match exactly when the names
    are equal and the value satisfies the matcher, after both are converted to ASCII lowercase if
    `CaseInsensitive`, and as they are written otherwise. For every matcher, value and flags. -/
theorem attribute_case (e : TRef) (n s name v flags : String) (m : Matcher)
    (ha : e.node.attrs = [.attr n (.text s)])
    (ho : ¬ ((Named e "details" ∨ Named e "dialog") ∧ lower name = lower "open")) :
    Might lits e (.attr name (some m) (some v) flags) ↔ lower n = lower name ∧
      ((CaseInsensitive name flags ∧ Holds m (lower v) (lower s)) ∨
        (¬ CaseInsensitive name flags ∧ Holds m v s)) := by
  have hci := ci_iff name flags
  simp only [Might, ha, ho, false_or]
  rw [attribute_iff lits [.attr n (.text s)] name v m _ (Or.inl (by simp [Once]))]
  simp only [List.mem_singleton, reduceCtorEq, exists_false, and_false, false_and, false_or, Attr.attr.injEq]
  constructor
  · rintro ⟨n', v', ⟨rfl, rfl⟩, hn, hv | ⟨w, hv, hw⟩⟩
    · exact absurd hv (by simp [Unknown])
    · simp only [Value] at hv; subst hv
      refine ⟨by simpa [ciEq] using hn, ?_⟩
      cases hc : htmlAttrCi name flags
      · rw [hc] at hw
        exact Or.inr ⟨fun h => by simp [hci.mpr h] at hc, by simpa [folded] using hw⟩
      · rw [hc] at hw
        exact Or.inl ⟨hci.mp hc, by simpa [folded] using hw⟩
  · rintro ⟨hn, h⟩
    refine ⟨n, _, ⟨rfl, rfl⟩, by simpa [ciEq] using hn, Or.inr ⟨s, rfl, ?_⟩⟩
    rcases h with ⟨hc, hw⟩ | ⟨hc, hw⟩
    · rw [hci.mpr hc]; simpa [folded] using hw
    · have : htmlAttrCi name flags = false := by
        cases h : htmlAttrCi name flags
        · rfl
        · exact absurd (hci.mp h) hc
      rw [this]; simpa [folded] using hw

/-- **`[open]`** (css.analysis.attribute-open): an attribute selector on `open`, with any matcher, value
    and flags, might match every `details` and `dialog` element, whatever its attributes. -/
theorem open_might (e : TRef) (he : Named e "details" ∨ Named e "dialog") (name : String)
    (hn : lower name = lower "open") (m : Option Matcher) (v : Option String) (flags : String) :
    Might lits e (.attr name m v flags) := Or.inl ⟨he, hn⟩

end

end SvelteStyle.Pkg17Styling04
