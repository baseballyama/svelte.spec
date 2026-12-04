/-
  Annex D.5 (SvelteStatic), row 02 and Annex C: `tag_invalid_name` (markup.name.invalid) for the
  tag names that the grammar accepts. The grammar of sec-elements-syntax reads any tag name up to
  white space, `/` or `>`, and `SvelteSyntax` reports `tag_invalid_name` only for an empty name;
  the other names that are neither IsValidElementName (sec-isvalidelementname) nor
  IsComponentName (sec-iscomponentname) are decided here, over the abstract syntax.

  The regular expressions of IsValidElementName are read code point by code point (`validName`)
  and stated as a proposition over the list of code points (`ValidName`), with the theorem
  `validName_iff`. The Unicode properties of IsComponentName (ID_Start, ID_Continue and the
  General_Category Lu) are oracles for the code points outside ASCII: `JsStatic.idStart`,
  `JsStatic.idContinue` and the side table of uppercase letters.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
-/
import SvelteStatic.Checks

namespace SvelteStatic.Unified

open SvelteCore

/-! ## IsValidElementName (sec-isvalidelementname) -/

/-- `[a-zA-Z]` (sec-isvalidelementname). -/
def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- `[a-zA-Z0-9]` (sec-isvalidelementname). -/
def isAlnum (c : Char) : Bool := isAlpha c || ('0' ≤ c && c ≤ '9')

/-- The class after the `-` of the third regular expression of sec-isvalidelementname:
    `[a-zA-Z0-9.\-_·À-ÖØ-öø-ͽͿ-῿‌-‍
    ‿-⁀⁰-↏Ⰰ-⿯、-퟿豈-﷏ﷰ-�
    \u{10000}-\u{EFFFF}]`. -/
def isPcen (c : Char) : Bool :=
  let n := c.toNat
  isAlnum c || c == '.' || c == '-' || c == '_' || n == 0xB7 ||
    (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x37D) ||
    (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) || (0x203F ≤ n && n ≤ 0x2040) ||
    (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
    (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- `[a-zA-Z][a-zA-Z0-9]*` (sec-isvalidelementname). -/
def simpleName : List Char → Bool
  | c :: cs => isAlpha c && cs.all isAlnum
  | [] => false

/-- `[a-zA-Z][a-zA-Z0-9-]*[a-zA-Z0-9]` (the local part of a name with a namespace prefix, sec-isvalidelementname). -/
def localName : List Char → Bool
  | c :: cs => isAlpha c && cs.length ≥ 1 && (cs.dropLast).all (fun d => isAlnum d || d == '-') &&
      (cs.getLast?.any isAlnum)
  | [] => false

/-- The code points before the first `x` and the rest from it (sec-isvalidelementname). -/
def splitFirst (x : Char) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if c = x then ([], c :: cs) else ((c :: (splitFirst x cs).1), (splitFirst x cs).2)

/-- The first regular expression of sec-isvalidelementname: `![a-zA-Z]+`. -/
def bangName : List Char → Bool
  | '!' :: r => !r.isEmpty && r.all isAlpha
  | _ => false

/-- The second regular expression of sec-isvalidelementname: a simple prefix, `:` and a local
    part. -/
def prefixedName (l : List Char) : Bool :=
  match splitFirst ':' l with
  | (p, ':' :: q) => simpleName p && localName q
  | _ => false

/-- The third regular expression of sec-isvalidelementname: a simple name, optionally followed by
    `-` and code points of `isPcen`. -/
def dashedName (l : List Char) : Bool :=
  match splitFirst '-' l with
  | (p, []) => simpleName p
  | (p, _ :: r) => simpleName p && r.all isPcen

/-- IsValidElementName(name) (sec-isvalidelementname), on the code points of the name: the
    first regular expression (`!` and letters), the second (one `:` between a simple prefix and a
    local part), or the third (a simple name, optionally followed by `-` and code points of
    `isPcen`). -/
def validName (l : List Char) : Bool := bangName l || prefixedName l || dashedName l

/-- IsValidElementName stated on the code points, independently of `validName`
    (sec-isvalidelementname): one of the three regular expressions matches the whole name. -/
def ValidName (l : List Char) : Prop :=
  (∃ r, l = '!' :: r ∧ r ≠ [] ∧ ∀ c ∈ r, isAlpha c = true) ∨
  (∃ p q, l = p ++ ':' :: q ∧ simpleName p = true ∧ localName q = true) ∨
  (simpleName l = true) ∨
  (∃ p r, l = p ++ '-' :: r ∧ simpleName p = true ∧ ∀ c ∈ r, isPcen c = true)

theorem simpleName_no (p : List Char) (c : Char) (hc : isAlnum c = false) (h : simpleName p = true) :
    c ∉ p := by
  intro hm
  cases p with
  | nil => cases h
  | cons a as =>
    simp only [simpleName, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [isAlnum, h.1] at hc
    · rw [h.2 c hm] at hc; cases hc

theorem splitFirst_split {l p q : List Char} {x : Char} (hp : ∀ c ∈ p, c ≠ x) :
    l = p ++ x :: q → splitFirst x l = (p, x :: q) := by
  intro h
  subst h
  induction p with
  | nil => simp [splitFirst]
  | cons a as ih =>
    have ha : a ≠ x := hp a (by simp)
    have := ih (fun c hc => hp c (by simp [hc]))
    simp [splitFirst, ha, this]

theorem splitFirst_none {l : List Char} {x : Char} (h : ∀ c ∈ l, c ≠ x) : splitFirst x l = (l, []) := by
  induction l with
  | nil => simp [splitFirst]
  | cons a as ih =>
    have ha : a ≠ x := h a (by simp)
    have := ih (fun c hc => h c (by simp [hc]))
    simp [splitFirst, ha, this]

theorem splitFirst_spec (l : List Char) (x : Char) :
    (∀ c ∈ (splitFirst x l).1, c ≠ x) ∧
      ((splitFirst x l).2 = [] ∨ ∃ q, (splitFirst x l).2 = x :: q) ∧
      l = (splitFirst x l).1 ++ (splitFirst x l).2 := by
  induction l with
  | nil => simp [splitFirst]
  | cons a as ih =>
    by_cases ha : a = x
    · subst ha
      simp [splitFirst]
    · simp only [splitFirst, ha, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, h2, by rw [List.cons_append, ← h3]⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact h1 c hc

/-- **`validName` is IsValidElementName** (sec-isvalidelementname): the executable reading of the
    three regular expressions holds exactly when one of them matches the whole name, as stated by
    `ValidName` with explicit decompositions of the name. -/
theorem bangName_iff (l : List Char) :
    bangName l = true ↔ ∃ r, l = '!' :: r ∧ r ≠ [] ∧ ∀ c ∈ r, isAlpha c = true := by
  constructor
  · intro h
    unfold bangName at h
    split at h
    · rename_i r
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true] at h
      exact ⟨r, rfl, h.1, h.2⟩
    · cases h
  · rintro ⟨r, rfl, h1, h2⟩
    simp only [bangName, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true]
    exact ⟨h1, h2⟩

theorem prefixedName_iff (l : List Char) :
    prefixedName l = true ↔ ∃ p q, l = p ++ ':' :: q ∧ simpleName p = true ∧
      localName q = true := by
  obtain ⟨_, _, c3⟩ := splitFirst_spec l ':'
  constructor
  · intro h
    unfold prefixedName at h
    split at h
    · rename_i p q hpq
      rw [hpq] at c3
      rw [Bool.and_eq_true] at h
      exact ⟨p, q, c3, h.1, h.2⟩
    · cases h
  · rintro ⟨p, q, rfl, hp, hq⟩
    have hp' : ∀ c ∈ p, c ≠ ':' := fun c hc h => simpleName_no p ':' (by decide) hp (h ▸ hc)
    unfold prefixedName
    rw [splitFirst_split hp' rfl]
    simp [hp, hq]

theorem dashedName_iff (l : List Char) :
    dashedName l = true ↔ simpleName l = true ∨
      ∃ p r, l = p ++ '-' :: r ∧ simpleName p = true ∧ ∀ c ∈ r, isPcen c = true := by
  obtain ⟨_, d2, d3⟩ := splitFirst_spec l '-'
  constructor
  · intro h
    unfold dashedName at h
    split at h
    · rename_i p hp
      left
      rw [hp, List.append_nil] at d3
      rw [d3]; exact h
    · rename_i p c r hp
      rcases d2 with h0 | ⟨q, hq⟩
      · rw [hp] at h0; cases h0
      · rw [hp] at hq
        injection hq with hc hr
        subst hc hr
        rw [hp] at d3
        rw [Bool.and_eq_true, List.all_eq_true] at h
        exact Or.inr ⟨p, r, d3, h.1, h.2⟩
  · rintro (h | ⟨p, r, rfl, hp, hr⟩)
    · have hl : ∀ c ∈ l, c ≠ '-' := fun c hc hx => simpleName_no l '-' (by decide) h (hx ▸ hc)
      unfold dashedName
      rw [splitFirst_none hl]
      exact h
    · have hp' : ∀ c ∈ p, c ≠ '-' := fun c hc h => simpleName_no p '-' (by decide) hp (h ▸ hc)
      unfold dashedName
      rw [splitFirst_split hp' rfl]
      simp only [Bool.and_eq_true, List.all_eq_true]
      exact ⟨hp, hr⟩

/-- **`validName` is IsValidElementName** (sec-isvalidelementname): the executable reading of the
    three regular expressions holds exactly when one of them matches the whole name, as stated by
    `ValidName` with explicit decompositions of the name. -/
theorem validName_iff (l : List Char) : validName l = true ↔ ValidName l := by
  unfold validName ValidName
  rw [Bool.or_eq_true, Bool.or_eq_true, bangName_iff, prefixedName_iff, dashedName_iff, or_assoc]

/-! ## IsComponentName (sec-iscomponentname) -/

/-- The oracles of IsComponentName for the code points outside ASCII (sec-external-unicode):
    ID_Start, ID_Continue and the General_Category Lu. -/
structure UniOracle where
  idStart : Nat → Bool
  idContinue : Nat → Bool
  upper : Nat → Bool

/-- `\p{Lu}` (sec-iscomponentname). -/
def UniOracle.isLu (u : UniOracle) (c : Char) : Bool :=
  if c.toNat < 128 then 'A' ≤ c && c ≤ 'Z' else u.upper c.toNat

/-- `\p{ID_Start}` (sec-iscomponentname). -/
def UniOracle.isIdStart (u : UniOracle) (c : Char) : Bool :=
  if c.toNat < 128 then isAlpha c else u.idStart c.toNat

/-- `[$‌‍\p{ID_Continue}]` (sec-iscomponentname). -/
def UniOracle.isIdPart (u : UniOracle) (c : Char) : Bool :=
  if c.toNat < 128 then isAlnum c || c == '_' || c == '$'
  else c.toNat == 0x200C || c.toNat == 0x200D || u.idContinue c.toNat

/-- IsComponentName(name) (sec-iscomponentname): an uppercase letter followed by identifier code
    points and `.`, or a dotted identifier path with at least one `.`. -/
def componentName (u : UniOracle) : List Char → Bool
  | [] => false
  | c :: cs =>
    (u.isLu c && cs.all (fun d => d == '.' || u.isIdPart d)) ||
    (u.isIdStart c &&
      (match (c :: cs).splitOn '.' with
       | p :: q :: qs => (p.drop 1).all u.isIdPart && (q :: qs).all (fun s => !s.isEmpty && s.all u.isIdPart)
       | _ => false))

/-- IsComponentName stated on the code points, independently of `componentName`
    (sec-iscomponentname): the name is either a code point of General_Category Lu followed by code
    points that are `.` or identifier parts (`$`, U+200C, U+200D, ID_Continue), or a code point of
    ID_Start followed by identifier parts, followed by one or more groups of `.` and one or more
    identifier parts (written with an explicit decomposition `c :: p ++ '.' :: g₁ ++ ... `). -/
def ComponentName (u : UniOracle) (l : List Char) : Prop :=
  (∃ c cs, l = c :: cs ∧ u.isLu c = true ∧ ∀ d ∈ cs, d = '.' ∨ u.isIdPart d = true) ∨
  (∃ c p gs, l = c :: p ++ gs.flatMap (fun g => '.' :: g) ∧ u.isIdStart c = true ∧
    (∀ d ∈ p, u.isIdPart d = true) ∧ gs ≠ [] ∧ ∀ g ∈ gs, g ≠ [] ∧ ∀ d ∈ g, u.isIdPart d = true)

theorem isIdPart_ne_dot (u : UniOracle) {d : Char} (h : u.isIdPart d = true) : d ≠ '.' := by
  rintro rfl
  unfold UniOracle.isIdPart at h
  simp only [show '.'.toNat < 128 from by decide, ↓reduceIte] at h
  revert h
  decide

theorem isIdStart_ne_dot (u : UniOracle) {d : Char} (h : u.isIdStart d = true) : d ≠ '.' := by
  rintro rfl
  unfold UniOracle.isIdStart at h
  simp only [show '.'.toNat < 128 from by decide, ↓reduceIte] at h
  revert h
  decide

theorem intercalate_dot (a : List Char) :
    ∀ gs : List (List Char), ['.'].intercalate (a :: gs) = a ++ gs.flatMap (fun g => '.' :: g)
  | [] => by simp
  | g :: gs => by
    rw [List.intercalate_cons_cons, intercalate_dot g gs]
    simp

/-- **`componentName` is IsComponentName** (sec-iscomponentname): the executable reading, which
    splits the name at every `.`, holds exactly when the name matches one of the two forms of the
    clause, stated by `ComponentName` with an explicit decomposition of the name. -/
theorem componentName_iff (u : UniOracle) (l : List Char) :
    componentName u l = true ↔ ComponentName u l := by
  unfold ComponentName
  cases l with
  | nil =>
    simp only [componentName, Bool.false_eq_true, false_iff]
    rintro (⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩) <;> cases h
  | cons c cs =>
    simp only [componentName, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    apply or_congr
    · constructor
      · rintro ⟨h1, h2⟩; exact ⟨c, cs, rfl, h1, h2⟩
      · rintro ⟨c', cs', h, h1, h2⟩
        cases h
        exact ⟨h1, h2⟩
    · constructor
      · rintro ⟨hs, hm⟩
        split at hm
        · rename_i p q qs hsp
          have hi := List.intercalate_splitOn (xs := c :: cs) '.'
          rw [hsp, intercalate_dot] at hi
          simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            List.isEmpty_eq_false_iff] at hm
          cases p with
          | nil =>
            simp only [List.nil_append, List.flatMap_cons, List.cons_append] at hi
            injection hi with h1
            exact absurd h1.symm (isIdStart_ne_dot u hs)
          | cons a p' =>
            simp only [List.cons_append] at hi
            injection hi with h1 h2
            subst h1
            refine ⟨a, p', q :: qs, by rw [← h2]; rfl, hs, ?_, by simp, ?_⟩
            · simpa using hm.1
            · intro g hg; exact hm.2 g hg
        · cases hm
      · rintro ⟨c, p, gs, h, hs, hp, hne, hg⟩
        injection h with h1 h2
        subst h1 h2
        refine ⟨hs, ?_⟩
        cases gs with
        | nil => exact absurd rfl hne
        | cons q qs =>
          have heq : c :: (p ++ (q :: qs).flatMap (fun g => '.' :: g)) =
              ['.'].intercalate ((c :: p) :: q :: qs) := by
            rw [intercalate_dot]; rfl
          have hsp : (c :: (p ++ (q :: qs).flatMap (fun g => '.' :: g))).splitOn '.' =
              (c :: p) :: q :: qs := by
            rw [heq]
            apply List.splitOn_intercalate
            · intro l hl hd
              rcases List.mem_cons.mp hl with rfl | hl
              · rcases List.mem_cons.mp hd with h | h
                · exact isIdStart_ne_dot u hs h.symm
                · exact isIdPart_ne_dot u (hp _ h) rfl
              · exact isIdPart_ne_dot u ((hg l hl).2 _ hd) rfl
            · simp
          simp only [List.append_eq]
          rw [hsp]
          simp only [List.drop_succ_cons, List.drop_zero, List.all_eq_true, Bool.and_eq_true,
            Bool.not_eq_true', List.isEmpty_eq_false_iff]
          exact ⟨hp, fun g hg' => hg g hg'⟩

/-! ## The rule -/

/-- The elements of the template, each with its span and tag name (sec-elements-syntax,
    sec-component-elements, sec-special-elements): the element nodes of every fragment that the
    walk of the analysis visits. -/
def templateElements (x : SvelteStatic.Ctx) : List Element :=
  x.visits.flatMap (fun v => v.nodes.filterMap (fun | .element e => some e | _ => none))

/-- markup.name.invalid: the elements whose tag name is neither IsValidElementName nor
    IsComponentName. -/
def tagInvalidSpans (u : UniOracle) (x : SvelteStatic.Ctx) : List Span :=
  (templateElements x).filterMap fun e =>
    if validName e.name.toList || componentName u e.name.toList then none else some e.span

/-- **`tag_invalid_name`** (markup.name.invalid): an element of a fragment that the walk visits is
    reported exactly when its tag name matches none of the regular expressions of
    IsValidElementName (stated by `ValidName`) and none of the forms of IsComponentName (stated by
    `ComponentName`). -/
theorem tagInvalid_iff (u : UniOracle) (x : SvelteStatic.Ctx) (sp : Span) :
    sp ∈ tagInvalidSpans u x ↔ ∃ v ∈ x.visits, ∃ e, Node.element e ∈ v.nodes ∧ e.span = sp ∧
      ¬ ValidName e.name.toList ∧ ¬ ComponentName u e.name.toList := by
  have hcn : ∀ l, componentName u l = false ↔ ¬ ComponentName u l := fun l => by
    rw [← componentName_iff]; simp
  unfold tagInvalidSpans templateElements
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hs⟩
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
    obtain ⟨n, hn, hne⟩ := List.mem_filterMap.mp he
    cases n <;> simp at hne
    rename_i e'
    subst hne
    simp only [Bool.or_eq_true, Option.ite_none_left_eq_some, not_or, Bool.not_eq_true,
      Option.some.injEq] at hs
    refine ⟨v, hv, e', hn, hs.2, fun hv' => ?_, (hcn _).mp hs.1.2⟩
    rw [(validName_iff _).mpr hv'] at hs
    exact Bool.noConfusion hs.1.1
  · rintro ⟨v, hv, e, hn, hs, hvn, hc⟩
    have hc := (hcn _).mpr hc
    refine ⟨e, List.mem_flatMap.mpr ⟨v, hv, List.mem_filterMap.mpr ⟨_, hn, rfl⟩⟩, ?_⟩
    have : validName e.name.toList = false := by
      cases h : validName e.name.toList
      · rfl
      · exact absurd ((validName_iff _).mp h) hvn
    simp [this, hc, hs]

end SvelteStatic.Unified
