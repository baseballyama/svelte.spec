/-
  Annex D.8 (SvelteStyle), work package 17-styling-09: keyframes in the effective style sheet
  (sec-css-keyframes-effective): which at-rules are keyframes at-rules and which declarations refer to them,
  the names of the at-rules, the references (css.keyframes.reference), the names that are not local
  (css.keyframes.unknown), global blocks (css.keyframes.global-block), vendor prefixes (css.keyframes.vendor),
  and the selectors in keyframes (css.keyframes.unused-exempt).

  The scoped keyframes names are implementation-defined. The theorems on tokens are for every choice `sk` of them that can be
  read back in a declaration (`Readable`): any prefix without a delimiter, quote, `\` or `/` (`readable_prefix`), so the names of the
  reference (`readable_reference`), and any names that are words (`readable_words`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling09

namespace SvelteStyle.Pkg17Styling09

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07

/-! ## Names of at-rules and properties -/

/-- The names of keyframes at-rules in lower case (sec-css-keyframes-static). -/
def kfNames : List String :=
  ["keyframes", "-webkit-keyframes", "-moz-keyframes", "-o-keyframes", "-ms-keyframes"]

/-- The properties in lower case whose values refer to keyframes (step 4 of sec-css-keyframes-effective). -/
def animProps : List String :=
  ["animation", "animation-name", "-webkit-animation", "-webkit-animation-name", "-moz-animation", "-moz-animation-name",
    "-o-animation", "-o-animation-name", "-ms-animation", "-ms-animation-name"]

theorem lower_keyframes : lower "keyframes" = "keyframes" := by
  apply String.toList_injective
  rw [lower, String.toList_map]
  decide

/-- **The keyframes at-rules** (css.keyframes.vendor) are those with one of the five names, in any letter case. -/
theorem isKeyframes_iff (n : String) : isKeyframes n = true ↔ lower n ∈ kfNames := by
  have h : ("-webkit-" ++ "keyframes" = "-webkit-keyframes") ∧ ("-moz-" ++ "keyframes" = "-moz-keyframes") ∧
      ("-o-" ++ "keyframes" = "-o-keyframes") ∧ ("-ms-" ++ "keyframes" = "-ms-keyframes") := by decide
  simp [isKeyframes, kfNames, h]

/-- **The declarations with references** (css.keyframes.reference) are those of `animation` and `animation-name`, with one of
    the four vendor prefixes or without, in any letter case. -/
theorem isAnimationProp_iff (p : String) : isAnimationProp p = true ↔ lower p ∈ animProps := by
  have h : ("-webkit-" ++ "animation" = "-webkit-animation") ∧ ("-moz-" ++ "animation" = "-moz-animation") ∧
      ("-o-" ++ "animation" = "-o-animation") ∧ ("-ms-" ++ "animation" = "-ms-animation") ∧
      ("-webkit-" ++ "animation-name" = "-webkit-animation-name") ∧ ("-moz-" ++ "animation-name" = "-moz-animation-name") ∧
      ("-o-" ++ "animation-name" = "-o-animation-name") ∧ ("-ms-" ++ "animation-name" = "-ms-animation-name") := by decide
  simp [isAnimationProp, vendorPrefixes, animProps, h, or_assoc]

/-- The conditional group at-rules, `@layer` and the other at-rules that sec-effective-style-sheet names, in any letter case,
    are not keyframes at-rules: `at_as_top` takes the rules out of them (css.scope.at-rules, css.scope.at-rules-other). -/
theorem conditional_not_kf (n : String) (h : lower n ∈ ["media", "supports", "layer", "container", "starting-style", "font-face",
    "import", "page", "charset", "namespace"]) : isKeyframes n = false := by
  cases hk : isKeyframes n with
  | false => rfl
  | true =>
    exfalso
    rw [isKeyframes_iff] at hk
    revert h hk
    generalize lower n = x
    intro h hk
    simp only [kfNames, List.mem_cons, List.not_mem_nil, or_false] at h hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

/-! ## Tokens of a rewritten value -/

theorem kfText_all {T : List (Char × KfMark)} (h : (kfText T).1 = true) :
    (kfText T).2.toList.map (·, KfMark.tok) = T ∧ T ≠ [] := by
  simp only [kfText, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
  refine ⟨?_, fun e => by rw [e] at h; simp at h⟩
  simp only [kfText, String.toList_ofList, List.map_map]
  conv => rhs; rw [← List.map_id T]
  apply List.map_congr_left
  intro x hx
  obtain ⟨c, k⟩ := x
  have := h.2 _ hx
  simp only at this
  subst this; rfl

section
variable (pre : String) (hpre : ∀ c ∈ pre.toList, kfClean c = true) (locals : List String)
include hpre

/-- Reading the rewritten value gives the rewritten marks (`kfMarks_rewrite` of `FullSheet`, for scoped names that are the
    local name after a prefix, and for all local names, also those that no reference can be equal to). -/
theorem marks_rewrite : ∀ (n : Nat) (cs : List Char) (m : KfMode), cs.length ≤ n → m.atStart = true →
      kfMarks m ((kfRewrite (pre ++ ·) locals (kfMarks m cs)).map (·.1)) = kfRewrite (pre ++ ·) locals (kfMarks m cs) := by
  intro n
  induction n with
  | zero =>
    intro cs m hn _
    have : cs = [] := by simpa using hn
    subst this
    simp [kfMarks, kfRewrite, tokSplit, joinToks, kfTokM, kfText]
  | succ n ih =>
    intro cs m hn hm
    obtain ⟨T, m', cs', h1, h2, h3, h4, h5⟩ := kfMarks_split cs m
    have hcs : kfMarks m cs = T ++ kfMarks m' cs' := by
      conv => lhs; rw [h1]
      exact h3 cs' rfl
    have key : ∀ (R : List Char) (LR : List (Char × KfMark)), R.head? = cs'.head? → kfMarks m' R = LR →
        kfMarks m ((kfTokM (pre ++ ·) locals T).map (·.1) ++ R) = kfTokM (pre ++ ·) locals T ++ LR := by
      intro R LR hR hL
      unfold kfTokM
      split
      · rename_i hk
        simp only [Bool.and_eq_true] at hk
        obtain ⟨hT, hTne⟩ := kfText_all hk.1
        have hmo : m = .out := by
          cases m <;> simp [KfMode.atStart] at hm
          · rfl
          all_goals
            exfalso
            cases T with
            | nil => exact hTne rfl
            | cons x T =>
              have hx := h2 x (List.mem_cons_self ..)
              have := h3 cs' rfl
              simp only [List.map_cons, List.cons_append, kfMarks, List.cons.injEq] at this
              rw [← this.1, kfStep_com _ _ _ rfl] at hx
              cases hx
        subst hmo
        have hchars : (kfText T).2.toList = T.map (·.1) := by simp [kfText]
        have hid : ((fun x => x.1) ∘ fun c => (c, KfMark.tok)) = (id : Char → Char) := rfl
        rw [String.toList_append, List.map_map, hid, List.map_id, List.append_assoc, kfMarks_clean _ _ hpre, List.map_append, hT,
          hchars, h3 R hR, hL, List.append_assoc]
      · rw [h3 R hR, hL]
    rw [hcs]
    rcases h4 with rfl | ⟨e, cs2, rfl, he⟩
    · simp only [kfMarks, List.append_nil]
      have hr : kfRewrite (pre ++ ·) locals T = kfTokM (pre ++ ·) locals T := by
        simp [kfRewrite, tokSplit_one kfSep T h2, joinToks]
      rw [hr]
      simpa using key [] [] rfl rfl
    · simp only [kfMarks]
      rw [kfRewrite_first (pre ++ ·) locals T _ _ h2 he]
      obtain ⟨hs1, hs2, -⟩ := kfStep_sep m' e cs2.head? he
      have hlen : cs2.length ≤ n := by
        have := congrArg List.length h1
        simp at this; omega
      have ih2 := ih cs2 (kfStep m' e cs2.head?).2 hlen hs1
      have hstep : kfStep m' e ((kfRewrite (pre ++ ·) locals (kfMarks (kfStep m' e cs2.head?).2 cs2)).map (·.1)).head? =
          kfStep m' e cs2.head? := by
        by_cases ho : (kfStep m' e cs2.head?).2 = .out
        · exact hs2 ho _
        · have hc : (kfStep m' e cs2.head?).2.inCom = true := by
            revert hs1 ho
            cases (kfStep m' e cs2.head?).2 <;> simp [KfMode.atStart, KfMode.inCom]
          have hh : ((kfRewrite (pre ++ ·) locals (kfMarks (kfStep m' e cs2.head?).2 cs2)).map (·.1)).head? =
              cs2.head? := by
            cases cs2 with
            | nil => simp [kfMarks, kfRewrite, tokSplit, joinToks, kfTokM, kfText]
            | cons x xs =>
              have := kfRewrite_first (pre ++ ·) locals [] (x, (kfStep (kfStep m' e (x :: xs).head?).2 x xs.head?).1)
                (kfMarks (kfStep (kfStep m' e (x :: xs).head?).2 x xs.head?).2 xs) (by simp)
                (kfStep_com _ _ _ hc)
              simp only [List.nil_append] at this
              simp only [kfMarks, this]
              simp [kfTokM, kfText]
          rw [hh]
      simp only [List.map_append, List.map_cons]
      refine key _ _ (by simp) ?_
      simp only [kfMarks, hstep, ih2]

/-- **The tokens of a rewritten value** (step 4 of sec-css-keyframes-effective): each token outside strings and comments that is
    a local keyframes name has the prefix, each other one is the same, and the delimiters and comments are the same, for
    every value and all local names. -/
theorem value_tokens (v : String) :
    kfTokens (kfValue (pre ++ ·) locals v) = (kfTokens v).map (kfTok (pre ++ ·) locals) ∧
      kfSeps (kfValue (pre ++ ·) locals v) = kfSeps v := by
  have hm := marks_rewrite pre hpre locals v.toList.length v.toList .out (Nat.le_refl _) rfl
  have hfree : ∀ t ∈ (tokSplit kfSep (kfMarks .out v.toList)).map (kfTokM (pre ++ ·) locals), ∀ c ∈ t, kfSep c = false := by
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨t0, ht0, rfl⟩ := ht
    exact kfTokM_free (pre ++ ·) locals t0 (tokSplit_free kfSep _ t0 ht0)
  obtain ⟨h1, h2⟩ := tokSplit_joinToks kfSep _ ((kfMarks .out v.toList).filter kfSep)
    (by simp [tokSplit_len]) hfree (fun e he => (List.mem_filter.mp he).2)
  constructor
  · simp only [kfTokens, kfValue, String.toList_ofList, hm]
    rw [kfRewrite, h1, List.map_map, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp]
    unfold kfTokM kfTok
    split
    · rename_i hk
      simp only [Bool.and_eq_true] at hk
      obtain ⟨hT, hne⟩ := kfText_all hk.1
      have hid : ((fun x => x.1) ∘ fun c => (c, KfMark.tok)) = (id : Char → Char) := rfl
      have hne2 : (kfText t).2.toList ≠ [] := fun e => hne (by rw [← hT, e]; rfl)
      have hall : ((pre ++ (kfText t).2).toList.map (·, KfMark.tok)).all (·.2 == .tok) = true := by simp
      have hem : ((pre ++ (kfText t).2).toList.map (·, KfMark.tok)).isEmpty = false := by
        rw [String.toList_append]
        cases h : (kfText t).2.toList with
        | nil => exact absurd h hne2
        | cons x xs => simp
      rw [kfText, hall, hem, List.map_map, hid, List.map_id, String.ofList_toList]; rfl
    · rfl
  · simp only [kfSeps, kfValue, String.toList_ofList, hm]
    rw [kfRewrite, h2]

end

/-- A value without a reference to a local keyframes name is unchanged, as text (css.keyframes.unknown). -/
theorem value_unknown (sk : String → String) (locals : List String) (v : String)
    (h : ∀ t ∈ kfTokens v, t.1 = true → t.2 ∉ locals) : kfValue sk locals v = v := by
  have : (tokSplit kfSep (kfMarks .out v.toList)).map (kfTokM sk locals) = tokSplit kfSep (kfMarks .out v.toList) := by
    conv => rhs; rw [← List.map_id (tokSplit kfSep (kfMarks .out v.toList))]
    apply List.map_congr_left
    intro t ht
    have := h (kfText t) (List.mem_map.mpr ⟨t, ht, rfl⟩)
    unfold kfTokM
    split
    · rename_i hk
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hk
      exact absurd hk.2 (this hk.1)
    · rfl
  simp only [kfValue, kfRewrite, this, joinToks_tokSplit, kfMarks_chars, String.ofList_toList]

/-! ## The at-rules of the effective style sheet -/

/-- An at-rule: its name, prelude and block. -/
abbrev AtR := String × String × Option (List Item)

/-- The at-rules of a style sheet that are not in a removed rule, at any depth and in order, each with whether it is in the
    block of a global block rule (sec-effective-style-sheet). The content of keyframes at-rules is not looked at. -/
def atsKept (used : List Nat) (g : Bool) : List Item → List (Bool × AtR)
  | [] => []
  | .rule sel block :: is =>
    (if !g && (usedOf used sel).isEmpty then [] else atsKept used (g || isGlobalBlockRule sel) block) ++ atsKept used g is
  | .at n p (some b) :: is => (g, n, p, some b) :: ((if isKeyframes n then [] else atsKept used g b) ++ atsKept used g is)
  | .at n p none :: is => (g, n, p, none) :: atsKept used g is
  | .decl _ _ :: is => atsKept used g is

/-- The at-rules of a style sheet of plain CSS, at any depth and in order. -/
def atsCss : List Item → List AtR
  | [] => []
  | .rule _ block :: is => atsCss block ++ atsCss is
  | .at n p (some b) :: is => (n, p, some b) :: ((if isKeyframes n then [] else atsCss b) ++ atsCss is)
  | .at n p none :: is => (n, p, none) :: atsCss is
  | .decl _ _ :: is => atsCss is

/-- The keyframes at-rules in a list of at-rules. -/
def isKfAt (a : AtR) : Bool := isKeyframes a.1

theorem atsCss_append (l2 : List Item) : ∀ l1 : List Item, atsCss (l1 ++ l2) = atsCss l1 ++ atsCss l2
  | [] => by simp [atsCss]
  | .rule sel block :: is => by simp only [List.cons_append, atsCss, atsCss_append l2 is, List.append_assoc]
  | .at n p (some b) :: is => by simp only [List.cons_append, atsCss, atsCss_append l2 is, List.append_assoc]
  | .at n p none :: is => by simp only [List.cons_append, atsCss, atsCss_append l2 is]
  | .decl p v :: is => by simp only [List.cons_append, atsCss, atsCss_append l2 is]

theorem lone_isGlobal {sel : List Cx} (h : isLoneGlobal sel = true) : isGlobalBlockRule sel = true := by
  unfold isLoneGlobal at h
  split at h
  · rfl
  · simp at h

theorem kfs_scope (sk : String → String) (L : List String) (env : Env) (m : Marks) : ∀ (l : List Item) (hp b g : Bool),
    (atsCss (scopeI env m hp b g (kfItems sk L g l))).filter isKfAt =
      ((atsKept m.used g l).filter fun a => isKfAt a.2).map fun (g', n, p, bl) => (n, kfEffName sk g' p, bl)
  | [], _, _, _ => by simp [scopeI, kfItems, atsKept, atsCss]
  | .rule sel block :: is, hp, b, g => by
    have h1 := kfs_scope sk L env m block
    have h2 := kfs_scope sk L env m is
    cases g with
    | true =>
      by_cases hl : isLoneGlobal sel = true <;> simp [kfItems, scopeI, atsKept, atsCss, atsCss_append, hl, h1, h2]
    | false =>
      by_cases hu : (usedOf m.used sel).isEmpty = true <;> by_cases hl : isLoneGlobal sel = true
      · simp [kfItems, scopeI, atsKept, hu, h2]
      · simp [kfItems, scopeI, atsKept, hu, h2]
      · have hg := lone_isGlobal hl
        simp [kfItems, scopeI, atsKept, atsCss_append, hu, hl, hg, h1, h2]
      · simp [kfItems, scopeI, atsKept, atsCss, hu, hl, h1, h2]
  | .at n p (some bl) :: is, hp, b, g => by
    have h1 := kfs_scope sk L env m bl
    have h2 := kfs_scope sk L env m is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, scopeI, atsKept, atsCss, hk, h1, h2, isKfAt]
  | .at n p none :: is, hp, b, g => by
    have h2 := kfs_scope sk L env m is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, scopeI, atsKept, atsCss, hk, h2, isKfAt]
  | .decl p v :: is, hp, b, g => by
    have h2 := kfs_scope sk L env m is
    simp [kfItems, scopeI, atsKept, atsCss, h2]

/-- **The keyframes of the effective style sheet** (steps 1 to 3 of sec-css-keyframes-effective): the keyframes at-rules that
    are not in a removed rule, in order, each with its name as written (`@-webkit-keyframes`), its effective keyframes
    name and its content unchanged. For all marks. -/
theorem kfs_eff (sk : String → String) (sheet : List Item) (m : Marks) :
    (atsCss (effSheet sk sheet m)).filter isKfAt =
      ((atsKept m.used false sheet).filter fun a => isKfAt a.2).map fun (g, n, p, bl) => (n, kfEffName sk g p, bl) :=
  kfs_scope sk _ _ m sheet false false false

theorem kf_mem {sk : String → String} {sheet : List Item} {m : Marks} {g : Bool} {n p : String} {bl : Option (List Item)}
    (hn : lower n ∈ kfNames) (h : (g, n, p, bl) ∈ atsKept m.used false sheet) :
    (n, kfEffName sk g p, bl) ∈ atsCss (effSheet sk sheet m) := by
  have : (n, kfEffName sk g p, bl) ∈ (atsCss (effSheet sk sheet m)).filter isKfAt := by
    rw [kfs_eff]
    exact List.mem_map.mpr ⟨(g, n, p, bl), List.mem_filter.mpr ⟨h, (isKeyframes_iff n).mpr hn⟩, rfl⟩
  exact (List.mem_filter.mp this).1

theorem kept_local {used : List Nat} {n p : String} {bl : Option (List Item)} (hn : isKeyframes n = true)
    (hp : startsWith' "-global-" (kfName p) = false) : ∀ (l : List Item) (g : Bool), (false, n, p, bl) ∈ atsKept used g l →
      kfName p ∈ localKfItems g l
  | [], g, h => by simp [atsKept] at h
  | .rule sel block :: is, g, h => by
    rw [atsKept, List.mem_append] at h
    rw [localKfItems, List.mem_append]
    rcases h with h | h
    · split at h
      · simp at h
      · exact Or.inl (kept_local hn hp block _ h)
    · exact Or.inr (kept_local hn hp is g h)
  | .at n' p' (some b) :: is, g, h => by
    rw [atsKept, List.mem_cons, List.mem_append] at h
    rw [localKfItems, List.mem_append, List.mem_append]
    rcases h with h | h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      left; left; simp [hn, hp]
    · split at h
      · simp at h
      · exact Or.inl (Or.inr (kept_local hn hp b g h))
    · exact Or.inr (kept_local hn hp is g h)
  | .at n' p' none :: is, g, h => by
    rw [atsKept, List.mem_cons] at h
    rw [localKfItems, List.mem_append, List.mem_append]
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      left; left; simp [hn, hp]
    · exact Or.inr (kept_local hn hp is g h)
  | .decl p' v :: is, g, h => by
    rw [atsKept] at h
    rw [localKfItems]
    exact kept_local hn hp is g h

/-- All at-rules of a style sheet, at any depth and in order, each with whether it is in the block of a global block rule. -/
def atsAll (g : Bool) : List Item → List (Bool × AtR)
  | [] => []
  | .rule sel block :: is => atsAll (g || isGlobalBlockRule sel) block ++ atsAll g is
  | .at n p (some b) :: is => (g, n, p, some b) :: (atsAll g b ++ atsAll g is)
  | .at n p none :: is => (g, n, p, none) :: atsAll g is
  | .decl _ _ :: is => atsAll g is

/-- **The local keyframes names** (sec-css-keyframes-static) are the names of the keyframes at-rules, at any depth and any place,
    that are not in the block of a global block rule and whose names do not begin with `-global-`. -/
theorem mem_local (k : String) : ∀ (l : List Item) (g : Bool), k ∈ localKfItems g l ↔
    ∃ n p bl, (false, n, p, bl) ∈ atsAll g l ∧ lower n ∈ kfNames ∧ startsWith' "-global-" (kfName p) = false ∧ kfName p = k
  | [], g => by simp [localKfItems, atsAll]
  | .rule sel block :: is, g => by
    simp only [localKfItems, atsAll, List.mem_append, mem_local k block, mem_local k is]
    constructor
    · rintro (⟨n, p, bl, h1, h2⟩ | ⟨n, p, bl, h1, h2⟩)
      · exact ⟨n, p, bl, Or.inl h1, h2⟩
      · exact ⟨n, p, bl, Or.inr h1, h2⟩
    · rintro ⟨n, p, bl, h1 | h1, h2⟩
      · exact Or.inl ⟨n, p, bl, h1, h2⟩
      · exact Or.inr ⟨n, p, bl, h1, h2⟩
  | .at n' p' (some b) :: is, g => by
    simp only [localKfItems, atsAll, List.mem_append, List.mem_cons, mem_local k b, mem_local k is, here]
    constructor
    · rintro ((⟨rfl, h2⟩ | ⟨n, p, bl, h1, h2⟩) | ⟨n, p, bl, h1, h2⟩)
      · exact ⟨n', p', some b, Or.inl rfl, h2⟩
      · exact ⟨n, p, bl, Or.inr (Or.inl h1), h2⟩
      · exact ⟨n, p, bl, Or.inr (Or.inr h1), h2⟩
    · rintro ⟨n, p, bl, h1 | h1 | h1, h2⟩
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨h1, rfl, rfl, -⟩ := h1
        exact Or.inl (Or.inl ⟨h1.symm, h2⟩)
      · exact Or.inl (Or.inr ⟨n, p, bl, h1, h2⟩)
      · exact Or.inr ⟨n, p, bl, h1, h2⟩
  | .at n' p' none :: is, g => by
    simp only [localKfItems, atsAll, List.mem_append, List.mem_cons, mem_local k is, here, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨rfl, h2⟩ | ⟨n, p, bl, h1, h2⟩)
      · exact ⟨n', p', none, Or.inl rfl, h2⟩
      · exact ⟨n, p, bl, Or.inr h1, h2⟩
    · rintro ⟨n, p, bl, h1 | h1, h2⟩
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨h1, rfl, rfl, -⟩ := h1
        exact Or.inl ⟨h1.symm, h2⟩
      · exact Or.inr ⟨n, p, bl, h1, h2⟩
  | .decl p v :: is, g => by simp only [localKfItems, atsAll, mem_local k is]
where
  here {n p : String} {g : Bool} : k ∈ (if isKeyframes n && !g && !startsWith' "-global-" (kfName p) then [kfName p] else []) ↔
      g = false ∧ lower n ∈ kfNames ∧ startsWith' "-global-" (kfName p) = false ∧ kfName p = k := by
    rw [← isKeyframes_iff]
    cases g <;> cases isKeyframes n <;> cases startsWith' "-global-" (kfName p) <;> simp [eq_comm]

/-! ## References -/

theorem animValues_append (l2 : List Item) : ∀ l1 : List Item, animValues (l1 ++ l2) = animValues l1 ++ animValues l2
  | [] => by simp [animValues]
  | .rule sel block :: is => by simp only [List.cons_append, animValues, animValues_append l2 is, List.append_assoc]
  | .at n p (some b) :: is => by simp only [List.cons_append, animValues, animValues_append l2 is, List.append_assoc]
  | .at n p none :: is => by simp only [List.cons_append, animValues, animValues_append l2 is, List.append_assoc]
  | .decl p v :: is => by simp only [List.cons_append, animValues, animValues_append l2 is, List.append_assoc]

theorem anim_scope (sk : String → String) (L : List String) (env : Env) (m : Marks) : ∀ (l : List Item) (hp b g k : Bool),
    animValues (scopeI env m hp b g (kfItems sk L k l)) = (animValues (keptI m.used g l)).map (kfValue sk L)
  | [], _, _, _, _ => by simp [scopeI, kfItems, keptI, animValues]
  | .rule sel block :: is, hp, b, g, k => by
    have h1 := anim_scope sk L env m block
    have h2 := anim_scope sk L env m is
    cases g with
    | true => by_cases hl : isLoneGlobal sel = true <;> simp [kfItems, scopeI, keptI, hl, animValues, animValues_append, h1, h2]
    | false =>
      by_cases hu : (usedOf m.used sel).isEmpty = true <;> by_cases hl : isLoneGlobal sel = true <;>
        simp [kfItems, scopeI, keptI, hu, hl, animValues, animValues_append, h1, h2]
  | .at n p (some bl) :: is, hp, b, g, k => by
    have h1 := anim_scope sk L env m bl
    have h2 := anim_scope sk L env m is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, scopeI, keptI, animValues, hk, h1, h2]
  | .at n p none :: is, hp, b, g, k => by
    have h2 := anim_scope sk L env m is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, scopeI, keptI, animValues, hk, h2]
  | .decl p v :: is, hp, b, g, k => by
    have h2 := anim_scope sk L env m is
    by_cases hk : isAnimationProp p = true <;> simp [kfItems, scopeI, keptI, animValues, hk, h2]

/-- The values of the `animation` and `animation-name` declarations (`isAnimationProp_iff`) of the effective style sheet, in order:
    those of the style sheet that are not in a removed rule, rewritten (step 4 of sec-css-keyframes-effective). -/
theorem anim_eff (sk : String → String) (sheet : List Item) (m : Marks) :
    animValues (effSheet sk sheet m) = (animValues (keptI m.used false sheet)).map (kfValue sk (localKeyframes sheet)) :=
  anim_scope sk _ _ m sheet false false false false

/-- The scoped keyframes names `sk` of the local names `L` can be read back in the values of `animation` and `animation-name`
    declarations: in the rewritten value each token that is a local name is its scoped name, each other token is the same,
    and what is between the tokens is the same (step 4 of sec-css-keyframes-effective). The names themselves are
    implementation-defined; `readable_prefix`, `readable_reference` and `readable_words` say which ones can be read back. -/
def Readable (sk : String → String) (L : List String) : Prop :=
  ∀ v, kfTokens (kfValue sk L v) = (kfTokens v).map (kfTok sk L) ∧ kfSeps (kfValue sk L v) = kfSeps v

/-- The written name after a prefix without delimiters, quotes, `\` and `/`, for all local names. -/
theorem readable_prefix (pre : String) (hpre : ∀ c ∈ pre.toList, kfClean c = true) (L : List String) : Readable (pre ++ ·) L :=
  value_tokens pre hpre L

/-- The names of the reference, with a hash without delimiters, quotes, `\` and `/`. -/
theorem readable_reference (h : String) (hh : ∀ c ∈ h.toList, kfClean c = true) (L : List String) : Readable (kfScopedName h) L := by
  have hs : kfScopedName h = (("svelte-" ++ h ++ "-") ++ ·) := by
    funext p; simp only [kfScopedName, String.append_assoc]
  rw [hs]
  refine readable_prefix _ (fun c hc => ?_) L
  simp only [String.toList_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · revert c; decide
  · exact hh c hc
  · revert c; decide

/-- Any names that are words, however they are made. -/
theorem readable_words (sk : String → String) (L : List String) (h : ∀ k ∈ L, KfWord (sk k)) : Readable sk L :=
  fun v => kfValue_tokens sk L v h

section
variable (sk : String → String) (sheet : List Item) (hr : Readable sk (localKeyframes sheet)) (m : Marks)

include hr in
/-- The `i`-th `animation` or `animation-name` declaration of the effective style sheet against the one of the style sheet: the
    tokens are rewritten one by one, and what is between them is the same (step 4 of sec-css-keyframes-effective). -/
theorem anim_tokens (i : Nat) {v : String} (hv : (animValues (keptI m.used false sheet))[i]? = some v) :
    ∃ v', (animValues (effSheet sk sheet m))[i]? = some v' ∧ kfSeps v' = kfSeps v ∧
      kfTokens v' = (kfTokens v).map (kfTok sk (localKeyframes sheet)) := by
  exact ⟨kfValue sk (localKeyframes sheet) v, by rw [anim_eff, List.getElem?_map, hv]; rfl, (hr v).2, (hr v).1⟩

include hr in
/-- css.keyframes.reference, for every local keyframes name `k` (`mem_local`), also one whose at-rule is in a removed rule: a token
    `k` of an `animation` or `animation-name` declaration is the scoped keyframes name in the effective style sheet. -/
theorem kf_reference_local {k : String} (hk : k ∈ localKeyframes sheet) {i j : Nat} {v : String}
    (hv : (animValues (keptI m.used false sheet))[i]? = some v) (ht : (kfTokens v)[j]? = some (true, k)) :
    ∃ v', (animValues (effSheet sk sheet m))[i]? = some v' ∧ (kfTokens v')[j]? = some (true, sk k) := by
  obtain ⟨v', h1, -, h3⟩ := anim_tokens sk sheet hr m i hv
  refine ⟨v', h1, ?_⟩
  rw [h3, List.getElem?_map, ht]
  simp [kfTok, hk]

include hr in
/-- **css.keyframes.reference.** Let a keyframes at-rule (`isKeyframes_iff`: with or without a vendor prefix, in any letter case)
    with the name `k`, not beginning with `-global-`, be outside the global blocks and not in a removed rule, at any place of
    the style sheet: before or after the declaration, in other at-rules or rules. Let the `j`-th token of the
    `i`-th `animation` or `animation-name` declaration (`isAnimationProp_iff`; in any kept rule, global ones included) be `k`
    (`kfTokens`: the tokens end at white space, `,`, `;`, `}`, an unescaped `!` and comments; `kfTokens_adjacent`). Then in
    the effective style sheet that token is the scoped keyframes name, and this is the name of the at-rule there. -/
theorem kf_reference {n p : String} {bl : Option (List Item)} (hn : lower n ∈ kfNames)
    (hat : (false, n, p, bl) ∈ atsKept m.used false sheet) (hp : startsWith' "-global-" (kfName p) = false)
    {i j : Nat} {v : String} (hv : (animValues (keptI m.used false sheet))[i]? = some v)
    (ht : (kfTokens v)[j]? = some (true, kfName p)) :
    (∃ v', (animValues (effSheet sk sheet m))[i]? = some v' ∧
      (kfTokens v')[j]? = some (true, sk (kfName p))) ∧
    (n, sk (kfName p), bl) ∈ atsCss (effSheet sk sheet m) := by
  constructor
  · exact kf_reference_local sk sheet hr m (kept_local ((isKeyframes_iff n).mpr hn) hp sheet false hat) hv ht
  · have := kf_mem (sk := sk) hn hat
    rwa [kfEffName, hp] at this

include hr in
/-- **css.keyframes.unknown.** A token of an `animation` or `animation-name` declaration that is not a local keyframes name
    (or is a string) is the same token, at the same place, in the effective style sheet. -/
theorem kf_unknown {i j : Nat} {v : String} (hv : (animValues (keptI m.used false sheet))[i]? = some v) {s : Bool} {t : String}
    (ht : (kfTokens v)[j]? = some (s, t)) (hl : s = false ∨ t ∉ localKeyframes sheet) :
    ∃ v', (animValues (effSheet sk sheet m))[i]? = some v' ∧ (kfTokens v')[j]? = some (s, t) := by
  obtain ⟨v', h1, -, h3⟩ := anim_tokens sk sheet hr m i hv
  refine ⟨v', h1, ?_⟩
  rw [h3, List.getElem?_map, ht]
  rcases hl with hl | hl <;> simp [kfTok, hl]

/-- css.keyframes.unknown, for a whole declaration: without a token that is a local keyframes name, its value is unchanged. -/
theorem kf_unknown_value {i : Nat} {v : String} (hv : (animValues (keptI m.used false sheet))[i]? = some v)
    (hl : ∀ t ∈ kfTokens v, t.1 = true → t.2 ∉ localKeyframes sheet) :
    (animValues (effSheet sk sheet m))[i]? = some v := by
  rw [anim_eff, List.getElem?_map, hv, Option.map_some, value_unknown _ _ _ hl]

include hr in
/-- **css.keyframes.global-block.** A keyframes at-rule in the block of a global block rule whose name `k` does not begin
    with `-global-` has the name `k` in the effective style sheet, with its content, also if `k` is a local keyframes name; and
    unless it is one, every reference to `k` stays a reference to `k`. -/
theorem kf_global_block {n p : String} {bl : Option (List Item)} (hn : lower n ∈ kfNames)
    (hat : (true, n, p, bl) ∈ atsKept m.used false sheet) (hp : startsWith' "-global-" (kfName p) = false) :
    (n, kfName p, bl) ∈ atsCss (effSheet sk sheet m) ∧
    (kfName p ∉ localKeyframes sheet → ∀ (i j : Nat) (v : String), (animValues (keptI m.used false sheet))[i]? = some v →
      (kfTokens v)[j]? = some (true, kfName p) →
      ∃ v', (animValues (effSheet sk sheet m))[i]? = some v' ∧ (kfTokens v')[j]? = some (true, kfName p)) := by
  constructor
  · have := kf_mem (sk := sk) hn hat
    rwa [kfEffName, hp] at this
  · intro hl i j v hv ht
    exact kf_unknown sk sheet hr m hv ht (Or.inr hl)

include hr in
/-- **css.keyframes.vendor.** Two at-rules outside the global blocks with the same prelude, one named `keyframes` and the other
    with a vendor prefix or in other letter cases, get the same name in the effective style sheet, the scoped keyframes
    name, which differs from the written one (`hne`, step 2; `kfScopedName_ne` for the reference); and with the one alone, references are rewritten as with the other
    (`kfTok` replaces the token). -/
theorem kf_vendor {n p : String} {bl : Option (List Item)} (hn : lower n ∈ kfNames)
    (hat : (false, n, p, bl) ∈ atsKept m.used false sheet) (hp : startsWith' "-global-" (kfName p) = false)
    (hne : ∀ k ∈ localKeyframes sheet, sk k ≠ k) :
    (n, sk (kfName p), bl) ∈ atsCss (effSheet sk sheet m) ∧
    sk (kfName p) ≠ kfName p ∧
    (∀ (bl' : Option (List Item)), (false, "keyframes", p, bl') ∈ atsKept m.used false sheet →
      ("keyframes", sk (kfName p), bl') ∈ atsCss (effSheet sk sheet m)) ∧
    ∀ (i j : Nat) (v : String), (animValues (keptI m.used false sheet))[i]? = some v →
      (kfTokens v)[j]? = some (true, kfName p) →
      ∃ v', (animValues (effSheet sk sheet m))[i]? = some v' ∧
        (kfTokens v')[j]? = some (true, sk (kfName p)) := by
  have hm := fun {n' : String} {bl' : Option (List Item)} (hn' : lower n' ∈ kfNames)
    (hat' : (false, n', p, bl') ∈ atsKept m.used false sheet) => kf_mem (sk := sk) hn' hat'
  simp only [kfEffName, hp, Bool.false_eq_true, ↓reduceIte] at hm
  exact ⟨hm hn hat, hne _ (kept_local ((isKeyframes_iff n).mpr hn) hp sheet false hat), fun bl' h' => hm (by rw [lower_keyframes]; simp [kfNames]) h',
    fun i j v hv ht => (kf_reference sk sheet hr m hn hat hp hv ht).1⟩

end

/-! ## The selectors inside keyframes -/

/-- The numbers of all complex selectors of the items, also in arguments and in keyframes. -/
def cxIds (l : List Item) : List Nat := (occItems { afterBlock := [], staticMarks := false } [] l).map (·.c.id)

/-- The numbers of the complex selectors inside keyframes at-rules (`from`, `to`, percentages). -/
def kfIds : List Item → List Nat
  | [] => []
  | .rule _ block :: is => kfIds block ++ kfIds is
  | .at n _ (some b) :: is => (if isKeyframes n then cxIds b else kfIds b) ++ kfIds is
  | _ :: is => kfIds is

/-- The positions of the complex selectors are different, and none is 0 (`Distinct`, sec-style-sheet-abstract-syntax). -/
def Numbered (sheet : List Item) : Prop := (0 :: cxIds sheet).Nodup

instance (sheet : List Item) : Decidable (Numbered sheet) := inferInstanceAs (Decidable (List.Nodup _))

theorem occ_ids (env env' : Env) : ∀ (n : Nat),
    (∀ l : List Cx, sizeOf l < n → ∀ rc rc' path path' x x', (occL env rc path x l).map (·.c.id) = (occL env' rc' path' x' l).map (·.c.id)) ∧
    (∀ l : List Rel, sizeOf l < n → ∀ rc rc' path path' x x', (occR env rc path x l).map (·.c.id) = (occR env' rc' path' x' l).map (·.c.id)) ∧
    (∀ l : List Simple, sizeOf l < n → ∀ rc rc' path path' x x', (occS env rc path x l).map (·.c.id) = (occS env' rc' path' x' l).map (·.c.id)) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro l h <;> omega
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro l hn rc rc' path path' x x'
      cases l with
      | nil => simp [occL]
      | cons c cs =>
        obtain ⟨i, rels⟩ := c
        simp only [List.cons.sizeOf_spec, Cx.mk.sizeOf_spec] at hn
        simp only [occL, List.map_append, List.map_cons, List.cons_append]
        rw [i2 rels (by omega) rc rc' path path' x x', i1 cs (by omega) rc rc' path path' x x']
    · intro l hn rc rc' path path' x x'
      cases l with
      | nil => simp [occR]
      | cons r rs =>
        obtain ⟨i, k, sels⟩ := r
        simp only [List.cons.sizeOf_spec, Rel.mk.sizeOf_spec] at hn
        simp only [occR, List.map_append]
        rw [i3 sels (by omega) rc rc' path path' _ _, i2 rs (by omega) rc rc' path path' x x']
    · intro l hn rc rc' path path' x x'
      match l with
      | [] => simp [occS]
      | .pc nm (some a) :: ss =>
        simp only [List.cons.sizeOf_spec, Simple.pc.sizeOf_spec, Option.some.sizeOf_spec] at hn
        simp only [occS, List.map_append]
        rw [i1 a (by omega) rc rc' (nm :: path) (nm :: path') _ _, i3 ss (by omega) rc rc' path path' x x']
      | .pe nm (some a) :: ss =>
        simp only [List.cons.sizeOf_spec, Simple.pe.sizeOf_spec, Option.some.sizeOf_spec] at hn
        simp only [occS, List.map_append]
        rw [i1 a (by omega) rc rc' _ _ _ _, i3 ss (by omega) rc rc' path path' x x']
      | .pc _ none :: ss | .pe _ none :: ss | .nest :: ss | .type .. :: ss | .id _ :: ss | .cls _ :: ss
      | .attr .. :: ss | .nth _ :: ss | .pct _ :: ss | .scope :: ss =>
        simp only [List.cons.sizeOf_spec] at hn
        simp only [occS]
        exact i3 ss (by omega) rc rc' path path' x x'

theorem occItems_ids (env env' : Env) : ∀ (l : List Item) (rc rc' : RCtx),
    (occItems env rc l).map (·.c.id) = (occItems env' rc' l).map (·.c.id)
  | [], _, _ => by simp [occItems]
  | .rule sel block :: is, rc, rc' => by
    simp only [occItems, List.map_append]
    rw [(occ_ids env env' (sizeOf sel + 1)).1 sel (Nat.lt_succ_self _) (sel :: rc) (sel :: rc') [] [] false false,
      occItems_ids env env' block (sel :: rc) (sel :: rc'), occItems_ids env env' is rc rc']
  | .at n p (some b) :: is, rc, rc' => by
    simp only [occItems, List.map_append]
    rw [occItems_ids env env' b rc rc', occItems_ids env env' is rc rc']
  | .at n p none :: is, rc, rc' => by simp only [occItems]; exact occItems_ids env env' is rc rc'
  | .decl p v :: is, rc, rc' => by simp only [occItems]; exact occItems_ids env env' is rc rc'

theorem cxIds_rule (sel : List Cx) (block is : List Item) : cxIds (.rule sel block :: is) =
    (occL { afterBlock := [], staticMarks := false } [sel] [] false sel).map (·.c.id) ++ cxIds block ++ cxIds is := by
  simp only [cxIds, occItems, List.map_append]
  rw [occItems_ids _ _ block [sel] []]

theorem cxIds_at (n p : String) (b is : List Item) : cxIds (.at n p (some b) :: is) = cxIds b ++ cxIds is := by
  simp only [cxIds, occItems, List.map_append]

theorem kfIds_sub : ∀ (l : List Item) (i : Nat), i ∈ kfIds l → i ∈ cxIds l
  | [], _, h => by simp [kfIds] at h
  | .rule sel block :: is, i, h => by
    rw [kfIds, List.mem_append] at h
    rw [cxIds_rule, List.mem_append, List.mem_append]
    exact h.elim (fun h => Or.inl (Or.inr (kfIds_sub block i h))) fun h => Or.inr (kfIds_sub is i h)
  | .at n p (some b) :: is, i, h => by
    rw [kfIds, List.mem_append] at h
    rw [cxIds_at, List.mem_append]
    refine h.elim (fun h => Or.inl ?_) fun h => Or.inr (kfIds_sub is i h)
    split at h
    · exact h
    · exact kfIds_sub b i h
  | .at n p none :: is, i, h => by
    rw [kfIds] at h <;> try simp
    have := kfIds_sub is i h
    rwa [cxIds, occItems] <;> simp
  | .decl p v :: is, i, h => by
    rw [kfIds] at h <;> try simp
    have := kfIds_sub is i h
    rwa [cxIds, occItems] <;> simp

theorem wItems_cxIds (used : List Nat) (l : List Item) (i : Nat) (h : i ∈ wItems used l) : i ∈ cxIds l :=
  (wItems_sub _ used l []).subset h

theorem w_not_kf (used : List Nat) : ∀ (l : List Item), (cxIds l).Nodup → ∀ i ∈ wItems used l, i ∉ kfIds l
  | [], _, i, h => by simp [wItems] at h
  | .rule sel block :: is, hd, i, h => by
    rw [cxIds_rule] at hd
    have hd1 := (List.nodup_append.mp hd).1
    have hd2 := (List.nodup_append.mp hd).2.1
    rw [wItems, List.mem_append, List.mem_append] at h
    rw [kfIds, List.mem_append]
    have hb : i ∈ (if isGlobalBlockRule sel then [] else wItems used block) → i ∈ wItems used block := by
      intro h; split at h
      · simp at h
      · exact h
    have hs : i ∈ wL used none sel → i ∈ (occL { afterBlock := [], staticMarks := false } [sel] [] false sel).map (·.c.id) :=
      fun h => (wL_sub _ used [sel] sel none [] false).subset h
    rintro (hk | hk)
    · rcases h with (h | h) | h
      · exact nodup_apart hd1 (hs h) (kfIds_sub block i hk)
      · exact w_not_kf used block (List.nodup_append.mp hd1).2.1 i (hb h) hk
      · exact nodup_apart hd (List.mem_append_right _ (kfIds_sub block i hk)) (wItems_cxIds used is i h)
    · rcases h with (h | h) | h
      · exact nodup_apart hd (List.mem_append_left _ (hs h)) (kfIds_sub is i hk)
      · exact nodup_apart hd (List.mem_append_right _ (wItems_cxIds used block i (hb h))) (kfIds_sub is i hk)
      · exact w_not_kf used is hd2 i h hk
  | .at n p (some b) :: is, hd, i, h => by
    rw [cxIds_at] at hd
    have hd1 := (List.nodup_append.mp hd).1
    have hd2 := (List.nodup_append.mp hd).2.1
    rw [wItems, List.mem_append] at h
    rw [kfIds, List.mem_append]
    by_cases hk : isKeyframes n = true
    · simp only [hk, ↓reduceIte, List.not_mem_nil, false_or] at h ⊢
      rintro (hi | hi)
      · exact nodup_apart hd hi (wItems_cxIds used is i h)
      · exact w_not_kf used is hd2 i h hi
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rintro (hi | hi) <;> rcases h with h | h
      · exact w_not_kf used b hd1 i h hi
      · exact nodup_apart hd (kfIds_sub b i hi) (wItems_cxIds used is i h)
      · exact nodup_apart hd (wItems_cxIds used b i h) (kfIds_sub is i hi)
      · exact w_not_kf used is hd2 i h hi
  | .at n p none :: is, hd, i, h => by
    rw [wItems] at h <;> try simp
    rw [kfIds] <;> try simp
    rw [cxIds, occItems] at hd <;> try simp
    exact w_not_kf used is hd i h
  | .decl p v :: is, hd, i, h => by
    rw [wItems] at h <;> try simp
    rw [kfIds] <;> try simp
    rw [cxIds, occItems] at hd <;> try simp
    exact w_not_kf used is hd i h

/-! ## At-rules outside of rules -/

/-- The at-rules that are in no rule, except in lone global blocks (`lone`; none in plain CSS), at any depth of other at-rules
    and in order: the names and preludes of the at-rules around them, the name, the prelude (left out for keyframes)
    and the content of keyframes. -/
def outer (lone : List Cx → Bool) (A : List (String × String)) : List Item → List (List (String × String) × AtR)
  | [] => []
  | .rule sel block :: is => (if lone sel then outer lone A block else []) ++ outer lone A is
  | .at n p (some b) :: is =>
    (if isKeyframes n then [(A, n, "", some b)] else (A, n, p, none) :: outer lone (A ++ [(n, p)]) b) ++ outer lone A is
  | .at n p none :: is => (A, n, (if isKeyframes n then "" else p), none) :: outer lone A is
  | .decl _ _ :: is => outer lone A is

theorem outer_append (lone : List Cx → Bool) (A : List (String × String)) (l2 : List Item) : ∀ l1 : List Item,
    outer lone A (l1 ++ l2) = outer lone A l1 ++ outer lone A l2
  | [] => by simp [outer]
  | .rule sel block :: is => by simp only [List.cons_append, outer, outer_append lone A l2 is, List.append_assoc]
  | .at n p (some b) :: is => by simp only [List.cons_append, outer, outer_append lone A l2 is, List.append_assoc]
  | .at n p none :: is => by simp only [List.cons_append, outer, outer_append lone A l2 is]
  | .decl p v :: is => by simp only [List.cons_append, outer, outer_append lone A l2 is]

/-- Every lone global block is used. -/
def loneUsed (used : List Nat) : List Item → Bool
  | [] => true
  | .rule sel block :: is => ((!isLoneGlobal sel || !(usedOf used sel).isEmpty) && loneUsed used block) && loneUsed used is
  | .at _ _ (some b) :: is => loneUsed used b && loneUsed used is
  | _ :: is => loneUsed used is

theorem loneUsed_of (env : Env) (used : List Nat) : ∀ (l : List Item) (rc : RCtx),
    (∀ o ∈ occItems env rc l, o.c.rels.all (isGlobalish env) = true → o.c.id ∈ used) → loneUsed used l = true
  | [], _, _ => by simp [loneUsed]
  | .rule sel block :: is, rc, h => by
    rw [loneUsed, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, loneUsed_of env used block (sel :: rc) fun o ho => h o (by
      rw [occItems]; exact List.mem_append_left _ (List.mem_append_right _ ho))⟩, loneUsed_of env used is rc fun o ho => h o (by rw [occItems]; exact List.mem_append_right _ ho)⟩
    cases hl : isLoneGlobal sel with
    | false => rfl
    | true =>
      unfold isLoneGlobal at hl
      split at hl
      · rename_i i j k
        have := h ⟨_ :: rc, [], false, ⟨i, [⟨j, k, [.pc "global" none]⟩]⟩⟩
          (by rw [occItems]; exact List.mem_append_left _ (List.mem_append_left _ (by rw [occL]; exact List.mem_cons_self ..)))
          (by simp [isGlobalish, Rel.isGlobal, selsGlobal])
        simp only at this
        simp [usedOf, this]
      · simp at hl
  | .at n p (some b) :: is, rc, h => by
    rw [loneUsed, Bool.and_eq_true]
    exact ⟨loneUsed_of env used b rc fun o ho => h o (by rw [occItems]; exact List.mem_append_left _ ho),
      loneUsed_of env used is rc fun o ho => h o (by rw [occItems]; exact List.mem_append_right _ ho)⟩
  | .at n p none :: is, rc, h => by
    rw [loneUsed] <;> try simp
    exact loneUsed_of env used is rc fun o ho => h o (by rw [occItems] <;> simp_all)
  | .decl p v :: is, rc, h => by
    rw [loneUsed] <;> try simp
    exact loneUsed_of env used is rc fun o ho => h o (by rw [occItems] <;> simp_all)

/-- The analysis marks every lone global block as used (css.unused.global). -/
theorem lone_marks (P : AParams) (sheet : List Item) (t : List Node) : loneUsed (pruneU P sheet t).used sheet = true := by
  refine loneUsed_of (envOf sheet false) _ sheet [] fun o ho hg => ?_
  exact (global_not_reported ho fun r hr => by
    have := List.all_eq_true.mp hg r hr
    rwa [isGlobalish, Bool.or_eq_true] at this).1

theorem outer_scope (sk : String → String) (L : List String) (env : Env) (m : Marks) : ∀ (l : List Item) (hp b g k : Bool)
    (A : List (String × String)), (g = true ∨ loneUsed m.used l = true) →
      outer (fun _ => false) A (scopeI env m hp b g (kfItems sk L k l)) = outer isLoneGlobal A l
  | [], _, _, _, _, _, _ => by simp [scopeI, kfItems, outer]
  | .rule sel block :: is, hp, b, g, k, A, h => by
    have h1 := fun hp b k => outer_scope sk L env m block hp b true k A (Or.inl rfl)
    have h2 := fun hp b k => outer_scope sk L env m is hp b g k A
      (h.imp id fun h => by rw [loneUsed, Bool.and_eq_true] at h; exact h.2)
    cases g with
    | true => by_cases hl : isLoneGlobal sel = true <;> simp [kfItems, scopeI, outer, outer_append, hl, h1, h2]
    | false =>
      rcases h with h | h
      · simp at h
      rw [loneUsed, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
      by_cases hl : isLoneGlobal sel = true
      · have hu := h.1.1.resolve_left (by simp [hl])
        simp [kfItems, scopeI, outer, outer_append, hl, hu, h1, h2]
      · by_cases hu : (usedOf m.used sel).isEmpty = true <;> simp [kfItems, scopeI, outer, hl, hu, h2]
  | .at n p (some bl) :: is, hp, b, g, k, A, h => by
    have h1 := fun hp b k A => outer_scope sk L env m bl hp b g k A
      (h.imp id fun h => by rw [loneUsed, Bool.and_eq_true] at h; exact h.1)
    have h2 := fun hp b k => outer_scope sk L env m is hp b g k A
      (h.imp id fun h => by rw [loneUsed, Bool.and_eq_true] at h; exact h.2)
    by_cases hk : isKeyframes n = true <;> simp [kfItems, scopeI, outer, hk, h1, h2]
  | .at n p none :: is, hp, b, g, k, A, h => by
    have h2 := fun hp b k => outer_scope sk L env m is hp b g k A (h.imp id fun h => by rw [loneUsed] at h <;> simp_all)
    by_cases hk : isKeyframes n = true <;> simp [kfItems, scopeI, outer, hk, h2]
  | .decl p v :: is, hp, b, g, k, A, h => by
    have h2 := fun hp b k => outer_scope sk L env m is hp b g k A (h.imp id fun h => by rw [loneUsed] at h <;> simp_all)
    simp [kfItems, scopeI, outer, h2]

/-- **css.scope.at-rules-other, css.keyframes.unused-exempt: no at-rule outside of rules is removed.** Whatever the template is, the
    effective style sheet has every at-rule of the style sheet that is in no rule (or only in lone global blocks), in the
    same order, in the same at-rules, with the same name and prelude (`kfs_eff` for the names of keyframes), and
    keyframes at-rules with the same content. -/
theorem outer_kept (sk : String → String) (P : AParams) (sheet : List Item) (t : List Node) :
    outer (fun _ => false) [] (effSheet sk sheet (pruneU P sheet t)) = outer isLoneGlobal [] sheet :=
  outer_scope sk _ _ _ sheet false false false false [] (Or.inr (lone_marks P sheet t))

/-- **css.keyframes.unused-exempt.** No selector inside a keyframes at-rule (with or without a vendor prefix, in any letter case,
    at any depth of the style sheet) is reported; and the effective style sheet has, whatever the elements of the component
    are, every keyframes at-rule that is in no rule (or only in lone global blocks), with its content. -/
theorem kf_exempt (sk : String → String) (P : AParams) (sheet : List Item) (t : List Node) (hd : Numbered sheet) :
    (∀ i ∈ kfIds sheet, i ∉ warnings P sheet t) ∧
    ∀ A n b, (A, n, "", some b) ∈ outer isLoneGlobal [] sheet → isKeyframes n = true →
      ∃ p, (n, p, some b) ∈ atsCss (effSheet sk sheet (pruneU P sheet t)) := by
  refine ⟨fun i hi hw => w_not_kf _ sheet (List.nodup_cons.mp hd).2 i hw hi, ?_⟩
  intro A n b h hk
  rw [← outer_kept sk P sheet t] at h
  exact outer_css _ _ h hk
where
  outer_css : ∀ (l : List Item) (B : List (String × String)) {A : List (String × String)} {n : String} {b : List Item},
      (A, n, "", some b) ∈ outer (fun _ => false) B l → isKeyframes n = true → ∃ p, (n, p, some b) ∈ atsCss l
    | [], _, _, _, _, h, _ => by simp [outer] at h
    | .rule sel block :: is, B, A, n, b, h, hk => by
      simp only [outer, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
      obtain ⟨p, hp⟩ := outer_css is B h hk
      exact ⟨p, by rw [atsCss]; exact List.mem_append_right _ hp⟩
    | .at n' p' (some b') :: is, B, A, n, b, h, hk => by
      rw [outer, List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨-, rfl, -, rfl⟩ := h
          exact ⟨p', by rw [atsCss]; exact List.mem_cons_self ..⟩
        · rename_i hn
          simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
          obtain ⟨p, hp⟩ := outer_css b' _ h hk
          exact ⟨p, by rw [atsCss]; simp [hn, hp]⟩
      · obtain ⟨p, hp⟩ := outer_css is B h hk
        exact ⟨p, by rw [atsCss]; simp [hp]⟩
    | .at n' p' none :: is, B, A, n, b, h, hk => by
      simp only [outer, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
      obtain ⟨p, hp⟩ := outer_css is B h hk
      exact ⟨p, by rw [atsCss]; exact List.mem_cons_of_mem _ hp⟩
    | .decl p' v :: is, B, A, n, b, h, hk => by
      simp only [outer] at h
      obtain ⟨p, hp⟩ := outer_css is B h hk
      exact ⟨p, by rw [atsCss]; exact hp⟩

end SvelteStyle.Pkg17Styling09
