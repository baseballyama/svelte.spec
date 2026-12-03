/-
  Annex D.8 (SvelteStyle): the effective style sheet with the corrected ScopeComplexSelector
  (`effectiveFix`, sec-effective-style-sheet), and keyframes (sec-css-keyframes): local keyframes
  names, the scoped names of keyframes at-rules and the rewriting of `animation` and
  `animation-name` declarations, with their theorems.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullErrors

namespace SvelteStyle

/-! ## The effective style sheet with the corrected ScopeComplexSelector -/

mutual

/-- The effective style sheet (sec-effective-style-sheet) with nesting resolved, as `effItems`
    but with the corrected ScopeComplexSelector (`scopeListFix`). -/
def effItemsFix (env : Env) (m : Marks) (P : Option (List Cx)) (bumped inGlobal : Bool) :
    List Item → List FlatRule
  | [] => []
  | .rule sel block :: is =>
    let rest := effItemsFix env m P bumped inGlobal is
    let props := block.filterMap fun | .decl p _ => some p | _ => none
    if inGlobal then
      let eff := (scopeListFix [] P.isSome bumped sel).map (desugar P)
      { sel := eff, props } :: effItemsFix env m (some eff) bumped true block ++ rest
    else
      let usedSel := sel.filter fun c => m.used.contains c.id
      if usedSel.isEmpty then rest
      else if isLoneGlobal sel then effItemsFix env m P bumped true block ++ rest
      else
        let eff := (scopeListFix m.rels P.isSome bumped usedSel).map (desugar P)
        { sel := eff, props } ::
          effItemsFix env m (some eff) (bumped || hasLocal env sel) (isGlobalBlockRule sel) block ++ rest
  | .at n _ (some b) :: is =>
    (if isKeyframes n then [] else effItemsFix env m P bumped inGlobal b) ++
      effItemsFix env m P bumped inGlobal is
  | _ :: is => effItemsFix env m P bumped inGlobal is

end

/-- The effective style sheet with the marks `m` and the corrected ScopeComplexSelector
    (sec-effective-style-sheet). -/
def effectiveFix (sheet : List Item) (m : Marks) : List FlatRule :=
  effItemsFix (envOf sheet) m none false false sheet

/-! ## Keyframes -/

/-- The string begins with `p` (sec-css-keyframes-static). -/
def startsWith' (p s : String) : Bool := isPrefix p s

mutual

/-- The local keyframes names of items (sec-css-keyframes-static): the preludes of keyframes
    at-rules, at any depth, that do not begin with `-global-` and are not inside the block of a
    global block rule (`inGlobal`). -/
def localKfItems (inGlobal : Bool) : List Item → List String
  | [] => []
  | .rule sel block :: is => localKfItems (inGlobal || isGlobalBlockRule sel) block ++ localKfItems inGlobal is
  | .at n p b :: is =>
    (if isKeyframes n && !inGlobal && !startsWith' "-global-" p then [p] else []) ++
      (match b with | some b => localKfItems inGlobal b | none => []) ++ localKfItems inGlobal is
  | .decl .. :: is => localKfItems inGlobal is

end

/-- The local keyframes names of a style sheet (sec-css-keyframes-static). -/
def localKeyframes (sheet : List Item) : List String := localKfItems false sheet

/-- The effective name of a keyframes at-rule (sec-css-keyframes-effective): without `-global-`
    (step 1), the scoped keyframes name `sk p` for an at-rule outside global blocks (step 2), and
    the name unchanged inside a global block (step 3). The reference implementation decides step 2
    by the position of the at-rule, not by whether its name is a local name; the two differ only
    when a name is defined both inside and outside a global block, where the specification's
    steps 2 and 3 conflict (see the report of this model). -/
def kfEffName (sk : String → String) (inGlobal : Bool) (p : String) : String :=
  if startsWith' "-global-" p then String.ofList (p.toList.drop 8)
  else if inGlobal then p else sk p

/-- The delimiters of the tokens of an `animation` declaration (step 4 of
    sec-css-keyframes-effective): white space, `,`, `;`, `}`. -/
def isKfDelim (c : Char) : Bool := isWs c || c == ',' || c == ';' || c == '}'

/-- The tokens of a declaration value, delimited by `isKfDelim` (possibly empty), in order
    (step 4 of sec-css-keyframes-effective). -/
def tokSplit : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if isKfDelim c then [] :: tokSplit cs
    else match tokSplit cs with
      | t :: ts => (c :: t) :: ts
      | [] => [[c]]

/-- A value from its tokens and the delimiters between them (step 4 of
    sec-css-keyframes-effective). -/
def joinToks : List (List Char) → List Char → List Char
  | [], _ => []
  | [t], _ => t
  | t :: ts, [] => t ++ joinToks ts []
  | t :: ts, d :: ds => t ++ d :: joinToks ts ds

/-- The rewriting of a token: a local keyframes name becomes its scoped keyframes name, other
    tokens are unchanged (step 4 of sec-css-keyframes-effective, css.keyframes.reference,
    css.keyframes.unknown). -/
def kfTok (sk : String → String) (locals : List String) (t : String) : String :=
  if locals.contains t then sk t else t

/-- Step 4 of sec-css-keyframes-effective on a declaration value. -/
def kfValue (sk : String → String) (locals : List String) (v : String) : String :=
  String.ofList (joinToks ((tokSplit v.toList).map fun t => (kfTok sk locals (String.ofList t)).toList)
    (v.toList.filter isKfDelim))

/-- The vendor prefixes that keyframes at-rules and `animation` declarations may have
    (sec-css-keyframes-static, sec-css-keyframes-effective). -/
def vendorPrefixes : List String := ["-webkit-", "-moz-", "-o-", "-ms-"]

/-- The property is `animation` or `animation-name`, ASCII case-insensitively and with or without a
    vendor prefix (step 4 of sec-css-keyframes-effective). -/
def isAnimationProp (p : String) : Bool :=
  let n := lower p
  n == "animation" || n == "animation-name" ||
    vendorPrefixes.any (fun v => n == v ++ "animation" || n == v ++ "animation-name")

mutual

/-- The keyframes part of the effective style sheet (sec-css-keyframes-effective): the names of
    keyframes at-rules and the values of `animation` and `animation-name` declarations, the rest of
    the items unchanged. -/
def kfItems (sk : String → String) (locals : List String) (inGlobal : Bool) : List Item → List Item
  | [] => []
  | .rule sel block :: is =>
    .rule sel (kfItems sk locals (inGlobal || isGlobalBlockRule sel) block) :: kfItems sk locals inGlobal is
  | .at n p b :: is =>
    (if isKeyframes n then .at n (kfEffName sk inGlobal p) b
      else .at n p (match b with
        | some b => some (kfItems sk locals inGlobal b)
        | none => none)) :: kfItems sk locals inGlobal is
  | .decl p v :: is =>
    .decl p (if isAnimationProp p then kfValue sk locals v else v) :: kfItems sk locals inGlobal is

end

/-- The keyframes of the effective style sheet (sec-css-keyframes-effective). -/
def kfSheet (sk : String → String) (sheet : List Item) : List Item :=
  kfItems sk (localKeyframes sheet) false sheet

mutual

/-- The keyframes at-rules of items with whether they are in a global block, in order. -/
def kfRules (inGlobal : Bool) : List Item → List (Bool × String)
  | [] => []
  | .rule sel block :: is => kfRules (inGlobal || isGlobalBlockRule sel) block ++ kfRules inGlobal is
  | .at n p b :: is =>
    (if isKeyframes n then [(inGlobal, p)] else (match b with | some b => kfRules inGlobal b | none => [])) ++
      kfRules inGlobal is
  | .decl .. :: is => kfRules inGlobal is

end

mutual

/-- The values of the `animation` and `animation-name` declarations of items, in order (outside
    keyframes at-rules, whose content is unchanged). -/
def animValues : List Item → List String
  | [] => []
  | .rule _ block :: is => animValues block ++ animValues is
  | .at n _ b :: is =>
    (if isKeyframes n then [] else (match b with | some b => animValues b | none => [])) ++ animValues is
  | .decl p v :: is => (if isAnimationProp p then [v] else []) ++ animValues is

end

/-! ### Tokens -/

theorem tokSplit_ne (v : List Char) : tokSplit v ≠ [] := by
  cases v with
  | nil => simp [tokSplit]
  | cons c cs =>
    simp only [tokSplit]
    split
    · simp
    · split <;> simp

theorem tokSplit_free (v : List Char) : ∀ t ∈ tokSplit v, ∀ c ∈ t, isKfDelim c = false := by
  induction v with
  | nil => simp [tokSplit]
  | cons c cs ih =>
    intro t ht x hx
    simp only [tokSplit] at ht
    split at ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp at hx
      · exact ih t ht x hx
    · rename_i hc
      split at ht
      · rename_i t0 ts h
        rcases List.mem_cons.mp ht with rfl | ht
        · rcases List.mem_cons.mp hx with rfl | hx
          · simpa using hc
          · exact ih t0 (by rw [h]; simp) x hx
        · exact ih t (by rw [h]; simp [ht]) x hx
      · simp at ht; subst ht; simp at hx; subst hx; simpa using hc

theorem tokSplit_len (v : List Char) : (tokSplit v).length = (v.filter isKfDelim).length + 1 := by
  induction v with
  | nil => simp [tokSplit]
  | cons c cs ih =>
    simp only [tokSplit, List.filter_cons]
    split
    · rename_i hc; simp [ih]
    · rename_i hc
      have hne := tokSplit_ne cs
      split
      · rename_i t ts h; rw [h] at ih; simp at ih; simp []; omega
      · contradiction

theorem tokSplit_cons (cs : List Char) : ∃ t ts, tokSplit cs = t :: ts := by
  cases h : tokSplit cs with
  | nil => exact absurd h (tokSplit_ne cs)
  | cons t ts => exact ⟨t, ts, rfl⟩

theorem joinToks_tokSplit (v : List Char) : joinToks (tokSplit v) (v.filter isKfDelim) = v := by
  induction v with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨t, ts, h⟩ := tokSplit_cons cs
    rw [h] at ih
    by_cases hc : isKfDelim c = true
    · have e1 : tokSplit (c :: cs) = [] :: t :: ts := by simp [tokSplit, hc, h]
      have e2 : (c :: cs).filter isKfDelim = c :: cs.filter isKfDelim := by simp [hc]
      rw [e1, e2]; simp [joinToks, ih]
    · have e1 : tokSplit (c :: cs) = (c :: t) :: ts := by simp [tokSplit, hc, h]
      have e2 : (c :: cs).filter isKfDelim = cs.filter isKfDelim := by simp [hc]
      rw [e1, e2]
      cases ts with
      | nil => simp only [joinToks] at ih ⊢; rw [ih]
      | cons t2 ts2 =>
        cases hf : cs.filter isKfDelim with
        | nil => rw [hf] at ih; simp only [joinToks] at ih ⊢; rw [List.cons_append, ih]
        | cons d ds => rw [hf] at ih; simp only [joinToks] at ih ⊢; rw [List.cons_append, ih]

theorem tokSplit_append_free (t rest : List Char) (ht : ∀ c ∈ t, isKfDelim c = false) :
    ∃ u us, tokSplit rest = u :: us ∧ tokSplit (t ++ rest) = (t ++ u) :: us := by
  induction t with
  | nil =>
    simp only [List.nil_append]
    cases h : tokSplit rest with
    | nil => exact absurd h (tokSplit_ne rest)
    | cons u us => exact ⟨u, us, rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨u, us, h1, h2⟩ := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    refine ⟨u, us, h1, ?_⟩
    simp only [List.cons_append, tokSplit, ht c (List.mem_cons_self ..), Bool.false_eq_true,
      ↓reduceIte, h2]

theorem tokSplit_joinToks : ∀ (ts : List (List Char)) (ds : List Char),
    ts.length = ds.length + 1 → (∀ t ∈ ts, ∀ c ∈ t, isKfDelim c = false) → (∀ d ∈ ds, isKfDelim d = true) →
    tokSplit (joinToks ts ds) = ts ∧ (joinToks ts ds).filter isKfDelim = ds := by
  intro ts
  induction ts with
  | nil => intro ds h; simp at h
  | cons t ts ih =>
    intro ds hl hf hd
    have hft : ∀ c ∈ t, isKfDelim c = false := hf t (List.mem_cons_self ..)
    cases ts with
    | nil =>
      have : ds = [] := by simpa using hl
      subst this
      simp only [joinToks]
      constructor
      · obtain ⟨u, us, h1, h2⟩ := tokSplit_append_free t [] hft
        simp [tokSplit] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simpa using h2
      · rw [List.filter_eq_nil_iff]; intro c hc; simp [hft c hc]
    | cons t2 ts2 =>
      cases ds with
      | nil => simp at hl
      | cons d ds =>
        have hdd : isKfDelim d = true := hd d (List.mem_cons_self ..)
        obtain ⟨ih1, ih2⟩ := ih ds (by simpa using hl) (fun x hx => hf x (List.mem_cons_of_mem _ hx))
          (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        simp only [joinToks]
        constructor
        · obtain ⟨u, us, h1, h2⟩ := tokSplit_append_free t (d :: joinToks (t2 :: ts2) ds) hft
          simp only [tokSplit, hdd, ↓reduceIte, ih1, List.cons.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          simpa using h2
        · rw [List.filter_append, List.filter_cons, hdd]
          have : t.filter isKfDelim = [] := by rw [List.filter_eq_nil_iff]; intro c hc; simp [hft c hc]
          simp [this, ih2]

/-- The tokens of a value (step 4 of sec-css-keyframes-effective). -/
def kfTokens (v : String) : List String := (tokSplit v.toList).map String.ofList

/-- **Theorem (step 4 of sec-css-keyframes-effective).** Rewriting a declaration value replaces
    each token by its rewriting and keeps the delimiters: the tokens of the new value are the
    rewritten tokens of the old one, provided scoped keyframes names contain no delimiter. -/
theorem kfValue_tokens (sk : String → String) (locals : List String) (v : String)
    (hsk : ∀ t, ∀ c ∈ (sk t).toList, isKfDelim c = false) :
    kfTokens (kfValue sk locals v) = (kfTokens v).map (kfTok sk locals) ∧
      (kfValue sk locals v).toList.filter isKfDelim = v.toList.filter isKfDelim := by
  have hfree : ∀ t ∈ (tokSplit v.toList).map (fun t => (kfTok sk locals (String.ofList t)).toList),
      ∀ c ∈ t, isKfDelim c = false := by
    intro t ht c hc
    simp only [List.mem_map] at ht
    obtain ⟨t0, ht0, rfl⟩ := ht
    simp only [kfTok] at hc
    split at hc
    · exact hsk _ c hc
    · exact tokSplit_free _ t0 ht0 c (by simpa using hc)
  have hd : ∀ d ∈ v.toList.filter isKfDelim, isKfDelim d = true := by
    intro d hd; exact (List.mem_filter.mp hd).2
  obtain ⟨h1, h2⟩ := tokSplit_joinToks _ _ (by simp [tokSplit_len]) hfree hd
  refine ⟨?_, ?_⟩
  · simp only [kfTokens, kfValue, String.toList_ofList, h1, List.map_map]
    apply List.map_congr_left
    intro t _
    simp
  · simpa [kfValue] using h2

/-- Rewriting with no local name changes nothing (css.keyframes.unknown). -/
theorem kfValue_nil (sk : String → String) (v : String) : kfValue sk [] v = v := by
  have : ((tokSplit v.toList).map fun t => (kfTok sk [] (String.ofList t)).toList) = tokSplit v.toList := by
    conv => rhs; rw [← List.map_id (tokSplit v.toList)]
    apply List.map_congr_left
    intro t _
    simp [kfTok]
  simp only [kfValue, this, joinToks_tokSplit]
  simp

/-! ### The keyframes theorems -/

/-- **Theorem (css.keyframes.reference, css.keyframes.unknown).** A token of an `animation`
    declaration that is a local keyframes name is replaced by the scoped name of that local
    name, which is the effective name of every keyframes at-rule outside global blocks that defines
    it, wherever the at-rule is (before or after the declaration, at any depth); any other token
    is unchanged. -/
theorem kfTok_ref (sk : String → String) (sheet : List Item) (t : String)
    (ht : t ∈ localKeyframes sheet) (p : String) (hp : (false, p) ∈ kfRules false sheet) (htp : t = p)
    (hng : startsWith' "-global-" p = false) :
    kfTok sk (localKeyframes sheet) t = kfEffName sk false p := by
  subst htp
  simp [kfTok, ht, kfEffName, hng]

theorem kfTok_unknown (sk : String → String) (locals : List String) (t : String)
    (ht : locals.contains t = false) : kfTok sk locals t = t := by
  simp only [kfTok, ht, Bool.false_eq_true, ↓reduceIte]

/-- **Theorem (css.keyframes.scoped).** A keyframes at-rule outside global blocks whose name does
    not begin with `-global-` gets a name different from the written one, when scoped keyframes
    names differ from the local names they stand for. -/
theorem kfEffName_scoped (sk : String → String) (hsk : ∀ p, sk p ≠ p) (p : String)
    (hng : startsWith' "-global-" p = false) : kfEffName sk false p ≠ p := by
  simp [kfEffName, hng, hsk p]

/-- **Theorem (css.keyframes.global-prefix).** A keyframes at-rule `-global-k` defines `k`. -/
theorem kfEffName_global (sk : String → String) (g : Bool) (k : String) :
    kfEffName sk g ("-global-" ++ k) = k := by
  have : startsWith' "-global-" ("-global-" ++ k) = true := by
    simp [startsWith', isPrefix]
  simp only [kfEffName, this, ↓reduceIte, String.toList_append]
  simp

/-- **Theorem (css.keyframes.global-block).** A keyframes at-rule inside a global block keeps its
    name (unless it begins with `-global-`). -/
theorem kfEffName_inGlobal (sk : String → String) (p : String) (hng : startsWith' "-global-" p = false) :
    kfEffName sk true p = p := by
  simp [kfEffName, hng]

mutual

theorem kfRules_kfItems (sk : String → String) (locals : List String) :
    ∀ (g : Bool) (l : List Item), kfRules g (kfItems sk locals g l) =
      (kfRules g l).map fun (g', p) => (g', kfEffName sk g' p) := by
  intro g l
  match l with
  | [] => simp [kfItems, kfRules]
  | .rule sel block :: is =>
    simp only [kfItems, kfRules, List.map_append]
    rw [kfRules_kfItems sk locals _ block, kfRules_kfItems sk locals g is]
  | .at n p none :: is =>
    by_cases hk : isKeyframes n = true
    · simp only [kfItems, kfRules, hk, ↓reduceIte, List.map_cons,
        List.cons_append, List.nil_append]
      rw [kfRules_kfItems sk locals g is]
    · have hk' : isKeyframes n = false := by simpa using hk
      simp only [kfItems, kfRules, hk', Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [kfRules_kfItems sk locals g is]
  | .at n p (some b) :: is =>
    by_cases hk : isKeyframes n = true
    · simp only [kfItems, kfRules, hk, ↓reduceIte, List.map_cons,
        List.cons_append, List.nil_append]
      rw [kfRules_kfItems sk locals g is]
    · have hk' : isKeyframes n = false := by simpa using hk
      simp only [kfItems, kfRules, hk', Bool.false_eq_true, ↓reduceIte, List.map_append]
      rw [kfRules_kfItems sk locals g is, kfRules_kfItems sk locals g b]
  | .decl p v :: is =>
    simp only [kfItems, kfRules]
    exact kfRules_kfItems sk locals g is

end

/-- **Theorem (sec-css-keyframes-effective, steps 1 to 3; css.keyframes.unused-exempt).** The
    effective style sheet has the keyframes at-rules of the style sheet, in the same order and at
    the same places, each with its effective name: none is removed. -/
theorem kfSheet_rules (sk : String → String) (sheet : List Item) :
    kfRules false (kfSheet sk sheet) = (kfRules false sheet).map fun (g, p) => (g, kfEffName sk g p) :=
  kfRules_kfItems sk _ false sheet

mutual

theorem animValues_kfItems (sk : String → String) (locals : List String) :
    ∀ (g : Bool) (l : List Item), animValues (kfItems sk locals g l) =
      (animValues l).map (kfValue sk locals) := by
  intro g l
  match l with
  | [] => simp [kfItems, animValues]
  | .rule sel block :: is =>
    simp only [kfItems, animValues, List.map_append]
    rw [animValues_kfItems sk locals _ block, animValues_kfItems sk locals g is]
  | .at n p none :: is =>
    by_cases hk : isKeyframes n = true
    · simp only [kfItems, animValues, hk, ↓reduceIte, List.nil_append]
      exact animValues_kfItems sk locals g is
    · have hk' : isKeyframes n = false := by simpa using hk
      simp only [kfItems, animValues, hk', Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact animValues_kfItems sk locals g is
  | .at n p (some b) :: is =>
    by_cases hk : isKeyframes n = true
    · simp only [kfItems, animValues, hk, ↓reduceIte, List.nil_append]
      exact animValues_kfItems sk locals g is
    · have hk' : isKeyframes n = false := by simpa using hk
      simp only [kfItems, animValues, hk', Bool.false_eq_true, ↓reduceIte, List.map_append]
      rw [animValues_kfItems sk locals g is, animValues_kfItems sk locals g b]
  | .decl p v :: is =>
    simp only [kfItems, animValues, List.map_append]
    rw [animValues_kfItems sk locals g is]
    by_cases ha : isAnimationProp p = true <;> simp [ha]

end

/-- **Theorem (css.keyframes.reference).** The `animation` and `animation-name` declarations of the
    effective style sheet are those of the style sheet, in the same order, each with every token
    that is a local keyframes name replaced by its scoped name (in any rule, including global
    rules and rules in global blocks). -/
theorem kfSheet_anim (sk : String → String) (sheet : List Item) :
    animValues (kfSheet sk sheet) = (animValues sheet).map (kfValue sk (localKeyframes sheet)) :=
  animValues_kfItems sk _ false sheet

/-! ### Scoped keyframes names of different components -/

/-- The scoped keyframes name that the reference implementation uses: the scope class name, `-`,
    and the name (sec-css-keyframes-effective; implementation-defined, Annex E). The scope class
    name is `svelte-` followed by a hash without `-`. -/
def kfScopedName (hash : String) (p : String) : String := "svelte-" ++ hash ++ "-" ++ p

theorem append_dash_inj : ∀ (a b x y : List Char), '-' ∉ a → '-' ∉ b →
    a ++ '-' :: x = b ++ '-' :: y → a = b ∧ x = y := by
  intro a
  induction a with
  | nil =>
    intro b x y _ hb h
    cases b with
    | nil => simpa using h
    | cons c cs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) hb
  | cons c cs ih =>
    intro b x y ha hb h
    cases b with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) ha
    | cons d ds =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have := ih ds x y (fun hm => ha (List.mem_cons_of_mem _ hm)) (fun hm => hb (List.mem_cons_of_mem _ hm)) h2
      exact ⟨by rw [this.1], this.2⟩

/-- **Theorem (css.keyframes.per-component, css.keyframes.scoped).** With scope class names
    `svelte-` followed by a hash without `-`, the scoped keyframes names of two components with
    different hashes are different, whatever the names, and a scoped keyframes name is not the
    name it stands for. -/
theorem kfScopedName_inj (h1 h2 p1 p2 : String) (hd1 : '-' ∉ h1.toList) (hd2 : '-' ∉ h2.toList)
    (he : kfScopedName h1 p1 = kfScopedName h2 p2) : h1 = h2 ∧ p1 = p2 := by
  have := congrArg String.toList he
  simp only [kfScopedName, String.toList_append] at this
  have hl : ("svelte-".toList ++ (h1.toList ++ '-' :: p1.toList)) =
      ("svelte-".toList ++ (h2.toList ++ '-' :: p2.toList)) := by
    simpa [List.append_assoc] using this
  have := append_dash_inj h1.toList h2.toList p1.toList p2.toList hd1 hd2 (List.append_cancel_left hl)
  exact ⟨String.toList_injective this.1, String.toList_injective this.2⟩

theorem kfScopedName_ne (h p : String) : kfScopedName h p ≠ p := by
  intro he
  have := congrArg String.length he
  simp [kfScopedName] at this

/-- Step 2 of sec-css-keyframes-effective in the effective style sheet: a keyframes at-rule outside
    global blocks whose name `p` does not start with `-global-` is renamed to `sk p`. -/
theorem kfSheet_renamed (sk : String → String) (sheet : List Item) (p : String)
    (hp : (false, p) ∈ kfRules false sheet) (hg : startsWith' "-global-" p = false) :
    (false, sk p) ∈ kfRules false (kfSheet sk sheet) := by
  rw [kfSheet, kfRules_kfItems]
  exact List.mem_map.mpr ⟨(false, p), hp, by simp [kfEffName, hg]⟩

/-- **Theorem (css.keyframes.per-component, css.keyframes.scoped), in the model of the effective
    style sheet.** Let two components have style sheets `s1` and `s2` and scope class names
    `svelte-h1` and `svelte-h2` with different hashes without `-`, and let the scoped keyframes
    name be the reference's `kfScopedName` (implementation-defined, Annex E; that different
    `filename` options give different hashes is the implementation's hash function and is not
    modelled). Then every keyframes at-rule of `s1` outside global blocks (not `-global-`) and every
    one of `s2` get different names in the effective style sheets (`kfSheet`), and each differs from
    the name written in the style sheet. -/
theorem kfSheet_per_component (h1 h2 : String) (hd1 : '-' ∉ h1.toList) (hd2 : '-' ∉ h2.toList)
    (hne : h1 ≠ h2) (s1 s2 : List Item) (p1 p2 : String)
    (hp1 : (false, p1) ∈ kfRules false s1) (hg1 : startsWith' "-global-" p1 = false)
    (hp2 : (false, p2) ∈ kfRules false s2) (hg2 : startsWith' "-global-" p2 = false) :
    (false, kfScopedName h1 p1) ∈ kfRules false (kfSheet (kfScopedName h1) s1) ∧
    (false, kfScopedName h2 p2) ∈ kfRules false (kfSheet (kfScopedName h2) s2) ∧
    kfScopedName h1 p1 ≠ kfScopedName h2 p2 ∧ kfScopedName h1 p1 ≠ p1 ∧ kfScopedName h2 p2 ≠ p2 :=
  ⟨kfSheet_renamed _ s1 p1 hp1 hg1, kfSheet_renamed _ s2 p2 hp2 hg2,
    fun he => hne (kfScopedName_inj h1 h2 p1 p2 hd1 hd2 he).1, kfScopedName_ne h1 p1,
    kfScopedName_ne h2 p2⟩

end SvelteStyle
