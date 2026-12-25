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

/-! ### Reading a value: strings, comments, escapes and delimiters -/

/-- What a code point of a prelude or of a declaration value belongs to (step 4 of
    sec-css-keyframes-effective): a token outside strings, a string (with its quotes), a delimiter,
    or a comment. -/
inductive KfMark where
  | tok
  | str
  | delim
  | com
deriving Repr, DecidableEq, Inhabited

/-- The state of the reader (step 4 of sec-css-keyframes-effective): outside strings and comments,
    after a `\` outside strings, in a string opened by `q`, after a `\` in it, and in a comment:
    at the `*` of its `/*`, inside it, and at the `/` of its `*/`. -/
inductive KfMode where
  | out
  | esc
  | str (q : Char)
  | strEsc (q : Char)
  | cOpen
  | com
  | cClose
deriving Repr, DecidableEq, Inhabited

/-- The delimiters that also delimit after a `\` (step 4 of sec-css-keyframes-effective): white
    space, `,`, `;` and `}`. -/
def isKfPlain (c : Char) : Bool := isWs c || c == ',' || c == ';' || c == '}'

/-- One step of the reader at the code point `c`, `next` being the code point after it (step 4 of
    sec-css-keyframes-effective): the mark of `c` and the next state. A `!` is a delimiter unless
    it is escaped. -/
def kfStep : KfMode → Char → Option Char → KfMark × KfMode
  | .out, c, next =>
    if c == '/' && next == some '*' then (.com, .cOpen)
    else if isKfPlain c || c == '!' then (.delim, .out)
    else if c == '\\' then (.tok, .esc)
    else if c == '"' || c == '\'' then (.str, .str c)
    else (.tok, .out)
  | .esc, c, _ => if isKfPlain c then (.delim, .out) else (.tok, .out)
  | .str q, c, _ =>
    if c == '\\' then (.str, .strEsc q) else if c == q then (.str, .out) else (.str, .str q)
  | .strEsc q, _, _ => (.str, .str q)
  | .cOpen, _, _ => (.com, .com)
  | .com, c, next => if c == '*' && next == some '/' then (.com, .cClose) else (.com, .com)
  | .cClose, _, _ => (.com, .out)

/-- The code points of a prelude or value with their marks, read from the state `m`
    (step 4 of sec-css-keyframes-effective). -/
def kfMarks : KfMode → List Char → List (Char × KfMark)
  | _, [] => []
  | m, c :: cs => (c, (kfStep m c cs.head?).1) :: kfMarks (kfStep m c cs.head?).2 cs

/-- A code point that separates tokens: a delimiter or a part of a comment (step 4 of
    sec-css-keyframes-effective). -/
def kfSep (x : Char × KfMark) : Bool := x.2 == .delim || x.2 == .com

/-- The **name** of a keyframes at-rule with the prelude `p` (sec-css-keyframes-static): the
    prelude without comments and surrounding white space. -/
def kfName (p : String) : String :=
  let cs := ((kfMarks .out p.toList).filter (·.2 != .com)).map (·.1)
  String.ofList ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse

/-! ### Names and references -/

mutual

/-- The local keyframes names of items (sec-css-keyframes-static): the names of keyframes
    at-rules, at any depth, that do not begin with `-global-` and are not inside the block of a
    global block rule (`inGlobal`). -/
def localKfItems (inGlobal : Bool) : List Item → List String
  | [] => []
  | .rule sel block :: is => localKfItems (inGlobal || isGlobalBlockRule sel) block ++ localKfItems inGlobal is
  | .at n p b :: is =>
    (if isKeyframes n && !inGlobal && !startsWith' "-global-" (kfName p) then [kfName p] else []) ++
      (match b with | some b => localKfItems inGlobal b | none => []) ++ localKfItems inGlobal is
  | .decl .. :: is => localKfItems inGlobal is

end

/-- The local keyframes names of a style sheet (sec-css-keyframes-static). -/
def localKeyframes (sheet : List Item) : List String := localKfItems false sheet

/-- The effective name of a keyframes at-rule with the prelude `p` (sec-css-keyframes-effective):
    its name without `-global-` (step 1), the scoped keyframes name `sk` of its name for an at-rule
    outside global blocks (step 2), and its name unchanged inside a global block (step 3, also when
    an at-rule outside the global blocks has the same name). -/
def kfEffName (sk : String → String) (inGlobal : Bool) (p : String) : String :=
  if startsWith' "-global-" (kfName p) then String.ofList ((kfName p).toList.drop 8)
  else if inGlobal then kfName p else sk (kfName p)

/-- The parts of a list between the elements that satisfy `d` (possibly empty), in order
    (step 4 of sec-css-keyframes-effective). -/
def tokSplit {α : Type} (d : α → Bool) : List α → List (List α)
  | [] => [[]]
  | c :: cs =>
    if d c then [] :: tokSplit d cs
    else match tokSplit d cs with
      | t :: ts => (c :: t) :: ts
      | [] => [[c]]

/-- A list from its parts and the separators between them (step 4 of
    sec-css-keyframes-effective). -/
def joinToks {α : Type} : List (List α) → List α → List α
  | [], _ => []
  | [t], _ => t
  | t :: ts, [] => t ++ joinToks ts []
  | t :: ts, d :: ds => t ++ d :: joinToks ts ds

/-- The text of a token with, first, whether it is a nonempty token outside strings (step 4 of
    sec-css-keyframes-effective). -/
def kfText (t : List (Char × KfMark)) : Bool × String :=
  (!t.isEmpty && t.all (·.2 == .tok), String.ofList (t.map (·.1)))

/-- The rewriting of a token (`kfText`): a local keyframes name outside strings becomes its scoped
    keyframes name, other tokens are unchanged (step 4 of sec-css-keyframes-effective,
    css.keyframes.reference, css.keyframes.unknown). -/
def kfTok (sk : String → String) (locals : List String) (t : Bool × String) : Bool × String :=
  if t.1 && locals.contains t.2 then (true, sk t.2) else t

/-- `kfTok` on the marked code points of a token (step 4 of sec-css-keyframes-effective). -/
def kfTokM (sk : String → String) (locals : List String) (t : List (Char × KfMark)) :
    List (Char × KfMark) :=
  if (kfText t).1 && locals.contains (kfText t).2 then (sk (kfText t).2).toList.map (·, .tok) else t

/-- Step 4 of sec-css-keyframes-effective on the marked code points of a value. -/
def kfRewrite (sk : String → String) (locals : List String) (l : List (Char × KfMark)) :
    List (Char × KfMark) :=
  joinToks ((tokSplit kfSep l).map (kfTokM sk locals)) (l.filter kfSep)

/-- Step 4 of sec-css-keyframes-effective on a declaration value: each token outside strings and
    comments that is a local keyframes name is replaced, the rest (comments, strings and
    delimiters included) is unchanged. -/
def kfValue (sk : String → String) (locals : List String) (v : String) : String :=
  String.ofList ((kfRewrite sk locals (kfMarks .out v.toList)).map (·.1))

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

/-- The preludes of the keyframes at-rules of items with whether they are in a global block, in
    order (sec-css-keyframes-static). -/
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

section Split
variable {α : Type} (d : α → Bool)

theorem tokSplit_ne (v : List α) : tokSplit d v ≠ [] := by
  cases v with
  | nil => simp [tokSplit]
  | cons c cs =>
    simp only [tokSplit]
    split
    · simp
    · split <;> simp

theorem tokSplit_free (v : List α) : ∀ t ∈ tokSplit d v, ∀ c ∈ t, d c = false := by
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

theorem tokSplit_len (v : List α) : (tokSplit d v).length = (v.filter d).length + 1 := by
  induction v with
  | nil => simp [tokSplit]
  | cons c cs ih =>
    simp only [tokSplit, List.filter_cons]
    split
    · rename_i hc; simp [ih]
    · rename_i hc
      have hne := tokSplit_ne d cs
      split
      · rename_i t ts h; rw [h] at ih; simp at ih; simp []; omega
      · contradiction

theorem tokSplit_cons (cs : List α) : ∃ t ts, tokSplit d cs = t :: ts := by
  cases h : tokSplit d cs with
  | nil => exact absurd h (tokSplit_ne d cs)
  | cons t ts => exact ⟨t, ts, rfl⟩

theorem joinToks_tokSplit (v : List α) : joinToks (tokSplit d v) (v.filter d) = v := by
  induction v with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨t, ts, h⟩ := tokSplit_cons d cs
    rw [h] at ih
    by_cases hc : d c = true
    · have e1 : tokSplit d (c :: cs) = [] :: t :: ts := by simp [tokSplit, hc, h]
      have e2 : (c :: cs).filter d = c :: cs.filter d := by simp [hc]
      rw [e1, e2]; simp [joinToks, ih]
    · have e1 : tokSplit d (c :: cs) = (c :: t) :: ts := by simp [tokSplit, hc, h]
      have e2 : (c :: cs).filter d = cs.filter d := by simp [hc]
      rw [e1, e2]
      cases ts with
      | nil => simp only [joinToks] at ih ⊢; rw [ih]
      | cons t2 ts2 =>
        cases hf : cs.filter d with
        | nil => rw [hf] at ih; simp only [joinToks] at ih ⊢; rw [List.cons_append, ih]
        | cons e ds => rw [hf] at ih; simp only [joinToks] at ih ⊢; rw [List.cons_append, ih]

theorem tokSplit_append_free (t rest : List α) (ht : ∀ c ∈ t, d c = false) :
    ∃ u us, tokSplit d rest = u :: us ∧ tokSplit d (t ++ rest) = (t ++ u) :: us := by
  induction t with
  | nil =>
    simp only [List.nil_append]
    cases h : tokSplit d rest with
    | nil => exact absurd h (tokSplit_ne d rest)
    | cons u us => exact ⟨u, us, rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨u, us, h1, h2⟩ := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    refine ⟨u, us, h1, ?_⟩
    simp only [List.cons_append, tokSplit, ht c (List.mem_cons_self ..), Bool.false_eq_true,
      ↓reduceIte, h2]

theorem filter_free (t : List α) (ht : ∀ c ∈ t, d c = false) : t.filter d = [] := by
  rw [List.filter_eq_nil_iff]; intro c hc; simp [ht c hc]

/-- A list without separators is one part (step 4 of sec-css-keyframes-effective). -/
theorem tokSplit_one (t : List α) (ht : ∀ c ∈ t, d c = false) : tokSplit d t = [t] := by
  obtain ⟨u, us, h1, h2⟩ := tokSplit_append_free d t [] ht
  simp [tokSplit] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simpa using h2

/-- The first part of a list ends at its first separator (step 4 of
    sec-css-keyframes-effective). -/
theorem tokSplit_first (t : List α) (e : α) (rest : List α) (ht : ∀ c ∈ t, d c = false)
    (he : d e = true) : tokSplit d (t ++ e :: rest) = t :: tokSplit d rest := by
  obtain ⟨u, us, h1, h2⟩ := tokSplit_append_free d t (e :: rest) ht
  simp only [tokSplit, he, ↓reduceIte, List.cons.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simpa using h2

theorem tokSplit_joinToks : ∀ (ts : List (List α)) (ds : List α),
    ts.length = ds.length + 1 → (∀ t ∈ ts, ∀ c ∈ t, d c = false) → (∀ e ∈ ds, d e = true) →
    tokSplit d (joinToks ts ds) = ts ∧ (joinToks ts ds).filter d = ds := by
  intro ts
  induction ts with
  | nil => intro ds h; simp at h
  | cons t ts ih =>
    intro ds hl hf hd
    have hft : ∀ c ∈ t, d c = false := hf t (List.mem_cons_self ..)
    cases ts with
    | nil =>
      have : ds = [] := by simpa using hl
      subst this
      exact ⟨tokSplit_one d t hft, filter_free d t hft⟩
    | cons t2 ts2 =>
      cases ds with
      | nil => simp at hl
      | cons e ds =>
        have hdd : d e = true := hd e (List.mem_cons_self ..)
        obtain ⟨ih1, ih2⟩ := ih ds (by simpa using hl) (fun x hx => hf x (List.mem_cons_of_mem _ hx))
          (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        simp only [joinToks]
        constructor
        · rw [tokSplit_first d t e _ hft hdd, ih1]
        · rw [List.filter_append, List.filter_cons, hdd]
          simp [filter_free d t hft, ih2]

end Split

/-! ### Reading a value again after the rewriting -/

/-- The state is inside a comment (step 4 of sec-css-keyframes-effective). -/
def KfMode.inCom : KfMode → Bool
  | .cOpen | .com | .cClose => true
  | _ => false

/-- The state at the start of a token: outside strings and escapes (step 4 of
    sec-css-keyframes-effective). -/
def KfMode.atStart : KfMode → Bool
  | .out | .cOpen | .com | .cClose => true
  | _ => false

theorem kfMarks_chars : ∀ (cs : List Char) (m : KfMode), (kfMarks m cs).map (·.1) = cs
  | [], _ => rfl
  | c :: cs, m => by simp [kfMarks, kfMarks_chars cs]

theorem kfStep_com (m : KfMode) (c : Char) (n : Option Char) (h : m.inCom = true) :
    kfSep (c, (kfStep m c n).1) = true := by
  cases m <;> simp [KfMode.inCom] at h <;> simp only [kfStep, kfSep] <;> (try split) <;> rfl

theorem kfStep_tok (m : KfMode) (c : Char) (n : Option Char)
    (h : kfSep (c, (kfStep m c n).1) = false) : (kfStep m c n).2.inCom = false := by
  cases m <;> simp only [kfStep] at h ⊢ <;> (repeat' split) <;> simp_all [kfSep, KfMode.inCom]

/-- After a separator the reader is at the start of a token, and what it does at the separator does
    not depend on whether an escape came before (step 4 of sec-css-keyframes-effective). -/
theorem kfStep_sep (m : KfMode) (c : Char) (n : Option Char)
    (h : kfSep (c, (kfStep m c n).1) = true) :
    (kfStep m c n).2.atStart = true ∧
      ((kfStep m c n).2 = .out → ∀ n', kfStep m c n' = kfStep m c n) ∧
      (m.inCom = false → ∀ n', kfStep m c n' = kfStep m c n → kfStep .out c n' = kfStep m c n) := by
  cases m with
  | out =>
    refine ⟨?_, ?_, fun _ _ h => h⟩
    · simp only [kfStep] at h ⊢
      (repeat' split) <;> simp_all [kfSep, KfMode.atStart]
    · intro ho n'
      simp only [kfStep] at h ho ⊢
      by_cases hp : (isKfPlain c || c == '!') = true
      · have hc : (c == '/') = false := by
          cases hx : c == '/'
          · rfl
          · rw [beq_iff_eq] at hx; subst hx; revert hp; decide
        simp [hc, hp]
      · simp only [hp] at h ho ⊢
        (repeat' split at h) <;> simp_all [kfSep]
  | esc =>
    simp only [kfStep] at h ⊢
    by_cases hp : isKfPlain c = true
    · have hc : (c == '/') = false := by
        cases hx : c == '/'
        · rfl
        · rw [beq_iff_eq] at hx; subst hx; revert hp; decide
      simp [hp, hc, KfMode.atStart]
    · simp [hp, kfSep] at h
  | str q => simp only [kfStep] at h; (repeat' split at h) <;> simp [kfSep] at h
  | strEsc q => simp [kfStep, kfSep] at h
  | cOpen => simp [kfStep, KfMode.atStart, KfMode.inCom]
  | com =>
    simp only [kfStep, KfMode.inCom]
    refine ⟨by split <;> rfl, ?_, by simp⟩
    split <;> simp
  | cClose => simp [kfStep, KfMode.atStart, KfMode.inCom]

/-- **The first token of a value** (step 4 of sec-css-keyframes-effective): the reader marks a part
    `T` without separators, and then goes on from the state `m'` with the rest `cs'`, which is
    empty or starts with a separator. The marks of `T` are the same whatever follows it, provided
    that the first code point after it is the same. -/
theorem kfMarks_split : ∀ (cs : List Char) (m : KfMode), ∃ (T : List (Char × KfMark)) (m' : KfMode)
    (cs' : List Char),
    cs = T.map (·.1) ++ cs' ∧ (∀ x ∈ T, kfSep x = false) ∧
    (∀ R : List Char, R.head? = cs'.head? → kfMarks m (T.map (·.1) ++ R) = T ++ kfMarks m' R) ∧
    (cs' = [] ∨ ∃ e cs2, cs' = e :: cs2 ∧ kfSep (e, (kfStep m' e cs2.head?).1) = true) ∧
    ((T = [] ∧ m' = m) ∨ m'.inCom = false)
  | [], m => ⟨[], m, [], rfl, by simp, fun R _ => by simp, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  | c :: cs, m => by
    by_cases hs : kfSep (c, (kfStep m c cs.head?).1) = true
    · exact ⟨[], m, c :: cs, rfl, by simp, fun R _ => by simp, Or.inr ⟨c, cs, rfl, hs⟩,
        Or.inl ⟨rfl, rfl⟩⟩
    · have hs : kfSep (c, (kfStep m c cs.head?).1) = false := by simpa using hs
      obtain ⟨T, m', cs', h1, h2, h3, h4, h5⟩ := kfMarks_split cs (kfStep m c cs.head?).2
      refine ⟨(c, (kfStep m c cs.head?).1) :: T, m', cs', by simp [← h1], ?_, ?_, h4, Or.inr ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · exact h2 x hx
      · intro R hR
        have hh : (T.map (·.1) ++ R).head? = cs.head? := by
          rw [h1]
          cases T with
          | nil => simpa using hR
          | cons x T => simp
        simp only [List.map_cons, List.cons_append, kfMarks, hh, h3 R hR]
      · rcases h5 with ⟨-, rfl⟩ | h5
        · exact kfStep_tok m c _ hs
        · exact h5

/-- A word that the reader sees as one token wherever a token can start (step 4 of
    sec-css-keyframes-effective): not empty, without strings, comments and delimiters, and not
    ending with a `\`. The names that a scoped keyframes name may be are of this form
    (`kfWord_clean`, `kfWord_append`). -/
def KfWord (u : String) : Prop :=
  u.toList ≠ [] ∧ ∀ S, kfMarks .out (u.toList ++ S) = u.toList.map (·, .tok) ++ kfMarks .out S

theorem kfTokM_free (sk : String → String) (locals : List String) (t : List (Char × KfMark))
    (ht : ∀ x ∈ t, kfSep x = false) : ∀ x ∈ kfTokM sk locals t, kfSep x = false := by
  intro x hx
  simp only [kfTokM] at hx
  split at hx
  · simp only [List.mem_map] at hx
    obtain ⟨c, _, rfl⟩ := hx
    rfl
  · exact ht x hx

theorem kfRewrite_first (sk : String → String) (locals : List String) (T : List (Char × KfMark))
    (e : Char × KfMark) (L : List (Char × KfMark)) (hT : ∀ x ∈ T, kfSep x = false)
    (he : kfSep e = true) :
    kfRewrite sk locals (T ++ e :: L) = kfTokM sk locals T ++ e :: kfRewrite sk locals L := by
  unfold kfRewrite
  rw [tokSplit_first kfSep T e L hT he, List.filter_append, filter_free kfSep T hT,
    List.filter_cons, he]
  obtain ⟨t, ts, h⟩ := tokSplit_cons kfSep L
  simp [h, joinToks]

/-- **Reading the rewritten value gives the rewritten marks** (step 4 of
    sec-css-keyframes-effective): the scoped keyframes names are read as tokens, and the strings,
    comments and delimiters stay what they were. -/
theorem kfMarks_rewrite (sk : String → String) (locals : List String)
    (hsk : ∀ t ∈ locals, KfWord (sk t)) :
    ∀ (n : Nat) (cs : List Char) (m : KfMode), cs.length ≤ n → m.atStart = true →
      kfMarks m ((kfRewrite sk locals (kfMarks m cs)).map (·.1)) =
        kfRewrite sk locals (kfMarks m cs) := by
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
    -- the rewritten token, whatever comes after it
    have key : ∀ (R : List Char) (LR : List (Char × KfMark)), R.head? = cs'.head? →
        kfMarks m' R = LR → (m'.inCom = false → kfMarks .out R = LR) →
        kfMarks m ((kfTokM sk locals T).map (·.1) ++ R) = kfTokM sk locals T ++ LR := by
      intro R LR hR hL hO
      unfold kfTokM
      split
      · rename_i hk
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hk
        have hw := hsk _ hk.2
        have hTne : T ≠ [] := by
          intro h; subst h; simp [kfText] at hk
        have hc : m'.inCom = false := by
          rcases h5 with ⟨h, _⟩ | h
          · exact absurd h hTne
          · exact h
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
        rw [List.map_map]
        have : ((fun x => x.1) ∘ fun c => (c, KfMark.tok)) = (id : Char → Char) := rfl
        rw [this, List.map_id, hw.2, hO hc]
      · rw [h3 R hR, hL]
    rw [hcs]
    rcases h4 with rfl | ⟨e, cs2, rfl, he⟩
    · simp only [kfMarks, List.append_nil]
      have hr : kfRewrite sk locals T = kfTokM sk locals T := by
        simp [kfRewrite, tokSplit_one kfSep T h2, joinToks]
      rw [hr]
      have := key [] [] rfl rfl (fun _ => rfl)
      simpa using this
    · simp only [kfMarks]
      rw [kfRewrite_first sk locals T _ _ h2 he]
      obtain ⟨hs1, hs2, hs3⟩ := kfStep_sep m' e cs2.head? he
      have hlen : cs2.length ≤ n := by
        have := congrArg List.length h1
        simp at this; omega
      have ih2 := ih cs2 (kfStep m' e cs2.head?).2 hlen hs1
      -- the state after the separator is the same with the rewritten rest
      have hstep : kfStep m' e ((kfRewrite sk locals (kfMarks (kfStep m' e cs2.head?).2 cs2)).map (·.1)).head? =
          kfStep m' e cs2.head? := by
        by_cases ho : (kfStep m' e cs2.head?).2 = .out
        · exact hs2 ho _
        · have hc : (kfStep m' e cs2.head?).2.inCom = true := by
            revert hs1 ho
            cases (kfStep m' e cs2.head?).2 <;> simp [KfMode.atStart, KfMode.inCom]
          have hh : ((kfRewrite sk locals (kfMarks (kfStep m' e cs2.head?).2 cs2)).map (·.1)).head? =
              cs2.head? := by
            cases cs2 with
            | nil => simp [kfMarks, kfRewrite, tokSplit, joinToks, kfTokM, kfText]
            | cons x xs =>
              have := kfRewrite_first sk locals [] (x, (kfStep (kfStep m' e (x :: xs).head?).2 x xs.head?).1)
                (kfMarks (kfStep (kfStep m' e (x :: xs).head?).2 x xs.head?).2 xs) (by simp)
                (kfStep_com _ _ _ hc)
              simp only [List.nil_append] at this
              simp only [kfMarks, this]
              simp [kfTokM, kfText]
          rw [hh]
      simp only [List.map_append, List.map_cons]
      refine key _ _ (by simp) ?_ ?_
      · simp only [kfMarks, hstep, ih2]
      · intro hc
        have := hs3 hc _ hstep
        simp only [kfMarks, this, ih2]

/-- The tokens of a value, each with whether it is a nonempty token outside strings (step 4 of
    sec-css-keyframes-effective). -/
def kfTokens (v : String) : List (Bool × String) := (tokSplit kfSep (kfMarks .out v.toList)).map kfText

/-- The delimiters and comments of a value (step 4 of sec-css-keyframes-effective). -/
def kfSeps (v : String) : List (Char × KfMark) := (kfMarks .out v.toList).filter kfSep

theorem kfText_kfTokM (sk : String → String) (locals : List String)
    (hsk : ∀ t ∈ locals, KfWord (sk t)) (t : List (Char × KfMark)) :
    kfText (kfTokM sk locals t) = kfTok sk locals (kfText t) := by
  unfold kfTokM kfTok
  split
  · rename_i hk
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hk
    have hne := (hsk _ hk.2).1
    have h : ((fun x => x.1) ∘ fun c => (c, KfMark.tok)) = (id : Char → Char) := rfl
    simp only [kfText, List.map_map, h, List.map_id, String.ofList_toList, Prod.mk.injEq, and_true]
    simp only [kfText] at hne
    simp [hne]
  · rfl

/-- **Theorem (step 4 of sec-css-keyframes-effective).** Rewriting a declaration value replaces
    each token by its rewriting and keeps the rest: the tokens of the new value, strings marked,
    are the rewritten tokens of the old one, and its delimiters and comments are the same, when
    the scoped keyframes name of each local name is a word (`KfWord`). -/
theorem kfValue_tokens (sk : String → String) (locals : List String) (v : String)
    (hsk : ∀ t ∈ locals, KfWord (sk t)) :
    kfTokens (kfValue sk locals v) = (kfTokens v).map (kfTok sk locals) ∧
      kfSeps (kfValue sk locals v) = kfSeps v := by
  have hm := kfMarks_rewrite sk locals hsk v.toList.length v.toList .out (Nat.le_refl _) rfl
  have hfree : ∀ t ∈ (tokSplit kfSep (kfMarks .out v.toList)).map (kfTokM sk locals),
      ∀ c ∈ t, kfSep c = false := by
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨t0, ht0, rfl⟩ := ht
    exact kfTokM_free sk locals t0 (tokSplit_free kfSep _ t0 ht0)
  obtain ⟨h1, h2⟩ := tokSplit_joinToks kfSep _ ((kfMarks .out v.toList).filter kfSep)
    (by simp [tokSplit_len]) hfree (fun e he => (List.mem_filter.mp he).2)
  constructor
  · simp only [kfTokens, kfValue, String.toList_ofList, hm]
    rw [kfRewrite, h1, List.map_map, List.map_map]
    exact List.map_congr_left fun t _ => kfText_kfTokM sk locals hsk t
  · simp only [kfSeps, kfValue, String.toList_ofList, hm]
    rw [kfRewrite, h2]

/-- Rewriting with no local name changes nothing (css.keyframes.unknown). -/
theorem kfValue_nil (sk : String → String) (v : String) : kfValue sk [] v = v := by
  have : (tokSplit kfSep (kfMarks .out v.toList)).map (kfTokM sk []) =
      tokSplit kfSep (kfMarks .out v.toList) := by
    conv => rhs; rw [← List.map_id (tokSplit kfSep (kfMarks .out v.toList))]
    apply List.map_congr_left
    intro t _
    simp [kfTokM]
  simp only [kfValue, kfRewrite, this, joinToks_tokSplit, kfMarks_chars]
  simp

/-! ### Words and names -/

/-- A code point that ends no token and starts no string, escape or comment (step 4 of
    sec-css-keyframes-effective). -/
def kfClean (c : Char) : Bool :=
  !(isKfPlain c || c == '!' || c == '\\' || c == '"' || c == '\'' || c == '/')

theorem kfMarks_clean : ∀ (u S : List Char), (∀ c ∈ u, kfClean c = true) →
    kfMarks .out (u ++ S) = u.map (·, .tok) ++ kfMarks .out S
  | [], S, _ => rfl
  | c :: u, S, h => by
    have hc := h c (List.mem_cons_self ..)
    simp only [kfClean, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    have ih := kfMarks_clean u S fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [kfMarks, kfStep, h1, h2, h3, h4, h5, h6, ih]

/-- A nonempty string of clean code points is a word (`KfWord`): ASCII letters, digits, `-`, `_`
    and code points above U+00A0 that are not white space, for example. -/
theorem kfWord_clean (u : String) (hne : u.toList ≠ []) (h : ∀ c ∈ u.toList, kfClean c = true) :
    KfWord u := ⟨hne, fun S => kfMarks_clean u.toList S h⟩

/-- A comment, without `*` inside it, is not part of what follows it (step 4 of
    sec-css-keyframes-effective, sec-css-keyframes-static). -/
theorem kfMarks_comment (body S : List Char) (h : '*' ∉ body) :
    kfMarks .out ('/' :: '*' :: body ++ '*' :: '/' :: S) =
      ('/' :: '*' :: body ++ ['*', '/']).map (·, .com) ++ kfMarks .out S := by
  have hb : ∀ b : List Char, '*' ∉ b → kfMarks .com (b ++ '*' :: '/' :: S) =
      (b ++ ['*', '/']).map (·, .com) ++ kfMarks .out S := by
    intro b
    induction b with
    | nil => intro _; simp [kfMarks, kfStep]
    | cons c b ih =>
      intro hb
      have hc : (c == '*') = false := by
        simp only [beq_eq_false_iff_ne]; intro he; subst he; simp at hb
      have := ih (fun hm => hb (List.mem_cons_of_mem _ hm))
      simp only [List.cons_append, kfMarks, kfStep, hc, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, this, List.map_cons]
  simp only [List.cons_append, kfMarks, List.head?_cons, List.map_cons]
  have h1 : kfStep .out '/' (some '*') = (.com, .cOpen) := by decide
  rw [h1]
  simp only [kfStep]
  rw [hb body h]

/-- **A comment before the name of a keyframes at-rule is not part of it** (css.keyframes.reference,
    sec-css-keyframes-static): the at-rules `@keyframes /* c */ p` and `@keyframes p` have the
    same name, whatever white space is around the comment. -/
theorem kfName_comment (w body p : String) (hw : ∀ c ∈ w.toList, isWs c = true)
    (hb : '*' ∉ body.toList) : kfName (w ++ "/*" ++ body ++ "*/" ++ p) = kfName p := by
  have hws : ∀ (l S : List Char), (∀ c ∈ l, isWs c = true) →
      ((kfMarks .out (l ++ S)).filter (·.2 != .com)).map (·.1) =
        l ++ ((kfMarks .out S).filter (·.2 != .com)).map (·.1) := by
    intro l S
    induction l with
    | nil => simp
    | cons c l ih =>
      intro h
      have hc := h c (List.mem_cons_self ..)
      have hs : (c == '/') = false := by
        cases hx : c == '/'
        · rfl
        · rw [beq_iff_eq] at hx; subst hx; revert hc; decide
      have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp [kfMarks, kfStep, hs, isKfPlain, hc, this]
  have hd : ∀ (l S : List Char), (∀ c ∈ l, isWs c = true) → (l ++ S).dropWhile isWs = S.dropWhile isWs := by
    intro l S
    induction l with
    | nil => simp
    | cons c l ih =>
      intro h
      simp [h c (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
  have hl : (w ++ "/*" ++ body ++ "*/" ++ p).toList =
      w.toList ++ ('/' :: '*' :: body.toList ++ '*' :: '/' :: p.toList) := by
    simp [String.toList_append]
  have hf : ∀ l : List Char, (l.map (·, KfMark.com)).filter (·.2 != .com) = [] := by
    intro l; simp [List.filter_eq_nil_iff]
  simp only [kfName, hl, hws _ _ hw, kfMarks_comment _ _ hb, List.filter_append, hf,
    List.nil_append, hd _ _ hw]

/-- The name of a keyframes at-rule whose prelude has only clean code points is the prelude
    (sec-css-keyframes-static). -/
theorem kfName_clean (p : String) (h : ∀ c ∈ p.toList, kfClean c = true) : kfName p = p := by
  have hm := kfMarks_clean p.toList [] h
  simp only [List.append_nil, kfMarks] at hm
  have hws : ∀ c ∈ p.toList, isWs c = false := by
    intro c hc
    have := h c hc
    simp only [kfClean, isKfPlain, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at this
    exact this.1.1.1.1.1.1.1.1
  have hd : ∀ l : List Char, (∀ c ∈ l, isWs c = false) → l.dropWhile isWs = l := by
    intro l hl
    cases l with
    | nil => rfl
    | cons c l => simp [hl c (List.mem_cons_self ..)]
  have hf : ((p.toList.map (·, KfMark.tok)).filter (·.2 != .com)).map (·.1) = p.toList := by
    rw [List.filter_eq_self.mpr (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨c, _, rfl⟩ := hx; rfl),
      List.map_map]
    have : ((fun x => x.1) ∘ fun c => (c, KfMark.tok)) = (id : Char → Char) := rfl
    rw [this, List.map_id]
  simp only [kfName, hm, hf, hd _ hws]
  rw [hd _ (fun c hc => hws c (by simpa using hc))]
  simp

/-- **A reference that is directly followed by `!important` or by a comment, or that follows a
    comment, is a token** (css.keyframes.reference, step 4 of sec-css-keyframes-effective): for a
    word `k` and any text `S`, the first token of `k!S` and of `k/*c*/S` is `k`, and so is the
    first nonempty token of `/*c*/k!S`; so `kfValue` replaces it when it is a local name
    (`kfValue_tokens`). -/
theorem kfTokens_adjacent (k : String) (hk : KfWord k) (body S : List Char) (hb : '*' ∉ body) :
    (kfTokens (String.ofList (k.toList ++ '!' :: S))).head? = some (true, k) ∧
    (kfTokens (String.ofList (k.toList ++ ('/' :: '*' :: body ++ '*' :: '/' :: S)))).head? =
      some (true, k) ∧
    (kfTokens (String.ofList ('/' :: '*' :: body ++ '*' :: '/' :: (k.toList ++ '!' :: S))))[body.length + 4]? =
      some (true, k) := by
  have hfree : ∀ x ∈ k.toList.map (·, KfMark.tok), kfSep x = false := by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨c, _, rfl⟩ := hx; rfl
  have ht : kfText (k.toList.map (·, KfMark.tok)) = (true, k) := by
    have h : ((fun x => x.1) ∘ fun c => (c, KfMark.tok)) = (id : Char → Char) := rfl
    have hne := hk.1
    simp only [kfText, List.map_map, h, List.map_id, String.ofList_toList]
    simp [hne]
  have hx : ∀ S, tokSplit kfSep (kfMarks .out (k.toList ++ '!' :: S)) =
      k.toList.map (·, .tok) :: tokSplit kfSep (kfMarks .out S) := by
    intro S
    have h1 : ∀ n, kfStep .out '!' n = (.delim, .out) := by intro n; simp [kfStep]
    rw [hk.2]
    simp only [kfMarks, h1]
    exact tokSplit_first kfSep _ _ _ hfree rfl
  have hsep : ∀ (l : List Char) (L : List (Char × KfMark)),
      tokSplit kfSep (l.map (·, .com) ++ L) = List.replicate l.length [] ++ tokSplit kfSep L := by
    intro l L
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.cons_append, tokSplit, List.length_cons, List.replicate_succ]
      rw [ite_eq_left (by rfl), ih]
  refine ⟨?_, ?_, ?_⟩
  · simp only [kfTokens, String.toList_ofList, hx, List.map_cons, List.head?_cons, ht]
  · simp only [kfTokens, String.toList_ofList]
    rw [hk.2, kfMarks_comment _ _ hb]
    simp only [List.cons_append, List.map_cons]
    rw [tokSplit_first kfSep _ _ _ hfree rfl]
    simp [ht]
  · simp only [kfTokens, String.toList_ofList]
    rw [kfMarks_comment _ _ hb, hsep, hx, List.map_append, List.getElem?_append_right (by simp)]
    simp [ht]

/-! ### The keyframes theorems -/

/-- **Theorem (css.keyframes.reference, css.keyframes.unknown).** A token of an `animation`
    declaration, outside strings, that is a local keyframes name is replaced by the scoped name of
    that local name, which is the effective name of every keyframes at-rule outside global blocks
    that defines it (with the prelude `p`), wherever the at-rule is (before or after the
    declaration, at any depth); any other token is unchanged. -/
theorem kfTok_ref (sk : String → String) (sheet : List Item) (t : String)
    (ht : t ∈ localKeyframes sheet) (p : String) (hp : (false, p) ∈ kfRules false sheet)
    (htp : t = kfName p) (hng : startsWith' "-global-" (kfName p) = false) :
    kfTok sk (localKeyframes sheet) (true, t) = (true, kfEffName sk false p) := by
  have _ := hp
  subst htp
  simp [kfTok, ht, kfEffName, hng]

theorem kfTok_unknown (sk : String → String) (locals : List String) (t : Bool × String)
    (ht : locals.contains t.2 = false) : kfTok sk locals t = t := by
  simp only [kfTok, ht, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- A token that contains a string is unchanged (step 4 of sec-css-keyframes-effective). -/
theorem kfTok_string (sk : String → String) (locals : List String) (t : String) :
    kfTok sk locals (false, t) = (false, t) := by simp [kfTok]

/-- The scoped keyframes name of the reference implementation is a word when the hash is made of
    clean code points and the name is a word (hypothesis of `kfValue_tokens`). -/
theorem kfWord_append (a b : String) (ha : ∀ c ∈ a.toList, kfClean c = true) (hb : KfWord b) :
    KfWord (a ++ b) := by
  refine ⟨by simp [hb.1], fun S => ?_⟩
  rw [String.toList_append, List.append_assoc, kfMarks_clean _ _ ha, hb.2, List.map_append,
    List.append_assoc]

/-- **Theorem (css.keyframes.scoped).** A keyframes at-rule outside global blocks whose name does
    not begin with `-global-` gets a name different from the written one, when scoped keyframes
    names differ from the local names they stand for. -/
theorem kfEffName_scoped (sk : String → String) (hsk : ∀ p, sk p ≠ p) (p : String)
    (hng : startsWith' "-global-" (kfName p) = false) : kfEffName sk false p ≠ kfName p := by
  simp [kfEffName, hng, hsk]

/-- **Theorem (css.keyframes.global-prefix).** A keyframes at-rule whose name is `-global-k`
    defines `k`. -/
theorem kfEffName_global (sk : String → String) (g : Bool) (p k : String)
    (hp : kfName p = "-global-" ++ k) : kfEffName sk g p = k := by
  have : startsWith' "-global-" ("-global-" ++ k) = true := by
    simp [startsWith', isPrefix]
  simp only [kfEffName, hp, this, ↓reduceIte, String.toList_append]
  simp

/-- **Theorem (css.keyframes.global-block).** A keyframes at-rule inside a global block keeps its
    name (unless it begins with `-global-`). -/
theorem kfEffName_inGlobal (sk : String → String) (p : String)
    (hng : startsWith' "-global-" (kfName p) = false) : kfEffName sk true p = kfName p := by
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
    that is a local keyframes name replaced by its scoped name (`kfValue_tokens`; in any rule, including global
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
    global blocks whose name does not start with `-global-` is renamed to the scoped name. -/
theorem kfSheet_renamed (sk : String → String) (sheet : List Item) (p : String)
    (hp : (false, p) ∈ kfRules false sheet) (hg : startsWith' "-global-" (kfName p) = false) :
    (false, sk (kfName p)) ∈ kfRules false (kfSheet sk sheet) := by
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
    (hp1 : (false, p1) ∈ kfRules false s1) (hg1 : startsWith' "-global-" (kfName p1) = false)
    (hp2 : (false, p2) ∈ kfRules false s2) (hg2 : startsWith' "-global-" (kfName p2) = false) :
    (false, kfScopedName h1 (kfName p1)) ∈ kfRules false (kfSheet (kfScopedName h1) s1) ∧
    (false, kfScopedName h2 (kfName p2)) ∈ kfRules false (kfSheet (kfScopedName h2) s2) ∧
    kfScopedName h1 (kfName p1) ≠ kfScopedName h2 (kfName p2) ∧
    kfScopedName h1 (kfName p1) ≠ kfName p1 ∧ kfScopedName h2 (kfName p2) ≠ kfName p2 :=
  ⟨kfSheet_renamed _ s1 p1 hp1 hg1, kfSheet_renamed _ s2 p2 hp2 hg2,
    fun he => hne (kfScopedName_inj h1 h2 _ _ hd1 hd2 he).1, kfScopedName_ne h1 _,
    kfScopedName_ne h2 _⟩

end SvelteStyle
