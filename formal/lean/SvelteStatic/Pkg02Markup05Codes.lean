/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: SvelteIgnoreCodes (sec-svelteignorecodes),
  the function `Ctx.ignoreCodes` of the model, stated on the text of a comment.

  * `IgnoreText data text`: the data matches `^\s*svelte-ignore\s`, and `text` is what follows the
    match (markup.ignore.syntax). `isIgnoreComment_iff` proves that the model recognizes exactly these.
  * `Words cs ws`: the successive matches of `[\w$-]+` in `cs`, each with whether a `,` follows it
    immediately. `words_total` and `words_unique`: every text has exactly one such list.
  * `Listed runes text w`: `w` is a word of the code list (markup.ignore.runes-list,
    markup.ignore.legacy-list). `Ignores runes text code`: the code is ignored.
  * `ignoreCodes_iff`: `Ctx.ignoreCodes` gives, among the warning codes, exactly these.
-/
import SvelteStatic.UnifiedCodes
import SvelteStatic.CodesTheorems

namespace SvelteStatic.Pkg02Markup05

open SvelteCore

/-! ## The form of a `svelte-ignore` comment (markup.ignore.syntax) -/

/-- The data of a comment matches the regular expression `^\s*svelte-ignore\s`, and `text` is its
    **code list text**, the text after the match (sec-svelte-ignore, markup.ignore.syntax). -/
def IgnoreText (data : String) (text : List Char) : Prop :=
  ∃ ws w, data.toList = ws ++ "svelte-ignore".toList ++ w :: text ∧
    (∀ c ∈ ws, isJsWhitespace c = true) ∧ isJsWhitespace w = true

theorem dropWhile_append_of_all {p : Char → Bool} {a b : List Char} (h : ∀ c ∈ a, p c = true)
    (hb : ∀ c, b.head? = some c → p c = false) : (a ++ b).dropWhile p = b := by
  induction a with
  | nil =>
    cases b with
    | nil => rfl
    | cons c b => simp [hb c rfl]
  | cons c a ih =>
    rw [List.cons_append, List.dropWhile_cons, ite_eq_left (h c List.mem_cons_self)]
    exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem ignore_split {data : String} {text : List Char} (h : IgnoreText data text) :
    ∃ w, isJsWhitespace w = true ∧ data.toList.dropWhile isJsWhitespace = "svelte-ignore".toList ++ w :: text := by
  obtain ⟨ws, w, h, h1, h2⟩ := h
  refine ⟨w, h2, ?_⟩
  rw [h, List.append_assoc]
  refine dropWhile_append_of_all h1 (fun c hc => ?_)
  have : c = 's' := by
    have h : ("svelte-ignore".toList ++ w :: text).head? = some 's' := rfl
    rw [h] at hc; exact (Option.some.inj hc).symm
  subst this; decide

/-- **markup.ignore.syntax, the form**: the model treats a comment as a `svelte-ignore` comment
    exactly when its data is optional white space, `svelte-ignore`, a white space code point and
    any text. -/
theorem isIgnoreComment_iff (data : String) :
    isIgnoreComment data = true ↔ ∃ text, IgnoreText data text := by
  constructor
  · intro h
    simp only [isIgnoreComment, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    generalize hr : (data.toList.dropWhile isJsWhitespace).drop "svelte-ignore".toList.length = r at h2
    cases r with
    | nil => simp at h2
    | cons w text =>
      refine ⟨text, data.toList.takeWhile isJsWhitespace, w, ?_, ?_, by simpa using h2⟩
      · rw [← hr, List.append_assoc]
        rw [← h1, List.length_take]
        have hl : "svelte-ignore".toList.length ≤ (data.toList.dropWhile isJsWhitespace).length := by
          have := congrArg List.length h1
          rw [List.length_take] at this; omega
        rw [Nat.min_eq_left hl, List.take_append_drop, List.takeWhile_append_dropWhile]
      · exact fun c hc => List.all_eq_true.mp (List.all_takeWhile) c hc
  · rintro ⟨text, h⟩
    obtain ⟨w, hw, h⟩ := ignore_split h
    simp only [isIgnoreComment, h, Bool.and_eq_true, beq_iff_eq]
    exact ⟨List.take_left, by rw [List.drop_left]; simpa using hw⟩

/-- A comment has one code list text. -/
theorem ignoreText_unique {data : String} {a b : List Char} (ha : IgnoreText data a)
    (hb : IgnoreText data b) : a = b := by
  obtain ⟨w, _, h⟩ := ignore_split ha
  obtain ⟨w', _, h'⟩ := ignore_split hb
  rw [h] at h'
  have := List.append_cancel_left h'
  injection this

/-! ## The words of a code list -/

/-- A code point of the class `[\w$-]` (sec-svelteignorecodes): an ASCII letter or digit, `_`, `$`
    or `-`. -/
def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || c == '-'

/-- `Words cs ws`: the successive matches of the regular expression `[\w$-]+` in `cs` are the words of
    `ws`, in order, each with whether a `,` follows it immediately (sec-svelteignorecodes). A match
    is a maximal run of code points of the class. -/
inductive Words : List Char → List (String × Bool) → Prop
  | done {cs : List Char} : (∀ c ∈ cs, isWordChar c = false) → Words cs []
  | word {gap w rest : List Char} {ws : List (String × Bool)} :
      (∀ c ∈ gap, isWordChar c = false) → w ≠ [] → (∀ c ∈ w, isWordChar c = true) →
      (∀ c, rest.head? = some c → isWordChar c = false) → Words rest ws →
      Words (gap ++ (w ++ rest)) ((String.ofList w, rest.head? == some ',') :: ws)

theorem head_dropWhile {p : Char → Bool} : ∀ (l : List Char) (c : Char),
    (l.dropWhile p).head? = some c → p c = false
  | [], _, h => by cases h
  | a :: l, c, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact head_dropWhile l c h
    · rename_i hp
      cases h; simpa using hp

theorem drop_takeWhile {p : Char → Bool} : ∀ l : List Char,
    l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => rfl
  | a :: l => by
    rw [List.takeWhile_cons, List.dropWhile_cons]
    split
    · simpa using drop_takeWhile l
    · rfl

/-- The scan of the model finds the words. -/
theorem words_scan (k : Nat) : ∀ cs : List Char, cs.length < k →
    Words cs (Ctx.ignoreCodes.words isWordChar k cs) := by
  induction k with
  | zero => intro cs h; omega
  | succ k ih =>
    intro cs hk
    unfold Ctx.ignoreCodes.words
    dsimp only
    split
    · rename_i h
      refine .done (fun c hc => ?_)
      have h2 := List.takeWhile_append_dropWhile (p := fun c => !isWordChar c) (l := cs)
      rw [List.isEmpty_iff.mp h, List.append_nil] at h2
      rw [← h2] at hc
      simpa using List.all_eq_true.mp List.all_takeWhile c hc
    · rename_i h
      rw [drop_takeWhile]
      generalize hd : cs.dropWhile (fun c => !isWordChar c) = d at h ⊢
      have hhead : ∀ c, d.head? = some c → isWordChar c = true := fun c hc => by
        rw [← hd] at hc; simpa using head_dropWhile _ _ hc
      have hw : d.takeWhile isWordChar ≠ [] := by
        cases d with
        | nil => simp at h
        | cons a d => rw [List.takeWhile_cons, ite_eq_left (hhead a rfl)]; simp
      have hcs : cs = cs.takeWhile (fun c => !isWordChar c) ++
          (d.takeWhile isWordChar ++ d.dropWhile isWordChar) := by
        rw [List.takeWhile_append_dropWhile, ← hd, List.takeWhile_append_dropWhile]
      have hlen : (d.dropWhile isWordChar).length < cs.length := by
        have := congrArg List.length hcs
        have h0 : 0 < (d.takeWhile isWordChar).length := List.length_pos_iff.mpr hw
        simp only [List.length_append] at this; omega
      have key := Words.word (gap := cs.takeWhile (fun c => !isWordChar c))
        (fun c hc => by simpa using List.all_eq_true.mp List.all_takeWhile c hc) hw
        (fun c hc => List.all_eq_true.mp List.all_takeWhile c hc)
        (fun c hc => head_dropWhile _ c hc) (ih (d.dropWhile isWordChar) (by omega))
      rw [← hcs] at key
      exact key

/-- Every text has a list of words. -/
theorem words_total (cs : List Char) : ∃ ws, Words cs ws :=
  ⟨_, words_scan _ cs (Nat.lt_succ_self _)⟩

theorem split_run {p : Char → Bool} {a b a' b' : List Char} (ha : ∀ c ∈ a, p c = true)
    (ha' : ∀ c ∈ a', p c = true) (hb : ∀ c, b.head? = some c → p c = false)
    (hb' : ∀ c, b'.head? = some c → p c = false) (h : a ++ b = a' ++ b') : a = a' ∧ b = b' := by
  have h1 := dropWhile_append_of_all ha hb
  have h2 := dropWhile_append_of_all ha' hb'
  rw [h, h2] at h1
  subst h1
  exact ⟨List.append_cancel_right h, rfl⟩

/-- A text has only one list of words, so `Words` defines the matches of the regular expression. -/
theorem words_unique {cs : List Char} {a b : List (String × Bool)} (ha : Words cs a) :
    Words cs b → a = b := by
  induction ha generalizing b with
  | done h =>
    intro hb
    cases hb with
    | done => rfl
    | @word gap w rest ws hg hw hc hr hrest =>
      obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil hw
      have := h c (by simp)
      rw [hc c (by simp)] at this; cases this
  | @word gap w rest ws hg hw hc hr hrest ih =>
    intro hb
    generalize hk : gap ++ (w ++ rest) = cs at hb
    cases hb with
    | done h =>
      subst hk
      obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil hw
      have := h c (by simp)
      rw [hc c (by simp)] at this; cases this
    | @word gap' w' rest' ws' hg' hw' hc' hr' hrest' =>
      have hh : ∀ {w rest : List Char}, w ≠ [] → (∀ c ∈ w, isWordChar c = true) →
          ∀ c, (w ++ rest).head? = some c → (!isWordChar c) = false := by
        intro w rest hw hc c h
        obtain ⟨d, w', rfl⟩ := List.exists_cons_of_ne_nil hw
        cases h
        have := hc c List.mem_cons_self
        simp [this]
      obtain ⟨_, h2⟩ := split_run (p := fun c => !isWordChar c) (by simpa using hg)
        (by simpa using hg') (hh hw hc) (hh hw' hc') hk
      obtain ⟨rfl, rfl⟩ := split_run hc hc' hr hr' h2
      rw [ih hrest']

/-- Code points outside the class before a text do not change its words. -/
theorem words_gap {c : Char} {cs : List Char} {ws : List (String × Bool)} (hc : isWordChar c = false)
    (h : Words cs ws) : Words (c :: cs) ws := by
  cases h with
  | done h => exact .done (by simpa [hc] using h)
  | @word gap w rest ws hg hw hw' hr hrest =>
    exact .word (gap := c :: gap) (by simpa [hc] using hg) hw hw' hr hrest

theorem whitespace_not_word {c : Char} (h : isJsWhitespace c = true) : isWordChar c = false := by
  have hn : c.toNat ∈ [32, 9, 10, 13, 11, 12] ∨ 127 < c.toNat := by
    simp only [isJsWhitespace, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have e : ∀ d : Char, c = d → c.toNat = d.toNat := fun d h => by rw [h]
    rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
      first
        | (left; rw [e _ h]; decide)
        | (left; rw [h]; decide)
        | (right; omega)
  simp only [isWordChar, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
    ge_iff_le, UInt32.le_iff_toNat_le]
  have hv : c.val.toNat = c.toNat := rfl
  simp only [hv]
  have ne : ∀ d : Char, c.toNat ≠ d.toNat → c ≠ d := fun d h h' => h (by rw [h'])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ne _ ?_⟩, ne _ ?_⟩, ne _ ?_⟩ <;>
    simp <;> omega

/-! ## The code list (markup.ignore.runes-list, markup.ignore.legacy-list) -/

/-- **A word of the code list** of a `svelte-ignore` comment with the code list text `text`. In runes
    mode (markup.ignore.runes-list) the list ends at the first word that no `,` immediately follows:
    every word before `w` has one. In legacy mode (markup.ignore.legacy-list) every word is listed. -/
def Listed (runes : Bool) (text : List Char) (w : String) : Prop :=
  ∃ pre comma post, Words text (pre ++ (w, comma) :: post) ∧ (runes = true → ∀ p ∈ pre, p.2 = true)

/-- **The codes that a `svelte-ignore` comment ignores** (SvelteIgnoreCodes, sec-svelteignorecodes):
    in runes mode the listed words that are warning codes; in legacy mode every listed word, and the
    replacement of a listed word that is not a warning code, if the replacement is one. -/
def Ignores (runes : Bool) (text : List Char) (code : String) : Prop :=
  if runes then Listed true text code ∧ code ∈ warningCodes
  else ∃ w, Listed false text w ∧
    (code = w ∨ (w ∉ warningCodes ∧ ignoreReplacement w = code ∧ code ∈ warningCodes))

/-- The words up to the first one without a comma. -/
theorem mem_upto (w : String) : ∀ ws : List (String × Bool),
    w ∈ Ctx.ignoreCodes.upto ws ↔
      ∃ pre comma post, ws = pre ++ (w, comma) :: post ∧ ∀ p ∈ pre, p.2 = true
  | [] => by simp [Ctx.ignoreCodes.upto]
  | (v, b) :: ws => by
    unfold Ctx.ignoreCodes.upto
    have ih := mem_upto w ws
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨[], b, ws, rfl, by simp⟩
      · cases b with
        | false => simp at h
        | true =>
          obtain ⟨pre, comma, post, rfl, hp⟩ := ih.mp (by simpa using h)
          exact ⟨(v, true) :: pre, comma, post, rfl, by simpa using hp⟩
    · rintro ⟨pre, comma, post, h, hp⟩
      cases pre with
      | nil => cases h; exact List.mem_cons_self
      | cons p pre =>
        cases h
        have hb : b = true := hp (v, b) List.mem_cons_self
        subst hb
        refine List.mem_cons_of_mem _ ?_
        simpa using ih.mpr ⟨pre, comma, post, rfl, fun p hp' => hp p (List.mem_cons_of_mem _ hp')⟩

theorem ignoreCodes_eq {data : String} {text : List Char} (h : IgnoreText data text)
    (runes : Bool) : ∃ ws, Words text ws ∧ Ctx.ignoreCodes runes data =
      if runes then Ctx.ignoreCodes.upto ws else ws.flatMap (fun p => [p.1, ignoreReplacement p.1]) := by
  obtain ⟨w, hw, h⟩ := ignore_split h
  have hrest : (data.toList.dropWhile isJsWhitespace).drop "svelte-ignore".length = w :: text := by
    rw [h]; exact List.drop_left
  obtain ⟨ws, hws⟩ := words_total text
  refine ⟨ws, hws, ?_⟩
  have hscan : Ctx.ignoreCodes.words isWordChar ((w :: text).length + 1) (w :: text) = ws :=
    words_unique (words_scan _ _ (Nat.lt_succ_self _)) (words_gap (whitespace_not_word hw) hws)
  unfold Ctx.ignoreCodes
  dsimp only
  rw [hrest]
  change (if runes = true then Ctx.ignoreCodes.upto
      (Ctx.ignoreCodes.words isWordChar ((w :: text).length + 1) (w :: text)) else
      (Ctx.ignoreCodes.words isWordChar ((w :: text).length + 1) (w :: text)).flatMap _) = _
  rw [hscan]
  rfl

/-- **markup.ignore.runes-list**: in runes mode, the words that the model reads are the listed ones. -/
theorem mem_ignoreCodes_runes {data : String} {text : List Char} (h : IgnoreText data text)
    (w : String) : w ∈ Ctx.ignoreCodes true data ↔ Listed true text w := by
  obtain ⟨ws, hws, he⟩ := ignoreCodes_eq h true
  rw [he, ite_eq_left rfl, mem_upto]
  constructor
  · rintro ⟨pre, comma, post, rfl, hp⟩
    exact ⟨pre, comma, post, hws, fun _ => hp⟩
  · rintro ⟨pre, comma, post, hw, hp⟩
    exact ⟨pre, comma, post, words_unique hws hw, hp rfl⟩

/-- **markup.ignore.legacy-list**: in legacy mode, the model reads every word and its replacement. -/
theorem mem_ignoreCodes_legacy {data : String} {text : List Char} (h : IgnoreText data text)
    (code : String) : code ∈ Ctx.ignoreCodes false data ↔
      ∃ w, Listed false text w ∧ (code = w ∨ code = ignoreReplacement w) := by
  obtain ⟨ws, hws, he⟩ := ignoreCodes_eq h false
  rw [he]
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨w, comma⟩, hm, hc⟩
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
    exact ⟨w, ⟨pre, comma, post, hws, by simp⟩, hc⟩
  · rintro ⟨w, ⟨pre, comma, post, hw, _⟩, hc⟩
    exact ⟨(w, comma), by rw [words_unique hws hw]; simp, hc⟩

/-- The replacement of a warning code is the code itself. -/
theorem replacement_of_warning : ∀ w ∈ warningCodes, ignoreReplacement w = w := by
  decide +kernel

/-- **SvelteIgnoreCodes** (sec-svelteignorecodes): among the warning codes, the codes that the model
    ignores for a comment are those of `Ignores`. -/
theorem ignoreCodes_iff {data : String} {text : List Char} (h : IgnoreText data text) (runes : Bool)
    {code : String} (hc : code ∈ warningCodes) :
    code ∈ Ctx.ignoreCodes runes data ↔ Ignores runes text code := by
  cases runes with
  | true =>
    rw [mem_ignoreCodes_runes h]
    simp [Ignores, hc]
  | false =>
    rw [mem_ignoreCodes_legacy h]
    simp only [Ignores, Bool.false_eq_true, ↓reduceIte]
    refine exists_congr (fun w => and_congr_right (fun _ => ?_))
    constructor
    · rintro (rfl | rfl)
      · exact .inl rfl
      · by_cases hw : w ∈ warningCodes
        · exact .inl (replacement_of_warning w hw)
        · exact .inr ⟨hw, rfl, hc⟩
    · rintro (h | ⟨_, h, _⟩)
      · exact .inl h
      · exact .inr h.symm

/-- The name of a code as Annex C writes it, for the comparison with the words of a comment
    (sec-diagnostic-codes): the constructor name, as `UCode.name`. -/
def codeName : Unified.UCode → String
  | .es c => match Lean.toJson c with | .str s => s | _ => ""
  | c => c.name

/-- Every warning code of the model is one of *warningCodes* (sec-svelteignorecodes), so a
    `svelte-ignore` comment can name it. -/
theorem warning_listed (c : Unified.UCode) (h : c.severity = .warning) : codeName c ∈ warningCodes := by
  cases c with
  | base c => cases c <;> first | (cases h; done) | decide +kernel
  | ext c => cases c <;> first | (cases h; done) | decide +kernel
  | es c => cases c <;> first | (cases h; done) | decide +kernel
  | a11y c => cases c <;> decide +kernel
  | new c => cases c <;> first | (cases h; done) | decide +kernel

end SvelteStatic.Pkg02Markup05
