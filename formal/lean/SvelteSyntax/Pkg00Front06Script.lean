/-
  Annex D.4 (SvelteSyntax), work package 00-front-06: the content of a script (sec-externalprogram step 2) as a *Module*
  of ECMA-262, on code points.

  `moduleTokens` reads the tokens of a text from a position: white space and comments, string and template literals and
  the nesting of `{` and `${` are read here, so that a text that ends inside a literal or a comment is seen to be no
  token; the other tokens, and what a list of tokens is, are `Parts.moduleToken` and `Parts.moduleItems`. A
  *HashbangComment* is read only where the parsed text begins, at the position 0.

  `Inside` says that a position is inside a string literal, a template literal or a block comment of the content, and
  `inside_fails` that a text that ends there is no *Module*.
-/
import SvelteSyntax.Pkg00Front06

namespace SvelteSyntax.Pkg00Front06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
open SvelteSyntax.Pkg00Front01 (WsAt WsRun)
open SvelteSyntax.Pkg00Front05 (Tok Lex Comment OpenComment tok tok_iff tok_le tok_comment tok_space isLineEnd lineEnd lt_of_get)

variable {P : Parts} {S T : Array Nat} {i j k q e f r n a b d : Nat} {toks : List Tok}

/-! ## Literals -/

/-- The end of a string literal with the quotation mark `d`, from the position `k` in it (ECMA-262 12.9.4): `\` takes
    the next code point with it, also a line terminator, and a line feed or carriage return is not allowed otherwise. -/
def stringEnd (T : Array Nat) (d : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, k =>
    match T[k]? with
    | none => none
    | some c =>
      if c = d then some (k + 1)
      else if c = 92 then
        match T[k + 1]? with
        | none => none
        | some x => if x = 13 ∧ T[k + 2]? = some 10 then stringEnd T d n (k + 3) else stringEnd T d n (k + 2)
      else if c = 10 ∨ c = 13 then none else stringEnd T d n (k + 1)

/-- The end of a part of a template literal from the position `k` in it (ECMA-262 12.9.6): after the closing `` ` ``
    (`false`), or after `${` (`true`). -/
def templateEnd (T : Array Nat) : Nat → Nat → Option (Nat × Bool)
  | 0, _ => none
  | n + 1, k =>
    match T[k]? with
    | none => none
    | some c =>
      if c = 96 then some (k + 1, false)
      else if c = 36 ∧ T[k + 1]? = some 123 then some (k + 2, true)
      else if c = 92 then
        match T[k + 1]? with
        | none => none
        | some _ => templateEnd T n (k + 2)
      else templateEnd T n (k + 1)

/-- **`k` is inside the string literal** whose text goes on at `a`: from `a` to `k` there are only string characters and escape
    sequences (ECMA-262 12.9.4), and no quotation mark `d` that closes the literal. The last constructor is a `\`
    directly before `k`. -/
inductive InString (S : Array Nat) (d : Nat) : Nat → Nat → Prop
  | here {k : Nat} : InString S d k k
  | char {a k c : Nat} : S[a]? = some c → c ≠ d → c ≠ 92 → c ≠ 10 → c ≠ 13 → InString S d (a + 1) k → InString S d a k
  | escape {a k x : Nat} : S[a]? = some 92 → S[a + 1]? = some x → ¬ (x = 13 ∧ S[a + 2]? = some 10) → InString S d (a + 2) k →
      InString S d a k
  | lineEnd {a k : Nat} : S[a]? = some 92 → S[a + 1]? = some 13 → S[a + 2]? = some 10 → InString S d (a + 3) k → InString S d a k
  | slash {a : Nat} : S[a]? = some 92 → InString S d a (a + 1)

/-- **`k` is inside the template literal** whose text goes on at `a`, and not inside a `${ }` of it. -/
inductive InTemplate (S : Array Nat) : Nat → Nat → Prop
  | here {k : Nat} : InTemplate S k k
  | char {a k c : Nat} : S[a]? = some c → c ≠ 96 → c ≠ 92 → ¬ (c = 36 ∧ S[a + 1]? = some 123) → InTemplate S (a + 1) k →
      InTemplate S a k
  | escape {a k x : Nat} : S[a]? = some 92 → S[a + 1]? = some x → InTemplate S (a + 2) k → InTemplate S a k
  | slash {a : Nat} : S[a]? = some 92 → InTemplate S a (a + 1)

/-- The source text up to `k`: the text that is parsed (sec-externalprogram step 2). -/
def upTo (S : Array Nat) (k : Nat) : Array Nat := S.extract 0 k

theorem upTo_get : (upTo S k)[j]? = if j < k then S[j]? else none := by
  unfold upTo
  rw [Array.getElem?_extract]
  simp only [Nat.zero_add, Nat.sub_zero]
  by_cases h1 : j < k
  · by_cases h2 : j < S.size
    · rw [ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right (by omega), ite_eq_left h1, Array.getElem?_eq_none (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right h1]

theorem upTo_lt (h : j < k) : (upTo S k)[j]? = S[j]? := by rw [upTo_get, ite_eq_left h]
theorem upTo_ge (h : k ≤ j) : (upTo S k)[j]? = none := by rw [upTo_get, ite_eq_right (by omega)]
theorem upTo_size (h : k ≤ S.size) : (upTo S k).size = k := by simp [upTo, Nat.min_eq_left h]

theorem InString.le (h : InString S d a k) : a ≤ k := by induction h <;> omega
theorem InTemplate.le (h : InTemplate S a k) : a ≤ k := by induction h <;> omega

/-- A text that ends inside a string literal does not have the end of it. -/
theorem InString.none (h : InString S d a k) (hd : d ≠ 92) : ∀ n, stringEnd (upTo S k) d n a = none := by
  induction h with
  | here => intro n; cases n with | zero => rfl | succ n => simp only [stringEnd, upTo_ge (Nat.le_refl _)]
  | @char a k c h1 h2 h3 h4 h5 h6 ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have := h6.le
      simp only [stringEnd, upTo_lt (S := S) (show a < k by omega), h1]
      rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right (by omega)]
      exact ih n
  | @escape a k x h1 h2 h3 h4 ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have := h4.le
      simp only [stringEnd, upTo_lt (S := S) (show a < k by omega), upTo_lt (S := S) (show a + 1 < k by omega), h1, h2]
      rw [ite_eq_right (Ne.symm hd), ite_eq_left trivial, ite_eq_right]
      · exact ih n
      · rintro ⟨h5, h6⟩
        rw [upTo_get] at h6
        split at h6
        · exact h3 ⟨h5, h6⟩
        · cases h6
  | @lineEnd a k h1 h2 h3 h4 ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have := h4.le
      simp only [stringEnd, upTo_lt (S := S) (show a < k by omega), upTo_lt (S := S) (show a + 1 < k by omega),
        upTo_lt (S := S) (show a + 2 < k by omega), h1, h2, h3]
      rw [ite_eq_right (Ne.symm hd), ite_eq_left trivial, ite_eq_left ⟨trivial, trivial⟩]
      exact ih n
  | @slash a h1 =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [stringEnd, upTo_lt (S := S) (Nat.lt_succ_self a), upTo_ge (S := S) (Nat.le_refl (a + 1)), h1]
      rw [ite_eq_right (Ne.symm hd), ite_eq_left trivial]

theorem InTemplate.none (h : InTemplate S a k) : ∀ n, templateEnd (upTo S k) n a = none := by
  induction h with
  | here => intro n; cases n with | zero => rfl | succ n => simp only [templateEnd, upTo_ge (Nat.le_refl _)]
  | @char a k c h1 h2 h3 h4 h6 ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have := h6.le
      simp only [templateEnd, upTo_lt (S := S) (show a < k by omega), h1]
      rw [ite_eq_right h2, ite_eq_right, ite_eq_right h3]
      · exact ih n
      · rintro ⟨h5, h7⟩
        rw [upTo_get] at h7
        split at h7
        · exact h4 ⟨h5, h7⟩
        · cases h7
  | @escape a k x h1 h2 h4 ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have := h4.le
      simp only [templateEnd, upTo_lt (S := S) (show a < k by omega), upTo_lt (S := S) (show a + 1 < k by omega), h1, h2]
      rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left trivial]
      exact ih n
  | @slash a h1 =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [templateEnd, upTo_lt (S := S) (Nat.lt_succ_self a), upTo_ge (S := S) (Nat.le_refl (a + 1)), h1]
      rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left trivial]

/-! ## The tokens of a module -/

/-- Where the scan is: the open `{` (`false`) and `${` (`true`), the tokens read, and the position after them. -/
structure Scan where
  frames : List Bool
  toks : List Tok
  pos : Nat
deriving Repr, DecidableEq

/-- One step of the scan: a token is read, the text ends after the last token, or the text cannot be tokenized. -/
inductive Step where
  | next (st : Scan)
  | done
  | fail
deriving Repr, DecidableEq

/-- **The token at `q`** (ECMA-262 12), with its end and the open brackets after it. A template literal is read in parts: up to
    `` ` `` or `${`, and from the `}` that closes a `${`. `#!` begins no token. -/
def tokenAt (P : Parts) (T : Array Nat) (st : Scan) (q : Nat) : Option (Nat × List Bool) :=
  let part (fs : List Bool) : Option (Nat × List Bool) :=
    (templateEnd T T.size (q + 1)).map fun p => (p.1, if p.2 then true :: fs else fs)
  match T[q]? with
  | none => none
  | some c =>
    if c = 34 ∨ c = 39 then (stringEnd T c T.size (q + 1)).map (·, st.frames)
    else if c = 96 then part st.frames
    else if c = 123 then some (q + 1, false :: st.frames)
    else if c = 125 then
      match st.frames with
      | true :: fs => part fs
      | false :: fs => some (q + 1, fs)
      | [] => none
    else if c = 35 ∧ T[q + 1]? = some 33 then none
    else match P.moduleToken T st.toks q with
      | .token e => some (e, st.frames)
      | .invalid _ => none

def step (P : Parts) (T : Array Nat) (st : Scan) : Step :=
  match tok T st.pos with
  | none => .fail
  | some q =>
    if T.size ≤ q then (if st.frames = [] then .done else .fail)
    else match tokenAt P T st q with
      | some (e, fs) => if q < e ∧ e ≤ T.size then .next ⟨fs, st.toks ++ [(q, e)], e⟩ else .fail
      | none => .fail

/-- The tokens from the state `st` up to the end of the text. -/
def scan (P : Parts) (T : Array Nat) : Nat → Scan → Option (List Tok)
  | 0, _ => none
  | n + 1, st =>
    match step P T st with
    | .next st' => scan P T n st'
    | .done => some st.toks
    | .fail => none

/-- `Reach P T st st'`: reading tokens from `st`, the scan comes to `st'`. -/
inductive Reach (P : Parts) (T : Array Nat) : Scan → Scan → Prop
  | refl {st : Scan} : Reach P T st st
  | step {st st' st'' : Scan} : step P T st = .next st' → Reach P T st' st'' → Reach P T st st''

/-- **The tokens of a text from a state** to its end (ECMA-262 12). -/
def Tokenized (P : Parts) (T : Array Nat) (st : Scan) (toks : List Tok) : Prop :=
  ∃ st', Reach P T st st' ∧ step P T st' = .done ∧ st'.toks = toks

variable {st st' : Scan}

theorem step_bounds (h : step P T st = .next st') : st.pos < st'.pos ∧ st'.pos ≤ T.size := by
  unfold step at h
  split at h
  · cases h
  · rename_i q hq
    have := tok_le hq
    split at h
    · split at h <;> cases h
    · split at h
      · split at h
        · rename_i h'; cases h; exact ⟨Nat.lt_of_le_of_lt this h'.1, h'.2⟩
        · cases h
      · cases h

theorem scan_sound : ∀ (n : Nat) (st : Scan), scan P T n st = some toks → Tokenized P T st toks := by
  intro n
  induction n with
  | zero => intro st h; cases h
  | succ n ih =>
    intro st h
    unfold scan at h
    split at h
    · rename_i st' h'
      obtain ⟨st'', h1, h2⟩ := ih _ h
      exact ⟨st'', .step h' h1, h2⟩
    · rename_i h'; cases h; exact ⟨st, .refl, h', rfl⟩
    · cases h

theorem scan_complete (h : Tokenized P T st toks) : ∀ n, T.size + 1 - st.pos < n → scan P T n st = some toks := by
  obtain ⟨st', h1, h2, rfl⟩ := h
  induction h1 with
  | refl => intro n hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp only [scan, h2]
  | step h h' ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := step_bounds h
    simp only [scan, h]
    exact ih h2 n (by omega)

theorem scan_iff : scan P T (T.size + 2) st = some toks ↔ Tokenized P T st toks :=
  ⟨scan_sound _ _, fun h => scan_complete h _ (by omega)⟩

/-- Where the scan comes to a state that cannot be read further, the text has no tokens. -/
theorem no_tokens (h : Reach P T st st') (h' : step P T st' = .fail) : ∀ n, scan P T n st = none := by
  induction h with
  | refl => intro n; cases n with | zero => rfl | succ n => simp only [scan, h']
  | step h1 _ ih => intro n; cases n with | zero => rfl | succ n => simp only [scan, h1]; exact ih h' n

/-! ## Modules -/

/-- Where the first token is looked for: after a *HashbangComment*, which is one only at the start of the parsed text
    (ECMA-262 12.5), and at `i` otherwise. -/
def firstToken (T : Array Nat) (i : Nat) : Nat :=
  if i = 0 ∧ T[0]? = some 35 ∧ T[1]? = some 33 then lineEnd T T.size 2 else i

/-- What the text of `T` from `i` on is, if its tokens are a *ModuleItemList* (ECMA-262 16.2). -/
def moduleOf (P : Parts) (T : Array Nat) (i : Nat) : Option Items :=
  (scan P T (T.size + 2) ⟨[], [], firstToken T i⟩).bind (P.moduleItems T)

/-- **The content is a *Module*, except for the early error of an exported name that is not declared**
    (sec-externalprogram step 2). -/
def contentOk (P : Parts) (T : Array Nat) (i : Nat) : Bool := (moduleOf P T i).any fun m => !m.error

/-- The names that `export { x }` mentions and that the module does not declare: an early error of ECMA-262 16.2.1.1. -/
def Items.undeclared (m : Items) : List (List Nat) := m.exported.filter fun x => !m.declared.contains x

/-- The text of `T` from `i` on is a *Module* of ECMA-262, with all its early errors. -/
def isModule (P : Parts) (T : Array Nat) (i : Nat) : Bool := (moduleOf P T i).any fun m => !m.error && m.undeclared.isEmpty

theorem contentOk_iff : contentOk P T i = true ↔
    ∃ toks m, Tokenized P T ⟨[], [], firstToken T i⟩ toks ∧ P.moduleItems T toks = some m ∧ m.error = false := by
  unfold contentOk moduleOf
  simp only [Option.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Option.bind_eq_some_iff, scan_iff]
  constructor
  · rintro ⟨m, ⟨toks, h1, h2⟩, h3⟩; exact ⟨toks, m, h1, h2, h3⟩
  · rintro ⟨toks, m, h1, h2, h3⟩; exact ⟨m, ⟨toks, h1, h2⟩, h3⟩

/-- White space and comments from `k` to `q`. -/
inductive Gap (T : Array Nat) : Nat → Nat → Prop
  | refl {k : Nat} : Gap T k k
  | space {k q : Nat} : WsAt T k → Gap T (k + 1) q → Gap T k q
  | comment {k e q : Nat} : Comment T k e → Gap T e q → Gap T k q

theorem Gap.tok (h : Gap T k q) : tok T k = tok T q := by
  induction h with
  | refl => rfl
  | space h _ ih => rw [tok_space h, ih]
  | comment h _ ih => rw [tok_comment h, ih]

theorem tok_open (h : OpenComment T q) : tok T q = none := by
  cases h' : tok T q with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨c, ht⟩ := tok_iff.mp h'
    have h47 := h.1
    cases ht with
    | done _ hc => rw [Pkg00Front05.commentAt_open.mpr h] at hc; cases hc
    | space hw _ =>
      obtain ⟨x, hx, hw⟩ := hw
      rw [h47] at hx; cases hx
      exact absurd (Pkg10TemplateTags01.isWs_iff _ |>.mpr hw) (by decide)
    | comment hc _ => have := Pkg00Front05.commentAt_iff.mpr hc; rw [Pkg00Front05.commentAt_open.mpr h] at this; cases this

/-- **The position `k` is inside a string literal, a template literal or a block comment of the content that begins at `i`**: the scan
    of the tokens before `k` comes to the literal or the comment that is open there. -/
inductive Inside (P : Parts) (S : Array Nat) (i k : Nat) : Prop
  | string {st : Scan} {q d : Nat} : Reach P (upTo S k) ⟨[], [], firstToken (upTo S k) i⟩ st → tok (upTo S k) st.pos = some q →
      S[q]? = some d → d = 34 ∨ d = 39 → InString S d (q + 1) k → Inside P S i k
  | template {st : Scan} {q : Nat} : Reach P (upTo S k) ⟨[], [], firstToken (upTo S k) i⟩ st → tok (upTo S k) st.pos = some q →
      S[q]? = some 96 → InTemplate S (q + 1) k → Inside P S i k
  /-- after a `${ }` -/
  | templateTail {st : Scan} {q : Nat} {fs : List Bool} : Reach P (upTo S k) ⟨[], [], firstToken (upTo S k) i⟩ st →
      tok (upTo S k) st.pos = some q → st.frames = true :: fs → S[q]? = some 125 → InTemplate S (q + 1) k → Inside P S i k
  | comment {st : Scan} {q : Nat} : Reach P (upTo S k) ⟨[], [], firstToken (upTo S k) i⟩ st → Gap (upTo S k) st.pos q →
      S[q]? = some 47 → S[q + 1]? = some 42 → q + 2 ≤ k → (∀ l, q + 2 ≤ l → l + 1 < k → ¬ (S[l]? = some 42 ∧ S[l + 1]? = some 47)) →
      Inside P S i k

/-- **A text that ends inside a literal or a block comment is no *Module***. -/
theorem inside_fails (h : Inside P S i k) (hk : k ≤ S.size) : contentOk P (upTo S k) i = false := by
  have hs := upTo_size hk
  suffices ∃ st, Reach P (upTo S k) ⟨[], [], firstToken (upTo S k) i⟩ st ∧ step P (upTo S k) st = .fail by
    obtain ⟨st, h1, h2⟩ := this
    unfold contentOk moduleOf
    rw [no_tokens h1 h2]; rfl
  cases h with
  | @string st q d h1 h2 h3 h4 h5 =>
    refine ⟨st, h1, ?_⟩
    have := h5.le
    unfold step
    simp only [h2, hs]
    rw [ite_eq_right (by omega)]
    unfold tokenAt
    simp only [upTo_lt (S := S) (show q < k by omega), h3]
    rw [ite_eq_left h4, h5.none (by omega)]
    rfl
  | @template st q h1 h2 h3 h5 =>
    refine ⟨st, h1, ?_⟩
    have := h5.le
    unfold step
    simp only [h2, hs]
    rw [ite_eq_right (by omega)]
    unfold tokenAt
    simp only [upTo_lt (S := S) (show q < k by omega), h3, h5.none]
    simp
  | @templateTail st q fs h1 h2 hf h3 h5 =>
    refine ⟨st, h1, ?_⟩
    have := h5.le
    unfold step
    simp only [h2, hs]
    rw [ite_eq_right (by omega)]
    unfold tokenAt
    simp only [upTo_lt (S := S) (show q < k by omega), h3, h5.none, hf]
    simp
  | @comment st q h1 h2 h3 h4 h5 h6 =>
    refine ⟨st, h1, ?_⟩
    unfold step
    rw [h2.tok, tok_open]
    refine ⟨by rw [upTo_lt (by omega)]; exact h3, by rw [upTo_lt (by omega)]; exact h4, fun l h7 h8 => ?_⟩
    rw [upTo_get, upTo_get] at h8
    split at h8
    · split at h8
      · exact h6 l h7 (by omega) h8
      · cases h8.2
    · cases h8.1

/-- **`#!` in a script is not a *HashbangComment*** and no token: a content that begins with it after the position 0 is no
    *Module*. -/
theorem hashbang_fails (hi : 0 < i) (h1 : T[i]? = some 35) (h2 : T[i + 1]? = some 33) : contentOk P T i = false := by
  have hlt := lt_of_get h1
  have ht : tok T i = some i := by
    refine tok_iff.mpr ⟨none, .done ?_ ?_⟩
    · rintro ⟨c, hc, hw⟩
      rw [h1] at hc; cases hc
      exact absurd (Pkg10TemplateTags01.isWs_iff _ |>.mpr hw) (by decide)
    · unfold Pkg00Front05.commentAt; rw [ite_eq_right (by rw [h1]; simp)]
  have hf : firstToken T i = i := by unfold firstToken; rw [ite_eq_right (by omega)]
  unfold contentOk moduleOf
  rw [no_tokens .refl]
  · rfl
  · unfold step
    rw [hf]
    simp only [ht]
    rw [ite_eq_right (by omega)]
    unfold tokenAt
    simp [h1, h2]

/-- After a single-line comment that goes on up to the end of the text, there is no token. -/
theorem tok_line (hk : k ≤ S.size) (h1 : S[q]? = some 47) (h2 : S[q + 1]? = some 47) (h3 : q + 2 ≤ k)
    (h4 : ∀ l c, q + 2 ≤ l → l < k → S[l]? = some c → isLineEnd c = false) : tok (upTo S k) q = some k := by
  have hc : Comment (upTo S k) q k := by
    refine .line (by rw [upTo_lt (by omega)]; exact h1) (by rw [upTo_lt (by omega)]; exact h2) h3 (fun l h5 h6 => ?_)
      (fun c h => by rw [upTo_ge (Nat.le_refl _)] at h; cases h)
    refine ⟨S[l], by rw [upTo_lt h6]; exact Array.getElem?_eq_getElem (by omega), h4 l _ h5 h6 (Array.getElem?_eq_getElem (by omega))⟩
  rw [tok_comment hc]
  refine tok_iff.mpr ⟨none, .done ?_ ?_⟩
  · rintro ⟨c, hc, -⟩; rw [upTo_ge (Nat.le_refl _)] at hc; cases hc
  · unfold Pkg00Front05.commentAt; rw [ite_eq_right (by rw [upTo_ge (Nat.le_refl _)]; simp)]

/-- **A text that ends in a single-line comment** outside every bracket has the tokens before the comment: the comment does
    not make the content fail. -/
theorem line_comment_tokens (hk : k ≤ S.size) (h : Reach P (upTo S k) ⟨[], [], firstToken (upTo S k) i⟩ st) (hf : st.frames = [])
    (hg : Gap (upTo S k) st.pos q) (h1 : S[q]? = some 47) (h2 : S[q + 1]? = some 47) (h3 : q + 2 ≤ k)
    (h4 : ∀ l c, q + 2 ≤ l → l < k → S[l]? = some c → isLineEnd c = false) :
    contentOk P (upTo S k) i = (P.moduleItems (upTo S k) st.toks).any fun m => !m.error := by
  have hd : step P (upTo S k) st = .done := by
    unfold step
    rw [hg.tok, tok_line hk h1 h2 h3 h4]
    simp [upTo_size hk, hf]
  unfold contentOk moduleOf
  rw [scan_iff.mpr ⟨st, h, hd, rfl⟩]
  rfl

end SvelteSyntax.Pkg00Front06
