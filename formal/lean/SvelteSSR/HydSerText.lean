/-
  Annex D.7 (SvelteSSR): the text of the `script` element of hydratable values
  (sec-annex-d-ssr-hydser).

  SerializeHydratables (sec-serializehydratables step 5) returns one `script` element whose text,
  executed as a classic script, makes the serialized entries available to `hydratable` on the
  client. The text is implementation-defined (Annex E); the reference writes it with the `uneval`
  function of `devalue` (sec-hydratable-serialize). This file gives the model's text: a JavaScript
  expression built from a small set of forms (`JE`): words (`void 0`, `null`, `true`, `false`),
  string literals, array literals and calls (`Number("…")`, `new Map([…])`, …), printed by `prE`.
  `pE` reads such a text back. It stands for the ECMAScript evaluation of the text, which the model
  does not define (sec-annex-d-core-javascript): `pE` is the reading of exactly these forms, and
  the generated tests compare its results with those of the reference.

  String literals escape `"`, `\`, LF, U+0000, U+000D and `<` (`escC`), so the printed text has no
  `<`, U+0000 or U+000D (`prE_safe`), and `escLt` leaves it unchanged
  (api.hydratable.server.escape). `pE_prE`: the text of a form, followed by any text that starts
  with a delimiter, is read back as that form.
-/
import SvelteSSR.FullHydratable

namespace SvelteSSR.HSer

open SvelteSSR SvelteSSR.Hydratable

set_option linter.unusedSectionVars false

/-! ## Forms and their text -/

/-- The forms of the text of the script (sec-serializehydratables step 5, model choice): a word
    (an identifier, a keyword such as `null`, or a short expression such as `void 0`), a string
    literal, an array literal, and a call or `new` expression with its callee written as a word
    (`Number`, `new Map`, `Promise.resolve`, …). -/
inductive JE where
  | word (w : Str)
  | str (s : Str)
  | arr (xs : List JE)
  | call (f : Str) (args : List JE)

/-- The characters of a word (sec-serializehydratables, model choice): ASCII letters and digits,
    `.` and the space (in `void 0` and `new Map`). -/
def isW (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '.' || c == ' '

/-- The escape of one code point in a string literal (sec-serializehydratables step 5,
    api.hydratable.server.escape): `"` and `\` with a backslash, LF as `\n` (a line terminator
    cannot occur in a string literal), U+0000, U+000D and `<` as `\u` escapes; any other code point
    as itself. -/
def escC (c : Char) : Str :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\x00' then ['\\', 'u', '0', '0', '0', '0']
  else if c = '\r' then ['\\', 'u', '0', '0', '0', 'D']
  else if c = '<' then ['\\', 'u', '0', '0', '3', 'C']
  else [c]

/-- The escaped content of a string literal (sec-serializehydratables step 5). -/
def escS : Str → Str
  | [] => []
  | c :: cs => escC c ++ escS cs

mutual
/-- The text of a form (sec-serializehydratables step 5, model choice). -/
def prE : JE → Str
  | .word w => w
  | .str s => '"' :: escS s ++ ['"']
  | .arr xs => '[' :: prSeq xs ++ [']']
  | .call f xs => f ++ '(' :: prSeq xs ++ [')']

/-- Forms separated by commas. -/
def prSeq : List JE → Str
  | [] => []
  | x :: xs => prE x ++ prRest xs

/-- The forms after the first one, each preceded by a comma. -/
def prRest : List JE → Str
  | [] => []
  | x :: xs => ',' :: prE x ++ prRest xs
end

mutual
/-- Words and callees are not empty and have only word characters (sec-annex-d-ssr-hydser). -/
def WF : JE → Prop
  | .word w => w ≠ [] ∧ ∀ c ∈ w, isW c = true
  | .str _ => True
  | .arr xs => WFL xs
  | .call f xs => (f ≠ [] ∧ ∀ c ∈ f, isW c = true) ∧ WFL xs

/-- `WF` of every form of a list. -/
def WFL : List JE → Prop
  | [] => True
  | x :: xs => WF x ∧ WFL xs
end

/-! ## Reading the text back -/

/-- Read the content of a string literal up to its closing `"` (sec-serializehydratables step 5):
    the inverse of `escS` (`pStr_escS`). -/
def pStr : Str → Option (Str × Str)
  | [] => none
  | c :: r =>
    if c = '"' then some ([], r)
    else if c = '\\' then
      match r with
      | '"' :: r' => (pStr r').map fun p => ('"' :: p.1, p.2)
      | '\\' :: r' => (pStr r').map fun p => ('\\' :: p.1, p.2)
      | 'n' :: r' => (pStr r').map fun p => ('\n' :: p.1, p.2)
      | 'u' :: '0' :: '0' :: '0' :: '0' :: r' => (pStr r').map fun p => ('\x00' :: p.1, p.2)
      | 'u' :: '0' :: '0' :: '0' :: 'D' :: r' => (pStr r').map fun p => ('\r' :: p.1, p.2)
      | 'u' :: '0' :: '0' :: '3' :: 'C' :: r' => (pStr r').map fun p => ('<' :: p.1, p.2)
      | _ => none
    else (pStr r).map fun p => (c :: p.1, p.2)

/-- The longest prefix of word characters, and the rest (sec-annex-d-ssr-hydser). -/
def spanW : Str → Str × Str
  | [] => ([], [])
  | c :: r => if isW c then (c :: (spanW r).1, (spanW r).2) else ([], c :: r)

mutual
/-- Read one form (sec-annex-d-ssr-hydser), with fuel. -/
def pE : Nat → Str → Option (JE × Str)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, c :: r =>
    if c = '"' then (pStr r).map fun p => (.str p.1, p.2)
    else if c = '[' then (pSeq f ']' r).map fun p => (.arr p.1, p.2)
    else
      match spanW (c :: r) with
      | ([], _) => none
      | (w, '(' :: r') => (pSeq f ')' r').map fun p => (.call w p.1, p.2)
      | (w, r') => some (.word w, r')

/-- Read forms separated by commas up to the closing character `cl`. -/
def pSeq : Nat → Char → Str → Option (List JE × Str)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | f + 1, cl, c :: r => if c = cl then some ([], r) else pItems f cl (c :: r)

/-- Read one or more forms separated by commas, then the closing character `cl`. -/
def pItems : Nat → Char → Str → Option (List JE × Str)
  | 0, _, _ => none
  | f + 1, cl, s =>
    match pE f s with
    | some (e, ',' :: r) => (pItems f cl r).map fun p => (e :: p.1, p.2)
    | some (e, c :: r) => if c = cl then some ([e], r) else none
    | _ => none
end

/-! ## Escaping -/

theorem escC_cases (c : Char) :
    (c = '"' ∧ escC c = ['\\', '"']) ∨ (c = '\\' ∧ escC c = ['\\', '\\']) ∨
    (c = '\n' ∧ escC c = ['\\', 'n']) ∨ (c = '\x00' ∧ escC c = ['\\', 'u', '0', '0', '0', '0']) ∨
    (c = '\r' ∧ escC c = ['\\', 'u', '0', '0', '0', 'D']) ∨
    (c = '<' ∧ escC c = ['\\', 'u', '0', '0', '3', 'C']) ∨
    (c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n' ∧ c ≠ '\x00' ∧ c ≠ '\r' ∧ c ≠ '<' ∧ escC c = [c]) := by
  unfold escC
  by_cases h1 : c = '"'; · simp [h1]
  by_cases h2 : c = '\\'; · simp [h2]
  by_cases h3 : c = '\n'; · simp [h3]
  by_cases h4 : c = '\x00'; · simp [h4]
  by_cases h5 : c = '\r'; · simp [h5]
  by_cases h6 : c = '<'; · simp [h6]
  simp [h1, h2, h3, h4, h5, h6]

theorem pStr_q (r : Str) : pStr ('"' :: r) = some ([], r) := by unfold pStr; simp

theorem pStr_esc (c d : Char) (r : Str)
    (h : (c = '"' ∧ d = '"') ∨ (c = '\\' ∧ d = '\\') ∨ (c = 'n' ∧ d = '\n')) :
    pStr ('\\' :: c :: r) = (pStr r).map fun p => (d :: p.1, p.2) := by
  conv => lhs; unfold pStr
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem pStr_u (a b : Char) (d : Char) (r : Str)
    (h : (a = '0' ∧ b = '0' ∧ d = '\x00') ∨ (a = '0' ∧ b = 'D' ∧ d = '\r') ∨ (a = '3' ∧ b = 'C' ∧ d = '<')) :
    pStr ('\\' :: 'u' :: '0' :: '0' :: a :: b :: r) = (pStr r).map fun p => (d :: p.1, p.2) := by
  conv => lhs; unfold pStr
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

theorem pStr_plain (c : Char) (r : Str) (h1 : c ≠ '"') (h2 : c ≠ '\\') :
    pStr (c :: r) = (pStr r).map fun p => (c :: p.1, p.2) := by
  conv => lhs; unfold pStr
  simp [h1, h2]

/-- **String literals read back** (sec-serializehydratables step 5): the escaped content of a
    String followed by the closing `"` is read as that String, whatever follows. -/
theorem pStr_escS : ∀ (s r : Str), pStr (escS s ++ '"' :: r) = some (s, r)
  | [], r => by simp [escS, pStr_q]
  | c :: s, r => by
    have ih := pStr_escS s r
    rcases escC_cases c with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
        ⟨h1, h2, _, _, _, _, h⟩
    · simp [escS, h, pStr_esc '"' '"' _ (Or.inl ⟨rfl, rfl⟩), ih]
    · simp [escS, h, pStr_esc '\\' '\\' _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), ih]
    · simp [escS, h, pStr_esc 'n' '\n' _ (Or.inr (Or.inr ⟨rfl, rfl⟩)), ih]
    · simp [escS, h, pStr_u '0' '0' '\x00' _ (Or.inl ⟨rfl, rfl, rfl⟩), ih]
    · simp [escS, h, pStr_u '0' 'D' '\r' _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ih]
    · simp [escS, h, pStr_u '3' 'C' '<' _ (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), ih]
    · simp [escS, h, pStr_plain c _ h1 h2, ih]

/-- The code points that an escape writes: never `<`, U+0000 or U+000D
    (api.hydratable.server.escape), and never a lone `"`. -/
theorem escC_safe (c d : Char) (h : d ∈ escC c) : d ≠ '<' ∧ d ≠ '\x00' ∧ d ≠ '\r' := by
  rcases escC_cases c with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ |
      ⟨_, _, _, h4, h5, h6, h'⟩ <;>
    rw [h'] at h <;> simp at h <;>
    first
      | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      | (rcases h with rfl | rfl <;> decide)
      | (subst h; exact ⟨h6, h4, h5⟩)


theorem isW_safe (c : Char) (h : isW c = true) : c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

/-- A text without `<`, U+0000 and U+000D (api.hydratable.server.escape). -/
def Safe (s : Str) : Prop := ∀ d ∈ s, d ≠ '<' ∧ d ≠ '\x00' ∧ d ≠ '\r'

theorem Safe.append {a b : Str} (ha : Safe a) (hb : Safe b) : Safe (a ++ b) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact ha d h
  · exact hb d h

theorem Safe.cons {c : Char} {a : Str} (hc : c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r') (ha : Safe a) :
    Safe (c :: a) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | h
  · exact hc
  · exact ha d h

theorem Safe.nil : Safe [] := by intro d hd; simp at hd

theorem escS_safe : ∀ (s : Str), Safe (escS s)
  | [] => Safe.nil
  | c :: s => Safe.append (fun d hd => escC_safe c d hd) (escS_safe s)

theorem Safe.word {w : Str} (h : ∀ c ∈ w, isW c = true) : Safe w := fun d hd => isW_safe d (h d hd)

mutual
/-- **The text of a form has no `<`, U+0000 or U+000D** (api.hydratable.server.escape,
    sec-serializehydratables step 5): `<` occurs only inside string literals, where it is
    escaped. -/
theorem prE_safe : ∀ (e : JE), WF e → Safe (prE e)
  | .word _, h => Safe.word h.2
  | .str s, _ => by
    simp only [prE]
    exact Safe.append (Safe.cons (by decide) (escS_safe s)) (Safe.cons (by decide) Safe.nil)
  | .arr xs, h => by
    simp only [prE]
    exact Safe.append (Safe.cons (by decide) (prSeq_safe xs h)) (Safe.cons (by decide) Safe.nil)
  | .call f xs, h => by
    simp only [prE]
    exact Safe.append (Safe.append (Safe.word h.1.2) (Safe.cons (by decide) (prSeq_safe xs h.2)))
      (Safe.cons (by decide) Safe.nil)

theorem prSeq_safe : ∀ (xs : List JE), WFL xs → Safe (prSeq xs)
  | [], _ => Safe.nil
  | x :: xs, h => Safe.append (prE_safe x h.1) (prRest_safe xs h.2)

theorem prRest_safe : ∀ (xs : List JE), WFL xs → Safe (prRest xs)
  | [], _ => Safe.nil
  | x :: xs, h => Safe.cons (by decide) (Safe.append (prE_safe x h.1) (prRest_safe xs h.2))
end

/-- `escLt` leaves a text without `<` unchanged (api.hydratable.server.escape). -/
theorem escLt_id : ∀ (s : Str), (∀ d ∈ s, d ≠ '<') → escLt s = s
  | [], _ => rfl
  | c :: s, h => by
    have hc : c ≠ '<' := h c (List.mem_cons_self ..)
    have ih := escLt_id s (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp [escLt, ih]

/-! ## Reading back -/

/-- The text after a form starts with a delimiter (sec-annex-d-ssr-hydser): it is empty or starts
    with a code point that is neither a word character nor `(`. -/
def Delim (r : Str) : Prop := ∀ c rest, r = c :: rest → isW c = false ∧ c ≠ '('

/-- The fuel that reading a form needs (sec-annex-d-ssr-hydser). -/
def szE : JE → Nat
  | .word _ => 1
  | .str _ => 1
  | .arr xs => 2 + szItems xs
  | .call _ xs => 2 + szItems xs
where
  /-- The fuel of the forms of a list. -/
  szItems : List JE → Nat
    | [] => 0
    | x :: xs => 1 + szE x + szItems xs

theorem span_word (w r : Str) (hw : ∀ c ∈ w, isW c = true) (hr : ∀ c rest, r = c :: rest → isW c = false) :
    spanW (w ++ r) = (w, r) := by
  induction w with
  | nil =>
    cases r with
    | nil => rfl
    | cons c rest => simp [spanW, (hr c rest rfl)]
  | cons c w ih =>
    have hc := hw c (List.mem_cons_self ..)
    have ih' := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
    simp [spanW, hc, ih']

theorem prE_head (e : JE) (he : WF e) : ∃ c rest, prE e = c :: rest ∧ c ≠ ']' ∧ c ≠ ')' ∧ c ≠ ',' := by
  cases e with
  | word w =>
    obtain ⟨hne, hw⟩ := he
    cases w with
    | nil => exact absurd rfl hne
    | cons c rest =>
      refine ⟨c, rest, rfl, ?_⟩
      have := hw c (List.mem_cons_self ..)
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert this; decide)
  | str s => exact ⟨'"', _, rfl, by decide, by decide, by decide⟩
  | arr xs => exact ⟨'[', _, rfl, by decide, by decide, by decide⟩
  | call f xs =>
    obtain ⟨⟨hne, hw⟩, _⟩ := he
    cases f with
    | nil => exact absurd rfl hne
    | cons c rest =>
      refine ⟨c, rest ++ '(' :: prSeq xs ++ [')'], by simp [prE], ?_⟩
      have := hw c (List.mem_cons_self ..)
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert this; decide)

mutual
/-- **A form is read back** (sec-serializehydratables step 5, sec-annex-d-ssr-hydser): the text of
    a well-formed form followed by a text that starts with a delimiter is read as that form, and
    the rest is left. -/
theorem pE_prE : ∀ (e : JE) (f : Nat) (r : Str), WF e → szE e ≤ f → Delim r →
    pE f (prE e ++ r) = some (e, r)
  | .word w, f, r, ⟨hne, hw⟩, hf, hr => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [szE] at hf; omega⟩
    cases w with
    | nil => exact absurd rfl hne
    | cons c w =>
      have hc := hw c (List.mem_cons_self ..)
      have hq : c ≠ '"' := by rintro rfl; revert hc; decide
      have hb : c ≠ '[' := by rintro rfl; revert hc; decide
      have hs := span_word (c :: w) r hw (fun c rest h => (hr c rest h).1)
      simp only [prE, List.cons_append] at hs ⊢
      simp only [pE, hq, hb, ite_false, hs]
      cases r with
      | nil => rfl
      | cons d rest =>
        have := (hr d rest rfl).2
        simp [this]
  | .str s, f, r, _, hf, _ => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [szE] at hf; omega⟩
    simp [prE, pE, pStr_escS]
  | .arr xs, f, r, h, hf, _ => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [szE] at hf; omega⟩
    have := pSeq_prSeq xs f ']' r h (by simp [szE] at hf; omega) (Or.inl rfl)
    simp only [prE, List.cons_append, List.append_assoc]
    simp [pE, this]
  | .call w xs, f, r, ⟨⟨hne, hw⟩, h⟩, hf, _ => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [szE] at hf; omega⟩
    have hseq := pSeq_prSeq xs f ')' r h (by simp [szE] at hf; omega) (Or.inr rfl)
    cases w with
    | nil => exact absurd rfl hne
    | cons c w =>
      have hc := hw c (List.mem_cons_self ..)
      have hq : c ≠ '"' := by rintro rfl; revert hc; decide
      have hb : c ≠ '[' := by rintro rfl; revert hc; decide
      have hs := span_word (c :: w) ('(' :: (prSeq xs ++ ')' :: r)) hw
        (fun d rest h => by simp at h; obtain ⟨rfl, -⟩ := h; decide)
      simp only [prE, List.cons_append, List.append_assoc, List.nil_append] at hs ⊢
      simp only [pE, hq, hb, ite_false, hs]
      simp [hseq]

theorem pSeq_prSeq : ∀ (xs : List JE) (f : Nat) (cl : Char) (r : Str), WFL xs → szE.szItems xs + 1 ≤ f →
    (cl = ']' ∨ cl = ')') → pSeq f cl (prSeq xs ++ cl :: r) = some (xs, r)
  | [], f, cl, r, _, hf, _ => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [prSeq, pSeq]
  | x :: xs, f, cl, r, h, hf, hcl => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨c, rest, he, h1, h2, _⟩ := prE_head x h.1
    have hit := pItems_prSeq x xs f cl r h (by simp [szE.szItems] at hf ⊢; omega) hcl
    simp only [prSeq, List.append_assoc] at hit ⊢
    rw [he] at hit ⊢
    have hne : c ≠ cl := by rcases hcl with rfl | rfl <;> assumption
    simp only [List.cons_append, pSeq, hne, ite_false]
    exact hit

theorem pItems_prSeq : ∀ (x : JE) (xs : List JE) (f : Nat) (cl : Char) (r : Str), WFL (x :: xs) →
    szE.szItems (x :: xs) ≤ f → (cl = ']' ∨ cl = ')') →
    pItems f cl (prE x ++ prRest xs ++ cl :: r) = some (x :: xs, r)
  | x, [], f, cl, r, h, hf, hcl => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [szE.szItems] at hf; omega⟩
    have hx := pE_prE x f (cl :: r) h.1 (by simp [szE.szItems] at hf; omega)
      (fun c rest hc => by
        simp at hc; obtain ⟨rfl, rfl⟩ := hc
        rcases hcl with rfl | rfl <;> decide)
    simp only [prRest, List.append_nil]
    rcases hcl with rfl | rfl <;> simp [pItems, hx]
  | x, y :: ys, f, cl, r, h, hf, hcl => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [szE.szItems] at hf; omega⟩
    have hx := pE_prE x f (prRest (y :: ys) ++ cl :: r) h.1 (by simp [szE.szItems] at hf; omega)
      (fun c rest hc => by simp [prRest] at hc; obtain ⟨rfl, -⟩ := hc; decide)
    have hrest := pItems_prSeq y ys f cl r h.2 (by simp [szE.szItems] at hf ⊢; omega) hcl
    have he : prRest (y :: ys) ++ cl :: r = ',' :: (prE y ++ prRest ys ++ cl :: r) := by
      simp [prRest]
    rw [List.append_assoc, he]
    rw [he] at hx
    simp only [pItems, hx, hrest, Option.map_some]
end

mutual
/-- The fuel that reading a form needs is at most twice the length of its text
    (sec-annex-d-ssr-hydser). -/
theorem szE_le : ∀ (e : JE), WF e → szE e ≤ 2 * (prE e).length
  | .word w, h => by
    cases w with
    | nil => exact absurd rfl h.1
    | cons c w => simp [szE, prE]; omega
  | .str s, _ => by simp [szE, prE]; omega
  | .arr xs, h => by
    have := szItems_le xs h
    simp [szE, prE]; omega
  | .call f xs, h => by
    have := szItems_le xs h.2
    simp [szE, prE]; omega

theorem szItems_le : ∀ (xs : List JE), WFL xs → szE.szItems xs ≤ 2 * (prSeq xs).length + 1
  | [], _ => by simp [szE.szItems]
  | x :: xs, h => by
    have h1 := szE_le x h.1
    have h2 := szRest_le xs h.2
    simp [szE.szItems, prSeq]; omega

theorem szRest_le : ∀ (xs : List JE), WFL xs → szE.szItems xs ≤ 2 * (prRest xs).length
  | [], _ => by simp [szE.szItems]
  | x :: xs, h => by
    have h1 := szE_le x h.1
    have h2 := szRest_le xs h.2
    simp [szE.szItems, prRest]; omega
end

/-- Read a whole text as one form (sec-annex-d-ssr-hydser): the form, when the text is exactly
    its text. -/
def readAll (t : Str) : Option JE :=
  match pE (2 * t.length + 1) t with
  | some (e, []) => some e
  | _ => none

/-- **The text of a form is read back as that form** (sec-serializehydratables step 5,
    sec-annex-d-ssr-hydser). -/
theorem readAll_prE (e : JE) (h : WF e) : readAll (prE e) = some e := by
  have := pE_prE e (2 * (prE e).length + 1) [] h (by have := szE_le e h; omega)
    (fun _ _ h => by simp at h)
  simp only [List.append_nil] at this
  simp [readAll, this]

end SvelteSSR.HSer
