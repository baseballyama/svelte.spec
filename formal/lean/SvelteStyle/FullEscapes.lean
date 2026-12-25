/-
  Annex D.8 (SvelteStyle), css.analysis.attribute-value-escapes: the value of an attribute
  selector, written as a string or as an identifier, is compared with its escapes replaced
  (sec-style-sheet-syntax-identifiers).

  The analysis (`ammListP`, `testAttribute`) takes values with their escapes replaced. This file
  gives the replacement for a value as it is written between the quotes or as an identifier
  (`cssUnescape`), proves that it reads every way to write a value back (`cssUnescape_writes`),
  and applies it to the attribute selectors of a style sheet (`decodeItems`, `decode_attr`), as
  `css-full` does with `rawValues`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Sheet

namespace SvelteStyle

/-- An ASCII hexadecimal digit (sec-style-sheet-syntax-identifiers). -/
def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- The value of a hexadecimal digit (sec-style-sheet-syntax-identifiers). -/
def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c then c.toNat - 87 else c.toNat - 55

/-- The code point that a hexadecimal escape denotes (sec-style-sheet-syntax-identifiers): U+FFFD
    for zero, a surrogate, or a value above U+10FFFF. -/
def hexChar (ds : List Char) : Char :=
  let v := ds.foldl (fun a c => 16 * a + hexVal c) 0
  if v = 0 || (0xD800 ≤ v && v ≤ 0xDFFF) || v > 0x10FFFF then Char.ofNat 0xFFFD else Char.ofNat v

/-- The rest of a text after the optional white space or CR LF that ends a hexadecimal escape
    (sec-style-sheet-syntax-identifiers). -/
def dropEscapeWs : List Char → List Char
  | '\r' :: '\n' :: r => r
  | d :: r => if isWs d then r else d :: r
  | [] => []

/-- `cssUnescape` on code points, with a bound on the number of steps
    (sec-style-sheet-syntax-identifiers). -/
def unescF : Nat → List Char → List Char
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, c :: l =>
    if c = '\\' then
      match l with
      | [] => ['\\']
      | d :: l' =>
        if isHexDigit d then
          let hs := (l.take 6).takeWhile isHexDigit
          hexChar hs :: unescF n (dropEscapeWs (l.drop hs.length))
        else d :: unescF n l'
    else c :: unescF n l

/-- The value of an attribute selector written as `s`, between the quotes or as an identifier
    (css.analysis.attribute-value-escapes, sec-style-sheet-syntax-identifiers): each hexadecimal
    escape is replaced by the code point it denotes, any other escape by the code point after the
    `\`. -/
def cssUnescape (s : String) : String := String.ofList (unescF s.length s.toList)

/-- `Writes src v`: the text `src` is a way to write the value `v`
    (sec-style-sheet-syntax-identifiers): each code point of `v` is written as itself (not `\`), as
    `\` and the code point when it is not a hexadecimal digit, or as `\` and one to six
    hexadecimal digits that denote it, followed by one white space or at the end of the text. -/
inductive Writes : List Char → List Char → Prop where
  | nil : Writes [] []
  | plain {c : Char} {s v : List Char} : c ≠ '\\' → Writes s v → Writes (c :: s) (c :: v)
  | simple {c : Char} {s v : List Char} : isHexDigit c = false → Writes s v →
      Writes ('\\' :: c :: s) (c :: v)
  | hex {ds s v : List Char} {w : Char} : ds ≠ [] → ds.length ≤ 6 →
      (∀ d ∈ ds, isHexDigit d = true) → isWs w = true → w ≠ '\r' → Writes s v →
      Writes ('\\' :: (ds ++ w :: s)) (hexChar ds :: v)
  | hexEnd {ds : List Char} : ds ≠ [] → ds.length ≤ 6 → (∀ d ∈ ds, isHexDigit d = true) →
      Writes ('\\' :: ds) [hexChar ds]

theorem hexDigit_not_ws (c : Char) (h : isWs c = true) : isHexDigit c = false := by
  cases hx : isHexDigit c
  · rfl
  · exfalso
    simp only [isHexDigit, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
    have hr : (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨
        (65 ≤ c.toNat ∧ c.toNat ≤ 70) := by
      rcases hx with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    all_goals first | omega | (rcases h with h | h <;> subst h <;> revert hr <;> decide) |
      (subst h; revert hr; decide)

theorem take_hex (ds : List Char) (w : Char) (s : List Char) (hl : ds.length ≤ 6)
    (hd : ∀ d ∈ ds, isHexDigit d = true) (hw : isHexDigit w = false) :
    ((ds ++ w :: s).take 6).takeWhile isHexDigit = ds := by
  rw [List.take_append, List.take_of_length_le hl, List.takeWhile_append_of_pos hd]
  cases h : 6 - ds.length with
  | zero => simp
  | succ k => simp [hw]

/-- **Every way to write a value is read back** (css.analysis.attribute-value-escapes): the
    replacement of escapes gives the value, however each of its code points is written. -/
theorem unescF_writes {s v : List Char} (h : Writes s v) : ∀ n, s.length ≤ n → unescF n s = v := by
  induction h with
  | nil => intro n _; cases n <;> rfl
  | @plain c s v hc _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [unescF, hc, ↓reduceIte, ih n (by simp at hn; omega)]
  | @simple c s v hc _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [unescF, ↓reduceIte, hc, Bool.false_eq_true, ih n (by simp at hn; omega)]
  | @hex ds s v w hne hl hd hw hr _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    have ht := take_hex ds w s hl hd (hexDigit_not_ws w hw)
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds =>
      simp only [unescF, ↓reduceIte, List.cons_append, hd d (List.mem_cons_self ..)]
      rw [List.cons_append] at ht
      rw [ht]
      have hdr : (d :: (ds ++ w :: s)).drop (d :: ds).length = w :: s := by
        rw [← List.cons_append]; simp
      have hdw : dropEscapeWs (w :: s) = s := by
        unfold dropEscapeWs
        split
        · rename_i h; simp only [List.cons.injEq] at h; exact absurd h.1 hr
        · rename_i h; simp only [List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [hw]
        · rename_i h; cases h
      rw [hdr, hdw, ih n (by simp at hn; omega)]
  | @hexEnd ds hne hl hd =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds =>
      have ht : ((d :: ds).take 6).takeWhile isHexDigit = d :: ds := by
        rw [List.take_of_length_le hl]
        conv => lhs; rw [← List.append_nil (d :: ds)]
        rw [List.takeWhile_append_of_pos hd]; simp
      simp only [unescF, ↓reduceIte, hd d (List.mem_cons_self ..)]
      rw [ht]
      simp only [List.drop_length, dropEscapeWs]
      cases n <;> rfl

/-- `unescF_writes` for strings (css.analysis.attribute-value-escapes). -/
theorem cssUnescape_writes (s v : String) (h : Writes s.toList v.toList) : cssUnescape s = v := by
  unfold cssUnescape
  rw [unescF_writes h s.length (Nat.le_of_eq String.length_toList), String.ofList_toList]

/-! ## The attribute selectors of a style sheet -/

mutual

/-- A simple selector with the escapes of the values of its attribute selectors replaced, at any
    depth (css.analysis.attribute-value-escapes). -/
def Simple.decode : Simple → Simple
  | .attr n m v f => .attr n m (v.map cssUnescape) f
  | .pc n (some a) => .pc n (some (decodeCxs a))
  | .pe n (some a) => .pe n (some (decodeCxs a))
  | s => s

/-- `Simple.decode` for a selector list (css.analysis.attribute-value-escapes). -/
def decodeCxs : List Cx → List Cx
  | [] => []
  | ⟨i, rels⟩ :: cs => ⟨i, decodeRels rels⟩ :: decodeCxs cs

/-- `Simple.decode` for relative selectors (css.analysis.attribute-value-escapes). -/
def decodeRels : List Rel → List Rel
  | [] => []
  | ⟨i, c, sels⟩ :: rs => ⟨i, c, decodeSels sels⟩ :: decodeRels rs

/-- `Simple.decode` for a compound selector (css.analysis.attribute-value-escapes). -/
def decodeSels : List Simple → List Simple
  | [] => []
  | s :: ss => s.decode :: decodeSels ss

end

/-- A style sheet with the escapes of the values of its attribute selectors replaced
    (css.analysis.attribute-value-escapes). -/
def decodeItems : List Item → List Item
  | [] => []
  | .rule sel block :: is => .rule (decodeCxs sel) (decodeItems block) :: decodeItems is
  | .at n p (some b) :: is => .at n p (some (decodeItems b)) :: decodeItems is
  | i :: is => i :: decodeItems is

/-- **The analysis compares the value, not the text** (css.analysis.attribute-value-escapes): an
    attribute selector whose value is written as any `src` that writes `v` is the selector with the
    value `v`, in every simple selector list. -/
theorem decode_attr (n : String) (m : Option Matcher) (src v f : String) (ss : List Simple)
    (h : Writes src.toList v.toList) :
    decodeSels (.attr n m (some src) f :: ss) = .attr n m (some v) f :: decodeSels ss := by
  simp only [decodeSels, Simple.decode, Option.map_some, cssUnescape_writes src v h]

#guard cssUnescape "\\61" == "a"
#guard cssUnescape "\\61 b" == "ab"
#guard cssUnescape "c\\\"d" == "c\"d"
#guard cssUnescape "e\\:f" == "e:f"
#guard cssUnescape "\\000061b" == "ab"
#guard cssUnescape "\\0 x" == "\uFFFDx"
#guard cssUnescape "\\110000" == "\uFFFD"

/-- `'\61'` and `'a'` write the same value (css.analysis.attribute-value-escapes). -/
theorem writes_a : cssUnescape "\\61" = "a" :=
  cssUnescape_writes _ _ (Writes.hexEnd (ds := ['6', '1']) (by simp) (by decide) (by decide))

end SvelteStyle
