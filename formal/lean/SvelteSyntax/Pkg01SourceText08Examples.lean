/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-08: examples. They show that the hypotheses of the theorems hold for
  source texts of the clause (sec-typescript-parameter), and compute the cases of its notes.
-/
import SvelteSyntax.Pkg01SourceText08Command

namespace SvelteSyntax.Pkg01SourceText08

open SvelteCore SvelteSyntax SvelteSyntax.Pkg00Front03
open SvelteSyntax.Pkg00Front01 (WhiteSpace)

local macro "dk" : term => `(by decide +kernel)

/-- The code points of a text. -/
abbrev t (s : String) : List Nat := stringToCps s

/-! ## Texts that pass -/

/-- `Passes` for a text without comments and without `<script` before white space, computed. -/
def plainText : List Nat → Bool
  | [] => true
  | c :: p => !commentOpen.isPrefixOf (c :: p) &&
      !(scriptOpen.isPrefixOf (c :: p) && ((((c :: p).drop 7).head?.map Pkg00Front03.isWs).getD false)) && plainText p

theorem plainText_append : ∀ {a p : List Nat}, plainText a = true → Passes p → Fresh p → Passes (a ++ p)
  | [], _, _, hp, _ => hp
  | c :: a, p, h, hp, hf => by
    simp only [plainText, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine .char (fun r e => ?_) (fun d r hd e => ?_) (plainText_append h3 hp hf)
    · have e : c :: (a ++ p) = 60 :: ([33, 45, 45] ++ r) := e
      simp only [List.cons.injEq] at e
      obtain ⟨r', h4⟩ := fresh_split (w := [33, 45, 45]) (by simp) hf e.2
      rw [List.isPrefixOf_iff_prefix.mpr ⟨r', by rw [h4, e.1]; rfl⟩] at h1; cases h1
    · have e : c :: (a ++ p) = 60 :: ([115, 99, 114, 105, 112, 116, d] ++ r) := e
      simp only [List.cons.injEq] at e
      have h60 : d ≠ 60 := by rintro rfl; exact absurd (isWs_iff.mpr hd) (by decide)
      obtain ⟨r', h4⟩ := fresh_split (w := [115, 99, 114, 105, 112, 116, d]) (by simp [Ne.symm h60]) hf e.2
      have h5 : c :: a = scriptOpen ++ d :: r' := by rw [h4, e.1]; rfl
      rw [List.isPrefixOf_iff_prefix.mpr ⟨d :: r', h5.symm⟩, h5] at h2
      simp [scriptOpen, isWs_iff.mpr hd] at h2

theorem plainText_passes {p : List Nat} (h : plainText p = true) : Passes p := by
  simpa using plainText_append h .nil (.inl rfl)

/-- Whether `lang=` occurs, computed. -/
def noLang : List Nat → Bool
  | [] => true
  | c :: p => !langOpen.isPrefixOf (c :: p) && noLang p

theorem noLang_sound : ∀ {p : List Nat}, noLang p = true → NoLang p
  | [], _ => by intro x t e; cases x <;> simp [langOpen] at e
  | c :: p, h => by
    simp only [noLang, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x t e
    cases x with
    | nil => rw [List.isPrefixOf_iff_prefix.mpr ⟨t, by rw [e]; rfl⟩] at h; cases h.1
    | cons d x =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact noLang_sound h.2 x t e.2

/-- Whether no `-->` begins in the content of a comment, computed. -/
def noEnd : List Nat → Bool
  | [] => true
  | c :: p => !commentEnd.isPrefixOf (c :: p ++ commentEnd) && noEnd p

theorem noEnd_sound : ∀ {p : List Nat}, noEnd p = true → NoEnd p
  | [], _ => fun _ _ _ => Nat.zero_le _
  | c :: p, h => by
    simp only [noEnd, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x y e
    cases x with
    | nil => rw [List.isPrefixOf_iff_prefix.mpr ⟨y, by rw [e]; rfl⟩] at h; cases h.1
    | cons d x =>
      simp only [List.cons_append, List.cons.injEq] at e
      simpa using noEnd_sound h.2 x y e.2

/-- Whether the quotation marks after `=` are closed, computed. -/
def closed : List Nat → Bool
  | [] => true
  | c :: p => (match p with
      | q :: y => !(c == 61 && (q == 34 || q == 39)) || y.contains q
      | [] => true) && closed p

theorem closed_sound : ∀ {p : List Nat}, closed p = true → Closed p
  | [], _ => by intro x q y e; cases x <;> cases e
  | c :: p, h => by
    simp only [closed, Bool.and_eq_true] at h
    intro x q y e hq
    cases x with
    | nil =>
      cases e
      have h1 := h.1
      simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
      rcases h1 with h1 | h1
      · omega
      · simpa using h1
    | cons d x =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact closed_sound h.2 x q y e.2 hq

theorem ws_of {w : List Nat} (h : w.all Pkg00Front03.isWs = true) : ∀ c ∈ w, WhiteSpace c :=
  fun c hc => isWs_iff.mp (List.all_eq_true.mp h c hc)

/-- What stands before the script in the examples: markup, a comment with a script in it, and a script without `lang`. -/
theorem before : Passes (t "<p>a</p>" ++ (commentOpen ++ t " <script lang=\"js\"> " ++ commentEnd ++
    (scriptOpen ++ t " module" ++ 62 :: t "const b = '<script>';</script>\n"))) := by
  have h1 : Passes (t "const b = '<script>';</script>\n") := plainText_passes dk
  have h2 : Passes (t " module" ++ 62 :: t "const b = '<script>';</script>\n") := by
    have := Passes.plain (a := t " module>") dk h1
    exact this
  have h3 := Passes.comment (c := t " <script lang=\"js\"> ") (noEnd_sound dk) (Passes.script (b := t " module") (closed_sound dk) (noLang_sound dk) h2)
  exact plainText_append dk h3 (.inr rfl)

/-- A script without `lang` whose start tag has quotation marks: `<script context="module">`. -/
theorem before_context : Passes (scriptOpen ++ t " context=\"module\"" ++ 62 :: t "const b = 1;</script>") :=
  .script (closed_sound dk) (noLang_sound dk) (plainText_passes dk)

/-! ## Start tags -/

/-- `<script lang="ts" module>` -/
theorem double : LangTag tsText (t "<script lang=\"ts\" module>") :=
  .first (w := t " ") (x := []) (l := t "\"ts\"") (b := t " module") dk (ws_of dk) dk (.quoted (q := 34) dk) dk (noLang_sound dk)

/-- `<script module lang='ts'>` -/
example : LangTag tsText (t "<script module lang='ts'>") :=
  .first (w := t " ") (x := t "module ") (l := t "'ts'") (b := []) dk (ws_of dk) dk (.quoted (q := 39) dk) dk (noLang_sound dk)

/-- `<script lang=ts module>` and `<script lang=ts>` -/
example : LangTag tsText (t "<script lang=ts module>") ∧ LangTag tsText (t "<script lang=ts>") :=
  ⟨.first (w := t " ") (x := []) (l := t "ts") (b := t " module") dk (ws_of dk) dk (.unquoted (.inr dk)) dk (noLang_sound dk),
    .first (w := t " ") (x := []) (l := t "ts") (b := []) dk (ws_of dk) dk (.unquoted (.inl dk)) dk (noLang_sound dk)⟩

/-- `<script generics="A extends Map<B, C>" lang="ts">`: a `>` in a value before `lang`. -/
theorem generics : LangTag tsText (t "<script generics=\"A extends Map<B, C>\" lang=\"ts\">") := by
  have hv : Valued (t "generics" ++ 61 :: (34 :: t "A extends Map<B, C>" ++ [34]) ++ t " " ++ []) :=
    .cons dk dk (.quoted (.inl rfl) dk) dk (ws_of dk) (by simp) .nil
  exact .behind (w := t " ") (p₁ := t "generics=\"A extends Map<B, C") (p₂ := t "\" ") (l := t "\"ts\"") (b := []) dk (ws_of dk) hv
    (by rintro c ⟨⟩; exact fun h => absurd (isWs_iff.mpr h) dk) dk (noLang_sound dk) (fun c hc h => absurd (isWs_iff.mpr h)
      ((show ∀ c ∈ tsText, ¬ Pkg00Front03.isWs c = true by decide +kernel) c hc)) (.quoted (q := 34) dk) (closed_sound dk) (noLang_sound dk)

/-- The same with a quoted value after `lang`. -/
example : LangTag tsText (t "<script generics=\"A<B>\" lang=\"ts\" context=\"module\">") := by
  have hv : Valued (t "generics" ++ 61 :: (34 :: t "A<B>" ++ [34]) ++ t " " ++ []) :=
    .cons dk dk (.quoted (.inl rfl) dk) dk (ws_of dk) (by simp) .nil
  exact .behind (w := t " ") (p₁ := t "generics=\"A<B") (p₂ := t "\" ") (l := t "\"ts\"") (b := t " context=\"module\"") dk (ws_of dk) hv
    (by rintro c ⟨⟩; exact fun h => absurd (isWs_iff.mpr h) dk) dk (noLang_sound dk) (fun c hc h => absurd (isWs_iff.mpr h)
      ((show ∀ c ∈ tsText, ¬ Pkg00Front03.isWs c = true by decide +kernel) c hc)) (.quoted (q := 34) dk) (closed_sound dk) (noLang_sound dk)

/-- `<script lang="js">`, and `data-lang` (source.ts.raw-text). -/
example : LangTag (t "js") (t "<script lang=\"js\">") ∧ LangTag tsText (t "<script data-lang=\"ts\">") :=
  ⟨.first (w := t " ") (x := []) (l := t "\"js\"") (b := []) dk (ws_of dk) dk (.quoted (q := 34) dk) dk (noLang_sound dk),
    .first (w := t " ") (x := t "data-") (l := t "\"ts\"") (b := []) dk (ws_of dk) dk (.quoted (q := 34) dk) dk (noLang_sound dk)⟩

/-- **The regular expression, computed on the cases of the notes** (sec-istypescriptsource): a line feed after an unquoted value; a later `lang=` in the
    same start tag, which takes the place of the attribute `lang`; a value with `>` before `lang`, which hides it when an
    attribute without a value stands between; and values that R does not capture, after which the search goes on. -/
theorem notes :
    isTypeScriptSource (t "<script lang=ts\n>") = false ∧
    isTypeScriptSource (t "<script lang=\"ts\"\n>") = true ∧
    isTypeScriptSource (t "<script lang=\"ts\" data-lang=\"js\">") = false ∧
    isTypeScriptSource (t "<script lang=\"js\" data-lang=\"ts\">") = true ∧
    isTypeScriptSource (t "<script generics=\"A extends Map<B, C>\" module lang=\"ts\">") = false ∧
    isTypeScriptSource (t "<script module generics=\"A extends Map<B, C>\" lang=\"ts\">") = true ∧
    isTypeScriptSource (t "<script module lang=\"\"></script><script lang=\"ts\">") = true ∧
    isTypeScriptSource (t "<script lang=\"ts \">") = false := by decide +kernel

/-! ## Components -/

/-- Parsers that accept every program up to the next `<` and nothing else. -/
def programs (S : Array Nat) : Parsers where
  ext _ x i := match x with
    | .program => (List.range (S.size + 1)).find? fun j => decide (i ≤ j) && (S[j]? == some 60 || j == S.size)
    | _ => none
  nodes _ _ _ := []
  decl _ _ := none
  topLevel _ := []

theorem programs_sound : Sound programs := by
  intro S ts x i j h
  cases x <;> simp only [programs, reduceCtorEq] at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, by have := List.mem_range.mp h2; omega, fun _ => rfl⟩

/-- `lang_attribute` for a component whose instance script is after markup, a comment and a module script. -/
example : ParsedAs programs [] (t ("<p>a</p><!-- <script lang=\"js\"> --><script module>const b = '<script>';</script>\n" ++
    "<script lang=\"ts\" module>let a: number;</script>")) true :=
  lang_attribute programs_sound (tag := t "<script lang=\"ts\" module>") (rest := t "let a: number;</script>") dk before double

/-- `lang_attribute` for the second script, after `<script context="module">`. -/
example : ParsedAs programs [] (t "<script context=\"module\">const b = 1;</script><script lang=\"ts\" module>let a: number;</script>") true :=
  lang_attribute programs_sound (tag := t "<script lang=\"ts\" module>") (rest := t "let a: number;</script>") dk before_context double

/-- `raw_text` for a string literal (source.ts.raw-text). -/
example : ParsedAs programs [] (t "<script>const a = '<script lang=\"ts\">';</script>") true :=
  raw_text programs_sound (pre := t "<script>const a = '") (w := t " ") (x := []) (l := t "\"ts\"") (b := []) (rest := t "';</script>") (v := tsText)
    (plainText_passes dk) dk (ws_of dk) dk dk dk (.quoted (q := 34) dk) dk (noLang_sound dk) dk

/-- `no_space` for `<script lang= "ts">` (source.ts.no-space-after-equals). -/
example : ParsedAs programs [] (t "<script lang= \"ts\">a</script>") false :=
  no_space programs_sound (pre := []) (w := t " ") (a := []) (d := 32) (u := t "\"ts\"") (rest := t "a</script>") .nil dk (ws_of dk) dk
    (isWs_iff.mp dk) dk (closed_sound dk) (noLang_sound dk) (noLang_sound dk) dk

/-- `no_space` after an attribute with a value: `<script context="module" lang= "ts">`, and with a line feed after `lang=`. -/
example : ParsedAs programs [] (t "<script context=\"module\" lang= \"ts\">a</script>") false ∧
    ParsedAs programs [] (t "<script context=\"module\" lang=\nts>a</script><script lang=\"ts\">") false :=
  ⟨no_space programs_sound (pre := []) (w := t " ") (a := t "context=\"module\" ") (d := 32) (u := t "\"ts\"") (rest := t "a</script>") .nil dk
      (ws_of dk) dk (isWs_iff.mp dk) dk (closed_sound dk) (noLang_sound dk) (noLang_sound dk) dk,
    no_space programs_sound (pre := []) (w := t " ") (a := t "context=\"module\" ") (d := 10) (u := t "ts") (rest := t "a</script><script lang=\"ts\">")
      .nil dk (ws_of dk) dk (isWs_iff.mp dk) dk (closed_sound dk) (noLang_sound dk) (noLang_sound dk) dk⟩

/-- `case_sensitive` for `<SCRIPT lang="ts">` (source.ts.case-sensitive). -/
example : ParsedAs programs [] (t "<SCRIPT lang=\"ts\"></SCRIPT>") false :=
  case_sensitive programs_sound (pre := []) (n := t "SCRIPT") (b := t " lang=\"ts\"") (rest := t "</SCRIPT>") .nil dk dk dk dk

/-- `comment_ignored` (source.ts.comment). -/
example : ParsedAs programs [] (t "<!-- <script lang=\"ts\"> --><script></script>") false :=
  comment_ignored programs_sound (pre := []) (c := t " <script lang=\"ts\"> ") (rest := t "<script></script>") dk .nil (noEnd_sound dk)

/-- `front` on a text with U+FEFF at the start, between two elements and at the end (source.bom.leading, source.bom.not-elsewhere). -/
theorem bom_front :
    ((front programs [] (0xFEFF :: t "<p></p>")).component.map fun c => c.fragment.length) = some 1 ∧
    ((front programs [] (0xFEFF :: 0xFEFF :: t "<p></p>" ++ [0xFEFF, 38] ++ t "<b></b>" ++ [0xFEFF])).component.map fun c =>
      c.fragment.filterMap fun | .text d => some d.data | _ => none) = some ["\uFEFF", "\uFEFF&"] := by decide +kernel

/-- U+FEFF at the start, between the children and at the end of an element is in its texts (source.bom.not-elsewhere). -/
theorem bom_nested :
    ((front programs [] (t "<p>" ++ 0xFEFF :: t "<b></b>" ++ 0xFEFF :: t "x<i></i>" ++ 0xFEFF :: t "</p>")).component.map fun c =>
      c.fragment.flatMap fun
        | .element e => e.children.filterMap fun | .text d => some d.data | _ => none
        | _ => []) = some ["\uFEFF", "\uFEFFx", "\uFEFF"] := by decide +kernel

/-- `bom_not_elsewhere` for the U+FEFF after the element in U+FEFF `<p></p>` U+FEFF `.` -/
example : ∃ comp, (front programs [] (0xFEFF :: t "<p></p>" ++ [0xFEFF, 46])).component = some comp ∧
    (front programs [] (0xFEFF :: t "<p></p>" ++ [0xFEFF, 46])).source[7]? = some 0xFEFF := by
  have h : (front programs [] (0xFEFF :: t "<p></p>" ++ [0xFEFF, 46])).component.isSome = true := by decide +kernel
  obtain ⟨comp, h⟩ := Option.isSome_iff_exists.mp h
  exact ⟨comp, h, (bom_not_elsewhere (i := 8) (j := 9) (d := 46) h dk dk dk dk dk dk).1⟩

end SvelteSyntax.Pkg01SourceText08
