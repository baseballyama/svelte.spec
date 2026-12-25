/-
  Annex D.4 (SvelteSyntax), work package 02-markup-02: the decoding of character references
  (sec-character-references, sec-decodecharacterreferences, sec-validatecharacterreference).

  The theorems are about `decodeCharRefs`, the definition that the construction of the abstract
  syntax applies (`Build.Ctx.decoded`) and that `svelte-model ast` and `svelte-model charref` run.
  Each states the result for an `&` followed by one form of reference and then any text `post`,
  for text and for attribute values. `decode_append` reduces an `&` anywhere in a text without
  other references before it to these, and since every result ends with the decoding of the rest,
  the theorems apply in turn to each `&` of a text.

  The named character reference table is a parameter: the table of the HTML standard. The theorems
  about names assume `tableOk`, the properties of that table that they need; it is a Boolean
  function, which `svelte-model charref` evaluates on the table it receives, and the generator
  tools/lean-packages/02-markup-02.js stops if the result is not `true`.
-/
import SvelteSyntax.Text

namespace SvelteSyntax.Pkg02Markup02

open SvelteSyntax

/-! ## The scan -/

/-- **A text before a reference is copied** (sec-decodecharacterreferences step 2.a): the decoding of
    `pre ++ post` is `pre` and the decoding of `post`, when `pre` has no `&`. -/
theorem decode_append (refs : NamedRefs) (b : Bool) (pre post : List Nat) (h : 38 ∉ pre) :
    decodeCharRefs refs b (pre ++ post) = pre ++ decodeCharRefs refs b post := by
  induction pre with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ 38 := fun e => h (e ▸ List.mem_cons_self ..)
    have hb : (c != 38) = true := by simp [hc]
    rw [List.cons_append, decodeCharRefs.eq_def]
    simp only [hb, ite_true, ih fun m => h (List.mem_cons_of_mem _ m), List.cons_append]

/-- The text that a reference with the replacement `repl` gives (sec-decodecharacterreferences
    steps 2.c.iii and 2.e): a single code point through ValidateCharacterReference, two code points
    as they are. -/
def replText (inAttribute : Bool) : List Nat → List Nat
  | [code] => [validateCharRef code inAttribute]
  | repl => repl

/-- The reference that follows an `&`, if there is one (sec-decodecharacterreferences steps 2.b and
    2.c): its replacement and its length. -/
def reference (refs : NamedRefs) (inAttribute : Bool) (rest : List Nat) : Option (List Nat × Nat) :=
  if rest.head? = some 35 then (numericRef rest.tail).map fun r => ([r.1], r.2)
  else namedRef refs inAttribute rest

/-- One step of the scan at an `&` (sec-decodecharacterreferences steps 2.b to 2.f), as an equation on
    `decodeCharRefs`. -/
theorem decode_amp (refs : NamedRefs) (b : Bool) (rest : List Nat) :
    decodeCharRefs refs b (38 :: rest) =
      match reference refs b rest with
      | none => 38 :: decodeCharRefs refs b rest
      | some (repl, len) =>
        if repl = [0] then 38 :: decodeCharRefs refs b rest
        else replText b repl ++ decodeCharRefs refs b (rest.drop len) := by
  have fin : ∀ r : Option (List Nat × Nat),
      (match r with
        | none => 38 :: decodeCharRefs refs b rest
        | some (repl, len) =>
          if repl == [0] then 38 :: decodeCharRefs refs b rest
          else (match repl with
            | [code] => [validateCharRef code b]
            | _ => repl) ++ decodeCharRefs refs b (rest.drop len)) =
      match r with
      | none => 38 :: decodeCharRefs refs b rest
      | some (repl, len) =>
        if repl = [0] then 38 :: decodeCharRefs refs b rest
        else replText b repl ++ decodeCharRefs refs b (rest.drop len) := by
    intro r
    cases r with
    | none => rfl
    | some r =>
      simp only [beq_iff_eq]
      split
      · rfl
      · unfold replText; split <;> rfl
  rw [decodeCharRefs.eq_def]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  refine (fin _).trans ?_
  cases rest with
  | nil => rfl
  | cons x tl =>
    by_cases hx : x = 35
    · subst hx; rfl
    · have h2 : reference refs b (x :: tl) = namedRef refs b (x :: tl) := by
        simp [reference, hx]
      rw [h2]
      split
      · rename_i heq; split at heq
        · rename_i h; cases h; exact absurd rfl hx
        · rw [heq]
      · rename_i heq; split at heq
        · rename_i h; cases h; exact absurd rfl hx
        · rw [heq]

/-! ## The named character reference table -/

/-- What the proofs need of the named character reference table (sec-decodecharacterreferences: "each
    name (with its trailing `;`, and, for the legacy names ..., without it) maps to its replacement,
    which has one or two code points"): no name occurs twice; each name is one or more ASCII
    alphanumerics and an optional `;`; each replacement is two code points, or one code point other
    than U+0000 that ValidateCharacterReference keeps in an attribute value. -/
def tableOk (refs : NamedRefs) : Bool :=
  refs.all fun e =>
    let body := if e.1.getLast? == some 59 then e.1.dropLast else e.1
    (!body.isEmpty && body.all isAsciiAlnum) &&
    (match e.2 with
      | [c] => c != 0 && validateCharRef c true == c
      | [_, _] => true
      | _ => false) &&
    refs.all fun e' => e.1 != e'.1 || e.2 == e'.2

/-- A legacy name (sec-decodecharacterreferences): one without `;`. -/
def Legacy (name : List Nat) : Prop := name.getLast? ≠ some 59

instance (name : List Nat) : Decidable (Legacy name) := inferInstanceAs (Decidable (_ ≠ _))

theorem isAsciiAlnum_iff (c : Nat) : isAsciiAlnum c = true ↔
    (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) := by
  simp [isAsciiAlnum, isDigit, or_assoc]

/-- The form of a name of the table (sec-decodecharacterreferences): alphanumerics, and `;` for a name
    that is not a legacy name. -/
theorem name_form {refs : NamedRefs} (h : tableOk refs = true) {e : List Nat × List Nat}
    (he : e ∈ refs) : ∃ body, body ≠ [] ∧ (∀ c ∈ body, isAsciiAlnum c = true) ∧
      ((Legacy e.1 ∧ e.1 = body) ∨ (¬ Legacy e.1 ∧ e.1 = body ++ [59])) := by
  have := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := this
  by_cases hl : e.1.getLast? = some 59
  · simp only [hl, beq_self_eq_true, ite_true] at h1 h2
    refine ⟨e.1.dropLast, by simpa using h1, List.all_eq_true.mp h2, .inr ⟨by simp [Legacy, hl], ?_⟩⟩
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    simp [hys]
  · have hb : (e.1.getLast? == some 59) = false := by simpa using hl
    simp only [hb, Bool.false_eq_true, ite_false] at h1 h2
    exact ⟨e.1, by simpa using h1, List.all_eq_true.mp h2, .inl ⟨hl, rfl⟩⟩

/-- The replacement of a name (sec-decodecharacterreferences): two code points, or one that is not
    U+0000 and that ValidateCharacterReference keeps. -/
theorem repl_form {refs : NamedRefs} (h : tableOk refs = true) {e : List Nat × List Nat}
    (he : e ∈ refs) : (∃ a b, e.2 = [a, b]) ∨ ∃ c, e.2 = [c] ∧ c ≠ 0 ∧ validateCharRef c true = c := by
  have := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨-, h1⟩, -⟩ := this
  split at h1
  · rename_i c hc; simp at h1; exact .inr ⟨c, hc, h1⟩
  · rename_i a b hc; exact .inl ⟨a, b, hc⟩
  · cases h1

/-- A name has one replacement (sec-decodecharacterreferences). -/
theorem repl_unique {refs : NamedRefs} (h : tableOk refs = true) {n r r' : List Nat}
    (h1 : (n, r) ∈ refs) (h2 : (n, r') ∈ refs) : r = r' := by
  have := List.all_eq_true.mp h _ h1
  simp only [Bool.and_eq_true] at this
  simpa using List.all_eq_true.mp this.2 _ h2

/-! ## The name that a reference denotes -/

/-- Whether the name `n` of the table can be read after an `&` that is followed by `rest`
    (sec-decodecharacterreferences step 2.c.i): `rest` begins with it, and in an attribute value a
    legacy name is not followed by `=`, an ASCII alphanumeric or `_`. -/
def Readable (inAttribute : Bool) (n rest : List Nat) : Prop :=
  n ≠ [] ∧ ∃ post, rest = n ++ post ∧
    (inAttribute = true → Legacy n → ∀ c, post.head? = some c → c ≠ 61 ∧ isAsciiAlnum c = false ∧ c ≠ 95)

private def okB (inAttribute : Bool) (rest : List Nat) (e : List Nat × List Nat) : Bool :=
  e.1.length > 0 && e.1.isPrefixOf rest &&
    (!inAttribute || e.1.getLast? == some 59 ||
      match rest.drop e.1.length with
      | c :: _ => !(c == 61 || isAsciiAlnum c || c == 95)
      | [] => true)

private theorem okB_iff (inAttribute : Bool) (rest : List Nat) (e : List Nat × List Nat) :
    okB inAttribute rest e = true ↔ Readable inAttribute e.1 rest := by
  unfold okB Readable
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at h
    obtain ⟨⟨h1, ⟨post, hp⟩⟩, h3⟩ := h
    refine ⟨by intro h0; simp [h0] at h1, post, hp.symm, ?_⟩
    intro ha hl c hc
    subst ha
    rw [← hp, List.drop_left] at h3
    have hb : (e.1.getLast? == some 59) = false := by simpa [Legacy] using hl
    cases post with
    | nil => simp at hc
    | cons d ds => simp at hc; subst hc; simpa [hb, and_assoc] using h3
  · rintro ⟨h1, post, hp, h3⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
    refine ⟨⟨List.length_pos_iff.mpr h1, ⟨post, hp.symm⟩⟩, ?_⟩
    rw [hp, List.drop_left]
    cases inAttribute with
    | false => rfl
    | true =>
      by_cases hl : e.1.getLast? = some 59
      · simp [hl]
      · cases post with
        | nil => simp
        | cons d ds => have := h3 rfl hl d rfl; simp [this]

private def pickB (inAttribute : Bool) (rest : List Nat) (b : Option (List Nat × List Nat))
    (e : List Nat × List Nat) : Option (List Nat × List Nat) :=
  if okB inAttribute rest e then
    match b with
    | some b' => if e.1.length > b'.1.length then some e else some b'
    | none => some e
  else b

private theorem namedRef_eq (refs : NamedRefs) (a : Bool) (rest : List Nat) :
    namedRef refs a rest = (refs.foldl (pickB a rest) none).map fun e => (e.2, e.1.length) := rfl

private theorem pick_spec (a : Bool) (rest : List Nat) (refs : NamedRefs) :
    ∀ b, (∀ e, b = some e → okB a rest e = true) →
      match refs.foldl (pickB a rest) b with
      | none => b = none ∧ ∀ e ∈ refs, okB a rest e = false
      | some r => (b = some r ∨ r ∈ refs) ∧ okB a rest r = true ∧
          (∀ e ∈ refs, okB a rest e = true → e.1.length ≤ r.1.length) ∧
          ∀ e, b = some e → e.1.length ≤ r.1.length := by
  induction refs with
  | nil => intro b hb; cases b <;> simp_all
  | cons x xs ih =>
    intro b hb
    simp only [List.foldl_cons]
    have hb' : ∀ e, pickB a rest b x = some e → okB a rest e = true := by
      intro e he
      unfold pickB at he
      split at he
      · rename_i hx
        split at he
        · split at he
          · cases he; exact hx
          · cases he; exact hb _ rfl
        · cases he; exact hx
      · exact hb e he
    have := ih (pickB a rest b x) hb'
    cases hf : xs.foldl (pickB a rest) (pickB a rest b x) with
    | none =>
      rw [hf] at this
      obtain ⟨h1, h2⟩ := this
      unfold pickB at h1
      split at h1
      · split at h1
        · split at h1 <;> cases h1
        · cases h1
      · rename_i hx
        refine ⟨h1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · simpa using hx
        · exact h2 e he
    | some r =>
      rw [hf] at this
      obtain ⟨h1, h2, h3, h4⟩ := this
      have hxle : okB a rest x = true → x.1.length ≤ r.1.length := by
        intro hx
        cases b with
        | none => exact h4 x (by simp [pickB, hx])
        | some b' =>
          by_cases hl : x.1.length > b'.1.length
          · exact h4 x (by simp only [pickB, hx, ite_true, ite_eq_left hl])
          · have := h4 b' (by simp only [pickB, hx, ite_true, ite_eq_right hl]); omega
      refine ⟨?_, h2, ?_, ?_⟩
      · rcases h1 with h1 | h1
        · unfold pickB at h1
          split at h1
          · split at h1
            · split at h1
              · cases h1; exact .inr (List.mem_cons_self ..)
              · cases h1; exact .inl rfl
            · cases h1; exact .inr (List.mem_cons_self ..)
          · exact .inl h1
        · exact .inr (List.mem_cons_of_mem _ h1)
      · intro e he hok
        rcases List.mem_cons.mp he with rfl | he
        · exact hxle hok
        · exact h3 e he hok
      · intro e he
        subst he
        by_cases hx : okB a rest x = true
        · by_cases hl : x.1.length > e.1.length
          · have := hxle hx; omega
          · exact h4 e (by simp only [pickB, hx, ite_true, ite_eq_right hl])
        · exact h4 e (by simp [pickB, hx])

/-- **The longest name** (sec-decodecharacterreferences step 2.c.i): the name that the model reads
    after an `&` is a name of the table that can be read there, and none that can be read there is
    longer; it reads none only when none can be read. -/
theorem namedRef_spec (refs : NamedRefs) (a : Bool) (rest : List Nat) :
    match namedRef refs a rest with
    | none => ∀ e ∈ refs, ¬ Readable a e.1 rest
    | some (repl, len) => ∃ n, (n, repl) ∈ refs ∧ n.length = len ∧ Readable a n rest ∧
        ∀ e ∈ refs, Readable a e.1 rest → e.1.length ≤ len := by
  have := pick_spec a rest refs none (by simp)
  rw [namedRef_eq]
  cases hf : refs.foldl (pickB a rest) none with
  | none =>
    rw [hf] at this
    intro e he hr
    have h1 := this.2 e he
    rw [(okB_iff a rest e).mpr hr] at h1
    cases h1
  | some r =>
    rw [hf] at this
    obtain ⟨h1, h2, h3, -⟩ := this
    refine ⟨r.1, by simpa using h1, rfl, (okB_iff a rest r).mp h2, ?_⟩
    intro e he hr
    exact h3 e he ((okB_iff a rest e).mpr hr)

private theorem prefix_eq {n m rest : List Nat} (h1 : n <+: rest) (h2 : m <+: rest)
    (hl : n.length = m.length) : n = m :=
  (List.prefix_of_prefix_length_le h1 h2 (Nat.le_of_eq hl)).eq_of_length hl

/-- The name read is `n` when `n` can be read and no longer name of the table can
    (sec-decodecharacterreferences step 2.c.i). -/
theorem namedRef_of_longest {refs : NamedRefs} (ht : tableOk refs = true) {a : Bool}
    {n repl rest : List Nat} (hn : (n, repl) ∈ refs) (hr : Readable a n rest)
    (hmax : ∀ e ∈ refs, Readable a e.1 rest → e.1.length ≤ n.length) :
    namedRef refs a rest = some (repl, n.length) := by
  have hs := namedRef_spec refs a rest
  cases hf : namedRef refs a rest with
  | none => rw [hf] at hs; exact absurd hr (hs _ hn)
  | some r =>
    obtain ⟨repl', len⟩ := r
    rw [hf] at hs
    obtain ⟨m, hm, hml, hmr, hle⟩ := hs
    have h1 := hle _ hn hr
    have h2 := hmax _ hm hmr
    simp only at h1 h2
    have hnm : n = m := prefix_eq (let ⟨_, p, hp, _⟩ := hr; ⟨p, hp.symm⟩)
      (let ⟨_, p, hp, _⟩ := hmr; ⟨p, hp.symm⟩) (by omega)
    subst hnm
    rw [repl_unique ht hm hn, ← hml]

/-- A name of the table does not begin with `#`, so a named reference is not a numeric one
    (sec-decodecharacterreferences steps 2.b and 2.c). -/
theorem name_head {refs : NamedRefs} (h : tableOk refs = true) {e : List Nat × List Nat}
    (he : e ∈ refs) (post : List Nat) : (e.1 ++ post).head? ≠ some 35 := by
  obtain ⟨body, h0, h1, h2⟩ := name_form h he
  cases body with
  | nil => exact absurd rfl h0
  | cons c cs =>
    have hc := (isAsciiAlnum_iff c).mp (h1 c (List.mem_cons_self ..))
    rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> simp <;> omega

/-- A name with `;` is the longest name that can be read (sec-decodecharacterreferences step 2.c.i):
    no name contains a `;` before its end. -/
theorem semicolon_longest {refs : NamedRefs} (h : tableOk refs = true) {n e : List Nat × List Nat}
    (hn : n ∈ refs) (hs : ¬ Legacy n.1) (he : e ∈ refs) {rest : List Nat} (h1 : n.1 <+: rest)
    (h2 : e.1 <+: rest) : e.1.length ≤ n.1.length := by
  obtain ⟨b, -, -, hb⟩ := name_form h hn
  obtain ⟨b', -, ha', hb'⟩ := name_form h he
  rcases hb with ⟨hl, -⟩ | ⟨-, hb⟩
  · exact absurd hl hs
  rcases Nat.lt_or_ge n.1.length e.1.length with hlt | hle
  · exfalso
    have hp := List.prefix_of_prefix_length_le h1 h2 (Nat.le_of_lt hlt)
    obtain ⟨t, ht⟩ := hp
    rw [hb] at ht
    have hne : t ≠ [] := by
      rintro rfl
      rw [← ht, hb] at hlt
      simp at hlt
    have hmem : 59 ∈ b' := by
      rcases hb' with ⟨-, hb'⟩ | ⟨-, hb'⟩
      · rw [← hb', ← ht]; simp
      · rw [hb'] at ht
        obtain ⟨t', x, rfl⟩ : ∃ t' x, t = t' ++ [x] :=
          ⟨t.dropLast, t.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
        have := List.append_inj_left' (s₁ := b ++ [59] ++ t') (t₁ := [x]) (s₂ := b') (t₂ := [59])
          (by simpa using ht) rfl
        rw [← this]; simp
    have := (isAsciiAlnum_iff 59).mp (ha' 59 hmem)
    omega
  · exact hle

/-! ## Named references (text.charref.named, text.charref.named-without-semicolon) -/

/-- The text that a named reference gives (text.charref.named, sec-validatecharacterreference): the
    code point or the two code points of its replacement. The only exception is a reference to
    U+000A LINE FEED (`&NewLine;`) in text, which gives a space (ValidateCharacterReference
    step 1). -/
def namedText (inAttribute : Bool) (repl : List Nat) : List Nat :=
  if repl = [10] ∧ inAttribute = false then [32] else repl

/-- `namedText` is what ValidateCharacterReference makes of a replacement of the table
    (sec-validatecharacterreference). -/
theorem replText_named {refs : NamedRefs} (h : tableOk refs = true) {e : List Nat × List Nat}
    (he : e ∈ refs) (a : Bool) : e.2 ≠ [0] ∧ replText a e.2 = namedText a e.2 := by
  rcases repl_form h he with ⟨x, y, h1⟩ | ⟨c, h1, h0, hv⟩
  · simp [h1, replText, namedText]
  · rw [h1]
    refine ⟨by simpa using h0, ?_⟩
    simp only [replText, namedText, List.cons.injEq, and_true]
    cases a with
    | true => simp [hv]
    | false =>
      by_cases h10 : c = 10
      · subst h10; decide
      · have hb : (c == 10) = false := by simpa using h10
        simp only [h10, ite_false, List.cons.injEq, and_true]
        simpa [validateCharRef, hb] using hv

/-- **text.charref.named**: a named character reference with its `;` is replaced by the code point or
    the two code points that the table gives for the name, in text and in an attribute value,
    whatever follows it. (`namedText`: in text, `&NewLine;` gives a space.) -/
theorem decode_named {refs : NamedRefs} (h : tableOk refs = true) {name repl : List Nat}
    (hn : (name, repl) ∈ refs) (hs : ¬ Legacy name) (inAttribute : Bool) (post : List Nat) :
    decodeCharRefs refs inAttribute (38 :: (name ++ post)) =
      namedText inAttribute repl ++ decodeCharRefs refs inAttribute post := by
  obtain ⟨body, h0, -, -⟩ := name_form h hn
  have hne : name ≠ [] := by
    rintro rfl
    exact hs (by simp [Legacy])
  have hr : Readable inAttribute name (name ++ post) :=
    ⟨hne, post, rfl, fun _ hl => absurd hl hs⟩
  have hf := namedRef_of_longest h hn hr fun e he ⟨_, p, hp, _⟩ =>
    semicolon_longest h hn hs he ⟨post, rfl⟩ ⟨p, hp.symm⟩
  have hv := replText_named h hn inAttribute
  rw [decode_amp, reference, ite_eq_right (name_head h hn post), hf]
  simp only [ite_eq_right hv.1, hv.2, List.drop_left]

/-- **text.charref.named-without-semicolon**: in text, a legacy name without `;` is decoded whatever
    follows it, in particular an ASCII alphanumeric, `=` or `_`, provided that it is the longest name
    of the table there (in `&notin;` the name is `notin;` and not `not`,
    sec-decodecharacterreferences step 2.c.i). -/
theorem decode_legacy {refs : NamedRefs} (h : tableOk refs = true) {name repl : List Nat}
    (hn : (name, repl) ∈ refs) (post : List Nat)
    (hmax : ∀ e ∈ refs, e.1 <+: name ++ post → e.1.length ≤ name.length) :
    decodeCharRefs refs false (38 :: (name ++ post)) =
      namedText false repl ++ decodeCharRefs refs false post := by
  obtain ⟨body, h0, -, hb⟩ := name_form h hn
  have hne : name ≠ [] := by rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩ <;> simp_all
  have hr : Readable false name (name ++ post) := ⟨hne, post, rfl, by simp⟩
  have hf := namedRef_of_longest h hn hr fun e he ⟨_, p, hp, _⟩ => hmax e he ⟨p, hp.symm⟩
  have hv := replText_named h hn false
  rw [decode_amp, reference, ite_eq_right (name_head h hn post), hf]
  simp only [ite_eq_right hv.1, hv.2, List.drop_left]

/-- **text.charref.named-without-semicolon**, without the assumption on longer names: where the text
    after an `&` begins with a legacy name, some name of the table at least as long is decoded: the
    `&` is never kept. -/
theorem decode_legacy_always {refs : NamedRefs} (h : tableOk refs = true) {name repl : List Nat}
    (hn : (name, repl) ∈ refs) (post : List Nat) :
    ∃ name' repl' post', (name', repl') ∈ refs ∧ name.length ≤ name'.length ∧
      name ++ post = name' ++ post' ∧ decodeCharRefs refs false (38 :: (name ++ post)) =
        namedText false repl' ++ decodeCharRefs refs false post' := by
  obtain ⟨body, h0, -, hb⟩ := name_form h hn
  have hne : name ≠ [] := by rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩ <;> simp_all
  have hr : Readable false name (name ++ post) := ⟨hne, post, rfl, by simp⟩
  have hs := namedRef_spec refs false (name ++ post)
  cases hf : namedRef refs false (name ++ post) with
  | none => rw [hf] at hs; exact absurd hr (hs _ hn)
  | some r =>
    obtain ⟨repl', len⟩ := r
    rw [hf] at hs
    obtain ⟨m, hm, hml, ⟨-, p, hp, -⟩, hle⟩ := hs
    refine ⟨m, repl', p, hm, by have := hle _ hn hr; simp only at this; omega, hp, ?_⟩
    rw [hp]
    apply decode_legacy h hm
    intro e he hpre
    have hee : e.1 ≠ [] := by
      obtain ⟨b, hb0, -, hb⟩ := name_form h he
      rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩ <;> simp_all
    obtain ⟨q, hq⟩ := hpre
    have := hle e he ⟨hee, q, by rw [hp, hq], by simp⟩
    omega

/-- **A legacy name in an attribute value is decoded otherwise** (sec-decodecharacterreferences
    step 2.c.i, text.charref.named): at the end of the value or before a code point that is not `=`,
    an ASCII alphanumeric or `_`. -/
theorem decode_legacy_attr {refs : NamedRefs} (h : tableOk refs = true) {name repl : List Nat}
    (hn : (name, repl) ∈ refs) (hl : Legacy name) (post : List Nat)
    (hp : ∀ c, post.head? = some c → c ≠ 61 ∧ isAsciiAlnum c = false ∧ c ≠ 95 ∧ c ≠ 59) :
    decodeCharRefs refs true (38 :: (name ++ post)) =
      namedText true repl ++ decodeCharRefs refs true post := by
  obtain ⟨body, h0, h1, hb⟩ := name_form h hn
  have hb : name = body := by rcases hb with ⟨-, hb⟩ | ⟨hb, -⟩; exact hb; exact absurd hl hb
  subst hb
  have hr : Readable true name (name ++ post) :=
    ⟨h0, post, rfl, fun _ _ c hc => ⟨(hp c hc).1, (hp c hc).2.1, (hp c hc).2.2.1⟩⟩
  have hf := namedRef_of_longest h hn hr (by
    rintro e he ⟨-, p, hq, -⟩
    rcases Nat.lt_or_ge name.length e.1.length with hlt | hle
    · exfalso
      have hpre : name <+: e.1 :=
        List.prefix_of_prefix_length_le ⟨post, rfl⟩ ⟨p, hq.symm⟩ (Nat.le_of_lt hlt)
      obtain ⟨t, ht⟩ := hpre
      cases t with
      | nil => rw [← ht] at hlt; simp at hlt
      | cons c t =>
        rw [← ht, List.append_assoc] at hq
        have hq := List.append_cancel_left hq
        have hc := hp c (by rw [hq]; rfl)
        have hmem : c ∈ e.1 := by rw [← ht]; simp
        obtain ⟨b', -, h1', hb'⟩ := name_form h he
        have : isAsciiAlnum c = true ∨ c = 59 := by
          rcases hb' with ⟨-, hb'⟩ | ⟨-, hb'⟩ <;> rw [hb'] at hmem
          · exact .inl (h1' c hmem)
          · rcases List.mem_append.mp hmem with hm | hm
            · exact .inl (h1' c hm)
            · exact .inr (by simpa using hm)
        rcases this with h | h
        · rw [hc.2.1] at h; cases h
        · exact hc.2.2.2 h
    · exact hle)
  have hv := replText_named h hn true
  rw [decode_amp, reference, ite_eq_right (name_head h hn post), hf]
  simp only [ite_eq_right hv.1, hv.2, List.drop_left]

/-! ## Names that are not decoded -/

/-- **text.charref.attribute-without-semicolon**: in an attribute value, a legacy name that is
    immediately followed by `=`, an ASCII alphanumeric or `_` is not decoded: when no longer name of
    the table can be read there, the `&` and the name are copied, and no shorter name is decoded
    either. -/
theorem decode_attr_kept {refs : NamedRefs} (h : tableOk refs = true) {name repl : List Nat}
    (hn : (name, repl) ∈ refs) (hl : Legacy name) {c : Nat} (post : List Nat)
    (hc : c = 61 ∨ isAsciiAlnum c = true ∨ c = 95)
    (hmax : ∀ e ∈ refs, Readable true e.1 (name ++ c :: post) → e.1.length ≤ name.length) :
    decodeCharRefs refs true (38 :: (name ++ c :: post)) =
      38 :: (name ++ decodeCharRefs refs true (c :: post)) := by
  obtain ⟨body, h0, h1, hb⟩ := name_form h hn
  have hb : name = body := by rcases hb with ⟨-, hb⟩ | ⟨hb, -⟩; exact hb; exact absurd hl hb
  subst hb
  have hnone : namedRef refs true (name ++ c :: post) = none := by
    have hs := namedRef_spec refs true (name ++ c :: post)
    cases hf : namedRef refs true (name ++ c :: post) with
    | none => rfl
    | some r =>
      exfalso
      obtain ⟨r, len⟩ := r
      rw [hf] at hs
      obtain ⟨m, hm, hml, hmr, -⟩ := hs
      have hle := hmax _ hm hmr
      obtain ⟨hm0, p, hp, hq⟩ := hmr
      have hpre : m <+: name := List.prefix_of_prefix_length_le ⟨p, hp.symm⟩ ⟨c :: post, rfl⟩ hle
      obtain ⟨t, ht⟩ := hpre
      have hml : Legacy m := by
        intro h59
        have : 59 ∈ name := by rw [← ht]; exact List.mem_append_left _ (List.mem_of_getLast? h59)
        have := (isAsciiAlnum_iff 59).mp (h1 59 this)
        omega
      have hq := hq rfl hml
      rw [← ht, List.append_assoc] at hp
      have hp := List.append_cancel_left hp
      cases t with
      | nil =>
        have := hq c (by rw [← hp]; rfl)
        rcases hc with hc | hc | hc
        · exact this.1 hc
        · rw [this.2.1] at hc; cases hc
        · exact this.2.2 hc
      | cons d t =>
        have hd := h1 d (by rw [← ht]; simp)
        have := hq d (by rw [← hp]; rfl)
        rw [this.2.1] at hd; cases hd
  rw [decode_amp, reference, ite_eq_right (name_head h hn _), hnone]
  simp only [List.cons.injEq, true_and]
  apply decode_append
  intro hm
  have := (isAsciiAlnum_iff 38).mp (h1 38 hm)
  omega

/-- **text.charref.attribute-without-semicolon**, for `=` and `_`: no name of the table goes on with
    them, so the `&`, the name and the `=` or `_` are copied, whatever follows. -/
theorem decode_attr_equals {refs : NamedRefs} (h : tableOk refs = true) {name repl : List Nat}
    (hn : (name, repl) ∈ refs) (hl : Legacy name) {c : Nat} (hc : c = 61 ∨ c = 95)
    (post : List Nat) : decodeCharRefs refs true (38 :: (name ++ c :: post)) =
      38 :: (name ++ c :: decodeCharRefs refs true post) := by
  rw [decode_attr_kept h hn hl post (hc.elim .inl fun h => .inr (.inr h))]
  · have := decode_append refs true [c] post (by simp; omega)
    simpa using this
  · rintro e he ⟨-, p, hq, -⟩
    rcases Nat.lt_or_ge name.length e.1.length with hlt | hle
    · exfalso
      obtain ⟨t, ht⟩ : name <+: e.1 :=
        List.prefix_of_prefix_length_le ⟨c :: post, rfl⟩ ⟨p, hq.symm⟩ (Nat.le_of_lt hlt)
      cases t with
      | nil => rw [← ht] at hlt; simp at hlt
      | cons d t =>
        rw [← ht, List.append_assoc] at hq
        have hq := List.append_cancel_left hq
        simp only [List.cons_append, List.cons.injEq] at hq
        have hmem : c ∈ e.1 := by rw [← ht, hq.1]; simp
        obtain ⟨b', -, h1', hb'⟩ := name_form h he
        have hcc := isAsciiAlnum_iff c
        rcases hb' with ⟨-, hb'⟩ | ⟨-, hb'⟩ <;> rw [hb'] at hmem
        · have := hcc.mp (h1' c hmem); omega
        · rcases List.mem_append.mp hmem with hm | hm
          · have := hcc.mp (h1' c hm); omega
          · simp at hm; omega
    · exact hle

/-- **text.charref.attribute-without-semicolon**, for every text after the `&`: what is decoded in an
    attribute value is never a legacy name followed by `=`, an ASCII alphanumeric or `_`. -/
theorem attr_reference_end (refs : NamedRefs) {rest repl : List Nat} {len : Nat}
    (h : namedRef refs true rest = some (repl, len)) :
    ∃ name post, (name, repl) ∈ refs ∧ name.length = len ∧ rest = name ++ post ∧
      (Legacy name → ∀ c, post.head? = some c → c ≠ 61 ∧ isAsciiAlnum c = false ∧ c ≠ 95) := by
  have hs := namedRef_spec refs true rest
  rw [h] at hs
  obtain ⟨m, hm, hml, ⟨-, p, hp, hq⟩, -⟩ := hs
  exact ⟨m, p, hm, hml, hp, hq rfl⟩

/-- **text.charref.attribute-without-semicolon**, without the assumption on longer names: where an
    attribute value has an `&`, a legacy name and `=`, an ASCII alphanumeric or `_`, either the `&` and
    the name are copied, or a longer name is decoded, which itself has its `;` or is not followed by
    such a code point. The legacy name is never decoded. -/
theorem decode_attr_always {refs : NamedRefs} (h : tableOk refs = true) {name repl : List Nat}
    (hn : (name, repl) ∈ refs) (hl : Legacy name) {c : Nat} (post : List Nat)
    (hc : c = 61 ∨ isAsciiAlnum c = true ∨ c = 95) :
    decodeCharRefs refs true (38 :: (name ++ c :: post)) =
        38 :: (name ++ decodeCharRefs refs true (c :: post)) ∨
      ∃ name' repl' post', (name', repl') ∈ refs ∧ name.length < name'.length ∧
        name ++ c :: post = name' ++ post' ∧
        (Legacy name' → ∀ d, post'.head? = some d → d ≠ 61 ∧ isAsciiAlnum d = false ∧ d ≠ 95) ∧
        decodeCharRefs refs true (38 :: (name ++ c :: post)) =
          namedText true repl' ++ decodeCharRefs refs true post' := by
  by_cases hmax : ∀ e ∈ refs, Readable true e.1 (name ++ c :: post) → e.1.length ≤ name.length
  · exact .inl (decode_attr_kept h hn hl post hc hmax)
  · right
    have hs := namedRef_spec refs true (name ++ c :: post)
    cases hf : namedRef refs true (name ++ c :: post) with
    | none => rw [hf] at hs; exact absurd (fun e he hr => absurd hr (hs e he)) hmax
    | some r =>
      obtain ⟨repl', len⟩ := r
      rw [hf] at hs
      obtain ⟨m, hm, hml, ⟨-, p, hp, hq⟩, hle⟩ := hs
      have hlt : name.length < m.length := by
        rcases Nat.lt_or_ge name.length m.length with h | h
        · exact h
        · exact absurd (fun e he hr => by have := hle e he hr; omega) hmax
      refine ⟨m, repl', p, hm, hlt, hp, hq rfl, ?_⟩
      have hv := replText_named h hm true
      rw [decode_amp, reference, ite_eq_right (name_head h hn _), hf]
      simp only at hv
      simp only [ite_eq_right hv.1, hv.2]
      rw [hp, ← hml, List.drop_left]

/-- **text.charref.unknown**, a name: an `&` is kept when what follows does not begin with `#` or with
    a name of the table, in text and in an attribute value. -/
theorem decode_unknown_name (refs : NamedRefs) (inAttribute : Bool) (rest : List Nat)
    (hh : rest.head? ≠ some 35) (hn : ∀ e ∈ refs, e.1 <+: rest → e.1 = []) :
    decodeCharRefs refs inAttribute (38 :: rest) = 38 :: decodeCharRefs refs inAttribute rest := by
  have hs := namedRef_spec refs inAttribute rest
  rw [decode_amp, reference, ite_eq_right hh]
  cases hf : namedRef refs inAttribute rest with
  | none => rfl
  | some r =>
    rw [hf] at hs
    obtain ⟨m, hm, -, ⟨hm0, p, hp, -⟩, -⟩ := hs
    exact absurd (hn _ hm ⟨p, hp.symm⟩) hm0

/-! ## Numeric references -/

/-- The digit values and the positional value (sec-decodecharacterreferences step 2.b): the value of
    digits is the usual one, `value(ds d) = value(ds) * base + value(d)`. -/
theorem digitsValue_concat (base : Nat) (ds : List Nat) (d : Nat) :
    digitsValue base (ds ++ [d]) = digitsValue base ds * base + digitValue d := by
  simp [digitsValue, List.foldl_append]

/-- The values of the ASCII hex digits (sec-decodecharacterreferences step 2.b, text.charref.hex): the
    `k`-th of `0` to `9`, `A` to `F` has the value `k`, and so has the `k`-th of `0` to `9`, `a` to
    `f`; there are no other hex digits, and the decimal digits are the first ten. With
    `digitsValue_concat` and `digitsValue 0 = 0` for no digits this is the usual value of a number. -/
theorem digit_values :
    (∀ k < 16, ("0123456789ABCDEF".toList[k]?.map fun c => digitValue c.toNat) = some k ∧
      ("0123456789abcdef".toList[k]?.map fun c => digitValue c.toNat) = some k) ∧
    (∀ c, isDigit c = true ↔ c ∈ stringToCps "0123456789") ∧
    ∀ c, isHexDigit c = true ↔ c ∈ stringToCps "0123456789ABCDEFabcdef" := by
  refine ⟨by decide, fun c => ?_, fun c => ?_⟩
  · have : stringToCps "0123456789" = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by decide
    simp [this, isDigit]; omega
  · have : stringToCps "0123456789ABCDEFabcdef" = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66,
      67, 68, 69, 70, 97, 98, 99, 100, 101, 102] := by decide
    simp [this, isHexDigit, isDigit]; omega

/-- The text after the optional `;` of a numeric reference (sec-decodecharacterreferences
    step 2.b.iv). -/
def afterSemi : List Nat → List Nat
  | 59 :: rest => rest
  | rest => rest

private theorem takeWhile_all {p : Nat → Bool} {ds post : List Nat} (h : ∀ d ∈ ds, p d = true)
    (hp : ∀ c, post.head? = some c → p c = false) : (ds ++ post).takeWhile p = ds := by
  induction ds with
  | nil => cases post with
    | nil => rfl
    | cons c cs => simp [hp c rfl]
  | cons d ds ih =>
    simp only [List.cons_append, List.takeWhile_cons, h d (List.mem_cons_self ..), ite_true]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem drop_semi (post : List Nat) :
    post.drop (if post.head? == some 59 then 1 else 0) = afterSemi post := by
  cases post with
  | nil => rfl
  | cons c cs =>
    by_cases hc : c = 59
    · subst hc; simp [afterSemi]
    · have : afterSemi (c :: cs) = c :: cs := by
        unfold afterSemi; split
        · rename_i h; cases h; exact absurd rfl hc
        · rfl
      simp [this, hc]

theorem numericRef_dec {ds post : List Nat} (h0 : ds ≠ []) (hd : ∀ d ∈ ds, isDigit d = true)
    (hp : ∀ c, post.head? = some c → isDigit c = false) :
    ∃ len, numericRef (ds ++ post) = some (digitsValue 10 ds, len) ∧
      (35 :: (ds ++ post)).drop len = afterSemi post := by
  cases ds with
  | nil => exact absurd rfl h0
  | cons x tl =>
    have hx := hd x (List.mem_cons_self ..)
    have hnx : (x == 120 || x == 88) = false := by
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hx
      simp; omega
    have htw := takeWhile_all hd hp
    rw [List.cons_append] at htw
    rw [List.cons_append]
    refine ⟨1 + (x :: tl).length + (if post.head? == some 59 then 1 else 0), ?_, ?_⟩
    · unfold numericRef
      simp only [hnx, Bool.false_and, Bool.false_eq_true, ite_false, hx, ite_true]
      have hdr : (x :: (tl ++ post)).drop (x :: tl).length = post := by
        rw [← List.cons_append, List.drop_left]
      simp only [htw, hdr]
    · rw [Nat.add_assoc, Nat.add_comm 1, List.drop_succ_cons, ← List.drop_drop, ← List.cons_append,
        List.drop_left, drop_semi]

theorem numericRef_hex {x : Nat} (hx : x = 120 ∨ x = 88) {ds post : List Nat} (h0 : ds ≠ [])
    (hd : ∀ d ∈ ds, isHexDigit d = true) (hp : ∀ c, post.head? = some c → isHexDigit c = false) :
    ∃ len, numericRef (x :: (ds ++ post)) = some (digitsValue 16 ds, len) ∧
      (35 :: x :: (ds ++ post)).drop len = afterSemi post := by
  have hnx : (x == 120 || x == 88) = true := by simpa using hx
  have hh : ((ds ++ post).head?.map isHexDigit).getD false = true := by
    cases ds with
    | nil => exact absurd rfl h0
    | cons d ds => simp [hd d (List.mem_cons_self ..)]
  refine ⟨2 + ds.length + (if post.head? == some 59 then 1 else 0), ?_, ?_⟩
  · unfold numericRef
    simp only [hnx, hh, Bool.and_self, ite_true, takeWhile_all hd hp, List.drop_left]
  · rw [Nat.add_assoc, Nat.add_comm 2, List.drop_succ_cons, List.drop_succ_cons, ← List.drop_drop,
      List.drop_left, drop_semi]

/-- **text.charref.decimal**: `&#`, one or more ASCII digits (the longest run) and an optional `;` are
    replaced by ValidateCharacterReference of the number that the digits denote in base 10, in text
    and in an attribute value. (The number 0 is excluded: the reference is then kept, see
    `decode_zero`, and the result is implementation-defined, Annex E.) -/
theorem decode_decimal (refs : NamedRefs) (inAttribute : Bool) {ds post : List Nat} (h0 : ds ≠ [])
    (hd : ∀ d ∈ ds, isDigit d = true) (hp : ∀ c, post.head? = some c → isDigit c = false)
    (hv : digitsValue 10 ds ≠ 0) : decodeCharRefs refs inAttribute (38 :: 35 :: (ds ++ post)) =
      validateCharRef (digitsValue 10 ds) inAttribute ::
        decodeCharRefs refs inAttribute (afterSemi post) := by
  obtain ⟨len, h1, h2⟩ := numericRef_dec h0 hd hp
  rw [decode_amp, reference]
  simp only [List.head?_cons, ite_true, List.tail_cons, h1, Option.map_some]
  rw [ite_eq_right (by simpa using hv), h2]
  rfl

/-- **text.charref.hex**: `&#x` or `&#X`, one or more ASCII hex digits (the longest run) and an
    optional `;` are replaced by ValidateCharacterReference of the number that the digits denote in
    base 16, in text and in an attribute value. -/
theorem decode_hex (refs : NamedRefs) (inAttribute : Bool) {x : Nat} (hx : x = 120 ∨ x = 88)
    {ds post : List Nat} (h0 : ds ≠ []) (hd : ∀ d ∈ ds, isHexDigit d = true)
    (hp : ∀ c, post.head? = some c → isHexDigit c = false) (hv : digitsValue 16 ds ≠ 0) :
    decodeCharRefs refs inAttribute (38 :: 35 :: x :: (ds ++ post)) =
      validateCharRef (digitsValue 16 ds) inAttribute ::
        decodeCharRefs refs inAttribute (afterSemi post) := by
  obtain ⟨len, h1, h2⟩ := numericRef_hex hx h0 hd hp
  rw [decode_amp, reference]
  simp only [List.head?_cons, ite_true, List.tail_cons, h1, Option.map_some]
  rw [ite_eq_right (by simpa using hv), h2]
  rfl

/-- A numeric reference with value 0 is kept (sec-decodecharacterreferences step 2.d). -/
theorem decode_zero (refs : NamedRefs) (inAttribute : Bool) {ds post : List Nat} (h0 : ds ≠ [])
    (hd : ∀ d ∈ ds, isDigit d = true) (hp : ∀ c, post.head? = some c → isDigit c = false)
    (hv : digitsValue 10 ds = 0) : decodeCharRefs refs inAttribute (38 :: 35 :: (ds ++ post)) =
      38 :: 35 :: (ds ++ decodeCharRefs refs inAttribute post) := by
  obtain ⟨len, h1, h2⟩ := numericRef_dec h0 hd hp
  rw [decode_amp, reference]
  simp only [List.head?_cons, ite_true, List.tail_cons, h1, hv, Option.map_some]
  rw [← List.cons_append, decode_append refs inAttribute (35 :: ds) post (by
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · have := hd 38 h; simp [isDigit] at this)]
  rfl

/-- **ValidateCharacterReference keeps the code point that is denoted** (sec-validatecharacterreference,
    text.charref.decimal, text.charref.hex): for every Unicode scalar value except U+0080 to U+009F
    and, in text, U+000A. -/
theorem validate_scalar (inAttribute : Bool) {n : Nat} (h1 : n < 128 ∨ 159 < n)
    (h2 : n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF)) (h3 : inAttribute = true ∨ n ≠ 10) :
    validateCharRef n inAttribute = n := by
  have h10 : (n == 10 && !inAttribute) = false := by rcases h3 with h | h <;> simp [h]
  simp only [validateCharRef, h10, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals omega

/-- The digits of a number in a base, as code points (the usual notation: `Nat.toDigits`). -/
def digitsOf (base n : Nat) : List Nat := (Nat.toDigits base n).map Char.toNat

private theorem digitChar_facts : ∀ d < 16, digitValue (Nat.digitChar d).toNat = d ∧
    isHexDigit (Nat.digitChar d).toNat = true ∧ (d < 10 → isDigit (Nat.digitChar d).toNat = true) := by
  decide

/-- `digitsValue` reads the usual notation of a number in base 10 and in base 16
    (sec-decodecharacterreferences step 2.b: "the value of digits in base 16", "in base 10"). -/
theorem digitsOf_spec {base : Nat} (hb : 1 < base) (hb' : base ≤ 16) (n : Nat) :
    digitsOf base n ≠ [] ∧ digitsValue base (digitsOf base n) = n ∧
      (∀ d ∈ digitsOf base n, isHexDigit d = true) ∧
      (base ≤ 10 → ∀ d ∈ digitsOf base n, isDigit d = true) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold digitsOf
    rw [Nat.toDigits_eq_ite hb]
    split
    · rename_i hn
      have := digitChar_facts n (by omega)
      refine ⟨by simp, by simpa [digitsValue] using this.1, by simpa using this.2.1, ?_⟩
      intro h; simpa using this.2.2 (by omega)
    · rename_i hn
      have hm := Nat.mod_lt n (show 0 < base by omega)
      have hc := digitChar_facts (n % base) (by omega)
      obtain ⟨-, h2, h3, h4⟩ := ih (n / base) (Nat.div_lt_self (by omega) hb)
      unfold digitsOf at h2 h3 h4
      refine ⟨by simp, ?_, ?_, ?_⟩
      · rw [List.map_append, List.map_singleton, digitsValue_concat, h2, hc.1, Nat.mul_comm]
        exact Nat.div_add_mod n base
      · intro d hd
        rw [List.map_append] at hd
        rcases List.mem_append.mp hd with hd | hd
        · exact h3 d hd
        · simp at hd; subst hd; exact hc.2.1
      · intro h d hd
        rw [List.map_append] at hd
        rcases List.mem_append.mp hd with hd | hd
        · exact h4 h d hd
        · simp at hd; subst hd; exact hc.2.2 (by omega)

/-- **text.charref.decimal** and **text.charref.hex**, for a number: for every Unicode scalar value `n`
    that ValidateCharacterReference keeps (`validate_scalar`), `&#` n `;` in base 10 and `&#x` n `;`
    in base 16 are replaced by the code point `n`, in text and in an attribute value. -/
theorem decode_number (refs : NamedRefs) (inAttribute : Bool) (post : List Nat) {n : Nat}
    (h0 : n ≠ 0) (h1 : n < 128 ∨ 159 < n) (h2 : n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF))
    (h3 : inAttribute = true ∨ n ≠ 10) :
    decodeCharRefs refs inAttribute (38 :: 35 :: (digitsOf 10 n ++ 59 :: post)) =
        n :: decodeCharRefs refs inAttribute post ∧
      ∀ x, (x = 120 ∨ x = 88) →
        decodeCharRefs refs inAttribute (38 :: 35 :: x :: (digitsOf 16 n ++ 59 :: post)) =
          n :: decodeCharRefs refs inAttribute post := by
  obtain ⟨a1, a2, -, a4⟩ := digitsOf_spec (base := 10) (by decide) (by decide) n
  obtain ⟨b1, b2, b3, -⟩ := digitsOf_spec (base := 16) (by decide) (by decide) n
  refine ⟨?_, fun x hx => ?_⟩
  · rw [decode_decimal refs inAttribute a1 (a4 (by decide)) (by intro c hc; simp at hc; subst hc; decide)
      (by omega), a2, validate_scalar inAttribute h1 h2 h3]
    rfl
  · rw [decode_hex refs inAttribute hx b1 b3 (by intro c hc; simp at hc; subst hc; decide)
      (by omega), b2, validate_scalar inAttribute h1 h2 h3]
    rfl

/-- **text.charref.unknown**, `&#` without digits: the `&` is kept when `&#` is not followed by an
    ASCII digit or by `x` or `X` and an ASCII hex digit. -/
theorem decode_unknown_numeric (refs : NamedRefs) (inAttribute : Bool) (post : List Nat)
    (hd : ∀ c, post.head? = some c → isDigit c = false)
    (hx : ∀ x c tl, post = x :: c :: tl → (x = 120 ∨ x = 88) → isHexDigit c = false) :
    decodeCharRefs refs inAttribute (38 :: 35 :: post) =
      38 :: 35 :: decodeCharRefs refs inAttribute post := by
  have hn : numericRef post = none := by
    unfold numericRef
    cases post with
    | nil => rfl
    | cons x tl =>
      have h1 : ((x == 120 || x == 88) && (tl.head?.map isHexDigit).getD false) = false := by
        cases tl with
        | nil => simp
        | cons c tl =>
          by_cases h : x = 120 ∨ x = 88
          · simp [hx x c tl rfl h]
          · have : (x == 120 || x == 88) = false := by simpa using h
            simp [this]
      simp only [h1, Bool.false_eq_true, ite_false, hd x rfl]
  rw [decode_amp, reference]
  simp only [List.head?_cons, ite_true, List.tail_cons, hn, Option.map_none]
  have := decode_append refs inAttribute [35] post (by decide)
  simpa using this

/-- **text.charref.unknown**, `&#x` without hex digits: `&#x` and `&#X` are kept when no ASCII hex
    digit follows. -/
theorem decode_unknown_hex (refs : NamedRefs) (inAttribute : Bool) {x : Nat} (hx : x = 120 ∨ x = 88)
    (post : List Nat) (hp : ∀ c, post.head? = some c → isHexDigit c = false) :
    decodeCharRefs refs inAttribute (38 :: 35 :: x :: post) =
      38 :: 35 :: x :: decodeCharRefs refs inAttribute post := by
  rw [decode_unknown_numeric]
  · have := decode_append refs inAttribute [x] post (by simp; omega)
    simpa using this
  · intro c hc; simp at hc; subst hc; rcases hx with rfl | rfl <;> decide
  · intro y c tl he _; cases he; exact hp c rfl

/-! ## U+000A in an attribute value -/

/-- **text.charref.attribute-line-feed**: in an attribute value, every reference that denotes U+000A
    gives U+000A: a decimal one, a hexadecimal one, and every name whose replacement is U+000A
    (`&NewLine;`), with whatever follows. -/
theorem decode_attr_line_feed {refs : NamedRefs} (h : tableOk refs = true) (post : List Nat) :
    (∀ ds, ds ≠ [] → (∀ d ∈ ds, isDigit d = true) → digitsValue 10 ds = 10 →
      (∀ c, post.head? = some c → isDigit c = false) →
      decodeCharRefs refs true (38 :: 35 :: (ds ++ post)) = 10 :: decodeCharRefs refs true (afterSemi post)) ∧
    (∀ x ds, (x = 120 ∨ x = 88) → ds ≠ [] → (∀ d ∈ ds, isHexDigit d = true) → digitsValue 16 ds = 10 →
      (∀ c, post.head? = some c → isHexDigit c = false) →
      decodeCharRefs refs true (38 :: 35 :: x :: (ds ++ post)) = 10 :: decodeCharRefs refs true (afterSemi post)) ∧
    (∀ name, (name, [10]) ∈ refs → ¬ Legacy name →
      decodeCharRefs refs true (38 :: (name ++ post)) = 10 :: decodeCharRefs refs true post) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ds h0 hd hv hp
    rw [decode_decimal refs true h0 hd hp (by omega), hv]; rfl
  · intro x ds hx h0 hd hv hp
    rw [decode_hex refs true hx h0 hd hp (by omega), hv]; rfl
  · intro name hn hs
    rw [decode_named h hn hs]; rfl

/-! ## Windows-1252 -/

/-- The code points of the bytes 0x80 to 0x9F in the windows-1252 encoding: the first 32 entries of
    the index windows-1252 of the Encoding standard (sec-validatecharacterreference step 3), which
    gives the byte itself for 0x81, 0x8D, 0x8F, 0x90 and 0x9D. The generator checks this list, which
    `svelte-model charref` writes, against the `TextDecoder` of the host. -/
def index1252 : List Nat :=
  [0x20AC, 0x81, 0x201A, 0x0192, 0x201E, 0x2026, 0x2020, 0x2021, 0x02C6, 0x2030, 0x0160, 0x2039,
   0x0152, 0x8D, 0x017D, 0x8F, 0x90, 0x2018, 0x2019, 0x201C, 0x201D, 0x2022, 0x2013, 0x2014, 0x02DC,
   0x2122, 0x0161, 0x203A, 0x0153, 0x9D, 0x017E, 0x0178]

/-- ValidateCharacterReference maps 128 to 159 by the index (sec-validatecharacterreference step 3). -/
theorem validate_1252 (inAttribute : Bool) {n : Nat} (h1 : 128 ≤ n) (h2 : n ≤ 159) :
    some (validateCharRef n inAttribute) = index1252[n - 128]? := by
  have : ∀ a : Bool, ∀ k < 32, some (validateCharRef (128 + k) a) = index1252[k]? := by decide
  have := this inAttribute (n - 128) (by omega)
  rwa [show 128 + (n - 128) = n by omega] at this

/-- **text.charref.windows-1252**: a decimal or hexadecimal reference whose value is a number from 128
    to 159 gives the windows-1252 code point of that byte, in text and in an attribute value, with or
    without `;`. -/
theorem decode_1252 (refs : NamedRefs) (inAttribute : Bool) (post : List Nat) {n : Nat}
    (h1 : 128 ≤ n) (h2 : n ≤ 159) : ∃ w, index1252[n - 128]? = some w ∧
      (∀ ds, (∀ d ∈ ds, isDigit d = true) → digitsValue 10 ds = n →
        (∀ c, post.head? = some c → isDigit c = false) →
        decodeCharRefs refs inAttribute (38 :: 35 :: (ds ++ post)) =
          w :: decodeCharRefs refs inAttribute (afterSemi post)) ∧
      ∀ x ds, (x = 120 ∨ x = 88) → (∀ d ∈ ds, isHexDigit d = true) → digitsValue 16 ds = n →
        (∀ c, post.head? = some c → isHexDigit c = false) →
        decodeCharRefs refs inAttribute (38 :: 35 :: x :: (ds ++ post)) =
          w :: decodeCharRefs refs inAttribute (afterSemi post) := by
  refine ⟨_, (validate_1252 inAttribute h1 h2).symm, ?_, ?_⟩
  · intro ds hd hv hp
    rw [decode_decimal refs inAttribute (by rintro rfl; simp [digitsValue] at hv; omega) hd hp
      (by omega), hv]
  · intro x ds hx hd hv hp
    rw [decode_hex refs inAttribute hx (by rintro rfl; simp [digitsValue] at hv; omega) hd hp
      (by omega), hv]

end SvelteSyntax.Pkg02Markup02
