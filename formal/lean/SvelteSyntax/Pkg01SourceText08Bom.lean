/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-08: U+FEFF after the first code point of a source text
  (source.bom.not-elsewhere).

  `bom_inside`, `bom_element`: the same inside elements and blocks. `bom_kept_iff`: which U+FEFF are in [[Source]]. `bom_begins_text`: a U+FEFF where a node is read begins a text node, `bom_top`: no U+FEFF at
  the top level of a component is lost, and `decode_ordinary`, `bom_in_text`: in the data of a text node a U+FEFF is what it is in the
  source text, as any other code point that is no part of a character reference.
-/
import SvelteSyntax.Pkg01SourceText08
import SvelteSyntax.Pkg02Markup03Compose

namespace SvelteSyntax.Pkg01SourceText08

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (decode_amp reference replText Occurs Mode text_decoded TextPlace inv_seq_some lit_some)
open SvelteSyntax.Pkg02Markup03 (NodeCase Items Source Matched construct_source item_case text_accepted nodeD nodeSpan comment_start
  expression_start Tiles)

/-! ## Preprocessing -/

/-- **Which code points of the source text are in [[Source]]** (source.bom.not-elsewhere, source.trailing-whitespace): a code point after
    the first one, in particular a U+FEFF, is there, at its place less one when a leading U+FEFF was removed, unless it and all
    code points after it are white space. -/
theorem bom_kept_iff (input : List Nat) (i c : Nat) (hi : 1 ≤ i) (hc : input[i]? = some c) :
    (preprocess input).source[i - (if input.head? = some 0xFEFF then 1 else 0)]? = some c ↔
      ∃ j d, i ≤ j ∧ input[j]? = some d ∧ isWs d = false := by
  let k := if input.head? = some 0xFEFF then 1 else 0
  have hk : k ≤ 1 := by dsimp only [k]; split <;> omega
  have text : ∀ j, 1 ≤ j → (preprocess input).text[j - k]? = input[j]? := fun j hj => preprocess_not_elsewhere input j hj
  obtain ⟨u, h1, h2⟩ := preprocess_suffix input
  have hlast := preprocess_last input
  change (preprocess input).source[i - k]? = some c ↔ _
  have ht := text i hi
  constructor
  · intro h
    have hlt : i - k < (preprocess input).source.length := by
      rcases Nat.lt_or_ge (i - k) (preprocess input).source.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    have hne : (preprocess input).source ≠ [] := by intro h0; rw [h0] at hlt; cases hlt
    let n := (preprocess input).source.length - 1
    refine ⟨n + k, (preprocess input).source.getLast hne, by dsimp only [n]; omega, ?_, hlast _ (List.getLast?_eq_some_getLast hne)⟩
    have h3 := text (n + k) (by dsimp only [n]; omega)
    rw [← h3, show n + k - k = n by omega, h1, List.getElem?_append_left (by dsimp only [n]; omega)]
    rw [← List.getLast?_eq_getElem?]; exact List.getLast?_eq_some_getLast hne
  · rintro ⟨j, d, hij, hj, hd⟩
    rcases Nat.lt_or_ge (i - k) (preprocess input).source.length with h' | h'
    · rw [h1, List.getElem?_append_left h', hc] at ht; exact ht
    · exfalso
      have h3 := text j (by omega)
      rw [h1, List.getElem?_append_right (by omega), hj] at h3
      have := h2 d (List.mem_of_getElem? h3)
      rw [hd] at this; cases this

/-! ## Character data -/

/-- A code point that is no part of a character reference and does not end one (sec-decodecharacterreferences): neither `&`, `#`, `;`, `=`, `_` nor
    an ASCII alphanumeric. U+FEFF is one. -/
def Ordinary (c : Nat) : Prop := c ≠ 38 ∧ c ≠ 35 ∧ c ≠ 59 ∧ c ≠ 61 ∧ c ≠ 95 ∧ isAsciiAlnum c = false

theorem bom_ordinary : Ordinary 0xFEFF := by unfold Ordinary; decide

/-- Whether a name of the table can be read (sec-decodecharacterreferences step 2.c.i). -/
def readable (a : Bool) (rest : List Nat) (e : List Nat × List Nat) : Bool :=
  e.1.length > 0 && e.1.isPrefixOf rest &&
    (!a || e.1.getLast? == some 59 ||
      match rest.drop e.1.length with
      | c :: _ => !(c == 61 || isAsciiAlnum c || c == 95)
      | [] => true)

/-- The longer name. -/
def longer (ok : Bool) (b : Option (List Nat × List Nat)) (e : List Nat × List Nat) : Option (List Nat × List Nat) :=
  if ok then
    match b with
    | some b' => if e.1.length > b'.1.length then some e else some b'
    | none => some e
  else b

theorem namedRef_fold (refs : NamedRefs) (a : Bool) (rest : List Nat) :
    namedRef refs a rest = (refs.foldl (fun b e => longer (readable a rest e) b e) none).map fun e => (e.2, e.1.length) := rfl

theorem prefix_cut {n r post : List Nat} {c : Nat} (hn : c ∉ n) (h : n <+: r ++ c :: post) : n <+: r := by
  obtain ⟨t, h⟩ := h
  rcases List.append_eq_append_iff.mp h with ⟨k, h1, -⟩ | ⟨k, h1, h2⟩
  · exact ⟨k, h1.symm⟩
  · cases k with
    | nil => rw [h1]; simp
    | cons d k =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (by rw [h1]; simp [← h2.1]) hn

theorem readable_cut {a : Bool} {r post : List Nat} {c : Nat} (hc : Ordinary c) {e : List Nat × List Nat} (he : c ∉ e.1) :
    readable a (r ++ c :: post) e = readable a r e := by
  unfold readable
  by_cases hp : e.1.isPrefixOf r = true
  · obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
    have h2 : e.1.isPrefixOf (e.1 ++ t ++ c :: post) = true := List.isPrefixOf_iff_prefix.mpr ⟨t ++ c :: post, by simp⟩
    rw [hp, h2, List.append_assoc, List.drop_left, List.drop_left]
    cases t with
    | nil => simp [hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    | cons d t => rfl
  · have h2 : e.1.isPrefixOf (r ++ c :: post) = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hp (List.isPrefixOf_iff_prefix.mpr (prefix_cut he (List.isPrefixOf_iff_prefix.mp h)))
    rw [h2, Bool.eq_false_iff.mpr hp]; simp

/-- What is read after an `&` does not depend on what follows an ordinary code point (sec-decodecharacterreferences). -/
theorem reference_cut {refs : NamedRefs} {a : Bool} {r post : List Nat} {c : Nat} (hc : Ordinary c) (ht : ∀ e ∈ refs, c ∉ e.1) :
    reference refs a (r ++ c :: post) = reference refs a r ∧ ∀ repl len, reference refs a r = some (repl, len) → len ≤ r.length := by
  have named : ∀ r, namedRef refs a (r ++ c :: post) = namedRef refs a r := by
    intro r
    rw [namedRef_fold, namedRef_fold]
    have : ∀ (l : NamedRefs) b, (∀ e ∈ l, c ∉ e.1) → l.foldl (fun b e => longer (readable a (r ++ c :: post) e) b e) b =
        l.foldl (fun b e => longer (readable a r e) b e) b := by
      intro l
      induction l with
      | nil => intro b _; rfl
      | cons e l ih =>
        intro b h
        rw [List.foldl_cons, List.foldl_cons, readable_cut hc (h e (by simp)), ih _ fun e he => h e (by simp [he])]
    rw [this refs none ht]
  have named_len : ∀ repl len, namedRef refs a r = some (repl, len) → len ≤ r.length := by
    intro repl len h
    have := Pkg02Markup02.namedRef_spec refs a r
    rw [h] at this
    obtain ⟨n, -, rfl, ⟨-, p, hp, -⟩, -⟩ := this
    rw [hp]; simp
  have hd : isDigit c = false := by
    have := hc.2.2.2.2.2; simp only [isAsciiAlnum, Bool.or_eq_false_iff] at this; exact this.1.1
  have hh : isHexDigit c = false := by
    have := hc.2.2.2.2.2
    simp only [isAsciiAlnum, isHexDigit, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at this ⊢
    exact ⟨⟨this.1.1, by omega⟩, by omega⟩
  have hx : (c == 120 || c == 88) = false := by
    have := hc.2.2.2.2.2
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> exact absurd this (by decide)
  have h59 : (some c == some 59) = false := by simp [hc.2.2.1]
  have take : ∀ (p : Nat → Bool) (l : List Nat), p c = false → (l ++ c :: post).takeWhile p = l.takeWhile p := by
    intro p l hp
    induction l with
    | nil => simp [hp]
    | cons d l ih => simp only [List.cons_append, List.takeWhile_cons, ih]
  have semi : ∀ (p : Nat → Bool) (l : List Nat),
      (if ((l ++ c :: post).drop (l.takeWhile p).length).head? == some 59 then 1 else 0) =
        if (l.drop (l.takeWhile p).length).head? == some 59 then 1 else 0 := by
    intro p l
    rw [List.drop_append_of_le_length (List.takeWhile_sublist p).length_le]
    cases l.drop (l.takeWhile p).length with
    | nil => simp [hc.2.2.1]
    | cons d t => rfl
  have len : ∀ (p : Nat → Bool) (l : List Nat),
      (l.takeWhile p).length + (if (l.drop (l.takeWhile p).length).head? == some 59 then 1 else 0) ≤ l.length := by
    intro p l
    have h1 := (List.takeWhile_sublist p (l := l)).length_le
    split
    · rename_i h
      have : (l.drop (l.takeWhile p).length) ≠ [] := by intro h0; rw [h0] at h; simp at h
      have := List.length_pos_iff.mpr this
      rw [List.length_drop] at this; omega
    · omega
  have numeric : ∀ tl, numericRef (tl ++ c :: post) = numericRef tl ∧ ∀ code n, numericRef tl = some (code, n) → n ≤ tl.length + 1 := by
    intro tl
    cases tl with
    | nil => simp [numericRef, hx, hd]
    | cons x tl =>
      have hhead : ((tl ++ c :: post).head?.map isHexDigit).getD false = (tl.head?.map isHexDigit).getD false := by
        cases tl with
        | nil => simp [hh]
        | cons d tl => rfl
      constructor
      · simp only [List.cons_append, numericRef, hhead, take _ _ hh, semi]
        have h1 := take isDigit (x :: tl) hd
        have h2 := semi isDigit (x :: tl)
        simp only [List.cons_append] at h1 h2
        simp only [h1, h2]
      · intro code n h
        unfold numericRef at h
        simp only at h
        split at h
        · cases h
          have := len isHexDigit tl
          simp only [List.length_cons]; omega
        · split at h
          · cases h
            have := len isDigit (x :: tl)
            simp only [List.length_cons] at this ⊢; omega
          · cases h
  unfold reference
  cases r with
  | nil =>
    simp only [List.nil_append, List.head?_cons, Option.some.injEq, hc.2.1, ite_false, List.head?_nil, reduceCtorEq]
    exact ⟨by simpa using named [], named_len⟩
  | cons x r =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq, List.tail_cons]
    split
    · refine ⟨by rw [(numeric r).1], ?_⟩
      intro repl n h
      obtain ⟨⟨code, m⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      simpa using (numeric r).2 code m h1
    · exact ⟨by simpa using named (x :: r), named_len⟩

/-- **An ordinary code point of a text is copied, and separates what is decoded before and after it** (sec-decodecharacterreferences): so U+FEFF
    is character data like any other code point (source.bom.not-elsewhere). No name of the table contains it. -/
theorem decode_ordinary {refs : NamedRefs} {a : Bool} {c : Nat} (hc : Ordinary c) (ht : ∀ e ∈ refs, c ∉ e.1) (post : List Nat) :
    ∀ (n : Nat) (pre : List Nat), pre.length ≤ n →
      decodeCharRefs refs a (pre ++ c :: post) = decodeCharRefs refs a pre ++ c :: decodeCharRefs refs a post := by
  have copy : ∀ (d : Nat) (l : List Nat), d ≠ 38 → decodeCharRefs refs a (d :: l) = d :: decodeCharRefs refs a l := by
    intro d l h
    have := Pkg02Markup02.decode_append refs a [d] l (by simpa using Ne.symm h)
    simpa using this
  have nil : decodeCharRefs refs a [] = [] := by rw [decodeCharRefs.eq_def]
  intro n
  induction n with
  | zero =>
    intro pre h
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    rw [List.nil_append, copy c post hc.1, nil]; rfl
  | succ n ih =>
    intro pre h
    cases pre with
    | nil => rw [List.nil_append, copy c post hc.1, nil]; rfl
    | cons d r =>
      simp only [List.length_cons] at h
      rw [List.cons_append]
      by_cases hd : d = 38
      · subst hd
        obtain ⟨h1, h2⟩ := reference_cut (a := a) (r := r) (post := post) hc ht
        rw [decode_amp, decode_amp, h1]
        cases h3 : reference refs a r with
        | none => simp only; rw [ih r (by omega)]; rfl
        | some p =>
          obtain ⟨repl, len⟩ := p
          simp only
          split
          · rw [ih r (by omega)]; rfl
          · have := h2 repl len h3
            rw [List.drop_append_of_le_length this, ih _ (by rw [List.length_drop]; omega), List.append_assoc]
      · rw [copy d _ hd, copy d _ hd, ih r (by omega)]; rfl

/-! ## The text nodes of a component -/

variable {C : Ctx} {X : Ext} {comp : Component}

/-- The names of the table are ASCII alphanumerics and `;` (sec-decodecharacterreferences). -/
theorem names_ordinary {refs : NamedRefs} (h : Pkg02Markup02.tableOk refs = true) {c : Nat} (hc : Ordinary c) : ∀ e ∈ refs, c ∉ e.1 := by
  intro e he hm
  obtain ⟨body, -, h1, h2⟩ := Pkg02Markup02.name_form h he
  have hb : c ∉ body := fun h => by have := h1 _ h; rw [hc.2.2.2.2.2] at this; cases this
  rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact hb (h2 ▸ hm)
  · rw [h2] at hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm.elim hb hc.2.2.1

theorem cpsToString_append (a b : List Nat) : cpsToString (a ++ b) = cpsToString a ++ cpsToString b := by
  simp [cpsToString, String.ofList_append]

/-- **source.bom.not-elsewhere**, the character data: at every place `p` with U+FEFF in a text node, at any depth of the template, the data of the
    node has U+FEFF between the values of the source text before and after it. -/
theorem bom_in_text (h : construct C X = some comp) (ht : Pkg02Markup02.tableOk C.refs = true) {t : Text}
    (ho : Occurs comp .fragment (.text t)) {p : Nat} (h1 : t.span.start ≤ p) (h2 : p < t.span.stop) (hp : C.S[p]? = some 0xFEFF) :
    t.data = C.decoded false t.span.start p ++ "\uFEFF" ++ C.decoded false (p + 1) t.span.stop := by
  obtain ⟨-, h3⟩ := text_decoded h ho
  have hlt := (Array.getElem?_eq_some_iff.mp hp).1
  have hv := (Array.getElem?_eq_some_iff.mp hp).2
  have h4 : C.cps t.span.start t.span.stop = C.cps t.span.start p ++ 0xFEFF :: C.cps (p + 1) t.span.stop := by
    unfold Ctx.cps
    have e1 : C.S.extract t.span.start t.span.stop = C.S.extract t.span.start p ++ C.S.extract p t.span.stop := by
      rw [Array.extract_append_extract, Nat.min_eq_left h1, Nat.max_eq_right (Nat.le_of_lt h2)]
    have e2 : C.S.extract p t.span.stop = #[0xFEFF] ++ C.S.extract (p + 1) t.span.stop := by
      have : C.S.extract p (p + 1) = #[0xFEFF] := by
        rw [Array.extract_succ_right (by omega) hlt, Array.extract_empty_of_stop_le_start (by omega), hv]; rfl
      rw [← this, Array.extract_append_extract, Nat.min_eq_left (Nat.le_succ p), Nat.max_eq_right h2]
    rw [e1, e2]; simp
  rw [h3, h4, decode_ordinary bom_ordinary (names_ordinary ht bom_ordinary) _ _ _ (Nat.le_refl _), cpsToString_append]
  rw [show (0xFEFF :: decodeCharRefs C.refs false (C.cps (p + 1) t.span.stop)) = [0xFEFF] ++ decodeCharRefs C.refs false (C.cps (p + 1) t.span.stop) from rfl,
    cpsToString_append, ← String.append_assoc]
  rfl

/-- **source.bom.not-elsewhere**: wherever a node is read, a U+FEFF begins a text node, which extends to the next `<` or `{` or the end; the grammar
    does not skip it as white space, for all answers of the external nonterminals. -/
theorem bom_begins_text {S : Array Nat} {p : Nat} (hp : S[p]? = some 0xFEFF) (Γ : Env) :
    ∃ j, TextPlace S p j ∧ Match grammar S X (.ref NT.Node) p Γ (some (j, Γ)) := by
  have key : ∀ n k, p < k → S.size - k ≤ n → (∀ m, p ≤ m → m < k → ∃ c, S[m]? = some c ∧ c ≠ 60 ∧ c ≠ 123) → ∃ j, TextPlace S p j := by
    intro n
    induction n with
    | zero =>
      intro k hk hs h
      exact ⟨k, hk, h, fun c hc => by have := (Array.getElem?_eq_some_iff.mp hc).1; omega⟩
    | succ n ih =>
      intro k hk hs h
      cases hc : S[k]? with
      | none => exact ⟨k, hk, h, fun c h' => by rw [hc] at h'; cases h'⟩
      | some c =>
        by_cases hd : c = 60 ∨ c = 123
        · exact ⟨k, hk, h, fun c' h' => by rw [hc] at h'; cases h'; exact hd⟩
        · refine ih (k + 1) (by omega) (by omega) fun m h1 h2 => ?_
          rcases Nat.lt_or_ge m k with h3 | h3
          · exact h m h1 h3
          · obtain rfl : m = k := by omega
            exact ⟨c, hc, by omega, by omega⟩
  obtain ⟨j, hj⟩ := key _ (p + 1) (by omega) (Nat.le_refl _) fun m h1 h2 => by
    obtain rfl : m = p := by omega
    exact ⟨_, hp, by decide, by decide⟩
  exact ⟨j, hj, text_accepted hj Γ⟩

theorem items_cover {a b : Nat} {ts : Forest} (h : Items a b ts) : ∀ p, a ≤ p → p < b → ∃ t ∈ ts, t.start ≤ p ∧ p < t.stop ∧
    ∃ n us, n ∈ Pkg02Markup03.itemLabels ∧ t = .node n t.start t.stop us := by
  induction h with
  | nil => intro p h1 h2; omega
  | @cons n a k b us ts hn _ ih =>
    intro p h1 h2
    rcases Nat.lt_or_ge p k with h3 | h3
    · exact ⟨_, List.mem_cons_self .., h1, h3, n, us, hn, rfl⟩
    · obtain ⟨t, ht, h4⟩ := ih p h3 h2
      exact ⟨t, List.mem_cons_of_mem _ ht, h4⟩

/-- **source.bom.not-elsewhere**: at the top level of a component no U+FEFF is lost. Every position of [[Source]] is in a text node of the
    template or in an item that begins with `<` or `{`: an element, a comment, a tag, a block, a script or a style. -/
theorem bom_top (h : construct C X = some comp) {p : Nat} (hp : p < C.S.size) :
    ∃ a k, a ≤ p ∧ p < k ∧ ((∃ t, Node.text t ∈ comp.fragment ∧ t.span = ⟨a, k⟩) ∨ C.S[a]? = some 60 ∨ C.S[a]? = some 123) := by
  obtain ⟨root, cs, H⟩ := construct_source h
  obtain ⟨t, ht, h1, h2, n, us, hn, he⟩ := items_cover H.items p (Nat.zero_le _) hp
  refine ⟨t.start, t.stop, h1, h2, ?_⟩
  have hg := (H.good t (H.part t ht)).1
  rw [he] at hg
  simp only [Pkg02Markup03.itemLabels, List.mem_cons, List.not_mem_nil, or_false] at hn
  have start : ∀ {r : Expr} {a j : Nat} {us : Forest} {c : Nat} {w : List Nat} {e : Expr}, r = .seq (.lit (c :: w) false) e →
      (∃ Γ Γ', MatchT grammar C.S X r a Γ (some (j, Γ', us))) → C.S[a]? = some c := by
    rintro r a j us c w e rfl ⟨Γ, Γ', hm⟩
    obtain ⟨_, _, _, _, h1, -, -⟩ := inv_seq_some hm
    exact (Pkg09ControlFlow01.litAt_cons.mp (lit_some h1).1).1
  rcases hn with rfl | rfl | rfl
  · cases hg with
    | node hm _ =>
      obtain ⟨b, Γ, Γ', hb, hm⟩ := hm
      rw [show grammar.rules[NT.ScriptElement]? = some rule9 from Pkg09ControlFlow01.r9] at hb; cases hb
      exact .inr (.inl (start rfl ⟨_, _, hm⟩))
  · cases hg with
    | node hm _ =>
      obtain ⟨b, Γ, Γ', hb, hm⟩ := hm
      rw [show grammar.rules[NT.StyleElement]? = some rule13 from Pkg09ControlFlow01.r13] at hb; cases hb
      exact .inr (.inl (start rfl ⟨_, _, hm⟩))
  · have hl : t.label = .nt NT.Node := by rw [he]; rfl
    have hcase := item_case H ht hl
    generalize hnode : nodeD C t = nd at hcase
    cases hcase with
    | text hm =>
      have h3 : nodeD C t ∈ comp.fragment := by
        rw [H.fragment, List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by rw [hl]; rfl⟩, rfl⟩, by rw [hnode]; rfl⟩
      rw [hnode] at h3
      exact .inl ⟨_, h3, rfl⟩
    | comment hm => exact .inr (.inl (Pkg09ControlFlow01.litAt_cons.mp (comment_start hm)).1)
    | expressionTag hm => exact .inr (.inr (expression_start hm))
    | regular _ _ h => exact .inr (.inl h.tag.lt)
    | other _ _ h => exact .inr (.inl h.lt)
    | tag _ _ h => exact .inr (.inr h)
    | block _ h => exact .inr (.inr h)

/-- **source.bom.not-elsewhere**: a second U+FEFF at the start of a component is the first code point of its first text node. -/
theorem bom_second (h : construct C X = some comp) (ht : Pkg02Markup02.tableOk C.refs = true) (hp : C.S[0]? = some 0xFEFF) :
    ∃ t, Node.text t ∈ comp.fragment ∧ t.span.start = 0 ∧ t.data = "\uFEFF" ++ C.decoded false 1 t.span.stop := by
  obtain ⟨a, k, h1, h2, h3⟩ := bom_top h (Array.getElem?_eq_some_iff.mp hp).1
  obtain rfl : a = 0 := by omega
  rcases h3 with ⟨t, h3, h4⟩ | h3 | h3
  · refine ⟨t, h3, by rw [h4], ?_⟩
    have := bom_in_text h ht (.template h3) (p := 0) (by rw [h4]; exact Nat.zero_le _) (by rw [h4]; exact h2) hp
    rw [this, h4]
    have e : C.decoded false 0 0 = "" := by
      unfold Ctx.decoded Ctx.cps
      rw [Array.extract_empty_of_stop_le_start (by omega), decodeCharRefs.eq_def]; rfl
    simp only [e, String.empty_append]
  · rw [hp] at h3; cases h3
  · rw [hp] at h3; cases h3

/-! ## Inside elements and blocks -/

theorem tiles_cover {a b : Nat} {l : List Node} (h : Tiles a b l) : ∀ p, a ≤ p → p < b →
    ∃ n ∈ l, (nodeSpan n).start ≤ p ∧ p < (nodeSpan n).stop := by
  induction h with
  | nil => intro p h1 h2; omega
  | @cons a k b n l hn _ ih =>
    intro p h1 h2
    rcases Nat.lt_or_ge p k with h3 | h3
    · exact ⟨n, List.mem_cons_self .., by rw [hn]; exact h1, by rw [hn]; exact h3⟩
    · obtain ⟨n, h4, h5⟩ := ih p h3 h2
      exact ⟨n, List.mem_cons_of_mem _ h4, h5⟩

/-- A list of nodes that follow each other keeps every U+FEFF: it is in the data of a text of the list, or in a node of the list that begins
    with `<` or `{` (source.bom.not-elsewhere). -/
theorem bom_in_list (h : construct C X = some comp) (ht : Pkg02Markup02.tableOk C.refs = true) {a b : Nat} {l : List Node} (hl : Tiles a b l)
    (ho : ∀ n ∈ l, Occurs comp .fragment n) {p : Nat} (h1 : a ≤ p) (h2 : p < b) (hp : C.S[p]? = some 0xFEFF) :
    ∃ n ∈ l, (nodeSpan n).start ≤ p ∧ p < (nodeSpan n).stop ∧
      ((∃ t, n = .text t ∧ t.data = C.decoded false t.span.start p ++ "\uFEFF" ++ C.decoded false (p + 1) t.span.stop) ∨
        C.S[(nodeSpan n).start]? = some 60 ∨ C.S[(nodeSpan n).start]? = some 123) := by
  obtain ⟨n, h3, h4, h5⟩ := tiles_cover hl p h1 h2
  refine ⟨n, h3, h4, h5, ?_⟩
  obtain ⟨root, cs, H⟩ := construct_source h
  obtain ⟨i, j, hc⟩ := Pkg02Markup03.fragment_case H (ho n h3) rfl
  have hs := Pkg02Markup03.case_span hc
  cases hc with
  | text => exact .inl ⟨_, rfl, bom_in_text h ht (ho _ h3) h4 h5 hp⟩
  | comment hm => exact .inr (.inl (Pkg09ControlFlow01.litAt_cons.mp (comment_start hm)).1)
  | expressionTag hm => exact .inr (.inr (expression_start hm))
  | regular _ _ h => rw [hs]; exact .inr (.inl h.tag.lt)
  | other _ _ h => rw [hs]; exact .inr (.inl h.lt)
  | tag _ _ h => rw [hs]; exact .inr (.inr h)
  | block _ h => rw [hs]; exact .inr (.inr h)

/-- **source.bom.not-elsewhere**, inside the nodes: the nodes of every fragment inside an element or a block, at any depth, follow each other without
    a gap up to the `<` or `{` that ends the fragment, so no U+FEFF between them or after the last one is lost. (For the first node of an element
    see `bom_element`.) -/
theorem bom_inside (h : construct C X = some comp) (ht : Pkg02Markup02.tableOk C.refs = true) {md : Mode} {n : Node} (ho : Occurs comp md n)
    (hm : Pkg02Markup02.modeIn n = .fragment) {l : List Node} (hl : l ∈ Pkg02Markup02.fragmentsOf n) :
    l = [] ∨ ∃ a b, Tiles a b l ∧ (C.S[b]? = some 60 ∨ C.S[b]? = some 123) ∧
      ∀ p, a ≤ p → p < b → C.S[p]? = some 0xFEFF → ∃ x ∈ l, (nodeSpan x).start ≤ p ∧ p < (nodeSpan x).stop ∧
        ((∃ t, x = .text t ∧ t.data = C.decoded false t.span.start p ++ "\uFEFF" ++ C.decoded false (p + 1) t.span.stop) ∨
          C.S[(nodeSpan x).start]? = some 60 ∨ C.S[(nodeSpan x).start]? = some 123) := by
  have hin : ∀ x ∈ l, Occurs comp .fragment x := fun x hx => hm ▸ Occurs.inside ho hl hx
  obtain ⟨root, cs, H⟩ := construct_source h
  have fin : ∀ {w a b}, Pkg02Markup03.Listed C X root w a b l → (C.S[b]? = some 60 ∨ C.S[b]? = some 123) →
      ∃ a b, Tiles a b l ∧ (C.S[b]? = some 60 ∨ C.S[b]? = some 123) := by
    rintro w a b ⟨ts, h1, h2, rfl⟩ hb
    exact ⟨a, b, Pkg02Markup03.kids_tiles H.good H.ok h1 h2, hb⟩
  suffices hs : l = [] ∨ ∃ a b, Tiles a b l ∧ (C.S[b]? = some 60 ∨ C.S[b]? = some 123) by
    rcases hs with hs | ⟨a, b, h1, h2⟩
    · exact .inl hs
    · exact .inr ⟨a, b, h1, h2, fun p h3 h4 h5 => bom_in_list h ht h1 hin h3 h4 h5⟩
  rcases Pkg02Markup03.occurs_sourced H ho with ⟨i, j, hc⟩ | ⟨h1, -⟩
  · cases hc with
    | text => cases hl
    | comment => cases hl
    | expressionTag => cases hl
    | tag _ h => rw [h] at hl; cases hl
    | block _ _ _ _ _ _ h =>
      obtain ⟨a, b, h, hb⟩ := h l hl
      exact .inr (fin h (.inr hb))
    | other _ _ _ h =>
      cases List.mem_singleton.mp hl
      rcases h with h | ⟨a, t, w, g, h, he, -⟩
      · exact .inl h
      · exact .inr (fin h (.inl he.lt))
    | @regular e w m hr _ h3 hc =>
      cases List.mem_singleton.mp hl
      cases hc with
      | self _ _ _ h => exact .inl h
      | void _ _ _ h => exact .inl h
      | raw a =>
        exfalso
        rw [← Pkg02Markup03.isRaw_name, ← h3.name] at a
        have : Pkg02Markup02.isRawText e = true := by simp only [Pkg02Markup02.isRawText, hr, a]; rfl
        simp only [Pkg02Markup02.modeIn, this, ite_true] at hm; cases hm
      | area a =>
        exfalso
        have hname : e.name = "textarea" := by rw [h3.name, a]; decide +kernel
        have h4 : Pkg02Markup02.isRawText e = false := by simp [Pkg02Markup02.isRawText, hname]
        have h5 : Pkg02Markup02.isTextarea e = true := by simp only [Pkg02Markup02.isTextarea, hr, hname]; rfl
        simp only [Pkg02Markup02.modeIn, h4, h5, ite_true, Bool.false_eq_true, ite_false] at hm
        split at hm <;> cases hm
      | content _ _ h hend =>
        refine .inr (fin h (.inl ?_))
        generalize e.ending = en at hend
        cases hend with
        | endTag h => exact h.lt
        | otherEndTag h => exact h
        | startTag h => exact h.lt
  · rw [h1] at hl; cases hl

/-- **source.bom.not-elsewhere**, inside an element: from the `>` of the start tag, at `m`, to the end of the content, at `t`, every U+FEFF is in the data of
    a text that is a child, or in a child that begins with `<` or `{`; also when it follows the start tag or precedes the end tag. (The content of `script`,
    `style` and `textarea` elements is raw text.) -/
theorem bom_element (h : construct C X = some comp) (ht : Pkg02Markup02.tableOk C.refs = true) {md : Mode} {e : Element}
    (ho : Occurs comp md (.element e)) (hr : e.form = .regular) (hc : e.ending ≠ .selfClosing ∧ e.ending ≠ .void)
    (hn : e.name ≠ "script" ∧ e.name ≠ "style" ∧ e.name ≠ "textarea") :
    ∃ w m t, Pkg02Markup03.StartAt C X e e.span.start w m ∧ C.S[m]? = some 62 ∧ Pkg02Markup03.EndAt C.S w t e.span.stop e.ending ∧
      ∀ p, m < p → p < t → C.S[p]? = some 0xFEFF → ∃ x ∈ e.children, (nodeSpan x).start ≤ p ∧ p < (nodeSpan x).stop ∧
        ((∃ t, x = .text t ∧ t.data = C.decoded false t.span.start p ++ "\uFEFF" ++ C.decoded false (p + 1) t.span.stop) ∨
          C.S[(nodeSpan x).start]? = some 60 ∨ C.S[(nodeSpan x).start]? = some 123) := by
  obtain ⟨w, m, h1, h2⟩ := Pkg02Markup03.regular_element h ho hr
  have hname := h1.name
  cases h2 with
  | self _ _ _ f => exact absurd f hc.1
  | void _ _ _ f => exact absurd f hc.2
  | raw a =>
    rw [← Pkg02Markup03.isRaw_name, ← hname] at a
    simp only [Bool.or_eq_true, beq_iff_eq] at a
    rcases a with a | a
    · exact absurd a hn.1
    · exact absurd a hn.2.1
  | area a => rw [a] at hname; exact absurd hname hn.2.2
  | @content t _ a2 a b =>
    have hm : Pkg02Markup02.modeIn (.element e) = .fragment := by
      have h4 : Pkg02Markup02.isRawText e = false := by simp [Pkg02Markup02.isRawText, hn.1, hn.2.1]
      have h5 : Pkg02Markup02.isTextarea e = false := by simp [Pkg02Markup02.isTextarea, hn.2.2]
      simp [Pkg02Markup02.modeIn, h4, h5]
    exact ⟨w, m, t, h1, a2, b, fun p h3 h4 h5 =>
      bom_in_list h ht a (fun x hx => hm ▸ Occurs.inside ho (List.mem_singleton.mpr rfl) hx) h3 h4 h5⟩

set_option maxRecDepth 4000 in
/-- **source.bom.not-elsewhere**, on the front end: let U+FEFF be at the index `i` of the source text, not the first code point, and let a code point that is
    not white space follow. Then it is in [[Source]], at the position `i`, or `i - 1` when a leading U+FEFF was removed. In the abstract syntax that position
    is in a top-level text or in an item that begins with `<` or `{`, and in the data of every text node that contains the position, at any depth, there is
    U+FEFF between the values of the text before and after it. -/
theorem bom_not_elsewhere {A : Array Nat → Parsers} {refs : NamedRefs} {input : List Nat} (h : (front A refs input).component = some comp)
    (ht : Pkg02Markup02.tableOk refs = true) {i j d : Nat} (hi : 1 ≤ i) (hc : input[i]? = some 0xFEFF) (hij : i ≤ j) (hj : input[j]? = some d)
    (hd : isWs d = false) :
    let S := (front A refs input).source
    let C : Ctx := { S, ts := (front A refs input).ts, refs, topLevel := (A S).topLevel }
    let p := i - (if input.head? = some 0xFEFF then 1 else 0)
    S[p]? = some 0xFEFF ∧
    (∃ a k, a ≤ p ∧ p < k ∧ ((∃ t, Node.text t ∈ comp.fragment ∧ t.span = ⟨a, k⟩) ∨ S[a]? = some 60 ∨ S[a]? = some 123)) ∧
    ∀ t, Occurs comp .fragment (.text t) → t.span.start ≤ p → p < t.span.stop →
      t.data = C.decoded false t.span.start p ++ "\uFEFF" ++ C.decoded false (p + 1) t.span.stop := by
  intro S C p
  have hp : C.S[p]? = some 0xFEFF := by
    have := (bom_kept_iff input i _ hi hc).mpr ⟨j, d, hij, hj, hd⟩
    simpa [C, S, front, parseText] using this
  have h : construct C ((A S).ext (front A refs input).ts) = some comp := h
  exact ⟨hp, bom_top h (Array.getElem?_eq_some_iff.mp hp).1, fun t ho h1 h2 => bom_in_text h ht ho h1 h2 hp⟩

end SvelteSyntax.Pkg01SourceText08
