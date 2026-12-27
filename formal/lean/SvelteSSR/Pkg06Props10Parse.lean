/-
  Annex D.7 (SvelteSSR), package 06-props-10: the server output contains the identifiers of the instances
  (props.id.server-unique, sec-hydration-markers): the HTML text of a render, read by the HTML parser of
  the model (sec-annex-d-ssr-parse), gives back every identifier at the place of its instance.

  `RoundTrip.lean` admits only comments without `-`, `<` and `>`; an `idPrefix` can have them, so this file
  reads comments with any data that does not end the comment.
-/
import SvelteSSR.Pkg06Props10Ids

namespace SvelteSSR.Pkg06Props10

open SvelteReactivity.StateExt (hasDD effPrefix sid renderStart)

/-! ## Comments with an identifier -/

/-- The tokenizer reads the comment with the data `d` as one comment with this data, and the text of the
    comment has no U+000D. -/
def CmtOK (d : Str) : Prop :=
  steps .data (['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']) = (.data, [.comment d]) ∧ '\r' ∉ d

theorem cmtOK_of {d : Str} (h : commentOK d = true) : CmtOK d :=
  ⟨steps_comment d h, fun hm => (commentCharOK_facts _ (List.all_eq_true.mp h _ hm)).2.2.2.2 rfl⟩

/-- The tokenizer is in a comment and has read the data `a`; the last code point may be a `-` that it keeps
    pending. -/
inductive InCmt : SvelteSSR.St → Str → Prop
  | plain (a : Str) : InCmt (.comment a) a
  | dash (a : Str) : InCmt (.commentEndDash a) (a ++ ['-'])

/-- Data without `--` keeps the tokenizer in the comment. -/
theorem steps_noDD : ∀ (d : Str) (s : SvelteSSR.St) (a : Str), InCmt s a → hasDD d = false → '\x00' ∉ d →
    ((∃ b, s = .commentEndDash b) → d.head? ≠ some '-') → ∃ s', steps s d = (s', []) ∧ InCmt s' (a ++ d)
  | [], s, a, h, _, _, _ => ⟨s, rfl, by simpa using h⟩
  | c :: d, s, a, h, hd, h0, hh => by
    have hc : c ≠ '\x00' := fun e => h0 (e ▸ List.mem_cons_self)
    have h0' : '\x00' ∉ d := fun hm => h0 (List.mem_cons_of_mem _ hm)
    have hd' : hasDD d = false ∧ (c = '-' → d.head? ≠ some '-') := by
      by_cases e : c = '-'
      · subst e
        cases d with
        | nil => exact ⟨rfl, fun _ => by simp⟩
        | cons x d =>
          by_cases e : x = '-'
          · subst e; simp [hasDD] at hd
          · refine ⟨?_, fun _ => by simpa using e⟩
            unfold hasDD at hd
            split at hd
            · cases hd
            · rename_i heq; cases heq; exact hd
            · rename_i heq; cases heq
      · refine ⟨?_, fun h => absurd h e⟩
        unfold hasDD at hd
        split at hd
        · rename_i heq; cases heq; exact absurd rfl e
        · rename_i heq; cases heq; exact hd
        · rename_i heq; cases heq
    have key : ∃ s1, step s c = (s1, []) ∧ InCmt s1 (a ++ [c]) ∧ ((∃ b, s1 = .commentEndDash b) → c = '-') := by
      cases h with
      | plain =>
        by_cases e : c = '-'
        · subst e; exact ⟨.commentEndDash a, rfl, .dash a, fun _ => rfl⟩
        · exact ⟨.comment (a ++ [c]), by simp [step, stepComment, e, hc], .plain _, by rintro ⟨b, h⟩; cases h⟩
      | dash b =>
        have e : c ≠ '-' := by simpa using hh ⟨b, rfl⟩
        exact ⟨.comment (b ++ ['-'] ++ [c]), by simp [step, stepCommentEndDash, stepComment, e, hc], .plain _, by rintro ⟨b, h⟩; cases h⟩
    obtain ⟨s1, k1, k2, k3⟩ := key
    obtain ⟨s2, k4, k5⟩ := steps_noDD d s1 (a ++ [c]) k2 hd'.1 h0' fun h => hd'.2 (k3 h)
    exact ⟨s2, by simpa using steps_cons_of k1 k4, by simpa using k5⟩

/-- An `idPrefix` that a render accepts, without U+0000 and U+000D, which the HTML parser replaces wherever
    they are in the input: no text of a document can give them back. -/
def PreOK (pre : Option Str) : Prop := ∀ p, pre = some p → hasDD p = false ∧ '\x00' ∉ p ∧ '\r' ∉ p

theorem digits_ok (n : Nat) : commentOK (decimal.rep n) = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  have h : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  unfold commentCharOK
  have : c ≠ '-' ∧ c ≠ '>' ∧ c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)
  simp [this]

/-- After `s` and the digits of the number, the comment ends at its own `-->`. -/
theorem steps_tail (s : SvelteSSR.St) (a : Str) (n : Nat) (h : ∃ a', step s 's' = (.comment a', []) ∧ a' = a ++ ['s']) :
    steps s ('s' :: decimal.rep n ++ ['-', '-', '>']) = (.data, [.comment (a ++ 's' :: decimal.rep n)]) := by
  obtain ⟨a', h, rfl⟩ := h
  have tail : ∀ acc, steps (.comment acc) ['-', '-', '>'] = (.data, [.comment acc]) := fun _ => rfl
  have := steps_cons_of h (steps_append_of (steps_comment_data _ (a ++ ['s']) (digits_ok n)) (tail _))
  simpa using this

/-- The marker with the identifier of an instance is one comment, whatever the accepted `idPrefix` is: also
    with `<`, `>`, a `-` at its end, or `-->`-like text that the check for `--` leaves possible. -/
theorem mark_ok {pre : Option Str} (h : PreOK pre) (n : Nat) : CmtOK ('$' :: uidOf pre n) := by
  have hs : ∀ q : Str, effPrefix pre = q → uidOf pre n = q ++ ('s' :: decimal.rep n) := by
    rintro q rfl; simp [uidOf, sid]
  have hcr : '\r' ∉ 's' :: decimal.rep n := by
    intro hm
    rcases List.mem_cons.mp hm with hm | hm
    · revert hm; decide
    · exact (commentCharOK_facts _ (List.all_eq_true.mp (digits_ok n) _ hm)).2.2.2.2 rfl
  have s0 : steps .data ['<', '!', '-', '-'] = (.commentStart [], []) := rfl
  have s1 : step (.commentStart []) '$' = (.comment ['$'], []) := by decide
  by_cases hp : effPrefix pre = []
  · rw [hs _ hp, List.nil_append]
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc]
      refine steps_append_of s0 (?_ : _ = (_, [] ++ [Token.comment ('$' :: ('s' :: decimal.rep n))]))
      exact steps_cons_of s1 (steps_tail _ ['$'] n ⟨_, by decide, rfl⟩)
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · revert hm; decide
      · exact hcr hm
  · obtain ⟨p, rfl⟩ : ∃ p, pre = some p := by cases pre with | none => exact absurd rfl hp | some p => exact ⟨p, rfl⟩
    have hq : effPrefix (some p) = p ++ ['-'] := by
      unfold effPrefix at hp ⊢; dsimp only at hp ⊢
      split at hp
      · exact absurd rfl hp
      · rename_i e; rw [ite_eq_right e]
    obtain ⟨h1, h2, h3⟩ := h p rfl
    rw [hs _ hq]
    refine ⟨?_, ?_⟩
    · obtain ⟨s2, k1, k2⟩ := steps_noDD p (.comment ['$']) ['$'] (.plain _) h1 h2 (by rintro ⟨b, h⟩; cases h)
      have k3 : ∃ s3, step s2 '-' = (s3, []) ∧ ∃ a', step s3 's' = (.comment a', []) ∧ a' = (['$'] ++ p ++ ['-']) ++ ['s'] := by
        generalize ['$'] ++ p = d at k2
        cases k2 with
        | plain => exact ⟨.commentEndDash d, rfl, _, rfl, rfl⟩
        | dash b => exact ⟨.commentEnd b, rfl, _, rfl, by simp⟩
      obtain ⟨s3, k4, k5⟩ := k3
      have k6 := steps_tail s3 (['$'] ++ p ++ ['-']) n k5
      have := steps_append_of s0 (steps_cons_of s1 (steps_append_of k1 (steps_cons_of k4 k6)))
      simpa using this
    · intro hm
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
      rcases hm with hm | (hm | hm) | hm
      · revert hm; decide
      · exact h3 hm
      · revert hm; decide
      · exact hcr (List.mem_cons.mpr hm)

/-! ## The round trip of the output -/

mutual
/-- The nodes of the output of a render: HTML elements with a safe name, without attributes, that are
    neither void nor raw text elements, texts, and comments that the tokenizer reads. -/
def good : DNode Unit → Prop
  | .text d => d ≠ [] ∧ noNul d = true
  | .comment d => CmtOK d
  | .element ns n as ls cs => ns = .html ∧ as = [] ∧ ls = [] ∧ safeName n = true ∧ isVoid n = false ∧ isRaw n = false ∧ goodL cs
  | .raw _ => False
/-- A list of them, without two adjacent texts. -/
def goodL : List (DNode Unit) → Prop
  | [] => True
  | t :: ts => good t ∧ goodL ts ∧ ¬(t.isText = true ∧ headIsText ts = true)
end

theorem nil_attrsOK : attrsOK ([] : List (Str × Str)) = true := rfl

mutual
theorem good_steps : ∀ (t : DNode Unit), good t → steps .data (serNode t) = (.data, toksNode t) ∧ '\r' ∉ serNode t
  | .text d, _ => by simp only [serNode, toksNode]; exact ⟨steps_data_escText d, cr_not_mem_escText d⟩
  | .comment d, h => by
    simp only [good] at h
    simp only [serNode, toksNode]
    refine ⟨h.1, fun hm => ?_⟩
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · revert hm; decide
    · exact h.2 hm
    · revert hm; decide
  | .raw _, h => by simp only [good] at h
  | .element ns n as ls cs, h => by
    simp only [good] at h
    obtain ⟨rfl, rfl, rfl, hs, hv, hr, hc⟩ := h
    obtain ⟨hnU, hH, -⟩ := elemOK_facts (c := .html) (ns := .html) (n := n) hs
    obtain ⟨c1, c2⟩ := goodL_steps cs hc
    have st := steps_startTag n [] hnU nil_attrsOK
    have hv' : voidIn .html n = false := hv
    have hr' : rawIn .html n = false := hr
    have hr2 : isRaw (lowerS n) = false := by rw [(hH rfl).2]; exact hr
    simp only [serNode, toksNode, hv', hr', Bool.false_eq_true, ↓reduceIte]
    simp only [hr2, Bool.false_eq_true, ↓reduceIte] at st
    constructor
    · rw [List.append_assoc (preLF .html n cs ++ serList cs) ('<' :: '/' :: n) ['>']]
      rw [steps_append_of st (steps_append_of (steps_append_of (steps_preLF .html n cs) c1) (steps_endTag n hnU))]
      simp
    · intro hm
      have h1 := cr_not_mem_name n hnU
      have h2 := cr_not_mem_preLF .html n cs
      have h3 := cr_not_mem_serAttrs [] nil_attrsOK
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hm
      simp_all
theorem goodL_steps : ∀ (ts : List (DNode Unit)), goodL ts → steps .data (serList ts) = (.data, toksList ts) ∧ '\r' ∉ serList ts
  | [], _ => ⟨rfl, by simp [serList]⟩
  | t :: ts, h => by
    simp only [goodL] at h
    obtain ⟨a1, a2⟩ := good_steps t h.1
    obtain ⟨b1, b2⟩ := goodL_steps ts h.2.1
    simp only [serList, toksList, List.mem_append, not_or]
    exact ⟨steps_append_of a1 b1, a2, b2⟩
end

/-- The first token of the content and end tag of an element that does not start with a line feed. -/
theorem good_head (cs : List (DNode Unit)) (m : Str) (h : goodL cs) (hl : startsWithLF cs = false) :
    ∃ t rest, toksList cs ++ [Token.endTag m] = t :: rest ∧ t ≠ .char '\n' := by
  match cs, h, hl with
  | [], _, _ => exact ⟨_, _, rfl, by simp⟩
  | .text [] :: _, h, _ => simp [goodL, good] at h
  | .text (c :: d) :: cs', _, hl =>
    refine ⟨.char c, _, rfl, ?_⟩
    intro e
    simp at e
    subst e
    simp [startsWithLF] at hl
  | .comment d :: cs', _, _ => exact ⟨.comment d, _, rfl, by simp⟩
  | .element ns n as ls ks :: cs', _, _ => exact ⟨.startTag (lowerS n) as false, _, rfl, by simp⟩
  | .raw _ :: _, h, _ => simp [goodL, good] at h

mutual
theorem good_feed : ∀ (t : DNode Unit) (n : Str) (as : List (Str × Str)) (ks : List (DNode Unit)) (os : List (Frame Unit)), good t →
    (t.isText = true → headIsText ks = false) →
    feed ⟨⟨.html, n, as, ks⟩ :: os, false⟩ (toksNode t) = ⟨⟨.html, n, as, t :: ks⟩ :: os, false⟩
  | .text d, n, as, ks, os, h, hk => by
    simp only [good] at h
    simp only [toksNode]
    exact feed_chars .html n as os ks d (by simpa using h.1) h.2 (hk rfl)
  | .comment d, n, as, ks, os, _, _ => rfl
  | .raw _, _, _, _, _, h, _ => by simp only [good] at h
  | .element ens m bs ls cs, n, as, ks, os, h, _ => by
    simp only [good] at h
    obtain ⟨rfl, rfl, rfl, hs, hv, hr, hc⟩ := h
    obtain ⟨-, hH, -⟩ := elemOK_facts (c := .html) (ns := .html) (n := m) hs
    have hm : SvelteRender.Ns.html = .html → lowerS m = m := fun e => (hH e).2
    have hv' : voidIn .html m = false := hv
    have hr' : rawIn .html m = false := hr
    simp only [toksNode]
    rw [feed_cons, feed_start .html n as ks os .html m [] hs]
    simp only [hv', hr', Bool.false_eq_true, ↓reduceIte]
    unfold preLF
    by_cases hp : m = preName ∧ startsWithLF cs = true
    · obtain ⟨rfl, hl⟩ := hp
      simp only [hl, and_self, ↓reduceIte]
      have hm' : preSkip .html preName = true := rfl
      rw [hm', List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, feed_cons]
      have : feed1 (⟨⟨.html, preName, [], []⟩ :: ⟨.html, n, as, ks⟩ :: os, true⟩ : BSt Unit) (.char '\n') =
          ⟨⟨.html, preName, [], []⟩ :: ⟨.html, n, as, ks⟩ :: os, false⟩ := by simp [feed1, htmlMode]
      rw [this, feed_append, goodL_feed cs preName [] [] _ hc (fun _ => rfl)]
      simp [feed_cons, feed_nil, feed_endTag _ _ _ _ _ _ _ _ _ hm]
    · simp only [true_and, hp, ↓reduceIte, List.map_nil, List.nil_append]
      have key : feed (⟨⟨.html, m, [], []⟩ :: ⟨.html, n, as, ks⟩ :: os, preSkip .html m⟩ : BSt Unit)
          (toksList cs ++ [Token.endTag (lowerS m)]) =
          feed ⟨⟨.html, m, [], []⟩ :: ⟨.html, n, as, ks⟩ :: os, false⟩ (toksList cs ++ [Token.endTag (lowerS m)]) := by
        cases e : preSkip .html m
        · rfl
        · have hpm : m = preName := by simpa [preSkip] using e
          have hl : startsWithLF cs = false := by
            cases e2 : startsWithLF cs
            · rfl
            · exact absurd ⟨hpm, e2⟩ hp
          obtain ⟨tk, rest, he', hne⟩ := good_head cs (lowerS m) hc hl
          rw [he', feed_cons, feed_cons, feed1_skip _ _ hne]
      rw [key, feed_append, goodL_feed cs m [] [] _ hc (fun _ => rfl)]
      simp [feed_cons, feed_nil, feed_endTag _ _ _ _ _ _ _ _ _ hm]
theorem goodL_feed : ∀ (ts : List (DNode Unit)) (n : Str) (as : List (Str × Str)) (ks : List (DNode Unit)) (os : List (Frame Unit)), goodL ts →
    (headIsText ts = true → headIsText ks = false) →
    feed ⟨⟨.html, n, as, ks⟩ :: os, false⟩ (toksList ts) = ⟨⟨.html, n, as, ts.reverse ++ ks⟩ :: os, false⟩
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, n, as, ks, os, h, hk => by
    simp only [goodL] at h
    simp only [toksList]
    rw [feed_append, good_feed t n as ks os h.1 hk, goodL_feed ts n as (t :: ks) os h.2.1 (fun ht => by
      simp only [headIsText]
      cases e : t.isText
      · rfl
      · exact absurd ⟨e, ht⟩ h.2.2)]
    simp
end

/-- The parser gives back the nodes of the output. -/
theorem good_parse (ns : List (DNode Unit)) (h : goodL ns) : parseHtml (serList ns) = ns := by
  obtain ⟨h1, h2⟩ := goodL_steps ns h
  unfold parseHtml run
  rw [normNL_id _ h2, h1]
  simp only [eof, List.append_nil]
  rw [goodL_feed ns [] [] [] [] h (fun _ => rfl)]
  simp [closeAll]

/-! ## The output of a render -/

mutual
/-- An output with elements that the parser of the model admits (sec-annex-d-ssr-parse: a safe name, no void
    or raw text element), and texts without U+0000, which the parser drops. -/
def OT.wf : OT → Bool
  | .text s => noNul s
  | .el tag kids => safeName tag && !isVoid tag && !isRaw tag && wfOTs kids
  | .blk _ kids => wfOTs kids
  | .inst _ kids => wfOTs kids
/-- `OT.wf` of each node. -/
def wfOTs : List OT → Bool
  | [] => true
  | t :: ts => t.wf && wfOTs ts
end

theorem cons_good {t : DNode Unit} {ts : List (DNode Unit)} (h1 : good t) (h2 : goodL ts) (h3 : t.isText = false) : goodL (t :: ts) := by
  simp only [goodL]; exact ⟨h1, h2, by simp [h3]⟩

theorem consText_good {d : Str} {r : List (DNode Unit)} (hd : noNul d = true) (hr : goodL r) : goodL (consText d r) := by
  unfold consText
  split
  · exact hr
  · rename_i hne
    split
    · rename_i e r'
      simp only [goodL, good] at hr ⊢
      refine ⟨⟨by simp [hne], ?_⟩, hr.2.1, hr.2.2⟩
      have h2 := hr.1.2
      simp only [noNul, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at hd h2 ⊢
      exact ⟨hd, h2⟩
    · rename_i hx
      simp only [goodL, good]
      refine ⟨⟨hne, hd⟩, hr, ?_⟩
      rintro ⟨-, h⟩
      cases r with
      | nil => simp [headIsText] at h
      | cons t r =>
        cases t with
        | text e => exact hx _ _ rfl
        | _ => simp [headIsText, DNode.isText] at h

theorem consText_ids (d : Str) (r : List (DNode Unit)) : idsInL (consText d r) = idsInL r := by
  unfold consText
  split
  · rfl
  · split <;> simp [idsInL, idsIn]

mutual
theorem flat_good {pre : Option Str} (hp : PreOK pre) : ∀ (o : OT) (r : List (DNode Unit)), o.wf = true → (∀ u ∈ o.ids, ∃ n, u = uidOf pre n) → goodL r →
    goodL (o.flat r) ∧ idsInL (o.flat r) = o.ids ++ idsInL r
  | .text s, r, h, _, hr => by
    simp only [OT.wf] at h
    simp only [OT.flat, OT.ids, List.nil_append]
    exact ⟨consText_good h hr, consText_ids _ _⟩
  | .el tag kids, r, h, hi, hr => by
    simp only [OT.wf, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [OT.ids] at hi
    obtain ⟨k1, k2⟩ := flatL_good hp kids [] h.2 hi (by simp only [goodL])
    simp only [OT.flat, OT.ids]
    refine ⟨cons_good ?_ hr rfl, by simp [idsInL, idsIn, k2]⟩
    simp only [good]
    exact ⟨trivial, trivial, trivial, h.1.1.1, h.1.1.2, h.1.2, k1⟩
  | .blk b kids, r, h, hi, hr => by
    simp only [OT.wf] at h
    simp only [OT.ids] at hi
    obtain ⟨k1, k2⟩ := flatL_good hp kids (.comment [']'] :: r) h hi (cons_good (cmtOK_of (by decide)) hr rfl)
    simp only [OT.flat, OT.ids]
    refine ⟨cons_good ?_ k1 rfl, ?_⟩
    · simp only [good]; cases b <;> exact cmtOK_of (by decide)
    · cases b <;> simp [idsInL, idsIn, k2]
  | .inst none kids, r, h, hi, hr => by
    simp only [OT.wf] at h
    simp only [OT.ids, Option.toList, List.nil_append] at hi
    obtain ⟨k1, k2⟩ := flatL_good hp kids (.comment [] :: r) h hi (cons_good (cmtOK_of (by decide)) hr rfl)
    simp only [OT.flat, OT.ids]
    exact ⟨k1, by simp [idsInL, idsIn, k2]⟩
  | .inst (some u) kids, r, h, hi, hr => by
    simp only [OT.wf] at h
    simp only [OT.ids, Option.toList] at hi
    obtain ⟨k1, k2⟩ := flatL_good hp kids (.comment [] :: r) h (fun u hu => hi u (List.mem_append_right _ hu))
      (cons_good (cmtOK_of (by decide)) hr rfl)
    simp only [OT.flat, OT.ids]
    obtain ⟨n, rfl⟩ := hi u (by simp)
    exact ⟨cons_good (mark_ok hp n) k1 rfl, by simp [idsInL, idsIn, uidMark, k2]⟩
theorem flatL_good {pre : Option Str} (hp : PreOK pre) : ∀ (os : List OT) (r : List (DNode Unit)), wfOTs os = true → (∀ u ∈ idsL os, ∃ n, u = uidOf pre n) →
    goodL r → goodL (flatL os r) ∧ idsInL (flatL os r) = idsL os ++ idsInL r
  | [], r, _, _, hr => ⟨by simpa only [flatL] using hr, by simp [flatL, idsL]⟩
  | t :: ts, r, h, hi, hr => by
    simp only [wfOTs, Bool.and_eq_true] at h
    simp only [idsL, List.mem_append] at hi
    obtain ⟨k1, k2⟩ := flatL_good hp ts r h.2 (fun u hu => hi u (.inr hu)) hr
    obtain ⟨k3, k4⟩ := flat_good hp t (flatL ts r) h.1 (fun u hu => hi u (.inl hu)) k1
    simp only [flatL, idsL]
    exact ⟨k3, by rw [k4, k2, List.append_assoc]⟩
end

/-- The identifiers of a render have its prefix and a number. -/
theorem uids_form {C : Cfg} {props : List (String × Val)} {c : Comp} {o : OT} {s : St} (h : render C props c = (.ok o, s)) :
    ∀ u ∈ uids s.trace, ∃ n, u = uidOf C.pre n := by
  obtain ⟨_, P, fs, h⟩ := render_ok h
  obtain ⟨Δ, g, _⟩ := (runs_comp (b0 := 0) (X := AnyEv) C c [] P (sub_any C 0 []) (slots_any 0 P)).at (Nat.zero_le _) h
  have e1 : s.trace = Δ := by simpa using g.trace
  intro u hu
  rw [e1, g.uids] at hu
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hu
  exact ⟨n, rfl⟩

/-- **props.id.server-unique, the output**: the HTML text of a render contains the information to recover the
    identifiers. Parsing it gives the nodes of the output, and reading the markers of the parsed nodes in
    document order gives the value of every instance that called `$props.id()`, in document order, each
    distinct (`server_unique`), and nothing else: whatever the texts of the document are (a text can contain
    what looks like a marker), and for every `idPrefix` that the render accepts and HTML can represent. -/
theorem server_recover {C : Cfg} {props : List (String × Val)} {c : Comp} {o : OT} {s : St} (h : render C props c = (.ok o, s))
    (hw : o.wf = true) (hp : ∀ p, C.pre = some p → '\x00' ∉ p ∧ '\r' ∉ p) :
    parseHtml (bodyText o) = bodyNodes o ∧ idsInL (parseHtml (bodyText o)) = o.ids := by
  have hp' : PreOK C.pre := by
    intro p e
    obtain ⟨⟨r, hr⟩, _⟩ := render_ok h
    refine ⟨?_, hp p e⟩
    rw [e] at hr
    unfold renderStart at hr
    cases hd : hasDD p
    · rfl
    · simp [hd] at hr
  obtain ⟨_, _, hsub, _⟩ := server_unique h
  obtain ⟨k1, k2⟩ := flat_good hp' o [.comment [']']] hw (fun u hu => uids_form h u (hsub.subset hu))
    (cons_good (cmtOK_of (by decide)) (by simp only [goodL]) rfl)
  have hg : goodL (bodyNodes o) := cons_good (cmtOK_of (by decide)) k1 rfl
  have e : parseHtml (bodyText o) = bodyNodes o := good_parse _ hg
  refine ⟨e, ?_⟩
  rw [e]
  unfold bodyNodes
  simp [idsInL, idsIn, k2]

/-! ## The markers in the tokens, for every element name -/

/-- The identifiers in the comments that the tokenizer of an HTML parser emits. -/
def markers (ts : List Token) : List Str := ts.filterMap fun t => match t with | .comment ('$' :: u) => some u | _ => none

theorem markers_append (a b : List Token) : markers (a ++ b) = markers a ++ markers b := List.filterMap_append ..

theorem markers_chars (d : Str) : markers (d.map .char) = [] := by
  unfold markers; rw [List.filterMap_map]; exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl

mutual
/-- `good` for elements with any name of a non-void element without raw text (`p`, `li`, `table`, ...), and
    any texts. -/
def named : DNode Unit → Prop
  | .text _ => True
  | .comment d => CmtOK d
  | .element ns n as ls cs => ns = .html ∧ as = [] ∧ ls = [] ∧ nameOK n = true ∧ isVoid n = false ∧ isRaw n = false ∧ namedL cs
  | .raw _ => False
/-- `named` of each node. -/
def namedL : List (DNode Unit) → Prop
  | [] => True
  | t :: ts => named t ∧ namedL ts
end

mutual
theorem named_steps : ∀ (t : DNode Unit), named t →
    (steps .data (serNode t)).1 = .data ∧ markers (steps .data (serNode t)).2 = idsIn t ∧ '\r' ∉ serNode t
  | .text d, _ => by
    simp only [serNode]; rw [steps_data_escText d]; exact ⟨rfl, by simpa [idsIn] using markers_chars d, cr_not_mem_escText d⟩
  | .comment d, h => by
    simp only [named] at h
    simp only [serNode]
    rw [h.1]
    refine ⟨rfl, ?_, fun hm => ?_⟩
    · cases d with
      | nil => rfl
      | cons c d =>
        by_cases e : c = '$'
        · subst e; rfl
        · simp only [markers, List.filterMap_cons, List.filterMap_nil]
          split
          · rename_i h1; split at h1
            · rename_i h2; cases h2; exact absurd rfl e
            · unfold idsIn; split
              · rename_i h2; cases h2; exact absurd rfl e
              · rename_i h2; cases h2
              · rfl
          · rename_i h1; split at h1
            · rename_i h2; cases h2; exact absurd rfl e
            · cases h1
    · simp only [List.mem_append] at hm
      rcases hm with (hm | hm) | hm
      · revert hm; decide
      · exact h.2 hm
      · revert hm; decide
  | .raw _, h => by simp only [named] at h
  | .element ns n as ls cs, h => by
    simp only [named] at h
    obtain ⟨rfl, rfl, rfl, hs, hv, hr, hc⟩ := h
    have hnU := nameOKU_of_nameOK n hs
    obtain ⟨c1, c2, c3⟩ := namedL_steps cs hc
    have st := steps_startTag n [] hnU nil_attrsOK
    have hv' : voidIn .html n = false := hv
    have hr' : rawIn .html n = false := hr
    have hr2 : isRaw (lowerS n) = false := by rw [lowerS_of_nameOK n hs]; exact hr
    simp only [serNode, hv', hr', Bool.false_eq_true, ↓reduceIte]
    simp only [hr2, Bool.false_eq_true, ↓reduceIte] at st
    have key : steps .data ('<' :: n ++ serAttrs [] ++ ['>'] ++ (preLF .html n cs ++ serList cs ++ ('<' :: '/' :: n) ++ ['>'])) =
        (.data, [.startTag (lowerS n) [] false] ++ (((preLF .html n cs).map .char ++ (steps .data (serList cs)).2) ++ [.endTag (lowerS n)])) := by
      rw [List.append_assoc (preLF .html n cs ++ serList cs) ('<' :: '/' :: n) ['>']]
      exact steps_append_of st (steps_append_of (steps_append_of (steps_preLF .html n cs) (Prod.ext c1 rfl)) (steps_endTag n hnU))
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg Prod.fst key
    · have := congrArg (fun r => markers r.2) key
      simp only [markers_append, markers_chars, c2, List.nil_append] at this
      simpa [markers, idsIn] using this
    · intro hm
      have h1 := cr_not_mem_name n hnU
      have h2 := cr_not_mem_preLF .html n cs
      have h3 := cr_not_mem_serAttrs [] nil_attrsOK
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hm
      simp_all
theorem namedL_steps : ∀ (ts : List (DNode Unit)), namedL ts →
    (steps .data (serList ts)).1 = .data ∧ markers (steps .data (serList ts)).2 = idsInL ts ∧ '\r' ∉ serList ts
  | [], _ => ⟨rfl, rfl, by simp [serList]⟩
  | t :: ts, h => by
    simp only [namedL] at h
    obtain ⟨a1, a2, a3⟩ := named_steps t h.1
    obtain ⟨b1, b2, b3⟩ := namedL_steps ts h.2
    simp only [serList, List.mem_append, not_or]
    rw [steps_append_of (Prod.ext a1 rfl) (Prod.ext b1 rfl)]
    exact ⟨rfl, by simp only [markers_append, a2, b2, idsInL], a3, b3⟩
end

mutual
/-- An output whose elements have names of non-void elements without raw text; the texts are arbitrary. -/
def OT.named : OT → Bool
  | .text _ => true
  | .el tag kids => nameOK tag && !isVoid tag && !isRaw tag && namedOTs kids
  | .blk _ kids => namedOTs kids
  | .inst _ kids => namedOTs kids
/-- `OT.named` of each node. -/
def namedOTs : List OT → Bool
  | [] => true
  | t :: ts => t.named && namedOTs ts
end

theorem consText_named {d : Str} {r : List (DNode Unit)} (hr : namedL r) : namedL (consText d r) := by
  unfold consText
  split
  · exact hr
  · split
    · simp only [namedL, Pkg06Props10.named, true_and] at hr ⊢; exact hr
    · simp only [namedL, Pkg06Props10.named, true_and]; exact hr

mutual
theorem flat_named {pre : Option Str} (hp : PreOK pre) : ∀ (o : OT) (r : List (DNode Unit)), o.named = true → (∀ u ∈ o.ids, ∃ n, u = uidOf pre n) →
    namedL r → namedL (o.flat r) ∧ idsInL (o.flat r) = o.ids ++ idsInL r
  | .text s, r, _, _, hr => by
    simp only [OT.flat, OT.ids, List.nil_append]
    exact ⟨consText_named hr, consText_ids _ _⟩
  | .el tag kids, r, h, hi, hr => by
    simp only [OT.named, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [OT.ids] at hi
    obtain ⟨k1, k2⟩ := flatL_named hp kids [] h.2 hi (by simp only [namedL])
    simp only [OT.flat, OT.ids]
    refine ⟨?_, by simp [idsInL, idsIn, k2]⟩
    simp only [namedL, Pkg06Props10.named]
    exact ⟨⟨trivial, trivial, trivial, h.1.1.1, h.1.1.2, h.1.2, k1⟩, hr⟩
  | .blk b kids, r, h, hi, hr => by
    simp only [OT.named] at h
    simp only [OT.ids] at hi
    obtain ⟨k1, k2⟩ := flatL_named hp kids (.comment [']'] :: r) h hi (by
      simp only [namedL, Pkg06Props10.named]; exact ⟨cmtOK_of (by decide), hr⟩)
    simp only [OT.flat, OT.ids]
    refine ⟨?_, ?_⟩
    · simp only [namedL, Pkg06Props10.named]; refine ⟨?_, k1⟩; cases b <;> exact cmtOK_of (by decide)
    · cases b <;> simp [idsInL, idsIn, k2]
  | .inst none kids, r, h, hi, hr => by
    simp only [OT.named] at h
    simp only [OT.ids, Option.toList, List.nil_append] at hi
    obtain ⟨k1, k2⟩ := flatL_named hp kids (.comment [] :: r) h hi (by
      simp only [namedL, Pkg06Props10.named]; exact ⟨cmtOK_of (by decide), hr⟩)
    simp only [OT.flat, OT.ids]
    exact ⟨k1, by simp [idsInL, idsIn, k2]⟩
  | .inst (some u) kids, r, h, hi, hr => by
    simp only [OT.named] at h
    simp only [OT.ids, Option.toList] at hi
    obtain ⟨k1, k2⟩ := flatL_named hp kids (.comment [] :: r) h (fun u hu => hi u (List.mem_append_right _ hu)) (by
      simp only [namedL, Pkg06Props10.named]; exact ⟨cmtOK_of (by decide), hr⟩)
    simp only [OT.flat, OT.ids]
    obtain ⟨n, rfl⟩ := hi u (by simp)
    refine ⟨?_, by simp [idsInL, idsIn, uidMark, k2]⟩
    simp only [namedL, uidMark, Pkg06Props10.named]; exact ⟨mark_ok hp n, k1⟩
theorem flatL_named {pre : Option Str} (hp : PreOK pre) : ∀ (os : List OT) (r : List (DNode Unit)), namedOTs os = true →
    (∀ u ∈ idsL os, ∃ n, u = uidOf pre n) → namedL r → namedL (flatL os r) ∧ idsInL (flatL os r) = idsL os ++ idsInL r
  | [], r, _, _, hr => ⟨by simpa only [flatL] using hr, by simp [flatL, idsL]⟩
  | t :: ts, r, h, hi, hr => by
    simp only [namedOTs, Bool.and_eq_true] at h
    simp only [idsL, List.mem_append] at hi
    obtain ⟨k1, k2⟩ := flatL_named hp ts r h.2 (fun u hu => hi u (.inr hu)) hr
    obtain ⟨k3, k4⟩ := flat_named hp t (flatL ts r) h.1 (fun u hu => hi u (.inl hu)) k1
    simp only [flatL, idsL]
    exact ⟨k3, by rw [k4, k2, List.append_assoc]⟩
end

/-- **props.id.server-unique, the markers for every element name**: `server_recover` without the restriction of
    the tree construction of the model: the elements can have any name of a non-void element without raw text,
    such as `p`, `li` or `table`, and the texts any code points. The tokens of the HTML text (an HTML parser
    makes the nodes from these) have, in document order, exactly one comment with the identifier of each
    instance that called `$props.id()`, and no other comment that looks like one. -/
theorem server_markers {C : Cfg} {props : List (String × Val)} {c : Comp} {o : OT} {s : St} (h : render C props c = (.ok o, s))
    (hw : o.named = true) (hp : ∀ p, C.pre = some p → '\x00' ∉ p ∧ '\r' ∉ p) :
    markers (run .data (normNL (bodyText o))) = o.ids := by
  have hp' : PreOK C.pre := by
    intro p e
    obtain ⟨⟨r, hr⟩, _⟩ := render_ok h
    refine ⟨?_, hp p e⟩
    rw [e] at hr
    unfold renderStart at hr
    cases hd : hasDD p
    · rfl
    · simp [hd] at hr
  obtain ⟨_, _, hsub, _⟩ := server_unique h
  obtain ⟨k1, k2⟩ := flat_named hp' o [.comment [']']] hw (fun u hu => uids_form h u (hsub.subset hu)) (by
    simp only [namedL, Pkg06Props10.named, and_true]; exact cmtOK_of (by decide))
  obtain ⟨m1, m2, m3⟩ := namedL_steps (bodyNodes o) (by
    simp only [bodyNodes, namedL, Pkg06Props10.named]; exact ⟨cmtOK_of (by decide), k1⟩)
  unfold run bodyText
  rw [normNL_id _ m3]
  simp only [m1, eof, List.append_nil]
  rw [m2]
  simp [bodyNodes, idsInL, idsIn, k2]

end SvelteSSR.Pkg06Props10
