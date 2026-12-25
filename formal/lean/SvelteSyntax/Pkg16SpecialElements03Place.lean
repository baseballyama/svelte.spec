/-
  Annex D.4 (SvelteSyntax), work package 16-special-elements-03: a special element at every place where a
  fragment is being read (`Pkg09ControlFlow03.Inside`: at the top level, in every element and in every
  block).

  `accepts`: a text of the form `SpecialText` is read as one node there, the reading goes on after it,
  and the source text is accepted exactly when what follows completes the constructs that are open.
  `rejects`: where the tag of a special element begins and no such text does, the source text has a
  syntax error, whatever stands before and after it. The function `syntaxErrorCmp` is the one that the
  commands `ast-component` and `special-elements` run.
-/
import SvelteSyntax.Pkg16SpecialElements03

namespace SvelteSyntax.Pkg16SpecialElements03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Full
open SvelteSyntax.Pkg02Markup03 (TagAt no_raw fams closedBy_iff closesByStartTag isWord words)
open SvelteSyntax.Pkg15Components01 (EndTagAt endName syntaxErrorCmp syntaxErrorCmp_none_iff)
open SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg09ControlFlow03 hiding Opened Accepts accepts rejects
open SvelteSyntax.Pkg10TemplateTags01 (noStart_sound toT toT_none)

variable {S : Array Nat} {X : Ext} {Γ : Env} {t j j₀ : Nat} {L : Level} {n : Name}

/-- No start tag of a special element closes an element (sec-closed-by-start-tag). -/
theorem no_close (n : Name) (m : Fin 10) :
    ∃ f ∈ fams, ∃ p, isWord p ((words f.1).getD []) = true ∧ f.2.2 = NT.RegularElementClosedByLi + m ∧
      closesByStartTag p n.word = false := by
  match m with
  | 0 => exact ⟨_, List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩, [108, 105], by decide, rfl, by cases n <;> decide⟩
  | 1 => exact ⟨_, List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩, [100, 116], by decide, rfl, by cases n <;> decide⟩
  | 2 => exact ⟨_, List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩, [112], by decide, rfl, by cases n <;> decide⟩
  | 3 => exact ⟨_, List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩, [114, 116], by decide, rfl, by cases n <;> decide⟩
  | 4 => exact ⟨_, List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩, [111, 112, 116, 103, 114, 111, 117, 112], by decide, rfl, by cases n <;> decide⟩
  | 5 => exact ⟨_, List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩, [111, 112, 116, 105, 111, 110], by decide, rfl, by cases n <;> decide⟩
  | 6 => exact ⟨_, List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩, [116, 104, 101, 97, 100], by decide, rfl, by cases n <;> decide⟩
  | 7 => exact ⟨_, List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩, [116, 102, 111, 111, 116], by decide, rfl, by cases n <;> decide⟩
  | 8 => exact ⟨_, List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩, [116, 114], by decide, rfl, by cases n <;> decide⟩
  | 9 => exact ⟨_, List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩, [116, 100], by decide, rfl, by cases n <;> decide⟩

theorem size_le (x : TagAt S t n.word) : t ≤ S.size := Nat.le_of_lt (Array.getElem?_eq_some_iff.mp x.lt).1

/-- At the tag of a special element, no `script` or `style` element of the top level begins
    (sec-component-syntax). -/
theorem not_raw (hA : Answers S X) (x : TagAt S t n.word) (Γ : Env) :
    Match grammar S X (.ref NT.ScriptElement) t Γ none ∧ Match grammar S X (.ref NT.StyleElement) t Γ none ∧
      Match grammar S X (.ref NT.ComponentRawTextStart) t Γ none := by
  obtain ⟨h1, h2, h3⟩ := no_raw hA.sound (size_le x) (fun v hv => by rw [hv.unique x]; cases n <;> decide) Γ
  exact ⟨h1.toMatch, h2.toMatch, h3.toMatch⟩

/-- **An item of every content can begin at the tag of a special element** (sec-closed-by-start-tag,
    sec-component-syntax). -/
theorem enter (hA : Answers S X) (x : TagAt S t n.word) (L : Level) (Γ : Env) : Enter S X L Γ t := by
  cases L with
  | root => exact (not_raw hA x Γ).2.2
  | fam m =>
    refine ref_no hA ((by decide +kernel : ∀ m : Fin 10, NT.RegularElementClosedByLi + m.val < grammar.rules.size) m) (size_le x) ?_
    rintro ⟨k, Γ₁⟩ hp
    obtain ⟨f, hf, p, hp1, he, hc⟩ := no_close n m
    rw [← he] at hp
    obtain ⟨F, hp⟩ := toT hp
    obtain ⟨c, hc1, hc2⟩ := (closedBy_iff hf hp1 hp).mp rfl
    rw [hc1.unique x, hc] at hc2; cases hc2
  | _ => trivial

/-- Where `Node` matches a special element, an item of every content is that node. -/
theorem item_some (hA : Answers S X) (x : TagAt S t n.word) (h : Match grammar S X (.ref NT.Node) t Γ (some (j, Γ))) :
    Match grammar S X L.iter t Γ (some (j, Γ)) :=
  iter_of_tail (enter hA x L Γ) (itemTail_node (fun _ => no_omitted x) h)

/-- Where `Node` fails at the tag of a special element, so does an item of every content. -/
theorem item_none (hA : Answers S X) (x : TagAt S t n.word) (h : Match grammar S X (.ref NT.Node) t Γ none) :
    Match grammar S X L.iter t Γ none := by
  have he := enter hA x L Γ
  cases L with
  | root =>
    obtain ⟨h1, h2, h3⟩ := not_raw hA x Γ
    exact .choiceNext h1 (.choiceNext h2 (.seqOk (Match.not (r := none) h3) h))
  | fam n => exact .seqOk (Match.not (r := none) he) (.seqOk (.starDone (no_omitted x)) h)
  | _ => exact h

/-- At the tag of a special element, no construct ends (sec-blocks-syntax, sec-elements-syntax). -/
theorem no_end (hA : Answers S X) (x : TagAt S t n.word) {k : Nat} (h : TailAt S X L Γ t k) : L = .root ∧ k = t := by
  have h47 : S[t + 1]? ≠ some 47 := by rw [(litAt_cons.mp (isSvelte x).1).1]; simp
  have hl : ∀ cs, litAt S false (60 :: 47 :: cs) t = false := by
    intro cs
    cases hh : litAt S false (60 :: 47 :: cs) t with
    | false => rfl
    | true => exact absurd (litAt_cons.mp (litAt_cons.mp hh).2).1 h47
  have h24 : Match grammar S X (.ref 24) t Γ none := mref_no r24 (.seqFail (lit_norun (hl [])))
  have h31 : Match grammar S X (.ref 31) t Γ none := mref_no r31 (Match.and (r := none) (.seqFail (lit_norun (hl []))))
  have no : ∀ {m}, Pkg10TemplateTags01.noStart 60 4 (.ref m) = true → Match grammar S X (.ref m) t Γ none :=
    fun hm => noStart_sound x.lt 4 _ _ hm
  have opt : ∀ {e : Expr} {k}, Match grammar S X e t Γ none → Match grammar S X (.opt e) t Γ (some (k, Γ)) → k = t := by
    intro e k h1 h2
    have := h2.det (.optNone h1); simpa using this
  unfold TailAt at h
  have fin : ∀ {c : Expr} {P : Prop}, Match grammar S X c t Γ none → Match grammar S X c t Γ (some (k, Γ)) → P := by
    intro c P h1 h2; cases h1.det h2
  cases L with
  | root => exact ⟨rfl, h⟩
  | options => obtain ⟨m, rfl, h⟩ := h; exact fin (.seqFail (lit_norun (hl _))) h
  | tagged => obtain ⟨m, rfl, h⟩ := h; exact fin h24 h
  | plain => obtain ⟨m, rfl, h⟩ := h; exact fin (.choiceNext h24 h31) h
  | fam m =>
    obtain ⟨_, rfl, h⟩ := h
    exact fin (.choiceNext h24 (.choiceNext (Match.and (r := none) (enter hA x (.fam m) Γ)) h31)) h
  | ifMain =>
    obtain ⟨m, h1, h⟩ := h
    rw [opt (no (by decide +kernel)) h1] at h; exact fin (no (by decide +kernel)) h
  | eachMain =>
    obtain ⟨m, h1, h⟩ := h
    rw [opt (no (by decide +kernel)) h1] at h; exact fin (no (by decide +kernel)) h
  | awaitBoth =>
    obtain ⟨m, h1, h⟩ := h
    rw [opt (.choiceNext (.seqFail (no (by decide +kernel))) (.seqFail (no (by decide +kernel)))) h1] at h
    exact fin (no (by decide +kernel)) h
  | awaitThen =>
    obtain ⟨m, h1, h⟩ := h
    rw [opt (no (by decide +kernel)) h1] at h; exact fin (no (by decide +kernel)) h
  | awaitCatch =>
    obtain ⟨m, h1, h⟩ := h
    rw [opt (no (by decide +kernel)) h1] at h; exact fin (no (by decide +kernel)) h
  | _ => obtain ⟨m, rfl, h⟩ := h; exact fin (no (by decide +kernel)) h

/-- No start tag of a special element closes an element whose end tag may be omitted
    (sec-closed-by-start-tag). -/
theorem closes_none (n : Name) (v : List Nat) : closesByStartTag v n.word = false := by
  have h : ∀ r ∈ Pkg02Markup03.closingTable, n.word ∉ r.2.map stringToCps := by cases n <;> decide +kernel
  refine Bool.eq_false_iff.mpr fun hc => ?_
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hc)
  split at hm
  · exact h r hr hm
  · cases hm

/-- **A special element never stands right after an element that a start tag closed**
    (sec-closed-by-start-tag): the start tag that closes it is not that of a special element. So where the
    tag of a special element begins and a fragment is being read, an item of the content begins, and the
    theorems below speak of every place. -/
theorem settled {b : Nat} (hx : Inside S X L Γ j₀ b t) (x : TagAt S t n.word) : b = t := by
  cases hx with
  | omitted _ _ h =>
    obtain ⟨F, h⟩ := toT h
    obtain ⟨_, _, v, _, _, _, _, _, _, _, hk, c, hc, hcl⟩ := Pkg02Markup03.omitted_tag h
    dsimp only at hk
    subst hk
    rw [hc.unique x, closes_none] at hcl
    cases hcl
  | _ => rfl

/-! ## Accepted and rejected -/

/-- **A special element is accepted where it stands** (svelte-head.syntax, svelte-element.syntax,
    svelte-element.legacy-syntax): at the place `t` in the content of the construct `L`,

    - `reads`: it is read as one node up to `j`, the special element of its name;
    - `goes`: at `j` the same content is being read;
    - `whole`: the source text has no syntax error exactly when what stands from `j` on completes the
      open constructs (`RestOf` speaks only of the text from `j` on), so nothing about the element
      rejects it. Every place has such an `E` (`Inside.within`). -/
structure Accepts (S : Array Nat) (X : Ext) (n : Name) (L : Level) (Γ : Env) (j₀ t j : Nat) : Prop where
  reads : ∃ F, MatchT grammar S X (.ref NT.Node) t Γ (some (j, Γ, [.node NT.Node t j [.node NT.Element t j
      [.node NT.SpecialElement t j [.node n.nt t j [.node NT.SpecialElementTag t j F]]]]]))
  goes : Inside S X L Γ j₀ j j
  whole : ∀ E, Within S X L Γ j₀ t t E → ∀ XTs D, syntaxErrorCmp S X XTs D = none ↔ RestOf S X L Γ E j

theorem accepts (hA : Answers S X) (hx : Inside S X L Γ j₀ t t) (h : SpecialText S X Γ n.word t j) :
    Accepts S X n L Γ j₀ t j := by
  obtain ⟨F, hF⟩ := node_some h
  have hi := item_some (L := L) hA h.1 hF.toMatch
  refine ⟨⟨F, hF⟩, .item hx hi, fun E hw XTs D => ?_⟩
  rw [syntaxErrorCmp_none_iff S X XTs D hA.sound, ← syntaxErrorBlk_none_iff S X XTs D hA.sound]
  exact accepted_iff hA (hw.item hi) XTs D

theorem rejects (hA : Answers S X) (hx : Inside S X L Γ j₀ t t) (x : TagAt S t n.word)
    (h : ∀ j, ¬ SpecialText S X Γ n.word t j) (XTs : Option Ext) (D : DeclOracle) : syntaxErrorCmp S X XTs D ≠ none := by
  intro hnone
  obtain ⟨E, hw⟩ := hx.within
  obtain ⟨⟨e, k, h1, h2, h3⟩, -⟩ := needs hA hw ((syntaxErrorCmp_none_iff S X XTs D hA.sound).mp hnone)
  obtain ⟨-, Γ₁, h1⟩ := ref_some (content_rule L) h1
  have := h1.det (.starDone (item_none hA x (node_none hA x h)))
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, -⟩ := this
  obtain ⟨rfl, rfl⟩ := no_end hA x h2
  have hs := (Array.getElem?_eq_some_iff.mp x.lt).1
  have := hw.root_end rfl h3
  omega

/-- **The syntax of the special element `n`** where a fragment is being read at `t`:

    - `selfClosing`: a start tag that ends in `/>` is the whole element, and it is accepted;
    - `endTag`: a start tag, content, and an end tag with the same name are accepted, with any white space
      between the name and the `>` of the end tag (`EndTagAt`);
    - `noEnd`: where the content ends and no such end tag stands, the source text is rejected;
    - `otherEnd`: in particular where an end tag stands whose name (`endName`: the code points up to
      white space, `/` or `>`) is another one, however little it differs;
    - `only`: nothing else that begins with the tag is accepted. -/
structure Syntax (S : Array Nat) (X : Ext) (n : Name) (L : Level) (Γ : Env) (j₀ t : Nat) : Prop where
  selfClosing : ∀ m, Match grammar S X (.ref NT.StartTag) (t + 1 + n.word.length) ((0, n.word) :: Γ) (some (m, (0, n.word) :: Γ)) →
    S[m]? = some 47 → S[m + 1]? = some 62 → Accepts S X n L Γ j₀ t (m + 2)
  endTag : ∀ m e g, Match grammar S X (.ref NT.StartTag) (t + 1 + n.word.length) ((0, n.word) :: Γ) (some (m, (0, n.word) :: Γ)) →
    S[m]? = some 62 → Match grammar S X (.ref NT.Fragment) (m + 1) ((0, n.word) :: Γ) (some (e, (0, n.word) :: Γ)) →
    EndTagAt S e n.word g → Accepts S X n L Γ j₀ t (g + 1)
  noEnd : ∀ m e, Match grammar S X (.ref NT.StartTag) (t + 1 + n.word.length) ((0, n.word) :: Γ) (some (m, (0, n.word) :: Γ)) →
    S[m]? = some 62 → Match grammar S X (.ref NT.Fragment) (m + 1) ((0, n.word) :: Γ) (some (e, (0, n.word) :: Γ)) →
    (∀ g, ¬ EndTagAt S e n.word g) → ∀ XTs D, syntaxErrorCmp S X XTs D ≠ none
  otherEnd : ∀ m e, Match grammar S X (.ref NT.StartTag) (t + 1 + n.word.length) ((0, n.word) :: Γ) (some (m, (0, n.word) :: Γ)) →
    S[m]? = some 62 → Match grammar S X (.ref NT.Fragment) (m + 1) ((0, n.word) :: Γ) (some (e, (0, n.word) :: Γ)) →
    S[e]? = some 60 → S[e + 1]? = some 47 → endName S e ≠ n.word → ∀ XTs D, syntaxErrorCmp S X XTs D ≠ none
  only : (∀ j, ¬ SpecialText S X Γ n.word t j) → ∀ XTs D, syntaxErrorCmp S X XTs D ≠ none

/-- **Every special element has this syntax**, at every place where a fragment is being read. -/
theorem special_syntax {b : Nat} (hA : Answers S X) (n : Name) (hx : Inside S X L Γ j₀ b t) (x : TagAt S t n.word) :
    Syntax S X n L Γ j₀ t := by
  obtain rfl := (settled hx x).symm
  have noEnd : ∀ m e, Match grammar S X (.ref NT.StartTag) (t + 1 + n.word.length) ((0, n.word) :: Γ) (some (m, (0, n.word) :: Γ)) →
      S[m]? = some 62 → Match grammar S X (.ref NT.Fragment) (m + 1) ((0, n.word) :: Γ) (some (e, (0, n.word) :: Γ)) →
      (∀ g, ¬ EndTagAt S e n.word g) → ∀ XTs D, syntaxErrorCmp S X XTs D ≠ none := by
    intro m e h1 h2 h3 h4
    refine rejects hA hx x ?_
    rintro j ⟨-, m', h5, h6⟩
    have := h1.det h5
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
    subst this
    rcases h6 with ⟨h6, -⟩ | ⟨-, e', g, h7, h8, -⟩
    · rw [h2] at h6; cases h6
    · have := h3.det h7
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
      subst this
      exact h4 g h8
  exact {
    selfClosing := fun m h1 h2 h3 => accepts hA hx ⟨x, m, h1, .inl ⟨h2, h3, rfl⟩⟩
    endTag := fun m e g h1 h2 h3 h4 => accepts hA hx ⟨x, m, h1, .inr ⟨h2, e, g, h3, h4, rfl⟩⟩
    noEnd := noEnd
    otherEnd := fun m e h1 h2 h3 _ _ h6 => noEnd m e h1 h2 h3 fun _ h => h6 h.endName
    only := rejects hA hx x }

end SvelteSyntax.Pkg16SpecialElements03
