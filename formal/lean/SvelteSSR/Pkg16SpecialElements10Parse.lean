/-
  Annex D.7 (SvelteSSR), package 16-special-elements-10: `title` and `textarea` in the server output
  (svelte-element.server.rcdata).

  * `parseX_eq`: on an input without such a start tag, `parseX` is `parseHtml`;
  * `rcdata_context`: wherever in a document the text of a `title` or `textarea` element of the server is read as
    HTML content, the parser inserts one element with its attributes and one text, that of the element;
  * `rcdata`: this text is the one that the client creates.
-/
import SvelteSSR.Pkg16SpecialElements10Content

namespace SvelteSSR.Pkg16SpecialElements10

open SvelteCore SvelteRender SvelteSSR
open SvelteStatic.Unified (dashedName)

set_option autoImplicit false

variable {V : Type} {L : Type}

theorem psteps_append (p : PSt L) (a b : Str) : psteps p (a ++ b) = psteps (psteps p a) b := by
  simp [psteps, List.foldl_append]

/-! ## Inputs without escapable raw text -/

/-- The token starts no escapable raw text element. -/
def noRc : Token → Bool
  | .startTag n _ _ => !isRc n
  | _ => true

theorem rcStart_none (b : BSt L) {ts : List Token} (h : ts.all noRc = true) : rcStart b ts = none := by
  unfold rcStart
  split
  · simp only [List.all_cons, List.all_nil, Bool.and_true, noRc, Bool.not_eq_true'] at h
    simp [h]
  · rfl

/-- While no token starts an escapable raw text element, the parser is the tokenizer of `Parse.lean` followed by
    its tree construction. -/
theorem psteps_base : ∀ (a : Str) (s s' : St) (b : BSt L) (ts : List Token), steps s a = (s', ts) →
    ts.all noRc = true → psteps ⟨.base s, b⟩ a = ⟨.base s', feed b ts⟩
  | [], s, s', b, ts, h, _ => by cases h; rfl
  | c :: a, s, s', b, ts, h, hr => by
    rw [steps_cons] at h
    cases h
    rw [List.all_append, Bool.and_eq_true] at hr
    show psteps (pstep ⟨.base s, b⟩ c) a = _
    have e : pstep ⟨.base s, b⟩ c = ⟨.base (step s c).1, feed b (step s c).2⟩ := by
      simp only [pstep, stepX, rcStart_none b hr.1]
    rw [e, psteps_base a _ _ _ _ rfl hr.2, feed_append]

/-- **`parseX` extends `parseHtml`**: they agree on every input whose tokens start no `title` and no `textarea`
    element, so the round trips of server rendering (`ssr_parse`) hold for `parseX` too. -/
theorem parseX_eq (s : Str) (h : (run .data (normNL s)).all noRc = true) :
    (parseX s : List (DNode L)) = parseHtml s := by
  unfold run at h
  simp only [List.all_append, Bool.and_eq_true] at h
  simp only [parseX, parseHtml, run]
  rw [psteps_base _ _ _ _ _ rfl h.1]
  simp only [eofX, feed_append]

/-! ## Reading the start tag -/

/-- The start tag up to `>`: no token, and a state in which `>` emits the tag. -/
theorem steps_openTag (n : Str) (as : List (Str × Str)) (hn : nameOKU n = true) (ha : attrsOK as = true)
    (hr : isRaw (lowerS n) = false) :
    ∃ s, steps .data ('<' :: n ++ serAttrs as) = (s, []) ∧ step s '>' = (.data, [.startTag (lowerS n) as false]) := by
  match n, hn with
  | c :: n', hn =>
    simp only [nameOKU, Bool.and_eq_true, List.all_cons] at hn
    obtain ⟨hc0, hc, hn'⟩ := hn
    have hal : c.isAlpha = true := isAlpha_of_start c hc0
    have hne1 : c ≠ '!' := by rintro rfl; simp [isLowerAlpha, isUpperAlpha] at hc0
    have hne2 : c ≠ '/' := by rintro rfl; simp [isLowerAlpha, isUpperAlpha] at hc0
    have s0 : step .data '<' = (.tagOpen, []) := rfl
    have s1 : step .tagOpen c = (.tagName ⟨false, [lowerC c], [], none⟩, []) := by
      simp [step, stepTagOpen, hne1, hne2, hal]
    have s2 := steps_tagName ⟨false, [lowerC c], [], none⟩ n' hn'
    have hln : [lowerC c] ++ lowerS n' = lowerS (c :: n') := by simp [lowerS]
    simp only [hln] at s2
    simp only [attrsOK, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨s', t', e1, e2, e3, e4, e5⟩ := steps_attrs as (.tagName ⟨false, lowerS (c :: n'), [], none⟩)
      ⟨false, lowerS (c :: n'), [], none⟩ rfl (by simpa [attrOK] using ha.1)
    have e5' : t'.commit.attrs = as := by
      rw [e5]
      exact (foldl_addAttr [] as (by simpa using ha.2)).trans (List.nil_append _)
    refine ⟨s', ?_, ?_⟩
    · have e : '<' :: (c :: n') ++ serAttrs as = '<' :: c :: (n' ++ serAttrs as) := by simp
      rw [e, steps_cons_of s0 (steps_cons_of s1 (steps_append_of s2 e1))]; rfl
    · have e3' : t'.commit.isEnd = false := e3
      have e4' : t'.commit.name = lowerS (c :: n') := e4
      rw [step_tagRest_gt e2]
      simp [emit, e3', e4', e5', hr]

theorem rc_cases {n : Str} (h : isRc n = true) : n = titleName ∨ n = textareaName := by
  simpa [isRc] using h

/-! ## Reading the content -/

theorem psteps_escC (n : Str) (b : BSt L) (c : Char) (hc : c ≠ '\x00') :
    psteps ⟨.rc n, b⟩ (escTextC c) = ⟨.rc n, feed b [.char c]⟩ := by
  unfold escTextC
  split
  · subst_vars; rfl
  · split
    · subst_vars; rfl
    · split
      · subst_vars; rfl
      · rename_i h1 h2 _
        simp [psteps, pstep, stepX, stepRc, h1, h2, hc, rcStart]

theorem psteps_esc (n : Str) : ∀ (d : Str) (b : BSt L), noNul d = true →
    psteps ⟨.rc n, b⟩ (escText d) = ⟨.rc n, feed b (d.map .char)⟩
  | [], _, _ => rfl
  | c :: d, b, h => by
    simp [noNul] at h
    have hc : c ≠ '\x00' := fun e => h.1 (e ▸ rfl)
    have : escText (c :: d) = escTextC c ++ escText d := by simp [escText]
    rw [this, psteps_append, psteps_escC n b c hc, psteps_esc n d _ (by simp [noNul]; exact h.2)]
    rfl

theorem isAlpha_of_lower {c : Char} (h : (lowerC c).isAlpha = true) : c.isAlpha = true := by
  by_cases hu : c.isUpper = true
  · simp [Char.isAlpha, hu]
  · have : lowerC c = c := by
      simp only [lowerC, Char.toLower]
      split
      · rename_i h1
        exfalso; apply hu
        simp only [Char.isUpper, decide_eq_true_eq]
        exact h1
      · rfl
    rwa [this] at h

theorem psteps_endName (n : Str) : ∀ (m buf : Str) (b : BSt L), m.all Char.isAlpha = true →
    psteps ⟨.rcEnd n buf, b⟩ m = ⟨.rcEnd n (buf ++ m), b⟩
  | [], buf, b, _ => by simp [psteps]
  | c :: m, buf, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    show psteps (pstep ⟨.rcEnd n buf, b⟩ c) m = _
    have e : pstep ⟨.rcEnd n buf, b⟩ c = ⟨.rcEnd n (buf ++ [c]), b⟩ := by
      simp [pstep, stepX, h.1, rcStart, feed_nil]
    rw [e, psteps_endName n m _ b h.2]; simp

theorem psteps_endTag (m : Str) (b : BSt L) (hm : m.all Char.isAlpha = true) :
    psteps ⟨.rc (lowerS m), b⟩ ('<' :: '/' :: m ++ ['>']) = ⟨.base .data, feed1 b (.endTag (lowerS m))⟩ := by
  show psteps (pstep (pstep ⟨.rc (lowerS m), b⟩ '<') '/') (m ++ ['>']) = _
  have e : pstep (pstep ⟨.rc (lowerS m), b⟩ '<') '/' = ⟨.rcEnd (lowerS m) [], b⟩ := rfl
  rw [e, psteps_append, psteps_endName _ m [] b hm]
  show pstep _ '>' = _
  have ha : ('>').isAlpha = false := rfl
  simp [pstep, stepX, ha, rcStart, feed_cons, feed_nil]

/-- The children that hold the text `s`: one text node, none for the empty text. -/
def textKids {L : Type} (s : Str) : List (DNode L) := if s = [] then [] else [.text s]

/-- **The text of an escapable raw text element** (svelte-element.server.rcdata), in any document: when the parser
    has read what comes before it and is in HTML content, the server output of an element named `title` or
    `textarea` (in any case), with any valid attributes and any content whose text has no U+0000, adds exactly one
    element with these attributes, whose only child is the text of the content: no character of it, `<`, `&` or an
    end tag such as `</title>` included, ends the element or is read as something else. The parser is then in the
    same place, after the element. -/
theorem rcdata_context (fr : Frame L) (os : List (Frame L)) (sk : Bool) (n : Str) (as : List (Str × Str)) (ls : List L)
    (cs : List (DNode L)) (hh : htmlMode fr.ns fr.name = true) (hn : nameOKU n = true) (hrc : isRc (lowerS n) = true)
    (ha : attrsOK as = true) (ht : noNul (textL cs) = true) :
    psteps ⟨.base .data, ⟨fr :: os, sk⟩⟩ (serX (.element .html n as ls cs)) =
      ⟨.base .data, ⟨{ fr with kids := .element .html (lowerS n) as [] (textKids (textL cs)) :: fr.kids } :: os, false⟩⟩ := by
  have hraw : isRaw (lowerS n) = false := by rcases rc_cases hrc with e | e <;> rw [e] <;> decide
  have hal : n.all Char.isAlpha = true := by
    have h1 : (lowerS n).all Char.isAlpha = true := by rcases rc_cases hrc with e | e <;> rw [e] <;> decide
    rw [List.all_eq_true] at h1 ⊢
    intro c hc
    exact isAlpha_of_lower (h1 (lowerC c) (List.mem_map.mpr ⟨c, hc, rfl⟩))
  have hvo : isVoid n = false := by
    cases hv : isVoid n with
    | false => rfl
    | true =>
      exfalso
      have key : ∀ m ∈ voidNames, isRc (lowerS m) = false := by decide
      rw [key n (by simpa [isVoid] using hv)] at hrc; cases hrc
  have hll : lowerS (lowerS n) = lowerS n := by rcases rc_cases hrc with e | e <;> rw [e] <;> decide
  obtain ⟨s, h1, h2⟩ := steps_openTag n as hn ha hraw
  have hin : rcIn .html n = true := by simp [rcIn, isHtml, hrc]
  have e0 : serX (.element .html n as ls cs) = ('<' :: n ++ serAttrs as) ++ ('>' ::
      (guardLF (lowerS n) (textL cs) ++ (escText (textL cs) ++ ('<' :: '/' :: n ++ ['>'])))) := by
    simp [serX, hvo, hin]
  rw [e0, psteps_append, psteps_base _ _ _ _ _ h1 rfl, feed_nil]
  show psteps (pstep _ '>') _ = _
  have e1 : pstep ⟨.base s, ⟨fr :: os, sk⟩⟩ '>' =
      (⟨.rc (lowerS n), ⟨⟨.html, lowerS n, as, []⟩ :: fr :: os, lowerS n == textareaName⟩⟩ : PSt L) := by
    have hv1 : lowerS n ≠ svgName := by rcases rc_cases hrc with e | e <;> rw [e] <;> decide
    have hv2 : lowerS n ≠ mathName := by rcases rc_cases hrc with e | e <;> rw [e] <;> decide
    have hv3 : isParserVoid (lowerS n) = false := by rcases rc_cases hrc with e | e <;> rw [e] <;> decide
    simp [pstep, stepX, h2, rcStart, hrc, htmlTop, hh, feed_cons, feed_nil, feed1, startHtml, hv1, hv2, hv3]
  rw [e1, psteps_append]
  have e2 : psteps (⟨.rc (lowerS n), ⟨⟨.html, lowerS n, as, []⟩ :: fr :: os, lowerS n == textareaName⟩⟩ : PSt L)
      (guardLF (lowerS n) (textL cs)) = ⟨.rc (lowerS n), ⟨⟨.html, lowerS n, as, []⟩ :: fr :: os,
        (lowerS n == textareaName) && ((textL cs).head? != some '\n')⟩⟩ := by
    by_cases hg : lowerS n = textareaName ∧ (textL cs).head? = some '\n'
    · rw [guardLF, ite_eq_left hg, hg.1, hg.2]; rfl
    · rw [guardLF, ite_eq_right hg]
      show _ = _
      by_cases h3 : lowerS n = textareaName
      · have h4 : (textL cs).head? ≠ some '\n' := fun e => hg ⟨h3, e⟩
        have h5 : ((textL cs).head? != some '\n') = true := by simpa using h4
        rw [h5, Bool.and_true]; rfl
      · have h5 : (lowerS n == textareaName) = false := by simpa using h3
        rw [h5]; rfl
  rw [e2, psteps_append, psteps_esc _ _ _ ht, psteps_endTag n _ hal]
  congr 1
  have e3 : ∀ sk' : Bool, sk' = true → (textL cs).head? ≠ some '\n' →
      feed1 (feed (⟨⟨.html, lowerS n, as, []⟩ :: fr :: os, sk'⟩ : BSt L) ((textL cs).map .char)) (.endTag (lowerS n)) =
        feed1 (feed (⟨⟨.html, lowerS n, as, []⟩ :: fr :: os, false⟩ : BSt L) ((textL cs).map .char))
          (.endTag (lowerS n)) := by
    intro sk' hs hh
    subst hs
    cases ht' : textL cs with
    | nil => exact feed1_skip _ _ (by simp)
    | cons c d =>
      rw [ht'] at hh
      simp only [List.map_cons, feed_cons]
      rw [feed1_skip _ _ (by intro e; cases e; exact hh rfl)]
  have e4 : feed1 (feed (⟨⟨.html, lowerS n, as, []⟩ :: fr :: os, (lowerS n == textareaName) &&
      ((textL cs).head? != some '\n')⟩ : BSt L) ((textL cs).map .char)) (.endTag (lowerS n)) =
      feed1 (feed (⟨⟨.html, lowerS n, as, []⟩ :: fr :: os, false⟩ : BSt L) ((textL cs).map .char))
        (.endTag (lowerS n)) := by
    cases hs : ((lowerS n == textareaName) && ((textL cs).head? != some '\n')) with
    | false => rfl
    | true =>
      refine e3 true rfl ?_
      simp only [Bool.and_eq_true] at hs
      simpa using hs.2
  rw [e4]
  have hend := fun k => feed_endTag (L := L) .html (lowerS n) as k fr.ns fr.name fr.attrs fr.kids os (fun _ => hll)
  rw [hll] at hend
  by_cases he : textL cs = []
  · rw [he]
    simpa [feed_nil, textKids] using hend []
  · have he' : (textL cs).isEmpty = false := by simpa using he
    rw [feed_chars .html (lowerS n) as (fr :: os) [] (textL cs) he' ht rfl]
    simpa [textKids, he] using hend [.text (textL cs)]

/-! ## The text of the client -/

/-- **svelte-element.server.rcdata**: a `svelte:element` whose tag is `title` or `textarea` (in any case), in the
    HTML namespace. When the server renders it (`xs`) and the client creates it (`x`, from the values that the
    server reads), the server writes one element `el` between two comments. Wherever the parser reads the text of `el`
    as HTML content, it inserts one element with the attributes of the server and the text `textL (domOfL kids)`,
    where `kids` are the children that the client creates: the text content of the client's element. The content is
    any template: texts and expression tags with any values, blocks, elements, other `svelte:element`s, HTML tags,
    components, snippets. Hypotheses: the content is one that `sRender_mount` covers, no boundary of the client shows
    its `failed` snippet, each `svelte:element` in the content has a valid tag, for which the server does not throw
    (svelte-element.server.invalid-tag), and no text if its tag is void, which the server leaves out
    (svelte-element.void) (`dynOKL`), attribute names and values that HTML can express, and no U+0000 in the text, which
    HTML cannot express. -/
theorem rcdata (P : Prog) (D : DCtx V) (hL : D.toSCtx.Lawful) (hP : progAdm P) (M : Markers)
    (dev : Bool) (g n : Nat) (op : List String) (p : List Nat) (sc : Scope V) {ns : Ns} {te : Js} {as : List RAttr}
    {cs : List RNode} (hadm : tadmList cs = true) {v : V} (hv : D.srv.eval sc te = .ok v)
    (ht : D.srv.truthy v = true) {t : String} (hs : D.srv.string? v = some t) (hns : creationNs ns t = .html)
    (hrc : isRc (lowerS t.toList) = true) {xs : List (DNode L)} {r : List Rep}
    (h : dNode P D M dev (dRender P D M dev n) op sc (.dynamic ns te as cs) = .ok (xs, r))
    {x : Inst V} (hx : mNode P D.srv g (mount P D.srv g n) p sc (.dynamic ns te as cs) = .ok x)
    (hh : Inst.healthy x = true) (hdy : dynOK x = true) :
    ∃ (d d' : EData V) (kids : List (Tree V)) (el : DNode L), Inst.view x = [.elem .html (normTag .html t) d' kids] ∧
      srvData D.toSCtx .html t true sc as = .ok d ∧ xs = blk1 M .dynSome [el] ∧
      (attrsOK (dAttrs d) = true → noNul (textL (domOfL kids)) = true →
        ∀ (fr : Frame L) (os : List (Frame L)) (sk : Bool), htmlMode fr.ns fr.name = true →
          psteps ⟨.base .data, ⟨fr :: os, sk⟩⟩ (serX el) = ⟨.base .data,
            ⟨{ fr with kids := (.element .html (lowerS t.toList) (dAttrs d) []
                (textKids (textL (domOfL kids)))) :: fr.kids } :: os, false⟩⟩) := by
  have hs' : tagOf D dev v = .ok t := by simp [tagOf, hs]; rfl
  have h0 := h
  simp only [dNode, bind_ok_eq hv, ite_t ht, bind_ok_eq hs'] at h
  split at h
  · rename_i hn
    have hvo : isVoid t.toList = false := by
      cases hv : isVoid t.toList with
      | false => rfl
      | true =>
        exfalso
        have key : ∀ m ∈ voidNames, isRc (lowerS m) = false := by decide
        rw [key _ (by simpa [isVoid] using hv)] at hrc; cases hrc
    obtain ⟨d, hd, h⟩ := E.bind_ok h
    rw [ite_f hvo] at h
    obtain ⟨s, hf, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    rw [enter, ite_f (valid_not_special hn)] at hk
    rw [dynamic_ok P D M dev _ op sc hv ht hs' hn hd hvo hf hk] at h0
    cases h0
    -- the client
    simp only [mNode, bind_ok_eq hv, ite_t ht, hs] at hx
    obtain ⟨d', -, hx⟩ := E.bind_ok hx
    obtain ⟨s1, hf1, hx⟩ := E.bind_ok hx
    obtain ⟨is, hi, hx⟩ := E.bind_ok hx
    cases E.pure_ok hx
    have hf1' : (Except.ok s : R V (Scope V)) = .ok s1 := hf.symm.trans hf1
    cases hf1'
    have hhl : Inst.healthyL is = true := by
      simpa [Inst.healthy, Inst.healthyL] using hh
    have hdl : dynOKL is = true := by
      simpa [dynOK, dynOKL, hvo, hn] using hdy
    -- the text of the server is that of the client
    obtain ⟨k', hk', htx⟩ := dList_mount P D hL hP M dev g (mount P D.srv g n) (dRender P D M dev n)
      (fun p sc ns is h ha hh hd op => dRender_mount P D hL hP M dev g n p sc ns is h ha hh hd op)
      cs _ 0 s is hi hadm hhl hdl (t :: op)
    have htx : textL k'.1 = textL (domOfL (Inst.viewL is)) := htx
    have hkk : k = k' := by
      have : (Except.ok k : R V (Out L)) = .ok k' := hk.symm.trans hk'
      cases this; rfl
    subst hkk
    have hname : nameOKU t.toList = true := by
      have hal : ∀ c ∈ t.toList, c.isAlpha = true := by
        have h1 : (lowerS t.toList).all Char.isAlpha = true := by rcases rc_cases hrc with e | e <;> rw [e] <;> decide
        rw [List.all_eq_true] at h1
        exact fun c hc => isAlpha_of_lower (h1 (lowerC c) (List.mem_map.mpr ⟨c, hc, rfl⟩))
      have hstart : ∀ c : Char, c.isAlpha = true → (isLowerAlpha c || isUpperAlpha c) = true := by
        intro c hc
        simp [Char.isAlpha, Char.isLower, Char.isUpper, isLowerAlpha, isUpperAlpha, Char.le_def] at hc ⊢
        rcases hc with h | h
        · right; exact h
        · left; exact h
      cases hl : t.toList with
      | nil => rw [hl] at hrc; revert hrc; decide
      | cons c l =>
        rw [hl] at hal
        simp only [nameOKU, Bool.and_eq_true, List.all_eq_true]
        refine ⟨hstart c (hal c (by simp)), fun a ha => ?_⟩
        have := hstart a (hal a ha)
        simp only [isNameCharU, isNameChar, Bool.or_eq_true] at this ⊢
        rcases this with h | h <;> simp [h]
    rw [hns] at hd ⊢
    refine ⟨d, d', Inst.viewL is, .element .html t.toList (dAttrs d) [] k.1, ?_, hd, rfl, ?_⟩
    · simp [Inst.view, Inst.viewL]
    · intro ha hnul fr os sk hm
      rw [rcdata_context fr os sk t.toList (dAttrs d) [] k.1 hm hname hrc ha (by rw [htx]; exact hnul), htx]
  · cases h

/-- A page of one element (svelte-element.server.rcdata): parsing the text of a `title` or `textarea` element
    gives that element with its attributes and one text, that of its content. -/
theorem parse_rcdata (n : Str) (as : List (Str × Str)) (ls : List L) (cs : List (DNode L)) (hn : nameOKU n = true)
    (hrc : isRc (lowerS n) = true) (ha : attrsOK as = true) (ht : noNul (textL cs) = true) :
    (parseX (serX (.element .html n as ls cs)) : List (DNode L)) =
      [.element .html (lowerS n) as [] (textKids (textL cs))] := by
  have hcr : '\r' ∉ serX (.element .html n as ls cs) := by
    have hin : rcIn .html n = true := by simp [rcIn, isHtml, hrc]
    have h1 := cr_not_mem_name n hn
    have h2 := cr_not_mem_serAttrs as ha
    have h3 := cr_not_mem_escText (textL cs)
    have h4 : '\r' ∉ guardLF (lowerS n) (textL cs) := by unfold guardLF; split <;> decide
    simp only [serX]
    split <;> simp_all
  simp only [parseX, normNL_id _ hcr, rcdata_context ⟨.html, [], [], []⟩ [] false n as ls cs rfl hn hrc ha ht]
  simp [eofX, eof, feed_nil, closeAll]

end SvelteSSR.Pkg16SpecialElements10
