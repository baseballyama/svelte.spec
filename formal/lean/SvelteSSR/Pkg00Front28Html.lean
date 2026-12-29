/-
  Annex D.7 (SvelteSSR), work package 00-front-28: trees of nodes that are read back, and the markup of `{@html}` tags
  (conformance.profile.hydration).

  `okL anc pt X` decides for nodes that their HTML text is read back. `htmlOK anc ns v` decides it for the String of an `{@html}`
  tag, which the author writes: either it is the HTML text of nodes with `okL`, or its tokens are those of such nodes, so that a
  tag may be written in another way (`<br/>`, attributes without quotes, `&gt;`).
-/
import SvelteSSR.Pkg00Front28Read

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Trees -/

mutual
/-- The HTML text of the node is read back in content with the open elements `anc`, after a text if `pt`. -/
def okN (anc : List Key) (pt : Bool) : DNode Unit → Bool
  | .text d => !pt && !d.isEmpty && noNul d && okText anc
  | .comment d => commentOK d
  | .raw _ => false
  | .element ns m as ls cs => ls.isEmpty && okStart anc ns m && nameOKU m && attrsFine ns as &&
      if isEmptyEl ns m then isVoid m && cs.isEmpty
      else !voidIn ns m &&
        if isTextOnly (ns, m) then onlyOK m cs else !rawIn ns m && decide ((ns, m) ≠ (.html, "listing".toList)) && okL ((ns, m) :: anc) false cs

/-- `okN` of each node of a list. -/
def okL (anc : List Key) (pt : Bool) : List (DNode Unit) → Bool
  | [] => true
  | n :: ns => okN anc pt n && okL anc n.isText ns
end

theorem empty_html {ns : Ns} {m : Str} (h : isEmptyEl ns m = true) : ns = .html := by
  simp only [isEmptyEl, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem only_html {ns : Ns} {m : Str} (h : isTextOnly (ns, m) = true) : ns = .html := by
  simp only [isTextOnly, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

mutual
theorem okN_reads : ∀ (n : DNode Unit) (anc : List Key) (pt : Bool), okN anc pt n = true → Reads anc pt [n] [n]
  | .text d, anc, pt, h => by
    simp only [okN, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    rw [h.1.1.1]; exact .text h.1.1.2 h.1.2 h.2
  | .comment d, anc, pt, h => .comment h pt
  | .raw _, _, _, h => by simp [okN] at h
  | .element ns m as ls cs, anc, pt, h => by
    simp only [okN, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := h
    split at h4
    · rename_i he
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h4
      obtain ⟨hv, rfl⟩ := h4
      cases empty_html he
      exact .void h1 h2 h3 hv he pt
    · rename_i he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
      obtain ⟨hv, h4⟩ := h4
      split at h4
      · rename_i ht
        cases only_html ht
        exact .only h1 h2 h3 ht h4 pt
      · rename_i ht
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h4
        exact .el h1 h2 h3 hv (by simpa using he) (by simpa using ht) h4.1.1 h4.1.2 (okL_reads cs _ _ h4.2) pt

/-- **Nodes with `okL` are read back** as they are. -/
theorem okL_reads : ∀ (ns : List (DNode Unit)) (anc : List Key) (pt : Bool), okL anc pt ns = true → Reads anc pt ns ns
  | [], anc, pt, _ => .nil anc pt
  | n :: ns, anc, pt, h => by
    simp only [okL, Bool.and_eq_true] at h
    exact (okN_reads n anc pt h.1).cons (okL_reads ns anc _ h.2)
end

/-! ## Tokens of the same nodes -/

/-- After the tag the tokenizer goes on in the data state. -/
def tame : Token → Bool
  | .startTag n _ _ => decide (lexAfter n (.html, n) = .st .data)
  | _ => true

theorem after_tame {n : Str} (h : lexAfter n (.html, n) = .st .data) (k : Key) : lexAfter n k = .st .data := by
  by_cases hk : k = (.html, n)
  · rw [hk]; exact h
  · unfold lexAfter; rw [ite_eq_right hk]

/-- The nodes take their tokens from the start of a list. -/
def eatText : Str → List Token → Option (List Token)
  | [], ts => some ts
  | c :: d, .char c' :: ts => if c = c' then eatText d ts else none
  | _ :: _, _ => none

mutual
/-- The tokens of a node: a tag in lower case with the attributes of the element, its content and its end tag; an SVG or MathML element
    without content may be a tag that closes itself. -/
def eatN : DNode Unit → List Token → Option (List Token)
  | .text d, ts => eatText d ts
  | .comment d, ts => match ts with
    | .comment d' :: ts => if d = d' then some ts else none
    | _ => none
  | .raw _, _ => none
  | .element ns m as _ cs, ts => match ts with
    | .startTag n as' sc :: ts =>
      if n = lowerS m ∧ adjAttrs ns as' = as then
        if isEmptyEl ns m then some ts
        else if sc && decide (ns ≠ .html) then (if cs.isEmpty then some ts else none)
        else match eatL cs ts with
          | some (.endTag n' :: ts) => if n' = lowerS m then some ts else none
          | _ => none
      else none
    | _ => none

/-- `eatN` of each node, in order. -/
def eatL : List (DNode Unit) → List Token → Option (List Token)
  | [], ts => some ts
  | n :: ns, ts => match eatN n ts with
    | some ts => eatL ns ts
    | none => none
end

theorem eatText_ok : ∀ {d : Str} {ts r : List Token}, eatText d ts = some r → ts = d.map .char ++ r
  | [], ts, r, h => by simpa [eatText] using h
  | c :: d, [], r, h => by simp [eatText] at h
  | c :: d, t :: ts, r, h => by
    cases t with
    | char c' =>
      simp only [eatText] at h
      split at h
      · rename_i e; subst e; rw [eatText_ok h]; rfl
      · cases h
    | _ => simp [eatText] at h

theorem fine_plain {ns : Ns} {m : Str} {as : List (Str × Str)} {b : TB} {anc : List Key} (h : At anc b) (hns : ns ≠ .html) :
    Adds [.element ns m as [] []] b (opened ns m as b).pop := by
  have hi := inside_of (Adds.refl (opened ns m as b))
  have := closed_plain h hi (by simp only [openAfl, opened, hns, ite_false]; rfl) (by simp [isH, hns])
  simpa [Closed] using this

mutual
theorem eatN_ok : ∀ (n : DNode Unit) (anc : List Key) (pt : Bool) (ts r : List Token) (b : TB), okN anc pt n = true → eatN n ts = some r → At anc b →
    (∀ t ∈ ts, tame t = true) → (pt = false → b.onText = false) → ∃ b', ts.foldl feedT b = r.foldl feedT b' ∧ Adds [n] b b' ∧ ∀ t ∈ r, tame t = true
  | .text d, anc, pt, ts, r, b, h, he, hb, ht, hp => by
    simp only [okN, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    simp only [eatN] at he
    have := eatText_ok he
    subst this
    refine ⟨{ b with stk := addAll [.text d] b.stk }, ?_, ⟨rfl, .refl _, Nat.le_refl _, rfl, rfl⟩, fun t hm => ht t (List.mem_append_right _ hm)⟩
    rw [List.foldl_append, feed_all h.2 d b h.1.2 hb, text_node h.1.1.2 (at_stk hb) (hp h.1.1.1)]
  | .comment d, anc, pt, ts, r, b, h, he, hb, ht, hp => by
    simp only [eatN] at he
    split at he
    · split at he
      · rename_i e
        subst e; cases he
        refine ⟨{ b with stk := addAll [.comment d] b.stk }, ?_, ⟨rfl, .refl _, Nat.le_refl _, rfl, rfl⟩, fun t hm => ht t (List.mem_cons_of_mem _ hm)⟩
        simp only [List.foldl_cons, feedT, flush_id hb.pend, addTo_all]
      · cases he
    · cases he
  | .raw _, _, _, _, _, _, h, _, _, _, _ => by simp [okN] at h
  | .element ns m as ls cs, anc, pt, ts, r, b, h, he, hb, ht, hp => by
    simp only [okN, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := h
    simp only [eatN] at he
    split at he
    · rename_i n as' sc ts
      split at he
      · rename_i hx
        obtain ⟨rfl, hx⟩ := hx
        have htt : ∀ t ∈ ts, tame t = true := fun t hm => ht t (List.mem_cons_of_mem _ hm)
        split at he
        · rename_i hem
          cases he
          rw [ite_eq_left hem] at h4
          simp only [Bool.and_eq_true, List.isEmpty_iff] at h4
          obtain ⟨hv, rfl⟩ := h4
          refine ⟨{ b with stk := addAll [.element ns m as [] []] b.stk }, ?_, ⟨rfl, .refl _, Nat.le_refl _, rfl, rfl⟩, htt⟩
          rw [List.foldl_cons, feed_tag hb h1 hx (fun _ => empty_html hem), ite_eq_left hem]
          cases empty_html hem
          simp only [TB.leaf, Bool.false_and, Bool.false_eq_true, ite_false, voidEl, addTo_all]
        · rename_i hem
          rw [ite_eq_right hem] at h4
          split at he
          · rename_i hsc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc
            obtain ⟨rfl, hns⟩ := hsc
            split at he
            · rename_i hcs
              cases he
              have : cs = [] := by simpa using hcs
              subst this
              refine ⟨(opened ns m as b).pop, ?_, fine_plain hb hns, htt⟩
              rw [List.foldl_cons, feed_start hb h1, start_self hb h1 hns, hx]
            · cases he
          · rename_i hsc
            split at he
            · rename_i n' ts' heat
              split at he
              · rename_i hn'
                cases he
                subst hn'
                have hsc' : sc = true → ns = .html := fun e => by
                  rw [e] at hsc; simpa using hsc
                have ho := opened_stk ns m as b
                have hot : (opened ns m as b).onText = false := by simp [TB.onText, ho.1, headIsText]
                have hhead := ht _ List.mem_cons_self
                have hokL : okL ((ns, m) :: anc) false cs = true := by
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
                  have h4 := h4.2
                  split at h4
                  · rename_i hto
                    exfalso
                    cases only_html hto
                    have hl := (okStart_html h1).1
                    rw [hl] at hhead
                    have hhead : lexAfter m (.html, m) = .st .data := of_decide_eq_true hhead
                    have hf : ∀ n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp", "title", "textarea"], lexAfter n (.html, n) ≠ .st .data := by decide
                    have hm : m ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp", "title", "textarea"] := by
                      rcases only_names hto with h | rfl | rfl
                      · have : ∀ n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp"],
                          n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp", "title", "textarea"] := by decide
                        exact this m h
                      · decide
                      · decide
                    exact hf m hm hhead
                  · simp only [Bool.and_eq_true] at h4; exact h4.2
                obtain ⟨b1, e1, a1, t1⟩ := eatL_ok cs _ false ts _ (opened ns m as b) hokL heat (open_at hb h1 as) htt (fun _ => hot)
                have hp1 : b1.pend = [] := a1.pend.trans (ho.2.2.trans hb.pend)
                have hfin := finish_ok hb h1 (by simpa using hem) (inside_of a1) (b1.stk.length + 2)
                refine ⟨finish (lowerS m) (b1.stk.length + 2 + 1) b1, ?_, ?_, fun t hm => t1 t (List.mem_cons_of_mem _ hm)⟩
                · rw [List.foldl_cons, feed_tag hb h1 hx hsc', ite_eq_right hem, e1, List.foldl_cons, feedT, flush_id hp1]
                · have := hfin; unfold Closed at this; rwa [List.reverse_reverse] at this
              · cases he
            · cases he
      · cases he
    · cases he

theorem eatL_ok : ∀ (ns : List (DNode Unit)) (anc : List Key) (pt : Bool) (ts r : List Token) (b : TB), okL anc pt ns = true → eatL ns ts = some r → At anc b →
    (∀ t ∈ ts, tame t = true) → (pt = false → b.onText = false) → ∃ b', ts.foldl feedT b = r.foldl feedT b' ∧ Adds ns b b' ∧ ∀ t ∈ r, tame t = true
  | [], anc, pt, ts, r, b, _, he, _, ht, _ => by cases he; exact ⟨b, rfl, .refl b, ht⟩
  | n :: ns, anc, pt, ts, r, b, h, he, hb, ht, hp => by
    simp only [okL, Bool.and_eq_true] at h
    simp only [eatL] at he
    split at he
    · rename_i ts1 h1
      obtain ⟨b1, e1, a1, t1⟩ := eatN_ok n anc pt ts ts1 b h.1 h1 hb ht hp
      obtain ⟨b2, e2, a2, t2⟩ := eatL_ok ns anc _ ts1 r b1 h.2 he (hb.adds a1) t1 (onText_adds a1 hp)
      exact ⟨b2, e1.trans e2, a1.trans a2, t2⟩
    · cases he
end

/-! ## The String of an `{@html}` tag -/

/-- The data state. -/
def isData : Lx → Bool
  | .st .data => true
  | _ => false

theorem isData_eq {l : Lx} (h : isData l = true) : l = .st .data := by
  cases l with
  | st s => cases s <;> first | rfl | cases h
  | _ => cases h

/-- The character completes the start of a CDATA section, which depends on the element around it. -/
def isCdata : Lx → Char → Bool
  | .decl buf, c | .decl2 buf, c => decide (buf ++ [c] = "[CDATA[".toList)
  | _, _ => false

theorem lex_fo {l : Lx} {c : Char} (h : isCdata l c = false) (fo : Bool) : lex fo l c = lex false l c := by
  have key : ∀ buf : Str, buf ++ [c] ≠ "[CDATA[".toList → declStep fo buf c = declStep false buf c := fun buf hb => by
    simp only [declStep, decide_eq_false hb, Bool.false_and]
  cases l with
  | decl buf => exact key buf (of_decide_eq_false h)
  | decl2 buf => exact key buf (of_decide_eq_false h)
  | st s =>
    cases s with
    | markup buf =>
      simp only [lex, unusual]
      split
      · split
        · exact key [] (fun e => by have := congrArg List.length e; simp at this)
        · rfl
      · rfl
    | _ => rfl
  | _ => rfl

/-- After a start tag the tokenizer is in the data state. -/
def calm (r : Lx × List Token) : Bool := match r.2.getLast? with
  | some (.startTag _ _ _) => isData r.1
  | _ => true

/-- The tokens of a String from a state, if they do not depend on the tree: a start tag leaves the tokenizer in the data state. -/
def lexes : Lx → Str → Option (Lx × List Token)
  | l, [] => some (l, [])
  | l, c :: s =>
    let r := lex false l c
    if isCdata l c || !calm r then none
    else (lexes r.1 s).map fun q => (q.1, r.2 ++ q.2)

/-- With these tokens the tokenizer does not depend on the tree, whichever of its states they come from. -/
theorem go_lexes : ∀ (s : Str) (l l' : Lx) (ts : List Token) (b : TB), lexes l s = some (l', ts) → ts.all tame = true → go ⟨l, b⟩ s = ⟨l', ts.foldl feedT b⟩
  | [], _, _, _, _, h, _ => by cases h; rfl
  | c :: s, l, l', ts, b, h, ht => by
    simp only [lexes] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false] at hc
      obtain ⟨hc, hl⟩ := hc
      obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      rw [List.all_append, Bool.and_eq_true] at ht
      have hp : pstep ⟨l, b⟩ c = ⟨(lex false l c).1, (lex false l c).2.foldl feedT b⟩ := by
        simp only [pstep, lex_fo hc]
        congr 1
        unfold calm at hl
        unfold PS.after
        split
        · rename_i n as sc e
          rw [e] at hl
          have h1 : tame (.startTag n as sc) = true := List.all_eq_true.mp ht.1 _ (List.mem_of_getLast? e)
          rw [after_tame (of_decide_eq_true h1)]
          exact (isData_eq hl).symm
        · rfl
      show go (pstep _ c) s = _
      rw [hp, go_lexes s _ _ _ _ hq ht.2, List.foldl_append]

/-- The tokens of the String are those of the nodes. -/
def sameTokens (X : List (DNode Unit)) (v : Str) : Bool := match lexes (.st .data) v with
  | some (l, ts) => isData l && ts.all tame && decide (eatL X ts = some [])
  | none => false

/-- **The String of an `{@html}` tag gives the same nodes in the page and on their own**: `htmlNodes` are the nodes that the client creates. -/
def htmlOK (anc : List Key) (ns : Ns) (v : Str) : Bool :=
  let X := htmlNodes ns v
  okL anc false X && !v.contains '\r' && (decide (v = serList X) || sameTokens X v)

/-- The server output of an `{@html}` tag: two comments with the String between them. -/
theorem Reads.html {anc : List Key} {ns : Ns} {v o c : Str} (h : htmlOK anc ns v = true) (ho : commentOK o = true) (hc : commentOK c = true) (pt : Bool) :
    Reads anc pt [.comment o, .raw v, .comment c] (.comment o :: htmlNodes ns v ++ [.comment c]) := by
  simp only [htmlOK, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have r1 := Reads.comment (anc := anc) ho pt
  have r2 := Reads.comment (anc := anc) hc (endsText false (htmlNodes ns v))
  have hx : serList [(.comment o : DNode Unit), .raw v, .comment c] = serList [(.comment o : DNode Unit)] ++ (v ++ serList [(.comment c : DNode Unit)]) := by
    simp [serList, serNode]
  refine ⟨?_, by rw [hx]; simp [ser_one, serNode], by rw [hx]; simp [ser_one, serNode], fun b hb hp => ?_⟩
  · rw [hx]; simp only [List.mem_append, not_or]; exact ⟨r1.cr, by simpa using h2, r2.cr⟩
  · obtain ⟨b1, e1, a1⟩ := r1.run b hb hp
    have hb1 := hb.adds a1
    have hp1 : (false = false → b1.onText = false) := fun _ => onText_adds a1 hp rfl
    have : ∃ b2, go ⟨.st .data, b1⟩ v = ⟨.st .data, b2⟩ ∧ Adds (htmlNodes ns v) b1 b2 := by
      rcases h3 with h3 | h3
      · have := (okL_reads _ _ _ h1).run b1 hb1 hp1
        rwa [← h3] at this
      · unfold sameTokens at h3
        split at h3
        case h_2 => cases h3
        rename_i l ts hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        obtain ⟨⟨g1, g2⟩, g3⟩ := h3
        obtain ⟨b2, e2, a2, -⟩ := eatL_ok _ anc false _ [] b1 h1 g3 hb1 (List.all_eq_true.mp g2) hp1
        refine ⟨b2, ?_, a2⟩
        rw [go_lexes v _ _ _ b1 hl g2, isData_eq g1, e2]; rfl
    obtain ⟨b2, e2, a2⟩ := this
    obtain ⟨b3, e3, a3⟩ := r2.run b2 (hb1.adds a2) (onText_adds a2 hp1)
    exact ⟨b3, by rw [hx, go_append, e1, go_append, e2, e3], by simpa using a1.trans (a2.trans a3)⟩

/-! ## A whole input -/

theorem closeStk_one (f : Fr) : closeStk [f] = f.kids.reverse := by simp [closeStk, popN, Pkg00Front28.pop]

/-- **What is read back is what the parser makes of the text** as the content of the element `k`. -/
theorem Reads.parse {k : Key} {A F : List (DNode Unit)} (h : Reads [k] false A F) (hk : isH "form" k = false) (ht : isH "template" k = false) : parseIn k (serList A) = F := by
  have hb : At [k] (init k) := by
    refine ⟨rfl, by simp, rfl, by simp [init, hk], by simp [ht], ?_, ?_⟩
    · intro f hf; have : f = ⟨0, k.1, k.2, [], [], false, [], []⟩ := by simpa [init] using hf
      subst this; exact Nat.zero_lt_one
    · intro i n as he; cases he
  obtain ⟨b, e, a⟩ := h.run _ hb (fun _ => rfl)
  have hs : b.stk = [⟨0, k.1, k.2, [], F.reverse, false, [], []⟩] := by rw [a.stk]; simp [init, addAll]
  have hp : b.pend = [] := a.pend
  unfold parseIn
  rw [normNL_id _ h.cr, e]
  simp only [PS.close, lexEnd, eof, List.foldl_nil, flush_id hp, hs, closeStk_one, List.reverse_reverse]

end SvelteSSR.Pkg00Front28
