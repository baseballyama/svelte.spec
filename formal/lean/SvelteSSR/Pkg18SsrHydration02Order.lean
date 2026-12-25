/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the parts of the `head` and their order
  (ssr.output.order), the order of the output of the nodes of a template, and why the output is fixed once
  it is produced (ssr.single-pass).
-/
import SvelteSSR.Pkg18SsrHydration02Head

namespace SvelteSSR.Pkg18SsrHydration02

open SvelteRender (Ns)

set_option linter.unusedSimpArgs false

/-! ## The output of a fragment -/

/-- **The output of a fragment is the outputs of its nodes, in order** (ssr.output.order,
    ssr.single-pass). The output `a` of a node is produced before the nodes after it are rendered, in the
    state `s1`, and nothing that they do changes it: `a` is in front of their output `b`, in the body and
    in the head, and the title of `b`, if it has one, replaces the one of `a`. -/
theorem rFrag_out (C : Cfg) (env : Env) (q : Pos) (i : Nat) (n : Node) (rest : Frag) (s s' : St) (o : Out)
    (h : rFrag C env q i (.cons n rest) s = (.ok o, s')) :
    ∃ a b s1, rNode C env (q ++ [i]) n s = (.ok a, s1) ∧ rFrag C env q (i + 1) rest s1 = (.ok b, s') ∧
      o.main = a.main ++ b.main ∧ o.head = a.head ++ b.head ∧ o.title = (b.title <|> a.title) := by
  unfold rFrag at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨a, s1, h1, h⟩ := bind_ok_inv h
  obtain ⟨b, s2, h2, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := pure_inv h
  exact ⟨a, b, s1, h1, h2, rfl, rfl, rfl⟩

/-- The content of a `svelte:head` element goes to the head, at the place of the element
    (ssr.output.order part 2), and its title is the title so far (part 3). -/
theorem rNode_head_out (C : Cfg) (env : Env) (hh : env.inHead = false) (q : Pos) (f : Frag) (s s' : St) (o : Out)
    (h : rNode C env q (.head f) s = (.ok o, s')) :
    ∃ a s1, rFrag C { env with inHead := true } (q ++ [1]) 0 f (s.emit (.head env.path)) = (.ok a, s1) ∧
      s' = s1.emit (.headOut (serList (a.main ++ a.head)) (a.title.map serNode)) ∧
      o.main = [] ∧ o.head = a.main ++ a.head ∧ o.title = a.title := by
  unfold rNode at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok_inv h
  obtain ⟨a, s2, h2, h⟩ := bind_ok_inv h
  obtain ⟨_, s3, h3, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := pure_inv h
  have h1 : ((Except.ok () : Except Err Unit), s.emit (.head env.path)) = _ := h1
  cases h1
  simp only [endHead, hh, Bool.false_eq_true, ite_false, emit, Prod.mk.injEq, true_and] at h3
  exact ⟨a, s2, h2, h3.symm, by simp [headOut, hh]⟩

/-! ## The result of a render -/

theorem render_ok_completion {C : Cfg} {o : Opts} {c : Comp} {w : World} {r : Res}
    (h : (render C o c w).1 = .ok r) : (completion C o c w).1 = .ok r := by
  rcases hc : (completion C o c w).1 with e | r'
  · rw [render_error_eq hc] at h; simp at h
  · rw [render_ok_eq hc] at h
    simp only at h
    split at h
    · simp at h
    · exact h

/-- **The HTML does not change afterwards** (ssr.single-pass): what the `onDestroy` callbacks do to the
    state after the content was rendered has no effect on the result, which is the one that the content and
    the serialization gave. -/
theorem result_fixed (C : Cfg) (o : Opts) (c : Comp) (w : World) (r : Res)
    (h : (render C o c w).1 = .ok r) : (completion C o c w).1 = .ok r ∧
      ∃ out, (content C o c w).1 = .ok out ∧ r.body = out.main := by
  have hc := render_ok_completion h
  refine ⟨hc, ?_⟩
  unfold completion at hc
  rcases hk : content C o c w with ⟨_ | out, s⟩
  · rw [hk] at hc; simp at hc
  · rw [hk] at hc
    simp only at hc
    split at hc
    · simp only [Except.ok.injEq] at hc; subst hc; exact ⟨out, rfl, rfl⟩
    · simp at hc

theorem serialize_script_shape {Z : Hydratable.Ser Val String} {t : Hydratable.Table Val String} {e : DN}
    (h : (Hydratable.serializeHydratables Z [] false t).2 = .ok (some e)) :
    e = Hydratable.scriptElem Z [] false t := by
  unfold Hydratable.serializeHydratables at h
  split at h
  · simp at h
  · simp only at h
    split at h
    · simp at h
    · simpa using h.symm

/-- **The parts of the `head`** (ssr.output.order): in this order, the `script` element of the hydratable
    values, which only async mode adds; the content of the `svelte:head` elements; the last title, a
    `title` element; and a `style` element for each component compiled with `css: "injected"`, one per
    component. -/
theorem head_parts (C : Cfg) (o : Opts) (c : Comp) (w : World) (r : Res) (h : (render C o c w).1 = .ok r) :
    ∃ sc out, (content C o c w).1 = .ok out ∧
      r.head = sc.toList ++ out.head ++ out.title.toList ++
        (Head.dedupFirst (content C o c w).2.styles).map styleDN ∧
      (∀ e, sc = some e → C.mode = .async ∧ ∃ as d, e = .element .html "script".toList as [] [.text d]) ∧
      (∀ t, out.title = some t → IsTitle t) := by
  have hc := render_ok_completion h
  unfold completion at hc
  rcases hk : content C o c w with ⟨_ | out, s⟩
  · rw [hk] at hc; simp at hc
  · rw [hk] at hc
    simp only at hc
    split at hc
    · rename_i sc hs
      simp only [Except.ok.injEq] at hc
      subst hc
      refine ⟨sc, out, rfl, rfl, ?_, ?_⟩
      · rintro e rfl
        unfold serialize at hs
        split at hs
        · rename_i hm
          refine ⟨hm, ?_⟩
          split at hs
          · rename_i sc' he
            simp only [Except.ok.injEq] at hs
            subst hs
            exact ⟨_, _, serialize_script_shape he⟩
          · simp at hs
        · simp at hs
      · intro t ht
        unfold content at hk
        split at hk
        · rename_i out' _ s1 he
          simp only [Prod.mk.injEq, Except.ok.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact (rComp_head C c [] none false o.props [] _ _ _ he).1 t ht
        · simp at hk
    · simp at hc

/-! ## Parsing the head -/

/-- The elements that the head may have besides those of `safeNames`: a title, and the void elements
    `meta` and `link`. -/
def headNames : List Str := ["title", "meta", "link"].map String.toList

/-- A node of the head that can be parsed back: a serializable node (`wfNode`), or one of the elements
    `headNames`. The tokenizer of the model reads the content of a title as data; for the escaped text that
    server rendering writes this gives the same characters as the RCDATA state. -/
def topNode {L : Type} : DNode L → Bool
  | .element .html n as ls cs => wfNode .html (.element .html n as ls cs) ||
      (ls.isEmpty && headNames.contains n && attrsOK as && (if isVoid n then cs.isEmpty else wfList .html cs))
  | t => wfNode .html t

/-- A list of such nodes without adjacent text nodes. -/
def topList {L : Type} : List (DNode L) → Bool
  | [] => true
  | t :: ts => topNode t && topList ts && !(t.isText && headIsText ts)

theorem headNames_facts : ∀ n ∈ headNames, nameOKU n = true ∧ lowerS n = n ∧ isRaw n = false ∧ n ≠ preName ∧
    n ≠ svgName ∧ n ≠ mathName ∧ isParserVoid n = isVoid n := by decide

theorem topNode_cases {L : Type} (t : DNode L) (h : topNode t = true) : wfNode .html t = true ∨
    ∃ n as cs, t = .element .html n as [] cs ∧ n ∈ headNames ∧ attrsOK as = true ∧
      (if isVoid n then cs.isEmpty else wfList .html cs) = true := by
  unfold topNode at h
  split at h
  · rename_i n as ls cs
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact .inl h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at h
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
      exact .inr ⟨n, as, cs, rfl, h1, h2, h3⟩
  · exact .inl h

theorem steps_top {L : Type} (t : DNode L) (h : topNode t = true) :
    steps .data (serNode t) = (.data, toksNode t) := by
  rcases topNode_cases t h with h | ⟨n, as, cs, rfl, hn, ha, hc⟩
  · exact steps_node .html t h
  · obtain ⟨hU, hl, hr, hp, -, -, -⟩ := headNames_facts n hn
    have st := steps_startTag n as hU ha
    simp only [hl, hr, Bool.false_eq_true, ite_false] at st
    simp only [serNode, toksNode, voidIn, rawIn, hl, hr]
    by_cases hv : isVoid n = true
    · simp only [hv, ite_true, List.append_nil]; exact st
    · have hpre : preLF .html n cs = [] := by simp [preLF, hp]
      simp only [hv, ite_false, Bool.false_eq_true] at hc ⊢
      have he := steps_endTag n hU
      rw [hl] at he
      rw [hpre, List.append_assoc ([] ++ serList cs) ('<' :: '/' :: n) ['>'], List.nil_append]
      rw [steps_append_of st (steps_append_of (steps_list .html cs hc) he)]
      simp

theorem steps_topList {L : Type} : ∀ (ts : List (DNode L)), topList ts = true →
    steps .data (serList ts) = (.data, toksList ts)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [topList, Bool.and_eq_true] at h
    simp only [serList, toksList]
    exact steps_append_of (steps_top t h.1.1) (steps_topList ts h.1.2)

theorem feed_top {L : Type} (t : DNode L) (ks : List (DNode L)) (h : topNode t = true)
    (hk : t.isText = true → headIsText ks = false) :
    feed ⟨[⟨.html, [], [], ks⟩], false⟩ (toksNode t) = ⟨[⟨.html, [], [], t :: ks⟩], false⟩ := by
  rcases topNode_cases t h with h | ⟨n, as, cs, rfl, hn, ha, hc⟩
  · exact feed_node t .html [] [] ks [] h hk
  · obtain ⟨-, hl, hr, hp, h1, h2, h3⟩ := headNames_facts n hn
    simp only [toksNode, voidIn, rawIn, hl, hr]
    rw [feed_cons]
    have hs : feed1 (⟨[⟨.html, [], [], ks⟩], false⟩ : BSt L) (.startTag n as false) =
        if isVoid n then ⟨[⟨.html, [], [], .element .html n as [] [] :: ks⟩], false⟩
        else ⟨[⟨.html, n, as, []⟩, ⟨.html, [], [], ks⟩], false⟩ := by
      simp only [feed1, htmlMode, ite_true, startHtml, h1, h2, h3, ite_false]
      split
      · rfl
      · simp [hp]
    rw [hs]
    by_cases hv : isVoid n = true
    · simp only [hv, ite_true] at hc ⊢
      have : cs = [] := by simpa using hc
      subst this; rfl
    · have hpre : preLF .html n cs = [] := by simp [preLF, hp]
      simp only [hv, ite_false, Bool.false_eq_true] at hc ⊢
      rw [hpre, List.map_nil, List.nil_append, feed_append,
        feed_list cs .html n as [] _ hc (fun _ => rfl)]
      have he := feed_endTag (L := L) .html n as (cs.reverse ++ []) .html [] [] ks [] (fun _ => hl)
      rw [hl] at he
      rw [feed_cons, he]
      simp [feed_nil]

theorem feed_topList {L : Type} : ∀ (ts ks : List (DNode L)), topList ts = true →
    (headIsText ts = true → headIsText ks = false) →
    feed ⟨[⟨.html, [], [], ks⟩], false⟩ (toksList ts) = ⟨[⟨.html, [], [], ts.reverse ++ ks⟩], false⟩
  | [], _, _, _ => rfl
  | t :: ts, ks, h, hk => by
    simp only [topList, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [toksList]
    rw [feed_append, feed_top t ks h.1.1 hk, feed_topList ts (t :: ks) h.1.2 (fun ht => by
      simp only [headIsText]
      cases e : t.isText
      · rfl
      · simp [e, ht] at h)]
    simp

theorem cr_not_mem_top {L : Type} (t : DNode L) (h : topNode t = true) : '\r' ∉ serNode t := by
  rcases topNode_cases t h with h | ⟨n, as, cs, rfl, hn, ha, hc⟩
  · exact cr_not_mem_serNode .html t h
  · obtain ⟨hU, hl, hr, hp, -, -, -⟩ := headNames_facts n hn
    have hn := cr_not_mem_name n hU
    have hat := cr_not_mem_serAttrs as ha
    have hpre : preLF .html n cs = [] := by simp [preLF, hp]
    simp only [serNode, voidIn, rawIn, hr, hpre]
    intro hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hm
    by_cases hv : isVoid n = true
    · simp_all
    · simp only [hv, ite_false, Bool.false_eq_true] at hc hm
      have h1 := cr_not_mem_serList _ cs hc
      simp_all

theorem cr_not_mem_topList {L : Type} : ∀ (ts : List (DNode L)), topList ts = true → '\r' ∉ serList ts
  | [], _ => by simp [serList]
  | t :: ts, h => by
    simp only [topList, Bool.and_eq_true] at h
    simp only [serList, List.mem_append, not_or]
    exact ⟨cr_not_mem_top t h.1.1, cr_not_mem_topList ts h.1.2⟩

/-- Parsing the serialization of nodes of the head gives these nodes. -/
theorem parse_top {L : Type} (ts : List (DNode L)) (h : topList ts = true) : parseHtml (serList ts) = ts := by
  unfold parseHtml run
  rw [normNL_id _ (cr_not_mem_topList ts h), steps_topList ts h]
  simp only [eof, List.append_nil]
  rw [feed_topList ts [] h (fun _ => rfl)]
  simp [closeAll]

/-- **The order of the parts in the `head` String** (ssr.output.order). When the nodes of the head can be
    parsed back (`topList`), a user agent that parses the `head` property of the render result gets the
    `script` element of the hydratable values, the content of the `svelte:head` elements, the last title,
    and the `style` elements, in this order. -/
theorem head_order (C : Cfg) (o : Opts) (c : Comp) (w : World) (r : Res) (h : (render C o c w).1 = .ok r)
    (ht : topList r.head = true) :
    ∃ sc out, (content C o c w).1 = .ok out ∧
      parseHtml (Key.get r .head).toList = sc.toList ++ out.head ++ out.title.toList ++
        (Head.dedupFirst (content C o c w).2.styles).map styleDN ∧
      (∀ e, sc = some e → C.mode = .async ∧ ∃ as d, e = .element .html "script".toList as [] [.text d]) ∧
      (∀ t, out.title = some t → IsTitle t) := by
  obtain ⟨sc, out, h1, h2, h3, h4⟩ := head_parts C o c w r h
  refine ⟨sc, out, h1, ?_, h3, h4⟩
  rw [← h2, Key.get, String.toList_ofList]
  exact parse_top _ ht

end SvelteSSR.Pkg18SsrHydration02
