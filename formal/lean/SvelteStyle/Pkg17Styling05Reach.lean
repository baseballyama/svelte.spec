/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: the elements that the selector analysis visits are
  elements of the component (sec-css-analysis-template). AncestorElements, DescendantElements and
  PossibleElementSiblings lead from an element of a template to elements of the same template
  (`ancestors_in`, `descendants_in`, `siblings_in`), so that what the analysis finds "for some element" is
  found for one of `elements t`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullCommand

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle

/-- The node `n` is in the template `t` at the place that `c` describes (sec-css-analysis-template). -/
def Placed (t : List Node) (n : Node) : List TFrame → Prop
  | [] => n = .root t
  | f :: rest => f.nodes[f.idx]? = some n ∧ Placed t f.owner rest

/-- `e` is an element of the template `t`, at its place (sec-css-analysis-template). -/
def InT (t : List Node) (e : TRef) : Prop := Placed t e.node e.ctx ∧ e.node.isElement = true

theorem get_tail {α : Type} {l : List α} {j : Nat} {m : α} {ms : List α} (h : l.drop j = m :: ms) :
    l[j]? = some m ∧ l.drop (j + 1) = ms := by
  constructor
  · rw [← List.head?_drop, h]; rfl
  · rw [← List.tail_drop, h]; rfl

section
variable {t : List Node}

/-! ## Descendants -/

mutual

theorem descNode_in (adj : Bool) (c : List TFrame) : ∀ n : Node, Placed t n c → ∀ e ∈ descNode adj c n, InT t e
  | .el i g as k, h => by
    intro e he
    rw [descNode, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨h, rfl⟩
    · split at he
      · simp at he
      · exact descFrag_in adj (.el i g as k) 0 c h k 0 (by simp [Node.frag, Node.frags]) e he
  | .dyn i g as k, h => by
    intro e he
    rw [descNode, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨h, rfl⟩
    · split at he
      · simp at he
      · exact descFrag_in adj (.dyn i g as k) 0 c h k 0 (by simp [Node.frag, Node.frags]) e he
  | .cond fs p, h => by
    intro e he
    rw [descNode] at he
    exact descFrags_in adj (.cond fs p) c h fs 0 (by simp [Node.frags]) e he
  | .each b a p, h => by
    intro e he
    rw [descNode, List.mem_append] at he
    rcases he with he | he
    · exact descFrag_in adj (.each b a p) 0 c h b 0 (by simp [Node.frag, Node.frags]) e he
    · exact descOpt_in adj (.each b a p) c h 1 a (by simp [Node.frags]) e he
  | .comp k, h => by
    intro e he
    rw [descNode] at he
    exact descFrag_in adj (.comp k) 0 c h k 0 (by simp [Node.frag, Node.frags]) e he
  | .root k, h => by
    intro e he
    rw [descNode] at he
    exact descFrag_in adj (.root k) 0 c h k 0 (by simp [Node.frag, Node.frags]) e he
  | .html, h => by intro e he; simp [descNode] at he
  | .text, h => by intro e he; simp [descNode] at he

theorem descFrags_in (adj : Bool) (n : Node) (c : List TFrame) (h : Placed t n c) : ∀ (fs : List (Option (List Node))) (i : Nat),
    n.frags.drop i = fs → ∀ e ∈ descFrags adj n c i fs, InT t e
  | [], i, _ => by intro e he; simp [descFrags] at he
  | f :: fs, i, hd => by
    intro e he
    rw [descFrags, List.mem_append] at he
    obtain ⟨h1, h2⟩ := get_tail hd
    rcases he with he | he
    · exact descOpt_in adj n c h i f h1 e he
    · exact descFrags_in adj n c h fs (i + 1) h2 e he

theorem descOpt_in (adj : Bool) (n : Node) (c : List TFrame) (h : Placed t n c) (i : Nat) : ∀ (f : Option (List Node)),
    n.frags[i]? = some f → ∀ e ∈ descOpt adj n c i f, InT t e
  | none, _ => by intro e he; simp [descOpt] at he
  | some f, hf => by
    intro e he
    rw [descOpt] at he
    exact descFrag_in adj n i c h f 0 (by simp [Node.frag, hf]) e he

theorem descFrag_in (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) (h : Placed t o c) : ∀ (ms : List Node) (j : Nat),
    (o.frag fi).drop j = ms → ∀ e ∈ descFrag adj o fi c j ms, InT t e
  | [], j, _ => by intro e he; simp [descFrag] at he
  | m :: ms, j, hd => by
    intro e he
    rw [descFrag, List.mem_append] at he
    obtain ⟨h1, h2⟩ := get_tail hd
    rcases he with he | he
    · exact descNode_in adj (⟨o, fi, j⟩ :: c) m ⟨h1, h⟩ e he
    · exact descFrag_in adj o fi c h ms (j + 1) h2 e he

end

/-- DescendantElements stays in the template (sec-descendantelements). -/
theorem descendants_in {e : TRef} (h : InT t e) (adj : Bool) : ∀ d ∈ descendantElements e adj, InT t d :=
  descFrag_in adj e.node 0 e.ctx h.1 _ 0 rfl

/-- AncestorElements stays in the template (sec-ancestorelements). -/
theorem ancestors_in (adj : Bool) : ∀ (c : List TFrame) (n : Node), Placed t n c → ∀ a ∈ ancestorElements c adj, InT t a
  | [], _, _ => by intro a ha; simp [ancestorElements] at ha
  | f :: rest, n, h => by
    intro a ha
    rw [ancestorElements] at ha
    split at ha
    · rename_i hel
      split at ha
      · simp only [List.mem_singleton] at ha; subst ha; exact ⟨h.2, hel⟩
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨h.2, hel⟩
        · exact ancestors_in adj rest _ h.2 a ha
    · exact ancestors_in adj rest _ h.2 a ha

/-! ## The analyzed elements -/

mutual

theorem nodeElems_desc (c : List TFrame) : ∀ n : Node, nodeElems c n = descNode false c n
  | .el _ _ _ k => by rw [nodeElems, descNode, fragElems_desc]; simp
  | .dyn _ _ _ k => by rw [nodeElems, descNode, fragElems_desc]; simp
  | .cond fs _ => by rw [nodeElems, descNode, fragsElems_desc]
  | .each b a _ => by rw [nodeElems, descNode, fragElems_desc, optElems_desc]
  | .comp k => by rw [nodeElems, descNode, fragElems_desc]
  | .root k => by rw [nodeElems, descNode, fragElems_desc]
  | .html => by simp [nodeElems, descNode]
  | .text => by simp [nodeElems, descNode]

theorem fragsElems_desc (n : Node) (c : List TFrame) : ∀ (fs : List (Option (List Node))) (i : Nat),
    fragsElems n c i fs = descFrags false n c i fs
  | [], _ => by simp [fragsElems, descFrags]
  | f :: fs, i => by rw [fragsElems, descFrags, optElems_desc, fragsElems_desc]

theorem optElems_desc (n : Node) (c : List TFrame) (i : Nat) : ∀ (f : Option (List Node)),
    optElems n c i f = descOpt false n c i f
  | none => by simp [optElems, descOpt]
  | some f => by rw [optElems, descOpt, fragElems_desc]

theorem fragElems_desc (o : Node) (fi : Nat) (c : List TFrame) : ∀ (ms : List Node) (j : Nat),
    fragElems o fi c j ms = descFrag false o fi c j ms
  | [], _ => by simp [fragElems, descFrag]
  | m :: ms, j => by rw [fragElems, descFrag, nodeElems_desc, fragElems_desc]

end

theorem descFrag_mem (o : Node) (fi : Nat) (c : List TFrame) : ∀ (ms : List Node) (j i : Nat) (n : Node), ms[i]? = some n →
    ∀ e ∈ descNode false (⟨o, fi, j + i⟩ :: c) n, e ∈ descFrag false o fi c j ms
  | [], _, _, _, h => by simp at h
  | m :: ms, j, 0, n, h => by
    intro e he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [descFrag]; exact List.mem_append_left _ he
  | m :: ms, j, i + 1, n, h => by
    intro e he
    rw [descFrag]
    refine List.mem_append_right _ (descFrag_mem o fi c ms (j + 1) i n (by simpa using h) e ?_)
    rwa [show j + 1 + i = j + (i + 1) by omega]

theorem descFrags_mem (n : Node) (c : List TFrame) : ∀ (fs : List (Option (List Node))) (j i : Nat) (f : List Node),
    fs[i]? = some (some f) → ∀ e ∈ descFrag false n (j + i) c 0 f, e ∈ descFrags false n c j fs
  | [], _, _, _, h => by simp at h
  | g :: fs, j, 0, f, h => by
    intro e he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [descFrags, descOpt]; exact List.mem_append_left _ he
  | g :: fs, j, i + 1, f, h => by
    intro e he
    rw [descFrags]
    refine List.mem_append_right _ (descFrags_mem n c fs (j + 1) i f (by simpa using h) e ?_)
    rwa [show j + 1 + i = j + (i + 1) by omega]

/-- What is visited in a node of a fragment is visited in the owner of the fragment
    (sec-css-analysis-template). -/
theorem descNode_up (f : TFrame) (c : List TFrame) (n : Node) (h : f.nodes[f.idx]? = some n) :
    ∀ e ∈ descNode false (f :: c) n, e ∈ descNode false c f.owner := by
  intro e he
  obtain ⟨o, fi, j⟩ := f
  have h : (o.frag fi)[j]? = some n := h
  have key : ∀ ms, o.frag fi = ms → e ∈ descFrag false o fi c 0 ms := by
    intro ms hms
    exact descFrag_mem o fi c ms 0 j n (by rw [← hms]; exact h) e (by rwa [Nat.zero_add])
  have one : ∀ k, o.frags = [some k] → e ∈ descFrag false o 0 c 0 k := by
    intro k hk
    cases fi with
    | zero => exact key k (by simp [Node.frag, hk])
    | succ fi => simp [Node.frag, hk] at h
  cases o with
  | el _ _ _ k => rw [descNode]; exact List.mem_cons_of_mem _ (by simpa using one k rfl)
  | dyn _ _ _ k => rw [descNode]; exact List.mem_cons_of_mem _ (by simpa using one k rfl)
  | comp k => rw [descNode]; exact one k rfl
  | root k => rw [descNode]; exact one k rfl
  | cond fs p =>
    rw [descNode]
    cases hf : fs[fi]? with
    | none => simp [Node.frag, Node.frags, hf] at h
    | some g =>
      cases g with
      | none => simp [Node.frag, Node.frags, hf] at h
      | some g => exact descFrags_mem _ c fs 0 fi g hf e (by rw [Nat.zero_add]; exact key g (by simp [Node.frag, Node.frags, hf]))
  | each b a p =>
    rw [descNode, List.mem_append]
    match fi, h, key with
    | 0, h, key => exact Or.inl (key b (by simp [Node.frag, Node.frags]))
    | 1, h, key =>
      cases a with
      | none => simp [Node.frag, Node.frags] at h
      | some a => exact Or.inr (by rw [descOpt]; exact key a (by simp [Node.frag, Node.frags]))
    | fi + 2, h, key => simp [Node.frag, Node.frags] at h
  | html => simp [Node.frag, Node.frags] at h
  | text => simp [Node.frag, Node.frags] at h

/-- **The analyzed elements are the elements of the template** (sec-css-analysis-template). -/
theorem mem_elements (e : TRef) : e ∈ elements t ↔ InT t e := by
  rw [elements, nodeElems_desc]
  constructor
  · exact descNode_in false [] (.root t) rfl e
  · rintro ⟨h, hel⟩
    have up : ∀ (c : List TFrame) (n : Node), Placed t n c → ∀ x ∈ descNode false c n, x ∈ descNode false [] (.root t) := by
      intro c
      induction c with
      | nil => intro n h x hx; rw [← show n = .root t from h]; exact hx
      | cons f c ih => intro n h x hx; exact ih f.owner h.2 x (descNode_up f c n h.1 x hx)
    refine up e.ctx e.node h e ?_
    obtain ⟨n, c⟩ := e
    cases n <;> first | (rw [descNode]; exact List.mem_cons_self) | simp [Node.isElement] at hel

/-! ## Siblings -/

/-- The elements among the entries of a mapping of PossibleElementSiblings are elements of the template
    (sec-possibleelementsiblings). -/
def EntriesIn (t : List Node) (l : List Entry) : Prop := ∀ e b, ((.el e, b) : Entry) ∈ l → InT t e

theorem entries_append {a b : List Entry} (ha : EntriesIn t a) (hb : EntriesIn t b) : EntriesIn t (a ++ b) := by
  intro e x h
  rcases List.mem_append.mp h with h | h
  · exact ha e x h
  · exact hb e x h

theorem entries_nil : EntriesIn t [] := by intro e b h; simp at h

theorem entries_probably {a : List Entry} (ha : EntriesIn t a) : EntriesIn t (allProbably a) := by
  intro e x h
  simp only [allProbably, List.mem_map, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨s, b, h, rfl, _⟩ := h
  exact ha e b h

theorem entries_ite {p : Prop} [Decidable p] {a b : List Entry} (ha : EntriesIn t a) (hb : EntriesIn t b) :
    EntriesIn t (if p then a else b) := by split <;> assumption

theorem entries_comp {b : Bool} {a : List Entry} (ha : EntriesIn t a) : EntriesIn t ((.comp, b) :: a) := by
  intro e x h
  rcases List.mem_cons.mp h with h | h
  · simp at h
  · exact ha e x h

theorem entries_el {e : TRef} {b : Bool} (h : InT t e) : EntriesIn t [(.el e, b)] := by
  intro e' x h'
  simp only [List.mem_singleton, Prod.mk.injEq, Sib.el.injEq] at h'
  rw [h'.1]; exact h

mutual

theorem nestedFrags_in (dir : Dir) (adj : Bool) (n : Node) (c : List TFrame) (h : Placed t n c) :
    ∀ (fs : List (Option (List Node))) (i : Nat), n.frags.drop i = fs → EntriesIn t (ZeroFix.nestedFragsFix dir adj n c i fs).1
  | [], i, _ => by rw [ZeroFix.nestedFragsFix]; exact entries_nil
  | f :: fs, i, hd => by
    obtain ⟨h1, h2⟩ := get_tail hd
    rw [ZeroFix.nestedFragsFix]
    exact entries_append (nestedOpt_in dir adj n c h i f h1) (nestedFrags_in dir adj n c h fs (i + 1) h2)
  termination_by structural x => x

theorem nestedOpt_in (dir : Dir) (adj : Bool) (n : Node) (c : List TFrame) (h : Placed t n c) (i : Nat) :
    ∀ (f : Option (List Node)), n.frags[i]? = some f → EntriesIn t (ZeroFix.nestedOptFix dir adj n c i f).1
  | none, _ => by rw [ZeroFix.nestedOptFix]; exact entries_nil
  | some f, hf => by
    have hd : (n.frag i).drop 0 = f := by simp [Node.frag, hf]
    rw [ZeroFix.nestedOptFix.eq_def]
    cases dir with
    | fwd => exact scanFwd_in .fwd adj n i c h f 0 hd
    | bwd => exact scanBwd_in .bwd adj n i c h f 0 hd
  termination_by structural x => x

theorem scanFwd_in (dir : Dir) (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) (h : Placed t o c) :
    ∀ (ms : List Node) (j : Nat), (o.frag fi).drop j = ms → EntriesIn t (ZeroFix.scanFwdFix dir adj o fi c j ms).1
  | [], j, _ => by rw [ZeroFix.scanFwdFix]; exact entries_nil
  | m :: ms, j, hd => by
    obtain ⟨h1, h2⟩ := get_tail hd
    have i1 := scanOne_in dir adj (⟨o, fi, j⟩ :: c) m ⟨h1, h⟩
    have i2 := scanFwd_in dir adj o fi c h ms (j + 1) h2
    rw [ZeroFix.scanFwdFix]
    simp only
    split
    · exact i1
    · exact entries_append i1 i2
  termination_by structural x => x

theorem scanBwd_in (dir : Dir) (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) (h : Placed t o c) :
    ∀ (ms : List Node) (j : Nat), (o.frag fi).drop j = ms → EntriesIn t (ZeroFix.scanBwdFix dir adj o fi c j ms).1
  | [], j, _ => by rw [ZeroFix.scanBwdFix]; exact entries_nil
  | m :: ms, j, hd => by
    obtain ⟨h1, h2⟩ := get_tail hd
    have i1 := scanOne_in dir adj (⟨o, fi, j⟩ :: c) m ⟨h1, h⟩
    have i2 := scanBwd_in dir adj o fi c h ms (j + 1) h2
    rw [ZeroFix.scanBwdFix]
    simp only
    split
    · exact i2
    · exact entries_append i2 i1
  termination_by structural x => x

theorem scanOne_in (dir : Dir) (adj : Bool) (c : List TFrame) : ∀ n : Node, Placed t n c → EntriesIn t (ZeroFix.scanOneFix dir adj c n).1
  | .el i g as k, h => by rw [ZeroFix.scanOneFix.eq_def]; exact entries_el ⟨h, rfl⟩
  | .dyn i g as k, h => by rw [ZeroFix.scanOneFix.eq_def]; exact entries_el ⟨h, rfl⟩
  | .cond fs p, h => by
    have h1 := nestedFrags_in dir adj (.cond fs p) c h fs 0 rfl
    rw [ZeroFix.scanOneFix.eq_def]
    exact entries_ite h1 (entries_probably h1)
  | .each b a p, h => by
    have hd : (Node.frag (.each b a p) 0).drop 0 = b := by simp [Node.frag, Node.frags]
    have h2 := nestedOpt_in dir adj (.each b a p) c h 1 a rfl
    rw [ZeroFix.scanOneFix.eq_def]
    cases dir with
    | fwd =>
      have h1 := scanFwd_in .fwd adj (.each b a p) 0 c h b 0 hd
      exact entries_ite (entries_append h1 h2) (entries_probably (entries_append h1 h2))
    | bwd =>
      have h1 := scanBwd_in .bwd adj (.each b a p) 0 c h b 0 hd
      exact entries_ite (entries_append h1 h2) (entries_probably (entries_append h1 h2))
  | .comp k, h => by
    have hd : (Node.frag (.comp k) 0).drop 0 = k := by simp [Node.frag, Node.frags]
    rw [ZeroFix.scanOneFix.eq_def]
    cases dir with
    | fwd => exact entries_comp (entries_probably (scanFwd_in .fwd adj (.comp k) 0 c h k 0 hd))
    | bwd => exact entries_comp (entries_probably (scanBwd_in .bwd adj (.comp k) 0 c h k 0 hd))
  | .html, h => by rw [ZeroFix.scanOneFix.eq_def]; exact entries_comp entries_nil
  | .text, h => by rw [ZeroFix.scanOneFix.eq_def]; exact entries_nil
  | .root k, h => by rw [ZeroFix.scanOneFix.eq_def]; exact entries_nil
  termination_by structural x => x

end

theorem nestedFix_in (dir : Dir) (adj : Bool) (c : List TFrame) (n : Node) (h : Placed t n c) :
    EntriesIn t (ZeroFix.nestedFix dir adj c n) := by
  cases n with
  | cond fs p =>
    have h1 := nestedFrags_in dir adj (.cond fs p) c h fs 0 rfl
    exact entries_ite h1 (entries_probably h1)
  | each b a p =>
    have hd : (Node.frag (.each b a p) 0).drop 0 = b := by simp [Node.frag, Node.frags]
    have h2 := nestedOpt_in dir adj (.each b a p) c h 1 a rfl
    cases dir with
    | fwd =>
      have h1 := scanFwd_in .fwd adj (.each b a p) 0 c h b 0 hd
      exact entries_ite (entries_append h1 h2) (entries_probably (entries_append h1 h2))
    | bwd =>
      have h1 := scanBwd_in .bwd adj (.each b a p) 0 c h b 0 hd
      exact entries_ite (entries_append h1 h2) (entries_probably (entries_append h1 h2))
  | comp k =>
    have hd : (Node.frag (.comp k) 0).drop 0 = k := by simp [Node.frag, Node.frags]
    cases dir with
    | fwd =>
      have h1 := scanFwd_in .fwd adj (.comp k) 0 c h k 0 hd
      exact entries_ite h1 (entries_probably h1)
    | bwd =>
      have h1 := scanBwd_in .bwd adj (.comp k) 0 c h k 0 hd
      exact entries_ite h1 (entries_probably h1)
  | _ => exact entries_nil

theorem sibScan_in (dir : Dir) (adj : Bool) (f : TFrame) (rest : List TFrame) (ix : Nat → Nat) (h : Placed t f.owner rest) :
    ∀ (ns : List Node) (k : Nat), (∀ i n, ns[i]? = some n → f.nodes[ix (k + i)]? = some n) →
      EntriesIn t (ZeroFix.sibScanFix dir adj f rest ix k ns).1 := by
  intro ns
  induction ns with
  | nil => intro k _; rw [ZeroFix.sibScanFix]; exact entries_nil
  | cons n ns ih =>
    intro k hk
    have hp : Placed t n ({ f with idx := ix k } :: rest) := ⟨hk 0 n (by simp), h⟩
    have hrest := ih (k + 1) (fun i m hm => by
      have := hk (i + 1) m (by simpa using hm)
      rwa [show k + 1 + i = k + (i + 1) by omega])
    have go : ∀ (x : List Entry × Bool), EntriesIn t x.1 →
        EntriesIn t (if x.2 then (x.1, true) else (x.1 ++ (ZeroFix.sibScanFix dir adj f rest ix (k + 1) ns).1,
          (ZeroFix.sibScanFix dir adj f rest ix (k + 1) ns).2)).1 := by
      intro x hx
      split
      · exact hx
      · exact entries_append hx hrest
    rw [ZeroFix.sibScanFix.eq_def]
    cases n with
    | el i g as k' =>
      by_cases hs : hasSlotAttr as = true
      · simp only [hs, ↓reduceIte]; exact go ([], false) entries_nil
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact go ([(.el ⟨.el i g as k', _⟩, true)], adj) (entries_el ⟨hp, rfl⟩)
    | dyn i g as k' => exact go ([(.el ⟨.dyn i g as k', _⟩, false)], false) (entries_el ⟨hp, rfl⟩)
    | comp k' => exact go ((.comp, false) :: _, false) (entries_comp (nestedFix_in dir adj _ _ hp))
    | cond fs p => exact go (_, adj && hasDef _) (nestedFix_in dir adj _ _ hp)
    | each b a p => exact go (_, adj && hasDef _) (nestedFix_in dir adj _ _ hp)
    | html => exact go ([(.comp, false)], false) (entries_comp entries_nil)
    | text => exact go ([], false) entries_nil
    | root k' => exact go ([], false) entries_nil

/-- PossibleElementSiblings stays in the template (sec-possibleelementsiblings). -/
theorem siblings_in (dir : Dir) (adj : Bool) : ∀ (c : List TFrame) (n : Node), Placed t n c →
    EntriesIn t (ZeroFix.possibleSiblingsFix dir adj c)
  | [], _, _ => by rw [ZeroFix.possibleSiblingsFix]; exact entries_nil
  | f :: rest, n, h => by
    have ih := siblings_in dir adj rest f.owner h.2
    have hlt : f.idx < f.nodes.length := (List.getElem?_eq_some_iff.mp h.1).1
    have hscan : ∀ (ns : List Node) (ix : Nat → Nat), (∀ i n, ns[i]? = some n → f.nodes[ix (0 + i)]? = some n) →
        EntriesIn t (ZeroFix.sibScanFix dir adj f rest ix 0 ns).1 := fun ns ix h' => sibScan_in dir adj f rest ix h.2 ns 0 h'
    have fin : ∀ (x : List Entry × Bool), EntriesIn t x.1 → EntriesIn t (if x.2 then x.1 else
        match f.owner with
        | .comp _ => x.1 ++ ZeroFix.possibleSiblingsFix dir adj rest
        | .cond .. => x.1 ++ ZeroFix.possibleSiblingsFix dir adj rest
        | o@(.each ..) => x.1 ++ (if f.fi = 0 then ZeroFix.nestedFix dir adj rest o else []) ++ ZeroFix.possibleSiblingsFix dir adj rest
        | _ => x.1) := by
      intro x hx
      split
      · exact hx
      · split
        · exact entries_append hx ih
        · exact entries_append hx ih
        · rename_i ho
          exact entries_append (entries_append hx (entries_ite (nestedFix_in dir adj rest _ (ho ▸ h.2)) entries_nil)) ih
        · exact hx
    rw [ZeroFix.possibleSiblingsFix.eq_def]
    cases dir with
    | fwd =>
      refine fin _ (hscan f.after (fun k => f.idx + 1 + k) ?_)
      intro i m hm
      rw [TFrame.after, List.getElem?_drop] at hm
      rwa [Nat.zero_add]
    | bwd =>
      refine fin _ (hscan f.before (fun k => f.idx - 1 - k) ?_)
      intro i m hm
      have hi := (List.getElem?_eq_some_iff.mp hm).1
      rw [TFrame.before, List.length_reverse, List.length_take] at hi
      rw [TFrame.before, List.getElem?_reverse (by rw [List.length_take]; omega), List.length_take, Nat.min_eq_left (by omega),
        List.getElem?_take_of_lt (by omega)] at hm
      rwa [Nat.zero_add]

end

/-- The siblings that the analysis `P` finds are elements of the template (sec-possibleelementsiblings).
    It holds for the analysis that the executable runs (`sibsIn_fixZ`). -/
def SibsIn (P : AParams) (t : List Node) : Prop :=
  ∀ dir adj n c, Placed t n c → EntriesIn t (P.sib dir adj c)

theorem sibsIn_fixZ (lits : List (String × JsPrim)) (t : List Node) : SibsIn (AParams.fixZWith lits) t :=
  fun dir adj n c h => siblings_in dir adj c n h

end SvelteStyle.Pkg17Styling05
