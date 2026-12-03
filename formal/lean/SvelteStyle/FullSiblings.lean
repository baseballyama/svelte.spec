/-
  Annex D.8 (SvelteStyle): the corrected PossibleElementSiblings over-approximates the preceding
  siblings of the possible renders of templates made of elements and text
  (sec-possibleelementsiblings, sec-css-analysis-template), so `prune_sound_ext_fix` holds for
  sibling combinators on such templates without a hypothesis on the analysis
  (`prune_sound_flat`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullPrune

namespace SvelteStyle

/-! ## Templates made of elements and text -/

mutual

/-- A node of a template made of regular elements without a `slot` attribute and text
    (sec-css-analysis-template, sec-possibleelementsiblings step 2.a.i). -/
def flatNode : Node → Bool
  | .el _ _ as k => !hasSlotAttr as && flatList k
  | .text => true
  | _ => false

/-- A fragment made of regular elements without a `slot` attribute and text
    (sec-css-analysis-template). -/
def flatList : List Node → Bool
  | [] => true
  | n :: ns => flatNode n && flatList ns

end

/-- The node is a regular element (sec-css-analysis-template). -/
def isElB : Node → Bool
  | .el .. => true
  | _ => false

/-- The number of regular elements of a fragment (sec-css-analysis-template). -/
def cntEl (l : List Node) : Nat := (l.filter isElB).length

/-- The elements of a fragment `ms` of the fragment `fi` of `o`, the first node at index `j`, with
    their contexts (sec-css-analysis-template). -/
def refsFrom (o : Node) (fi : Nat) (c : List TFrame) : Nat → List Node → List TRef
  | _, [] => []
  | j, m :: ms => (if isElB m then [⟨m, ⟨o, fi, j⟩ :: c⟩] else []) ++ refsFrom o fi c (j + 1) ms

theorem flatList_mem : ∀ {l : List Node}, flatList l = true → ∀ x ∈ l, flatNode x = true
  | [], _, x, hx => by simp at hx
  | n :: ns, h, x, hx => by
    simp only [flatList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact flatList_mem h.2 x hx

/-! ## The renders of a flat fragment -/

/-- **The element instances of a render of a flat fragment are its elements, in order**
    (sec-css-analysis-template). -/
theorem rendC_flat_srcs (O : AttrOracle) (o : Node) (fi : Nat) (c : List TFrame) :
    ∀ (ms : List Node) (j : Nat) (L : List (Tree TRef)), flatList ms = true →
      RendC O (.frag o fi c j ms) L → L.map (fun T => T.info.src) = (refsFrom o fi c j ms).map some
  | [], j, L, _, hR => by cases hR; simp [refsFrom]
  | m :: ms, j, L, hfl, hR => by
    simp only [flatList, Bool.and_eq_true] at hfl
    cases hR with
    | cons h1 h2 =>
      rename_i ts1 ts2
      have ih := rendC_flat_srcs O o fi c ms (j + 1) ts2 hfl.2 h2
      cases m with
      | el id tag as k =>
        cases h1
        rw [List.map_append, ih]; simp [refsFrom, isElB, Tree.info]
      | text =>
        cases h1
        rw [List.map_append, ih]; simp [refsFrom, isElB]
      | _ => simp [flatNode] at hfl

/-- A tree of a document whose children, at every level, are a render of a flat fragment
    (sec-css-analysis-template). -/
inductive FT (O : AttrOracle) : Tree TRef → Prop where
  | mk {i : Info TRef} {kids : List (Tree TRef)} (o : Node) (fi : Nat) (c : List TFrame) :
      flatList (o.frag fi) = true → RendC O (.frag o fi c 0 (o.frag fi)) kids →
      (∀ k ∈ kids, FT O k) → FT O (.mk i kids)

/-- The render target is flat (sec-css-analysis-template). -/
def flatTgt : RTarget → Bool
  | .node _ n => flatNode n
  | .frag _ _ _ _ ns => flatList ns
  | .iter .. => false

theorem rendC_FT (O : AttrOracle) {tgt : RTarget} {ts : List (Tree TRef)} (h : RendC O tgt ts) :
    flatTgt tgt = true → ∀ T ∈ ts, FT O T := by
  induction h with
  | @el c id tag as k d ts b _ _ ih =>
    intro hf T hT
    simp only [List.mem_singleton] at hT
    subst hT
    simp only [flatTgt, flatNode, Bool.and_eq_true] at hf
    have hk : (Node.el id tag as k).frag 0 = k := by simp [Node.frag, Node.frags]
    refine FT.mk (.el id tag as k) 0 c (by rw [hk]; exact hf.2) (by rw [hk]; assumption) ?_
    exact ih (by simpa [flatTgt] using hf.2)
  | dynNone => intro hf; simp [flatTgt, flatNode] at hf
  | dyn => intro hf; simp [flatTgt, flatNode] at hf
  | condNone => intro hf; simp [flatTgt, flatNode] at hf
  | cond => intro hf; simp [flatTgt, flatNode] at hf
  | eachNone => intro hf; simp [flatTgt, flatNode] at hf
  | eachAlt => intro hf; simp [flatTgt, flatNode] at hf
  | eachIter => intro hf; simp [flatTgt, flatNode] at hf
  | compNone => intro hf; simp [flatTgt, flatNode] at hf
  | comp => intro hf; simp [flatTgt, flatNode] at hf
  | iterOne => intro hf; simp [flatTgt] at hf
  | iterMore => intro hf; simp [flatTgt] at hf
  | text => intro _ T hT; simp at hT
  | nil => intro _ T hT; simp at hT
  | cons _ _ ih1 ih2 =>
    intro hf T hT
    simp only [flatTgt, flatList, Bool.and_eq_true] at hf
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 (by simpa [flatTgt] using hf.1) T hT
    · exact ih2 (by simpa [flatTgt] using hf.2) T hT

/-- The children of the parent of a position, with the position's element among them, are a
    render of a flat fragment (sec-css-analysis-template). -/
def ParentOK (O : AttrOracle) (q : Pos TRef) : Prop :=
  ∃ f rest, q.ctx = f :: rest ∧ ∃ (o : Node) (fi : Nat) (c : List TFrame),
    flatList (o.frag fi) = true ∧ RendC O (.frag o fi c 0 (o.frag fi)) (f.before.reverse ++ q.t :: f.after)

mutual

theorem treePos_parentOK (O : AttrOracle) : ∀ (T : Tree TRef), FT O T →
    ∀ (ctx : List (Frame TRef)) (q : Pos TRef), q ∈ treePos ctx T → q = ⟨T, ctx⟩ ∨ ParentOK O q
  | .mk i kids, hT, ctx, q, hq => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inl rfl
    · right
      cases hT with
      | mk o fi c hfl hR hk =>
        exact kidsPos_parentOK O i ctx [] kids ⟨o, fi, c, hfl, by simpa using hR⟩ hk q hq

theorem kidsPos_parentOK (O : AttrOracle) : ∀ (i : Info TRef) (ctx : List (Frame TRef))
    (before ks : List (Tree TRef)),
    (∃ (o : Node) (fi : Nat) (c : List TFrame), flatList (o.frag fi) = true ∧
      RendC O (.frag o fi c 0 (o.frag fi)) (before.reverse ++ ks)) →
    (∀ k ∈ ks, FT O k) → ∀ q ∈ kidsPos i ctx before ks, ParentOK O q
  | _, _, _, [], _, _, q, hq => by simp [kidsPos] at hq
  | i, ctx, before, k :: ks, hR, hk, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    rcases hq with hq | hq
    · rcases treePos_parentOK O k (hk k (List.mem_cons_self ..)) _ q hq with rfl | h
      · exact ⟨_, _, rfl, by simpa using hR⟩
      · exact h
    · exact kidsPos_parentOK O i ctx (k :: before) ks (by simpa using hR)
        (fun x hx => hk x (List.mem_cons_of_mem _ hx)) q hq

end

/-! ## Counting elements -/

theorem refsFrom_get (o : Node) (fi : Nat) (c : List TFrame) :
    ∀ (ms : List Node) (j a : Nat) (e : TRef), (refsFrom o fi c j ms)[a]? = some e →
      ∃ x, ms[x]? = some e.node ∧ isElB e.node = true ∧ e.ctx = ⟨o, fi, j + x⟩ :: c ∧
        cntEl (ms.take x) = a
  | [], _, _, _, h => by simp [refsFrom] at h
  | m :: ms, j, a, e, h => by
    by_cases hm : isElB m = true
    · simp only [refsFrom, hm, ↓reduceIte, List.singleton_append] at h
      rcases a with _ | a
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨0, by simp, hm, by simp, by simp [cntEl]⟩
      · simp only [List.getElem?_cons_succ] at h
        obtain ⟨x, h1, h2, h3, h4⟩ := refsFrom_get o fi c ms (j + 1) a e h
        refine ⟨x + 1, by simpa using h1, h2, by rw [h3]; congr 2; omega, ?_⟩
        simp [cntEl, List.take_succ_cons, hm] at h4 ⊢; exact h4
    · simp only [refsFrom, hm, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
      obtain ⟨x, h1, h2, h3, h4⟩ := refsFrom_get o fi c ms (j + 1) a e h
      refine ⟨x + 1, by simpa using h1, h2, by rw [h3]; congr 2; omega, ?_⟩
      simp [cntEl, List.take_succ_cons, hm] at h4 ⊢; exact h4

theorem cntEl_take_mono (l : List Node) {x y : Nat} (h : x ≤ y) :
    cntEl (l.take x) ≤ cntEl (l.take y) := by
  unfold cntEl
  apply List.Sublist.length_le
  apply List.Sublist.filter
  have : l.take x = (l.take y).take x := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  exact List.take_sublist _ _

theorem cntEl_take_succ (l : List Node) (x : Nat) (n : Node) (h : l[x]? = some n) :
    cntEl (l.take (x + 1)) = cntEl (l.take x) + (if isElB n then 1 else 0) := by
  unfold cntEl
  rw [List.take_add_one, h]
  cases hn : isElB n <;> simp [List.filter_append, hn]

/-! ## Step 2.a of PossibleElementSiblings on a flat fragment -/

theorem sibScan_mem_sub (f : TFrame) (rest : List TFrame) (ix : Nat → Nat) :
    ∀ (ns : List Node) (k k' : Nat) (n : Node), (∀ x ∈ ns, flatNode x = true) → ns[k']? = some n →
      isElB n = true →
      ((Sib.el ⟨n, { f with idx := ix (k + k') } :: rest⟩, true) : Entry) ∈
        (sibScanFix .bwd false f rest ix k ns).1
  | [], _, _, _, _, h, _ => by simp at h
  | m :: ms, k, k', n, hfl, hn, hel => by
    have hm := hfl m (List.mem_cons_self ..)
    have hms : ∀ x ∈ ms, flatNode x = true := fun x hx => hfl x (List.mem_cons_of_mem _ hx)
    cases m with
    | el id tag as kids =>
      have hs : hasSlotAttr as = false := by
        simp only [flatNode, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hm; exact hm.1
      rcases k' with _ | k'
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
        subst hn
        simp [sibScanFix, hs]
      · simp only [List.getElem?_cons_succ] at hn
        have := sibScan_mem_sub f rest ix ms (k + 1) k' n hms hn hel
        rw [show k + 1 + k' = k + (k' + 1) by omega] at this
        simp [sibScanFix, hs, this]
    | text =>
      rcases k' with _ | k'
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
        subst hn; simp [isElB] at hel
      · simp only [List.getElem?_cons_succ] at hn
        have := sibScan_mem_sub f rest ix ms (k + 1) k' n hms hn hel
        rw [show k + 1 + k' = k + (k' + 1) by omega] at this
        simp [sibScanFix, this]
    | _ => simp [flatNode] at hm

theorem sibScan_mem_next (f : TFrame) (rest : List TFrame) (ix : Nat → Nat) :
    ∀ (ns : List Node) (k k' : Nat) (n : Node), (∀ x ∈ ns, flatNode x = true) → ns[k']? = some n →
      isElB n = true → (∀ k'' < k', ∀ m, ns[k'']? = some m → isElB m = false) →
      ((Sib.el ⟨n, { f with idx := ix (k + k') } :: rest⟩, true) : Entry) ∈
        (sibScanFix .bwd true f rest ix k ns).1
  | [], _, _, _, _, h, _, _ => by simp at h
  | m :: ms, k, k', n, hfl, hn, hel, hbet => by
    have hm := hfl m (List.mem_cons_self ..)
    have hms : ∀ x ∈ ms, flatNode x = true := fun x hx => hfl x (List.mem_cons_of_mem _ hx)
    rcases k' with _ | k'
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      cases m with
      | el id tag as kids =>
        have hs : hasSlotAttr as = false := by
          simp only [flatNode, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hm; exact hm.1
        simp [sibScanFix, hs]
      | _ => simp [isElB] at hel
    · simp only [List.getElem?_cons_succ] at hn
      have hm0 := hbet 0 (by omega) m (by simp)
      have := sibScan_mem_next f rest ix ms (k + 1) k' n hms hn hel
        (fun k'' hk m' hm' => hbet (k'' + 1) (by omega) m' (by simpa using hm'))
      rw [show k + 1 + k' = k + (k' + 1) by omega] at this
      cases m with
      | text => simp [sibScanFix, this]
      | el => simp [isElB] at hm0
      | _ => simp [flatNode] at hm

theorem mem_possibleSiblingsFix (adj : Bool) (f : TFrame) (rest : List TFrame) (x : Entry)
    (h : x ∈ (sibScanFix .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).1) :
    x ∈ possibleSiblingsFix .bwd adj (f :: rest) := by
  simp only [possibleSiblingsFix]
  generalize sibScanFix .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before = r at h ⊢
  rcases r with ⟨m, stop⟩
  simp only at h ⊢
  split
  · exact h
  · split <;> simp [h]

/-! ## The theorem -/

/-- **Theorem (the corrected PossibleElementSiblings over-approximates the preceding siblings of
    a render of a template made of elements and text, sec-possibleelementsiblings).** For every
    possible render `F` of a template made of regular elements without a `slot` attribute and
    text, placed under an element `top`, the hypothesis `SibHypDoc` holds for the corrected
    analysis: the source of the previous sibling (`+`) and of every preceding sibling (`~`) of an
    element instance is among the possible siblings that PossibleElementSiblings finds for the
    source of that instance. -/
theorem sibHypDoc_flat (O : AttrOracle) (t : List Node) (ht : flatList t = true)
    (F : List (Tree TRef)) (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none) :
    SibHypDoc AParams.fix (.mk top F) := by
  intro p hp e he cb hcb q hq e' he'
  have hroot : (Node.root t).frag 0 = t := by simp [Node.frag, Node.frags]
  have hFT : FT O (.mk top F) :=
    FT.mk (.root t) 0 [] (by rw [hroot]; exact ht) (by rw [hroot]; exact hF)
      (rendC_FT O hF (by simpa [flatTgt] using ht))
  rcases treePos_parentOK O _ hFT [] p hp with rfl | ⟨f, rest, hctx, o, fi, c, hfl, hR⟩
  · simp [Pos.info, Tree.info, htop] at he
  rcases p with ⟨pt, pctx⟩
  simp only at hctx hR
  subst hctx
  -- the sibling `q` is the tree `s` of the preceding siblings `xs ++ s :: ss`
  have hq' : q ∈ prevAux pt f rest f.before [] ∧
      (cb = .next → q ∈ (prevAux pt f rest f.before []).take 1) := by
    rcases hcb with rfl | rfl
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨List.mem_of_mem_take hq, fun _ => hq⟩
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨hq, fun h => by cases h⟩
  obtain ⟨xs, s, ss, X, hl, rfl, h1⟩ := prevAux_mem pt f rest f.before [] q hq'.1
  obtain ⟨full, hfull⟩ : ∃ full, full = o.frag fi := ⟨_, rfl⟩
  rw [← hfull] at hfl hR
  have hsrc := rendC_flat_srcs O o fi c full 0 _ hfl hR
  have hK : f.before.reverse ++ pt :: f.after = ss.reverse ++ s :: (xs.reverse ++ pt :: f.after) := by
    rw [hl]; simp
  -- the element of `p` and of `q` in the analysis
  have getR : ∀ (a : Nat) (T : Tree TRef) (x : TRef),
      (f.before.reverse ++ pt :: f.after)[a]? = some T → T.info.src = some x → (refsFrom o fi c 0 full)[a]? = some x := by
    intro a T x hT hx
    have := congrArg (fun l => l[a]?) hsrc
    simp only [List.getElem?_map, hT, Option.map_some, hx] at this
    cases hRa : (refsFrom o fi c 0 full)[a]? with
    | none => rw [hRa] at this; simp at this
    | some y => rw [hRa] at this; simp at this; rw [this]
  have hb : (refsFrom o fi c 0 full)[f.before.length]? = some e :=
    getR f.before.length pt e (by simp) he
  have ha : (refsFrom o fi c 0 full)[ss.length]? = some e' :=
    getR ss.length s e' (by rw [hK]; simp) (by simpa [Pos.info] using he')
  obtain ⟨xe, hxe1, hxe2, hxe3, hxe4⟩ := refsFrom_get o fi c full 0 _ e hb
  obtain ⟨xa, hxa1, hxa2, hxa3, hxa4⟩ := refsFrom_get o fi c full 0 _ e' ha
  have hlen : f.before.length = xs.length + 1 + ss.length := by rw [hl]; simp; omega
  have hlt : xa < xe := by
    rcases Nat.lt_or_ge xa xe with h | h
    · exact h
    · have := cntEl_take_mono full h
      omega
  -- the scan of step 2.a
  have hxe_len : xe < full.length := by
    rcases Nat.lt_or_ge xe full.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hxe1
  have hns : ∀ y < xe, ((full.take xe).reverse)[xe - 1 - y]? = full[y]? := by
    intro y hy
    rw [List.getElem?_reverse (by simp; omega)]
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hxe_len)]
    rw [List.getElem?_take]
    split
    · congr 1; omega
    · omega
  have hflns : ∀ x ∈ (full.take xe).reverse, flatNode x = true := by
    intro x hx
    exact flatList_mem hfl x (List.mem_of_mem_take (List.mem_reverse.mp hx))
  have hframe : e.ctx = ⟨o, fi, xe⟩ :: c := by rw [hxe3]; simp
  have he'eq : e' = ⟨e'.node, { (⟨o, fi, xe⟩ : TFrame) with
      idx := (fun k => (⟨o, fi, xe⟩ : TFrame).idx - 1 - k) (0 + (xe - 1 - xa)) } :: c⟩ := by
    rcases e' with ⟨en, ectx⟩
    simp only at hxa3 ⊢
    rw [hxa3]; congr 3; omega
  have hbefore : (⟨o, fi, xe⟩ : TFrame).before = (full.take xe).reverse := by
    simp [TFrame.before, TFrame.nodes, hfull]
  refine ⟨true, ?_⟩
  rw [hframe]
  apply mem_possibleSiblingsFix
  rw [hbefore, he'eq]
  rcases hcb with rfl | rfl
  · -- `+`: no element of the fragment lies between the two
    have hxs : xs = [] := h1 (hq'.2 rfl)
    subst hxs
    refine sibScan_mem_next _ c _ _ 0 (xe - 1 - xa) e'.node hflns
      (by rw [hns xa hlt]; exact hxa1) hxa2 ?_
    intro k'' hk m hm
    have hk' := hns (xe - 1 - k'') (by omega)
    rw [show xe - 1 - (xe - 1 - k'') = k'' by omega] at hk'
    rw [hk'] at hm
    cases hmb : isElB m
    · rfl
    · exfalso
      have h2 := cntEl_take_succ full (xe - 1 - k'') m hm
      rw [hmb] at h2
      have h3 := cntEl_take_mono full (show xa + 1 ≤ xe - 1 - k'' by omega)
      have h4 := cntEl_take_mono full (show xe - 1 - k'' + 1 ≤ xe by omega)
      have h5 := cntEl_take_succ full xa e'.node hxa1
      rw [hxa2] at h5
      simp at h2 h5
      simp at hlen
      omega
  · exact sibScan_mem_sub _ c _ _ 0 (xe - 1 - xa) e'.node hflns
      (by rw [hns xa hlt]; exact hxa1) hxa2

/-- **Theorem (pruning is sound with sibling combinators on templates made of elements and text,
    sec-prunestylesheet).** `prune_sound_ext_fix` without the hypothesis on
    PossibleElementSiblings, for templates made of regular elements without a `slot` attribute and
    text. -/
theorem prune_sound_flat (O : AttrOracle) (o : Opq TRef) (t : List Node) (hflat : flatList t = true)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneFix sheet t fuel sx).used :=
  prune_sound_ext_fix O o t sheet sel block hrule c hc hne hok hab hT F hF top htop htopb req hreq
    (fun _ => sibHypDoc_flat O t hflat F hF top htop) p hp hm fuel sx

/-! ## The hypotheses can be met together -/

namespace FlatExample

/-- `<i></i>` (sec-css-analysis-template) -/
def iEl : Node := .el 1 "i" [] []
/-- `<p></p>` (sec-css-analysis-template) -/
def pEl : Node := .el 2 "p" [] []
/-- The template `<i></i><p></p>` (sec-css-analysis-template) -/
def tIP : List Node := [iEl, pEl]
/-- The oracle of a template without expressions (sec-possibleattributevalues). -/
def noJs : AttrOracle := ⟨fun _ _ => False⟩
/-- The element instance of `<i>` (sec-css-analysis-template). -/
def iInst : Tree TRef := .mk ⟨"i", [], some ⟨iEl, [⟨.root tIP, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<p>` (sec-css-analysis-template). -/
def pInst : Tree TRef := .mk ⟨"p", [], some ⟨pEl, [⟨.root tIP, 0, 1⟩]⟩, true⟩ []
/-- The element the render is placed under (sec-css-analysis-template). -/
def topI : Info TRef := { tag := "main", attrs := [] }
/-- `i + p` (sec-selectors-level-4) -/
def ipSel : Cx := ⟨1, [⟨1, none, [.type "i" none]⟩, ⟨2, some .next, [.type "p" none]⟩]⟩
/-- `i + p { color: red }` (sec-style-sheet-abstract-syntax) -/
def ipSheet : List Item := [.rule [ipSel] [.decl "color" "red"]]

/-- A possible render of `<i></i><p></p>` (sec-css-analysis-template). -/
theorem tIP_renders : RendersC noJs tIP [iInst, pInst] :=
  RendC.cons (RendC.el true (fun _ _ h => by simp at h) RendC.nil)
    (RendC.cons (RendC.el true (fun _ _ h => by simp at h) RendC.nil) RendC.nil)

/-- All the hypotheses of `prune_sound_flat` can be met together, with a sibling combinator:
    `i + p` matches the element instance of `<p>` in the render `<main><i></i><p></p></main>`, so
    the corrected analysis keeps it, for every fuel and with or without `staticUsed`
    (sec-prunestylesheet). -/
example (fuel : Nat) (sx : Bool) : ipSel.id ∈ (pruneFix ipSheet tIP fuel sx).used := by
  refine prune_sound_flat noJs Opq.none tIP (by decide) ipSheet [ipSel] [.decl "color" "red"]
    (by simp [ipSheet]) ipSel (by simp) (by simp [ipSel]) ?hok ?hab ?hT [iInst, pInst] tIP_renders
    topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h)
    ⟨pInst, [⟨topI, [iInst], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [ipSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, ipSheet, ipSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tIP, iEl, pEl] at hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, fun n cs hm => by simp [Node.attrs] at hm⟩
    · exact ⟨rfl, fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, iInst, pInst, topI]
  case hm =>
    simp [matchesWith, ipSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInst, iInst, ciEq]

end FlatExample

end SvelteStyle
