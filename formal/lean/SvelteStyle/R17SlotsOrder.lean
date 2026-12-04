/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: a sharper sound PossibleElementSiblings
  for elements passed to named slots (`slotV`), using the order of the template.

  `slotU` (`R17Slots.lean`) adds, for a pair in which one element is passed to a slot, every
  element with the same element ancestors. In a render of `RendN`, a component keeps the order
  of the nodes of the template except in two places: the iterations of the body of an each block
  (a later iteration renders the nodes of the body again) and the children of a component (which
  places its named slot contents anywhere in its markup). So if an element instance precedes
  another one among the children of an element of the document, its source precedes the other's
  in the template (`tmplLt`), or both are inside the body of one each block or inside the children
  of one component (`shareRe`) (`rendX_ord`, `docOrd`). `slotV` adds only the elements of `groupU`
  that are in that relation with the start of the search.

  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Slots

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## The order of the template -/

/-- The addresses of a context from the root (sec-css-analysis-template): the position of a node
    in the template. -/
def addrRev (c : List TFrame) : List (Nat × Nat) := (c.map frameAddr).reverse

/-- The position `a` comes before the position `b` in the template: at the first level where they
    differ, the fragment or the node index of `a` is smaller, or `a` is a proper prefix of `b`
    (sec-css-analysis-template, document order of the template). -/
def lexLt : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a = b then lexLt as bs else decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- The owner of a fragment that the render may repeat or reorder: an each block (its body,
    fragment 0) or a component (its children) (sec-css-analysis-template, legacy.slot.named). -/
def reorders (f : TFrame) : Bool :=
  match f.owner with
  | .each .. => f.fi == 0
  | .comp _ => true
  | _ => false

/-- Two contexts, from the root, share a level whose owner reorders its fragment: the nodes are
    both inside the body of one each block or inside the children of one component
    (sec-css-analysis-template). -/
def shareGo : List TFrame → List TFrame → Bool
  | f1 :: r1, f2 :: r2 =>
    (reorders f1 && reorders f2) || (frameAddr f1 == frameAddr f2 && shareGo r1 r2)
  | _, _ => false

/-- `shareGo` on the contexts of two nodes (sec-css-analysis-template). -/
def shareRe (c1 c2 : List TFrame) : Bool := shareGo c1.reverse c2.reverse

/-- The node with the context `c1` may be rendered before the node with the context `c2` among
    the children of one element (`dir` backward), or after it (`dir` forward): it comes before it
    in the template, or both are in the body of one each block or in the children of one
    component (sec-css-analysis-template). -/
def mayPrecede (dir : Dir) (c1 c2 : List TFrame) : Bool :=
  shareRe c1 c2 ||
    match dir with
    | .bwd => lexLt (addrRev c1) (addrRev c2)
    | .fwd => lexLt (addrRev c2) (addrRev c1)

/-- `groupU` restricted by the order of the template (sec-possibleelementsiblings,
    legacy.slot.named). -/
def groupV (S : List TRef) (dir : Dir) (c : List TFrame) : List Entry :=
  let self := selfPassed S c
  (S.filter fun x => grpKey x.ctx == grpKey c && (self || slotSkip x.ctx x.node.attrs) &&
    mayPrecede dir x.ctx c).map fun x => (Sib.el x, false)

/-- PossibleElementSiblings as specified with the entries of `groupV` (sec-possibleelementsiblings). -/
def possibleSiblingsV (S : List TRef) (dir : Dir) (adj : Bool) (c : List TFrame) : List Entry :=
  possibleSiblingsS dir adj c ++ groupV S dir c

/-- The analysis with `possibleSiblingsV` (sec-css-selector-analysis). -/
def slotV (t : List Node) : AParams := ⟨possibleSiblingsV (elements t), possibleValuesFix⟩

/-- PruneStyleSheet with the analysis `slotV` (sec-prunestylesheet). -/
def pruneSlotV (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel) (sx : Bool := true) :
    Marks :=
  pruneP (slotV t) sheet t fuel sx

/-! ## Lemmas on the order of the template -/

theorem lexLt_mid (P : List (Nat × Nat)) (a b : Nat × Nat) (X Y : List (Nat × Nat))
    (h1 : a.1 = b.1) (h2 : a.2 < b.2) : lexLt (P ++ a :: X) (P ++ b :: Y) = true := by
  induction P with
  | nil =>
    have hne : a ≠ b := fun h => by rw [h] at h2; exact Nat.lt_irrefl _ h2
    simp [lexLt, hne, h1, h2]
  | cons p P ih => simp [lexLt, ih]

theorem shareGo_mid (P : List TFrame) (f1 f2 : TFrame) (X Y : List TFrame)
    (h1 : reorders f1 = true) (h2 : reorders f2 = true) : shareGo (P ++ f1 :: X) (P ++ f2 :: Y) = true := by
  induction P with
  | nil => simp [shareGo, h1, h2]
  | cons p P ih => simp [shareGo, ih]

theorem addrRev_mid (pre : List TFrame) (f : TFrame) (c : List TFrame) :
    addrRev (pre ++ f :: c) = addrRev c ++ frameAddr f :: addrRev pre := by
  simp [addrRev]

theorem shareRe_mid (pre1 pre2 : List TFrame) (f1 f2 : TFrame) (c : List TFrame)
    (h1 : reorders f1 = true) (h2 : reorders f2 = true) : shareRe (pre1 ++ f1 :: c) (pre2 ++ f2 :: c) = true := by
  simp only [shareRe, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  exact shareGo_mid _ f1 f2 _ _ h1 h2

theorem reorders_comp (f : TFrame) (k : List Node) (h : f.owner = .comp k) : reorders f = true := by
  simp [reorders, h]

theorem reorders_each (f : TFrame) (b : List Node) (a : Option (List Node)) (pk : Nat)
    (h : f.owner = .each b a pk) (h0 : f.fi = 0) : reorders f = true := by
  simp [reorders, h, h0]

/-! ## Where the sources of a render are -/

/-- The contexts of the sources of the trees that a target of `RendX` renders at its level
    (sec-css-analysis-template): under the context of the node, inside the fragment `fi` of the
    owner from index `j`, inside the body of the iterated node, or children of the component from
    index `j`. -/
def SufOK : NTgt → TRef → Prop
  | .base (.node c _), e => ∃ pre, e.ctx = pre ++ c
  | .base (.frag o fi c j _), e => ∃ pre f, e.ctx = pre ++ f :: c ∧ f.owner = o ∧ f.fi = fi ∧ j ≤ f.idx
  | .base (.iter c n _), e => ∃ pre f, e.ctx = pre ++ f :: c ∧ f.owner = n ∧ f.fi = 0
  | .named o c j _, e => ∃ f, e.ctx = f :: c ∧ f.owner = o ∧ f.fi = 0 ∧ j ≤ f.idx

/-- The sources of the trees at the top level of a render of `Lay` are in its pieces
    (sec-css-analysis-template). -/
theorem lay_src {us : List (List (Tree TRef))} {G : List (Tree TRef)} (h : Lay us G) :
    ∀ x ∈ G, ∀ e, x.info.src = some e → ∃ u ∈ us, x ∈ u := by
  induction h with
  | nil => intro x hx; simp at hx
  | foreign hf _ ih =>
    intro x hx e he
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [foreign_src hf] at he; cases he
    · exact ih x hx e he
  | @piece us p G _ ih =>
    intro x hx e he
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨p, List.mem_cons_self .., hx⟩
    · obtain ⟨u, hu, hxu⟩ := ih x hx e he
      exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩
  | @wrap usA usB w G1 G2 hws _ _ _ _ ih2 =>
    intro x hx e he
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [Tree.info, hws] at he
    · obtain ⟨u, hu, hxu⟩ := ih2 x hx e he
      exact ⟨u, List.mem_append_right _ hu, hxu⟩

/-- The sources of the top level of a render are where `SufOK` says (sec-css-analysis-template). -/
theorem rendX_suf {O : AttrOracle} {nt : NTgt} {L : List (Tree TRef)} (h : RendX O nt L) :
    ∀ x ∈ L, ∀ e, x.info.src = some e → SufOK nt e := by
  induction h with
  | @el c id tag as k d ts b _ _ _ _ =>
    intro x hx e he
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [Tree.info, Option.some.injEq] at he
    subst he
    exact ⟨[], rfl⟩
  | slotNone => intro x hx; simp at hx
  | @slotIn c id tag as k d ts G b w _ hws _ _ _ _ _ =>
    intro x hx e he
    simp only [List.mem_singleton] at hx
    subst hx
    simp [Tree.info, hws] at he
  | dynNone => intro x hx; simp at hx
  | @dyn c id rt as k d ts tag b _ _ _ =>
    intro x hx e he
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [Tree.info, Option.some.injEq] at he
    subst he
    exact ⟨[], rfl⟩
  | condNone => intro x hx; simp at hx
  | cond _ _ ih =>
    intro x hx e he
    obtain ⟨pre, f, h1, -⟩ := ih x hx e he
    exact ⟨pre ++ [f], by simp [h1]⟩
  | eachNone => intro x hx; simp at hx
  | eachAlt _ ih =>
    intro x hx e he
    obtain ⟨pre, f, h1, -⟩ := ih x hx e he
    exact ⟨pre ++ [f], by simp [h1]⟩
  | eachIter _ ih =>
    intro x hx e he
    obtain ⟨pre, f, h1, -⟩ := ih x hx e he
    exact ⟨pre ++ [f], by simp [h1]⟩
  | compOwn hG =>
    intro x hx e he
    rw [foreign_src (hG x hx)] at he; cases he
  | @comp c k ts G _ hG ih =>
    intro x hx e he
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · rw [hP x hx] at he; cases he
      · obtain ⟨pre, f, h1, -⟩ := ih x hx e he
        exact ⟨pre ++ [f], by simp [h1]⟩
      · rw [hQ x hx] at he; cases he
    · rw [hN x hx] at he; cases he
  | @compNamed c k D G Ns sel us _ _ hs hp hLay ihD ihN =>
    intro x hx e he
    obtain ⟨u, hu, hxu⟩ := lay_src hLay x hx e he
    have hu' := hs.subset (hp.subset hu)
    rcases List.mem_cons.mp hu' with rfl | hu'
    · obtain ⟨pre, f, h1, -⟩ := ihD x hxu e he
      exact ⟨pre ++ [f], by simp [h1]⟩
    · simp only [List.mem_map] at hu'
      obtain ⟨n, hn, rfl⟩ := hu'
      simp only [List.mem_singleton] at hxu
      subst hxu
      obtain ⟨f, h1, -⟩ := ihN x hn e he
      exact ⟨[f], by simp [h1]⟩
  | html hG =>
    intro x hx e he
    rw [foreign_src (hG x hx)] at he; cases he
  | iterOne _ ih =>
    intro x hx e he
    obtain ⟨pre, f, h1, h2, h3, -⟩ := ih x hx e he
    exact ⟨pre, f, h1, h2, h3⟩
  | iterMore _ _ ih1 ih2 =>
    intro x hx e he
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨pre, f, h1, h2, h3, -⟩ := ih1 x hx e he
      exact ⟨pre, f, h1, h2, h3⟩
    · exact ih2 x hx e he
  | text => intro x hx; simp at hx
  | nil => intro x hx; simp at hx
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    intro x hx e he
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨pre, h1⟩ := ih1 x hx e he
      exact ⟨pre, ⟨o, fi, j⟩, h1, rfl, rfl, Nat.le_refl _⟩
    · obtain ⟨pre, f, h1, h2, h3, h4⟩ := ih2 x hx e he
      exact ⟨pre, f, h1, h2, h3, by omega⟩
  | nNil => intro x hx; simp at hx
  | nSkip _ ih =>
    intro x hx e he
    obtain ⟨f, h1, h2, h3, h4⟩ := ih x hx e he
    exact ⟨f, h1, h2, h3, by omega⟩
  | @nInst o c j id tag as kk ms d ts Ns b _ _ _ _ _ ih2 =>
    intro x hx e he
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact ⟨⟨o, 0, j⟩, rfl, rfl, rfl, Nat.le_refl _⟩
    · obtain ⟨f, h1, h2, h3, h4⟩ := ih2 x hx e he
      exact ⟨f, h1, h2, h3, by omega⟩

/-! ## Siblings respect the order of the template -/

/-- The source of `x` may be rendered before the source of `y` (`mayPrecede`), when both are
    element instances (sec-css-analysis-template). -/
def OrdR (x y : Tree TRef) : Prop :=
  ∀ e' e, x.info.src = some e' → y.info.src = some e → mayPrecede .bwd e'.ctx e.ctx = true

/-- A tree whose children, at every level, are in the order of `OrdR`
    (sec-css-analysis-template). -/
inductive OrdT : Tree TRef → Prop where
  | mk {i : Info TRef} {kids : List (Tree TRef)} : kids.Pairwise OrdR → (∀ k ∈ kids, OrdT k) →
      OrdT (.mk i kids)

theorem ordR_left {x y : Tree TRef} (h : x.info.src = none) : OrdR x y := by
  intro e' e he' _; rw [h] at he'; cases he'

theorem ordR_right {x y : Tree TRef} (h : y.info.src = none) : OrdR x y := by
  intro e' e _ he; rw [h] at he; cases he

theorem pw_nosrc {L : List (Tree TRef)} (h : NoSrc L) : L.Pairwise OrdR := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a L ih =>
    refine List.Pairwise.cons (fun b _ => ordR_left (h a (List.mem_cons_self ..))) ?_
    exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem pw_pad {P G Q : List (Tree TRef)} (hP : NoSrc P) (hQ : NoSrc Q) (hG : G.Pairwise OrdR) :
    (P ++ G ++ Q).Pairwise OrdR := by
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨pw_nosrc hP, hG, fun a ha _ _ => ordR_left (hP a ha)⟩, pw_nosrc hQ, ?_⟩
  intro a _ b hb
  exact ordR_right (hQ b hb)

theorem pw_all {L : List (Tree TRef)} (h : ∀ x ∈ L, ∀ y ∈ L, OrdR x y) : L.Pairwise OrdR := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a L ih =>
    refine List.Pairwise.cons (fun b hb => h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)) ?_
    exact ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

theorem foreign_ordT {t : Tree TRef} (h : Foreign t) : OrdT t := by
  induction h with
  | mk _ _ hk ih => exact OrdT.mk (pw_nosrc fun k hk' => foreign_src (hk k hk')) ih

theorem around_ord {ts G : List (Tree TRef)} (h : Around ts G) (hp : ts.Pairwise OrdR)
    (ho : ∀ t ∈ ts, OrdT t) : G.Pairwise OrdR ∧ ∀ t ∈ G, OrdT t := by
  induction h with
  | here => exact ⟨hp, ho⟩
  | @pad G P Q hP hQ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨pw_pad (fun t ht => foreign_src (hP t ht)) (fun t ht => foreign_src (hQ t ht)) ih1, ?_⟩
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact foreign_ordT (hP t ht)
    · exact ih2 t ht
    · exact foreign_ordT (hQ t ht)
  | wrap w _ _ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨List.pairwise_singleton _ _, ?_⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact OrdT.mk ih1 ih2

/-- The sources of the children of a component, at any level of its render, are inside its
    children (sec-css-analysis-template). -/
def InComp (c : List TFrame) (k : List Node) (e : TRef) : Prop :=
  ∃ pre f, e.ctx = pre ++ f :: c ∧ f.owner = .comp k

theorem pw_inComp {c : List TFrame} {k : List Node} {L : List (Tree TRef)}
    (h : ∀ x ∈ L, ∀ e, x.info.src = some e → InComp c k e) : L.Pairwise OrdR := by
  refine pw_all fun x hx y hy e' e he' he => ?_
  obtain ⟨pre1, f1, h1, hf1⟩ := h x hx e' he'
  obtain ⟨pre2, f2, h2, hf2⟩ := h y hy e he
  simp [mayPrecede, h1, h2, shareRe_mid pre1 pre2 f1 f2 c (reorders_comp f1 k hf1) (reorders_comp f2 k hf2)]

theorem lay_ord {us : List (List (Tree TRef))} {G : List (Tree TRef)} (h : Lay us G)
    {c : List TFrame} {k : List Node}
    (hin : ∀ u ∈ us, ∀ x ∈ u, ∀ e, x.info.src = some e → InComp c k e)
    (ho : ∀ u ∈ us, ∀ t ∈ u, OrdT t) : ∀ t ∈ G, OrdT t := by
  induction h with
  | nil => intro t ht; simp at ht
  | foreign hf _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact foreign_ordT hf
    · exact ih hin ho t ht
  | piece _ ih =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ho _ (List.mem_cons_self ..) t ht
    · exact ih (fun u hu => hin u (List.mem_cons_of_mem _ hu)) (fun u hu => ho u (List.mem_cons_of_mem _ hu)) t ht
  | @wrap usA usB w G1 G2 _ _ hL1 _ ih1 ih2 =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · refine OrdT.mk (pw_inComp (c := c) (k := k) fun x hx e he => ?_) (ih1 (fun u hu => hin u (List.mem_append_left _ hu))
        (fun u hu => ho u (List.mem_append_left _ hu)))
      obtain ⟨u, hu, hxu⟩ := lay_src hL1 x hx e he
      exact hin u (List.mem_append_left _ hu) x hxu e he
    · exact ih2 (fun u hu => hin u (List.mem_append_right _ hu)) (fun u hu => ho u (List.mem_append_right _ hu)) t ht

/-- The iterated node of an `iter` target is an each block (sec-css-analysis-template). -/
def IterOK : NTgt → Prop
  | .base (.iter _ n _) => ∃ b a pk, n = .each b a pk
  | _ => True

/-- The top level of a render of a target that is not a list of named slot contents is in the
    order of `OrdR` (sec-css-analysis-template). -/
def PwTgt : NTgt → List (Tree TRef) → Prop
  | .base _, L => L.Pairwise OrdR
  | .named .., _ => True

/-- **Every render of `RendX` respects the order of the template** (sec-css-analysis-template,
    legacy.slot.named): two element instances among the children of one element of the render
    have sources of which the first comes before the second in the template, or both are inside
    the body of one each block or the children of one component. -/
theorem rendX_ord {O : AttrOracle} {nt : NTgt} {L : List (Tree TRef)} (h : RendX O nt L) :
    IterOK nt → PwTgt nt L ∧ ∀ t ∈ L, OrdT t := by
  induction h with
  | el _ _ _ _ ih =>
    intro _
    obtain ⟨ih1, ih2⟩ := ih trivial
    exact ⟨List.pairwise_singleton _ _, fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact OrdT.mk ih1 ih2⟩
  | slotNone => intro _; exact ⟨List.Pairwise.nil, fun t ht => by simp at ht⟩
  | @slotIn c id tag as k d ts G b w _ _ _ _ _ hG ih =>
    intro _
    obtain ⟨ih1, ih2⟩ := ih trivial
    have hinst : OrdT (.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts) :=
      OrdT.mk ih1 ih2
    obtain ⟨hg1, hg2⟩ := around_ord hG (List.pairwise_singleton _ _) (by simpa using hinst)
    exact ⟨List.pairwise_singleton _ _, fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact OrdT.mk hg1 hg2⟩
  | dynNone => intro _; exact ⟨List.Pairwise.nil, fun t ht => by simp at ht⟩
  | dyn _ _ _ _ ih =>
    intro _
    obtain ⟨ih1, ih2⟩ := ih trivial
    exact ⟨List.pairwise_singleton _ _, fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact OrdT.mk ih1 ih2⟩
  | condNone => intro _; exact ⟨List.Pairwise.nil, fun t ht => by simp at ht⟩
  | cond _ _ ih => intro _; exact ih trivial
  | eachNone => intro _; exact ⟨List.Pairwise.nil, fun t ht => by simp at ht⟩
  | eachAlt _ ih => intro _; exact ih trivial
  | @eachIter c b a pk ts _ ih => intro _; exact ih ⟨b, a, pk, rfl⟩
  | compOwn hG =>
    intro _
    exact ⟨pw_nosrc fun t ht => foreign_src (hG t ht), fun t ht => foreign_ordT (hG t ht)⟩
  | comp _ hG ih =>
    intro _
    obtain ⟨ih1, ih2⟩ := ih trivial
    exact around_ord hG ih1 ih2
  | @compNamed c k D G Ns sel us hD hN hs hp hLay ihD ihN =>
    intro _
    obtain ⟨-, ihD2⟩ := ihD trivial
    obtain ⟨-, ihN2⟩ := ihN trivial
    have hin : ∀ u ∈ us, ∀ x ∈ u, ∀ e, x.info.src = some e → InComp c k e := by
      intro u hu x hx e he
      have hu' := hs.subset (hp.subset hu)
      rcases List.mem_cons.mp hu' with rfl | hu'
      · obtain ⟨pre, f, h1, h2, -⟩ := rendX_suf hD x hx e he
        exact ⟨pre, f, h1, h2⟩
      · simp only [List.mem_map] at hu'
        obtain ⟨n, hn, rfl⟩ := hu'
        simp only [List.mem_singleton] at hx
        subst hx
        obtain ⟨f, h1, h2, -⟩ := rendX_suf hN x hn e he
        exact ⟨[], f, by simp [h1], h2⟩
    have ho : ∀ u ∈ us, ∀ t ∈ u, OrdT t := by
      intro u hu t ht
      have hu' := hs.subset (hp.subset hu)
      rcases List.mem_cons.mp hu' with rfl | hu'
      · exact ihD2 t ht
      · simp only [List.mem_map] at hu'
        obtain ⟨n, hn, rfl⟩ := hu'
        simp only [List.mem_singleton] at ht
        subst ht
        exact ihN2 t hn
    refine ⟨pw_inComp (c := c) (k := k) fun x hx e he => ?_, lay_ord hLay hin ho⟩
    obtain ⟨u, hu, hxu⟩ := lay_src hLay x hx e he
    exact hin u hu x hxu e he
  | html hG =>
    intro _
    exact ⟨pw_nosrc fun t ht => foreign_src (hG t ht), fun t ht => foreign_ordT (hG t ht)⟩
  | iterOne _ ih => intro _; exact ih trivial
  | @iterMore c n b ts ts' h1 h2 ih1 ih2 =>
    intro hI
    obtain ⟨b0, a0, pk0, hn⟩ := hI
    obtain ⟨p1, o1⟩ := ih1 trivial
    obtain ⟨p2, o2⟩ := ih2 ⟨b0, a0, pk0, hn⟩
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [PwTgt] at p1 p2 ⊢
      rw [List.pairwise_append]
      refine ⟨p1, p2, fun x hx y hy e' e he' he => ?_⟩
      obtain ⟨pre1, f1, h1, hf1, hfi1, -⟩ := rendX_suf h1 x hx e' he'
      obtain ⟨pre2, f2, h2', hf2, hfi2⟩ := rendX_suf h2 y hy e he
      rw [hn] at hf1 hf2
      simp [mayPrecede, h1, h2', shareRe_mid pre1 pre2 f1 f2 c (reorders_each f1 b0 a0 pk0 hf1 hfi1)
        (reorders_each f2 b0 a0 pk0 hf2 hfi2)]
    · rcases List.mem_append.mp ht with ht | ht
      · exact o1 t ht
      · exact o2 t ht
  | text => intro _; exact ⟨List.Pairwise.nil, fun t ht => by simp at ht⟩
  | nil => intro _; exact ⟨List.Pairwise.nil, fun t ht => by simp at ht⟩
  | @cons o fi c j m ms ts1 ts2 h1 h2 ih1 ih2 =>
    intro _
    obtain ⟨p1, o1⟩ := ih1 trivial
    obtain ⟨p2, o2⟩ := ih2 trivial
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [PwTgt] at p1 p2 ⊢
      rw [List.pairwise_append]
      refine ⟨p1, p2, fun x hx y hy e' e he' he => ?_⟩
      obtain ⟨pre1, h1'⟩ := rendX_suf h1 x hx e' he'
      obtain ⟨pre2, f2, h2', -, hfi2, hj⟩ := rendX_suf h2 y hy e he
      have hlt : lexLt (addrRev e'.ctx) (addrRev e.ctx) = true := by
        rw [h1', h2', addrRev_mid, addrRev_mid]
        exact lexLt_mid _ _ _ _ _ (by simp [frameAddr, hfi2]) (by simp [frameAddr]; omega)
      simp [mayPrecede, hlt]
    · rcases List.mem_append.mp ht with ht | ht
      · exact o1 t ht
      · exact o2 t ht
  | nNil => intro _; exact ⟨trivial, fun t ht => by simp at ht⟩
  | nSkip _ ih => intro _; exact ⟨trivial, (ih trivial).2⟩
  | nInst _ _ _ _ _ ih1 ih2 =>
    intro _
    obtain ⟨p1, o1⟩ := ih1 trivial
    obtain ⟨-, o2⟩ := ih2 trivial
    refine ⟨trivial, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact OrdT.mk p1 o1
    · exact o2 t ht

/-! ## The document -/

/-- The children of the parent of a position, with the position's element among them, are in
    the order of `OrdR` (sec-css-analysis-template). -/
def ParentOrd (q : Pos TRef) : Prop :=
  ∃ f rest, q.ctx = f :: rest ∧ (f.before.reverse ++ q.t :: f.after).Pairwise OrdR

mutual

theorem treePos_ord : ∀ (T : Tree TRef), OrdT T →
    ∀ (ctx : List (Frame TRef)) (q : Pos TRef), q ∈ treePos ctx T → q = ⟨T, ctx⟩ ∨ ParentOrd q
  | .mk i kids, hT, ctx, q, hq => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inl rfl
    · right
      cases hT with
      | mk hK hk => exact kidsPos_ord i ctx [] kids (by simpa using hK) hk q hq

theorem kidsPos_ord : ∀ (i : Info TRef) (ctx : List (Frame TRef))
    (before ks : List (Tree TRef)), (before.reverse ++ ks).Pairwise OrdR →
    (∀ k ∈ ks, OrdT k) → ∀ q ∈ kidsPos i ctx before ks, ParentOrd q
  | _, _, _, [], _, _, q, hq => by simp [kidsPos] at hq
  | i, ctx, before, k :: ks, hK, hk, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    rcases hq with hq | hq
    · rcases treePos_ord k (hk k (List.mem_cons_self ..)) _ q hq with rfl | h
      · exact ⟨_, _, rfl, by simpa using hK⟩
      · exact h
    · exact kidsPos_ord i ctx (k :: before) ks (by simpa using hK)
        (fun x hx => hk x (List.mem_cons_of_mem _ hx)) q hq

end

/-- **The preceding siblings of an element instance of a render of `RendN` come before it in the
    template, or share with it the body of an each block or the children of a component**
    (sec-css-analysis-template, legacy.slot.named). -/
theorem sib_order (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) (hF : RendersN O t F)
    (top : Info TRef) (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (e : TRef)
    (he : p.info.src = some e) (cb : Comb) (hcb : cb = .next ∨ cb = .sub)
    (q : Pos TRef) (hq : q ∈ combCands (some cb) p) (e' : TRef) (he' : q.info.src = some e') :
    mayPrecede .bwd e'.ctx e.ctx = true := by
  have hX := rendX_ord (rendX_of_rendN hF) trivial
  have hD : OrdT (.mk top F) := OrdT.mk hX.1 hX.2
  rcases p with ⟨pt, pctx⟩
  have hq' : q ∈ Pos.prevSibs ⟨pt, pctx⟩ := by
    rcases hcb with rfl | rfl
    · simp only [combCands] at hq; exact List.mem_of_mem_take hq
    · simpa [combCands] using hq
  rcases treePos_ord _ hD [] _ hp with h0 | ⟨f, rest, hctx, hK⟩
  · simp only [Pos.mk.injEq] at h0
    rw [h0.2] at hq'
    simp [Pos.prevSibs] at hq'
  simp only at hctx hK
  subst hctx
  simp only [Pos.prevSibs] at hq'
  obtain ⟨xs, s, ss, X, hl, rfl, -⟩ := prevAux_mem pt f rest f.before [] q hq'
  have hK' : f.before.reverse ++ pt :: f.after = ss.reverse ++ s :: (xs.reverse ++ pt :: f.after) := by
    rw [hl]; simp
  rw [hK', List.pairwise_append, List.pairwise_cons] at hK
  have hs : s.info.src = some e' := by simpa [Pos.info] using he'
  have hpt : pt.info.src = some e := by simpa [Pos.info] using he
  exact hK.2.1.1 pt (by simp) e' e hs hpt

/-! ## Soundness and precision of `slotV` -/

theorem groupV_mem (S : List TRef) (e e' : TRef) (hmem : e ∈ S) (hmem' : e' ∈ S)
    (hk : ancestorElements e'.ctx false = ancestorElements e.ctx false)
    (hpass : slotSkip e.ctx e.node.attrs = true ∨ slotSkip e'.ctx e'.node.attrs = true)
    (hord : mayPrecede .bwd e'.ctx e.ctx = true) :
    (Sib.el e', false) ∈ groupV S .bwd e.ctx := by
  have hkey : grpKey e'.ctx = grpKey e.ctx := by simp only [grpKey, hk]
  simp only [groupV, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Prod.mk.injEq, and_true]
  refine ⟨e', ⟨hmem', ⟨hkey, ?_⟩, hord⟩, rfl⟩
  rcases hpass with h | h
  · left
    simp only [selfPassed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e, hmem, rfl, h⟩
  · exact Or.inr h

/-- **Theorem (`slotV` over-approximates the preceding siblings with named slots anywhere;
    sec-possibleelementsiblings, css.analysis.sibling, legacy.slot.named).** For every template
    and every render `F` of it in `RendN`, PossibleElementSiblings with the addition of `groupV`
    (the elements with the same element ancestors that come before the start in the template or
    share with it the body of an each block or the children of a component, when one of the two
    is passed to a slot) finds the source of the previous sibling and of every preceding sibling
    of every element instance. -/
theorem sibHypDoc_namedV (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) (hF : RendersN O t F)
    (top : Info TRef) (htop : top.src = none) (htopb : top.bears = false) :
    SibHypDoc (slotV t) (.mk top F) := by
  intro p hp e he cb hcb q hq e' he'
  have hD := goodI_of_rendersN O t F hF top htop htopb
  cases hge : slotSkip e.ctx e.node.attrs <;> cases hge' : slotSkip e'.ctx e'.node.attrs
  case false.false =>
    obtain ⟨b, hb⟩ := sibHypDoc_named O t F hF top htop p hp e he hge cb hcb q hq e' he' hge'
    exact ⟨b, List.mem_append_left _ hb⟩
  all_goals
    obtain ⟨hm, hm', hk⟩ := sib_grp (.mk top F) hD p hp e he cb hcb q hq e' he'
    exact ⟨false, List.mem_append_right _ (groupV_mem _ e e' hm hm' hk
      (by first | exact Or.inl hge | exact Or.inr hge') (sib_order O t F hF top p hp e he cb hcb q hq e' he'))⟩

/-- **Theorem (PruneStyleSheet with `slotV` is sound with named slots anywhere in the markup of
    components; sec-prunestylesheet, sec-possibleelementsiblings, legacy.slot.named).**
    `prune_sound_namedU` for `slotV`: every complex selector of the extended fragment that
    matches an element of a render of `RendN`, elements passed to slots included, is kept. -/
theorem prune_sound_namedV (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlotV sheet t fuel sx).used :=
  prune_sound_doc (slotV t) O o t sheet sel block hrule c hc hne hok hab hT (.mk top F)
    (goodI_of_rendersN O t F hF top htop htopb) req hreq
    (fun _ => sibHypDoc_namedV O t F hF top htop htopb) p hp hm fuel sx

/-- `groupV` is part of `groupU` (sec-possibleelementsiblings). -/
theorem groupV_sub (S : List TRef) (dir : Dir) (c : List TFrame) (z : Entry) (h : z ∈ groupV S dir c) :
    z ∈ groupU S c := by
  simp only [groupV, groupU, List.mem_map, List.mem_filter, Bool.and_eq_true] at h ⊢
  obtain ⟨x, ⟨hx, ⟨h1, h2⟩, _⟩, rfl⟩ := h
  exact ⟨x, ⟨hx, h1, h2⟩, rfl⟩

/-- **`slotV` is between the specified analysis and `slotU`** (sec-possibleelementsiblings): its
    search contains the specified one and is contained in that of `slotU`. -/
theorem possibleSiblingsV_between (S : List TRef) (dir : Dir) (adj : Bool) (c : List TFrame) (z : Entry) :
    (z ∈ possibleSiblingsS dir adj c → z ∈ possibleSiblingsV S dir adj c) ∧
    (z ∈ possibleSiblingsV S dir adj c → z ∈ possibleSiblingsU S dir adj c) := by
  refine ⟨fun h => List.mem_append_left _ h, fun h => ?_⟩
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (groupV_sub S dir c z h)

/-- **Theorem (the change is invisible without passed elements; sec-possibleelementsiblings).**
    On a template without elements passed to slots, `slotV` is the analysis as specified. -/
theorem slotV_eq_slotP (t : List Node) (h : ∀ x ∈ elements t, slotSkip x.ctx x.node.attrs = false) :
    slotV t = slotP := by
  simp only [slotV, slotP, AParams.mk.injEq, and_true]
  funext dir adj c
  have hnil : groupV (elements t) dir c = [] := by
    rcases List.eq_nil_or_concat (groupV (elements t) dir c) with h0 | ⟨L, z, hz⟩
    · exact h0
    · have hz' : z ∈ groupU (elements t) c := groupV_sub _ dir c z (by rw [hz]; simp)
      rw [groupU_nil _ h c] at hz'
      simp at hz'
  simp [possibleSiblingsV, hnil]

/-- **Corollary (PruneStyleSheet; sec-prunestylesheet).** On such a template, `pruneSlotV` gives
    the marks of PruneStyleSheet as specified. -/
theorem pruneSlotV_eq (sheet : List Item) (t : List Node)
    (h : ∀ x ∈ elements t, slotSkip x.ctx x.node.attrs = false) (fuel : Nat) (sx : Bool) :
    pruneSlotV sheet t fuel sx = pruneSlot sheet t fuel sx := by
  simp only [pruneSlotV, pruneSlot, slotV_eq_slotP t h]

end SvelteStyle.Integ
