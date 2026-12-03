/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: the precise statement that holds for
  named slots placed anywhere in the markup of a component (`RendN`, legacy.slot.named,
  legacy.slot.default, legacy.slot-attr.early.placement).

  The specified search of PossibleElementSiblings (`possibleSiblingsS`, step 2.a.i and step 4.b
  as corrected for `slot` attributes, sec-possibleelementsiblings) is not sound on `RendN`:
  `IntegExamples.slotAdjacent_counter` and `IntegExamples.slotTop_counter` are renders of `RendN`
  on which `SibHypDoc slotP` fails. In both, one side of the sibling combinator is an element
  that has a `slot` attribute and is a child of a component (an element *passed* to a slot,
  `slotSkip`). This file proves that this is the only way the search fails: for every render of
  `RendN` of every template, the search finds the source of the previous sibling (`+`) and of
  every preceding sibling (`~`) of every element instance, whenever neither of the two is the
  element instance of a passed element (`sibHypDoc_named`); and PruneStyleSheet keeps every
  complex selector of the extended fragment that matches an element of such a render with the
  elements on both sides of each sibling combinator not passed (`prune_sound_named`,
  `R17NamedPrune.lean`).

  `RendN` is mutually inductive with `NamedN`; `RendX` is the same relation as one inductive
  family over the targets `NTgt` (`rendX_of_rendN`), so that the proofs can use `induction`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegNamed
import SvelteStyle.IntegPrune

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## `RendN` as one inductive family -/

/-- A target of `RendX`: a render target of `RendN` (`base`), or the children `ms` of the
    component `o` from index `j`, of which `RendX` renders the named slot contents (`named`,
    legacy.slot.named, legacy.slot.attribute). -/
inductive NTgt where
  | base (T : RTarget)
  | named (o : Node) (c : List TFrame) (j : Nat) (ms : List Node)

/-- `RendN` and `NamedN` as one inductive family (sec-css-analysis-template, legacy.slot.named,
    legacy.slot.default, legacy.slot-attr.early.placement): the constructors on `base` targets are
    those of `RendN`; on `named` targets they are those of `NamedN`, the named slot contents being
    the element instances themselves rather than one-element lists. -/
inductive RendX (O : AttrOracle) : NTgt → List (Tree TRef) → Prop where
  | el {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (b : Bool) :
      slotSkip c as = false → AttrsOK O as d → RendX O (.base (.frag (.el id tag as k) 0 c 0 k)) ts →
      RendX O (.base (.node c (.el id tag as k)))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts]
  | slotNone {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node} :
      slotSkip c as = true → RendX O (.base (.node c (.el id tag as k))) []
  | slotIn {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts G : List (Tree TRef)} (b : Bool) (w : Info TRef) :
      slotSkip c as = true → w.src = none → w.bears = false → AttrsOK O as d →
      RendX O (.base (.frag (.el id tag as k) 0 c 0 k)) ts →
      Around [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts] G →
      RendX O (.base (.node c (.el id tag as k))) [.mk w G]
  | dynNone {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node} :
      RendX O (.base (.node c (.dyn id rt as k))) []
  | dyn {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (tag : String) (b : Bool) :
      AttrsOK O as d → RendX O (.base (.frag (.dyn id rt as k) 0 c 0 k)) ts →
      RendX O (.base (.node c (.dyn id rt as k)))
        [.mk { tag, attrs := d, src := some ⟨.dyn id rt as k, c⟩, bears := b } ts]
  | condNone {c : List TFrame} {fs : List (Option (List Node))} {pk : Nat} :
      none ∈ fs → RendX O (.base (.node c (.cond fs pk))) []
  | cond {c : List TFrame} {fs : List (Option (List Node))} {pk i : Nat} {f : List Node}
      {ts : List (Tree TRef)} :
      fs[i]? = some (some f) → RendX O (.base (.frag (.cond fs pk) i c 0 f)) ts →
      RendX O (.base (.node c (.cond fs pk))) ts
  | eachNone {c : List TFrame} {b : List Node} {pk : Nat} :
      RendX O (.base (.node c (.each b none pk))) []
  | eachAlt {c : List TFrame} {b a : List Node} {pk : Nat} {ts : List (Tree TRef)} :
      RendX O (.base (.frag (.each b (some a) pk) 1 c 0 a)) ts →
      RendX O (.base (.node c (.each b (some a) pk))) ts
  | eachIter {c : List TFrame} {b : List Node} {a : Option (List Node)} {pk : Nat}
      {ts : List (Tree TRef)} :
      RendX O (.base (.iter c (.each b a pk) b)) ts → RendX O (.base (.node c (.each b a pk))) ts
  | compOwn {c : List TFrame} {k : List Node} {G : List (Tree TRef)} :
      (∀ t ∈ G, Foreign t) → RendX O (.base (.node c (.comp k))) G
  | comp {c : List TFrame} {k : List Node} {ts G : List (Tree TRef)} :
      RendX O (.base (.frag (.comp k) 0 c 0 k)) ts → Around ts G → RendX O (.base (.node c (.comp k))) G
  | compNamed {c : List TFrame} {k : List Node} {D G Ns : List (Tree TRef)}
      {sel us : List (List (Tree TRef))} :
      RendX O (.base (.frag (.comp k) 0 c 0 k)) D → RendX O (.named (.comp k) c 0 k) Ns →
      sel.Sublist (D :: Ns.map (fun t => [t])) → us.Perm sel → Lay us G →
      RendX O (.base (.node c (.comp k))) G
  | html {c : List TFrame} {G : List (Tree TRef)} :
      (∀ t ∈ G, Foreign t) → RendX O (.base (.node c .html)) G
  | iterOne {c : List TFrame} {n : Node} {b : List Node} {ts : List (Tree TRef)} :
      RendX O (.base (.frag n 0 c 0 b)) ts → RendX O (.base (.iter c n b)) ts
  | iterMore {c : List TFrame} {n : Node} {b : List Node} {ts ts' : List (Tree TRef)} :
      RendX O (.base (.frag n 0 c 0 b)) ts → RendX O (.base (.iter c n b)) ts' →
      RendX O (.base (.iter c n b)) (ts ++ ts')
  | text {c : List TFrame} : RendX O (.base (.node c .text)) []
  | nil {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} : RendX O (.base (.frag o fi c j [])) []
  | cons {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node}
      {ts1 ts2 : List (Tree TRef)} :
      RendX O (.base (.node (⟨o, fi, j⟩ :: c) m)) ts1 → RendX O (.base (.frag o fi c (j + 1) ms)) ts2 →
      RendX O (.base (.frag o fi c j (m :: ms))) (ts1 ++ ts2)
  | nNil {o : Node} {c : List TFrame} {j : Nat} : RendX O (.named o c j []) []
  | nSkip {o : Node} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node} {Ns : List (Tree TRef)} :
      RendX O (.named o c (j + 1) ms) Ns → RendX O (.named o c j (m :: ms)) Ns
  | nInst {o : Node} {c : List TFrame} {j : Nat} {id : Nat} {tag : String} {as : List Attr}
      {kk : List Node} {ms : List Node} {d : List (String × String)} {ts : List (Tree TRef)}
      {Ns : List (Tree TRef)} (b : Bool) :
      hasSlotAttr as = true → AttrsOK O as d →
      RendX O (.base (.frag (.el id tag as kk) 0 (⟨o, 0, j⟩ :: c) 0 kk)) ts →
      RendX O (.named o c (j + 1) ms) Ns →
      RendX O (.named o c j (.el id tag as kk :: ms))
        (.mk { tag, attrs := d, src := some ⟨.el id tag as kk, ⟨o, 0, j⟩ :: c⟩, bears := b } ts :: Ns)

mutual

/-- Every render of `RendN` is a render of `RendX` (legacy.slot.named). -/
theorem rendX_of_rendN {O : AttrOracle} : ∀ {T : RTarget} {L : List (Tree TRef)},
    RendN O T L → RendX O (.base T) L
  | _, _, .el b hs hA h => .el b hs hA (rendX_of_rendN h)
  | _, _, .slotNone hs => .slotNone hs
  | _, _, .slotIn b w hs hws hwb hA h hG => .slotIn b w hs hws hwb hA (rendX_of_rendN h) hG
  | _, _, .dynNone => .dynNone
  | _, _, .dyn tag b hA h => .dyn tag b hA (rendX_of_rendN h)
  | _, _, .condNone h => .condNone h
  | _, _, .cond hi h => .cond hi (rendX_of_rendN h)
  | _, _, .eachNone => .eachNone
  | _, _, .eachAlt h => .eachAlt (rendX_of_rendN h)
  | _, _, .eachIter h => .eachIter (rendX_of_rendN h)
  | _, _, .compOwn hG => .compOwn hG
  | _, _, .comp h hG => .comp (rendX_of_rendN h) hG
  | _, _, .compNamed hD hN hs hp hl => by
    obtain ⟨Ns, hNs, he⟩ := namedX_of_namedN hN
    subst he
    exact .compNamed (rendX_of_rendN hD) hNs hs hp hl
  | _, _, .html hG => .html hG
  | _, _, .iterOne h => .iterOne (rendX_of_rendN h)
  | _, _, .iterMore h1 h2 => .iterMore (rendX_of_rendN h1) (rendX_of_rendN h2)
  | _, _, .text => .text
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (rendX_of_rendN h1) (rendX_of_rendN h2)

/-- Every list of named slot contents of `NamedN` is one of `RendX` (legacy.slot.named). -/
theorem namedX_of_namedN {O : AttrOracle} : ∀ {o : Node} {c : List TFrame} {j : Nat}
    {ms : List Node} {ps : List (List (Tree TRef))},
    NamedN O o c j ms ps → ∃ Ns, RendX O (.named o c j ms) Ns ∧ ps = Ns.map (fun t => [t])
  | _, _, _, _, _, .nil => ⟨[], .nNil, rfl⟩
  | _, _, _, _, _, .skip h => by
    obtain ⟨Ns, hN, he⟩ := namedX_of_namedN h
    exact ⟨Ns, .nSkip hN, he⟩
  | _, _, _, _, _, .inst b hs hA h hn => by
    obtain ⟨Ns, hN, he⟩ := namedX_of_namedN hn
    exact ⟨_, .nInst b hs hA (rendX_of_rendN h) hN, by simp [he]⟩

end

/-! ## Passed elements -/

/-- A tree is not the element instance of an element that is not passed to a slot: it is not an
    element instance, or its source has a `slot` attribute and is a child of a component
    (`slotSkip`, step 2.a.i of sec-possibleelementsiblings, legacy.slot-attr.early.placement). -/
def Bad (t : Tree TRef) : Prop := ∀ e, t.info.src = some e → slotSkip e.ctx e.node.attrs = true

/-- No tree of the list is the element instance of an element that is not passed to a slot. -/
def NoSrcN (L : List (Tree TRef)) : Prop := ∀ t ∈ L, Bad t

theorem nosrcN_of_nosrc {L : List (Tree TRef)} (h : NoSrc L) : NoSrcN L := by
  intro t ht e he
  rw [h t ht] at he; cases he

theorem nosrcN_append {A B : List (Tree TRef)} (hA : NoSrcN A) (hB : NoSrcN B) : NoSrcN (A ++ B) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hA t ht
  · exact hB t ht

theorem bad_none {i : Info TRef} {ks : List (Tree TRef)} (h : i.src = none) : Bad (.mk i ks) := by
  intro e he
  simp only [Tree.info] at he
  rw [h] at he; cases he

theorem bad_foreign {t : Tree TRef} (h : Foreign t) : Bad t := by
  intro e he
  rw [foreign_src h] at he; cases he

theorem nosrcN_mem {L : List (Tree TRef)} (h : NoSrcN L) {x : Tree TRef} (hx : x ∈ L) {e : TRef}
    (he : x.info.src = some e) (hg : slotSkip e.ctx e.node.attrs = false) : False := by
  have := h x hx e he
  rw [hg] at this; cases this

/-- The named slot contents of a component are element instances of passed elements
    (legacy.slot.attribute). -/
theorem rendX_named_bad {O : AttrOracle} {nt : NTgt} {L : List (Tree TRef)} (h : RendX O nt L) :
    ∀ k c j ms, nt = .named (.comp k) c j ms → NoSrcN L := by
  induction h with
  | nNil => intro _ _ _ _ _; simp [NoSrcN]
  | nSkip _ ih =>
    intro k c j ms hnt
    cases hnt
    exact ih k _ _ _ rfl
  | @nInst o c j id tag as kk ms d ts Ns b hs _ _ _ _ ih2 =>
    intro k c' j' ms' hnt
    cases hnt
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · intro e he
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      simp [slotSkip, ownerIsComp, Node.attrs, hs]
    · exact ih2 k _ _ _ rfl t ht
  | _ => intro _ _ _ _ hnt; cases hnt

/-- Every tree of a render of `Lay` from pieces with no element instance of an element that is
    not passed has none at its root (sec-css-analysis-template). -/
theorem lay_nosrcN {us : List (List (Tree TRef))} {G : List (Tree TRef)} (h : Lay us G)
    (hu : ∀ u ∈ us, NoSrcN u) : NoSrcN G := by
  induction h with
  | nil => simp [NoSrcN]
  | foreign ht _ ih =>
    intro t' ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact bad_foreign ht
    · exact ih hu t' ht'
  | piece _ ih =>
    exact nosrcN_append (hu _ (List.mem_cons_self ..))
      (ih fun u hu' => hu u (List.mem_cons_of_mem _ hu'))
  | wrap hws _ _ _ _ ih2 =>
    intro t' ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact bad_none hws
    · exact ih2 (fun u hu' => hu u (List.mem_append_right _ hu')) t' ht'

/-- In a render of `Lay` whose pieces are `D` once and pieces with no element instance of an
    element that is not passed, the trees at the top level outside `D` have none either; or `D`
    is not at the top level (sec-css-analysis-template, legacy.slot.default). -/
theorem lay_split {us : List (List (Tree TRef))} {G : List (Tree TRef)} (h : Lay us G)
    (D : List (Tree TRef)) : ∀ us1 us2, us = us1 ++ D :: us2 → (∀ u ∈ us1 ++ us2, NoSrcN u) →
      (∃ P Q, G = P ++ D ++ Q ∧ NoSrcN P ∧ NoSrcN Q) ∨ NoSrcN G := by
  induction h with
  | nil => intro us1 us2 h; simp at h
  | @foreign us t G ht _ ih =>
    intro us1 us2 hus hu
    rcases ih us1 us2 hus hu with ⟨P, Q, rfl, hP, hQ⟩ | hG
    · refine Or.inl ⟨t :: P, Q, by simp, ?_, hQ⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact bad_foreign ht
      · exact hP x hx
    · refine Or.inr fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact bad_foreign ht
      · exact hG x hx
  | @piece us p G hL ih =>
    intro us1 us2 hus hu
    rcases us1 with _ | ⟨u, us1⟩
    · simp only [List.nil_append, List.cons.injEq] at hus
      obtain ⟨rfl, rfl⟩ := hus
      exact Or.inl ⟨[], G, by simp, by simp [NoSrcN], lay_nosrcN hL (fun u hu' => hu u (by simpa using hu'))⟩
    · simp only [List.cons_append, List.cons.injEq] at hus
      obtain ⟨rfl, hus⟩ := hus
      have hp : NoSrcN p := hu p (by simp)
      rcases ih us1 us2 hus (fun u' hu' => hu u' (by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hu' ⊢
          exact Or.inr hu')) with ⟨P, Q, rfl, hP, hQ⟩ | hG
      · exact Or.inl ⟨p ++ P, Q, by simp, nosrcN_append hp hP, hQ⟩
      · exact Or.inr (nosrcN_append hp hG)
  | @wrap usA usB w G1 G2 hws _ hL1 hL2 _ ih2 =>
    intro us1 us2 hus hu
    rcases split_app hus with ⟨A', hB, hA⟩ | ⟨B1, hA, hB⟩
    · rcases ih2 A' us2 hB (fun u hu' => hu u (by
          rw [hA]; simp only [List.mem_append] at hu' ⊢
          rcases hu' with hu' | hu'
          · exact Or.inl (Or.inr hu')
          · exact Or.inr hu')) with ⟨P, Q, rfl, hP, hQ⟩ | hG
      · refine Or.inl ⟨.mk w G1 :: P, Q, by simp, ?_, hQ⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact bad_none hws
        · exact hP x hx
      · refine Or.inr fun x hx => ?_
        rcases List.mem_cons.mp hx with rfl | hx
        · exact bad_none hws
        · exact hG x hx
    · have hG2 : NoSrcN G2 := lay_nosrcN hL2 (fun u hu' => hu u (by
        rw [hB]; simp [hu']))
      refine Or.inr fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact bad_none hws
      · exact hG2 x hx

/-- The pieces of `compNamed` are `D` once and named slot contents, or named slot contents only
    (legacy.slot.named, legacy.slot.default). -/
theorem pieces_split {D : List (Tree TRef)} {Ns : List (Tree TRef)} (hN : NoSrcN Ns)
    {sel us : List (List (Tree TRef))} (hs : sel.Sublist (D :: Ns.map (fun t => [t])))
    (hp : us.Perm sel) :
    (∃ us1 us2, us = us1 ++ D :: us2 ∧ ∀ u ∈ us1 ++ us2, NoSrcN u) ∨ ∀ u ∈ us, NoSrcN u := by
  have hnamed : ∀ u ∈ Ns.map (fun t => [t]), NoSrcN u := by
    intro u hu
    simp only [List.mem_map] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hN x ht
  rcases List.sublist_cons_iff.mp hs with hs | ⟨sel', rfl, hs'⟩
  · exact Or.inr fun u hu => hnamed u (hs.subset (hp.subset hu))
  · have hD : D ∈ us := hp.symm.subset (List.mem_cons_self ..)
    obtain ⟨us1, us2, rfl⟩ := List.append_of_mem hD
    refine Or.inl ⟨us1, us2, rfl, fun u hu => ?_⟩
    have hp' : (us1 ++ us2).Perm sel' := by
      have := (List.perm_middle (a := D) (l₁ := us1) (l₂ := us2)).symm.trans hp
      exact List.Perm.cons_inv this
    exact hnamed u (hs'.subset (hp'.subset hu))

/-- The top level of the render of a component of `compNamed`: its default slot content between
    trees with no element instance of an element that is not passed, or no such element instance
    at all (legacy.slot.named, legacy.slot.default). -/
theorem compNamed_split {D G Ns : List (Tree TRef)} {sel us : List (List (Tree TRef))}
    (hN : NoSrcN Ns) (hs : sel.Sublist (D :: Ns.map (fun t => [t]))) (hp : us.Perm sel)
    (hL : Lay us G) : (∃ P Q, G = P ++ D ++ Q ∧ NoSrcN P ∧ NoSrcN Q) ∨ NoSrcN G := by
  rcases pieces_split hN hs hp with ⟨us1, us2, hus, hu⟩ | hu
  · exact lay_split hL D us1 us2 hus hu
  · exact Or.inr (lay_nosrcN hL hu)

theorem mem_midN {P R Q A B : List (Tree TRef)} {x : Tree TRef} (hP : NoSrcN P) (hQ : NoSrcN Q)
    {e : TRef} (hx : x.info.src = some e) (hg : slotSkip e.ctx e.node.attrs = false)
    (h : P ++ R ++ Q = A ++ x :: B) :
    ∃ A' B', R = A' ++ x :: B' ∧ A = P ++ A' ∧ B = B' ++ Q := by
  rcases split_app h with ⟨A'', hQ', _⟩ | ⟨B1, h1, hB⟩
  · exact (nosrcN_mem hQ (by rw [hQ']; simp) hx hg).elim
  · rcases split_app h1 with ⟨A', hR, hA⟩ | ⟨B2, hP', _⟩
    · exact ⟨A', B1, hR, hA, hB⟩
    · exact (nosrcN_mem hP (by rw [hP']; simp) hx hg).elim

theorem mem_mid2N {P R Q A B C : List (Tree TRef)} {x y : Tree TRef} (hP : NoSrcN P) (hQ : NoSrcN Q)
    {e e' : TRef} (hx : x.info.src = some e') (hgx : slotSkip e'.ctx e'.node.attrs = false)
    (hy : y.info.src = some e) (hgy : slotSkip e.ctx e.node.attrs = false)
    (h : P ++ R ++ Q = A ++ x :: (B ++ y :: C)) :
    ∃ A' C', R = A' ++ x :: (B ++ y :: C') := by
  obtain ⟨A', B', hR, _, hB⟩ := mem_midN hP hQ hx hgx h
  rcases split_app hB.symm with ⟨A'', hQ', _⟩ | ⟨C', hB', _⟩
  · exact (nosrcN_mem hQ (by rw [hQ']; simp) hy hgy).elim
  · exact ⟨A', C', by rw [hR, hB']⟩

/-! ## A definitely entry means a nonempty render -/

theorem rendX_def {O : AttrOracle} {nt : NTgt} {L : List (Tree TRef)} (h : RendX O nt L) :
    ∀ T, nt = .base T → hasDef (scanTS true T).1 = true → L ≠ [] := by
  induction h with
  | el => intro _ _ _; simp
  | @slotNone c id tag as k hs => intro T hT; cases hT; simp [scanTS, scanOneS_el, hs, hasDef]
  | slotIn => intro _ _ _; simp
  | dynNone => intro T hT; cases hT; simp [scanTS, scanOneS_dyn, hasDef]
  | dyn => intro _ _ _; simp
  | @condNone c fs pk hn =>
    intro T hT; cases hT
    simp only [scanTS, scanOneS_cond, nestedFragsS_none true _ c fs 0 hn]
    simp [hasDef_allProbably]
  | @cond c fs pk i f ts hi _ ih =>
    intro T hT; cases hT
    simp only [scanTS, scanOneS_cond]
    intro hd
    split at hd
    · rename_i hex
      have := (nestedFragsS_get true (.cond fs pk) c fs 0 i f hi).1 hex
      rw [Nat.zero_add] at this
      exact ih _ rfl this
    · simp [hasDef_allProbably] at hd
  | eachNone => intro T hT; cases hT; simp [scanTS, scanOneS_each, nestedOptS_none, hasDef_allProbably]
  | @eachAlt c b a pk ts _ ih =>
    intro T hT; cases hT
    simp only [scanTS, scanOneS_each, nestedOptS_some]
    intro hd
    split at hd
    · rename_i hex
      simp only [Bool.and_eq_true] at hex
      exact ih _ rfl hex.2
    · simp [hasDef_allProbably] at hd
  | @eachIter c b a pk ts _ ih =>
    intro T hT; cases hT
    simp only [scanTS, scanOneS_each]
    intro hd
    split at hd
    · rename_i hex
      simp only [Bool.and_eq_true] at hex
      exact ih _ rfl hex.1
    · simp [hasDef_allProbably] at hd
  | compOwn => intro T hT; cases hT; simp [scanTS, scanOneS_comp, hasDef, allProbably]
  | comp => intro T hT; cases hT; simp [scanTS, scanOneS_comp, hasDef, allProbably]
  | compNamed => intro T hT; cases hT; simp [scanTS, scanOneS_comp, hasDef, allProbably]
  | html => intro T hT; cases hT; simp [scanTS, scanOneS_html, hasDef]
  | iterOne _ ih => intro T hT; cases hT; exact ih (.frag _ 0 _ 0 _) rfl
  | @iterMore c n b ts ts' _ _ ih1 _ =>
    intro T hT; cases hT
    intro hd
    have := ih1 (.frag _ 0 _ 0 _) rfl hd
    simp [this]
  | text => intro T hT; cases hT; simp [scanTS, scanOneS_text, hasDef]
  | nil => intro T hT; cases hT; simp [scanTS, scanBwdS_nil, hasDef]
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    intro T hT; cases hT
    simp only [scanTS, scanBwdS_cons]
    intro hd
    split at hd
    · have := ih2 _ rfl hd; simp [this]
    · simp only [hasDef_append, Bool.or_eq_true] at hd
      rcases hd with hd | hd
      · have := ih2 _ rfl hd; simp [this]
      · have := ih1 _ rfl hd; simp [this]
  | nNil => intro T hT; cases hT
  | nSkip => intro T hT; cases hT
  | nInst => intro T hT; cases hT

theorem rendX_stop {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendX O (.base T) L) :
    (scanTS true T).2 = true → L ≠ [] := by
  intro hs
  apply rendX_def h T rfl
  cases T with
  | node c m => exact scanOneS_stop_def true c m hs
  | frag o fi c j ns => exact scanBwdS_stop_def true o fi c ns j hs
  | iter c n b => exact scanBwdS_stop_def true n 0 c b 0 hs

/-! ## The last element instances of a render are found by the scan -/

/-- **The scan finds the last element instances of a render that are not passed**
    (sec-possibleelementsiblings, step 4.b of NestedSiblings). -/
theorem rendX_last {O : AttrOracle} {nt : NTgt} {L : List (Tree TRef)} (h : RendX O nt L)
    (adj : Bool) : ∀ T, nt = .base T → ∀ (A : List (Tree TRef)) (x : Tree TRef) (B : List (Tree TRef)),
      L = A ++ x :: B → ∀ e', x.info.src = some e' → slotSkip e'.ctx e'.node.attrs = false →
        (adj = true → B = []) → ∃ b, (Sib.el e', b) ∈ (scanTS adj T).1 := by
  induction h with
  | @el c id tag as k d ts b hs _ _ _ =>
    intro T hT; cases hT
    intro A x B hL e' he _ _
    obtain ⟨rfl, -, -⟩ := single_split hL
    simp only [Tree.info, Option.some.injEq] at he
    subst he
    exact ⟨true, by simp [scanTS, scanOneS_el, hs]⟩
  | slotNone => intro T hT; cases hT; intro A x B hL; simp at hL
  | @slotIn c id tag as k d ts G b w _ hws _ _ _ _ _ =>
    intro T hT; cases hT
    intro A x B hL e' he _ _
    obtain ⟨rfl, -, -⟩ := single_split hL
    simp [Tree.info, hws] at he
  | dynNone => intro T hT; cases hT; intro A x B hL; simp at hL
  | @dyn c id rt as k d ts tag b _ _ _ =>
    intro T hT; cases hT
    intro A x B hL e' he _ _
    obtain ⟨rfl, -, -⟩ := single_split hL
    simp only [Tree.info, Option.some.injEq] at he
    subst he
    exact ⟨false, by simp [scanTS, scanOneS_dyn]⟩
  | condNone => intro T hT; cases hT; intro A x B hL; simp at hL
  | @cond c fs pk i f ts hi _ ih =>
    intro T hT; cases hT
    intro A x B hL e' he hg hB
    obtain ⟨b, hb⟩ := ih _ rfl A x B hL e' he hg hB
    have hm := (nestedFragsS_get adj (.cond fs pk) c fs 0 i f hi).2 _ (by rw [Nat.zero_add]; exact hb)
    simp only [scanTS, scanOneS_cond]
    exact mem_ite_allProbably hm _
  | eachNone => intro T hT; cases hT; intro A x B hL; simp at hL
  | @eachAlt c b a pk ts _ ih =>
    intro T hT; cases hT
    intro A x B hL e' he hg hB
    obtain ⟨b', hb⟩ := ih _ rfl A x B hL e' he hg hB
    simp only [scanTS] at hb
    simp only [scanTS, scanOneS_each, nestedOptS_some]
    split
    · exact ⟨b', List.mem_append_right _ hb⟩
    · exact ⟨false, mem_allProbably (List.mem_append_right _ hb)⟩
  | @eachIter c b a pk ts _ ih =>
    intro T hT; cases hT
    intro A x B hL e' he hg hB
    obtain ⟨b', hb⟩ := ih _ rfl A x B hL e' he hg hB
    simp only [scanTS, scanOneS_each]
    split
    · exact ⟨b', List.mem_append_left _ hb⟩
    · exact ⟨false, mem_allProbably (List.mem_append_left _ hb)⟩
  | compOwn hG =>
    intro T hT; cases hT
    intro A x B hL e' he; exact (foreign_all_src hG hL he).elim
  | @comp c k ts G _ hG ih =>
    intro T hT; cases hT
    intro A x B hL e' he hg hB
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · obtain ⟨A', B', hts, _, hB'⟩ := mem_mid hP hQ (by simp [he]) hL
      obtain ⟨b', hb⟩ := ih _ rfl A' x B' hts e' he hg
        (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.1)
      simp only [scanTS, scanOneS_comp]
      exact ⟨false, List.mem_cons_of_mem _ (mem_allProbably hb)⟩
    · exact (nosrc_mem hN (x := x) (by rw [hL]; simp) (by simp [he])).elim
  | @compNamed c k D G Ns sel us _ hN hs hp hLay ihD _ =>
    intro T hT; cases hT
    intro A x B hL e' he hg hB
    rcases compNamed_split (rendX_named_bad hN k c 0 k rfl) hs hp hLay with ⟨P, Q, rfl, hP, hQ⟩ | hG
    · obtain ⟨A', B', hts, _, hB'⟩ := mem_midN hP hQ he hg hL
      obtain ⟨b', hb⟩ := ihD _ rfl A' x B' hts e' he hg
        (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.1)
      simp only [scanTS, scanOneS_comp]
      exact ⟨false, List.mem_cons_of_mem _ (mem_allProbably hb)⟩
    · exact (nosrcN_mem hG (x := x) (by rw [hL]; simp) he hg).elim
  | html hG =>
    intro T hT; cases hT
    intro A x B hL e' he; exact (foreign_all_src hG hL he).elim
  | iterOne _ ih => intro T hT; cases hT; exact ih (.frag _ 0 _ 0 _) rfl
  | @iterMore c n b ts ts' _ _ ih1 ih2 =>
    intro T hT; cases hT
    intro A x B hL e' he hg hB
    rcases split_app hL with ⟨A', h2, -⟩ | ⟨B1, h1, hB1⟩
    · exact ih2 _ rfl A' x B h2 e' he hg hB
    · exact ih1 (.frag _ 0 _ 0 _) rfl A x B1 h1 e' he hg
        (fun ha => by have := hB ha; rw [hB1] at this; simp at this; exact this.1)
  | text => intro T hT; cases hT; intro A x B hL; simp at hL
  | nil => intro T hT; cases hT; intro A x B hL; simp at hL
  | @cons o fi c j m ms ts1 ts2 h1 h2 ih1 ih2 =>
    intro T hT; cases hT
    intro A x B hL e' he hg hB
    simp only [scanTS, scanBwdS_cons]
    rcases split_app hL with ⟨A', h2', -⟩ | ⟨B1, h1', hB1⟩
    · obtain ⟨b', hb⟩ := ih2 _ rfl A' x B h2' e' he hg hB
      split
      · exact ⟨b', hb⟩
      · exact ⟨b', List.mem_append_left _ hb⟩
    · have hs2 : (scanBwdS .bwd adj o fi c (j + 1) ms).2 = false := by
        cases adj
        · exact scanBwdS_nostop o fi c ms (j + 1)
        · have hts2 : ts2 = [] := by have := hB rfl; rw [hB1] at this; simp at this; exact this.2
          cases hx : (scanBwdS .bwd true o fi c (j + 1) ms).2
          · rfl
          · exact absurd hts2 (rendX_stop h2 (by simpa [scanTS] using hx))
      obtain ⟨b', hb⟩ := ih1 _ rfl A x B1 h1' e' he hg
        (fun ha => by have := hB ha; rw [hB1] at this; simp at this; exact this.1)
      rw [hs2]
      exact ⟨b', List.mem_append_right _ hb⟩
  | nNil => intro T hT; cases hT
  | nSkip => intro T hT; cases hT
  | nInst => intro T hT; cases hT

/-- An element with a `slot` attribute in the children of a component renders no element
    instance in place (legacy.slot-attr.early.placement). -/
theorem rendX_slot_nosrc {O : AttrOracle} {c : List TFrame} {m : Node} {ts : List (Tree TRef)}
    (h : RendX O (.base (.node c m)) ts) : ∀ id tag as k, m = .el id tag as k → slotSkip c as = true →
      NoSrc ts := by
  intro id tag as k hm hs
  subst hm
  cases h with
  | el _ hs' _ _ => rw [hs] at hs'; cases hs'
  | slotNone _ => intro t ht; simp at ht
  | slotIn _ w _ hws _ _ _ _ =>
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact hws

/-! ## The search from an element instance -/

/-- **The search from an element instance that is not passed** (sec-possibleelementsiblings,
    step 2): `rendI_walk` for every render of `RendX`, for element instances of elements that are
    not passed to a slot. -/
theorem rendX_walk {O : AttrOracle} {nt : NTgt} {L : List (Tree TRef)} (h : RendX O nt L)
    (adj : Bool) : ∀ T, nt = .base T → ZeroFix.TOK T →
    (∀ (B : List (Tree TRef)) (y : Tree TRef) (C : List (Tree TRef)), L = B ++ y :: C →
      ∀ e, y.info.src = some e → slotSkip e.ctx e.node.attrs = false → (adj = true → B = []) →
        ∀ z ∈ psExtS adj T, z ∈ possibleSiblingsS .bwd adj e.ctx) ∧
    (∀ (A : List (Tree TRef)) (x : Tree TRef) (B : List (Tree TRef)) (y : Tree TRef)
      (C : List (Tree TRef)), L = A ++ x :: (B ++ y :: C) →
      ∀ e e', y.info.src = some e → x.info.src = some e' → slotSkip e.ctx e.node.attrs = false →
        slotSkip e'.ctx e'.node.attrs = false → (adj = true → B = []) →
        ∃ b, (Sib.el e', b) ∈ possibleSiblingsS .bwd adj e.ctx) := by
  induction h with
  | @el c id tag as k d ts b _ _ _ _ =>
    intro T hT _; cases hT
    refine ⟨?_, ?_⟩
    · intro B y C hL e he _ _ z hz
      obtain ⟨rfl, -, -⟩ := single_split hL
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact hz
    · intro A x B y C hL
      have := (single_split hL).2.2
      simp at this
  | slotNone => intro T hT _; cases hT; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @slotIn c id tag as k d ts G b w _ hws _ _ _ _ _ =>
    intro T hT _; cases hT
    refine ⟨?_, ?_⟩
    · intro B y C hL e he _
      obtain ⟨rfl, -, -⟩ := single_split hL
      simp [Tree.info, hws] at he
    · intro A x B y C hL
      have := (single_split hL).2.2
      simp at this
  | dynNone => intro T hT _; cases hT; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @dyn c id rt as k d ts tag b _ _ _ =>
    intro T hT _; cases hT
    refine ⟨?_, ?_⟩
    · intro B y C hL e he _ _ z hz
      obtain ⟨rfl, -, -⟩ := single_split hL
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact hz
    · intro A x B y C hL
      have := (single_split hL).2.2
      simp at this
  | condNone => intro T hT _; cases hT; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @cond c fs pk i f ts hi _ ih =>
    intro T hT _; cases hT
    have hT : ZeroFix.TOK (.frag (.cond fs pk) i c 0 f) := by
      simp [ZeroFix.TOK, Node.frag, Node.frags, hi]
    obtain ⟨ihX, ihW⟩ := ih _ rfl hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hg hB z hz
    simp only [psExtS] at hz
    apply ihX B y C hL e he hg hB
    simp only [psExtS, psS_zero, contOfS]
    exact hz
  | eachNone => intro T hT _; cases hT; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @eachAlt c b a pk ts _ ih =>
    intro T hT _; cases hT
    have hT : ZeroFix.TOK (.frag (.each b (some a) pk) 1 c 0 a) := by
      simp [ZeroFix.TOK, Node.frag, Node.frags]
    obtain ⟨ihX, ihW⟩ := ih _ rfl hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hg hB z hz
    simp only [psExtS] at hz
    apply ihX B y C hL e he hg hB
    simp only [psExtS, psS_zero, contOfS]
    simpa using hz
  | @eachIter c b a pk ts _ ih =>
    intro T hT _; cases hT
    have hT : ZeroFix.TOK (.iter c (.each b a pk) b) := ⟨a, pk, rfl⟩
    obtain ⟨ihX, ihW⟩ := ih _ rfl hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hg hB z hz
    simp only [psExtS] at hz
    apply ihX B y C hL e he hg hB
    simp only [psExtS, psS_zero, contOfS]
    simp [hz]
  | compOwn hG =>
    intro T hT _; cases hT
    refine ⟨?_, ?_⟩
    · intro B y C hL e he; exact (foreign_all_src hG hL he).elim
    · intro A x B y C hL e e' _ he'; exact (foreign_all_src hG hL he').elim
  | @comp c k ts G _ hG ih =>
    intro T hT _; cases hT
    have hT : ZeroFix.TOK (.frag (.comp k) 0 c 0 k) := by simp [ZeroFix.TOK, Node.frag, Node.frags]
    obtain ⟨ihX, ihW⟩ := ih _ rfl hT
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he hg hB z hz
        obtain ⟨A', B', hts, hA', _⟩ := mem_mid hP hQ (by simp [he]) hL
        apply ihX A' y B' hts e he hg (fun ha => by have := hB ha; rw [hA'] at this; simp at this; exact this.2)
        simp only [psExtS, psS_zero, contOfS]
        exact hz
      · intro A x B y C hL e e' he he' hg hg' hB
        obtain ⟨A', C', hts⟩ := mem_mid2 hP hQ (by simp [he']) (by simp [he]) hL
        exact ihW A' x B y C' hts e e' he he' hg hg' hB
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he; exact (nosrc_mem hN (x := y) (by rw [hL]; simp) (by simp [he])).elim
      · intro A x B y C hL e e' _ he'
        exact (nosrc_mem hN (x := x) (by rw [hL]; simp) (by simp [he'])).elim
  | @compNamed c k D G Ns sel us _ hN hs hp hLay ihD _ =>
    intro T hT _; cases hT
    have hT : ZeroFix.TOK (.frag (.comp k) 0 c 0 k) := by simp [ZeroFix.TOK, Node.frag, Node.frags]
    obtain ⟨ihX, ihW⟩ := ihD _ rfl hT
    rcases compNamed_split (rendX_named_bad hN k c 0 k rfl) hs hp hLay with ⟨P, Q, rfl, hP, hQ⟩ | hG
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he hg hB z hz
        obtain ⟨A', B', hts, hA', _⟩ := mem_midN hP hQ he hg hL
        apply ihX A' y B' hts e he hg (fun ha => by have := hB ha; rw [hA'] at this; simp at this; exact this.2)
        simp only [psExtS, psS_zero, contOfS]
        exact hz
      · intro A x B y C hL e e' he he' hg hg' hB
        obtain ⟨A', C', hts⟩ := mem_mid2N hP hQ he' hg' he hg hL
        exact ihW A' x B y C' hts e e' he he' hg hg' hB
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he hg; exact (nosrcN_mem hG (x := y) (by rw [hL]; simp) he hg).elim
      · intro A x B y C hL e e' _ he' _ hg'
        exact (nosrcN_mem hG (x := x) (by rw [hL]; simp) he' hg').elim
  | html hG =>
    intro T hT _; cases hT
    refine ⟨?_, ?_⟩
    · intro B y C hL e he; exact (foreign_all_src hG hL he).elim
    · intro A x B y C hL e e' _ he'; exact (foreign_all_src hG hL he').elim
  | @iterOne c n b ts _ ih =>
    intro T hT hTk; cases hT
    obtain ⟨a, pk, rfl⟩ := hTk
    have hT' : ZeroFix.TOK (.frag (.each b a pk) 0 c 0 b) := by simp [ZeroFix.TOK, Node.frag, Node.frags]
    exact ih (.frag _ 0 _ 0 _) rfl hT'
  | @iterMore c n b ts ts' h1 _ ih1 ih2 =>
    intro T hT hTk; cases hT
    obtain ⟨a, pk, rfl⟩ := hTk
    have hT' : ZeroFix.TOK (.frag (.each b a pk) 0 c 0 b) := by simp [ZeroFix.TOK, Node.frag, Node.frags]
    obtain ⟨ihX1, ihW1⟩ := ih1 (.frag _ 0 _ 0 _) rfl hT'
    obtain ⟨ihX2, ihW2⟩ := ih2 _ rfl ⟨a, pk, rfl⟩
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hg hB z hz
      rcases split_app hL with ⟨B', h2, hB'⟩ | ⟨C1, h1', _⟩
      · exact ihX2 B' y C h2 e he hg (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2) z hz
      · exact ihX1 B y C1 h1' e he hg hB z hz
    · intro A x B y C hL e e' he he' hg hg' hB
      rcases split_app hL with ⟨A', h2, -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2 e e' he he' hg hg' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · have hx := ihX2 B2 y C h2' e he hg (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendX_last h1 adj (.frag _ 0 _ 0 _) rfl A x B1 h1' e' he' hg'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          obtain ⟨b', hb'⟩ := mem_nestedS_each adj c b a pk e' bb (by simpa [scanTS] using hbb)
          refine ⟨b', hx _ ?_⟩
          simp only [psExtS, psS_zero, contOfS, ↓reduceIte, List.mem_append]
          exact Or.inl hb'
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hg hg' hB
  | text => intro T hT _; cases hT; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | nil => intro T hT _; cases hT; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @cons o fi c j m ms ts1 ts2 h1 h2 ih1 ih2 =>
    intro T hT hTk; cases hT
    have hT2 : ZeroFix.TOK (.frag o fi c (j + 1) ms) := by
      simp only [ZeroFix.TOK] at hTk ⊢
      rw [← List.drop_drop, hTk]; rfl
    obtain ⟨ihX1, ihW1⟩ := ih1 _ rfl trivial
    obtain ⟨ihX2, ihW2⟩ := ih2 _ rfl hT2
    have hnostop : (adj = true → ts1 = []) → (sibNodeS adj (⟨o, fi, j⟩ :: c) m).2 = false := by
      intro h0
      cases adj
      · exact sibNodeS_nostop _ m
      · cases hx : (sibNodeS true (⟨o, fi, j⟩ :: c) m).2
        · rfl
        · exact absurd (h0 rfl) (rendX_stop h1 (by simpa [scanTS] using sibNodeS_stop true _ m hx))
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hg hB z hz
      rcases split_app hL with ⟨B', h2', hB'⟩ | ⟨C1, h1', _⟩
      · have hB0 : adj = true → ts1 = [] := fun ha => by
          have := hB ha; rw [hB'] at this; simp at this; exact this.1
        apply ihX2 B' y C h2' e he hg (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2)
        exact psS_shift adj o fi j c m ms hTk (hnostop hB0) z hz
      · exact ihX1 B y C1 h1' e he hg hB z hz
    · intro A x B y C hL e e' he he' hg hg' hB
      rcases split_app hL with ⟨A', h2', -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2' e e' he he' hg hg' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · have hx := ihX2 B2 y C h2' e he hg (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendX_last h1 adj _ rfl A x B1 h1' e' he' hg'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          have hsl : ∀ id tag as k, m = .el id tag as k → slotSkip (⟨o, fi, j⟩ :: c) as = false := by
            intro id tag as k hm
            cases hsk : slotSkip (⟨o, fi, j⟩ :: c) as
            · rfl
            · exact (nosrc_mem (rendX_slot_nosrc h1 id tag as k hm hsk) (x := x)
                (by rw [h1']; simp) (by simp [he'])).elim
          obtain ⟨bb', hsn⟩ := sibNodeS_mem adj (⟨o, fi, j⟩ :: c) m hsl e' bb (by simpa [scanTS] using hbb)
          refine ⟨bb', hx _ ?_⟩
          simp only [psExtS]
          exact psS_first adj o fi j c m ms hTk _ hsn
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hg hg' hB
  | nNil => intro T hT; cases hT
  | nSkip => intro T hT; cases hT
  | nInst => intro T hT; cases hT

/-! ## The document -/

/-- No two trees of the list are element instances of elements that are not passed to a slot
    (sec-styling-terms, legacy.slot-attr.early.placement). -/
def SparseN (L : List (Tree TRef)) : Prop :=
  ∀ A x B y C, L = A ++ x :: (B ++ y :: C) → Bad x ∨ Bad y

/-- The children of an element of the document: a render of a fragment between trees with no
    element instance of an element that is not passed, or a list with at most one such element
    instance (sec-css-analysis-template, legacy.slot.named). -/
def KidsOKN (O : AttrOracle) (L : List (Tree TRef)) : Prop :=
  (∃ (o : Node) (fi : Nat) (c : List TFrame) (P R Q : List (Tree TRef)), L = P ++ R ++ Q ∧ NoSrcN P ∧
    NoSrcN Q ∧ RendX O (.base (.frag o fi c 0 (o.frag fi))) R) ∨ SparseN L

/-- A tree whose children, at every level, satisfy `KidsOKN` (sec-css-analysis-template). -/
inductive FTN (O : AttrOracle) : Tree TRef → Prop where
  | mk {i : Info TRef} {kids : List (Tree TRef)} : KidsOKN O kids → (∀ k ∈ kids, FTN O k) →
      FTN O (.mk i kids)

theorem sparseN_of_sparse {L : List (Tree TRef)} (h : Sparse L) : SparseN L := by
  intro A x B y C hL
  rcases h A x B y C hL with h | h
  · exact Or.inl fun e he => by rw [h] at he; cases he
  · exact Or.inr fun e he => by rw [h] at he; cases he

theorem nosrcN_sparseN {L : List (Tree TRef)} (h : NoSrcN L) : SparseN L := by
  intro A x B y C hL
  exact Or.inl (h x (by rw [hL]; simp))

theorem foreign_ftn (O : AttrOracle) {t : Tree TRef} (h : Foreign t) : FTN O t := by
  induction h with
  | @mk i kids _ _ hk ih =>
    exact FTN.mk (Or.inr (sparseN_of_sparse (nosrc_sparse fun k hk' => foreign_src (hk k hk')))) ih

theorem around_ftn (O : AttrOracle) {ts G : List (Tree TRef)} (h : Around ts G)
    (hts : ∀ t ∈ ts, FTN O t)
    (hK : ∀ P Q, NoSrc P → NoSrc Q → KidsOKN O (P ++ ts ++ Q)) : ∀ t ∈ G, FTN O t := by
  induction h with
  | here => exact hts
  | @pad G P Q hP hQ _ ih =>
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact foreign_ftn O (hP t ht)
    · exact ih t ht
    · exact foreign_ftn O (hQ t ht)
  | @wrap G w _ _ hG ih =>
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    refine FTN.mk ?_ ih
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · exact hK P Q hP hQ
    · exact Or.inr (sparseN_of_sparse (nosrc_sparse hN))

/-- The pieces of a render of `Lay`: `D` once among pieces with no element instance of an
    element that is not passed, or only such pieces (legacy.slot.named, legacy.slot.default). -/
def HusP (D : List (Tree TRef)) (us : List (List (Tree TRef))) : Prop :=
  (∃ us1 us2, us = us1 ++ D :: us2 ∧ ∀ u ∈ us1 ++ us2, NoSrcN u) ∨ ∀ u ∈ us, NoSrcN u

theorem husP_split {D : List (Tree TRef)} {usA usB : List (List (Tree TRef))}
    (h : HusP D (usA ++ usB)) : HusP D usA ∧ HusP D usB := by
  rcases h with ⟨us1, us2, hus, hu⟩ | hu
  · rcases split_app hus with ⟨A', hB, hA⟩ | ⟨B1, hA, hB⟩
    · refine ⟨Or.inr fun u hu' => hu u ?_, Or.inl ⟨A', us2, hB, fun u hu' => hu u ?_⟩⟩
      · rw [hA]; simp [hu']
      · rw [hA]; simp only [List.mem_append] at hu' ⊢
        rcases hu' with hu' | hu'
        · exact Or.inl (Or.inr hu')
        · exact Or.inr hu'
    · refine ⟨Or.inl ⟨us1, B1, hA, fun u hu' => hu u ?_⟩, Or.inr fun u hu' => hu u ?_⟩
      · rw [hB]; simp only [List.mem_append] at hu' ⊢
        rcases hu' with hu' | hu'
        · exact Or.inl hu'
        · exact Or.inr (Or.inl hu')
      · rw [hB]; simp [hu']
  · exact ⟨Or.inr fun u hu' => hu u (List.mem_append_left _ hu'),
      Or.inr fun u hu' => hu u (List.mem_append_right _ hu')⟩

theorem lay_kidsOKN (O : AttrOracle) {us : List (List (Tree TRef))} {G : List (Tree TRef)} (h : Lay us G)
    {D : List (Tree TRef)} {o : Node} {fi : Nat} {c : List TFrame}
    (hD : RendX O (.base (.frag o fi c 0 (o.frag fi))) D) (hu : HusP D us) : KidsOKN O G := by
  rcases hu with ⟨us1, us2, hus, hu⟩ | hu
  · rcases lay_split h D us1 us2 hus hu with ⟨P, Q, rfl, hP, hQ⟩ | hG
    · exact Or.inl ⟨o, fi, c, P, D, Q, rfl, hP, hQ, hD⟩
    · exact Or.inr (nosrcN_sparseN hG)
  · exact Or.inr (nosrcN_sparseN (lay_nosrcN h hu))

theorem lay_ftn (O : AttrOracle) {us : List (List (Tree TRef))} {G : List (Tree TRef)} (h : Lay us G)
    {D : List (Tree TRef)} {o : Node} {fi : Nat} {c : List TFrame}
    (hD : RendX O (.base (.frag o fi c 0 (o.frag fi))) D) :
    HusP D us → (∀ u ∈ us, ∀ t ∈ u, FTN O t) → ∀ t ∈ G, FTN O t := by
  induction h with
  | nil => intro _ _ t ht; simp at ht
  | foreign hf _ ih =>
    intro hu hus t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact foreign_ftn O hf
    · exact ih hu hus t ht
  | @piece us p G _ ih =>
    intro hu hus t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hus p (List.mem_cons_self ..) t ht
    · have hu' : HusP D us := by
        have := (husP_split (usA := [p]) (usB := us) (by simpa using hu)).2
        exact this
      exact ih hu' (fun u hu'' => hus u (List.mem_cons_of_mem _ hu'')) t ht
  | @wrap usA usB w G1 G2 _ _ hL1 _ ih1 ih2 =>
    intro hu hus t ht
    obtain ⟨huA, huB⟩ := husP_split hu
    rcases List.mem_cons.mp ht with rfl | ht
    · exact FTN.mk (lay_kidsOKN O hL1 hD huA)
        (ih1 huA (fun u hu' => hus u (List.mem_append_left _ hu')))
    · exact ih2 huB (fun u hu' => hus u (List.mem_append_right _ hu')) t ht

/-- **Every tree of a render satisfies `FTN`** (sec-css-analysis-template, legacy.slot.named). -/
theorem rendX_ftn (O : AttrOracle) {nt : NTgt} {ts : List (Tree TRef)} (h : RendX O nt ts) :
    ∀ T ∈ ts, FTN O T := by
  induction h with
  | @el c id tag as k d ts b _ _ hR ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.el id tag as k).frag 0 = k := by simp [Node.frag, Node.frags]
    exact FTN.mk (Or.inl ⟨.el id tag as k, 0, c, [], ts, [], by simp, by simp [NoSrcN], by simp [NoSrcN],
      by rw [hk]; exact hR⟩) ih
  | slotNone => intro T hT; simp at hT
  | @slotIn c id tag as k d ts G b w _ _ _ _ hR hG ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.el id tag as k).frag 0 = k := by simp [Node.frag, Node.frags]
    have hinst : FTN O (.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts) :=
      FTN.mk (Or.inl ⟨.el id tag as k, 0, c, [], ts, [], by simp, by simp [NoSrcN], by simp [NoSrcN],
        by rw [hk]; exact hR⟩) ih
    have hG' := around_ftn O hG (by simpa using hinst)
      (fun P Q hP hQ => Or.inr (sparseN_of_sparse (sparse_single _ hP hQ)))
    refine FTN.mk ?_ hG'
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · exact Or.inr (sparseN_of_sparse (sparse_single _ hP hQ))
    · exact Or.inr (sparseN_of_sparse (nosrc_sparse hN))
  | dynNone => intro T hT; simp at hT
  | @dyn c id rt as k d ts tag b _ hR ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.dyn id rt as k).frag 0 = k := by simp [Node.frag, Node.frags]
    exact FTN.mk (Or.inl ⟨.dyn id rt as k, 0, c, [], ts, [], by simp, by simp [NoSrcN], by simp [NoSrcN],
      by rw [hk]; exact hR⟩) ih
  | condNone => intro T hT; simp at hT
  | cond _ _ ih => exact ih
  | eachNone => intro T hT; simp at hT
  | eachAlt _ ih => exact ih
  | eachIter _ ih => exact ih
  | compOwn hG => intro T hT; exact foreign_ftn O (hG T hT)
  | @comp c k ts G hR hG ih =>
    have hk : (Node.comp k).frag 0 = k := by simp [Node.frag, Node.frags]
    exact around_ftn O hG ih (fun P Q hP hQ =>
      Or.inl ⟨.comp k, 0, c, P, ts, Q, rfl, nosrcN_of_nosrc hP, nosrcN_of_nosrc hQ, by rw [hk]; exact hR⟩)
  | @compNamed c k D G Ns sel us hD hN hs hp hLay ihD ihN =>
    have hk : (Node.comp k).frag 0 = k := by simp [Node.frag, Node.frags]
    have hD' : RendX O (.base (.frag (.comp k) 0 c 0 ((Node.comp k).frag 0))) D := by rw [hk]; exact hD
    have hu : HusP D us := pieces_split (rendX_named_bad hN k c 0 k rfl) hs hp
    refine lay_ftn O hLay hD' hu (fun u hu' t ht => ?_)
    have hu'' := hs.subset (hp.subset hu')
    rcases List.mem_cons.mp hu'' with rfl | hu''
    · exact ihD t ht
    · simp only [List.mem_map] at hu''
      obtain ⟨n, hn, rfl⟩ := hu''
      simp only [List.mem_singleton] at ht
      subst ht
      exact ihN t hn
  | html hG => intro T hT; exact foreign_ftn O (hG T hT)
  | iterOne _ ih => exact ih
  | iterMore _ _ ih1 ih2 =>
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 T hT
    · exact ih2 T hT
  | text => intro T hT; simp at hT
  | nil => intro T hT; simp at hT
  | cons _ _ ih1 ih2 =>
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 T hT
    · exact ih2 T hT
  | nNil => intro T hT; simp at hT
  | nSkip _ ih => exact ih
  | @nInst o c j id tag as kk ms d ts Ns b _ _ hR _ ih1 ih2 =>
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT
    · have hk : (Node.el id tag as kk).frag 0 = kk := by simp [Node.frag, Node.frags]
      exact FTN.mk (Or.inl ⟨.el id tag as kk, 0, ⟨o, 0, j⟩ :: c, [], ts, [], by simp, by simp [NoSrcN],
        by simp [NoSrcN], by rw [hk]; exact hR⟩) ih1
    · exact ih2 T hT

/-- The children of the parent of a position, with the position's element among them, satisfy
    `KidsOKN` (sec-css-analysis-template). -/
def ParentOKN (O : AttrOracle) (q : Pos TRef) : Prop :=
  ∃ f rest, q.ctx = f :: rest ∧ KidsOKN O (f.before.reverse ++ q.t :: f.after)

mutual

theorem treePos_parentOKN (O : AttrOracle) : ∀ (T : Tree TRef), FTN O T →
    ∀ (ctx : List (Frame TRef)) (q : Pos TRef), q ∈ treePos ctx T → q = ⟨T, ctx⟩ ∨ ParentOKN O q
  | .mk i kids, hT, ctx, q, hq => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inl rfl
    · right
      cases hT with
      | mk hK hk =>
        exact kidsPos_parentOKN O i ctx [] kids (by simpa using hK) hk q hq

theorem kidsPos_parentOKN (O : AttrOracle) : ∀ (i : Info TRef) (ctx : List (Frame TRef))
    (before ks : List (Tree TRef)), KidsOKN O (before.reverse ++ ks) →
    (∀ k ∈ ks, FTN O k) → ∀ q ∈ kidsPos i ctx before ks, ParentOKN O q
  | _, _, _, [], _, _, q, hq => by simp [kidsPos] at hq
  | i, ctx, before, k :: ks, hK, hk, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    rcases hq with hq | hq
    · rcases treePos_parentOKN O k (hk k (List.mem_cons_self ..)) _ q hq with rfl | h
      · exact ⟨_, _, rfl, by simpa using hK⟩
      · exact h
    · exact kidsPos_parentOKN O i ctx (k :: before) ks (by simpa using hK)
        (fun x hx => hk x (List.mem_cons_of_mem _ hx)) q hq

end

/-- `SibHypDoc` restricted to element instances of elements that are not passed to a slot: for
    every element instance whose source `e` is not passed, the search from `e` finds the source
    of its previous sibling (`+`) and of each of its preceding siblings (`~`) when that source is
    not passed either (sec-possibleelementsiblings, css.analysis.sibling,
    legacy.slot-attr.early.placement). -/
def SibHypDocN (P : AParams) (D : Tree TRef) : Prop :=
  ∀ p ∈ treePos [] D, ∀ e, p.info.src = some e → slotSkip e.ctx e.node.attrs = false →
    ∀ c : Comb, (c = .next ∨ c = .sub) → ∀ q ∈ combCands (some c) p, ∀ e', q.info.src = some e' →
      slotSkip e'.ctx e'.node.attrs = false →
      ∃ b, (Sib.el e', b) ∈ P.sib .bwd (some c == some Comb.next) e.ctx

/-- **Theorem (the specified search with named slots anywhere in the markup of components;
    sec-possibleelementsiblings, css.analysis.sibling, legacy.slot.named).** For every template
    and every render `F` of it in `RendN`, in which components place their default slot content
    and their named slot contents anywhere in their own markup, PossibleElementSiblings as
    specified (`slotP`: step 2.a.i and step 4.b as corrected for `slot` attributes) finds the
    source of the previous sibling and of every preceding sibling of every element instance,
    whenever neither source is an element with a `slot` attribute that is a child of a component.
    The counterexamples `slotAdjacent_counter` and `slotTop_counter` show that the restriction is
    needed on each side. -/
theorem sibHypDoc_named (O : AttrOracle) (t : List Node)
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none) :
    SibHypDocN slotP (.mk top F) := by
  intro p hp e he hge cb hcb q hq e' he' hge'
  have hFX : RendX O (.base (.frag (.root t) 0 [] 0 t)) F := rendX_of_rendN hF
  have hroot : (Node.root t).frag 0 = t := by simp [Node.frag, Node.frags]
  have hFT : FTN O (.mk top F) :=
    FTN.mk (Or.inl ⟨.root t, 0, [], [], F, [], by simp, by simp [NoSrcN], by simp [NoSrcN],
      by rw [hroot]; exact hFX⟩) (rendX_ftn O hFX)
  rcases treePos_parentOKN O _ hFT [] p hp with rfl | ⟨f, rest, hctx, hK⟩
  · simp [Pos.info, Tree.info, htop] at he
  rcases p with ⟨pt, pctx⟩
  simp only at hctx hK
  subst hctx
  have hq' : q ∈ prevAux pt f rest f.before [] ∧
      (cb = .next → q ∈ (prevAux pt f rest f.before []).take 1) := by
    rcases hcb with rfl | rfl
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨List.mem_of_mem_take hq, fun _ => hq⟩
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨hq, fun h => by cases h⟩
  obtain ⟨xs, s, ss, X, hl, rfl, h1⟩ := prevAux_mem pt f rest f.before [] q hq'.1
  have hK' : f.before.reverse ++ pt :: f.after = ss.reverse ++ s :: (xs.reverse ++ pt :: f.after) := by
    rw [hl]; simp
  rw [hK'] at hK
  have hs : s.info.src = some e' := by simpa [Pos.info] using he'
  have hpt : pt.info.src = some e := by simpa [Pos.info] using he
  rcases hK with ⟨o, fi, c, P, R, Q, hL, hP, hQ, hR⟩ | hS
  · obtain ⟨A', C', hR'⟩ := mem_mid2N hP hQ hs hge' hpt hge hL.symm
    rw [hR'] at hR
    have hT : ZeroFix.TOK (.frag o fi c 0 (o.frag fi)) := by simp [ZeroFix.TOK]
    exact (rendX_walk hR (some cb == some Comb.next) _ rfl hT).2 A' s xs.reverse pt C' rfl
      e e' hpt hs hge hge' (fun ha => by
        rcases hcb with rfl | rfl
        · simp [h1 (hq'.2 rfl)]
        · exact absurd ha (by decide))
  · rcases hS _ _ _ _ _ rfl with h | h
    · rw [h e' hs] at hge'; cases hge'
    · rw [h e hpt] at hge; cases hge

end SvelteStyle.Integ
