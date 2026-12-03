/-
  Annex D.7 (SvelteSSR): hydration adopts the server output (sec-annex-d-ssr-theorems).

  * `claimList_srv`: claiming the server output of instances (`srvOfL`, without the special
    elements) with the same instances adopts every node, and the hydrated DOM, without markers,
    is the DOM of the instances.
  * `repairAttrs_same`: hydration leaves the attributes that the server rendered as the client
    renders them unchanged.
-/
import SvelteSSR.Hydrate

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Lists of DOM nodes -/

section lists
variable {L : Type}

theorem dStripL_blk1 (M : Markers) (b : Branch) (c : List (DNode L)) :
    dStripL (blk1 M b c) = blk1 M b (dStripL c) := by
  simp [blk1, dStripL_append, dStripL, dStrip]

theorem dStripL_rootOut (M : Markers) (b : Branch) (c : List (DNode L)) :
    dStripL (rootOut M b c) = rootOut M b (dStripL c) := by
  simp [rootOut, dStripL_append, dStripL, dStrip]

theorem stripList_blk1 (M : Markers) (b : Branch) (c : List (DNode L)) :
    stripList (blk1 M b c) = stripList c := by
  simp [blk1, stripList_append, stripList, stripNode]

theorem headIsText_append {a b : List (DNode L)} (ha : headIsText a = false)
    (hb : headIsText b = false) : headIsText (a ++ b) = false := by
  cases a with
  | nil => exact hb
  | cons x a => exact ha

end lists

/-! ## Attributes -/

theorem setAll_mem (el : Str) (sv : List (Str × Str)) :
    ∀ (cl : List (Str × Str)), (∀ a ∈ cl, a ∈ sv) → setAll el sv cl = (sv, [])
  | [], _ => rfl
  | (k, v) :: rest, h => by
    have hk : (k, v) ∈ sv := h _ (List.mem_cons_self ..)
    simp only [setAll, hk, decide_true, Bool.or_true, ite_true]
    exact setAll_mem el sv rest (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- **Hydration keeps the attributes that the server rendered as the client renders them**
    (hydrate.attribute.repair, Annex E: an attribute whose client value equals the server value
    is not set again): no action is performed. -/
theorem repairAttrs_same (el : Str) (as : List (Str × Str)) : repairAttrs el as as = (as, []) := by
  have hk : ∀ a ∈ as, keepAttr el as a = true := by
    intro a ha
    simp only [keepAttr, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact Or.inr ⟨a, ha, rfl⟩
  simp only [repairAttrs, setAll_mem el as as (fun a h => h), List.filter_eq_self.mpr hk,
    List.nil_append, Prod.mk.injEq, true_and]
  rw [List.filter_eq_nil_iff.mpr (fun a ha => by simp [hk a ha])]
  rfl

/-! ## The server output does not start with an end marker -/

section markers
variable (M : Markers) (hM : M.OK)
include hM

theorem opening_ne_close (b : Branch) : M.opening b ≠ M.close := by
  intro e
  have h1 := hM.opening_isOpen b
  rw [e, hM.close_not_open] at h1
  cases h1

theorem startsClose_blk1 {L : Type} (b : Branch) (c rest : List (DNode L)) :
    startsClose M (dStripL (blk1 M b c) ++ rest) = false := by
  rw [dStripL_blk1]
  simp [blk1, startsClose, opening_ne_close M hM]

theorem startsClose_rootOut {L : Type} (b : Branch) (c rest : List (DNode L)) :
    startsClose M (dStripL (rootOut M b c) ++ rest) = false := by
  rw [dStripL_rootOut]
  simp [rootOut, startsClose, opening_ne_close M hM]

mutual
theorem startsClose_srv : ∀ (x : Inst V) (rest : List (DNode (Lis V))),
    startsClose M rest = false → startsClose M (dStripL (srvOf M x) ++ rest) = false
  | .text _ s, rest, h => by
    by_cases hs : s = ""
    · simp only [srvOf, hs, ite_true, dStripL, List.nil_append]; exact h
    · simp [srvOf, hs, dStripL, dStrip, startsClose]
  | .raw _ _ s, rest, h => by rw [srvOf]; exact startsClose_blk1 M hM _ _ _
  | .elem _ ns tag d cs, rest, h => by
    by_cases hs : dSpecial tag.toList = true
    · simp only [srvOf, dStripL, dStrip, hs, ite_true, List.nil_append]; exact h
    · simp [srvOf, dStripL, dStrip, hs, startsClose]
  | .none, rest, h => by simpa [srvOf, dStripL] using h
  | .ifb t c, rest, h => by rw [srvOf]; exact startsClose_blk1 M hM _ _ _
  | .each items fbOn fb, rest, h => by
    cases fbOn
    · simp only [srvOf, Bool.false_eq_true, ite_false]; exact startsClose_rootOut M hM _ _ _
    · simp only [srvOf, ite_true]; exact startsClose_blk1 M hM _ _ _
  | .item _ c, rest, h => by simpa [srvOf] using startsCloseL_srv c rest h
  | .key _ c, rest, h => by rw [srvOf]; exact startsClose_blk1 M hM _ _ _
  | .await _ c, rest, h => by rw [srvOf]; exact startsClose_blk1 M hM _ _ _
  | .call _ c, rest, h => by rw [srvOf]; exact startsClose_blk1 M hM _ _ _
  | .comp c, rest, h => by rw [srvOf]; exact startsClose_blk1 M hM _ _ _
  | .dyn _ c, rest, h => by rw [srvOf]; exact startsClose_blk1 M hM _ _ _
  | .boundary _ c, rest, h => by rw [srvOf]; exact startsClose_blk1 M hM _ _ _

theorem startsCloseL_srv : ∀ (xs : List (Inst V)) (rest : List (DNode (Lis V))),
    startsClose M rest = false → startsClose M (dStripL (srvOfL M xs) ++ rest) = false
  | [], rest, h => h
  | x :: xs, rest, h => by
    simp only [srvOfL, dStripL_append, List.append_assoc]
    exact startsClose_srv x _ (startsCloseL_srv xs rest h)
end

end markers

/-! ## Claiming the server output -/

section claim
variable (M : Markers) (hM : M.OK)
include hM

/-- The conclusion of the claim lemmas: the claim succeeds, leaves `rest`, the hydrated nodes
    without markers are `dom`, and every action adopts a node (sec-annex-d-ssr-theorems). -/
def Adopts (r : Except HFail (HOut (Lis V))) (rest dom : List (DNode (Lis V))) : Prop :=
  ∃ out log, r = .ok (out, rest, log) ∧ stripList out = dom ∧ log.all HAction.adopting = true

theorem block_srv (b : Branch) (c : List (Inst V)) (fr rest : List (DNode (Lis V)))
    (H : Adopts (claimList M c (dStripL (srvOfL M c) ++ (.comment M.sep :: .comment M.close :: rest)))
      (.comment M.sep :: .comment M.close :: rest) (dStripL (domOfL (Inst.viewL c)))) :
    Adopts (blockWith M b (claimList M c) fr (dStripL (blk1 M b (srvOfL M c)) ++ rest)) rest
      (dStripL (domOfL (Inst.viewL c))) := by
  obtain ⟨out, log, h1, h2, h3⟩ := H
  rw [dStripL_blk1]
  have e : blk1 M b (dStripL (srvOfL M c)) ++ rest = .comment (M.opening b) ::
      (dStripL (srvOfL M c) ++ (.comment M.sep :: .comment M.close :: rest)) := by simp [blk1]
  rw [e]
  refine ⟨.comment (M.opening b) :: out ++ [.comment M.sep, .comment M.close],
    .claim :: log ++ [.claim, .claim], ?_, ?_, ?_⟩
  · simp [blockWith, h1]
  · simp [stripList_append, stripList, stripNode, h2]
  · simp [h3, HAction.adopting]

theorem skip_raw {L : Type} (C rest : List (DNode L)) (hC : C = [] ∨ ∃ h, C = [.raw h]) :
    skipBlock M 0 (C ++ .comment M.sep :: .comment M.close :: rest) = some (C.length + 2, rest) := by
  have hs : skipBlock M 0 (.comment M.sep :: .comment M.close :: rest) = some (2, rest) := by
    simp [skipBlock, hM.sep_not_open, hM.sep_ne_close, hM.close_not_open]
  rcases hC with rfl | ⟨h, rfl⟩
  · exact hs
  · show skipBlock M 0 (.raw h :: (.comment M.sep :: .comment M.close :: rest)) = _
    have e : skipBlock M 0 (.raw h :: (.comment M.sep :: .comment M.close :: rest)) =
        (skipBlock M 0 (.comment M.sep :: .comment M.close :: rest)).map
          (fun r => (r.1 + 1, r.2)) := rfl
    rw [e, hs]
    rfl

mutual
theorem claimNode_srv : ∀ (x : Inst V) (rest : List (DNode (Lis V))), Inst.eok x = true →
    Inst.tsep M x = true → (needsSep x = true → headIsText rest = false) →
    Adopts (claimNode M x (dStripL (srvOf M x) ++ rest)) rest (dStripL (domOfL (Inst.view x)))
  | .text i s, rest, _, _, hn => by
    by_cases hs : s = ""
    · subst hs
      have hr := hn rfl
      refine ⟨[.text []], [.createText []], ?_, rfl, rfl⟩
      simp only [srvOf, ite_true, dStripL, List.nil_append]
      cases rest with
      | nil => simp [claimNode]
      | cons r rs =>
        cases r with
        | text t => simp [headIsText, DNode.isText] at hr
        | comment m => simp [claimNode]
        | element a b c d e => simp [claimNode]
        | raw h => simp [claimNode]
    · refine ⟨[.text s.toList], [.claim], ?_, ?_, rfl⟩
      · have e : dStripL (srvOf M (Inst.text i s : Inst V)) ++ rest = .text s.toList :: rest := by
          simp [srvOf, hs, dStripL, dStrip]
        rw [e]
        simp only [claimNode]
        rfl
      · simp [Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode]
  | .raw i v s, rest, _, _, _ => by
    by_cases hs : s = ""
    · subst hs
      refine ⟨[.comment (M.opening .html), .comment M.sep, .comment M.close], [.claim], ?_, ?_, rfl⟩
      · have e : dStripL (srvOf M (Inst.raw i v "" : Inst V)) ++ rest =
            .comment (M.opening .html) :: ([] ++ .comment M.sep :: .comment M.close :: rest) := by
          simp [srvOf, blk1, dStripL, dStrip]
        rw [e]
        simp only [claimNode, ite_true, skip_raw M hM [] rest (Or.inl rfl)]
        rfl
      · simp [Inst.view, domOfL, domOf, dStripL, stripList, stripNode]
    · refine ⟨[.comment (M.opening .html), .raw s.toList, .comment M.sep, .comment M.close], [.claim],
        ?_, ?_, rfl⟩
      · have e : dStripL (srvOf M (Inst.raw i v s : Inst V)) ++ rest =
            .comment (M.opening .html) :: ([.raw s.toList] ++ .comment M.sep :: .comment M.close :: rest) := by
          simp [srvOf, blk1, dStripL, dStrip, hs]
        rw [e]
        simp only [claimNode, ite_true, skip_raw M hM [.raw s.toList] rest (Or.inr ⟨_, rfl⟩)]
        rfl
      · simp [Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode, hs]
  | .elem _ ns tag d cs, rest, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    by_cases hsp : isSpecialTag tag = true
    · refine ⟨[], [], ?_, ?_, rfl⟩
      · simp [srvOf, dStripL, dStrip, dSpecial_toList, hsp, claimNode]
      · simp [Inst.view, domOfL, domOf, dStripL, dStrip, dSpecial_toList, hsp, stripList]
    · obtain ⟨kids, log, h1, h2, h3⟩ := claimList_srv cs [] he ht rfl
      rw [List.append_nil] at h1
      refine ⟨[.element ns tag.toList (dAttrs d) d.listeners kids], .claim :: log, ?_, ?_, ?_⟩
      · simp only [srvOf, dStripL, dStrip, dSpecial_toList, hsp, Bool.false_eq_true, ite_false,
          List.append_nil, List.cons_append, List.nil_append]
        simp only [claimNode, hsp, Bool.false_eq_true, ite_false, h1, repairAttrs_same]
        rfl
      · simp [Inst.view, domOfL, domOf, dStripL, dStrip, dSpecial_toList, hsp, stripList,
          stripNode, h2]
      · simp [h3, HAction.adopting]
  | .none, rest, _, _, _ => ⟨[], [], rfl, rfl, rfl⟩
  | .ifb t c, rest, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [claimNode, srvOf, Inst.view]
    exact block_srv M hM _ c _ rest (claimList_srv c _ he ht rfl)
  | .each items fbOn fb, rest, he, ht, _ => by
    simp only [Inst.eok, Bool.and_eq_true] at he
    obtain ⟨⟨hfe, hi⟩, hf⟩ := he
    simp only [Inst.tsep, Bool.and_eq_true] at ht
    cases fbOn
    · simp only [Bool.false_eq_true, ite_false, List.isEmpty_iff] at hfe
      subst hfe
      obtain ⟨kids, log, h1, h2, h3⟩ :=
        claimItems_srv items (.comment M.close :: rest) hi ht.1 (by simp [startsClose])
      refine ⟨.comment (M.opening .each) :: kids ++ [.comment M.close], .claim :: log ++ [.claim],
        ?_, ?_, ?_⟩
      · have e : dStripL (srvOf M (Inst.each items false [])) ++ rest =
            .comment (M.opening .each) :: (dStripL (srvItems M items) ++ .comment M.close :: rest) := by
          simp [srvOf, rootOut, dStripL_append, dStripL, dStrip]
        rw [e]
        simp [claimNode, h1]
      · simp [stripList_append, stripList, stripNode, h2, Inst.view, Inst.viewL]
      · simp [h3, HAction.adopting]
    · simp only [ite_true, List.isEmpty_iff] at hfe
      subst hfe
      simp only [claimNode, srvOf, ite_true, Inst.view, Inst.viewL, List.nil_append]
      exact block_srv M hM _ fb _ rest (claimList_srv fb _ hf ht.2 rfl)
  | .item _ c, rest, he, ht, hn => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [claimNode, srvOf, Inst.view]
    exact claimList_srv c rest he ht (hn rfl)
  | .key _ c, rest, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [claimNode, srvOf, Inst.view]
    exact block_srv M hM _ c _ rest (claimList_srv c _ he ht rfl)
  | .await _ c, rest, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [claimNode, srvOf, Inst.view]
    exact block_srv M hM _ c _ rest (claimList_srv c _ he ht rfl)
  | .call _ c, rest, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [claimNode, srvOf, Inst.view]
    exact block_srv M hM _ c _ rest (claimList_srv c _ he ht rfl)
  | .comp c, rest, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [claimNode, srvOf, Inst.view]
    exact block_srv M hM _ c _ rest (claimList_srv c _ he ht rfl)
  | .dyn _ c, rest, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [claimNode, srvOf, Inst.view]
    exact block_srv M hM _ c _ rest (claimList_srv c _ he ht rfl)
  | .boundary _ c, rest, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [claimNode, srvOf, Inst.view]
    exact block_srv M hM _ c _ rest (claimList_srv c _ he ht rfl)

theorem claimItems_srv : ∀ (xs : List (Inst V)) (rest : List (DNode (Lis V))),
    Inst.eokL xs = true → Inst.tsepI M xs = true → startsClose M rest = true →
    Adopts (claimItems M xs (dStripL (srvItems M xs) ++ rest)) rest
      (dStripL (domOfL (Inst.viewL xs)))
  | [], rest, _, _, hc => ⟨[], [], by simp [srvItems, dStripL, claimItems, hc], rfl, rfl⟩
  | x :: xs, rest, he, ht, hc => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.tsepI, Bool.and_eq_true] at ht
    have e : dStripL (srvItems M (x :: xs)) ++ rest =
        dStripL (srvOf M x) ++ (.comment M.sep :: (dStripL (srvItems M xs) ++ rest)) := by
      simp [srvItems, dStripL_append, dStripL, dStrip]
    have hsc : startsClose M (dStripL (srvOf M x) ++ (.comment M.sep :: (dStripL (srvItems M xs) ++ rest))) = false :=
      startsClose_srv M hM x _ (by simp [startsClose, hM.sep_ne_close])
    obtain ⟨a, l1, h1, hs1, ha1⟩ := claimNode_srv x (.comment M.sep :: (dStripL (srvItems M xs) ++ rest))
      he.1 ht.1 (fun _ => rfl)
    obtain ⟨b, l2, h2, hs2, ha2⟩ := claimItems_srv xs rest he.2 ht.2 hc
    refine ⟨a ++ .comment M.sep :: b, l1 ++ .claim :: l2, ?_, ?_, ?_⟩
    · rw [e]
      simp only [claimItems, hsc, Bool.false_eq_true, ite_false, h1, ite_true, h2]
    · simp [stripList_append, stripList, stripNode, hs1, hs2, Inst.viewL, domOfL_append,
        dStripL_append]
    · simp [ha1, ha2, HAction.adopting]

theorem claimList_srv : ∀ (xs : List (Inst V)) (rest : List (DNode (Lis V))),
    Inst.eokL xs = true → Inst.tsepL M xs = true → headIsText rest = false →
    Adopts (claimList M xs (dStripL (srvOfL M xs) ++ rest)) rest
      (dStripL (domOfL (Inst.viewL xs)))
  | [], rest, _, _, _ => ⟨[], [], rfl, rfl, rfl⟩
  | x :: xs, rest, he, ht, hr => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.tsepL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
    obtain ⟨⟨htx, htxs⟩, hsep⟩ := ht
    obtain ⟨b, l2, h2, hs2, ha2⟩ := claimList_srv xs rest he.2 htxs hr
    obtain ⟨a, l1, h1, hs1, ha1⟩ := claimNode_srv x (dStripL (srvOfL M xs) ++ rest) he.1 htx
      (fun hn => by
        rcases hsep with h | h
        · rw [hn] at h; cases h
        · exact headIsText_append h hr)
    refine ⟨a ++ b, l1 ++ l2, ?_, ?_, ?_⟩
    · simp only [srvOfL, dStripL_append, List.append_assoc, claimList, h1, h2]
    · simp [stripList_append, hs1, hs2, Inst.viewL, domOfL_append, dStripL_append]
    · simp [ha1, ha2]
end

end claim

/-! ## Head content -/

section heads
variable (M : Markers) {L : Type}

theorem dSpecialsL_blk1 (b : Branch) (c : List (DNode L)) :
    dSpecialsL (blk1 M b c) = dSpecialsL c := by
  simp [blk1, dSpecialsL_append, dSpecialsL, dSpecials]

theorem dSpecialsL_rootOut (b : Branch) (c : List (DNode L)) :
    dSpecialsL (rootOut M b c) = dSpecialsL c := by
  simp [rootOut, dSpecialsL_append, dSpecialsL, dSpecials]

/-- The `svelte:head` filter on special elements of DOM nodes (sec-svelte-head). -/
abbrev isHeadD (x : Str × List (DNode L)) : Bool := x.1 == headName

/-- The `svelte:head` filter on special elements of trees (sec-svelte-head). -/
abbrev isHeadT (x : String × EData V × List (Tree V)) : Bool := x.1 == "svelte:head"

theorem specialsL_append (a b : List (Tree V)) :
    Tree.specialsL (a ++ b) = Tree.specialsL a ++ Tree.specialsL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [Tree.specialsL, ih]

theorem head_tag (t : String) :
    (dSpecial t.toList && t.toList == headName) = decide (t = "svelte:head") := by
  by_cases h : t = "svelte:head"
  · subst h; rfl
  · have : (t.toList == headName) = false := by
      rw [headName, toList_beq]; simpa using h
    simp [this, h]

theorem head_tagT (t : String) :
    (isSpecialTag t && t == "svelte:head") = decide (t = "svelte:head") := by
  by_cases h : t = "svelte:head"
  · subst h; rfl
  · simp [h]

mutual
theorem heads_srv : ∀ (x : Inst V), Inst.eok x = true →
    (dSpecialsL (srvOf M x : List (DNode L))).filter isHeadD =
      (Inst.heads x).map (fun c => (headName, srvOfL M c))
  | .text _ s, _ => by by_cases h : s = "" <;> simp [srvOf, h, dSpecialsL, dSpecials, Inst.heads]
  | .raw _ _ s, _ => by
    rw [srvOf, dSpecialsL_blk1]
    by_cases h : s = "" <;> simp [h, dSpecialsL, dSpecials, Inst.heads]
  | .elem _ ns t d cs, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, dSpecialsL, dSpecials, List.append_nil, List.filter_append, Inst.heads,
      List.map_append, headsL_srv cs he]
    congr 1
    by_cases h : t = "svelte:head"
    · subst h; rfl
    · have h1 : (dSpecial t.toList && t.toList == headName) = false := by
        rw [head_tag]; simpa using h
      by_cases hs : dSpecial t.toList = true
      · have h2 : (t.toList == headName) = false := by simpa [hs] using h1
        simp [hs, h, h2]
      · simp [hs, h]
  | .none, _ => rfl
  | .ifb _ c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, dSpecialsL_blk1, Inst.heads, headsL_srv c he]
  | .each items fbOn fb, he => by
    simp only [Inst.eok, Bool.and_eq_true] at he
    obtain ⟨⟨hfe, hi⟩, hf⟩ := he
    cases fbOn
    · simp only [Bool.false_eq_true, ite_false, List.isEmpty_iff] at hfe
      subst hfe
      simp only [srvOf, Bool.false_eq_true, ite_false, dSpecialsL_rootOut, Inst.heads,
        headsI_srv items hi, Inst.headsL, List.append_nil]
    · simp only [ite_true, List.isEmpty_iff] at hfe
      subst hfe
      simp only [srvOf, ite_true, dSpecialsL_blk1, Inst.heads, headsL_srv fb hf, Inst.headsL,
        List.nil_append]
  | .item _ c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, Inst.heads, headsL_srv c he]
  | .key _ c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, dSpecialsL_blk1, Inst.heads, headsL_srv c he]
  | .await _ c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, dSpecialsL_blk1, Inst.heads, headsL_srv c he]
  | .call _ c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, dSpecialsL_blk1, Inst.heads, headsL_srv c he]
  | .comp c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, dSpecialsL_blk1, Inst.heads, headsL_srv c he]
  | .dyn _ c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, dSpecialsL_blk1, Inst.heads, headsL_srv c he]
  | .boundary _ c, he => by
    simp only [Inst.eok] at he
    simp only [srvOf, dSpecialsL_blk1, Inst.heads, headsL_srv c he]

theorem headsL_srv : ∀ (xs : List (Inst V)), Inst.eokL xs = true →
    (dSpecialsL (srvOfL M xs : List (DNode L))).filter isHeadD =
      (Inst.headsL xs).map (fun c => (headName, srvOfL M c))
  | [], _ => rfl
  | x :: xs, he => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [srvOfL, dSpecialsL_append, List.filter_append, heads_srv x he.1, headsL_srv xs he.2,
      Inst.headsL, List.map_append]

theorem headsI_srv : ∀ (xs : List (Inst V)), Inst.eokL xs = true →
    (dSpecialsL (srvItems M xs : List (DNode L))).filter isHeadD =
      (Inst.headsL xs).map (fun c => (headName, srvOfL M c))
  | [], _ => rfl
  | x :: xs, he => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [srvItems, dSpecialsL_append, dSpecialsL, dSpecials, List.nil_append,
      List.filter_append, heads_srv x he.1, headsI_srv xs he.2, Inst.headsL, List.map_append]
end

mutual
theorem heads_view : ∀ (x : Inst V), Inst.eok x = true →
    ((Tree.specialsL (Inst.view x)).filter isHeadT).map (fun y => y.2.2) =
      (Inst.heads x).map Inst.viewL
  | .text _ s, _ => rfl
  | .raw _ _ s, _ => rfl
  | .elem _ ns t d cs, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Tree.specialsL, Tree.specials, List.append_nil, List.filter_append,
      List.map_append, Inst.heads, headsL_view cs he]
    congr 1
    by_cases h : t = "svelte:head"
    · subst h; rfl
    · by_cases hs : isSpecialTag t = true
      · have h2 : (t == "svelte:head") = false := by simpa using h
        simp [hs, h, h2]
      · simp [hs, h]
  | .none, _ => rfl
  | .ifb _ c, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Inst.heads, headsL_view c he]
  | .each items fbOn fb, he => by
    simp only [Inst.eok, Bool.and_eq_true] at he
    simp only [Inst.view, Inst.heads, specialsL_append, List.filter_append,
      List.map_append, headsL_view items he.1.2, headsL_view fb he.2]
  | .item _ c, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Inst.heads, headsL_view c he]
  | .key _ c, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Inst.heads, headsL_view c he]
  | .await _ c, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Inst.heads, headsL_view c he]
  | .call _ c, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Inst.heads, headsL_view c he]
  | .comp c, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Inst.heads, headsL_view c he]
  | .dyn _ c, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Inst.heads, headsL_view c he]
  | .boundary _ c, he => by
    simp only [Inst.eok] at he
    simp only [Inst.view, Inst.heads, headsL_view c he]

theorem headsL_view : ∀ (xs : List (Inst V)), Inst.eokL xs = true →
    ((Tree.specialsL (Inst.viewL xs)).filter isHeadT).map (fun y => y.2.2) =
      (Inst.headsL xs).map Inst.viewL
  | [], _ => rfl
  | x :: xs, he => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.viewL, specialsL_append, List.filter_append, List.map_append,
      heads_view x he.1, headsL_view xs he.2, Inst.headsL]
end

end heads

/-! ## Head hydration -/

section headClaim
variable (M : Markers)

theorem eokL_mem : ∀ (xs : List (Inst V)), Inst.eokL xs = true → ∀ x ∈ xs, Inst.eok x = true
  | [], _, _, h => by cases h
  | y :: ys, he, x, hx => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    rcases List.mem_cons.mp hx with rfl | h
    · exact he.1
    · exact eokL_mem ys he.2 x h

theorem tsepL_mem : ∀ (xs : List (Inst V)), Inst.tsepL M xs = true → ∀ x ∈ xs, Inst.tsep M x = true
  | [], _, _, h => by cases h
  | y :: ys, ht, x, hx => by
    simp only [Inst.tsepL, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hx with rfl | h
    · exact ht.1.1
    · exact tsepL_mem ys ht.1.2 x h

theorem tsepI_mem : ∀ (xs : List (Inst V)), Inst.tsepI M xs = true → ∀ x ∈ xs, Inst.tsep M x = true
  | [], _, _, h => by cases h
  | y :: ys, ht, x, hx => by
    simp only [Inst.tsepI, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hx with rfl | h
    · exact ht.1
    · exact tsepI_mem ys ht.2 x h

mutual
theorem heads_ok : ∀ (x : Inst V), Inst.eok x = true → Inst.tsep M x = true →
    ∀ c ∈ Inst.heads x, Inst.eokL c = true ∧ Inst.tsepL M c = true
  | .elem _ _ t _ cs, he, ht, c, hc => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [Inst.heads, List.mem_append] at hc
    rcases hc with h | h
    · by_cases e : t = "svelte:head"
      · simp only [e, ite_true, List.mem_singleton] at h
        subst h; exact ⟨he, ht⟩
      · simp [e] at h
    · exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c h
  | .ifb _ cs, he, ht, c, hc => by
    simp only [Inst.eok] at he; simp only [Inst.tsep] at ht; simp only [Inst.heads] at hc
    exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c hc
  | .each items _ fb, he, ht, c, hc => by
    simp only [Inst.eok, Bool.and_eq_true] at he
    simp only [Inst.tsep, Bool.and_eq_true] at ht
    simp only [Inst.heads, List.mem_append] at hc
    rcases hc with h | h
    · exact headsL_ok items (fun x hx => ⟨eokL_mem items he.1.2 x hx, tsepI_mem M items ht.1 x hx⟩) c h
    · exact headsL_ok fb (fun x hx => ⟨eokL_mem fb he.2 x hx, tsepL_mem M fb ht.2 x hx⟩) c h
  | .item _ cs, he, ht, c, hc => by
    simp only [Inst.eok] at he; simp only [Inst.tsep] at ht; simp only [Inst.heads] at hc
    exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c hc
  | .key _ cs, he, ht, c, hc => by
    simp only [Inst.eok] at he; simp only [Inst.tsep] at ht; simp only [Inst.heads] at hc
    exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c hc
  | .await _ cs, he, ht, c, hc => by
    simp only [Inst.eok] at he; simp only [Inst.tsep] at ht; simp only [Inst.heads] at hc
    exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c hc
  | .call _ cs, he, ht, c, hc => by
    simp only [Inst.eok] at he; simp only [Inst.tsep] at ht; simp only [Inst.heads] at hc
    exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c hc
  | .comp cs, he, ht, c, hc => by
    simp only [Inst.eok] at he; simp only [Inst.tsep] at ht; simp only [Inst.heads] at hc
    exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c hc
  | .dyn _ cs, he, ht, c, hc => by
    simp only [Inst.eok] at he; simp only [Inst.tsep] at ht; simp only [Inst.heads] at hc
    exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c hc
  | .boundary _ cs, he, ht, c, hc => by
    simp only [Inst.eok] at he; simp only [Inst.tsep] at ht; simp only [Inst.heads] at hc
    exact headsL_ok cs (fun x hx => ⟨eokL_mem cs he x hx, tsepL_mem M cs ht x hx⟩) c hc
  | .text _ _, _, _, c, hc => by simp [Inst.heads] at hc
  | .raw _ _ _, _, _, c, hc => by simp [Inst.heads] at hc
  | .none, _, _, c, hc => by simp [Inst.heads] at hc

theorem headsL_ok : ∀ (xs : List (Inst V)), (∀ x ∈ xs, Inst.eok x = true ∧ Inst.tsep M x = true) →
    ∀ c ∈ Inst.headsL xs, Inst.eokL c = true ∧ Inst.tsepL M c = true
  | [], _, c, hc => by simp [Inst.headsL] at hc
  | x :: xs, h, c, hc => by
    simp only [Inst.headsL, List.mem_append] at hc
    rcases hc with hc | hc
    · have := h x (List.mem_cons_self ..)
      exact heads_ok x this.1 this.2 c hc
    · exact headsL_ok xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) c hc
end

theorem findHead_append (M : Markers) {L : Type} (x : List (DNode L)) :
    ∀ (before : List (DNode L)), findHead M before = none →
      findHead M (before ++ .comment (M.opening .head) :: x) = some (before, x)
  | [], _ => by simp [findHead]
  | n :: b, hb => by
    cases n with
    | comment m =>
      by_cases e : m = M.opening .head
      · simp [findHead, e] at hb
      · simp only [findHead, e, ite_false, Option.map_eq_none_iff] at hb
        simp [findHead, e, findHead_append M x b hb]
    | text d =>
      simp only [findHead, Option.map_eq_none_iff] at hb
      simp [findHead, findHead_append M x b hb]
    | element a b' c d e =>
      simp only [findHead, Option.map_eq_none_iff] at hb
      simp [findHead, findHead_append M x b hb]
    | raw h =>
      simp only [findHead, Option.map_eq_none_iff] at hb
      simp [findHead, findHead_append M x b hb]

/-- **Missing head content** (svelte-head.hydrate.missing): when `document.head` contains no head
    block, hydration of the head does not fail, keeps the nodes of the head, and creates the
    content of each `svelte:head` once, after them, in order. -/
theorem claimHeads_missing (M : Markers) (hs : List (DNode (Lis V))) (hn : findHead M hs = none) :
    ∀ (cs : List (List (Inst V))),
      claimHeads M cs hs = .ok (hs, cs.flatMap (fun c => blk1 M .head (freshOf c)),
        cs.map (fun _ => .createBlock))
  | [] => rfl
  | c :: cs => by simp [claimHeads, hn, claimHeads_missing M hs hn cs]

variable (hM : M.OK)
include hM

/-- Claiming the head content of instances in a head that contains their server head blocks,
    after nodes without a head marker and before any nodes (svelte-head.hydrate). -/
theorem claimHeads_srv : ∀ (hs : List (List (Inst V))) (pre rest : List (DNode (Lis V))),
    findHead M pre = none →
    (∀ c ∈ hs, Inst.eokL c = true ∧ Inst.tsepL M c = true) →
    ∃ out log, claimHeads M hs (pre ++ hs.flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) ++ rest) =
      .ok (out, [], log) ∧
      stripList out = stripList pre ++ hs.flatMap (fun c => dStripL (domOfL (Inst.viewL c))) ++
        stripList rest ∧
      log.all HAction.adopting = true
  | [], pre, rest, _, _ => ⟨pre ++ rest, [], by simp [claimHeads], by simp [stripList_append], rfl⟩
  | c :: cs, pre, rest, hpre, h => by
    have hc := h c (List.mem_cons_self ..)
    obtain ⟨a, l1, h1, hs1, ha1⟩ := block_srv M hM .head c (freshOf c)
      (cs.flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) ++ rest)
      (claimList_srv M hM c _ hc.1 hc.2 rfl)
    obtain ⟨b, l2, h2, hs2, ha2⟩ := claimHeads_srv cs [] rest rfl
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [dStripL_blk1] at h1
    have e1 : blk1 M .head (dStripL (srvOfL M c)) ++
        (cs.flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) ++ rest) =
        .comment (M.opening .head) :: (dStripL (srvOfL M c) ++ .comment M.sep :: .comment M.close ::
          (cs.flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) ++ rest)) := by
      simp [blk1]
    rw [e1] at h1
    have e2 : pre ++ (c :: cs).flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) ++ rest =
        pre ++ .comment (M.opening .head) :: (dStripL (srvOfL M c) ++ .comment M.sep ::
          .comment M.close :: (cs.flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) ++ rest)) := by
      simp [blk1]
    rw [List.nil_append] at h2
    refine ⟨pre ++ a ++ b, l1 ++ l2, ?_, ?_, ?_⟩
    · rw [e2]
      simp only [claimHeads, findHead_append M _ pre hpre, h1, h2]
    · simp only [stripList_append, hs1, hs2, stripList, List.nil_append, List.flatMap_cons,
        List.append_assoc]
    · simp [ha1, ha2]

end headClaim

/-! ## `hydrate` adopts the server output -/

theorem findStart_append (M : Markers) {L : Type} (x : List (DNode L)) :
    ∀ (before : List (DNode L)), findStart M before = none →
      findStart M (before ++ .comment (M.opening .root) :: x) = some (before, x)
  | [], _ => by simp [findStart]
  | n :: b, hb => by
    cases n with
    | comment m =>
      by_cases e : m = M.opening .root
      · simp [findStart, e] at hb
      · simp only [findStart, e, ite_false, Option.map_eq_none_iff] at hb
        simp [findStart, e, findStart_append M x b hb]
    | text d =>
      simp only [findStart, Option.map_eq_none_iff] at hb
      simp [findStart, findStart_append M x b hb]
    | element a b' c d e =>
      simp only [findStart, Option.map_eq_none_iff] at hb
      simp [findStart, findStart_append M x b hb]
    | raw h =>
      simp only [findStart, Option.map_eq_none_iff] at hb
      simp [findStart, findStart_append M x b hb]

section main
variable (P : Prog) (S : SCtx V) (M : Markers) (hM : M.OK)
include hM

/-- **Hydration adopts the server output** (api.hydrate.adopt, api.hydrate.surrounding,
    svelte-head.hydrate, sec-hydrateroot; sec-annex-d-ssr-theorems): when the target contains,
    between nodes without a root marker before it and any nodes after it, the `body` nodes of the
    server output of an instance that the client instantiates in the server's context, and
    `document.head` contains the `head` nodes, between nodes without a head marker before them
    and any nodes after them, `hydrate` succeeds with that instance; every action adopts a node;
    the target, without markers, is the surrounding nodes around the client's DOM of the fragment
    without its special elements, and the head, without markers, the surrounding head nodes
    around the content of its `svelte:head` elements, once. -/
theorem hydrate_ssr (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root (dStripL (srvOfL M is)) ++ after)
        (headBefore ++ dHeadL M (srvOfL M is) ++ headAfter) recover = .hydrated is body head log ∧
      stripList body = stripList before ++ dStripL (domOfL (Inst.viewL is)) ++ stripList after ∧
      stripList head = stripList headBefore ++ domOfL (headL (Inst.viewL is)) ++ stripList headAfter ∧
      log.all HAction.adopting = true := by
  have he := mount_eok P S.srv g n [] sc ns is h
  obtain ⟨kids, l1, h1, hs1, ha1⟩ :=
    claimList_srv M hM is (.comment M.close :: after) he ht rfl
  have hok := headsL_ok M is (fun x hx => ⟨eokL_mem is he x hx, tsepL_mem M is ht x hx⟩)
  obtain ⟨hd, l2, h2, hs2, ha2⟩ := claimHeads_srv M hM (Inst.headsL is) headBefore headAfter hhb hok
  have hhead : dHeadL M (srvOfL M is : List (DNode (Lis V))) =
      (Inst.headsL is).flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) := by
    rw [dHeadL]
    show ((dSpecialsL (srvOfL M is : List (DNode (Lis V)))).filter isHeadD).flatMap _ = _
    rw [headsL_srv M is he, List.flatMap_map]
  rw [← hhead] at h2
  have et : before ++ rootOut M .root (dStripL (srvOfL M is)) ++ after =
      before ++ .comment (M.opening .root) :: (dStripL (srvOfL M is) ++ .comment M.close :: after) := by
    simp [rootOut]
  refine ⟨before ++ .comment (M.opening .root) :: kids ++ .comment M.close :: after,
    hd ++ [], l1 ++ l2, ?_, ?_, ?_, ?_⟩
  · rw [et]
    simp only [hydrate, findStart_append M _ before hb, h, h1, h2, ite_true]
  · simp [stripList_append, stripList, stripNode, hs1]
  · rw [List.append_nil, hs2, headL]
    congr 2
    show _ = domOfL (((Tree.specialsL (Inst.viewL is)).filter isHeadT).flatMap _)
    have e : ((Tree.specialsL (Inst.viewL is)).filter isHeadT).flatMap
        (fun x => Tree.stripL x.2.2) =
        (((Tree.specialsL (Inst.viewL is)).filter isHeadT).map (fun y => y.2.2)).flatMap
          Tree.stripL := by rw [List.flatMap_map]
    rw [e, headsL_view is he, List.flatMap_map, domOfL_flatMap]
    simp only [strip_domL]
  · simp [ha1, ha2]

end main

end SvelteSSR
