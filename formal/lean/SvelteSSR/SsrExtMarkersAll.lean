/-
  Annex D.7 (SvelteSSR): hydration of any attributes, the state that hydration leaves, and
  hydration of an awaited render, under the markers of the specification (`Markers.Spec`), not
  only the model's own (`Markers.OK`) (sec-annex-d-ssr-ext-markers).

  `SvelteSSR/SsrExtMarkers.lean` checks the claim proofs of `HydrateProofs.lean` and
  `Theorems.lean` again under `Markers.Spec`. This file does the same for the theorems that build
  on them: the claim of server output with any attributes and `hydrate_ssr_all`,
  `hydrate_ssr_kids`, `ssr_hydrate_all` (`FullAttrs.lean`, sec-annex-d-ssr-full-attrs),
  `hydrate_state`, `ssr_hydrate_state` (`FullUpdate.lean`, sec-annex-d-ssr-full-update) and
  `async_ssr_hydrate` (`FullAsync.lean`, sec-annex-d-ssr-full-async). The proofs are those of
  the original files with `hM : M.Spec` (they use nothing else of `Markers.OK`), in the
  namespace `SvelteSSR.SpecM`, where the claim lemmas resolve to their `Markers.Spec` versions.
  The original modules are not edited (they belong to other parts of Annex D); since
  `Markers.OK.spec` gives `Markers.Spec`, the originals are corollaries of these.
  See spec/93-annex-d-formal/07-ssr.md (sec-annex-d-ssr-ext-markers).
-/
import SvelteSSR.SsrExtMarkers
import SvelteSSR.FullUpdate
import SvelteSSR.FullAsync

namespace SvelteSSR.SpecM

open SvelteCore SvelteRender SvelteSSR SvelteSSR.Async

set_option linter.unusedSectionVars false

variable {V : Type}

section claimAll2
variable (M : Markers) (hM : M.Spec)
include hM

/-- The conclusion of the claim lemmas for server output with any attributes
    (sec-annex-d-ssr-full-attrs): the claim of the server nodes `A` succeeds and leaves `rest`;
    the hydrated nodes without markers, `A` without markers and `dom` are related by `ARel3`: each
    hydrated element has the attributes that `repairAttrs` gives from its attributes in `A` and
    in `dom`; every action adopts a node or repairs an attribute. -/
def AdoptsA (r : Except HFail (HOut (Lis V))) (rest A dom : List (DNode (Lis V))) : Prop :=
  ∃ out log, r = .ok (out, rest, log) ∧ ARel3 RepairedFrom (stripList out) (stripList A) dom ∧
    log.all HAction.adoptingOrAttr = true

omit hM in
theorem adoptsA_of_adopts {r : Except HFail (HOut (Lis V))} {rest A dom : List (DNode (Lis V))}
    (h : Adopts r rest dom) (hA : ARel3 RepairedFrom dom (stripList A) dom) : AdoptsA r rest A dom := by
  obtain ⟨out, log, h1, h2, h3⟩ := h
  exact ⟨out, log, h1, h2 ▸ hA, all_adopting_attr _ h3⟩

theorem block_all (b : Branch) (c : List (Inst V)) (fr A rest : List (DNode (Lis V)))
    (H : AdoptsA (claimList M c (A ++ (.comment M.sep :: .comment M.close :: rest)))
      (.comment M.sep :: .comment M.close :: rest) A (dStripL (domOfL (Inst.viewL c)))) :
    AdoptsA (blockWith M b (claimList M c) fr
      (.comment (M.opening b) :: (A ++ (.comment M.sep :: .comment M.close :: rest)))) rest
      (.comment (M.opening b) :: (A ++ [.comment M.sep, .comment M.close]))
      (dStripL (domOfL (Inst.viewL c))) := by
  obtain ⟨out, log, h1, h2, h3⟩ := H
  refine ⟨.comment (M.opening b) :: out ++ [.comment M.sep, .comment M.close],
    .claim :: log ++ [.claim, .claim], ?_, ?_, ?_⟩
  · simp [blockWith, h1]
  · simpa [stripList_append, stripList, stripNode] using h2
  · simp [h3, HAction.adoptingOrAttr, HAction.adopting]

/-- The inversion of `ARel` for the server output of a block (sec-annex-d-ssr-full-attrs). -/
theorem arel_blk1 {b : Branch} {A C : List (DNode (Lis V))}
    (h : ARel AnyAttrs A (blk1 M b C)) :
    ∃ A1, A = .comment (M.opening b) :: (A1 ++ [.comment M.sep, .comment M.close]) ∧
      ARel AnyAttrs A1 C := by
  simp only [blk1, List.cons_append] at h
  cases h with
  | comment h =>
    obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split _ _ h
    have := ARel.eq_of_noElems h2 rfl
    exact ⟨A1, by rw [this], h1⟩

mutual
theorem claimNode_all : ∀ (x : Inst V) (A rest : List (DNode (Lis V))),
    ARel AnyAttrs A (dStripL (srvOf M x)) → Inst.eok x = true →
    Inst.tsep M x = true → (needsSep x = true → headIsText rest = false) →
    AdoptsA (claimNode M x (A ++ rest)) rest A (dStripL (domOfL (Inst.view x)))
  | .text i s, A, rest, hA, he, ht, hn => by
    rw [ARel.eq_of_noElems hA (by by_cases hs : s = "" <;> simp [srvOf, hs, dStripL, dStrip, noElems])]
    refine adoptsA_of_adopts (claimNode_srv M hM _ rest he ht hn) ?_
    by_cases hs : s = ""
    · subst hs
      simpa [srvOf, Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode] using
        (ARel3.created (R := RepairedFrom) (.nil : ARel3 RepairedFrom ([] : List (DNode (Lis V))) [] []))
    · simpa [srvOf, hs, Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode] using
        (ARel3.refl repairedFrom_refl [(.text s.toList : DNode (Lis V))])
  | .raw i v s, A, rest, hA, he, ht, hn => by
    rw [ARel.eq_of_noElems hA (by
      by_cases hs : s = "" <;> simp [srvOf, hs, blk1, dStripL, dStrip, noElems])]
    refine adoptsA_of_adopts (claimNode_srv M hM _ rest he ht hn) ?_
    by_cases hs : s = ""
    · simp [srvOf, hs, blk1, Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode]
      exact .nil
    · simpa [srvOf, hs, blk1, Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode] using
        (ARel3.refl repairedFrom_refl [(.raw s.toList : DNode (Lis V))])
  | .elem i ns tag d cs, A, rest, hA, he, ht, hn => by
    by_cases hsp : isSpecialTag tag = true
    · rw [ARel.eq_of_noElems hA (by simp [srvOf, dStripL, dStrip, dSpecial_toList, hsp, noElems])]
      refine adoptsA_of_adopts (claimNode_srv M hM _ rest he ht hn) ?_
      simp [srvOf, hsp, Inst.view, domOfL, domOf, dStripL, dStrip, dSpecial_toList, stripList]
      exact .nil
    · simp only [Inst.eok] at he
      simp only [Inst.tsep] at ht
      have e : dStripL (srvOf M (Inst.elem i ns tag d cs) : List (DNode (Lis V))) =
          [.element ns tag.toList (dAttrs d) [] (dStripL (srvOfL M cs))] := by
        simp [srvOf, dStripL, dStrip, dSpecial_toList, hsp]
      rw [e] at hA
      cases hA with
      | @elem _ _ a _ _ A' _ _ _ _ hc hn' =>
        cases hn'
        obtain ⟨kids, log, h1, h2, h3⟩ := claimList_all cs A' [] (by simpa using hc) he ht rfl
        rw [List.append_nil] at h1
        refine ⟨[.element ns tag.toList (repairAttrs tag.toList a (dAttrs d)).1 d.listeners kids],
          .claim :: (repairAttrs tag.toList a (dAttrs d)).2 ++ log, ?_, ?_, ?_⟩
        · simp only [List.cons_append, List.nil_append]
          simp only [claimNode, hsp, Bool.false_eq_true, ite_false, h1, List.cons_append]
        · simp only [Inst.view, domOfL, domOf, List.append_nil, dStripL, dStrip, dSpecial_toList, hsp,
            Bool.false_eq_true, ite_false, stripList, stripNode]
          exact .elem rfl h2 .nil
        · simp [h3, HAction.adoptingOrAttr, HAction.adopting, repairAttrs_log]
  | .none, A, rest, hA, _, _, _ => by
    cases hA
    exact ⟨[], [], rfl, .nil, rfl⟩
  | .ifb t c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.cons_append,
      List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .each items fbOn fb, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok, Bool.and_eq_true] at he
    obtain ⟨⟨hfe, hi⟩, hf⟩ := he
    simp only [Inst.tsep, Bool.and_eq_true] at ht
    cases fbOn
    · simp only [Bool.false_eq_true, ite_false, List.isEmpty_iff] at hfe
      subst hfe
      simp only [srvOf, Bool.false_eq_true, ite_false] at hA
      rw [dStripL_rootOut] at hA
      simp only [rootOut, List.cons_append] at hA
      cases hA with
      | comment h =>
        obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split _ _ h
        rw [ARel.eq_of_noElems h2 rfl]
        obtain ⟨kids, log, k1, k2, k3⟩ :=
          claimItems_all items A1 (.comment M.close :: rest) h1 hi ht.1 (by simp [startsClose])
        refine ⟨.comment (M.opening .each) :: kids ++ [.comment M.close], .claim :: log ++ [.claim],
          ?_, ?_, ?_⟩
        · simp [claimNode, k1]
        · simpa [stripList_append, stripList, stripNode, Inst.view, Inst.viewL] using k2
        · simp [k3, HAction.adoptingOrAttr, HAction.adopting]
    · simp only [ite_true, List.isEmpty_iff] at hfe
      subst hfe
      simp only [srvOf, ite_true, dStripL_blk1] at hA
      obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
      simp only [claimNode, ite_true, Inst.view, Inst.viewL, List.nil_append, List.cons_append,
        List.append_assoc]
      exact block_all M hM _ fb _ A1 rest (claimList_all fb A1 _ h1 hf ht.2 rfl)
  | .item _ c, A, rest, hA, he, ht, hn => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf] at hA
    simp only [claimNode, Inst.view]
    exact claimList_all c A rest hA he ht (hn rfl)
  | .key _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .await _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .call _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .comp c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .dyn _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .boundary _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)

theorem claimItems_all : ∀ (xs : List (Inst V)) (A rest : List (DNode (Lis V))),
    ARel AnyAttrs A (dStripL (srvItems M xs)) → Inst.eokL xs = true → Inst.tsepI M xs = true →
    startsClose M rest = true →
    AdoptsA (claimItems M xs (A ++ rest)) rest A (dStripL (domOfL (Inst.viewL xs)))
  | [], A, rest, hA, _, _, hc => by
    cases hA
    exact ⟨[], [], by simp [claimItems, hc], .nil, rfl⟩
  | x :: xs, A, rest, hA, he, ht, hc => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.tsepI, Bool.and_eq_true] at ht
    have e : dStripL (srvItems M (x :: xs) : List (DNode (Lis V))) =
        dStripL (srvOf M x) ++ (.comment M.sep :: dStripL (srvItems M xs)) := by
      simp [srvItems, dStripL_append, dStripL, dStrip]
    rw [e] at hA
    obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split _ _ hA
    cases h2 with
    | @comment _ A3 _ h3 =>
      have hsc : startsClose M (A1 ++ (.comment M.sep :: (A3 ++ rest))) = false := by
        rw [ARel.startsClose M h1]
        exact startsClose_srv M hM x _ (by simp [startsClose, hM.sep_ne_close])
      obtain ⟨a, l1, k1, ks1, ka1⟩ :=
        claimNode_all x A1 (.comment M.sep :: (A3 ++ rest)) h1 he.1 ht.1 (fun _ => rfl)
      obtain ⟨b, l2, k2, ks2, ka2⟩ := claimItems_all xs A3 rest h3 he.2 ht.2 hc
      refine ⟨a ++ .comment M.sep :: b, l1 ++ .claim :: l2, ?_, ?_, ?_⟩
      · simp only [List.append_assoc, List.cons_append]
        simp only [claimItems, hsc, Bool.false_eq_true, ite_false, k1, ite_true, k2]
      · simpa [stripList_append, stripList, stripNode, Inst.viewL, domOfL_append,
          dStripL_append] using ARel3.append ks1 ks2
      · simp [ka1, ka2, HAction.adoptingOrAttr, HAction.adopting]

theorem claimList_all : ∀ (xs : List (Inst V)) (A rest : List (DNode (Lis V))),
    ARel AnyAttrs A (dStripL (srvOfL M xs)) → Inst.eokL xs = true → Inst.tsepL M xs = true →
    headIsText rest = false →
    AdoptsA (claimList M xs (A ++ rest)) rest A (dStripL (domOfL (Inst.viewL xs)))
  | [], A, rest, hA, _, _, _ => by
    cases hA
    exact ⟨[], [], rfl, .nil, rfl⟩
  | x :: xs, A, rest, hA, he, ht, hr => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.tsepL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
    obtain ⟨⟨htx, htxs⟩, hsep⟩ := ht
    simp only [srvOfL, dStripL_append] at hA
    obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split _ _ hA
    obtain ⟨b, l2, k2, ks2, ka2⟩ := claimList_all xs A2 rest h2 he.2 htxs hr
    obtain ⟨a, l1, k1, ks1, ka1⟩ := claimNode_all x A1 (A2 ++ rest) h1 he.1 htx
      (fun hn => by
        rw [ARel.headIsText_append h2]
        rcases hsep with h | h
        · rw [hn] at h; cases h
        · exact headIsText_append h hr)
    refine ⟨a ++ b, l1 ++ l2, ?_, ?_, ?_⟩
    · simp only [List.append_assoc, claimList, k1, k2]
    · simpa [stripList_append, Inst.viewL, domOfL_append, dStripL_append] using ARel3.append ks1 ks2
    · simp [ka1, ka2]
end

/-- Claiming head content whose server output has any attributes (svelte-head.hydrate,
    sec-annex-d-ssr-full-attrs). -/
theorem claimHeads_all : ∀ (hs : List (List (Inst V))) (pre H rest : List (DNode (Lis V))),
    findHead M pre = none →
    ARel AnyAttrs H (hs.flatMap (fun c => blk1 M .head (dStripL (srvOfL M c)))) →
    (∀ c ∈ hs, Inst.eokL c = true ∧ Inst.tsepL M c = true) →
    ∃ out log, claimHeads M hs (pre ++ H ++ rest) = .ok (out, [], log) ∧
      ARel3 RepairedFrom (stripList out) (stripList (pre ++ H ++ rest))
        (stripList pre ++ hs.flatMap (fun c => dStripL (domOfL (Inst.viewL c))) ++ stripList rest) ∧
      log.all HAction.adoptingOrAttr = true
  | [], pre, H, rest, _, hH, _ => by
    cases hH
    exact ⟨pre ++ rest, [], by simp [claimHeads], by
      simpa [stripList_append] using ARel3.refl repairedFrom_refl (stripList pre ++ stripList rest), rfl⟩
  | c :: cs, pre, H, rest, hpre, hH, h => by
    have hc := h c (List.mem_cons_self ..)
    simp only [List.flatMap_cons] at hH
    obtain ⟨H1, H2, rfl, k1, k2⟩ := ARel.split _ _ hH
    obtain ⟨A1, rfl, ka⟩ := arel_blk1 M hM k1
    obtain ⟨a, l1, h1, hs1, ha1⟩ := block_all M hM .head c (freshOf c) A1 (H2 ++ rest)
      (claimList_all M hM c A1 _ ka hc.1 hc.2 rfl)
    obtain ⟨b, l2, h2, hs2, ha2⟩ := claimHeads_all cs [] H2 rest rfl k2
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.nil_append] at h2
    have e2 : pre ++ (.comment (M.opening .head) :: (A1 ++ [.comment M.sep, .comment M.close]) ++ H2) ++
        rest = pre ++ .comment (M.opening .head) :: (A1 ++ (.comment M.sep :: .comment M.close ::
          (H2 ++ rest))) := by simp
    refine ⟨pre ++ a ++ b, l1 ++ l2, ?_, ?_, ?_⟩
    · rw [e2]
      simp only [claimHeads, findHead_append M _ pre hpre, h1, h2]
    · have := ARel3.append (ARel3.append (ARel3.refl repairedFrom_refl (stripList pre)) hs1) hs2
      simpa [stripList_append, stripList, stripNode, blk1, List.flatMap_cons, List.append_assoc] using this
    · simp [ha1, ha2]

end claimAll2

/-! ## The theorems -/

section main
variable (P : Prog) (S : SCtx V) (M : Markers) (hM : M.Spec)
include hM

/-- **Hydration of the server output of any fragment** (api.hydrate.adopt,
    hydrate.attribute.repair, attr.runtime.hydration-src, svelte-head.hydrate; sec-annex-d-ssr-full-attrs):
    when the target contains, between nodes without a root marker before it and any nodes after
    it, body nodes that are the server output of an instance up to attributes, and the head
    contains head nodes that are its head output up to attributes, `hydrate` succeeds with that
    instance; every action adopts a node or repairs an attribute; and without markers the target
    is the surrounding nodes around the client's DOM, and the head the surrounding head nodes
    around the content of `svelte:head`, each element with the attributes that `repairAttrs` gives
    from its server attributes and the client's. -/
theorem hydrate_ssr_all (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (A H before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hA : ARel AnyAttrs A (dStripL (srvOfL M is))) (hH : ARel AnyAttrs H (dHeadL M (srvOfL M is)))
    (hb : findStart M before = none) (hhb : findHead M headBefore = none) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root A ++ after)
        (headBefore ++ H ++ headAfter) recover = .hydrated is body head log ∧
      ARel3 RepairedFrom (stripList body) (stripList (before ++ rootOut M .root A ++ after))
        (stripList before ++ dStripL (domOfL (Inst.viewL is)) ++ stripList after) ∧
      ARel3 RepairedFrom (stripList head) (stripList (headBefore ++ H ++ headAfter))
        (stripList headBefore ++ domOfL (headL (Inst.viewL is)) ++ stripList headAfter) ∧
      log.all HAction.adoptingOrAttr = true := by
  have he := mount_eok P S.srv g n [] sc ns is h
  obtain ⟨kids, l1, h1, hs1, ha1⟩ :=
    claimList_all M hM is A (.comment M.close :: after) hA he ht rfl
  have hok := headsL_ok M is (fun x hx => ⟨eokL_mem is he x hx, tsepL_mem M is ht x hx⟩)
  have hhead : dHeadL M (srvOfL M is : List (DNode (Lis V))) =
      (Inst.headsL is).flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) := by
    rw [dHeadL]
    show ((dSpecialsL (srvOfL M is : List (DNode (Lis V)))).filter isHeadD).flatMap _ = _
    rw [headsL_srv M is he, List.flatMap_map]
  rw [hhead] at hH
  obtain ⟨hd, l2, h2, hs2, ha2⟩ := claimHeads_all M hM (Inst.headsL is) headBefore H headAfter hhb hH hok
  have et : before ++ rootOut M .root A ++ after =
      before ++ .comment (M.opening .root) :: (A ++ .comment M.close :: after) := by
    simp [rootOut]
  refine ⟨before ++ .comment (M.opening .root) :: kids ++ .comment M.close :: after,
    hd ++ [], l1 ++ l2, ?_, ?_, ?_, ?_⟩
  · rw [et]
    simp only [hydrate, findStart_append M _ before hb, h, h1, h2, ite_true]
  · have := ARel3.append (ARel3.append (ARel3.refl repairedFrom_refl (stripList before)) hs1)
      (ARel3.refl repairedFrom_refl (stripList after))
    simpa [stripList_append, stripList, stripNode, rootOut] using this
  · rw [List.append_nil]
    have eh : (Inst.headsL is).flatMap (fun c => dStripL (domOfL (Inst.viewL c))) =
        domOfL (headL (Inst.viewL is)) := by
      rw [headL]
      show _ = domOfL (((Tree.specialsL (Inst.viewL is)).filter isHeadT).flatMap _)
      have e : ((Tree.specialsL (Inst.viewL is)).filter isHeadT).flatMap
          (fun x => Tree.stripL x.2.2) =
          (((Tree.specialsL (Inst.viewL is)).filter isHeadT).map (fun y => y.2.2)).flatMap
            Tree.stripL := by rw [List.flatMap_map]
      rw [e, headsL_view is he, List.flatMap_map, domOfL_flatMap]
      simp only [strip_domL]
    rw [← eh]
    exact hs2
  · simp [ha1, ha2]

/-- The body of `hydrate_ssr_all` (sec-annex-d-ssr-full-attrs, sec-annex-d-ssr-full-update): the
    hydrated target is the nodes before the root, its markers around the hydrated nodes `kids`,
    and the nodes after it; `kids` without markers is related by `ARel3` to the server nodes and
    the client's DOM. -/
theorem hydrate_ssr_kids (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (A H before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hA : ARel AnyAttrs A (dStripL (srvOfL M is))) (hH : ARel AnyAttrs H (dHeadL M (srvOfL M is)))
    (hb : findStart M before = none) (hhb : findHead M headBefore = none) :
    ∃ kids head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root A ++ after)
        (headBefore ++ H ++ headAfter) recover =
        .hydrated is (before ++ .comment (M.opening .root) :: kids ++ .comment M.close :: after) head log ∧
      ARel3 RepairedFrom (stripList kids) (stripList A) (dStripL (domOfL (Inst.viewL is))) := by
  have he := mount_eok P S.srv g n [] sc ns is h
  obtain ⟨kids, l1, h1, hs1, -⟩ :=
    claimList_all M hM is A (.comment M.close :: after) hA he ht rfl
  have hok := headsL_ok M is (fun x hx => ⟨eokL_mem is he x hx, tsepL_mem M is ht x hx⟩)
  have hhead : dHeadL M (srvOfL M is : List (DNode (Lis V))) =
      (Inst.headsL is).flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) := by
    rw [dHeadL]
    show ((dSpecialsL (srvOfL M is : List (DNode (Lis V)))).filter isHeadD).flatMap _ = _
    rw [headsL_srv M is he, List.flatMap_map]
  rw [hhead] at hH
  obtain ⟨hd, l2, h2, -, -⟩ := claimHeads_all M hM (Inst.headsL is) headBefore H headAfter hhb hH hok
  have et : before ++ rootOut M .root A ++ after =
      before ++ .comment (M.opening .root) :: (A ++ .comment M.close :: after) := by
    simp [rootOut]
  refine ⟨kids, hd ++ [], l1 ++ l2, ?_, hs1⟩
  rw [et]
  simp only [hydrate, findStart_append M _ before hb, h, h1, h2, ite_true]

/-- **Server rendering followed by hydration, for any attributes** (api.hydrate.adopt,
    hydrate.attribute.repair, sec-ssr, sec-hydrate; sec-annex-d-ssr-full-attrs): for any fragment
    that the client instantiates in the server's context, without a boundary showing its `failed`
    snippet on either side, whose server output is serializable, server rendering succeeds; the
    browser parses its body back; hydrating it adopts every node and repairs only attributes; and
    the result, without markers, is the client's DOM of `render` (in the target and in the head),
    with each element's attributes repaired from the server's. No admissibility is assumed. -/
theorem ssr_hydrate_all (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (out : List (DNode (Lis V))) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P S.srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml (serList bodyNodes) ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        ARel3 RepairedFrom (stripList head) (stripList (headBefore ++ headNodes ++ headAfter))
          (stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter) ∧
        log.all HAction.adoptingOrAttr = true := by
  have hv := mount_view P S.srv g n [] sc ns
  rw [h] at hv
  cases hr : render P S.srv n sc ns with
  | error e => rw [hr] at hv; cases hv
  | ok ts =>
    rw [hr] at hv
    simp only [Except.map, Except.ok.injEq] at hv
    have hsh := sRender_shape P S M g n [] sc ns is out h hs hh hf
    refine ⟨rootOut M .root (dStripL out), dHeadL M out, ts, by simp only [ssrTree, bind_ok_eq hs]; rfl, rfl, ?_⟩
    rw [parse_serialize _ hwf]
    obtain ⟨body, head, log, h1, h2, h3, h4⟩ :=
      hydrate_ssr_all P S M hM g n sc ns is (dStripL out) (dHeadL M out) before after headBefore
        headAfter recover h ht (ARel.dstrip hsh) (ARel.dHead M hsh) hb hhb
    refine ⟨body, head, log, h1, ?_, ?_, h4⟩
    · rw [← hv, ← strip_domL]; exact h2
    · rw [← hv]; exact h3

end main

section hydration
variable (P : Prog) (S : SCtx V) (M : Markers) (hM : M.Spec)
include hM

/-- **The state that hydration leaves** (api.hydrate.adopt, hydrate.attribute.repair,
    hydrate.html.kept; sec-annex-d-ssr-full-update): under the hypotheses of `hydrate_ssr_all`,
    and when the identities of the instance are distinct, the hydrated target without markers is
    the nodes around `realizeL st is` for the state `st = stOfL is …` built from the hydrated
    nodes, and each attribute entry of `st` is an element of the instance with the client
    attributes it had, whose DOM attributes `repairAttrs` gives from the attributes of an element
    of the same name in the target. The updates of `realize` therefore start from the DOM that
    hydration leaves. -/
theorem hydrate_state (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (A H before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hA : ARel AnyAttrs A (dStripL (srvOfL M is))) (hH : ARel AnyAttrs H (dHeadL M (srvOfL M is)))
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hn : (Inst.idsL is).Nodup) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root A ++ after)
        (headBefore ++ H ++ headAfter) recover = .hydrated is body head log ∧
      ∃ st, stripList body = stripList before ++ realizeL st is ++ stripList after ∧
        StOK is (stripList A) st := by
  obtain ⟨kids, head, log, h1, h2⟩ :=
    hydrate_ssr_kids P S M hM g n sc ns is A H before after headBefore headAfter recover h ht hA hH hb hhb
  rw [← realizeL_clean] at h2
  obtain ⟨r1, -, r3⟩ := realizeL_stOf is (stripList kids) (stripList A) h2 hn
  refine ⟨_, head, log, h1, stOfL is (stripList kids), ?_, r3⟩
  simp [stripList_append, stripList, stripNode, r1]

/-- **Server rendering, hydration, and the state it leaves** (sec-annex-d-ssr-full-update): under
    the hypotheses of `ssr_hydrate_all`, with distinct identities, hydrating the parsed server
    output leaves the DOM `realizeL st is` between the surrounding nodes, for a state `st` whose
    attribute entries are repaired from the attributes of the parsed server output. -/
theorem ssr_hydrate_state (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (out : List (DNode (Lis V))) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) (hn : (Inst.idsL is).Nodup) :
    ∃ bodyNodes headNodes, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ∃ st, stripList body = stripList before ++ realizeL st is ++ stripList after ∧
          StOK is (stripList (parseHtml (serList bodyNodes) : List (DNode (Lis V)))) st := by
  have hsh := sRender_shape P S M g n [] sc ns is out h hs hh hf
  refine ⟨rootOut M .root (dStripL out), dHeadL M out,
    by simp only [ssrTree, bind_ok_eq hs]; rfl, ?_⟩
  rw [parse_serialize _ hwf]
  obtain ⟨body, head, log, h1, st, h2, h3⟩ :=
    hydrate_state P S M hM g n sc ns is (dStripL out) (dHeadL M out) before after headBefore
      headAfter recover h ht (ARel.dstrip hsh) (ARel.dHead M hsh) hb hhb hn
  have e : stripList (rootOut M .root (dStripL out)) = stripList (dStripL out) := by
    simp [rootOut, stripList_append, stripList, stripNode]
  exact ⟨body, head, log, h1, st, h2, by rw [e]; exact h3⟩

end hydration

/-- **Hydrating the output of an awaited render** (async.hydrate.resolved, api.hydrate.adopt;
    sec-annex-d-ssr-full-async): when the client instantiates the fragment in the awaited context,
    that is, once its async expressions have produced the values that the server awaited (the
    condition of async.hydrate.resolved), server rendering, parsing and hydration give the
    client's DOM of `render`, adopting every node. This is `ssr_hydrate` for the awaited context:
    the client's asynchronous work itself is not modelled. -/
theorem async_ssr_hydrate (P : Prog) (S : SCtx V) (A : AsyncOracle V) (hL : S.Lawful)
    (hP : progAdm P) (M : Markers) (hM : M.Spec) (g n : Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)) (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P (S.awaited A).srv g n [] sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : Inst.healthyL is = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode (Lis V))))) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P (S.awaited A) M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P (S.awaited A).srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P (S.awaited A) M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        stripList body = stripList before ++ domOfL (Tree.stripL ts) ++ stripList after ∧
        stripList head = stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter ∧
        log.all HAction.adopting = true :=
  ssr_hydrate P (S.awaited A) (Async.awaited_lawful S A hL) hP M hM g n sc ns is before after headBefore
    headAfter recover h hadm hh ht hb hhb hwf

end SvelteSSR.SpecM
