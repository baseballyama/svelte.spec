/-
  Annex D.7 (SvelteSSR): hydration with the markers that the specification describes, not the
  model's own (sec-annex-d-ssr-ext-markers).

  The theorems of `HydrateProofs.lean` and `Theorems.lean` assume `Markers.OK`, which asks every
  two branches to have different opening markers. The specification asks less
  (sec-hydration-markers): the markers are comments (ssr.output.markers), their text is
  implementation-defined, and an implementation hydrates the output that it produces itself; the
  block clauses only need hydration to tell which branch of a block the server rendered
  (if.hydrate.mismatch, each.hydrate.mismatch, await.hydrate.mismatch). `Markers.Spec` states
  exactly that: the markers can be written in comments, the opening markers are recognized as
  such, the end and item markers are not opening markers and differ, and the branches of each
  block (`#if`, `#each`, `#await`, `svelte:element`, a boundary) have different opening markers.
  Different blocks may share their markers, as the reference implementation's `[`, `[!` and `[?`
  do. `Markers.OK.spec` shows that `Markers.OK` implies it, `refMarkers` is a choice with three
  opening texts in the manner of the reference implementation that satisfies `Markers.Spec` and
  not `Markers.OK` (`refMarkers_spec`, `refMarkers_not_ok`).

  The proofs of hydration (`hydrate_ssr`, `ssr_hydrate`, `hydrate_ssr_update`) and of the block
  repairs are those of `HydrateProofs.lean` and `Theorems.lean`, checked again under
  `Markers.Spec` (they never use more than it), in the namespace `SvelteSSR.SpecM`.
  See spec/93-annex-d-formal/07-ssr.md (sec-annex-d-ssr-ext-markers).
-/
import SvelteSSR.Exe

namespace SvelteSSR

open SvelteCore SvelteRender

/-- The conditions on hydration markers that the specification gives (sec-hydration-markers,
    ssr.output.markers, sec-blocks-hydration; sec-annex-d-ssr-ext-markers): every marker can be
    written in a comment; the opening markers are recognized as such, and the end and item markers
    are not and differ; and the branches of one block have different opening markers, so that
    hydration can tell which branch the server rendered (if.hydrate.mismatch,
    each.hydrate.mismatch, await.hydrate.mismatch, svelte-element.hydrate,
    svelte-boundary.hydrate.failed). Opening markers of different blocks may coincide. -/
structure Markers.Spec (M : Markers) : Prop where
  opening_ok : ∀ b, commentOK (M.opening b) = true
  close_ok : commentOK M.close = true
  sep_ok : commentOK M.sep = true
  opening_isOpen : ∀ b, M.isOpen (M.opening b) = true
  close_not_open : M.isOpen M.close = false
  sep_not_open : M.isOpen M.sep = false
  sep_ne_close : M.sep ≠ M.close
  ifTF : M.opening .ifT ≠ M.opening .ifF
  eachElse : M.opening .each ≠ M.opening .eachElse
  await01 : M.opening .await0 ≠ M.opening .await1
  await02 : M.opening .await0 ≠ M.opening .await2
  await12 : M.opening .await1 ≠ M.opening .await2
  dyn : M.opening .dynNone ≠ M.opening .dynSome
  boundaryF : M.opening .boundary ≠ M.opening .boundaryFailed

/-- `Markers.OK` implies `Markers.Spec` (sec-annex-d-ssr-ext-markers): the theorems below
    generalize those of `HydrateProofs.lean` and `Theorems.lean`. -/
theorem Markers.OK.spec {M : Markers} (h : M.OK) : M.Spec where
  opening_ok := h.opening_ok
  close_ok := h.close_ok
  sep_ok := h.sep_ok
  opening_isOpen := h.opening_isOpen
  close_not_open := h.close_not_open
  sep_not_open := h.sep_not_open
  sep_ne_close := h.sep_ne_close
  ifTF e := by cases h.opening_inj _ _ e
  eachElse e := by cases h.opening_inj _ _ e
  await01 e := by cases h.opening_inj _ _ e
  await02 e := by cases h.opening_inj _ _ e
  await12 e := by cases h.opening_inj _ _ e
  dyn e := by cases h.opening_inj _ _ e
  boundaryF e := by cases h.opening_inj _ _ e

/-- The branches of an `#await` block have different opening markers (await.hydrate.mismatch). -/
theorem Markers.Spec.await_ne {M : Markers} (hM : M.Spec) {b b' : Nat}
    (h : Branch.ofAwait b ≠ Branch.ofAwait b') :
    M.opening (Branch.ofAwait b) ≠ M.opening (Branch.ofAwait b') := by
  have hx : ∀ n, Branch.ofAwait n = .await0 ∨ Branch.ofAwait n = .await1 ∨ Branch.ofAwait n = .await2 := by
    intro n
    match n with
    | 0 => simp [Branch.ofAwait]
    | 1 => simp [Branch.ofAwait]
    | _ + 2 => simp [Branch.ofAwait]
  rcases hx b with e | e | e <;> rcases hx b' with e' | e' | e' <;> rw [e, e'] at h ⊢ <;>
    first
    | exact absurd rfl h
    | exact hM.await01 | exact Ne.symm hM.await01
    | exact hM.await02 | exact Ne.symm hM.await02
    | exact hM.await12 | exact Ne.symm hM.await12

/-- Hydration markers with the texts of the reference implementation
    (sec-annex-d-ssr-ext-markers): `[` for every first branch, `[!` for the second branch of
    `#if`, the else fragment of `#each`, the then clause of `#await` and `svelte:element` without
    an element, `[?` for a boundary showing its `failed` snippet, the end `]` and the empty item
    marker (the reference implementation's `<!--[-->`, `<!--[!-->`, `<!--[?...-->`, `<!--]-->`
    and `<!---->`). `[?` for the catch clause of `#await` is the model's choice, not the
    reference's: the reference's server `await` writes only `[` (pending) or `[!` (then)
    (`await_block` in `packages/svelte/src/internal/server/index.js`) and never renders the catch
    clause, while `Markers.Spec` asks the three branches to differ. The reference's `[?` also
    carries the transmitted error after it, which is not modelled. The placement of the markers
    is the model's, not the reference's (sec-hydration-markers: implementation-defined). -/
def refMarkers : Markers where
  opening
    | .ifF | .eachElse | .await1 | .dynNone => "[!".toList
    | .await2 | .boundaryFailed => "[?".toList
    | _ => "[".toList
  close := "]".toList
  sep := []
  isOpen m := m.head? == some '['

/-- The reference-like markers satisfy the conditions of the specification
    (sec-annex-d-ssr-ext-markers). -/
theorem refMarkers_spec : refMarkers.Spec where
  opening_ok b := by cases b <;> rfl
  close_ok := rfl
  sep_ok := rfl
  opening_isOpen b := by cases b <;> rfl
  close_not_open := rfl
  sep_not_open := rfl
  sep_ne_close := by simp [refMarkers]
  ifTF := by simp [refMarkers]
  eachElse := by simp [refMarkers]
  await01 := by simp [refMarkers]
  await02 := by simp [refMarkers]
  await12 := by simp [refMarkers]
  dyn := by simp [refMarkers]
  boundaryF := by simp [refMarkers]

/-- The reference-like markers do not satisfy `Markers.OK`: `#if` and `#key` share their opening
    marker (sec-annex-d-ssr-ext-markers). -/
theorem refMarkers_not_ok : ¬ refMarkers.OK := by
  intro h
  have := h.opening_inj .ifT .key rfl
  cases this

namespace SpecM

set_option linter.unusedSectionVars false

variable {V : Type}

section markers
variable (M : Markers) (hM : M.Spec)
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
variable (M : Markers) (hM : M.Spec)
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

section headClaim
variable (M : Markers)
variable (hM : M.Spec)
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

section main
variable (P : Prog) (S : SCtx V) (M : Markers) (hM : M.Spec)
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

section e2e
variable (P : Prog) (S : SCtx V) (hL : S.Lawful) (hP : progAdm P) (M : Markers) (hM : M.Spec)
include hL hP hM

/-- **Server rendering followed by hydration** (api.hydrate.adopt, sec-ssr, sec-hydrate;
    sec-annex-d-ssr-theorems): for an admissible fragment that the client instantiates in the
    server's context, server rendering succeeds; when its `body` nodes are serializable, the
    browser parses the `body` HTML back into them, and hydrating the parsed `body` (between
    surrounding nodes without a root marker before it) and the `head` nodes (between surrounding
    head nodes without a head marker before them) succeeds, adopts every node, and leaves,
    without markers, the client's DOM that `SvelteRender.render` gives in the server's context,
    with its listeners: the forest without the special elements in the target, and the content
    of `svelte:head`, once, among the other nodes of the head. The head is given as nodes: its
    HTML is not parsed back (sec-annex-d-ssr-not-proved). -/
theorem ssr_hydrate (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : Inst.healthyL is = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode (Lis V))))) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P S.srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        stripList body = stripList before ++ domOfL (Tree.stripL ts) ++ stripList after ∧
        stripList head = stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter ∧
        log.all HAction.adopting = true := by
  obtain ⟨ts, hr, htree, -, -⟩ :=
    ssr_render (L := Lis V) (L' := Unit) P S hL hP M g n [] sc ns is h hadm hh
  refine ⟨_, _, ts, htree, hr, ?_⟩
  have hv := mount_view P S.srv g n [] sc ns
  rw [h, hr] at hv
  simp only [Except.map, Except.ok.injEq] at hv
  rw [parse_serialize _ hwf]
  obtain ⟨body, head, log, h1, h2, h3, h4⟩ :=
    hydrate_ssr P S M hM g n sc ns is before after headBefore headAfter recover h ht hb hhb
  refine ⟨body, head, log, h1, ?_, ?_, h4⟩
  · rw [h2, ← hv, strip_domL]
  · rw [h3, hv]

end e2e

/-- **Hydrating the server output, then updating** (api.hydrate.adopt, api.hydrate.interactive;
    sec-annex-d-ssr-theorems): in the situation of `hydrate_ssr`, the hydrated target, without
    markers and surrounding nodes, is the DOM of the view of the hydrated instance, and every
    update of that instance, in any context and scope, has the view that `render` gives; so the
    DOM from which the updates start is the one that the instance describes. -/
theorem hydrate_ssr_update (P : Prog) (S : SCtx V) (M : Markers) (hM : M.Spec) (g n : Nat)
    (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hh : Inst.healthyL is = true)
    (ht : Inst.tsepL M is = true) (hb : findStart M before = none)
    (hhb : findHead M headBefore = none) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root (dStripL (srvOfL M is)) ++ after)
        (headBefore ++ dHeadL M (srvOfL M is) ++ headAfter) recover = .hydrated is body head log ∧
      stripList body = stripList before ++ dStripL (domOfL (Inst.viewL is)) ++ stripList after ∧
      ∀ (C : RCtx V) (g' : Nat) (sc' : Scope V),
        (update P C g' n [] sc' ns is).map Inst.viewL = render P C n sc' ns := by
  obtain ⟨body, head, log, h1, h2, -, -⟩ :=
    hydrate_ssr P S M hM g n sc ns is before after headBefore headAfter recover h ht hb hhb
  exact ⟨body, head, log, h1, h2, fun C g' sc' => hydrate_update P S M g n sc ns _ _ recover h1 hh C g' sc'⟩


section bal
variable (M : Markers) (hM : M.Spec)
include hM

/-- A list of nodes that `skipBlock` passes over at every depth (sec-annex-d-ssr-markers). -/
def Bal {L : Type} (X : List (DNode L)) : Prop :=
  ∃ k, ∀ d rest, skipBlock M d (X ++ rest) = (skipBlock M d rest).map (fun r => (r.1 + k, r.2))

omit hM in
theorem bal_nil {L : Type} : Bal M ([] : List (DNode L)) :=
  ⟨0, fun d rest => by simp⟩

omit hM in
theorem bal_append {L : Type} {A B : List (DNode L)} (ha : Bal M A) (hb : Bal M B) :
    Bal M (A ++ B) := by
  obtain ⟨k1, h1⟩ := ha
  obtain ⟨k2, h2⟩ := hb
  refine ⟨k1 + k2, fun d rest => ?_⟩
  rw [List.append_assoc, h1, h2, Option.map_map]
  congr 1
  funext r
  simp [Nat.add_assoc, Nat.add_comm k2 k1]

omit hM in
theorem bal_plain {L : Type} (n : DNode L) (hn : ∀ m, n ≠ .comment m) : Bal M [n] := by
  refine ⟨1, fun d rest => ?_⟩
  cases n with
  | comment m => exact absurd rfl (hn m)
  | text t => rfl
  | element a b c e f => rfl
  | raw h => rfl

theorem bal_blk1 {L : Type} (b : Branch) {C : List (DNode L)} (hc : Bal M C) :
    Bal M (blk1 M b C) := by
  obtain ⟨k, h⟩ := hc
  refine ⟨k + 3, fun d rest => ?_⟩
  have e : blk1 M b C ++ rest = .comment (M.opening b) :: (C ++ .comment M.sep :: .comment M.close :: rest) := by
    simp [blk1]
  rw [e]
  simp only [skipBlock, hM.opening_isOpen, ite_true, h, hM.sep_not_open, Bool.false_eq_true,
    ite_false, hM.sep_ne_close, hM.close_not_open, Option.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  omega

theorem bal_rootOut {L : Type} (b : Branch) {C : List (DNode L)} (hc : Bal M C) :
    Bal M (rootOut M b C) := by
  obtain ⟨k, h⟩ := hc
  refine ⟨k + 2, fun d rest => ?_⟩
  have e : rootOut M b C ++ rest = .comment (M.opening b) :: (C ++ .comment M.close :: rest) := by
    simp [rootOut]
  rw [e]
  simp only [skipBlock, hM.opening_isOpen, ite_true, h, hM.close_not_open, Bool.false_eq_true,
    ite_false, Option.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  omega

mutual
theorem bal_srv : ∀ (x : Inst V), Bal M (dStripL (srvOf M x : List (DNode (Lis V))))
  | .text _ s => by
    by_cases h : s = ""
    · simp only [srvOf, h, ite_true, dStripL]; exact bal_nil M
    · simp only [srvOf, h, ite_false, dStripL, dStrip, List.append_nil]
      exact bal_plain M _ (fun _ e => by cases e)
  | .raw _ _ s => by
    rw [srvOf, dStripL_blk1]
    refine bal_blk1 M hM _ ?_
    by_cases h : s = ""
    · simp only [h, ite_true, dStripL]; exact bal_nil M
    · simp only [h, ite_false, dStripL, dStrip, List.append_nil]
      exact bal_plain M _ (fun _ e => by cases e)
  | .elem _ ns t d cs => by
    simp only [srvOf, dStripL, dStrip, List.append_nil]
    split
    · exact bal_nil M
    · exact bal_plain M _ (fun _ e => by cases e)
  | .none => bal_nil M
  | .ifb _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .each items fbOn fb => by
    cases fbOn
    · simp only [srvOf, Bool.false_eq_true, ite_false, dStripL_rootOut]
      exact bal_rootOut M hM _ (balI_srv items)
    · simp only [srvOf, ite_true, dStripL_blk1]
      exact bal_blk1 M hM _ (balL_srv fb)
  | .item _ c => by rw [srvOf]; exact balL_srv c
  | .key _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .await _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .call _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .comp c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .dyn _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .boundary _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)

theorem balL_srv : ∀ (xs : List (Inst V)), Bal M (dStripL (srvOfL M xs : List (DNode (Lis V))))
  | [] => bal_nil M
  | x :: xs => by
    rw [srvOfL, dStripL_append]
    exact bal_append M (bal_srv x) (balL_srv xs)

theorem balI_srv : ∀ (xs : List (Inst V)), Bal M (dStripL (srvItems M xs : List (DNode (Lis V))))
  | [] => bal_nil M
  | x :: xs => by
    simp only [srvItems, dStripL_append, dStripL, dStrip, List.singleton_append]
    refine bal_append M (bal_srv x) ?_
    refine bal_append M (L := Lis V) (A := [.comment M.sep]) ⟨1, fun d rest => ?_⟩ (balI_srv xs)
    simp [skipBlock, hM.sep_not_open, hM.sep_ne_close]
end

end bal

section repairs
variable (M : Markers) (hM : M.Spec)
include hM

/-- When the server opened a block with the opening marker of another branch, hydration removes
    the server content up to the matching end marker and creates the client's content, without
    failing (sec-blocks-hydration). -/
theorem blockWith_mismatch {L : Type} (b : Branch) (cl : List (DNode L) → Except HFail (HOut L))
    (fresh : List (DNode L)) (m : Str) (rest rest' : List (DNode L)) (k : Nat)
    (hm : m ≠ M.opening b) (ho : M.isOpen m = true) (hs : skipBlock M 0 rest = some (k, rest')) :
    blockWith M b cl fresh (.comment m :: rest) =
      .ok (.comment (M.opening b) :: fresh ++ [.comment M.sep, .comment M.close], rest',
        [.remove (k + 1), .createBlock]) := by
  simp [blockWith, hm, ho, hs]

theorem skip_srv_block (_b : Branch) (C : List (DNode (Lis V))) (hc : Bal M C)
    (rest : List (DNode (Lis V))) :
    ∃ k, skipBlock M 0 (C ++ .comment M.sep :: .comment M.close :: rest) = some (k, rest) := by
  obtain ⟨k, h⟩ := hc
  refine ⟨k + 2, ?_⟩
  rw [h]
  simp [skipBlock, hM.sep_not_open, hM.sep_ne_close, hM.close_not_open]
  omega

/-- **If block mismatch** (if.hydrate.mismatch): when the server rendered the other branch of an
    if block, hydration removes the server content of the block and creates the client's branch,
    without failing; the hydrated nodes, without markers, are the client's DOM of the branch. -/
theorem hydrate_if_mismatch (t : Bool) (c c' : List (Inst V)) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.ifb t c) (dStripL (srvOf M (.ifb (!t) c')) ++ rest) = .ok (out, rest, log) ∧
      stripList out = dStripL (domOfL (Inst.viewL c)) := by
  obtain ⟨k, hk⟩ := skip_srv_block M hM (if !t then .ifT else .ifF) _ (balL_srv M hM c') rest
  refine ⟨.comment (M.opening (if t then .ifT else .ifF)) :: freshOf c ++
      [.comment M.sep, .comment M.close], [.remove (k + 1), .createBlock], ?_, ?_⟩
  · rw [srvOf, dStripL_blk1]
    simp only [claimNode, blk1, List.cons_append, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [blockWith_mismatch M hM _ _ _ _ _ rest k ?_ (hM.opening_isOpen _) hk]
    · rfl
    cases t <;> simp [hM.ifTF, Ne.symm hM.ifTF]
  · simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

/-- A block whose server content opened with the marker of another branch is removed and the
    client's content created (sec-blocks-hydration). -/
theorem block_mismatch_srv (b b' : Branch) (hb : M.opening b' ≠ M.opening b) (c' : List (Inst V))
    (cl : List (DNode (Lis V)) → Except HFail (HOut (Lis V))) (fresh rest : List (DNode (Lis V))) :
    ∃ k, blockWith M b cl fresh (dStripL (blk1 M b' (srvOfL M c')) ++ rest) =
      .ok (.comment (M.opening b) :: fresh ++ [.comment M.sep, .comment M.close], rest,
        [.remove (k + 1), .createBlock]) := by
  obtain ⟨k, hk⟩ := skip_srv_block M hM b' _ (balL_srv M hM c') rest
  refine ⟨k, ?_⟩
  rw [dStripL_blk1]
  simp only [blk1, List.cons_append, List.append_assoc, List.nil_append]
  rw [blockWith_mismatch M hM _ _ _ _ _ rest k hb
    (hM.opening_isOpen _) hk]
  rfl

/-- **Await block mismatch** (await.hydrate.mismatch): when the server rendered another branch of
    an await block (for example the then clause while the client's value is a thenable), hydration
    removes the server content of the block and creates the client's branch, without failing. -/
theorem hydrate_await_mismatch (b b' : Nat) (hb : Branch.ofAwait b ≠ Branch.ofAwait b')
    (c c' : List (Inst V)) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.await b c) (dStripL (srvOf M (.await b' c')) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL c)) := by
  obtain ⟨k, hk⟩ := block_mismatch_srv M hM _ _ (Ne.symm (hM.await_ne hb)) c' (claimList M c) (freshOf c) rest
  refine ⟨_, _, by rw [claimNode, srvOf]; exact hk, ?_⟩
  simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

/-- **Each block mismatch, server items** (each.hydrate.mismatch): when the server rendered items
    and the client's list is empty, hydration removes the server items and creates the else
    fragment, without failing. -/
theorem hydrate_each_mismatch_items (items' fb : List (Inst V)) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.each [] true fb) (dStripL (srvOf M (.each items' false [])) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL fb)) := by
  obtain ⟨k, hk⟩ := balI_srv M hM items'
  have hs : skipBlock M 0 (dStripL (srvItems M items') ++ .comment M.close :: rest) = some (k + 1, rest) := by
    rw [hk]; simp [skipBlock, hM.close_not_open]; omega
  refine ⟨.comment (M.opening .eachElse) :: freshOf fb ++ [.comment M.sep, .comment M.close],
    [.remove (k + 1 + 1), .createBlock], ?_, ?_⟩
  · rw [srvOf]
    simp only [Bool.false_eq_true, ite_false]
    rw [dStripL_rootOut]
    simp only [claimNode, ite_true, rootOut, List.cons_append, List.append_assoc,
      List.nil_append]
    rw [blockWith_mismatch M hM .eachElse _ _ (M.opening .each) _ rest (k + 1)
      hM.eachElse (hM.opening_isOpen _) hs]
    rfl
  · simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

/-- **Each block mismatch, server else fragment** (each.hydrate.mismatch): when the server
    rendered the else fragment and the client's list is not empty, hydration removes the server
    content and creates the items, without failing. -/
theorem hydrate_each_mismatch_else (items fb' : List (Inst V)) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.each items false []) (dStripL (srvOf M (.each [] true fb')) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL items)) := by
  obtain ⟨k, hk⟩ := skip_srv_block M hM .eachElse _ (balL_srv M hM fb') rest
  refine ⟨.comment (M.opening .each) :: freshOf items ++ [.comment M.close],
    [.remove (k + 1), .createBlock], ?_, ?_⟩
  · rw [srvOf]
    simp only [ite_true]
    rw [dStripL_blk1]
    simp only [blk1, List.cons_append, List.append_assoc, List.nil_append]
    have hne : M.opening .eachElse ≠ M.opening .each := Ne.symm hM.eachElse
    simp [claimNode, hne, hM.opening_isOpen, hk]
  · simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

theorem srvItems_append (xs ys : List (Inst V)) :
    (srvItems M (xs ++ ys) : List (DNode (Lis V))) = srvItems M xs ++ srvItems M ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [srvItems, ih]

theorem claimItems_prefix (ys : List (Inst V)) (Z R out0 : List (DNode (Lis V))) (log0 : List HAction)
    (D : List (DNode (Lis V))) (hbase : claimItems M ys Z = .ok (out0, R, log0))
    (hD : stripList out0 = D) :
    ∀ (xs : List (Inst V)), Inst.eokL xs = true → Inst.tsepI M xs = true →
      ∃ out log, claimItems M (xs ++ ys) (dStripL (srvItems M xs) ++ Z) = .ok (out, R, log) ∧
        stripList out = dStripL (domOfL (Inst.viewL xs)) ++ D
  | [], _, _ => ⟨out0, log0, by simpa [srvItems, dStripL] using hbase, by simp [hD, Inst.viewL, domOfL, dStripL]⟩
  | x :: xs, he, ht => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.tsepI, Bool.and_eq_true] at ht
    have e : dStripL (srvItems M (x :: xs)) ++ Z =
        dStripL (srvOf M x) ++ (.comment M.sep :: (dStripL (srvItems M xs) ++ Z)) := by
      simp [srvItems, dStripL_append, dStripL, dStrip]
    have hsc : startsClose M (dStripL (srvOf M x) ++ (.comment M.sep :: (dStripL (srvItems M xs) ++ Z))) = false :=
      startsClose_srv M hM x _ (by simp [startsClose, hM.sep_ne_close])
    obtain ⟨a, l1, h1, hs1, -⟩ := claimNode_srv M hM x (.comment M.sep :: (dStripL (srvItems M xs) ++ Z))
      he.1 ht.1 (fun _ => rfl)
    obtain ⟨b, l2, h2, hs2⟩ := claimItems_prefix ys Z R out0 log0 D hbase hD xs he.2 ht.2
    refine ⟨a ++ .comment M.sep :: b, l1 ++ .claim :: l2, ?_, ?_⟩
    · rw [e, List.cons_append]
      simp only [claimItems, hsc, Bool.false_eq_true, ite_false, h1, ite_true, h2]
    · simp [stripList_append, stripList, stripNode, hs1, hs2, Inst.viewL, domOfL_append,
        dStripL_append]

/-- **Each block with more client items** (each.hydrate.count, m > n): when the server rendered
    the first items of the client's list, hydration claims them and creates the others, without
    failing; the hydrated nodes, without markers, are the client's DOM of all its items. -/
theorem hydrate_each_fewer (xs ys : List (Inst V)) (hy : ys ≠ []) (he : Inst.eokL xs = true)
    (ht : Inst.tsepI M xs = true) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.each (xs ++ ys) false []) (dStripL (srvOf M (.each xs false [])) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL (xs ++ ys))) := by
  have hbase : claimItems M ys (.comment M.close :: rest) =
      .ok (freshOf ys, .comment M.close :: rest, [.createBlock]) := by
    cases ys with
    | nil => exact absurd rfl hy
    | cons y ys => simp [claimItems, startsClose]
  obtain ⟨out, log, h1, h2⟩ := claimItems_prefix M hM ys _ _ _ _ (freshOf ys) hbase
    (by simp [freshOf, strip_domL, stripList_domOfL]) xs he ht
  refine ⟨.comment (M.opening .each) :: out ++ [.comment M.close], .claim :: log ++ [.claim], ?_, ?_⟩
  · rw [srvOf]
    simp only [Bool.false_eq_true, ite_false]
    rw [dStripL_rootOut]
    simp only [rootOut, List.cons_append, List.append_assoc]
    simp [claimNode, h1]
  · simp [stripList_append, stripList, stripNode, h2, viewL_append, domOfL_append, dStripL_append,
      freshOf]

/-- **Each block with fewer client items** (each.hydrate.count, m < n): when the server rendered
    more items than the client's list, of which the first are the client's, hydration claims
    those and removes the others, without failing. -/
theorem hydrate_each_more (xs ys : List (Inst V)) (hy : ys ≠ []) (he : Inst.eokL xs = true)
    (ht : Inst.tsepI M xs = true) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.each xs false []) (dStripL (srvOf M (.each (xs ++ ys) false [])) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL xs)) := by
  obtain ⟨k, hk⟩ := balI_srv M hM ys
  have hbase : claimItems M [] (dStripL (srvItems M ys) ++ .comment M.close :: rest) =
      .ok ([], .comment M.close :: rest, [.remove k]) := by
    have hsc : startsClose M (dStripL (srvItems M ys) ++ .comment M.close :: rest) = false := by
      cases ys with
      | nil => exact absurd rfl hy
      | cons y ys =>
        simp only [srvItems, dStripL_append, dStripL, dStrip, List.append_assoc, List.cons_append]
        exact startsClose_srv M hM y _ (by simp [startsClose, hM.sep_ne_close])
    have hs : skipBlock M 0 (dStripL (srvItems M ys) ++ .comment M.close :: rest) = some (k + 1, rest) := by
      rw [hk]; simp [skipBlock, hM.close_not_open]; omega
    simp [claimItems, hsc, hs]
  obtain ⟨out, log, h1, h2⟩ := claimItems_prefix M hM [] _ _ _ _ [] hbase rfl xs he ht
  refine ⟨.comment (M.opening .each) :: out ++ [.comment M.close], .claim :: log ++ [.claim], ?_, ?_⟩
  · rw [srvOf]
    simp only [Bool.false_eq_true, ite_false]
    rw [dStripL_rootOut]
    simp only [rootOut, srvItems_append M hM, dStripL_append, List.cons_append, List.append_assoc]
    rw [List.append_nil] at h1
    simp [claimNode, h1]
  · simp [stripList_append, stripList, stripNode, h2]

/-- **HTML tags keep the server content** (hydrate.html.kept, html-tag.hydrate.mismatch): an
    `{@html}` tag whose string value on the client is not empty claims the nodes that the server
    rendered for it, without failing; the client value is not applied. (The model does the same
    for an empty client value, which is implementation-defined, sec-annex-d-ssr-simplifications;
    the hypothesis `_hs` restricts the statement to what the specification requires.) -/
theorem hydrate_html_kept (id id' : NodeId) (v v' : V) (s s' : String) (_hs : s ≠ "")
    (rest : List (DNode (Lis V))) :
    claimNode M (.raw id v s) (dStripL (srvOf M (.raw id' v' s' : Inst V)) ++ rest) =
      .ok (dStripL (srvOf M (.raw id' v' s' : Inst V)), rest, [.claim]) := by
  by_cases hs : s' = ""
  · subst hs
    have e : dStripL (srvOf M (Inst.raw id' v' "" : Inst V)) ++ rest =
        .comment (M.opening .html) :: ([] ++ .comment M.sep :: .comment M.close :: rest) := by
      simp [srvOf, blk1, dStripL, dStrip]
    rw [e]
    simp only [claimNode, ite_true, skip_raw M hM [] rest (Or.inl rfl)]
    simp [srvOf, blk1, dStripL, dStrip]
  · have e : dStripL (srvOf M (Inst.raw id' v' s' : Inst V)) ++ rest =
        .comment (M.opening .html) :: ([.raw s'.toList] ++ .comment M.sep :: .comment M.close :: rest) := by
      simp [srvOf, blk1, dStripL, dStrip, hs]
    rw [e]
    simp only [claimNode, ite_true, skip_raw M hM [.raw s'.toList] rest (Or.inr ⟨_, rfl⟩)]
    simp [srvOf, blk1, dStripL, dStrip, hs]

end repairs

end SpecM

end SvelteSSR
