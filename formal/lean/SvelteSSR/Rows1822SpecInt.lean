/-
  Annex D.7 (SvelteSSR): the integration theorems of sec-annex-d-ssr-int under the conditions of
  the specification on markers (`Markers.Spec`, sec-annex-d-ssr-ext-markers), and with the
  reference's marker texts (`refMarkers`) (sec-annex-d-ssr-rows1822-spec).

  sec-annex-d-ssr-int proved its theorems for any `Markers.OK`, which `refMarkers` does not
  satisfy (`refMarkers_not_ok`: `#if` and `#key` share `[`). This file proves them again for any
  `Markers.Spec`, with the claim lemmas of `SvelteSSR.SpecM`:

  * `ssr_hydrate_failed`, `failedMarker_clean`, `ssr_parse_hydrate_failed` (failed boundaries
    with the transmitted value, sec-annex-d-ssr-int-failed);
  * `ssr_hydrate_hoisted` (the head with hoisting, sec-annex-d-ssr-int-head);
  * `hydrateAsync_resolved` and `core_render_hydrate` (sec-annex-d-ssr-int-root).

  With `refMarkers`, `ref_parse_hydrate_failed` is the end-to-end theorem of a failed boundary
  with the reference's text and placement of its opening marker: the comment `[?` followed by
  the escaped JSON text of the value (`#serialize_failed_boundary` of the reference writes
  `<!--[?${escaped}-->`), parsed back as one comment and hydrated with the parsed value.
  `ref_ssr_hydrate_all` is `SpecM.ssr_hydrate_all` with `refMarkers`, for any fragment.

  The original theorems of sec-annex-d-ssr-int are corollaries of these ones through
  `Markers.OK.spec`; they are not edited, since their modules belong to other parts of the annex.
-/
import SvelteSSR.SsrIntFailed
import SvelteSSR.SsrIntHead
import SvelteSSR.SsrIntRoot
import SvelteSSR.SsrExtMarkersAll

namespace SvelteSSR.SpecInt

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

variable {V : Type}

section e2e
variable (tx : Tx V) (htx : tx.Lawful) (P : Prog) (S : SCtx V) (M : Markers) (hM : M.Spec)
include htx hM

/-- **Hydrating the server output of a failed boundary, under the specification's conditions on
    markers** (svelte-boundary.server.failed, svelte-boundary.hydrate.failed,
    svelte-boundary.hydrate.failed-onerror, sec-svelte-boundary-hydration, sec-hydration-markers;
    sec-annex-d-ssr-rows1822-spec): `SvelteSSR.ssr_hydrate_failed` with `M.Spec` in place of
    `M.OK`. On the server, the content of a boundary with a `failed` snippet throws,
    `transformError` returns `e'` and the server writes the failed marker followed by the JSON
    text `t` of `e'`; on the client, with any content `cs'`, the hydration of that target reads
    `JSON.parse(t)`, instantiates the `failed` snippet with it and the reset function, claims every
    server node with attribute repairs only, and queues `onerror` once. -/
theorem ssr_hydrate_failed (g n : Nat) (p : List Nat) (sc : Scope V) (sid : Nat) (cs cs' : List RNode)
    (onerror : Bool) (e e' val : V) (tf : V → R V V) (d : SnipDef) (s s' : Scope V)
    (c : List (DNode (Lis V))) (t : Str) (ci : List (Inst V))
    (A rest : List (DNode (Lis V)))
    (hc : (do let s ← fragScope S.srv sc cs; sList (L := Lis V) P S M (sRender P S M n) s cs) = .error (.js e))
    (htf : S.transformError = some tf) (he : tf e = .ok e') (hd : P.snip sid = some d)
    (hs : snippetScope S.srv sc d [e', S.noop] = .ok s) (hcall : sRender P S M n s d.body = .ok c)
    (ht : tx.stringify e' = some t) (hv : tx.parse t = some val)
    (hs' : snippetScope S.srv sc d [val, S.srv.reset] = .ok s')
    (hsame : sRender P S M n s' d.body = .ok c)
    (hci : mount P S.srv g n (1 :: p) s' d.body = .ok ci)
    (hh : Inst.healthyL ci = true) (hf : noFailedL M c = true) (hts : Inst.tsepL M ci = true)
    (hA : ARel AnyAttrs A (dStripL c)) :
    srvBoundaryTx tx P S M (sRender P S M n) sc (some sid) cs =
        .ok (.comment (M.opening .boundaryFailed ++ escJ t) :: c ++ [.comment M.sep, .comment M.close]) ∧
      ∃ out log,
        hydrateBoundary tx P S M g n p sc (some sid) cs' onerror
            (.comment (M.opening .boundaryFailed ++ escJ t) ::
              (A ++ (.comment M.sep :: .comment M.close :: rest))) =
          .ok (.boundary (some val) ci,
            (.comment (M.opening .boundaryFailed ++ escJ t) :: out ++ [.comment M.sep, .comment M.close],
              rest, .claim :: log ++ [.claim, .claim]),
            if onerror then [.onerror val S.srv.reset] else []) ∧
        ARel3 RepairedFrom (stripList out) (stripList A) (dStripL (domOfL (Inst.viewL ci))) ∧
        log.all HAction.adoptingOrAttr = true := by
  refine ⟨srvBoundaryTx_failed tx P S M _ sc sid cs e e' tf d s c t hc htf he hd hs hcall ht, ?_⟩
  have hshape := sRender_shape P S M g n (1 :: p) s' d.body ci c hci hsame hh hf
  have hA' : ARel AnyAttrs A (dStripL (srvOfL M ci)) := by
    have h2 := ARel.dstrip hshape
    exact arel_trans_any hA h2
  have he' := mount_eok P S.srv g n (1 :: p) s' d.body ci hci
  obtain ⟨out, log, h1, h2, h3⟩ :=
    SpecM.claimList_all M hM ci A (.comment M.sep :: .comment M.close :: rest) hA' he' hts rfl
  refine ⟨out, log, ?_, h2, h3⟩
  have hm : (do let s ← snippetScope S.srv sc d [val, S.srv.reset]; mount P S.srv g n (1 :: p) s d.body) =
      (.ok ci : R V (List (Inst V))) := by
    rw [bind_ok_eq hs']; exact hci
  simp only [hydrateBoundary, dropPrefix_append, htx.parse_esc e' t ht, hv, hd, hm, claimBlockAs, h1]
  simp

/-- The data of the opening marker of a failed boundary contains no `>`, U+0000 or U+000D, for
    markers that satisfy the specification's conditions (ssr.output.markers,
    svelte-boundary.server.failed-serialization; sec-annex-d-ssr-rows1822-spec). -/
theorem failedMarker_clean (e' : V) (t : Str) (ht : tx.stringify e' = some t) :
    '>' ∉ M.opening .boundaryFailed ++ escJ t ∧ '\x00' ∉ M.opening .boundaryFailed ++ escJ t ∧
      '\r' ∉ M.opening .boundaryFailed ++ escJ t := by
  have hok := hM.opening_ok .boundaryFailed
  have hall : ∀ x ∈ M.opening .boundaryFailed, commentCharOK x = true := by
    simpa [commentOK, List.all_eq_true] using hok
  obtain ⟨hcr, hnul⟩ := htx.stringify_clean e' t ht
  refine ⟨?_, ?_, ?_⟩ <;> intro hm <;> rcases List.mem_append.mp hm with hm | hm
  · exact (commentCharOK_facts _ (hall _ hm)).2.1 rfl
  · exact escJ_no_gt t hm
  · exact (commentCharOK_facts _ (hall _ hm)).2.2.2.1 rfl
  · rcases escJ_mem _ t hm with hm | hm | hm
    · exact hnul hm
    · revert hm; decide
    · revert hm; decide
  · exact (commentCharOK_facts _ (hall _ hm)).2.2.2.2 rfl
  · rcases escJ_mem _ t hm with hm | hm | hm
    · exact hcr hm
    · revert hm; decide
    · revert hm; decide

/-- **From the HTML text of a failed boundary to its hydration, under the specification's
    conditions on markers** (svelte-boundary.server.failed,
    svelte-boundary.server.failed-serialization, svelte-boundary.hydrate.failed,
    svelte-boundary.hydrate.failed-onerror, sec-svelte-boundary-hydration;
    sec-annex-d-ssr-rows1822-spec): `SvelteSSR.ssr_parse_hydrate_failed` with `M.Spec`. -/
theorem ssr_parse_hydrate_failed (g n : Nat) (p : List Nat) (sc : Scope V) (sid : Nat)
    (cs cs' : List RNode) (onerror : Bool) (e e' val : V) (tf : V → R V V) (d : SnipDef)
    (s s' : Scope V) (c : List (DNode (Lis V))) (t : Str) (ci : List (Inst V))
    (post : List (DNode (Lis V)))
    (hc : (do let s ← fragScope S.srv sc cs; sList (L := Lis V) P S M (sRender P S M n) s cs) = .error (.js e))
    (htf : S.transformError = some tf) (he : tf e = .ok e') (hd : P.snip sid = some d)
    (hs : snippetScope S.srv sc d [e', S.noop] = .ok s) (hcall : sRender P S M n s d.body = .ok c)
    (ht : tx.stringify e' = some t) (hv : tx.parse t = some val)
    (hs' : snippetScope S.srv sc d [val, S.srv.reset] = .ok s')
    (hsame : sRender P S M n s' d.body = .ok c)
    (hci : mount P S.srv g n (1 :: p) s' d.body = .ok ci)
    (hh : Inst.healthyL ci = true) (hf : noFailedL M c = true) (hts : Inst.tsepL M ci = true)
    (hwf : wfList .html (dStripL c ++ .comment M.sep :: .comment M.close :: post) = true) :
    ∃ out, srvBoundaryTx tx P S M (sRender P S M n) sc (some sid) cs = .ok out ∧
      parseHtml (serList (dStripL out ++ post)) =
        .comment (M.opening .boundaryFailed ++ escJ t) ::
          (dStripL c ++ .comment M.sep :: .comment M.close :: post) ∧
      ∃ hyd log,
        hydrateBoundary tx P S M g n p sc (some sid) cs' onerror (parseHtml (serList (dStripL out ++ post))) =
          .ok (.boundary (some val) ci,
            (.comment (M.opening .boundaryFailed ++ escJ t) :: hyd ++ [.comment M.sep, .comment M.close],
              post, .claim :: log ++ [.claim, .claim]),
            if onerror then [.onerror val S.srv.reset] else []) ∧
        ARel3 RepairedFrom (stripList hyd) (stripList (dStripL c)) (dStripL (domOfL (Inst.viewL ci))) ∧
        log.all HAction.adoptingOrAttr = true := by
  obtain ⟨h1, hyd, log, h2, h3, h4⟩ := ssr_hydrate_failed tx htx P S M hM g n p sc sid cs cs' onerror
    e e' val tf d s s' c t ci (dStripL c) post hc htf he hd hs hcall ht hv hs' hsame hci hh hf hts
    (ARel.refl (fun _ _ => trivial) _)
  obtain ⟨hgt, hnul, hcr⟩ := failedMarker_clean tx htx M hM e' t ht
  have hp : parseHtml (serList (dStripL (.comment (M.opening .boundaryFailed ++ escJ t) ::
      c ++ [.comment M.sep, .comment M.close]) ++ post)) =
      .comment (M.opening .boundaryFailed ++ escJ t) ::
        (dStripL c ++ .comment M.sep :: .comment M.close :: post) := by
    have : dStripL (DNode.comment (M.opening .boundaryFailed ++ escJ t) ::
        c ++ [.comment M.sep, .comment M.close]) ++ post =
        .comment (M.opening .boundaryFailed ++ escJ t) ::
          (dStripL c ++ .comment M.sep :: .comment M.close :: post) := by
      simp [dStripL, dStrip, dStripL_append]
    rw [this]
    exact parse_comment_cons _ hgt hnul hcr _ hwf
  refine ⟨_, h1, hp, hyd, log, ?_, h3, h4⟩
  rw [hp]
  exact h2

end e2e

/-- **Hydrating the hoisted program under the specification's conditions on markers**
    (svelte-head.hydrate, sec-svelte-head-order; sec-annex-d-ssr-rows1822-spec):
    `SvelteSSR.ssr_hydrate_hoisted` with `M.Spec`. An instantiation of
    `SpecM.ssr_hydrate_all` with the hoisted program. -/
theorem ssr_hydrate_hoisted (P : Prog) (S : SCtx V) (M : Markers) (hM : M.Spec) (g n : Nat)
    (sc : Scope V) (ns : List RNode) (is : List (Inst V)) (out : List (DNode (Lis V)))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount (hoistP P) S.srv g n [] sc (hoistF ns) = .ok is)
    (hs : sRender (hoistP P) S M n sc (hoistF ns) = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ bodyNodes headNodes ts, ssrTree (hoistP P) S M n sc (hoistF ns) = .ok (bodyNodes, headNodes) ∧
      render (hoistP P) S.srv n sc (hoistF ns) = .ok ts ∧
      ∃ body head log,
        hydrate (hoistP P) S M g n sc (hoistF ns) (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml (serList bodyNodes) ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        ARel3 RepairedFrom (stripList head) (stripList (headBefore ++ headNodes ++ headAfter))
          (stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter) ∧
        log.all HAction.adoptingOrAttr = true :=
  SpecM.ssr_hydrate_all (hoistP P) S M hM g n sc (hoistF ns) is out before after headBefore headAfter
    recover h hs hh hf ht hb hhb hwf

/-- **Hydrating once the client's async work has produced the server's values, under the
    specification's conditions on markers** (async.hydrate.resolved, api.hydrate.adopt;
    sec-annex-d-ssr-rows1822-spec): `SvelteSSR.hydrateAsync_resolved` with `M.Spec`. An
    instantiation of `SpecM.ssr_hydrate_all`. -/
theorem hydrateAsync_resolved {K : Type} [DecidableEq K] (P : Prog) (S : SCtx V)
    (A : Async.AsyncOracle V) (M : Markers) (hM : M.Spec) (C : CAsync V K) (evs : Settlements V K)
    (hsame : oracleOf C evs = A) (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (out : List (DNode (Lis V))) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool)
    (h : mount P (S.awaited A).srv g n [] sc ns = .ok is)
    (hs : sRender P (S.awaited A) M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P (S.awaited A) M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P (S.awaited A).srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrateAsync P S M C evs g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml (serList bodyNodes) ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        log.all HAction.adoptingOrAttr = true := by
  obtain ⟨b, hd, ts, h1, h2, body, head, log, h3, h4, -, h6⟩ :=
    SpecM.ssr_hydrate_all P (S.awaited A) M hM g n sc ns is out before after headBefore headAfter recover
      h hs hh hf ht hb hhb hwf
  refine ⟨b, hd, ts, h1, h2, body, head, log, ?_, h4, h6⟩
  simp only [hydrateAsync, hsame]
  exact h3

/-- **From `render` to `hydrate`, under the specification's conditions on markers**
    (sec-rendercomponent, ssr.output.body, api.hydrate.adopt; sec-annex-d-ssr-rows1822-spec):
    `SvelteSSR.core_render_hydrate` with `M.Spec`. -/
theorem core_render_hydrate {E T : Type} (P : Prog) (S : SCtx V) (M : Markers) (n : Nat) (sc : Scope V)
    (ns : List RNode) (hM : M.Spec) (H : Api.Hydr T) (o : Api.RenderOpts)
    (err : V → E) (hy : T) (hp : (o.idPrefix.map Api.hasDashDash).getD false = false)
    (g : Nat) (is : List (Inst V)) (out : List (DNode (Lis V)))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ res, (Api.renderComponent H (coreComponent P S M n sc ns err hy) o .sync).1 = .ok res ∧
      ∃ headNodes ts body head log,
        res.head = String.ofList (serList headNodes) ∧
        render P S.srv n sc ns = .ok ts ∧
        hydrate P S M g n sc ns (before ++ parseHtml res.body.toList ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml res.body.toList ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        log.all HAction.adoptingOrAttr = true := by
  obtain ⟨b, hd, ts, h1, h2, body, head, log, h3, h4, -, h6⟩ :=
    SpecM.ssr_hydrate_all P S M hM g n sc ns is out before after headBefore headAfter recover
      h hs hh hf ht hb hhb hwf
  refine ⟨_, by rw [core_render_sync P S M n sc ns H o err hy b hd h1 hp], hd, ts, body, head, log,
    rfl, h2, ?_, ?_, h6⟩
  · simp only [String.toList_ofList]; exact h3
  · simp only [String.toList_ofList]; exact h4

/-! ## With the reference's marker texts -/

/-- **Hydration of any fragment with the reference's marker texts** (sec-hydration-markers,
    ssr.output.markers, api.hydrate.adopt, hydrate.attribute.repair;
    sec-annex-d-ssr-rows1822-spec): `SpecM.ssr_hydrate_all` with `refMarkers` (`[`, `[!`, `[?`,
    `]` and the empty comment), which satisfy `Markers.Spec` (`refMarkers_spec`) but not
    `Markers.OK`. -/
theorem ref_ssr_hydrate_all (P : Prog) (S : SCtx V) (g n : Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)) (out : List (DNode (Lis V)))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S refMarkers n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL refMarkers out = true)
    (ht : Inst.tsepL refMarkers is = true)
    (hb : findStart refMarkers before = none) (hhb : findHead refMarkers headBefore = none)
    (hwf : wfList .html (rootOut refMarkers .root (dStripL out)) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P S refMarkers n sc ns = .ok (bodyNodes, headNodes) ∧
      render P S.srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P S refMarkers g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml (serList bodyNodes) ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        ARel3 RepairedFrom (stripList head) (stripList (headBefore ++ headNodes ++ headAfter))
          (stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter) ∧
        log.all HAction.adoptingOrAttr = true :=
  SpecM.ssr_hydrate_all P S refMarkers refMarkers_spec g n sc ns is out before after headBefore
    headAfter recover h hs hh hf ht hb hhb hwf

/-- **A failed boundary with the reference's marker text and placement**
    (svelte-boundary.server.failed, svelte-boundary.server.failed-serialization,
    svelte-boundary.hydrate.failed, svelte-boundary.hydrate.failed-onerror,
    sec-svelte-boundary-hydration, sec-hydration-markers; sec-annex-d-ssr-rows1822-spec): with
    `refMarkers`, the server output of a boundary whose content throws starts with the comment
    whose data is `[?` followed by the escaped JSON text of the value, which is the reference's
    `<!--[?${escaped}-->`. Parsing the HTML text gives that comment back as one comment, followed by
    the nodes of the `failed` snippet, the empty item comment, the comment `]` and `post`; and
    hydrating the parsed nodes reads the value `JSON.parse(JSON.stringify(e'))` from the comment,
    claims every node of the snippet with attribute repairs only, leaves `post`, and queues
    `onerror` once with the value. -/
theorem ref_parse_hydrate_failed (tx : Tx V) (htx : tx.Lawful) (P : Prog) (S : SCtx V)
    (g n : Nat) (p : List Nat) (sc : Scope V) (sid : Nat)
    (cs cs' : List RNode) (onerror : Bool) (e e' val : V) (tf : V → R V V) (d : SnipDef)
    (s s' : Scope V) (c : List (DNode (Lis V))) (t : Str) (ci : List (Inst V))
    (post : List (DNode (Lis V)))
    (hc : (do let s ← fragScope S.srv sc cs; sList (L := Lis V) P S refMarkers (sRender P S refMarkers n) s cs) =
      .error (.js e))
    (htf : S.transformError = some tf) (he : tf e = .ok e') (hd : P.snip sid = some d)
    (hs : snippetScope S.srv sc d [e', S.noop] = .ok s) (hcall : sRender P S refMarkers n s d.body = .ok c)
    (ht : tx.stringify e' = some t) (hv : tx.parse t = some val)
    (hs' : snippetScope S.srv sc d [val, S.srv.reset] = .ok s')
    (hsame : sRender P S refMarkers n s' d.body = .ok c)
    (hci : mount P S.srv g n (1 :: p) s' d.body = .ok ci)
    (hh : Inst.healthyL ci = true) (hf : noFailedL refMarkers c = true)
    (hts : Inst.tsepL refMarkers ci = true)
    (hwf : wfList .html (dStripL c ++ .comment [] :: .comment [']'] :: post) = true) :
    ∃ out, srvBoundaryTx tx P S refMarkers (sRender P S refMarkers n) sc (some sid) cs = .ok out ∧
      parseHtml (serList (dStripL out ++ post)) =
        .comment (['[', '?'] ++ escJ t) :: (dStripL c ++ .comment [] :: .comment [']'] :: post) ∧
      ∃ hyd log,
        hydrateBoundary tx P S refMarkers g n p sc (some sid) cs' onerror
            (parseHtml (serList (dStripL out ++ post))) =
          .ok (.boundary (some val) ci,
            (.comment (['[', '?'] ++ escJ t) :: hyd ++ [.comment [], .comment [']']],
              post, .claim :: log ++ [.claim, .claim]),
            if onerror then [.onerror val S.srv.reset] else []) ∧
        ARel3 RepairedFrom (stripList hyd) (stripList (dStripL c)) (dStripL (domOfL (Inst.viewL ci))) ∧
        log.all HAction.adoptingOrAttr = true :=
  ssr_parse_hydrate_failed tx htx P S refMarkers refMarkers_spec g n p sc sid cs cs' onerror e e' val
    tf d s s' c t ci post hc htf he hd hs hcall ht hv hs' hsame hci hh hf hts hwf

end SvelteSSR.SpecInt
