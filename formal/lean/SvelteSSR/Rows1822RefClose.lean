/-
  Annex D.7 (SvelteSSR): a failed boundary with the reference's placement of its markers, the
  closing one included (sec-annex-d-ssr-rows1822-spec).

  `srvBoundaryTx` of sec-annex-d-ssr-int-failed writes a failed boundary as the failed marker, the
  nodes of the `failed` snippet, the empty item comment and the end marker. The reference writes
  no empty comment there: `#serialize_failed_boundary` and the code after it in
  `packages/svelte/src/internal/server/renderer.js` give `<!--[?${escaped}-->`, the snippet's
  output, then `<!--]-->` (BLOCK_CLOSE). `srvBoundaryRef` and `hydrateBoundaryRef` are
  `srvBoundaryTx` and `hydrateBoundary` with that placement for a failed boundary (the content
  branch is unchanged), and `ref_parse_hydrate_failed_close` is the end-to-end theorem of
  `SpecInt.ref_parse_hydrate_failed` for them, with the reference's marker texts.
-/
import SvelteSSR.Rows1822SpecInt

namespace SvelteSSR.SpecIntRef

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

variable {V : Type}

section server
variable (tx : Tx V) (P : Prog) (S : SCtx V) (M : Markers) {L : Type}
  (call : Scope V → List RNode → R V (List (DNode L)))

/-- The server output of a boundary with the reference's placement of the markers of a failed
    boundary (svelte-boundary.server.content, svelte-boundary.server.failed,
    svelte-boundary.server.failed-serialization, sec-svelte-boundary-hydration;
    sec-annex-d-ssr-rows1822-spec): as `srvBoundaryTx`, except that the nodes of the `failed`
    snippet are followed directly by the end marker. -/
def srvBoundaryRef (sc : Scope V) (failed : Option Nat) (cs : List RNode) : R V (List (DNode L)) :=
  match (do let s ← fragScope S.srv sc cs; sList P S M call s cs) with
  | .ok f => pure (blk1 M .boundary f)
  | .error (.js e) =>
    match failed, S.transformError with
    | some sid, some tf => match P.snip sid with
      | some d => do
        let e' ← tf e
        let s ← snippetScope S.srv sc d [e', S.noop]
        let c ← call s d.body
        match txData M tx e' with
        | some m => pure (.comment m :: c ++ [.comment M.close])
        | none => throw (.model "failed boundary: JSON.stringify returned undefined")
      | none => throw (.model "unknown snippet")
    | _, _ => throw (.js e)
  | .error err => throw err

theorem srvBoundaryRef_failed (sc : Scope V) (sid : Nat) (cs : List RNode) (e e' : V)
    (tf : V → R V V) (d : SnipDef) (s : Scope V) (c : List (DNode L)) (t : Str)
    (hc : (do let s ← fragScope S.srv sc cs; sList P S M call s cs) = .error (.js e))
    (htf : S.transformError = some tf) (he : tf e = .ok e') (hd : P.snip sid = some d)
    (hs : snippetScope S.srv sc d [e', S.noop] = .ok s) (hcall : call s d.body = .ok c)
    (ht : tx.stringify e' = some t) :
    srvBoundaryRef tx P S M call sc (some sid) cs =
      .ok (.comment (M.opening .boundaryFailed ++ escJ t) :: c ++ [.comment M.close]) := by
  simp only [srvBoundaryRef, hc, htf, hd, bind_ok_eq he, bind_ok_eq hs, bind_ok_eq hcall, txData, ht,
    Option.map_some]
  rfl

end server

section client
variable (tx : Tx V) (P : Prog) (S : SCtx V) (M : Markers) (g n : Nat) (p : List Nat)

/-- Claims the content of a failed boundary opened by the comment `m`, followed directly by the
    end marker (sec-blocks-hydration, svelte-boundary.hydrate.failed;
    sec-annex-d-ssr-rows1822-spec). -/
def claimFailedRef (m : Str) (c : List (Inst V)) (rest : List (DNode (Lis V))) :
    Except (BFail V) (HOut (Lis V)) :=
  match claimList M c rest with
  | .ok (kids, .comment cl :: rest', log) =>
    if cl = M.close then .ok (.comment m :: kids ++ [.comment cl], rest', .claim :: log ++ [.claim])
    else .error .mismatch
  | _ => .error .mismatch

/-- `hydrateBoundary` with the reference's placement of the markers of a failed boundary
    (sec-svelte-boundary-hydration, svelte-boundary.hydrate.failed,
    svelte-boundary.hydrate.failed-onerror; sec-annex-d-ssr-rows1822-spec). -/
def hydrateBoundaryRef (sc : Scope V) (failed : Option Nat) (cs : List RNode) (onerror : Bool) :
    List (DNode (Lis V)) → Except (BFail V) (Inst V × HOut (Lis V) × List (BTask V))
  | .comment m :: rest =>
    match dropPrefix? (M.opening .boundaryFailed) m with
    | some payload =>
      match failed, tx.parse payload with
      | some sid, some v =>
        match P.snip sid with
        | some d =>
          match (do let s ← snippetScope S.srv sc d [v, S.srv.reset]; mount P S.srv g n (1 :: p) s d.body) with
          | .ok c =>
            match claimFailedRef M m c rest with
            | .ok o => .ok (.boundary (some v) c, o, if onerror then [.onerror v S.srv.reset] else [])
            | .error err => .error err
          | .error (.js u) => .error (.user u)
          | .error (.model x) => .error (.model x)
        | none => .error (.model "unknown snippet")
      | _, _ => .error .mismatch
    | none =>
      if m = M.opening .boundary then
        match (do let s ← fragScope S.srv sc cs; mList P S.srv g (mount P S.srv g n) p 0 s cs) with
        | .ok c =>
          match claimBlockAs M m c rest with
          | .ok o => .ok (.boundary none c, o, [])
          | .error err => .error err
        | .error (.js u) => .error (.user u)
        | .error (.model x) => .error (.model x)
      else .error .mismatch
  | _ => .error .mismatch

end client

section e2e
variable (tx : Tx V) (htx : tx.Lawful) (P : Prog) (S : SCtx V) (M : Markers) (hM : M.Spec)
include htx hM

/-- **Hydrating a failed boundary with the reference's placement of its markers**
    (svelte-boundary.server.failed, svelte-boundary.hydrate.failed,
    svelte-boundary.hydrate.failed-onerror, sec-svelte-boundary-hydration; sec-annex-d-ssr-rows1822-spec):
    `SpecInt.ssr_hydrate_failed` for `srvBoundaryRef` and `hydrateBoundaryRef`. -/
theorem ssr_hydrate_failed_close (g n : Nat) (p : List Nat) (sc : Scope V) (sid : Nat) (cs cs' : List RNode)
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
    srvBoundaryRef tx P S M (sRender P S M n) sc (some sid) cs =
        .ok (.comment (M.opening .boundaryFailed ++ escJ t) :: c ++ [.comment M.close]) ∧
      ∃ out log,
        hydrateBoundaryRef tx P S M g n p sc (some sid) cs' onerror
            (.comment (M.opening .boundaryFailed ++ escJ t) :: (A ++ (.comment M.close :: rest))) =
          .ok (.boundary (some val) ci,
            (.comment (M.opening .boundaryFailed ++ escJ t) :: out ++ [.comment M.close],
              rest, .claim :: log ++ [.claim]),
            if onerror then [.onerror val S.srv.reset] else []) ∧
        ARel3 RepairedFrom (stripList out) (stripList A) (dStripL (domOfL (Inst.viewL ci))) ∧
        log.all HAction.adoptingOrAttr = true := by
  refine ⟨srvBoundaryRef_failed tx P S M _ sc sid cs e e' tf d s c t hc htf he hd hs hcall ht, ?_⟩
  have hshape := sRender_shape P S M g n (1 :: p) s' d.body ci c hci hsame hh hf
  have hA' : ARel AnyAttrs A (dStripL (srvOfL M ci)) := by
    have h2 := ARel.dstrip hshape
    exact arel_trans_any hA h2
  have he' := mount_eok P S.srv g n (1 :: p) s' d.body ci hci
  obtain ⟨out, log, h1, h2, h3⟩ :=
    SpecM.claimList_all M hM ci A (.comment M.close :: rest) hA' he' hts rfl
  refine ⟨out, log, ?_, h2, h3⟩
  have hm : (do let s ← snippetScope S.srv sc d [val, S.srv.reset]; mount P S.srv g n (1 :: p) s d.body) =
      (.ok ci : R V (List (Inst V))) := by
    rw [bind_ok_eq hs']; exact hci
  simp only [hydrateBoundaryRef, dropPrefix_append, htx.parse_esc e' t ht, hv, hd, hm, claimFailedRef, h1]
  simp

/-- `ssr_hydrate_failed_close` from the HTML text (sec-annex-d-ssr-rows1822-spec): the server
    output parses back to the failed marker, the snippet's nodes and the end marker. -/
theorem ssr_parse_hydrate_failed_close (g n : Nat) (p : List Nat) (sc : Scope V) (sid : Nat)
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
    (hwf : wfList .html (dStripL c ++ .comment M.close :: post) = true) :
    ∃ out, srvBoundaryRef tx P S M (sRender P S M n) sc (some sid) cs = .ok out ∧
      parseHtml (serList (dStripL out ++ post)) =
        .comment (M.opening .boundaryFailed ++ escJ t) :: (dStripL c ++ .comment M.close :: post) ∧
      ∃ hyd log,
        hydrateBoundaryRef tx P S M g n p sc (some sid) cs' onerror (parseHtml (serList (dStripL out ++ post))) =
          .ok (.boundary (some val) ci,
            (.comment (M.opening .boundaryFailed ++ escJ t) :: hyd ++ [.comment M.close],
              post, .claim :: log ++ [.claim]),
            if onerror then [.onerror val S.srv.reset] else []) ∧
        ARel3 RepairedFrom (stripList hyd) (stripList (dStripL c)) (dStripL (domOfL (Inst.viewL ci))) ∧
        log.all HAction.adoptingOrAttr = true := by
  obtain ⟨h1, hyd, log, h2, h3, h4⟩ := ssr_hydrate_failed_close tx htx P S M hM g n p sc sid cs cs' onerror
    e e' val tf d s s' c t ci (dStripL c) post hc htf he hd hs hcall ht hv hs' hsame hci hh hf hts
    (ARel.refl (fun _ _ => trivial) _)
  obtain ⟨hgt, hnul, hcr⟩ := SpecInt.failedMarker_clean tx htx M hM e' t ht
  have hp : parseHtml (serList (dStripL (.comment (M.opening .boundaryFailed ++ escJ t) ::
      c ++ [.comment M.close]) ++ post)) =
      .comment (M.opening .boundaryFailed ++ escJ t) :: (dStripL c ++ .comment M.close :: post) := by
    have : dStripL (DNode.comment (M.opening .boundaryFailed ++ escJ t) :: c ++ [.comment M.close]) ++ post =
        .comment (M.opening .boundaryFailed ++ escJ t) :: (dStripL c ++ .comment M.close :: post) := by
      simp [dStripL, dStrip, dStripL_append]
    rw [this]
    exact parse_comment_cons _ hgt hnul hcr _ hwf
  refine ⟨_, h1, hp, hyd, log, ?_, h3, h4⟩
  rw [hp]
  exact h2

end e2e

/-- **From the HTML text of a failed boundary to its hydration, with the reference's marker texts
    and placement** (svelte-boundary.server.failed, svelte-boundary.server.failed-serialization,
    svelte-boundary.hydrate.failed, svelte-boundary.hydrate.failed-onerror,
    sec-svelte-boundary-hydration, ssr.output.markers; sec-annex-d-ssr-rows1822-spec): with
    `refMarkers`, the server writes `<!--[?${escaped}-->`, the snippet's output and `<!--]-->`, as
    the reference does; parsing gives back that comment, the snippet's nodes, the comment `]` and
    `post`; hydration reads the value from the comment, claims every node of the snippet with
    attribute repairs only, claims the end marker, leaves `post`, and queues `onerror` once. -/
theorem ref_parse_hydrate_failed_close (tx : Tx V) (htx : tx.Lawful) (P : Prog) (S : SCtx V)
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
    (hwf : wfList .html (dStripL c ++ .comment [']'] :: post) = true) :
    ∃ out, srvBoundaryRef tx P S refMarkers (sRender P S refMarkers n) sc (some sid) cs = .ok out ∧
      parseHtml (serList (dStripL out ++ post)) =
        .comment (['[', '?'] ++ escJ t) :: (dStripL c ++ .comment [']'] :: post) ∧
      ∃ hyd log,
        hydrateBoundaryRef tx P S refMarkers g n p sc (some sid) cs' onerror
            (parseHtml (serList (dStripL out ++ post))) =
          .ok (.boundary (some val) ci,
            (.comment (['[', '?'] ++ escJ t) :: hyd ++ [.comment [']']], post, .claim :: log ++ [.claim]),
            if onerror then [.onerror val S.srv.reset] else []) ∧
        ARel3 RepairedFrom (stripList hyd) (stripList (dStripL c)) (dStripL (domOfL (Inst.viewL ci))) ∧
        log.all HAction.adoptingOrAttr = true :=
  ssr_parse_hydrate_failed_close tx htx P S refMarkers refMarkers_spec g n p sc sid cs cs' onerror e e' val
    tf d s s' c t ci post hc htf he hd hs hcall ht hv hs' hsame hci hh hf hts hwf

end SvelteSSR.SpecIntRef
