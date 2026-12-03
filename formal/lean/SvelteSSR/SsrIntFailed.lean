/-
  Annex D.7 (SvelteSSR): failed boundaries with the transmitted value
  (sec-annex-d-ssr-int-failed).

  When the server renders the `failed` snippet of a boundary (svelte-boundary.server.failed), its
  output carries the value `v` that `transformError` returned, serialized with `JSON.stringify`
  (sec-svelte-boundary-hydration); hydration hydrates the `failed` snippet with the arguments
  `JSON.parse(JSON.stringify(v))` and a reset function, does not evaluate the content of the
  boundary (svelte-boundary.hydrate.failed), and calls `onerror` once, in a microtask
  (svelte-boundary.hydrate.failed-onerror). The earlier model hydrated the server's `failed`
  snippet only when the client evaluated the content and failed in the same way, with no value
  transmitted (sec-annex-d-ssr-ext-not-proved).

  * JSON is an external standard (ECMA-262 `JSON.stringify` and `JSON.parse`), so it is a
    parameter `Tx` (an oracle), never an axiom. `Tx.Lawful` states two properties of the text
    that `JSON.stringify` returns, both of ECMA-262: `JSON.parse` reads the escapes `\u003c`
    and `\u003e` in it as `<` and `>` (`parse_esc`; in such a text these characters occur only
    inside string literals), and it contains no U+000D and no U+0000 (`stringify_clean`;
    QuoteJSONString escapes every code unit below U+0020).
  * `srvBoundaryTx` is the server's boundary (the `.boundary` case of `sNode`) with the
    transmitted value in the opening marker, as the reference writes it (`[?` followed by the
    escaped JSON text). `srvBoundaryTx_erase` proves that, without the value, it is exactly
    `sNode`. `escJ_no_lt` and `escJ_no_gt` prove that the escaped text contains no `<` and no
    `>`, so it can neither end the comment (`-->`, `--!>`) nor open one (`<!--`)
    (svelte-boundary.server.failed-serialization).
  * `hydrateBoundary` is the client's hydration of a boundary: from a failed marker, it reads
    the value, instantiates the `failed` snippet with it and the reset function, claims its
    nodes, and queues `onerror`; it evaluates the content only for a boundary that the server
    rendered without failing. It is not a case of `hydrate`; `hydrateBoundary_failed_as_client`
    and `hydrateBoundary_content_as_client` relate it to the machines: its instance is the one
    that `mNode` creates for the boundary (for a failed marker, the one it creates when the
    content throws the transmitted value), and its claims are those of `claimNode` on that
    instance with the marker without the value. `hydrateBoundary_ignores_content` and
    `hydrateBoundary_value` read the definition.
  * `parse_comment_cons` extends the round trip of the parsing model to a comment whose data
    contains `-` (the escaped JSON text of a value may), and `ssr_parse_hydrate_failed` goes
    from the HTML text of the server output of a failed boundary, through `parseHtml`, to its
    hydration.
-/
import SvelteSSR.SsrIntHead

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The transmitted value -/

/-- `JSON.stringify` and `JSON.parse` (ECMA-262, sec-svelte-boundary-hydration), an external
    standard given as an oracle: `stringify v` is none when `JSON.stringify` returns undefined
    (for undefined, a function or a symbol), and `parse t` is none when `JSON.parse` throws. -/
structure Tx (V : Type) where
  stringify : V → Option Str
  parse : Str → Option V

/-- The escaping of the JSON text in the marker (svelte-boundary.server.failed-serialization):
    `<` as `<` and `>` as `>`, which `JSON.parse` reads back as the same characters. -/
def escJ : Str → Str
  | [] => []
  | c :: cs =>
    if c = '<' then "\\u003c".toList ++ escJ cs
    else if c = '>' then "\\u003e".toList ++ escJ cs
    else c :: escJ cs

/-- The laws of the oracle that the model uses (sec-annex-d-ssr-int-failed,
    sec-svelte-boundary-hydration), both properties of ECMA-262 for a text `t` that
    `JSON.stringify` returns: `JSON.parse` of the escaped text is `JSON.parse` of `t` (in such a
    text, `<` and `>` occur only inside string literals, where `\u003c` and `\u003e` denote
    them; the law is not claimed for other texts, where it fails, for example for the text made
    of a quote, a backslash, `<` and a quote), and `t` contains no U+000D and no U+0000
    (QuoteJSONString escapes every code unit below U+0020, and the reference calls
    `JSON.stringify` without a `space` argument). -/
structure Tx.Lawful (tx : Tx V) : Prop where
  parse_esc : ∀ v t, tx.stringify v = some t → tx.parse (escJ t) = tx.parse t
  stringify_clean : ∀ v t, tx.stringify v = some t → '\r' ∉ t ∧ '\x00' ∉ t

theorem escJ_mem (x : Char) : ∀ (s : Str), x ∈ escJ s → x ∈ s ∨ x ∈ "\\u003c".toList ∨ x ∈ "\\u003e".toList
  | [], h => by simp [escJ] at h
  | c :: cs, h => by
    simp only [escJ] at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inl h)
      · rcases escJ_mem x cs h with h | h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · split at h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inr (Or.inr h)
        · rcases escJ_mem x cs h with h | h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (h ▸ List.mem_cons_self)
        · rcases escJ_mem x cs h with h | h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)

theorem escJ_no_lt_aux : ∀ (s : Str), '<' ∉ escJ s
  | [] => by simp [escJ]
  | c :: cs => by
    simp only [escJ]
    have ih := escJ_no_lt_aux cs
    split
    · intro h; rcases List.mem_append.mp h with h | h
      · revert h; decide
      · exact ih h
    · split
      · intro h; rcases List.mem_append.mp h with h | h
        · revert h; decide
        · exact ih h
      · rename_i h1 _
        intro h; rcases List.mem_cons.mp h with h | h
        · exact h1 h.symm
        · exact ih h

/-- **The escaped JSON text contains no `<`** (svelte-boundary.server.failed-serialization): it
    cannot open a comment (`<!--`) or a tag inside the marker. -/
theorem escJ_no_lt (s : Str) : '<' ∉ escJ s := escJ_no_lt_aux s

/-- **The escaped JSON text contains no `>`** (svelte-boundary.server.failed-serialization): the
    HTML tokenizer ends a comment only at a `>` (`-->`, `--!>`, or `>` and `->` at its start), so
    the marker comment ends at its own `-->`. -/
theorem escJ_no_gt : ∀ (s : Str), '>' ∉ escJ s
  | [] => by simp [escJ]
  | c :: cs => by
    simp only [escJ]
    have ih := escJ_no_gt cs
    split
    · intro h; rcases List.mem_append.mp h with h | h
      · revert h; decide
      · exact ih h
    · split
      · intro h; rcases List.mem_append.mp h with h | h
        · revert h; decide
        · exact ih h
      · rename_i _ h2
        intro h; rcases List.mem_cons.mp h with h | h
        · exact h2 h.symm
        · exact ih h

/-- The data of the opening marker of a failed boundary (sec-svelte-boundary-hydration, the
    reference's `[?` followed by the JSON text): the opening marker of the failed branch followed
    by the escaped JSON text of the value, or none when `JSON.stringify` returns undefined. -/
def txData (M : Markers) (tx : Tx V) (v : V) : Option Str :=
  (tx.stringify v).map (fun t => M.opening .boundaryFailed ++ escJ t)

/-! ## The server -/

section server
variable (tx : Tx V) (P : Prog) (S : SCtx V) (M : Markers) {L : Type}
  (call : Scope V → List RNode → R V (List (DNode L)))

/-- The server output of a boundary with the transmitted value (svelte-boundary.server.content,
    svelte-boundary.server.failed, svelte-boundary.server.default-rethrow,
    svelte-boundary.server.no-failed, sec-svelte-boundary-hydration): as the `.boundary` case of
    `sNode`, except that the opening marker of a failed boundary carries the JSON text of the
    value that `transformError` returned. A value that `JSON.stringify` cannot serialize is
    outside the model. -/
def srvBoundaryTx (sc : Scope V) (failed : Option Nat) (cs : List RNode) : R V (List (DNode L)) :=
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
        | some m => pure (.comment m :: c ++ [.comment M.sep, .comment M.close])
        | none => throw (.model "failed boundary: JSON.stringify returned undefined")
      | none => throw (.model "unknown snippet")
    | _, _ => throw (.js e)
  | .error err => throw err

/-- Removes the transmitted value from the opening marker of a failed boundary
    (sec-annex-d-ssr-int-failed). -/
def eraseTx (M : Markers) : List (DNode L) → List (DNode L)
  | .comment m :: rest =>
    if (M.opening .boundaryFailed).isPrefixOf m then .comment (M.opening .boundaryFailed) :: rest
    else .comment m :: rest
  | ns => ns

theorem isPrefixOf_self_append : ∀ (l r : Str), l.isPrefixOf (l ++ r) = true
  | [], _ => rfl
  | c :: l, r => by simp [isPrefixOf_self_append l r]

/-- **Without the value, the boundary is the server model's** (sec-annex-d-ssr-int-failed): the
    output of `srvBoundaryTx` without the transmitted value is the output of `sNode` for the
    boundary, when the markers of the other branch of a boundary do not start with the marker of
    the failed branch. -/
theorem srvBoundaryTx_erase (sc : Scope V) (failed : Option Nat) (cs : List RNode)
    (hnp : (M.opening .boundaryFailed).isPrefixOf (M.opening .boundary) = false)
    (out : List (DNode L)) (h : srvBoundaryTx tx P S M call sc failed cs = .ok out) :
    sNode P S M call sc (.boundary failed cs) = .ok (eraseTx M out) := by
  simp only [srvBoundaryTx] at h
  simp only [sNode]
  cases hr : (do let s ← fragScope S.srv sc cs; sList P S M call s cs) with
  | ok f =>
    rw [hr] at h
    cases E.pure_ok h
    simp only
    simp [eraseTx, blk1, hnp]
    rfl
  | error err =>
    rw [hr] at h
    cases err with
    | model m => simp only at h ⊢; cases h
    | js e =>
      simp only at h ⊢
      rcases failed with _ | sid
      · cases h
      · rcases htf : S.transformError with _ | tf
        · rw [htf] at h; cases h
        · rw [htf] at h
          simp only at h ⊢
          rcases hd : P.snip sid with _ | d
          · rw [hd] at h; cases h
          · rw [hd] at h
            simp only at h ⊢
            obtain ⟨e', he', h⟩ := E.bind_ok h
            obtain ⟨s, hs, h⟩ := E.bind_ok h
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            simp only [bind_ok_eq he', bind_ok_eq hs, bind_ok_eq hc]
            rcases hm : txData M tx e' with _ | m
            · rw [hm] at h; cases h
            · rw [hm] at h
              cases E.pure_ok h
              simp only [txData, Option.map_eq_some_iff] at hm
              obtain ⟨t, -, rfl⟩ := hm
              simp [eraseTx, blk1, isPrefixOf_self_append]
              rfl

/-- The server output of a failed boundary (svelte-boundary.server.failed): the marker with the
    value that `transformError` returned, then the `failed` snippet rendered with that value and
    the function that does nothing. -/
theorem srvBoundaryTx_failed (sc : Scope V) (sid : Nat) (cs : List RNode) (e e' : V)
    (tf : V → R V V) (d : SnipDef) (s : Scope V) (c : List (DNode L)) (t : Str)
    (hc : (do let s ← fragScope S.srv sc cs; sList P S M call s cs) = .error (.js e))
    (htf : S.transformError = some tf) (he : tf e = .ok e') (hd : P.snip sid = some d)
    (hs : snippetScope S.srv sc d [e', S.noop] = .ok s) (hcall : call s d.body = .ok c)
    (ht : tx.stringify e' = some t) :
    srvBoundaryTx tx P S M call sc (some sid) cs =
      .ok (.comment (M.opening .boundaryFailed ++ escJ t) :: c ++ [.comment M.sep, .comment M.close]) := by
  simp only [srvBoundaryTx, hc, htf, hd, bind_ok_eq he, bind_ok_eq hs, bind_ok_eq hcall, txData, ht,
    Option.map_some]
  rfl

end server

/-! ## The client -/

/-- A task that hydration queues (svelte-boundary.hydrate.failed-onerror): a call of `onerror`
    with the value and the reset function, run in a microtask after `hydrate` returns. -/
inductive BTask (V : Type) where
  | onerror (value reset : V)

/-- A failure of the hydration of a boundary (sec-hydration-mismatch, sec-annex-d-ssr-int-failed):
    a mismatch, an exception of user code, or a construct outside the model. -/
inductive BFail (V : Type) where
  | mismatch
  | user (v : V)
  | model (m : String)

/-- The rest of a String after a prefix, if it starts with it (sec-annex-d-ssr-int-failed). -/
def dropPrefix? : Str → Str → Option Str
  | [], s => some s
  | _ :: _, [] => none
  | c :: p, d :: s => if c = d then dropPrefix? p s else none

theorem dropPrefix_append : ∀ (p s : Str), dropPrefix? p (p ++ s) = some s
  | [], _ => rfl
  | c :: p, s => by simp [dropPrefix?, dropPrefix_append p s]

section client
variable (tx : Tx V) (P : Prog) (S : SCtx V) (M : Markers) (g n : Nat) (p : List Nat)

/-- Claims the content of a block opened by the comment `m` (sec-blocks-hydration): the content
    claims with `claimList`, then the item and end markers follow. -/
def claimBlockAs (m : Str) (c : List (Inst V)) (rest : List (DNode (Lis V))) :
    Except (BFail V) (HOut (Lis V)) :=
  match claimList M c rest with
  | .ok (kids, .comment s :: .comment cl :: rest', log) =>
    if s = M.sep ∧ cl = M.close then
      .ok (.comment m :: kids ++ [.comment s, .comment cl], rest', .claim :: log ++ [.claim, .claim])
    else .error .mismatch
  | _ => .error .mismatch

/-- The hydration of a boundary (sec-svelte-boundary-hydration): when the server rendered the
    `failed` snippet (its marker starts with the marker of the failed branch), the value is read
    from the marker with `JSON.parse`, the `failed` snippet is instantiated with the value and the
    reset function and claims the server's nodes, and `onerror`, if the boundary has one, is
    queued for a microtask; the content is not evaluated (svelte-boundary.hydrate.failed,
    svelte-boundary.hydrate.failed-onerror). When the server rendered the content, the content
    is instantiated and claims the server's nodes (svelte-boundary.server.content). The
    instantiation is that of `mNode` at path `p` with `mount P S.srv g n` for snippets and
    components (sec-createboundary). -/
def hydrateBoundary (sc : Scope V) (failed : Option Nat) (cs : List RNode) (onerror : Bool) :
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
            match claimBlockAs M m c rest with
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

/-- **The content of a failed boundary is not evaluated** (svelte-boundary.hydrate.failed): when
    the server rendered the `failed` snippet, the hydration of the boundary does not depend on
    its content. This reads the definition (the failed branch of `hydrateBoundary` does not use
    `cs`); `hydrateBoundary_failed_as_client` is the corresponding result about the machines. -/
theorem hydrateBoundary_ignores_content (sc : Scope V) (failed : Option Nat) (cs cs' : List RNode)
    (onerror : Bool) (m : Str) (rest : List (DNode (Lis V))) (payload : Str)
    (hm : dropPrefix? (M.opening .boundaryFailed) m = some payload) :
    hydrateBoundary tx P S M g n p sc failed cs onerror (.comment m :: rest) =
      hydrateBoundary tx P S M g n p sc failed cs' onerror (.comment m :: rest) := by
  simp only [hydrateBoundary, hm]

/-- **The arguments of the `failed` snippet and `onerror`** (svelte-boundary.hydrate.failed,
    svelte-boundary.hydrate.failed-onerror): when hydration from a failed marker succeeds, the
    boundary shows its `failed` snippet with the value `JSON.parse` reads from the marker and the
    reset function, and the only task is one call of `onerror` with the same value and reset
    function, queued for a microtask, when the boundary has `onerror`. -/
theorem hydrateBoundary_value (sc : Scope V) (failed : Option Nat) (cs : List RNode) (onerror : Bool)
    (m : Str) (rest : List (DNode (Lis V))) (payload : Str)
    (hm : dropPrefix? (M.opening .boundaryFailed) m = some payload)
    (x : Inst V) (o : HOut (Lis V)) (ts : List (BTask V))
    (h : hydrateBoundary tx P S M g n p sc failed cs onerror (.comment m :: rest) = .ok (x, o, ts)) :
    ∃ v c, tx.parse payload = some v ∧ x = .boundary (some v) c ∧
      ts = (if onerror then [.onerror v S.srv.reset] else []) := by
  simp only [hydrateBoundary, hm] at h
  split at h
  · rename_i sid v hv
    split at h
    · split at h
      · split at h
        · cases h; exact ⟨v, _, hv, rfl, rfl⟩
        · cases h
      · cases h
      · cases h
    · cases h
  · cases h

theorem dropPrefix_some : ∀ (pre m s : Str), dropPrefix? pre m = some s → m = pre ++ s
  | [], m, s, h => by simp only [dropPrefix?, Option.some.injEq] at h; subst h; rfl
  | _ :: _, [], _, h => by simp [dropPrefix?] at h
  | c :: pre, d :: m, s, h => by
    simp only [dropPrefix?] at h
    split at h
    · rename_i hc; subst hc; rw [dropPrefix_some pre m s h]; rfl
    · cases h

/-- The claims of a block do not depend on the data of its opening comment
    (sec-blocks-hydration): when the content and the end markers claim from `rest` after the
    comment `m`, they claim the same after any other comment `m'`. -/
theorem claimBlockAs_ok (m : Str) (c : List (Inst V)) (rest : List (DNode (Lis V)))
    (o1 rest' : List (DNode (Lis V))) (log : List HAction)
    (h : claimBlockAs M m c rest = .ok (o1, rest', log)) :
    ∃ kids0 log0, claimList M c rest = .ok (kids0, .comment M.sep :: .comment M.close :: rest', log0) ∧
      o1 = .comment m :: kids0 ++ [.comment M.sep, .comment M.close] ∧
      log = .claim :: log0 ++ [.claim, .claim] := by
  simp only [claimBlockAs] at h
  split at h
  · rename_i kids s0 cl rest'' log0 hcl
    split at h
    · rename_i hsc
      obtain ⟨rfl, rfl⟩ := hsc
      cases h
      exact ⟨kids, log0, hcl, rfl, rfl⟩
    · cases h
  · cases h

/-- `claimNode` of a boundary instance (sec-blocks-hydration): `blockWith` on the marker of its
    branch. -/
theorem claimNode_boundary (f : Option V) (c : List (Inst V)) (ns0 : List (DNode (Lis V))) :
    claimNode M (.boundary f c) ns0 =
      blockWith M (if f.isSome then .boundaryFailed else .boundary) (claimList M c) (freshOf c) ns0 := by
  rw [claimNode]

/-- `blockWith` on the marker of its own branch, when the content and the end markers claim
    (sec-blocks-hydration). -/
theorem blockWith_own (b : Branch) (c : List (Inst V)) (rest rest' : List (DNode (Lis V)))
    (kids0 : List (DNode (Lis V))) (log0 : List HAction)
    (hcl : claimList M c rest = .ok (kids0, .comment M.sep :: .comment M.close :: rest', log0)) :
    blockWith M b (claimList M c) (freshOf c) (.comment (M.opening b) :: rest) =
      .ok (.comment (M.opening b) :: kids0 ++ [.comment M.sep, .comment M.close], rest',
        .claim :: log0 ++ [.claim, .claim]) := by
  simp [blockWith, hcl]

/-- **Hydrating a failed boundary is the client's instantiation and claim of a failed boundary,
    without the content** (svelte-boundary.hydrate.failed, sec-createboundary,
    sec-blocks-hydration; sec-annex-d-ssr-int-failed). When `hydrateBoundary` succeeds on a
    failed marker carrying the text `payload`, with the value `v` that `JSON.parse` reads from it:

    * the instance is the one that the client's `mNode` creates for the boundary when its content
      throws `v`, whatever the content;
    * the queued task is one call of `onerror` with `v` and the reset function, if there is one;
    * the claims are those that `claimNode` (the claim of `hydrate`) makes for that instance on
      the same nodes with the failed marker without the value. -/
theorem hydrateBoundary_failed_as_client (sc : Scope V) (failed : Option Nat) (cs : List RNode)
    (onerror : Bool) (m : Str) (rest : List (DNode (Lis V))) (payload : Str)
    (hm : dropPrefix? (M.opening .boundaryFailed) m = some payload)
    (x : Inst V) (o rest' : List (DNode (Lis V))) (log : List HAction) (ts : List (BTask V))
    (h : hydrateBoundary tx P S M g n p sc failed cs onerror (.comment m :: rest) = .ok (x, (o, rest', log), ts)) :
    ∃ v c, tx.parse payload = some v ∧ x = .boundary (some v) c ∧
      ts = (if onerror then [.onerror v S.srv.reset] else []) ∧
      (∀ cs0 : List RNode,
        (do let s ← fragScope S.srv sc cs0; mList P S.srv g (mount P S.srv g n) p 0 s cs0) = .error (.js v) →
        mNode P S.srv g (mount P S.srv g n) p sc (.boundary failed cs0) = .ok x) ∧
      claimNode M x (.comment (M.opening .boundaryFailed) :: rest) = .ok (eraseTx M o, rest', log) := by
  simp only [hydrateBoundary, hm] at h
  split at h
  · rename_i sid v hv
    split at h
    · rename_i d hd
      split at h
      · rename_i c hc
        split at h
        · rename_i o' hcl
          cases h
          refine ⟨v, c, hv, rfl, rfl, ?_, ?_⟩
          · intro cs0 h0
            obtain ⟨s, hs, hc'⟩ := E.bind_ok hc
            unfold mNode
            rw [h0]
            simp only [hd, bind_ok_eq hs, hc']
            rfl
          · obtain ⟨kids0, log0, hcl0, rfl, rfl⟩ := claimBlockAs_ok M m c rest o rest' log hcl
            have hpre : (M.opening .boundaryFailed).isPrefixOf m = true := by
              rw [dropPrefix_some _ _ _ hm]; exact isPrefixOf_self_append _ _
            rw [claimNode_boundary]
            simp only [Option.isSome_some, ite_true]
            rw [blockWith_own M .boundaryFailed c rest rest' kids0 log0 hcl0]
            simp [eraseTx, hpre]
        · cases h
      · cases h
      · cases h
    · cases h
  · cases h

/-- **Hydrating a boundary that the server rendered without failing is the client's instantiation
    and claim** (svelte-boundary.server.content, sec-createboundary, sec-blocks-hydration;
    sec-annex-d-ssr-int-failed): when `hydrateBoundary` succeeds on the marker of the content,
    there is no task, the instance is the one that `mNode` creates for the boundary, and the
    claims are those of `claimNode` on that instance. The marker of the content must not start
    with the marker of the failed branch. -/
theorem hydrateBoundary_content_as_client (sc : Scope V) (failed : Option Nat) (cs : List RNode)
    (onerror : Bool) (rest : List (DNode (Lis V)))
    (hnp : dropPrefix? (M.opening .boundaryFailed) (M.opening .boundary) = none)
    (x : Inst V) (o : HOut (Lis V)) (ts : List (BTask V))
    (h : hydrateBoundary tx P S M g n p sc failed cs onerror (.comment (M.opening .boundary) :: rest) =
      .ok (x, o, ts)) :
    ts = [] ∧ mNode P S.srv g (mount P S.srv g n) p sc (.boundary failed cs) = .ok x ∧
      claimNode M x (.comment (M.opening .boundary) :: rest) = .ok o := by
  simp only [hydrateBoundary, hnp, ite_true] at h
  split at h
  · rename_i c hc
    split at h
    · rename_i o' hcl
      obtain ⟨o1, rest', log⟩ := o'
      cases h
      refine ⟨rfl, ?_, ?_⟩
      · unfold mNode; rw [hc]; rfl
      · obtain ⟨kids0, log0, hcl0, rfl, rfl⟩ := claimBlockAs_ok M _ c rest o1 rest' log hcl
        rw [claimNode_boundary]
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        exact blockWith_own M .boundary c rest rest' kids0 log0 hcl0
    · cases h
  · cases h
  · cases h

/-- **The converse** (svelte-boundary.server.content, sec-blocks-hydration;
    sec-annex-d-ssr-int-failed): when the client's content instantiates and `claimNode` claims
    the server's nodes after the marker of the content, `hydrateBoundary` succeeds with that
    instance and those claims, and no task. -/
theorem hydrateBoundary_of_client (sc : Scope V) (failed : Option Nat) (cs : List RNode)
    (onerror : Bool) (rest : List (DNode (Lis V)))
    (hnp : dropPrefix? (M.opening .boundaryFailed) (M.opening .boundary) = none) (c : List (Inst V))
    (hc : (do let s ← fragScope S.srv sc cs; mList P S.srv g (mount P S.srv g n) p 0 s cs) = .ok c)
    (o : HOut (Lis V))
    (hcl : claimNode M (.boundary none c) (.comment (M.opening .boundary) :: rest) = .ok o) :
    hydrateBoundary tx P S M g n p sc failed cs onerror (.comment (M.opening .boundary) :: rest) =
      .ok (.boundary none c, o, []) := by
  rw [claimNode_boundary] at hcl
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, blockWith, ite_true] at hcl
  simp only [hydrateBoundary, hnp, ite_true, hc, claimBlockAs]
  split at hcl
  · rename_i kids s0 cl rest' log hr
    split at hcl
    · cases hcl; simp [*]
    · cases hcl
  · cases hcl
  · cases hcl

end client

/-! ## Server output to hydration, end to end -/

/-- `ARel AnyAttrs` is transitive (sec-annex-d-ssr-int-failed). -/
theorem arel_trans_any {L : Type} : ∀ {a b c : List (DNode L)},
    ARel AnyAttrs a b → ARel AnyAttrs b c → ARel AnyAttrs a c
  | _, _, _, .nil, h => h
  | _, _, _, .text h1, .text h2 => .text (arel_trans_any h1 h2)
  | _, _, _, .comment h1, .comment h2 => .comment (arel_trans_any h1 h2)
  | _, _, _, .raw h1, .raw h2 => .raw (arel_trans_any h1 h2)
  | _, _, _, .elem _ c1 h1, .elem _ c2 h2 => .elem trivial (arel_trans_any c1 c2) (arel_trans_any h1 h2)

section e2e
variable (tx : Tx V) (htx : tx.Lawful) (P : Prog) (S : SCtx V) (M : Markers) (hM : M.OK)
include htx hM

/-- **Hydrating the server output of a failed boundary** (svelte-boundary.server.failed,
    svelte-boundary.hydrate.failed, svelte-boundary.hydrate.failed-onerror,
    sec-svelte-boundary-hydration; sec-annex-d-ssr-int-failed). On the server, the content of a
    boundary with a `failed` snippet throws, `transformError` returns `e'` and the server writes
    the marker with the JSON text `t` of `e'`, then the `failed` snippet rendered with `e'` and the
    function that does nothing. On the client, with any content `cs'`, the hydration of the
    target that holds that marker, the server's nodes `A` (any attributes) and the end markers:

    * reads `JSON.parse(t)`, the value `JSON.parse(JSON.stringify(e'))` of the specification;
    * shows the `failed` snippet instantiated with that value and the reset function;
    * claims every server node, with attribute repairs only, and leaves the client's DOM of the
      snippet;
    * queues one call of `onerror` with the value and the reset function when there is one.

    The hypothesis `hsame` says that the `failed` snippet renders the same with the client's
    arguments as with the server's (for example, it does not render its second argument, and the
    value survives the JSON round trip). -/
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
    claimList_all M hM ci A (.comment M.sep :: .comment M.close :: rest) hA' he' hts rfl
  refine ⟨out, log, ?_, h2, h3⟩
  have hm : (do let s ← snippetScope S.srv sc d [val, S.srv.reset]; mount P S.srv g n (1 :: p) s d.body) =
      (.ok ci : R V (List (Inst V))) := by
    rw [bind_ok_eq hs']; exact hci
  simp only [hydrateBoundary, dropPrefix_append, htx.parse_esc e' t ht, hv, hd, hm, claimBlockAs, h1]
  simp

end e2e

/-! ## Parsing the escaped value -/

/-- The state of the tokenizer of the parsing model inside a comment whose data so far is `acc`
    followed by `k` dashes not yet known to be data (sec-annex-d-ssr-parse): the comment state,
    the comment end dash state, the comment end state. -/
def cSt (acc : Str) : Nat → St
  | 0 => .comment acc
  | 1 => .commentEndDash acc
  | _ => .commentEnd acc

/-- Comment data without `>` and U+0000 is read up to `-->` as it is, dashes included
    (sec-annex-d-ssr-parse; the comment states of the HTML tokenizer). -/
theorem steps_cSt : ∀ (d acc : Str) (k : Nat), k ≤ 2 → '>' ∉ d → '\x00' ∉ d →
    steps (cSt acc k) (d ++ ['-', '-', '>']) = (.data, [.comment (acc ++ List.replicate k '-' ++ d)])
  | [], acc, 0, _, _, _ => by
    simp [cSt, steps_cons, steps_nil, step, stepComment, stepCommentEndDash, stepCommentEnd]
  | [], acc, 1, _, _, _ => by
    simp [cSt, steps_cons, steps_nil, step, stepCommentEndDash, stepCommentEnd]
  | [], acc, 2, _, _, _ => by
    simp [cSt, steps_cons, steps_nil, step, stepCommentEnd]
  | _, _, k + 3, hk, _, _ => by omega
  | c :: d, acc, k, hk, h1, h2 => by
    have h1' : '>' ∉ d := fun h => h1 (List.mem_cons_of_mem _ h)
    have h2' : '\x00' ∉ d := fun h => h2 (List.mem_cons_of_mem _ h)
    have hc1 : c ≠ '>' := fun e => h1 (e ▸ List.mem_cons_self)
    have hc2 : c ≠ '\x00' := fun e => h2 (e ▸ List.mem_cons_self)
    rw [List.cons_append]
    by_cases hc : c = '-'
    · subst hc
      match k, hk with
      | 0, _ =>
        have s1 : step (cSt acc 0) '-' = (cSt acc 1, []) := by simp [cSt, step, stepComment]
        rw [steps_cons_of s1 (steps_cSt d acc 1 (by omega) h1' h2')]
        simp
      | 1, _ =>
        have s1 : step (cSt acc 1) '-' = (cSt acc 2, []) := by simp [cSt, step, stepCommentEndDash]
        rw [steps_cons_of s1 (steps_cSt d acc 2 (by omega) h1' h2')]
        simp
      | 2, _ =>
        have s1 : step (cSt acc 2) '-' = (cSt (acc ++ ['-']) 2, []) := by simp [cSt, step, stepCommentEnd]
        rw [steps_cons_of s1 (steps_cSt d (acc ++ ['-']) 2 (by omega) h1' h2')]
        simp
    · match k, hk with
      | 0, _ =>
        have s1 : step (cSt acc 0) c = (cSt (acc ++ [c]) 0, []) := by
          simp [cSt, step, stepComment, hc, hc2]
        rw [steps_cons_of s1 (steps_cSt d (acc ++ [c]) 0 (by omega) h1' h2')]
        simp
      | 1, _ =>
        have s1 : step (cSt acc 1) c = (cSt (acc ++ ['-'] ++ [c]) 0, []) := by
          simp [cSt, step, stepCommentEndDash, stepComment, hc, hc2]
        rw [steps_cons_of s1 (steps_cSt d _ 0 (by omega) h1' h2')]
        simp
      | 2, _ =>
        have s1 : step (cSt acc 2) c = (cSt (acc ++ ['-', '-'] ++ [c]) 0, []) := by
          simp [cSt, step, stepCommentEnd, stepComment, hc, hc1, hc2]
        rw [steps_cons_of s1 (steps_cSt d _ 0 (by omega) h1' h2')]
        simp

/-- **A comment with any data without `>` and U+0000 is read as one comment token**
    (sec-annex-d-ssr-parse, svelte-boundary.server.failed-serialization): unlike `steps_comment`,
    the data may contain `-`, `--` and `<`. -/
theorem steps_comment_any (d : Str) (h1 : '>' ∉ d) (h2 : '\x00' ∉ d) :
    steps .data (['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']) = (.data, [.comment d]) := by
  have s0 : steps .data ['<', '!', '-', '-'] = (.commentStart [], []) := rfl
  rw [List.append_assoc]
  refine steps_append_of s0 ?_
  match d, h1, h2 with
  | [], _, _ => rfl
  | c :: d', h1, h2 =>
    have h1' : '>' ∉ d' := fun h => h1 (List.mem_cons_of_mem _ h)
    have h2' : '\x00' ∉ d' := fun h => h2 (List.mem_cons_of_mem _ h)
    have hc1 : c ≠ '>' := fun e => h1 (e ▸ List.mem_cons_self)
    have hc2 : c ≠ '\x00' := fun e => h2 (e ▸ List.mem_cons_self)
    rw [List.cons_append]
    by_cases hc : c = '-'
    · subst hc
      have s1 : step (.commentStart []) '-' = (.commentStartDash [], []) := by
        simp [step, stepCommentStart]
      match d', h1', h2' with
      | [], _, _ => rfl
      | c2 :: d'', h1', h2' =>
        have h1'' : '>' ∉ d'' := fun h => h1' (List.mem_cons_of_mem _ h)
        have h2'' : '\x00' ∉ d'' := fun h => h2' (List.mem_cons_of_mem _ h)
        have hc1' : c2 ≠ '>' := fun e => h1' (e ▸ List.mem_cons_self)
        have hc2' : c2 ≠ '\x00' := fun e => h2' (e ▸ List.mem_cons_self)
        rw [List.cons_append]
        by_cases hc' : c2 = '-'
        · subst hc'
          have s2 : step (.commentStartDash []) '-' = (cSt [] 2, []) := by
            simp [cSt, step, stepCommentStartDash]
          rw [steps_cons_of s1 (steps_cons_of s2 (steps_cSt d'' [] 2 (by omega) h1'' h2''))]
          simp
        · have s2 : step (.commentStartDash []) c2 = (cSt ['-', c2] 0, []) := by
            simp [cSt, step, stepCommentStartDash, stepComment, hc', hc1', hc2']
          rw [steps_cons_of s1 (steps_cons_of s2 (steps_cSt d'' ['-', c2] 0 (by omega) h1'' h2''))]
          simp
    · have s1 : step (.commentStart []) c = (cSt [c] 0, []) := by
        simp [cSt, step, stepCommentStart, stepComment, hc, hc1, hc2]
      rw [steps_cons_of s1 (steps_cSt d' [c] 0 (by omega) h1' h2')]
      simp

/-- **Round trip of a comment followed by serializable nodes** (sec-annex-d-ssr-parse,
    svelte-boundary.server.failed-serialization): parsing the serialization of a comment whose
    data contains no `>`, U+0000 or U+000D, followed by nodes of `wfList`, yields that comment
    and those nodes. The data may contain `-` and `<`, which `wfList` excludes. -/
theorem parse_comment_cons {L : Type} (d : Str) (h1 : '>' ∉ d) (h2 : '\x00' ∉ d) (h3 : '\r' ∉ d)
    (X : List (DNode L)) (hX : wfList .html X = true) :
    parseHtml (serList (DNode.comment d :: X)) = DNode.comment d :: X := by
  have hcr : '\r' ∉ serList (DNode.comment d :: X) := by
    have := cr_not_mem_serList .html X hX
    simp only [serList, serNode, List.mem_append, not_or]
    refine ⟨⟨⟨by decide, h3⟩, by decide⟩, this⟩
  unfold parseHtml run
  rw [normNL_id _ hcr]
  have hs : steps .data (serList (DNode.comment d :: X)) = (.data, Token.comment d :: toksList X) := by
    simp only [serList, serNode]
    exact steps_append_of (steps_comment_any d h1 h2) (steps_list .html X hX)
  rw [hs]
  simp only [eof, List.append_nil]
  rw [show (Token.comment d :: toksList X) = [Token.comment d] ++ toksList X from rfl, feed_append]
  rw [show feed (⟨[⟨.html, [], [], []⟩], false⟩ : BSt L) [Token.comment d] =
      ⟨[⟨.html, [], [], [DNode.comment d]⟩], false⟩ from rfl]
  rw [feed_list X .html [] [] [DNode.comment d] [] hX (fun _ => rfl)]
  simp [closeAll]

section e2eParse
variable (tx : Tx V) (htx : tx.Lawful) (P : Prog) (S : SCtx V) (M : Markers) (hM : M.OK)
include htx hM

/-- The data of the opening marker of a failed boundary contains no `>`, U+0000 or U+000D
    (svelte-boundary.server.failed-serialization; sec-annex-d-ssr-int-failed). -/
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

/-- **From the HTML text of a failed boundary to its hydration** (svelte-boundary.server.failed,
    svelte-boundary.server.failed-serialization, svelte-boundary.hydrate.failed,
    svelte-boundary.hydrate.failed-onerror, sec-svelte-boundary-hydration;
    sec-annex-d-ssr-int-failed). Under the hypotheses of `ssr_hydrate_failed`, when the server
    output of the `failed` snippet, the end markers and the nodes `post` that follow are
    serializable (`wfList`), parsing the HTML text of the server output of the boundary
    followed by `post`:

    * yields the failed marker with the escaped JSON text as one comment, then the snippet's
      nodes, the end markers and `post`: the value ends no comment early and injects no node;
    * and hydrating that parsed target reads the value `JSON.parse(JSON.stringify(e'))`, claims
      every node of the snippet with attribute repairs only, leaves `post` unclaimed, and queues
      `onerror` once with the value. -/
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

end e2eParse

end SvelteSSR
