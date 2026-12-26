/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-08: the server requirements of the blocks of
  chapter 09, on `lRender` (`Pkg09ControlFlow08.lean`).

  * Keys (each.server.key, key.server.no-evaluation): `server_ignores_keys`. Two programs that are
    the same without their key expressions (`noKeysL`, `noKeysP`) have the same log and the same
    result, for all operations on values, also when a key throws or is a duplicate.
  * If blocks (if.server): `if_server_selected`, `if_server_else`, `if_server_throws` on a chain of
    any length (`chainOf`).
  * Await blocks: `await_server_pending`, `await_server_unsettled` (await.server.pending),
    `await_server_value` (await.server.value); `then_called_once`, `await_server_then_throws`,
    `await_server_calls_first`, `no_unhandled_rejection` (await.server.rejection).
-/
import SvelteSSR.Pkg09ControlFlow08

namespace SvelteSSR.Pkg09ControlFlow08

open SvelteCore SvelteRender SvelteSSR

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Keys -/

/-- The expression that stands for the key of every key block. -/
def noKey : Js := { kind := .expression, span := default, text := "" }

mutual
/-- A node without the key expressions of its each and key blocks, at any depth. -/
def noKeys : RNode → RNode
  | .element ns tag as cs => .element ns tag as (noKeysL cs)
  | .dynamic ns te as cs => .dynamic ns te as (noKeysL cs)
  | .ifb t c a => .ifb t (noKeysL c) (noKeysL a)
  | .each coll ctx idx _ body fb => .each coll ctx idx none (noKeysL body) (noKeysL fb)
  | .key _ body => .key noKey (noKeysL body)
  | .await e p tp tb cp cb h => .await e (noKeysL p) tp (noKeysL tb) cp (noKeysL cb) h
  | .boundary f cs => .boundary f (noKeysL cs)
  | .text ps => .text ps
  | .html e => .html e
  | .snippet n s => .snippet n s
  | .constTag p i => .constTag p i
  | .render f as o => .render f as o
  | .comp n ps ss => .comp n ps ss

/-- `noKeys` of each node of a fragment. -/
def noKeysL : List RNode → List RNode
  | [] => []
  | n :: ns => noKeys n :: noKeysL ns
end

/-- A program without the key expressions of its snippets and components. -/
def noKeysP (P : Prog) : Prog :=
  { snippets := P.snippets.map fun s => (s.1, { s.2 with body := noKeysL s.2.body })
    comps := P.comps.map fun c => (c.1, { c.2 with body := noKeysL c.2.body }) }

theorem lookup_map {α β : Type} [BEq α] (f : β → β) (k : α) :
    ∀ (l : List (α × β)), (l.map fun x => (x.1, f x.2)).lookup k = (l.lookup k).map f
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup]
    split
    · rfl
    · exact lookup_map f k l

theorem noKeysP_snip (P : Prog) (sid : Nat) :
    (noKeysP P).snip sid = (P.snip sid).map fun d => { d with body := noKeysL d.body } :=
  lookup_map (fun d : SnipDef => { d with body := noKeysL d.body }) sid P.snippets

theorem noKeysP_comp (P : Prog) (name : String) :
    (noKeysP P).comp name = (P.comp name).map fun d => { d with body := noKeysL d.body } :=
  lookup_map (fun d : CompDef => { d with body := noKeysL d.body }) name P.comps

theorem constBinds_noKeys (C : RCtx V) : ∀ (ns : List RNode) (sc : Scope V),
    constBinds C sc (noKeysL ns) = constBinds C sc ns
  | [], _ => rfl
  | n :: ns, sc => by
    cases n <;> simp only [noKeysL, noKeys, constBinds, constBinds_noKeys C ns]

theorem snippetBinds_noKeys (sc : Scope V) : ∀ (ns : List RNode),
    snippetBinds sc (noKeysL ns) = snippetBinds sc ns
  | [] => rfl
  | n :: ns => by
    cases n <;> simp only [noKeysL, noKeys, snippetBinds, snippetBinds_noKeys sc ns]

theorem fragScope_noKeys (C : RCtx V) (sc : Scope V) (ns : List RNode) :
    fragScope C sc (noKeysL ns) = fragScope C sc ns := by
  simp only [fragScope, constBinds_noKeys, snippetBinds_noKeys]

theorem mapW_congr {α β : Type} {f g : α → W V β} (h : ∀ a, f a = g a) (l : List α) :
    mapW f l = mapW g l := by
  rw [funext h]

section keys
variable (P : Prog) (T : TCtx V) (M : Markers) {L : Type}
  (call call' : Scope V → List RNode → W V (List (DNode L)))
  (hc : ∀ s ns, call' s (noKeysL ns) = call s ns)
include hc

mutual
theorem lList_noKeys : ∀ (ns : List RNode) (sc : Scope V),
    lList (noKeysP P) T M call' sc (noKeysL ns) = lList P T M call sc ns
  | [], _ => rfl
  | n :: ns, sc => by
    simp only [noKeysL, lList, lNode_noKeys n sc, lList_noKeys ns sc]

theorem lNode_noKeys : ∀ (n : RNode) (sc : Scope V),
    lNode (noKeysP P) T M call' sc (noKeys n) = lNode P T M call sc n
  | .text parts, sc => rfl
  | .html e, sc => rfl
  | .element ns tag as cs, sc => by
    simp only [noKeys, lNode, fragScope_noKeys, lList_noKeys cs]
  | .dynamic ns te as cs, sc => by
    simp only [noKeys, lNode, fragScope_noKeys, lList_noKeys cs]
  | .ifb t c a, sc => by
    simp only [noKeys, lNode, fragScope_noKeys, lList_noKeys c, lList_noKeys a]
  | .each coll ctx idx key body fb, sc => by
    simp only [noKeys, lNode, fragScope_noKeys, lList_noKeys body, lList_noKeys fb]
  | .key e body, sc => by
    simp only [noKeys, lNode, fragScope_noKeys, lList_noKeys body]
  | .await e pend tp tb cp cb hasCatch, sc => by
    simp only [noKeys, lNode, fragScope_noKeys, lList_noKeys pend, lList_noKeys tb]
  | .snippet _ _, sc => rfl
  | .constTag _ _, sc => rfl
  | .render f args opt, sc => by
    simp only [noKeys, lNode, noKeysP_snip]
    cases sc.lookup f with
    | none => rfl
    | some b =>
      cases b with
      | val v => rfl
      | snip sid clo =>
        dsimp only
        cases P.snip sid with
        | none => rfl
        | some d => simp only [Option.map_some, hc]; rfl
  | .comp name props snips, sc => by
    simp only [noKeys, lNode, noKeysP_comp]
    cases P.comp name with
    | none => rfl
    | some d => simp only [Option.map_some, hc]; rfl
  | .boundary failed cs, sc => by
    simp only [noKeys, lNode, fragScope_noKeys, lList_noKeys cs, noKeysP_snip]
    refine congrArg _ (funext fun r => ?_)
    rcases r with (e | m) | f
    · cases failed with
      | none => rfl
      | some sid =>
        cases T.transformError with
        | none => rfl
        | some tf =>
          dsimp only
          cases P.snip sid with
          | none => rfl
          | some d => simp only [Option.map_some, hc]; rfl
    · rfl
    · rfl
end

end keys

theorem lRender_noKeys (P : Prog) (T : TCtx V) (M : Markers) {L : Type} :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode),
      lRender (L := L) (noKeysP P) T M n sc (noKeysL ns) = lRender P T M n sc ns
  | 0, _, _ => rfl
  | n + 1, sc, ns => by
    simp only [lRender, lFrag, fragScope_noKeys,
      lList_noKeys P T M _ _ (lRender_noKeys P T M n) ns]

/-- **Server rendering does not evaluate a key** (each.server.key, key.server.no-evaluation): when two
    fragments, with their programs, are the same but for the expressions of their key blocks and the
    keys of their each blocks (each at its own place, at any depth, with or without a key), server
    rendering does the same (the log: every evaluation and every call) and has the same result, HTML
    or exception. The operations `T` are arbitrary, so this includes keys that throw, that have an
    effect, and that are duplicates. -/
theorem server_ignores_keys (P P' : Prog) (T : TCtx V) (M : Markers) {L : Type} (n : Nat)
    (sc : Scope V) (ns ns' : List RNode) (hP : noKeysP P = noKeysP P') (hn : noKeysL ns = noKeysL ns') :
    lRender (L := L) P T M n sc ns = lRender P' T M n sc ns' := by
  rw [← lRender_noKeys P, ← lRender_noKeys P', hP, hn]

/-- The same for the model without the log and for the HTML of `render` (`SvelteSSR.ssr`,
    each.server.key, key.server.no-evaluation). -/
theorem ssr_ignores_keys (P P' : Prog) (S : SCtx V) (M : Markers) (n : Nat) (sc : Scope V)
    (ns ns' : List RNode) (hP : noKeysP P = noKeysP P') (hn : noKeysL ns = noKeysL ns') :
    ssr P S M n sc ns = ssr P' S M n sc ns' := by
  let T : TCtx V := { toSCtx := S, thenBody := fun _ => [], typeError := S.noop }
  have hT : Quiet T := fun _ _ => rfl
  rw [← lSsr_snd P T hT, ← lSsr_snd P' T hT]
  simp only [lSsr, server_ignores_keys P P' T M n sc ns ns' hP hn]

/-! ## Fragments and blocks -/

section blocks
variable (P : Prog) (T : TCtx V) (M : Markers) {L : Type}
  (call : Scope V → List RNode → W V (List (DNode L)))

/-- The output of a computation without hydration markers (ssr.output.markers), with its log. -/
def bare (x : W V (List (DNode L))) : W V (List (DNode L)) := (x.1, x.2.map stripList)

theorem stripList_blk1 (b : Branch) (c : List (DNode L)) : stripList (blk1 M b c) = stripList c := by
  simp [blk1, stripList_append, stripList, stripNode]

/-- A computation, then its content in a block. -/
theorem wrap_eq (x : W V (List (DNode L))) (b : Branch) :
    bare (x >>= fun k => pure (blk1 M b k)) = bare x := by
  obtain ⟨l, r⟩ := x
  cases r with
  | error e => rfl
  | ok k =>
    show (l ++ [], Except.ok (stripList (blk1 M b k))) = _
    rw [stripList_blk1, List.append_nil]
    rfl

/-- Events before a computation. -/
def before (l : List (Ev V)) (x : W V (List (DNode L))) : W V (List (DNode L)) := (l ++ x.1, x.2)

theorem bare_before (l : List (Ev V)) (x : W V (List (DNode L))) :
    bare (before l x) = before l (bare x) := rfl

theorem before_nil (x : W V (List (DNode L))) : before [] x = x := rfl

theorem before_before (l l' : List (Ev V)) (x : W V (List (DNode L))) :
    before l (before l' x) = before (l ++ l') x :=
  Prod.ext (List.append_assoc ..).symm rfl

/-- The content of a block that shows the fragment `ns` in the scope `sc`. -/
theorem frag_block (b : Branch) (sc : Scope V) (ns : List RNode) :
    (do let s ← W.lift (fragScope T.srv sc ns)
        let k ← lList P T M call s ns
        pure (blk1 M b k) : W V (List (DNode L))) =
      (lFrag P T M call sc ns >>= fun k => pure (blk1 M b k)) := by
  simp only [lFrag, lift_bind]
  cases fragScope T.srv sc ns <;> rfl

theorem lFrag_nil (sc : Scope V) : lFrag P T M call sc [] = ([], .ok []) := rfl

/-! ## If blocks -/

/-- An if block with the tests and fragments `bs`, in order, and the else fragment `els` (empty when
    there is none), as the core language writes an `{:else if}` chain (sec-if-block-syntax). -/
def chainOf : List (Js × List RNode) → List RNode → List RNode
  | [], els => els
  | (t, c) :: bs, els => [.ifb t c (chainOf bs els)]

theorem frag_single (n : RNode) (h : ∀ a b, n ≠ .constTag a b) (h' : ∀ a b, n ≠ .snippet a b)
    (sc : Scope V) : fragScope T.srv sc [n] = .ok sc := by
  cases n
  case constTag a b => exact absurd rfl (h a b)
  case snippet a b => exact absurd rfl (h' a b)
  all_goals rfl

theorem lFrag_single (n : RNode) (h : ∀ a b, n ≠ .constTag a b) (h' : ∀ a b, n ≠ .snippet a b)
    (sc : Scope V) : lFrag P T M call sc [n] = lNode P T M call sc n := by
  simp only [lFrag, frag_single T n h h', lift_bind, lList]
  rcases hx : lNode P T M call sc n with ⟨l, e | k⟩
  · rw [bind_of_error rfl]
  · rw [bind_of_ok rfl]
    show (l ++ ([] ++ []), Except.ok (k ++ [])) = _
    rw [List.append_nil, List.append_nil, List.append_nil]

theorem ifb_true (t : Js) (c a : List RNode) (sc : Scope V) (v : V) (hv : T.srv.eval sc t = .ok v)
    (ht : T.srv.truthy v = true) :
    bare (lNode P T M call sc (.ifb t c a)) = before [.eval t] (bare (lFrag P T M call sc c)) := by
  have : lNode P T M call sc (.ifb t c a) =
      before [.eval t] (lFrag P T M call sc c >>= fun k => pure (blk1 M .ifT k)) := by
    rw [lNode, evalW, hv, bind_of_ok rfl]
    simp only [ht, ite_true, frag_block]
    rfl
  rw [this, bare_before, wrap_eq]

theorem ifb_false (t : Js) (c a : List RNode) (sc : Scope V) (v : V) (hv : T.srv.eval sc t = .ok v)
    (ht : T.srv.truthy v = false) :
    bare (lNode P T M call sc (.ifb t c a)) = before [.eval t] (bare (lFrag P T M call sc a)) := by
  have : lNode P T M call sc (.ifb t c a) =
      before [.eval t] (lFrag P T M call sc a >>= fun k => pure (blk1 M .ifF k)) := by
    rw [lNode, evalW, hv, bind_of_ok rfl]
    simp only [ht, Bool.false_eq_true, ite_false, frag_block]
    rfl
  rw [this, bare_before, wrap_eq]

/-- The tests of the branches `bs` give falsy values in the scope `sc` (if.select). -/
def Falsy (sc : Scope V) (bs : List (Js × List RNode)) : Prop :=
  ∀ b ∈ bs, ∃ v, T.srv.eval sc b.1 = .ok v ∧ T.srv.truthy v = false

/-- The evaluations of the tests of `bs`, in order (if.test-order). -/
def testsOf (bs : List (Js × List RNode)) : List (Ev V) := bs.map fun b => .eval b.1

/-- After falsy tests, the rest of the chain is rendered. -/
theorem chain_skip (sc : Scope V) (els : List RNode) (post : List (Js × List RNode)) :
    ∀ (pre : List (Js × List RNode)), Falsy T sc pre →
      bare (lFrag P T M call sc (chainOf (pre ++ post) els)) =
        before (testsOf pre) (bare (lFrag P T M call sc (chainOf post els)))
  | [], _ => rfl
  | (t, c) :: pre, h => by
    obtain ⟨v, hv, ht⟩ := h (t, c) (List.mem_cons_self ..)
    have ih := chain_skip sc els post pre fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.cons_append, chainOf, lFrag_single P T M call _ (by simp) (by simp),
      ifb_false P T M call _ _ _ sc v hv ht, ih, before_before]
    rfl

/-- **Server rendering of an if block, a selected branch** (if.server, with if.select and
    if.test-order): when the tests before `t` are falsy and `t` is truthy, server rendering evaluates
    the tests up to `t` once each, in source order, and no other test; then it renders the fragment
    of `t`, and nothing else. Without hydration markers, the output of the block is that of the
    fragment, and an exception of the fragment is that of the block. -/
theorem if_server_selected (sc : Scope V) (pre post : List (Js × List RNode)) (t : Js)
    (c els : List RNode) (v : V) (hpre : Falsy T sc pre) (hv : T.srv.eval sc t = .ok v)
    (ht : T.srv.truthy v = true) :
    bare (lFrag P T M call sc (chainOf (pre ++ (t, c) :: post) els)) =
      before (testsOf pre ++ [.eval t]) (bare (lFrag P T M call sc c)) := by
  rw [chain_skip P T M call sc els _ pre hpre, chainOf, lFrag_single P T M call _ (by simp) (by simp),
    ifb_true P T M call _ _ _ sc v hv ht, before_before]

/-- **Server rendering of an if block, no truthy test** (if.server, with if.select and
    if.test-order): every test is evaluated once, in source order, then the else fragment is
    rendered (nothing when there is none, `lFrag_nil`). -/
theorem if_server_else (sc : Scope V) (bs : List (Js × List RNode)) (els : List RNode)
    (h : Falsy T sc bs) :
    bare (lFrag P T M call sc (chainOf bs els)) =
      before (testsOf bs) (bare (lFrag P T M call sc els)) := by
  have := chain_skip P T M call sc els [] bs h
  rwa [List.append_nil] at this

/-- **Server rendering of an if block, a test that throws** (if.server, with if.test-order): the
    exception of the test is that of the block; no later test is evaluated and no fragment is
    rendered. -/
theorem if_server_throws (sc : Scope V) (pre post : List (Js × List RNode)) (t : Js)
    (c els : List RNode) (x : Err V) (hpre : Falsy T sc pre) (hv : T.srv.eval sc t = .error x) :
    bare (lFrag P T M call sc (chainOf (pre ++ (t, c) :: post) els)) =
      (testsOf pre ++ [.eval t], .error x) := by
  rw [chain_skip P T M call sc els _ pre hpre, chainOf, lFrag_single P T M call _ (by simp) (by simp)]
  have : lNode P T M call sc (.ifb t c (chainOf post els)) = ([.eval t], .error x) := by
    rw [lNode, evalW, hv, bind_of_error rfl]
  rw [this]
  rfl

/-! ## Await blocks -/

/-- **Server rendering of an await block with a thenable** (await.server.pending,
    await.server.rejection): the expression is evaluated, `then` is called once, with `null` and the
    function that does nothing, and then the pending fragment is rendered, in the scope of the block.
    Without markers, the output is that of the pending fragment (nothing when there is none,
    `lFrag_nil`); the then and catch clauses do not occur in it. -/
theorem await_server_pending (sc : Scope V) (e : Js) (pend : List RNode) (tp : Option Js)
    (tb : List RNode) (cp : Option Js) (cb : List RNode) (hc : Bool) (v : V)
    (hv : T.srv.eval sc e = .ok v) (ht : T.isThenable v = true)
    (hr : runThen T .null .noop (T.thenBody v) = .ok ()) :
    bare (lNode P T M call sc (.await e pend tp tb cp cb hc)) =
      before [.eval e, .awaited v, .callThen v .null .noop] (bare (lFrag P T M call sc pend)) := by
  have : lNode P T M call sc (.await e pend tp tb cp cb hc) =
      before [.eval e, .awaited v, .callThen v .null .noop]
        (lFrag P T M call sc pend >>= fun k => pure (blk1 M .await0 k)) := by
    rw [lNode, evalW, hv, bind_of_ok rfl]
    simp only [ht, ite_true, tell_bind, invokeThen, hr, frag_block]
    rw [bind_of_ok rfl]
    rfl
  rw [this, bare_before, wrap_eq]

/-- **The call of `then` throws** (await.server.rejection, the `?`): the exception is that of the
    block, and the pending fragment is not rendered. -/
theorem await_server_then_throws (sc : Scope V) (e : Js) (pend : List RNode) (tp : Option Js)
    (tb : List RNode) (cp : Option Js) (cb : List RNode) (hc : Bool) (v : V) (x : Err V)
    (hv : T.srv.eval sc e = .ok v) (ht : T.isThenable v = true)
    (hr : runThen T .null .noop (T.thenBody v) = .error x) :
    lNode P T M call sc (.await e pend tp tb cp cb hc) =
      ([.eval e, .awaited v, .callThen v .null .noop], .error x) := by
  rw [lNode, evalW, hv, bind_of_ok rfl]
  simp only [ht, ite_true, tell_bind, invokeThen, hr]
  rw [bind_of_error rfl]
  rfl

/-- **A thenable that calls its first argument** (await.server.rejection): when the method calls its
    first argument, after any calls of the second, server rendering of the block throws a
    TypeError. -/
theorem await_server_calls_first (sc : Scope V) (e : Js) (pend : List RNode) (tp : Option Js)
    (tb : List RNode) (cp : Option Js) (cb : List RNode) (hc : Bool) (v : V) (k : Nat)
    (rest : List (ThenStep V)) (hv : T.srv.eval sc e = .ok v) (ht : T.isThenable v = true)
    (hb : T.thenBody v = List.replicate k .callSecond ++ .callFirst :: rest) :
    (lNode P T M call sc (.await e pend tp tb cp cb hc)).2 = .error (.js T.typeError) := by
  have hr : ∀ k, runThen T .null .noop (List.replicate k .callSecond ++ .callFirst :: rest) =
      .error (.js T.typeError) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  rw [await_server_then_throws P T M call sc e pend tp tb cp cb hc v _ hv ht (hb ▸ hr k)]

/-- **Server rendering of an await block with another value** (await.server.value): when the value
    of the expression is not a thenable, the expression is evaluated, and the then clause is rendered
    in the scope of the block with the pattern of the clause bound to the value; no `then` is called.
    Without markers, the output is that of the then clause (nothing when there is none,
    `lFrag_nil`). The pending fragment and the catch clause do not occur in it. -/
theorem await_server_value (sc : Scope V) (e : Js) (pend : List RNode) (tp : Option Js)
    (tb : List RNode) (cp : Option Js) (cb : List RNode) (hc : Bool) (v : V)
    (bs : List (String × V)) (hv : T.srv.eval sc e = .ok v) (ht : T.isThenable v = false)
    (hb : thenBinds T sc tp v = .ok bs) :
    bare (lNode P T M call sc (.await e pend tp tb cp cb hc)) =
      before [.eval e, .awaited v] (bare (lFrag P T M call (valBinds bs ++ sc) tb)) := by
  have : lNode P T M call sc (.await e pend tp tb cp cb hc) =
      before [.eval e, .awaited v]
        (lFrag P T M call (valBinds bs ++ sc) tb >>= fun k => pure (blk1 M .await1 k)) := by
    rw [lNode, evalW, hv, bind_of_ok rfl]
    simp only [ht, Bool.false_eq_true, ite_false, tell_bind, hb, lift_bind]
    have h := frag_block P T M call .await1 (valBinds bs ++ sc) tb
    simp only [lift_bind] at h
    rw [h]
    rfl
  rw [this, bare_before, wrap_eq]

end blocks

/-- Two sets of operations that server rendering cannot tell apart. -/
structure Agree (T T' : TCtx V) : Prop where
  srv : T'.srv = T.srv
  data : ∀ ns tag spread (sc : Scope V) as,
    srvData T'.toSCtx ns tag spread sc as = srvData T.toSCtx ns tag spread sc as
  isThenable : T'.isThenable = T.isThenable
  thenBody : T'.thenBody = T.thenBody
  run : ∀ a b steps, runThen T' a b steps = runThen T a b steps
  transformError : T'.transformError = T.transformError
  noop : T'.noop = T.noop

section state
variable (T T' : TCtx V) (h : Agree T T')
include h

theorem evalW_agree (sc : Scope V) (e : Js) : evalW T' sc e = evalW T sc e := by
  unfold evalW
  rw [h.srv]

theorem textW_agree (sc : Scope V) : ∀ (ps : List TPart), textW T' sc ps = textW T sc ps
  | [] => rfl
  | .text s :: ps => by simp only [textW, textW_agree sc ps]
  | .expr e :: ps => by simp only [textW, textW_agree sc ps, evalW_agree T T' h, h.srv]

variable (P : Prog) (M : Markers) {L : Type}
  (call call' : Scope V → List RNode → W V (List (DNode L)))
  (hc : ∀ s ns, call' s ns = call s ns)
include hc

mutual
theorem lList_agree : ∀ (ns : List RNode) (sc : Scope V),
    lList P T' M call' sc ns = lList P T M call sc ns
  | [], _ => rfl
  | n :: ns, sc => by simp only [lList, lNode_agree n sc, lList_agree ns sc]

theorem lNode_agree : ∀ (n : RNode) (sc : Scope V),
    lNode P T' M call' sc n = lNode P T M call sc n
  | .text parts, sc => by simp only [lNode, textW_agree T T' h]
  | .html e, sc => by simp only [lNode, evalW_agree T T' h, h.srv]
  | .element ns tag as cs, sc => by simp only [lNode, h.srv, h.data, lList_agree cs]
  | .dynamic ns te as cs, sc => by
    simp only [lNode, evalW_agree T T' h, h.srv, h.data, lList_agree cs]
  | .ifb t c a, sc => by
    simp only [lNode, evalW_agree T T' h, h.srv, lList_agree c, lList_agree a]
  | .each coll ctx idx key body fb, sc => by
    simp only [lNode, evalW_agree T T' h, h.srv, lList_agree body, lList_agree fb]
  | .key e body, sc => by simp only [lNode, h.srv, lList_agree body]
  | .await e pend tp tb cp cb hasCatch, sc => by
    simp only [lNode, evalW_agree T T' h, h.srv, h.isThenable, invokeThen, h.thenBody, h.run, thenBinds,
      lList_agree pend, lList_agree tb]
  | .snippet _ _, sc => rfl
  | .constTag _ _, sc => rfl
  | .render f args opt, sc => by
    have he : evalW T' sc = evalW T sc := funext (evalW_agree T T' h sc)
    simp only [lNode, he, h.srv, hc]
  | .comp name props snips, sc => by simp only [lNode, h.srv, hc]
  | .boundary failed cs, sc => by
    simp only [lNode, h.srv, h.transformError, h.noop, hc, lList_agree cs]
end

end state

theorem lRender_agree (P : Prog) (T T' : TCtx V) (h : Agree T T') (M : Markers) {L : Type} :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode),
      lRender (L := L) P T' M n sc ns = lRender P T M n sc ns
  | 0, _, _ => rfl
  | n + 1, sc, ns => by
    simp only [lRender, lFrag, h.srv, lList_agree T T' h P M _ _ (lRender_agree P T T' h M n)]

theorem runThen_state (T : TCtx V) (state : V → R V (AwaitState V)) (a b : Arg) :
    ∀ (steps : List (ThenStep V)),
      runThen { T with awaitState := state } a b steps = runThen T a b steps
  | [] => rfl
  | .callFirst :: r => by simp only [runThen, runThen_state T state a b r]; rfl
  | .callSecond :: r => by simp only [runThen, runThen_state T state a b r]; rfl
  | .throws _ :: _ => rfl

/-- **A settled thenable is rendered as an unsettled one** (await.server.pending): server rendering
    has the same log and the same result whatever the state of every thenable is (`awaitState`:
    unsettled, fulfilled, rejected), in the whole template, its snippets and components. -/
theorem await_server_unsettled (P : Prog) (T : TCtx V) (M : Markers) {L : Type} (n : Nat)
    (sc : Scope V) (ns : List RNode) (state : V → R V (AwaitState V)) :
    lRender (L := L) P { T with awaitState := state } M n sc ns = lRender P T M n sc ns :=
  lRender_agree P T { T with awaitState := state }
    { srv := rfl, data := fun _ _ _ _ _ => rfl, isThenable := rfl, thenBody := rfl
      run := runThen_state T state, transformError := rfl, noop := rfl } M n sc ns

/-! ## The calls of `then` of a whole render -/

/-- The calls of `then` in a log, in order, with their arguments (await.server.rejection). -/
def callsOf (l : List (Ev V)) : List (V × Arg × Arg) :=
  l.filterMap fun
    | .callThen v a b => some (v, a, b)
    | _ => none

/-- The thenables that await blocks rendered, in order (await.server.pending). -/
def thenablesOf (T : TCtx V) (l : List (Ev V)) : List V :=
  l.filterMap fun
    | .awaited v => if T.isThenable v then some v else none
    | _ => none

/-- Each thenable of an await block has one call of `then`, with `null` and the function that does
    nothing, and there are no other calls (await.server.rejection). -/
def Paired (T : TCtx V) (l : List (Ev V)) : Prop :=
  callsOf l = (thenablesOf T l).map fun v => (v, .null, .noop)

section paired
variable (T : TCtx V)

theorem Paired.nil : Paired T [] := rfl

theorem Paired.append {l l' : List (Ev V)} (h : Paired T l) (h' : Paired T l') :
    Paired T (l ++ l') := by
  simp only [Paired, callsOf, thenablesOf, List.filterMap_append, List.map_append] at *
  rw [h, h']

theorem Paired.bind {α β : Type} {x : W V α} {f : α → W V β} (h : Paired T x.1)
    (h' : ∀ a, Paired T (f a).1) : Paired T (x >>= f).1 := by
  rw [bind_eq]
  unfold W.andThen
  split
  · exact h.append T (h' _)
  · exact h

theorem Paired.lift {α : Type} (x : R V α) : Paired T (W.lift x).1 := rfl

theorem Paired.eval (sc : Scope V) (e : Js) : Paired T (evalW T sc e).1 := rfl

theorem Paired.mapW {α β : Type} (f : α → W V β) (h : ∀ a, Paired T (f a).1) :
    ∀ (l : List α), Paired T (Pkg09ControlFlow08.mapW f l).1
  | [] => rfl
  | a :: as => (h a).bind T fun _ => (Paired.mapW f h as).bind T fun _ => rfl

theorem Paired.text (sc : Scope V) : ∀ (ps : List TPart), Paired T (textW T sc ps).1
  | [] => rfl
  | .text _ :: ps => (Paired.text sc ps).bind T fun _ => rfl
  | .expr e :: ps => (Paired.eval T sc e).bind T fun _ => (Paired.lift T _).bind T fun _ =>
      (Paired.text sc ps).bind T fun _ => rfl

theorem Paired.thenable (v : V) (h : T.isThenable v = true) {l : List (Ev V)} (hl : Paired T l) :
    Paired T (.awaited v :: .callThen v .null .noop :: l) := by
  simp only [Paired, callsOf, thenablesOf, List.filterMap_cons, h, ite_true, List.map_cons] at *
  rw [hl]

theorem Paired.other (v : V) (h : T.isThenable v = false) {l : List (Ev V)} (hl : Paired T l) :
    Paired T (.awaited v :: l) := by
  simp only [Paired, callsOf, thenablesOf, List.filterMap_cons, h, Bool.false_eq_true,
    ite_false] at *
  exact hl

variable (P : Prog) (M : Markers) {L : Type}
  (call : Scope V → List RNode → W V (List (DNode L)))
  (hc : ∀ s ns, Paired T (call s ns).1)
include hc

mutual
theorem lList_paired : ∀ (ns : List RNode) (sc : Scope V), Paired T (lList P T M call sc ns).1
  | [], _ => rfl
  | n :: ns, sc => by
    rw [lList]
    exact (lNode_paired n sc).bind T fun _ => (lList_paired ns sc).bind T fun _ => rfl

theorem lNode_paired : ∀ (n : RNode) (sc : Scope V), Paired T (lNode P T M call sc n).1
  | .text parts, sc => by
    rw [lNode]
    exact (Paired.text T sc parts).bind T fun _ => rfl
  | .html e, sc => by
    rw [lNode]
    exact (Paired.eval T sc e).bind T fun _ => (Paired.lift T _).bind T fun _ => rfl
  | .element ns tag as cs, sc => by
    rw [lNode]
    exact Paired.bind T (x := W.tell (.attrs as)) rfl fun _ => (Paired.lift T _).bind T fun _ =>
      (Paired.lift T _).bind T fun s => (lList_paired cs s).bind T fun _ => rfl
  | .dynamic ns te as cs, sc => by
    rw [lNode]
    refine (Paired.eval T sc te).bind T fun v => ?_
    split
    · split
      · exact Paired.bind T (x := W.tell (.attrs as)) rfl fun _ => (Paired.lift T _).bind T fun _ =>
          (Paired.lift T _).bind T fun s => (lList_paired cs s).bind T fun _ => rfl
      · rfl
    · rfl
  | .ifb t c a, sc => by
    rw [lNode]
    refine (Paired.eval T sc t).bind T fun v => ?_
    split
    · exact (Paired.lift T _).bind T fun s => (lList_paired c s).bind T fun _ => rfl
    · exact (Paired.lift T _).bind T fun s => (lList_paired a s).bind T fun _ => rfl
  | .each coll ctx idx key body fb, sc => by
    rw [lNode]
    refine (Paired.eval T sc coll).bind T fun v => (Paired.lift T _).bind T fun xs =>
      (Paired.lift T _).bind T fun scs => ?_
    split
    · exact (Paired.lift T _).bind T fun s => (lList_paired fb s).bind T fun _ => rfl
    · exact (Paired.mapW T _ (fun s0 => (Paired.lift T _).bind T fun s => lList_paired body s) scs).bind T
        fun _ => rfl
  | .key e body, sc => by
    rw [lNode]
    exact (Paired.lift T _).bind T fun s => (lList_paired body s).bind T fun _ => rfl
  | .await e pend tp tb cp cb hasCatch, sc => by
    rw [lNode]
    refine (Paired.eval T sc e).bind T fun v => ?_
    rw [tell_bind]
    cases hv : T.isThenable v
    · refine Paired.other T v hv ?_
      simp only [Bool.false_eq_true, ite_false]
      exact (Paired.lift T _).bind T fun _ => (Paired.lift T _).bind T fun s =>
        (lList_paired tb s).bind T fun _ => rfl
    · simp only [ite_true, invokeThen]
      cases runThen T .null .noop (T.thenBody v) with
      | error x => exact Paired.thenable T v hv (Paired.nil T)
      | ok u =>
        rw [bind_of_ok rfl]
        refine Paired.thenable T v hv ?_
        exact (Paired.lift T _).bind T fun s => (lList_paired pend s).bind T fun _ => rfl
  | .snippet _ _, sc => rfl
  | .constTag _ _, sc => rfl
  | .render f args opt, sc => by
    rw [lNode]
    cases sc.lookup f with
    | none => cases opt <;> rfl
    | some b =>
      cases b with
      | val v => simp only; split <;> rfl
      | snip sid clo =>
        refine (Paired.mapW T _ (Paired.eval T sc) args).bind T fun vs => ?_
        cases P.snip sid with
        | none => rfl
        | some d => exact (Paired.lift T _).bind T fun s => (hc s d.body).bind T fun _ => rfl
  | .comp name props snips, sc => by
    rw [lNode]
    refine (Paired.lift T _).bind T fun vals => ?_
    cases P.comp name with
    | none => rfl
    | some d => exact (Paired.lift T _).bind T fun s => (hc s d.body).bind T fun _ => rfl
  | .boundary failed cs, sc => by
    rw [lNode]
    refine Paired.bind T (x := W.attempt _) ?_ fun r => ?_
    · exact (Paired.lift T (fragScope T.srv sc cs)).bind T fun s => lList_paired cs s
    · rcases r with (e | m) | f
      · cases failed with
        | none => rfl
        | some sid =>
          cases T.transformError with
          | none => rfl
          | some tf =>
            cases hs : P.snip sid with
            | none => simp only [hs]; rfl
            | some d =>
              simp only [hs]
              exact (Paired.lift T _).bind T fun _ => (Paired.lift T _).bind T fun s =>
                (hc s d.body).bind T fun _ => rfl
      · rfl
      · rfl
end

end paired

/-- **`then` is called exactly once for each thenable** (await.server.rejection): in the log of any
    server render, also one that throws, the calls of `then` are, in order, one for each thenable
    that an await block rendered, with the arguments `null` and the function that does nothing;
    no other `then` is called. -/
theorem then_called_once (P : Prog) (T : TCtx V) (M : Markers) {L : Type} :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode), Paired T (lRender (L := L) P T M n sc ns).1
  | 0, _, _ => rfl
  | n + 1, sc, ns => by
    rw [lRender, lFrag]
    exact (Paired.lift T _).bind T fun s =>
      lList_paired T P M _ (then_called_once P T M n) ns s

/-! ## Unhandled rejections -/

/-- What becomes of a promise after the render (ECMA-262, Promise objects). -/
inductive Settle (V : Type) where
  | pending
  | fulfilled (v : V)
  | rejected (e : V)

/-- What becomes of the promise that `then(a, b)` returns for a promise that becomes `s` (ECMA-262
    PerformPromiseThen, NewPromiseReactionJob): an argument that is not callable passes the
    settlement on, and the function that does nothing gives a promise fulfilled with undefined. -/
def derived (T : TCtx V) (a b : Arg) : Settle V → Settle V
  | .pending => .pending
  | .fulfilled v => match a with
    | .null => .fulfilled v
    | .noop => .fulfilled T.undefined
  | .rejected e => match b with
    | .null => .rejected e
    | .noop => .fulfilled T.undefined

/-- The rejection of the promise `v` that an await block rendered, which becomes `settle v`, is not
    handled (ECMA-262 HostPromiseRejectionTracker): it is rejected and has no reaction, or a promise
    that a call of its `then` returned, which nothing else uses, is rejected. -/
def Unhandled (T : TCtx V) (settle : V → Settle V) (l : List (Ev V)) (v : V) : Prop :=
  (∃ e, settle v = .rejected e) ∧ (∀ a b, (v, a, b) ∉ callsOf l) ∨
    ∃ a b e, (v, a, b) ∈ callsOf l ∧ derived T a b (settle v) = .rejected e

/-- **A rejection does not become an unhandled rejection** (await.server.rejection): whatever
    becomes of the thenables that the await blocks of a render rendered, none of their rejections is
    unhandled. -/
theorem no_unhandled_rejection (P : Prog) (T : TCtx V) (M : Markers) {L : Type} (n : Nat)
    (sc : Scope V) (ns : List RNode) (settle : V → Settle V) (v : V)
    (hv : v ∈ thenablesOf T (lRender (L := L) P T M n sc ns).1) :
    ¬ Unhandled T settle (lRender (L := L) P T M n sc ns).1 v := by
  have h := then_called_once (L := L) P T M n sc ns
  rintro (⟨-, h1⟩ | ⟨a, b, e, h1, h2⟩)
  · refine h1 .null .noop ?_
    rw [h]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  · rw [h] at h1
    obtain ⟨w, -, hw⟩ := List.mem_map.mp h1
    cases hw
    cases hs : settle v <;> simp [hs, derived] at h2

end SvelteSSR.Pkg09ControlFlow08
