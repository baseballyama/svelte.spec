/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-08: the theorems on if and await blocks for
  the blocks of the source, and the exceptions of the expression and of the pattern of an await block.

  `Pkg09ControlFlow08Blocks.lean` states the server requirements for `chainOf` and for the core node
  `await`, with empty fragments for the clauses that a block does not have. Here:

  * `lower_if`, `lower_await`: lowering (`SvelteRender.Lower.lowerNode`, which the commands `ssr` and
    `ssr-blocks` use) gives these forms: the tests of the branches in source order, each with its own
    fragment, and no nodes for a missing else fragment, pending fragment or then clause;
  * `if_block_server`, `await_block_pending_none`, `await_block_value_none`: the requirements for a
    source block, including "nothing if there is none";
  * `await_server_expr_throws`, `await_server_pattern_throws`: the exceptions before a clause is
    rendered.
-/
import SvelteRender.Lower
import SvelteSSR.Pkg09ControlFlow08Blocks

namespace SvelteSSR.Pkg09ControlFlow08

open SvelteCore SvelteRender SvelteRender.Lower SvelteSSR

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The monad of lowering -/

theorem lm_bind {α β : Type} {m : LM α} {f : α → LM β} {s s' : LState} {b : β}
    (h : (m >>= f) s = .ok (b, s')) : ∃ a t, m s = .ok (a, t) ∧ f a t = .ok (b, s') := by
  change (m s >>= fun p => f p.1 p.2) = _ at h
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem lm_pure {α : Type} {a b : α} {s s' : LState} (h : (pure a : LM α) s = .ok (b, s')) :
    a = b := by cases h; rfl

/-- `out` is what `F` gives for `ns`, in some state of lowering (snippet ids). -/
def From (F : List Node → LM (List RNode)) (ns : List Node) (out : List RNode) : Prop :=
  ∃ s s', F ns s = .ok (out, s')

/-- `bs` are the branches `brs` in the same order: the test of each, and the fragment that `F` gives
    for its body (sec-if-block-syntax). -/
inductive Arms (F : List Node → LM (List RNode)) : List IfBranch → List (Js × List RNode) → Prop where
  | nil : Arms F [] []
  | cons {br brs c bs} : From F br.body c → Arms F brs bs → Arms F (br :: brs) ((br.test, c) :: bs)

theorem arms_foldr (F : List Node → LM (List RNode)) (alt : List RNode) :
    ∀ (brs : List IfBranch) (r : List RNode) (s s' : LState),
      (brs.foldrM (fun (br : IfBranch) (acc : List RNode) => do
        let body ← F br.body
        pure [RNode.ifb br.test body acc]) alt) s = .ok (r, s') →
      ∃ bs, Arms F brs bs ∧ r = chainOf bs alt
  | [], r, s, s', h => ⟨[], .nil, (lm_pure h).symm⟩
  | br :: brs, r, s, s', h => by
    rw [List.foldrM_cons] at h
    obtain ⟨acc, t, h1, h2⟩ := lm_bind h
    obtain ⟨c, u, h3, h4⟩ := lm_bind h2
    obtain ⟨bs, ha, rfl⟩ := arms_foldr F alt brs acc s t h1
    exact ⟨(br.test, c) :: bs, .cons ⟨_, _, h3⟩ ha, (lm_pure h4).symm⟩

section lower
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))

/-- **Lowering of an if block** (if.server, sec-if-block-syntax): it is `chainOf` of its branches in
    source order, with its else fragment, or no nodes when there is none. -/
theorem lower_if (n : Nat) (ns : Ns) (pre : Bool) (b : IfBlock) (r : List RNode) (s s' : LState)
    (h : lowerNode comps rc (n + 1) ns pre (.ifBlock b) s = .ok (r, s')) :
    ∃ bs els, Arms (lowerFrag comps rc n ns pre false) b.branches bs ∧ r = chainOf bs els ∧
      (b.alternate = none → els = []) ∧
      ∀ a, b.alternate = some a → From (lowerFrag comps rc n ns pre false) a els := by
  simp only [lowerNode] at h
  cases hb : b.alternate with
  | none =>
    rw [hb] at h
    obtain ⟨alt, t, h1, h2⟩ := lm_bind h
    cases lm_pure h1
    obtain ⟨bs, ha, hr⟩ := arms_foldr _ _ _ _ _ _ h2
    exact ⟨bs, [], ha, hr, fun _ => rfl, fun a ha => by cases ha⟩
  | some a =>
    rw [hb] at h
    obtain ⟨alt, t, h1, h2⟩ := lm_bind h
    obtain ⟨bs, ha, hr⟩ := arms_foldr _ _ _ _ _ _ h2
    exact ⟨bs, alt, ha, hr, fun h => (by cases h), fun a' h => (by cases h; exact ⟨_, _, h1⟩)⟩

/-- **Lowering of an await block** (await.server.pending, await.server.value): the pending fragment and
    the then clause of the core node are those of the block, and empty when it does not have them. -/
theorem lower_await (n : Nat) (ns : Ns) (pre : Bool) (b : AwaitBlock) (r : List RNode)
    (s s' : LState) (h : lowerNode comps rc (n + 1) ns pre (.awaitBlock b) s = .ok (r, s')) :
    ∃ pend tp tb cp cb hc, r = [.await b.expression pend tp tb cp cb hc] ∧
      (b.pending = none → pend = []) ∧
      (∀ p, b.pending = some p → From (lowerFrag comps rc n ns pre false) p pend) ∧
      (b.thenClause = none → tp = none ∧ tb = []) ∧
      ∀ c, b.thenClause = some c →
        tp = c.pattern ∧ From (lowerFrag comps rc n ns pre false) c.body tb := by
  obtain ⟨e, pd, tc, cc, sp⟩ := b
  simp only [lowerNode] at h
  cases pd <;> cases tc
  all_goals
    obtain ⟨pend, t, h1, h⟩ := lm_bind h
    obtain ⟨x, u, h2, h⟩ := lm_bind h
  case' none.some => obtain ⟨y, w, h3, h⟩ := lm_bind h
  case' some.some => obtain ⟨y, w, h3, h⟩ := lm_bind h
  all_goals
    obtain ⟨cp, cb, hc, hr⟩ : ∃ cp cb hc, r = [.await e pend _ _ cp cb hc] := by
      cases cc with
      | none =>
        obtain ⟨z, _, _, h⟩ := lm_bind h
        exact ⟨_, _, _, (lm_pure h).symm⟩
      | some k =>
        obtain ⟨_, _, _, h⟩ := lm_bind h
        obtain ⟨z, _, _, h⟩ := lm_bind h
        exact ⟨_, _, _, (lm_pure h).symm⟩
  case none.none =>
    cases lm_pure h1
    cases lm_pure h2
    exact ⟨_, _, _, cp, cb, hc, hr, fun _ => rfl, fun _ hp => (by cases hp), fun _ => ⟨rfl, rfl⟩,
      fun _ hp => (by cases hp)⟩
  case none.some =>
    cases lm_pure h1
    cases lm_pure h3
    exact ⟨_, _, _, cp, cb, hc, hr, fun _ => rfl, fun _ hp => (by cases hp), fun hp => (by cases hp),
      fun _ hp => (by cases hp; exact ⟨rfl, _, _, h2⟩)⟩
  case some.none =>
    cases lm_pure h2
    exact ⟨_, _, _, cp, cb, hc, hr, fun hp => (by cases hp), fun _ hp => (by cases hp; exact ⟨_, _, h1⟩),
      fun _ => ⟨rfl, rfl⟩, fun _ hp => (by cases hp)⟩
  case some.some =>
    cases lm_pure h3
    exact ⟨_, _, _, cp, cb, hc, hr, fun hp => (by cases hp), fun _ hp => (by cases hp; exact ⟨_, _, h1⟩),
      fun hp => (by cases hp), fun _ hp => (by cases hp; exact ⟨rfl, _, _, h2⟩)⟩

end lower

section server
variable (P : Prog) (T : TCtx V) (M : Markers) {L : Type}
  (call : Scope V → List RNode → W V (List (DNode L)))

theorem Arms.split {F : List Node → LM (List RNode)} {br : IfBranch} :
    ∀ {pre post : List IfBranch} {bs : List (Js × List RNode)}, Arms F (pre ++ br :: post) bs →
      ∃ bs1 c bs2, bs = bs1 ++ (br.test, c) :: bs2 ∧ Arms F pre bs1 ∧ From F br.body c
  | [], _, _, h => by
    cases h with
    | cons h1 h2 => exact ⟨[], _, _, rfl, .nil, h1⟩
  | _ :: _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨b1, c, b2, rfl, h3, h4⟩ := Arms.split h2
      exact ⟨_ :: b1, c, b2, rfl, .cons h1 h3, h4⟩

theorem Arms.tests {F : List Node → LM (List RNode)} {brs : List IfBranch}
    {bs : List (Js × List RNode)} (h : Arms F brs bs) : bs.map Prod.fst = brs.map IfBranch.test := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Arms.falsy {F : List Node → LM (List RNode)} {brs : List IfBranch}
    {bs : List (Js × List RNode)} (h : Arms F brs bs) (sc : Scope V)
    (hf : ∀ br ∈ brs, ∃ v, T.srv.eval sc br.test = .ok v ∧ T.srv.truthy v = false) :
    Falsy T sc bs := by
  intro b hb
  have : b.1 ∈ brs.map IfBranch.test := h.tests ▸ List.mem_map_of_mem hb
  obtain ⟨br, h1, h2⟩ := List.mem_map.mp this
  exact h2 ▸ hf br h1

theorem Arms.testsOf {F : List Node → LM (List RNode)} {brs : List IfBranch}
    {bs : List (Js × List RNode)} (h : Arms F brs bs) :
    (testsOf bs : List (Ev V)) = brs.map fun br => .eval br.test := by
  have := congrArg (List.map (Ev.eval (V := V))) h.tests
  simpa [Pkg09ControlFlow08.testsOf, Function.comp_def] using this

/-- **Server rendering of an if block of the source** (if.server, with if.select and if.test-order).
    `r` is the lowered block. If the tests before the branch `br` are falsy and that of `br` is truthy,
    exactly the tests up to `br` are evaluated, in source order, and the output is that of the
    fragment of `br`. If every test is falsy, all are evaluated, and the output is that of the else
    fragment, or nothing when the block has none. -/
theorem if_block_server (comps : List String) (rc : Js → Option (String × List Js × Bool)) (n : Nat)
    (ns : Ns) (pr : Bool) (b : IfBlock) (r : List RNode) (s s' : LState)
    (h : lowerNode comps rc (n + 1) ns pr (.ifBlock b) s = .ok (r, s')) (sc : Scope V) :
    (∀ pre br post v, b.branches = pre ++ br :: post →
      (∀ x ∈ pre, ∃ v, T.srv.eval sc x.test = .ok v ∧ T.srv.truthy v = false) →
      T.srv.eval sc br.test = .ok v → T.srv.truthy v = true →
      ∃ c, From (lowerFrag comps rc n ns pr false) br.body c ∧
        bare (lFrag P T M call sc r) =
          before ((pre ++ [br]).map fun x => .eval x.test) (bare (lFrag P T M call sc c))) ∧
    ((∀ x ∈ b.branches, ∃ v, T.srv.eval sc x.test = .ok v ∧ T.srv.truthy v = false) →
      (b.alternate = none →
        bare (lFrag P T M call sc r) = (b.branches.map fun x => .eval x.test, .ok [])) ∧
      ∀ a, b.alternate = some a → ∃ c, From (lowerFrag comps rc n ns pr false) a c ∧
        bare (lFrag P T M call sc r) =
          before (b.branches.map fun x => .eval x.test) (bare (lFrag P T M call sc c))) := by
  obtain ⟨bs, els, ha, rfl, h0, h1⟩ := lower_if comps rc n ns pr b r s s' h
  refine ⟨fun pre br post v hb hf hv ht => ?_, fun hf => ⟨fun hn => ?_, fun a hs => ?_⟩⟩
  · rw [hb] at ha
    obtain ⟨b1, c, b2, rfl, h2, h3⟩ := ha.split
    refine ⟨c, h3, ?_⟩
    rw [if_server_selected P T M call sc b1 b2 br.test c els v (h2.falsy T sc hf) hv ht, h2.testsOf,
      List.map_append]
    rfl
  · rw [if_server_else P T M call sc bs els (ha.falsy T sc hf), ha.testsOf, h0 hn, lFrag_nil]
    exact Prod.ext (List.append_nil _) rfl
  · exact ⟨els, h1 a hs, by
      rw [if_server_else P T M call sc bs els (ha.falsy T sc hf), ha.testsOf]⟩

/-- **An await block of the source without a pending fragment, with a thenable**
    (await.server.pending, "nothing if there is none"): no output, whatever the other clauses. -/
theorem await_block_pending_none (comps : List String) (rc : Js → Option (String × List Js × Bool))
    (n : Nat) (ns : Ns) (pr : Bool) (b : AwaitBlock) (r : List RNode) (s s' : LState)
    (h : lowerNode comps rc (n + 1) ns pr (.awaitBlock b) s = .ok (r, s')) (hp : b.pending = none)
    (sc : Scope V) (v : V) (hv : T.srv.eval sc b.expression = .ok v) (ht : T.isThenable v = true)
    (hr : runThen T .null .noop (T.thenBody v) = .ok ()) :
    bare (lFrag P T M call sc r) =
      ([.eval b.expression, .awaited v, .callThen v .null .noop], .ok []) := by
  obtain ⟨pend, tp, tb, cp, cb, hc, rfl, h0, -⟩ := lower_await comps rc n ns pr b r s s' h
  rw [lFrag_single P T M call _ (by simp) (by simp),
    await_server_pending P T M call sc _ _ _ _ _ _ _ v hv ht hr, h0 hp, lFrag_nil]
  rfl

/-- **An await block of the source without a then clause, with another value** (await.server.value,
    "nothing if there is no then clause"): no output, whatever the other clauses. -/
theorem await_block_value_none (comps : List String) (rc : Js → Option (String × List Js × Bool))
    (n : Nat) (ns : Ns) (pr : Bool) (b : AwaitBlock) (r : List RNode) (s s' : LState)
    (h : lowerNode comps rc (n + 1) ns pr (.awaitBlock b) s = .ok (r, s')) (hp : b.thenClause = none)
    (sc : Scope V) (v : V) (hv : T.srv.eval sc b.expression = .ok v)
    (ht : T.isThenable v = false) :
    bare (lFrag P T M call sc r) = ([.eval b.expression, .awaited v], .ok []) := by
  obtain ⟨pend, tp, tb, cp, cb, hc, rfl, -, -, h0, -⟩ := lower_await comps rc n ns pr b r s s' h
  obtain ⟨rfl, rfl⟩ := h0 hp
  rw [lFrag_single P T M call _ (by simp) (by simp),
    await_server_value P T M call sc _ _ _ _ _ _ _ v [] hv ht rfl, lFrag_nil]
  rfl

/-- The expression of an await block throws (sec-await-block-server): the exception is that of the
    block, no `then` is called and no clause is rendered. -/
theorem await_server_expr_throws (sc : Scope V) (e : Js) (pend : List RNode) (tp : Option Js)
    (tb : List RNode) (cp : Option Js) (cb : List RNode) (hc : Bool) (x : Err V)
    (hv : T.srv.eval sc e = .error x) :
    lNode P T M call sc (.await e pend tp tb cp cb hc) = ([.eval e], .error x) := by
  rw [lNode, evalW, hv, bind_of_error rfl]

/-- The pattern of the then clause cannot bind the value (await.server.value, await.value-pattern; for
    example an object pattern and `null`): the exception is that of the block, and nothing of the
    clause is rendered. -/
theorem await_server_pattern_throws (sc : Scope V) (e : Js) (pend : List RNode) (tp : Option Js)
    (tb : List RNode) (cp : Option Js) (cb : List RNode) (hc : Bool) (v : V) (x : Err V)
    (hv : T.srv.eval sc e = .ok v) (ht : T.isThenable v = false)
    (hb : thenBinds T sc tp v = .error x) :
    lNode P T M call sc (.await e pend tp tb cp cb hc) = ([.eval e, .awaited v], .error x) := by
  rw [lNode, evalW, hv, bind_of_ok rfl]
  simp only [ht, Bool.false_eq_true, tell_bind, hb, lift_bind]
  rfl

end server

end SvelteSSR.Pkg09ControlFlow08
