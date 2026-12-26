/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-08: server rendering of blocks with a log.

  `SvelteSSR.sNode` gives the server output of a node, but not what was evaluated for it, and it has
  no calls on the values of the program. `lNode` is the same function in a monad that also keeps a
  log (`Ev`), which survives an exception:

  * `eval e`: the evaluation of the expression `e` of a node starts (the test of an if block, the
    collection of an each block, the expression of an await block, an expression tag, the value of an
    HTML tag, the tag of `svelte:element`, an argument of a render tag);
  * `attrs as`: the attributes `as` of a start tag are evaluated;
  * `awaited v`: the expression of an await block has the value `v`;
  * `callThen v a b`: the method `then` of `v` is called with the arguments `a` and `b`.

  The call of `then` runs the method (`TCtx.thenBody`), a list of steps that call an argument or
  throw, so it can fail, as for a thenable that calls its first argument, which is `null`
  (await.server.rejection).

  Not logged: the initializers of const tags, default values in patterns and the props of
  components. See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Theorems

namespace SvelteSSR.Pkg09ControlFlow08

open SvelteCore SvelteRender SvelteSSR

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The log -/

/-- An argument of the call of `then` (await.server.rejection): `null`, or a function that does
    nothing. -/
inductive Arg where
  | null
  | noop
deriving Repr, BEq, DecidableEq, Inhabited

/-- What server rendering does, in order (if.test-order, await.server.rejection); see the file
    header. -/
inductive Ev (V : Type) where
  | eval (e : Js)
  | attrs (as : List RAttr)
  | awaited (v : V)
  | callThen (v : V) (first second : Arg)

/-- A computation with a log and an exception: the log so far is kept when it throws. -/
def W (V α : Type) : Type := List (Ev V) × R V α

/-- `x` and then `f` with its value; when `x` throws, `f` does not run. -/
def W.andThen {α β : Type} (x : W V α) (f : α → W V β) : W V β :=
  match x.2 with
  | .ok a => (x.1 ++ (f a).1, (f a).2)
  | .error e => (x.1, .error e)

instance : Monad (W V) where
  pure a := ([], .ok a)
  bind := W.andThen

/-- A computation that logs nothing. -/
def W.lift {α : Type} (x : R V α) : W V α := ([], x)

/-- Log an event. -/
def W.tell (e : Ev V) : W V Unit := ([e], .ok ())

/-- The result of `x`, also when it is an exception, as a value (a boundary, sec-createboundary). -/
def W.attempt {α : Type} (x : W V α) : W V (R V α) := (x.1, .ok x.2)

/-- `f` for each element, in order. -/
def mapW {α β : Type} (f : α → W V β) : List α → W V (List β)
  | [] => pure []
  | a :: as => do
    let b ← f a
    let bs ← mapW f as
    pure (b :: bs)

/-! ## The call of `then` -/

/-- A step of the method `then` of a thenable, while it is called (await.server.rejection): it calls
    its first or its second argument, or throws. Other steps are not observable here. -/
inductive ThenStep (V : Type) where
  | callFirst
  | callSecond
  | throws (e : V)

/-- The operations of server rendering (`SCtx`), with the method `then` of each thenable and the
    TypeError of a call of `null` (await.server.rejection). -/
structure TCtx (V : Type) extends SCtx V where
  thenBody : V → List (ThenStep V)
  typeError : V

/-- Call an argument of `then`: `null` is not callable (ECMA-262 Call), the function that does
    nothing returns (await.server.rejection). -/
def callArg (T : TCtx V) : Arg → R V Unit
  | .null => .error (.js T.typeError)
  | .noop => .ok ()

/-- Run the steps of a method `then` that was called with `a` and `b` (await.server.rejection). -/
def runThen (T : TCtx V) (a b : Arg) : List (ThenStep V) → R V Unit
  | [] => .ok ()
  | .callFirst :: r => do callArg T a; runThen T a b r
  | .callSecond :: r => do callArg T b; runThen T a b r
  | .throws e :: _ => .error (.js e)

/-- Invoke(`v`, "then", « a, b ») (await.server.rejection). -/
def invokeThen (T : TCtx V) (v : V) (a b : Arg) : W V Unit :=
  ([.callThen v a b], runThen T a b (T.thenBody v))

/-! ## Server rendering with the log -/

/-- Evaluate an expression of a node, with its event (sec-algorithm-runtime-semantics). -/
def evalW (T : TCtx V) (sc : Scope V) (e : Js) : W V V := ([.eval e], T.srv.eval sc e)

/-- `textRun` with the events of its expressions (sec-evaluatetextrun). -/
def textW (T : TCtx V) (sc : Scope V) : List TPart → W V String
  | [] => pure ""
  | .text s :: ps => do
    let rest ← textW T sc ps
    pure (s ++ rest)
  | .expr e :: ps => do
    let v ← evalW T sc e
    let s ← W.lift (T.srv.text v)
    let rest ← textW T sc ps
    pure (s ++ rest)

/-- A pattern of a then clause bound to the value (await.value-pattern); no binding without one. -/
def thenBinds (T : TCtx V) (sc : Scope V) (tp : Option Js) (v : V) : R V (List (String × V)) :=
  match tp with
  | none => .ok []
  | some p => T.srv.bind sc p v

section server
variable (P : Prog) (T : TCtx V) (M : Markers) {L : Type}
  (call : Scope V → List RNode → W V (List (DNode L)))

mutual
/-- The server output of the nodes of a fragment, with the log (`SvelteSSR.sList`,
    sec-ssr-construct-output). -/
def lList (sc : Scope V) : List RNode → W V (List (DNode L))
  | [] => pure []
  | n :: ns => do
    let a ← lNode sc n
    let b ← lList sc ns
    pure (a ++ b)

/-- The server output of one node, with the log (`SvelteSSR.sNode`; if.server, each.server,
    each.server.key, key.server.no-evaluation, await.server.pending, await.server.value,
    await.server.rejection). -/
def lNode (sc : Scope V) : RNode → W V (List (DNode L))
  | .text parts => do
    let s ← textW T sc parts
    pure (if s = "" then [] else [.text s.toList])
  | .html e => do
    let v ← evalW T sc e
    let s ← W.lift (T.srv.text v)
    pure (blk1 M .html (if s = "" then [] else [.raw s.toList]))
  | .element ns tag as cs => do
    W.tell (.attrs as)
    let d ← W.lift (srvData T.toSCtx ns tag false sc as)
    let s ← W.lift (fragScope T.srv sc cs)
    let kids ← lList s cs
    pure [.element ns tag.toList (dAttrs d) [] kids]
  | .dynamic ns te as cs => do
    let v ← evalW T sc te
    if T.srv.truthy v then
      match T.srv.string? v with
      | some t => do
        W.tell (.attrs as)
        let d ← W.lift (srvData T.toSCtx (creationNs ns t) (normTag (creationNs ns t) t) true sc as)
        let s ← W.lift (fragScope T.srv sc cs)
        let kids ← lList s cs
        pure (blk1 M .dynSome
          [.element (creationNs ns t) (normTag (creationNs ns t) t).toList (dAttrs d) [] kids])
      | none => W.lift (throw (.model "svelte:element: the tag is not a String"))
    else pure (blk1 M .dynNone [])
  | .ifb t c a => do
    -- if.server: the tests in order (if.test-order), the fragment of the first that is truthy
    let v ← evalW T sc t
    if T.srv.truthy v then do
      let s ← W.lift (fragScope T.srv sc c)
      let k ← lList s c
      pure (blk1 M .ifT k)
    else do
      let s ← W.lift (fragScope T.srv sc a)
      let k ← lList s a
      pure (blk1 M .ifF k)
  | .each coll ctx idx _ body fb => do
    -- each.server, each.server.key: the key is not evaluated
    let v ← evalW T sc coll
    let xs ← W.lift (T.srv.list v)
    let scs ← W.lift ((indexed xs 0).mapM (fun (x, i) => itemScope T.srv sc ctx idx x i))
    if xs.isEmpty then do
      let s ← W.lift (fragScope T.srv sc fb)
      let f ← lList s fb
      pure (blk1 M .eachElse f)
    else do
      let parts ← mapW (fun s0 => do
        let s ← W.lift (fragScope T.srv s0 body)
        lList s body) scs
      pure (rootOut M .each (itemsOut M parts))
  | .key _ body => do
    -- key.server, key.server.no-evaluation: the key is not evaluated
    let s ← W.lift (fragScope T.srv sc body)
    let c ← lList s body
    pure (blk1 M .key c)
  | .await e pend tp tb _ _ _ => do
    let v ← evalW T sc e
    W.tell (.awaited v)
    if T.isThenable v then do
      -- await.server.rejection, await.server.pending
      invokeThen T v .null .noop
      let s ← W.lift (fragScope T.srv sc pend)
      let c ← lList s pend
      pure (blk1 M .await0 c)
    else do
      -- await.server.value
      let bs ← W.lift (thenBinds T sc tp v)
      let s ← W.lift (fragScope T.srv (valBinds bs ++ sc) tb)
      let c ← lList s tb
      pure (blk1 M .await1 c)
  | .snippet _ _ => pure []
  | .constTag _ _ => pure []
  | .render f args opt =>
    match sc.lookup f with
    | some (.snip sid clo) => do
      let vs ← mapW (evalW T sc) args
      match P.snip sid with
      | some d => do
        let s ← W.lift (snippetScope T.srv clo d vs)
        let c ← call s d.body
        pure (blk1 M .call c)
      | none => W.lift (throw (.model "unknown snippet"))
    | some (.val v) =>
      if opt && T.srv.nullish v then pure [] else W.lift (throw (.model "render tag: not a snippet"))
    | none => if opt then pure [] else W.lift (throw (.model "render tag: unknown snippet"))
  | .comp name props snips => do
    let vals ← W.lift (props.mapM (fun (n, a) => do
      let v ← attrValue T.srv sc a
      pure (n, v)))
    match P.comp name with
    | some d => do
      let s ← W.lift (propScope T.srv sc d vals snips)
      let c ← call s d.body
      pure (blk1 M .comp c)
    | none => W.lift (throw (.model "unknown component"))
  | .boundary failed cs => do
    let r ← W.attempt (do
      let s ← W.lift (fragScope T.srv sc cs)
      lList s cs)
    match r with
    | .ok f => pure (blk1 M .boundary f)
    | .error (.js e) =>
      match failed, T.transformError with
      | some sid, some tf => match P.snip sid with
        | some d => do
          let e' ← W.lift (tf e)
          let s ← W.lift (snippetScope T.srv sc d [e', T.noop])
          let c ← call s d.body
          pure (blk1 M .boundaryFailed c)
        | none => W.lift (throw (.model "unknown snippet"))
      | _, _ => W.lift (throw (.js e))
    | .error err => W.lift (throw err)
end

/-- A fragment of a block in the scope `sc` of the block: its declarations, then its nodes
    (sec-instantiatefragment). -/
def lFrag (sc : Scope V) (ns : List RNode) : W V (List (DNode L)) := do
  let s ← W.lift (fragScope T.srv sc ns)
  lList P T M call s ns

end server

/-- The server output of a fragment, with the log (`SvelteSSR.sRender`, sec-renderinstance). -/
def lRender (P : Prog) (T : TCtx V) (M : Markers) {L : Type} :
    Nat → Scope V → List RNode → W V (List (DNode L))
  | 0, _, _ => W.lift (throw (.model "recursion bound exhausted"))
  | n + 1, sc, ns => lFrag P T M (lRender P T M n) sc ns

/-- The `body` and `head` of the server output, with the log (`SvelteSSR.ssr`,
    sec-rendercomponent). -/
def lSsr (P : Prog) (T : TCtx V) (M : Markers) (fuel : Nat) (sc : Scope V) (ns : List RNode) :
    W V (Str × Str) := do
  let out ← lRender (L := Unit) P T M fuel sc ns
  pure (serList (rootOut M .root (dStripL out)), serList (dHeadL M out))

/-! ## Laws of the monad -/

section laws
variable {α β : Type}

@[simp] theorem pure_eq (a : α) : (pure a : W V α) = ([], .ok a) := rfl

theorem bind_eq (x : W V α) (f : α → W V β) : (x >>= f) = W.andThen x f := rfl

theorem bind_snd (x : W V α) (f : α → W V β) : (x >>= f).2 = (x.2 >>= fun a => (f a).2) := by
  rw [bind_eq]
  unfold W.andThen
  cases x.2 <;> rfl

theorem bind_of_ok {x : W V α} {l : List (Ev V)} {a : α} (h : x = (l, .ok a)) (f : α → W V β) :
    (x >>= f) = (l ++ (f a).1, (f a).2) := by
  subst h; rfl

theorem bind_of_error {x : W V α} {l : List (Ev V)} {e : Err V} (h : x = (l, .error e))
    (f : α → W V β) : (x >>= f) = (l, .error e) := by
  subst h; rfl

theorem tell_bind (e : Ev V) (f : Unit → W V β) :
    (W.tell e >>= f) = (e :: (f ()).1, (f ()).2) := rfl

theorem lift_bind (x : R V α) (f : α → W V β) :
    (W.lift x >>= f) = match x with
      | .ok a => f a
      | .error e => ([], .error e) := by
  cases x with
  | ok a => rfl
  | error e => rfl

end laws

/-! ## Without the log, this is server rendering -/

theorem mapW_snd {α β : Type} (f : α → W V β) (g : α → R V β) (h : ∀ a, (f a).2 = g a) :
    ∀ (l : List α), (mapW f l).2 = mapR g l
  | [] => rfl
  | a :: as => by
    simp only [mapW, mapR, bind_snd, h, mapW_snd f g h as]
    rfl

theorem mapR_mapM {α β : Type} (g : α → R V β) : ∀ (l : List α), mapR g l = l.mapM g
  | [] => by simp [mapR]
  | a :: as => by simp [mapR, mapR_mapM g as]

theorem textW_snd (T : TCtx V) (sc : Scope V) :
    ∀ (ps : List TPart), (textW T sc ps).2 = textRun T.srv sc ps
  | [] => rfl
  | .text s :: ps => by
    simp only [textW, textRun, bind_snd, textW_snd T sc ps]
    rfl
  | .expr e :: ps => by
    simp only [textW, textRun, bind_snd, textW_snd T sc ps]
    rfl

/-- Every call `then(null, noop)` of a thenable returns: no thenable of the program calls its first
    argument, or throws, while it is called (await.server.rejection). `SvelteSSR.sNode` assumes it. -/
def Quiet (T : TCtx V) : Prop :=
  ∀ v, T.isThenable v = true → runThen T .null .noop (T.thenBody v) = .ok ()

section erase
variable (P : Prog) (T : TCtx V) (hT : Quiet T) (M : Markers) {L : Type}
  (call : Scope V → List RNode → W V (List (DNode L)))
  (call' : Scope V → List RNode → R V (List (DNode L)))
  (hc : ∀ s ns, (call s ns).2 = call' s ns)
include hT hc

mutual
theorem lList_snd : ∀ (ns : List RNode) (sc : Scope V),
    (lList P T M call sc ns).2 = sList P T.toSCtx M call' sc ns
  | [], _ => rfl
  | n :: ns, sc => by
    simp only [lList, sList, bind_snd, lNode_snd n sc, lList_snd ns sc]
    rfl

theorem lNode_snd : ∀ (n : RNode) (sc : Scope V),
    (lNode P T M call sc n).2 = sNode P T.toSCtx M call' sc n
  | .text parts, sc => by
    simp only [lNode, sNode, bind_snd, textW_snd]
    rfl
  | .html e, sc => by
    simp only [lNode, sNode, bind_snd]
    rfl
  | .element ns tag as cs, sc => by
    simp only [lNode, sNode, bind_snd, lList_snd cs]
    rfl
  | .dynamic ns te as cs, sc => by
    simp only [lNode, sNode, bind_snd]
    refine bind_congr fun v => ?_
    split
    · cases T.srv.string? v with
      | some t =>
        simp only [bind_snd, lList_snd cs]
        rfl
      | none => rfl
    · rfl
  | .ifb t c a, sc => by
    simp only [lNode, sNode, bind_snd]
    refine bind_congr fun v => ?_
    split
    · simp only [bind_snd, lList_snd c]
      rfl
    · simp only [bind_snd, lList_snd a]
      rfl
  | .each coll ctx idx key body fb, sc => by
    simp only [lNode, sNode, bind_snd]
    refine bind_congr fun v => bind_congr fun xs => bind_congr fun scs => ?_
    split
    · simp only [bind_snd, lList_snd fb]
      rfl
    · simp only [bind_snd]
      rw [mapW_snd _ (fun s0 => do
        let s ← fragScope T.srv s0 body
        sList P T.toSCtx M call' s body) (fun s0 => by
          simp only [bind_snd, lList_snd body]; rfl)]
      rfl
  | .key e body, sc => by
    simp only [lNode, sNode, bind_snd, lList_snd body]
    rfl
  | .await e pend tp tb cp cb hasCatch, sc => by
    simp only [lNode, sNode, bind_snd]
    refine bind_congr fun v => ?_
    show (if T.isThenable v = true then _ else _ : W V _).2 =
      ((if T.isThenable v = true then pure .pending else pure (.value v) : R V (AwaitState V)) >>= _)
    cases hv : T.isThenable v
    · simp only [Bool.false_eq_true, ite_false, bind_snd, lList_snd tb]
      cases tp <;> rfl
    · have h : (invokeThen T v .null .noop).2 = .ok () := hT v hv
      simp only [ite_true, bind_snd, lList_snd pend, h]
      rfl
  | .snippet _ _, sc => rfl
  | .constTag _ _, sc => rfl
  | .render f args opt, sc => by
    simp only [lNode, sNode]
    cases sc.lookup f with
    | none => cases opt <;> rfl
    | some b =>
      cases b with
      | val v => simp only; split <;> rfl
      | snip sid clo =>
        simp only [bind_snd]
        rw [mapW_snd _ (T.srv.eval sc) (fun a => rfl), mapR_mapM]
        refine bind_congr fun vs => ?_
        cases P.snip sid with
        | none => rfl
        | some d =>
          simp only [bind_snd, hc]
          rfl
  | .comp name props snips, sc => by
    simp only [lNode, sNode, bind_snd]
    refine bind_congr fun vals => ?_
    cases P.comp name with
    | none => rfl
    | some d =>
      simp only [bind_snd, hc]
      rfl
  | .boundary failed cs, sc => by
    simp only [lNode, sNode, bind_snd, W.attempt, lList_snd cs]
    show (match (fragScope T.srv sc cs >>= fun s => sList P T.toSCtx M call' s cs) with
      | .ok f => _
      | .error (.js e) => _
      | .error err => _ : W V _).2 = _
    rcases hr : (fragScope T.srv sc cs >>= fun s => sList P T.toSCtx M call' s cs) with e | f
    · cases e with
      | js e =>
        cases failed with
        | none => rfl
        | some sid =>
          cases T.transformError with
          | none => rfl
          | some tf =>
            simp only
            cases P.snip sid with
            | none => rfl
            | some d =>
              simp only [bind_snd, hc]
              rfl
      | model m => rfl
    · rfl
end

end erase

/-- **The log changes nothing**: for thenables whose `then` returns, the output of `lRender` is that
    of `SvelteSSR.sRender`, so every theorem about the server output (`ssr_render`: it is the DOM of
    the client) holds for it (if.server, await.server.pending, await.server.value). -/
theorem lRender_snd (P : Prog) (T : TCtx V) (hT : Quiet T) (M : Markers) {L : Type} :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode),
      (lRender (L := L) P T M n sc ns).2 = sRender P T.toSCtx M n sc ns
  | 0, _, _ => rfl
  | n + 1, sc, ns => by
    simp only [lRender, lFrag, sRender, bind_snd,
      lList_snd P T hT M _ _ (lRender_snd P T hT M n) ns]
    rfl

/-- The same for the HTML of `render` (sec-rendercomponent). -/
theorem lSsr_snd (P : Prog) (T : TCtx V) (hT : Quiet T) (M : Markers) (n : Nat) (sc : Scope V)
    (ns : List RNode) : (lSsr P T M n sc ns).2 = ssr P T.toSCtx M n sc ns := by
  simp only [lSsr, ssr, ssrTree, bind_snd, lRender_snd P T hT M n sc ns]
  cases sRender (L := Unit) P T.toSCtx M n sc ns <;> rfl

end SvelteSSR.Pkg09ControlFlow08
