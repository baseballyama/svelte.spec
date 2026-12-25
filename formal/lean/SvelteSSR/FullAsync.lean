/-
  Annex D.7 (SvelteSSR): asynchronous server rendering (sec-annex-d-ssr-full-async).

  Two views of sec-async-server:

  * **The order of the output.** A template is a list of slots: static content, an `await`
    expression, and a boundary with a `pending` snippet, whose content is not evaluated
    (async.ssr.pending). Asynchronous rendering starts every `await` expression when it reaches
    it (async.ssr.concurrent) and writes each value at its position when it settles, in any
    order. `fillAll_perm` and `asyncRender_resolved` prove that the output does not depend on the
    order in which the expressions settle (async.ssr.order) and is the template with each
    expression replaced by its value (async.ssr.await-render); `syncRender` reads it
    synchronously (async.ssr.sync-invalid, async.ssr.sync-pending).
  * **The core language.** Asynchronous rendering of a fragment of SvelteRender is server
    rendering in the context in which an async expression (one that contains an `await`
    expression, a syntactic property that the oracle gives) evaluates to the value it settles
    with, and throws its rejection reason (`SCtx.awaited`); any other expression is evaluated as
    before, also when its value is a promise (`awaited_not_async`: `{p}` renders the promise
    itself, as text). A synchronous read throws `await_invalid` at an async expression
    (`SCtx.syncRead`). The theorems of server rendering and hydration hold for every context, so
    for this one: hydrating the output of an awaited render adopts every node when the client
    instantiates the fragment in the same awaited context, that is, when its async expressions
    produced the values that the server awaited (`async_ssr_hydrate`, async.hydrate.resolved;
    the client's asynchronous scheduling is not modelled). A rejection inside a boundary with a
    `failed` snippet renders the snippet when `transformError` is given (`async_error_failed`,
    async.ssr.error-failed), and otherwise rejects the render (`async_error_rejects`,
    async.ssr.error-rejects).
-/
import SvelteSSR.FullHydratable

namespace SvelteSSR.Async

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

/-! ## The order of the output -/

/-- Writes the values of settled expressions at their positions of the output buffer, in the order
    in which they settle (async.ssr.order, sec-annex-d-ssr-full-async). -/
def fillAll (buf : List (Option String)) (evs : List (Nat × String)) : List (Option String) :=
  evs.foldl (fun b e => b.set e.1 (some e.2)) buf

/-- **The order of settlement does not matter** (async.ssr.order): writing the values at distinct
    positions in any order gives the same buffer. -/
theorem fillAll_perm {e1 e2 : List (Nat × String)} (hp : e1.Perm e2)
    (hn : (e1.map Prod.fst).Nodup) (buf : List (Option String)) : fillAll buf e1 = fillAll buf e2 := by
  induction hp generalizing buf with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    exact ih hn.2 _
  | swap x y l =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    simp only [fillAll, List.foldl_cons]
    rw [List.set_comm _ _ (fun e => hn.1.1 e)]
  | trans h12 _ ih1 ih2 =>
    rw [ih1 hn, ih2 ((List.Perm.map Prod.fst h12).nodup_iff.mp hn)]

/-- A slot of a template rendered asynchronously (sec-annex-d-ssr-full-async): static content, an
    `await` expression with its identity, or a boundary with a `pending` snippet, of which the
    server writes the snippet and does not evaluate the content (async.ssr.pending). -/
inductive Slot where
  | text (s : String)
  | await (i : Nat)
  | pending (snippet : String)
deriving Repr, DecidableEq

/-- The buffer before any expression settles (sec-annex-d-ssr-full-async). -/
def Slot.init : Slot → Option String
  | .text s => some s
  | .await _ => none
  | .pending f => some f

/-- The content of a slot once the expressions have the values `val` (async.ssr.await-render). -/
def Slot.resolved (val : Nat → String) : Slot → String
  | .text s => s
  | .await i => val i
  | .pending f => f

/-- The `await` expressions of a template, in document order: the expressions that the render
    starts, each when it reaches it (async.ssr.concurrent); those inside a boundary with a
    `pending` snippet are not started (async.ssr.pending). -/
def started : List Slot → List Nat
  | [] => []
  | .await i :: T => i :: started T
  | _ :: T => started T

/-- The settlement events of the expressions of a template, as positions of the buffer and values,
    in document order (sec-annex-d-ssr-full-async). -/
def evsOf (val : Nat → String) : List Slot → List (Nat × String)
  | [] => []
  | s :: T => (match s with
      | .await i => [(0, val i)]
      | _ => []) ++ (evsOf val T).map (fun e => (e.1 + 1, e.2))

theorem fillAll_shift (b : Option String) :
    ∀ (evs : List (Nat × String)) (buf : List (Option String)),
      fillAll (b :: buf) (evs.map (fun e => (e.1 + 1, e.2))) = b :: fillAll buf evs
  | [], _ => rfl
  | e :: evs, buf => by
    simp only [fillAll, List.map_cons, List.foldl_cons, List.set_cons_succ]
    exact fillAll_shift b evs _

theorem evsOf_fill (val : Nat → String) :
    ∀ (T : List Slot), fillAll (T.map Slot.init) (evsOf val T) = T.map (fun s => some (s.resolved val))
  | [] => rfl
  | s :: T => by
    cases s with
    | text x =>
      simp only [evsOf, List.nil_append, List.map_cons]
      rw [fillAll_shift, evsOf_fill val T]; rfl
    | await i =>
      simp only [evsOf, List.map_cons, List.singleton_append, fillAll, List.foldl_cons, Slot.init,
        List.set_cons_zero]
      show fillAll (some (val i) :: T.map Slot.init) ((evsOf val T).map (fun e => (e.1 + 1, e.2))) = _
      rw [fillAll_shift, evsOf_fill val T]; rfl
    | pending f =>
      simp only [evsOf, List.nil_append, List.map_cons]
      rw [fillAll_shift, evsOf_fill val T]; rfl

theorem nodup_map_succ : ∀ (l : List Nat), l.Nodup → (l.map (fun k => k + 1)).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun b hb e => h.1 (by rw [Nat.succ.inj e] at hb; exact hb), nodup_map_succ l h.2⟩

theorem evsOf_nodup (val : Nat → String) :
    ∀ (T : List Slot), ((evsOf val T).map Prod.fst).Nodup
  | [] => List.nodup_nil
  | s :: T => by
    have ih := evsOf_nodup val T
    have hs : (((evsOf val T).map (fun e => (e.1 + 1, e.2))).map Prod.fst).Nodup := by
      rw [List.map_map]
      have : (Prod.fst ∘ fun e : Nat × String => (e.1 + 1, e.2)) = (fun k => k + 1) ∘ Prod.fst := rfl
      rw [this, ← List.map_map]
      exact nodup_map_succ _ ih
    cases s with
    | await i =>
      simp only [evsOf, List.singleton_append, List.map_cons, List.nodup_cons]
      refine ⟨?_, hs⟩
      simp
    | text _ => simpa [evsOf] using hs
    | pending _ => simpa [evsOf] using hs

/-- The outcome of an awaited render of a template (sec-rendercomponent step 6, sec-async-server):
    the events in the order in which the expressions settle; the first rejection rejects the
    render (async.ssr.error-rejects); otherwise each value is written at its position and the
    output is the buffer in document order (async.ssr.order). -/
def asyncRender {E : Type} (T : List Slot) (order : List (Nat × Except E String)) : Except E String :=
  match order.find? (fun e => match e.2 with | .error _ => true | .ok _ => false) with
  | some (_, .error r) => .error r
  | _ => .ok (String.join ((fillAll (T.map Slot.init)
      (order.filterMap (fun e => match e.2 with | .ok s => some (e.1, s) | .error _ => none))).map
        (·.getD "")))

/-- **The awaited output is the template with the values, in any order of settlement**
    (async.ssr.await-render, async.ssr.order, async.ssr.concurrent): when the expressions settle
    with the values `val`, in any order (any permutation of the events of the template), the
    awaited render gives the template with each `await` expression replaced by its value, and the
    `pending` snippets of the boundaries. -/
theorem asyncRender_resolved {E : Type} (T : List Slot) (val : Nat → String)
    (order : List (Nat × String)) (hp : order.Perm (evsOf val T)) :
    asyncRender (E := E) T (order.map (fun e => (e.1, .ok e.2))) =
      .ok (String.join (T.map (Slot.resolved val))) := by
  have hf : (order.map (fun e => ((e.1, .ok e.2) : Nat × Except E String))).find?
      (fun e => match e.2 with | .error _ => true | .ok _ => false) = none := by
    simp [List.find?_eq_none]
  have hm : (order.map (fun e => ((e.1, .ok e.2) : Nat × Except E String))).filterMap
      (fun e => match e.2 with | .ok s => some (e.1, s) | .error _ => none) = order := by
    clear hp hf
    induction order with
    | nil => rfl
    | cons e o ih => simp only [List.map_cons, List.filterMap_cons, ih]
  simp only [asyncRender, hf, hm]
  rw [fillAll_perm hp ((List.Perm.map Prod.fst hp).nodup_iff.mpr (evsOf_nodup val T)), evsOf_fill,
    List.map_map]
  rfl

/-- **The first rejection rejects the render** (async.ssr.error-rejects): when an expression
    rejects, the awaited render is rejected with the reason of the first rejection to occur. -/
theorem asyncRender_rejects {E : Type} (T : List Slot) (pre post : List (Nat × Except E String))
    (i : Nat) (r : E) (hpre : ∀ e ∈ pre, ∃ s, e.2 = .ok s) :
    asyncRender T (pre ++ (i, .error r) :: post) = .error r := by
  have : (pre ++ (i, .error r) :: post).find?
      (fun e => match e.2 with | .error _ => true | .ok _ => false) = some (i, .error r) := by
    rw [List.find?_append]
    have h1 : pre.find? (fun e => match e.2 with | .error _ => true | .ok _ => false) = none := by
      rw [List.find?_eq_none]
      intro e he
      obtain ⟨s, hs⟩ := hpre e he
      simp [hs]
    simp [h1]
  simp only [asyncRender, this]

/-- Reading the result of a template synchronously (async.ssr.sync-invalid,
    async.ssr.sync-pending): `await_invalid` when the render reaches an `await` expression outside
    a boundary with a `pending` snippet; otherwise the template with the `pending` snippets. -/
def syncRender (T : List Slot) : Except String String :=
  if (started T).isEmpty then .ok (String.join (T.map (Slot.resolved (fun _ => ""))))
  else .error "await_invalid"

/-- **`await_invalid`** (async.ssr.sync-invalid). -/
theorem syncRender_invalid (T : List Slot) (h : started T ≠ []) :
    syncRender T = .error "await_invalid" := by
  simp [syncRender, List.isEmpty_iff, h]

/-- **Pending boundaries make a synchronous read succeed** (async.ssr.sync-pending,
    async.ssr.pending): when all asynchronous work is inside boundaries with a `pending` snippet,
    the synchronous read succeeds and gives what the awaited render gives: the template with the
    `pending` snippets, without waiting for anything. -/
theorem syncRender_pending {E : Type} (T : List Slot) (h : started T = []) (val : Nat → String) :
    syncRender T = .ok (String.join (T.map (Slot.resolved val))) ∧
      asyncRender (E := E) T [] = .ok (String.join (T.map (Slot.resolved val))) := by
  have hev : evsOf val T = [] := by
    induction T with
    | nil => rfl
    | cons s T ih =>
      cases s with
      | await i => simp [started] at h
      | text _ => simp only [started] at h; simp [evsOf, ih h]
      | pending _ => simp only [started] at h; simp [evsOf, ih h]
  have hres : T.map (Slot.resolved (fun _ => "")) = T.map (Slot.resolved val) := by
    clear hev
    induction T with
    | nil => rfl
    | cons s T ih =>
      cases s with
      | await i => simp [started] at h
      | text _ => simp only [started] at h; simp [Slot.resolved, ih h]
      | pending _ => simp only [started] at h; simp [Slot.resolved, ih h]
  refine ⟨by simp [syncRender, h, hres], ?_⟩
  have := asyncRender_resolved (E := E) T val [] (by rw [hev])
  simpa using this

/-! ## The core language -/

/-- The asynchronous part of the oracle (sec-annex-d-ssr-full-async; ECMAScript, an external
    standard): whether an expression is an async expression (it contains an `await` expression,
    sec-async-expressions), the outcome with which the evaluation of an async expression in a
    scope settles (`none`: it does not settle), and the runtime error `await_invalid`. -/
structure AsyncOracle (V : Type) where
  isAsync : Js → Bool
  settled : Scope V → Js → Option (Except V V)
  awaitInvalid : V

variable {V : Type}

/-- The context of an awaited render (async.ssr.await-render, sec-annex-d-ssr-full-async): an
    async expression evaluates to the value it settles with and throws its rejection reason; any
    other expression is evaluated by the context `S`, whatever its value. -/
def _root_.SvelteSSR.SCtx.awaited (S : SCtx V) (A : AsyncOracle V) : SCtx V :=
  { S with
    eval := fun sc e =>
      if A.isAsync e then
        match A.settled sc e with
        | some (.ok w) => pure w
        | some (.error r) => throw (.js r)
        | none => throw (.model "an async expression that does not settle")
      else S.eval sc e }

/-- The context of a synchronous read (async.ssr.sync-invalid): an async expression throws
    `await_invalid`; any other expression is evaluated by `S`. -/
def _root_.SvelteSSR.SCtx.syncRead (S : SCtx V) (A : AsyncOracle V) : SCtx V :=
  { S with
    eval := fun sc e => if A.isAsync e then throw (.js A.awaitInvalid) else S.eval sc e }

theorem awaited_lawful (S : SCtx V) (A : AsyncOracle V) (hL : S.Lawful) : (S.awaited A).Lawful :=
  ⟨hL.text_string, hL.string_ofString, hL.nullish_ofString⟩

/-- **Async expressions evaluate to their values** (async.ssr.await-render): in an awaited render,
    an async expression that settles with the value `w` evaluates to `w`. -/
theorem awaited_eval (S : SCtx V) (A : AsyncOracle V) (sc : Scope V) (e : Js) (w : V)
    (ha : A.isAsync e = true) (hv : A.settled sc e = some (.ok w)) :
    (S.awaited A).eval sc e = .ok w := by
  simp only [SvelteSSR.SCtx.awaited, ha, ite_true, hv]
  rfl

/-- **A rejection is thrown** (async.ssr.error-rejects): an async expression that settles with the
    rejection reason `r` throws `r`. -/
theorem awaited_reject (S : SCtx V) (A : AsyncOracle V) (sc : Scope V) (e : Js) (r : V)
    (ha : A.isAsync e = true) (hv : A.settled sc e = some (.error r)) :
    (S.awaited A).eval sc e = .error (.js r) := by
  simp only [SvelteSSR.SCtx.awaited, ha, ite_true, hv]
  rfl

/-- **Only async expressions are awaited** (async.ssr.await-render): an expression that is not an
    async expression evaluates as in `S`, also when its value is a promise: `{p}` renders the
    promise, not its value. -/
theorem awaited_not_async (S : SCtx V) (A : AsyncOracle V) (sc : Scope V) (e : Js)
    (ha : A.isAsync e = false) : (S.awaited A).eval sc e = S.eval sc e := by
  simp [SvelteSSR.SCtx.awaited, ha]

/-- **`await_invalid` on a synchronous read** (async.ssr.sync-invalid): reaching an async
    expression in a synchronous read throws `await_invalid`. -/
theorem syncRead_eval (S : SCtx V) (A : AsyncOracle V) (sc : Scope V) (e : Js)
    (ha : A.isAsync e = true) : (S.syncRead A).eval sc e = .error (.js A.awaitInvalid) := by
  simp only [SvelteSSR.SCtx.syncRead, ha, ite_true]
  rfl

/-- **Other expressions in a synchronous read** (async.ssr.sync-invalid): an expression that is not
    an async expression evaluates as in `S`. -/
theorem syncRead_not_async (S : SCtx V) (A : AsyncOracle V) (sc : Scope V) (e : Js)
    (ha : A.isAsync e = false) : (S.syncRead A).eval sc e = S.eval sc e := by
  simp [SvelteSSR.SCtx.syncRead, ha]

/-- **A rejection in a boundary with a `failed` snippet** (async.ssr.error-failed,
    svelte-boundary.server.failed): when the content of a boundary is rejected with `r` during an
    awaited render, `transformError` is given and returns `r'`, the boundary is its `failed`
    snippet, rendered with `r'`. -/
theorem async_error_failed (P : Prog) (S : SCtx V) (A : AsyncOracle V) (M : Markers) {L : Type}
    (call : Scope V → List RNode → R V (List (DNode L))) (sc : Scope V) (sid : Nat)
    (cs : List RNode) (r r' : V) (d : SnipDef) (tf : V → R V V)
    (hin : (do let s ← fragScope (S.awaited A).srv sc cs; sList P (S.awaited A) M call s cs :
      R V (List (DNode L))) = .error (.js r))
    (ht : (S.awaited A).transformError = some tf) (hd : P.snip sid = some d) (htf : tf r = .ok r')
    (s : Scope V) (hs : snippetScope (S.awaited A).srv sc d [r', (S.awaited A).noop] = .ok s)
    (c : List (DNode L)) (hc : call s d.body = .ok c) :
    sNode P (S.awaited A) M call sc (.boundary (some sid) cs) = .ok (blk1 M .boundaryFailed c) := by
  simp only [sNode, hin, ht, hd, bind_ok_eq htf, bind_ok_eq hs, bind_ok_eq hc]
  rfl

/-- **An exception of `transformError` leaves the boundary** (svelte-boundary.server.transform-throws):
    when the content of a boundary with a `failed` snippet throws `r` and `transformError` throws
    `x` for it (in the awaited context also when the thenable it returns is rejected with `x`), the
    `failed` snippet is not rendered and the boundary throws `x`. -/
theorem transform_throws (P : Prog) (S : SCtx V) (M : Markers) {L : Type}
    (call : Scope V → List RNode → R V (List (DNode L))) (sc : Scope V) (sid : Nat)
    (cs : List RNode) (r x : V) (d : SnipDef) (tf : V → R V V)
    (hin : (do let s ← fragScope S.srv sc cs; sList P S M call s cs :
      R V (List (DNode L))) = .error (.js r))
    (ht : S.transformError = some tf) (hd : P.snip sid = some d) (htf : tf r = .error (.js x)) :
    sNode P S M call sc (.boundary (some sid) cs) = .error (.js x) := by
  simp only [sNode, hin, ht, hd, htf]
  rfl

/-- **The next enclosing boundary handles it** (svelte-boundary.server.transform-throws): when that
    boundary is the only content of another boundary with a `failed` snippet, `transformError` is
    called with `x`, and the outer boundary is its `failed` snippet, rendered with the value. -/
theorem transform_throws_enclosing (P : Prog) (S : SCtx V) (M : Markers) {L : Type}
    (call : Scope V → List RNode → R V (List (DNode L))) (sc s0 : Scope V) (sid out : Nat)
    (cs : List RNode) (r x x' : V) (d dout : SnipDef) (tf : V → R V V)
    (h0 : fragScope S.srv sc [.boundary (some sid) cs] = .ok s0)
    (hin : (do let s ← fragScope S.srv s0 cs; sList P S M call s cs :
      R V (List (DNode L))) = .error (.js r))
    (ht : S.transformError = some tf) (hd : P.snip sid = some d) (htf : tf r = .error (.js x))
    (hout : P.snip out = some dout) (htf' : tf x = .ok x')
    (s : Scope V) (hs : snippetScope S.srv sc dout [x', S.noop] = .ok s)
    (c : List (DNode L)) (hc : call s dout.body = .ok c) :
    sNode P S M call sc (.boundary (some out) [.boundary (some sid) cs]) =
      .ok (blk1 M .boundaryFailed c) := by
  have h1 := transform_throws P S M call s0 sid cs r x d tf hin ht hd htf
  have h2 : (do let s ← fragScope S.srv sc [.boundary (some sid) cs]
                sList P S M call s [.boundary (some sid) cs] : R V (List (DNode L))) =
      .error (.js x) := by
    rw [bind_ok_eq h0]
    simp only [sList, h1]
    rfl
  rw [sNode]
  simp only [h2, ht, hout, bind_ok_eq htf', bind_ok_eq hs, bind_ok_eq hc]
  rfl

/-- **A rejection rejects the render** (async.ssr.error-rejects, svelte-boundary.server.default-rethrow):
    without `transformError`, a rejection inside a boundary propagates. -/
theorem async_error_rejects (P : Prog) (S : SCtx V) (A : AsyncOracle V) (M : Markers) {L : Type}
    (call : Scope V → List RNode → R V (List (DNode L))) (sc : Scope V) (failed : Option Nat)
    (cs : List RNode) (r : V)
    (hin : (do let s ← fragScope (S.awaited A).srv sc cs; sList P (S.awaited A) M call s cs :
      R V (List (DNode L))) = .error (.js r))
    (ht : (S.awaited A).transformError = none) :
    sNode P (S.awaited A) M call sc (.boundary failed cs) = .error (.js r) := by
  simp only [sNode, hin, ht]
  cases failed <;> rfl

/-- **Hydrating the output of an awaited render** (async.hydrate.resolved, api.hydrate.adopt;
    sec-annex-d-ssr-full-async): when the client instantiates the fragment in the awaited context,
    that is, once its async expressions have produced the values that the server awaited (the
    condition of async.hydrate.resolved), server rendering, parsing and hydration give the
    client's DOM of `render`, adopting every node. This is `ssr_hydrate` for the awaited context:
    the client's asynchronous work itself is not modelled. -/
theorem async_ssr_hydrate (P : Prog) (S : SCtx V) (A : AsyncOracle V) (hL : S.Lawful)
    (hP : progAdm P) (M : Markers) (hM : M.OK) (g n : Nat) (sc : Scope V) (ns : List RNode)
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
  ssr_hydrate P (S.awaited A) (awaited_lawful S A hL) hP M hM g n sc ns is before after headBefore
    headAfter recover h hadm hh ht hb hhb hwf

end SvelteSSR.Async
