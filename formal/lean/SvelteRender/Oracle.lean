/-
  Annex D.6 (SvelteRender): the abstract operations of rendering (`RCtx`) obtained from the
  runtime oracle `SvelteCore.JsOracle V H` (sec-annex-d-core-javascript).

  The model evaluates a template expression in the monad `StateT H (Except (Err V))`, starting
  from the heap of the environment; the host resolves the free references of the expression to
  the bindings of the template scope, by position (`Loc` = index in the scope). Template
  expressions do not change the environment: an assignment to a binding is outside the model,
  and the heap after an evaluation is discarded (Annex D.6 simplifications).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Basic

namespace SvelteRender

open SvelteCore

/-- The monad in which the model runs the oracle: the oracle's heap and abrupt completions (sec-annex-d-render-javascript). -/
abbrev OM (V H : Type) := StateT H (Except (Err V))

/-- A thrown JavaScript value is an abrupt completion `Err.js` (the `?` of
    sec-algorithm-completions); only those are caught by `tryCatch`. -/
instance {V H : Type} : MonadExceptOf V (OM V H) where
  throw v := fun _ => .error (.js v)
  tryCatch x handler := fun s =>
    match x s with
    | .error (.js v) => handler v s
    | r => r

/-- The environment of a client rendering: the oracle's heap, and the settlement of the
    thenables that await blocks observe (`none`: not settled, await.pending). -/
structure Env (V H : Type) where
  heap : H
  settled : V → Option (AwaitState V)

variable {V H : Type} (O : JsOracle V H) (E : Env V H)

/-- The host through which the oracle sees the template scope `sc` (sec-annex-d-core-javascript):
    a free reference resolves to the innermost binding of that name (sec-resolvebinding); reading
    a snippet as a value, assigning a binding, global references and host objects are outside the
    model. -/
def host (sc : Scope V) : JsHost (OM V H) V H where
  resolve n := sc.findIdx? (fun b => b.1 == n)
  read l := match sc[l]? with
    | some (_, .val v) => pure v
    | some (_, .snip _ _) => fun _ => .error (.model "a snippet read as a value")
    | none => fun _ => .error (.model "unknown location")
  write _ _ := fun _ => .error (.model "assignment in a template expression")
  readGlobal n := fun _ => .error (.model s!"global reference '{n}'")
  writeGlobal n _ := fun _ => .error (.model s!"global assignment '{n}'")
  hostGet _ _ := fun _ => .error (.model "host object")
  hostSet _ _ _ := fun _ => .error (.model "host object")
  hostCall _ _ _ := fun _ => .error (.model "host object")
  getHeap := get
  setHeap := set

/-- Run a computation of the oracle from the environment's heap (sec-annex-d-render-javascript). -/
def runO {α : Type} (m : OM V H α) : R V α := (m.run E.heap).map Prod.fst

/-- Whether a value is undefined or null (sec-annex-d-render-javascript). -/
def isNullish (v : V) : Bool := O.typeOf v == .undefined || O.typeOf v == .null

/-- Clsx(value) (sec-toclassvalue), with a bound on the nesting of arrays. -/
def clsx (h : JsHost (OM V H) V H) : Nat → V → OM V H String
  | 0, _ => pure ""
  | n + 1, v => do
    let t := O.typeOf v
    if t == .string || t == .number then O.toStr h v
    else do
      let heap ← h.getHeap
      if O.isArray heap v then do
        let xs ← O.listFromArrayLike h v
        let parts ← xs.mapM (fun x => if O.toBoolean x then clsx h n x else pure "")
        pure (" ".intercalate (parts.filter (· ≠ "")))
      else if t == .object then do
        let es ← O.ownEntries h v
        pure (" ".intercalate ((es.filter (fun e => O.toBoolean e.2)).map Prod.fst))
      else pure ""

/-- IsThenable(value) (sec-isthenable): an object whose `then` property is callable. -/
def isThenable (h : JsHost (OM V H) V H) (v : V) : OM V H Bool := do
  if O.typeOf v == .object then do
    let t ← O.get h v "then"
    let heap ← h.getHeap
    pure (O.isCallable heap t)
  else pure false

/-- The abstract operations of rendering, from the oracle `O` and the environment `E` (sec-annex-d-render-javascript). -/
def ctxOf : RCtx V where
  eval sc e := runO E (O.evaluate (host sc) e)
  text v := if isNullish O v then pure "" else runO E (O.toStr (host []) v)
  truthy := O.toBoolean
  nullish := isNullish O
  string? v :=
    if O.typeOf v == .string then (runO E (O.toStr (host []) v)).toOption else none
  list v := runO E (do
    -- EachCollectionToList (sec-eachcollectiontolist)
    let heap ← (host (V := V) (H := H) []).getHeap
    let arr ← if O.isArray heap v then pure v
      else if isNullish O v then pure v
      else O.call (host []) (O.intrinsic "%Array.from%") (O.intrinsic "%Array%") [v]
    if isNullish O arr then pure [] else O.listFromArrayLike (host []) arr)
  bind sc p v := runO E (O.bindPattern (host sc) p v)
  bindParams sc ps vs := runO E (O.bindParameters (host sc) ps vs)
  sameValueZero := O.sameValueZero
  strictEq := O.isStrictlyEqual
  isUndefined v := O.typeOf v == .undefined
  classOf clsxOn v := runO E (do
    -- ToClassAttribute(ToClassValue(v)) or ToClassAttribute(v) (sec-toclassattribute)
    let heap ← (host (V := V) (H := H) []).getHeap
    let s ← if clsxOn && O.typeOf v == .object && !O.isCallable heap v then clsx O (host []) 16 v
      else if isNullish O v then pure ""
      else O.toStr (host []) v
    pure (if s = "" then none else some s))
  awaitState v := runO E (do
    let th ← isThenable O (host []) v
    if th then pure ((E.settled v).getD .pending) else pure (.value v))
  index i := O.ofNat i
  ofString := O.ofString
  true_ := O.ofBool true
  undefined := O.undefined
  duplicateKey := O.intrinsic "each_key_duplicate"
  reset := O.intrinsic "%reset%"

end SvelteRender
