/-
  Annex D (SvelteStdlib, area "full"): `on` of `svelte/events` (sec-events-on) for one bubbling
  event dispatched along a path that ends at the delegation root, with the delegated handlers of
  the nodes (DispatchDelegated, sec-dispatchdelegated) and the listeners added with `on`
  (AddManagedListener, sec-addmanagedlistener), and `svelte/attachments`
  (sec-createattachmentkey, sec-fromaction).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullEvents

/-- A node of the event path, from the target (index 0) to the delegation root (the last index):
    its delegated handler for the event type (`some s`: a handler that calls `stopPropagation()`
    when s is true), and the number of bubble-phase listeners added to it with `on`, after the
    delegation root was created; their handlers do not stop propagation. (sec-dispatchdelegated, sec-events-on) -/
structure Node where
  del : Option Bool
  ons : Nat
  deriving DecidableEq, Repr

/-- The observable calls: the delegated handler of node i, and the handler of the m-th listener
    added with `on` to node i. (sec-dispatchdelegated, sec-addmanagedlistener) -/
inductive LEv where
  | del (i : Nat)
  | on (i m : Nat)
  deriving DecidableEq, Repr

/-- The state of the dispatch: the log, [[DelegationHandledAt]] and [[DelegationStoppedAt]] (path
    indices), and the stop propagation flag. (sec-dispatchdelegated) -/
structure DSt where
  log : List LEv
  handled : Option Nat
  stoppedAt : Option Nat
  stop : Bool
  deriving DecidableEq, Repr

/-- Step 13 of DispatchDelegated (sec-dispatchdelegated): the delegated handlers of the nodes from index i up to, but
    excluding, the boundary b; the loop exits after a handler that stops propagation. `fuel`
    (at least b - i) bounds the number of iterations. The stop-flag check of step 13.c is made
    only after a node that has a handler: it differs from the algorithm only when the flag was
    already set on entry, which `bubble` never reaches (it stops before). -/
def delLoopF (path : List Node) (b : Nat) (wasStopped : Bool) : Nat → Nat → DSt → DSt
  | 0, _, σ => σ
  | fuel + 1, i, σ =>
    if i < b then
      match (path[i]?.bind Node.del) with
      | none => delLoopF path b wasStopped fuel (i + 1) σ
      | some s =>
        let σ := { σ with log := σ.log ++ [LEv.del i], stop := σ.stop || s }
        if σ.stop then { σ with stoppedAt := if wasStopped then σ.stoppedAt else some b }
        else delLoopF path b wasStopped fuel (i + 1) σ
    else σ

/-- The loop of step 13 from index i with enough fuel (sec-dispatchdelegated step 13). -/
def delLoop (path : List Node) (b : Nat) (wasStopped : Bool) (i : Nat) (σ : DSt) : DSt :=
  delLoopF path b wasStopped (b - i) i σ

/-- DispatchDelegated(boundary, event) (sec-dispatchdelegated) for a boundary on the path (index
    b): steps 1 to 3, the start index of step 7 (inclusive of [[DelegationHandledAt]]), step 9,
    the loop of step 13, and step 14. Errors of handlers are not modelled. -/
def dispatchDelegated (path : List Node) (b : Nat) (σ : DSt) : DSt :=
  let wasStopped := σ.stop
  if wasStopped && σ.stoppedAt == some b then σ
  else
    let σ := if wasStopped then σ else { σ with stoppedAt := none }
    let index := match σ.handled with
      | some h => if h ≤ b then h else 0
      | none => 0
    if index = b then σ
    else { delLoop path b wasStopped index σ with handled := some b }

/-- The listener L of AddManagedListener (sec-addmanagedlistener, step 1), added by `on`
    (sec-events-on), for the m-th `on` listener of node j: step a
    (DispatchDelegated with the node as boundary) and step b (the handler, unless
    [[DelegationStoppedAt]] is the node). -/
def onListener (path : List Node) (j m : Nat) (σ : DSt) : DSt :=
  let σ := dispatchDelegated path j σ
  if σ.stoppedAt = some j then σ else { σ with log := σ.log ++ [LEv.on j m] }

/-- The listeners of node j in the bubble phase, in the order they were added (DOM Standard,
    dispatch; sec-event-delegation): at the delegation root, the delegation listener first (it was
    added when the root was created), then the `on` listeners (sec-events-on). -/
def nodeListeners (path : List Node) (j : Nat) (σ : DSt) : DSt :=
  let σ := if j + 1 = path.length then dispatchDelegated path j σ else σ
  (List.range ((path[j]?.map Node.ons).getD 0)).foldl (fun σ m => onListener path j m σ) σ

/-- The bubble phase along the path (DOM Standard, dispatch; sec-dispatchdelegated,
    sec-addmanagedlistener): the listeners of each node, until propagation is stopped. -/
def bubble (path : List Node) : Nat → Nat → DSt → DSt
  | 0, _, σ => σ
  | fuel + 1, j, σ =>
    let σ := nodeListeners path j σ
    if σ.stop then σ else bubble path fuel (j + 1) σ

/-- The dispatch of one bubbling event at the first node of the path (sec-events-on,
    sec-dispatchdelegated). -/
def dispatch (path : List Node) : List LEv :=
  (bubble path path.length 0 ⟨[], none, none, false⟩).log

/-- The order that lib.events.on.order and event.delegate.same-node require when no handler stops
    propagation: for each node in path order, the handlers of its `on` listeners, then its own
    delegated handler (the delegation root, the boundary of the last walk, runs no delegated
    handler of its own). -/
def ideal (path : List Node) : List LEv :=
  (List.range path.length).flatMap (fun j =>
    (List.range ((path[j]?.map Node.ons).getD 0)).map (fun m => LEv.on j m) ++
      (if j + 1 < path.length ∧ (path[j]?.bind Node.del).isSome then [LEv.del j] else []))

/-! ### svelte/attachments -/

/-- `createAttachmentKey()` (sec-createattachmentkey): a call returns a new Symbol. The Symbols are
    modelled by their creation index: the argument is the number of Symbols created so far, and the
    result is the new Symbol and the new number. -/
def createAttachmentKey (n : Nat) : Nat × Nat := (n, n + 1)

/-- The Symbols returned by k successive calls of `createAttachmentKey()` (sec-createattachmentkey)
    when n Symbols have been created before. -/
def keysFrom : Nat → Nat → List Nat
  | _, 0 => []
  | n, k + 1 => (createAttachmentKey n).1 :: keysFrom (createAttachmentKey n).2 k

/-- The observable calls of an attachment created by `fromAction(action, fn)`: `fn`, `action`,
    `update` and `destroy`. (sec-fromaction) -/
inductive AEv where
  | fn
  | action
  | update
  | destroy
  deriving DecidableEq, Repr

/-- The state: whether the attachment was applied and cleaned up, whether the result of `action`
    has a truthy `update` and `destroy`, and the log. (sec-fromaction) -/
structure FA where
  applied : Bool
  cleaned : Bool
  hasUpdate : Bool
  hasDestroy : Bool
  log : List AEv
  deriving DecidableEq, Repr

/-- The operations: the application of the attachment to an element (step 2 of fromAction), a
    change of a signal read by `fn` followed by a flush (the render effect of step 2.d.ii re-runs),
    and the cleanup of the attachment (its effect is destroyed, step 2.e). (sec-fromaction) -/
inductive AOp where
  | apply
  | change
  | cleanup
  deriving DecidableEq, Repr

/-- One operation (sec-fromaction): step 2.a calls `fn` then `action`; step 2.d creates the render
    effect, whose first run calls `fn` and not `update` (`ran` is false); later runs call `fn`
    and `update`; the cleanup calls `destroy`. -/
def aStep (σ : FA) : AOp → FA
  | .apply =>
    if σ.applied then σ
    else { σ with applied := true,
                  log := σ.log ++ [.fn, .action] ++ (if σ.hasUpdate then [.fn] else []) }
  | .change =>
    if σ.applied && !σ.cleaned && σ.hasUpdate then { σ with log := σ.log ++ [.fn, .update] } else σ
  | .cleanup =>
    if σ.applied && !σ.cleaned then
      { σ with cleaned := true, log := σ.log ++ (if σ.hasDestroy then [.destroy] else []) }
    else σ

/-- A sequence of operations (sec-fromaction). -/
def aRun (σ : FA) : List AOp → FA
  | [] => σ
  | o :: os => aRun (aStep σ o) os

/-- A new attachment whose action returns an object with or without `update` and `destroy`. (sec-fromaction) -/
def aInit (u d : Bool) : FA := ⟨false, false, u, d, []⟩

end FullEvents
end SvelteStdlib
