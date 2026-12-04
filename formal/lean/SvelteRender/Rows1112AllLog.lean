/-
  Annex D.6 (SvelteRender), events: the whole log of a dispatch on every path, with several
  delegation roots (chapter 12: sec-event-delegation, sec-dispatchdelegated,
  sec-addmanagedlistener, sec-createdelegationroot).

  `nested_eq_dispatch` (`SvelteRender/Rows1112Roots.lean`) gives the whole log of a dispatch on the
  path of nested applications only without capture listeners, without native or managed listeners
  on the elements and without `disabled` elements; `nostop_delegs`
  (`SvelteRender/BindEventsExtPlan.lean`) gives, on every path, only the delegated calls. Here the
  whole log is stated on every path, in the terms of the requirements:

  * `rlog` is the log that the requirements call for: the capture listeners from the outermost node
    to the target, in the order in which they were added (event.delegate.capture-first); then, at
    each node of the bubble phase, its listeners in order, where a native listener calls its
    handler, and the first listener of the node that runs the delegated handlers (a bubble-phase
    managed listener or a delegation listener) first runs, from the target outwards, the delegated
    handlers whose boundary is that node (`rdAt`, from `bnd` of `BindEventsExtPlan.lean`, with no
    exception for a global boundary: event.delegate.path-order, event.delegate.nested-roots,
    event.delegate.outside-root, event.delegate.after-native, event.delegate.managed-boundary,
    event.delegate.same-node, event.delegate.disabled, event.delegate.root-listener-order,
    event.special.after-delegated). It is not defined from DispatchDelegated: `dAt`, the calls of
    the algorithm, is used in the proofs only;
  * `full_log_skip`: on every path (any number of delegation roots, nested applications, `body` as
    a mount target, native and managed listeners of both phases on every node, several listeners
    per node, `disabled` elements, the global nodes), when no handler stops propagation, the calls
    of `domDispatch` are `rlog` without the delegated calls that step 7.b of DispatchDelegated
    leaves out (`skipped`: the handler of a node whose boundary is a global node, after an inner
    boundary handled the event);
  * `full_log_nostop`: on every path on which step 7.b leaves out no delegated handler
    (`NoGlobalSkip`, which holds on every path where every element with a delegated handler is in
    a delegation root that is not a global node), the calls are exactly `rlog`;
  * `full_log`: with `stopPropagation()`, the calls are `rlog` up to and including the first call
    `c` of a handler that stops propagation, followed only by calls made by listeners of the node
    of `c` in its phase (which, for a managed listener of that node, include delegated handlers of
    nodes below it);
  * `full_log_imm`: the same with `stopImmediatePropagation()` (none after a handler that calls it)
    for the extended dispatch, when no handler throws or no node has a bubble-phase managed
    listener of the type.

  Two departures of DispatchDelegated (sec-dispatchdelegated), and so of the reference
  implementation, from the requirements are shown on concrete paths:

  * `stopped_entry_one`: a bubble-phase managed listener of a node N that runs after a native
    listener of N stopped propagation runs at most one delegated handler before its own handler,
    the first one not yet run (step 13.c exits the loop after the first handler, the flag being
    already set); `native_stop_example` gives a path where the delegated handler of a node between
    the target and N does not run before the handler of the managed listener of N, which
    event.delegate.managed-boundary requires, while the one of the target does, which
    event.delegate.native-stop does not allow for a handler run by the delegation root;
  * `global_skip_example`: an element moved out of the mount target of its application (to `body`),
    inside which another application is mounted: for a click on an element of the inner
    application, the delegated handler of the moved element never runs, because the document's
    delegation listener only records itself when an inner boundary handled the event (step 7.b),
    although no handler stops propagation; `rlog` has it, and it is the call that `skipped` leaves
    out. event.delegate.outside-root speaks of events dispatched on the moved element itself and
    event.delegate.nested-roots of events that cross both delegation roots (the outer root is not
    on this path), so `rlog` reads the requirements as also covering events dispatched on
    descendants of the moved element; the requirements do not say this explicitly.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-all-log.
-/
import SvelteRender.Rows1112Imm

namespace SvelteRender.Rows1112All

open SvelteRender.BindEvents SvelteRender.BindEventsExt SvelteRender.BindEventsInt
open SvelteRender.Rows1112

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type}

/-! ## The log that the requirements call for -/

/-- The delegated calls that DispatchDelegated makes with the boundary `j` (steps 6 to 9 and 13 of
    sec-dispatchdelegated): the delegated handler of each node `i` before `j`, from the target
    outwards, that the walk of `j` reaches (`walkedBy`: `j` is the nearest node outside `i` with a
    delegation listener or a bubble-phase managed listener of the type, and `j` is not the global
    document or the global object reached after an inner boundary handled the event, step 7.b),
    except for a disabled element that is not the target (`dcall`). This is the algorithm, used in
    the proof only; the requirements are `rdAt`. -/
def dAt (E : DEnv V) (j : Nat) : List (Call V) :=
  (List.range j).filterMap (fun i => if walkedBy E i = some j then dcall E j i else none)

/-- **The delegated calls that the requirements call for at the node `j`**
    (event.delegate.path-order, event.delegate.nested-roots, event.delegate.managed-boundary,
    event.delegate.outside-root, event.delegate.disabled): the delegated handler of each node `i`
    before `j`, from the target outwards, whose boundary (`bnd`: the nearest node outside `i` with a
    delegation listener or a bubble-phase managed listener of the type) is `j`, except for a
    disabled element that is not the target. No exception is made for a global boundary: the
    requirements make none (step 7.b of DispatchDelegated does, `skipped`). -/
def rdAt (E : DEnv V) (j : Nat) : List (Call V) :=
  (List.range j).filterMap (fun i => if bnd E i = some j then dcall E j i else none)

/-- The listeners of a node of the path, in the order in which they were added
    (sec-addmanagedlistener, sec-createdelegationroot). -/
def nodeLis (E : DEnv V) (j : Nat) : List (Lis V) :=
  match E.path[j]? with
  | some n => n.listeners
  | none => []

/-- The calls of the listeners `ls` of the node `j` in the capture phase
    (event.delegate.capture-first, event.attr.capture): every capture listener of the type calls
    its handler. -/
def capLis (E : DEnv V) (j : Nat) : List (Lis V) → List (Call V)
  | [] => []
  | .native t c h :: ls =>
    (if t == E.type && c then [⟨h, j, j, .native, true⟩] else []) ++ capLis E j ls
  | .managed t c h :: ls =>
    (if t == E.type && c then [⟨h, j, j, .managed, true⟩] else []) ++ capLis E j ls
  | .root _ :: ls => capLis E j ls

/-- The calls of the listeners `ls` of the node `j` in the bubble phase, when `w` tells whether a
    listener of `j` that runs the delegated handlers already ran and `D` are the delegated calls
    whose boundary is `j`: a native listener calls its handler; the first bubble-phase managed
    listener or delegation listener of the type first makes the calls `D`
    (event.delegate.managed-boundary, event.delegate.same-node, event.delegate.after-native,
    event.delegate.root-listener-order); a managed listener then calls its handler. -/
def lisLog (E : DEnv V) (j : Nat) (D : List (Call V)) : Bool → List (Lis V) → List (Call V)
  | _, [] => []
  | w, .native t c h :: ls =>
    (if t == E.type && c == false then [⟨h, j, j, .native, false⟩] else []) ++ lisLog E j D w ls
  | w, .managed t c h :: ls =>
    if t == E.type && c == false then
      (if w then [] else D) ++ [⟨h, j, j, .managed, false⟩] ++ lisLog E j D true ls
    else lisLog E j D w ls
  | w, .root t :: ls =>
    if t == E.type then (if w then [] else D) ++ lisLog E j D true ls else lisLog E j D w ls

/-- The log of a dispatch when the delegated calls whose boundary is `j` are `D j`: the capture
    phase from the outermost node to the target, then the bubble phase from the target outwards
    (only the target for an event that does not bubble, event.delegate.bubbles-only). -/
def logWith (E : DEnv V) (D : Nat → List (Call V)) (bubbles : Bool) : List (Call V) :=
  (List.range E.path.length).reverse.flatMap (fun j => capLis E j (nodeLis E j)) ++
    (bubbleNodes E bubbles).flatMap (fun j => lisLog E j (D j) false (nodeLis E j))

/-- **The log that the requirements call for** (sec-event-delegation-requirements), with the
    delegated calls of `rdAt`. It depends on the path and the event type only, not on which
    handlers stop propagation. -/
def rlog (E : DEnv V) (bubbles : Bool) : List (Call V) := logWith (noStop E) (rdAt (noStop E)) bubbles

/-- Whether a call is a delegated call that step 7.b of DispatchDelegated (sec-dispatchdelegated)
    leaves out: the
    delegated handler of a node `i` whose boundary is the global document or the global object,
    when a boundary between the target and `i` (an inner delegation root) already handled the
    event. -/
def skipped (E : DEnv V) (c : Call V) : Bool :=
  c.kind == .delegated && isGlobal E c.at_ && innerWalker E c.node

/-- **No delegated handler is left out by step 7.b** (sec-dispatchdelegated,
    event.delegate.outside-root): no node whose boundary is a global node and
    that lies outside an inner boundary has a delegated handler that would run. It holds on every
    path where every element with a delegated handler is inside a delegation root that is not a
    global node, for example every path without an element moved out of its mount target, and on
    every path with one delegation root. -/
def NoGlobalSkip (E : DEnv V) : Prop :=
  ∀ i j, bnd E i = some j → isGlobal E j = true → innerWalker E i = true → dcall E j i = none

/-! ## Proof -/

theorem foldl_cap (E : DEnv V) (j : Nat) : ∀ (ls : List (Lis V)) (p : Option Nat × List (Call V)),
    ls.foldl (pinvoke E j true) p = (p.1, p.2 ++ capLis E j ls)
  | [], p => by simp [capLis]
  | l :: ls, p => by
    have ih := foldl_cap E j ls
    cases l with
    | native t c h =>
      by_cases ht : t = E.type <;> cases c <;> simp [pinvoke, capLis, ht, ih]
    | managed t c h =>
      by_cases ht : t = E.type <;> cases c <;> simp [pinvoke, capLis, ht, ih]
    | root t => simp [pinvoke, capLis, ih]

theorem pnode_cap (E : DEnv V) (j : Nat) (p : Option Nat × List (Call V)) :
    pnode E true p j = (p.1, p.2 ++ capLis E j (nodeLis E j)) := by
  unfold pnode nodeLis
  cases E.path[j]? with
  | none => simp [capLis]
  | some n => exact foldl_cap E j n.listeners p

theorem fold_cap (E : DEnv V) : ∀ (js : List Nat) (p : Option Nat × List (Call V)),
    js.foldl (pnode E true) p = (p.1, p.2 ++ js.flatMap (fun j => capLis E j (nodeLis E j)))
  | [], p => by simp
  | j :: js, p => by
    rw [List.foldl_cons, fold_cap E js, pnode_cap]
    simp

/-- The delegated calls of the first walker of the node `k` are those whose boundary is `k`
    (steps 6 to 9 and 13 of sec-dispatchdelegated, with [[DelegationHandledAt]] as `HA`). -/
theorem bstep_dAt (E : DEnv V) (k : Nat) (a : Option Nat) (h : HA E k a) (hw : walker E k = true) :
    (bstep E k a).2.filterMap (dcall E k) = dAt E k := by
  unfold dAt
  cases a with
  | none =>
    have hall : ∀ i, i < k → walkedBy E i = some k := by
      intro i hi
      have hb : bnd E i = some k := (bnd_spec E i k).mpr ⟨hw, hi, fun m h1 h2 => h m (by omega) h2⟩
      have hin : innerWalker E i = false := by
        unfold innerWalker
        rw [List.any_eq_false]
        intro m hm
        simp only [List.mem_range'_1] at hm
        simp [h m (by omega) (by omega)]
      simp [walkedBy, hb, hin]
    have h3 : (bstep E k none).2 = List.range k := by
      simp only [bstep]
      split
      · rename_i hk0; simp only [beq_iff_eq] at hk0; subst hk0; rfl
      · simp [List.range_eq_range']
    rw [h3]
    apply fm_congr
    intro i hi
    simp only [List.mem_range] at hi
    simp [hall i hi]
  | some a' =>
    obtain ⟨ha0, hak, haw, hno⟩ := h
    have hlow : ∀ i, i < a' → walkedBy E i ≠ some k := by
      intro i hi hj
      have := bnd_le E (walkedBy_spec E hj) haw hi
      omega
    have hmid : ∀ i, a' ≤ i → i < k →
        walkedBy E i = if !isGlobal E k then some k else none := by
      intro i h1 h2
      have hb : bnd E i = some k :=
        (bnd_spec E i k).mpr ⟨hw, h2, fun m m1 m2 => hno m (by omega) m2⟩
      have hin : innerWalker E i = true := by
        unfold innerWalker
        rw [List.any_eq_true]
        exact ⟨a', by simp only [List.mem_range'_1]; omega, haw⟩
      simp only [walkedBy, hb, hin, Bool.not_true, Bool.or_false]
    rw [range_split a' k (by omega), List.filterMap_append]
    have hl : (List.range a').filterMap
        (fun i => if walkedBy E i = some k then dcall E k i else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro i hi
      simp only [List.mem_range] at hi
      simp [hlow i hi]
    rw [hl, List.nil_append]
    by_cases hg : isGlobal E k = true
    · simp only [bstep, hg, ite_true, List.filterMap_nil]
      symm
      rw [List.filterMap_eq_nil_iff]
      intro i hi
      simp only [List.mem_range'_1] at hi
      simp [hmid i hi.1 (by omega), hg]
    · have e1 : a' ≤ k := by omega
      have e2 : (a' == k) = false := by simp; omega
      simp only [bstep, hg, e1, e2, ite_true, Bool.false_eq_true, ite_false]
      apply fm_congr
      intro i hi
      simp only [List.mem_range'_1] at hi
      simp [hmid i hi.1 (by omega), hg]

/-- One listener of the node `k` in the bubble phase (the cases of `pinvoke`). -/
theorem pinvoke_native (E : DEnv V) (k : Nat) (p : Option Nat × List (Call V)) (t : String)
    (c : Bool) (h : V) : pinvoke E k false p (.native t c h) =
      (p.1, p.2 ++ (if t == E.type && c == false then [⟨h, k, k, .native, false⟩] else [])) := by
  by_cases ht : t = E.type <;> cases c <;> simp [pinvoke, ht]

theorem pinvoke_managed (E : DEnv V) (k : Nat) (p : Option Nat × List (Call V)) (t : String)
    (c : Bool) (h : V) : pinvoke E k false p (.managed t c h) =
      if t == E.type && c == false then ((bstep E k p.1).1,
        p.2 ++ (bstep E k p.1).2.filterMap (dcall E k) ++ [⟨h, k, k, .managed, false⟩]) else p := by
  by_cases ht : t = E.type <;> cases c <;> simp [pinvoke, ht]

theorem pinvoke_root (E : DEnv V) (k : Nat) (p : Option Nat × List (Call V)) (t : String) :
    pinvoke E k false p (.root t) =
      if t == E.type then ((bstep E k p.1).1, p.2 ++ (bstep E k p.1).2.filterMap (dcall E k))
      else p := by
  by_cases ht : t = E.type <;> simp [pinvoke, ht]

/-- After the first walker of the node `k`, the listeners of `k` add no delegated call. -/
theorem lis_after_log (E : DEnv V) (k : Nat) (a : Option Nat) :
    ∀ (ls : List (Lis V)) (p : Option Nat × List (Call V)), p.1 = (bstep E k a).1 →
      ls.foldl (pinvoke E k false) p = (p.1, p.2 ++ lisLog E k (dAt E k) true ls)
  | [], p, _ => by simp [lisLog]
  | l :: ls, p, hp => by
    have ih : ∀ q, ls.foldl (pinvoke E k false) ((bstep E k a).1, q) =
        ((bstep E k a).1, q ++ lisLog E k (dAt E k) true ls) := fun q => lis_after_log E k a ls (_, q) rfl
    obtain ⟨p1, p2⟩ := p
    simp only at hp
    subst hp
    rw [List.foldl_cons]
    cases l with
    | native t c h =>
      rw [pinvoke_native, ih]
      simp only [lisLog, List.append_assoc]
    | managed t c h =>
      rw [pinvoke_managed]
      simp only [lisLog]
      by_cases ht : (t == E.type && c == false) = true
      · rw [ite_eq_left ht, ite_eq_left ht, bstep_idem, ih]
        simp
      · rw [ite_eq_right ht, ite_eq_right ht, ih]
    | root t =>
      rw [pinvoke_root]
      simp only [lisLog]
      by_cases ht : (t == E.type) = true
      · rw [ite_eq_left ht, ite_eq_left ht, bstep_idem, ih]
        simp
      · rw [ite_eq_right ht, ite_eq_right ht, ih]

/-- The listeners of the node `k` in the bubble phase add `lisLog` (sec-addmanagedlistener,
    sec-createdelegationroot). -/
theorem lis_log (E : DEnv V) (k : Nat) (a : Option Nat) (hA : HA E k a) :
    ∀ (ls : List (Lis V)) (p : Option Nat × List (Call V)), p.1 = a →
      (ls.any (walksL E) = true → walker E k = true) →
      ls.foldl (pinvoke E k false) p =
        (if ls.any (walksL E) then (bstep E k a).1 else a, p.2 ++ lisLog E k (dAt E k) false ls)
  | [], p, hp, _ => by simp [lisLog, ← hp]
  | l :: ls, p, hp, hwk => by
    have ih : ∀ q, (ls.any (walksL E) = true → walker E k = true) →
        ls.foldl (pinvoke E k false) (a, q) =
        (if ls.any (walksL E) then (bstep E k a).1 else a, q ++ lisLog E k (dAt E k) false ls) :=
      fun q hq => lis_log E k a hA ls (a, q) rfl hq
    have ha : ∀ q, ls.foldl (pinvoke E k false) ((bstep E k a).1, q) =
        ((bstep E k a).1, q ++ lisLog E k (dAt E k) true ls) := fun q => lis_after_log E k a ls (_, q) rfl
    obtain ⟨p1, p2⟩ := p
    simp only at hp
    subst hp
    rw [List.foldl_cons]
    cases l with
    | native t c h =>
      simp only [List.any_cons, walksL, Bool.false_or] at hwk ⊢
      rw [pinvoke_native, ih _ hwk]
      simp only [lisLog, List.append_assoc]
    | managed t c h =>
      rw [pinvoke_managed]
      simp only [lisLog]
      by_cases ht : (t == E.type && c == false) = true
      · have hwl : walksL E (.managed t c h) = true := by
          simp only [walksL]; simp at ht ⊢; exact ht
        have hw : walker E k = true := hwk (by simp [hwl])
        rw [ite_eq_left ht, ite_eq_left ht, ha, bstep_dAt E k p1 hA hw]
        simp [hwl]
      · have hwl : walksL E (.managed t c h) = false := by
          simp only [walksL]; simp at ht ⊢; cases c <;> simp_all
        simp only [List.any_cons, hwl, Bool.false_or] at hwk ⊢
        rw [ite_eq_right ht, ite_eq_right ht, ih _ hwk]
    | root t =>
      rw [pinvoke_root]
      simp only [lisLog]
      by_cases ht : (t == E.type) = true
      · have hwl : walksL E (.root t) = true := by simpa [walksL] using ht
        have hw : walker E k = true := hwk (by simp [hwl])
        rw [ite_eq_left ht, ite_eq_left ht, ha, bstep_dAt E k p1 hA hw]
        simp [hwl]
      · have hwl : walksL E (.root t) = false := by simpa [walksL] using ht
        simp only [List.any_cons, hwl, Bool.false_or] at hwk ⊢
        rw [ite_eq_right ht, ite_eq_right ht, ih _ hwk]

theorem pnode_log (E : DEnv V) (k : Nat) (p : Option Nat × List (Call V)) (h : HA E k p.1) :
    pnode E false p k = (if walker E k then (bstep E k p.1).1 else p.1,
      p.2 ++ lisLog E k (dAt E k) false (nodeLis E k)) := by
  unfold pnode nodeLis
  cases hn : E.path[k]? with
  | none =>
    have hw : walker E k = false := by simp [walker, hn]
    simp [hw, lisLog]
  | some n =>
    have hw : walker E k = n.listeners.any (walksL E) := by simp [walker, hn]
    simp only
    rw [lis_log E k p.1 h n.listeners p rfl (fun x => by rw [hw]; exact x), hw]

theorem bubble_log (E : DEnv V) : ∀ (m : Nat) (p : Option Nat × List (Call V)), HA E 0 p.1 →
    ∃ a, HA E m a ∧ (List.range m).foldl (pnode E false) p =
      (a, p.2 ++ (List.range m).flatMap (fun j => lisLog E j (dAt E j) false (nodeLis E j)))
  | 0, p, h => ⟨p.1, h, by simp⟩
  | m + 1, p, h => by
    obtain ⟨a, ha, he⟩ := bubble_log E m p h
    refine ⟨_, HA_succ E m a ha, ?_⟩
    rw [List.range_succ, List.foldl_append, he]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [pnode_log E m _ ha]
    simp

/-- The calls of the dispatch without `stopPropagation()`, in the terms of the algorithm: the
    listeners of every node in both phases, with the delegated calls `dAt` of DispatchDelegated. -/
theorem algo_log (E : DEnv V) (hs : ∀ h, E.stops h = false) (bubbles : Bool) :
    (domDispatch E bubbles).log = logWith E (dAt E) bubbles := by
  rw [(nostop_eq_plan E hs bubbles).1]
  unfold pdispatch logWith
  rw [fold_cap E _ (none, [])]
  have hb : bubbleNodes E bubbles = List.range (if bubbles then E.path.length else 1) := by
    unfold bubbleNodes; cases bubbles <;> rfl
  rw [hb]
  obtain ⟨a, _, he⟩ := bubble_log E (if bubbles then E.path.length else 1) (none, _ ++ _)
    (fun j h1 h2 => by omega)
  rw [he]
  simp

theorem dcall_node (E : DEnv V) {b i : Nat} {c : Call V} (h : dcall E b i = some c) : c.node = i := by
  unfold dcall at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · simp at h
    · simp at h
  · simp at h

/-- The delegated calls that the requirements call for at a boundary, without those that step 7.b
    leaves out, are those that DispatchDelegated makes. -/
theorem rdAt_filter (E : DEnv V) (j : Nat) :
    (rdAt E j).filter (fun c => !skipped E c) = dAt E j := by
  unfold rdAt dAt
  rw [List.filter_filterMap]
  apply fm_congr
  intro i _
  unfold walkedBy
  cases hb : bnd E i with
  | none => simp
  | some j' =>
    by_cases hj : j' = j
    · subst hj
      cases hd : dcall E j' i with
      | none => simp
      | some c =>
        have h1 := dcall_spec E hd
        have h2 := dcall_node E hd
        simp only [ite_true, Option.filter, skipped, h1.1, h1.2.1, h2]
        by_cases hG : isGlobal E j' = true <;> by_cases hW : innerWalker E i = true <;> simp [hG, hW]
    · have : (some j' = some j) = False := by simp [hj]
      simp [hj]

theorem capLis_filter (E : DEnv V) (j : Nat) (p : Call V → Bool)
    (hp : ∀ c : Call V, c.kind ≠ .delegated → p c = true) :
    ∀ ls : List (Lis V), (capLis E j ls).filter p = capLis E j ls
  | [] => rfl
  | .native t c h :: ls => by
    simp only [capLis, List.filter_append, capLis_filter E j p hp ls]
    split <;> simp [hp]
  | .managed t c h :: ls => by
    simp only [capLis, List.filter_append, capLis_filter E j p hp ls]
    split <;> simp [hp]
  | .root _ :: ls => capLis_filter E j p hp ls

theorem lisLog_filter (E : DEnv V) (j : Nat) (D : List (Call V)) (p : Call V → Bool)
    (hp : ∀ c : Call V, c.kind ≠ .delegated → p c = true) :
    ∀ (w : Bool) (ls : List (Lis V)), (lisLog E j D w ls).filter p = lisLog E j (D.filter p) w ls
  | _, [] => rfl
  | w, .native t c h :: ls => by
    simp only [lisLog, List.filter_append, lisLog_filter E j D p hp w ls]
    split <;> simp [hp]
  | w, .managed t c h :: ls => by
    simp only [lisLog]
    split
    · simp only [List.filter_append, lisLog_filter E j D p hp true ls]
      cases w <;> simp [hp]
    · exact lisLog_filter E j D p hp w ls
  | w, .root t :: ls => by
    simp only [lisLog]
    split
    · simp only [List.filter_append, lisLog_filter E j D p hp true ls]
      cases w <;> simp
    · exact lisLog_filter E j D p hp w ls

theorem logWith_filter (E : DEnv V) (D : Nat → List (Call V)) (p : Call V → Bool)
    (hp : ∀ c : Call V, c.kind ≠ .delegated → p c = true) (bubbles : Bool) :
    (logWith E D bubbles).filter p = logWith E (fun j => (D j).filter p) bubbles := by
  unfold logWith
  rw [List.filter_append, List.filter_flatMap, List.filter_flatMap]
  congr 1
  · congr 1; funext j; exact capLis_filter E j p hp _
  · congr 1; funext j; exact lisLog_filter E j (D j) p hp false _

theorem noStop_of (E : DEnv V) (hs : ∀ h, E.stops h = false) : noStop E = E := by
  cases E with
  | mk path type stops =>
    simp only [noStop, DEnv.mk.injEq, true_and]
    funext h; exact (hs h).symm

/-- **The whole log without stopPropagation, on every path, with the calls that step 7.b leaves
    out** (sec-event-delegation-requirements, sec-dispatchdelegated step 7.b): on every event path
    (any number of delegation roots, nested applications, `body` as a mount target, native and
    managed listeners of both phases and of any number on every node, the special elements,
    `disabled` elements, the global nodes), when no handler stops propagation, the calls of the
    dispatch are the log that the requirements call for without the delegated calls that a global
    boundary leaves out after an inner boundary handled the event (`skipped`). -/
theorem full_log_skip (E : DEnv V) (hs : ∀ h, E.stops h = false) (bubbles : Bool) :
    (domDispatch E bubbles).log = (rlog E bubbles).filter (fun c => !skipped E c) := by
  rw [rlog, noStop_of E hs, logWith_filter E _ _ (fun c hc => by simp [skipped, hc]),
    algo_log E hs]
  congr 1
  funext j
  exact (rdAt_filter E j).symm

theorem rdAt_eq (E : DEnv V) (hg : NoGlobalSkip E) (j : Nat) : rdAt E j = dAt E j := by
  rw [← rdAt_filter E j, List.filter_eq_self.mpr]
  intro c hc
  unfold rdAt at hc
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hc
  split at hi
  · rename_i hb
    have h1 := dcall_spec E hi
    have h2 := dcall_node E hi
    simp only [skipped, h1.1, h1.2.1, h2, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
      Bool.and_eq_false_iff]
    cases hG : isGlobal E j
    · exact .inl rfl
    · cases hW : innerWalker E i
      · exact .inr rfl
      · rw [hg i j hb hG hW] at hi; cases hi
  · cases hi

/-- `NoGlobalSkip` as a test on the nodes of the path (sec-dispatchdelegated step 7.b), for the
    generated tests. -/
def noGlobalSkipB (E : DEnv V) : Bool :=
  (List.range E.path.length).all (fun i => match bnd E i with
    | some j => !(isGlobal E j && innerWalker E i) || (dcall E j i).isNone
    | none => true)

theorem noGlobalSkipB_spec (E : DEnv V) (h : noGlobalSkipB E = true) : NoGlobalSkip E := by
  intro i j hb hG hW
  obtain ⟨hwj, hij, _⟩ := (bnd_spec E i j).mp hb
  have hj := walker_lt E hwj
  unfold noGlobalSkipB at h
  rw [List.all_eq_true] at h
  have := h i (by simp only [List.mem_range]; omega)
  rw [hb] at this
  simp only [hG, hW, Bool.and_self, Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] at this
  exact this

/-- **The whole log without stopPropagation, on every path** (sec-event-delegation-requirements:
    event.delegate.capture-first, event.delegate.path-order, event.delegate.nested-roots,
    event.delegate.after-native, event.delegate.root-listener-order,
    event.delegate.managed-boundary, event.delegate.same-node, event.delegate.disabled,
    event.delegate.bubbles-only, event.special.after-delegated): on every event path on which no
    delegated handler is left out by step 7.b (`NoGlobalSkip`), when no handler stops propagation,
    the calls of the dispatch are exactly the log that the requirements call for. -/
theorem full_log_nostop (E : DEnv V) (hs : ∀ h, E.stops h = false) (hg : NoGlobalSkip E)
    (bubbles : Bool) : (domDispatch E bubbles).log = rlog E bubbles := by
  rw [rlog, noStop_of E hs, algo_log E hs]
  congr 1
  funext j
  exact (rdAt_eq E hg j).symm

theorem rlog_noStop (E : DEnv V) (bubbles : Bool) : rlog (noStop E) bubbles = rlog E bubbles := rfl

/-- **The whole log with stopPropagation, on every path** (event.delegate.stop,
    event.delegate.native-stop, event.delegate.stop-managed): on every path on which no delegated
    handler is left out by step 7.b, either no handler that runs stops propagation and the calls are
    `rlog`; or the calls are `rlog` up to and including the first call `c` of a handler that stops
    propagation, after which only calls made by listeners of the node of `c`, in its phase, follow
    (`at_` is the node whose listener makes the call: the remaining listeners of that node, as the
    DOM requires for `stopPropagation()`; when a managed listener of that node runs
    DispatchDelegated, these include delegated handlers of nodes below it). -/
theorem full_log (E : DEnv V) (hg : NoGlobalSkip E) (bubbles : Bool) :
    ((domDispatch E bubbles).log = rlog E bubbles ∧
        ∀ d ∈ (domDispatch E bubbles).log, E.stops d.h = false) ∨
    ∃ A c B B', (domDispatch E bubbles).log = A ++ c :: B ∧ rlog E bubbles = A ++ c :: B' ∧
      E.stops c.h = true ∧ (∀ d ∈ A, E.stops d.h = false) ∧
      ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture := by
  have hn : (domDispatch (noStop E) bubbles).log = rlog E bubbles := by
    rw [full_log_nostop (noStop E) (fun _ => rfl) hg, rlog_noStop]
  rw [← hn]
  exact stop_prefix E bubbles

/-- **The whole log with stopPropagation and stopImmediatePropagation** (event.delegate.stop): for
    the extended dispatch, on every path on which no delegated handler is left out by step 7.b,
    when no handler throws or no node has a bubble-phase managed listener of the type, either no
    handler that runs stops propagation and the calls are `rlog`, or they are `rlog` up to and
    including the first call `c` of a handler that calls `stopPropagation()` or
    `stopImmediatePropagation()`, then only calls made by listeners of the node of `c` in its
    phase, and none when it called `stopImmediatePropagation()`. -/
theorem full_log_imm (X : XEnv V) (hg : NoGlobalSkip X.E) (hS : NoThrow X ∨ NoManagedBubble X)
    (bubbles : Bool) :
    ((xDispatch X bubbles).base.log = rlog X.E bubbles ∧
        ∀ d ∈ (xDispatch X bubbles).base.log, X.stopsOf d.h = false) ∨
    ∃ A c B B', (xDispatch X bubbles).base.log = A ++ c :: B ∧ rlog X.E bubbles = A ++ c :: B' ∧
      X.stopsOf c.h = true ∧ (∀ d ∈ A, X.stopsOf d.h = false) ∧ (X.imm c.h = true → B = []) ∧
      ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture := by
  have hn : (domDispatch (noStop X.E) bubbles).log = rlog X.E bubbles := by
    rw [full_log_nostop (noStop X.E) (fun _ => rfl) hg, rlog_noStop]
  rw [← hn]
  exact imm_stop_prefix X hS bubbles

/-! ## Two departures from the requirements -/

/-- **A walk entered with the stop propagation flag set runs at most one delegated handler**
    (steps 1, 2 and 13.c of sec-dispatchdelegated): when DispatchDelegated starts with the flag
    already set (by a native listener or a managed listener of the same node, which do not stop the
    other listeners of their node) and the walk was not stopped at this boundary, it calls at most
    one handler, that of the node where the walk starts. -/
theorem stopped_entry_one (E : DEnv V) (b : Nat) (st : DSt V) (hs : st.stop = true) :
    ∃ l, (ddel E b st).log = st.log ++ l ∧ l.length ≤ 1 := by
  have hw : ∀ (is : List Nat) (st : DSt V), st.stop = true →
      ∃ l, (walk E b is st).log = st.log ++ l ∧ l.length ≤ 1 := by
    intro is st hst
    cases is with
    | nil => exact ⟨[], by simp [walk], by simp⟩
    | cons i is =>
      have hws : (wstep E b i st).stop = true ∧ ∃ l, (wstep E b i st).log = st.log ++ l ∧
          l.length ≤ 1 := by
        unfold wstep
        split
        · split
          · split
            · exact ⟨by simp [callH, hst], _, rfl, by simp⟩
            · exact ⟨hst, [], by simp, by simp⟩
          · exact ⟨hst, [], by simp, by simp⟩
        · exact ⟨hst, [], by simp, by simp⟩
      simp only [walk, hws.1, ite_true]
      exact hws.2
  have hg : ∀ (was : Bool) (st : DSt V) (s : Nat), st.stop = true →
      ∃ l, (ddelGo E b was st s).log = st.log ++ l ∧ l.length ≤ 1 := by
    intro was st s hst
    unfold ddelGo
    split
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨l, hl, hl1⟩ := hw (List.range' s (b - s)) st hst
      refine ⟨l, ?_, hl1⟩
      simp only
      split <;> simpa using hl
  have he : (ddelEntry st).stop = true := by rw [ddelEntry_stop]; exact hs
  have hel : (ddelEntry st).log = st.log := ddelEntry_log st
  unfold ddel
  split
  · exact ⟨[], by simp, by simp⟩
  · split
    · rw [← hel]; exact hg _ _ _ he
    · split
      · exact ⟨[], by simp [hel], by simp⟩
      · rw [← hel]; exact hg _ _ _ he

/-- The path of `native_stop_example` (event.delegate.managed-boundary): the target with the
    delegated handler `1`, its parent with
    the delegated handler `2`, their parent N with a native listener `3` (which stops propagation)
    added before a managed listener `4`, then the mount target. -/
def nsPath : List (DNode Nat) :=
  [⟨[], [("c", 1)], false, false⟩, ⟨[], [("c", 2)], false, false⟩,
   ⟨[.native "c" false 3, .managed "c" false 4], [], false, false⟩, ⟨[.root "c"], [], false, false⟩]

/-- The dispatch of `native_stop_example`: the native listener `3` stops propagation
    (event.delegate.native-stop). -/
def nsEnv : DEnv Nat := ⟨nsPath, "c", fun h => h == 3⟩

/-- **A native listener that stops propagation before a managed listener of its node**
    (event.delegate.managed-boundary, event.delegate.native-stop): the dispatch calls the native
    listener, the delegated handler of the target and the managed listener, but not the delegated
    handler of the node between the target and N. event.delegate.managed-boundary requires both
    delegated handlers before the managed listener's handler; event.delegate.native-stop does not
    make a stop by a listener of N keep the handlers of the nodes below N from running. Without the
    stop, the requirements' log is native, both delegated handlers, then the managed listener. -/
theorem native_stop_example :
    (domDispatch nsEnv true).log.map (·.h) = [3, 1, 4] ∧
      (rlog nsEnv true).map (·.h) = [3, 1, 2, 4] := by
  constructor <;> decide

/-- The path of `global_skip_example` (event.delegate.nested-roots): an element of an inner
    application (delegated handler `1`)
    mounted into an element E2 of an outer application (delegated handler `2`) that user code moved
    to `body`, out of the mount target of the outer application: E2 has the delegation listener of
    the inner application; then `body`, and `document` with the delegation listener of every
    application (a global node). -/
def gsPath : List (DNode Nat) :=
  [⟨[], [("c", 1)], false, false⟩, ⟨[.root "c"], [("c", 2)], false, false⟩,
   ⟨[], [], false, false⟩, ⟨[.root "c"], [], false, true⟩]

/-- The dispatch of `global_skip_example`: no handler stops propagation
    (event.delegate.outside-root). -/
def gsEnv : DEnv Nat := ⟨gsPath, "c", fun _ => false⟩

/-- **The delegated handler of a moved element inside which an application is mounted never runs**
    (event.delegate.outside-root, event.delegate.nested-roots, sec-dispatchdelegated step 7.b): a
    click on the element of the inner application runs its handler, but not the handler of E2,
    although no handler stops propagation and E2 is on the path; the log that the requirements call
    for (`rlog`, which makes no exception for a global boundary) has both, and the handler of E2 is
    the call that step 7.b leaves out (`skipped`), so the path does not satisfy `NoGlobalSkip`;
    without the inner application (E2 has no delegation listener), the document's listener runs
    it. -/
theorem global_skip_example :
    (domDispatch gsEnv true).log.map (·.h) = [1] ∧
      (rlog gsEnv true).map (·.h) = [1, 2] ∧
      ((rlog gsEnv true).filter (skipped gsEnv)).map (·.h) = [2] ∧
      ¬ NoGlobalSkip gsEnv ∧
      (domDispatch ⟨[⟨[], [("c", 1)], false, false⟩, ⟨[], [("c", 2)], false, false⟩,
        ⟨[], [], false, false⟩, ⟨[.root "c"], [], false, true⟩], "c", fun _ => false⟩ true).log.map
        (·.h) = [1, 2] := by
  refine ⟨by decide, by decide, by decide, fun h => ?_, by decide⟩
  have := h 1 3 (by decide) (by decide) (by decide)
  revert this
  decide

end SvelteRender.Rows1112All
