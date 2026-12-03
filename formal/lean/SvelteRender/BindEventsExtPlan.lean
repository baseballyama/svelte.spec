/-
  Annex D.6 (SvelteRender), bindings and events, extended: which delegated handlers a dispatch
  without `stopPropagation()` runs, on every event path (chapter 12, sec-event-delegation).

  `nostop_eq_plan` (`SvelteRender/BindEventsExtDispatch.lean`) only removes the stop branches of
  `domDispatch`. This file states the result in the terms of the requirements, independently of the
  steps of DispatchDelegated: `dplan` lists, for each node of the path from the target outwards, the
  delegated handler that runs, with the boundary that runs it, the nearest node outside it with a
  delegation listener or a bubble-phase managed listener of the type (event.delegate.path-order,
  event.delegate.nested-roots), except for a disabled element that is not the target
  (event.delegate.disabled) and for the nodes that a global boundary skips (step 7.b of
  DispatchDelegated). Theorems:

  * `nostop_delegs`: the delegated calls of `domDispatch` are exactly `dplan`, on any path (any
    number of delegation roots, `body` as a mount target, native and managed listeners in both
    phases on any node, disabled elements, global nodes), when no handler stops propagation;
  * `nostop_all_delegated`: when every delegated handler of the path is reached, each runs once,
    in path order, which is what `dispatch` (`SvelteRender/Events.lean`) runs without
    `stopPropagation()` (`dispatch_all`);
  * `nostop_managed_boundary` (event.delegate.managed-boundary, event.delegate.same-node): the
    delegated calls before a bubble-phase managed listener's call are those whose boundary is at or
    inside its node, and those after it have their boundary outside it.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-ext.
-/
import SvelteRender.BindEventsExtDispatch

namespace SvelteRender.BindEventsExt

open SvelteRender.BindEvents

variable {V : Type}

/-! ## The delegated handlers that the requirements call for -/

/-- Whether a listener runs DispatchDelegated in the bubble phase: the delegation listener of a
    delegation root (sec-createdelegationroot step 2.a.i) or a bubble-phase managed listener
    (step 1.a of sec-addmanagedlistener) of the event type. -/
def walksL (E : DEnv V) : Lis V → Bool
  | .native .. => false
  | .managed t c _ => t == E.type && !c
  | .root t => t == E.type

/-- Whether the node `j` of the path has such a listener, so that a bubbling event runs
    DispatchDelegated with `j` as boundary (sec-dispatchdelegated). -/
def walker (E : DEnv V) (j : Nat) : Bool :=
  match E.path[j]? with
  | some n => n.listeners.any (walksL E)
  | none => false

/-- The boundary whose DispatchDelegated reaches the node `i` (event.delegate.path-order,
    event.delegate.nested-roots, event.delegate.managed-boundary): the nearest node outside `i`
    with a delegation listener or a bubble-phase managed listener of the type. -/
def bnd (E : DEnv V) (i : Nat) : Option Nat :=
  (List.range' (i + 1) (E.path.length - (i + 1))).find? (walker E)

/-- Whether a node outside the target and at most `i` runs DispatchDelegated, which sets
    [[DelegationHandledAt]] (step 14 of sec-dispatchdelegated). -/
def innerWalker (E : DEnv V) (i : Nat) : Bool := (List.range' 1 i).any (walker E)

/-- The boundary at which the delegated handler of the node `i` runs, if any: `bnd`, unless it is
    the global document or the global object and an inner boundary already handled the event
    (step 7.b of sec-dispatchdelegated). -/
def walkedBy (E : DEnv V) (i : Nat) : Option Nat :=
  match bnd E i with
  | some j => if !isGlobal E j || !innerWalker E i then some j else none
  | none => none

/-- The delegated calls of a bubbling dispatch without `stopPropagation()`, in the terms of the
    requirements: the delegated handler of each node of the path, from the target outwards
    (event.delegate.path-order), at most once, run by its boundary (`walkedBy`), except for a
    disabled element that is not the target (event.delegate.disabled, `dcall`). -/
def dplan (E : DEnv V) : List (Call V) :=
  (List.range E.path.length).filterMap fun i => (walkedBy E i).bind fun j => dcall E j i

/-! ## Facts about boundaries -/

theorem walker_lt (E : DEnv V) {j : Nat} (h : walker E j = true) : j < E.path.length := by
  unfold walker at h
  cases hj : E.path[j]? with
  | none => rw [hj] at h; simp at h
  | some n => exact (List.getElem?_eq_some_iff.mp hj).1

theorem bnd_spec (E : DEnv V) (i j : Nat) :
    bnd E i = some j ↔ walker E j = true ∧ i < j ∧ ∀ k, i < k → k < j → walker E k = false := by
  unfold bnd
  rw [List.find?_range'_eq_some]
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [List.mem_range'_1] at h2
    exact ⟨h1, by omega, fun k a b => by simpa using h3 k (by omega) b⟩
  · rintro ⟨h1, h2, h3⟩
    have := walker_lt E h1
    refine ⟨h1, by simp only [List.mem_range'_1]; omega, fun k a b => by simpa using h3 k (by omega) b⟩

theorem bnd_le (E : DEnv V) {i j w : Nat} (h : bnd E i = some j) (hw : walker E w = true)
    (hiw : i < w) : j ≤ w := by
  obtain ⟨_, _, h3⟩ := (bnd_spec E i j).mp h
  rcases Nat.lt_or_ge w j with hc | hc
  · have := h3 w hiw hc
    rw [hw] at this; cases this
  · exact hc

theorem walkedBy_spec (E : DEnv V) {i j : Nat} (h : walkedBy E i = some j) :
    bnd E i = some j := by
  unfold walkedBy at h
  split at h
  · rename_i j' hj; split at h <;> simp_all
  · simp at h

theorem dcall_spec (E : DEnv V) {b i : Nat} {c : Call V} (h : dcall E b i = some c) :
    c.kind = .delegated ∧ c.at_ = b ∧ c.capture = false := by
  unfold dcall at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl⟩
      · simp at h
    · simp at h
  · simp at h

theorem delegs_dcalls (E : DEnv V) (b : Nat) (is : List Nat) :
    delegs (is.filterMap (dcall E b)) = is.filterMap (dcall E b) := by
  unfold delegs
  rw [List.filter_eq_self]
  intro c hc
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hc
  simp [(dcall_spec E hi).1]

/-! ## The bubble phase without stopPropagation -/

/-- The order of the calls that event.delegate.managed-boundary and event.delegate.same-node
    require between a bubble-phase managed listener and the delegated handlers: a managed listener's
    call precedes only delegated calls whose boundary is outside its node, and a delegated call
    precedes only managed listener calls at its boundary or outside it. -/
def BOrd (x y : Call V) : Prop :=
  (x.kind = .managed → x.capture = false → y.kind = .delegated → x.node < y.at_) ∧
    (x.kind = .delegated → y.kind = .managed → y.capture = false → x.at_ ≤ y.node)

/-- What the listeners of the node `k` add: calls ordered by `BOrd`, delegated calls with the
    boundary `k`, managed listener calls of the bubble phase at `k`. -/
def SegOK (k : Nat) (seg : List (Call V)) : Prop :=
  seg.Pairwise BOrd ∧ ∀ x ∈ seg, (x.kind = .delegated → x.at_ = k) ∧
    (x.kind = .managed → x.capture = false → x.node = k)

theorem pairwise_quiet {l : List (Call V)}
    (h : ∀ x ∈ l, x.kind ≠ .delegated ∧ (x.kind = .managed → x.capture = false → False)) :
    l.Pairwise BOrd := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons (fun y _ => ⟨fun a b _ => ((h x (.head _)).2 a b).elim,
      fun a => ((h x (.head _)).1 a).elim⟩) (ih fun y hy => h y (.tail _ hy))

theorem bstep_cases (E : DEnv V) (k : Nat) (a : Option Nat) :
    bstep E k a = (a, []) ∨ (bstep E k a).1 = some k := by
  cases a with
  | none =>
    simp only [bstep]
    split
    · rename_i h; simp only [beq_iff_eq] at h; left; rfl
    · right; rfl
  | some a =>
    simp only [bstep]
    split
    · right; rfl
    · split <;> split <;> first | (left; rfl) | (right; rfl)

theorem bstep_idem (E : DEnv V) (k : Nat) (a : Option Nat) :
    bstep E k (bstep E k a).1 = ((bstep E k a).1, []) := by
  rcases bstep_cases E k a with h | h
  · rw [h]; exact h
  · rw [h]
    simp only [bstep]
    split <;> simp

/-- After the first walker of the node `k`, its other listeners add no delegated call. -/
theorem lis_after (E : DEnv V) (k : Nat) (a : Option Nat) :
    ∀ (ls : List (Lis V)) (p : Option Nat × List (Call V)), p.1 = (bstep E k a).1 →
      ∃ seg, ls.foldl (pinvoke E k false) p = (p.1, p.2 ++ seg) ∧
        ∀ x ∈ seg, x.kind ≠ .delegated ∧ (x.kind = .managed → x.capture = false → x.node = k)
  | [], p, _ => ⟨[], by simp⟩
  | l :: ls, p, hp => by
    have step : ∃ s1, pinvoke E k false p l = (p.1, p.2 ++ s1) ∧
        ∀ x ∈ s1, x.kind ≠ .delegated ∧ (x.kind = .managed → x.capture = false → x.node = k) := by
      cases l with
      | native t c h =>
        simp only [pinvoke]
        split
        · exact ⟨[⟨h, k, k, .native, c⟩], rfl, by simp⟩
        · exact ⟨[], by simp, by simp⟩
      | managed t c h =>
        simp only [pinvoke]
        split
        · cases c with
          | true => exact ⟨[⟨h, k, k, .managed, true⟩], rfl, by simp⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false, hp, bstep_idem]
            exact ⟨[⟨h, k, k, .managed, false⟩], by simp, by simp⟩
        · exact ⟨[], by simp, by simp⟩
      | root t =>
        simp only [pinvoke]
        split
        · simp only [hp, bstep_idem]; exact ⟨[], by simp, by simp⟩
        · exact ⟨[], by simp, by simp⟩
    obtain ⟨s1, h1, h1'⟩ := step
    obtain ⟨s2, h2, h2'⟩ := lis_after E k a ls (pinvoke E k false p l) (by rw [h1]; exact hp)
    refine ⟨s1 ++ s2, ?_, ?_⟩
    · rw [List.foldl_cons, h2, h1]; simp
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h1' x hx
      · exact h2' x hx

theorem pairwise_of_all {l : List (Call V)} (h : ∀ x ∈ l, ∀ y ∈ l, BOrd x y) : l.Pairwise BOrd := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (fun y hy => h x (.head _) y (.tail _ hy))
      (ih fun a ha b hb => h a (.tail _ ha) b (.tail _ hb))

/-- The calls of a walk with the boundary `k` followed by calls that are not delegated, made by
    listeners of `k`. -/
theorem seg_walk (E : DEnv V) (k : Nat) (is : List Nat) (T : List (Call V))
    (hT : ∀ x ∈ T, x.kind ≠ .delegated ∧ (x.kind = .managed → x.capture = false → x.node = k)) :
    delegs (is.filterMap (dcall E k) ++ T) = is.filterMap (dcall E k) ∧
      SegOK k (is.filterMap (dcall E k) ++ T) := by
  have hW : ∀ x ∈ is.filterMap (dcall E k), x.kind = .delegated ∧ x.at_ = k := by
    intro x hx
    obtain ⟨_, _, hx'⟩ := List.mem_filterMap.mp hx
    exact ⟨(dcall_spec E hx').1, (dcall_spec E hx').2.1⟩
  have hd : delegs T = [] := by
    unfold delegs; rw [List.filter_eq_nil_iff]; intro x hx; simp [(hT x hx).1]
  refine ⟨by rw [delegs_append, delegs_dcalls, hd, List.append_nil], ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · apply pairwise_of_all
      intro x hx y hy
      constructor
      · intro a; rw [(hW x hx).1] at a; cases a
      · intro _ b; rw [(hW y hy).1] at b; cases b
    · apply pairwise_of_all
      intro x hx y hy
      exact ⟨fun _ _ c => ((hT y hy).1 c).elim, fun c => ((hT x hx).1 c).elim⟩
    · intro x hx y hy
      constructor
      · intro a; rw [(hW x hx).1] at a; cases a
      · intro _ b c; rw [(hW x hx).2, (hT y hy).2 b c]; exact Nat.le_refl k
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · refine ⟨fun _ => (hW x hx).2, ?_⟩
      intro a; rw [(hW x hx).1] at a; cases a
    · exact ⟨fun a => ((hT x hx).1 a).elim, (hT x hx).2⟩

/-- The listeners of the node `k` in the bubble phase: the first one that walks runs
    DispatchDelegated with the boundary `k` (`bstep`); the calls are ordered by `BOrd`. -/
theorem lis_first (E : DEnv V) (k : Nat) (a : Option Nat) :
    ∀ (ls : List (Lis V)) (p : Option Nat × List (Call V)), p.1 = a →
      ∃ seg, (ls.foldl (pinvoke E k false) p).2 = p.2 ++ seg ∧
        (ls.foldl (pinvoke E k false) p).1 = (if ls.any (walksL E) then (bstep E k a).1 else a) ∧
        delegs seg = (if ls.any (walksL E) then (bstep E k a).2.filterMap (dcall E k) else []) ∧
        SegOK k seg
  | [], p, hp => ⟨[], by simp, by simp [hp], by simp [delegs], ⟨.nil, by simp⟩⟩
  | l :: ls, p, hp => by
    -- a listener that does not walk adds at most one call, which is neither delegated nor a
    -- bubble-phase managed listener call
    have quiet : ∀ (x : Call V) (q : Option Nat × List (Call V)), q.1 = a →
        x.kind ≠ .delegated → (x.kind = .managed → x.capture = false → False) →
        ∃ seg, (ls.foldl (pinvoke E k false) (q.1, q.2 ++ [x])).2 = q.2 ++ seg ∧
          (ls.foldl (pinvoke E k false) (q.1, q.2 ++ [x])).1 =
            (if ls.any (walksL E) then (bstep E k a).1 else a) ∧
          delegs seg = (if ls.any (walksL E) then (bstep E k a).2.filterMap (dcall E k) else []) ∧
          SegOK k seg := by
      intro x q hq hx1 hx2
      obtain ⟨seg, s1, s2, s3, s4⟩ := lis_first E k a ls (q.1, q.2 ++ [x]) hq
      refine ⟨x :: seg, by rw [s1]; simp, s2, ?_, ?_⟩
      · rw [← s3]; simp [delegs, hx1]
      · refine ⟨.cons (fun y _ => ⟨fun a b _ => (hx2 a b).elim, fun a => (hx1 a).elim⟩) s4.1, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨fun a => (hx1 a).elim, fun a b => (hx2 a b).elim⟩
        · exact s4.2 y hy
    cases l with
    | native t c h =>
      simp only [List.foldl_cons, pinvoke, List.any_cons, walksL, Bool.false_or]
      split
      · exact quiet ⟨h, k, k, .native, c⟩ p hp (by simp) (by simp)
      · exact lis_first E k a ls p hp
    | managed t c h =>
      simp only [List.foldl_cons, pinvoke, List.any_cons, walksL]
      by_cases ht : (t == E.type) = true
      · cases c with
        | true =>
          simp only [ht, Bool.true_beq, Bool.false_eq_true, ite_true, ite_false,
            Bool.not_true, Bool.and_false, Bool.false_or]
          exact lis_first E k a ls p hp
        | false =>
          simp only [ht, Bool.true_and, beq_self_eq_true, Bool.false_eq_true, ite_false,
            ite_true, Bool.not_false, Bool.true_or, hp]
          obtain ⟨seg, s1, s2⟩ := lis_after E k a ls ((bstep E k a).1,
            p.2 ++ (bstep E k a).2.filterMap (dcall E k) ++ [⟨h, k, k, .managed, false⟩]) rfl
          obtain ⟨w1, w2⟩ := seg_walk E k (bstep E k a).2 (⟨h, k, k, .managed, false⟩ :: seg) (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨by simp, fun _ _ => rfl⟩
            · exact s2 x hx)
          exact ⟨_, by rw [s1]; simp, by rw [s1], w1, w2⟩
      · have hf : (t == E.type) = false := by simpa using ht
        simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false, Bool.false_or]
        exact lis_first E k a ls p hp
    | root t =>
      simp only [List.foldl_cons, pinvoke, List.any_cons, walksL]
      by_cases ht : (t == E.type) = true
      · simp only [ht, Bool.not_false, Bool.and_self, ite_true, Bool.true_or, hp]
        obtain ⟨seg, s1, s2⟩ := lis_after E k a ls ((bstep E k a).1,
          p.2 ++ (bstep E k a).2.filterMap (dcall E k)) rfl
        obtain ⟨w1, w2⟩ := seg_walk E k (bstep E k a).2 seg (fun x hx => s2 x hx)
        exact ⟨_, by rw [s1]; simp, by rw [s1], w1, w2⟩
      · have hf : (t == E.type) = false := by simpa using ht
        simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false, Bool.false_or]
        exact lis_first E k a ls p hp

theorem fm_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (.head _),
      fm_congr (fun y hy => h y (.tail _ hy))]

/-! ## The invariant of the bubble phase -/

/-- [[DelegationHandledAt]] after the bubble phase has passed the nodes before `k`: none when no
    node outside the target and before `k` walks, otherwise the last such node (step 14 of
    sec-dispatchdelegated). -/
def HA (E : DEnv V) (k : Nat) : Option Nat → Prop
  | none => ∀ j, 0 < j → j < k → walker E j = false
  | some a => 0 < a ∧ a < k ∧ walker E a = true ∧ ∀ j, a < j → j < k → walker E j = false

/-- The delegated call of the node `i` of `dplan` if its boundary is before `k`. -/
def hk (E : DEnv V) (k i : Nat) : Option (Call V) :=
  match walkedBy E i with
  | some j => if j < k then dcall E j i else none
  | none => none

/-- The invariant of the bubble phase after the nodes before `k`. -/
structure BInv (E : DEnv V) (k : Nat) (p : Option Nat × List (Call V)) : Prop where
  ha : HA E k p.1
  dl : delegs p.2 = (List.range k).filterMap (hk E k)
  pw : p.2.Pairwise BOrd
  da : ∀ x ∈ p.2, x.kind = .delegated → x.at_ < k
  mb : ∀ x ∈ p.2, x.kind = .managed → x.capture = false → x.node < k

theorem walkedBy_gt (E : DEnv V) {i j : Nat} (h : walkedBy E i = some j) :
    i < j ∧ walker E j = true := by
  obtain ⟨h1, h2, _⟩ := (bnd_spec E i j).mp (walkedBy_spec E h)
  exact ⟨h2, h1⟩

theorem hk_self (E : DEnv V) (k : Nat) : hk E (k + 1) k = none := by
  unfold hk
  split
  · rename_i j hj
    have := (walkedBy_gt E hj).1
    rw [ite_eq_right (by omega)]
  · rfl

theorem hk_same (E : DEnv V) {k i : Nat} (h : ∀ j, walkedBy E i = some j → j ≠ k) :
    hk E (k + 1) i = hk E k i := by
  unfold hk
  split
  · rename_i j hj
    have := h j hj
    by_cases hl : j < k
    · rw [ite_eq_left hl, ite_eq_left (by omega)]
    · rw [ite_eq_right hl, ite_eq_right (by omega)]
  · rfl

theorem HA_succ (E : DEnv V) (k : Nat) (a : Option Nat) (h : HA E k a) :
    HA E (k + 1) (if walker E k then (bstep E k a).1 else a) := by
  by_cases hw : walker E k = true
  · rw [ite_eq_left hw]
    by_cases hk0 : k = 0
    · subst hk0
      cases a with
      | none => intro j h1 h2; omega
      | some a => exact absurd h.2.1 (by omega)
    · have : (bstep E k a).1 = some k := by
        cases a with
        | none =>
          simp only [bstep]
          rw [ite_eq_right (by simp; omega)]
        | some a' =>
          have ha := h.2.1
          simp only [bstep]
          by_cases hg : isGlobal E k = true
          · simp [hg]
          · simp [hg, Nat.le_of_lt ha, Nat.ne_of_lt ha]
      rw [this]
      exact ⟨by omega, by omega, hw, fun j h1 h2 => by omega⟩
  · have hw' : walker E k = false := by simpa using hw
    rw [ite_eq_right hw]
    cases a with
    | none =>
      intro j h1 h2
      rcases Nat.lt_or_ge j k with hj | hj
      · exact h j h1 hj
      · rw [show j = k by omega]; exact hw'
    | some a =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨h1, by omega, h3, fun j hj1 hj2 => ?_⟩
      rcases Nat.lt_or_ge j k with hj | hj
      · exact h4 j hj1 hj
      · rw [show j = k by omega]; exact hw'

theorem range_split (a k : Nat) (h : a ≤ k) : List.range k = List.range a ++ List.range' a (k - a) := by
  rw [List.range_eq_range', List.range_eq_range']
  have := @List.range'_append_1 0 a (k - a)
  simp only [Nat.zero_add] at this
  rw [this, show a + (k - a) = k by omega]

theorem plan_step (E : DEnv V) (k : Nat) (a : Option Nat) (h : HA E k a) :
    (List.range (k + 1)).filterMap (hk E (k + 1)) =
      (List.range k).filterMap (hk E k) ++
        (if walker E k then (bstep E k a).2.filterMap (dcall E k) else []) := by
  rw [List.range_succ, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, hk_self, List.append_nil]
  by_cases hw : walker E k = true
  · rw [ite_eq_left hw]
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
      have h1 : (List.range k).filterMap (hk E (k + 1)) = (List.range k).filterMap (dcall E k) := by
        apply fm_congr
        intro i hi
        simp only [List.mem_range] at hi
        simp [hk, hall i hi]
      have h2 : (List.range k).filterMap (hk E k) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro i hi
        simp only [List.mem_range] at hi
        simp [hk, hall i hi]
      have h3 : (bstep E k none).2 = List.range k := by
        simp only [bstep]
        split
        · rename_i hk0; simp only [beq_iff_eq] at hk0; subst hk0; rfl
        · simp [List.range_eq_range']
      rw [h1, h2, h3, List.nil_append]
    | some a' =>
      obtain ⟨ha0, hak, haw, hno⟩ := h
      rw [range_split a' k (by omega), List.filterMap_append, List.filterMap_append]
      have hlow : (List.range a').filterMap (hk E (k + 1)) = (List.range a').filterMap (hk E k) := by
        apply fm_congr
        intro i hi
        simp only [List.mem_range] at hi
        apply hk_same
        intro j hj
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
      have hm2 : (List.range' a' (k - a')).filterMap (hk E k) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro i hi
        simp only [List.mem_range'_1] at hi
        simp only [hk, hmid i hi.1 (by omega)]
        cases isGlobal E k <;> simp
      rw [hlow, hm2, List.append_nil]
      congr 1
      by_cases hg : isGlobal E k = true
      · simp only [bstep, hg, ite_true, List.filterMap_nil]
        rw [List.filterMap_eq_nil_iff]
        intro i hi
        simp only [List.mem_range'_1] at hi
        simp [hk, hmid i hi.1 (by omega), hg]
      · have e1 : a' ≤ k := by omega
        have e2 : (a' == k) = false := by simp; omega
        simp only [bstep, hg, e1, e2, ite_true, Bool.false_eq_true, ite_false]
        apply fm_congr
        intro i hi
        simp only [List.mem_range'_1] at hi
        simp [hk, hmid i hi.1 (by omega), hg]
  · have hw' : walker E k = false := by simpa using hw
    rw [ite_eq_right hw, List.append_nil]
    apply fm_congr
    intro i _
    apply hk_same
    intro j hj hjk
    subst hjk
    rw [(walkedBy_gt E hj).2] at hw'
    cases hw'

theorem pnode_inv (E : DEnv V) (k : Nat) (p : Option Nat × List (Call V)) (hI : BInv E k p) :
    BInv E (k + 1) (pnode E false p k) := by
  obtain ⟨ha, dl, pw, da, mb⟩ := hI
  unfold pnode
  cases hn : E.path[k]? with
  | none =>
    have hw : walker E k = false := by simp [walker, hn]
    have := HA_succ E k p.1 ha
    rw [hw] at this
    refine ⟨this, ?_, pw, fun x hx h => by have := da x hx h; omega,
      fun x hx h1 h2 => by have := mb x hx h1 h2; omega⟩
    rw [plan_step E k p.1 ha, hw, dl]; simp
  | some n =>
    have hw : walker E k = n.listeners.any (walksL E) := by simp [walker, hn]
    obtain ⟨seg, s1, s2, s3, s4⟩ := lis_first E k p.1 n.listeners p rfl
    simp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [s2, ← hw]; exact HA_succ E k p.1 ha
    · rw [s1, delegs_append, dl, s3, plan_step E k p.1 ha, hw]
    · rw [s1, List.pairwise_append]
      refine ⟨pw, s4.1, fun x hx y hy => ⟨fun a b c => ?_, fun a b c => ?_⟩⟩
      · rw [(s4.2 y hy).1 c]; exact mb x hx a b
      · rw [(s4.2 y hy).2 b c]; exact Nat.le_of_lt (da x hx a)
    · intro x hx h
      rw [s1] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := da x hx h; omega
      · rw [(s4.2 x hx).1 h]; omega
    · intro x hx h1 h2
      rw [s1] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := mb x hx h1 h2; omega
      · rw [(s4.2 x hx).2 h1 h2]; omega

theorem bubble_inv (E : DEnv V) (p : Option Nat × List (Call V)) (h : BInv E 0 p) :
    ∀ m, BInv E m ((List.range m).foldl (pnode E false) p)
  | 0 => h
  | m + 1 => by
    rw [List.range_succ, List.foldl_append]
    exact pnode_inv E m _ (bubble_inv E p h m)

/-- The capture phase adds neither delegated calls nor calls of bubble-phase managed listeners,
    and leaves [[DelegationHandledAt]] empty. -/
theorem capture_quiet (E : DEnv V) :
    ∀ (js : List Nat) (p : Option Nat × List (Call V)),
      ∃ seg, js.foldl (pnode E true) p = (p.1, p.2 ++ seg) ∧
        ∀ x ∈ seg, x.kind ≠ .delegated ∧ (x.kind = .managed → x.capture = false → False)
  | [], p => ⟨[], by simp, by simp⟩
  | j :: js, p => by
    have hnode : ∃ seg, pnode E true p j = (p.1, p.2 ++ seg) ∧
        ∀ x ∈ seg, x.kind ≠ .delegated ∧ (x.kind = .managed → x.capture = false → False) := by
      unfold pnode
      split
      · rename_i n _
        have : ∀ (ls : List (Lis V)) (q : Option Nat × List (Call V)), ∃ seg,
            ls.foldl (pinvoke E j true) q = (q.1, q.2 ++ seg) ∧
              ∀ x ∈ seg, x.kind ≠ .delegated ∧ (x.kind = .managed → x.capture = false → False) := by
          intro ls
          induction ls with
          | nil => intro q; exact ⟨[], by simp, by simp⟩
          | cons l ls ih =>
            intro q
            have h1 : ∃ s1, pinvoke E j true q l = (q.1, q.2 ++ s1) ∧
                ∀ x ∈ s1, x.kind ≠ .delegated ∧ (x.kind = .managed → x.capture = false → False) := by
              cases l with
              | native t c h =>
                simp only [pinvoke]
                split
                · exact ⟨[⟨h, j, j, .native, c⟩], rfl, by simp⟩
                · exact ⟨[], by simp, by simp⟩
              | managed t c h =>
                simp only [pinvoke]
                split
                · rename_i hc
                  have : c = true := by simp at hc; exact hc.2
                  subst this
                  exact ⟨[⟨h, j, j, .managed, true⟩], rfl, by simp⟩
                · exact ⟨[], by simp, by simp⟩
              | root t =>
                simp only [pinvoke, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
                exact ⟨[], by simp, by simp⟩
            obtain ⟨s1, e1, f1⟩ := h1
            obtain ⟨s2, e2, f2⟩ := ih (pinvoke E j true q l)
            refine ⟨s1 ++ s2, ?_, fun x hx => ?_⟩
            · rw [List.foldl_cons, e2, e1]; simp
            · rcases List.mem_append.mp hx with hx | hx
              · exact f1 x hx
              · exact f2 x hx
        exact this n.listeners p
      · exact ⟨[], by simp, by simp⟩
    obtain ⟨s1, e1, f1⟩ := hnode
    obtain ⟨s2, e2, f2⟩ := capture_quiet E js (pnode E true p j)
    refine ⟨s1 ++ s2, ?_, fun x hx => ?_⟩
    · rw [List.foldl_cons, e2, e1]; simp
    · rcases List.mem_append.mp hx with hx | hx
      · exact f1 x hx
      · exact f2 x hx

theorem pdispatch_inv (E : DEnv V) (bubbles : Bool) :
    BInv E (if bubbles then E.path.length else 1) (pdispatch E bubbles) := by
  obtain ⟨seg, e, f⟩ := capture_quiet E (List.range E.path.length).reverse (none, [])
  have h0 : BInv E 0 ((List.range E.path.length).reverse.foldl (pnode E true) (none, [])) := by
    rw [e]
    have hd : delegs seg = [] := by
      unfold delegs; rw [List.filter_eq_nil_iff]; intro x hx; simp [(f x hx).1]
    refine ⟨fun j h1 h2 => by omega, by simp [hd], pairwise_quiet (by simpa using f),
      fun x hx h => ((f x (by simpa using hx)).1 h).elim,
      fun x hx h1 h2 => ((f x (by simpa using hx)).2 h1 h2).elim⟩
  have hb : bubbleNodes E bubbles = List.range (if bubbles then E.path.length else 1) := by
    unfold bubbleNodes; cases bubbles <;> rfl
  unfold pdispatch
  rw [hb]
  exact bubble_inv E _ h0 _

/-! ## The theorems -/

/-- **The delegated handlers of a dispatch without stopPropagation** (event.delegate.path-order,
    event.delegate.nested-roots, event.delegate.disabled, sec-dispatchdelegated step 7.b): on any
    event path (any number of delegation roots, the mount target being `body` or any other element,
    native and managed listeners of both phases on any node, `disabled` elements, the global
    document and object), when no handler stops propagation, the delegated handlers that a bubbling
    dispatch runs are exactly those of `dplan`: the handler of each node from the target outwards,
    once, run by the nearest boundary outside it, except for disabled elements other than the
    target and for the nodes a global boundary skips. -/
theorem nostop_delegs (E : DEnv V) (hs : ∀ h, E.stops h = false) :
    delegs (domDispatch E true).log = dplan E := by
  rw [(nostop_eq_plan E hs true).1, (pdispatch_inv E true).dl]
  simp only [ite_true, dplan]
  apply fm_congr
  intro i _
  unfold hk
  split
  · rename_i j hj
    rw [ite_eq_left (walker_lt E (walkedBy_gt E hj).2), hj]; rfl
  · rename_i hj; rw [hj]; rfl

theorem filterMap_range {α β : Type} (g : α → Option β) :
    ∀ l : List α, l.filterMap g = (List.range l.length).filterMap (fun i => l[i]?.bind g)
  | [] => rfl
  | x :: xs => by
    have ih := filterMap_range g xs
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.filterMap_cons, List.getElem?_cons_zero, Option.bind_some, List.filterMap_map,
      Function.comp_def, List.getElem?_cons_succ, ih]

/-- **Without stopPropagation, every delegated handler runs once, in path order**
    (event.delegate.path-order, event.delegate.nested-roots): when every node that has a
    delegated handler of the type is reached by a boundary (`walkedBy`) and is the target or not
    disabled, the delegated handlers that a bubbling dispatch runs are the delegated handlers of the
    path, from the target outwards, each once. By `dispatch_all`, this is what `dispatch`
    (`SvelteRender/Events.lean`) runs along the path when no handler stops propagation, whatever
    the number of delegation roots and the other listeners. -/
theorem nostop_all_delegated (E : DEnv V) (hs : ∀ h, E.stops h = false)
    (hr : ∀ i (hi : i < E.path.length), (E.path[i].deleg E.type).isSome = true →
      walkedBy E i ≠ none ∧ (i = 0 ∨ E.path[i].disabled = false)) :
    (delegs (domDispatch E true).log).map (·.h) = E.path.filterMap (·.deleg E.type) := by
  rw [nostop_delegs E hs, dplan, List.map_filterMap, filterMap_range (·.deleg E.type) E.path]
  apply fm_congr
  intro i hi
  simp only [List.mem_range] at hi
  rw [List.getElem?_eq_getElem hi, Option.bind_some]
  cases hd : E.path[i].deleg E.type with
  | none =>
    cases hw : walkedBy E i with
    | none => rfl
    | some j => simp [dcall, List.getElem?_eq_getElem hi, hd]
  | some h0 =>
    obtain ⟨h1, h2⟩ := hr i hi (by simp [hd])
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h1
    have hc : (i == 0 || !E.path[i].disabled) = true := by
      rcases h2 with h2 | h2 <;> simp [h2]
    simp [hj, dcall, List.getElem?_eq_getElem hi, hd, hc]

/-- **Managed listeners and delegated handlers without stopPropagation**
    (event.delegate.managed-boundary, event.delegate.same-node): on any event path, when no handler
    stops propagation, the delegated handlers that run before the call of a bubble-phase managed
    listener of a node N are run by boundaries at N or inside it, and those that run after it by
    boundaries outside N. With `nostop_delegs`, the delegated handlers of the nodes between the
    target and N (whose boundary is at most N, `bnd_le`) all run before the listener's handler, and
    those of N's ancestors after it. -/
theorem nostop_managed_boundary (E : DEnv V) (hs : ∀ h, E.stops h = false) (bubbles : Bool)
    (A B : List (Call V)) (c : Call V) (h : (domDispatch E bubbles).log = A ++ c :: B)
    (hc : c.kind = .managed) (hcap : c.capture = false) :
    (∀ d ∈ A, d.kind = .delegated → d.at_ ≤ c.node) ∧
      (∀ d ∈ B, d.kind = .delegated → c.node < d.at_) := by
  have hp := (pdispatch_inv E bubbles).pw
  rw [← (nostop_eq_plan E hs bubbles).1, h, List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨_, ⟨hcB, _⟩, hAc⟩ := hp
  exact ⟨fun d hd hk => (hAc d hd c (.head _)).2 hk hc hcap,
    fun d hd hk => (hcB d hd).1 hc hcap hk⟩

end SvelteRender.BindEventsExt
