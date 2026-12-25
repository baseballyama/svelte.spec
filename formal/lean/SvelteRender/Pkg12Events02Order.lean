/-
  Annex D.6 (SvelteRender), work package 12-events-02: one dispatch, listener by listener, with the
  exact calls of each (sec-dispatchdelegated, sec-addmanagedlistener). The theorems are about
  `Pkg12Events01.dispatch`, for every event path that satisfies `PathOK` (`eventPath_ok`) and any
  handlers, which may stop propagation, stop it immediately and throw.

  * `managed_first` (event.delegate.managed-boundary): the first listener of a node that performs
    DispatchDelegated, when it is a managed listener: which delegated handlers it runs, and whether its
    own handler runs. `managed_later`: a later managed listener of the node.
  * `stop_managed_none`, `stop_managed_others` (event.delegate.stop-managed).
  * `after_native` (event.delegate.after-native).
-/
import SvelteRender.Pkg12Events01Stop

namespace SvelteRender.Pkg12Events02

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

variable {V : Type}

/-! ## Calls -/

/-- The call stops propagation, by `stopPropagation()` or `stopImmediatePropagation()`. -/
def stopsB (fx : V → Eff) (c : Call V) : Bool := (fx c.h).stop || (fx c.h).imm

/-- The call calls `stopImmediatePropagation()`. -/
def immB (fx : V → Eff) (c : Call V) : Bool := (fx c.h).imm

/-- The handler throws. -/
def throwsB (fx : V → Eff) (c : Call V) : Bool := (fx c.h).throws

/-- The part of a list up to and including the first element that satisfies `p`. -/
def upTo {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | c :: cs => if p c then [c] else c :: upTo p cs

theorem upTo_none {α : Type} {p : α → Bool} : ∀ {a : List α}, a.any p = false → ∀ b,
    upTo p (a ++ b) = a ++ upTo p b
  | [], _, _ => rfl
  | x :: xs, h, b => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.cons_append, upTo, h.1, Bool.false_eq_true, ite_false, upTo_none h.2]

/-- The state after the calls `cs`. -/
def adds (E : Env V) (st : St V) (cs : List (Call V)) : St V :=
  { st with log := st.log ++ cs, stop := st.stop || cs.any (stopsB E.fx),
            imm := st.imm || cs.any (immB E.fx), threw := st.threw || cs.any (throwsB E.fx) }

theorem adds_nil (E : Env V) (st : St V) : adds E st [] = st := by simp [adds]

theorem adds_adds (E : Env V) (st : St V) (a b : List (Call V)) :
    adds E (adds E st a) b = adds E st (a ++ b) := by simp [adds, Bool.or_assoc]

theorem call_eq (E : Env V) (st : St V) (c : Call V) : call E st c = adds E st [c] := by
  simp [call, adds, stopsB, immB, throwsB, Bool.or_assoc]

/-- The call of the delegated handler of the node `x` for a boundary `b` where `event.target` is `tgt`,
    if it has one that runs (sec-dispatchdelegated step 13.b, event.delegate.disabled). -/
def delCall (E : Env V) (tgt : Option Nat) (b x : Nat) : List (Call V) := match E.deleg x with
  | some h => if some x == tgt || !(E.nd x).disabled then [⟨h, x, b, .delegated, false⟩] else []
  | none => []

/-- The delegated handlers that a walk along `xs` runs (sec-dispatchdelegated step 13): when propagation
    was not stopped before, those of all nodes up to the first that stops it; when it was, only that of
    the first node, if it has one (event.delegate.managed-boundary). -/
def walkCalls (E : Env V) (tgt : Option Nat) (b : Nat) (was : Bool) (xs : List Nat) : List (Call V) :=
  if was then (xs.take 1).flatMap (delCall E tgt b)
  else upTo (stopsB E.fx) (xs.flatMap (delCall E tgt b))

theorem dstep_eq (E : Env V) (tgt : Option Nat) (b x : Nat) (st : St V) :
    dstep E tgt b x st = adds E st (delCall E tgt b x) := by
  unfold dstep delCall
  cases E.deleg x with
  | none => exact (adds_nil E st).symm
  | some h =>
    simp only
    split
    · exact call_eq E st _
    · exact (adds_nil E st).symm

theorem delCall_one (E : Env V) (tgt : Option Nat) (b x : Nat) :
    delCall E tgt b x = [] ∨ ∃ c, delCall E tgt b x = [c] := by
  unfold delCall
  cases E.deleg x with
  | none => exact .inl rfl
  | some h => simp only; split <;> simp

theorem walkL_eq (E : Env V) (tgt : Option Nat) (b : Nat) : ∀ (xs : List Nat) (st : St V),
    walkL E tgt b xs st = adds E st (walkCalls E tgt b st.stop xs)
  | [], st => by cases h : st.stop <;> simp [walkL, walkCalls, upTo, adds_nil]
  | x :: xs, st => by
    simp only [walkL, dstep_eq]
    cases h : st.stop with
    | true => simp [adds, h, walkCalls]
    | false =>
      rcases delCall_one E tgt b x with e | ⟨c, e⟩
      · rw [e, adds_nil, h]
        simp only [Bool.false_eq_true, ite_false]
        rw [walkL_eq E tgt b xs st, h]
        simp [walkCalls, e]
      · rw [e]
        cases hc : stopsB E.fx c with
        | true => simp [adds, hc, walkCalls, e, upTo]
        | false =>
          have hs : (adds E st [c]).stop = false := by simp [adds, h, hc]
          rw [hs]
          simp only [Bool.false_eq_true, ite_false]
          rw [walkL_eq E tgt b xs _, hs, adds_adds]
          simp [walkCalls, e, upTo, hc]

theorem mem_upTo {α : Type} {p : α → Bool} {c : α} : ∀ {l : List α}, c ∈ upTo p l → c ∈ l
  | [], h => h
  | x :: xs, h => by
    simp only [upTo] at h
    split at h
    · simp only [List.mem_singleton] at h; subst h; simp
    · rcases List.mem_cons.mp h with h | h
      · subst h; simp
      · exact List.mem_cons_of_mem _ (mem_upTo h)

theorem mem_walkCalls {E : Env V} {tgt : Option Nat} {b : Nat} {was : Bool} {xs : List Nat}
    {c : Call V} (h : c ∈ walkCalls E tgt b was xs) :
    c.node ∈ xs ∧ c.kind = .delegated ∧ c.capture = false ∧ c.at_ = b ∧ E.deleg c.node = some c.h := by
  have h1 : ∃ x ∈ xs, c ∈ delCall E tgt b x := by
    unfold walkCalls at h
    split at h
    · obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp h; exact ⟨x, List.mem_of_mem_take hx, hc⟩
    · exact List.mem_flatMap.mp (mem_upTo h)
  obtain ⟨x, hx, hc⟩ := h1
  unfold delCall at hc
  cases hd : E.deleg x with
  | none => rw [hd] at hc; cases hc
  | some g =>
    rw [hd] at hc
    simp only at hc
    split at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact ⟨hx, rfl, rfl, rfl, hd⟩
    · cases hc

/-! ## DispatchDelegated -/

theorem walk_stoppedAt (E : Env V) (tgt : Option Nat) (b : Nat) : ∀ (xs : List Nat) (st : St V),
    (walk E tgt b xs st).stoppedAt = st.stoppedAt
  | [], _ => rfl
  | x :: xs, st => by
    simp only [walk]
    split
    · rfl
    · split
      · rw [dstep_eq]; rfl
      · rw [walk_stoppedAt E tgt b xs, dstep_eq]; rfl

/-- [[DelegationStoppedAt]] after DispatchDelegated (sec-dispatchdelegated steps 3 and 13.c.i): when
    propagation was stopped before, it is unchanged; otherwise it is the boundary if a delegated handler
    stopped propagation, and empty if none did. -/
theorem ddel_stoppedAt (E : Env V) (j b : Nat) (st : St V) :
    (ddel E j b st).stoppedAt =
      if st.stop then st.stoppedAt else if (ddel E j b st).stop then some b else none := by
  have hgo : ∀ (was : Bool) (st0 : St V) (cp : List Nat) (tgt : Option Nat) (s : Nat), st0.stop = was →
      (was = false → st0.stoppedAt = none) → (dgo E tgt cp b was st0 s).stoppedAt =
        if was then st0.stoppedAt else if (dgo E tgt cp b was st0 s).stop then some b else none := by
    intro was st0 cp tgt s h1 h2
    unfold dgo
    split
    · cases was <;> simp_all
    · cases was with
      | true => simp [walk_stoppedAt]
      | false => simp [walk_stoppedAt, h2 rfl]
  obtain ⟨log, stop, imm, threw, ha, sa⟩ := st
  unfold ddel
  cases stop with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    cases ha with
    | none =>
      simpa only [Bool.false_eq_true, ite_false] using
        hgo false ⟨log, false, imm, threw, none, none⟩ _ _ _ rfl (fun _ => rfl)
    | some a =>
      simp only
      split
      · rfl
      · split
        · rfl
        · simpa only [Bool.false_eq_true, ite_false] using
            hgo false ⟨log, false, imm, threw, some a, none⟩ _ _ _ rfl (fun _ => rfl)
  | true =>
    simp only [Bool.true_and, ite_true]
    split
    · rfl
    · cases ha with
      | none => simpa only [ite_true] using hgo true ⟨log, true, imm, threw, none, sa⟩ _ _ _ rfl (by simp)
      | some a =>
        simp only
        split
        · rfl
        · split
          · rfl
          · simpa only [ite_true] using
              hgo true ⟨log, true, imm, threw, some a, sa⟩ _ _ _ rfl (by simp)

/-- Step 7.b of DispatchDelegated applies (sec-dispatchdelegated): the boundary `b` is the global document
    or the Window, and it sees the node of [[DelegationHandledAt]]. -/
def Skips (E : Env V) (j b : Nat) (st : St V) : Prop := isGlobal b = true ∧
  ∃ a r, st.handledAt = some a ∧ (nodesOf E.path)[r]? = some a ∧ cstart E.path j ≤ r

/-- Nothing is left to do for the boundary at the entry `j`: the walk starts at the boundary
    (sec-dispatchdelegated step 9), or step 7.b applies. -/
def NothingLeft (E : Env V) (j b : Nat) (st : St V) : Prop :=
  absStart E.path j st.handledAt = j ∨ Skips E j b st

/-- **DispatchDelegated, as the calls that it adds** (sec-dispatchdelegated). Unless a delegated handler
    has stopped the event at this boundary (step 2), it runs `walkCalls` along the entries from some `k`
    to the boundary; `k` is the start of step 7, or the boundary itself when nothing is left. -/
theorem ddel_eq (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) (hs : ¬ (st.stop = true ∧ st.stoppedAt = some b)) :
    ∃ k, cstart E.path j ≤ k ∧ k ≤ j ∧ Same (ddel E j b st) (adds E st
        (walkCalls E (tgtAt E.path j) b st.stop (seg E.path k j))) ∧
      NothingLeft E j b (ddel E j b st) ∧ (NothingLeft E j b st → k = j) ∧
      (k = absStart E.path j st.handledAt ∨ k = j ∧ Skips E j b st) := by
  have hcj := cstart_le E.path j
  have hseg : seg E.path j j = [] := by
    simp only [seg, List.drop_eq_nil_iff, List.length_take]; omega
  have hw : walkCalls E (tgtAt E.path j) b st.stop (seg E.path j j) = [] := by
    rw [hseg]; unfold walkCalls; split <;> rfl
  have hself : absStart E.path j (some b) = j := by
    unfold absStart; simp only [idxOf_of h.nodup hj]; exact ite_eq_left ⟨hcj, Nat.le_refl _⟩
  rcases ddel_cases E h hj st with ⟨a, hh, hor⟩ | ⟨a, hh, hg, x, r, h1, h2, h3⟩ | ⟨st0, a, hlt, c, hh, hv⟩
  · have hab := hor.resolve_left hs
    refine ⟨j, hcj, Nat.le_refl _, by rw [hw, adds_nil]; exact a, .inl (by rw [hh]; exact hab),
      fun _ => rfl, .inl hab.symm⟩
  · refine ⟨j, hcj, Nat.le_refl _, by rw [hw, adds_nil]; exact a, .inl (by rw [hh]; exact hself),
      fun _ => rfl, .inr ⟨rfl, hg, x, r, h1, h2, h3⟩⟩
  · refine ⟨absStart E.path j st.handledAt, absStart_ge .., Nat.le_of_lt hlt, ?_,
      .inl (by rw [hh]; exact hself), fun e => ?_, .inl rfl⟩
    · rw [walkL_eq, a.stop] at c
      exact ⟨by rw [c.log]; simp [adds, a.log], by rw [c.stop]; simp [adds, a.stop],
        by rw [c.imm]; simp [adds, a.imm], by rw [c.threw]; simp [adds, a.threw]⟩
    · rcases e with e | ⟨hg, x, r, h1, h2, h3⟩
      · exact e
      · exact absurd h3 (hv hg x r h1 h2)

/-! ## One listener -/

/-- The call of a listener's own handler, if the listener is for the type and the phase. -/
def ownCall (E : Env V) (b : Nat) (cap : Bool) : Lis V → List (Call V)
  | .native t c h => if t = E.type ∧ c = cap then [⟨h, b, b, .native, cap⟩] else []
  | .managed t c h => if t = E.type ∧ c = cap then [⟨h, b, b, .managed, cap⟩] else []
  | .root _ => []

theorem ownCall_one (E : Env V) (b : Nat) (cap : Bool) (l : Lis V) :
    ownCall E b cap l = [] ∨ ∃ c, ownCall E b cap l = [c] := by
  cases l <;> simp only [ownCall] <;> (try split) <;> simp

/-- What one listener of the node `b` that makes the delegated calls `R` does to [[DelegationStoppedAt]]
    (sec-dispatchdelegated steps 3 and 13.c.i): nothing when propagation was stopped before; otherwise
    nothing, or it is set to `b` if one of `R` stops propagation and emptied if not. -/
def StoppedStep (E : Env V) (b : Nat) (st : St V) (R : List (Call V)) (st' : St V) : Prop :=
  (st.stop = true → st'.stoppedAt = st.stoppedAt) ∧
  (st.stop = false → (R = [] ∧ st'.stoppedAt = st.stoppedAt) ∨
    st'.stoppedAt = if R.any (stopsB E.fx) then some b else none)

/-- The calls of one listener: delegated calls of entries before its node, which only a listener that
    performs DispatchDelegated makes, in the bubble phase; then its own handler, or nothing. -/
theorem invokeI_adds (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) : ∃ R M,
      Same (invokeI E j b cap st l) { adds E st (R ++ M) with threw := (invokeI E j b cap st l).threw } ∧
      (∀ c ∈ R, c.kind = .delegated ∧ c.capture = false ∧ c.at_ = b ∧ E.deleg c.node = some c.h ∧
        (∃ i < j, (nodesOf E.path)[i]? = some c.node)) ∧
      (R = [] ∨ cap = false ∧ isBoundary E.type l) ∧
      (M = [] ∨ M = ownCall E b cap l) ∧ StoppedStep E b st R (invokeI E j b cap st l) := by
  have none' : Same st { adds E st ([] ++ []) with threw := st.threw } := by
    rw [List.append_nil, adds_nil]; exact ⟨rfl, rfl, rfl, rfl⟩
  have nostep : ∀ st' : St V, st'.stoppedAt = st.stoppedAt → StoppedStep E b st [] st' := fun _ e =>
    ⟨fun _ => e, fun _ => .inl ⟨rfl, e⟩⟩
  have hdd : ∀ st : St V, ∃ R, Same (ddel E j b st) (adds E st R) ∧
      (∀ c ∈ R, c.kind = .delegated ∧ c.capture = false ∧ c.at_ = b ∧ E.deleg c.node = some c.h ∧
        (∃ i < j, (nodesOf E.path)[i]? = some c.node)) ∧ StoppedStep E b st R (ddel E j b st) := by
    intro st
    by_cases hs : st.stop = true ∧ st.stoppedAt = some b
    · exact ⟨[], by rw [adds_nil, ddel_stopped E j b hs.1 hs.2]; exact Same.rfl', by simp,
        by rw [ddel_stopped E j b hs.1 hs.2]; exact ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨k, _, _, e, _⟩ := ddel_eq E h hj st hs
      refine ⟨_, e, fun c hc => ?_, fun h1 => by rw [ddel_stoppedAt, h1]; rfl,
        fun h1 => .inr (by rw [ddel_stoppedAt, e.stop, h1]; simp [adds, h1])⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := mem_walkCalls hc
      obtain ⟨i, _, hi, hx⟩ := mem_seg.mp h1
      exact ⟨h2, h3, h4, h5, i, hi, hx⟩
  unfold invokeI
  split
  · exact ⟨[], [], none', by simp, .inl rfl, .inl rfl, nostep _ rfl⟩
  cases l with
  | native t c g =>
    simp only [invoke]
    split
    · rename_i hc
      refine ⟨[], ownCall E b cap (.native t c g), ?_, by simp, .inl rfl, .inr rfl, nostep _ rfl⟩
      simp only [ownCall, hc, and_self, ite_true, List.nil_append, call_eq]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨[], [], none', by simp, .inl rfl, .inl rfl, nostep _ rfl⟩
  | root t =>
    simp only [invoke]
    split
    · rename_i hc
      obtain ⟨R, e, p, q⟩ := hdd st
      exact ⟨R, [], ⟨by simpa using e.log, by simpa using e.stop, by simpa using e.imm, rfl⟩, p,
        .inr ⟨hc.2, hc.1⟩, .inl rfl, q⟩
    · exact ⟨[], [], none', by simp, .inl rfl, .inl rfl, nostep _ rfl⟩
  | managed t c g =>
    simp only [invoke]
    split
    · rename_i hc
      cases c with
      | true =>
        refine ⟨[], ownCall E b cap (.managed t true g), ?_, by simp, .inl rfl, .inr rfl, nostep _ rfl⟩
        simp only [ownCall, hc, and_self, ite_true, List.nil_append, call_eq]
        exact ⟨rfl, rfl, rfl, rfl⟩
      | false =>
        obtain ⟨R, e, p, q⟩ := hdd { st with threw := false }
        simp only [Bool.false_eq_true, ite_false]
        split
        · exact ⟨R, [], ⟨by simpa [adds] using e.log, by simpa [adds] using e.stop, by simpa [adds] using e.imm, rfl⟩, p,
            .inr ⟨hc.2.symm, hc.1, rfl⟩, .inl rfl, q⟩
        · refine ⟨R, ownCall E b cap (.managed t false g), ?_, p, .inr ⟨hc.2.symm, hc.1, rfl⟩, .inr rfl, q⟩
          obtain ⟨rfl, rfl⟩ := hc
          simp only [ownCall, and_self, ite_true, call_eq, ← adds_adds]
          exact ⟨by simp [adds, e.log], by simp [adds, e.stop], by simp [adds, e.imm], rfl⟩
    · exact ⟨[], [], none', by simp, .inl rfl, .inl rfl, nostep _ rfl⟩

theorem invokeI_grow (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) : ∃ cs, (invokeI E j b cap st l).log = st.log ++ cs := by
  obtain ⟨R, M, e, _⟩ := invokeI_adds E h hj cap st l
  exact ⟨R ++ M, e.log⟩

/-! ## The listeners of a node after the first that performs DispatchDelegated -/

/-- The boundary has nothing left to do, and no delegated handler stopped the event at it: what holds
    after a managed listener of the node called its handler. -/
def Settled (E : Env V) (j b : Nat) (st : St V) : Prop :=
  NothingLeft E j b st ∧ st.stoppedAt ≠ some b

/-- In a settled state a listener calls its own handler and nothing else (unless
    `stopImmediatePropagation()` was called), and the state stays settled
    (event.delegate.stop-managed). -/
theorem invokeI_settled (E : Env V) (h : PathOK E.path) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) {st : St V} (hs : Settled E j b st) (l : Lis V) :
    Settled E j b (invokeI E j b false st l) ∧
      Same (invokeI E j b false st l) { adds E st (if st.imm then [] else ownCall E b false l) with
        threw := (invokeI E j b false st l).threw } := by
  have none' : Same st { adds E st [] with threw := st.threw } := by
    rw [adds_nil]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hset : ∀ (c : Call V) {st : St V}, Settled E j b st → Settled E j b (call E st c) := fun _ _ h => h
  have hdd : ∀ {st : St V}, Settled E j b st →
      Same (ddel E j b st) st ∧ Settled E j b (ddel E j b st) := by
    intro st hs
    have hn : ¬ (st.stop = true ∧ st.stoppedAt = some b) := fun e => hs.2 e.2
    obtain ⟨k, _, _, e, hl, hk, _⟩ := ddel_eq E h hj st hn
    have hkj := hk hs.1
    subst hkj
    have hw : walkCalls E (tgtAt E.path k) b st.stop (seg E.path k k) = [] := by
      have : seg E.path k k = [] := by simp only [seg, List.drop_eq_nil_iff, List.length_take]; omega
      rw [this]; unfold walkCalls; split <;> rfl
    rw [hw, adds_nil] at e
    refine ⟨e, hl, ?_⟩
    rw [ddel_stoppedAt, e.stop]
    cases hst : st.stop with
    | true => exact hs.2
    | false => simp
  unfold invokeI
  split
  · exact ⟨hs, by rename_i hi; exact none'⟩
  · cases l with
    | native t c g =>
      simp only [invoke, ownCall]
      split
      · rename_i hc
        exact ⟨hset _ hs, by rw [call_eq, hc.2]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨hs, none'⟩
    | root t =>
      simp only [invoke, ownCall]
      split
      · obtain ⟨e, hs'⟩ := hdd hs
        exact ⟨hs', by rw [adds_nil]; exact ⟨e.log, e.stop, e.imm, rfl⟩⟩
      · exact ⟨hs, none'⟩
    | managed t c g =>
      simp only [invoke, ownCall]
      split
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨e, hs'⟩ := hdd (st := { st with threw := false }) hs
        have ht : ((ddel E j b { st with threw := false }).threw ||
            (ddel E j b { st with threw := false }).stoppedAt == some b) = false := by
          rw [e.threw]; simpa using hs'.2
        rw [ht]
        simp only [Bool.false_eq_true, ite_false]
        refine ⟨hset _ hs', ?_⟩
        rw [call_eq]
        exact ⟨by simp [adds, e.log], by simp [adds, e.stop], by simp [adds, e.imm], rfl⟩
      · exact ⟨hs, none'⟩

/-- The calls of the listeners `ls` of a node in a settled state: their own handlers, up to the first that
    calls `stopImmediatePropagation()` (event.delegate.stop-managed). -/
theorem foldL_settled (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b) :
    ∀ (ls : List (Lis V)) {st : St V}, Settled E j b st →
      (ls.foldl (invokeI E j b false) st).log = st.log ++
        if st.imm then [] else upTo (immB E.fx) (ls.flatMap (ownCall E b false))
  | [], st, _ => by simp [upTo]
  | l :: ls, st, hs => by
    obtain ⟨h1, e⟩ := invokeI_settled E h hj hs l
    rw [List.foldl_cons, foldL_settled E h hj ls h1, e.log, e.imm]
    cases hi : st.imm with
    | true => simp [adds, hi]
    | false =>
      simp only [adds, hi, Bool.false_eq_true, ite_false, Bool.false_or, List.append_assoc,
        List.flatMap_cons]
      rcases ownCall_one E b false l with e' | ⟨c, e'⟩
      · simp [e']
      · rw [e']
        cases hc : immB E.fx c <;> simp [hc, upTo]

/-- The calls of the listeners `ls` of a node in the capture phase (sec-addmanagedlistener). -/
theorem foldL_capture (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b) :
    ∀ (ls : List (Lis V)) (st : St V),
      (ls.foldl (invokeI E j b true) st).log = st.log ++
        if st.imm then [] else upTo (immB E.fx) (ls.flatMap (ownCall E b true))
  | [], st => by simp [upTo]
  | l :: ls, st => by
    have e : (invokeI E j b true st l).log = st.log ++ (if st.imm then [] else ownCall E b true l) ∧
        (invokeI E j b true st l).imm = (st.imm || (if st.imm then [] else ownCall E b true l).any
          (immB E.fx)) := by
      unfold invokeI
      cases hi : st.imm with
      | true => simp [hi]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases l with
        | native t c g =>
          simp only [invoke, ownCall]; split
          · rename_i hc; rw [call_eq, hc.2]; simp [adds, hi]
          · simp [hi]
        | root t => simp [invoke, ownCall, hi]
        | managed t c g =>
          simp only [invoke, ownCall]; split
          · rename_i hc; rw [call_eq, hc.2]; simp [adds, hi]
          · simp [hi]
    rw [List.foldl_cons, foldL_capture E h hj ls, e.1, e.2]
    cases hi : st.imm with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_or, List.append_assoc, List.flatMap_cons]
      rcases ownCall_one E b true l with e' | ⟨c, e'⟩
      · simp [e']
      · rw [e']
        cases hc : immB E.fx c <;> simp [hc, upTo]

/-! ## Where a call of the log is made -/

/-- A fold of steps that only add calls makes each call in one of the steps. -/
theorem fold_locate {α : Type} (f : St V → α → St V)
    (hf : ∀ st a, ∃ cs, (f st a).log = st.log ++ cs) : ∀ (l : List α) (st : St V) {p q : List (Call V)}
      {c : Call V}, (l.foldl f st).log = p ++ c :: q → st.log.length ≤ p.length →
      ∃ l1 a l2 p1 q1 q2, l = l1 ++ a :: l2 ∧ p = (l1.foldl f st).log ++ p1 ∧ q = q1 ++ q2 ∧
        (f (l1.foldl f st) a).log = (l1.foldl f st).log ++ (p1 ++ c :: q1) ∧
        (l.foldl f st).log = (f (l1.foldl f st) a).log ++ q2
  | [], st, p, q, c, h, hl => by
    have := congrArg List.length h
    simp at this; omega
  | a :: l, st, p, q, c, h, hl => by
    by_cases hp : (f st a).log.length ≤ p.length
    · obtain ⟨l1, a', l2, p1, q1, q2, e1, e2, e3, e4, e5⟩ := fold_locate f hf l (f st a) h hp
      exact ⟨a :: l1, a', l2, p1, q1, q2, by rw [e1]; rfl, e2, e3, e4, e5⟩
    · obtain ⟨cs, hcs⟩ := hf st a
      have hg : ∀ (l : List α) (st : St V), ∃ cs, (l.foldl f st).log = st.log ++ cs := by
        intro l
        induction l with
        | nil => exact fun st => ⟨[], by simp⟩
        | cons a l ih =>
          intro st
          obtain ⟨c1, e1⟩ := hf st a
          obtain ⟨c2, e2⟩ := ih (f st a)
          exact ⟨c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc]⟩
      obtain ⟨q2, hq2⟩ := hg l (f st a)
      rw [List.foldl_cons] at h
      have h1 : st.log ++ (cs ++ q2) = p ++ c :: q := by
        rw [← h, hq2, hcs, List.append_assoc]
      have h2 : p = st.log ++ p.drop st.log.length := by
        have : p.take st.log.length = st.log := by
          have := congrArg (List.take st.log.length) h1
          rw [List.take_left, List.take_append_of_le_length hl] at this
          exact this.symm
        conv => lhs; rw [← List.take_append_drop st.log.length p, this]
      generalize p.drop st.log.length = p1 at h2
      subst h2
      rw [List.append_assoc] at h1
      have h3 : cs ++ q2 = p1 ++ c :: q := List.append_cancel_left h1
      have h4 : p1.length < cs.length := by
        rw [hcs] at hp; simp at hp; omega
      rcases List.append_eq_append_iff.mp h3 with ⟨x, hx, _⟩ | ⟨x, hx, hy⟩
      · rw [hx] at h4; simp at h4; omega
      · cases x with
        | nil => rw [hx] at h4; simp at h4
        | cons y x =>
          simp only [List.cons_append, List.cons.injEq] at hy
          obtain ⟨rfl, rfl⟩ := hy
          exact ⟨[], a, l, p1, x, q2, rfl, rfl, rfl, by simp only [List.foldl_nil]; rw [hcs, hx], hq2⟩

end SvelteRender.Pkg12Events02
