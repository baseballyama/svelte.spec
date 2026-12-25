/-
  Annex D.6 (SvelteRender), work package 12-events-01: which delegated handlers one dispatch runs, and
  in which order, on one event path (sec-event-delegation-requirements).

  * `path_order` (event.delegate.path-order): from any slots, the nodes whose delegated handlers run
    form a sublist of the event path: in its order, each at most once.
  * `covered_called` (event.delegate.nested-roots, event.delegate.shadow-root,
    event.delegate.late-registration, event.delegate.redispatch): without stops, the handler of a node
    that a delegation root on the path sees runs, from new slots or from slots that hold the global
    document or the Window.
  * `target_called` (event.delegate.outside-root): the handler of the target runs when only the
    document listens.
  * `reached_clean` (event.delegate.redispatch): a dispatch that reaches the document unstopped leaves
    such slots.
  * `after_root`, `before_root` (event.delegate.root-listener-order).
-/
import SvelteRender.Pkg12Events01Path

namespace SvelteRender.Pkg12Events01

open SvelteRender.BindEvents (Lis Call CallKind)

variable {V : Type}

/-- The nodes of the delegated calls of a log, in order. -/
def dn (log : List (Call V)) : List Nat := (dcalls log).map (·.node)

theorem dn_append (a b : List (Call V)) : dn (a ++ b) = dn a ++ dn b := by simp [dn, dcalls]

/-- A listener that performs DispatchDelegated for the type: a delegation listener or a bubble-phase
    managed listener (sec-dispatchdelegated). -/
def isBoundary (t : String) : Lis V → Prop
  | .root u => u = t
  | .managed u c _ => u = t ∧ c = false
  | .native .. => False

/-- A delegated call of the log is the call of the delegated handler of its node, made by a listener
    that performs DispatchDelegated (sec-dispatchdelegated step 13.b). -/
def GoodCall (E : Env V) (c : Call V) : Prop :=
  c.kind = .delegated → E.deleg c.node = some c.h ∧ ∃ l ∈ (E.nd c.at_).listeners, isBoundary E.type l

/-! ## The walk -/

theorem dstep_spec (E : Env V) (tgt : Option Nat) (b x : Nat) (st : St V) :
    (dstep E tgt b x st = st ∧ ∀ h, E.deleg x = some h → (E.nd x).disabled = true ∧ tgt ≠ some x) ∨
    ∃ h, E.deleg x = some h ∧ dstep E tgt b x st = call E st ⟨h, x, b, .delegated, false⟩ := by
  unfold dstep
  cases hd : E.deleg x with
  | none => exact .inl ⟨rfl, by simp⟩
  | some h =>
    simp only
    split
    · exact .inr ⟨h, rfl, rfl⟩
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
      exact .inl ⟨rfl, fun _ _ => ⟨hc.2, fun e => hc.1 e.symm⟩⟩

/-- The calls of a walk along `l`: delegated handlers of nodes of `l`, in the order of `l`. -/
theorem walkL_spec (E : Env V) (tgt : Option Nat) (b : Nat) : ∀ (l : List Nat) (st : St V),
    ∃ cs, (walkL E tgt b l st).log = st.log ++ cs ∧
      (∀ c ∈ cs, c.kind = .delegated ∧ c.at_ = b ∧ E.deleg c.node = some c.h) ∧
      (cs.map (·.node)).Sublist l
  | [], st => ⟨[], by simp [walkL], by simp, by simp⟩
  | x :: xs, st => by
    have h1 : ∃ cs, (dstep E tgt b x st).log = st.log ++ cs ∧
        (∀ c ∈ cs, c.kind = .delegated ∧ c.at_ = b ∧ E.deleg c.node = some c.h) ∧
        (cs.map (·.node)).Sublist [x] := by
      rcases dstep_spec E tgt b x st with ⟨h, _⟩ | ⟨h, hd, he⟩
      · exact ⟨[], by simp [h], by simp, by simp⟩
      · exact ⟨[_], by rw [he]; rfl, by simp [hd], by simp⟩
    obtain ⟨c1, e1, p1, s1⟩ := h1
    simp only [walkL]
    split
    · exact ⟨c1, e1, p1, s1.trans (by simp)⟩
    · obtain ⟨c2, e2, p2, s2⟩ := walkL_spec E tgt b xs (dstep E tgt b x st)
      refine ⟨c1 ++ c2, by rw [e2, e1, List.append_assoc], ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact p1 c h
        · exact p2 c h
      · rw [List.map_append]
        exact s1.append s2

/-- What DispatchDelegated adds to the log: delegated calls made for its boundary. -/
theorem ddel_log (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) : ∃ cs, (ddel E j b st).log = st.log ++ cs ∧
      (∀ c ∈ cs, c.kind = .delegated ∧ c.at_ = b ∧ E.deleg c.node = some c.h) := by
  rcases ddel_cases E h hj st with ⟨a, _⟩ | ⟨a, _⟩ | ⟨st0, a, _, c, _⟩
  · exact ⟨[], by simp [a.log], by simp⟩
  · exact ⟨[], by simp [a.log], by simp⟩
  · obtain ⟨cs, e, p, _⟩ := walkL_spec E (tgtAt E.path j) b
      (seg E.path (absStart E.path j st.handledAt) j) st0
    exact ⟨cs, by rw [c.log, e, a.log], p⟩

/-- What one listener adds to the log: at most one call of its own handler, after delegated calls,
    which only a listener that performs DispatchDelegated makes, in the bubble phase. -/
theorem invoke_log (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) : ∃ cs, (invoke E j b cap st l).log = st.log ++ cs ∧
      ∀ c ∈ cs, c.at_ = b ∧ (c.kind = .delegated →
        cap = false ∧ isBoundary E.type l ∧ E.deleg c.node = some c.h) := by
  cases l with
  | native t c h' =>
    simp only [invoke]; split
    · exact ⟨[_], rfl, by simp⟩
    · exact ⟨[], by simp, by simp⟩
  | root t =>
    simp only [invoke]; split
    · rename_i hc
      obtain ⟨cs, e, p⟩ := ddel_log E h hj st
      exact ⟨cs, e, fun c hc' => ⟨(p c hc').2.1, fun _ => ⟨hc.2, hc.1, (p c hc').2.2⟩⟩⟩
    · exact ⟨[], by simp, by simp⟩
  | managed t c h' =>
    simp only [invoke]; split
    · rename_i hc
      cases c with
      | true => exact ⟨[_], rfl, by simp⟩
      | false =>
        obtain ⟨cs, e, p⟩ := ddel_log E h hj { st with threw := false }
        have hg : ∀ c ∈ cs, c.at_ = b ∧ (c.kind = .delegated →
            cap = false ∧ isBoundary E.type (.managed t false h') ∧ E.deleg c.node = some c.h) :=
          fun c hc' => ⟨(p c hc').2.1, fun _ => ⟨hc.2.symm, ⟨hc.1, rfl⟩, (p c hc').2.2⟩⟩
        simp only [Bool.false_eq_true, ite_false]
        split
        · exact ⟨cs, e, hg⟩
        · refine ⟨cs ++ [_], by rw [call, e, List.append_assoc], ?_⟩
          intro c hc'
          rcases List.mem_append.mp hc' with h | h
          · exact hg c h
          · simp only [List.mem_singleton] at h; subst h; simp
    · exact ⟨[], by simp, by simp⟩

theorem invokeI_log (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) : ∃ cs, (invokeI E j b cap st l).log = st.log ++ cs ∧
      ∀ c ∈ cs, c.at_ = b ∧ (c.kind = .delegated →
        cap = false ∧ isBoundary E.type l ∧ E.deleg c.node = some c.h) := by
  unfold invokeI; split
  · exact ⟨[], by simp, by simp⟩
  · exact invoke_log E h hj cap st l

theorem foldL_log (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) : ∀ (ls : List (Lis V)) (st : St V),
    ∃ cs, (ls.foldl (invokeI E j b cap) st).log = st.log ++ cs ∧
      ∀ c ∈ cs, c.at_ = b ∧ (c.kind = .delegated →
        cap = false ∧ (∃ l ∈ ls, isBoundary E.type l) ∧ E.deleg c.node = some c.h)
  | [], st => ⟨[], by simp, by simp⟩
  | l :: ls, st => by
    obtain ⟨c1, e1, p1⟩ := invokeI_log E h hj cap st l
    obtain ⟨c2, e2, p2⟩ := foldL_log E h hj cap ls (invokeI E j b cap st l)
    refine ⟨c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc], ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h' | h'
    · obtain ⟨a1, a2⟩ := p1 c h'
      exact ⟨a1, fun k => ⟨(a2 k).1, ⟨l, by simp, (a2 k).2.1⟩, (a2 k).2.2⟩⟩
    · obtain ⟨a1, a2⟩ := p2 c h'
      refine ⟨a1, fun k => ⟨(a2 k).1, ?_, (a2 k).2.2⟩⟩
      obtain ⟨l', hl', hb⟩ := (a2 k).2.1
      exact ⟨l', List.mem_cons_of_mem _ hl', hb⟩

theorem node_at {path : List PEntry} {j : Nat} {e : PEntry} (h : path[j]? = some e) :
    (nodesOf path)[j]? = some e.node := by simp [nodesOf, h]

/-- What the listeners of one entry of the path add to the log. -/
theorem invokeNode_log (E : Env V) (h : PathOK E.path) (cap : Bool) (st : St V) (j : Nat) :
    ∃ cs, (invokeNode E cap st j).log = st.log ++ cs ∧
      ∀ c ∈ cs, (nodesOf E.path)[j]? = some c.at_ ∧ (c.kind = .delegated → cap = false) ∧
        GoodCall E c := by
  unfold invokeNode; split
  · exact ⟨[], by simp, by simp⟩
  · split
    · rename_i e he
      obtain ⟨cs, h1, h2⟩ := foldL_log E h (node_at he) cap (E.nd e.node).listeners st
      refine ⟨cs, h1, fun c hc => ?_⟩
      obtain ⟨a1, a2⟩ := h2 c hc
      refine ⟨by rw [a1]; exact node_at he, fun k => (a2 k).1, fun k => ⟨(a2 k).2.2, ?_⟩⟩
      rw [a1]; exact (a2 k).2.1
    · exact ⟨[], by simp, by simp⟩

theorem foldN_log (E : Env V) (h : PathOK E.path) (cap : Bool) : ∀ (js : List Nat) (st : St V),
    ∃ cs, (js.foldl (invokeNode E cap) st).log = st.log ++ cs ∧
      ∀ c ∈ cs, (∃ j ∈ js, (nodesOf E.path)[j]? = some c.at_) ∧ (c.kind = .delegated → cap = false) ∧
        GoodCall E c
  | [], st => ⟨[], by simp, by simp⟩
  | j :: js, st => by
    obtain ⟨c1, e1, p1⟩ := invokeNode_log E h cap st j
    obtain ⟨c2, e2, p2⟩ := foldN_log E h cap js (invokeNode E cap st j)
    refine ⟨c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc], ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h' | h'
    · obtain ⟨a1, a2, a3⟩ := p1 c h'
      exact ⟨⟨j, by simp, a1⟩, a2, a3⟩
    · obtain ⟨⟨k, hk, a1⟩, a2, a3⟩ := p2 c h'
      exact ⟨⟨k, List.mem_cons_of_mem _ hk, a1⟩, a2, a3⟩

/-! ## The capture phase leaves the slots and makes no delegated call -/

theorem invoke_cap_slots (E : Env V) (j b : Nat) (st : St V) (l : Lis V) :
    (invoke E j b true st l).handledAt = st.handledAt := by
  cases l with
  | native t c h => simp only [invoke]; split <;> rfl
  | root t => simp [invoke]
  | managed t c h =>
    simp only [invoke]; split
    · rename_i hc; simp [hc.2, call]
    · rfl

theorem foldL_cap_slots (E : Env V) (j b : Nat) : ∀ (ls : List (Lis V)) (st : St V),
    (ls.foldl (invokeI E j b true) st).handledAt = st.handledAt
  | [], _ => rfl
  | l :: ls, st => by
    rw [List.foldl_cons, foldL_cap_slots E j b ls]
    unfold invokeI; split
    · rfl
    · exact invoke_cap_slots E j b st l

theorem foldN_cap_slots (E : Env V) : ∀ (js : List Nat) (st : St V),
    (js.foldl (invokeNode E true) st).handledAt = st.handledAt
  | [], _ => rfl
  | j :: js, st => by
    rw [List.foldl_cons, foldN_cap_slots E js]
    unfold invokeNode; split
    · rfl
    · split
      · exact foldL_cap_slots E j _ _ st
      · rfl

/-- The state after the capture phase (sec-event-delegation). -/
def afterCapture (E : Env V) (s : Slots) : St V :=
  (List.range E.path.length).reverse.foldl (invokeNode E true) (St.start s)

theorem afterCapture_dn (E : Env V) (h : PathOK E.path) (s : Slots) :
    dn (afterCapture E s).log = [] := by
  obtain ⟨cs, e, p⟩ := foldN_log E h true (List.range E.path.length).reverse (St.start s)
  unfold afterCapture
  rw [e]
  simp only [St.start, List.nil_append, dn, dcalls, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
  intro c hc k
  exact absurd ((p c hc).2.1 k) (by simp)

theorem afterCapture_slot (E : Env V) (s : Slots) : (afterCapture E s).handledAt = s.handledAt :=
  foldN_cap_slots E _ _

/-! ## Order, and at most once -/

/-- The delegated calls so far are of entries before some `r ≤ j`, in the order of the path, and
    unless there are none, the entry `r` is in the slot. -/
def OInv (path : List PEntry) (j : Nat) (st : St V) : Prop :=
  ∃ r ≤ j, (dn st.log).Sublist ((nodesOf path).take r) ∧
    (dn st.log = [] ∨ ∃ a, st.handledAt = some a ∧ (nodesOf path)[r]? = some a)

theorem OInv.mono {path : List PEntry} {j j' : Nat} {st : St V} (h : OInv path j st) (hj : j ≤ j') :
    OInv path j' st := by
  obtain ⟨r, hr, a, b⟩ := h
  exact ⟨r, by omega, a, b⟩

/-- OInv depends only on the delegated calls and the slot. -/
theorem OInv.congr {path : List PEntry} {j : Nat} {st st' : St V} (h : OInv path j st)
    (hl : dn st'.log = dn st.log) (hs : st'.handledAt = st.handledAt) : OInv path j st' := by
  unfold OInv; rw [hl, hs]; exact h

theorem take_split {α : Type} (N : List α) {s j : Nat} (h : s ≤ j) :
    N.take j = N.take s ++ (N.take j).drop s := by
  have := (List.take_append_drop s (N.take j)).symm
  rwa [List.take_take, Nat.min_eq_left h] at this

/-- The start of a walk is not before the node in the slot (sec-dispatchdelegated step 7). -/
theorem absStart_ge_slot {path : List PEntry} (hn : (nodesOf path).Nodup) {j r a : Nat}
    (ha : (nodesOf path)[r]? = some a) (hr : r ≤ j) : r ≤ absStart path j (some a) := by
  unfold absStart
  simp only [idxOf_of hn ha]
  split <;> omega

/-- DispatchDelegated keeps `OInv` (event.delegate.path-order). -/
theorem ddel_order (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) (hi : OInv E.path j st) : OInv E.path j (ddel E j b st) := by
  rcases ddel_cases E h hj st with ⟨a, hs, _⟩ | ⟨a, hs, _⟩ | ⟨st0, a, hlt, c, hs, _⟩
  · exact hi.congr (by rw [a.log]) hs
  · obtain ⟨r, hr, h1, _⟩ := hi
    exact ⟨j, Nat.le_refl _, by rw [a.log]; exact h1.trans (List.take_sublist_take_left hr),
      .inr ⟨b, hs, hj⟩⟩
  · obtain ⟨r, hr, h1, h2⟩ := hi
    refine ⟨j, Nat.le_refl _, ?_, .inr ⟨b, hs, hj⟩⟩
    obtain ⟨cs, e, p, q⟩ := walkL_spec E (tgtAt E.path j) b
      (seg E.path (absStart E.path j st.handledAt) j) st0
    have hd : dcalls cs = cs := by
      simp only [dcalls, List.filter_eq_self, beq_iff_eq]; exact fun c hc => (p c hc).1
    rw [c.log, e, a.log, dn_append, take_split _ (Nat.le_of_lt hlt)]
    refine List.Sublist.append ?_ (by unfold dn; rw [hd]; exact q)
    rcases h2 with h2 | ⟨x, hx, hxr⟩
    · rw [h2]; exact List.nil_sublist _
    · refine h1.trans (List.take_sublist_take_left ?_)
      rw [hx]; exact absStart_ge_slot h.nodup hxr hr

theorem dn_call (E : Env V) (st : St V) (c : Call V) (hc : c.kind ≠ .delegated) :
    dn (call E st c).log = dn st.log := by
  simp [call, dn, dcalls, hc]

theorem invoke_order (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) (l : Lis V) (hi : OInv E.path j st) : OInv E.path j (invokeI E j b false st l) := by
  unfold invokeI
  split
  · exact hi
  cases l with
  | native t c h' =>
    simp only [invoke]; split
    · exact hi.congr (dn_call E st _ (by simp)) rfl
    · exact hi
  | root t =>
    simp only [invoke]; split
    · exact ddel_order E h hj st hi
    · exact hi
  | managed t c h' =>
    simp only [invoke]; split
    · rename_i hc
      simp only [hc.2, Bool.false_eq_true, ite_false]
      have := ddel_order E h hj { st with threw := false } (hi.congr rfl rfl)
      split
      · exact this
      · exact this.congr (dn_call E _ _ (by simp)) rfl
    · exact hi

theorem invokeNode_order (E : Env V) (h : PathOK E.path) (j : Nat) (st : St V)
    (hi : OInv E.path j st) : OInv E.path j (invokeNode E false st j) := by
  unfold invokeNode
  split
  · exact hi
  · rename_i hstop
    clear hstop
    split
    · rename_i e he
      generalize (E.nd e.node).listeners = ls
      induction ls generalizing st with
      | nil => exact hi
      | cons l ls ih => exact ih _ (invoke_order E h (node_at he) st l hi)
    · exact hi

theorem foldN_order (E : Env V) (h : PathOK E.path) : ∀ (js : List Nat) (k : Nat) (st : St V),
    js.Pairwise (· < ·) → (∀ j ∈ js, k ≤ j) → OInv E.path k st →
    ∃ k', OInv E.path k' (js.foldl (invokeNode E false) st)
  | [], k, _, _, _, hi => ⟨k, hi⟩
  | j :: js, k, st, hp, hk, hi => by
    rw [List.pairwise_cons] at hp
    exact foldN_order E h js j _ hp.2 (fun x hx => Nat.le_of_lt (hp.1 x hx))
      (invokeNode_order E h j st (hi.mono (hk j (by simp))))

/-- **The delegated handlers of one dispatch run in the order of the event path, from the target
    outwards, each at most once** (event.delegate.path-order), for any listeners, any handlers, closed
    and open shadow roots, bubbling or not, and whatever a previous dispatch of the same Event object
    left in the slots: the nodes of the delegated calls form a sublist of the path, whose nodes are
    distinct. -/
theorem path_order (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) :
    (dn (dispatch E bubbles s).log).Sublist (nodesOf E.path) := by
  have h0 : OInv E.path 0 (afterCapture E s) :=
    ⟨0, Nat.le_refl _, by simp [afterCapture_dn E h s], .inl (afterCapture_dn E h s)⟩
  obtain ⟨k, r, _, h1, _⟩ := foldN_order E h (bubbleEntries E.path bubbles) 0 _
    (List.pairwise_lt_range.sublist List.filter_sublist) (by simp) h0
  exact h1.trans (List.take_sublist ..)

/-- Every delegated call of a dispatch is the call of the delegated handler of its node, made by a
    delegation listener or a managed listener of the type (sec-dispatchdelegated). -/
theorem calls_good (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) :
    ∀ c ∈ (dispatch E bubbles s).log, GoodCall E c := by
  obtain ⟨c1, e1, p1⟩ := foldN_log E h true (List.range E.path.length).reverse (St.start s)
  obtain ⟨c2, e2, p2⟩ := foldN_log E h false (bubbleEntries E.path bubbles) (afterCapture E s)
  intro c hc
  have e2' : (dispatch E bubbles s).log = c1 ++ c2 := by
    have : (dispatch E bubbles s).log = (afterCapture E s).log ++ c2 := e2
    rw [this]; unfold afterCapture; rw [e1]; rfl
  rw [e2'] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact (p1 c hc).2.2
  · exact (p2 c hc).2.2

/-! ## Without stops, every handler that a boundary sees -/

/-- The handler of a listener. -/
def handlerOf : Lis V → Option V
  | .native _ _ h => some h
  | .managed _ _ h => some h
  | .root _ => none

/-- No handler of a node of the path stops propagation (event.delegate.stop). -/
def NoStop (E : Env V) : Prop := ∀ x ∈ nodesOf E.path,
  (∀ l ∈ (E.nd x).listeners, ∀ h, handlerOf l = some h → (E.fx h).stop = false ∧ (E.fx h).imm = false) ∧
  (∀ p ∈ (E.nd x).dels, (E.fx p.2).stop = false ∧ (E.fx p.2).imm = false)

/-- Neither stop flag is set. -/
def NS (st : St V) : Prop := st.stop = false ∧ st.imm = false

/-- The node has a delegated handler for the type that the walk calls: it is not disabled, or it is
    `event.target` for every listener of the path (event.delegate.disabled). -/
def Runs (E : Env V) (x : Nat) : Prop := (E.deleg x).isSome = true ∧
  ((E.nd x).disabled = false ∨ ∀ j < E.path.length, tgtAt E.path j = some x)

/-- The delegated handler of `x` was called. -/
def Called (log : List (Call V)) (x : Nat) : Prop := x ∈ dn log

theorem Called.append {a : List (Call V)} {x : Nat} (h : Called a x) (b : List (Call V)) :
    Called (a ++ b) x := by unfold Called; rw [dn_append]; exact List.mem_append_left _ h

theorem deleg_fx {E : Env V} (hs : NoStop E) {x : Nat} (hx : x ∈ nodesOf E.path) {h : V}
    (hd : E.deleg x = some h) : (E.fx h).stop = false ∧ (E.fx h).imm = false := by
  have h2 := (hs x hx).2
  unfold Env.deleg at hd
  generalize (E.nd x).dels = l at hd h2
  induction l with
  | nil => simp at hd
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.lookup] at hd
    split at hd
    · cases hd; exact h2 (k, _) (List.mem_cons_self ..)
    · exact ih hd (fun p hp => h2 p (List.mem_cons_of_mem _ hp))

theorem call_ns {E : Env V} {st : St V} {c : Call V} (h : NS st)
    (hf : (E.fx c.h).stop = false ∧ (E.fx c.h).imm = false) : NS (call E st c) := by
  simp [NS, call, h.1, h.2, hf.1, hf.2]

/-- A walk without stops calls the handlers of all its nodes (sec-dispatchdelegated step 13). -/
theorem walkL_all (E : Env V) (hs : NoStop E) (tgt : Option Nat) (b : Nat) :
    ∀ (l : List Nat) (st : St V), (∀ x ∈ l, x ∈ nodesOf E.path) → NS st →
      NS (walkL E tgt b l st) ∧ ∀ x ∈ l, (E.deleg x).isSome = true →
        ((E.nd x).disabled = false ∨ tgt = some x) → Called (walkL E tgt b l st).log x
  | [], st, _, h => ⟨h, by simp⟩
  | x :: xs, st, hl, h => by
    have h1 : NS (dstep E tgt b x st) ∧ ((E.deleg x).isSome = true →
        ((E.nd x).disabled = false ∨ tgt = some x) → Called (dstep E tgt b x st).log x) := by
      rcases dstep_spec E tgt b x st with ⟨he, hn⟩ | ⟨hh, hd, he⟩
      · rw [he]
        refine ⟨h, fun hsome hor => ?_⟩
        obtain ⟨hh, hd⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨n1, n2⟩ := hn hh hd
        rcases hor with h' | h'
        · rw [n1] at h'; cases h'
        · exact absurd h' n2
      · rw [he]
        exact ⟨call_ns h (deleg_fx hs (hl x (by simp)) hd), fun _ _ => by
          simp [Called, dn, dcalls, call]⟩
    simp only [walkL, h1.1.1, Bool.false_eq_true, ite_false]
    obtain ⟨r1, r2⟩ := walkL_all E hs tgt b xs _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h1.1
    refine ⟨r1, fun y hy hd hor => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · obtain ⟨cs, e, _⟩ := walkL_spec E tgt b xs (dstep E tgt b y st)
      rw [e]; exact (h1.2 hd hor).append cs
    · exact r2 y hy hd hor

/-- [[DelegationHandledAt]] is empty, the global document or the Window: the slot of a new event, or
    of one whose last dispatch reached the document (event.delegate.redispatch). -/
def Clean (h : Option Nat) : Prop := ∀ a, h = some a → isGlobal a = true

/-- The entries of `path` that the boundary at `j` is responsible for have been called. -/
def Done (E : Env V) (j : Nat) (log : List (Call V)) : Prop :=
  ∀ i x, cstart E.path j ≤ i → i < j → (nodesOf E.path)[i]? = some x → Runs E x → Called log x

theorem Done.append {E : Env V} {j : Nat} {a : List (Call V)} (h : Done E j a) (b : List (Call V)) :
    Done E j (a ++ b) := fun i x h1 h2 h3 h4 => (h i x h1 h2 h3 h4).append b

/-- The state of a dispatch without stops before the document: the slot is as at the start (`P`), or
    it holds an earlier boundary, not a global one, that has done its part. -/
def CInv (E : Env V) (P : Option Nat → Prop) (st : St V) : Prop :=
  NS st ∧ (P st.handledAt ∨ ∃ a r, st.handledAt = some a ∧ (nodesOf E.path)[r]? = some a ∧ 1 ≤ r ∧
    isGlobal a = false ∧ Done E r st.log)

theorem CInv.next {E : Env V} {P : Option Nat → Prop} {st st' : St V} {cs : List (Call V)}
    (h : CInv E P st) (hn : NS st') (hs : st'.handledAt = st.handledAt) (hl : st'.log = st.log ++ cs) :
    CInv E P st' := by
  refine ⟨hn, ?_⟩
  rw [hs, hl]
  rcases h.2 with h' | ⟨a, r, h1, h2, h3, h4, h5⟩
  · exact .inl h'
  · exact .inr ⟨a, r, h1, h2, h3, h4, h5.append cs⟩

theorem lt_of_get {N : List Nat} {j b : Nat} (h : N[j]? = some b) : j < N.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- DispatchDelegated without stops keeps the stop flags unset. -/
theorem ddel_ns (E : Env V) (h : PathOK E.path) (hs : NoStop E) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (st : St V) (hn : NS st) : NS (ddel E j b st) := by
  rcases ddel_cases E h hj st with ⟨a, _⟩ | ⟨a, _⟩ | ⟨st0, a, _, c, _⟩
  · exact ⟨a.stop.trans hn.1, a.imm.trans hn.2⟩
  · exact ⟨a.stop.trans hn.1, a.imm.trans hn.2⟩
  · have := (walkL_all E hs (tgtAt E.path j) b (seg E.path (absStart E.path j st.handledAt) j) st0
      (fun x hx => by obtain ⟨i, _, _, hi⟩ := mem_seg.mp hx; exact List.mem_of_getElem? hi)
      ⟨a.stop.trans hn.1, a.imm.trans hn.2⟩).1
    exact ⟨c.stop.trans this.1, c.imm.trans this.2⟩

/-- A walk of DispatchDelegated calls the handlers from its start to the boundary. -/
theorem ddel_walk_done (E : Env V) (hs : NoStop E) {j b : Nat} (hjl : j < E.path.length)
    {st st0 : St V} {s : Nat} (hn : NS st0)
    (c : Same (ddel E j b st) (walkL E (tgtAt E.path j) b (seg E.path s j) st0)) :
    ∀ i x, s ≤ i → i < j → (nodesOf E.path)[i]? = some x → Runs E x → Called (ddel E j b st).log x := by
  intro i x h1 h2 h3 h4
  rw [c.log]
  refine (walkL_all E hs (tgtAt E.path j) b _ st0
    (fun x hx => by obtain ⟨i, _, _, hi⟩ := mem_seg.mp hx; exact List.mem_of_getElem? hi) hn).2 x
    (mem_seg.mpr ⟨i, h1, h2, h3⟩) h4.1 ?_
  rcases h4.2 with h5 | h5
  · exact .inl h5
  · exact .inr (h5 j hjl)

/-- **One boundary that is not global does its part** (sec-dispatchdelegated, step 7): after
    DispatchDelegated without stops, the handlers of all entries that it sees have been called, by it
    or by an earlier boundary. -/
theorem ddel_done (E : Env V) (h : PathOK E.path) (hs : NoStop E) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (hb : isGlobal b = false) (st : St V)
    (hi : CInv E Clean st) : CInv E Clean (ddel E j b st) ∧ Done E j (ddel E j b st).log := by
  have hns := ddel_ns E h hs hj st hi.1
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  -- where the walk starts
  have hstart : absStart E.path j st.handledAt = cstart E.path j ∨
      ∃ a r, st.handledAt = some a ∧ (nodesOf E.path)[r]? = some a ∧ Done E r st.log ∧
        absStart E.path j st.handledAt = r ∧ r ≤ j := by
    rcases hi.2 with hc | ⟨a, r, h1, h2, _, _, h5⟩
    · left
      cases hh : st.handledAt with
      | none => rfl
      | some a =>
        unfold absStart; simp only
        rw [ite_eq_right]
        rintro ⟨_, hle⟩
        have hlt : (nodesOf E.path).idxOf a < (nodesOf E.path).length := by
          have := lt_of_get hj; omega
        have hga := List.getElem?_eq_some_iff.mpr ⟨hlt, List.getElem_idxOf hlt⟩
        have hg := hc a hh
        by_cases he : (nodesOf E.path).idxOf a = j
        · rw [he, hj] at hga; cases hga; rw [hg] at hb; cases hb
        · have := h.tail hga hj hg (by omega)
          subst this; simp [isGlobal] at hb
    · rw [h1]
      unfold absStart; simp only [idxOf_of h.nodup h2]
      split
      · rename_i hr; exact .inr ⟨a, r, rfl, h2, h5, rfl, hr.2⟩
      · exact .inl rfl
  -- the part that an earlier boundary did
  have hold : ∀ {s : Nat} {log : List (Call V)} {cs : List (Call V)},
      absStart E.path j st.handledAt = s → log = st.log ++ cs →
      (∀ i x, s ≤ i → i < j → (nodesOf E.path)[i]? = some x → Runs E x → Called log x) →
      Done E j log := by
    intro s log cs hsv hl hw i x h1 h2 h3 h4
    by_cases his : s ≤ i
    · exact hw i x his h2 h3 h4
    · rcases hstart with e | ⟨a, r, _, _, hd, e, hrj⟩
      · omega
      · rw [hl]
        exact (hd i x (Nat.le_trans (cstart_mono E.path hrj) h1) (by omega) h3 h4).append cs
  rcases ddel_cases E h hj st with ⟨a, hh, hor⟩ | ⟨_, _, hg, _⟩ | ⟨st0, a, hlt, c, hh, _⟩
  · have hab : absStart E.path j st.handledAt = j := by
      rcases hor with h' | h'
      · rw [hi.1.1] at h'; cases h'.1
      · exact h'
    refine ⟨hi.next (cs := []) hns hh (by simp [a.log]), ?_⟩
    exact hold (cs := []) hab (by simp [a.log]) (fun i x h1 h2 => by omega)
  · rw [hg] at hb; cases hb
  · obtain ⟨cs, e, _⟩ := ddel_log E h hj st
    have hd := hold rfl e (ddel_walk_done E hs hjl ⟨a.stop.trans hi.1.1, a.imm.trans hi.1.2⟩ c)
    exact ⟨⟨hns, .inr ⟨b, j, hh, hj, by omega, hb, hd⟩⟩, hd⟩

/-- **The document runs the target's handler when no earlier boundary did**
    (sec-dispatchdelegated, event.delegate.outside-root): for a new event, on a path without a closed
    shadow root before the document. -/
theorem ddel_doc (E : Env V) (h : PathOK E.path) (hs : NoStop E) {j b x : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (hb : isGlobal b = true) (h1 : 1 ≤ j)
    (hc : cstart E.path j = 0) (hx : (nodesOf E.path)[0]? = some x) (hr : Runs E x) (st : St V)
    (hi : CInv E (· = none) st) : Called (ddel E j b st).log x := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  rcases ddel_cases E h hj st with ⟨a, _, hor⟩ | ⟨a, _, _, a', r', e1, e2, e3⟩ | ⟨st0, a, hlt, c, _, hv⟩
  · exfalso
    have hab : absStart E.path j st.handledAt = j := by
      rcases hor with h' | h'
      · rw [hi.1.1] at h'; cases h'.1
      · exact h'
    rcases hi.2 with hn | ⟨a, r, h2, h3, _, h5, _⟩
    · rw [hn] at hab; simp only [absStart] at hab; omega
    · rw [h2] at hab
      simp only [absStart, idxOf_of h.nodup h3] at hab
      split at hab
      · subst hab; rw [h3] at hj; cases hj; rw [hb] at h5; cases h5
      · omega
  · rcases hi.2 with hn | ⟨a2, r, h2, h3, h4, h5, hd⟩
    · rw [hn] at e1; cases e1
    · rw [a.log]
      refine hd 0 x ?_ (by omega) hx hr
      -- the earlier boundary sees the target too, because the document does
      by_cases hrj : r ≤ j
      · have := cstart_mono E.path hrj; omega
      · -- after the document there is only the Window, which is global
        have := h.tail hj h3 hb (by omega)
        rw [this] at h5; cases h5
  · have hsn : absStart E.path j st.handledAt = 0 := by
      rcases hi.2 with hn | ⟨a2, r, h2, h3, _, _, _⟩
      · rw [hn]; exact hc
      · exact absurd (by omega) (hv hb a2 r h2 h3)
    rw [hsn] at c
    exact ddel_walk_done E hs hjl ⟨a.stop.trans hi.1.1, a.imm.trans hi.1.2⟩ c 0 x (Nat.le_refl _)
      (by omega) hx hr

/-! ## The listeners of a node, and the whole dispatch -/

/-- What one listener does without stops, given what DispatchDelegated does. -/
theorem invokeI_cases (E : Env V) (h : PathOK E.path) (hs : NoStop E) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (cap : Bool) {l : Lis V} (hl : l ∈ (E.nd b).listeners)
    (st : St V) (hn : NS st) :
    NS (invokeI E j b cap st l) ∧
    (((invokeI E j b cap st l).handledAt = st.handledAt ∧ ¬ (cap = false ∧ isBoundary E.type l)) ∨
      (cap = false ∧ isBoundary E.type l ∧ ∃ st0 cs, Same st0 { st with threw := st0.threw } ∧
        st0.handledAt = st.handledAt ∧ (invokeI E j b cap st l).handledAt = (ddel E j b st0).handledAt ∧
        (invokeI E j b cap st l).log = (ddel E j b st0).log ++ cs)) := by
  have hf := (hs b (List.mem_of_getElem? hj)).1 l hl
  have hI : invokeI E j b cap st l = invoke E j b cap st l := by
    unfold invokeI; exact ite_eq_right (by simp [hn.2])
  rw [hI]
  cases l with
  | native t c h' =>
    simp only [invoke, isBoundary, and_false, not_false_iff, and_true, false_and, or_false]
    split
    · exact ⟨call_ns hn (hf h' rfl), rfl⟩
    · exact ⟨hn, rfl⟩
  | root t =>
    simp only [invoke, isBoundary]
    split
    · rename_i hc
      exact ⟨ddel_ns E h hs hj st hn, .inr ⟨hc.2, hc.1, st, [], ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp⟩⟩
    · rename_i hc
      exact ⟨hn, .inl ⟨rfl, fun e => hc ⟨e.2, e.1⟩⟩⟩
  | managed t c h' =>
    simp only [invoke, isBoundary]
    split
    · rename_i hc
      cases c with
      | true => exact ⟨call_ns hn (hf h' rfl), .inl ⟨rfl, fun e => by cases e.2.2⟩⟩
      | false =>
        have hn' : NS ({ st with threw := false } : St V) := hn
        have hd := ddel_ns E h hs hj _ hn'
        simp only [Bool.false_eq_true, ite_false]
        split
        · exact ⟨hd, .inr ⟨hc.2.symm, ⟨hc.1, trivial⟩, { st with threw := false }, [],
            ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp⟩⟩
        · exact ⟨call_ns hd (hf h' rfl), .inr ⟨hc.2.symm, ⟨hc.1, trivial⟩, { st with threw := false }, [_],
            ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
    · rename_i hc
      exact ⟨hn, .inl ⟨rfl, fun e => hc ⟨e.2.1, by rw [e.2.2, e.1]⟩⟩⟩

theorem CInv.start {E : Env V} {P : Option Nat → Prop} {st st0 : St V} (h : CInv E P st)
    (hs : Same st0 { st with threw := st0.threw }) (hh : st0.handledAt = st.handledAt) :
    CInv E P st0 :=
  CInv.next (cs := []) h ⟨hs.stop.trans h.1.1, hs.imm.trans h.1.2⟩ hh (by simpa using hs.log)

/-- One listener of a node that is not global keeps `CInv`, and if it performs DispatchDelegated, the
    entries that the node sees are done. -/
theorem invokeI_done (E : Env V) (h : PathOK E.path) (hs : NoStop E) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (hb : isGlobal b = false) {l : Lis V}
    (hl : l ∈ (E.nd b).listeners) (st : St V) (hi : CInv E Clean st) :
    CInv E Clean (invokeI E j b false st l) ∧
      (isBoundary E.type l → Done E j (invokeI E j b false st l).log) := by
  obtain ⟨hns, hc⟩ := invokeI_cases E h hs hj false hl st hi.1
  rcases hc with ⟨h1, h2⟩ | ⟨_, _, st0, cs, h1, h2, h3, h4⟩
  · obtain ⟨cs, e, _⟩ := invokeI_log E h hj false st l
    exact ⟨hi.next hns h1 e, fun k => absurd ⟨rfl, k⟩ h2⟩
  · obtain ⟨d1, d2⟩ := ddel_done E h hs hj hb st0 (hi.start h1 h2)
    refine ⟨d1.next hns h3 h4, fun _ => by rw [h4]; exact d2.append cs⟩

/-- The listeners of a node that is not global. -/
theorem foldL_done (E : Env V) (h : PathOK E.path) (hs : NoStop E) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (hb : isGlobal b = false) :
    ∀ (ls : List (Lis V)) (st : St V), (∀ l ∈ ls, l ∈ (E.nd b).listeners) → CInv E Clean st →
      CInv E Clean (ls.foldl (invokeI E j b false) st) ∧
        ((∃ l ∈ ls, isBoundary E.type l) → Done E j (ls.foldl (invokeI E j b false) st).log)
  | [], st, _, hi => ⟨hi, by simp⟩
  | l :: ls, st, hl, hi => by
    obtain ⟨a1, a2⟩ := invokeI_done E h hs hj hb (hl l (by simp)) st hi
    obtain ⟨b1, b2⟩ := foldL_done E h hs hj hb ls _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) a1
    refine ⟨b1, ?_⟩
    rintro ⟨x, hx, hbx⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨cs, e, _⟩ := foldL_log E h hj false ls (invokeI E j b false st x)
      rw [List.foldl_cons, e]
      exact (a2 hbx).append cs
    · exact b2 ⟨x, hx, hbx⟩

theorem invokeNode_eq (E : Env V) (cap : Bool) {st : St V} (hn : NS st) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) :
    invokeNode E cap st j = (E.nd b).listeners.foldl (invokeI E j b cap) st := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  have he : E.path[j]? = some E.path[j] := List.getElem?_eq_getElem hjl
  have hb : E.path[j].node = b := by have := node_at he; rw [hj] at this; cases this; rfl
  unfold invokeNode
  rw [hn.1, he]
  simp only [Bool.false_eq_true, ite_false, hb]

/-- The bubble phase over nodes that are not global. -/
theorem foldN_done (E : Env V) (h : PathOK E.path) (hs : NoStop E) : ∀ (js : List Nat) (st : St V),
    (∀ j ∈ js, ∃ b, (nodesOf E.path)[j]? = some b ∧ isGlobal b = false) → CInv E Clean st →
      CInv E Clean (js.foldl (invokeNode E false) st)
  | [], _, _, hi => hi
  | j :: js, st, hg, hi => by
    obtain ⟨b, hj, hb⟩ := hg j (by simp)
    refine foldN_done E h hs js _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)) ?_
    rw [invokeNode_eq E false hi.1 hj]
    exact (foldL_done E h hs hj hb _ st (fun _ x => x) hi).1

/-- Without stops, the stop flags stay unset. -/
theorem foldL_ns (E : Env V) (h : PathOK E.path) (hs : NoStop E) (cap : Bool) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) : ∀ (ls : List (Lis V)) (st : St V),
    (∀ l ∈ ls, l ∈ (E.nd b).listeners) → NS st → NS (ls.foldl (invokeI E j b cap) st)
  | [], _, _, hn => hn
  | l :: ls, st, hl, hn =>
    foldL_ns E h hs cap hj ls _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (invokeI_cases E h hs hj cap (hl l (by simp)) st hn).1

theorem foldN_ns (E : Env V) (h : PathOK E.path) (hs : NoStop E) (cap : Bool) :
    ∀ (js : List Nat) (st : St V), NS st → NS (js.foldl (invokeNode E cap) st)
  | [], _, hn => hn
  | j :: js, st, hn => by
    refine foldN_ns E h hs cap js _ ?_
    cases hj : (nodesOf E.path)[j]? with
    | some b => rw [invokeNode_eq E cap hn hj]; exact foldL_ns E h hs cap hj _ st (fun _ x => x) hn
    | none =>
      have : E.path[j]? = none := by simpa [nodesOf] using hj
      unfold invokeNode; rw [this, hn.1]; exact hn

theorem afterCapture_ns (E : Env V) (h : PathOK E.path) (hs : NoStop E) (s : Slots) :
    NS (afterCapture E s) := foldN_ns E h hs true _ _ ⟨rfl, rfl⟩

/-- The state before the listeners of the entry `j` in the bubble phase of a bubbling event. -/
def beforeNode (E : Env V) (s : Slots) (j : Nat) : St V :=
  (List.range j).foldl (invokeNode E false) (afterCapture E s)

theorem range_split {n j : Nat} (h : j < n) :
    List.range n = List.range j ++ j :: List.range' (j + 1) (n - (j + 1)) := by
  have h1 : List.range n = List.range j ++ List.range' j (n - j) := by
    rw [List.range_eq_range', List.range_eq_range', show n = j + (n - j) by omega,
      ← List.range'_append_1 (s := 0) (m := j)]
    simp
  rw [h1, show n - j = (n - (j + 1)) + 1 by omega, List.range'_succ]

/-- A bubbling event: the entries before `j`, `j`, and the rest. -/
theorem dispatch_split (E : Env V) (s : Slots) {j : Nat} (hj : j < E.path.length) :
    dispatch E true s = (List.range' (j + 1) (E.path.length - (j + 1))).foldl (invokeNode E false)
      (invokeNode E false (beforeNode E s j) j) := by
  have hb : bubbleEntries E.path true = List.range E.path.length := by
    simp [bubbleEntries]
  show (bubbleEntries E.path true).foldl (invokeNode E false) (afterCapture E s) = _
  rw [hb, range_split hj, List.foldl_append, List.foldl_cons]
  rfl

theorem not_global_before {path : List PEntry} (h : PathOK path) {j b : Nat}
    (hj : (nodesOf path)[j]? = some b) (hb : isGlobal b = false ∨ b = 0) {i : Nat} (hi : i < j) :
    ∃ x, (nodesOf path)[i]? = some x ∧ isGlobal x = false := by
  have hil : i < (nodesOf path).length := by have := lt_of_get hj; omega
  refine ⟨_, List.getElem?_eq_getElem hil, ?_⟩
  cases hg : isGlobal (nodesOf path)[i] with
  | false => rfl
  | true =>
    have := h.tail (List.getElem?_eq_getElem hil) hj hg hi
    subst this
    rcases hb with hb | hb <;> cases hb

theorem beforeNode_inv (E : Env V) (h : PathOK E.path) (hs : NoStop E) (s : Slots)
    (hc : Clean s.handledAt) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (hb : isGlobal b = false ∨ b = 0) : CInv E Clean (beforeNode E s j) :=
  foldN_done E h hs _ _ (fun i hi => not_global_before h hj hb (List.mem_range.mp hi))
    ⟨afterCapture_ns E h hs s, .inl (by rw [afterCapture_slot]; exact hc)⟩

/-- **The delegated handler of every node that a delegation root sees runs**
    (event.delegate.nested-roots, event.delegate.shadow-root, event.delegate.late-registration,
    event.delegate.redispatch). For a bubbling event whose path has the node `x` before a node `b`
    that is not global and listens for the type (a mount target), with no closed shadow root between
    them (`cstart`), the handler of `x` is called, whatever other delegation roots, managed listeners
    and native listeners the path has, when no handler stops propagation; for a new event, and for one
    whose slot holds the global document or the Window. -/
theorem covered_called (E : Env V) (h : PathOK E.path) (hs : NoStop E) (s : Slots)
    (hc : Clean s.handledAt) {i j x b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (hb : isGlobal b = false) (hl : ∃ l ∈ (E.nd b).listeners, isBoundary E.type l) (hij : i < j)
    (hv : cstart E.path j ≤ i) (hx : (nodesOf E.path)[i]? = some x) (hr : Runs E x) :
    Called (dispatch E true s).log x := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  have hi := beforeNode_inv E h hs s hc hj (.inl hb)
  rw [dispatch_split E s hjl]
  obtain ⟨cs, e, _⟩ := foldN_log E h false (List.range' (j + 1) (E.path.length - (j + 1)))
    (invokeNode E false (beforeNode E s j) j)
  rw [e, invokeNode_eq E false hi.1 hj]
  exact ((foldL_done E h hs hj hb _ _ (fun _ x => x) hi).2 hl i x hv hij hx hr).append cs

/-- Before the document, for a new event: the slot is empty, or it holds a boundary that did its
    part. -/
theorem foldN_new (E : Env V) (h : PathOK E.path) (hs : NoStop E) : ∀ (js : List Nat) (st : St V),
    (∀ j ∈ js, ∃ b, (nodesOf E.path)[j]? = some b ∧ isGlobal b = false) → CInv E (· = none) st →
      CInv E (· = none) (js.foldl (invokeNode E false) st)
  | [], _, _, hi => hi
  | j :: js, st, hg, hi => by
    obtain ⟨b, hj, hb⟩ := hg j (by simp)
    refine foldN_new E h hs js _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)) ?_
    rw [invokeNode_eq E false hi.1 hj]
    have key : ∀ (ls : List (Lis V)) (st : St V), (∀ l ∈ ls, l ∈ (E.nd b).listeners) →
        CInv E (· = none) st → CInv E (· = none) (ls.foldl (invokeI E j b false) st) := by
      intro ls
      induction ls with
      | nil => intro st _ hi; exact hi
      | cons l ls ih =>
        intro st hl hi
        refine ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
        have weak : ∀ {st : St V}, CInv E (· = none) st → CInv E Clean st := by
          rintro st ⟨a, a' | a'⟩
          · exact ⟨a, .inl (by intro x e; rw [a'] at e; cases e)⟩
          · exact ⟨a, .inr a'⟩
        have hw := invokeI_done E h hs hj hb (hl l (by simp)) st (weak hi)
        obtain ⟨hns, hc⟩ := invokeI_cases E h hs hj false (hl l (by simp)) st hi.1
        rcases hc with ⟨h1, _⟩ | ⟨_, _, st0, cs, h1, h2, h3, h4⟩
        · obtain ⟨cs, e, _⟩ := invokeI_log E h hj false st l
          exact hi.next hns h1 e
        · -- the slot is unchanged, or it holds `b`
          have hi0 := hi.start h1 h2
          refine CInv.next (st := ddel E j b st0) ?_ hns h3 h4
          rcases ddel_cases E h hj st0 with ⟨a, hh, _⟩ | ⟨_, _, hg, _⟩ | ⟨_, _, _, _, hh, _⟩
          · exact hi0.next (cs := []) (ddel_ns E h hs hj st0 hi0.1) hh (by simp [a.log])
          · rw [hg] at hb; cases hb
          · obtain ⟨d1, d2⟩ := ddel_done E h hs hj hb st0 (weak hi0)
            refine ⟨d1.1, .inr ⟨b, j, hh, hj, ?_, hb, d2⟩⟩
            rename_i hlt _ _
            omega
    exact key _ st (fun _ x => x) hi

/-- **The handler of the target runs at the document** (event.delegate.outside-root). For a new
    bubbling event on `x` whose path contains the global document, which listens for the type, with no
    closed shadow root before it, the handler of `x` is called when no handler stops propagation: no
    delegation root needs to lie between `x` and the document. -/
theorem target_called (E : Env V) (h : PathOK E.path) (hs : NoStop E) {j x : Nat}
    (hj : (nodesOf E.path)[j]? = some 0) (hl : ∃ l ∈ (E.nd 0).listeners, isBoundary E.type l)
    (hv : cstart E.path j = 0) (hx : (nodesOf E.path)[0]? = some x) (hx0 : x ≠ 0) (hr : Runs E x) :
    Called (dispatch E true {}).log x := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  have h1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with e | e
    · subst e; rw [hj] at hx; cases hx; exact absurd rfl hx0
    · exact e
  have hi : CInv E (· = none) (beforeNode E {} j) :=
    foldN_new E h hs _ _ (fun i hi => not_global_before h hj (.inr rfl) (List.mem_range.mp hi))
      ⟨afterCapture_ns E h hs {}, .inl (afterCapture_slot E {})⟩
  rw [dispatch_split E {} hjl]
  obtain ⟨cs, e, _⟩ := foldN_log E h false (List.range' (j + 1) (E.path.length - (j + 1)))
    (invokeNode E false (beforeNode E {} j) j)
  rw [e, invokeNode_eq E false hi.1 hj]
  refine Called.append ?_ cs
  generalize beforeNode E {} j = st at hi
  -- the listeners of the document: until the first that performs DispatchDelegated, nothing changes
  have key : ∀ (ls : List (Lis V)) (st : St V), (∀ l ∈ ls, l ∈ (E.nd 0).listeners) →
      CInv E (· = none) st → (∃ l ∈ ls, isBoundary E.type l) →
      Called (ls.foldl (invokeI E j 0 false) st).log x := by
    intro ls
    induction ls with
    | nil => intro _ _ _ ⟨_, hx, _⟩; cases hx
    | cons l ls ih =>
      intro st hl' hi hex
      obtain ⟨hns, hc⟩ := invokeI_cases E h hs hj false (hl' l (by simp)) st hi.1
      rcases hc with ⟨a1, a2⟩ | ⟨_, _, st0, cs, a1, a2, a3, a4⟩
      · obtain ⟨cs, e, _⟩ := invokeI_log E h hj false st l
        refine ih _ (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) (hi.next hns a1 e) ?_
        obtain ⟨y, hy, hby⟩ := hex
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd ⟨rfl, hby⟩ a2
        · exact ⟨y, hy, hby⟩
      · obtain ⟨cs', e, _⟩ := foldL_log E h hj false ls (invokeI E j 0 false st l)
        rw [List.foldl_cons, e, a4]
        exact ((ddel_doc E h hs hj rfl h1 hv hx hr st0 (hi.start a1 a2)).append cs).append cs'
  exact key _ st (fun _ x => x) hi hl

/-! ## The slots after a dispatch -/

/-- `stopImmediatePropagation()` also sets the stop propagation flag. -/
def ImmStop (st : St V) : Prop := st.imm = true → st.stop = true

theorem call_stop (E : Env V) (st : St V) (c : Call V) :
    (st.stop = true → (call E st c).stop = true) ∧ (ImmStop st → ImmStop (call E st c)) := by
  refine ⟨fun h => by simp [call, h], fun h h' => ?_⟩
  simp only [call, Bool.or_eq_true] at h' ⊢
  rcases h' with h' | h'
  · exact .inl (.inl (h h'))
  · exact .inr h'

theorem walkL_stop (E : Env V) (tgt : Option Nat) (b : Nat) : ∀ (l : List Nat) (st : St V),
    (st.stop = true → (walkL E tgt b l st).stop = true) ∧ (ImmStop st → ImmStop (walkL E tgt b l st))
  | [], st => ⟨id, id⟩
  | x :: xs, st => by
    have h1 : (st.stop = true → (dstep E tgt b x st).stop = true) ∧
        (ImmStop st → ImmStop (dstep E tgt b x st)) := by
      rcases dstep_spec E tgt b x st with ⟨e, _⟩ | ⟨_, _, e⟩
      · rw [e]; exact ⟨id, id⟩
      · rw [e]; exact call_stop E st _
    simp only [walkL]; split
    · exact h1
    · exact ⟨fun h => (walkL_stop E tgt b xs _).1 (h1.1 h), fun h => (walkL_stop E tgt b xs _).2 (h1.2 h)⟩

theorem ddel_stop (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) : (st.stop = true → (ddel E j b st).stop = true) ∧
      (ImmStop st → ImmStop (ddel E j b st)) := by
  have hsame : ∀ {a : St V}, Same a st → (st.stop = true → a.stop = true) ∧ (ImmStop st → ImmStop a) :=
    fun hs => ⟨fun h => hs.stop.trans h, fun h h' => hs.stop.trans (h (hs.imm ▸ h'))⟩
  rcases ddel_cases E h hj st with ⟨a, _⟩ | ⟨a, _⟩ | ⟨st0, a, _, c, _⟩
  · exact hsame a
  · exact hsame a
  · obtain ⟨w1, w2⟩ := walkL_stop E (tgtAt E.path j) b (seg E.path (absStart E.path j st.handledAt) j) st0
    obtain ⟨s1, s2⟩ := hsame a
    exact ⟨fun h => c.stop.trans (w1 (s1 h)), fun h h' => c.stop.trans (w2 (s2 h) (c.imm ▸ h'))⟩

theorem invokeI_stop (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) : (st.stop = true → (invokeI E j b cap st l).stop = true) ∧
      (ImmStop st → ImmStop (invokeI E j b cap st l)) := by
  unfold invokeI; split
  · exact ⟨id, id⟩
  cases l with
  | native t c h' => simp only [invoke]; split; exact call_stop E st _; exact ⟨id, id⟩
  | root t => simp only [invoke]; split; exact ddel_stop E h hj st; exact ⟨id, id⟩
  | managed t c h' =>
    simp only [invoke]; split
    · split
      · exact call_stop E st _
      · obtain ⟨d1, d2⟩ := ddel_stop E h hj { st with threw := false }
        split
        · exact ⟨d1, d2⟩
        · obtain ⟨c1, c2⟩ := call_stop E (ddel E j b { st with threw := false }) ⟨h', b, b, .managed, c⟩
          exact ⟨fun k => c1 (d1 k), fun k => c2 (d2 k)⟩
    · exact ⟨id, id⟩

theorem foldL_stop (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) : ∀ (ls : List (Lis V)) (st : St V),
    (st.stop = true → (ls.foldl (invokeI E j b cap) st).stop = true) ∧
      (ImmStop st → ImmStop (ls.foldl (invokeI E j b cap) st))
  | [], _ => ⟨id, id⟩
  | l :: ls, st => by
    obtain ⟨a1, a2⟩ := invokeI_stop E h hj cap st l
    obtain ⟨b1, b2⟩ := foldL_stop E h hj cap ls (invokeI E j b cap st l)
    exact ⟨fun k => b1 (a1 k), fun k => b2 (a2 k)⟩

theorem invokeNode_stop (E : Env V) (h : PathOK E.path) (cap : Bool) (st : St V) (j : Nat) :
    (st.stop = true → (invokeNode E cap st j).stop = true) ∧
      (ImmStop st → ImmStop (invokeNode E cap st j)) := by
  unfold invokeNode; split
  · exact ⟨id, id⟩
  · split
    · rename_i e he; exact foldL_stop E h (node_at he) cap _ st
    · exact ⟨id, id⟩

theorem foldN_stop (E : Env V) (h : PathOK E.path) (cap : Bool) : ∀ (js : List Nat) (st : St V),
    (st.stop = true → (js.foldl (invokeNode E cap) st).stop = true) ∧
      (ImmStop st → ImmStop (js.foldl (invokeNode E cap) st))
  | [], _ => ⟨id, id⟩
  | j :: js, st => by
    obtain ⟨a1, a2⟩ := invokeNode_stop E h cap st j
    obtain ⟨b1, b2⟩ := foldN_stop E h cap js (invokeNode E cap st j)
    exact ⟨fun k => b1 (a1 k), fun k => b2 (a2 k)⟩

/-- One listener of a global node keeps a clean slot clean; and one that performs DispatchDelegated
    cleans it, unless the event was dispatched on this node. -/
theorem invokeI_clean (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (hb : isGlobal b = true) (st : St V) (hn : NS st) (l : Lis V) :
    (Clean st.handledAt → Clean (invokeI E j b false st l).handledAt) ∧
      (isBoundary E.type l → j ≠ 0 → Clean (invokeI E j b false st l).handledAt) := by
  have hdd : ∀ st0 : St V, st0.stop = false → st0.handledAt = st.handledAt →
      (Clean st.handledAt → Clean (ddel E j b st0).handledAt) ∧
        (j ≠ 0 → Clean (ddel E j b st0).handledAt) := by
    intro st0 hs0 hh0
    have hbc : Clean (some b) := fun a e => by cases e; exact hb
    rcases ddel_cases E h hj st0 with ⟨_, hh, hor⟩ | ⟨_, hh, _⟩ | ⟨_, _, _, _, hh, _⟩
    · refine ⟨fun k => by rw [hh, hh0]; exact k, fun hj0 => ?_⟩
      rw [hh]
      have hab : absStart E.path j st0.handledAt = j := by
        rcases hor with h' | h'
        · rw [hs0] at h'; cases h'.1
        · exact h'
      have hcj : cstart E.path j ≠ j := by
        intro he
        rcases cstart_pred E.path j with h0 | ⟨i, e, h1, h2, h3⟩
        · omega
        · have : i + 1 = j := by omega
          have := h.closedNext h2 h3 (by rw [this]; exact hj)
          rw [hb] at this; cases this
      cases ha : st0.handledAt with
      | none => intro _ e; cases e
      | some a =>
        rw [ha] at hab
        simp only [absStart] at hab
        split at hab
        · have hlt : (nodesOf E.path).idxOf a < (nodesOf E.path).length := by
            have := lt_of_get hj; omega
          have hga := List.getElem?_eq_some_iff.mpr ⟨hlt, List.getElem_idxOf hlt⟩
          rw [hab, hj] at hga; cases hga; exact hbc
        · exact absurd hab hcj
    · rw [hh]; exact ⟨fun _ => hbc, fun _ => hbc⟩
    · rw [hh]; exact ⟨fun _ => hbc, fun _ => hbc⟩
  unfold invokeI
  rw [hn.2]
  simp only [Bool.false_eq_true, ite_false]
  cases l with
  | native t c h' => simp only [invoke, isBoundary]; split <;> exact ⟨id, fun e => e.elim⟩
  | root t =>
    simp only [invoke, isBoundary]
    split
    · exact ⟨(hdd st hn.1 rfl).1, fun _ => (hdd st hn.1 rfl).2⟩
    · rename_i hc; exact ⟨id, fun e => absurd ⟨e, trivial⟩ hc⟩
  | managed t c h' =>
    simp only [invoke, isBoundary]
    split
    · rename_i hc
      simp only [hc.2, Bool.false_eq_true, ite_false]
      have := hdd { st with threw := false } hn.1 rfl
      split
      · exact ⟨this.1, fun _ => this.2⟩
      · exact ⟨this.1, fun _ => this.2⟩
    · rename_i hc; exact ⟨id, fun e => absurd e hc⟩

theorem foldL_clean (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (hb : isGlobal b = true) : ∀ (ls : List (Lis V)) (st : St V), ImmStop st →
    (ls.foldl (invokeI E j b false) st).stop = false →
    (Clean st.handledAt → Clean (ls.foldl (invokeI E j b false) st).handledAt) ∧
      ((∃ l ∈ ls, isBoundary E.type l) → j ≠ 0 → Clean (ls.foldl (invokeI E j b false) st).handledAt)
  | [], st, _, _ => ⟨id, by simp⟩
  | l :: ls, st, hi, hf => by
    have hstop : ∀ {a : St V}, (a.stop = true → (((l :: ls).foldl (invokeI E j b false) st)).stop = true) →
        a.stop = false := by
      intro a k
      cases ha : a.stop with
      | false => rfl
      | true => rw [k ha] at hf; cases hf
    have h0 : st.stop = false := hstop (foldL_stop E h hj false (l :: ls) st).1
    have hns : NS st := ⟨h0, by
      cases he : st.imm with
      | false => rfl
      | true => rw [hi he] at h0; cases h0⟩
    obtain ⟨a1, a2⟩ := invokeI_clean E h hj hb st hns l
    obtain ⟨b1, b2⟩ := foldL_clean E h hj hb ls (invokeI E j b false st l)
      ((invokeI_stop E h hj false st l).2 hi) hf
    refine ⟨fun k => b1 (a1 k), ?_⟩
    rintro ⟨x, hx, hbx⟩ hj0
    rcases List.mem_cons.mp hx with rfl | hx
    · exact b1 (a2 hbx hj0)
    · exact b2 ⟨x, hx, hbx⟩ hj0

/-- **A dispatch that reaches the document's delegation listener without being stopped leaves a clean
    slot** (sec-dispatchdelegated steps 7.b and 14, event.delegate.redispatch): [[DelegationHandledAt]]
    is then empty, the global document or the Window. It holds whatever slot the dispatch started with,
    unless the event was dispatched on the document itself, which then keeps a clean slot clean. -/
theorem reached_clean (E : Env V) (h : PathOK E.path) (s : Slots) {j : Nat}
    (hj : (nodesOf E.path)[j]? = some 0) (hl : ∃ l ∈ (E.nd 0).listeners, isBoundary E.type l)
    (hstop : (dispatch E true s).stop = false) (h0 : j ≠ 0 ∨ Clean s.handledAt) :
    Clean (dispatch E true s).handledAt := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  have hi0 : ImmStop (St.start s : St V) := fun e => by cases e
  have hib : ImmStop (beforeNode E s j) :=
    (foldN_stop E h false _ _).2 ((foldN_stop E h true _ _).2 hi0)
  rw [dispatch_split E s hjl] at hstop ⊢
  -- nothing was stopped before
  have hback : ∀ {a : St V} (js : List Nat), (js.foldl (invokeNode E false) a).stop = false →
      a.stop = false := by
    intro a js hf
    cases ha : a.stop with
    | false => rfl
    | true => rw [(foldN_stop E h false js a).1 ha] at hf; cases hf
  have hs1 := hback _ hstop
  have hsb : (beforeNode E s j).stop = false := hback [j] hs1
  have hnb : NS (beforeNode E s j) := ⟨hsb, by
    cases he : (beforeNode E s j).imm with
    | false => rfl
    | true => rw [hib he] at hsb; cases hsb⟩
  have hdoc : Clean (invokeNode E false (beforeNode E s j) j).handledAt := by
    rw [invokeNode_eq E false hnb hj] at hs1 ⊢
    obtain ⟨a1, a2⟩ := foldL_clean E h hj rfl _ _ hib hs1
    by_cases hj0 : j = 0
    · subst hj0
      refine a1 ?_
      have : beforeNode E s 0 = afterCapture E s := by simp [beforeNode]
      rw [this, afterCapture_slot]
      exact h0.resolve_left (fun e => e rfl)
    · exact a2 hl hj0
  have hidoc : ImmStop (invokeNode E false (beforeNode E s j) j) := (invokeNode_stop E h false _ j).2 hib
  -- after the document there is only the Window
  have rest : ∀ (js : List Nat) (st : St V), (∀ k ∈ js, j < k) → ImmStop st →
      (js.foldl (invokeNode E false) st).stop = false → Clean st.handledAt →
      Clean (js.foldl (invokeNode E false) st).handledAt := by
    intro js
    induction js with
    | nil => intro st _ _ _ hc; exact hc
    | cons k js ih =>
      intro st hk hi hf hc
      have hsk := hback js hf
      refine ih _ (fun x hx => hk x (List.mem_cons_of_mem _ hx)) ((invokeNode_stop E h false _ k).2 hi) hf ?_
      have hs0 : st.stop = false := hback [k] hsk
      have hns : NS st := ⟨hs0, by
        cases he : st.imm with
        | false => rfl
        | true => rw [hi he] at hs0; cases hs0⟩
      cases hkb : (nodesOf E.path)[k]? with
      | none =>
        have : E.path[k]? = none := by simpa [nodesOf] using hkb
        unfold invokeNode; rw [this, hs0]; exact hc
      | some b =>
        have hb1 := h.tail hj hkb rfl (hk k (by simp))
        subst hb1
        rw [invokeNode_eq E false hns hkb] at hsk ⊢
        exact (foldL_clean E h hkb rfl _ _ hi hsk).1 hc
  exact rest _ _ (fun k hk => by have := List.mem_range'_1.mp hk; omega) hidoc hstop hdoc

/-! ## The order at the mount target -/

/-- The calls of a dispatch before, by and after one native listener of a node, when no handler stops
    propagation. -/
theorem native_split (E : Env V) (h : PathOK E.path) (hs : NoStop E) (s : Slots) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) {l1 l2 : List (Lis V)} {hu : V}
    (hls : (E.nd b).listeners = l1 ++ .native E.type false hu :: l2) :
    ∃ post, (dispatch E true s).log = (l1.foldl (invokeI E j b false) (beforeNode E s j)).log ++
      ⟨hu, b, b, .native, false⟩ :: post := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  have hnb : NS (beforeNode E s j) := foldN_ns E h hs false _ _ (afterCapture_ns E h hs s)
  have hn1 : NS (l1.foldl (invokeI E j b false) (beforeNode E s j)) :=
    foldL_ns E h hs false hj l1 _ (fun l hl => by rw [hls]; exact List.mem_append_left _ hl) hnb
  obtain ⟨c1, e1, _⟩ := foldL_log E h hj false l2 (invokeI E j b false
    (l1.foldl (invokeI E j b false) (beforeNode E s j)) (.native E.type false hu))
  obtain ⟨c2, e2, _⟩ := foldN_log E h false (List.range' (j + 1) (E.path.length - (j + 1)))
    (invokeNode E false (beforeNode E s j) j)
  refine ⟨c1 ++ c2, ?_⟩
  rw [dispatch_split E s hjl, e2, invokeNode_eq E false hnb hj, hls, List.foldl_append, List.foldl_cons, e1]
  have : (invokeI E j b false (l1.foldl (invokeI E j b false) (beforeNode E s j))
      (.native E.type false hu)).log =
      (l1.foldl (invokeI E j b false) (beforeNode E s j)).log ++ [⟨hu, b, b, .native, false⟩] := by
    generalize l1.foldl (invokeI E j b false) (beforeNode E s j) = st1 at hn1
    unfold invokeI; rw [hn1.2]; simp [invoke, call]
  rw [this]; simp

/-- The entry `j` has been a boundary, and `k ≥ j` is the current entry: the slot holds an entry
    between them, or `j` sees nothing before itself. -/
def Past (path : List PEntry) (j k : Nat) (st : St V) : Prop := cstart path j = j ∨
  ∃ a r, st.handledAt = some a ∧ (nodesOf path)[r]? = some a ∧ j ≤ r ∧ r ≤ k

/-- The delegated calls of `cs` are of entries from `j` on. -/
def From (path : List PEntry) (j : Nat) (cs : List (Call V)) : Prop :=
  ∀ c ∈ cs, c.kind = .delegated → ∃ r, j ≤ r ∧ (nodesOf path)[r]? = some c.node

/-- After a boundary, DispatchDelegated runs no handler of an entry before it
    (sec-dispatchdelegated, step 7). -/
theorem ddel_past (E : Env V) (h : PathOK E.path) {j k b : Nat} (hjk : j ≤ k)
    (hk : (nodesOf E.path)[k]? = some b) (st : St V) (hp : Past E.path j k st) :
    Past E.path j k (ddel E k b st) ∧
      ∃ cs, (ddel E k b st).log = st.log ++ cs ∧ From E.path j cs := by
  rcases ddel_cases E h hk st with ⟨a, hh, _⟩ | ⟨a, hh, _⟩ | ⟨st0, a, hlt, c, hh, _⟩
  · exact ⟨by unfold Past; rw [hh]; exact hp, [], by simp [a.log], by simp [From]⟩
  · exact ⟨.inr ⟨b, k, hh, hk, hjk, Nat.le_refl _⟩, [], by simp [a.log], by simp [From]⟩
  · obtain ⟨cs, e, _, q⟩ := walkL_spec E (tgtAt E.path k) b
      (seg E.path (absStart E.path k st.handledAt) k) st0
    refine ⟨.inr ⟨b, k, hh, hk, hjk, Nat.le_refl _⟩, cs, by rw [c.log, e, a.log], fun x hx _ => ?_⟩
    obtain ⟨i, h1, _, h3⟩ := mem_seg.mp (q.subset (List.mem_map_of_mem hx))
    refine ⟨i, ?_, h3⟩
    rcases hp with hp | ⟨y, r, h4, h5, h6, h7⟩
    · have := cstart_mono E.path hjk
      have := absStart_ge E.path k st.handledAt
      omega
    · rw [h4] at h1
      have := absStart_ge_slot h.nodup h5 h7
      omega

theorem invokeI_past (E : Env V) (h : PathOK E.path) {j k b : Nat} (hjk : j ≤ k)
    (hk : (nodesOf E.path)[k]? = some b) (st : St V) (l : Lis V) (hp : Past E.path j k st) :
    Past E.path j k (invokeI E k b false st l) ∧
      ∃ cs, (invokeI E k b false st l).log = st.log ++ cs ∧ From E.path j cs := by
  have hsame : Past E.path j k st ∧ ∃ cs, st.log = st.log ++ cs ∧ From E.path j cs :=
    ⟨hp, [], by simp, by simp [From]⟩
  unfold invokeI; split
  · exact hsame
  cases l with
  | native t c h' =>
    simp only [invoke]; split
    · exact ⟨hp, [_], rfl, by simp [From]⟩
    · exact hsame
  | root t =>
    simp only [invoke]; split
    · exact ddel_past E h hjk hk st hp
    · exact hsame
  | managed t c h' =>
    simp only [invoke]; split
    · rename_i hc
      simp only [hc.2, Bool.false_eq_true, ite_false]
      obtain ⟨p1, cs, e, p2⟩ := ddel_past E h hjk hk { st with threw := false } hp
      split
      · exact ⟨p1, cs, e, p2⟩
      · refine ⟨p1, cs ++ [_], by rw [call, e, List.append_assoc], fun x hx hd => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact p2 x hx hd
        · simp only [List.mem_singleton] at hx; subst hx; cases hd
    · exact hsame

theorem From.append {path : List PEntry} {j : Nat} {a b : List (Call V)} (ha : From path j a)
    (hb : From path j b) : From path j (a ++ b) := fun c hc => by
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

theorem foldL_past (E : Env V) (h : PathOK E.path) {j k b : Nat} (hjk : j ≤ k)
    (hk : (nodesOf E.path)[k]? = some b) : ∀ (ls : List (Lis V)) (st : St V), Past E.path j k st →
    Past E.path j k (ls.foldl (invokeI E k b false) st) ∧
      ∃ cs, (ls.foldl (invokeI E k b false) st).log = st.log ++ cs ∧ From E.path j cs
  | [], st, hp => ⟨hp, [], by simp, by simp [From]⟩
  | l :: ls, st, hp => by
    obtain ⟨a1, c1, e1, f1⟩ := invokeI_past E h hjk hk st l hp
    obtain ⟨a2, c2, e2, f2⟩ := foldL_past E h hjk hk ls _ a1
    exact ⟨a2, c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc], f1.append f2⟩

theorem foldN_past (E : Env V) (h : PathOK E.path) {j : Nat} : ∀ (n k : Nat) (st : St V), j ≤ k →
    Past E.path j k st →
    ∃ cs, ((List.range' (k + 1) n).foldl (invokeNode E false) st).log = st.log ++ cs ∧ From E.path j cs
  | 0, _, st, _, _ => ⟨[], by simp, by simp [From]⟩
  | n + 1, k, st, hjk, hp => by
    have hp' : Past E.path j (k + 1) st := by
      rcases hp with hp | ⟨a, r, h1, h2, h3, h4⟩
      · exact .inl hp
      · exact .inr ⟨a, r, h1, h2, h3, by omega⟩
    have h1 : Past E.path j (k + 1) (invokeNode E false st (k + 1)) ∧
        ∃ cs, (invokeNode E false st (k + 1)).log = st.log ++ cs ∧ From E.path j cs := by
      unfold invokeNode; split
      · exact ⟨hp', [], by simp, by simp [From]⟩
      · split
        · rename_i e he; exact foldL_past E h (by omega) (node_at he) _ st hp'
        · exact ⟨hp', [], by simp, by simp [From]⟩
    obtain ⟨a1, c1, e1, f1⟩ := h1
    obtain ⟨c2, e2, f2⟩ := foldN_past E h n (k + 1) _ (by omega) a1
    exact ⟨c1 ++ c2, by rw [List.range'_succ, List.foldl_cons, e2, e1, List.append_assoc], f1.append f2⟩

/-- A listener that performs DispatchDelegated makes its node a past boundary. -/
theorem invokeI_becomes_past (E : Env V) (h : PathOK E.path) (hs : NoStop E) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) {l : Lis V} (hl : l ∈ (E.nd b).listeners)
    (hb : isBoundary E.type l) (st : St V) (hn : NS st) :
    Past E.path j j (invokeI E j b false st l) := by
  obtain ⟨_, hc⟩ := invokeI_cases E h hs hj false hl st hn
  rcases hc with ⟨_, h2⟩ | ⟨_, _, st0, _, h1, _, h3, _⟩
  · exact absurd ⟨rfl, hb⟩ h2
  · unfold Past
    rw [h3]
    rcases ddel_cases E h hj st0 with ⟨_, hh, hor⟩ | ⟨_, hh, _⟩ | ⟨_, _, _, _, hh, _⟩
    · rw [hh]
      have hab : absStart E.path j st0.handledAt = j := by
        rcases hor with h' | h'
        · rw [h1.stop.trans hn.1] at h'; cases h'.1
        · exact h'
      cases ha : st0.handledAt with
      | none => rw [ha] at hab; exact .inl hab
      | some a =>
        rw [ha] at hab
        simp only [absStart] at hab
        split at hab
        · refine .inr ⟨a, j, rfl, ?_, Nat.le_refl _, Nat.le_refl _⟩
          have hlt : (nodesOf E.path).idxOf a < (nodesOf E.path).length := by
            have := lt_of_get hj; omega
          have hga := List.getElem?_eq_some_iff.mpr ⟨hlt, List.getElem_idxOf hlt⟩
          rwa [hab] at hga
        · exact .inl hab
    · exact .inr ⟨b, j, hh, hj, Nat.le_refl _, Nat.le_refl _⟩
    · exact .inr ⟨b, j, hh, hj, Nat.le_refl _, Nat.le_refl _⟩

/-- **No delegated handler of a node before `b` runs after a native listener of `b` that follows its
    delegation listener** (event.delegate.root-listener-order, first sentence), for every node `b`,
    the document included, and any slots. -/
theorem after_root (E : Env V) (h : PathOK E.path) (hs : NoStop E) (s : Slots)
    {j b : Nat} (hj : (nodesOf E.path)[j]? = some b) {l1 l2 : List (Lis V)} {hu : V}
    (hls : (E.nd b).listeners = l1 ++ .native E.type false hu :: l2)
    (hr : ∃ l ∈ l1, isBoundary E.type l) :
    ∃ pre post, (dispatch E true s).log = pre ++ ⟨hu, b, b, .native, false⟩ :: post ∧
      From E.path j post ∧
      (isGlobal b = false → Clean s.handledAt → ∀ i x, cstart E.path j ≤ i → i < j →
        (nodesOf E.path)[i]? = some x → Runs E x → Called pre x) := by
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  have hnb : NS (beforeNode E s j) := foldN_ns E h hs false _ _ (afterCapture_ns E h hs s)
  have hsub : ∀ l ∈ l1, l ∈ (E.nd b).listeners := fun l hl => by
    rw [hls]; exact List.mem_append_left _ hl
  have hn1 := foldL_ns E h hs false hj l1 _ hsub hnb
  -- the node is a past boundary when the listener is reached
  have hp1 : Past E.path j j (l1.foldl (invokeI E j b false) (beforeNode E s j)) := by
    obtain ⟨l, hl, hbl⟩ := hr
    obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hl
    rw [List.foldl_append, List.foldl_cons]
    refine (foldL_past E h (Nat.le_refl _) hj m2 _ ?_).1
    exact invokeI_becomes_past E h hs hj (hsub l hl) hbl _
      (foldL_ns E h hs false hj m1 _ (fun x hx => hsub x (List.mem_append_left _ hx)) hnb)
  have hcall : (invokeI E j b false (l1.foldl (invokeI E j b false) (beforeNode E s j))
      (.native E.type false hu)) = call E (l1.foldl (invokeI E j b false) (beforeNode E s j))
        ⟨hu, b, b, .native, false⟩ := by
    generalize l1.foldl (invokeI E j b false) (beforeNode E s j) = st1 at hn1
    unfold invokeI; rw [hn1.2]; simp [invoke]
  obtain ⟨p2, c1, e1, f1⟩ := foldL_past E h (Nat.le_refl _) hj l2
    (call E (l1.foldl (invokeI E j b false) (beforeNode E s j)) ⟨hu, b, b, .native, false⟩) hp1
  obtain ⟨c2, e2, f2⟩ := foldN_past E h (E.path.length - (j + 1)) j _ (Nat.le_refl _) p2
  refine ⟨(l1.foldl (invokeI E j b false) (beforeNode E s j)).log, c1 ++ c2, ?_, f1.append f2, fun hb hc => ?_⟩
  · rw [dispatch_split E s hjl, invokeNode_eq E false hnb hj, hls, List.foldl_append,
      List.foldl_cons, hcall, e2, e1]
    simp [call]
  · exact (foldL_done E h hs hj hb l1 _ hsub (beforeNode_inv E h hs s hc hj (.inl hb))).2 hr

/-- **A listener before the delegation listener runs before the delegated handlers**
    (event.delegate.root-listener-order, second sentence): a native listener of the node `b` that no
    listener performing DispatchDelegated precedes runs before every delegated handler that is run on
    behalf of `b`; the delegated calls before it were made by such a listener of a node further in. -/
theorem before_root (E : Env V) (h : PathOK E.path) (hs : NoStop E) (s : Slots) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) {l1 l2 : List (Lis V)} {hu : V}
    (hls : (E.nd b).listeners = l1 ++ .native E.type false hu :: l2)
    (hr : ∀ l ∈ l1, ¬ isBoundary E.type l) :
    ∃ pre post, (dispatch E true s).log = pre ++ ⟨hu, b, b, .native, false⟩ :: post ∧
      ∀ c ∈ pre, c.kind = .delegated → ∃ i < j, (nodesOf E.path)[i]? = some c.at_ ∧
        ∃ l ∈ (E.nd c.at_).listeners, isBoundary E.type l := by
  obtain ⟨post, e⟩ := native_split E h hs s hj hls
  refine ⟨_, post, e, fun c hc hk => ?_⟩
  obtain ⟨c0, e0, p0⟩ := foldN_log E h true (List.range E.path.length).reverse (St.start s)
  obtain ⟨c1, e1, p1⟩ := foldN_log E h false (List.range j) (afterCapture E s)
  obtain ⟨c2, e2, p2⟩ := foldL_log E h hj false l1 (beforeNode E s j)
  have e1' : (beforeNode E s j).log = (afterCapture E s).log ++ c1 := e1
  have e0' : (afterCapture E s).log = c0 := by unfold afterCapture; rw [e0]; rfl
  rw [e2, e1', e0'] at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact absurd ((p0 c hc).2.1 hk) (by simp)
    · obtain ⟨⟨i, hi, ha⟩, _, hg⟩ := p1 c hc
      exact ⟨i, List.mem_range.mp hi, ha, (hg hk).2⟩
  · obtain ⟨l, hl, hbl⟩ := ((p2 c hc).2 hk).2.1
    exact absurd hbl (hr l hl)

/-! ## Exactly once -/

/-- The delegated handlers that ran for the node `x`, in order. -/
def ran (log : List (Call V)) (x : Nat) : List V :=
  ((dcalls log).filter (fun c => c.node == x)).map (·.h)

/-- A handler that ran at all ran exactly once, and it is the delegated handler of its node
    (event.delegate.path-order). -/
theorem ran_eq (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {x : Nat} {hx : V}
    (hd : E.deleg x = some hx) (hc : Called (dispatch E bubbles s).log x) :
    ran (dispatch E bubbles s).log x = [hx] := by
  have hnd := h.nodup.sublist (path_order E h bubbles s)
  have hg := calls_good E h bubbles s
  generalize (dispatch E bubbles s).log = log at hc hnd hg
  have hg' : ∀ c ∈ dcalls log, E.deleg c.node = some c.h := by
    intro c hc
    simp only [dcalls, List.mem_filter, beq_iff_eq] at hc
    exact (hg c hc.1 hc.2).1
  unfold ran
  unfold Called dn at hc
  unfold dn at hnd
  generalize dcalls log = cs at hc hnd hg'
  induction cs with
  | nil => simp at hc
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hcx : c.node = x
    · have h1 : cs.filter (fun c => c.node == x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c' hc' e
        apply hnd.1
        rw [hcx, ← beq_iff_eq.mp e]
        exact List.mem_map_of_mem hc'
      have h2 := hg' c (by simp)
      rw [hcx, hd] at h2
      cases h2
      simp [hcx, h1]
    · have h1 : (c.node == x) = false := by simpa using hcx
      rw [List.filter_cons, h1]
      simp only [Bool.false_eq_true, ite_false]
      refine ih ?_ hnd.2 (fun c hc => hg' c (List.mem_cons_of_mem _ hc))
      rcases List.mem_cons.mp hc with e | e
      · exact absurd e.symm hcx
      · exact e

/-- A sublist of a list of distinct elements that contains all of them is the list. -/
theorem eq_of_sublist_of_mem {α : Type} {l m : List α} (h : l.Sublist m) (hm : m.Nodup)
    (ha : ∀ x ∈ m, x ∈ l) : l = m := by
  induction h with
  | slnil => rfl
  | cons a hs ih =>
    rw [List.nodup_cons] at hm
    exact absurd (hs.subset (ha a (by simp))) hm.1
  | cons_cons a hs ih =>
    rw [List.nodup_cons] at hm
    rw [ih hm.2 (fun x hx => ?_)]
    rcases List.mem_cons.mp (ha x (List.mem_cons_of_mem _ hx)) with e | e
    · subst e; exact absurd hx hm.1
    · exact e

end SvelteRender.Pkg12Events01
