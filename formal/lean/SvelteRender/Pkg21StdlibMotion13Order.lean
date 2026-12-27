/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: the order of managed listeners and delegated
  handlers of one dispatch, for `Pkg12Events01.dispatch`, on every event path that satisfies `PathOK`, from
  any slots and with any handlers (lib.events.on.order, lib.events.on.stop):

  * `managed_before`: no delegated handler of a node inside N runs after a bubble-phase managed listener
    of N was called;
  * `stop_ancestors`: when the first call that stops propagation is that of a delegated handler, no
    bubble-phase managed listener of a node that contains the node of the handler is called;
  * `stopped_same_node`: after a call that stops propagation, only listeners of the same node call
    something.
-/
import SvelteRender.Pkg12Events02Boundary

namespace SvelteRender.Pkg21StdlibMotion13

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02

variable {V : Type}

/-- A call of the handler of a bubble-phase managed listener (sec-addmanagedlistener), such as one added
    with `on`. -/
def isMan (c : Call V) : Prop := c.kind = .managed ∧ c.capture = false

/-- From the entry `x` on, DispatchDelegated starts no earlier than at the entry `j`
    (sec-dispatchdelegated step 7). -/
def Low (path : List PEntry) (j x : Nat) (h : Option Nat) : Prop := ∀ y, x ≤ y → j ≤ absStart path y h

theorem low_mono {path : List PEntry} {j x y : Nat} {h : Option Nat} (hl : Low path j x h) (hxy : x ≤ y) :
    Low path j y h := fun z hz => hl z (Nat.le_trans hxy hz)

/-- When nothing is left for the entry `x`, later entries start at `x` or after it. -/
theorem low_of_start {path : List PEntry} {x : Nat} {h : Option Nat} (e : absStart path x h = x) :
    Low path x x h := by
  intro y hy
  have hm := cstart_mono path hy
  unfold absStart at e ⊢
  cases h with
  | none => simp only at e ⊢; omega
  | some a =>
    simp only at e ⊢
    split at e <;> split <;> omega

theorem absStart_self {path : List PEntry} (hn : (nodesOf path).Nodup) {j b : Nat}
    (hj : (nodesOf path)[j]? = some b) : absStart path j (some b) = j := by
  have := cstart_le path j
  unfold absStart
  simp only [idxOf_of hn hj]
  split <;> omega

/-- The pairs of calls that the order excludes: no delegated handler of an entry before `i` after a
    managed listener of the entry `i`. -/
abbrev InOrder (path : List PEntry) (m d : Call V) : Prop := isMan m → d.kind = .delegated →
  ∀ i k : Nat, (nodesOf path)[i]? = some m.at_ → (nodesOf path)[k]? = some d.node → i ≤ k

/-- The calls so far are in order, and the managed listeners called so far are of entries at which later
    walks start or that they are past. `x` is the current entry. -/
def Late (path : List PEntry) (x : Nat) (st : St V) : Prop :=
  st.log.Pairwise (InOrder path) ∧ ∀ m ∈ st.log, isMan m → ∀ i, (nodesOf path)[i]? = some m.at_ →
    Low path i x st.handledAt

theorem late_mono {path : List PEntry} {x y : Nat} {st : St V} (h : Late path x st) (hxy : x ≤ y) :
    Late path y st := ⟨h.1, fun m hm k i hi => low_mono (h.2 m hm k i hi) hxy⟩

/-- `Late` depends on the log and the slot. -/
theorem late_congr {path : List PEntry} {x : Nat} {st st' : St V} (h : Late path x st)
    (h1 : st'.log = st.log) (h2 : st'.handledAt = st.handledAt) : Late path x st' := by
  unfold Late; rw [h1, h2]; exact h

/-- DispatchDelegated keeps the order. Unless a delegated handler stopped the event at `b`, nothing is
    left for the entry afterwards. -/
theorem ddel_late (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) (hl : Late E.path j st) : Late E.path j (ddel E j b st) ∧
      ((st.stop = true ∧ st.stoppedAt = some b) ∨ Low E.path j j (ddel E j b st).handledAt) := by
  have hb : Low E.path j j (some b) := low_of_start (absStart_self h.nodup hj)
  have hprev : ∀ m ∈ st.log, isMan m → ∀ i, (nodesOf E.path)[i]? = some m.at_ → i ≤ j :=
    fun m hm k i hi => Nat.le_trans (hl.2 m hm k i hi j (Nat.le_refl _)) (absStart_le ..)
  have hlow : ∀ i, i ≤ j → Low E.path i j (some b) := fun i hi y hy => Nat.le_trans hi (hb y hy)
  rcases ddel_cases E h hj st with ⟨a, hh, hor⟩ | ⟨a, hh, _⟩ | ⟨st0, a, hlt, c, hh, _⟩
  · refine ⟨late_congr hl a.log hh, hor.imp id fun e => ?_⟩
    rw [hh]; exact low_of_start e
  · refine ⟨⟨by rw [a.log]; exact hl.1, fun m hm k i hi => ?_⟩, .inr (by rw [hh]; exact hb)⟩
    rw [a.log] at hm; rw [hh]; exact hlow i (hprev m hm k i hi)
  · obtain ⟨cs, e, p, q⟩ := walkL_spec E (tgtAt E.path j) b
      (seg E.path (absStart E.path j st.handledAt) j) st0
    have hlog : (ddel E j b st).log = st.log ++ cs := by rw [c.log, e, a.log]
    refine ⟨⟨?_, fun m hm k i hi => ?_⟩, .inr (by rw [hh]; exact hb)⟩
    · rw [hlog, List.pairwise_append]
      refine ⟨hl.1, ?_, fun m hm d hd k _ i r hi hr => ?_⟩
      · refine List.pairwise_iff_forall_sublist.mpr fun {m d} hs k => ?_
        have := (p m (hs.subset (by simp))).1
        exact absurd k.1 (by simp [this])
      · have h1 := hl.2 m hm k i hi j (Nat.le_refl _)
        obtain ⟨r', h2, _, h3⟩ := mem_seg.mp (q.subset (List.mem_map_of_mem hd))
        rw [inj_of h.nodup hr h3]; omega
    · rw [hlog] at hm
      rw [hh]
      rcases List.mem_append.mp hm with hm | hm
      · exact hlow i (hprev m hm k i hi)
      · have := (p m hm).1; exact absurd k.1 (by simp [this])

/-- A call that is not delegated keeps the order; a managed one of the entry `j` needs that nothing is
    left for the entry. -/
theorem call_late (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    {st : St V} (hl : Late E.path j st) {c : Call V} (hk : c.kind ≠ .delegated) (hat : c.at_ = b)
    (hm : isMan c → Low E.path j j st.handledAt) : Late E.path j (call E st c) := by
  refine ⟨?_, fun m hm' k i hi => ?_⟩
  · simp only [call, List.pairwise_append]
    refine ⟨hl.1, by simp, fun m _ d hd _ kd => ?_⟩
    simp only [List.mem_singleton] at hd; subst hd; exact absurd kd hk
  · simp only [call, List.mem_append, List.mem_singleton] at hm'
    rcases hm' with hm' | rfl
    · exact hl.2 m hm' k i hi
    · rw [hat] at hi
      have := inj_of h.nodup hi hj
      subst this; exact hm k

theorem invokeI_late (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) (hl : Late E.path j st) : Late E.path j (invokeI E j b cap st l) := by
  unfold invokeI
  split
  · exact hl
  cases l with
  | native t c g =>
    simp only [invoke]; split
    · exact call_late E h hj hl (by simp) rfl (fun k => by cases k.1)
    · exact hl
  | root t =>
    simp only [invoke]; split
    · exact (ddel_late E h hj st hl).1
    · exact hl
  | managed t c g =>
    simp only [invoke]; split
    · cases c with
      | true => exact call_late E h hj hl (by simp) rfl (fun k => by cases k.2)
      | false =>
        obtain ⟨h1, h2⟩ := ddel_late E h hj { st with threw := false } (late_congr hl rfl rfl)
        simp only [Bool.false_eq_true, ite_false]
        split
        · exact h1
        · rename_i hc
          refine call_late E h hj h1 (by simp) rfl (fun _ => h2.resolve_left fun e => hc ?_)
          rw [ddel_stopped E j b (st := { st with threw := false }) e.1 e.2]
          simp [show st.stoppedAt = some b from e.2]
    · exact hl

theorem invokeNode_late (E : Env V) (h : PathOK E.path) (cap : Bool) (j : Nat) (st : St V)
    (hl : Late E.path j st) : Late E.path j (invokeNode E cap st j) := by
  unfold invokeNode
  split
  · exact hl
  · split
    · rename_i e he
      exact fold_keeps E cap (fun st l => invokeI_late E h (node_at he) cap st l) _ _ hl
    · exact hl

/-- No managed listener is called in the capture phase as a bubble-phase one. -/
theorem capture_late (E : Env V) (h : PathOK E.path) (s : Slots) : Late E.path 0 (afterCapture E s) := by
  have hc := afterCapture_calls E h s
  refine ⟨List.pairwise_iff_forall_sublist.mpr fun {m d} hs k => ?_, fun m hm k => ?_⟩
  · have := (hc m (hs.subset (by simp))).1; exact absurd k.2 (by simp [this])
  · have := (hc m hm).1; exact absurd k.2 (by simp [this])

theorem dispatch_late (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) :
    ∃ x, Late E.path x (Pkg12Events01.dispatch E bubbles s) := by
  have key : ∀ (js : List Nat) (k : Nat) (st : St V), js.Pairwise (· < ·) → (∀ x ∈ js, k ≤ x) →
      Late E.path k st → ∃ x, Late E.path x (js.foldl (invokeNode E false) st) := by
    intro js
    induction js with
    | nil => exact fun k _ _ _ hl => ⟨k, hl⟩
    | cons x js ih =>
      intro k st hp hb hl
      rw [List.pairwise_cons] at hp
      exact ih x _ hp.2 (fun y hy => Nat.le_of_lt (hp.1 y hy))
        (invokeNode_late E h false x st (late_mono hl (hb x (by simp))))
  exact key _ 0 _ (List.pairwise_lt_range.sublist List.filter_sublist) (fun _ _ => Nat.zero_le _)
    (capture_late E h s)

/-- **After a bubble-phase managed listener of a node N was called, no delegated handler of a node inside N
    runs in the dispatch** (lib.events.on.order, event.delegate.managed-boundary), on every path, from any
    slots, whatever stops propagation or throws, also when a native listener of N stopped propagation
    before the managed one. `i` and `k` are the positions on the event path of N and of the node of the
    delegated handler. -/
theorem managed_before (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {p q : List (Call V)}
    {m d : Call V} (hlog : (Pkg12Events01.dispatch E bubbles s).log = p ++ m :: q) (hm : isMan m)
    (hd : d ∈ q) (hk : d.kind = .delegated) {i k : Nat} (hi : (nodesOf E.path)[i]? = some m.at_)
    (hr : (nodesOf E.path)[k]? = some d.node) : i ≤ k := by
  obtain ⟨_, hl, _⟩ := dispatch_late E h bubbles s
  rw [hlog, List.pairwise_append, List.pairwise_cons] at hl
  exact hl.2.1.1 d hd hm hk i k hi hr

/-- The delegated calls are not of the capture phase. -/
theorem delegated_bubble (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) :
    ∀ c ∈ (Pkg12Events01.dispatch E bubbles s).log, c.kind = .delegated → c.capture = false := by
  obtain ⟨cs, e, hcs⟩ := foldN_calls E h false (bubbleEntries E.path bubbles) (afterCapture E s)
  intro c hc k
  have : c ∈ (afterCapture E s).log ++ cs := by rw [← e]; exact hc
  rcases List.mem_append.mp this with hc | hc
  · exfalso
    have h1 := afterCapture_dn E h s
    have : c.node ∈ dn (afterCapture E s).log :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, by simp [k]⟩)
    rw [h1] at this; cases this
  · exact (hcs c hc).2.1

/-- **After a call of the bubble phase that stops propagation, only listeners of the same node make calls**
    (lib.events.on.stop, event.delegate.stop). -/
theorem stopped_same_node (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {p q : List (Call V)}
    {d : Call V} (hlog : (Pkg12Events01.dispatch E bubbles s).log = p ++ d :: q) (hc : d.capture = false)
    (hs : stopsB E.fx d = true) : ∀ c ∈ q, c.at_ = d.at_ := by
  obtain ⟨j, b, l1, l, l2, p1, q1, q2, hi, hp, hq, hl, hd⟩ := dispatch_locate E h bubbles s hlog hc
  have hj := hi.entry
  obtain ⟨post, hd', _, hpost⟩ := dispatch_invoked E h hi
  obtain ⟨c1, e1, n1⟩ := invokeI_calls E h hj false (reached E bubbles s j b l1) l
  obtain ⟨c2, e2, n2⟩ := foldL_calls E h hj false l2 (invokeI E j b false (reached E bubbles s j b l1) l)
  have hc1 : c1 = p1 ++ d :: q1 := by
    rw [hl] at e1; exact (List.append_cancel_left e1).symm
  have hstop : (l2.foldl (invokeI E j b false)
      (invokeI E j b false (reached E bubbles s j b l1) l)).stop = true := by
    have hf := invokeI_flags E h hj false _ l (reached_stopper E h bubbles s hj l1).1
    have hf2 := fold_keeps (P := Flags E) E false (fun st l => invokeI_flags E h hj false st l) l2 _ hf
    rw [hf2.1, e2, hl]; simp [hs]
  have hq2 : q2 = c2 := by
    rw [hpost hstop, List.append_nil, e2, hd] at hd'
    exact List.append_cancel_left hd'
  intro c hcq
  rw [hq] at hcq
  have hdb : d.at_ = b := (n1 d (by rw [hc1]; simp)).1
  rcases List.mem_append.mp hcq with hcq | hcq
  · rw [hdb]; exact (n1 c (by rw [hc1]; simp [hcq])).1
  · rw [hdb]; exact (n2 c (by rw [← hq2]; exact hcq)).1

/-- **When a delegated handler is the first to stop propagation, no bubble-phase managed listener of a
    node that contains its node is called** (lib.events.on.stop, event.delegate.stop-managed), before or
    after it: `i`, the position on the event path of a node with such a call, is not after `k`, that of the
    node of the delegated handler. -/
theorem stop_ancestors (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {d : Call V}
    (hd : (Pkg12Events01.dispatch E bubbles s).log.find? (stopsB E.fx) = some d) (hk : d.kind = .delegated)
    {c : Call V} (hc : c ∈ (Pkg12Events01.dispatch E bubbles s).log) (hm : isMan c) {i k : Nat}
    (hi : (nodesOf E.path)[i]? = some c.at_) (hr : (nodesOf E.path)[k]? = some d.node) : i ≤ k := by
  have hne := stop_managed_none E h bubbles s hd hk c hc hm.1 hm.2
  have hdm := List.mem_of_find?_eq_some hd
  obtain ⟨p, q, hlog⟩ := List.append_of_mem hc
  rw [hlog] at hdm
  rcases List.mem_append.mp hdm with hdm | hdm
  · -- the call is after the stop
    exfalso
    obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hdm
    refine hne (stopped_same_node E h bubbles s (p := p1) (d := d) (q := p2 ++ c :: q) (by rw [hlog]; simp)
      ?_ (by simpa using List.find?_some hd) c (by simp))
    exact delegated_bubble E h bubbles s d (List.mem_of_find?_eq_some hd) hk
  · rcases List.mem_cons.mp hdm with e | hdm
    · rw [e] at hk; rw [hm.1] at hk; cases hk
    · exact managed_before E h bubbles s hlog hm hdm hk hi hr

/-- **The only case in which a bubble-phase managed listener `c` of a node outside the node of a delegated
    handler `d` that stops propagation is called** (lib.events.on.stop): propagation was already stopped, by
    a call `s` before `d` that is not of a delegated handler, and `d` was run on behalf of a listener of
    the node of `c`. A bubble-phase `s` is of a listener of the same node. -/
theorem stop_ancestors_only (E : Env V) (h : PathOK E.path) (bubbles : Bool) (sl : Slots) {c d : Call V}
    (hd : d ∈ (Pkg12Events01.dispatch E bubbles sl).log) (hs : stopsB E.fx d = true) (hk : d.kind = .delegated)
    (hc : c ∈ (Pkg12Events01.dispatch E bubbles sl).log) (hm : isMan c) {i k : Nat}
    (hi : (nodesOf E.path)[i]? = some c.at_) (hr : (nodesOf E.path)[k]? = some d.node) (hik : k < i) :
    d.at_ = c.at_ ∧ ∃ p s q, (Pkg12Events01.dispatch E bubbles sl).log = p ++ s :: q ∧ d ∈ q ∧
      stopsB E.fx s = true ∧ s.kind ≠ .delegated ∧ (s.capture = false → s.at_ = c.at_) := by
  have hdc := delegated_bubble E h bubbles sl d hd hk
  have hat : c.at_ = d.at_ := by
    obtain ⟨p, q, hlog⟩ := List.append_of_mem hc
    rw [hlog] at hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hd
      exact stopped_same_node E h bubbles sl (p := p1) (d := d) (q := p2 ++ c :: q) (by rw [hlog]; simp)
        hdc hs c (by simp)
    · rcases List.mem_cons.mp hd with e | hd
      · rw [e, hm.1] at hk; cases hk
      · exact absurd (managed_before E h bubbles sl hlog hm hd hk hi hr) (by omega)
  refine ⟨hat.symm, ?_⟩
  cases hf : (Pkg12Events01.dispatch E bubbles sl).log.find? (stopsB E.fx) with
  | none => exact absurd hs (List.find?_eq_none.mp hf d hd)
  | some s =>
    have hss : stopsB E.fx s = true := by simpa using List.find?_some hf
    have hks : s.kind ≠ .delegated := fun hks =>
      absurd (stop_ancestors E h bubbles sl hf hks hc hm hi (k := k)) (by
        intro hcon
        have hne := stop_managed_none E h bubbles sl hf hks c hc hm.1 hm.2
        obtain ⟨_, p, q, hlog, hp⟩ := List.find?_eq_some_iff_append.mp hf
        rw [hlog] at hd
        rcases List.mem_append.mp hd with hd | hd
        · have := hp d hd; simp [hs] at this
        · rcases List.mem_cons.mp hd with e | hd
          · exact hne (by rw [hat, e])
          · exact hne (hat.trans (stopped_same_node E h bubbles sl hlog
              (delegated_bubble E h bubbles sl s (List.mem_of_find?_eq_some hf) hks) hss d hd)))
    obtain ⟨_, p, q, hlog, hp⟩ := List.find?_eq_some_iff_append.mp hf
    have hdq : d ∈ q := by
      rw [hlog] at hd
      rcases List.mem_append.mp hd with hd | hd
      · have := hp d hd; simp [hs] at this
      · rcases List.mem_cons.mp hd with e | hd
        · rw [e] at hk; exact absurd hk hks
        · exact hd
    exact ⟨p, s, q, hlog, hdq, hss, hks, fun hsc =>
      (stopped_same_node E h bubbles sl hlog hsc hss d hdq).symm.trans hat.symm⟩

end SvelteRender.Pkg21StdlibMotion13
