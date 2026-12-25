/-
  Annex D.6 (SvelteRender), work package 12-events-02: the order of native, managed and delegated
  handlers, and what stops them (sec-event-delegation-requirements):

  * `managed_first`, `managed_later` (event.delegate.managed-boundary);
  * `stop_managed_none`, `stop_managed_others` (event.delegate.stop-managed);
  * `after_native` (event.delegate.after-native).

  They hold for `Pkg12Events01.dispatch` on every event path that satisfies `PathOK`, bubbling or not,
  with any handlers. See `SvelteRender/Pkg12Events02Order.lean`.
-/
import SvelteRender.Pkg12Events02Order

namespace SvelteRender.Pkg12Events02

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

variable {V : Type}

/-! ## When a listener is invoked -/

/-- The state of a dispatch in the bubble phase before the entry `j`. -/
def before (E : Env V) (bubbles : Bool) (s : Slots) (j : Nat) : St V :=
  ((bubbleEntries E.path bubbles).filter (· < j)).foldl (invokeNode E false) (afterCapture E s)

/-- The state after the listeners `l1` of the node `b` at the entry `j`. -/
def reached (E : Env V) (bubbles : Bool) (s : Slots) (j b : Nat) (l1 : List (Lis V)) : St V :=
  l1.foldl (invokeI E j b false) (before E bubbles s j)

/-- In the bubble phase of the dispatch, the DOM invokes the listener `l` of the node `b`, the entry `j`
    of the path, after the listeners `l1` of the node and before `l2`: propagation was not stopped at an
    earlier node, and none of `l1` called `stopImmediatePropagation()`. -/
structure Invoked (E : Env V) (bubbles : Bool) (s : Slots) (j b : Nat) (l1 : List (Lis V)) (l : Lis V)
    (l2 : List (Lis V)) : Prop where
  entry : (nodesOf E.path)[j]? = some b
  phase : j ∈ bubbleEntries E.path bubbles
  lis : (E.nd b).listeners = l1 ++ l :: l2
  go : (before E bubbles s j).stop = false
  imm : (reached E bubbles s j b l1).imm = false

/-- The flags of a dispatch are those that its calls set. -/
def Flags (E : Env V) (st : St V) : Prop :=
  st.stop = st.log.any (stopsB E.fx) ∧ st.imm = st.log.any (immB E.fx)

theorem invokeI_flags (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) (hf : Flags E st) : Flags E (invokeI E j b cap st l) := by
  obtain ⟨R, M, e, _⟩ := invokeI_adds E h hj cap st l
  exact ⟨by rw [e.stop, e.log]; simp [adds, hf.1], by rw [e.imm, e.log]; simp [adds, hf.2]⟩

/-- A property that every listener keeps holds in every state of a dispatch. -/
theorem node_keeps {P : St V → Prop} (E : Env V) (cap : Bool)
    (hP : ∀ {j b : Nat}, (nodesOf E.path)[j]? = some b → ∀ st l, P st → P (invokeI E j b cap st l))
    (j : Nat) (st : St V) (h0 : P st) : P (invokeNode E cap st j) := by
  unfold invokeNode
  split
  · exact h0
  · split
    · rename_i e he
      generalize (E.nd e.node).listeners = ls
      have key : ∀ (ls : List (Lis V)) (st : St V), P st → P (ls.foldl (invokeI E j e.node cap) st) := by
        intro ls
        induction ls with
        | nil => exact fun _ h => h
        | cons l ls ih => exact fun st h => ih _ (hP (node_at he) st l h)
      exact key ls st h0
    · exact h0

theorem nodes_keep {P : St V → Prop} (E : Env V) (cap : Bool)
    (hP : ∀ {j b : Nat}, (nodesOf E.path)[j]? = some b → ∀ st l, P st → P (invokeI E j b cap st l)) :
    ∀ (js : List Nat) (st : St V), P st → P (js.foldl (invokeNode E cap) st)
  | [], _, h0 => h0
  | j :: js, st, h0 => nodes_keep E cap hP js _ (node_keeps E cap hP j st h0)

theorem fold_keeps {P : St V → Prop} (E : Env V) (cap : Bool) {j b : Nat}
    (hP : ∀ st l, P st → P (invokeI E j b cap st l)) :
    ∀ (ls : List (Lis V)) (st : St V), P st → P (ls.foldl (invokeI E j b cap) st)
  | [], _, h0 => h0
  | l :: ls, st, h0 => fold_keeps E cap hP ls _ (hP st l h0)

theorem before_keeps {P : St V → Prop} (E : Env V)
    (hP : ∀ (cap : Bool) {j b : Nat}, (nodesOf E.path)[j]? = some b → ∀ st l, P st →
      P (invokeI E j b cap st l)) (bubbles : Bool) (s : Slots) (j : Nat) (h0 : P (St.start s)) :
    P (before E bubbles s j) :=
  nodes_keep E false (hP false) _ _ (nodes_keep E true (hP true) _ _ h0)

theorem before_flags (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) (j : Nat) :
    Flags E (before E bubbles s j) :=
  before_keeps E (fun cap _ _ hj st l => invokeI_flags E h hj cap st l) bubbles s j ⟨rfl, rfl⟩

/-- What `[[DelegationStoppedAt]]` says about the calls: the first call that stopped propagation is that
    of a delegated handler, made by a listener of `y`. -/
def StoppedFor (E : Env V) (log : List (Call V)) (y : Nat) : Prop :=
  ∃ d, log.find? (stopsB E.fx) = some d ∧ d.kind = .delegated ∧ d.at_ = y

theorem find_none {E : Env V} {l : List (Call V)} (h : l.any (stopsB E.fx) = false) :
    l.find? (stopsB E.fx) = none := by
  rw [List.find?_eq_none]
  intro x hx hs
  rw [List.any_eq_false] at h
  exact h x hx hs

/-- One listener and the first call that stopped propagation (sec-dispatchdelegated step 13.c.i).
    `fresh` tells whether the slot was empty at the start of the dispatch. -/
theorem invokeI_stopper (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) (hf : Flags E st)
    (h1 : ∀ y, StoppedFor E st.log y → st.stoppedAt = some y) :
    (∀ y, StoppedFor E (invokeI E j b cap st l).log y → (invokeI E j b cap st l).stoppedAt = some y) ∧
      ((∀ y, st.stoppedAt = some y → StoppedFor E st.log y) →
        ∀ y, (invokeI E j b cap st l).stoppedAt = some y → StoppedFor E (invokeI E j b cap st l).log y) := by
  obtain ⟨R, M, e, hR, _, hM, hs1, hs2⟩ := invokeI_adds E h hj cap st l
  have hlog : (invokeI E j b cap st l).log = st.log ++ (R ++ M) := e.log
  have hown : ∀ c ∈ M, c.kind ≠ .delegated := by
    intro c hc
    rcases hM with rfl | rfl
    · cases hc
    · cases l <;> simp only [ownCall] at hc
      · split at hc <;> simp at hc; subst hc; simp
      · split at hc <;> simp at hc; subst hc; simp
      · cases hc
  cases hst : st.stop with
  | true =>
    rw [hs1 hst, hlog]
    have hany : st.log.any (stopsB E.fx) = true := by rw [← hf.1]; exact hst
    have hfd : ∃ d, st.log.find? (stopsB E.fx) = some d := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hany
      exact ⟨x, hx, hp⟩
    have hsame : ∀ y, StoppedFor E (st.log ++ (R ++ M)) y ↔ StoppedFor E st.log y := by
      intro y
      obtain ⟨d, hd⟩ := hfd
      unfold StoppedFor; rw [List.find?_append, hd]; rfl
    exact ⟨fun y hy => h1 y ((hsame y).mp hy), fun h2 y hy => (hsame y).mpr (h2 y hy)⟩
  | false =>
    have hno : st.log.any (stopsB E.fx) = false := by rw [← hf.1]; exact hst
    have hempty : ∀ y, ¬ StoppedFor E st.log y := by
      rintro y ⟨d, hd, _⟩; rw [find_none hno] at hd; cases hd
    rw [hlog]
    -- the first stop is in `R`, or it is not a delegated call
    have hmain : ∀ y, StoppedFor E (st.log ++ (R ++ M)) y ↔ R.any (stopsB E.fx) = true ∧ y = b := by
      intro y
      unfold StoppedFor
      rw [List.find?_append, find_none hno, Option.none_or, List.find?_append]
      constructor
      · rintro ⟨d, hd, hk, hy⟩
        cases hr : R.any (stopsB E.fx) with
        | false =>
          rw [find_none hr, Option.none_or] at hd
          exact absurd hk (hown d (List.mem_of_find?_eq_some hd))
        | true =>
          refine ⟨rfl, ?_⟩
          obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hr
          obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, hx, hp⟩)
          rw [hd'] at hd; cases hd
          rw [← hy]; exact (hR _ (List.mem_of_find?_eq_some hd')).2.2.1
      · rintro ⟨hr, rfl⟩
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hr
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, hx, hp⟩)
        have := hR _ (List.mem_of_find?_eq_some hd')
        exact ⟨d', by rw [hd']; rfl, this.1, this.2.2.1⟩
    rcases hs2 hst with ⟨rfl, hsa⟩ | hsa
    · rw [hsa]
      refine ⟨fun y hy => ?_, fun h2 y hy => absurd (h2 y hy) (hempty y)⟩
      have := ((hmain y).mp hy).1; simp at this
    · rw [hsa]
      refine ⟨fun y hy => ?_, fun _ y hy => ?_⟩
      · obtain ⟨hr, rfl⟩ := (hmain y).mp hy; rw [hr]; rfl
      · split at hy
        · rename_i hr; cases hy; exact (hmain _).mpr ⟨hr, rfl⟩
        · cases hy

/-- The first call that stopped propagation in a state of a dispatch, and [[DelegationStoppedAt]]. The
    converse holds for a new Event object (`s = {}`), whose slots are empty. -/
theorem reached_stopper (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (l1 : List (Lis V)) :
    Flags E (reached E bubbles s j b l1) ∧
    (∀ y, StoppedFor E (reached E bubbles s j b l1).log y →
      (reached E bubbles s j b l1).stoppedAt = some y) ∧
    (s.stoppedAt = none → ∀ y, (reached E bubbles s j b l1).stoppedAt = some y →
      StoppedFor E (reached E bubbles s j b l1).log y) := by
  let P : St V → Prop := fun st => Flags E st ∧ (∀ y, StoppedFor E st.log y → st.stoppedAt = some y) ∧
    (s.stoppedAt = none → ∀ y, st.stoppedAt = some y → StoppedFor E st.log y)
  have hstep : ∀ (cap : Bool) {j b : Nat}, (nodesOf E.path)[j]? = some b → ∀ st l, P st →
      P (invokeI E j b cap st l) := by
    intro cap j b hj st l ⟨a1, a2, a3⟩
    obtain ⟨b1, b2⟩ := invokeI_stopper E h hj cap st l a1 a2
    exact ⟨invokeI_flags E h hj cap st l a1, b1, fun hs => b2 (a3 hs)⟩
  have h0 : P (St.start s) := by
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · rintro y ⟨d, hd, _⟩; cases hd
    · intro hs y hy; simp [St.start, hs] at hy
  exact fold_keeps E false (hstep false hj) l1 _ (before_keeps E hstep bubbles s j h0)

/-- The entries of the bubble phase are those before `j`, `j`, and those after it. -/
theorem entries_split {path : List PEntry} {bubbles : Bool} {j : Nat} {a c : List Nat}
    (e : bubbleEntries path bubbles = a ++ j :: c) :
    a = (bubbleEntries path bubbles).filter (· < j) ∧ ∀ k ∈ c, j < k := by
  have hp : (bubbleEntries path bubbles).Pairwise (· < ·) :=
    List.pairwise_lt_range.sublist List.filter_sublist
  rw [e, List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨_, ⟨h2, _⟩, h3⟩ := hp
  refine ⟨?_, h2⟩
  rw [e, List.filter_append, List.filter_cons]
  have h4 : a.filter (· < j) = a := List.filter_eq_self.mpr (fun x hx => by
    simpa using h3 x hx j (by simp))
  have h5 : c.filter (· < j) = [] := List.filter_eq_nil_iff.mpr (fun x hx => by
    have := h2 x hx; simp; omega)
  simp [h4, h5]

/-- The calls of the listeners `ls` of a node: they are made by the listeners of the node, in the phase,
    and those that are not delegated are calls of handlers of `ls` on the node itself. -/
def NodeCalls (E : Env V) (b : Nat) (cap : Bool) (ls : List (Lis V)) (cs : List (Call V)) : Prop :=
  ∀ c ∈ cs, c.at_ = b ∧ c.capture = cap ∧ (c.kind ≠ .delegated → c.node = b) ∧
    (c.kind = .native → .native E.type cap c.h ∈ ls)

theorem mem_ownCall {E : Env V} {b : Nat} {cap : Bool} {l : Lis V} {c : Call V}
    (h : c ∈ ownCall E b cap l) : c.at_ = b ∧ c.capture = cap ∧ c.node = b ∧
      (c.kind = .native ∧ l = .native E.type cap c.h ∨ c.kind = .managed ∧ l = .managed E.type cap c.h) := by
  cases l <;> simp only [ownCall] at h
  · split at h <;> simp at h
    rename_i hc; subst h; exact ⟨rfl, rfl, rfl, .inl ⟨rfl, by rw [hc.1, hc.2]⟩⟩
  · split at h <;> simp at h
    rename_i hc; subst h; exact ⟨rfl, rfl, rfl, .inr ⟨rfl, by rw [hc.1, hc.2]⟩⟩
  · cases h

theorem invokeI_calls (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) (st : St V) (l : Lis V) :
    ∃ cs, (invokeI E j b cap st l).log = st.log ++ cs ∧ NodeCalls E b cap [l] cs := by
  obtain ⟨R, M, e, hR, hb, hM, _⟩ := invokeI_adds E h hj cap st l
  refine ⟨R ++ M, e.log, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · have := hR c hc
    have hcap : cap = false := by
      rcases hb with rfl | hb
      · cases hc
      · exact hb.1
    exact ⟨this.2.2.1, by rw [hcap]; exact this.2.1, fun k => absurd this.1 k,
      fun k => by rw [this.1] at k; cases k⟩
  · rcases hM with rfl | rfl
    · cases hc
    · obtain ⟨a1, a2, a3, a4⟩ := mem_ownCall hc
      refine ⟨a1, a2, fun _ => a3, fun k => ?_⟩
      rcases a4 with ⟨_, a4⟩ | ⟨a4, _⟩
      · simp [← a4]
      · rw [k] at a4; cases a4

theorem foldL_calls (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (cap : Bool) : ∀ (ls : List (Lis V)) (st : St V),
      ∃ cs, (ls.foldl (invokeI E j b cap) st).log = st.log ++ cs ∧ NodeCalls E b cap ls cs
  | [], st => ⟨[], by simp, fun _ hc => by cases hc⟩
  | l :: ls, st => by
    obtain ⟨c1, e1, p1⟩ := invokeI_calls E h hj cap st l
    obtain ⟨c2, e2, p2⟩ := foldL_calls E h hj cap ls (invokeI E j b cap st l)
    refine ⟨c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a1, a2, a3, a4⟩ := p1 c hc
      exact ⟨a1, a2, a3, fun k => by have := a4 k; simp at this; simp [this]⟩
    · obtain ⟨a1, a2, a3, a4⟩ := p2 c hc
      exact ⟨a1, a2, a3, fun k => List.mem_cons_of_mem _ (a4 k)⟩

theorem foldN_calls (E : Env V) (h : PathOK E.path) (cap : Bool) : ∀ (js : List Nat) (st : St V),
    ∃ cs, (js.foldl (invokeNode E cap) st).log = st.log ++ cs ∧ ∀ c ∈ cs,
      (∃ j ∈ js, (nodesOf E.path)[j]? = some c.at_) ∧ c.capture = cap ∧
        (c.kind ≠ .delegated → c.node = c.at_)
  | [], st => ⟨[], by simp, by simp⟩
  | j :: js, st => by
    have h1 : ∃ cs, (invokeNode E cap st j).log = st.log ++ cs ∧ ∀ c ∈ cs,
        (nodesOf E.path)[j]? = some c.at_ ∧ c.capture = cap ∧ (c.kind ≠ .delegated → c.node = c.at_) := by
      unfold invokeNode
      split
      · exact ⟨[], by simp, by simp⟩
      · split
        · rename_i e he
          obtain ⟨cs, e1, p1⟩ := foldL_calls E h (node_at he) cap (E.nd e.node).listeners st
          refine ⟨cs, e1, fun c hc => ?_⟩
          obtain ⟨a1, a2, a3, _⟩ := p1 c hc
          exact ⟨by rw [a1]; exact node_at he, a2, by rw [a1]; exact a3⟩
        · exact ⟨[], by simp, by simp⟩
    obtain ⟨c1, e1, p1⟩ := h1
    obtain ⟨c2, e2, p2⟩ := foldN_calls E h cap js (invokeNode E cap st j)
    refine ⟨c1 ++ c2, by rw [List.foldl_cons, e2, e1, List.append_assoc], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a1, a2, a3⟩ := p1 c hc; exact ⟨⟨j, by simp, a1⟩, a2, a3⟩
    · obtain ⟨⟨k, hk, a1⟩, a2, a3⟩ := p2 c hc
      exact ⟨⟨k, List.mem_cons_of_mem _ hk, a1⟩, a2, a3⟩

theorem node_entry {path : List PEntry} {j b : Nat} (hj : (nodesOf path)[j]? = some b) :
    ∃ e, path[j]? = some e ∧ e.node = b := by simpa [nodesOf] using hj

/-- **The calls of a dispatch around a listener that is invoked**: those before it, those of the listener,
    those of the later listeners of the node, and those of nodes further out, of which there are none when
    propagation was stopped. -/
theorem dispatch_invoked (E : Env V) (h : PathOK E.path) {bubbles : Bool} {s : Slots} {j b : Nat}
    {l1 : List (Lis V)} {l : Lis V} {l2 : List (Lis V)} (hi : Invoked E bubbles s j b l1 l l2) :
    ∃ post, (Pkg12Events01.dispatch E bubbles s).log =
        (l2.foldl (invokeI E j b false) (invokeI E j b false (reached E bubbles s j b l1) l)).log ++ post ∧
      (∀ c ∈ post, (∃ k, j < k ∧ (nodesOf E.path)[k]? = some c.at_) ∧ c.capture = false ∧
        (c.kind ≠ .delegated → c.node = c.at_)) ∧
      ((l2.foldl (invokeI E j b false) (invokeI E j b false (reached E bubbles s j b l1) l)).stop = true →
        post = []) := by
  obtain ⟨a, c, e⟩ := List.append_of_mem hi.phase
  obtain ⟨ha, hc⟩ := entries_split e
  have hd : Pkg12Events01.dispatch E bubbles s = c.foldl (invokeNode E false)
      (l2.foldl (invokeI E j b false) (invokeI E j b false (reached E bubbles s j b l1) l)) := by
    unfold Pkg12Events01.dispatch
    rw [e, List.foldl_append, List.foldl_cons]
    congr 1
    rw [ha]
    show invokeNode E false (before E bubbles s j) j = _
    obtain ⟨en, he, hb⟩ := node_entry hi.entry
    unfold invokeNode
    rw [hi.go, he]
    simp only [Bool.false_eq_true, ite_false, hb]
    rw [hi.lis, List.foldl_append, List.foldl_cons]
    rfl
  rw [hd]
  generalize l2.foldl (invokeI E j b false) (invokeI E j b false (reached E bubbles s j b l1) l) = st
  obtain ⟨cs, e1, p⟩ := foldN_calls E h false c st
  refine ⟨cs, e1, fun x hx => ?_, fun hs => ?_⟩
  · obtain ⟨⟨k, hk, a1⟩, a2, a3⟩ := p x hx
    exact ⟨⟨k, hc k hk, a1⟩, a2, a3⟩
  · rw [foldN_stopped E false c st hs] at e1
    simpa using e1

theorem afterCapture_calls (E : Env V) (h : PathOK E.path) (s : Slots) : ∀ c ∈ (afterCapture E s).log,
    c.capture = true ∧ (c.kind ≠ .delegated → c.node = c.at_) := by
  obtain ⟨cs, e, p⟩ := foldN_calls E h true (List.range E.path.length).reverse (St.start s)
  intro c hc
  have : (afterCapture E s).log = cs := by unfold afterCapture; rw [e]; rfl
  rw [this] at hc
  exact ⟨(p c hc).2.1, (p c hc).2.2⟩

/-- **Each call of the bubble phase is made by a listener that is invoked** (sec-event-delegation). -/
theorem dispatch_locate (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots)
    {p q : List (Call V)} {c : Call V} (hlog : (Pkg12Events01.dispatch E bubbles s).log = p ++ c :: q)
    (hc : c.capture = false) : ∃ j b l1 l l2 p1 q1 q2, Invoked E bubbles s j b l1 l l2 ∧
      p = (reached E bubbles s j b l1).log ++ p1 ∧ q = q1 ++ q2 ∧
      (invokeI E j b false (reached E bubbles s j b l1) l).log =
        (reached E bubbles s j b l1).log ++ (p1 ++ c :: q1) ∧
      (Pkg12Events01.dispatch E bubbles s).log =
        (invokeI E j b false (reached E bubbles s j b l1) l).log ++ q2 := by
  -- the call is not one of the capture phase
  have hge : (afterCapture E s).log.length ≤ p.length := by
    obtain ⟨cs, e, _⟩ := foldN_calls E h false (bubbleEntries E.path bubbles) (afterCapture E s)
    have e' : (afterCapture E s).log ++ cs = p ++ c :: q := e.symm.trans hlog
    rcases Nat.lt_or_ge p.length (afterCapture E s).log.length with hl | hl
    · exfalso
      have hm : c ∈ (afterCapture E s).log := by
        have h1 : ((afterCapture E s).log ++ cs)[p.length]? = some c := by rw [e']; simp
        rw [List.getElem?_append_left hl] at h1
        exact List.mem_of_getElem? h1
      rw [(afterCapture_calls E h s c hm).1] at hc; cases hc
    · exact hl
  obtain ⟨a, j, r, p1, q1, q2, e1, e2, e3, e4, e5⟩ := fold_locate (invokeNode E false)
    (fun st j => by obtain ⟨cs, e, _⟩ := invokeNode_log E h false st j; exact ⟨cs, e⟩) _ _ hlog hge
  obtain ⟨ha, _⟩ := entries_split e1
  have hb : a.foldl (invokeNode E false) (afterCapture E s) = before E bubbles s j := by rw [ha]; rfl
  change p = (a.foldl (invokeNode E false) (afterCapture E s)).log ++ p1 at e2
  change (invokeNode E false (a.foldl (invokeNode E false) (afterCapture E s)) j).log =
    (a.foldl (invokeNode E false) (afterCapture E s)).log ++ (p1 ++ c :: q1) at e4
  change (Pkg12Events01.dispatch E bubbles s).log =
    (invokeNode E false (a.foldl (invokeNode E false) (afterCapture E s)) j).log ++ q2 at e5
  rw [hb] at e2 e4 e5
  have hgo : (before E bubbles s j).stop = false := by
    cases hs : (before E bubbles s j).stop with
    | false => rfl
    | true =>
      have : invokeNode E false (before E bubbles s j) j = before E bubbles s j := by
        unfold invokeNode; rw [hs]; rfl
      rw [this] at e4; simp at e4
  cases he : E.path[j]? with
  | none =>
    have : invokeNode E false (before E bubbles s j) j = before E bubbles s j := by
      unfold invokeNode; rw [he, hgo]; rfl
    rw [this] at e4; simp at e4
  | some en =>
    have hnode : invokeNode E false (before E bubbles s j) j =
        (E.nd en.node).listeners.foldl (invokeI E j en.node false) (before E bubbles s j) := by
      unfold invokeNode; rw [he, hgo]; rfl
    rw [hnode] at e4 e5
    rw [← List.append_assoc] at e4
    obtain ⟨l1, l, l2, p2, q3, q4, f1, f2, f3, f4, f5⟩ := fold_locate (invokeI E j en.node false)
      (invokeI_grow E h (node_at he) false) _ _ e4 (by simp)
    refine ⟨j, en.node, l1, l, l2, p2, q3, q4 ++ q2,
      ⟨node_at he, by rw [e1]; simp, f1, hgo, ?_⟩, by rw [e2]; exact f2, by rw [e3, f3]; simp, f4, ?_⟩
    · cases hi : (reached E bubbles s j en.node l1).imm with
      | false => rfl
      | true =>
        have : invokeI E j en.node false (reached E bubbles s j en.node l1) l =
            reached E bubbles s j en.node l1 := by unfold invokeI; rw [hi]; rfl
        have f4' : (invokeI E j en.node false (reached E bubbles s j en.node l1) l).log =
          (reached E bubbles s j en.node l1).log ++ (p2 ++ c :: q3) := f4
        rw [this] at f4'; simp at f4'
    · rw [e5, f5, List.append_assoc]; rfl

end SvelteRender.Pkg12Events02
