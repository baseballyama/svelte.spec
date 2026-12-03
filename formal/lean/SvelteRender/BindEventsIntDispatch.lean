/-
  Annex D.6 (SvelteRender), bindings and events, integrated: event delegation with
  `stopPropagation()` on every event path (chapter 12, sec-event-delegation).

  `SvelteRender/BindEventsExtPlan.lean` states which delegated handlers a dispatch runs when no
  handler stops propagation (`nostop_delegs`: they are `dplan`, on every path), and
  `SvelteRender/BindEventsDispatch.lean` what happens after the first handler that stops
  propagation (`stop_confines`, `stop_delegated`). This file joins them, on every path (any number
  of delegation roots, `body` as a mount target, nested applications, native and managed listeners
  of both phases on any node, `disabled` elements, the global nodes):

  * `stop_prefix`: a dispatch in which some handlers stop propagation makes the same calls as the
    dispatch in which none does (`noStop`), up to and including the first call of a handler that
    stops propagation; after it, only listeners of the node and phase of that call run
    (`stop_confines`);
  * `stop_delegs_prefix` (event.delegate.path-order, event.delegate.nested-roots,
    event.delegate.stop): the delegated handlers that run up to that call are a prefix of `dplan`,
    the handlers that the requirements call for, each run by its boundary; when the handler that
    stops is a delegated handler, they are all the delegated handlers that run, and that prefix
    ends with it (`stop_delegs_eq`);
  * `stop_managed_boundary` (event.delegate.managed-boundary, event.delegate.same-node): up to and
    including that call, the order of delegated handlers and bubble-phase managed listeners is the
    order without `stopPropagation()`: a delegated handler whose boundary is at or below a
    bubble-phase managed listener runs before it, one whose boundary is above runs after it.

  The handlers that stop propagation are the parameter `stops` of `DEnv`; JavaScript is not
  formalized.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-int.
-/
import SvelteRender.BindEventsExtPlan

namespace SvelteRender.BindEventsInt

open SvelteRender.BindEvents SvelteRender.BindEventsExt

variable {V : Type}

/-- The same dispatch environment in which no handler stops propagation
    (sec-event-delegation). -/
def noStop (E : DEnv V) : DEnv V := { E with stops := fun _ => false }

/-- The relation between a run of an operation of the dispatch with `E` (state `a`) and the same
    run with `noStop E` (state `b`), both from the state `s`: either they are equal and every call
    they added is of a handler that does not stop propagation; or they made the same calls up to and
    including a first call of a handler that stops propagation, and then possibly different ones
    (sec-event-delegation). -/
def Sim (E : DEnv V) (s a b : DSt V) : Prop :=
  (a = b ∧ a.stop = false ∧ ∃ N, a.log = s.log ++ N ∧ ∀ d ∈ N, E.stops d.h = false) ∨
  (∃ A c B B', a.log = s.log ++ A ++ c :: B ∧ b.log = s.log ++ A ++ c :: B' ∧
    E.stops c.h = true ∧ ∀ d ∈ A, E.stops d.h = false)

theorem Sim.refl (E : DEnv V) (s : DSt V) (hs : s.stop = false) : Sim E s s s :=
  Or.inl ⟨rfl, hs, [], by simp, by simp⟩

theorem ext_log {P : Call V → Prop} {a b : DSt V} (h : Ext P a b) : ∃ N, b.log = a.log ++ N :=
  let ⟨N, hN, _⟩ := h; ⟨N, hN⟩

/-- Runs that continue after `Sim` keep it, when the continuation of an equal state keeps it and
    every continuation only appends calls. -/
theorem Sim.seq {E : DEnv V} {s a b : DSt V} (h : Sim E s a b) (F G : DSt V → DSt V)
    (hF : ∀ t, t.stop = false → Sim E t (F t) (G t)) (eF : ∀ t, ∃ N, (F t).log = t.log ++ N)
    (eG : ∀ t, ∃ N, (G t).log = t.log ++ N) : Sim E s (F a) (G b) := by
  rcases h with ⟨rfl, hst, N, hN, hn⟩ | ⟨A, c, B, B', ha, hb, hc, hA⟩
  · rcases hF a hst with ⟨he', hst', N', hN', hn'⟩ | ⟨A', c', C, C', ha', hb', hc', hA'⟩
    · refine Or.inl ⟨he', hst', N ++ N', by rw [hN', hN, List.append_assoc], ?_⟩
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hn d hd
      · exact hn' d hd
    · refine Or.inr ⟨N ++ A', c', C, C', by rw [ha', hN]; simp, by rw [hb', hN]; simp, hc', ?_⟩
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hn d hd
      · exact hA' d hd
  · obtain ⟨X, hX⟩ := eF a
    obtain ⟨Y, hY⟩ := eG b
    exact Or.inr ⟨A, c, B ++ X, B' ++ Y, by rw [hX, ha]; simp, by rw [hY, hb]; simp, hc, hA⟩

/-- A run of a list of operations keeps `Sim` (sec-event-delegation). -/
theorem Sim.foldl {α : Type} {E : DEnv V} (F G : DSt V → α → DSt V)
    (hF : ∀ t x, t.stop = false → Sim E t (F t x) (G t x)) (eF : ∀ t x, ∃ N, (F t x).log = t.log ++ N)
    (eG : ∀ t x, ∃ N, (G t x).log = t.log ++ N) :
    ∀ (xs : List α) (s a b : DSt V), Sim E s a b → Sim E s (xs.foldl F a) (xs.foldl G b)
  | [], _, _, _, h => h
  | x :: xs, s, a, b, h => by
    simp only [List.foldl_cons]
    exact Sim.foldl F G hF eF eG xs s _ _ (Sim.seq h (F · x) (G · x) (fun t ht => hF t x ht)
      (fun t => eF t x) (fun t => eG t x))

/-! ## The operations of the dispatch -/

theorem callH_sim (E : DEnv V) (s : DSt V) (c : Call V) (hs : s.stop = false) :
    Sim E s (callH E s c) (callH (noStop E) s c) := by
  cases h : E.stops c.h
  · left
    refine ⟨by simp [callH, h, noStop], by simp [callH, h, hs], [c], by simp [callH], ?_⟩
    intro d hd; simp at hd; subst hd; exact h
  · right
    exact ⟨[], c, [], [], by simp [callH], by simp [callH], h, by simp⟩

theorem wstep_sim (E : DEnv V) (b i : Nat) (s : DSt V) (hs : s.stop = false) :
    Sim E s (wstep E b i s) (wstep (noStop E) b i s) := by
  unfold wstep
  show Sim E s (match E.path[i]? with
    | some n => match n.deleg E.type with
      | some h => if i == 0 || !n.disabled then callH E s ⟨h, i, b, .delegated, false⟩ else s
      | none => s
    | none => s) (match E.path[i]? with
    | some n => match n.deleg E.type with
      | some h => if i == 0 || !n.disabled then callH (noStop E) s ⟨h, i, b, .delegated, false⟩ else s
      | none => s
    | none => s)
  split
  · split
    · split
      · exact callH_sim E s _ hs
      · exact Sim.refl E s hs
    · exact Sim.refl E s hs
  · exact Sim.refl E s hs

theorem walk_sim (E : DEnv V) (b : Nat) :
    ∀ (is : List Nat) (s : DSt V), s.stop = false → Sim E s (walk E b is s) (walk (noStop E) b is s)
  | [], s, hs => Sim.refl E s hs
  | i :: is, s, hs => by
    rcases wstep_sim E b i s hs with ⟨he, hst, N, hN, hn⟩ | hc
    · have hst' : (wstep (noStop E) b i s).stop = false := by rw [← he]; exact hst
      simp only [walk, hst, hst', Bool.false_eq_true, ite_false]
      rw [← he]
      exact Sim.seq (Or.inl ⟨rfl, hst, N, hN, hn⟩) (walk E b is) (walk (noStop E) b is)
        (fun t ht => walk_sim E b is t ht) (fun t => ext_log (walk_ext E b is t))
        (fun t => ext_log (walk_ext (noStop E) b is t)) |> fun h => by
          simpa using h
    · obtain ⟨A, c, B, B', ha, hb, hcs, hA⟩ := hc
      have e1 : ∃ N, (walk E b (i :: is) s).log = (wstep E b i s).log ++ N := by
        simp only [walk]; split
        · exact ⟨[], by simp⟩
        · exact ext_log (walk_ext E b is _)
      have e2 : ∃ N, (walk (noStop E) b (i :: is) s).log = (wstep (noStop E) b i s).log ++ N := by
        simp only [walk]; split
        · exact ⟨[], by simp⟩
        · exact ext_log (walk_ext (noStop E) b is _)
      obtain ⟨X, hX⟩ := e1
      obtain ⟨Y, hY⟩ := e2
      exact Or.inr ⟨A, c, B ++ X, B' ++ Y, by rw [hX, ha]; simp, by rw [hY, hb]; simp, hcs, hA⟩

/-- An operation that changes neither the calls nor the stop propagation flag keeps `Sim`. -/
theorem Sim.post {E : DEnv V} {s a b : DSt V} (h : Sim E s a b) (G : DSt V → DSt V)
    (hG : ∀ x, (G x).log = x.log ∧ (G x).stop = x.stop) : Sim E s (G a) (G b) := by
  rcases h with ⟨rfl, hst, N, hN, hn⟩ | ⟨A, c, B, B', ha, hb, hc, hA⟩
  · exact Or.inl ⟨rfl, by rw [(hG a).2, hst], N, by rw [(hG a).1, hN], hn⟩
  · exact Or.inr ⟨A, c, B, B', by rw [(hG a).1, ha], by rw [(hG b).1, hb], hc, hA⟩

theorem Sim.of_log {E : DEnv V} {s s' a b : DSt V} (h : Sim E s a b) (hl : s.log = s'.log) :
    Sim E s' a b := by
  unfold Sim at *; rw [← hl]; exact h

theorem ddelGo_sim (E : DEnv V) (b : Nat) (was : Bool) (st : DSt V) (s0 : Nat) (hs : st.stop = false) :
    Sim E st (ddelGo E b was st s0) (ddelGo (noStop E) b was st s0) := by
  unfold ddelGo
  split
  · exact Sim.refl E st hs
  · exact Sim.post (walk_sim E b _ st hs)
      (fun st1 => { (if !was && st1.stop then { st1 with stoppedAt := some b } else st1) with handledAt := some b })
      (fun x => by constructor <;> (simp only; split <;> rfl))

theorem ddel_sim (E : DEnv V) (b : Nat) (st : DSt V) (hs : st.stop = false) :
    Sim E st (ddel E b st) (ddel (noStop E) b st) := by
  have he : (ddelEntry st).stop = false := by rw [ddelEntry_stop]; exact hs
  have hl : (ddelEntry st).log = st.log := ddelEntry_log st
  unfold ddel
  show Sim E st (if st.stop && st.stoppedAt == some b then st else
      match st.handledAt with
      | none => ddelGo E b st.stop (ddelEntry st) 0
      | some a => if isGlobal E b then { ddelEntry st with handledAt := some b }
        else ddelGo E b st.stop (ddelEntry st) (if a ≤ b then a else 0))
    (if st.stop && st.stoppedAt == some b then st else
      match st.handledAt with
      | none => ddelGo (noStop E) b st.stop (ddelEntry st) 0
      | some a => if isGlobal E b then { ddelEntry st with handledAt := some b }
        else ddelGo (noStop E) b st.stop (ddelEntry st) (if a ≤ b then a else 0))
  split
  · exact Sim.refl E st hs
  · split
    · exact (ddelGo_sim E b _ _ 0 he).of_log hl
    · split
      · exact Or.inl ⟨rfl, by simp [he], [], by simp [hl], by simp⟩
      · exact (ddelGo_sim E b _ _ _ he).of_log hl

theorem managedCall_sim (E : DEnv V) (j : Nat) (c : Bool) (h : V) (st : DSt V) (hs : st.stop = false) :
    Sim E st (managedCall E j c h st) (managedCall (noStop E) j c h st) := by
  unfold managedCall
  split
  · exact callH_sim E st _ hs
  · exact Sim.refl E st hs

theorem managedCall_log (E : DEnv V) (j : Nat) (c : Bool) (h : V) (st : DSt V) :
    ∃ N, (managedCall E j c h st).log = st.log ++ N := by
  unfold managedCall; split
  · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

theorem invoke_sim (E : DEnv V) (j : Nat) (cap : Bool) (st : DSt V) (l : Lis V) (hs : st.stop = false) :
    Sim E st (invoke E j cap st l) (invoke (noStop E) j cap st l) := by
  cases l with
  | native t c h =>
    show Sim E st (if t == E.type && c == cap then callH E st ⟨h, j, j, .native, c⟩ else st)
      (if t == E.type && c == cap then callH (noStop E) st ⟨h, j, j, .native, c⟩ else st)
    split
    · exact callH_sim E st _ hs
    · exact Sim.refl E st hs
  | managed t c h =>
    show Sim E st (if t == E.type && c == cap then managedCall E j c h (managedPre E j c st) else st)
      (if t == E.type && c == cap then managedCall (noStop E) j c h (managedPre (noStop E) j c st) else st)
    split
    · have hp : Sim E st (managedPre E j c st) (managedPre (noStop E) j c st) := by
        unfold managedPre; split
        · exact Sim.refl E st hs
        · exact ddel_sim E j st hs
      exact Sim.seq hp (managedCall E j c h) (managedCall (noStop E) j c h)
        (fun t ht => managedCall_sim E j c h t ht) (managedCall_log E j c h)
        (managedCall_log (noStop E) j c h)
    · exact Sim.refl E st hs
  | root t =>
    show Sim E st (if t == E.type && !cap then ddel E j st else st)
      (if t == E.type && !cap then ddel (noStop E) j st else st)
    split
    · exact ddel_sim E j st hs
    · exact Sim.refl E st hs

theorem invokeNode_sim (E : DEnv V) (cap : Bool) (st : DSt V) (j : Nat) (hs : st.stop = false) :
    Sim E st (invokeNode E cap st j) (invokeNode (noStop E) cap st j) := by
  unfold invokeNode
  show Sim E st (if st.stop then st else match E.path[j]? with
      | some n => n.listeners.foldl (invoke E j cap) st
      | none => st)
    (if st.stop then st else match E.path[j]? with
      | some n => n.listeners.foldl (invoke (noStop E) j cap) st
      | none => st)
  simp only [hs, Bool.false_eq_true, ite_false]
  split
  · exact Sim.foldl (invoke E j cap) (invoke (noStop E) j cap) (fun t x ht => invoke_sim E j cap t x ht)
      (fun t x => ext_log (invoke_ext E j cap t x)) (fun t x => ext_log (invoke_ext (noStop E) j cap t x))
      _ st st st (Sim.refl E st hs)
  · exact Sim.refl E st hs

theorem foldl_log {α : Type} (f : DSt V → α → DSt V) (hf : ∀ st x, ∃ N, (f st x).log = st.log ++ N) :
    ∀ (xs : List α) (st : DSt V), ∃ N, (xs.foldl f st).log = st.log ++ N
  | [], st => ⟨[], by simp⟩
  | x :: xs, st => by
    obtain ⟨N, hN⟩ := hf st x
    obtain ⟨M, hM⟩ := foldl_log f hf xs (f st x)
    exact ⟨N ++ M, by simp [List.foldl_cons, hM, hN]⟩

/-- **The dispatch with and without `stopPropagation()`** (sec-event-delegation): from the start of
    a dispatch, a dispatch in which some handlers stop propagation and the same dispatch in which none
    does are related by `Sim`. -/
theorem domDispatch_sim (E : DEnv V) (bubbles : Bool) :
    Sim E DSt.init (domDispatch E bubbles) (domDispatch (noStop E) bubbles) := by
  have hn : ∀ t (x : Nat), t.stop = false → Sim E t (invokeNode E true t x) (invokeNode (noStop E) true t x) :=
    fun t x ht => invokeNode_sim E true t x ht
  have hc : Sim E DSt.init (capturePhase E DSt.init) (capturePhase (noStop E) DSt.init) :=
    Sim.foldl (invokeNode E true) (invokeNode (noStop E) true) hn
      (fun t x => ext_log (invokeNode_ext E true t x)) (fun t x => ext_log (invokeNode_ext (noStop E) true t x))
      _ _ _ _ (Sim.refl E DSt.init rfl)
  exact Sim.seq hc (bubblePhase E bubbles) (bubblePhase (noStop E) bubbles)
    (fun t ht => Sim.foldl (invokeNode E false) (invokeNode (noStop E) false)
      (fun t x ht => invokeNode_sim E false t x ht)
      (fun t x => ext_log (invokeNode_ext E false t x)) (fun t x => ext_log (invokeNode_ext (noStop E) false t x))
      _ t t t (Sim.refl E t ht))
    (fun t => foldl_log _ (fun st j => ext_log (invokeNode_ext E false st j)) _ t)
    (fun t => foldl_log _ (fun st j => ext_log (invokeNode_ext (noStop E) false st j)) _ t)

/-! ## The calls up to the first handler that stops propagation -/

/-- The calls of a log up to and including the first call of a handler that stops propagation, or
    all of them when none does (sec-event-delegation). -/
def upToStop (E : DEnv V) : List (Call V) → List (Call V)
  | [] => []
  | c :: l => c :: (if E.stops c.h then [] else upToStop E l)

theorem upToStop_none (E : DEnv V) : ∀ (l : List (Call V)), (∀ d ∈ l, E.stops d.h = false) → upToStop E l = l
  | [], _ => rfl
  | c :: l, h => by
    simp only [upToStop, h c (List.mem_cons_self ..), Bool.false_eq_true, ite_false]
    rw [upToStop_none E l (fun d hd => h d (List.mem_cons_of_mem c hd))]

theorem upToStop_first (E : DEnv V) (c : Call V) (B : List (Call V)) (hc : E.stops c.h = true) :
    ∀ (A : List (Call V)), (∀ d ∈ A, E.stops d.h = false) → upToStop E (A ++ c :: B) = A ++ [c]
  | [], _ => by simp [upToStop, hc]
  | d :: A, h => by
    simp only [List.cons_append, upToStop, h d (List.mem_cons_self ..), Bool.false_eq_true, ite_false]
    rw [upToStop_first E c B hc A (fun x hx => h x (List.mem_cons_of_mem d hx))]

/-- **A dispatch with `stopPropagation()` agrees with the dispatch without it up to the first
    handler that stops propagation** (sec-event-delegation, event.delegate.stop): on every path, the
    calls up to and including the first call of a handler that stops propagation are those of the
    same dispatch in which no handler stops propagation, up to that call; if no handler that runs
    stops propagation, the two dispatches make the same calls. After that call, only listeners of
    the node and the phase of that call run (`stop_confines`). -/
theorem stop_prefix (E : DEnv V) (bubbles : Bool) :
    ((domDispatch E bubbles).log = (domDispatch (noStop E) bubbles).log ∧
        ∀ d ∈ (domDispatch E bubbles).log, E.stops d.h = false) ∨
    ∃ A c B B', (domDispatch E bubbles).log = A ++ c :: B ∧
      (domDispatch (noStop E) bubbles).log = A ++ c :: B' ∧ E.stops c.h = true ∧
      (∀ d ∈ A, E.stops d.h = false) ∧ ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture := by
  rcases domDispatch_sim E bubbles with ⟨he, _, N, hN, hn⟩ | ⟨A, c, B, B', ha, hb, hc, hA⟩
  · left
    refine ⟨by rw [he], fun d hd => hn d ?_⟩
    simpa [hN, DSt.init] using hd
  · right
    simp only [DSt.init, List.nil_append] at ha hb
    exact ⟨A, c, B, B', ha, hb, hc, hA, stop_confines E bubbles A B c ha hc hA⟩

/-- The calls up to the first handler that stops propagation are a prefix of the calls of the
    same dispatch without `stopPropagation()`, and the calls with `stopPropagation()` are those calls
    followed by calls of listeners of the node and phase of the last of them. -/
theorem upToStop_spec (E : DEnv V) (bubbles : Bool) :
    upToStop E (domDispatch E bubbles).log <+: (domDispatch (noStop E) bubbles).log ∧
    ∃ R, (domDispatch E bubbles).log = upToStop E (domDispatch E bubbles).log ++ R ∧
      ∀ c, (upToStop E (domDispatch E bubbles).log).getLast? = some c →
        ∀ d ∈ R, d.at_ = c.at_ ∧ d.capture = c.capture := by
  rcases stop_prefix E bubbles with ⟨he, hn⟩ | ⟨A, c, B, B', ha, hb, hc, hA, hB⟩
  · rw [upToStop_none E _ hn]
    exact ⟨by rw [he]; exact List.prefix_refl _, [], by simp, by simp⟩
  · rw [ha, upToStop_first E c B hc A hA]
    refine ⟨by rw [hb]; exact ⟨B', by simp⟩, B, by simp, fun c' hc' d hd => ?_⟩
    simp at hc'; subst hc'; exact hB d hd

/-- **Delegated handlers with `stopPropagation()`** (event.delegate.path-order,
    event.delegate.nested-roots, event.delegate.disabled, event.delegate.stop): on every path, the
    delegated handlers that run up to and including the first call of a handler that stops
    propagation are a prefix of `dplan`, the delegated handlers that the requirements call for,
    each run by its boundary (`SvelteRender/BindEventsExtPlan.lean`). -/
theorem stop_delegs_prefix (E : DEnv V) :
    delegs (upToStop E (domDispatch E true).log) <+: dplan E := by
  have h1 := (upToStop_spec E true).1
  have h2 : delegs (domDispatch (noStop E) true).log = dplan (noStop E) :=
    nostop_delegs (noStop E) (fun _ => rfl)
  have h3 : dplan (noStop E) = dplan E := rfl
  rw [← h3, ← h2]
  obtain ⟨t, ht⟩ := h1
  rw [← ht, delegs_append]
  exact List.prefix_append _ _

/-- **When a delegated handler stops propagation** (event.delegate.stop,
    event.delegate.nested-roots): on every path, if the first handler that stops propagation is a
    delegated handler, the delegated handlers that run are exactly a prefix of `dplan` that ends
    with it: those of the nodes from the target up to its node that the requirements call for, and
    none further out. -/
theorem stop_delegs_eq (E : DEnv V) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E true).log = A ++ c :: B) (hk : c.kind = .delegated) (hc : E.stops c.h = true)
    (hA : ∀ d ∈ A, E.stops d.h = false) :
    delegs (domDispatch E true).log = delegs A ++ [c] ∧ delegs A ++ [c] <+: dplan E := by
  have hB := stop_delegated E true A B c h hk hc hA
  have e1 : delegs (domDispatch E true).log = delegs A ++ [c] := by
    rw [h, delegs_append]; simp [delegs, hk]; exact hB
  refine ⟨e1, ?_⟩
  have := stop_delegs_prefix E
  rw [h, upToStop_first E c B hc A hA, delegs_append] at this
  simpa [delegs, hk] using this

/-- **The order of delegated handlers and managed listeners with `stopPropagation()`**
    (event.delegate.managed-boundary, event.delegate.same-node): on every path, for the call `m` of a
    bubble-phase managed listener that runs no later than the first call of a handler that stops
    propagation, the delegated handlers that run before it are run by boundaries at its node or
    inside it, and those that run after it, up to that first call, by boundaries outside it. -/
theorem stop_managed_boundary (E : DEnv V) (bubbles : Bool) (X Y : List (Call V)) (m : Call V)
    (h : upToStop E (domDispatch E bubbles).log = X ++ m :: Y) (hm : m.kind = .managed)
    (hcap : m.capture = false) :
    (∀ d ∈ X, d.kind = .delegated → d.at_ ≤ m.node) ∧
      (∀ d ∈ Y, d.kind = .delegated → m.node < d.at_) := by
  obtain ⟨t, ht⟩ := (upToStop_spec E bubbles).1
  rw [h] at ht
  have := nostop_managed_boundary (noStop E) (fun _ => rfl) bubbles X (Y ++ t) m
    (by rw [← ht]; simp) hm hcap
  exact ⟨this.1, fun d hd => this.2 d (List.mem_append_left _ hd)⟩

/-! ## A delegated handler that stops propagation skips the managed listeners of its boundary -/

/-- `Clean` of `SvelteRender/BindEventsDispatch.lean`, strengthened: after the first call that
    stops propagation, when it is a delegated handler, no delegated handler and no bubble-phase
    managed listener is called (sec-dispatchdelegated step 13.c, sec-addmanagedlistener step 1.b,
    event.delegate.stop-managed). -/
def CleanM (E : DEnv V) (st : DSt V) : Prop :=
  ∀ (A B : List (Call V)) (c : Call V), st.log = A ++ c :: B → c.kind = .delegated →
    E.stops c.h = true → (∀ d ∈ A, E.stops d.h = false) →
    (∀ d ∈ B, d.kind ≠ .delegated ∧ (d.kind = .managed → d.capture = true)) ∧ st.stop = true ∧
      st.stoppedAt = some c.at_

/-- Once a delegated handler stopped propagation at the boundary `j`, a listener of `j` calls no
    delegated handler and no bubble-phase managed handler (sec-dispatchdelegated step 2,
    sec-addmanagedlistener step 1.b: [[DelegationStoppedAt]] is `j`). -/
theorem invoke_stoppedM (E : DEnv V) (j : Nat) (cap : Bool) (st : DSt V) (l : Lis V)
    (hs : st.stop = true) (ha : st.stoppedAt = some j) :
    (invoke E j cap st l).stop = true ∧ (invoke E j cap st l).stoppedAt = some j ∧
      ∃ new, (invoke E j cap st l).log = st.log ++ new ∧
        ∀ d ∈ new, d.kind ≠ .delegated ∧ (d.kind = .managed → d.capture = true) := by
  have hd : ddel E j st = st := by simp [ddel, hs, ha]
  have hid : st.stop = true ∧ st.stoppedAt = some j ∧ ∃ new, st.log = st.log ++ new ∧
      ∀ d ∈ new, d.kind ≠ .delegated ∧ (d.kind = .managed → d.capture = true) :=
    ⟨hs, ha, [], by simp, by simp⟩
  cases l with
  | native t c h =>
    simp only [invoke]; split
    · exact ⟨by simp [callH, hs], ha, [_], rfl, by simp⟩
    · exact hid
  | managed t c h =>
    simp only [invoke]; split
    · cases c
      · simp only [managedPre, managedCall, Bool.false_eq_true, ite_false, hd, Bool.false_or, ha]
        simp [hid]
      · simp only [managedPre, managedCall, ite_true, Bool.true_or]
        exact ⟨by simp [callH, hs], ha, [_], rfl, by simp⟩
    · exact hid
  | root t =>
    simp only [invoke]; split
    · rw [hd]; exact hid
    · exact hid

/-- The listeners of one node in one phase preserve `StopFlag` and `CleanM` (the proof of
    `invokeNode_clean`, with `invoke_stoppedM`). -/
theorem invokeNode_cleanM (E : DEnv V) (cap : Bool) (st : DSt V) (j : Nat) (hf : StopFlag E st)
    (hc : CleanM E st) : StopFlag E (invokeNode E cap st j) ∧ CleanM E (invokeNode E cap st j) := by
  refine ⟨hf.of_stopEq (invokeNode_stopEq E cap st j), ?_⟩
  unfold invokeNode
  split
  · exact hc
  · rename_i hst
    have hst' : st.stop = false := by simpa using hst
    have hno : ∀ d ∈ st.log, E.stops d.h = false := by
      unfold StopFlag at hf; rw [hst'] at hf; exact no_stop_of_flag E hf.symm
    split
    · rename_i n _
      let R : DSt V → Prop := fun s => StopFlag E s ∧ CleanM E s ∧
        ∃ new, s.log = st.log ++ new ∧ ∀ d ∈ new, d.at_ = j
      have hR : ∀ (ls : List (Lis V)) (s : DSt V), R s → R (ls.foldl (invoke E j cap) s) := by
        intro ls
        induction ls with
        | nil => exact fun s h => h
        | cons l ls ih =>
          intro s ⟨sf, sc, new, en, pn⟩
          apply ih
          obtain ⟨n1, e1, s1⟩ := invoke_stopEq E j cap s l
          obtain ⟨n1', e1', p1⟩ := invoke_ext E j cap s l
          have hn : n1' = n1 := by rw [e1] at e1'; exact (List.append_cancel_left e1').symm
          subst hn
          have pat : ∀ d ∈ n1', d.at_ = j := by
            intro d hd
            obtain ⟨_, _, q3, q4⟩ := p1 d hd
            by_cases hk : d.kind = .delegated
            · exact (q3 hk).1
            · exact (q4 hk).1
          refine ⟨sf.of_stopEq ⟨n1', e1, s1⟩, ?_, new ++ n1', by rw [e1, en, List.append_assoc], ?_⟩
          · intro A B c h hk hcs hA
            rw [e1] at h
            cases hss : s.stop with
            | false =>
              have hsn : ∀ d ∈ s.log, E.stops d.h = false := by
                unfold StopFlag at sf; rw [hss] at sf; exact no_stop_of_flag E sf.symm
              rcases split_mid h with ⟨a', hA', hR⟩ | ⟨c'', hn, _⟩
              · obtain ⟨hB, h2, h3⟩ := invoke_fresh E j cap s l hss a' B c (by rw [e1, hR]) hk hcs
                  (fun d hd => hA d (by rw [hA']; simp [hd]))
                have : c.at_ = j := pat c (by rw [hR]; simp)
                refine ⟨by simp [hB], h2, by rw [h3, this]⟩
              · have := hsn c (by rw [hn]; simp)
                rw [hcs] at this; exact absurd this (by simp)
            | true =>
              have hex : s.log.any (fun c => E.stops c.h) = true := by
                unfold StopFlag at sf; rw [← sf, hss]
              rcases split_mid h with ⟨a', hA', _⟩ | ⟨c'', hn, hB⟩
              · obtain ⟨y, hy, hys⟩ := List.any_eq_true.mp hex
                have := hA y (by rw [hA']; simp [hy])
                simp [this] at hys
              · obtain ⟨q1, _, q3⟩ := sc A c'' c hn hk hcs hA
                have hcj : c.at_ = j := by
                  have hcm : c ∈ s.log := by rw [hn]; simp
                  rw [en] at hcm
                  rcases List.mem_append.mp hcm with hm | hm
                  · have := hno c hm; rw [hcs] at this; exact absurd this (by simp)
                  · exact pn c hm
                rw [hcj] at q3
                obtain ⟨r1, r2, new2, e2, p2⟩ := invoke_stoppedM E j cap s l hss q3
                rw [e1] at e2
                have := List.append_cancel_left e2
                subst this
                refine ⟨?_, r1, by rw [r2, hcj]⟩
                intro d hd
                rw [hB] at hd
                rcases List.mem_append.mp hd with hm | hm
                · exact q1 d hm
                · exact p2 d hm
          · intro d hd
            rcases List.mem_append.mp hd with hm | hm
            · exact pn d hm
            · exact pat d hm
      exact (hR n.listeners st ⟨hf, hc, [], by simp, by simp⟩).2.1
    · exact hc

/-- A dispatch satisfies `StopFlag` and `CleanM`. -/
theorem domDispatch_cleanM (E : DEnv V) (bubbles : Bool) :
    StopFlag E (domDispatch E bubbles) ∧ CleanM E (domDispatch E bubbles) := by
  rw [domDispatch_phases]
  have : ∀ (xs : List (Nat × Bool)) (st : DSt V), StopFlag E st ∧ CleanM E st →
      StopFlag E (xs.foldl (phaseStep E) st) ∧ CleanM E (xs.foldl (phaseStep E) st) := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih =>
      intro st ⟨h1, h2⟩
      exact ih _ (invokeNode_cleanM E x.2 st x.1 h1 h2)
  apply this
  refine ⟨rfl, ?_⟩
  intro A B c h
  simp [DSt.init] at h

/-- A delegated call is made outside the capture phase (sec-dispatchdelegated is run only by a
    bubble-phase listener, sec-createdelegationroot step 2.a.i, sec-addmanagedlistener step 1.a). -/
theorem delegated_not_capture (E : DEnv V) (bubbles : Bool) :
    ∀ d ∈ (domDispatch E bubbles).log, d.kind = .delegated → d.capture = false := by
  rw [domDispatch_phases]
  obtain ⟨N, hN, hP⟩ := Ext.foldl (P := fun d : Call V => d.kind = .delegated → d.capture = false)
    (phaseStep E) (fun st x => by
      refine (invokeNode_ext E x.2 st x.1).mono ?_
      intro d ⟨p1, p2, _, _⟩ hk
      cases hx : x.2
      · rw [p1, hx]
      · exact absurd hk (p2 hx)) (phases E bubbles) DSt.init
  intro d hd
  rw [hN] at hd
  exact hP d (by simpa [DSt.init] using hd)

/-- **A delegated handler that stops propagation skips the managed listeners of its boundary**
    (event.delegate.stop-managed): on every path, when the first handler that stops propagation is
    a delegated handler run on behalf of the listener of the boundary `c.at_`, no bubble-phase
    managed listener of that boundary is called in the whole dispatch: not before it (such a
    listener runs DispatchDelegated first, which runs every delegated handler with that boundary
    before the listener's handler, `stop_managed_boundary`), and not after it
    ([[DelegationStoppedAt]], `CleanM`); after it, only native listeners of the boundary run
    (`stop_confines`). -/
theorem stop_managed_skipped (E : DEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E bubbles).log = A ++ c :: B) (hk : c.kind = .delegated)
    (hc : E.stops c.h = true) (hA : ∀ d ∈ A, E.stops d.h = false) :
    (∀ d ∈ (domDispatch E bubbles).log, d.kind = .managed → d.capture = false → d.node ≠ c.at_) ∧
      ∀ d ∈ B, d.kind = .native ∧ d.at_ = c.at_ := by
  have hcc : c.capture = false := delegated_not_capture E bubbles c (by rw [h]; simp) hk
  have hB := ((domDispatch_cleanM E bubbles).2 A B c h hk hc hA).1
  have hconf := stop_confines E bubbles A B c h hc hA
  refine ⟨fun d hd hm hcap => ?_, fun d hd => ?_⟩
  · rw [h] at hd
    rcases List.mem_append.mp hd with hdA | hdc
    · obtain ⟨X, Y, hXY⟩ := List.append_of_mem hdA
      have hu : upToStop E (domDispatch E bubbles).log = X ++ d :: (Y ++ [c]) := by
        rw [h, upToStop_first E c B hc A hA, hXY]; simp
      have := (stop_managed_boundary E bubbles X (Y ++ [c]) d hu hm hcap).2 c (by simp) hk
      omega
    · rcases List.mem_cons.mp hdc with rfl | hdB
      · rw [hk] at hm; cases hm
      · have := (hB d hdB).2 hm; rw [this] at hcap; cases hcap
  · obtain ⟨h1, h2⟩ := hB d hd
    obtain ⟨h3, h4⟩ := hconf d hd
    refine ⟨?_, h3⟩
    cases hdk : d.kind with
    | native => rfl
    | delegated => exact absurd hdk h1
    | managed => have := h2 hdk; rw [h4, hcc] at this; cases this

end SvelteRender.BindEventsInt
