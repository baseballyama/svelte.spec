/-
  Annex D.6 (SvelteRender), work package 12-events-03: one managed listener in one dispatch
  (sec-addmanagedlistener), for every event path that satisfies `PathOK`, any other listeners and any
  handlers.

  * `ownCalls` are the calls that the listeners of the path would make if nothing stopped the event: in the
    capture phase from the Window inwards, then in the target and bubble phases outwards.
  * `managed_outcome`: the handlers that satisfy `p`, when only one listener of the path has such a handler
    for the type and the phase: it is called exactly once, in its phase, unless a handler that is called
    before it stops propagation, or a delegated handler throws.
-/
import SvelteRender.Pkg12Events02Boundary

namespace SvelteRender.Pkg12Events03

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02

variable {V : Type}

/-- The calls of the handlers of the listeners of the entries `js`, for the type and the phase `cap`. -/
def own (E : Env V) (js : List Nat) (cap : Bool) : List (Call V) :=
  js.flatMap fun j => match (nodesOf E.path)[j]? with
    | some b => (E.nd b).listeners.flatMap (ownCall E b cap)
    | none => []

/-- The calls that the listeners of the path would make if nothing stopped the event (`own`). -/
def ownCalls (E : Env V) (bubbles : Bool) : List (Call V) :=
  own E (List.range E.path.length).reverse true ++ own E (bubbleEntries E.path bubbles) false

/-- The calls of the handlers that satisfy `p`. -/
def sel (p : V → Bool) (log : List (Call V)) : List (Call V) := log.filter fun c => p c.h

theorem sel_append (p : V → Bool) (a b : List (Call V)) : sel p (a ++ b) = sel p a ++ sel p b := by
  simp [sel]

theorem sel_none {p : V → Bool} {l : List (Call V)} (h : ∀ c ∈ l, p c.h = false) : sel p l = [] := by
  unfold sel
  rw [List.filter_eq_nil_iff]
  intro c hc; simp [h c hc]

theorem sublist_step {α : Type} {a b c d e : List α} (h1 : c.Sublist (b ++ d)) (h2 : b.Sublist (a ++ e)) :
    c.Sublist (a ++ (e ++ d)) := by
  rw [← List.append_assoc]
  exact h1.trans (List.Sublist.append h2 (List.Sublist.refl d))

/-! ## At most once -/

section

variable (E : Env V) (h : PathOK E.path) {p : V → Bool} (hp : ∀ x k, E.deleg x = some k → p k = false)
include h hp

theorem invokeI_sel {j b : Nat} (hj : (nodesOf E.path)[j]? = some b) (cap : Bool) (st : St V) (l : Lis V) :
    (sel p (invokeI E j b cap st l).log).Sublist (sel p st.log ++ sel p (ownCall E b cap l)) := by
  obtain ⟨R, M, e, hR, _, hM, _⟩ := invokeI_adds E h hj cap st l
  have hlog : (invokeI E j b cap st l).log = st.log ++ (R ++ M) := e.log
  have h0 : sel p R = [] := sel_none fun c hc => hp _ _ (hR c hc).2.2.2.1
  rw [hlog, sel_append, sel_append, h0, List.nil_append]
  refine List.Sublist.append (List.Sublist.refl _) ?_
  rcases hM with rfl | rfl
  · simp [sel]
  · exact List.Sublist.refl _

theorem foldL_sel {j b : Nat} (hj : (nodesOf E.path)[j]? = some b) (cap : Bool) :
    ∀ (ls : List (Lis V)) (st : St V), (sel p (ls.foldl (invokeI E j b cap) st).log).Sublist
      (sel p st.log ++ sel p (ls.flatMap (ownCall E b cap)))
  | [], st => by simp [sel]
  | l :: ls, st => by
    rw [List.foldl_cons, List.flatMap_cons, sel_append]
    exact sublist_step (foldL_sel hj cap ls _) (invokeI_sel E h hp hj cap st l)

theorem invokeNode_sel (cap : Bool) (st : St V) (j : Nat) :
    (sel p (invokeNode E cap st j).log).Sublist (sel p st.log ++ sel p (own E [j] cap)) := by
  unfold invokeNode
  split
  · exact List.sublist_append_left ..
  · split
    · rename_i e he
      have := foldL_sel E h hp (node_at he) cap (E.nd e.node).listeners st
      simpa [own, node_at he] using this
    · exact List.sublist_append_left ..

theorem foldN_sel (cap : Bool) : ∀ (js : List Nat) (st : St V),
    (sel p (js.foldl (invokeNode E cap) st).log).Sublist (sel p st.log ++ sel p (own E js cap))
  | [], st => by simp [sel, own]
  | j :: js, st => by
    have e : own E (j :: js) cap = own E [j] cap ++ own E js cap := by simp [own]
    rw [List.foldl_cons, e, sel_append]
    exact sublist_step (foldN_sel cap js _) (invokeNode_sel E h hp cap st j)

/-- **A dispatch makes no call that its listeners do not make** (sec-event-delegation): the calls of the
    handlers that satisfy `p`, none of which is a delegated handler of the type, are some of those of
    `ownCalls`, in the same order. -/
theorem dispatch_sel (bubbles : Bool) (s : Slots) :
    (sel p (Pkg12Events01.dispatch E bubbles s).log).Sublist (sel p (ownCalls E bubbles)) := by
  have h1 := foldN_sel E h hp true (List.range E.path.length).reverse (St.start s)
  have h2 := foldN_sel E h hp false (bubbleEntries E.path bubbles) (afterCapture E s)
  have h0 : sel p (St.start s : St V).log = [] := rfl
  rw [h0, List.nil_append] at h1
  unfold ownCalls
  rw [sel_append]
  exact h2.trans (List.Sublist.append h1 (List.Sublist.refl _))

end

/-! ## At least once -/

/-- The call `c` is made before the listeners of the entry `j` in the phase `cap` have been invoked, by a
    listener of the capture phase further out than `j` or at `j`, or for the bubble phase by any listener of
    the capture phase or by one of an entry up to `j`. -/
def Earlier (path : List PEntry) (cap : Bool) (j : Nat) (c : Call V) : Prop :=
  if cap then c.capture = true ∧ ∃ i, j ≤ i ∧ (nodesOf path)[i]? = some c.at_
  else c.capture = true ∨ ∃ i, i ≤ j ∧ (nodesOf path)[i]? = some c.at_

theorem range_reverse_split {n j : Nat} (h : j < n) : ∃ as bs, (List.range n).reverse = as ++ j :: bs ∧
    ∀ a ∈ as, j ≤ a := by
  refine ⟨(List.range' (j + 1) (n - (j + 1))).reverse, (List.range j).reverse, ?_, ?_⟩
  · rw [range_split h]; simp
  · intro a ha
    have := (List.mem_range'_1.mp (List.mem_reverse.mp ha)).1
    omega

/-- **A managed listener for the type is invoked and calls its handler** (sec-addmanagedlistener step 1)
    when no handler stops propagation: in the capture phase, or in the target and bubble phases when they
    include the entry; only a delegated handler that throws prevents it. `y` is the call of the handler, or
    that of the delegated handler that throws. -/
theorem managed_called (E : Env V) (h : PathOK E.path) (hs : NoStop E) (bubbles : Bool) (s : Slots)
    {j b : Nat} {g : V} {cap : Bool} (hj : (nodesOf E.path)[j]? = some b)
    (hl : Lis.managed E.type cap g ∈ (E.nd b).listeners)
    (hph : cap = true ∨ j ∈ bubbleEntries E.path bubbles) :
    ∃ pre y post, (Pkg12Events01.dispatch E bubbles s).log = pre ++ y :: post ∧
      (∀ c ∈ pre, Earlier E.path cap j c) ∧ (y = ⟨g, b, b, .managed, cap⟩ ∨
        cap = false ∧ y.kind = .delegated ∧ y.at_ = b ∧ (E.fx y.h).throws = true) := by
  obtain ⟨l1, l2, hls⟩ := List.append_of_mem hl
  have hjl : j < E.path.length := by simpa [nodesOf] using lt_of_get hj
  cases cap with
  | true =>
    obtain ⟨as, bs, e, has⟩ := range_reverse_split hjl
    let S0 := as.foldl (invokeNode E true) (St.start s)
    have n0 : NS S0 := foldN_ns E h hs true as _ ⟨rfl, rfl⟩
    let S1 := l1.foldl (invokeI E j b true) S0
    have n1 : NS S1 := foldL_ns E h hs true hj l1 S0 (fun l hl' => by rw [hls]; simp [hl']) n0
    obtain ⟨c0, e0, p0⟩ := foldN_calls E h true as (St.start s)
    obtain ⟨c1, e1, p1⟩ := foldL_calls E h hj true l1 S0
    have eS1 : S1.log = c0 ++ c1 := by
      show (l1.foldl (invokeI E j b true) S0).log = _
      rw [e1]
      show (as.foldl (invokeNode E true) (St.start s)).log ++ c1 = _
      rw [e0]; rfl
    have e2 : invokeI E j b true S1 (.managed E.type true g) = call E S1 ⟨g, b, b, .managed, true⟩ := by
      simp [invokeI, n1.2, invoke]
    obtain ⟨c2, e3, _⟩ := foldL_log E h hj true l2 (invokeI E j b true S1 (.managed E.type true g))
    obtain ⟨c3, e4, _⟩ := foldN_log E h true bs (invokeNode E true S0 j)
    have eA : afterCapture E s = bs.foldl (invokeNode E true) (invokeNode E true S0 j) := by
      unfold afterCapture
      rw [e, List.foldl_append, List.foldl_cons]
    have eN : invokeNode E true S0 j =
        l2.foldl (invokeI E j b true) (invokeI E j b true S1 (.managed E.type true g)) := by
      rw [invokeNode_eq E true n0 hj, hls, List.foldl_append, List.foldl_cons]
    obtain ⟨c4, e5, _⟩ := foldN_log E h false (bubbleEntries E.path bubbles) (afterCapture E s)
    refine ⟨c0 ++ c1, ⟨g, b, b, .managed, true⟩, c2 ++ (c3 ++ c4), ?_, ?_, .inl rfl⟩
    · show ((bubbleEntries E.path bubbles).foldl (invokeNode E false) (afterCapture E s)).log = _
      rw [e5, eA, e4, eN, e3, e2]
      show ((S1.log ++ [_]) ++ c2 ++ c3) ++ c4 = _
      rw [eS1]; simp
    · intro c hc
      unfold Earlier
      rw [ite_eq_left rfl]
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨⟨i, hi, a⟩, b', _⟩ := p0 c hc
        exact ⟨b', i, has i hi, a⟩
      · obtain ⟨a, b', _⟩ := p1 c hc
        exact ⟨b', j, Nat.le_refl _, by rw [a]; exact hj⟩
  | false =>
    have hj' : j ∈ bubbleEntries E.path bubbles := hph.resolve_left (by simp)
    have n0 : NS (before E bubbles s j) := foldN_ns E h hs false _ _ (afterCapture_ns E h hs s)
    have n1 : NS (reached E bubbles s j b l1) :=
      foldL_ns E h hs false hj l1 _ (fun l hl' => by rw [hls]; simp [hl']) n0
    have hi : Invoked E bubbles s j b l1 (.managed E.type false g) l2 := ⟨hj, hj', hls, n0.1, n1.2⟩
    obtain ⟨post, e, _⟩ := dispatch_invoked E h hi
    obtain ⟨c2, e2, _⟩ := foldL_log E h hj false l2
      (invokeI E j b false (reached E bubbles s j b l1) (.managed E.type false g))
    obtain ⟨k, _, _, _, _, e3, _⟩ := invokeI_managed E h hj (reached E bubbles s j b l1) g n1.2
      (fun x => by rw [n1.1] at x; cases x.1)
    rw [e2, e3] at e
    rw [n1.1] at e
    generalize hR : walkCalls E (tgtAt E.path j) b false (seg E.path k j) = R at e
    have hRm : ∀ c ∈ R, c.kind = .delegated ∧ c.capture = false ∧ c.at_ = b ∧ c.node ∈ nodesOf E.path ∧
        E.deleg c.node = some c.h := by
      intro c hc
      rw [← hR] at hc
      obtain ⟨a1, a2, a3, a4, a5⟩ := mem_walkCalls hc
      obtain ⟨i, _, _, hx⟩ := mem_seg.mp a1
      exact ⟨a2, a3, a4, List.mem_of_getElem? hx, a5⟩
    have hns : R.any (stopsB E.fx) = false := by
      rw [List.any_eq_false]
      intro c hc
      have := deleg_fx hs (hRm c hc).2.2.2.1 (hRm c hc).2.2.2.2
      simp [stopsB, this.1, this.2]
    have early : ∀ c ∈ (reached E bubbles s j b l1).log ++ R, Earlier E.path false j c := by
        intro c hc
        unfold Earlier
        rw [ite_eq_right (by simp)]
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨c1, e1, p1⟩ := foldL_calls E h hj false l1 (before E bubbles s j)
          have e1' : (reached E bubbles s j b l1).log = (before E bubbles s j).log ++ c1 := e1
          rw [e1'] at hc
          rcases List.mem_append.mp hc with hc | hc
          · rcases (before_calls E h bubbles s j c hc).1 with a | ⟨i, a, a'⟩
            · exact .inl a
            · exact .inr ⟨i, Nat.le_of_lt a, a'⟩
          · exact .inr ⟨j, Nat.le_refl _, by rw [(p1 c hc).1]; exact hj⟩
        · exact .inr ⟨j, Nat.le_refl _, by rw [(hRm c hc).2.2.1]; exact hj⟩
    cases ht : R.any (throwsB E.fx) with
    | true =>
      obtain ⟨c, hc, hc'⟩ := List.any_eq_true.mp ht
      obtain ⟨r1, r2, hr⟩ := List.append_of_mem hc
      refine ⟨(reached E bubbles s j b l1).log ++ r1, c, r2 ++ (c2 ++ post), ?_, fun x hx => early x ?_,
        .inr ⟨rfl, (hRm c hc).1, (hRm c hc).2.2.1, hc'⟩⟩
      · rw [e, ht, Bool.true_or, ite_eq_left rfl, hr]; simp
      · rw [hr]
        rcases List.mem_append.mp hx with hx | hx <;> simp [hx]
    | false =>
      refine ⟨(reached E bubbles s j b l1).log ++ R, ⟨g, b, b, .managed, false⟩, c2 ++ post, ?_, early,
        .inl rfl⟩
      rw [e]; simp [ht, hns]

/-! ## Exactly once -/

/-- Why the listener of the entry `j` in the phase `cap` did not call its handler: a call made before
    (`Earlier`) stopped propagation; or, in the bubble phase, a delegated handler that a listener of the
    same node ran threw, so that this listener returned (sec-addmanagedlistener step 1.a). -/
def Prevented (fx : V → Eff) (path : List PEntry) (cap : Bool) (j : Nat) (log : List (Call V)) : Prop :=
  (∃ c ∈ log, Stops fx c ∧ Earlier path cap j c) ∨
    (cap = false ∧ ∃ c ∈ log, c.kind = .delegated ∧ (nodesOf path)[j]? = some c.at_ ∧
      (fx c.h).throws = true)

/-- **A managed listener for the type calls its handler, or is prevented** (sec-addmanagedlistener): in the
    capture phase, or in the target and bubble phases when they include its entry. `s` are the slots of the
    Event object, also of one that is dispatched again. -/
theorem managed_or_prevented (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots)
    {j b : Nat} {g : V} {cap : Bool}
    (hj : (nodesOf E.path)[j]? = some b) (hl : Lis.managed E.type cap g ∈ (E.nd b).listeners)
    (hph : cap = true ∨ j ∈ bubbleEntries E.path bubbles) :
    (⟨g, b, b, .managed, cap⟩ : Call V) ∈ (Pkg12Events01.dispatch E bubbles s).log ∨
      Prevented E.fx E.path cap j (Pkg12Events01.dispatch E bubbles s).log := by
  by_cases hin0 : (⟨g, b, b, .managed, cap⟩ : Call V) ∈ (Pkg12Events01.dispatch E bubbles s).log
  · exact .inl hin0
  · refine .inr ?_
    have hqs : NoStop E.quiet := fun _ _ => ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨pre, y, post, e2, hpre, hy⟩ := managed_called E.quiet h hqs bubbles s (cap := cap) hj hl hph
    have hin' : y ∈ (Pkg12Events01.dispatch E bubbles s).log →
        Prevented E.fx E.path cap j (Pkg12Events01.dispatch E bubbles s).log := fun hm => by
      rcases hy with rfl | ⟨a1, a2, a3, a4⟩
      · exact absurd hm hin0
      · exact .inr ⟨a1, y, hm, a2, by rw [a3]; exact hj, a4⟩
    rcases dispatch_cut E h bubbles s with ⟨e1, _⟩ | ⟨a, c, q, q', r1, r2, hc, _⟩
    · exact hin' (by rw [← e1, e2]; simp)
    · have hin : ∀ x ∈ a ++ [c], x ∈ (Pkg12Events01.dispatch E bubbles s).log := by
        intro x hx; rw [r1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)
      by_cases hya : y ∈ a ++ [c]
      · exact hin' (hin y hya)
      · refine .inl ⟨c, hin c (by simp), hc, hpre c ?_⟩
        rw [r2] at e2
        have hc1 : c ≠ y := fun e => hya (by simp [e])
        have ha1 : y ∉ a := fun hx => hya (by simp [hx])
        rcases List.append_eq_append_iff.mp e2 with ⟨m, e3, e4⟩ | ⟨m, e3, e4⟩
        · cases m with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at e4
            exact absurd e4.1 hc1
          | cons y m =>
            simp only [List.cons_append, List.cons.injEq] at e4
            rw [e3, e4.1]; simp
        · cases m with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at e4
            exact absurd e4.1.symm hc1
          | cons y m =>
            simp only [List.cons_append, List.cons.injEq] at e4
            exact absurd (by rw [e3, e4.1]; simp) ha1

/-- Why the delegated handler of `x` was not called by the listener of the entry `m` or before: a call that
    is made before it stopped propagation. It is one of the capture phase, of the delegated handler of a node
    nearer to the target than `x`, or of a native or managed listener of an entry up to `m`
    (event.delegate.stop, event.delegate.native-stop). -/
def PreventedAt (fx : V → Eff) (path : List PEntry) (m : Nat) (log : List (Call V)) (x : Nat) : Prop :=
  ∃ c ∈ log, Stops fx c ∧ (c.capture = true ∨
    (c.kind = .delegated ∧ ∃ i k : Nat, i < k ∧ (nodesOf path)[i]? = some c.node ∧ (nodesOf path)[k]? = some x) ∨
    (c.kind ≠ .delegated ∧ ∃ i, i ≤ m ∧ (nodesOf path)[i]? = some c.at_))

/-- A list that starts with `p` and `c`, and also with `A`, where `A` has an element that is not in `p`:
    `c` is in `A`. -/
theorem mem_of_prefix {α : Type} {p q' A cs : List α} {c y : α} (e : p ++ c :: q' = A ++ cs)
    (hy : y ∈ A) (h1 : y ∉ p) : c ∈ A := by
  rcases List.append_eq_append_iff.mp e with ⟨m, e3, e4⟩ | ⟨m, e3, e4⟩
  · cases m with
    | nil => rw [e3, List.append_nil] at hy; exact absurd hy h1
    | cons z m =>
      simp only [List.cons_append, List.cons.injEq] at e4
      rw [e3, e4.1]; simp
  · exact absurd (by rw [e3]; exact List.mem_append_left _ hy) h1

theorem two_get {a b : Nat} : ∀ {N : List Nat}, [a, b].Sublist N →
    ∃ i k : Nat, i < k ∧ N[i]? = some a ∧ N[k]? = some b
  | [], hs => by cases hs
  | y :: N, hs => by
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs⟩
    · obtain ⟨i, k, h1, h2, h3⟩ := two_get hs
      exact ⟨i + 1, k + 1, by omega, by simpa using h2, by simpa using h3⟩
    · cases hr
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.singleton_sublist.mp hs)
      exact ⟨0, k + 1, by omega, by simp, by simpa using hk⟩

/-- **The delegated handler of a node that a delegation root sees runs, or it is prevented by a call made
    before** (event.attach.delegated, event.spread.delegated): the hypotheses of `covered_called` for the
    root `b` at the entry `j`, for handlers that may stop propagation. -/
theorem covered_or_prevented (E : Env V) (h : PathOK E.path) {i j x b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (hb : isGlobal b = false)
    (hl : ∃ l ∈ (E.nd b).listeners, isBoundary E.type l) (hij : i < j) (hv : cstart E.path j ≤ i)
    (hx : (nodesOf E.path)[i]? = some x) (hr : Runs E x) :
    Called (Pkg12Events01.dispatch E true {}).log x ∨
      PreventedAt E.fx E.path j (Pkg12Events01.dispatch E true {}).log x := by
  by_cases hc : Called (Pkg12Events01.dispatch E true {}).log x
  · exact .inl hc
  refine .inr ?_
  have hs : NoStop E.quiet := fun _ _ => ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  have hjl : j < E.quiet.path.length := by
    show j < E.path.length
    simpa [nodesOf] using lt_of_get hj
  have hi := beforeNode_inv E.quiet h hs {} (fun _ e => by cases e) hj (.inl hb)
  -- the quiet dispatch up to the entry `j` calls the handler of `x`
  let A := (invokeNode E.quiet false (beforeNode E.quiet {} j) j).log
  have hA : Called A x := by
    show Called (invokeNode E.quiet false (beforeNode E.quiet {} j) j).log x
    rw [invokeNode_eq E.quiet false hi.1 hj]
    exact (foldL_done E.quiet h hs hj hb _ _ (fun _ x => x) hi).2 hl i x hv hij hx hr
  obtain ⟨cs, e, _⟩ := foldN_log E.quiet h false
    (List.range' (j + 1) (E.quiet.path.length - (j + 1))) (invokeNode E.quiet false (beforeNode E.quiet {} j) j)
  have hq : (Pkg12Events01.dispatch E.quiet true {}).log = A ++ cs := by
    rw [dispatch_split E.quiet {} hjl, e]
  have hAe : ∀ c ∈ A, c.capture = true ∨ ∃ i, i ≤ j ∧ (nodesOf E.path)[i]? = some c.at_ := by
    obtain ⟨d, e1, p1⟩ := foldN_calls E.quiet h false (List.range j ++ [j]) (afterCapture E.quiet {})
    have e2 : A = (afterCapture E.quiet {}).log ++ d := by
      rw [← e1, List.foldl_append]; rfl
    intro c hc
    rw [e2] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact .inl (afterCapture_calls E.quiet h {} c hc).1
    · obtain ⟨⟨i, hi, a⟩, _⟩ := p1 c hc
      refine .inr ⟨i, ?_, a⟩
      simp only [List.mem_append, List.mem_range, List.mem_singleton] at hi
      omega
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hA
  obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
  have hyk : y.kind = .delegated := by simpa using hy2
  rcases dispatch_cut E h true {} with ⟨e1, _⟩ | ⟨p, c, q, q', e1, e2, h1, _⟩
  · exact absurd (by rw [← e1, hq]; exact hA.append cs) hc
  have hny : ∀ z ∈ p ++ c :: q, y ≠ z := by
    rintro z hz rfl
    refine hc (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨by rw [e1]; exact hz, hy2⟩, hyx⟩)
  have hcA : c ∈ A := mem_of_prefix (e2.symm.trans hq) hy1 (fun h' => hny y (by simp [h']) rfl)
  refine ⟨c, by rw [e1]; simp, h1, ?_⟩
  by_cases hk : c.kind = .delegated
  · refine .inr (.inl ⟨hk, ?_⟩)
    have hsub := path_order E.quiet h true {}
    have hdc : dn (p ++ c :: q') = dn p ++ c.node :: dn q' := by simp [dn, dcalls, hk]
    have hyq : y ∈ q' := by
      have : y ∈ p ++ c :: q' := by rw [← e2, hq]; exact List.mem_append_left _ hy1
      rcases List.mem_append.mp this with h' | h'
      · exact absurd rfl (hny y (by simp [h']))
      · rcases List.mem_cons.mp h' with h' | h'
        · exact absurd h' (hny c (by simp))
        · exact h'
    have hxq : x ∈ dn q' := List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hyq, hy2⟩, hyx⟩
    rw [e2, hdc] at hsub
    exact two_get (((List.singleton_sublist.mpr hxq).cons_cons c.node
      |>.trans (List.sublist_append_right _ _)).trans hsub)
  · rcases hAe c hcA with h' | h'
    · exact .inl h'
    · exact .inr (.inr ⟨hk, h'⟩)

theorem sublist_single {α : Type} {l : List α} {a : α} (h : l.Sublist [a]) : l = [] ∨ l = [a] := by
  cases h with
  | cons _ h => left; simpa using h
  | cons_cons _ h => right; simpa using h

/-- **The handler of a managed listener is called exactly once, in its phase, or prevented**
    (event.attr.capture, event.attach.direct, sec-addmanagedlistener): `p` selects handlers; no delegated
    handler for the type satisfies it (`hp`), and one listener of the path that is for the type and the
    phase of its entry has a handler that does (`hown`). `s` are the slots of the Event object, also of one
    that is dispatched again. -/
theorem managed_outcome (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {p : V → Bool}
    (hp : ∀ x k, E.deleg x = some k → p k = false) {j b : Nat} {g : V} {cap : Bool}
    (hj : (nodesOf E.path)[j]? = some b) (hl : Lis.managed E.type cap g ∈ (E.nd b).listeners)
    (hph : cap = true ∨ j ∈ bubbleEntries E.path bubbles)
    (hown : sel p (ownCalls E bubbles) = [⟨g, b, b, .managed, cap⟩]) :
    sel p (Pkg12Events01.dispatch E bubbles s).log = [⟨g, b, b, .managed, cap⟩] ∨
      (sel p (Pkg12Events01.dispatch E bubbles s).log = [] ∧
        Prevented E.fx E.path cap j (Pkg12Events01.dispatch E bubbles s).log) := by
  have hsub := dispatch_sel E h hp bubbles s
  rw [hown] at hsub
  rcases sublist_single hsub with e | e
  · refine .inr ⟨e, ?_⟩
    have hq : p g = true := by
      have : (⟨g, b, b, .managed, cap⟩ : Call V) ∈ sel p (ownCalls E bubbles) := by rw [hown]; simp
      simpa [sel] using (List.mem_filter.mp this).2
    rcases managed_or_prevented E h bubbles s (cap := cap) hj hl hph with hm | hm
    · have : (⟨g, b, b, .managed, cap⟩ : Call V) ∈ sel p (Pkg12Events01.dispatch E bubbles s).log :=
        List.mem_filter.mpr ⟨hm, hq⟩
      rw [e] at this; cases this
    · exact hm
  · exact .inl e

end SvelteRender.Pkg12Events03
