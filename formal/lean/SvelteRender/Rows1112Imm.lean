/-
  Annex D.6 (SvelteRender), events: `stopPropagation()` and `stopImmediatePropagation()` together on
  every path (chapter 12: sec-event-delegation, sec-dispatchdelegated, sec-addmanagedlistener,
  event.delegate.stop).

  `stop_prefix` (`SvelteRender/BindEventsIntDispatch.lean`) states, for `domDispatch`, that on
  every path the calls up to the first handler that stops propagation are those of the dispatch in
  which no handler stops propagation, and that after it only listeners of its node and phase run.
  `domDispatch` has no `stopImmediatePropagation()`; the extended dispatch `xDispatch`
  (`SvelteRender/BindEventsExtDispatch.lean`) has it, and `xDispatch_refines` relates the two only
  when no handler calls it.

  Here `xDispatch` is related to `domDispatch` of the environment `immEnv X`, in which a handler
  stops propagation when it calls `stopPropagation()` or `stopImmediatePropagation()` (both set the
  stop propagation flag, [DOM](https://dom.spec.whatwg.org/#dom-event-stopimmediatepropagation)):
  the two make the same calls until a listener whose handler called `stopImmediatePropagation()`
  returns; after that `xDispatch` makes no call (`ISim`, `xDispatch_sim`). With `stop_prefix` and
  `imm_last` this gives `imm_stop_prefix`: on every path, with both kinds of stop, the calls up to
  the first handler that stops propagation are those of the dispatch without stops, the calls after
  it are listeners of its node and phase, and there are none when it stopped immediate propagation.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-events.
-/
import SvelteRender.BindEventsIntDispatch

namespace SvelteRender.Rows1112

open SvelteRender.BindEvents SvelteRender.BindEventsExt SvelteRender.BindEventsInt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type}

/-- The environment of `domDispatch` in which a handler stops propagation when it calls
    `stopPropagation()` or `stopImmediatePropagation()` (sec-event-delegation,
    [DOM](https://dom.spec.whatwg.org/#dom-event-stopimmediatepropagation)). -/
def immEnv (X : XEnv V) : DEnv V := { X.E with stops := X.stopsOf }

theorem xcallL_base' (X : XEnv V) (st : XSt V) (c : Call V) :
    (xcallL X st c).base = callH (immEnv X) st.base c := rfl

theorem xcallD_base' (X : XEnv V) (st : XSt V) (c : Call V) :
    (xcallD X st c).base = callH (immEnv X) st.base c := rfl

theorem xwstep_base' (X : XEnv V) (b i : Nat) (st : XSt V) :
    (xwstep X b i st).base = wstep (immEnv X) b i st.base := by
  unfold xwstep wstep
  show _ = (match X.E.path[i]? with
    | some n => match n.deleg X.E.type with
      | some h => if i == 0 || !n.disabled then callH (immEnv X) st.base ⟨h, i, b, .delegated, false⟩
        else st.base
      | none => st.base
    | none => st.base)
  cases X.E.path[i]? with
  | none => rfl
  | some n =>
    simp only
    cases n.deleg X.E.type with
    | none => rfl
    | some h => simp only; split <;> rfl

theorem xwalk_base' (X : XEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : XSt V), (xwalk X b is st).base = walk (immEnv X) b is st.base
  | [], st => rfl
  | i :: is, st => by
    simp only [xwalk, walk, xwstep_base' X b i st]
    split
    · exact xwstep_base' X b i st
    · rw [← xwstep_base' X b i st]; exact xwalk_base' X b is _

theorem xddelGo_base' (X : XEnv V) (b : Nat) (was : Bool) (st : XSt V) (s : Nat) :
    (xddelGo X b was st s).1.base = ddelGo (immEnv X) b was st.base s := by
  unfold xddelGo ddelGo
  split
  · rfl
  · have w := xwalk_base' X b (List.range' s (b - s)) st
    generalize xwalk X b (List.range' s (b - s)) st = x at w ⊢
    rw [(xfinish_base _).1]
    split <;> cases was <;> simp_all

theorem xddel_base' (X : XEnv V) (b : Nat) (st : XSt V) :
    (xddel X b st).1.base = ddel (immEnv X) b st.base := by
  unfold xddel ddel
  split
  · rfl
  · split
    · rename_i h; rw [h]
      exact xddelGo_base' X b _ (xentry st) 0
    · rename_i a h
      rw [h]
      simp only
      rw [show isGlobal (immEnv X) b = isGlobal X.E b from rfl]
      split
      · rfl
      · exact xddelGo_base' X b _ (xentry st) _

/-- One listener of the extended dispatch acts on the calls, the flag and the slots as the same
    listener of `domDispatch (immEnv X)`, when either no handler throws or no node has a
    bubble-phase managed listener of the type (sec-addmanagedlistener step 1.a: a managed listener
    whose DispatchDelegated threw does not call its handler). -/
theorem xinvoke_base' (X : XEnv V) (hS : NoThrow X ∨ NoManagedBubble X) (j : Nat) (cap : Bool)
    (st : XSt V) (n : DNode V) (hn : n ∈ X.E.path) (l : Lis V) (hl : l ∈ n.listeners)
    (hp : NoThrow X → st.pend = []) :
    (xinvoke X j cap st l).base = invoke (immEnv X) j cap st.base l ∧
      (NoThrow X → (xinvoke X j cap st l).pend = []) := by
  have callL : ∀ c, (xcallL X st c).base = callH (immEnv X) st.base c ∧
      (NoThrow X → (xcallL X st c).pend = []) := fun c => ⟨rfl, fun hT => by simp [xcallL, hp hT]⟩
  cases l with
  | native t c h =>
    simp only [xinvoke, invoke]
    show _ = (if t == X.E.type && c == cap then _ else _) ∧ _
    split
    · exact callL _
    · exact ⟨rfl, hp⟩
  | managed t c h =>
    simp only [xinvoke, invoke]
    show _ = (if t == X.E.type && c == cap then _ else _) ∧ _
    split
    · rename_i htc
      cases c with
      | true =>
        simp only [ite_true, managedPre, managedCall, Bool.true_or]
        exact callL _
      | false =>
        simp only [Bool.false_eq_true, ite_false, managedPre, managedCall, Bool.false_or,
          xmanagedBubble]
        have d1 := xddel_base' X j st
        have hthrow : (xddel X j st).2 = false ∧ (NoThrow X → (xddel X j st).1.pend = []) := by
          rcases hS with hT | hM
          · have := xddel_nothrow X hT j st (hp hT)
            exact ⟨this.1, fun _ => this.2⟩
          · exfalso
            have ht : t = X.E.type := by
              simp only [Bool.and_eq_true, beq_iff_eq] at htc; exact htc.1
            subst ht
            exact hM n hn h hl
        simp only [hthrow.1, Bool.false_eq_true, ite_false, ← d1]
        split
        · exact ⟨rfl, fun hT => by simp [xcallL, hthrow.2 hT]⟩
        · exact ⟨rfl, hthrow.2⟩
    · exact ⟨rfl, hp⟩
  | root t =>
    simp only [xinvoke, invoke]
    show _ = (if t == X.E.type && !cap then _ else _) ∧ _
    split
    · exact ⟨xddel_base' X j st, fun hT => (xddel_nothrow X hT j st (hp hT)).2⟩
    · exact ⟨rfl, hp⟩

/-- When a listener sets the stop immediate propagation flag, it has also set the stop propagation
    flag ([DOM](https://dom.spec.whatwg.org/#dom-event-stopimmediatepropagation)). -/
theorem done_of_ext (X : XEnv V) {st st' : XSt V} (h : XExt X st st') (hi : st.imm = false)
    (h1 : st'.imm = true) : Done st' := by
  obtain ⟨N, _, hs, him⟩ := h
  refine ⟨h1, ?_⟩
  rw [him, hi, Bool.false_or] at h1
  obtain ⟨c, hc, hci⟩ := List.any_eq_true.mp h1
  rw [hs]
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨c, hc, stopsOf_of_imm X _ hci⟩

/-- The simulation between the extended dispatch and `domDispatch (immEnv X)`: the two states are
    equal while no listener whose handler called `stopImmediatePropagation()` has returned; after
    that the extended dispatch is done and its calls are a prefix of those of `domDispatch`
    (sec-event-delegation, [DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)). -/
def ISim (X : XEnv V) (x : XSt V) (d : DSt V) : Prop :=
  (x.imm = false ∧ x.base = d ∧ (NoThrow X → x.pend = [])) ∨ (Done x ∧ x.base.log <+: d.log)

theorem foldl_invoke_prefix (E : DEnv V) (j : Nat) (cap : Bool) (ls : List (Lis V)) (d : DSt V) :
    d.log <+: (ls.foldl (invoke E j cap) d).log := by
  obtain ⟨N, hN⟩ := foldl_log (fun s l => invoke E j cap s l)
    (fun s l => ext_log (invoke_ext E j cap s l)) ls d
  exact ⟨N, hN.symm⟩

theorem xlisteners_sim (X : XEnv V) (hS : NoThrow X ∨ NoManagedBubble X) (j : Nat) (cap : Bool)
    (n : DNode V) (hn : n ∈ X.E.path) :
    ∀ (ls : List (Lis V)), (∀ l ∈ ls, l ∈ n.listeners) → ∀ (st : XSt V), st.imm = false →
      (NoThrow X → st.pend = []) →
      ISim X (xlisteners X j cap ls st) (ls.foldl (invoke (immEnv X) j cap) st.base)
  | [], _, st, hi, hp => .inl ⟨hi, rfl, hp⟩
  | l :: ls, hls, st, hi, hp => by
    simp only [xlisteners, hi, Bool.false_eq_true, ite_false, List.foldl_cons]
    obtain ⟨a, b⟩ := xinvoke_base' X hS j cap st n hn l (hls l (List.mem_cons_self ..)) hp
    cases h1 : (xinvoke X j cap st l).imm with
    | false =>
      rw [← a]
      exact xlisteners_sim X hS j cap n hn ls (fun l hl => hls l (List.mem_cons_of_mem _ hl)) _ h1 b
    | true =>
      have hdone := done_of_ext X (xinvoke_ext X j cap st l) hi h1
      have hx : xlisteners X j cap ls (xinvoke X j cap st l) = xinvoke X j cap st l :=
        xlisteners_done X j cap ls _ hdone
      rw [hx]
      refine .inr ⟨hdone, ?_⟩
      rw [a]
      exact foldl_invoke_prefix _ j cap ls _

theorem xinvokeNode_sim (X : XEnv V) (hS : NoThrow X ∨ NoManagedBubble X) (cap : Bool) (j : Nat)
    (x : XSt V) (d : DSt V) (h : ISim X x d) :
    ISim X (xinvokeNode X cap x j) (invokeNode (immEnv X) cap d j) := by
  rcases h with ⟨hi, hb, hp⟩ | ⟨hd, hpre⟩
  · subst hb
    unfold xinvokeNode invokeNode
    cases hs : x.base.stop
    · simp only [Bool.false_eq_true, ite_false]
      show ISim X _ (match X.E.path[j]? with
        | some n => n.listeners.foldl (invoke (immEnv X) j cap) x.base
        | none => x.base)
      cases hn : X.E.path[j]? with
      | none => exact .inl ⟨hi, rfl, hp⟩
      | some n =>
        exact xlisteners_sim X hS j cap n (List.mem_of_getElem? hn) n.listeners (fun _ h => h) x hi hp
    · simp only [ite_true]; exact .inl ⟨hi, rfl, hp⟩
  · have hx : xinvokeNode X cap x j = x := by simp [xinvokeNode, hd.2]
    rw [hx]
    refine .inr ⟨hd, hpre.trans ?_⟩
    obtain ⟨N, hN⟩ := ext_log (invokeNode_ext (immEnv X) cap d j)
    exact ⟨N, hN.symm⟩

theorem xfold_sim (X : XEnv V) (hS : NoThrow X ∨ NoManagedBubble X) (cap : Bool) :
    ∀ (js : List Nat) (x : XSt V) (d : DSt V), ISim X x d →
      ISim X (js.foldl (xinvokeNode X cap) x) (js.foldl (invokeNode (immEnv X) cap) d)
  | [], _, _, h => h
  | j :: js, x, d, h => by
    simp only [List.foldl_cons]
    exact xfold_sim X hS cap js _ _ (xinvokeNode_sim X hS cap j x d h)

/-- **The extended dispatch follows `domDispatch (immEnv X)`** (sec-event-delegation,
    sec-dispatchdelegated, sec-addmanagedlistener): when either no handler throws or no node has a
    bubble-phase managed listener of the type, the extended dispatch makes the calls of
    `domDispatch` in which `stopImmediatePropagation()` counts as `stopPropagation()`, until a
    listener whose handler called `stopImmediatePropagation()` returns, and none after it. -/
theorem xDispatch_sim (X : XEnv V) (hS : NoThrow X ∨ NoManagedBubble X) (bubbles : Bool) :
    ISim X (xDispatch X bubbles) (domDispatch (immEnv X) bubbles) :=
  xfold_sim X hS false (bubbleNodes X.E bubbles) _ _
    (xfold_sim X hS true (List.range X.E.path.length).reverse XSt.init DSt.init
      (.inl ⟨rfl, rfl, fun _ => rfl⟩))

/-- The stop immediate propagation flag is set only by a call whose handler called
    `stopImmediatePropagation()`. -/
theorem xDispatch_imm (X : XEnv V) (bubbles : Bool) (h : (xDispatch X bubbles).imm = true) :
    ∃ e ∈ (xDispatch X bubbles).base.log, X.imm e.h = true := by
  have he : XExt X XSt.init (xDispatch X bubbles) :=
    (xfold_ext X true _ XSt.init).trans (xfold_ext X false _ _)
  obtain ⟨N, hl, _, hi⟩ := he
  rw [hi] at h
  simp only [XSt.init, Bool.false_or] at h
  obtain ⟨e, he, hei⟩ := List.any_eq_true.mp h
  refine ⟨e, ?_, hei⟩
  rw [hl]; simpa [XSt.init, DSt.init] using he

/-- **`stopPropagation()` and `stopImmediatePropagation()` on every path** (sec-event-delegation,
    event.delegate.stop, [DOM](https://dom.spec.whatwg.org/#dom-event-stopimmediatepropagation)):
    when either no handler throws or no node has a bubble-phase managed listener of the type, the
    calls of the extended dispatch are those of the same dispatch without any stop, or there is a
    first call `c` of a handler that calls `stopPropagation()` or `stopImmediatePropagation()`: the
    calls before it are those of the dispatch without stops, the calls after it are listeners of
    its node and phase, and there are none after it when it called `stopImmediatePropagation()`. -/
theorem imm_stop_prefix (X : XEnv V) (hS : NoThrow X ∨ NoManagedBubble X) (bubbles : Bool) :
    ((xDispatch X bubbles).base.log = (domDispatch (noStop X.E) bubbles).log ∧
        ∀ d ∈ (xDispatch X bubbles).base.log, X.stopsOf d.h = false) ∨
    ∃ A c B B', (xDispatch X bubbles).base.log = A ++ c :: B ∧
      (domDispatch (noStop X.E) bubbles).log = A ++ c :: B' ∧ X.stopsOf c.h = true ∧
      (∀ d ∈ A, X.stopsOf d.h = false) ∧ (X.imm c.h = true → B = []) ∧
      ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture := by
  have hn : domDispatch (noStop (immEnv X)) bubbles = domDispatch (noStop X.E) bubbles := rfl
  have key : (xDispatch X bubbles).base.log = (domDispatch (immEnv X) bubbles).log ∨
      ((xDispatch X bubbles).base.log <+: (domDispatch (immEnv X) bubbles).log ∧
        ∃ e ∈ (xDispatch X bubbles).base.log, X.imm e.h = true) := by
    rcases xDispatch_sim X hS bubbles with ⟨_, hb, _⟩ | ⟨hd, hp⟩
    · left; rw [hb]
    · right; exact ⟨hp, xDispatch_imm X bubbles hd.1⟩
  have hlast : ∀ A B (c : Call V), (xDispatch X bubbles).base.log = A ++ c :: B →
      (∀ d ∈ A, X.stopsOf d.h = false) → X.imm c.h = true → B = [] :=
    fun A B c h hA hc => imm_last X bubbles A B c h hc hA
  generalize (xDispatch X bubbles).base.log = xl at key hlast ⊢
  rcases stop_prefix (immEnv X) bubbles with ⟨he, hns⟩ | ⟨A, c, Bd, B', ha, hb, hc, hA, hB⟩
  · rw [hn] at he
    rcases key with h | ⟨hp, e, he', hie⟩
    · left; rw [h, ← he]; exact ⟨rfl, hns⟩
    · exfalso
      have h1 : X.stopsOf e.h = false := hns e (hp.subset he')
      rw [stopsOf_of_imm X _ hie] at h1
      exact Bool.noConfusion h1
  · rw [hn] at hb
    have hA' : ∀ d ∈ A, X.stopsOf d.h = false := hA
    right
    rcases key with h | ⟨hp, e, he', hie⟩
    · exact ⟨A, c, Bd, B', h.trans ha, hb, hc, hA', fun hic => hlast A Bd c (h.trans ha) hA' hic, hB⟩
    · rw [ha] at hp
      have hpre : A ++ [c] <+: A ++ c :: Bd := ⟨Bd, by simp⟩
      rcases List.prefix_or_prefix_of_prefix hp hpre with h1 | h1
      · rcases List.prefix_concat_iff.mp h1 with h2 | h2
        · exact ⟨A, c, [], B', by simp [h2], hb, hc, hA', fun _ => rfl, by simp⟩
        · exfalso
          have h3 := hA' e (h2.subset he')
          rw [stopsOf_of_imm X _ hie] at h3
          exact Bool.noConfusion h3
      · obtain ⟨B, hB'⟩ := h1
        have hxl : xl = A ++ c :: B := by rw [← hB']; simp
        have hBB : B <+: Bd := by
          rw [hxl] at hp
          have := (List.prefix_append_right_inj A).mp hp
          exact List.prefix_cons_inj c |>.mp this
        exact ⟨A, c, B, B', hxl, hb, hc, hA', fun hic => hlast A B c hxl hA' hic,
          fun d hd => hB d (hBB.subset hd)⟩

end SvelteRender.Rows1112
