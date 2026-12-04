/-
  Annex D.6 (SvelteRender), events: the whole log of a dispatch on every path with
  `stopPropagation()`, `stopImmediatePropagation()` and handlers that throw (chapter 12:
  sec-event-delegation, sec-dispatchdelegated, sec-addmanagedlistener; requirements
  event.delegate.managed-boundary, event.delegate.errors, event.delegate.stop,
  event.delegate.stop-managed).

  `full_log_imm` (`SvelteRender/Rows1112AllLog.lean`) relates the extended dispatch `xDispatch`
  (`SvelteRender/BindEventsExtDispatch.lean`) to the log that the requirements call for (`rlog`)
  only when no handler throws or no node has a bubble-phase managed listener of the type: a
  delegated handler that throws while a managed listener runs DispatchDelegated makes that
  listener skip its handler (step 1.a of AddManagedListener propagates the exception), which
  `rlog` does not have. Here that hypothesis is removed:

  * `rlogT E T` is the log that the requirements call for when the handlers for which `T` holds
    throw: `rlog`, except that the handler of a bubble-phase managed listener is not called when
    one of the delegated handlers that run first on its behalf throws (the last sentence of
    event.delegate.managed-boundary); the other calls are unchanged (event.delegate.errors: the
    delegated handlers further out still run);
  * `xsim_nostop`: the extended dispatch and the same dispatch in which no handler stops
    propagation (`noStopX`) make the same calls up to and including the first call of a handler
    that stops propagation (`stopPropagation()` or `stopImmediatePropagation()`), and are equal
    when none does; this holds for every path and every handler, throwing or not;
  * `after_stop_local`: on every path, every call of the extended dispatch after the first call
    `c` that stops propagation is made by a listener of the node of `c` in the phase of `c`;
  * `nostop_log_thr`: when no handler stops propagation, on every path on which step 7.b of
    DispatchDelegated leaves out no delegated handler (`NoGlobalSkip`), the calls of the extended
    dispatch, throwing handlers included, are exactly `rlogT`;
  * `full_log_thr`: the three together, with `imm_last`: on such a path, with any handlers (that
    stop, stop immediately, or throw), the calls are `rlogT` and none stops, or the calls up to
    and including the first call `c` that stops are those of `rlogT`, every later call is made by
    a listener of the node of `c` in its phase, and there is none when `c` stopped immediate
    propagation. It needs no hypothesis on throwing handlers or on managed listeners.
  * `rlogT_noThrow`, `rlogT_noManaged`: `rlogT` is `rlog` when no handler throws or no node has a
    bubble-phase managed listener of the type, so `full_log_thr` contains `full_log_imm`.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-thr.
-/
import SvelteRender.Rows1112AllLog

namespace SvelteRender.Rows1112Thr

open SvelteRender.BindEvents SvelteRender.BindEventsExt SvelteRender.BindEventsInt
open SvelteRender.Rows1112 SvelteRender.Rows1112All

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type}

/-! ## The dispatch in which no handler stops propagation -/

/-- The extended dispatch environment in which no handler stops propagation or stops immediate
    propagation; the handlers throw as in `X` (sec-event-delegation). -/
def noStopX (X : XEnv V) : XEnv V := ⟨noStop X.E, fun _ => false, X.throws⟩

theorem noStopX_stopsOf (X : XEnv V) (h : V) : (noStopX X).stopsOf h = false := rfl

/-- No call so far stops propagation, and neither flag is set. -/
def NS (X : XEnv V) (s : XSt V) : Prop :=
  s.base.stop = false ∧ s.imm = false ∧ ∀ d ∈ s.base.log, X.stopsOf d.h = false

/-- The two runs made the same calls up to and including a first call that stops propagation. -/
def XS2 (X : XEnv V) (a b : XSt V) : Prop :=
  ∃ A c B B', a.base.log = A ++ c :: B ∧ b.base.log = A ++ c :: B' ∧ X.stopsOf c.h = true ∧
    ∀ d ∈ A, X.stopsOf d.h = false

/-- The relation between a run with `X` (`a`) and the same run with `noStopX X` (`b`): equal states
    in which no call stopped propagation, or the same calls up to a first one that stops. -/
def XS (X : XEnv V) (a b : XSt V) : Prop := (a = b ∧ NS X a) ∨ XS2 X a b

/-- The same for the operations that also return whether DispatchDelegated threw. -/
def XSP (X : XEnv V) (p q : XSt V × Bool) : Prop := (p = q ∧ NS X p.1) ∨ XS2 X p.1 q.1

theorem xext_log {X : XEnv V} {s t : XSt V} (h : XExt X s t) : ∃ N, t.base.log = s.base.log ++ N :=
  let ⟨N, hN, _⟩ := h; ⟨N, hN⟩

theorem XS2.ext {X : XEnv V} {a b a' b' : XSt V} (h : XS2 X a b) (ha : ∃ N, a'.base.log = a.base.log ++ N)
    (hb : ∃ N, b'.base.log = b.base.log ++ N) : XS2 X a' b' := by
  obtain ⟨A, c, B, B', h1, h2, h3, h4⟩ := h
  obtain ⟨N, hN⟩ := ha
  obtain ⟨M, hM⟩ := hb
  exact ⟨A, c, B ++ N, B' ++ M, by rw [hN, h1]; simp, by rw [hM, h2]; simp, h3, h4⟩

theorem XS.refl (X : XEnv V) {s : XSt V} (h : NS X s) : XS X s s := .inl ⟨rfl, h⟩

theorem XSP.refl (X : XEnv V) {p : XSt V × Bool} (h : NS X p.1) : XSP X p p := .inl ⟨rfl, h⟩

/-- A run that continues after `XS` keeps it, when the continuations of an equal state keep it
    and every continuation only appends calls. -/
theorem XS.seq {X : XEnv V} {a b : XSt V} (h : XS X a b) (F G : XSt V → XSt V)
    (hF : ∀ t, NS X t → XS X (F t) (G t)) (eF : ∀ t, XExt X t (F t))
    (eG : ∀ t, XExt (noStopX X) t (G t)) : XS X (F a) (G b) := by
  rcases h with ⟨rfl, hn⟩ | h2
  · exact hF a hn
  · exact .inr (h2.ext (xext_log (eF a)) (xext_log (eG b)))

theorem XS.foldl {α : Type} {X : XEnv V} (F G : XSt V → α → XSt V)
    (hF : ∀ t x, NS X t → XS X (F t x) (G t x)) (eF : ∀ t x, XExt X t (F t x))
    (eG : ∀ t x, XExt (noStopX X) t (G t x)) :
    ∀ (xs : List α) (a b : XSt V), XS X a b → XS X (xs.foldl F a) (xs.foldl G b)
  | [], _, _, h => h
  | x :: xs, a, b, h => by
    simp only [List.foldl_cons]
    exact XS.foldl F G hF eF eG xs _ _ (XS.seq h (F · x) (G · x) (fun t ht => hF t x ht)
      (fun t => eF t x) (fun t => eG t x))

/-! ### The operations, with and without stops -/

theorem imm_false_of (X : XEnv V) (h : V) (hs : X.stopsOf h = false) : X.imm h = false := by
  cases hi : X.imm h
  · rfl
  · rw [stopsOf_of_imm X h hi] at hs; cases hs

theorem xcallL_xs (X : XEnv V) (s : XSt V) (c : Call V) (hn : NS X s) :
    XS X (xcallL X s c) (xcallL (noStopX X) s c) := by
  obtain ⟨h1, h2, h3⟩ := hn
  cases hc : X.stopsOf c.h
  · have hi := imm_false_of X c.h hc
    left
    refine ⟨?_, ?_⟩
    · simp only [xcallL, hc, hi, noStopX_stopsOf]
      rfl
    · refine ⟨by simp [xcallL, hc, h1], by simp [xcallL, hi, h2], ?_⟩
      intro d hd
      simp only [xcallL, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact h3 d hd
      · exact hc
  · right
    exact ⟨s.base.log, c, [], [], rfl, rfl, hc, h3⟩

theorem xcallD_xs (X : XEnv V) (s : XSt V) (c : Call V) (hn : NS X s) :
    XS X (xcallD X s c) (xcallD (noStopX X) s c) := by
  obtain ⟨h1, h2, h3⟩ := hn
  cases hc : X.stopsOf c.h
  · have hi := imm_false_of X c.h hc
    left
    refine ⟨?_, ?_⟩
    · simp only [xcallD, hc, hi, noStopX_stopsOf]
      rfl
    · refine ⟨by simp [xcallD, hc, h1], by simp [xcallD, hi, h2], ?_⟩
      intro d hd
      simp only [xcallD, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact h3 d hd
      · exact hc
  · right
    exact ⟨s.base.log, c, [], [], rfl, rfl, hc, h3⟩

theorem xwstep_xs (X : XEnv V) (b i : Nat) (s : XSt V) (hn : NS X s) :
    XS X (xwstep X b i s) (xwstep (noStopX X) b i s) := by
  show XS X (match X.E.path[i]? with
    | some n => match n.deleg X.E.type with
      | some h => if i == 0 || !n.disabled then xcallD X s ⟨h, i, b, .delegated, false⟩ else s
      | none => s
    | none => s) (match X.E.path[i]? with
    | some n => match n.deleg X.E.type with
      | some h => if i == 0 || !n.disabled then xcallD (noStopX X) s ⟨h, i, b, .delegated, false⟩ else s
      | none => s
    | none => s)
  split
  · split
    · split
      · exact xcallD_xs X s _ hn
      · exact XS.refl X hn
    · exact XS.refl X hn
  · exact XS.refl X hn

theorem xwalk_xs (X : XEnv V) (b : Nat) :
    ∀ (is : List Nat) (s : XSt V), NS X s → XS X (xwalk X b is s) (xwalk (noStopX X) b is s)
  | [], s, hn => XS.refl X hn
  | i :: is, s, hn => by
    rcases xwstep_xs X b i s hn with ⟨he, hn'⟩ | h2
    · have hst : (xwstep X b i s).base.stop = false := hn'.1
      have hst' : (xwstep (noStopX X) b i s).base.stop = false := by rw [← he]; exact hst
      simp only [xwalk, hst, hst', Bool.false_eq_true, ite_false]
      rw [← he]
      exact xwalk_xs X b is _ hn'
    · refine .inr (h2.ext ?_ ?_)
      · simp only [xwalk]; split
        · exact ⟨[], by simp⟩
        · exact xext_log (xwalk_ext X b is _)
      · simp only [xwalk]; split
        · exact ⟨[], by simp⟩
        · exact xext_log (xwalk_ext (noStopX X) b is _)

theorem xfinish_ns (X : XEnv V) (s : XSt V) (hn : NS X s) : NS X (xfinish s).1 := by
  obtain ⟨h1, h2⟩ := xfinish_base s
  obtain ⟨a, b, c⟩ := hn
  exact ⟨by rw [h1]; exact a, by rw [h2]; exact b, by rw [h1]; exact c⟩

theorem xfinish_log (s : XSt V) : (xfinish s).1.base.log = s.base.log := by
  rw [(xfinish_base s).1]

theorem xddelGo_xs (X : XEnv V) (b : Nat) (was : Bool) (s : XSt V) (st : Nat) (hn : NS X s) :
    XSP X (xddelGo X b was s st) (xddelGo (noStopX X) b was s st) := by
  unfold xddelGo
  split
  · exact XSP.refl X hn
  · rcases xwalk_xs X b (List.range' st (b - st)) s hn with ⟨he, hn'⟩ | h2
    · rw [← he]
      generalize xwalk X b (List.range' st (b - st)) s = w at hn' ⊢
      have hs : w.base.stop = false := hn'.1
      simp only [hs, Bool.and_false, Bool.false_eq_true, ite_false]
      refine XSP.refl X (xfinish_ns X _ ?_)
      exact ⟨rfl, hn'.2.1, hn'.2.2⟩
    · right
      refine h2.ext ?_ ?_
      · refine ⟨[], ?_⟩
        rw [xfinish_log]; split <;> simp
      · refine ⟨[], ?_⟩
        rw [xfinish_log]; split <;> simp

theorem xddel_xs (X : XEnv V) (b : Nat) (s : XSt V) (hn : NS X s) :
    XSP X (xddel X b s) (xddel (noStopX X) b s) := by
  have hs : s.base.stop = false := hn.1
  have hne : NS X (xentry s) := by
    refine ⟨by simp [xentry, ddelEntry_stop, hs], hn.2.1, ?_⟩
    simp only [xentry, ddelEntry_log]; exact hn.2.2
  show XSP X (if s.base.stop && s.base.stoppedAt == some b then (s, false) else
    match s.base.handledAt with
    | none => xddelGo X b s.base.stop (xentry s) 0
    | some a => if isGlobal X.E b then ({ xentry s with base := { (xentry s).base with handledAt := some b } }, false)
      else xddelGo X b s.base.stop (xentry s) (if a ≤ b then a else 0))
    (if s.base.stop && s.base.stoppedAt == some b then (s, false) else
    match s.base.handledAt with
    | none => xddelGo (noStopX X) b s.base.stop (xentry s) 0
    | some a => if isGlobal X.E b then ({ xentry s with base := { (xentry s).base with handledAt := some b } }, false)
      else xddelGo (noStopX X) b s.base.stop (xentry s) (if a ≤ b then a else 0))
  simp only [hs, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · exact xddelGo_xs X b false _ 0 hne
  · split
    · exact XSP.refl X ⟨hne.1, hne.2.1, hne.2.2⟩
    · exact xddelGo_xs X b false _ _ hne

theorem xmanagedBubble_xs (X : XEnv V) (j : Nat) (h : V) (s : XSt V) (hn : NS X s) :
    XS X (xmanagedBubble X j h s) (xmanagedBubble (noStopX X) j h s) := by
  unfold xmanagedBubble
  rcases xddel_xs X j s hn with ⟨he, hn'⟩ | h2
  · rw [← he]
    generalize xddel X j s = r at hn' ⊢
    simp only
    split
    · exact XS.refl X hn'
    · split
      · exact xcallL_xs X r.1 _ hn'
      · exact XS.refl X hn'
  · refine .inr (h2.ext ?_ ?_)
    · simp only; split
      · exact ⟨[], by simp⟩
      · split
        · exact xext_log (xcallL_ext X _ _)
        · exact ⟨[], by simp⟩
    · simp only; split
      · exact ⟨[], by simp⟩
      · split
        · exact xext_log (xcallL_ext (noStopX X) _ _)
        · exact ⟨[], by simp⟩

theorem xinvoke_xs (X : XEnv V) (j : Nat) (cap : Bool) (s : XSt V) (l : Lis V) (hn : NS X s) :
    XS X (xinvoke X j cap s l) (xinvoke (noStopX X) j cap s l) := by
  cases l with
  | native t c h =>
    show XS X (if t == X.E.type && c == cap then xcallL X s ⟨h, j, j, .native, c⟩ else s)
      (if t == X.E.type && c == cap then xcallL (noStopX X) s ⟨h, j, j, .native, c⟩ else s)
    split
    · exact xcallL_xs X s _ hn
    · exact XS.refl X hn
  | managed t c h =>
    show XS X (if t == X.E.type && c == cap then
        (if c then xcallL X s ⟨h, j, j, .managed, true⟩ else xmanagedBubble X j h s) else s)
      (if t == X.E.type && c == cap then
        (if c then xcallL (noStopX X) s ⟨h, j, j, .managed, true⟩ else xmanagedBubble (noStopX X) j h s)
        else s)
    split
    · split
      · exact xcallL_xs X s _ hn
      · exact xmanagedBubble_xs X j h s hn
    · exact XS.refl X hn
  | root t =>
    show XS X (if t == X.E.type && !cap then (xddel X j s).1 else s)
      (if t == X.E.type && !cap then (xddel (noStopX X) j s).1 else s)
    split
    · rcases xddel_xs X j s hn with ⟨he, hn'⟩ | h2
      · rw [he]; exact XS.refl X (he ▸ hn')
      · exact .inr h2
    · exact XS.refl X hn

theorem xlisteners_xs (X : XEnv V) (j : Nat) (cap : Bool) :
    ∀ (ls : List (Lis V)) (s : XSt V), NS X s →
      XS X (xlisteners X j cap ls s) (xlisteners (noStopX X) j cap ls s)
  | [], s, hn => XS.refl X hn
  | l :: ls, s, hn => by
    have hi : s.imm = false := hn.2.1
    simp only [xlisteners, hi, Bool.false_eq_true, ite_false]
    exact XS.seq (xinvoke_xs X j cap s l hn) (xlisteners X j cap ls) (xlisteners (noStopX X) j cap ls)
      (fun t ht => xlisteners_xs X j cap ls t ht) (fun t => xlisteners_ext X j cap ls t)
      (fun t => xlisteners_ext (noStopX X) j cap ls t)

theorem xinvokeNode_xs (X : XEnv V) (cap : Bool) (s : XSt V) (j : Nat) (hn : NS X s) :
    XS X (xinvokeNode X cap s j) (xinvokeNode (noStopX X) cap s j) := by
  have hs : s.base.stop = false := hn.1
  show XS X (if s.base.stop then s else match X.E.path[j]? with
      | some n => xlisteners X j cap n.listeners s
      | none => s)
    (if s.base.stop then s else match X.E.path[j]? with
      | some n => xlisteners (noStopX X) j cap n.listeners s
      | none => s)
  simp only [hs, Bool.false_eq_true, ite_false]
  split
  · exact xlisteners_xs X j cap _ s hn
  · exact XS.refl X hn

theorem ns_init (X : XEnv V) : NS X (XSt.init : XSt V) := ⟨rfl, rfl, by simp [XSt.init, DSt.init]⟩

/-- **The dispatch with stops follows the dispatch without stops up to the first stop**
    (sec-event-delegation, sec-dispatchdelegated, sec-addmanagedlistener): on every path, with
    any handlers (throwing or not), the extended dispatch and the same dispatch in which no handler
    stops propagation are equal while no handler has stopped propagation, and make the same calls
    up to and including the first call that stops. -/
theorem xDispatch_xs (X : XEnv V) (bubbles : Bool) :
    XS X (xDispatch X bubbles) (xDispatch (noStopX X) bubbles) := by
  unfold xDispatch
  refine XS.foldl (fun s j => xinvokeNode X false s j) (fun s j => xinvokeNode (noStopX X) false s j)
    (fun t j ht => xinvokeNode_xs X false t j ht) (fun t j => xinvokeNode_ext X false t j)
    (fun t j => xinvokeNode_ext (noStopX X) false t j) _ _ _ ?_
  exact XS.foldl (fun s j => xinvokeNode X true s j) (fun s j => xinvokeNode (noStopX X) true s j)
    (fun t j ht => xinvokeNode_xs X true t j ht) (fun t j => xinvokeNode_ext X true t j)
    (fun t j => xinvokeNode_ext (noStopX X) true t j) _ _ _ (XS.refl X (ns_init X))

/-- **The calls up to the first stop** (event.delegate.stop): the calls of the extended dispatch
    are those of the dispatch without stops and none of them stops, or both make the same calls up
    to and including a first call that stops propagation. -/
theorem xsim_nostop (X : XEnv V) (bubbles : Bool) :
    ((xDispatch X bubbles).base.log = (xDispatch (noStopX X) bubbles).base.log ∧
        ∀ d ∈ (xDispatch X bubbles).base.log, X.stopsOf d.h = false) ∨
    ∃ A c B B', (xDispatch X bubbles).base.log = A ++ c :: B ∧
      (xDispatch (noStopX X) bubbles).base.log = A ++ c :: B' ∧ X.stopsOf c.h = true ∧
      ∀ d ∈ A, X.stopsOf d.h = false := by
  rcases xDispatch_xs X bubbles with ⟨he, hn⟩ | h2
  · left; rw [← he]; exact ⟨rfl, hn.2.2⟩
  · right; exact h2


/-! ## After the first stop, only the listeners of its node and phase -/

/-- `t` extends the calls of `s` with calls made at the node `j` in the phase `cap`. -/
def XAt (j : Nat) (cap : Bool) (s t : XSt V) : Prop :=
  ∃ N, t.base.log = s.base.log ++ N ∧ ∀ d ∈ N, d.at_ = j ∧ d.capture = cap

theorem XAt.refl' {j : Nat} {cap : Bool} {s t : XSt V} (h : t.base.log = s.base.log) : XAt j cap s t :=
  ⟨[], by simp [h], by simp⟩

theorem XAt.trans {j : Nat} {cap : Bool} {a b c : XSt V} (h1 : XAt j cap a b) (h2 : XAt j cap b c) :
    XAt j cap a c := by
  obtain ⟨n1, e1, p1⟩ := h1
  obtain ⟨n2, e2, p2⟩ := h2
  refine ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], ?_⟩
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact p1 d hd
  · exact p2 d hd

theorem xcallL_at (X : XEnv V) (s : XSt V) (c : Call V) : XAt c.at_ c.capture s (xcallL X s c) :=
  ⟨[c], rfl, by simp⟩

theorem xcallD_at (X : XEnv V) (s : XSt V) (c : Call V) : XAt c.at_ c.capture s (xcallD X s c) :=
  ⟨[c], rfl, by simp⟩

theorem xwstep_at (X : XEnv V) (b i : Nat) (s : XSt V) : XAt b false s (xwstep X b i s) := by
  unfold xwstep
  split
  · split
    · split
      · exact xcallD_at X s ⟨_, i, b, .delegated, false⟩
      · exact XAt.refl' rfl
    · exact XAt.refl' rfl
  · exact XAt.refl' rfl

theorem xwalk_at (X : XEnv V) (b : Nat) :
    ∀ (is : List Nat) (s : XSt V), XAt b false s (xwalk X b is s)
  | [], s => XAt.refl' rfl
  | i :: is, s => by
    simp only [xwalk]
    split
    · exact xwstep_at X b i s
    · exact (xwstep_at X b i s).trans (xwalk_at X b is _)

theorem xddelGo_at (X : XEnv V) (b : Nat) (was : Bool) (s : XSt V) (st : Nat) :
    XAt b false s (xddelGo X b was s st).1 := by
  unfold xddelGo
  split
  · exact XAt.refl' rfl
  · refine (xwalk_at X b (List.range' st (b - st)) s).trans (XAt.refl' ?_)
    rw [xfinish_log]; split <;> rfl

theorem xddel_at (X : XEnv V) (b : Nat) (s : XSt V) : XAt b false s (xddel X b s).1 := by
  have he : XAt b false s (xentry s) := XAt.refl' (ddelEntry_log s.base)
  unfold xddel
  split
  · exact XAt.refl' rfl
  · split
    · exact he.trans (xddelGo_at X b _ _ 0)
    · split
      · exact he.trans (XAt.refl' rfl)
      · exact he.trans (xddelGo_at X b _ _ _)

theorem xinvoke_at (X : XEnv V) (j : Nat) (cap : Bool) (s : XSt V) (l : Lis V) :
    XAt j cap s (xinvoke X j cap s l) := by
  cases l with
  | native t c h =>
    simp only [xinvoke]
    split
    · rename_i hc
      have : c = cap := by simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
      subst this
      exact xcallL_at X s ⟨h, j, j, .native, c⟩
    · exact XAt.refl' rfl
  | managed t c h =>
    simp only [xinvoke]
    split
    · rename_i hc
      have : c = cap := by simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
      subst this
      split
      · rename_i hct
        subst hct
        exact xcallL_at X s ⟨h, j, j, .managed, true⟩
      · rename_i hcf
        have : c = false := by simpa using hcf
        subst this
        simp only [xmanagedBubble]
        split
        · exact xddel_at X j s
        · split
          · exact (xddel_at X j s).trans (xcallL_at X _ ⟨h, j, j, .managed, false⟩)
          · exact xddel_at X j s
    · exact XAt.refl' rfl
  | root t =>
    simp only [xinvoke]
    split
    · rename_i hc
      have : cap = false := by simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc; exact hc.2
      subst this
      exact xddel_at X j s
    · exact XAt.refl' rfl

theorem xlisteners_at (X : XEnv V) (j : Nat) (cap : Bool) :
    ∀ (ls : List (Lis V)) (s : XSt V), XAt j cap s (xlisteners X j cap ls s)
  | [], s => XAt.refl' rfl
  | l :: ls, s => by
    simp only [xlisteners]
    split
    · exact XAt.refl' rfl
    · exact (xinvoke_at X j cap s l).trans (xlisteners_at X j cap ls _)

theorem xinvokeNode_at (X : XEnv V) (cap : Bool) (s : XSt V) (j : Nat) :
    XAt j cap s (xinvokeNode X cap s j) := by
  unfold xinvokeNode
  split
  · exact XAt.refl' rfl
  · split
    · exact xlisteners_at X j cap _ s
    · exact XAt.refl' rfl

/-- One phase step of the extended dispatch: the listeners of a node in a phase. -/
def pstep (X : XEnv V) (s : XSt V) (p : Nat × Bool) : XSt V := xinvokeNode X p.2 s p.1

/-- The phases of a dispatch (sec-event-delegation): the capture phase from the outermost node to
    the target, then the target and bubble phases. -/
def xphases (X : XEnv V) (bubbles : Bool) : List (Nat × Bool) :=
  (List.range X.E.path.length).reverse.map (·, true) ++ (bubbleNodes X.E bubbles).map (·, false)

theorem xDispatch_phases (X : XEnv V) (bubbles : Bool) :
    xDispatch X bubbles = (xphases X bubbles).foldl (pstep X) XSt.init := by
  rw [xphases, List.foldl_append, List.foldl_map, List.foldl_map]
  rfl

theorem pfold_stopped (X : XEnv V) : ∀ (ps : List (Nat × Bool)) (s : XSt V), s.base.stop = true →
    ps.foldl (pstep X) s = s
  | [], _, _ => rfl
  | p :: ps, s, hs => by
    have : pstep X s p = s := by simp [pstep, xinvokeNode, hs]
    simp only [List.foldl_cons, this]
    exact pfold_stopped X ps s hs

theorem pfold_ext (X : XEnv V) : ∀ (ps : List (Nat × Bool)) (s : XSt V), XExt X s (ps.foldl (pstep X) s)
  | [], _ => XExt.refl' X rfl rfl rfl
  | p :: ps, s => (xinvokeNode_ext X p.2 s p.1).trans (pfold_ext X ps _)

theorem pfold_confine (X : XEnv V) : ∀ (ps : List (Nat × Bool)) (s : XSt V) (A B : List (Call V))
    (c : Call V), (ps.foldl (pstep X) s).base.log = s.base.log ++ (A ++ c :: B) →
    X.stopsOf c.h = true → (∀ d ∈ A, X.stopsOf d.h = false) →
    ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture
  | [], s, A, B, c, h, _, _ => by simp at h
  | p :: ps, s, A, B, c, h, hc, hA => by
    rw [List.foldl_cons] at h
    obtain ⟨N, hN, hNa⟩ := xinvokeNode_at X p.2 s p.1
    obtain ⟨N', hN', hst, _⟩ := xinvokeNode_ext X p.2 s p.1
    have hNN : N' = N := by rw [hN] at hN'; exact (List.append_cancel_left hN').symm
    subst hNN
    obtain ⟨M, hM⟩ := xext_log (pfold_ext X ps (pstep X s p))
    have h1 : (pstep X s p).base.log = s.base.log ++ N' := hN
    rw [hM, h1, List.append_assoc] at h
    have h2 := List.append_cancel_left h
    rcases split_mid h2 with ⟨a', hA', hR⟩ | ⟨c'', hn, hB⟩
    · refine pfold_confine X ps (pstep X s p) a' B c ?_ hc (fun d hd => hA d (by rw [hA']; simp [hd]))
      rw [hM, h1, hR]
    · have hstop : (pstep X s p).base.stop = true := by
        show (xinvokeNode X p.2 s p.1).base.stop = true
        rw [hst, hn]
        simp [hc]
      have hM0 : M = [] := by
        have := pfold_stopped X ps (pstep X s p) hstop
        rw [this] at hM
        simpa using hM
      subst hM0
      have hcN : c ∈ N' := by rw [hn]; simp
      intro d hd
      rw [hB, List.append_nil] at hd
      have hdN : d ∈ N' := by rw [hn]; simp [hd]
      obtain ⟨a1, b1⟩ := hNa d hdN
      obtain ⟨a2, b2⟩ := hNa c hcN
      exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩

/-- **After the first call that stops propagation, only listeners of its node and phase run**
    (event.delegate.stop, [DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)):
    on every path, with any handlers, every call of the extended dispatch after the first call `c`
    of a handler that stops propagation is made at the node of `c` in the phase of `c`. -/
theorem after_stop_local (X : XEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (xDispatch X bubbles).base.log = A ++ c :: B) (hc : X.stopsOf c.h = true)
    (hA : ∀ d ∈ A, X.stopsOf d.h = false) : ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture := by
  rw [xDispatch_phases] at h
  exact pfold_confine X _ XSt.init A B c (by simpa [XSt.init, DSt.init] using h) hc hA


/-! ## Without stops: the dispatch with throwing handlers -/

/-- The delegated calls of the walk of DispatchDelegated with the boundary `j` from the slot
    [[DelegationHandledAt]] `a`, when no handler stops propagation (steps 6 to 9 and 13 of
    sec-dispatchdelegated, `bstep`). -/
def walkCalls (E : DEnv V) (j : Nat) (a : Option Nat) : List (Call V) :=
  (bstep E j a).2.filterMap (dcall E j)

/-- One listener of the node `j` in the phase `cap` when no handler stops propagation and the
    handlers for which `T` holds throw: as `pinvoke`, except that a bubble-phase managed listener
    does not call its handler when a delegated handler of its walk threw (step 1.a of
    sec-addmanagedlistener: `?` propagates the exception of DispatchDelegated, step 15 of
    sec-dispatchdelegated). -/
def tpinvoke (E : DEnv V) (T : V → Bool) (j : Nat) (cap : Bool) (p : Option Nat × List (Call V)) :
    Lis V → Option Nat × List (Call V)
  | .native t c h => if t == E.type && c == cap then (p.1, p.2 ++ [⟨h, j, j, .native, c⟩]) else p
  | .managed t c h =>
    if t == E.type && c == cap then
      (if c then (p.1, p.2 ++ [⟨h, j, j, .managed, true⟩]) else
        ((bstep E j p.1).1, p.2 ++ walkCalls E j p.1 ++
          (if (walkCalls E j p.1).any (fun d => T d.h) then [] else [⟨h, j, j, .managed, false⟩])))
    else p
  | .root t => if t == E.type && !cap then ((bstep E j p.1).1, p.2 ++ walkCalls E j p.1) else p

/-- The listeners of a node in a phase (`pnode`, with throwing handlers). -/
def tpnode (E : DEnv V) (T : V → Bool) (cap : Bool) (p : Option Nat × List (Call V)) (j : Nat) :
    Option Nat × List (Call V) :=
  match E.path[j]? with
  | some n => n.listeners.foldl (tpinvoke E T j cap) p
  | none => p

/-- The dispatch without `stopPropagation()` with throwing handlers (`pdispatch`). -/
def tpdispatch (E : DEnv V) (T : V → Bool) (bubbles : Bool) : Option Nat × List (Call V) :=
  (bubbleNodes E bubbles).foldl (tpnode E T false)
    ((List.range E.path.length).reverse.foldl (tpnode E T true) (none, []))

/-- The simulation between a state of the extended dispatch without stops and a state of
    `tpdispatch`: no flag set, no [[DelegationStoppedAt]], the same [[DelegationHandledAt]] and
    calls, and the List errors of step 12 of DispatchDelegated empty between listeners. -/
def PSX (x : XSt V) (p : Option Nat × List (Call V)) : Prop :=
  x.base.stop = false ∧ x.base.stoppedAt = none ∧ x.base.handledAt = p.1 ∧ x.base.log = p.2 ∧
    x.pend = [] ∧ x.imm = false

section NoStops

variable (Y : XEnv V) (hY : ∀ h, Y.stopsOf h = false)

theorem xwstep_eq (b i : Nat) (x : XSt V) :
    xwstep Y b i x = match dcall Y.E b i with
      | some c => xcallD Y x c
      | none => x := by
  unfold xwstep dcall
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

include hY in
theorem xwalk_nst (b : Nat) : ∀ (is : List Nat) (x : XSt V), x.base.stop = false → x.imm = false →
    (xwalk Y b is x).base = { x.base with log := x.base.log ++ is.filterMap (dcall Y.E b) } ∧
    (xwalk Y b is x).pend = x.pend ++ ((is.filterMap (dcall Y.E b)).filter (fun d => Y.throws d.h)).map (·.h) ∧
    (xwalk Y b is x).imm = false
  | [], x, _, hi => by simp [xwalk, hi]
  | i :: is, x, hs, hi => by
    have hstep : (xwstep Y b i x).base = { x.base with log := x.base.log ++ (dcall Y.E b i).toList } ∧
        (xwstep Y b i x).pend = x.pend ++ (((dcall Y.E b i).toList).filter (fun d => Y.throws d.h)).map (·.h) ∧
        (xwstep Y b i x).imm = false := by
      rw [xwstep_eq]
      cases hd : dcall Y.E b i with
      | none => simp [hi]
      | some c =>
        have h1 := hY c.h
        have h2 := imm_false_of Y c.h h1
        refine ⟨?_, ?_, ?_⟩
        · simp [xcallD, h1, hs]
        · simp only [xcallD, Option.toList_some]; split <;> simp_all
        · simp [xcallD, h2, hi]
    have hs' : (xwstep Y b i x).base.stop = false := by rw [hstep.1]; exact hs
    simp only [xwalk, hs', Bool.false_eq_true, ite_false]
    obtain ⟨a1, a2, a3⟩ := xwalk_nst b is (xwstep Y b i x) hs' hstep.2.2
    refine ⟨?_, ?_, a3⟩
    · rw [a1, hstep.1]
      cases hd : dcall Y.E b i <;> simp [hd]
    · rw [a2, hstep.2.1]
      cases hd : dcall Y.E b i <;> simp [hd, List.filter_cons]
      split <;> simp

theorem thrown_nil_iff (D : List (Call V)) (T : V → Bool) :
    (D.filter (fun d => T d.h)).map (·.h) = [] ↔ D.any (fun d => T d.h) = false := by
  simp [List.filter_eq_nil_iff, List.any_eq_false]

include hY in
theorem xddelGo_nst (j s : Nat) (x : XSt V) (hs : x.base.stop = false) (hi : x.imm = false)
    (hp : x.pend = []) (hne : (s == j) = false) :
    (xddelGo Y j false x s).1.base =
        { x.base with log := x.base.log ++ (List.range' s (j - s)).filterMap (dcall Y.E j),
                      handledAt := some j } ∧
      (xddelGo Y j false x s).1.pend = [] ∧ (xddelGo Y j false x s).1.imm = false ∧
      (xddelGo Y j false x s).2 = ((List.range' s (j - s)).filterMap (dcall Y.E j)).any (fun d => Y.throws d.h) := by
  obtain ⟨w1, w2, w3⟩ := xwalk_nst Y hY j (List.range' s (j - s)) x hs hi
  unfold xddelGo
  rw [hne]
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
  generalize hw : xwalk Y j (List.range' s (j - s)) x = w at w1 w2 w3
  have hws : w.base.stop = false := by rw [w1]; exact hs
  simp only [hws, Bool.false_eq_true, ite_false]
  rw [hp, List.nil_append] at w2
  unfold xfinish
  generalize hD : (List.range' s (j - s)).filterMap (dcall Y.E j) = D at w1 w2
  cases hq : w.pend with
  | nil =>
    rw [hq] at w2
    have := (thrown_nil_iff D Y.throws).mp w2.symm
    simp [w1, hs, w3, this]
  | cons e es =>
    rw [hq] at w2
    have : D.any (fun d => Y.throws d.h) = true := by
      cases h : D.any (fun d => Y.throws d.h)
      · have := (thrown_nil_iff D Y.throws).mpr h
        rw [this] at w2; cases w2
      · rfl
    simp [w1, hs, w3, this]

include hY in
theorem xddel_nst (j : Nat) (x : XSt V) (p : Option Nat × List (Call V)) (hp : PSX x p) :
    PSX (xddel Y j x).1 ((bstep Y.E j p.1).1, p.2 ++ walkCalls Y.E j p.1) ∧
      (xddel Y j x).2 = (walkCalls Y.E j p.1).any (fun d => Y.throws d.h) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have he : xentry x = x := by
    unfold xentry ddelEntry
    rw [ite_eq_right (by simp [h1])]
    show { x with base := { x.base with stoppedAt := none } } = x
    rw [← h2]
  unfold xddel
  simp only [h1, Bool.false_and, Bool.false_eq_true, ite_false, he]
  obtain ⟨p1, p2⟩ := p
  simp only at h3 h4
  rw [h3]
  cases p1 with
  | none =>
    simp only [walkCalls, bstep]
    by_cases hj : (0 == j) = true
    · have hj' : j = 0 := (beq_iff_eq.mp hj).symm
      subst hj'
      simp only [xddelGo, beq_self_eq_true, ite_true]
      exact ⟨⟨h1, h2, h3, by simp [h4], h5, h6⟩, by simp⟩
    · have hj0 : (0 == j) = false := by simpa using hj
      simp only [hj0, Bool.false_eq_true, ite_false]
      obtain ⟨a1, a2, a3, a4⟩ := xddelGo_nst Y hY j 0 x h1 h6 h5 hj0
      exact ⟨⟨by rw [a1]; exact h1, by rw [a1]; exact h2, by rw [a1], by rw [a1, h4], a2, a3⟩, a4⟩
  | some a =>
    simp only [walkCalls, bstep]
    split
    · exact ⟨⟨by simp, by simp [h2], rfl, by simp [h4], h5, h6⟩, by simp⟩
    · by_cases hj : ((if a ≤ j then a else 0) == j) = true
      · simp only [hj, ite_true]
        simp only [xddelGo, hj, ite_true]
        exact ⟨⟨h1, h2, h3, by simp [h4], h5, h6⟩, by simp⟩
      · have hj0 : ((if a ≤ j then a else 0) == j) = false := by simpa using hj
        simp only [hj0, Bool.false_eq_true, ite_false]
        obtain ⟨a1, a2, a3, a4⟩ := xddelGo_nst Y hY j _ x h1 h6 h5 hj0
        exact ⟨⟨by rw [a1]; exact h1, by rw [a1]; exact h2, by rw [a1], by rw [a1, h4], a2, a3⟩, a4⟩

include hY in
theorem xcallL_nst (x : XSt V) (p : Option Nat × List (Call V)) (hp : PSX x p) (c : Call V) :
    PSX (xcallL Y x c) (p.1, p.2 ++ [c]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hs := hY c.h
  have hi := imm_false_of Y c.h hs
  exact ⟨by simp [xcallL, h1, hs], h2, h3, by simp [xcallL, h4], h5, by simp [xcallL, h6, hi]⟩

include hY in
theorem xinvoke_nst (j : Nat) (cap : Bool) (x : XSt V) (p : Option Nat × List (Call V)) (hp : PSX x p)
    (l : Lis V) : PSX (xinvoke Y j cap x l) (tpinvoke Y.E Y.throws j cap p l) := by
  cases l with
  | native t c h =>
    simp only [xinvoke, tpinvoke]
    split
    · exact xcallL_nst Y hY x p hp _
    · exact hp
  | managed t c h =>
    simp only [xinvoke, tpinvoke]
    split
    · split
      · exact xcallL_nst Y hY x p hp _
      · simp only [xmanagedBubble]
        obtain ⟨d1, d2⟩ := xddel_nst Y hY j x p hp
        have hsa : (xddel Y j x).1.base.stoppedAt = none := d1.2.1
        cases hT : (walkCalls Y.E j p.1).any (fun d => Y.throws d.h)
        · simp only [d2, hT, hsa, Bool.false_eq_true, ite_false]
          have := xcallL_nst Y hY _ _ d1 ⟨h, j, j, .managed, false⟩
          simpa [List.append_assoc] using this
        · simp only [d2, hT, ite_true]
          simpa using d1
    · exact hp
  | root t =>
    simp only [xinvoke, tpinvoke]
    split
    · exact (xddel_nst Y hY j x p hp).1
    · exact hp

include hY in
theorem xlisteners_nst (j : Nat) (cap : Bool) :
    ∀ (ls : List (Lis V)) (x : XSt V) (p : Option Nat × List (Call V)), PSX x p →
      PSX (xlisteners Y j cap ls x) (ls.foldl (tpinvoke Y.E Y.throws j cap) p)
  | [], x, p, hp => hp
  | l :: ls, x, p, hp => by
    have hi : x.imm = false := hp.2.2.2.2.2
    simp only [xlisteners, hi, Bool.false_eq_true, ite_false, List.foldl_cons]
    exact xlisteners_nst j cap ls _ _ (xinvoke_nst Y hY j cap x p hp l)

include hY in
theorem xinvokeNode_nst (cap : Bool) (x : XSt V) (p : Option Nat × List (Call V)) (hp : PSX x p)
    (j : Nat) : PSX (xinvokeNode Y cap x j) (tpnode Y.E Y.throws cap p j) := by
  unfold xinvokeNode tpnode
  simp only [hp.1, Bool.false_eq_true, ite_false]
  cases Y.E.path[j]? with
  | none => exact hp
  | some n => exact xlisteners_nst Y hY j cap _ x p hp

include hY in
theorem xfold_nst (cap : Bool) :
    ∀ (js : List Nat) (x : XSt V) (p : Option Nat × List (Call V)), PSX x p →
      PSX (js.foldl (xinvokeNode Y cap) x) (js.foldl (tpnode Y.E Y.throws cap) p)
  | [], _, _, hp => hp
  | j :: js, x, p, hp => xfold_nst cap js _ _ (xinvokeNode_nst Y hY cap x p hp j)

include hY in
/-- Without stops, the extended dispatch with throwing handlers makes the calls of `tpdispatch`
    (sec-event-delegation, sec-dispatchdelegated, sec-addmanagedlistener). -/
theorem xDispatch_tp (bubbles : Bool) :
    (xDispatch Y bubbles).base.log = (tpdispatch Y.E Y.throws bubbles).2 := by
  have h0 : PSX (XSt.init : XSt V) (none, []) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact (xfold_nst Y hY false _ _ _ (xfold_nst Y hY true _ _ _ h0)).2.2.2.1

end NoStops


/-! ## The log that the requirements call for, with throwing handlers -/

/-- The calls of the listeners `ls` of the node `j` in the bubble phase when the handlers for
    which `T` holds throw (`lisLog`, with the last sentence of event.delegate.managed-boundary): a
    native listener calls its handler; the first bubble-phase managed listener or delegation
    listener of the type first makes the delegated calls `D` whose boundary is `j`
    (event.delegate.managed-boundary, event.delegate.same-node, event.delegate.after-native,
    event.delegate.root-listener-order); a managed listener then calls its handler, unless it is
    that first listener and one of the calls `D` throws ("If a delegated handler throws, the
    listener's handler does not run"); the delegated handlers further out still run
    (event.delegate.errors). -/
def lisLogT (E : DEnv V) (T : V → Bool) (j : Nat) (D : List (Call V)) : Bool → List (Lis V) → List (Call V)
  | _, [] => []
  | w, .native t c h :: ls =>
    (if t == E.type && c == false then [⟨h, j, j, .native, false⟩] else []) ++ lisLogT E T j D w ls
  | w, .managed t c h :: ls =>
    if t == E.type && c == false then
      (if w then [] else D) ++
        (if !w && D.any (fun d => T d.h) then [] else [⟨h, j, j, .managed, false⟩]) ++
        lisLogT E T j D true ls
    else lisLogT E T j D w ls
  | w, .root t :: ls =>
    if t == E.type then (if w then [] else D) ++ lisLogT E T j D true ls else lisLogT E T j D w ls

/-- The log of a dispatch with throwing handlers when the delegated calls whose boundary is `j`
    are `D j` (`logWith`). -/
def logWithT (E : DEnv V) (T : V → Bool) (D : Nat → List (Call V)) (bubbles : Bool) : List (Call V) :=
  (List.range E.path.length).reverse.flatMap (fun j => capLis E j (nodeLis E j)) ++
    (bubbleNodes E bubbles).flatMap (fun j => lisLogT E T j (D j) false (nodeLis E j))

/-- **The log that the requirements call for when the handlers for which `T` holds throw**
    (sec-event-delegation-requirements, event.delegate.managed-boundary, event.delegate.errors):
    `rlog`, except that the handler of a bubble-phase managed listener is not called when one of
    the delegated handlers that run first on its behalf throws. It depends on the path, the event
    type and `T`, not on which handlers stop propagation. -/
def rlogT (E : DEnv V) (T : V → Bool) (bubbles : Bool) : List (Call V) :=
  logWithT (noStop E) T (rdAt (noStop E)) bubbles

theorem tpinvoke_cap (E : DEnv V) (T : V → Bool) (j : Nat) (p : Option Nat × List (Call V)) (l : Lis V) :
    tpinvoke E T j true p l = pinvoke E j true p l := by
  cases l with
  | native t c h => rfl
  | managed t c h =>
    simp only [tpinvoke, pinvoke]
    cases c <;> simp
  | root t => simp [tpinvoke, pinvoke]

theorem tpnode_cap (E : DEnv V) (T : V → Bool) (p : Option Nat × List (Call V)) (j : Nat) :
    tpnode E T true p j = pnode E true p j := by
  unfold tpnode pnode
  cases E.path[j]? with
  | none => rfl
  | some n =>
    simp only
    have : tpinvoke E T j true = pinvoke E j true := by
      funext p l; exact tpinvoke_cap E T j p l
    rw [this]

theorem tpinvoke_managed (E : DEnv V) (T : V → Bool) (k : Nat) (p : Option Nat × List (Call V))
    (t : String) (c : Bool) (h : V) : tpinvoke E T k false p (.managed t c h) =
      if t == E.type && c == false then ((bstep E k p.1).1,
        p.2 ++ walkCalls E k p.1 ++
          (if (walkCalls E k p.1).any (fun d => T d.h) then [] else [⟨h, k, k, .managed, false⟩]))
      else p := by
  by_cases ht : t = E.type <;> cases c <;> simp [tpinvoke, ht]

theorem tpinvoke_native (E : DEnv V) (T : V → Bool) (k : Nat) (p : Option Nat × List (Call V))
    (t : String) (c : Bool) (h : V) : tpinvoke E T k false p (.native t c h) =
      (p.1, p.2 ++ (if t == E.type && c == false then [⟨h, k, k, .native, false⟩] else [])) := by
  by_cases ht : t = E.type <;> cases c <;> simp [tpinvoke, ht]

theorem tpinvoke_root (E : DEnv V) (T : V → Bool) (k : Nat) (p : Option Nat × List (Call V)) (t : String) :
    tpinvoke E T k false p (.root t) =
      if t == E.type then ((bstep E k p.1).1, p.2 ++ walkCalls E k p.1) else p := by
  by_cases ht : t = E.type <;> simp [tpinvoke, ht]

theorem walkCalls_idem (E : DEnv V) (k : Nat) (a : Option Nat) :
    walkCalls E k (bstep E k a).1 = [] := by
  simp [walkCalls, bstep_idem]

/-- After the first walker of the node `k`, its listeners add no delegated call and every
    bubble-phase managed listener calls its handler. -/
theorem tlis_after_log (E : DEnv V) (T : V → Bool) (k : Nat) (a : Option Nat) :
    ∀ (ls : List (Lis V)) (p : Option Nat × List (Call V)), p.1 = (bstep E k a).1 →
      ls.foldl (tpinvoke E T k false) p = (p.1, p.2 ++ lisLogT E T k (dAt E k) true ls)
  | [], p, _ => by simp [lisLogT]
  | l :: ls, p, hp => by
    have ih : ∀ q, ls.foldl (tpinvoke E T k false) ((bstep E k a).1, q) =
        ((bstep E k a).1, q ++ lisLogT E T k (dAt E k) true ls) :=
      fun q => tlis_after_log E T k a ls (_, q) rfl
    obtain ⟨p1, p2⟩ := p
    simp only at hp
    subst hp
    rw [List.foldl_cons]
    cases l with
    | native t c h =>
      rw [tpinvoke_native, ih]
      simp only [lisLogT, List.append_assoc]
    | managed t c h =>
      rw [tpinvoke_managed]
      simp only [lisLogT]
      by_cases ht : (t == E.type && c == false) = true
      · rw [ite_eq_left ht, ite_eq_left ht, bstep_idem, walkCalls_idem, ih]
        simp
      · rw [ite_eq_right ht, ite_eq_right ht, ih]
    | root t =>
      rw [tpinvoke_root]
      simp only [lisLogT]
      by_cases ht : (t == E.type) = true
      · rw [ite_eq_left ht, ite_eq_left ht, bstep_idem, walkCalls_idem, ih]
        simp
      · rw [ite_eq_right ht, ite_eq_right ht, ih]

/-- The listeners of the node `k` in the bubble phase add `lisLogT` (sec-addmanagedlistener,
    sec-createdelegationroot, sec-dispatchdelegated). -/
theorem tlis_log (E : DEnv V) (T : V → Bool) (k : Nat) (a : Option Nat) (hA : HA E k a) :
    ∀ (ls : List (Lis V)) (p : Option Nat × List (Call V)), p.1 = a →
      (ls.any (walksL E) = true → walker E k = true) →
      ls.foldl (tpinvoke E T k false) p =
        (if ls.any (walksL E) then (bstep E k a).1 else a, p.2 ++ lisLogT E T k (dAt E k) false ls)
  | [], p, hp, _ => by simp [lisLogT, ← hp]
  | l :: ls, p, hp, hwk => by
    have ih : ∀ q, (ls.any (walksL E) = true → walker E k = true) →
        ls.foldl (tpinvoke E T k false) (a, q) =
        (if ls.any (walksL E) then (bstep E k a).1 else a, q ++ lisLogT E T k (dAt E k) false ls) :=
      fun q hq => tlis_log E T k a hA ls (a, q) rfl hq
    have ha : ∀ q, ls.foldl (tpinvoke E T k false) ((bstep E k a).1, q) =
        ((bstep E k a).1, q ++ lisLogT E T k (dAt E k) true ls) :=
      fun q => tlis_after_log E T k a ls (_, q) rfl
    obtain ⟨p1, p2⟩ := p
    simp only at hp
    subst hp
    rw [List.foldl_cons]
    cases l with
    | native t c h =>
      simp only [List.any_cons, walksL, Bool.false_or] at hwk ⊢
      rw [tpinvoke_native, ih _ hwk]
      simp only [lisLogT, List.append_assoc]
    | managed t c h =>
      rw [tpinvoke_managed]
      simp only [lisLogT]
      by_cases ht : (t == E.type && c == false) = true
      · have hwl : walksL E (.managed t c h) = true := by
          simp only [walksL]; simp at ht ⊢; exact ht
        have hw : walker E k = true := hwk (by simp [hwl])
        have hd : walkCalls E k p1 = dAt E k := bstep_dAt E k p1 hA hw
        rw [ite_eq_left ht, ite_eq_left ht, ha, hd]
        simp [hwl]
      · have hwl : walksL E (.managed t c h) = false := by
          simp only [walksL]; simp at ht ⊢; cases c <;> simp_all
        simp only [List.any_cons, hwl, Bool.false_or] at hwk ⊢
        rw [ite_eq_right ht, ite_eq_right ht, ih _ hwk]
    | root t =>
      rw [tpinvoke_root]
      simp only [lisLogT]
      by_cases ht : (t == E.type) = true
      · have hwl : walksL E (.root t) = true := by simpa [walksL] using ht
        have hw : walker E k = true := hwk (by simp [hwl])
        have hd : walkCalls E k p1 = dAt E k := bstep_dAt E k p1 hA hw
        rw [ite_eq_left ht, ite_eq_left ht, ha, hd]
        simp [hwl]
      · have hwl : walksL E (.root t) = false := by simpa [walksL] using ht
        simp only [List.any_cons, hwl, Bool.false_or] at hwk ⊢
        rw [ite_eq_right ht, ite_eq_right ht, ih _ hwk]

theorem tpnode_log (E : DEnv V) (T : V → Bool) (k : Nat) (p : Option Nat × List (Call V)) (h : HA E k p.1) :
    tpnode E T false p k = (if walker E k then (bstep E k p.1).1 else p.1,
      p.2 ++ lisLogT E T k (dAt E k) false (nodeLis E k)) := by
  unfold tpnode nodeLis
  cases hn : E.path[k]? with
  | none =>
    have hw : walker E k = false := by simp [walker, hn]
    simp [hw, lisLogT]
  | some n =>
    have hw : walker E k = n.listeners.any (walksL E) := by simp [walker, hn]
    simp only
    rw [tlis_log E T k p.1 h n.listeners p rfl (fun x => by rw [hw]; exact x), hw]

theorem tbubble_log (E : DEnv V) (T : V → Bool) : ∀ (m : Nat) (p : Option Nat × List (Call V)), HA E 0 p.1 →
    ∃ a, HA E m a ∧ (List.range m).foldl (tpnode E T false) p =
      (a, p.2 ++ (List.range m).flatMap (fun j => lisLogT E T j (dAt E j) false (nodeLis E j)))
  | 0, p, h => ⟨p.1, h, by simp⟩
  | m + 1, p, h => by
    obtain ⟨a, ha, he⟩ := tbubble_log E T m p h
    refine ⟨_, HA_succ E m a ha, ?_⟩
    rw [List.range_succ, List.foldl_append, he]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [tpnode_log E T m _ ha]
    simp

/-- The calls of the dispatch without `stopPropagation()` with throwing handlers, in the terms of
    the algorithm (`algo_log`): the delegated calls `dAt` of DispatchDelegated. -/
theorem talgo_log (E : DEnv V) (T : V → Bool) (bubbles : Bool) :
    (tpdispatch E T bubbles).2 = logWithT E T (dAt E) bubbles := by
  unfold tpdispatch logWithT
  have hc : (List.range E.path.length).reverse.foldl (tpnode E T true) (none, []) =
      (List.range E.path.length).reverse.foldl (pnode E true) (none, []) := by
    have : tpnode E T true = pnode E true := by funext p j; exact tpnode_cap E T p j
    rw [this]
  rw [hc, fold_cap E _ (none, [])]
  have hb : bubbleNodes E bubbles = List.range (if bubbles then E.path.length else 1) := by
    unfold bubbleNodes; cases bubbles <;> rfl
  rw [hb]
  obtain ⟨a, _, he⟩ := tbubble_log E T (if bubbles then E.path.length else 1) (none, _ ++ _)
    (fun j h1 h2 => by omega)
  rw [he]
  simp

/-- **The whole log without stops, with throwing handlers, on every path**
    (sec-event-delegation-requirements, event.delegate.managed-boundary, event.delegate.errors,
    and the requirements of `full_log_nostop`): on every path on which step 7.b of
    DispatchDelegated leaves out no delegated handler (`NoGlobalSkip`), when no handler stops
    propagation, the calls of the extended dispatch, whatever handlers throw, are exactly the log
    that the requirements call for (`rlogT`). -/
theorem nostop_log_thr (X : XEnv V) (hg : NoGlobalSkip X.E) (bubbles : Bool) :
    (xDispatch (noStopX X) bubbles).base.log = rlogT X.E X.throws bubbles := by
  rw [xDispatch_tp (noStopX X) (noStopX_stopsOf X), talgo_log]
  unfold rlogT
  show logWithT (noStop X.E) X.throws (dAt (noStop X.E)) bubbles =
    logWithT (noStop X.E) X.throws (rdAt (noStop X.E)) bubbles
  congr 1
  funext j
  exact (rdAt_eq (noStop X.E) hg j).symm

/-- **The whole log with `stopPropagation()`, `stopImmediatePropagation()` and throwing
    handlers, on every path** (event.delegate.stop, event.delegate.stop-managed,
    event.delegate.managed-boundary, event.delegate.errors, sec-event-delegation-requirements):
    on every path on which step 7.b of DispatchDelegated leaves out no delegated handler
    (`NoGlobalSkip`), for any handlers, either the calls of the extended dispatch are `rlogT` and
    none stops propagation, or there is a first call `c` that stops propagation: the calls up to
    and including `c` are those of `rlogT`, every later call is made by a listener of the node of
    `c` in the phase of `c`, and there is none when `c` stopped immediate propagation. There is no
    hypothesis on the handlers that throw or on the managed listeners. -/
theorem full_log_thr (X : XEnv V) (hg : NoGlobalSkip X.E) (bubbles : Bool) :
    ((xDispatch X bubbles).base.log = rlogT X.E X.throws bubbles ∧
        ∀ d ∈ (xDispatch X bubbles).base.log, X.stopsOf d.h = false) ∨
    ∃ A c B B', (xDispatch X bubbles).base.log = A ++ c :: B ∧
      rlogT X.E X.throws bubbles = A ++ c :: B' ∧
      X.stopsOf c.h = true ∧ (∀ d ∈ A, X.stopsOf d.h = false) ∧ (X.imm c.h = true → B = []) ∧
      ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture := by
  have hn := nostop_log_thr X hg bubbles
  rcases xsim_nostop X bubbles with ⟨he, hns⟩ | ⟨A, c, B, B', ha, hb, hc, hA⟩
  · left; exact ⟨he.trans hn, hns⟩
  · right
    refine ⟨A, c, B, B', ha, hn ▸ hb, hc, hA, fun hi => imm_last X bubbles A B c ha hi hA, ?_⟩
    exact after_stop_local X bubbles A B c ha hc hA

/-! ## `rlogT` is `rlog` when no handler throws or no managed listener runs the walk -/

theorem lisLogT_noThrow (E : DEnv V) (T : V → Bool) (hT : ∀ h, T h = false) (j : Nat) (D : List (Call V)) :
    ∀ (w : Bool) (ls : List (Lis V)), lisLogT E T j D w ls = lisLog E j D w ls
  | _, [] => rfl
  | w, l :: ls => by
    have hD : D.any (fun d => T d.h) = false := by simp [hT]
    cases l with
    | native t c h => simp only [lisLogT, lisLog, lisLogT_noThrow E T hT j D w ls]
    | managed t c h =>
      simp only [lisLogT, lisLog, hD, Bool.and_false, Bool.false_eq_true, ite_false,
        lisLogT_noThrow E T hT j D true ls, lisLogT_noThrow E T hT j D w ls]
    | root t => simp only [lisLogT, lisLog, lisLogT_noThrow E T hT j D true ls, lisLogT_noThrow E T hT j D w ls]

/-- When no handler throws, `rlogT` is `rlog`. -/
theorem rlogT_noThrow (E : DEnv V) (T : V → Bool) (hT : ∀ h, T h = false) (bubbles : Bool) :
    rlogT E T bubbles = rlog E bubbles := by
  unfold rlogT rlog logWithT logWith
  congr 1
  congr 1
  funext j
  exact lisLogT_noThrow _ T hT j _ false _

theorem lisLogT_noManaged (E : DEnv V) (T : V → Bool) (j : Nat) (D : List (Call V)) :
    ∀ (w : Bool) (ls : List (Lis V)), (∀ h, Lis.managed E.type false h ∉ ls) →
      lisLogT E T j D w ls = lisLog E j D w ls
  | _, [], _ => rfl
  | w, l :: ls, hm => by
    have hm' : ∀ h, Lis.managed E.type false h ∉ ls := fun h hh => hm h (List.mem_cons_of_mem _ hh)
    cases l with
    | native t c h => simp only [lisLogT, lisLog, lisLogT_noManaged E T j D w ls hm']
    | managed t c h =>
      have hc : (t == E.type && c == false) = false := by
        cases ht : (t == E.type && c == false)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          exact hm h (List.mem_cons_self ..)
      simp only [lisLogT, lisLog, hc, Bool.false_eq_true, ite_false, lisLogT_noManaged E T j D w ls hm']
    | root t =>
      simp only [lisLogT, lisLog, lisLogT_noManaged E T j D true ls hm', lisLogT_noManaged E T j D w ls hm']

theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr' l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- When no node of the path has a bubble-phase managed listener of the type, `rlogT` is `rlog`
    (a delegated handler that throws only skips the handler of such a listener). -/
theorem rlogT_noManaged (X : XEnv V) (hM : NoManagedBubble X) (bubbles : Bool) :
    rlogT X.E X.throws bubbles = rlog X.E bubbles := by
  unfold rlogT rlog logWithT logWith
  congr 1
  apply flatMap_congr'
  intro j _
  apply lisLogT_noManaged
  intro h hh
  unfold nodeLis at hh
  cases hp : X.E.path[j]? with
  | none =>
    have : (noStop X.E).path[j]? = none := hp
    rw [this] at hh; cases hh
  | some n =>
    have : (noStop X.E).path[j]? = some n := hp
    rw [this] at hh
    exact hM n (List.mem_of_getElem? hp) h hh

/-- `full_log_thr` contains `full_log_imm`: under its hypothesis (no handler throws, or no node
    has a bubble-phase managed listener of the type), `rlogT` is `rlog`. -/
theorem rlogT_eq_rlog (X : XEnv V) (hS : NoThrow X ∨ NoManagedBubble X) (bubbles : Bool) :
    rlogT X.E X.throws bubbles = rlog X.E bubbles := by
  rcases hS with hT | hM
  · exact rlogT_noThrow X.E X.throws hT bubbles
  · exact rlogT_noManaged X hM bubbles

end SvelteRender.Rows1112Thr
