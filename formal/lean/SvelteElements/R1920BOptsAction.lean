/-
  Annex D.12 (SvelteElements), area "r1920b-opts": the actions `passive` and `nonpassive` of
  svelte/legacy (Annex B, sec-legacy-modifier-functions, legacy.api.passive) on an element, with
  the DOM dispatch of `R1920BOpts.lean` (`domEvent` for any element). Used as
  `use:passive={[type, getHandler]}`, the action adds to the node a listener for `type` that calls
  the function `getHandler()` returned, with `passive` true or false, and removes it when the action
  is destroyed. As the reference implementation (`svelte` 5.59.2, `event-modifiers.js`) does it, the
  listener is added by a `pre` effect that calls `getHandler()`: when a signal that `getHandler`
  read changes, the effect runs again, so the listener is removed and a new one (a new wrapper
  function) is added at the end of the element's listener list. Which of these is required is not
  said by legacy.api.passive (sec-annex-d-elements-r1920b-opts lists it as a finding). The element
  is a plain element: its `addEventListener` and `removeEventListener` are DOM's.
-/
import SvelteElements.R1920BOptsDom

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.R1920BOpts

open SvelteElements.CE.R1920B (OEv)

variable {V : Type}

/-- A plain element with an action `passive` (`p = true`) or `nonpassive` (`p = false`) for the
    event type `at` (sec-legacy-modifier-functions): the DOM listener list, the next identity, the
    number of runs of the action's effect, and, while the action exists, the callback of its
    current listener (a wrapper, an odd number) with the handler that `getHandler()` returned. The
    callbacks of user code are even numbers `2 * l`. -/
structure AEl where
  ls : List DL
  next : Nat
  runs : Nat
  cur : Option (Nat × Nat)

/-- An operation on the element: `addEventListener(t, l, { capture, once, passive })` and
    `removeEventListener(t, l, { capture })` by user code (callback `2 * l`), the creation of the
    action with the handler `h` that `getHandler()` returns, a new run of its effect (a signal that
    `getHandler` read changed) with the new handler, its destruction, and a DOM event of type `t`
    (cancelable or not; `act h` is what handler or user callback `h` does when it runs). -/
inductive AOp where
  | add (t : String) (l : Nat) (c once p : Bool)
  | remove (t : String) (l : Nat) (c : Bool)
  | create (h : Nat)
  | rerun (h : Nat)
  | destroy
  | dom (t : String) (cn : Bool) (act : Nat → Act)

/-- DOM add an event listener on a plain element (steps 4 to 6, no signal). -/
def aadd (s : AEl) (t : String) (l : Nat) (c once p : Bool) : AEl :=
  if s.ls.any (·.key == (t, l, c)) then s
  else { s with ls := s.ls ++ [⟨t, l, c, once, p, none, s.next⟩], next := s.next + 1 }

/-- DOM remove an event listener on a plain element. -/
def arem (s : AEl) (t : String) (l : Nat) (c : Bool) : AEl :=
  { s with ls := s.ls.filter (·.key != (t, l, c)) }

/-- The dispatch interface of a plain element (sec-legacy-modifier-functions; DOM inner invoke
    step 2.5 for `drop`): its listeners make no calls on it. -/
def plainOps : DomOps AEl V :=
  { ls := (·.ls), drop := fun s e => { s with ls := s.ls.filter (· != e) },
    nested := fun s _ => pure (s, []) }

/-- What a callback of the element does (legacy.api.passive: the action's listener "calls the
    function returned by `getHandler()`"): a user callback `2 * l` does `act l`; the current
    wrapper of the action calls the current handler `h`, so it does `act h`; any other callback
    does nothing. -/
def aact (s : AEl) (act : Nat → Act) (l : Nat) : Act :=
  if l % 2 = 0 then act (l / 2)
  else match s.cur with
    | some (w, h) => if l = w then act h else {}
    | none => {}

section
variable (at_ : String) (p : Bool)

/-- One operation (sec-legacy-modifier-functions, legacy.api.passive): the effect of the action
    adds the wrapper `2 * runs + 1` with `{ passive: p }` (it is not capturing), its teardown
    removes it; a new run is a teardown followed by a run. A DOM event returns the callbacks
    invoked and the return value of `dispatchEvent`. -/
def astep (s : AEl) : AOp → Except V (AEl × List Nat × Bool)
  | .add t l c once q => pure (aadd s t (2 * l) c once q, [], true)
  | .remove t l c => pure (arem s t (2 * l) c, [], true)
  | .create h => match s.cur with
    | some _ => pure (s, [], true)
    | none =>
      let w := 2 * s.runs + 1
      pure ({ aadd s at_ w false false p with runs := s.runs + 1, cur := some (w, h) }, [], true)
  | .rerun h => match s.cur with
    | none => pure (s, [], true)
    | some (w, _) =>
      let s1 := arem s at_ w false
      let w' := 2 * s1.runs + 1
      pure ({ aadd s1 at_ w' false false p with runs := s1.runs + 1, cur := some (w', h) }, [], true)
  | .destroy => match s.cur with
    | none => pure (s, [], true)
    | some (w, _) => pure ({ arem s at_ w false with cur := none }, [], true)
  | .dom t cn act => do
    let (s', f, inv, _) ← domEvent (plainOps (V := V)) (aact s act) cn t s
    pure ({ s' with runs := s'.runs, cur := s.cur }, inv.map (·.l), !f.canceled)

/-- A run of the element (legacy.api.passive, sec-legacy-modifier-functions; `astep` for each
    operation); returns the final state and the results. -/
def arun : AEl → List AOp → Except V (AEl × List (List Nat × Bool))
  | s, [] => pure (s, [])
  | s, o :: os => do
    let (s', c, b) ← astep at_ p s o
    let (sf, rs) ← arun s' os
    pure (sf, (c, b) :: rs)

end

/-! ## The invariant -/

/-- The invariant of every reachable state (legacy.api.passive; DOM add an event listener step 5):
    listener objects have distinct triples and identities
    below `next`; a listener with an odd callback is the current wrapper of the action, for type
    `at_`, not capturing, without `once`, with `passive` `p`; while the action exists there is one
    such listener, and its wrapper is below `2 * runs`. -/
def AInv (at_ : String) (p : Bool) (s : AEl) : Prop :=
  (s.ls.map DL.key).Nodup ∧ (∀ e ∈ s.ls, e.uid < s.next) ∧
  (∀ e ∈ s.ls, e.l % 2 = 1 → ∃ h, s.cur = some (e.l, h) ∧ e.t = at_ ∧ e.c = false ∧ e.once = false ∧ e.passive = p) ∧
  (∀ w h, s.cur = some (w, h) → w % 2 = 1 ∧ w < 2 * s.runs ∧ ∃ e ∈ s.ls, e.l = w) ∧
  (∀ e ∈ s.ls, e.l % 2 = 1 → e.l < 2 * s.runs)

/-- A new element without listeners, before the action is created (legacy.api.passive). -/
def AEl.empty : AEl := ⟨[], 0, 0, none⟩

theorem ainv_empty (at_ : String) (p : Bool) : AInv at_ p AEl.empty := by
  simp [AInv, AEl.empty]

theorem aadd_mem (s : AEl) (t : String) (l : Nat) (c once q : Bool) (e : DL) :
    e ∈ (aadd s t l c once q).ls → e ∈ s.ls ∨ (e.t = t ∧ e.l = l ∧ e.c = c ∧ e.once = once ∧ e.passive = q) := by
  unfold aadd; split
  · exact Or.inl
  · intro he; rcases List.mem_append.mp he with he | he
    · exact Or.inl he
    · simp at he; subst he; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem aadd_nodup (s : AEl) (t : String) (l : Nat) (c once q : Bool) (h : (s.ls.map DL.key).Nodup)
    (hu : ∀ e ∈ s.ls, e.uid < s.next) :
    ((aadd s t l c once q).ls.map DL.key).Nodup ∧ ∀ e ∈ (aadd s t l c once q).ls, e.uid < (aadd s t l c once q).next := by
  unfold aadd; split
  · exact ⟨h, hu⟩
  · next hk =>
    refine ⟨?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb
      intro hab; subst hab
      obtain ⟨e, he, hek⟩ := List.mem_map.mp ha
      have hek' := hek
      simp only [DL.key, Prod.mk.injEq] at hek'
      exact hk (List.any_eq_true.mpr ⟨e, he, by simp [DL.key, hek'.1, hek'.2.1, hek'.2.2]⟩)
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (hu e he)
      · simp at he; subst he; exact Nat.lt_succ_self _

theorem aadd_has (s : AEl) (t : String) (l : Nat) (c once q : Bool) :
    ∃ e ∈ (aadd s t l c once q).ls, e.l = l := by
  unfold aadd; split
  · next hk =>
    obtain ⟨e, he, hek⟩ := List.any_eq_true.mp hk
    simp [DL.key] at hek
    exact ⟨e, he, hek.2.1⟩
  · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩

theorem aadd_fields (s : AEl) (t : String) (l : Nat) (c once q : Bool) :
    (aadd s t l c once q).runs = s.runs ∧ (aadd s t l c once q).cur = s.cur ∧ s.next ≤ (aadd s t l c once q).next := by
  unfold aadd; split <;> simp

theorem odd_two (n : Nat) : (2 * n + 1) % 2 = 1 := by omega
theorem even_two (n : Nat) : (2 * n) % 2 = 0 := by omega

/-- Every step keeps the invariant. -/
theorem astep_inv (at_ : String) (p : Bool) (s : AEl) (o : AOp) (r : AEl × List Nat × Bool)
    (hi : AInv at_ p s) (h : astep (V := V) at_ p s o = .ok r) : AInv at_ p r.1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hi
  cases o with
  | add t l c once q =>
    simp only [astep, pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨n1, n2⟩ := aadd_nodup s t (2 * l) c once q h1 h2
    obtain ⟨f1, f2, _⟩ := aadd_fields s t (2 * l) c once q
    refine ⟨n1, n2, ?_, ?_, ?_⟩
    · intro e he ho
      rcases aadd_mem s _ _ _ _ _ e he with he | ⟨_, hl, _⟩
      · rw [f2]; exact h3 e he ho
      · rw [hl, even_two] at ho; cases ho
    · intro w hh hc; rw [f2] at hc
      obtain ⟨a, b, e, he, hel⟩ := h4 w hh hc
      refine ⟨a, by rw [f1]; exact b, e, ?_, hel⟩
      unfold aadd; split
      · exact he
      · exact List.mem_append_left _ he
    · intro e he ho
      rw [f1]
      rcases aadd_mem s _ _ _ _ _ e he with he | ⟨_, hl, _⟩
      · exact h5 e he ho
      · rw [hl, even_two] at ho; cases ho
  | remove t l c =>
    simp only [astep, pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨nodup_map_filter _ _ _ h1, fun e he => h2 e (List.mem_filter.mp he).1,
      fun e he ho => h3 e (List.mem_filter.mp he).1 ho, ?_, fun e he ho => h5 e (List.mem_filter.mp he).1 ho⟩
    intro w hh hc
    obtain ⟨a, b, e, he, hel⟩ := h4 w hh hc
    refine ⟨a, b, e, List.mem_filter.mpr ⟨he, ?_⟩, hel⟩
    simp only [DL.key, bne_iff_ne, ne_eq, Prod.mk.injEq, not_and]
    intro _ hl; rw [hel] at hl; subst hl; rw [even_two] at a; cases a
  | create hh =>
    simp only [astep] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨h1, h2, h3, h4, h5⟩
    · next hc =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      dsimp only
      have hf := aadd_fields s at_ (2 * s.runs + 1) false false p
      obtain ⟨n1, n2⟩ := aadd_nodup s at_ (2 * s.runs + 1) false false p h1 h2
      refine ⟨n1, n2, ?_, ?_, ?_⟩
      · intro e he ho
        rcases aadd_mem s _ _ _ _ _ e he with he | ⟨ht, hl, hc', ho', hp⟩
        · obtain ⟨_, hcur, _⟩ := h3 e he ho; rw [hc] at hcur; cases hcur
        · exact ⟨hh, by rw [hl], ht, hc', ho', hp⟩
      · intro w h' hcw
        simp only [Option.some.injEq, Prod.mk.injEq] at hcw
        obtain ⟨rfl, rfl⟩ := hcw
        refine ⟨odd_two _, by dsimp only; omega, aadd_has s _ _ _ _ _⟩
      · intro e he ho
        dsimp only
        rcases aadd_mem s _ _ _ _ _ e he with he | ⟨_, hl, _⟩
        · have := h5 e he ho; omega
        · rw [hl]; omega
  | rerun hh =>
    simp only [astep] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨h1, h2, h3, h4, h5⟩
    · next w h0 hc =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      dsimp only
      have r1 : ((arem s at_ w false).ls.map DL.key).Nodup := nodup_map_filter _ _ _ h1
      have r2 : ∀ e ∈ (arem s at_ w false).ls, e.uid < (arem s at_ w false).next :=
        fun e he => h2 e (List.mem_filter.mp he).1
      have rnow : ∀ e ∈ (arem s at_ w false).ls, e.l % 2 = 1 → False := by
        intro e he ho
        obtain ⟨he, hk⟩ := List.mem_filter.mp he
        obtain ⟨h', hcur, ht, hcc, _, _⟩ := h3 e he ho
        rw [hc] at hcur
        simp only [Option.some.injEq, Prod.mk.injEq] at hcur
        simp [DL.key, ht, hcc, hcur.1] at hk
      obtain ⟨n1, n2⟩ := aadd_nodup _ at_ (2 * (arem s at_ w false).runs + 1) false false p r1 r2
      refine ⟨n1, n2, ?_, ?_, ?_⟩
      · intro e he ho
        rcases aadd_mem _ _ _ _ _ _ e he with he | ⟨ht, hl, hc', ho', hp⟩
        · exact absurd (rnow e he ho) id
        · exact ⟨hh, by rw [hl], ht, hc', ho', hp⟩
      · intro w' h' hcw
        simp only [Option.some.injEq, Prod.mk.injEq] at hcw
        obtain ⟨rfl, rfl⟩ := hcw
        refine ⟨odd_two _, by simp [arem]; omega, aadd_has _ _ _ _ _ _⟩
      · intro e he ho
        rcases aadd_mem _ _ _ _ _ _ e he with he | ⟨_, hl, _⟩
        · exact absurd (rnow e he ho) id
        · rw [hl]; simp [arem]; omega
  | destroy =>
    simp only [astep] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨h1, h2, h3, h4, h5⟩
    · next w h0 hc =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      dsimp only
      refine ⟨nodup_map_filter _ _ _ h1, fun e he => h2 e (List.mem_filter.mp he).1, ?_, ?_,
        fun e he ho => h5 e (List.mem_filter.mp he).1 ho⟩
      · intro e he ho
        obtain ⟨he, hk⟩ := List.mem_filter.mp he
        obtain ⟨h', hcur, ht, hcc, _, _⟩ := h3 e he ho
        rw [hc] at hcur
        simp only [Option.some.injEq, Prod.mk.injEq] at hcur
        simp [DL.key, ht, hcc, hcur.1] at hk
      · intro w' h' hcw; simp at hcw
  | dom t cn act =>
    simp only [astep] at h
    obtain ⟨d, hd, h2'⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2'; subst h2'
    -- the dispatch only removes listeners (once) and keeps `next`, `runs` and `cur`
    have key : ∀ (cl : List DL) (st r : DSt AEl), st.1.runs = s.runs → st.1.cur = s.cur →
        st.1.next = s.next → st.1.ls.Sublist s.ls →
        invoke (plainOps (V := V)) (aact s act) cn cl st = .ok r →
        r.1.runs = s.runs ∧ r.1.cur = s.cur ∧ r.1.next = s.next ∧ r.1.ls.Sublist s.ls ∧
          (∀ e ∈ s.ls, e ∉ r.1.ls → e ∉ st.1.ls ∨ e.once = true) := by
      intro cl
      induction cl with
      | nil =>
        intro st r a b c d hr
        simp only [invoke, pure, Except.pure, Except.ok.injEq] at hr; subst hr
        exact ⟨a, b, c, d, fun e _ h => Or.inl h⟩
      | cons e es ih =>
        intro st r a b c d hr
        obtain ⟨s0, f, inv, tr⟩ := st
        simp only [invoke] at hr
        split at hr
        · simp only [plainOps, pure, Except.pure, bind, Except.bind] at hr
          have hs1 : (if e.once then { s0 with ls := s0.ls.filter (· != e) } else s0).ls.Sublist s.ls := by
            split
            · exact List.filter_sublist.trans d
            · exact d
          split at hr
          · simp only [Except.ok.injEq] at hr; subst hr
            refine ⟨by split <;> simpa using a, by split <;> simpa using b, by split <;> simpa using c, hs1, ?_⟩
            intro e' _ hn
            by_cases hee : e' = e
            · subst hee
              by_cases ho : e'.once = true
              · exact Or.inr ho
              · simp [ho] at hn; exact Or.inl hn
            · left; intro hm; apply hn; split
              · exact List.mem_filter.mpr ⟨hm, by simp [hee]⟩
              · exact hm
          · obtain ⟨r1, r2, r3, r4, r5⟩ := ih _ r (by split <;> simpa using a) (by split <;> simpa using b)
              (by split <;> simpa using c) hs1 hr
            refine ⟨r1, r2, r3, r4, ?_⟩
            intro e' he' hn
            rcases r5 e' he' hn with h' | h'
            · by_cases hee : e' = e
              · subst hee
                by_cases ho : e'.once = true
                · exact Or.inr ho
                · simp [ho] at h'; exact Or.inl h'
              · left; intro hm; apply h'; split
                · exact List.mem_filter.mpr ⟨hm, by simp [hee]⟩
                · exact hm
            · exact Or.inr h'
        · exact ih _ r a b c d hr
    unfold domEvent at hd
    obtain ⟨r1, hr1, hr2⟩ := bind_ok hd
    obtain ⟨a1, b1, c1, d1, _⟩ := key _ _ r1 rfl rfl rfl (List.Sublist.refl _) hr1
    have hfin : d.1.runs = s.runs ∧ d.1.cur = s.cur ∧ d.1.next = s.next ∧ d.1.ls.Sublist s.ls ∧
        (∀ e ∈ s.ls, e.l % 2 = 1 → e.once = false → e ∈ d.1.ls) := by
      split at hr2
      · simp only [pure, Except.pure, Except.ok.injEq] at hr2; subst hr2
        obtain ⟨_, _, _, _, e1⟩ := key _ _ r1 rfl rfl rfl (List.Sublist.refl _) hr1
        refine ⟨a1, b1, c1, d1, ?_⟩
        intro e he _ ho
        apply Classical.byContradiction; intro hn
        rcases e1 e he hn with h' | h'
        · exact h' he
        · rw [ho] at h'; cases h'
      · obtain ⟨a2, b2, c2, d2, e2⟩ := key _ _ d a1 b1 c1 d1 hr2
        obtain ⟨_, _, _, _, e1⟩ := key _ _ r1 rfl rfl rfl (List.Sublist.refl _) hr1
        refine ⟨a2, b2, c2, d2, ?_⟩
        intro e he _ ho
        apply Classical.byContradiction; intro hn
        rcases e2 e he hn with h' | h'
        · rcases e1 e he h' with h'' | h''
          · exact h'' he
          · rw [ho] at h''; cases h''
        · rw [ho] at h'; cases h'
    obtain ⟨fa, fb, fc, fd, fe⟩ := hfin
    refine ⟨List.Nodup.sublist (List.Sublist.map _ fd) h1, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only; rw [fc]; exact h2 e (fd.subset he)
    · intro e he ho; simp only
      obtain ⟨h', hcur, rest⟩ := h3 e (fd.subset he) ho
      exact ⟨h', hcur, rest⟩
    · intro w h' hcw
      simp only at hcw
      obtain ⟨a, b, e, he, hel⟩ := h4 w h' hcw
      have ho : e.l % 2 = 1 := by rw [hel]; exact a
      obtain ⟨_, _, _, _, hon, _⟩ := h3 e he ho
      exact ⟨a, by simp only; rw [fa]; exact b, e, fe e he ho hon, hel⟩
    · intro e he ho; simp only; rw [fa]; exact h5 e (fd.subset he) ho

theorem arun_inv (at_ : String) (p : Bool) : ∀ (os : List AOp) (s : AEl)
    (r : AEl × List (List Nat × Bool)), AInv at_ p s → arun (V := V) at_ p s os = .ok r → AInv at_ p r.1
  | [], s, r, hi, h => by
    simp only [arun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hi
  | o :: os, s, r, hi, h => by
    simp only [arun] at h
    obtain ⟨a, ha, h2⟩ := bind_ok h
    obtain ⟨b, hb, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    exact arun_inv at_ p os a.1 b (astep_inv at_ p s o a hi ha) hb

/-- The listeners that a DOM event invokes on the element were in its list before the event. -/
theorem adom_invoked (s : AEl) (t : String) (cn : Bool) (act : Nat → Act) (r : DSt AEl)
    (h : domEvent (plainOps (V := V)) (aact s act) cn t s = .ok r) :
    ∃ N1 N2, r.2.2.1 = N1 ++ N2 ∧ r.2.1.canceled = (N1 ++ N2).any (cancels (aact s act) cn) ∧
      ∀ e ∈ N1 ++ N2, e ∈ s.ls := by
  obtain ⟨_, N1, N2, h1, _, _, h4, _, _, h7⟩ :=
    domEvent_gen (plainOps (V := V)) (aact s act) cn (fun s' : AEl => ∀ e ∈ s'.ls, e ∈ s.ls)
      (fun s' e hs e' he' => hs e' (List.mem_filter.mp he').1)
      (fun s' m r hs hn => by
        simp only [plainOps, pure, Except.pure, Except.ok.injEq] at hn; subst hn; exact hs)
      t (fun e he => he) h
  refine ⟨N1, N2, h1, h4, ?_⟩
  intro e he
  obtain ⟨s', hs', he'⟩ := h7 e he
  exact hs' e he'

/-- **The handler of the action `passive` cannot cancel the event** (legacy.api.passive,
    legacy.on.modifier.passive; DOM preventDefault with the in passive listener flag). In every
    reachable state of an element with the action `passive`, whatever the runs of its effect, when
    `dispatchEvent` returns false, a listener added by user code (an even callback `2 * l`) that is
    not passive called `preventDefault()`: the handler that `getHandler()` returned never cancels,
    whichever handler is current. -/
theorem passive_action_cannot_cancel (at_ : String) (pre : List AOp)
    (r : AEl × List (List Nat × Bool)) (h : arun (V := V) at_ true AEl.empty pre = .ok r)
    (t : String) (cn : Bool) (act : Nat → Act) (q : AEl × List Nat × Bool)
    (hq : astep (V := V) at_ true r.1 (.dom t cn act) = .ok q) (hf : q.2.2 = false) :
    ∃ l, 2 * l ∈ q.2.1 ∧ cn = true ∧ (act l).prevent = true ∧
      ∃ e ∈ r.1.ls, e.l = 2 * l ∧ e.passive = false := by
  have hi := arun_inv at_ true pre _ r (ainv_empty at_ true) h
  simp only [astep] at hq
  obtain ⟨d, hd, h2⟩ := bind_ok hq
  simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
  obtain ⟨N1, N2, hinv, hcan, hmem⟩ := adom_invoked r.1 t cn act d hd
  simp only [Bool.not_eq_false'] at hf
  rw [hcan] at hf
  obtain ⟨e, he, hc⟩ := List.any_eq_true.mp hf
  simp only [cancels, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hcn, hpv⟩, hpas⟩ := hc
  have hev : e.l % 2 = 0 := by
    cases hm : e.l % 2 with
    | zero => rfl
    | succ k =>
      have hodd : e.l % 2 = 1 := by omega
      obtain ⟨_, _, _, _, _, hp⟩ := hi.2.2.1 e (hmem e he) hodd
      rw [hp] at hpas; cases hpas
  refine ⟨e.l / 2, ?_, hcn, ?_, e, hmem e he, by omega, hpas⟩
  · simp only [hinv]
    have : 2 * (e.l / 2) = e.l := by omega
    rw [this]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  · simp only [aact, hev, ↓reduceIte] at hpv; exact hpv

/-- **The handler of the action `nonpassive` cancels the event** (legacy.api.passive for
    `nonpassive`). In every reachable state of an element with the action `nonpassive` whose
    current handler is `h`, a cancelable DOM event that invokes the action's listener `w`, when `h`
    calls `preventDefault()`, makes `dispatchEvent` return false. -/
theorem nonpassive_action_cancels (at_ : String) (pre : List AOp)
    (r : AEl × List (List Nat × Bool)) (h : arun (V := V) at_ false AEl.empty pre = .ok r)
    (w hh : Nat) (hcur : r.1.cur = some (w, hh)) (t : String) (act : Nat → Act)
    (q : AEl × List Nat × Bool) (hq : astep (V := V) at_ false r.1 (.dom t true act) = .ok q)
    (hw : w ∈ q.2.1) (hpv : (act hh).prevent = true) : q.2.2 = false := by
  have hi := arun_inv at_ false pre _ r (ainv_empty at_ false) h
  simp only [astep] at hq
  obtain ⟨d, hd, h2⟩ := bind_ok hq
  simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
  obtain ⟨N1, N2, hinv, hcan, hmem⟩ := adom_invoked r.1 t true act d hd
  simp only [hinv] at hw
  obtain ⟨e, he, hel⟩ := List.mem_map.mp hw
  have hodd : e.l % 2 = 1 := by rw [hel]; exact (hi.2.2.2.1 w hh hcur).1
  obtain ⟨h', hc', _, _, _, hp⟩ := hi.2.2.1 e (hmem e he) hodd
  simp only [Bool.not_eq_false']
  rw [hcan]
  refine List.any_eq_true.mpr ⟨e, he, ?_⟩
  have hw' : w % 2 = 1 := (hi.2.2.2.1 w hh hcur).1
  have hne : ¬ (e.l % 2 = 0) := by omega
  have hne' : ¬ (w % 2 = 0) := by omega
  simp only [cancels, aact, hne, ↓reduceIte, hcur, hel, hp, Bool.not_false, Bool.and_true, Bool.true_and]
  simp only [hne', ↓reduceIte]
  exact hpv

/-- **A new run of the effect moves the listener to the end** (the reference algorithm of
    legacy.api.passive: a `pre` effect whose teardown removes the listener). In every reachable
    state where the action exists, after a run caused by a change of a signal that `getHandler`
    read, the listener of the action is the last listener of the element, with the new handler. -/
theorem rerun_last (at_ : String) (p : Bool) (pre : List AOp) (r : AEl × List (List Nat × Bool))
    (h : arun (V := V) at_ p AEl.empty pre = .ok r) (w0 h0 hh : Nat) (hcur : r.1.cur = some (w0, h0))
    (q : AEl × List Nat × Bool) (hq : astep (V := V) at_ p r.1 (.rerun hh) = .ok q) :
    ∃ e w, q.1.ls.getLast? = some e ∧ e.l = w ∧ q.1.cur = some (w, hh) ∧ e.t = at_ ∧ e.c = false ∧
      e.passive = p := by
  have hi := arun_inv at_ p pre _ r (ainv_empty at_ p) h
  simp only [astep, hcur] at hq
  simp only [pure, Except.pure, Except.ok.injEq] at hq; subst hq
  dsimp only
  have hfresh : (arem r.1 at_ w0 false).ls.any (·.key == (at_, 2 * (arem r.1 at_ w0 false).runs + 1, false)) = false := by
    cases hk : (arem r.1 at_ w0 false).ls.any (·.key == (at_, 2 * (arem r.1 at_ w0 false).runs + 1, false))
    · rfl
    · obtain ⟨e, he, hek⟩ := List.any_eq_true.mp hk
      simp only [DL.key, beq_iff_eq, Prod.mk.injEq] at hek
      have hm := (List.mem_filter.mp he).1
      have hodd : e.l % 2 = 1 := by rw [hek.2.1]; omega
      have := hi.2.2.2.2 e hm hodd
      simp only [arem] at hek
      omega
  refine ⟨⟨at_, 2 * (arem r.1 at_ w0 false).runs + 1, false, false, p, none, (arem r.1 at_ w0 false).next⟩,
    _, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [aadd, hfresh, Bool.false_eq_true, ↓reduceIte, List.getLast?_append, List.getLast?_singleton]
  rfl

end SvelteElements.CE.R1920BOpts
