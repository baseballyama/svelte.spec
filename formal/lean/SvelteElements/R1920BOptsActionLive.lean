/-
  Annex D.12 (SvelteElements), area "r1920b-opts": the positive half of the actions `passive` and
  `nonpassive` of svelte/legacy (legacy.api.passive, sec-legacy-modifier-functions) over every
  reachable state of `R1920BOptsAction.lean`: while the action exists the element has exactly one
  listener of the action, for the action's type, not capturing, without `once`, with `passive` true
  or false; a DOM event of that type calls it (and so the current handler, `aact`) unless an
  earlier listener stopped the event; after the action is destroyed no DOM event calls a handler.
  The liveness comes from `invoke_live` of `R1920BOptsLive.lean` (DOM inner invoke).
-/
import SvelteElements.R1920BOptsAction
import SvelteElements.R1920BOptsLive

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.R1920BOpts

open SvelteElements.CE.R1920B (OEv)

variable {V : Type}

/-- A dispatch on a plain element only removes listeners (DOM inner invoke step 2.5; its listeners
    make no calls on the element in this model, sec-legacy-modifier-functions). -/
theorem pinvoke_sub (act' : Nat → Act) (cn : Bool) (cl : List DL) (st r : DSt AEl)
    (h : invoke (plainOps (V := V)) act' cn cl st = .ok r) : r.1.ls.Sublist st.1.ls :=
  (invoke_gen (plainOps (V := V)) act' cn (fun s => s.ls.Sublist st.1.ls)
    (fun s e hs => List.filter_sublist.trans hs)
    (fun s m r0 hs hn => by
      simp only [plainOps, pure, Except.pure, Except.ok.injEq] at hn; subst hn; exact hs)
    cl st r (List.Sublist.refl _) h).1

/-- **While the action exists, it has exactly one listener** (legacy.api.passive: the action "adds
    to the node a listener for `type` … with `passive`"; sec-legacy-modifier-functions). In every
    reachable state where the action exists with wrapper `w`, the element has a listener with
    callback `w`, for the action's type, not capturing, without `once`, with `passive` equal to `p`
    (true for `passive`, false for `nonpassive`), and it is the only listener of the action. -/
theorem action_listener_present (at_ : String) (p : Bool) (pre : List AOp)
    (r : AEl × List (List Nat × Bool)) (h : arun (V := V) at_ p AEl.empty pre = .ok r)
    (w hh : Nat) (hcur : r.1.cur = some (w, hh)) :
    ∃ e ∈ r.1.ls, e.l = w ∧ e.t = at_ ∧ e.c = false ∧ e.once = false ∧ e.passive = p ∧
      ∀ e' ∈ r.1.ls, e'.l % 2 = 1 → e' = e := by
  obtain ⟨h1, _, h3, h4, _⟩ := arun_inv at_ p pre _ r (ainv_empty at_ p) h
  obtain ⟨hodd, _, e, he, hel⟩ := h4 w hh hcur
  obtain ⟨_, _, ht, hcc, ho, hp⟩ := h3 e he (by rw [hel]; exact hodd)
  refine ⟨e, he, hel, ht, hcc, ho, hp, ?_⟩
  intro e' he' hodd'
  obtain ⟨_, hc', ht', hcc', _, _⟩ := h3 e' he' hodd'
  rw [hcur] at hc'
  simp only [Option.some.injEq, Prod.mk.injEq] at hc'
  exact key_inj _ h1 e' he' e he (by simp [DL.key, ht, ht', hcc, hcc', hel, ← hc'.1])

/-- **After the action is destroyed, no handler is called** (legacy.api.passive: the listener is
    removed when the action is destroyed). In every reachable state where the action does not
    exist (before its creation or after its destruction), a DOM event calls only listeners added
    by user code (even callbacks). -/
theorem destroyed_not_called (at_ : String) (p : Bool) (pre : List AOp)
    (r : AEl × List (List Nat × Bool)) (h : arun (V := V) at_ p AEl.empty pre = .ok r)
    (hcur : r.1.cur = none) (t : String) (cn : Bool) (act : Nat → Act)
    (q : AEl × List Nat × Bool) (hq : astep (V := V) at_ p r.1 (.dom t cn act) = .ok q) :
    ∀ x ∈ q.2.1, x % 2 = 0 := by
  have hi := arun_inv at_ p pre _ r (ainv_empty at_ p) h
  simp only [astep] at hq
  obtain ⟨d, hd, h2⟩ := bind_ok hq
  simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
  obtain ⟨N1, N2, hinv, _, hmem⟩ := adom_invoked r.1 t cn act d hd
  intro x hx
  simp only [hinv] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  cases hm : e.l % 2 with
  | zero => rfl
  | succ k =>
    obtain ⟨_, hc, _⟩ := hi.2.2.1 e (hmem e he) (by omega)
    rw [hcur] at hc; cases hc

/-- **A DOM event of the action's type calls the action's listener** (legacy.api.passive: "a
    listener for `type` that calls the function returned by `getHandler()`"; DOM inner invoke steps
    2.1 and 2.11, invoke step 4). In every reachable state where the action exists with wrapper `w`
    (whose callback does what the current handler does, `aact`), a DOM event of the action's type
    calls `w`, unless a capturing listener stopped propagation or a listener added before the
    action's listener stopped immediate propagation. Every listener called is a listener of the
    element. -/
theorem action_listener_called (at_ : String) (p : Bool) (pre : List AOp)
    (r : AEl × List (List Nat × Bool)) (h : arun (V := V) at_ p AEl.empty pre = .ok r)
    (w hh : Nat) (hcur : r.1.cur = some (w, hh)) (cn : Bool) (act : Nat → Act)
    (q : AEl × List Nat × Bool) (hq : astep (V := V) at_ p r.1 (.dom at_ cn act) = .ok q) :
    ∃ N : List DL, q.2.1 = N.map (·.l) ∧ (∀ x ∈ N, x ∈ r.1.ls) ∧
      (w ∈ q.2.1 ∨
       (∃ e' ∈ N, e'.c = true ∧ stops (aact r.1 act) e' = true) ∨
       (∃ e' ∈ N, (aact r.1 act e'.l).stopImm = true ∧
         ∀ e ∈ r.1.ls, e.l = w → [e', e].Sublist r.1.ls)) := by
  have hi := arun_inv at_ p pre _ r (ainv_empty at_ p) h
  have hw : w % 2 = 1 := (hi.2.2.2.1 w hh hcur).1
  obtain ⟨e, he, hel, het, hec, _, _, huniq⟩ := action_listener_present at_ p pre r h w hh hcur
  simp only [astep] at hq
  obtain ⟨d, hd, h2⟩ := bind_ok hq
  simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
  obtain ⟨N1, N2, hinv, _, hmem⟩ := adom_invoked r.1 at_ cn act d hd
  refine ⟨d.2.2.1, rfl, fun x hx => hmem x (by rw [← hinv]; exact hx), ?_⟩
  let J : AEl → Prop := fun s => e ∈ s.ls
  have hdrop : ∀ s e', e' ≠ e → J s → J ((plainOps (V := V)).drop s e') := by
    intro s e' hne hs
    show e ∈ s.ls.filter (· != e')
    exact List.mem_filter.mpr ⟨hs, bne_iff_ne.mpr (fun hh => hne hh.symm)⟩
  have hnest : ∀ s m r0, J s → (plainOps (V := V)).nested s ((aact r.1 act) m).ops = .ok r0 →
      J r0.1 := by
    intro s m r0 hs hn
    simp only [plainOps, pure, Except.pure, Except.ok.injEq] at hn; subst hn; exact hs
  have hnd : r.1.ls.Nodup := nodup_of_map DL.key _ hi.1
  unfold domEvent at hd
  obtain ⟨r1, h1, h3⟩ := bind_ok hd
  have hsub1 : r1.1.ls.Sublist r.1.ls := pinvoke_sub (aact r.1 act) cn _ _ r1 h1
  obtain ⟨_, N, hN, hsN, _, hst, _, _⟩ := invoke_gen (plainOps (V := V)) (aact r.1 act) cn
    (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ _ r1 trivial h1
  simp only [List.nil_append] at hN
  have hJ1 : J r1.1 := invoke_ind (plainOps (V := V)) (aact r.1 act) cn (fun s _ => J s)
    (r.1.ls.filter fun e => e.t == at_ && e.c)
    (fun s inv e' r0 he' hs _ hn => by
      have hne : e' ≠ e := by
        intro hh; subst hh
        have := (List.mem_filter.mp he').2; simp [hec] at this
      have hJd : J (if e'.once then (plainOps (V := V)).drop s e' else s) := by
        split
        · exact hdrop s e' hne hs
        · exact hs
      exact hnest _ e'.l r0 hJd hn) _ _ r1 (fun x hx => hx) he h1
  split at h3
  · next hstop =>
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    right; left
    have hany : N.any (stops (aact r.1 act)) = true := by rw [hst] at hstop; simpa using hstop
    obtain ⟨e', he', hs'⟩ := List.any_eq_true.mp hany
    refine ⟨e', by rw [hN]; exact he', ?_, hs'⟩
    have := (List.mem_filter.mp (hsN.subset he')).2; simp at this; exact this.2
  · next hstop =>
    have hecl : e ∈ r1.1.ls.filter (fun e => e.t == at_ && !e.c) :=
      List.mem_filter.mpr ⟨hJ1, by simp [het, hec]⟩
    obtain ⟨B, hB, hor⟩ := invoke_live (plainOps (V := V)) (aact r.1 act) cn e J (fun s hs => hs)
      hdrop hnest _ _ d hecl (List.Nodup.sublist (List.filter_sublist.trans hsub1) hnd) hJ1 h3
    rcases hor with h' | ⟨e', h1', h2', h3'⟩
    · left
      exact List.mem_map.mpr ⟨e, by rw [hB]; exact List.mem_append_right _ h', hel⟩
    · right; right
      refine ⟨e', by rw [hB]; exact List.mem_append_right _ h1', h2', ?_⟩
      intro e2 he2 hel2
      have : e2 = e := huniq e2 he2 (by rw [hel2]; exact hw)
      subst this
      exact h3'.trans (List.filter_sublist.trans hsub1)

end SvelteElements.CE.R1920BOpts
