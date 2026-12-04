/-
  Annex D.12 (SvelteElements), area "r1920b-opts": DOM events of the runs of `R1920BOpts.lean`
  (sec-annex-d-elements-r1920b-opts), over every reachable state: which listeners a DOM event
  invokes, when `dispatchEvent` returns false (passive listeners cannot cancel, legacy.api.passive,
  legacy.on.modifier.passive), that a listener whose signal was aborted is not invoked
  (ce.event.dom-listener with DOM's AbortSignal), that a `once` listener is removed exactly when it
  is invoked (also when an earlier listener stops the event), and what `stopPropagation()` and
  `stopImmediatePropagation()` do at the target. Properties of DOM dispatch (an external standard,
  transcribed in `R1920BOpts.lean`) are first proved for any element (`DomOps`), then for the host.
-/
import SvelteElements.R1920BOptsComp

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.R1920BOpts

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.R19
open SvelteElements.CE.R1920B (OEv)

variable {V : Type}

/-! ## Dispatch on any element -/

section
variable {σ : Type} (D : DomOps σ V) (act : Nat → Act) (cn : Bool)

/-- Whether a listener stops the propagation of the event when it runs (DOM stopPropagation and
    stopImmediatePropagation, inner invoke step 2.11, invoke step 4; ce.event.dom-listener). -/
def stops (act : Nat → Act) (e : DL) : Bool := (act e.l).stop || (act e.l).stopImm

/-- Whether a listener cancels the event when it runs (DOM preventDefault with the canceled flag and
    the in passive listener flag). -/
def cancels (act : Nat → Act) (cn : Bool) (e : DL) : Bool := cn && (act e.l).prevent && !e.passive

/-- What `invoke` does, for any element and any property `I` of its states that removals and the
    calls of listeners keep: the listeners invoked are a sublist `N` of the clone, the canceled flag
    is set by a listener of `N` that cancels, the stop propagation flag by one that stops, only the
    last listener of `N` may stop immediate propagation, and each listener of `N` was in the list
    of the element, in a state satisfying `I`, when it was invoked (DOM inner invoke steps 2.1, 2.5,
    2.9 to 2.11). -/
theorem invoke_gen (I : σ → Prop) (hdrop : ∀ s e, I s → I (D.drop s e))
    (hnest : ∀ s m r, I s → D.nested s (act m).ops = .ok r → I r.1) :
    ∀ (cl : List DL) (st r : DSt σ), I st.1 → invoke D act cn cl st = .ok r →
      I r.1 ∧ ∃ N, r.2.2.1 = st.2.2.1 ++ N ∧ N.Sublist cl ∧
        r.2.1.canceled = (st.2.1.canceled || N.any (cancels act cn)) ∧
        r.2.1.stop = (st.2.1.stop || N.any (stops act)) ∧
        (∀ A e B, N = A ++ e :: B → (act e.l).stopImm = true → B = []) ∧
        (∀ e ∈ N, ∃ s', I s' ∧ e ∈ D.ls s')
  | [], st, r, hI, h => by
    simp only [invoke, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨hI, [], by simp, List.Sublist.slnil, by simp, by simp, by simp, by simp⟩
  | e :: es, (s, f, inv, tr), r, hI, h => by
    simp only [invoke] at h
    split at h
    · next hc =>
      obtain ⟨p, hp, h2⟩ := bind_ok h
      have hI0 : I (if e.once then D.drop s e else s) := by
        split
        · exact hdrop s e hI
        · exact hI
      have hI1 := hnest _ e.l p hI0 hp
      have hpres : ∃ s', I s' ∧ e ∈ D.ls s' := ⟨s, hI, List.contains_iff_mem.mp hc⟩
      split at h2
      · next himm =>
        simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
        refine ⟨hI1, [e], rfl, List.cons_sublist_cons.mpr (List.nil_sublist _), ?_, ?_, ?_, ?_⟩
        · simp [cancels, Bool.and_assoc]
        · simp [stops, himm]
        · intro A e' B hN _
          cases A with
          | nil => simp at hN; exact hN.2
          | cons a A => simp at hN
        · intro e' he'; simp at he'; subst he'; exact hpres
      · next himm =>
        obtain ⟨hIr, N, hN, hsub, hcan, hstop, himmN, hpN⟩ :=
          invoke_gen I hdrop hnest es _ r hI1 h2
        refine ⟨hIr, e :: N, by simpa using hN, List.cons_sublist_cons.mpr hsub, ?_, ?_, ?_, ?_⟩
        · rw [hcan]; simp [cancels, Bool.or_assoc, Bool.and_assoc]
        · rw [hstop]; simp [stops, Bool.or_assoc]
        · intro A e' B hA hi
          cases A with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hA
            obtain ⟨rfl, rfl⟩ := hA
            simp at himm; rw [himm] at hi; cases hi
          | cons a A =>
            simp only [List.cons_append, List.cons.injEq] at hA
            exact himmN A e' B hA.2 hi
        · intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact hpres
          · exact hpN e' he'
    · obtain ⟨hIr, N, hN, hsub, hcan, hstop, himmN, hpN⟩ := invoke_gen I hdrop hnest es _ r hI h
      exact ⟨hIr, N, hN, List.Sublist.cons _ hsub, hcan, hstop, himmN, hpN⟩

/-- What a DOM event at the target does, for any element: the listeners invoked are capturing
    listeners of the type (`N1`) and then non-capturing listeners of the type (`N2`); `dispatchEvent`
    returns false exactly when one of them cancels; when a capturing listener stops propagation, no
    non-capturing listener is invoked (invoke step 4); only the last listener invoked may stop
    immediate propagation; each was in the list of the element when it was invoked. -/
theorem domEvent_gen (I : σ → Prop) (hdrop : ∀ s e, I s → I (D.drop s e))
    (hnest : ∀ s m r, I s → D.nested s (act m).ops = .ok r → I r.1) (t : String) {s : σ}
    {r : DSt σ} (hI : I s) (h : domEvent D act cn t s = .ok r) :
    I r.1 ∧ ∃ N1 N2, r.2.2.1 = N1 ++ N2 ∧ (∀ e ∈ N1, e.t = t ∧ e.c = true) ∧
      (∀ e ∈ N2, e.t = t ∧ e.c = false) ∧
      r.2.1.canceled = (N1 ++ N2).any (cancels act cn) ∧
      (N1.any (stops act) = true → N2 = []) ∧
      (∀ A e B, N1 ++ N2 = A ++ e :: B → (act e.l).stopImm = true → B = []) ∧
      (∀ e ∈ N1 ++ N2, ∃ s', I s' ∧ e ∈ D.ls s') := by
  unfold domEvent at h
  obtain ⟨r1, h1, h2⟩ := bind_ok h
  obtain ⟨hI1, N1, hN1, hs1, hc1, hst1, him1, hp1⟩ := invoke_gen D act cn I hdrop hnest _ _ r1 hI h1
  simp only [List.nil_append] at hN1
  have hN1t : ∀ e ∈ N1, e.t = t ∧ e.c = true := by
    intro e he
    have := (List.mem_filter.mp (hs1.subset he)).2
    simpa using this
  split at h2
  · next hstop =>
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    refine ⟨hI1, N1, [], by simpa using hN1, hN1t, by simp, by simpa using hc1, fun _ => rfl,
      by simpa using him1, by simpa using hp1⟩
  · next hstop =>
    obtain ⟨hIr, N2, hN2, hs2, hc2, hst2, him2, hp2⟩ := invoke_gen D act cn I hdrop hnest _ _ r hI1 h2
    have hstop' : N1.any (stops act) = false := by
      simp only [Bool.not_eq_true] at hstop; rw [hst1] at hstop; simpa using hstop
    refine ⟨hIr, N1, N2, by rw [hN2, hN1], hN1t, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      have := (List.mem_filter.mp (hs2.subset he)).2
      simpa using this
    · rw [hc2, hc1]; simp [List.any_append]
    · intro hh; rw [hstop'] at hh; cases hh
    · intro A e B hA hi
      rcases List.append_eq_append_iff.mp hA with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
      · -- e is in N2
        exact him2 as e B h2 hi
      · -- e is in N1
        cases bs with
        | nil => simp at h2; exact him2 [] e B (by simpa using h2.symm) hi
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨hb, _⟩ := h2
          subst hb
          exfalso
          have : N1.any (stops act) = true := by
            rw [h1]; simp [stops, hi]
          rw [hstop'] at this; cases this
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hp1 e he
      · exact hp2 e he

end

/-! ## The listeners of the host come from the additions of the program -/

/-- An addition of the program `os` that the listener `e` comes from: `addEventListener` with its
    options (`addOpts`), or, without options, `addEventListener(t, l, { capture })` of the program or
    of a listener of a DOM event of the program (DOM add an event listener steps 4 and 6). -/
def Adds (os : List (POp V)) (e : DL) : Prop :=
  POp.addOpts e.t e.l e.c e.once e.passive e.sig ∈ os ∨
  (e.once = false ∧ e.passive = false ∧ e.sig = none ∧
    (POp.op (.add e.t e.l e.c) ∈ os ∨
      ∃ t cn act m, POp.domFire t cn act ∈ os ∧ NOp.add e.t e.l e.c ∈ (act m).ops))

/-- The reachability invariant (sec-annex-d-elements-r1920b-opts; sec-host-addeventlistener step
    3, DOM add an event listener steps 2 and 7): `Inv`, every listener comes from an addition of
    `ps`, and every signal aborted by `ps` is aborted. -/
def Reach (ps : List (POp V)) (s : PHost V) : Prop :=
  Inv s ∧ (∀ e ∈ s.ls, Adds ps e) ∧ (∀ k, POp.abort k ∈ ps → k ∈ s.aborted)

theorem adds_mono {ps qs : List (POp V)} (hq : ∀ o ∈ ps, o ∈ qs) {e : DL} (h : Adds ps e) :
    Adds qs e := by
  rcases h with h | ⟨a, b, c, h | ⟨t, cn, act, m, hm, hn⟩⟩
  · exact Or.inl (hq _ h)
  · exact Or.inr ⟨a, b, c, Or.inl (hq _ h)⟩
  · exact Or.inr ⟨a, b, c, Or.inr ⟨t, cn, act, m, hq _ hm, hn⟩⟩

section
variable {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool}

theorem hadd_ls {s s' : PHost V} {t : String} {l : Nat} {c once p : Bool} {sig : Option Nat}
    (h : hadd C O tpl css s t l c once p sig = .ok s') :
    ∀ e ∈ s'.ls, e ∈ s.ls ∨ (e.t = t ∧ e.l = l ∧ e.c = c ∧ e.once = once ∧ e.passive = p ∧ e.sig = sig) := by
  obtain ⟨x', _, hc⟩ := hadd_ok h
  rcases hc with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact fun e he => Or.inl he
  · exact fun e he => Or.inl he
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Or.inl he
    · simp at he; subst he; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hrem_ls {s s' : PHost V} {t : String} {l : Nat} {c : Bool}
    (h : hrem C O tpl css s t l c = .ok s') : ∀ e ∈ s'.ls, e ∈ s.ls := by
  obtain ⟨x', _, rfl⟩ := hrem_ok h
  intro e he; exact (List.mem_filter.mp he).1

theorem nrun_ls (ps : List (POp V)) (ops : List NOp)
    (hops : ∀ t l c, NOp.add t l c ∈ ops → ∀ e : DL, e.t = t → e.l = l → e.c = c → e.once = false →
      e.passive = false → e.sig = none → Adds ps e) :
    ∀ (s : PHost V) (r : PHost V × List OEv), Reach ps s → nrun C O tpl css s ops = .ok r →
      Reach ps r.1 := by
  induction ops with
  | nil =>
    intro s r hR h
    simp only [nrun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hR
  | cons o os ih =>
    intro s r hR h
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    have hR1 : Reach ps p.1 := by
      have hm := nstep_mono hR.1 hp
      refine ⟨hm.1, ?_, fun k hk => hm.2.2 k (hR.2.2 k hk)⟩
      cases o with
      | add t l c =>
        simp only [nstep] at hp
        obtain ⟨s', hs, h4⟩ := bind_ok hp
        simp only [pure, Except.pure, Except.ok.injEq] at h4; subst h4
        intro e he
        rcases hadd_ls hs e he with he | ⟨h1, h2, h3, h4, h5, h6⟩
        · exact hR.2.1 e he
        · exact hops t l c (List.mem_cons_self) e h1 h2 h3 h4 h5 h6
      | remove t l c =>
        simp only [nstep] at hp
        obtain ⟨s', hs, h4⟩ := bind_ok hp
        simp only [pure, Except.pure, Except.ok.injEq] at h4; subst h4
        intro e he; exact hR.2.1 e (hrem_ls hs e he)
    exact ih (fun t l c hm => hops t l c (List.mem_cons_of_mem _ hm)) p.1 q hR1 hq

/-- `Reach` is kept by DOM events: the listeners that the listeners of the event add come from the
    DOM event of the program. -/
theorem domEvent_reach (ps : List (POp V)) (t : String) (cn : Bool) (act : Nat → Act)
    (hin : POp.domFire t cn act ∈ ps) {s : PHost V} {r : DSt (PHost V)} (hR : Reach ps s)
    (h : domEvent (hostOps C O tpl css) act cn t s = .ok r) :
    Reach ps r.1 ∧ ∃ N1 N2, r.2.2.1 = N1 ++ N2 ∧ (∀ e ∈ N1, e.t = t ∧ e.c = true) ∧
      (∀ e ∈ N2, e.t = t ∧ e.c = false) ∧
      r.2.1.canceled = (N1 ++ N2).any (cancels act cn) ∧
      (N1.any (stops act) = true → N2 = []) ∧
      (∀ A e B, N1 ++ N2 = A ++ e :: B → (act e.l).stopImm = true → B = []) ∧
      (∀ e ∈ N1 ++ N2, ∃ s', Reach ps s' ∧ s.next ≤ s'.next ∧ e ∈ s'.ls ∧
        ∀ j ∈ s.aborted, j ∈ s'.aborted) := by
  have hdrop : ∀ (s0 : PHost V) e, (Reach ps s0 ∧ Mono s s0) →
      (Reach ps ((hostOps C O tpl css).drop s0 e) ∧ Mono s ((hostOps C O tpl css).drop s0 e)) := by
    intro s0 e ⟨hR0, hM0⟩
    obtain ⟨a, b, c⟩ := dropE_inv e hR0.1
    refine ⟨⟨a, ?_, ?_⟩, ⟨a, ?_, ?_⟩⟩
    · intro e' he'; exact hR0.2.1 e' (List.mem_filter.mp he').1
    · intro k hk; show k ∈ (dropE s0 e).aborted; rw [c]; exact hR0.2.2 k hk
    · show s.next ≤ (dropE s0 e).next; rw [b]; exact hM0.2.1
    · intro j hj; show j ∈ (dropE s0 e).aborted; rw [c]; exact hM0.2.2 j hj
  have hnest : ∀ (s0 : PHost V) m r0, (Reach ps s0 ∧ Mono s s0) →
      (hostOps C O tpl css).nested s0 (act m).ops = .ok r0 → (Reach ps r0.1 ∧ Mono s r0.1) := by
    intro s0 m r0 ⟨hR0, hM0⟩ hn
    refine ⟨nrun_ls ps (act m).ops ?_ s0 r0 hR0 hn, hM0.trans (nrun_mono _ _ r0 hR0.1 hn)⟩
    intro t' l c hm e h1 h2 h3 h4 h5 h6
    exact Or.inr ⟨h4, h5, h6, Or.inr ⟨t, cn, act, m, hin, by rw [h1, h2, h3]; exact hm⟩⟩
  obtain ⟨⟨hRr, _⟩, N1, N2, h1, h2, h3, h4, h5, h6, h7⟩ :=
    domEvent_gen (hostOps C O tpl css) act cn (fun s0 => Reach ps s0 ∧ Mono s s0) hdrop hnest t
      ⟨hR, Mono.refl hR.1⟩ h
  refine ⟨hRr, N1, N2, h1, h2, h3, h4, h5, h6, ?_⟩
  intro e he
  obtain ⟨s', ⟨hR', hM'⟩, he'⟩ := h7 e he
  exact ⟨s', hR', hM'.2.1, he', hM'.2.2⟩

theorem reach_snoc (ps : List (POp V)) (o : POp V) (ho : ∀ k, o ≠ .abort k) {s : PHost V}
    (h : Reach ps s) : Reach (ps ++ [o]) s := by
  refine ⟨h.1, fun e he => adds_mono (fun o' h' => List.mem_append_left _ h') (h.2.1 e he), ?_⟩
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · exact h.2.2 k hk
  · simp at hk; exact absurd hk.symm (ho k)

theorem pstep_reach (ps : List (POp V)) (o : POp V) {s : PHost V}
    {r : PHost V × List OEv × PRes} (hR : Reach ps s) (h : pstep C O tpl css s o = .ok r) :
    Reach (ps ++ [o]) r.1 := by
  have hm := pstep_mono hR.1 h
  have hin : o ∈ ps ++ [o] := List.mem_append_right _ List.mem_cons_self
  have hold : ∀ e, Adds ps e → Adds (ps ++ [o]) e :=
    fun e he => adds_mono (fun o' h' => List.mem_append_left _ h') he
  have hab : ∀ k, POp.abort k ∈ ps → k ∈ r.1.aborted := fun k hk => hm.2.2 k (hR.2.2 k hk)
  have hab' : (∀ k, o ≠ .abort k) → ∀ k, POp.abort k ∈ ps ++ [o] → k ∈ r.1.aborted := by
    intro ho k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hab k hk
    · simp at hk; exact absurd hk.symm (ho k)
  cases o with
  | op x =>
    have ho : ∀ k, POp.op (V := V) x ≠ .abort k := by intro k h; cases h
    cases x with
    | add t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      refine ⟨hm.1, ?_, hab' ho⟩
      intro e he
      rcases hadd_ls hs e he with he | ⟨h1, h2, h3, h4, h5, h6⟩
      · exact hold e (hR.2.1 e he)
      · exact Or.inr ⟨h4, h5, h6, Or.inl (by rw [h1, h2, h3]; exact hin)⟩
    | remove t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      exact ⟨hm.1, fun e he => hold e (hR.2.1 e (hrem_ls hs e he)), hab' ho⟩
    | _ =>
      simp only [pstep] at h
      obtain ⟨x', hx, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      exact ⟨hm.1, fun e he => hold e (hR.2.1 e he), hab' ho⟩
  | addOpts t l c once p sig =>
    simp only [pstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    refine ⟨hm.1, ?_, hab' (by intro k h; cases h)⟩
    intro e he
    rcases hadd_ls hs e he with he | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact hold e (hR.2.1 e he)
    · exact Or.inl (by rw [h1, h2, h3, h4, h5, h6]; exact hin)
  | abort k =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨hm.1, ?_, ?_⟩
    · intro e he
      unfold abortK at he
      split at he
      · exact hold e (hR.2.1 e he)
      · exact hold e (hR.2.1 e (List.mem_filter.mp he).1)
    · intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hab j hj
      · simp at hj; subst hj; exact (abortK_inv _ hR.1).2.2.1
  | domFire t cn act =>
    simp only [pstep] at h
    obtain ⟨q, hq, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    exact (domEvent_reach (ps ++ [.domFire t cn act]) t cn act hin
      (reach_snoc ps _ (by intro k h; cases h) hR) hq).1
  | compFire t =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact reach_snoc ps _ (by intro k h; cases h) hR

theorem prun_reach :
    ∀ (os ps : List (POp V)) (s : PHost V) (acc : List OEv) (r : PHost V × List OEv × List PRes),
      Reach ps s → prun C O tpl css s acc os = .ok r → Reach (ps ++ os) r.1
  | [], ps, s, acc, r, hR, h => by
    simp only [prun, pure, Except.pure, Except.ok.injEq] at h; subst h; simpa using hR
  | o :: os, ps, s, acc, r, hR, h => by
    obtain ⟨p, q, hp, hq', rfl⟩ := prun_cons_ok h
    have := prun_reach os (ps ++ [o]) p.1 _ q (pstep_reach ps o hR hp) hq'
    simpa using this

theorem reach_new (cfg : ShadowCfg) (st : Bool) : Reach ([] : List (POp V)) (PHost.new cfg st) :=
  ⟨Inv.new cfg st, by simp [PHost.new], by simp⟩

/-! ## DOM events in every reachable state -/

/-- **A DOM event in a reachable state** ([DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)
    at the target, [inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke),
    ce.event.dom-listener, sec-host-addeventlistener step 3). For every program `pre` from a new
    element and a DOM event of type `t` after it: the listeners called are capturing listeners of
    the type and then non-capturing ones; `dispatchEvent` returns false exactly when the event is
    cancelable and an invoked listener that is not passive calls `preventDefault()`; a capturing
    listener that stops propagation leaves no non-capturing listener invoked; only the last
    listener invoked may stop immediate propagation; and every listener invoked comes from an
    addition of the program (with its options) and has no signal that `pre` aborted. -/
theorem opts_dom_event (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q) :
    ∃ N1 N2 : List DL, q.2.2.1 = (N1 ++ N2).map (·.l) ∧
      (q.2.2.2 = false ↔ ∃ e ∈ N1 ++ N2, cn = true ∧ (act e.l).prevent = true ∧ e.passive = false) ∧
      (∀ e ∈ N1, e.t = t ∧ e.c = true) ∧ (∀ e ∈ N2, e.t = t ∧ e.c = false) ∧
      ((∃ e ∈ N1, (act e.l).stop = true ∨ (act e.l).stopImm = true) → N2 = []) ∧
      (∀ A e B, N1 ++ N2 = A ++ e :: B → (act e.l).stopImm = true → B = []) ∧
      (∀ e ∈ N1 ++ N2, Adds (pre ++ [.domFire t cn act]) e ∧ ∀ k, POp.abort k ∈ pre → e.sig ≠ some k) := by
  have hR0 : Reach pre r.1 := by
    have := prun_reach (C := C) (O := O) (tpl := tpl) (css := css) pre [] _ [] r (reach_new cfg st) h
    simpa using this
  have hR := reach_snoc pre (.domFire t cn act) (by intro k h; cases h) hR0
  simp only [pstep] at hq
  obtain ⟨d, hd, h2⟩ := bind_ok hq
  simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
  obtain ⟨_, N1, N2, h1, h2, h3, h4, h5, h6, h7⟩ :=
    domEvent_reach (C := C) (O := O) (tpl := tpl) (css := css) (pre ++ [.domFire t cn act]) t cn act
      (List.mem_append_right _ List.mem_cons_self) hR hd
  refine ⟨N1, N2, by simp [h1], ?_, h2, h3, ?_, h6, ?_⟩
  · rw [h4]
    constructor
    · intro hb
      have : (N1 ++ N2).any (cancels act cn) = true := by
        cases hc : (N1 ++ N2).any (cancels act cn)
        · rw [hc] at hb; cases hb
        · rfl
      obtain ⟨e, he, hc⟩ := List.any_eq_true.mp this
      simp only [cancels, Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨e, he, hc.1.1, hc.1.2, hc.2⟩
    · rintro ⟨e, he, h1, h2, h3⟩
      have : (N1 ++ N2).any (cancels act cn) = true :=
        List.any_eq_true.mpr ⟨e, he, by simp [cancels, h1, h2, h3]⟩
      simp [this]
  · rintro ⟨e, he, hs⟩
    apply h5
    exact List.any_eq_true.mpr ⟨e, he, by simp [stops]; exact hs⟩
  · intro e he
    obtain ⟨s', hR', _, he', hab⟩ := h7 e he
    refine ⟨hR'.2.1 e he', ?_⟩
    intro k hk hsig
    have h5' := hR'.1.2.2.2.2 e he'
    rw [hsig] at h5'
    simp [sigAborted] at h5'
    exact h5' (hab k (hR0.2.2 k hk))

/-- **A passive listener cannot cancel** (legacy.api.passive, legacy.on.modifier.passive; DOM
    preventDefault with the in passive listener flag, add an event listener step 4). When every
    addition in the program of a listener that calls `preventDefault()` in this event was made with
    `passive: true`, `dispatchEvent` returns true. -/
theorem passive_cannot_cancel (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q)
    (hp : ∀ e, Adds (pre ++ [.domFire t cn act]) e → (act e.l).prevent = true → e.passive = true) :
    q.2.2.2 = true := by
  obtain ⟨N1, N2, _, hc, _, _, _, _, hadd⟩ := opts_dom_event cfg st pre r h t cn act q hq
  cases hb : q.2.2.2 with
  | true => rfl
  | false =>
    obtain ⟨e, he, _, hpv, hpas⟩ := hc.mp hb
    have := hp e (hadd e he).1 hpv
    rw [hpas] at this; cases this

/-- **A non-passive listener cancels** (legacy.api.passive for `nonpassive`,
    legacy.on.modifier.nonpassive; DOM preventDefault). When listener `l` is called by a cancelable
    DOM event and calls `preventDefault()` there, and every addition of `l` in the program was made
    without `passive: true`, `dispatchEvent` returns false. -/
theorem nonpassive_cancels (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t true act) = .ok q) (l : Nat) (hl : l ∈ q.2.2.1)
    (hpv : (act l).prevent = true)
    (hnp : ∀ e, Adds (pre ++ [.domFire t true act]) e → e.l = l → e.passive = false) :
    q.2.2.2 = false := by
  obtain ⟨N1, N2, hcalls, hc, _, _, _, _, hadd⟩ := opts_dom_event cfg st pre r h t true act q hq
  rw [hcalls] at hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  exact hc.mpr ⟨e, he, rfl, hpv, hnp e (hadd e he).1 rfl⟩

/-- **A listener of an aborted signal is not called by DOM events** (ce.event.dom-listener with DOM
    add an event listener steps 2 and 7 and signal abort). When the program aborted signal `k` and
    every addition of `l` for `t` in the program (before or after the abort) was made with signal
    `k`, no later DOM event of type `t` calls `l`. Component events still call it
    (`opts_added_after_called`). -/
theorem aborted_not_called (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q) (k l : Nat) (hk : POp.abort k ∈ pre)
    (hs : ∀ e, Adds (pre ++ [.domFire t cn act]) e → e.l = l → e.t = t → e.sig = some k) :
    l ∉ q.2.2.1 := by
  obtain ⟨N1, N2, hcalls, _, h1, h2, _, _, hadd⟩ := opts_dom_event cfg st pre r h t cn act q hq
  rw [hcalls]
  intro hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  have het : e.t = t := by
    rcases List.mem_append.mp he with he | he
    · exact (h1 e he).1
    · exact (h2 e he).1
  exact (hadd e he).2 k hk (hs e (hadd e he).1 rfl het)

/-! ## `once` listeners are removed exactly when invoked -/

theorem nstep_keep (e : DL) {s : PHost V} {o : NOp} {r : PHost V × List OEv}
    (ho : o ≠ .remove e.t e.l e.c) (hu : e.uid < s.next) (h : nstep C O tpl css s o = .ok r) :
    (e ∈ r.1.ls ↔ e ∈ s.ls) ∧ e.uid < r.1.next := by
  cases o with
  | add t l c =>
    simp only [nstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨x', _, hc⟩ := hadd_ok hs
    rcases hc with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨Iff.rfl, hu⟩
    · exact ⟨Iff.rfl, hu⟩
    · refine ⟨?_, Nat.lt_succ_of_lt hu⟩
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | h)
        · exact h
        · subst h; exact absurd hu (Nat.lt_irrefl _)
      · exact Or.inl
  | remove t l c =>
    simp only [nstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨x', _, rfl⟩ := hrem_ok hs
    refine ⟨?_, hu⟩
    simp only [List.mem_filter]
    constructor
    · exact fun h => h.1
    · intro h; refine ⟨h, ?_⟩
      simp only [DL.key, bne_iff_ne, ne_eq]
      intro hk
      simp only [Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      exact ho rfl

theorem nrun_keep (e : DL) : ∀ (ops : List NOp) (s : PHost V) (r : PHost V × List OEv),
    (∀ c, NOp.remove e.t e.l c ∉ ops) → e.uid < s.next → nrun C O tpl css s ops = .ok r →
    (e ∈ r.1.ls ↔ e ∈ s.ls) ∧ e.uid < r.1.next
  | [], s, r, _, hu, h => by
    simp only [nrun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨Iff.rfl, hu⟩
  | o :: os, s, r, hops, hu, h => by
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    obtain ⟨k1, u1⟩ := nstep_keep e (by intro h; exact hops e.c (by rw [h]; exact List.mem_cons_self)) hu hp
    obtain ⟨k2, u2⟩ := nrun_keep e os p.1 q (fun c hc => hops c (List.mem_cons_of_mem _ hc)) u1 hq
    exact ⟨k2.trans k1, u2⟩

/-- The invariant of a dispatch for one listener object `e` that no listener of the event removes
    with `removeEventListener`: `e` is in the list exactly when it is not an invoked `once`
    listener. -/
theorem invoke_once (e : DL) (act : Nat → Act) (cn : Bool) (hops : ∀ m c, NOp.remove e.t e.l c ∉ (act m).ops) :
    ∀ (cl : List DL) (st r : DSt (PHost V)),
      (e ∈ st.1.ls ↔ ¬(e ∈ st.2.2.1 ∧ e.once = true)) → e.uid < st.1.next →
      invoke (hostOps C O tpl css) act cn cl st = .ok r →
      (e ∈ r.1.ls ↔ ¬(e ∈ r.2.2.1 ∧ e.once = true)) ∧ e.uid < r.1.next
  | [], st, r, hP, hu, h => by
    simp only [invoke, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨hP, hu⟩
  | e' :: es, (s, f, inv, tr), r, hP, hu, h => by
    simp only [invoke] at h
    split at h
    · obtain ⟨p, hp, h2⟩ := bind_ok h
      have hP1 : (e ∈ (if e'.once then dropE s e' else s).ls ↔ ¬(e ∈ inv ++ [e'] ∧ e.once = true)) ∧
          e.uid < (if e'.once then dropE s e' else s).next := by
        by_cases hee : e' = e
        · subst hee
          split
          · next ho =>
            refine ⟨?_, hu⟩
            simp [dropE, ho]
          · next ho =>
            refine ⟨?_, hu⟩
            simp only [Bool.not_eq_true] at ho
            simp [ho]
            exact (List.contains_iff_mem.mp (by assumption))
        · have hm : e ∈ inv ++ [e'] ↔ e ∈ inv := by simp; intro h; exact absurd h.symm hee
          split
          · refine ⟨?_, hu⟩
            simp only [dropE, List.mem_filter, bne_iff_ne, ne_eq, hm]
            rw [← hP]
            constructor
            · exact fun h => h.1
            · exact fun h => ⟨h, fun h' => hee h'.symm⟩
          · exact ⟨by rw [hm]; exact hP, hu⟩
      obtain ⟨k1, u1⟩ := nrun_keep e _ _ p (fun c => hops e'.l c) hP1.2 hp
      have hP2 : (e ∈ p.1.ls ↔ ¬(e ∈ inv ++ [e'] ∧ e.once = true)) := k1.trans hP1.1
      split at h2
      · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact ⟨hP2, u1⟩
      · exact invoke_once e act cn hops es _ r hP2 u1 h2
    · exact invoke_once e act cn hops es _ r hP hu h

/-- **A `once` listener is removed exactly when it is invoked**
    ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) step 2.5,
    ce.event.dom-listener). In every reachable state, for every DOM listener `e` of the element
    that no listener of the event removes with `removeEventListener`: after a DOM event, `e` is
    still a listener of the element exactly when it was not invoked or has no `once`. In particular
    a `once` listener that the event does not reach, because an earlier listener stopped immediate
    propagation or a capturing listener stopped propagation, is kept for the next event. -/
theorem once_removed_iff_invoked (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q) (e : DL) (he : e ∈ r.1.ls)
    (hops : ∀ m c, NOp.remove e.t e.l c ∉ (act m).ops) :
    ∃ N : List DL, q.2.2.1 = N.map (·.l) ∧ (e ∈ q.1.ls ↔ ¬(e ∈ N ∧ e.once = true)) := by
  have hi := prun_inv (C := C) (O := O) (tpl := tpl) (css := css) cfg st pre r h
  have hu : e.uid < r.1.next := hi.2.2.2.1 e he
  simp only [pstep] at hq
  obtain ⟨d, hd, h2⟩ := bind_ok hq
  simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
  refine ⟨d.2.2.1, rfl, ?_⟩
  unfold domEvent at hd
  obtain ⟨r1, h1, h3⟩ := bind_ok hd
  have p1 := invoke_once e act cn hops _ _ r1 (by simp [he]) hu h1
  split at h3
  · simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3; exact p1.1
  · exact (invoke_once e act cn hops _ _ d p1.1 p1.2 h3).1

end

end SvelteElements.CE.R1920BOpts
