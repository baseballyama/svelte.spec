/-
  Annex D.12 (SvelteElements), area "r1920b-opts": which listeners a DOM event reaches, over every
  reachable state of the runs of `R1920BOpts.lean` (sec-annex-d-elements-r1920b-opts,
  ce.event.dom-listener, sec-host-addeventlistener step 3, sec-host-removeeventlistener step 1).

  `R1920BOptsDom.lean` proves what every listener that a DOM event invokes satisfies. This file
  proves the other half, with one list of invoked listeners for all the statements:

  * the list of DOM listeners of the element is in the order of the additions (DOM add an event
    listener step 6 appends), `prun_ordered`;
  * every listener of the element of the event's type is invoked, in that order, unless an earlier
    listener stopped the event (DOM inner invoke steps 2.1 and 2.11, invoke step 4) or a listener
    of the event removed it (`opts_dom_exact`, liveness clause), whatever its `once`, `passive` and
    signal, and whatever the listeners add while they run;
  * a listener of the element that an earlier listener of the same event removed is not invoked
    (DOM inner invoke step 2.1), and a `once` listener is removed exactly when it is invoked
    (step 2.5), both for the same list of invoked listeners;
  * an addition of a (type, callback, capture) already in the list changes nothing, so the options
    of the first addition stay (DOM add an event listener step 5, `first_add_wins`), and a signal
    removes only the listener object that was added with it (step 7, `readd_survives_abort`).

  DOM is an external standard; its algorithms are those transcribed in `R1920BOpts.lean`.
-/
import SvelteElements.R1920BOptsSim

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.R1920BOpts

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.R19
open SvelteElements.CE.R1920B (OEv)

variable {V : Type}

/-! ## Dispatch on any element: induction over the invoked listeners, and liveness -/

section
variable {σ : Type} (D : DomOps σ V) (act : Nat → Act) (cn : Bool)

/-- An induction principle for `invoke` ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)
    steps 2.1 to 2.11): a property of the element and of the listeners invoked so far that each
    invocation of a listener of the clone `cl0` keeps (the listener is in the list, step 2.1; it
    is removed first if it has `once`, step 2.5; its calls on the element run, step 2.9) holds
    after the dispatch. -/
theorem invoke_ind (P : σ → List DL → Prop) (cl0 : List DL)
    (hstep : ∀ s inv e r, e ∈ cl0 → P s inv → e ∈ D.ls s →
      D.nested (if e.once then D.drop s e else s) (act e.l).ops = .ok r → P r.1 (inv ++ [e])) :
    ∀ (cl : List DL) (st r : DSt σ), (∀ x ∈ cl, x ∈ cl0) → P st.1 st.2.2.1 →
      invoke D act cn cl st = .ok r → P r.1 r.2.2.1
  | [], st, r, _, hP, h => by
    simp only [invoke, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hP
  | e :: es, (s, f, inv, tr), r, hcl, hP, h => by
    simp only [invoke] at h
    split at h
    · next hc =>
      obtain ⟨p, hp, h2⟩ := bind_ok h
      have hP1 : P p.1 (inv ++ [e]) :=
        hstep s inv e p (hcl e List.mem_cons_self) hP (List.contains_iff_mem.mp hc) hp
      split at h2
      · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact hP1
      · exact invoke_ind P cl0 hstep es _ r (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hP1 h2
    · exact invoke_ind P cl0 hstep es _ r (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hP h

/-- `invoke` only appends to the listeners invoked so far (DOM inner invoke). -/
theorem invoke_ext (cl : List DL) (st r : DSt σ) (h : invoke D act cn cl st = .ok r) :
    ∃ N, r.2.2.1 = st.2.2.1 ++ N ∧ N.Sublist cl := by
  obtain ⟨_, N, hN, hs, _⟩ := invoke_gen D act cn (fun _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) cl st r trivial h
  exact ⟨N, hN, hs⟩

/-- **Liveness of inner invoke** ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)
    steps 2.1 and 2.11). A listener `e` of the clone `cl` that stays in the list of the element
    while the others run (`J`: kept by the removal of any other listener object, step 2.5, and by
    the calls of the listeners, step 2.9) is invoked, unless a listener before it in the clone
    stopped immediate propagation. -/
theorem invoke_live (e : DL) (J : σ → Prop) (hJ : ∀ s, J s → e ∈ D.ls s)
    (hdrop : ∀ s e', e' ≠ e → J s → J (D.drop s e'))
    (hnest : ∀ s m r, J s → D.nested s (act m).ops = .ok r → J r.1) :
    ∀ (cl : List DL) (st r : DSt σ), e ∈ cl → cl.Nodup → J st.1 →
      invoke D act cn cl st = .ok r →
      ∃ A, r.2.2.1 = st.2.2.1 ++ A ∧
        (e ∈ A ∨ ∃ e' ∈ A, (act e'.l).stopImm = true ∧ [e', e].Sublist cl)
  | [], _, _, he, _, _, _ => absurd he List.not_mem_nil
  | e' :: es, (s, f, inv, tr), r, he, hnd, hJs, h => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [invoke] at h
    split at h
    · obtain ⟨p, hp, h2⟩ := bind_ok h
      by_cases hee : e' = e
      · subst hee
        split at h2
        · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
          exact ⟨[e'], rfl, Or.inl List.mem_cons_self⟩
        · obtain ⟨N, hN, _⟩ := invoke_ext D act cn es _ r h2
          exact ⟨e' :: N, by simpa using hN, Or.inl List.mem_cons_self⟩
      · have he' : e ∈ es := by
          rcases List.mem_cons.mp he with h' | h'
          · exact absurd h'.symm hee
          · exact h'
        have hJ0 : J (if e'.once then D.drop s e' else s) := by
          split
          · exact hdrop s e' hee hJs
          · exact hJs
        have hJ1 := hnest _ e'.l p hJ0 hp
        split at h2
        · next himm =>
          simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
          exact ⟨[e'], rfl, Or.inr ⟨e', List.mem_cons_self, himm,
            List.Sublist.cons_cons e' (List.singleton_sublist.mpr he')⟩⟩
        · obtain ⟨A, hA, hor⟩ := invoke_live e J hJ hdrop hnest es _ r he' hnd'.2 hJ1 h2
          refine ⟨e' :: A, by simpa using hA, ?_⟩
          rcases hor with h' | ⟨e'', h1, h2', h3⟩
          · exact Or.inl (List.mem_cons_of_mem _ h')
          · exact Or.inr ⟨e'', List.mem_cons_of_mem _ h1, h2', List.Sublist.cons _ h3⟩
    · next hc =>
      have hee : e' ≠ e := by
        intro hee; subst hee
        exact hc (List.contains_iff_mem.mpr (hJ s hJs))
      have he' : e ∈ es := by
        rcases List.mem_cons.mp he with h' | h'
        · exact absurd h'.symm hee
        · exact h'
      obtain ⟨A, hA, hor⟩ := invoke_live e J hJ hdrop hnest es _ r he' hnd'.2 hJs h
      refine ⟨A, hA, ?_⟩
      rcases hor with h' | ⟨e'', h1, h2', h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨e'', h1, h2', List.Sublist.cons _ h3⟩

end

/-- A list split at its last element. -/
theorem snoc_split {α : Type} {inv A B : List α} {x y : α} (h : inv ++ [x] = A ++ y :: B) :
    (B = [] ∧ A = inv ∧ y = x) ∨ ∃ B0, B = B0 ++ [x] ∧ inv = A ++ y :: B0 := by
  rcases List.eq_nil_or_concat B with rfl | ⟨B0, b, rfl⟩
  · left
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨rfl, h1.symm, h2.symm⟩
  · right
    have h' : inv ++ [x] = (A ++ y :: B0) ++ [b] := by rw [h]; simp
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨B0, by simp [h2], h1⟩

/-- Two splits of a list of invoked listeners into capturing ones and then non-capturing ones are
    the same split. -/
theorem split_c_unique {N1 N2 M1 M2 : List DL} (h : N1 ++ N2 = M1 ++ M2)
    (h1 : ∀ e ∈ N1, e.c = true) (h2 : ∀ e ∈ N2, e.c = false)
    (h3 : ∀ e ∈ M1, e.c = true) (h4 : ∀ e ∈ M2, e.c = false) : N1 = M1 ∧ N2 = M2 := by
  have hf := congrArg (List.filter (·.c)) h
  have hg := congrArg (List.filter (fun e : DL => !e.c)) h
  simp only [List.filter_append] at hf hg
  have a1 : N1.filter (·.c) = N1 := List.filter_eq_self.mpr h1
  have a2 : N2.filter (·.c) = [] := List.filter_eq_nil_iff.mpr (fun e he => by simp [h2 e he])
  have a3 : M1.filter (·.c) = M1 := List.filter_eq_self.mpr h3
  have a4 : M2.filter (·.c) = [] := List.filter_eq_nil_iff.mpr (fun e he => by simp [h4 e he])
  have b1 : N1.filter (fun e : DL => !e.c) = [] := List.filter_eq_nil_iff.mpr (fun e he => by simp [h1 e he])
  have b2 : N2.filter (fun e : DL => !e.c) = N2 := List.filter_eq_self.mpr (fun e he => by simp [h2 e he])
  have b3 : M1.filter (fun e : DL => !e.c) = [] := List.filter_eq_nil_iff.mpr (fun e he => by simp [h3 e he])
  have b4 : M2.filter (fun e : DL => !e.c) = M2 := List.filter_eq_self.mpr (fun e he => by simp [h4 e he])
  rw [a1, a2, a3, a4] at hf
  rw [b1, b2, b3, b4] at hg
  simp only [List.append_nil, List.nil_append] at hf hg
  exact ⟨hf, hg⟩

/-! ## The order of the listener list -/

/-- The DOM listener list of the element is in the order of the additions (sec-host-addeventlistener
    step 3, sec-host-removeeventlistener step 1): identities increase along it (DOM add an event
    listener step 6 appends a listener with the next identity; removal, `once` and abort only
    filter, DOM remove an event listener and inner invoke step 2.5). -/
def LsOrd (s : PHost V) : Prop := s.ls.Pairwise (fun a b => a.uid < b.uid)

section
variable {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool}

theorem hadd_ord {s s' : PHost V} {t : String} {l : Nat} {c once p : Bool} {sig : Option Nat}
    (hi : Inv s) (ho : LsOrd s) (h : hadd C O tpl css s t l c once p sig = .ok s') : LsOrd s' := by
  obtain ⟨x', _, hc⟩ := hadd_ok h
  rcases hc with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ho
  · exact ho
  · show List.Pairwise _ (s.ls ++ [_])
    rw [List.pairwise_append]
    refine ⟨ho, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb; subst hb
    exact hi.2.2.2.1 a ha

theorem hrem_ord {s s' : PHost V} {t : String} {l : Nat} {c : Bool} (ho : LsOrd s)
    (h : hrem C O tpl css s t l c = .ok s') : LsOrd s' := by
  obtain ⟨x', _, rfl⟩ := hrem_ok h
  exact List.Pairwise.sublist List.filter_sublist ho

theorem dropE_ord {s : PHost V} (u : DL) (ho : LsOrd s) : LsOrd (dropE s u) :=
  List.Pairwise.sublist List.filter_sublist ho

theorem abortK_ord {s : PHost V} (k : Nat) (ho : LsOrd s) : LsOrd (abortK s k) := by
  unfold abortK
  split
  · exact ho
  · exact List.Pairwise.sublist List.filter_sublist ho

theorem nrun_ord : ∀ (os : List NOp) (s : PHost V) (r : PHost V × List OEv), Inv s → LsOrd s →
    nrun C O tpl css s os = .ok r → LsOrd r.1
  | [], s, r, _, ho, h => by
    simp only [nrun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ho
  | o :: os, s, r, hi, ho, h => by
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    have ho1 : LsOrd p.1 := by
      cases o with
      | add t l c =>
        simp only [nstep] at hp
        obtain ⟨s', hs, h4⟩ := bind_ok hp
        simp only [pure, Except.pure, Except.ok.injEq] at h4; subst h4
        exact hadd_ord hi ho hs
      | remove t l c =>
        simp only [nstep] at hp
        obtain ⟨s', hs, h4⟩ := bind_ok hp
        simp only [pure, Except.pure, Except.ok.injEq] at h4; subst h4
        exact hrem_ord ho hs
    exact nrun_ord os p.1 q (nstep_mono hi hp).1 ho1 hq

theorem io_drop (s0 : PHost V) (u : DL) (h0 : Inv s0 ∧ LsOrd s0) :
    Inv ((hostOps C O tpl css).drop s0 u) ∧ LsOrd ((hostOps C O tpl css).drop s0 u) :=
  ⟨(dropE_inv u h0.1).1, dropE_ord u h0.2⟩

theorem io_nest (act : Nat → Act) (s0 : PHost V) (m : Nat) (r0 : PHost V × List OEv) (h0 : Inv s0 ∧ LsOrd s0)
    (hn : (hostOps C O tpl css).nested s0 (act m).ops = .ok r0) : Inv r0.1 ∧ LsOrd r0.1 :=
  ⟨(nrun_mono _ s0 r0 h0.1 hn).1, nrun_ord _ s0 r0 h0.1 h0.2 hn⟩

theorem pstep_ord {s : PHost V} {o : POp V} {r : PHost V × List OEv × PRes} (hi : Inv s)
    (ho : LsOrd s) (h : pstep C O tpl css s o = .ok r) : LsOrd r.1 := by
  cases o with
  | op x =>
    cases x with
    | add t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      exact hadd_ord hi ho hs
    | remove t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      exact hrem_ord ho hs
    | _ =>
      simp only [pstep] at h
      obtain ⟨x', hx, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      exact ho
  | addOpts t l c once p sig =>
    simp only [pstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    exact hadd_ord hi ho hs
  | abort k =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact abortK_ord k ho
  | domFire t cn act =>
    simp only [pstep] at h
    obtain ⟨q, hq, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    exact (domEvent_gen (hostOps C O tpl css) act cn (fun s0 => Inv s0 ∧ LsOrd s0) io_drop
      (fun s0 m r0 h0 hn => io_nest act s0 m r0 h0 hn) t ⟨hi, ho⟩ hq).1.2
  | compFire t =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ho

theorem prun_ord : ∀ (os : List (POp V)) (s : PHost V) (acc : List OEv)
    (r : PHost V × List OEv × List PRes), Inv s → LsOrd s → prun C O tpl css s acc os = .ok r →
    LsOrd r.1
  | [], s, acc, r, _, ho, h => by
    simp only [prun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ho
  | o :: os, s, acc, r, hi, ho, h => by
    obtain ⟨p, q, hp, hq, rfl⟩ := prun_cons_ok h
    exact prun_ord os p.1 _ q (pstep_mono hi hp).1 (pstep_ord hi ho hp) hq

/-- **The listener list is in the order of the additions** (DOM add an event listener step 6, remove
    an event listener, inner invoke step 2.5, signal abort, sec-host-addeventlistener step 3). In
    every reachable state, of two listeners of the element the one added earlier (smaller identity)
    comes first in the list, which is the order in which a DOM event invokes them. -/
theorem prun_ordered (cfg : ShadowCfg) (st : Bool) (os : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] os = .ok r) :
    r.1.ls.Pairwise (fun a b => a.uid < b.uid) :=
  prun_ord os _ [] r (Inv.new cfg st) (by simp [LsOrd, PHost.new]) h

/-! ## The calls that listeners make keep or remove a listener object -/

theorem nrun_keep1 (e : DL) : ∀ (ops : List NOp) (s : PHost V) (r : PHost V × List OEv),
    NOp.remove e.t e.l e.c ∉ ops → e.uid < s.next → nrun C O tpl css s ops = .ok r →
    (e ∈ r.1.ls ↔ e ∈ s.ls) ∧ e.uid < r.1.next
  | [], s, r, _, hu, h => by
    simp only [nrun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨Iff.rfl, hu⟩
  | o :: os, s, r, hops, hu, h => by
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    obtain ⟨k1, u1⟩ := nstep_keep e (by intro h; exact hops (by rw [h]; exact List.mem_cons_self)) hu hp
    obtain ⟨k2, u2⟩ := nrun_keep1 e os p.1 q (fun hc => hops (List.mem_cons_of_mem _ hc)) u1 hq
    exact ⟨k2.trans k1, u2⟩

theorem nstep_absent (e : DL) {s : PHost V} {o : NOp} {r : PHost V × List OEv} (hn : e ∉ s.ls)
    (hu : e.uid < s.next) (h : nstep C O tpl css s o = .ok r) : e ∉ r.1.ls ∧ e.uid < r.1.next := by
  cases o with
  | add t l c =>
    obtain ⟨k, u⟩ := nstep_keep e (o := .add t l c) (by intro h; cases h) hu h
    exact ⟨fun h' => hn (k.mp h'), u⟩
  | remove t l c =>
    simp only [nstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨x', _, rfl⟩ := hrem_ok hs
    exact ⟨fun h' => hn (List.mem_filter.mp h').1, hu⟩

theorem nrun_absent (e : DL) : ∀ (ops : List NOp) (s : PHost V) (r : PHost V × List OEv),
    e ∉ s.ls → e.uid < s.next → nrun C O tpl css s ops = .ok r → e ∉ r.1.ls ∧ e.uid < r.1.next
  | [], s, r, hn, hu, h => by
    simp only [nrun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨hn, hu⟩
  | o :: os, s, r, hn, hu, h => by
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    obtain ⟨a, b⟩ := nstep_absent e hn hu hp
    exact nrun_absent e os p.1 q a b hq

/-- A call `removeEventListener(e.t, e.l, { capture: e.c })` made by a listener removes the listener
    object `e` for good: later calls of `addEventListener` add new objects (sec-host-removeeventlistener
    step 1, DOM remove an event listener and add an event listener step 6). -/
theorem nrun_removes (e : DL) : ∀ (ops : List NOp) (s : PHost V) (r : PHost V × List OEv),
    NOp.remove e.t e.l e.c ∈ ops → e.uid < s.next → nrun C O tpl css s ops = .ok r → e ∉ r.1.ls
  | [], _, _, hm, _, _ => absurd hm List.not_mem_nil
  | o :: os, s, r, hm, hu, h => by
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    by_cases ho : o = .remove e.t e.l e.c
    · subst ho
      simp only [nstep] at hp
      obtain ⟨s', hs, h4⟩ := bind_ok hp
      simp only [pure, Except.pure, Except.ok.injEq] at h4; subst h4
      obtain ⟨x', _, rfl⟩ := hrem_ok hs
      have hn : e ∉ (s.ls.filter (·.key != (e.t, e.l, e.c))) := by simp [DL.key]
      exact (nrun_absent e os ({ s with x := x', ls := s.ls.filter (·.key != (e.t, e.l, e.c)) }) q
        hn hu hq).1
    · have hm' : NOp.remove e.t e.l e.c ∈ os := by
        rcases List.mem_cons.mp hm with h' | h'
        · exact absurd h'.symm ho
        · exact h'
      exact nrun_removes e os p.1 q hm' (nstep_keep e ho hu hp).2 hq

/-- The listeners after the calls of a listener are those before, or listeners that these calls
    added without options (sec-host-addeventlistener, DOM add an event listener steps 4 and 6). -/
theorem nrun_prov : ∀ (os : List NOp) (s : PHost V) (r : PHost V × List OEv),
    nrun C O tpl css s os = .ok r → ∀ e ∈ r.1.ls, e ∈ s.ls ∨
      (e.once = false ∧ e.passive = false ∧ e.sig = none ∧ NOp.add e.t e.l e.c ∈ os)
  | [], s, r, h => by
    simp only [nrun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact fun e he => Or.inl he
  | o :: os, s, r, h => by
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    have h1 : ∀ e ∈ p.1.ls, e ∈ s.ls ∨
        (e.once = false ∧ e.passive = false ∧ e.sig = none ∧ NOp.add e.t e.l e.c ∈ o :: os) := by
      cases o with
      | add t l c =>
        simp only [nstep] at hp
        obtain ⟨s', hs, h4⟩ := bind_ok hp
        simp only [pure, Except.pure, Except.ok.injEq] at h4; subst h4
        intro e he
        rcases hadd_ls hs e he with he | ⟨h1, h2, h3, h4, h5, h6⟩
        · exact Or.inl he
        · exact Or.inr ⟨h4, h5, h6, by rw [h1, h2, h3]; exact List.mem_cons_self⟩
      | remove t l c =>
        simp only [nstep] at hp
        obtain ⟨s', hs, h4⟩ := bind_ok hp
        simp only [pure, Except.pure, Except.ok.injEq] at h4; subst h4
        exact fun e he => Or.inl (hrem_ls hs e he)
    intro e he
    rcases nrun_prov os p.1 q hq e he with he | ⟨a, b, c, d⟩
    · rcases h1 e he with he | ⟨a, b, c, d⟩
      · exact Or.inl he
      · exact Or.inr ⟨a, b, c, d⟩
    · exact Or.inr ⟨a, b, c, List.mem_cons_of_mem _ d⟩

/-! ## One DOM event on the host -/

/-- **Liveness of a DOM event on the host** (ce.event.dom-listener; DOM inner invoke steps 2.1 and
    2.11, invoke step 4). A listener `e` of the element of the event's type that no listener of the
    event removes is invoked, unless a listener of its phase added before it stopped immediate
    propagation or, for a non-capturing listener, a capturing listener stopped propagation. -/
theorem domEvent_live {s : PHost V} {d : DSt (PHost V)} (act : Nat → Act) (cn : Bool) (t : String)
    (hi : Inv s) (ho : LsOrd s) (h : domEvent (hostOps C O tpl css) act cn t s = .ok d)
    (e : DL) (he : e ∈ s.ls) (het : e.t = t) (hops : ∀ m, NOp.remove e.t e.l e.c ∉ (act m).ops) :
    (e.c = true → e ∈ d.2.2.1 ∨
      ∃ e' ∈ d.2.2.1, e'.c = true ∧ (act e'.l).stopImm = true ∧ e'.uid < e.uid) ∧
    (e.c = false → e ∈ d.2.2.1 ∨ (∃ e' ∈ d.2.2.1, e'.c = true ∧ stops act e' = true) ∨
      ∃ e' ∈ d.2.2.1, e'.c = false ∧ (act e'.l).stopImm = true ∧ e'.uid < e.uid) := by
  let J : PHost V → Prop := fun s0 => e ∈ s0.ls ∧ e.uid < s0.next ∧ Inv s0
  have hJ : ∀ s0, J s0 → e ∈ (hostOps C O tpl css).ls s0 := fun s0 h => h.1
  have hdrop : ∀ s0 e', e' ≠ e → J s0 → J ((hostOps C O tpl css).drop s0 e') := by
    intro s0 e' hne ⟨h1, h2, h3⟩
    obtain ⟨a, b, _⟩ := dropE_inv e' h3
    refine ⟨?_, ?_, a⟩
    · show e ∈ (s0.ls.filter (· != e'))
      exact List.mem_filter.mpr ⟨h1, bne_iff_ne.mpr (fun hh => hne hh.symm)⟩
    · show e.uid < (dropE s0 e').next
      rw [b]; exact h2
  have hnest : ∀ s0 m r0, J s0 → (hostOps C O tpl css).nested s0 (act m).ops = .ok r0 → J r0.1 := by
    intro s0 m r0 ⟨h1, h2, h3⟩ hn
    obtain ⟨k1, u1⟩ := nrun_keep1 e _ s0 r0 (hops m) h2 hn
    exact ⟨k1.mpr h1, u1, (nrun_mono _ s0 r0 h3 hn).1⟩
  have hJs : J s := ⟨he, hi.2.2.2.1 e he, hi⟩
  have hnd : s.ls.Nodup := nodup_of_map DL.uid s.ls hi.2.2.1
  unfold domEvent at h
  obtain ⟨r1, h1, h2⟩ := bind_ok h
  obtain ⟨⟨hi1, ho1⟩, N1, hN1, hs1, _, hst1, _, _⟩ := invoke_gen (hostOps C O tpl css) act cn
    (fun s0 => Inv s0 ∧ LsOrd s0) io_drop (fun s0 m r0 h0 hn => io_nest act s0 m r0 h0 hn)
    _ _ r1 ⟨hi, ho⟩ h1
  simp only [List.nil_append] at hN1
  have hext : ∀ x ∈ r1.2.2.1, x ∈ d.2.2.1 := by
    split at h2
    · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact fun x hx => hx
    · obtain ⟨N, hN, _⟩ := invoke_ext (hostOps C O tpl css) act cn _ _ d h2
      intro x hx; rw [hN]; exact List.mem_append_left _ hx
  constructor
  · intro hc
    have hecl : e ∈ s.ls.filter (fun e => e.t == t && e.c) :=
      List.mem_filter.mpr ⟨he, by simp [het, hc]⟩
    obtain ⟨A, hA, hor⟩ := invoke_live (hostOps C O tpl css) act cn e J hJ hdrop hnest _ _ r1 hecl
      (List.Nodup.sublist List.filter_sublist hnd) hJs h1
    simp only [List.nil_append] at hA
    rcases hor with h' | ⟨e', h1', h2', h3'⟩
    · left; exact hext e (by rw [hA]; exact h')
    · right
      have hm : e' ∈ s.ls.filter (fun e => e.t == t && e.c) := h3'.subset List.mem_cons_self
      refine ⟨e', hext e' (by rw [hA]; exact h1'), ?_, h2', ?_⟩
      · have := (List.mem_filter.mp hm).2; simp at this; exact this.2
      · have hp : List.Pairwise (fun a b : DL => a.uid < b.uid) [e', e] :=
          List.Pairwise.sublist (h3'.trans List.filter_sublist) ho
        simpa using hp
  · intro hc
    have hJ1 : J r1.1 := invoke_ind (hostOps C O tpl css) act cn (fun s0 _ => J s0)
      (s.ls.filter fun e => e.t == t && e.c)
      (fun s0 inv e' r0 he' hJ0 _ hn => by
        have hne : e' ≠ e := by
          intro hh; subst hh
          have := (List.mem_filter.mp he').2; simp [hc] at this
        have hJd : J (if e'.once then (hostOps C O tpl css).drop s0 e' else s0) := by
          split
          · exact hdrop s0 e' hne hJ0
          · exact hJ0
        exact hnest _ e'.l r0 hJd hn) _ _ r1 (fun x hx => hx) hJs h1
    split at h2
    · next hstop =>
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      right; left
      have hany : N1.any (stops act) = true := by
        rw [hst1] at hstop; simpa using hstop
      obtain ⟨e', he', hs'⟩ := List.any_eq_true.mp hany
      refine ⟨e', by rw [hN1]; exact he', ?_, hs'⟩
      have := (List.mem_filter.mp (hs1.subset he')).2; simp at this; exact this.2
    · next hstop =>
      have hecl : e ∈ r1.1.ls.filter (fun e => e.t == t && !e.c) :=
        List.mem_filter.mpr ⟨hJ1.1, by simp [het, hc]⟩
      have hnd1 : r1.1.ls.Nodup := nodup_of_map DL.uid _ hi1.2.2.1
      obtain ⟨A, hA, hor⟩ := invoke_live (hostOps C O tpl css) act cn e J hJ hdrop hnest _ _ d hecl
        (List.Nodup.sublist List.filter_sublist hnd1) hJ1 h2
      rcases hor with h' | ⟨e', h1', h2', h3'⟩
      · left; rw [hA]; exact List.mem_append_right _ h'
      · right; right
        have hm : e' ∈ r1.1.ls.filter (fun e => e.t == t && !e.c) := h3'.subset List.mem_cons_self
        refine ⟨e', by rw [hA]; exact List.mem_append_right _ h1', ?_, h2', ?_⟩
        · have := (List.mem_filter.mp hm).2; simp at this; exact this.2
        · have hp : List.Pairwise (fun a b : DL => a.uid < b.uid) [e', e] :=
            List.Pairwise.sublist (h3'.trans List.filter_sublist) ho1
          simpa using hp

/-- The invoked listeners of each phase are in the order of the list, that is of the additions
    (DOM invoke over a clone of the list, inner invoke step 2). -/
theorem domEvent_sorted {s : PHost V} {d : DSt (PHost V)} (act : Nat → Act) (cn : Bool) (t : String)
    (hi : Inv s) (ho : LsOrd s) (h : domEvent (hostOps C O tpl css) act cn t s = .ok d) :
    ∃ M1 M2, d.2.2.1 = M1 ++ M2 ∧ (∀ e ∈ M1, e.c = true) ∧ (∀ e ∈ M2, e.c = false) ∧
      M1.Pairwise (fun a b => a.uid < b.uid) ∧ M2.Pairwise (fun a b => a.uid < b.uid) := by
  unfold domEvent at h
  obtain ⟨r1, h1, h2⟩ := bind_ok h
  obtain ⟨⟨hi1, ho1⟩, N1, hN1, hs1, _, _, _, _⟩ := invoke_gen (hostOps C O tpl css) act cn
    (fun s0 => Inv s0 ∧ LsOrd s0) io_drop (fun s0 m r0 h0 hn => io_nest act s0 m r0 h0 hn)
    _ _ r1 ⟨hi, ho⟩ h1
  simp only [List.nil_append] at hN1
  have hc1 : ∀ e ∈ N1, e.c = true := by
    intro e he; have := (List.mem_filter.mp (hs1.subset he)).2; simp at this; exact this.2
  have hp1 : N1.Pairwise (fun a b => a.uid < b.uid) :=
    List.Pairwise.sublist (hs1.trans List.filter_sublist) ho
  split at h2
  · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    exact ⟨N1, [], by simpa using hN1, hc1, by simp, hp1, List.Pairwise.nil⟩
  · obtain ⟨N2, hN2, hs2⟩ := invoke_ext (hostOps C O tpl css) act cn _ _ d h2
    refine ⟨N1, N2, by rw [hN2, hN1], hc1, ?_, hp1, ?_⟩
    · intro e he; have := (List.mem_filter.mp (hs2.subset he)).2; simp at this; exact this.2
    · exact List.Pairwise.sublist (hs2.trans List.filter_sublist) ho1

/-- **A listener removed by an earlier listener of the same event is not invoked** (DOM inner
    invoke step 2.1 with the removed flag set by remove an event listener;
    sec-host-removeeventlistener step 1). -/
theorem domEvent_removed {s : PHost V} {d : DSt (PHost V)} (act : Nat → Act) (cn : Bool) (t : String)
    (hi : Inv s) (h : domEvent (hostOps C O tpl css) act cn t s = .ok d) :
    ∀ A e' B, d.2.2.1 = A ++ e' :: B → ∀ e ∈ s.ls, NOp.remove e.t e.l e.c ∈ (act e'.l).ops →
      e ∉ B := by
  let P : PHost V → List DL → Prop := fun s0 inv => Inv s0 ∧ (∀ e ∈ s.ls, e.uid < s0.next) ∧
    ∀ A e' B, inv = A ++ e' :: B → ∀ e ∈ s.ls, NOp.remove e.t e.l e.c ∈ (act e'.l).ops →
      e ∉ B ∧ e ∉ s0.ls
  have hstep : ∀ cl0 : List DL, ∀ s0 inv e'' r0, e'' ∈ cl0 → P s0 inv →
      e'' ∈ (hostOps C O tpl css).ls s0 →
      (hostOps C O tpl css).nested (if e''.once then (hostOps C O tpl css).drop s0 e'' else s0)
        (act e''.l).ops = .ok r0 → P r0.1 (inv ++ [e'']) := by
    intro cl0 s0 inv e'' r0 _ ⟨hi0, hu0, hr0⟩ hin hn
    simp only [hostOps_ls, hostOps_drop, hostOps_nested] at hin hn
    have hs1 : Inv (if e''.once then dropE s0 e'' else s0) ∧
        (if e''.once then dropE s0 e'' else s0).next = s0.next ∧
        ∀ x, x ∈ (if e''.once then dropE s0 e'' else s0).ls → x ∈ s0.ls := by
      split
      · obtain ⟨a, b, _⟩ := dropE_inv e'' hi0
        exact ⟨a, b, fun x hx => (List.mem_filter.mp hx).1⟩
      · exact ⟨hi0, rfl, fun x hx => hx⟩
    have hm := nrun_mono _ _ r0 hs1.1 hn
    have hnx : s0.next ≤ r0.1.next := by
      have := hm.2.1; rw [hs1.2.1] at this; exact this
    refine ⟨hm.1, fun e he => Nat.lt_of_lt_of_le (hu0 e he) hnx, ?_⟩
    intro A e' B hA e he hrm
    have hu1 : e.uid < (if e''.once then dropE s0 e'' else s0).next := by
      rw [hs1.2.1]; exact hu0 e he
    rcases snoc_split hA with ⟨rfl, rfl, rfl⟩ | ⟨B0, rfl, rfl⟩
    · exact ⟨List.not_mem_nil, nrun_removes e _ _ r0 hrm hu1 hn⟩
    · obtain ⟨hB0, hns⟩ := hr0 A e' B0 rfl e he hrm
      have hne : e ≠ e'' := by intro hh; subst hh; exact hns hin
      refine ⟨by simp [hB0, hne], ?_⟩
      exact (nrun_absent e _ _ r0 (fun hx => hns (hs1.2.2 e hx)) hu1 hn).1
  unfold domEvent at h
  obtain ⟨r1, h1, h2⟩ := bind_ok h
  have hP0 : P s [] := ⟨hi, fun e he => hi.2.2.2.1 e he, by intro A e' B hA; simp at hA⟩
  have hP1 : P r1.1 r1.2.2.1 :=
    invoke_ind (hostOps C O tpl css) act cn P _ (hstep _) _ _ r1 (fun x hx => hx) hP0 h1
  have hPd : P d.1 d.2.2.1 := by
    split at h2
    · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact hP1
    · exact invoke_ind (hostOps C O tpl css) act cn P _ (hstep _) _ _ d (fun x hx => hx) hP1 h2
  intro A e' B hd e he hrm
  exact (hPd.2.2 A e' B hd e he hrm).1

/-- Every listener that a DOM event invokes was a listener of the element before the event, or
    was added during the event, without options, by a call of a listener (DOM add an event listener
    steps 4 and 6, sec-host-addeventlistener). -/
theorem domEvent_prov {s : PHost V} {d : DSt (PHost V)} (act : Nat → Act) (cn : Bool) (t : String)
    (h : domEvent (hostOps C O tpl css) act cn t s = .ok d) :
    ∀ e ∈ d.2.2.1, e ∈ s.ls ∨ (e.once = false ∧ e.passive = false ∧ e.sig = none ∧
      ∃ m, NOp.add e.t e.l e.c ∈ (act m).ops) := by
  let Pv : PHost V → Prop := fun s0 => ∀ e ∈ s0.ls, e ∈ s.ls ∨ (e.once = false ∧
    e.passive = false ∧ e.sig = none ∧ ∃ m, NOp.add e.t e.l e.c ∈ (act m).ops)
  obtain ⟨_, N1, N2, hN, _, _, _, _, _, hp⟩ := domEvent_gen (hostOps C O tpl css) act cn Pv
    (fun s0 u h0 e he => h0 e (List.mem_filter.mp he).1)
    (fun s0 m r0 h0 hn e he => by
      rcases nrun_prov _ s0 r0 hn e he with h' | ⟨a, b, c, dd⟩
      · exact h0 e h'
      · exact Or.inr ⟨a, b, c, m, dd⟩) t (fun e he => Or.inl he) h
  intro e he
  rw [hN] at he
  obtain ⟨s', hs', he'⟩ := hp e he
  exact hs' e he'

/-- `once` on the host for one DOM event (DOM inner invoke step 2.5): a listener of the element that
    no listener of the event removes is in the list afterwards exactly when it was not invoked with
    `once`. -/
theorem domEvent_once {s : PHost V} {d : DSt (PHost V)} (act : Nat → Act) (cn : Bool) (t : String)
    (hi : Inv s) (h : domEvent (hostOps C O tpl css) act cn t s = .ok d) (e : DL) (he : e ∈ s.ls)
    (hops : ∀ m c, NOp.remove e.t e.l c ∉ (act m).ops) :
    e ∈ d.1.ls ↔ ¬(e ∈ d.2.2.1 ∧ e.once = true) := by
  have hu : e.uid < s.next := hi.2.2.2.1 e he
  unfold domEvent at h
  obtain ⟨r1, h1, h3⟩ := bind_ok h
  have p1 := invoke_once e act cn hops _ _ r1 (by simp [he]) hu h1
  split at h3
  · simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3; exact p1.1
  · exact (invoke_once e act cn hops _ _ d p1.1 p1.2 h3).1

/-! ## DOM events in every reachable state: the exact set of calls -/

/-- **One DOM event in a reachable state, exactly** (ce.event.dom-listener,
    sec-host-addeventlistener step 3, sec-host-removeeventlistener step 1;
    [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch) at the target,
    [invoke](https://dom.spec.whatwg.org/#concept-event-listener-invoke) step 4,
    [inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) steps 2.1, 2.5,
    2.10 and 2.11). For every program `pre` from a new element and a DOM event of type `t` after it,
    one list of invoked listeners, capturing ones `N1` then non-capturing ones `N2`, such that:
    the calls are their callbacks; `dispatchEvent` returns false exactly when a non-passive one
    called `preventDefault()` on a cancelable event; each phase is in the order of the additions;
    stopping propagation in the capture phase skips `N2`, and nothing runs after
    `stopImmediatePropagation()`; each was a listener of the element whose signal is not aborted,
    or was added during the event by a listener; **every listener of the element of type `t` that
    no listener of the event removes is invoked, unless a listener of its phase added before it
    stopped immediate propagation or, for a non-capturing one, a capturing listener stopped
    propagation**; a listener that an earlier invoked listener removed is not invoked later; and a
    listener that no listener of the event removes stays exactly when it was not invoked with
    `once`. -/
theorem opts_dom_exact (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q) :
    ∃ N1 N2 : List DL, q.2.2.1 = (N1 ++ N2).map (·.l) ∧
      (q.2.2.2 = false ↔ ∃ e ∈ N1 ++ N2, cn = true ∧ (act e.l).prevent = true ∧ e.passive = false) ∧
      (∀ e ∈ N1, e.t = t ∧ e.c = true) ∧ (∀ e ∈ N2, e.t = t ∧ e.c = false) ∧
      N1.Pairwise (fun a b => a.uid < b.uid) ∧ N2.Pairwise (fun a b => a.uid < b.uid) ∧
      ((∃ e ∈ N1, (act e.l).stop = true ∨ (act e.l).stopImm = true) → N2 = []) ∧
      (∀ A e B, N1 ++ N2 = A ++ e :: B → (act e.l).stopImm = true → B = []) ∧
      (∀ e ∈ N1 ++ N2, sigAborted r.1.aborted e.sig = false ∧ (e ∈ r.1.ls ∨
        (e.once = false ∧ e.passive = false ∧ e.sig = none ∧ ∃ m, NOp.add e.t e.l e.c ∈ (act m).ops))) ∧
      (∀ e ∈ r.1.ls, e.t = t → (∀ m, NOp.remove e.t e.l e.c ∉ (act m).ops) →
        (e.c = true → e ∈ N1 ∨ ∃ e' ∈ N1, (act e'.l).stopImm = true ∧ e'.uid < e.uid) ∧
        (e.c = false → e ∈ N2 ∨ (∃ e' ∈ N1, (act e'.l).stop = true ∨ (act e'.l).stopImm = true) ∨
          ∃ e' ∈ N2, (act e'.l).stopImm = true ∧ e'.uid < e.uid)) ∧
      (∀ A e' B, N1 ++ N2 = A ++ e' :: B → ∀ e ∈ r.1.ls,
        NOp.remove e.t e.l e.c ∈ (act e'.l).ops → e ∉ B) ∧
      (∀ e ∈ r.1.ls, (∀ m c, NOp.remove e.t e.l c ∉ (act m).ops) →
        (e ∈ q.1.ls ↔ ¬(e ∈ N1 ++ N2 ∧ e.once = true))) := by
  have hR0 : Reach pre r.1 := by
    have := prun_reach (C := C) (O := O) (tpl := tpl) (css := css) pre [] _ [] r (reach_new cfg st) h
    simpa using this
  have hi : Inv r.1 := hR0.1
  have ho : LsOrd r.1 := prun_ord pre _ [] r (Inv.new cfg st) (by simp [LsOrd, PHost.new]) h
  have hR := reach_snoc pre (.domFire t cn act) (by intro k h; cases h) hR0
  simp only [pstep] at hq
  obtain ⟨d, hd, h2⟩ := bind_ok hq
  simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
  obtain ⟨_, N1, N2, h1, h2, h3, h4, h5, h6, h7⟩ :=
    domEvent_reach (C := C) (O := O) (tpl := tpl) (css := css) (pre ++ [.domFire t cn act]) t cn act
      (List.mem_append_right _ List.mem_cons_self) hR hd
  obtain ⟨M1, M2, hM, hM1, hM2, hp1, hp2⟩ := domEvent_sorted act cn t hi ho hd
  obtain ⟨e1, e2⟩ := split_c_unique (h1.symm.trans hM) (fun e he => (h2 e he).2)
    (fun e he => (h3 e he).2) hM1 hM2
  rw [← e1] at hp1
  rw [← e2] at hp2
  have hlive := domEvent_live act cn t hi ho hd
  have hrm := domEvent_removed act cn t hi hd
  have hprov := domEvent_prov act cn t hd
  have honce := domEvent_once act cn t hi hd
  have in1 : ∀ x ∈ d.2.2.1, x.c = true → x ∈ N1 := by
    intro x hx hc
    rw [h1] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · have := (h3 x hx).2; rw [hc] at this; cases this
  have in2 : ∀ x ∈ d.2.2.1, x.c = false → x ∈ N2 := by
    intro x hx hc
    rw [h1] at hx
    rcases List.mem_append.mp hx with hx | hx
    · have := (h2 x hx).2; rw [hc] at this; cases this
    · exact hx
  refine ⟨N1, N2, by simp [h1], ?_, h2, h3, hp1, hp2, ?_, h6, ?_, ?_, ?_, ?_⟩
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
    refine ⟨?_, hprov e (by rw [h1]; exact he)⟩
    obtain ⟨s', hR', _, he', hab⟩ := h7 e he
    have h5' := hR'.1.2.2.2.2 e he'
    cases hs : e.sig with
    | none => rfl
    | some k =>
      rw [hs] at h5'
      simp [sigAborted] at h5' ⊢
      exact fun hk => h5' (hab k hk)
  · intro e he het hops
    obtain ⟨l1, l2⟩ := hlive e he het hops
    constructor
    · intro hc
      rcases l1 hc with h' | ⟨e', he', hc', hs, hu⟩
      · exact Or.inl (in1 e h' hc)
      · exact Or.inr ⟨e', in1 e' he' hc', hs, hu⟩
    · intro hc
      rcases l2 hc with h' | ⟨e', he', hc', hs⟩ | ⟨e', he', hc', hs, hu⟩
      · exact Or.inl (in2 e h' hc)
      · refine Or.inr (Or.inl ⟨e', in1 e' he' hc', ?_⟩)
        simpa [stops] using hs
      · exact Or.inr (Or.inr ⟨e', in2 e' he' hc', hs, hu⟩)
  · intro A e' B hA
    exact hrm A e' B (h1.trans hA)
  · intro e he hops
    rw [← h1]
    exact honce e he hops

/-- **Every listener of the element is reached** (ce.event.dom-listener: "DOM events dispatched on
    the host reach it"; DOM inner invoke). In every reachable state, a DOM event of type `t` whose
    listeners neither stop it nor call `removeEventListener` invokes every listener of the element
    of type `t`: all capturing ones, in the order of the additions, and then all non-capturing
    ones, whatever their `once`, `passive` and signal (a listener with an aborted signal is no
    longer a listener of the element, `prun_inv`). -/
theorem opts_dom_reaches_all (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q)
    (hquiet : ∀ m, (act m).stop = false ∧ (act m).stopImm = false ∧ ∀ t' l c, NOp.remove t' l c ∉ (act m).ops) :
    ∀ e ∈ r.1.ls, e.t = t → e.l ∈ q.2.2.1 := by
  obtain ⟨N1, N2, hcalls, _, _, _, _, _, _, _, _, hlive, _, _⟩ := opts_dom_exact cfg st pre r h t cn act q hq
  intro e he het
  obtain ⟨l1, l2⟩ := hlive e he het (fun m => (hquiet m).2.2 _ _ _)
  rw [hcalls]
  apply List.mem_map_of_mem (f := DL.l)
  cases hc : e.c with
  | true =>
    rcases l1 hc with h' | ⟨e', _, hs, _⟩
    · exact List.mem_append_left _ h'
    · rw [(hquiet e'.l).2.1] at hs; cases hs
  | false =>
    rcases l2 hc with h' | ⟨e', _, hs⟩ | ⟨e', _, hs, _⟩
    · exact List.mem_append_right _ h'
    · rcases hs with hs | hs
      · rw [(hquiet e'.l).1] at hs; cases hs
      · rw [(hquiet e'.l).2.1] at hs; cases hs
    · rw [(hquiet e'.l).2.1] at hs; cases hs

/-- **A passive listener cannot cancel, for the listener objects of the element** (DOM preventDefault
    with the in passive listener flag, inner invoke steps 2.6 and 2.10; sec-host-addeventlistener
    step 3). When every listener of the element of type `t` that calls `preventDefault()` is passive,
    and no listener of the event adds one that does, `dispatchEvent` returns true. The hypothesis is
    about the listener objects, whose options are those of their first addition
    (`first_add_wins`). -/
theorem passive_cannot_cancel_ls (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q)
    (hp : ∀ e ∈ r.1.ls, e.t = t → (act e.l).prevent = true → e.passive = true)
    (hn : ∀ m l c, NOp.add t l c ∈ (act m).ops → (act l).prevent = false) :
    q.2.2.2 = true := by
  obtain ⟨N1, N2, _, hc, h1, h2, _, _, _, _, hprov, _⟩ := opts_dom_exact cfg st pre r h t cn act q hq
  cases hb : q.2.2.2 with
  | true => rfl
  | false =>
    obtain ⟨e, he, _, hpv, hpas⟩ := hc.mp hb
    have het : e.t = t := by
      rcases List.mem_append.mp he with he | he
      · exact (h1 e he).1
      · exact (h2 e he).1
    rcases (hprov e he).2 with hin | ⟨_, _, _, m, hm⟩
    · have := hp e hin het hpv; rw [hpas] at this; cases this
    · rw [het] at hm; rw [hn m e.l e.c hm] at hpv; cases hpv

/-- **A non-passive listener cancels, for the listener objects of the element** (DOM preventDefault,
    inner invoke step 2.10; sec-host-addeventlistener step 3). On a cancelable DOM event that
    invokes callback `l`, which calls `preventDefault()`, when the listener objects of the element
    of type `t` with callback `l` are not passive, `dispatchEvent` returns false. -/
theorem nonpassive_cancels_ls (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (act : Nat → Act) (q : PHost V × List OEv × PRes)
    (hq : pstep C O tpl css r.1 (.domFire t true act) = .ok q) (l : Nat) (hl : l ∈ q.2.2.1)
    (hpv : (act l).prevent = true)
    (hnp : ∀ e ∈ r.1.ls, e.t = t → e.l = l → e.passive = false) :
    q.2.2.2 = false := by
  obtain ⟨N1, N2, hcalls, hc, h1, h2, _, _, _, _, hprov, _⟩ :=
    opts_dom_exact cfg st pre r h t true act q hq
  rw [hcalls] at hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  have het : e.t = t := by
    rcases List.mem_append.mp he with he | he
    · exact (h1 e he).1
    · exact (h2 e he).1
  have hpas : e.passive = false := by
    rcases (hprov e he).2 with hin | ⟨_, hpf, _⟩
    · exact hnp e hin het rfl
    · exact hpf
  exact hc.mpr ⟨e, he, rfl, hpv, hpas⟩

/-! ## The options of the first addition stay (DOM add an event listener steps 5 and 7) -/

/-- The operations that only add listeners or dispatch component events
    (sec-host-addeventlistener, ce.event.dispatcher). -/
def AddOnly : POp V → Prop
  | .addOpts .. => True
  | .op (.add ..) => True
  | .compFire _ => True
  | _ => False

theorem hadd_keeps {s s' : PHost V} {t : String} {l : Nat} {c once p : Bool} {sig : Option Nat}
    (h : hadd C O tpl css s t l c once p sig = .ok s') : ∀ e ∈ s.ls, e ∈ s'.ls := by
  obtain ⟨x', _, hc⟩ := hadd_ok h
  rcases hc with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact fun e he => he
  · exact fun e he => he
  · exact fun e he => List.mem_append_left _ he

theorem prun_addonly_keeps (e : DL) : ∀ (mid : List (POp V)) (s : PHost V) (acc : List OEv)
    (q : PHost V × List OEv × List PRes), (∀ x ∈ mid, AddOnly x) → e ∈ s.ls →
    prun C O tpl css s acc mid = .ok q → e ∈ q.1.ls
  | [], s, acc, q, _, he, h => by
    simp only [prun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact he
  | o :: os, s, acc, q, hm, he, h => by
    obtain ⟨p, q', hp, hq, rfl⟩ := prun_cons_ok h
    have he1 : e ∈ p.1.ls := by
      have ho := hm o List.mem_cons_self
      cases o with
      | op x =>
        cases x with
        | add t l c =>
          simp only [pstep] at hp
          obtain ⟨s', hs, h2⟩ := bind_ok hp
          simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
          exact hadd_keeps hs e he
        | _ => simp [AddOnly] at ho
      | addOpts t l c once p sig =>
        simp only [pstep] at hp
        obtain ⟨s', hs, h2⟩ := bind_ok hp
        simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
        exact hadd_keeps hs e he
      | compFire t =>
        simp only [pstep, pure, Except.pure, Except.ok.injEq] at hp; subst hp; exact he
      | abort k => simp [AddOnly] at ho
      | domFire t cn act => simp [AddOnly] at ho
    exact prun_addonly_keeps e os p.1 _ q' (fun x hx => hm x (List.mem_cons_of_mem _ hx)) he1 hq

/-- **The options of the first addition stay** ([DOM add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener)
    steps 5 and 6; sec-host-addeventlistener step 3). In every reachable state without a listener
    of type `t`, callback `l` and capture `c`, after `addEventListener(t, l, { capture: c, once: o,
    passive: p, signal })` with a signal that is not aborted, and then any further additions (of
    this triple with other options too) and component events, the element has exactly one listener
    of the triple, with the options `o`, `p` and the signal of the first addition. So adding a
    listener first with `passive: true` and then again without keeps it passive, and adding it
    first with a signal and then again without keeps the signal. -/
theorem first_add_wins (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (l : Nat) (c o p : Bool) (sig : Option Nat)
    (hk : ∀ e ∈ r.1.ls, e.key ≠ (t, l, c)) (hs : sigAborted r.1.aborted sig = false)
    (mid : List (POp V)) (hmid : ∀ x ∈ mid, AddOnly x) (q : PHost V × List OEv × List PRes)
    (hq : prun C O tpl css r.1 r.2.1 (.addOpts t l c o p sig :: mid) = .ok q) :
    ∃ e ∈ q.1.ls, e.key = (t, l, c) ∧ e.once = o ∧ e.passive = p ∧ e.sig = sig ∧
      ∀ e' ∈ q.1.ls, e'.key = (t, l, c) → e' = e := by
  have hi : Inv r.1 := prun_inv cfg st pre r h
  obtain ⟨p0, q', hp0, hq', rfl⟩ := prun_cons_ok hq
  have hp0' := hp0
  simp only [pstep] at hp0
  obtain ⟨s', hs', h2⟩ := bind_ok hp0
  simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
  obtain ⟨x', _, hc⟩ := hadd_ok hs'
  have hany : r.1.ls.any (·.key == (t, l, c)) = false := by
    cases ha : r.1.ls.any (·.key == (t, l, c))
    · rfl
    · obtain ⟨e, he, hek⟩ := List.any_eq_true.mp ha
      exact absurd (by simpa using hek) (hk e he)
  rcases hc with ⟨ha, _⟩ | ⟨_, ha, _⟩ | ⟨_, _, rfl⟩
  · rw [hs] at ha; cases ha
  · rw [hany] at ha; cases ha
  · let e0 : DL := ⟨t, l, c, o, p, sig, r.1.next⟩
    have he0 : e0 ∈ q'.1.ls :=
      prun_addonly_keeps e0 mid _ _ q' hmid (List.mem_append_right _ List.mem_cons_self) hq'
    have hiq : Inv q'.1 := (prun_mono mid _ _ q' (pstep_mono hi hp0').1 hq').1
    refine ⟨e0, he0, rfl, rfl, rfl, rfl, ?_⟩
    intro e' he' hk'
    exact key_inj _ hiq.2.1 e' he' e0 he0 hk'

/-- **A signal removes only the listener object added with it** ([DOM add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener)
    step 7, remove an event listener; sec-host-addeventlistener step 3,
    sec-host-removeeventlistener step 1). In every reachable state, after
    `addEventListener(t, l, { capture: c, signal: k })`, `removeEventListener(t, l, { capture: c })`,
    `addEventListener(t, l, { capture: c })` and `abort()` of signal `k`, the element has a
    listener of the triple, without a signal, with the options of the second addition. -/
theorem readd_survives_abort (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
    (t : String) (l : Nat) (c o p o' p' : Bool) (k : Nat) (q : PHost V × List OEv × List PRes)
    (hq : prun C O tpl css r.1 r.2.1 [.addOpts t l c o p (some k), .op (.remove t l c),
      .addOpts t l c o' p' none, .abort k] = .ok q) :
    ∃ e ∈ q.1.ls, e.key = (t, l, c) ∧ e.sig = none ∧ e.once = o' ∧ e.passive = p' := by
  have hi : Inv r.1 := prun_inv cfg st pre r h
  obtain ⟨a1, q1, ha1, hq1, rfl⟩ := prun_cons_ok hq
  obtain ⟨a2, q2, ha2, hq2, rfl⟩ := prun_cons_ok hq1
  obtain ⟨a3, q3, ha3, hq3, rfl⟩ := prun_cons_ok hq2
  obtain ⟨a4, q4, ha4, hq4, rfl⟩ := prun_cons_ok hq3
  simp only [prun, pure, Except.pure, Except.ok.injEq] at hq4; subst hq4
  have hi1 := (pstep_mono hi ha1).1
  have hi2 := (pstep_mono hi1 ha2).1
  -- after the removal no listener has the triple
  have hk2 : ∀ e ∈ a2.1.ls, e.key ≠ (t, l, c) := by
    simp only [pstep] at ha2
    obtain ⟨s', hs, h2⟩ := bind_ok ha2
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨x', _, rfl⟩ := hrem_ok hs
    intro e he hek
    simp [hek] at he
  simp only [pstep] at ha3
  obtain ⟨s3, hs3, h3⟩ := bind_ok ha3
  simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
  obtain ⟨x', _, hc⟩ := hadd_ok hs3
  have hany : a2.1.ls.any (·.key == (t, l, c)) = false := by
    cases ha : a2.1.ls.any (·.key == (t, l, c))
    · rfl
    · obtain ⟨e, he, hek⟩ := List.any_eq_true.mp ha
      exact absurd (by simpa using hek) (hk2 e he)
  rcases hc with ⟨ha, _⟩ | ⟨_, ha, _⟩ | ⟨_, _, rfl⟩
  · simp [sigAborted] at ha
  · rw [hany] at ha; cases ha
  · simp only [pstep, pure, Except.pure, Except.ok.injEq] at ha4; subst ha4
    refine ⟨⟨t, l, c, o', p', none, a2.1.next⟩, ?_, rfl, rfl, rfl, rfl⟩
    simp only [abortK]
    split
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_filter.mpr ⟨List.mem_append_right _ List.mem_cons_self, by simp⟩

end

end SvelteElements.CE.R1920BOpts
