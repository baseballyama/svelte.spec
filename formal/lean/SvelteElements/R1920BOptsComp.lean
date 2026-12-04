/-
  Annex D.12 (SvelteElements), area "r1920b-opts": component events of the runs of
  `R1920BOpts.lean` read the trace (sec-annex-d-elements-r1920b-opts). The listener state of the
  component event registrations of every reachable state is `tstate` of its trace
  (sec-annex-d-elements-r1920b), so every component event calls `dispatchC` of the listener state
  that the trace before it determines: `passive`, `signal`, an abort, a DOM event that removes a
  `once` listener, and `preventDefault()`, `stopPropagation()` and `stopImmediatePropagation()` in
  listeners change nothing there; the calls of `addEventListener` and `removeEventListener` that
  listeners make while a DOM event runs are recorded like any other. Two requirements of chapter 19
  follow for every instance, re-created ones included: ce.event.dispatcher (a listener added after
  the creation is called by component events, whatever its options and whether its signal is
  aborted) and ce.event.remove (a listener removed, also by another listener during a DOM event, is
  not called).
-/
import SvelteElements.R1920BOptsInv

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.R1920BOpts

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.R19
open SvelteElements.CE.R1920B (OEv proj tstate tstep key CompOK key_fold dispatchC_key xpost_key
  compOK_append fold_inst_true fold_reg_keep fold_reg_absent tstate_countInv proj_add_mem
  proj_rem_mem proj_des_mem inst_after_cre)

variable {V : Type}

/-! ## The listener state is the one of the trace -/

/-- The listener state of the component event registrations of `s` is the one that the trace
    `acc` determines (sec-host-event-listeners). -/
def KInv (acc : List OEv) (s : PHost V) : Prop := key s.x.ev = key (tstate (acc.flatMap proj))

/-- No component event (ce.event.dispatcher, sec-addcomponenteventlistener) among the events `e`
    of the trace. -/
def NoComp (e : List OEv) : Prop := ∀ t calls, OEv.comp t calls ∉ e

theorem compOK_append_nocomp (acc e : List OEv) (hacc : CompOK acc) (he : NoComp e) :
    CompOK (acc ++ e) := by
  intro pre t calls suf h
  rcases List.append_eq_append_iff.mp h with ⟨as, _, h2⟩ | ⟨bs, h1, h2⟩
  · exact absurd (by rw [h2]; simp) (he t calls)
  · cases bs with
    | nil => simp at h2; exact absurd (by rw [← h2]; simp) (he t calls)
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact hacc pre t calls bs h1

theorem tstate_snoc (acc : List OEv) (e : OEv) :
    tstate ((acc ++ [e]).flatMap proj) = (proj e).foldl tstep (tstate (acc.flatMap proj)) := by
  simp [tstate, List.flatMap_append, List.foldl_append]

section
variable {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool}

theorem hadd_key {acc : List OEv} {s s' : PHost V} {t : String} {l : Nat} {c once p : Bool}
    {sig : Option Nat} (o' : Bool) (hk : KInv acc s) (h : hadd C O tpl css s t l c once p sig = .ok s') :
    KInv (acc ++ [.add t l c o']) s' := by
  obtain ⟨x', hx, hc⟩ := hadd_ok h
  have hev : s'.x.ev = x'.ev := by rcases hc with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hx' := xstep_add_eq hx
  unfold KInv
  rw [hev, tstate_snoc, hx', xpost_key C O tpl css s.x s.x.h _ (by simp [hstep, pure, Except.pure])]
  simp only [CEInt.tevs, R1920B.proj]
  exact key_fold hk _

theorem hrem_key {acc : List OEv} {s s' : PHost V} {t : String} {l : Nat} {c : Bool}
    (hk : KInv acc s) (h : hrem C O tpl css s t l c = .ok s') :
    KInv (acc ++ [.rem t l c]) s' := by
  obtain ⟨x', hx, rfl⟩ := hrem_ok h
  have hx' := xstep_rem_eq hx
  unfold KInv
  simp only
  rw [tstate_snoc, hx', xpost_key C O tpl css s.x s.x.h _ (by simp [hstep, pure, Except.pure])]
  simp only [CEInt.tevs, R1920B.proj]
  exact key_fold hk _

theorem xevs_proj (xs : XHost V) (h' : Host V) (x : XOp V) :
    (xevs xs (xpost C tpl css xs h' x) x).flatMap R1920B.proj =
      CEInt.tevs xs h' (xpost C tpl css xs h' x) x := by
  cases x <;> first
    | (simp [xevs, CEInt.tevs, R1920B.proj]; done)
    | (simp only [xevs, CEInt.tevs, xpost_h]
       split <;> (try split) <;> simp [R1920B.proj])

theorem nstep_key {acc : List OEv} {s : PHost V} {o : NOp} {r : PHost V × List OEv}
    (hk : KInv acc s) (h : nstep C O tpl css s o = .ok r) :
    KInv (acc ++ r.2) r.1 ∧ NoComp r.2 := by
  cases o with
  | add t l c =>
    simp only [nstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    exact ⟨hadd_key false hk hs, by intro _ _; simp⟩
  | remove t l c =>
    simp only [nstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    exact ⟨hrem_key hk hs, by intro _ _; simp⟩

theorem nrun_key : ∀ (os : List NOp) (acc : List OEv) (s : PHost V) (r : PHost V × List OEv),
    KInv acc s → nrun C O tpl css s os = .ok r → KInv (acc ++ r.2) r.1 ∧ NoComp r.2
  | [], acc, s, r, hk, h => by
    simp only [nrun, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨by simpa using hk, by intro _ _; simp⟩
  | o :: os, acc, s, r, hk, h => by
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    obtain ⟨k1, n1⟩ := nstep_key hk hp
    obtain ⟨k2, n2⟩ := nrun_key os _ p.1 q k1 hq
    refine ⟨by simpa [List.append_assoc] using k2, ?_⟩
    intro t calls hm
    rcases List.mem_append.mp hm with hm | hm
    · exact n1 t calls hm
    · exact n2 t calls hm

theorem dropE_ev (s : PHost V) (u : DL) : (dropE s u).x.ev = s.x.ev := rfl

theorem abortK_ev (s : PHost V) (k : Nat) : (abortK s k).x.ev = s.x.ev := by
  unfold abortK; split <;> rfl

theorem invoke_key (act : Nat → Act) (cn : Bool) (acc : List OEv) :
    ∀ (cl : List DL) (st r : DSt (PHost V)), KInv (acc ++ st.2.2.2) st.1 → NoComp st.2.2.2 →
      invoke (hostOps C O tpl css) act cn cl st = .ok r → KInv (acc ++ r.2.2.2) r.1 ∧ NoComp r.2.2.2
  | [], st, r, hk, hn, h => by
    simp only [invoke, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨hk, hn⟩
  | e :: es, (s, f, inv, tr), r, hk, hn, h => by
    simp only [invoke] at h
    split at h
    · obtain ⟨p, hp, h2⟩ := bind_ok h
      have hk0 : KInv (acc ++ tr) (if e.once then dropE s e else s) := by
        split
        · unfold KInv; rw [dropE_ev]; exact hk
        · exact hk
      obtain ⟨k1, n1⟩ := nrun_key _ _ _ p hk0 hp
      have hk1 : KInv (acc ++ (tr ++ p.2)) p.1 := by simpa [List.append_assoc] using k1
      have hn1 : NoComp (tr ++ p.2) := by
        intro t calls hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hn t calls hm
        · exact n1 t calls hm
      split at h2
      · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact ⟨hk1, hn1⟩
      · exact invoke_key act cn acc es _ r hk1 hn1 h2
    · exact invoke_key act cn acc es _ r hk hn h

theorem domEvent_key (act : Nat → Act) (cn : Bool) (t : String) (acc : List OEv) {s : PHost V}
    {r : DSt (PHost V)} (hk : KInv acc s) (h : domEvent (hostOps C O tpl css) act cn t s = .ok r) :
    KInv (acc ++ r.2.2.2) r.1 ∧ NoComp r.2.2.2 := by
  unfold domEvent at h
  obtain ⟨r1, h1, h2⟩ := bind_ok h
  have k1 := invoke_key act cn acc _ _ r1 (by simpa using hk) (by intro _ _; simp) h1
  split at h2
  · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact k1
  · exact invoke_key act cn acc _ _ r k1.1 k1.2 h2

/-- One step keeps `KInv` and `CompOK`: the component event of the step, if any, calls
    `dispatchC` of the listener state of the trace before it. -/
theorem pstep_key {acc : List OEv} {s : PHost V} {o : POp V} {r : PHost V × List OEv × PRes}
    (hk : KInv acc s) (hok : CompOK acc) (h : pstep C O tpl css s o = .ok r) :
    KInv (acc ++ r.2.1) r.1 ∧ CompOK (acc ++ r.2.1) := by
  cases o with
  | op x =>
    cases x with
    | add t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      exact ⟨hadd_key false hk hs, compOK_append_nocomp _ _ hok (by intro _ _; simp)⟩
    | remove t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      exact ⟨hrem_key hk hs, compOK_append_nocomp _ _ hok (by intro _ _; simp)⟩
    | _ =>
      simp only [pstep] at h
      obtain ⟨x', hx, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      obtain ⟨h', hs, rfl⟩ := xstep_ok hx
      refine ⟨?_, compOK_append_nocomp _ _ hok ?_⟩
      · unfold KInv
        simp only
        rw [xpost_key C O tpl css s.x h' _ hs]
        simp only [tstate, List.flatMap_append, List.foldl_append]
        rw [xevs_proj]
        exact key_fold hk _
      · intro t calls hm
        simp only [xevs] at hm
        split at hm <;> (try split at hm) <;> simp at hm
  | addOpts t l c once p sig =>
    simp only [pstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    exact ⟨hadd_key once hk hs, compOK_append_nocomp _ _ hok (by intro _ _; simp)⟩
  | abort k =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨?_, by simpa using hok⟩
    unfold KInv at hk ⊢; rw [abortK_ev]; simpa using hk
  | domFire t cn act =>
    simp only [pstep] at h
    obtain ⟨q, hq, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨k1, n1⟩ := domEvent_key act cn t acc hk hq
    refine ⟨?_, ?_⟩
    · unfold KInv at k1 ⊢
      simp only
      rw [← List.append_assoc, tstate_snoc]
      simpa [R1920B.proj] using k1
    · rw [← List.append_assoc]
      exact compOK_append_nocomp _ _ (compOK_append_nocomp _ _ hok n1) (by intro _ _; simp)
  | compFire t =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨?_, compOK_append acc _ hok (by simp) ?_⟩
    · unfold KInv at hk ⊢; simp only; rw [tstate_snoc]; simpa [R1920B.proj] using hk
    · intro t' calls hm
      simp only [List.mem_singleton, OEv.comp.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact dispatchC_key hk t'

theorem prun_key : ∀ (os : List (POp V)) (s : PHost V) (acc : List OEv)
    (r : PHost V × List OEv × List PRes), KInv acc s → CompOK acc →
      prun C O tpl css s acc os = .ok r → KInv r.2.1 r.1 ∧ CompOK r.2.1
  | [], s, acc, r, hk, hok, h => by
    simp only [prun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨hk, hok⟩
  | o :: os, s, acc, r, hk, hok, h => by
    obtain ⟨p, q, hp, hq, rfl⟩ := prun_cons_ok h
    obtain ⟨k1, o1⟩ := pstep_key hk hok hp
    exact prun_key os p.1 _ q k1 o1 hq

/-- **Component events read the trace, whatever the options of the listeners**
    (sec-addcomponenteventlistener step 1, ce.event.dispatcher, ce.event.dispatcher-not-dom,
    sec-host-addeventlistener, sec-host-removeeventlistener, sec-host-connected steps 16 and 17,
    sec-host-disconnected step 2). For every program from a new element, with additions with any
    `capture`, `once`, `passive` and `signal`, aborts, DOM events whose listeners prevent the
    default, stop the event and add and remove listeners, component events, connections,
    disconnections and re-creations, every component event of type `t` in the trace called exactly
    `dispatchC` of the listener state `tstate` of the events before it (with the flags forgotten):
    only the calls of the element's `addEventListener` and `removeEventListener`, top-level or made
    by a listener while a DOM event runs, and the creations and destructions change it. -/
theorem opts_comp_calls (cfg : ShadowCfg) (st : Bool) (os : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] os = .ok r)
    (pre : List OEv) (t : String) (calls : List Nat) (suf : List OEv)
    (he : r.2.1 = pre ++ .comp t calls :: suf) :
    calls = dispatchC (tstate (pre.flatMap proj)) t :=
  (prun_key os _ [] r (by simp [KInv, PHost.new, XHost.new, tstate, key])
    (fun pre _ _ _ h => by cases pre <;> simp at h) h).2 pre t calls suf he

end

/-! ## Two requirements for every trace whose component events read it -/

/-- `added_after_called` of sec-annex-d-elements-r1920b for every trace that satisfies `CompOK`. -/
theorem added_after_of (tr : List OEv) (hok : CompOK tr)
    (a mid mid2 suf : List OEv) (R : List (String × Nat)) (t : String) (l : Nat) (c o : Bool)
    (calls : List Nat)
    (he : tr = a ++ .cre R :: mid ++ .add t l c o :: mid2 ++ .comp t calls :: suf)
    (hd : OEv.des ∉ mid) (hd2 : OEv.des ∉ mid2) (hrem : ∀ c', OEv.rem t l c' ∉ mid2) :
    l ∈ calls := by
  have hc := hok (a ++ OEv.cre R :: mid ++ OEv.add t l c o :: mid2) t calls suf (by rw [he]; (try simp))
  have hi := inst_after_cre a mid R hd
  have e1 : tstate ((a ++ OEv.cre R :: mid ++ [OEv.add t l c o]).flatMap proj) =
      tstep (tstate ((a ++ OEv.cre R :: mid).flatMap proj)) (.add (t, l)) := by
    simp [tstate, List.flatMap_append, List.foldl_append, R1920B.proj]
  have hreg : (t, l) ∈ (tstate ((a ++ OEv.cre R :: mid ++ [OEv.add t l c o]).flatMap proj)).regs := by
    rw [e1]; simp only [tstep, addL, hi]; simp
  have hi2 : (tstate ((a ++ OEv.cre R :: mid ++ [OEv.add t l c o]).flatMap proj)).inst = true := by
    rw [e1]; simp only [tstep, addL, hi]
  have hk := fold_reg_keep (t, l) (mid2.flatMap proj) _ hi2 hreg (proj_des_mem hd2)
    (proj_rem_mem hrem)
  have hk2 := fold_inst_true (mid2.flatMap proj) _ hi2 (proj_des_mem hd2)
  have heq : tstate ((a ++ OEv.cre R :: mid ++ OEv.add t l c o :: mid2).flatMap proj) =
      (mid2.flatMap proj).foldl tstep
        (tstate ((a ++ OEv.cre R :: mid ++ [OEv.add t l c o]).flatMap proj)) := by
    simp [tstate, List.flatMap_append, List.foldl_append]
  rw [heq] at hc
  rw [hc]
  simp only [dispatchC, hk2, ite_true, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨(t, l), ⟨hk, rfl⟩, rfl⟩

/-- `removed_not_called` of sec-annex-d-elements-r1920b for every trace that satisfies `CompOK`. -/
theorem removed_not_of (tr : List OEv) (hok : CompOK tr)
    (a mid mid2 suf : List OEv) (R : List (String × Nat)) (t : String) (l : Nat) (c : Bool)
    (calls : List Nat)
    (he : tr = a ++ .cre R :: mid ++ .rem t l c :: mid2 ++ .comp t calls :: suf)
    (hd : OEv.des ∉ mid) (hd2 : OEv.des ∉ mid2) (hadd : ∀ c' o', OEv.add t l c' o' ∉ mid2)
    (hdup : ((a ++ OEv.cre R :: mid).flatMap proj).count (.add (t, l)) ≤ 1) :
    l ∉ calls := by
  have hc := hok (a ++ OEv.cre R :: mid ++ OEv.rem t l c :: mid2) t calls suf (by rw [he]; (try simp))
  have hi := inst_after_cre a mid R hd
  obtain ⟨hcnt, -, -⟩ := tstate_countInv (t, l) ((a ++ OEv.cre R :: mid).flatMap proj)
  have e1 : tstate ((a ++ OEv.cre R :: mid ++ [OEv.rem t l c]).flatMap proj) =
      tstep (tstate ((a ++ OEv.cre R :: mid).flatMap proj)) (.rem (t, l)) := by
    simp [tstate, List.flatMap_append, List.foldl_append, R1920B.proj]
  have hreg : (t, l) ∉ (tstate ((a ++ OEv.cre R :: mid ++ [OEv.rem t l c]).flatMap proj)).regs := by
    rw [e1]
    simp only [tstep, removeReq, removeSpec, hi, ite_true]
    intro hm
    have h1 := List.count_pos_iff.mpr hm
    have h2 := List.count_erase_self (a := (t, l))
      (l := (tstate ((a ++ OEv.cre R :: mid).flatMap proj)).regs)
    omega
  have hi2 : (tstate ((a ++ OEv.cre R :: mid ++ [OEv.rem t l c]).flatMap proj)).inst = true := by
    rw [e1]; simp only [tstep, removeReq, removeSpec, hi]
  have hk := fold_reg_absent (t, l) (mid2.flatMap proj) _ hi2 hreg (proj_des_mem hd2)
    (proj_add_mem hadd)
  have heq : tstate ((a ++ OEv.cre R :: mid ++ OEv.rem t l c :: mid2).flatMap proj) =
      (mid2.flatMap proj).foldl tstep
        (tstate ((a ++ OEv.cre R :: mid ++ [OEv.rem t l c]).flatMap proj)) := by
    simp [tstate, List.flatMap_append, List.foldl_append]
  rw [heq] at hc
  rw [hc]
  simp only [dispatchC]
  split
  · simp only [List.mem_map, List.mem_filter, beq_iff_eq, not_exists, not_and]
    intro p hp hpl
    obtain ⟨p1, p2⟩ := p
    simp only at hpl hp
    obtain ⟨hp, rfl⟩ := hp
    subst hpl
    exact hk hp
  · simp

section
variable {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool}

/-- **A listener added after a creation is called by component events, whatever its options**
    (ce.event.dispatcher, last sentence; sec-host-addeventlistener steps 1 and 2 do not read the
    options; sec-addcomponenteventlistener step 1). For every program from a new element, in its
    trace: a creation (the first or a re-creation), then events without a destruction, then
    `addEventListener(t, l, options)` with any options (`capture`, `once`, `passive`, a `signal`
    that is already aborted or that is aborted later), then events without a destruction and
    without `removeEventListener(t, l, …)` (top-level or made by a listener during a DOM event),
    then a component event of type `t`: it calls `l`. Aborting the signal removes only the DOM
    listener (DOM add an event listener step 7 runs DOM's "remove an event listener", not the
    element's `removeEventListener`), so the component event registration stays. -/
theorem opts_added_after_called (cfg : ShadowCfg) (st : Bool) (os : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] os = .ok r)
    (a mid mid2 suf : List OEv) (R : List (String × Nat)) (t : String) (l : Nat) (c o : Bool)
    (calls : List Nat)
    (he : r.2.1 = a ++ .cre R :: mid ++ .add t l c o :: mid2 ++ .comp t calls :: suf)
    (hd : OEv.des ∉ mid) (hd2 : OEv.des ∉ mid2) (hrem : ∀ c', OEv.rem t l c' ∉ mid2) :
    l ∈ calls :=
  added_after_of r.2.1 (prun_key os _ [] r (by simp [KInv, PHost.new, XHost.new, tstate, key])
    (fun pre _ _ _ h => by cases pre <;> simp at h) h).2 a mid mid2 suf R t l c o calls he hd hd2 hrem

/-- **A listener removed while the instance exists is no longer called by its component events**
    (ce.event.remove, sec-host-removeeventlistener step 3), also when the removal is made by
    another listener while a DOM event runs, for every instance, under the hypothesis of
    `removed_not_called` (Annex E: at most one addition of `l` for `t` before the removal). -/
theorem opts_removed_not_called (cfg : ShadowCfg) (st : Bool) (os : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] os = .ok r)
    (a mid mid2 suf : List OEv) (R : List (String × Nat)) (t : String) (l : Nat) (c : Bool)
    (calls : List Nat)
    (he : r.2.1 = a ++ .cre R :: mid ++ .rem t l c :: mid2 ++ .comp t calls :: suf)
    (hd : OEv.des ∉ mid) (hd2 : OEv.des ∉ mid2) (hadd : ∀ c' o', OEv.add t l c' o' ∉ mid2)
    (hdup : ((a ++ OEv.cre R :: mid).flatMap proj).count (.add (t, l)) ≤ 1) :
    l ∉ calls :=
  removed_not_of r.2.1 (prun_key os _ [] r (by simp [KInv, PHost.new, XHost.new, tstate, key])
    (fun pre _ _ _ h => by cases pre <;> simp at h) h).2 a mid mid2 suf R t l c calls he hd hd2 hadd hdup

end

end SvelteElements.CE.R1920BOpts
