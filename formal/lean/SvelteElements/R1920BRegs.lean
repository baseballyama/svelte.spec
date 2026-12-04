/-
  Annex D.12 (SvelteElements), area "r1920b": the component event registrations of every state of
  the runs with `once` (sec-annex-d-elements-r19), read from the trace `otrace`
  (`R1920BTrace.lean`), and two requirements of chapter 19 that hold for every instance, the
  re-created ones included: ce.event.dispatcher (listeners added after the creation of an instance
  are called by its component events) and ce.event.remove (a listener removed while the instance
  exists is no longer called by its component events). See spec/93-annex-d-formal/12-elements.md
  (sec-annex-d-elements-r1920b).
-/
import SvelteElements.R1920BTrace

namespace SvelteElements.CE.R1920B

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.CEInt (TEv pendOf pendStep creates destroys split_snoc)
open SvelteElements.CE.R19

variable {V : Type}

/-! ## The listener state that the events of a trace determine -/

/-- The effect of one event of `xtrace` on the listener state of the element
    (sec-host-event-listeners): an addition is sec-host-addeventlistener steps 1 and 2 (`addL`), a
    removal is sec-host-removeeventlistener steps 1 and 2 (`removeReq`), a creation is
    sec-host-connected steps 16 and 17 (`createE`), and a destruction is sec-host-disconnected
    step 2 (no instance, no registrations; [[PendingListeners]] is kept). -/
def tstep (h : EvHost) : TEv → EvHost
  | .add p => addL h p.1 p.2
  | .rem p => removeReq h p.1 p.2
  | .cre _ => createE h
  | .des => { h with inst := false, regs := [] }

/-- The listener state after the events `tr` from a new element (sec-host-event-listeners,
    sec-createcustomelementclass: no pending listener, no instance). -/
def tstate (tr : List TEv) : EvHost := tr.foldl tstep EvHost.new

/-- The parts of the listener state that component events read and that later creations read
    (sec-host-event-listeners): [[PendingListeners]], the registrations
    (sec-addcomponenteventlistener) and whether an instance exists. The DOM listeners are kept
    separately by the composed host (ce.event.dom-listener). -/
def key (h : EvHost) : List (String × Nat) × List (String × Nat) × Bool :=
  (h.pending, h.regs, h.inst)

theorem key_tstep {h1 h2 : EvHost} (hk : key h1 = key h2) (e : TEv) :
    key (tstep h1 e) = key (tstep h2 e) := by
  simp only [key, Prod.mk.injEq] at hk
  obtain ⟨h1p, h1r, h1i⟩ := hk
  cases e with
  | cre R =>
    simp only [tstep, createE, h1i]
    split <;> simp [key, h1p, h1r, h1i]
  | _ => simp [tstep, key, addL, removeReq, removeSpec, h1p, h1r, h1i]

theorem key_fold {h1 h2 : EvHost} (hk : key h1 = key h2) :
    ∀ (tr : List TEv), key (tr.foldl tstep h1) = key (tr.foldl tstep h2)
  | [] => hk
  | e :: tr => by simp only [List.foldl_cons]; exact key_fold (key_tstep hk e) tr

theorem dispatchC_key {h1 h2 : EvHost} (hk : key h1 = key h2) (t : String) :
    dispatchC h1 t = dispatchC h2 t := by
  simp only [key, Prod.mk.injEq] at hk
  simp [dispatchC, hk.2.1, hk.2.2]

/-- One step of the composed host changes the listener state as its events say. -/
theorem xpost_key (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (xs : XHost V)
    (h' : Host V) (op : XOp V) (hh : hstep C O xs.h op = .ok h') :
    key (xpost C tpl css xs h' op).ev =
      key ((CEInt.tevs xs h' (xpost C tpl css xs h' op) op).foldl tstep xs.ev) := by
  cases op with
  | add t l c =>
    have : h' = xs.h := by
      simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh; exact hh.symm
    subst this
    have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
    have hd : (xs.h.inst.isSome && xs.h.inst.isNone) = false := by cases xs.h.inst <;> rfl
    simp [xpost, xlife, xmid, hc, hd, CEInt.tevs, tstep]
  | remove t l c =>
    have : h' = xs.h := by
      simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh; exact hh.symm
    subst this
    have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
    have hd : (xs.h.inst.isSome && xs.h.inst.isNone) = false := by cases xs.h.inst <;> rfl
    simp [xpost, xlife, xmid, hc, hd, CEInt.tevs, tstep]
  | _ =>
    simp only [CEInt.tevs]
    unfold creates destroys
    simp only [xpost, xfirst_ev]
    unfold xlife
    split
    · simp [xmid, tstep]
    · split <;> simp [xmid, tstep]

/-- Every component event of the trace (`.comp t calls`), with the trace `pre` before it, called
    the listeners that `dispatchC` (sec-addcomponenteventlistener step 1, ce.event.dispatcher)
    gives for the listener state that `pre` determines. -/
def CompOK (tr : List OEv) : Prop :=
  ∀ pre t calls suf, tr = pre ++ .comp t calls :: suf →
    calls = dispatchC (tstate (pre.flatMap proj)) t

theorem compOK_append (acc : List OEv) (e : List OEv) (hacc : CompOK acc) (hlen : e.length ≤ 1)
    (he : ∀ t calls, OEv.comp t calls ∈ e → calls = dispatchC (tstate (acc.flatMap proj)) t) :
    CompOK (acc ++ e) := by
  match e, hlen with
  | [], _ => simpa using hacc
  | [e], _ =>
    intro pre t calls suf hL
    rcases split_snoc pre suf acc (.comp t calls) e hL.symm with ⟨_, rfl, rfl⟩ | ⟨suf', _, hacc'⟩
    · exact he t calls (List.mem_singleton_self _)
    · exact hacc pre t calls suf' hacc'

theorem oevs_length (s s' : OHost V) (calls : List Nat) (o : OOp V) :
    (oevs s s' calls o).length ≤ 1 := by
  cases o with
  | op x => cases x <;> simp only [oevs] <;> (try split) <;> (try split) <;> simp
  | _ => simp [oevs]

/-- The invariant of `otrace`: the listener state of the element is the one that the events so
    far determine, and every component event so far called the listeners that the events before
    it determine. -/
theorem otrace_comp (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (os : List (OOp V)) (s : OHost V) (acc : List OEv) (r : OHost V × List OEv),
      key s.x.ev = key (tstate (acc.flatMap proj)) → CompOK acc →
      otrace C O tpl css s acc os = .ok r →
      key r.1.x.ev = key (tstate (r.2.flatMap proj)) ∧ CompOK r.2
  | [], s, acc, r, hk, hok, h => by
    simp only [otrace, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨hk, hok⟩
  | o :: os, s, acc, r, hk, hok, h => by
    simp only [otrace, bind, Except.bind] at h
    cases hst : ostep C O tpl css s o with
    | error e => rw [hst] at h; cases h
    | ok p =>
      rw [hst] at h
      simp only at h
      obtain ⟨s', calls⟩ := p
      apply otrace_comp C O tpl css os s' _ r _ _ h
      · -- the listener state after the step
        simp only [tstate] at hk
        simp only [tstate, List.flatMap_append, List.foldl_append]
        cases o with
        | op x =>
          simp only [ostep, bind, Except.bind] at hst
          cases hx : xstep C O tpl css s.x x with
          | error e => rw [hx] at hst; cases hst
          | ok x' =>
            rw [hx] at hst
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            obtain ⟨h', hs, rfl⟩ := xstep_ok hx
            rw [xpost_key C O tpl css s.x h' x hs]
            have hp : (oevs s ⟨xpost C tpl css s.x h' x, onceAfter s.once x⟩ [] (.op x)).flatMap proj
                = CEInt.tevs s.x h' (xpost C tpl css s.x h' x) x := by
              cases x <;> first
                | (simp [oevs, CEInt.tevs, proj]; done)
                | (simp only [oevs, CEInt.tevs, xpost_h]
                   split <;> (try split) <;> simp [proj])
            rw [hp]
            exact key_fold hk _
        | addOnce t l c =>
          simp only [ostep, bind, Except.bind] at hst
          cases hx : xstep C O tpl css s.x (.add t l c) with
          | error e => rw [hx] at hst; cases hst
          | ok x' =>
            rw [hx] at hst
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            obtain ⟨h', hs, rfl⟩ := xstep_ok hx
            rw [xpost_key C O tpl css s.x h' (.add t l c) hs]
            simp only [oevs, proj, CEInt.tevs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact key_fold hk _
        | domFire t =>
          simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          simpa [oevs, proj] using hk
        | compFire t =>
          simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          simpa [oevs, proj] using hk
      · -- the component event of the step, if any
        apply compOK_append acc _ hok (oevs_length s s' calls o)
        intro t' calls' hm
        cases o with
        | op x =>
          exfalso
          cases x <;> simp only [oevs] at hm <;> (try split at hm) <;> (try split at hm) <;>
            simp at hm
        | addOnce _ _ _ => simp [oevs] at hm
        | domFire _ => simp [oevs] at hm
        | compFire t =>
          simp only [oevs, List.mem_singleton, OEv.comp.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          exact dispatchC_key hk t'

/-- **Component events read the trace** (sec-addcomponenteventlistener step 1,
    ce.event.dispatcher, ce.event.dispatcher-not-dom, sec-host-addeventlistener,
    sec-host-removeeventlistener, sec-host-connected steps 16 and 17, sec-host-disconnected step
    2). For every program from a new element, with additions with or without `capture` and `once`,
    removals, DOM events, component events, connections, disconnections and re-creations, every
    component event of type `t` in the trace called exactly the listeners that `dispatchC` gives for
    the listener state `tstate` of the events before it with the flags forgotten and the DOM and
    component events dropped: neither `capture`, nor `once`, nor a DOM event (which may remove a
    `once` listener from the DOM listeners) changes which listeners a component event calls. -/
theorem comp_calls (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (st : Bool) (os : List (OOp V)) (r : OHost V × List OEv)
    (h : otrace C O tpl css (OHost.new cfg st) [] os = .ok r)
    (pre : List OEv) (t : String) (calls : List Nat) (suf : List OEv)
    (he : r.2 = pre ++ .comp t calls :: suf) :
    calls = dispatchC (tstate (pre.flatMap proj)) t :=
  (otrace_comp C O tpl css os _ [] r (by simp [XHost.new, OHost.new, tstate, key])
    (fun pre _ _ _ h => by cases pre <;> simp at h) h).2 pre t calls suf he

/-! ## Two requirements for every instance, the re-created ones included -/

theorem tstep_inst_true (h : EvHost) (e : TEv) (hi : h.inst = true) (hd : e ≠ .des) :
    (tstep h e).inst = true := by
  cases e with
  | add p => simp [tstep, addL, hi]
  | rem p => simp [tstep, removeReq, removeSpec, hi]
  | cre R => simp [tstep, createE, hi]
  | des => exact absurd rfl hd

theorem fold_inst_true : ∀ (tr : List TEv) (h : EvHost), h.inst = true → TEv.des ∉ tr →
    (tr.foldl tstep h).inst = true
  | [], _, hi, _ => hi
  | e :: tr, h, hi, hd => by
    simp only [List.foldl_cons]
    exact fold_inst_true tr _ (tstep_inst_true h e hi (fun he => hd (he ▸ List.mem_cons_self ..)))
      (fun h' => hd (List.mem_cons_of_mem _ h'))

/-- While an instance exists, a registration stays until it is removed. -/
theorem fold_reg_keep (p : String × Nat) : ∀ (tr : List TEv) (h : EvHost), h.inst = true →
    p ∈ h.regs → TEv.des ∉ tr → TEv.rem p ∉ tr → p ∈ (tr.foldl tstep h).regs
  | [], _, _, hp, _, _ => hp
  | e :: tr, h, hi, hp, hd, hr => by
    simp only [List.foldl_cons]
    have hd' : e ≠ .des := fun he => hd (he ▸ List.mem_cons_self ..)
    apply fold_reg_keep p tr _ (tstep_inst_true h e hi hd') _
      (fun h' => hd (List.mem_cons_of_mem _ h')) (fun h' => hr (List.mem_cons_of_mem _ h'))
    cases e with
    | add q => simp [tstep, addL, hi, hp]
    | rem q =>
      have : q ≠ p := by intro hq; subst hq; exact hr (List.mem_cons_self ..)
      simp only [tstep, removeReq, removeSpec, hi, ↓reduceIte]
      exact (List.mem_erase_of_ne (Ne.symm this)).mpr hp
    | cre R => simp [tstep, createE, hi, hp]
    | des => exact absurd rfl hd'

/-- While an instance exists, a listener without registration gets none until it is added. -/
theorem fold_reg_absent (p : String × Nat) : ∀ (tr : List TEv) (h : EvHost), h.inst = true →
    p ∉ h.regs → TEv.des ∉ tr → TEv.add p ∉ tr → p ∉ (tr.foldl tstep h).regs
  | [], _, _, hp, _, _ => hp
  | e :: tr, h, hi, hp, hd, ha => by
    simp only [List.foldl_cons]
    have hd' : e ≠ .des := fun he => hd (he ▸ List.mem_cons_self ..)
    apply fold_reg_absent p tr _ (tstep_inst_true h e hi hd') _
      (fun h' => hd (List.mem_cons_of_mem _ h')) (fun h' => ha (List.mem_cons_of_mem _ h'))
    cases e with
    | add q =>
      have : q ≠ p := by intro hq; subst hq; exact ha (List.mem_cons_self ..)
      simp [tstep, addL, hi, hp, Ne.symm this]
    | rem q =>
      simp only [tstep, removeReq, removeSpec, hi, ↓reduceIte]
      exact fun hm => hp (List.mem_of_mem_erase hm)
    | cre R => simp [tstep, createE, hi, hp]
    | des => exact absurd rfl hd'

/-- The number of registrations and pending entries of a listener is at most the number of its
    additions, and there is no registration without an instance (sec-host-addeventlistener
    steps 1 and 2, sec-host-connected step 16 with step 2, sec-host-disconnected step 2). -/
def CountInv (p : String × Nat) (h : EvHost) (n : Nat) : Prop :=
  h.regs.count p ≤ n ∧ h.pending.count p ≤ n ∧ (h.inst = false → h.regs = [])

theorem count_erase_le (l : List (String × Nat)) (p q : String × Nat) :
    (l.erase q).count p ≤ l.count p := by
  rw [List.count_erase]; split <;> omega

theorem countInv_step (p : String × Nat) (h : EvHost) (n : Nat) (hi : CountInv p h n) (e : TEv) :
    CountInv p (tstep h e) (n + if e = .add p then 1 else 0) := by
  obtain ⟨hr, hp, hz⟩ := hi
  cases e with
  | add q =>
    by_cases hq : q = p
    · subst hq
      rw [show (if TEv.add q = TEv.add q then 1 else 0) = 1 by simp]
      refine ⟨?_, ?_, ?_⟩
      · simp only [tstep, addL]; split <;> (try simp [List.count_append]) <;> omega
      · simp only [tstep, addL]; simp [List.count_append]; omega
      · simp only [tstep, addL]; intro h0; (try simp only at h0); simp [h0, hz h0]
    · rw [show (if TEv.add q = TEv.add p then 1 else 0) = 0 by simp [hq], Nat.add_zero]
      have h0 : [(q.1, q.2)].count p = 0 := by
        rw [List.count_eq_zero]; simp only [List.mem_singleton]; intro h'; exact hq (by rw [h'])
      refine ⟨?_, ?_, ?_⟩
      · simp only [tstep, addL]; split <;> simp only [List.count_append, h0, Nat.add_zero, hr]
      · simp only [tstep, addL, List.count_append, h0, Nat.add_zero]; exact hp
      · simp only [tstep, addL]; intro h0; (try simp only at h0); simp [h0, hz h0]
  | rem q =>
    rw [show (if TEv.rem q = TEv.add p then 1 else 0) = 0 by simp, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · simp only [tstep, removeReq, removeSpec]
      split
      · exact Nat.le_trans (count_erase_le _ _ _) hr
      · exact hr
    · simp only [tstep, removeReq, removeSpec]
      exact Nat.le_trans (count_erase_le _ _ _) hp
    · simp only [tstep, removeReq, removeSpec]; intro h0; (try simp only at h0); simp [h0, hz h0]
  | cre R =>
    rw [show (if TEv.cre R = TEv.add p then 1 else 0) = 0 by simp, Nat.add_zero]
    simp only [tstep, createE]
    split
    · exact ⟨hr, hp, hz⟩
    · rename_i hn
      have h0 : h.inst = false := by simpa using hn
      refine ⟨?_, ?_, ?_⟩
      · simp [hz h0, hp]
      · simp
      · simp
  | des =>
    rw [show (if TEv.des = TEv.add p then 1 else 0) = 0 by simp, Nat.add_zero]
    exact ⟨by simp [tstep], by simpa [tstep] using hp, fun _ => by simp [tstep]⟩

theorem countInv_fold (p : String × Nat) : ∀ (tr : List TEv) (h : EvHost) (n : Nat),
    CountInv p h n → CountInv p (tr.foldl tstep h) (n + tr.count (.add p))
  | [], _, n, hi => by simpa using hi
  | e :: tr, h, n, hi => by
    simp only [List.foldl_cons, List.count_cons]
    have := countInv_fold p tr _ _ (countInv_step p h n hi e)
    have he : (if e = .add p then 1 else 0) = (if (e == .add p) = true then 1 else 0) := by
      simp
    rw [he] at this
    simpa [Nat.add_assoc, Nat.add_comm (if _ then 1 else 0)] using this

theorem tstate_countInv (p : String × Nat) (tr : List TEv) :
    CountInv p (tstate tr) (tr.count (.add p)) := by
  have := countInv_fold p tr EvHost.new 0 ⟨by simp [EvHost.new], by simp [EvHost.new],
    fun _ => rfl⟩
  simpa [tstate] using this

theorem proj_add_mem {t : String} {l : Nat} {mid : List OEv}
    (h : ∀ c o, OEv.add t l c o ∉ mid) : TEv.add (t, l) ∉ mid.flatMap proj := by
  intro hm
  obtain ⟨e, he, hm'⟩ := List.mem_flatMap.mp hm
  cases e with
  | add t' l' c o =>
    simp only [proj, List.mem_singleton, TEv.add.injEq, Prod.mk.injEq] at hm'
    obtain ⟨rfl, rfl⟩ := hm'
    exact h c o he
  | _ => simp [proj] at hm'

theorem proj_rem_mem {t : String} {l : Nat} {mid : List OEv}
    (h : ∀ c, OEv.rem t l c ∉ mid) : TEv.rem (t, l) ∉ mid.flatMap proj := by
  intro hm
  obtain ⟨e, he, hm'⟩ := List.mem_flatMap.mp hm
  cases e with
  | rem t' l' c =>
    simp only [proj, List.mem_singleton, TEv.rem.injEq, Prod.mk.injEq] at hm'
    obtain ⟨rfl, rfl⟩ := hm'
    exact h c he
  | _ => simp [proj] at hm'

theorem proj_des_mem {mid : List OEv} (h : OEv.des ∉ mid) : TEv.des ∉ mid.flatMap proj := by
  intro hm
  obtain ⟨e, he, hm'⟩ := List.mem_flatMap.mp hm
  cases e with
  | des => exact h he
  | _ => simp [proj] at hm'

/-- After a creation, the instance exists until a destruction. -/
theorem inst_after_cre (a mid : List OEv) (R : List (String × Nat)) (hd : OEv.des ∉ mid) :
    (tstate ((a ++ OEv.cre R :: mid).flatMap proj)).inst = true := by
  simp only [tstate, List.flatMap_append, List.flatMap_cons, proj, List.foldl_append,
    List.cons_append, List.nil_append, List.foldl_cons]
  apply fold_inst_true _ _ _ (proj_des_mem hd)
  simp only [tstep, createE]; split <;> simp_all

/-- **Listeners added after the creation of an instance are called by its component events**
    (ce.event.dispatcher, last sentence, which holds for every instance including one created
    when the element is connected again; sec-host-addeventlistener step 2,
    sec-addcomponenteventlistener step 1). For every program from a new element, in its trace: a
    creation (the first or a re-creation), then events without a destruction, then
    `addEventListener(t, l, { capture: c, once: o })`, then events without a destruction and
    without `removeEventListener(t, l, …)` for any `capture`, then a component event of type `t`:
    that component event calls `l`. DOM events in between, which invoke `l` and, when `o` is true,
    make DOM remove it, do not change this. No hypothesis restricts duplicate additions or the
    listeners added before the creation. -/
theorem added_after_called (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (st : Bool) (os : List (OOp V)) (r : OHost V × List OEv)
    (h : otrace C O tpl css (OHost.new cfg st) [] os = .ok r)
    (a mid mid2 suf : List OEv) (R : List (String × Nat)) (t : String) (l : Nat) (c o : Bool)
    (calls : List Nat)
    (he : r.2 = a ++ .cre R :: mid ++ .add t l c o :: mid2 ++ .comp t calls :: suf)
    (hd : OEv.des ∉ mid) (hd2 : OEv.des ∉ mid2) (hrem : ∀ c', OEv.rem t l c' ∉ mid2) :
    l ∈ calls := by
  have hc := comp_calls C O tpl css cfg st os r h (a ++ OEv.cre R :: mid ++ OEv.add t l c o :: mid2)
    t calls suf (by rw [he]; (try simp))
  have hi := inst_after_cre a mid R hd
  have e1 : tstate ((a ++ OEv.cre R :: mid ++ [OEv.add t l c o]).flatMap proj) =
      tstep (tstate ((a ++ OEv.cre R :: mid).flatMap proj)) (.add (t, l)) := by
    simp [tstate, List.flatMap_append, List.foldl_append, proj]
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

/-- **A listener removed while the instance exists is no longer called** (ce.event.remove,
    sec-host-removeeventlistener step 2, sec-addcomponenteventlistener step 1), for every
    instance including a re-created one. For every program from a new element, in its trace: a
    creation (the first or a re-creation), then events without a destruction, then
    `removeEventListener(t, l, { capture: c })`, then events without a destruction and without a
    new `addEventListener(t, l, …)`, then a component event of type `t`: that component event does
    not call `l`, provided `l` was added for `t` at most once before the removal (how many
    registrations a removal removes after several additions is implementation-defined,
    sec-annex-e-custom-elements-list). Whether `l` was added before or after the creation does not
    matter. -/
theorem removed_not_called (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (st : Bool) (os : List (OOp V)) (r : OHost V × List OEv)
    (h : otrace C O tpl css (OHost.new cfg st) [] os = .ok r)
    (a mid mid2 suf : List OEv) (R : List (String × Nat)) (t : String) (l : Nat) (c : Bool)
    (calls : List Nat)
    (he : r.2 = a ++ .cre R :: mid ++ .rem t l c :: mid2 ++ .comp t calls :: suf)
    (hd : OEv.des ∉ mid) (hd2 : OEv.des ∉ mid2) (hadd : ∀ c' o', OEv.add t l c' o' ∉ mid2)
    (hdup : ((a ++ OEv.cre R :: mid).flatMap proj).count (.add (t, l)) ≤ 1) :
    l ∉ calls := by
  have hc := comp_calls C O tpl css cfg st os r h (a ++ OEv.cre R :: mid ++ OEv.rem t l c :: mid2)
    t calls suf (by rw [he]; (try simp))
  have hi := inst_after_cre a mid R hd
  obtain ⟨hcnt, -, -⟩ := tstate_countInv (t, l) ((a ++ OEv.cre R :: mid).flatMap proj)
  have hreg : (t, l) ∉ (tstate ((a ++ OEv.cre R :: mid ++ [OEv.rem t l c]).flatMap proj)).regs := by
    have e1 : tstate ((a ++ OEv.cre R :: mid ++ [OEv.rem t l c]).flatMap proj) =
        tstep (tstate ((a ++ OEv.cre R :: mid).flatMap proj)) (.rem (t, l)) := by
      simp [tstate, List.flatMap_append, List.foldl_append, proj]
    rw [e1]
    simp only [tstep, removeReq, removeSpec, hi, ite_true]
    intro hm
    have h1 := List.count_pos_iff.mpr hm
    have h2 := List.count_erase_self (a := (t, l))
      (l := (tstate ((a ++ OEv.cre R :: mid).flatMap proj)).regs)
    omega
  have hi2 : (tstate ((a ++ OEv.cre R :: mid ++ [OEv.rem t l c]).flatMap proj)).inst = true := by
    have e1 : tstate ((a ++ OEv.cre R :: mid ++ [OEv.rem t l c]).flatMap proj) =
        tstep (tstate ((a ++ OEv.cre R :: mid).flatMap proj)) (.rem (t, l)) := by
      simp [tstate, List.flatMap_append, List.foldl_append, proj]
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

end SvelteElements.CE.R1920B
