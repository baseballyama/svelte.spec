/-
  Annex D.12 (SvelteElements), area "r1920b": the trace of listeners with their `capture` and
  `once` flags and the DOM and component events, over the runs with `once` of
  sec-annex-d-elements-r19, linked to the registrations of re-created instances of
  sec-annex-d-elements-ce-int (sec-host-connected steps 16 and 17, sec-host-addeventlistener,
  sec-host-removeeventlistener, ce.event.dispatcher, ce.event.dom-listener). See
  spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-r1920b).

  `xtrace` of `CEIntHost.lean` records additions and removals by (type, listener) only, and runs
  the composed host without `once` and without events. `otrace` runs the program with `once`
  (`ostep` of `R19Once.lean`) and records every addition with its `capture` and `once` flags, every
  removal with its `capture` flag, every creation with the registrations of the new instance,
  every destruction, and every DOM and component event with the listeners it called. Theorem
  `once_regs_recreate`: in every run, every instance is created with exactly `pendOf` of the trace
  before it with the flags forgotten and the events dropped: neither `capture`, nor `once`, nor
  the removal of a `once` listener by a DOM event (DOM inner invoke step 2.5, which does not call
  the element's `removeEventListener`) changes the registrations of a creation. For the first
  creation this is what ce.event.dispatcher and ce.event.remove-before-creation require; for a
  re-creation it is what the algorithm of sec-host-connected steps 16 and 17 gives, while the
  requirement leaves it implementation-defined (sec-annex-e-custom-elements-list).
  `R1920BRegs.lean` reads the registrations of every state from the same trace.
-/
import SvelteElements.R19Once

namespace SvelteElements.CE.R1920B

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.CEInt (TEv xtrace pendOf pendStep creates destroys x_regs_recreate)
open SvelteElements.CE.R19

variable {V : Type}

/-- An event of a run with `once` (sec-annex-d-elements-r1920b): an addition with its type,
    listener, `capture` and `once` flags (sec-host-addeventlistener), a removal with its type,
    listener and `capture` flag (sec-host-removeeventlistener), the creation of an instance with
    its registrations (sec-host-connected step 16), its destruction (sec-host-disconnected step 2),
    and a DOM event (ce.event.dom-listener) or a component event (ce.event.dispatcher) of a type
    with the listeners of the element it called. -/
inductive OEv where
  | add (t : String) (l : Nat) (c once : Bool)
  | rem (t : String) (l : Nat) (c : Bool)
  | cre (regs : List (String × Nat))
  | des
  | dom (t : String) (calls : List Nat)
  | comp (t : String) (calls : List Nat)
deriving DecidableEq, Repr

/-- The events of one operation, from the state before (`s`), the state after (`s'`) and the
    listeners called: an addition (sec-host-addeventlistener; `addOnce` with the `once` flag), a
    removal (sec-host-removeeventlistener), a creation (sec-host-connected step 16, recorded with
    the registrations of the new instance) or a destruction (sec-host-disconnected step 2) when the
    operation performs one, and a DOM event (ce.event.dom-listener) or a component event
    (ce.event.dispatcher) with the listeners called. -/
def oevs (s s' : OHost V) (calls : List Nat) : OOp V → List OEv
  | .op (.add t l c) => [.add t l c false]
  | .op (.remove t l c) => [.rem t l c]
  | .op _ =>
    if creates s.x s'.x.h then [.cre s'.x.ev.regs]
    else if destroys s.x s'.x.h then [.des] else []
  | .addOnce t l c => [.add t l c true]
  | .domFire t => [.dom t calls]
  | .compFire t => [.comp t calls]

/-- A run with `once` (`ostep`, sec-annex-d-elements-r19) that records the events `OEv` of each
    operation (sec-host-addeventlistener, sec-host-removeeventlistener, sec-host-connected steps 16
    and 17, sec-host-disconnected step 2, ce.event.dom-listener, ce.event.dispatcher). -/
def otrace (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    OHost V → List OEv → List (OOp V) → Except V (OHost V × List OEv)
  | s, acc, [] => pure (s, acc)
  | s, acc, o :: os => do
    let (s', calls) ← ostep C O tpl css s o
    otrace C O tpl css s' (acc ++ oevs s s' calls o) os

/-- The events of `xtrace` (sec-annex-d-elements-ce-int) that an event stands for: additions and
    removals by (type, listener), creations and destructions; DOM and component events change no
    registration and stand for nothing. -/
def proj : OEv → List TEv
  | .add t l _ _ => [.add (t, l)]
  | .rem t l _ => [.rem (t, l)]
  | .cre R => [.cre R]
  | .des => [.des]
  | .dom _ _ => []
  | .comp _ _ => []

theorem xtrace_cons_eq {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool} {xs : XHost V}
    {acc : List TEv} {op : XOp V} {ops : List (XOp V)} {h' : Host V}
    (hh : hstep C O xs.h op = .ok h') :
    xtrace C O tpl css xs acc (op :: ops) =
      xtrace C O tpl css (xpost C tpl css xs h' op)
        (acc ++ CEInt.tevs xs h' (xpost C tpl css xs h' op) op) ops := by
  simp only [xtrace, hh, bind, Except.bind]

/-- The run with `once` and the run of `xtrace` on the operations it performs without `once` and
    without events (`xops`), from states with the same parts other than the DOM listeners, record
    the same events once the flags are forgotten and the events dropped. -/
theorem otrace_xtrace (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (os : List (OOp V)) (s : OHost V) (y : XHost V) (acc : List OEv) (acc' : List TEv)
      (r : OHost V × List OEv), nd s.x = nd y → otrace C O tpl css s acc os = .ok r →
      ∃ evs xr, r.2 = acc ++ evs ∧ xtrace C O tpl css y acc' (xops os) = .ok xr ∧
        xr.2 = acc' ++ evs.flatMap proj
  | [], s, y, acc, acc', r, _, h => by
    simp only [otrace, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[], (y, acc'), by simp, rfl, by simp⟩
  | o :: os, s, y, acc, acc', r, he, h => by
    have hh : s.x.h = y.h := by simp only [nd, Prod.mk.injEq] at he; exact he.1
    simp only [otrace, bind, Except.bind] at h
    cases hst : ostep C O tpl css s o with
    | error e => rw [hst] at h; cases h
    | ok p =>
      rw [hst] at h
      simp only at h
      obtain ⟨s', calls⟩ := p
      cases o with
      | op o =>
        simp only [ostep, bind, Except.bind] at hst
        cases hx : xstep C O tpl css s.x o with
        | error e => rw [hx] at hst; cases hst
        | ok x' =>
          rw [hx] at hst
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨h', hs, rfl⟩ := xstep_ok hx
          have hs' : hstep C O y.h o = .ok h' := by rw [← hh]; exact hs
          have hnd := nd_xpost C tpl css s.x y h' o he
          obtain ⟨evs, xr, e1, e2, e3⟩ := otrace_xtrace C O tpl css os _ (xpost C tpl css y h' o) _
            (acc' ++ CEInt.tevs y h' (xpost C tpl css y h' o) o) r hnd h
          refine ⟨oevs s ⟨xpost C tpl css s.x h' o, onceAfter s.once o⟩ [] (.op o) ++ evs, xr,
            by rw [e1]; simp, ?_, ?_⟩
          · simp only [xops]; rw [xtrace_cons_eq hs']; exact e2
          · rw [e3]
            simp only [List.flatMap_append, List.append_assoc]
            congr 1
            have hreg : (xpost C tpl css s.x h' o).ev.regs = (xpost C tpl css y h' o).ev.regs := by
              simp only [nd, Prod.mk.injEq] at hnd; exact hnd.2.2.1
            have hc : creates s.x h' = creates y h' := by simp [creates, hh]
            have hd : destroys s.x h' = destroys y h' := by simp [destroys, hh]
            cases o <;> first
              | (simp [oevs, CEInt.tevs, proj]; done)
              | (simp only [oevs, CEInt.tevs, xpost_h, hreg]
                 rw [hc, hd]
                 split <;> (try split) <;> simp [proj])
      | addOnce t l c =>
        simp only [ostep, bind, Except.bind] at hst
        cases hx : xstep C O tpl css s.x (.add t l c) with
        | error e => rw [hx] at hst; cases hst
        | ok x' =>
          rw [hx] at hst
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨h', hs, rfl⟩ := xstep_ok hx
          have hs' : hstep C O y.h (.add t l c) = .ok h' := by rw [← hh]; exact hs
          have hnd := nd_xpost C tpl css s.x y h' (.add t l c) he
          obtain ⟨evs, xr, e1, e2, e3⟩ := otrace_xtrace C O tpl css os _ (xpost C tpl css y h' (.add t l c)) _
            (acc' ++ CEInt.tevs y h' (xpost C tpl css y h' (.add t l c)) (.add t l c)) r hnd h
          refine ⟨[.add t l c true] ++ evs, xr, by rw [e1]; simp [oevs], ?_, ?_⟩
          · simp only [xops]; rw [xtrace_cons_eq hs']; exact e2
          · rw [e3]; simp [CEInt.tevs, proj]
      | domFire t =>
        simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        obtain ⟨evs, xr, e1, e2, e3⟩ := otrace_xtrace C O tpl css os _ y _ acc' r
          (by simpa [nd] using he) h
        exact ⟨[.dom t (domCalls s.x.dom t |>.map (·.2.1))] ++ evs, xr, by rw [e1]; simp [oevs],
          by simpa [xops] using e2, by rw [e3]; simp [proj]⟩
      | compFire t =>
        simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        obtain ⟨evs, xr, e1, e2, e3⟩ := otrace_xtrace C O tpl css os _ y _ acc' r he h
        exact ⟨[.comp t (dispatchC s.x.ev t)] ++ evs, xr, by rw [e1]; simp [oevs],
          by simpa [xops] using e2, by rw [e3]; simp [proj]⟩

/-- **Registrations of every creation, with `capture`, `once` and DOM events**
    (the algorithm of sec-host-connected steps 16 and 17 with sec-host-addeventlistener steps 1 to
    3 and sec-host-removeeventlistener steps 1 to 3; ce.event.dom-listener, DOM inner invoke step
    2.5). For every program from a new element with additions with or without `capture` and `once`,
    removals, DOM events, component events, connections, disconnections and re-creations, every
    instance is created with exactly the registrations of the listeners added since the previous
    creation (or since the element was created) and not removed since by `removeEventListener`, by
    (type, listener): the flags do not matter, and a listener added with `once` that a DOM event
    already invoked (and DOM removed) is registered like any other.

    What this proves against the requirements: for the first creation, the registrations that
    ce.event.dispatcher (listeners added before the creation are called) and
    ce.event.remove-before-creation require. For a re-creation it proves the registrations that the
    reference algorithm gives; which listeners added before a re-creation are registered is
    implementation-defined (ce.event.dispatcher, sec-annex-e-custom-elements-list), so for
    re-creations this is a property of the algorithm, not of every conforming implementation.
    `added_after_called` and `removed_not_called` (`R1920BRegs.lean`) prove what the requirements
    fix for re-created instances. -/
theorem once_regs_recreate (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (st : Bool) (os : List (OOp V)) (r : OHost V × List OEv)
    (h : otrace C O tpl css (OHost.new cfg st) [] os = .ok r)
    (pre : List OEv) (R : List (String × Nat)) (suf : List OEv)
    (he : r.2 = pre ++ .cre R :: suf) : R = pendOf (pre.flatMap proj) := by
  obtain ⟨evs, xr, e1, e2, e3⟩ := otrace_xtrace C O tpl css os _ (XHost.new cfg st) [] [] r rfl h
  simp only [List.nil_append] at e1 e3
  rw [e1] at he
  apply x_regs_recreate C O tpl css cfg st (xops os) xr e2 (pre.flatMap proj) R (suf.flatMap proj)
  rw [e3, he]; simp [proj]

/-- `pendStep` keeps a pending listener through events that neither remove it nor create an
    instance. -/
theorem pend_keep (p : String × Nat) :
    ∀ (mid : List TEv) (l : List (String × Nat)), p ∈ l → TEv.rem p ∉ mid →
      (∀ R, TEv.cre R ∉ mid) → p ∈ mid.foldl pendStep l
  | [], _, h, _, _ => h
  | e :: mid, l, h, hr, hc => by
    simp only [List.foldl_cons]
    apply pend_keep p mid
    · cases e with
      | add q => simp [pendStep, h]
      | rem q =>
        have : q ≠ p := by intro hq; subst hq; exact hr (List.mem_cons_self ..)
        simp only [pendStep]; exact (List.mem_erase_of_ne (Ne.symm this)).mpr h
      | cre R => exact absurd (List.mem_cons_self ..) (hc R)
      | des => exact h
    · exact fun h' => hr (List.mem_cons_of_mem _ h')
    · exact fun R h' => hc R (List.mem_cons_of_mem _ h')

/-- **A listener added before a creation is registered, `once` or not** (ce.event.dispatcher,
    ce.event.dom-listener, sec-host-connected step 16, DOM inner invoke step 2.5). For every
    program from a new element, a listener added with any `capture` and any `once` flag `o` after
    the last creation before a creation, and not removed with `removeEventListener` for its type
    in between, is registered on the instance created then, whatever DOM events (which invoke it
    and, when `o` is true, make DOM remove it) and component events lie in between. The flag `o`
    is not used by the proof: that is the content, a DOM removal of a `once` listener is not a
    `removeEventListener`. For the first creation this is ce.event.dispatcher; for a re-creation it
    is the reference algorithm (implementation-defined, sec-annex-e-custom-elements-list). -/
theorem added_registered (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (st : Bool) (os : List (OOp V)) (r : OHost V × List OEv)
    (h : otrace C O tpl css (OHost.new cfg st) [] os = .ok r)
    (a mid suf : List OEv) (t : String) (l : Nat) (c o : Bool) (R : List (String × Nat))
    (he : r.2 = a ++ .add t l c o :: mid ++ .cre R :: suf)
    (hrem : ∀ c', OEv.rem t l c' ∉ mid) (hcre : ∀ R', OEv.cre R' ∉ mid) : (t, l) ∈ R := by
  have hR := once_regs_recreate C O tpl css cfg st os r h (a ++ .add t l c o :: mid) R suf
    (by rw [he])
  rw [hR]
  simp only [List.flatMap_append, List.flatMap_cons, proj, CEInt.pendOf, List.foldl_append,
    List.cons_append, List.nil_append, List.foldl_cons]
  refine pend_keep _ _ _ (by simp [pendStep]) ?_ ?_
  · intro hm
    obtain ⟨e, he', hm'⟩ := List.mem_flatMap.mp hm
    cases e with
    | rem t' l' c' =>
      simp [proj] at hm'
      obtain ⟨rfl, rfl⟩ := hm'
      exact hrem c' he'
    | add _ _ _ _ => simp [proj] at hm'
    | cre _ => simp [proj] at hm'
    | des => simp [proj] at hm'
    | dom _ _ => simp [proj] at hm'
    | comp _ _ => simp [proj] at hm'
  · intro R' hm
    obtain ⟨e, he', hm'⟩ := List.mem_flatMap.mp hm
    cases e with
    | cre R'' =>
      simp [proj] at hm'
      subst hm'
      exact hcre _ he'
    | add _ _ _ _ => simp [proj] at hm'
    | rem _ _ _ => simp [proj] at hm'
    | des => simp [proj] at hm'
    | dom _ _ => simp [proj] at hm'
    | comp _ _ => simp [proj] at hm'

/-- The listeners called by an event of the trace, as a one-element list: those of a DOM event
    (ce.event.dom-listener) or of a component event (ce.event.dispatcher); no other event calls
    listeners (sec-host-addeventlistener, sec-host-removeeventlistener, sec-host-connected and
    sec-host-disconnected call none). -/
def evCalls : OEv → List (List Nat)
  | .dom _ calls => [calls]
  | .comp _ calls => [calls]
  | _ => []

/-- The results of the events of a program: for each DOM event (ce.event.dom-listener) and
    component event (ce.event.dispatcher), the listeners that `orun` (sec-annex-d-elements-r19)
    reports it called. -/
def eventResults (os : List (OOp V)) (rs : List (List Nat)) : List (List Nat) :=
  (os.zip rs).filterMap fun p => match p.1 with
    | .domFire _ => some p.2
    | .compFire _ => some p.2
    | _ => none

/-- **The trace is a record of `orun`** (sec-annex-d-elements-r19). A run of `otrace` ends in the
    final state of `orun` on the same program, and the calls recorded by its DOM and component
    events are, in order, those that `orun` reports for the DOM and component events of the
    program: `otrace` adds a record, not a second semantics. -/
theorem otrace_orun (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (os : List (OOp V)) (s : OHost V) (acc : List OEv) (r : OHost V × List OEv),
      otrace C O tpl css s acc os = .ok r →
      ∃ rs evs, orun C O tpl css s os = .ok (r.1, rs) ∧ r.2 = acc ++ evs ∧
        evs.flatMap evCalls = eventResults os rs
  | [], s, acc, r, h => by
    simp only [otrace, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[], [], rfl, by simp, by simp [eventResults]⟩
  | o :: os, s, acc, r, h => by
    simp only [otrace, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨rs, evs, h1, h2, h3⟩ := otrace_orun C O tpl css os _ _ r h
      refine ⟨p.2 :: rs, oevs s p.1 p.2 o ++ evs, ?_, ?_, ?_⟩
      · simp only [orun, bind, Except.bind, hp, h1, pure, Except.pure]
      · rw [h2]; simp
      · rw [List.flatMap_append, h3]
        cases o with
        | op x =>
          have hx : (oevs s p.1 p.2 (.op x)).flatMap evCalls = [] := by
            cases x <;> simp only [oevs] <;> (try split) <;> (try split) <;> simp [evCalls]
          rw [hx]; simp [eventResults]
        | addOnce t l c => simp [oevs, evCalls, eventResults]
        | domFire t => simp [oevs, evCalls, eventResults]
        | compFire t => simp [oevs, evCalls, eventResults]

end SvelteElements.CE.R1920B
