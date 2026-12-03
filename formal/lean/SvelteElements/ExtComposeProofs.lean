/-
  Annex D.12 (SvelteElements), area "ext": theorems on the composed host of `ExtCompose.lean`
  (sec-annex-d-elements-ext): the props part is the host machine (`xrun_host`); component events
  call the listeners of the program, and the DOM listeners of the element are those DOM keeps for
  it, which are the same pairs when every removal names the `capture` flag of its listener
  (`x_dispatch`; the DOM dispatch is connected in `ExtDom.lean`); the
  slots record is computed from the child nodes the element has when the creation microtask runs
  and does not follow later changes of the child nodes, which the native `slot` elements follow
  (`x_slots_create`, `x_dollar_slots`, `x_kids_frame`, `x_kids_run`, `x_assigned_append`,
  `x_comment_only`, `x_default_attr`); the style element is added once, before the effects of any
  instance run (`x_style`; the order within a step is that of `xfirst`); and the mode of the shadow
  root changes nothing but `element.shadowRoot` (`x_closed`, by parametricity).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ext).
-/
import SvelteElements.ExtCompose

namespace SvelteElements.CE.Ext

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

theorem xstep_ok {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool} {xs xs' : XHost V}
    {op : XOp V} (h : xstep C O tpl css xs op = .ok xs') :
    ∃ h', hstep C O xs.h op = .ok h' ∧ xs' = xpost C tpl css xs h' op := by
  unfold xstep at h
  cases hh : hstep C O xs.h op with
  | error e => rw [hh] at h; cases h
  | ok h' =>
    rw [hh] at h
    exact ⟨h', rfl, (Except.ok.inj h).symm⟩

theorem xrunT_cons {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool} {xs : XHost V}
    {op : XOp V} {ops : List (XOp V)} {r : XHost V × List EvOp}
    (h : xrunT C O tpl css xs (op :: ops) = .ok r) :
    ∃ xs' r', xstep C O tpl css xs op = .ok xs' ∧ xrunT C O tpl css xs' ops = .ok r' ∧
      r = (r'.1, evOps xs xs'.h op ++ r'.2) := by
  simp only [xrunT] at h
  cases h1 : xstep C O tpl css xs op with
  | error e => rw [h1] at h; cases h
  | ok xs' =>
    rw [h1] at h
    simp only [bind, Except.bind] at h
    cases h2 : xrunT C O tpl css xs' ops with
    | error e => rw [h2] at h; cases h
    | ok r' =>
      rw [h2] at h
      exact ⟨xs', r', rfl, h2, (Except.ok.inj h).symm⟩

@[simp] theorem xmid_h (xs : XHost V) (h' : Host V) (op : XOp V) : (xmid xs h' op).h = h' := by
  cases op <;> rfl
@[simp] theorem xmid_inst (xs : XHost V) (h' : Host V) (op : XOp V) :
    (xmid xs h' op).ev.inst = xs.ev.inst := by cases op <;> rfl
@[simp] theorem xmid_slots (xs : XHost V) (h' : Host V) (op : XOp V) :
    (xmid xs h' op).slots = xs.slots := by cases op <;> rfl
@[simp] theorem xmid_children (xs : XHost V) (h' : Host V) (op : XOp V) :
    (xmid xs h' op).children = xs.children := by cases op <;> rfl
@[simp] theorem xmid_fresh (xs : XHost V) (h' : Host V) (op : XOp V) :
    (xmid xs h' op).fresh = xs.fresh := by cases op <;> rfl
@[simp] theorem xmid_log (xs : XHost V) (h' : Host V) (op : XOp V) :
    (xmid xs h' op).log = xs.log := by cases op <;> rfl
@[simp] theorem xmid_styled (xs : XHost V) (h' : Host V) (op : XOp V) :
    (xmid xs h' op).styled = xs.styled := by cases op <;> rfl
@[simp] theorem xmid_shadow (xs : XHost V) (h' : Host V) (op : XOp V) :
    (xmid xs h' op).shadow = xs.shadow := by cases op <;> rfl
@[simp] theorem xlife_h (tpl : List SlotEl) (xs : XHost V) (h' : Host V) (x : XHost V) :
    (xlife tpl xs h' x).h = x.h := by unfold xlife; split <;> (try split) <;> rfl
@[simp] theorem xlife_styled (tpl : List SlotEl) (xs : XHost V) (h' : Host V) (x : XHost V) :
    (xlife tpl xs h' x).styled = x.styled := by unfold xlife; split <;> (try split) <;> rfl
@[simp] theorem xlife_shadow (tpl : List SlotEl) (xs : XHost V) (h' : Host V) (x : XHost V) :
    (xlife tpl xs h' x).shadow = x.shadow := by unfold xlife; split <;> (try split) <;> rfl
@[simp] theorem xfirst_h (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V) (op : XOp V)
    (x : XHost V) : (xfirst C css xs h' op x).h = x.h := by unfold xfirst; split <;> rfl
@[simp] theorem xfirst_ev (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V) (op : XOp V)
    (x : XHost V) : (xfirst C css xs h' op x).ev = x.ev := by unfold xfirst; split <;> rfl
@[simp] theorem xfirst_slots (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V) (op : XOp V)
    (x : XHost V) : (xfirst C css xs h' op x).slots = x.slots := by unfold xfirst; split <;> rfl
@[simp] theorem xfirst_children (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (x : XHost V) : (xfirst C css xs h' op x).children = x.children := by
  unfold xfirst; split <;> rfl
@[simp] theorem xfirst_shadow (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (x : XHost V) : (xfirst C css xs h' op x).shadow = x.shadow := by
  unfold xfirst; split <;> rfl
@[simp] theorem xfirst_kids (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (x : XHost V) : (xfirst C css xs h' op x).kids = x.kids := by
  unfold xfirst; split <;> rfl

@[simp] theorem xlife_dom (tpl : List SlotEl) (xs : XHost V) (h' : Host V) (x : XHost V) :
    (xlife tpl xs h' x).dom = x.dom := by unfold xlife; split <;> (try split) <;> rfl
@[simp] theorem xfirst_dom (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (x : XHost V) : (xfirst C css xs h' op x).dom = x.dom := by
  unfold xfirst; split <;> rfl

theorem xpost_h (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) : (xpost C tpl css xs h' op).h = h' := by simp [xpost]

/-- The props part of the composed host is the host machine with upgrades: for every program, the
    state of the element's attributes, [[Data]], own properties, instance and microtasks after a
    run of the composed machine is the one the host machine reaches on the same program, so the
    theorems of sec-annex-d-elements-theorems and sec-annex-d-elements-full hold for the composed
    host unchanged (sec-host-connected, sec-hostpropset, sec-host-attribute-changed). -/
theorem xrun_host (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp),
      xrunT C O tpl css xs ops = .ok r → hrun C O xs.h ops = .ok r.1.h
  | [], xs, r, h => by
    simp only [xrunT, pure, Except.pure] at h
    cases h; rfl
  | op :: ops, xs, r, h => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    obtain ⟨h', hh, rfl⟩ := xstep_ok h1
    simp only [hrun, hh, bind, Except.bind]
    have := xrun_host C O tpl css ops _ r' h2
    rwa [xpost_h] at this

/-! ## Instance, registrations and slots record -/

/-- The invariant that ties the parts together (sec-host-connected steps 7, 14 and 16,
    sec-host-disconnected step 2): component event registrations exist exactly while the host
    machine has an instance, the slots record exists exactly then, and only an instance can have
    effects that have not run. -/
def XInv (xs : XHost V) : Prop :=
  xs.ev.inst = xs.h.inst.isSome ∧ xs.slots.isSome = xs.h.inst.isSome ∧
    (xs.fresh = true → xs.h.inst.isSome = true)

theorem xpost_inv (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (hi : XInv xs) : XInv (xpost C tpl css xs h' op) := by
  obtain ⟨i1, i2, i3⟩ := hi
  have core : XInv (xlife tpl xs h' (xmid xs h' op)) := by
    unfold xlife
    split
    · rename_i hc
      have hs : h'.inst.isSome = true := (Bool.and_eq_true _ _).mp hc |>.2
      refine ⟨?_, ?_, fun _ => ?_⟩
      · simp only [createE, xmid_h, hs]; split <;> simp_all
      · simp [hs]
      · simp [hs]
    · split
      · rename_i _ hd
        have hn : h'.inst.isNone = true := (Bool.and_eq_true _ _).mp hd |>.2
        refine ⟨?_, ?_, fun e => by cases e⟩
        · simp only [xmid_h]; cases hh : h'.inst <;> simp_all
        · simp only [xmid_h]; cases hh : h'.inst <;> simp_all
      · rename_i hc hd
        have heq : h'.inst.isSome = xs.h.inst.isSome := by
          cases a : xs.h.inst <;> cases b : h'.inst <;> simp_all
        refine ⟨by simp [heq, i1], by simp [heq, i2], fun f => ?_⟩
        simp only [xmid_h, heq]; exact i3 (by simpa using f)
  unfold xpost xfirst
  split
  · rename_i hf
    obtain ⟨c1, c2, _⟩ := core
    exact ⟨c1, c2, fun e => by cases e⟩
  · exact core

theorem xinv_new (cfg : ShadowCfg) (s : Bool) : XInv (XHost.new cfg s : XHost V) := by
  refine ⟨rfl, rfl, fun e => by cases e⟩

theorem xrunT_inv (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp), XInv xs →
      xrunT C O tpl css xs ops = .ok r → XInv r.1
  | [], xs, r, hi, h => by
    simp only [xrunT, pure, Except.pure] at h
    cases h; exact hi
  | op :: ops, xs, r, hi, h => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    obtain ⟨h', _, rfl⟩ := xstep_ok h1
    exact xrunT_inv C O tpl css ops _ r' (xpost_inv C tpl css xs h' op hi) h2

/-! ## Events -/

theorem hstep_add (C : Comp V) (O : Oracle V) (h : Host V) (t : String) (l : Nat) (c : Bool) :
    hstep C O h (.add t l c) = .ok h := rfl

theorem hstep_remove (C : Comp V) (O : Oracle V) (h : Host V) (t : String) (l : Nat) (c : Bool) :
    hstep C O h (.remove t l c) = .ok h := rfl

/-- The log of the composed host only grows (sec-annex-d-elements-ext). -/
theorem xpost_log (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) : ∃ l, (xpost C tpl css xs h' op).log = xs.log ++ l := by
  unfold xpost xfirst xlife
  split <;> split <;> (try split) <;> simp

/-- One operation that destroys no instance performs on the registrations exactly the event
    operations `evOps` (sec-host-addeventlistener, sec-host-removeeventlistener,
    sec-host-connected steps 16 and 17). -/
theorem xpost_ev (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (hop : (∀ t l c, op = .add t l c ∨ op = .remove t l c → h' = xs.h))
    (hnd : (xs.h.inst.isSome && h'.inst.isNone) = false) :
    (xpost C tpl css xs h' op).ev = runE removeReq xs.ev (evOps xs h' op) := by
  unfold xpost
  rw [xfirst_ev]
  cases op with
  | add t l c =>
    have := hop t l c (Or.inl rfl); subst this
    have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
    simp [xlife, xmid, evOps, runE, hc, hnd]
  | remove t l c =>
    have := hop t l c (Or.inr rfl); subst this
    have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
    simp [xlife, xmid, evOps, runE, hc, hnd]
  | _ =>
    simp only [evOps, xlife, hnd, Bool.false_eq_true, ↓reduceIte]
    split <;> simp [runE, xmid]

theorem runE_append (rm : EvHost → String → Nat → EvHost) :
    ∀ (h : EvHost) (a b : List EvOp), runE rm h (a ++ b) = runE rm (runE rm h a) b
  | _, [], _ => rfl
  | _, .add _ _ :: a, b => runE_append rm _ a b
  | _, .remove _ _ :: a, b => runE_append rm _ a b
  | _, .create :: a, b => runE_append rm _ a b

theorem xpost_destroyed_log (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V)
    (h' : Host V) (op : XOp V) (hd : (xs.h.inst.isSome && h'.inst.isNone) = true) :
    ∃ g, XLog.destroyed g ∈ (xpost C tpl css xs h' op).log := by
  have hs : xs.h.inst.isSome = true := (Bool.and_eq_true _ _).mp hd |>.1
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
  have hc : (xs.h.inst.isNone && h'.inst.isSome) = false := by simp [hi]
  have hn : h'.inst = none := by simpa using ((Bool.and_eq_true _ _).mp hd).2
  have hlog : XLog.destroyed i.gen ∈ (xlife tpl xs h' (xmid xs h' op)).log := by
    simp [xlife, hi, hn]
  refine ⟨i.gen, ?_⟩
  unfold xpost xfirst
  split
  · simp only [List.append_assoc, List.mem_append]; exact Or.inl hlog
  · exact hlog

theorem log_mem_run (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp) (e : XLog),
      xrunT C O tpl css xs ops = .ok r → e ∈ xs.log → e ∈ r.1.log
  | [], xs, r, e, h, he => by
    simp only [xrunT, pure, Except.pure] at h
    cases h; exact he
  | op :: ops, xs, r, e, h, he => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    obtain ⟨h', _, rfl⟩ := xstep_ok h1
    obtain ⟨l, hl⟩ := xpost_log C tpl css xs h' op
    exact log_mem_run C O tpl css ops _ r' e h2 (by rw [hl]; exact List.mem_append_left _ he)

/-- For a run that destroys no instance, the registrations and the pending listeners of the
    composed host are those of the event machine of `Full/Events.lean` run on the event operations
    the run performed (sec-host-event-listeners, sec-host-connected steps 16 and 17). -/
theorem xrunT_ev (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp),
      xrunT C O tpl css xs ops = .ok r → (∀ g, XLog.destroyed g ∉ r.1.log) →
      r.1.ev = runE removeReq xs.ev r.2
  | [], xs, r, h, _ => by
    simp only [xrunT, pure, Except.pure] at h
    cases h; rfl
  | op :: ops, xs, r, h, hnd => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    obtain ⟨h', hh, rfl⟩ := xstep_ok h1
    have hop : ∀ t l c, op = .add t l c ∨ op = .remove t l c → h' = xs.h := by
      intro t l c e
      rcases e with e | e <;> (subst e; simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh; exact hh.symm)
    have hd : (xs.h.inst.isSome && h'.inst.isNone) = false := by
      cases hdd : (xs.h.inst.isSome && h'.inst.isNone)
      · rfl
      · obtain ⟨g, hg⟩ := xpost_destroyed_log C tpl css xs h' op hdd
        exact absurd (log_mem_run C O tpl css ops _ r' _ h2 hg) (hnd g)
    have ih := xrunT_ev C O tpl css ops _ r' h2 hnd
    simp only at ih ⊢
    rw [ih, xpost_ev C tpl css xs h' op hop hd, ← runE_append, xpost_h]

theorem active_create (a : List (String × Nat)) (es : List EvOp) :
    active a (.create :: es) = active a es := rfl

theorem evOps_active (xs : XHost V) (h' : Host V) (op : XOp V) (a : List (String × Nat))
    (es : List EvOp) :
    active a (evOps xs h' op ++ es) =
      active (match op with
        | .add t l _ => if a.contains (t, l) then a else a ++ [(t, l)]
        | .remove t l _ => a.erase (t, l)
        | _ => a) es := by
  cases op <;> simp only [evOps, List.cons_append, List.nil_append, active] <;> (try split) <;> rfl

theorem xrunT_active (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp) (a : List (String × Nat)),
      xrunT C O tpl css xs ops = .ok r → active a r.2 = xactive a ops ∧
        (xNoDup a ops → noDupAdds a r.2)
  | [], xs, r, a, h => by
    simp only [xrunT, pure, Except.pure] at h
    cases h; exact ⟨rfl, fun _ => trivial⟩
  | op :: ops, xs, r, a, h => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    simp only
    rw [evOps_active]
    cases op with
    | add t l c =>
      have ih := xrunT_active C O tpl css ops xs' r' (if a.contains (t, l) then a else a ++ [(t, l)]) h2
      refine ⟨ih.1, fun ⟨hc, hn⟩ => ?_⟩
      simp only [evOps, List.cons_append, List.nil_append, noDupAdds]
      refine ⟨hc, ?_⟩
      have := (xrunT_active C O tpl css ops xs' r' (a ++ [(t, l)]) h2).2 hn
      exact this
    | remove t l c =>
      have ih := xrunT_active C O tpl css ops xs' r' (a.erase (t, l)) h2
      exact ⟨ih.1, fun hn => by simp only [evOps, List.cons_append, List.nil_append, noDupAdds]; exact ih.2 hn⟩
    | _ =>
      have ih := xrunT_active C O tpl css ops xs' r' a h2
      refine ⟨ih.1, fun hn => ?_⟩
      simp only [evOps]
      split
      · simp only [List.cons_append, List.nil_append, noDupAdds]; exact ih.2 hn
      · exact ih.2 hn

/-- The DOM listeners of the composed host are those that DOM keeps after the additions and
    removals of the program, with their `capture` flags (sec-host-addeventlistener step 3,
    sec-host-removeeventlistener step 1): no creation, destruction, flush or other operation
    changes them. -/
theorem xrunT_dom (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp),
      xrunT C O tpl css xs ops = .ok r → r.1.dom = xactiveDom xs.dom ops
  | [], xs, r, h => by
    simp only [xrunT, pure, Except.pure] at h
    cases h; rfl
  | op :: ops, xs, r, h => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    obtain ⟨h', _, rfl⟩ := xstep_ok h1
    rw [xrunT_dom C O tpl css ops _ r' h2]
    cases op <;> simp [xpost, xmid, xactiveDom]

/-- `(d.erase x).map f = (d.map f).erase (f x)` when no other element of `d` has the image of `x`. -/
theorem map_erase_of {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (x : α) :
    ∀ d : List α, (∀ y ∈ d, f y = f x → y = x) → (d.erase x).map f = (d.map f).erase (f x)
  | [], _ => rfl
  | y :: ys, hy => by
    by_cases e : y = x
    · subst e; simp
    · have hf : f y ≠ f x := fun h => e (hy y (by simp) h)
      have ih := map_erase_of f x ys (fun z hz => hy z (by simp [hz]))
      have e1 : (y :: ys).erase x = y :: ys.erase x := List.erase_cons_tail (by simpa using e)
      have e2 : (f y :: ys.map f).erase (f x) = f y :: (ys.map f).erase (f x) :=
        List.erase_cons_tail (by simpa using hf)
      rw [e1, List.map_cons, List.map_cons, e2, ih]

/-- The pair (type, listener) of a DOM listener. -/
def proj (x : String × Nat × Bool) : String × Nat := (x.1, x.2.1)

/-- When every removal names the `capture` flag of the listener it removes (`xCaptureMatched`), the
    DOM listeners of a program, without their flags, are its active pairs (sec-host-event-listeners),
    the ones that the component event registrations follow. -/
theorem xactiveDom_proj :
    ∀ (ops : List (XOp V)) (d : List (String × Nat × Bool)) (a : List (String × Nat)),
      d.map proj = a → xNoDup a ops → xCaptureMatched d ops →
      (xactiveDom d ops).map proj = xactive a ops
  | [], _, _, hd, _, _ => hd
  | .add t l c :: ops, d, a, hd, ⟨hc, hn⟩, hm => by
    have hnot : (t, l, c) ∉ d := by
      intro hm'
      have : (t, l) ∈ a := by rw [← hd]; exact List.mem_map.mpr ⟨_, hm', rfl⟩
      simp [this] at hc
    have ha : a.contains (t, l) = false := hc
    simp only [xactiveDom, xactive, ha, Bool.false_eq_true, ↓reduceIte]
    apply xactiveDom_proj ops _ _ _ hn hm
    simp [addDom, hnot, hd, proj]
  | .remove t l c :: ops, d, a, hd, hn, ⟨hc, hm⟩ => by
    simp only [xactiveDom, xactive]
    apply xactiveDom_proj ops _ _ _ hn hm
    rw [map_erase_of proj (t, l, c) d]
    · rw [hd]; rfl
    · rintro ⟨t', l', c'⟩ hy e
      simp only [proj, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [hc c' hy]
  | .setAttribute _ _ :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .removeAttribute _ :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .setProp _ _ :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .selfAssign _ _ :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .connect :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .disconnect :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .microtask :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .flushSync :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .append _ :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm
  | .removeChild _ :: ops, d, a, hd, hn, hm => xactiveDom_proj ops d a hd hn hm

/-- ce.event.dispatcher, ce.event.remove, ce.event.registration-per-type,
    ce.event.remove-before-creation, sec-host-addeventlistener step 3 and
    sec-host-removeeventlistener step 1, on the composed host: for every program on a new element
    that destroys no instance and never adds a listener for a type it is already added for,
    whatever its attribute and property writes, connections, microtasks, flushes and child node
    changes,

    1. a component event of type `t` dispatched by the instance calls exactly the listeners added
       for `t` (with either `capture` flag) and not removed for `t` since, in the order they were
       added, whether they were added before or after the instance was created;
    2. the DOM listeners of the element are those that DOM keeps for the program, with their
       `capture` flags (`xactiveDom`), which `x_dom_host` dispatches;
    3. when every removal names the `capture` flag of the listener (`xCaptureMatched`), those DOM
       listeners without their flags are the listeners of 1; otherwise they may differ
       (`x_capture_mismatch`). -/
theorem x_dispatch (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
    (s : Bool) (ops : List (XOp V)) (r : XHost V × List EvOp)
    (hr : xrunT C O tpl css (XHost.new cfg s) ops = .ok r) (hnd : ∀ g, XLog.destroyed g ∉ r.1.log)
    (hn : xNoDup [] ops) (t : String) :
    (r.1.h.inst.isSome = true →
      dispatchC r.1.ev t = ((xactive [] ops).filter (·.1 == t)).map (·.2)) ∧
    r.1.dom = xactiveDom [] ops ∧
    (xCaptureMatched [] ops → r.1.dom.map proj = xactive [] ops) := by
  have he := xrunT_ev C O tpl css ops _ r hr hnd
  obtain ⟨ha, hd⟩ := xrunT_active C O tpl css ops _ r [] hr
  obtain ⟨i1, _, _⟩ := xrunT_inv C O tpl css ops _ r (xinv_new cfg s) hr
  have hreq := dispatch_req r.2 (hd hn) t
  have hev : r.1.ev = runE removeReq EvHost.new r.2 := he
  have hdom : r.1.dom = xactiveDom [] ops := xrunT_dom C O tpl css ops _ r hr
  rw [ha] at hreq
  refine ⟨fun hs => ?_, hdom, fun hm => ?_⟩
  · rw [hev]; apply hreq.1; rw [← hev, i1, hs]
  · rw [hdom]; exact xactiveDom_proj ops [] [] rfl hn hm

/-! ## Slots -/

/-- sec-host-connected steps 5 to 7 on the composed host: the operation that creates the instance
    (the creation microtask) computes the slots record and `children` from the child nodes the
    element has when it runs. -/
theorem x_slots_create (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (hn : xs.h.inst = none) (hs : h'.inst.isSome = true) :
    (xpost C tpl css xs h' op).slots =
        some (slotsRecord (slotNames tpl) (existing xs.kids) xs.children).1 ∧
      (xpost C tpl css xs h' op).children =
        (slotsRecord (slotNames tpl) (existing xs.kids) xs.children).2 := by
  have hc : (xs.h.inst.isNone && h'.inst.isSome) = true := by simp [hn, hs]
  simp [xpost, xlife, hc]

/-- ce.slot.slots-object on the composed host: the slots record (`$$slots`) of the instance that an
    operation creates has an entry exactly for the slot names of the template for which the
    element has a child node when the creation microtask runs, so a child node appended after
    the connection but before that microtask counts (sec-host-connected step 5,
    ce.lifecycle.deferred). -/
theorem x_dollar_slots (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (hn : xs.h.inst = none) (hs : h'.inst.isSome = true) (k : String) :
    (((xpost C tpl css xs h' op).slots.getD []).lookup k).isSome = true ↔
      k ∈ tpl.map SlotEl.name ∧ ∃ c ∈ xs.kids, c.slotName = k := by
  rw [(x_slots_create C tpl css xs h' op hn hs).1]
  exact slots_object tpl xs.kids xs.children k

/-- The NOTE of sec-custom-element-slots, first part: a change of the child nodes of the element
    changes neither the slots record nor `children` nor the props part nor the registrations of
    the instance: `$$slots` and `children` keep reflecting the child nodes of the creation. -/
theorem x_kids_frame (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (xs xs' : XHost V)
    (op : XOp V) (hk : (∃ c, op = .append c) ∨ (∃ k, op = .removeChild k))
    (h : xstep C O tpl css xs op = .ok xs') :
    xs'.slots = xs.slots ∧ xs'.children = xs.children ∧ xs'.h = xs.h ∧ xs'.ev = xs.ev ∧
      xs'.log = xs.log ∧ xs'.kids = (match op with
        | .append c => xs.kids ++ [c]
        | .removeChild k => xs.kids.eraseIdx k
        | _ => xs.kids) := by
  obtain ⟨h', hh, rfl⟩ := xstep_ok h
  have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
  have hd : (xs.h.inst.isSome && xs.h.inst.isNone) = false := by cases xs.h.inst <;> rfl
  rcases hk with ⟨c, rfl⟩ | ⟨k, rfl⟩ <;>
  · simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh
    subst hh
    simp [xpost, xfirst, xlife, xmid, flushes, hc, hd]

/-- A run of child node changes (sec-custom-element-slots, NOTE): the slots record, `children`,
    the props part, the registrations and the log are unchanged, and the child nodes are the
    changed ones. -/
theorem x_kids_run (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (cs : List HChild) (xs : XHost V) (r : XHost V × List EvOp),
      xrunT C O tpl css xs (cs.map XOp.append) = .ok r →
      r.1.slots = xs.slots ∧ r.1.children = xs.children ∧ r.1.h = xs.h ∧ r.1.ev = xs.ev ∧
        r.1.kids = xs.kids ++ cs
  | [], xs, r, h => by
    simp only [List.map_nil, xrunT, pure, Except.pure] at h
    cases h; simp
  | c :: cs, xs, r, h => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    obtain ⟨a1, a2, a3, a4, _, a6⟩ := x_kids_frame C O tpl css xs xs' (.append c) (Or.inl ⟨c, rfl⟩) h1
    obtain ⟨b1, b2, b3, b4, b5⟩ := x_kids_run C O tpl css cs xs' r' h2
    refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, ?_⟩
    simp only at b5 a6
    rw [b5, a6]; simp

/-- The NOTE of sec-custom-element-slots, second part (ce.slot.native: "the children of the host
    are assigned to it by the HTML slot assignment algorithm"), on the composed host: when the
    element has a shadow root, every `slot` element `s` of the template renders a native `slot`
    element (sec-instantiatehostedslot step 2), and a child node appended at any time, after the
    creation included, whose slottable name is that native slot's name is assigned to it, while
    the slots record (`$$slots`) is unchanged; in particular a slot that had no child node at the
    creation, and so no entry in `$$slots`, now shows the new node instead of its fallback. -/
theorem x_assigned_append (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (xs xs' : XHost V) (c : HChild) (s : SlotEl) (hs : s ∈ tpl) (hsh : xs.shadow.isSome = true)
    (h : xstep C O tpl css xs (.append c) = .ok xs') (hc : htmlSlot c = some (nativeName s.name)) :
    xs'.slots = xs.slots ∧ SlotOut.slot (nameAttr s.name) s.fallback ∈ xrender tpl xs' ∧
      c ∈ assigned xs'.kids s.name ∧ shows xs'.kids s = .inl (assigned xs'.kids s.name) := by
  obtain ⟨a1, _, _, _, _, a6⟩ := x_kids_frame C O tpl css xs xs' (.append c) (Or.inl ⟨c, rfl⟩) h
  have hsh' : xs'.shadow = xs.shadow := by
    obtain ⟨h', _, rfl⟩ := xstep_ok h; simp [xpost]
  have hm : c ∈ assigned xs'.kids s.name := by simp [a6, assigned, hc]
  refine ⟨a1, ?_, hm, ?_⟩
  · simp only [xrender, hsh', hsh, List.mem_flatMap]
    exact ⟨s, hs, by simp [instantiateSlot]⟩
  · unfold shows
    have : assigned xs'.kids s.name ≠ [] := List.ne_nil_of_mem hm
    simp [this]

/-- ce.slot.slots-object with HTML slot assignment, for an element child with `slot="default"`:
    step 5 of sec-host-connected counts it for the default slot, so `$$slots.default` is truthy
    when the template has a default slot, but HTML assigns it to no native `slot` element of the
    template: the default one has no `name` (sec-instantiatehostedslot step 2.a) and no template
    slot is named `default`. -/
theorem x_default_attr (tpl : List SlotEl) (hd : "default" ∈ tpl.map SlotEl.name)
    (children : Option ChildrenVal) (kids : List HChild) (n : String) :
    ((slotsRecord (slotNames tpl) (existing [HChild.el (some "default")]) children).1.lookup
        "default").isSome = true ∧ HChild.el (some "default") ∉ assigned kids n := by
  refine ⟨(slots_object tpl [.el (some "default")] children "default").mpr
    ⟨hd, ⟨.el (some "default"), by simp, by simp [HChild.slotName]⟩⟩, ?_⟩
  simp only [assigned, List.mem_filter, htmlSlot, nativeName, nameAttr, not_and]
  intro _
  by_cases e : n = "default"
  · simp [e]
  · have e' : ("default" = n) = False := propext ⟨fun h => e h.symm, False.elim⟩
    simp [e, e']

/-- ce.slot.slots-object with HTML slot assignment: an element whose only child node is a comment
    has, at the creation, an entry `default` in `$$slots` (step 5 counts every child node), but
    HTML assigns no node to the default native `slot` element, which shows its fallback. -/
theorem x_comment_only (tpl : List SlotEl) (s : SlotEl) (hs : s ∈ tpl) (hd : s.name = "default")
    (children : Option ChildrenVal) :
    ((slotsRecord (slotNames tpl) (existing [HChild.comment]) children).1.lookup "default").isSome
        = true ∧ shows [HChild.comment] s = .inr s.fallback := by
  refine ⟨(slots_object tpl [.comment] children "default").mpr
    ⟨List.mem_map.mpr ⟨s, hs, hd⟩, ⟨.comment, by simp, rfl⟩⟩, ?_⟩
  simp [shows, assigned, htmlSlot]

/-! ## Styles -/

/-- Whether every first run of the effects in a log comes after the style element was added
    (or the root node held it from the start, `seen`) (ce.compile.css-before-effects). -/
def styleFirst : Bool → List XLog → Prop
  | _, [] => True
  | _, .style :: l => styleFirst true l
  | seen, .effects _ :: l => seen = true ∧ styleFirst seen l
  | seen, .destroyed _ :: l => styleFirst seen l

theorem styleFirst_append : ∀ (seen : Bool) (a b : List XLog),
    styleFirst seen (a ++ b) ↔ styleFirst seen a ∧ styleFirst (seen || a.contains .style) b
  | seen, [], b => by simp [styleFirst]
  | seen, .style :: a, b => by
    simp only [List.cons_append, styleFirst]
    rw [styleFirst_append true a b]; simp
  | seen, .effects g :: a, b => by
    simp only [List.cons_append, styleFirst]
    rw [styleFirst_append seen a b]
    simp only [List.contains_cons]
    have : (XLog.style == XLog.effects g) = false := rfl
    rw [this, Bool.false_or]; exact and_assoc.symm
  | seen, .destroyed g :: a, b => by
    simp only [List.cons_append, styleFirst]
    rw [styleFirst_append seen a b]
    simp only [List.contains_cons]
    have : (XLog.style == XLog.destroyed g) = false := rfl
    rw [this, Bool.false_or]

/-- The invariant of the style sheet of a component that has one (sec-css-output-injected-client,
    ce.compile.css-injected, ce.compile.css-before-effects): the root node holds the style element
    exactly when it held it from the start or the log has added it, the log adds it at most once,
    and every first run of effects comes after it. -/
def SInv (s0 : Bool) (xs : XHost V) : Prop :=
  xs.styled = (s0 || xs.log.contains .style) ∧ (s0 = true → XLog.style ∉ xs.log) ∧
    xs.log.count .style ≤ 1 ∧ styleFirst s0 xs.log

theorem destroyed_style (ds : List Nat) :
    (ds.map XLog.destroyed).contains .style = false ∧ (ds.map XLog.destroyed).count .style = 0 ∧
      XLog.style ∉ ds.map XLog.destroyed ∧ ∀ seen, styleFirst seen (ds.map XLog.destroyed) := by
  induction ds with
  | nil => exact ⟨rfl, rfl, by simp, fun _ => trivial⟩
  | cons d ds ih =>
    obtain ⟨a, b, c, e⟩ := ih
    refine ⟨by simp only [List.map_cons, List.contains_cons, a]; rfl,
      by simp only [List.map_cons, List.count_cons, b]; rfl, ?_, fun seen => e seen⟩
    intro hm
    simp only [List.map_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · exact XLog.noConfusion hm
    · exact c hm

theorem xlife_log (tpl : List SlotEl) (xs : XHost V) (h' : Host V) (x : XHost V) :
    ∃ ds : List Nat, (xlife tpl xs h' x).log = x.log ++ ds.map XLog.destroyed := by
  unfold xlife
  split
  · exact ⟨[], by simp⟩
  · split
    · exact ⟨(xs.h.inst.map (·.gen)).toList, by simp⟩
    · exact ⟨[], by simp⟩

theorem xpost_sinv (C : Comp V) (tpl : List SlotEl) (s0 : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (hi : SInv s0 xs) : SInv s0 (xpost C tpl true xs h' op) := by
  obtain ⟨i1, i2, i3, i4⟩ := hi
  obtain ⟨ds, l3⟩ := xlife_log tpl xs h' (xmid xs h' op)
  have s3 : (xlife tpl xs h' (xmid xs h' op)).styled = xs.styled := by simp
  rw [xmid_log] at l3
  unfold xpost xfirst
  generalize xlife tpl xs h' (xmid xs h' op) = xs3 at l3 s3 ⊢
  obtain ⟨nst, ncount, nmem, sfd⟩ := destroyed_style ds
  have j1 : xs3.styled = (s0 || xs3.log.contains .style) := by
    rw [s3, l3, i1, List.contains_append, nst]; simp
  have j2 : s0 = true → XLog.style ∉ xs3.log := by
    intro h0; rw [l3]; simp only [List.mem_append, not_or]; exact ⟨i2 h0, nmem⟩
  have j3 : xs3.log.count .style ≤ 1 := by rw [l3, List.count_append, ncount]; simpa using i3
  have j4 : styleFirst s0 xs3.log := by
    rw [l3, styleFirst_append]; exact ⟨i4, sfd _⟩
  have geff : ∀ (o : Option (Inst V)), (o.map (·.gen)).toList.map XLog.effects = 
      (o.map (fun i => XLog.effects i.gen)).toList := by
    intro o; cases o <;> rfl
  have effs : ∀ (o : Option (Inst V)) seen, seen = true →
      styleFirst seen ((o.map (fun i => XLog.effects i.gen)).toList) := by
    intro o seen hs; cases o <;> simp [styleFirst, hs]
  have effc : ∀ (o : Option (Inst V)), ((o.map (fun i => XLog.effects i.gen)).toList).count .style = 0 := by
    intro o; cases o <;> rfl
  have effm : ∀ (o : Option (Inst V)), XLog.style ∉ (o.map (fun i => XLog.effects i.gen)).toList := by
    intro o; cases o <;> simp
  split
  · simp only [Bool.or_true, geff]
    unfold SInv
    cases hst : xs3.styled
    · have hc : xs3.log.contains .style = false := by
        rw [j1] at hst; simp only [Bool.or_eq_false_iff] at hst; exact hst.2
      have h0 : s0 = false := by
        rw [j1] at hst; simp only [Bool.or_eq_false_iff] at hst; exact hst.1
      have hc0 : xs3.log.count .style = 0 := by
        rw [List.count_eq_zero]; intro hm; rw [List.contains_iff_mem.mpr hm] at hc; cases hc
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h0]
      · intro e; rw [h0] at e; cases e
      · rw [List.count_append, List.count_append, hc0, effc]; simp
      · rw [styleFirst_append, styleFirst_append]
        exact ⟨⟨j4, by simp [styleFirst]⟩, effs _ _ (by simp)⟩
    · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [j1] at hst
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : s0 = true ∨ XLog.style ∈ xs3.log := by
          cases h0 : s0
          · rw [h0] at hst; exact Or.inr (List.contains_iff_mem.mp (by simpa using hst))
          · exact Or.inl rfl
        simpa using this
      · intro h0; simp only [List.mem_append, not_or]; exact ⟨j2 h0, effm _⟩
      · rw [List.count_append, effc]; simpa using j3
      · rw [styleFirst_append]; exact ⟨j4, effs _ _ hst⟩
  · exact ⟨j1, j2, j3, j4⟩

theorem xrunT_sinv (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (s0 : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp), SInv s0 xs →
      xrunT C O tpl true xs ops = .ok r → SInv s0 r.1
  | [], xs, r, hi, h => by
    simp only [xrunT, pure, Except.pure] at h
    cases h; exact hi
  | op :: ops, xs, r, hi, h => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    obtain ⟨h', _, rfl⟩ := xstep_ok h1
    exact xrunT_sinv C O tpl s0 ops _ r' (xpost_sinv C tpl s0 xs h' op hi) h2

/-- ce.compile.css-injected, ce.compile.css-before-effects, css.injected.once (with
    sec-css-output-injected-client): for every program on a new element of a component with a
    style sheet, whatever its creations, destructions and re-creations, the root node of the
    target gets the style element at most once (never when it held it already), and every first
    run of the effects of an instance (`$effect`, `onMount`) comes after it is there. -/
theorem x_style (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (cfg : ShadowCfg) (s0 : Bool)
    (ops : List (XOp V)) (r : XHost V × List EvOp)
    (hr : xrunT C O tpl true (XHost.new cfg s0) ops = .ok r) :
    r.1.log.count .style ≤ 1 ∧ (s0 = true → XLog.style ∉ r.1.log) ∧ styleFirst s0 r.1.log ∧
      r.1.styled = (s0 || r.1.log.contains .style) := by
  obtain ⟨a, b, c, d⟩ := xrunT_sinv C O tpl s0 ops _ r
    ⟨by simp [XHost.new], fun _ => by simp [XHost.new], by simp [XHost.new], by simp [XHost.new, styleFirst]⟩ hr
  exact ⟨c, b, d, a⟩

/-- ce.compile.css-before-effects ("it is present after the next flush"): a flush of an instance
    whose effects have not run leaves the style element in the root node and the effects run. -/
theorem x_style_flush (C : Comp V) (tpl : List SlotEl) (xs : XHost V) (h' : Host V) (op : XOp V)
    (hi : XInv xs) (hf : xs.fresh = true) (hfl : flushes C xs.h op = true)
    (hs : h'.inst.isSome = true) :
    (xpost C tpl true xs h' op).styled = true ∧ (xpost C tpl true xs h' op).fresh = false := by
  have hx : xs.h.inst.isSome = true := hi.2.2 hf
  have hc : (xs.h.inst.isNone && h'.inst.isSome) = false := by
    cases a : xs.h.inst <;> simp_all
  have hd : (xs.h.inst.isSome && h'.inst.isNone) = false := by
    cases a : h'.inst <;> simp_all
  have hfr : (xlife tpl xs h' (xmid xs h' op)).fresh = true := by
    simp [xlife, hc, hd, hf]
  unfold xpost xfirst
  simp [hfr, hfl, hs]

/-! ## Closed shadow roots -/

/-- The composed host with another [[ShadowRoot]] (sec-annex-d-elements-ext). -/
def XHost.withShadow (xs : XHost V) (m : Option ShadowMode) : XHost V := { xs with shadow := m }

theorem xpost_shadow (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V)
    (h' : Host V) (op : XOp V) (m : Option ShadowMode) :
    xpost C tpl css (xs.withShadow m) h' op = (xpost C tpl css xs h' op).withShadow m := by
  unfold xpost xfirst xlife XHost.withShadow
  cases op <;> (simp only [xmid, flushes]; split <;> split <;> (try split) <;> rfl)

theorem xstep_shadow (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (xs : XHost V)
    (op : XOp V) (m : Option ShadowMode) :
    xstep C O tpl css (xs.withShadow m) op = (xstep C O tpl css xs op).map (·.withShadow m) := by
  unfold xstep
  have hh : (xs.withShadow m).h = xs.h := rfl
  rw [hh]
  cases hstep C O xs.h op with
  | error e => rfl
  | ok h' =>
    simp only [bind, Except.bind, pure, Except.pure, Except.map, Except.ok.injEq]
    exact xpost_shadow C tpl css xs h' op m

theorem xrunT_shadow (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (m : Option ShadowMode) :
    ∀ (ops : List (XOp V)) (xs : XHost V),
      xrunT C O tpl css (xs.withShadow m) ops =
        (xrunT C O tpl css xs ops).map (fun r => (r.1.withShadow m, r.2))
  | [], xs => rfl
  | op :: ops, xs => by
    simp only [xrunT, xstep_shadow]
    cases xstep C O tpl css xs op with
    | error e => rfl
    | ok xs' =>
      simp only [Except.map, bind, Except.bind]
      rw [xrunT_shadow C O tpl css m ops xs']
      have hh : (xs'.withShadow m).h = xs'.h := rfl
      cases xrunT C O tpl css xs' ops with
      | error e => rfl
      | ok r => simp only [Except.map, pure, Except.pure, hh]; rfl

/-- ce.class.shadow-init with `{ mode: "closed" }`, ce.slot.native, ce.compile.css-injected,
    ce.event.dom-listener: the composed host of an element whose shadow root is closed goes
    through the same states as that of an element whose shadow root is open, apart from the mode
    itself: the same props, instance, registrations, slots record, rendered `slot` elements,
    style element and log, because the algorithms read [[ShadowRoot]] (sec-host-connected step
    10, sec-instantiatehostedslot step 2) and never `element.shadowRoot`, which is null only for
    the closed one. -/
theorem x_closed (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s : Bool)
    (ops : List (XOp V)) :
    xrunT C O tpl css (XHost.new (.init .closed) s) ops =
        (xrunT C O tpl css (XHost.new (.init .open) s) ops).map
          (fun r => (r.1.withShadow (some .closed), r.2)) ∧
      (∀ r : XHost V × List EvOp, xrunT C O tpl css (XHost.new (.init .open) s) ops = .ok r →
        xrender tpl (r.1.withShadow (some .closed)) = xrender tpl r.1 ∧
        r.1.shadow = some .open ∧
        publicShadowRoot (r.1.withShadow (some .closed)).shadow = none ∧
        publicShadowRoot r.1.shadow = some .open) := by
  have e : (XHost.new (.init .closed) s : XHost V) =
      (XHost.new (.init .open) s : XHost V).withShadow (some .closed) := rfl
  refine ⟨by rw [e, xrunT_shadow], fun r hr => ?_⟩
  have hsh : ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp),
      xrunT C O tpl css xs ops = .ok r → r.1.shadow = xs.shadow := by
    intro ops
    induction ops with
    | nil => intro xs r h; simp only [xrunT, pure, Except.pure] at h; cases h; rfl
    | cons op ops ih =>
      intro xs r h
      obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
      obtain ⟨h', _, rfl⟩ := xstep_ok h1
      rw [ih _ _ h2]
      simp [xpost]
  have hs := hsh ops _ r hr
  refine ⟨by simp [xrender, XHost.withShadow, hs, XHost.new, ctorShadowRoot, shadowInit], ?_, by simp [XHost.withShadow, publicShadowRoot],
    by rw [hs]; rfl⟩
  rw [hs]; rfl

end SvelteElements.CE.Ext
