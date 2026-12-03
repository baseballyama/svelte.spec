/-
  Annex D.12 (SvelteElements), area "ext": the component's own assignments of undefined to its
  declared props on a host (props.reassign.local, props.reassign.fallback, ce.reflect.update,
  ce.lifecycle.reconnect).

  A local assignment of undefined to a declared prop makes the derived through which the
  component reads it hold undefined: there is no fallback for a local assignment
  (sec-assignderived), unlike an assignment through the accessor of the element
  (ce.compile.accessor-fallback). props.reassign.fallback and the implementation-defined aspect of
  sec-props-fallback (whether a read after a local assignment and a re-run of the props getter that
  still yields undefined gives the fallback) concern a re-evaluation of that derived in which the
  props record holds undefined. `stale_defined` proves that on a host this never happens: in every
  state that a program reaches, whenever the derived of a declared prop is out of date, the props
  record holds a value that is not undefined for it, because only attributeChangedCallback writes
  the props record entry of a declared prop after the creation, and ConvertHostValue never gives
  undefined. So the reads of an own assignment of undefined are determined: the prop reads
  undefined until the props record changes (`own_undefined_read`), reflection removes the
  attribute and stores undefined in [[Data]] (`own_undefined_reflect`), and the instance created
  at the next connection starts from the fallback (`own_undefined_reconnect`).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ext).
-/
import SvelteElements.ExtComposeProofs

namespace SvelteElements.CE.Ext

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

/-- Facts of ECMA-262 about the values that ConvertHostValue(d, value, toProp) can return
    (sec-converthostvalue steps 5 to 7), as hypotheses on the oracle: a String, null, a Boolean
    and the result of ToNumber are not undefined, and JSON.parse never returns undefined
    ([ECMA-262 JSON.parse](https://tc39.es/ecma262/#sec-json.parse): its result is a JSON value). -/
structure DefinedLaws (O : Oracle V) : Prop where
  str : ∀ s, O.isUndefined (O.str s) = false
  null : O.isUndefined O.null = false
  bool : ∀ b, O.isUndefined (O.bool b) = false
  num : ∀ s, O.isUndefined (O.toNumber s) = false
  json : ∀ s v, O.jsonParse s = .ok v → O.isUndefined v = false

/-- An instance whose out-of-date deriveds are deriveds of declared props, each with a value in
    the props record that is not undefined (sec-assignderived, sec-setinstanceprop). -/
def Good (C : Comp V) (O : Oracle V) (i : Inst V) : Prop :=
  ∀ n ∈ i.stale, C.isDeclared n = true ∧ ∃ v, getAttr n i.props = some v ∧ O.isUndefined v = false

/-- A host whose instance, if any, is `Good` (sec-annex-d-elements-ext). -/
def HGood (C : Comp V) (O : Oracle V) (h : Host V) : Prop := ∀ i, h.inst = some i → Good C O i

theorem good_mono (C : Comp V) (O : Oracle V) (i j : Inst V) (hi : Good C O i)
    (hs : ∀ n ∈ j.stale, n ∈ i.stale) (hp : j.props = i.props) : Good C O j := by
  intro n hn
  rw [hp]
  exact hi n (hs n hn)

theorem evalProp_stale (C : Comp V) (O : Oracle V) (i : Inst V) (n : String) :
    ∀ m ∈ (evalProp C O i n).stale, m ∈ i.stale := by
  unfold evalProp
  split
  · intro m hm; simp only [List.mem_filter] at hm; exact hm.1
  · intro m hm; exact hm

theorem evalAll_stale (C : Comp V) (O : Oracle V) :
    ∀ (ns : List String) (i : Inst V), ∀ m ∈ (evalAll C O i ns).stale, m ∈ i.stale
  | [], _, _, hm => hm
  | n :: ns, i, m, hm => evalProp_stale C O i n m (evalAll_stale C O ns _ m hm)

theorem good_evalAll (C : Comp V) (O : Oracle V) (i : Inst V) (ns : List String)
    (hi : Good C O i) : Good C O (evalAll C O i ns) :=
  good_mono C O i _ hi (evalAll_stale C O ns i) (evalAll_spec C O ns i).1

theorem good_assignProp (C : Comp V) (O : Oracle V) (i : Inst V) (n : String) (v : V)
    (hi : Good C O i) : Good C O (assignProp C O i n v) := by
  have h1 : Good C O (evalProp C O i n) :=
    good_mono C O i _ hi (evalProp_stale C O i n) (evalProp_props C O i n).1
  unfold assignProp
  simp only
  split <;> (try split) <;>
    first
    | exact h1
    | (refine good_mono C O _ _ h1 (fun m hm => ?_) rfl
       simp only [List.mem_filter] at hm
       exact hm.1)

theorem good_writeProp (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (n : String) (v : V)
    (hi : Good C O i) (hv : C.isDeclared n = true → O.isUndefined v = false) :
    HGood C O (writeProp C O h i n v) := by
  intro j hj
  rw [(writeProp_spec C O h i n v).1] at hj
  cases hj
  intro m hm
  simp only at hm ⊢
  by_cases hmn : m = n
  · subst hmn
    split at hm
    · rename_i hc
      have hd : C.isDeclared m = true := ((Bool.and_eq_true _ _).mp hc).2
      exact ⟨hd, v, getAttr_setAttr_same _ _ _, hv hd⟩
    · obtain ⟨hd, _⟩ := hi m hm
      exact ⟨hd, v, getAttr_setAttr_same _ _ _, hv hd⟩
  · have hm' : m ∈ i.stale := by
      split at hm
      · simp only [List.mem_cons] at hm
        rcases hm with e | e
        · exact absurd e hmn
        · exact e
      · exact hm
    rw [getAttr_setAttr_ne _ hmn]
    exact hi m hm'

theorem hgood_schedule (C : Comp V) (O : Oracle V) (h : Host V) (hg : HGood C O h) :
    HGood C O (schedule h) := by
  intro i hi; rw [schedule_inst] at hi; exact hg i hi

theorem reflect_inst_eq (C : Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V)
    (hi : h.inst = some i) (hr : reflect C O h = .ok h') :
    h'.inst = some { evalAll C O i ((C.defs.filter C.reflects).map PropDef.name) with
      changed := false } := by
  unfold reflect at hr
  rw [hi] at hr
  simp only at hr
  obtain ⟨⟨as, ds⟩, _, h2⟩ := except_bind_ok hr
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  rw [← h2]

theorem hgood_reflect (C : Comp V) (O : Oracle V) (h h' : Host V) (hg : HGood C O h)
    (hr : reflect C O h = .ok h') : HGood C O h' := by
  intro j hj
  cases hi : h.inst with
  | none =>
    have := (reflect_inst C O h h' hr).2.2.2.1 hi
    rw [this] at hj; cases hj
  | some i =>
    rw [reflect_inst_eq C O h h' i hi hr] at hj
    cases hj
    exact good_mono C O _ _ (good_evalAll C O i _ (hg i hi)) (fun _ h => h) rfl

theorem hgood_flush (C : Comp V) (O : Oracle V) (h h' : Host V) (hg : HGood C O h)
    (hf : flush C O h = .ok h') : HGood C O h' := by
  unfold flush at hf
  split at hf
  · simp only [pure, Except.pure, Except.ok.injEq] at hf; rw [← hf]; exact hg
  · rename_i i hi
    have hg1 : HGood C O { h with inst := some { evalAll C O i C.declared with
        shown := snapshot C O (evalAll C O i C.declared), restChanged := false } } := by
      intro j hj
      simp only [Option.some.injEq] at hj
      subst hj
      exact good_mono C O _ _ (good_evalAll C O i _ (hg i hi)) (fun _ h => h) rfl
    simp only at hf
    split at hf
    · exact hgood_reflect C O _ h' hg1 hf
    · simp only [pure, Except.pure, Except.ok.injEq] at hf; rw [← hf]; exact hg1

theorem hgood_flushSync (C : Comp V) (O : Oracle V) (h h' : Host V) (hg : HGood C O h)
    (hf : flushSync C O h = .ok h') : HGood C O h' := by
  unfold flushSync at hf
  exact hgood_flush C O { h with queue := h.queue.filter (· != .flush) } h' (fun i hi => hg i hi) hf

theorem toProp_defined (O : Oracle V) (L : DefinedLaws O) (d : Option PropDef) (a : Option String)
    (v : V) (h : toProp O d a = .ok v) : O.isUndefined v = false := by
  unfold toProp at h
  have fin : ∀ w, (pure w : Except V V) = .ok v → O.isUndefined w = false → O.isUndefined v = false := by
    intro w hw hd; simp only [pure, Except.pure, Except.ok.injEq] at hw; rw [← hw]; exact hd
  split at h
  · exact fin _ h (L.bool _)
  · split at h
    · exact fin _ h L.null
    · exact fin _ h (L.str _)
    · exact L.json _ _ h
  · split at h
    · exact fin _ h L.null
    · exact fin _ h (L.str _)
    · exact L.json _ _ h
  · split at h
    · exact fin _ h L.null
    · exact fin _ h (L.num _)
  · cases a with
    | none => exact fin _ h L.null
    | some s => exact fin _ h (L.str _)

theorem hgood_attributeChanged (C : Comp V) (O : Oracle V) (L : DefinedLaws O) (h h' : Host V)
    (n : String) (a : Option String) (hg : HGood C O h)
    (hr : attributeChanged C O h n a = .ok h') : HGood C O h' := by
  unfold attributeChanged at hr
  obtain ⟨v, hv, hr⟩ := except_bind_ok hr
  have hd := toProp_defined O L _ _ v hv
  simp only at hr
  split at hr
  · simp only [pure, Except.pure, Except.ok.injEq] at hr
    rw [← hr]; intro i hi; rename_i hn; simp only at hi hn; rw [hn] at hi; cases hi
  · rename_i i hi
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    rw [← hr]
    exact good_writeProp C O _ i _ v (hg i hi) (fun _ => hd)

theorem hgood_setProp (C : Comp V) (O : Oracle V) (h h' : Host V) (n : String) (v : V)
    (hg : HGood C O h) (hr : setProp C O h n v = .ok h') : HGood C O h' := by
  unfold setProp at hr
  split at hr
  · simp only at hr
    split at hr
    · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]
      intro i hi; rename_i hn; simp only at hi hn; rw [hn] at hi; cases hi
    · rename_i i hi
      split at hr
      · apply hgood_flushSync C O _ h' _ hr
        intro j hj
        simp only [Option.some.injEq] at hj
        subst hj
        exact good_assignProp C O i n _ (hg i hi)
      · rename_i hnd
        simp only [pure, Except.pure, Except.ok.injEq] at hr
        rw [← hr]
        exact good_writeProp C O _ i n _ (hg i hi) (fun e => absurd e hnd)
  · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact hg

theorem hgood_initial_create (C : Comp V) (O : Oracle V) (h h' : Host V) (hg : HGood C O h)
    (hc : createU C O h = .ok h') : HGood C O h' := by
  unfold createU at hc
  split at hc
  · obtain ⟨ds, _, hc⟩ := except_bind_ok hc
    obtain ⟨h1, hr, hc⟩ := except_bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    rw [← hc]
    apply hgood_schedule
    apply hgood_reflect C O _ h1 _ hr
    intro i hi
    simp only [Option.some.injEq] at hi
    subst hi
    intro n hn
    simp [Inst.mk'] at hn
  · simp only [pure, Except.pure, Except.ok.injEq] at hc; rw [← hc]; exact hg

/-- Every operation of a program keeps `HGood` (sec-annex-d-elements-ext). -/
theorem hgood_hstep (C : Comp V) (O : Oracle V) (L : DefinedLaws O) (h h' : Host V) (op : XOp V)
    (hg : HGood C O h) (hs : hstep C O h op = .ok h') : HGood C O h' := by
  cases op with
  | setAttribute n s =>
    simp only [hstep, setAttribute] at hs
    split at hs
    · refine hgood_attributeChanged C O L _ h' _ _ ?_ hs
      intro i hi; exact hg i hi
    · simp only [pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg
  | removeAttribute n =>
    simp only [hstep, removeAttribute] at hs
    split at hs
    · split at hs
      · refine hgood_attributeChanged C O L _ h' _ _ ?_ hs
        intro i hi; exact hg i hi
      · simp only [pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg
    · simp only [pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg
  | setProp n v =>
    simp only [hstep, setPropU] at hs
    split at hs
    · simp only [pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg
    · exact hgood_setProp C O h h' n v hg hs
  | selfAssign n v =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs
    rw [← hs]
    unfold selfAssign
    split
    · exact hg
    · rename_i i hi
      simp only
      split
      · intro j hj; simp only [Option.some.injEq] at hj; subst hj; exact good_assignProp C O i n v (hg i hi)
      · apply hgood_schedule
        intro j hj; simp only [Option.some.injEq] at hj; subst hj; exact good_assignProp C O i n v (hg i hi)
  | connect =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs
    rw [← hs]; intro i hi; rw [connect_deferred] at hi; exact hg i hi
  | disconnect =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs
    rw [← hs]; intro i hi; exact hg i hi
  | microtask =>
    simp only [hstep] at hs
    split at hs
    · simp only [pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg
    · rename_i t ts _
      have hg' : HGood C O { h with queue := ts } := fun i hi => hg i hi
      cases t with
      | create => exact hgood_initial_create C O _ h' hg' hs
      | destroy =>
        simp only [runTaskU, pure, Except.pure, Except.ok.injEq] at hs
        rw [← hs]; unfold destroy; split
        · intro i hi; simp at hi
        · exact hg'
      | flush => exact hgood_flush C O _ h' hg' hs
  | flushSync => exact hgood_flushSync C O h h' hg hs
  | add t l c =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg
  | remove t l c =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg
  | append c =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg
  | removeChild k =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs; rw [← hs]; exact hg

theorem hgood_hrun (C : Comp V) (O : Oracle V) (L : DefinedLaws O) :
    ∀ (ops : List (XOp V)) (h h' : Host V), HGood C O h → hrun C O h ops = .ok h' → HGood C O h'
  | [], h, h', hg, hr => by
    simp only [hrun, pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact hg
  | op :: ops, h, h', hg, hr => by
    simp only [hrun] at hr
    obtain ⟨h1, hs, hr⟩ := except_bind_ok hr
    exact hgood_hrun C O L ops h1 h' (hgood_hstep C O L h h1 op hg hs) hr

/-- props.reassign.fallback and sec-props-fallback (Annex E) on hosts: in every state that a
    program reaches from a new element (attribute and property writes, own assignments of any
    value including undefined, connections, disconnections, microtasks and flushes), whenever the
    derived of a prop is out of date, it is a declared prop and the props record holds a value
    that is not undefined, which the re-evaluation returns (not the fallback). A re-evaluation
    after a local assignment in which the props getter still yields undefined, the case of
    props.reassign.fallback and of the implementation-defined aspect, therefore never happens on a
    host. -/
theorem stale_defined (C : Comp V) (O : Oracle V) (L : DefinedLaws O) (ops : List (XOp V))
    (h : Host V) (hr : hrun C O Host.new ops = .ok h) (i : Inst V) (hi : h.inst = some i)
    (n : String) (hn : n ∈ i.stale) :
    C.isDeclared n = true ∧ ∃ v, getAttr n i.props = some v ∧ O.isUndefined v = false ∧
      instGet C O i.props n = v := by
  have hg := hgood_hrun C O L ops Host.new h (fun i hi => by simp [Host.new] at hi) hr
  obtain ⟨hd, v, hv, hu⟩ := hg i hi n hn
  exact ⟨hd, v, hv, hu, by simp [instGet, hv, hu]⟩

/-- The same for the composed host (`XHost`): its props part is the host machine (`xrun_host`). -/
theorem x_stale_defined (C : Comp V) (O : Oracle V) (L : DefinedLaws O) (tpl : List SlotEl)
    (css : Bool) (cfg : ShadowCfg) (s : Bool) (ops : List (XOp V)) (r : XHost V × List EvOp)
    (hr : xrunT C O tpl css (XHost.new cfg s) ops = .ok r) (i : Inst V) (hi : r.1.h.inst = some i)
    (n : String) (hn : n ∈ i.stale) :
    C.isDeclared n = true ∧ ∃ v, getAttr n i.props = some v ∧ O.isUndefined v = false ∧
      instGet C O i.props n = v :=
  stale_defined C O L ops r.1.h (xrun_host C O tpl css ops _ r hr) i hi n hn

/-- props.reassign.local, ce.prop.get: after the component assigns undefined to a declared prop
    that has a fallback, reading the prop property of the element gives undefined (a value that
    `sameValue` relates to undefined), not the fallback: a local assignment has no fallback
    (sec-assignderived), whereas an assignment through the accessor has one
    (ce.compile.accessor-fallback). -/
theorem own_undefined_read (C : Comp V) (O : Oracle V)
    (hsv : ∀ x, O.sameValue O.undefined x = true → O.isUndefined x = true)
    (hu : O.isUndefined O.undefined = true)
    (h : Host V) (i : Inst V) (d : PropDef) (name : String) (hd : defOf C.defs name = some d)
    (hdecl : C.isDeclared name = true) (hi : h.inst = some i) :
    O.isUndefined (getProp C O (selfAssign C O h name O.undefined) name) = true := by
  rcases selfAssign_read C O h i d name O.undefined hd hdecl hi with e | e
  · rw [e]; exact hu
  · exact hsv _ e

/-- ce.reflect.update, ce.reflect.remove: when the component assigns undefined to a reflected
    declared prop whose value is not undefined, the next flush removes the attribute of the prop
    and stores undefined in [[Data]], for every `type` (ConvertHostValue(d, undefined,
    toAttribute) is null). -/
theorem own_undefined_reflect (C : Comp V) (O : Oracle V)
    (hnu : O.isNullish O.undefined = true) (hab : O.asBool O.undefined = none)
    (h h' : Host V) (i : Inst V) (d : PropDef) (hd : d ∈ C.defs) (hr : C.reflects d = true)
    (hi : h.inst = some i) (hs : assignSame C O i d.name O.undefined = false)
    (hn1 : ((C.defs.filter C.reflects).map PropDef.observed).Nodup)
    (hn2 : ((C.defs.filter C.reflects).map PropDef.name).Nodup)
    (hf : flush C O (selfAssign C O h d.name O.undefined) = .ok h') :
    getAttr d.observed h'.attrs = none ∧ getAttr d.name h'.data = some O.undefined := by
  obtain ⟨a, ha, h1, h2⟩ := selfAssign_reflects C O h h' i d hd hr O.undefined hi hs hn1 hn2 hf
  have : toAttr O d O.undefined = .ok none := by
    unfold toAttr
    split <;> simp [hnu, hab, pure, Except.pure]
  rw [this] at ha
  cases ha
  exact ⟨h1, h2⟩

theorem getAttr_map_pair {W : Type} (f : String → W) (n : String) :
    ∀ l : List String, getAttr n (l.map fun m => (m, f m)) = if n ∈ l then some (f n) else none
  | [] => rfl
  | m :: ms => by
    simp only [List.map_cons, getAttr, List.mem_cons]
    by_cases e : m = n
    · subst e; simp
    · rw [getAttr_map_pair f n ms]
      have e' : n ≠ m := fun x => e x.symm
      simp [e, e']

/-- ce.lifecycle.reconnect, props.fallback.undefined, ce.reflect.initial: when [[Data]] holds
    undefined for a declared prop with a fallback (for example after the component assigned
    undefined to a reflected prop, `own_undefined_reflect`), the instance created by the next
    creation microtask reads the fallback for it, and the reflect effect that runs at that
    creation stores the fallback in [[Data]] (it does not take the attribute of the element, since a
    value is stored, sec-host-connected step 8). -/
theorem own_undefined_reconnect (C : Comp V) (O : Oracle V) (h h' : Host V) (n : String)
    (u f : V) (hc : h.connected = true) (hi : h.inst = none) (hdat : getAttr n h.data = some u)
    (hu : O.isUndefined u = true) (hfb : C.fallback n = some f)
    (hcr : createU C O h = .ok h') :
    ∃ i, h'.inst = some i ∧ cur C O i n = f := by
  unfold createU at hcr
  have hcond : (h.connected && h.inst.isNone) = true := by simp [hc, hi]
  rw [ite_eq_left hcond] at hcr
  obtain ⟨ds, hds, hcr⟩ := except_bind_ok hcr
  obtain ⟨h1, hr, hcr⟩ := except_bind_ok hcr
  simp only [pure, Except.pure, Except.ok.injEq] at hcr
  have hk := initialData_keeps C O n u h.attrs h.data ds hds hdat
  have hk2 : getAttr n (adopt O C.defs { h with data := ds }).data = some u :=
    (adopt_keeps O n C.defs { h with data := ds } u hk).1
  have hinst := reflect_inst C O _ h1 hr
  obtain ⟨i', hi', _, _, _, hcur⟩ := hinst.2.2.2.2 _ rfl
  refine ⟨i', by rw [← hcr, schedule_inst, hi'], ?_⟩
  rw [hcur n]
  unfold cur Inst.mk'
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  have hin : instGet C O (adopt O C.defs { h with data := ds }).data n = f := by
    simp [instGet, hk2, hu, hfb]
  rw [getAttr_map_pair]
  split <;> simp [hin]

end SvelteElements.CE.Ext
