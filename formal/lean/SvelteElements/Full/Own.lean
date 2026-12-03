/-
  Annex D.12 (SvelteElements), custom elements beyond props: the component's own assignments to
  its declared props. In runes mode an assignment `name = v` in the hosted component to a
  declared prop assigns the derived through which the component reads it (AssignDerived,
  sec-assignderived, props.reassign.local); the effects that read it, the template and the reflect
  effect, are scheduled (sec-scheduleeffect) and run at the next flush, a microtask or
  `flushSync()` (sec-microtask-flush). Reflection then writes the attribute (ce.reflect.update:
  "for example because the component assigns to it"), and reading the prop property of the
  element returns the assigned value (ce.prop.get).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.Full.Class

namespace SvelteElements.CE.Full

open SvelteElements SvelteElements.CE

variable {V : Type}

/-- Whether an assignment of `v` to the derived of `name` changes nothing (sec-assignderived step
    3: the value it holds, after it is evaluated, is StrictEquals to `v`). -/
def assignSame (C : Comp V) (O : Oracle V) (i : Inst V) (name : String) (v : V) : Bool :=
  match getAttr name (evalProp C O i name).cache with
  | some ov => O.sameValue v ov
  | none => false

/-- An assignment `name = v` by the hosted component to its declared prop `name`
    (props.reassign.local, sec-assignderived): the derived is assigned; when that is a change, the
    effects that read it are scheduled for the next flush (the microtask flush, batch.microtask).
    Unlike an assignment through the accessor of the element (`setProp`), there is no fallback for
    undefined and no synchronous flush. Without an instance there is no component to assign. -/
def selfAssign (C : Comp V) (O : Oracle V) (h : Host V) (name : String) (v : V) : Host V :=
  match h.inst with
  | none => h
  | some i =>
    let h' := { h with inst := some (assignProp C O i name v) }
    if assignSame C O i name v then h' else schedule h'

theorem evalProp_changed (C : Comp V) (O : Oracle V) (i : Inst V) (n : String)
    (h : i.changed = true) : (evalProp C O i n).changed = true := by
  unfold evalProp; split <;> simp [h]

theorem evalAll_changed (C : Comp V) (O : Oracle V) :
    ∀ (ns : List String) (i : Inst V), i.changed = true → (evalAll C O i ns).changed = true
  | [], _, h => h
  | n :: ns, i, h => evalAll_changed C O ns _ (evalProp_changed C O i n h)

theorem assignProp_new (C : Comp V) (O : Oracle V) (i : Inst V) (n : String) (v : V)
    (hs : assignSame C O i n v = false) :
    cur C O (assignProp C O i n v) n = v ∧
      (C.reflectsName n = true → (assignProp C O i n v).changed = true) ∧
      (assignProp C O i n v).props = i.props ∧ (assignProp C O i n v).shown = i.shown := by
  unfold assignSame at hs
  obtain ⟨p1, p2, _, _⟩ := evalProp_props C O i n
  unfold assignProp
  simp only
  cases hc : getAttr n (evalProp C O i n).cache with
  | none =>
    simp only
    refine ⟨by simp [cur, getAttr_setAttr_same, List.mem_filter], fun hr => by simp [hr], p1, p2⟩
  | some ov =>
    rw [hc] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp [cur, getAttr_setAttr_same, List.mem_filter], fun hr => by simp [hr], p1, p2⟩

/-- ce.prop.get, props.reassign.local: after the component assigns `v` to a declared prop, reading
    the prop property of the element returns `v`, or a value StrictEquals to it that the prop held
    already. -/
theorem selfAssign_read (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (d : PropDef)
    (name : String) (v : V) (hd : defOf C.defs name = some d) (hdecl : C.isDeclared name = true)
    (hi : h.inst = some i) :
    getProp C O (selfAssign C O h name v) name = v ∨
      O.sameValue v (getProp C O (selfAssign C O h name v) name) = true := by
  have hg : ∀ h' : Host V, h'.inst = some (assignProp C O i name v) →
      getProp C O h' name = cur C O (assignProp C O i name v) name := by
    intro h' e; simp [getProp, hd, e, hdecl]
  have hinst : (selfAssign C O h name v).inst = some (assignProp C O i name v) := by
    unfold selfAssign; rw [hi]; simp only; split
    · rfl
    · rw [schedule_inst]
  rw [hg _ hinst]
  exact cur_assignProp C O i name v

/-- ce.reflect.update ("it is not updated before the flush"): the component's assignment changes
    neither the attributes of the element, [[Data]], the props record nor what the DOM of the
    instance shows; when it changes the prop, the microtask flush is pending. -/
theorem selfAssign_deferred (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (name : String)
    (v : V) (hi : h.inst = some i) :
    (selfAssign C O h name v).attrs = h.attrs ∧ (selfAssign C O h name v).data = h.data ∧
      (∃ i', (selfAssign C O h name v).inst = some i' ∧ i'.props = i.props ∧ i'.shown = i.shown) ∧
      (assignSame C O i name v = false → Task.flush ∈ (selfAssign C O h name v).queue) := by
  have hp : (assignProp C O i name v).props = i.props ∧ (assignProp C O i name v).shown = i.shown := by
    unfold assignProp
    obtain ⟨p1, p2, _, _⟩ := evalProp_props C O i name
    simp only; split <;> (try split) <;> exact ⟨p1, p2⟩
  unfold selfAssign
  rw [hi]
  simp only
  split
  · rename_i hs
    exact ⟨rfl, rfl, ⟨_, rfl, hp⟩, fun e => by rw [hs] at e; cases e⟩
  · refine ⟨?_, ?_, ⟨_, schedule_inst _, hp⟩, fun _ => flush_mem_schedule _⟩ <;>
      (unfold schedule; split <;> rfl)

/-- ce.reflect.update ("because the component assigns to it"), ce.reflect.attribute-name,
    ce.reflect.remove, ce.reflect.boolean, ce.reflect.json, ce.reflect.plain: when the component
    assigns a new value `v` to a reflected declared prop, the next flush runs the reflect effect,
    after which the attribute of the prop is `v` converted by ConvertHostValue(d, v, toAttribute)
    (absent for null and undefined) and [[Data]] holds `v`, provided reflected props have distinct
    names and attributes. -/
theorem selfAssign_reflects (C : Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V) (d : PropDef)
    (hd : d ∈ C.defs) (hr : C.reflects d = true) (v : V) (hi : h.inst = some i)
    (hs : assignSame C O i d.name v = false)
    (hn1 : ((C.defs.filter C.reflects).map PropDef.observed).Nodup)
    (hn2 : ((C.defs.filter C.reflects).map PropDef.name).Nodup)
    (hf : flush C O (selfAssign C O h d.name v) = .ok h') :
    ∃ a, toAttr O d v = .ok a ∧ getAttr d.observed h'.attrs = a ∧ getAttr d.name h'.data = some v := by
  have hrn : C.reflectsName d.name = true := by
    unfold Comp.reflectsName; exact List.any_eq_true.mpr ⟨d, hd, by simp [hr]⟩
  obtain ⟨c1, c2, _, _⟩ := assignProp_new C O i d.name v hs
  have hinst : (selfAssign C O h d.name v).inst = some (assignProp C O i d.name v) := by
    unfold selfAssign; rw [hi]; simp only [hs, Bool.false_eq_true, ↓reduceIte]; rw [schedule_inst]
  obtain ⟨_, _, hrefl, _⟩ := flush_reflects C O _ h' _ hinst hf
  have hch := evalAll_changed C O C.declared _ (c2 hrn)
  have hr' := hrefl hch
  obtain ⟨e1, _, _, _, e4⟩ := evalAll_spec C O C.declared (assignProp C O i d.name v)
  obtain ⟨a, ha1, ha2, ha3⟩ := reflect_sound C O _ h' _ rfl hr' hn1 hn2 d hd hr
  have hcur : cur C O { evalAll C O (assignProp C O i d.name v) C.declared with
      shown := snapshot C O (evalAll C O (assignProp C O i d.name v) C.declared),
      restChanged := false } d.name = v := by
    have : ∀ (j : Inst V) (sh : List (String × V)) (rc : Bool),
        cur C O { j with shown := sh, restChanged := rc } d.name = cur C O j d.name := by
      intro j sh rc; rfl
    rw [this, e4, c1]
  rw [hcur] at ha1 ha3
  exact ⟨a, ha1, ha2, ha3⟩

/-- ce.reflect.update, ce.prop.get: an assignment of the value the prop already has (StrictEquals)
    changes nothing: no flush is scheduled and the reflect effect does not run for it. -/
theorem selfAssign_same (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (name : String)
    (v : V) (hi : h.inst = some i) (hs : assignSame C O i name v = true) :
    (selfAssign C O h name v).queue = h.queue ∧
      (selfAssign C O h name v).inst = some (evalProp C O i name) := by
  have e : assignProp C O i name v = evalProp C O i name := by
    unfold assignSame at hs
    unfold assignProp
    simp only
    split
    · rename_i ov hc
      rw [hc] at hs
      simp [hs]
    · rename_i hc
      rw [hc] at hs
      cases hs
  unfold selfAssign
  rw [hi]
  simp [hs, e]

end SvelteElements.CE.Full
