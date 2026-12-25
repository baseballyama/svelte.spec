/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": the host of
  `Pkg19CustomElements03.lean` is a conservative extension of the one of `Host.lean` with step 9 of
  connectedCallback (`Full/Class.lean`) and assignments of the component (`Full/Own.lean`): for a
  runes component without bindable props, and ASCII lowercasing as String.prototype.toLowerCase,
  every operation is the operation of those files. So their theorems hold for such components here.
-/
import SvelteElements.Pkg19CustomElements03

namespace SvelteElements.Pkg19CustomElements03

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

/-- A component of `Host.lean` (sec-annex-d-elements-hosts). -/
def base (C : CE.Comp V) : PComp V := { C with low := lower, runes := true, bindable := [], proxy := id }

/-- A host of `Host.lean`. -/
def lift (h : Host V) : PHost V := ⟨h, []⟩

theorem base_localV (C : CE.Comp V) (n : String) (v : V) : localV (base C) n v = v := by
  unfold localV; simp [base]

theorem base_inst (C : CE.Comp V) : instComp (base C) [] = C := rfl

theorem base_propName (defs : List PropDef) (a : String) :
    propNameL lower defs a = propNameForAttr defs a := by
  induction defs with
  | nil => rfl
  | cons d ds ih =>
    unfold propNameL propNameForAttr
    rw [ih]; rfl

theorem base_bound (C : CE.Comp V) (r : List (String × V)) : boundAt (base C) r = [] := by
  unfold boundAt PComp.canBind
  simp [base]

theorem base_write (C : CE.Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (n : String) (v : V) :
    writeB (base C) O (lift h) i n v = lift (writeProp C O h i n v) := by
  unfold writeB
  simp [lift, base_inst]

theorem base_attrChanged (C : CE.Comp V) (O : Oracle V) (h : Host V) (a : String)
    (s : Option String) :
    attrChanged (base C) O (lift h) a s = (attributeChanged C O h a s).map lift := by
  unfold attrChanged attributeChanged
  have e : propNameL (base C).low C.defs a = propNameForAttr C.defs a := base_propName _ _
  have e2 : (base C).defs = C.defs := rfl
  simp only [e, e2]
  cases toProp O (defOf C.defs (propNameForAttr C.defs a)) s with
  | error _ => rfl
  | ok v =>
    simp only [bind, Except.bind]
    cases hi : h.inst with
    | none => simp [lift, hi, Except.map, pure, Except.pure]
    | some i =>
      have := base_write C O { h with data := setAttr (propNameForAttr C.defs a) v h.data } i
        (propNameForAttr C.defs a) v
      simp only [lift, hi, Except.map, pure, Except.pure] at this ⊢
      rw [this]

/-- `element.setAttribute` and `element.removeAttribute` are those of `Host.lean`. -/
theorem base_changeAttr (C : CE.Comp V) (O : Oracle V) (h : Host V) (name : String) :
    (∀ s, changeAttr (base C) O (lift h) name (some s) = (setAttribute C O h name s).map lift) ∧
      changeAttr (base C) O (lift h) name none = (removeAttribute C O h name).map lift := by
  have hobs : observedL (base C).low (base C).defs = observed C.defs := rfl
  refine ⟨fun s => ?_, ?_⟩
  · unfold changeAttr setAttribute
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hobs]
    split
    · exact base_attrChanged C O _ _ _
    · rfl
  · unfold changeAttr removeAttribute
    simp only [Option.isNone_none, Bool.true_and, hobs]
    cases hg : getAttr (lower name) h.attrs with
    | none => simp [lift, hg, Except.map, pure, Except.pure]
    | some t =>
      simp only [lift, hg, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
      split
      · exact base_attrChanged C O _ _ _
      · rfl

theorem base_flush (C : CE.Comp V) (O : Oracle V) (h : Host V) :
    flushP (base C) O (lift h) = (CE.flush C O h).map lift ∧
      flushSyncP (base C) O (lift h) = (CE.flushSync C O h).map lift := by
  unfold flushP flushSyncP
  simp only [lift, base_inst]
  refine ⟨?_, ?_⟩
  · cases CE.flush C O h <;> rfl
  · cases CE.flushSync C O h <;> rfl

/-- A property write is that of `Host.lean`. -/
theorem base_setProp (C : CE.Comp V) (O : Oracle V) (h : Host V) (name : String) (v : V) :
    setPropP (base C) O (lift h) name v = (setProp C O h name v).map lift := by
  unfold setPropP setProp
  have e2 : (base C).defs = C.defs := rfl
  simp only [e2]
  cases defOf C.defs name with
  | none => rfl
  | some d =>
    cases hi : h.inst with
    | none => simp [lift, hi, Except.map, pure, Except.pure]
    | some i =>
      have e3 : (base C).isDeclared name = C.isDeclared name := rfl
      simp only [lift, hi, e3]
      split
      · exact (base_flush C O _).2
      · exact congrArg Except.ok (base_write C O _ i name _)

/-- An assignment of the component is that of `Full/Own.lean`. -/
theorem base_assign (C : CE.Comp V) (O : Oracle V) (h : Host V) (name : String) (v : V) :
    assignP (base C) O (lift h) name v = lift (selfAssign C O h name v) := by
  unfold assignP
  cases hi : h.inst with
  | none => simp [lift, hi, selfAssign]
  | some i => simp [lift, hi, base_inst, base_localV]

theorem base_initialData (C : CE.Comp V) (O : Oracle V) :
    ∀ (as : List (String × String)) (ds : List (String × V)),
      initialDataL (base C) O as ds = initialData C O as ds
  | [], _ => rfl
  | (a, s) :: as, ds => by
    unfold initialDataL initialData
    have e : propNameL (base C).low C.defs a = propNameForAttr C.defs a := base_propName _ _
    have e2 : (base C).defs = C.defs := rfl
    simp only [e, e2, base_initialData C O as]

/-- The creation microtask is that of `Full/Class.lean`, and so that of `Host.lean` for an element
    without own properties named like props (`Full.createU_eq_create`). -/
theorem base_create (C : CE.Comp V) (O : Oracle V) (h : Host V) :
    createP (base C) O (lift h) = (createU C O h).map lift := by
  unfold createP createU
  simp only [lift, base_initialData, base_bound, base_inst, initRecord]
  split
  · cases initialData C O h.attrs h.data with
    | error _ => rfl
    | ok ds =>
      simp only [bind, Except.bind, pure, Except.pure]
      have e2 : (base C).defs = C.defs := rfl
      simp only [e2]
      generalize reflect C O _ = r
      cases r <;> rfl
  · rfl

theorem base_drain (C : CE.Comp V) (O : Oracle V) :
    ∀ (k : Nat) (h : Host V), drainP (base C) O k (lift h) = (drainU C O k h).map lift
  | 0, _ => rfl
  | k + 1, h => by
    unfold drainP drainU
    cases hq : h.queue with
    | nil => simp [lift, hq, Except.map, pure, Except.pure]
    | cons t ts =>
      have ht : ∀ g : Host V, runTaskP (base C) O (lift g) t = (runTaskU C O g t).map lift := by
        intro g
        cases t with
        | create => exact base_create C O g
        | destroy => rfl
        | flush => exact (base_flush C O g).1
      simp only [lift, hq]
      have := ht { h with queue := ts }
      simp only [lift] at this
      rw [this]
      cases runTaskU C O { h with queue := ts } t with
      | error _ => rfl
      | ok g => exact base_drain C O k g

/-- The pending microtasks are those of `Full/Class.lean`. -/
theorem base_settle (C : CE.Comp V) (O : Oracle V) (h : Host V) :
    settleP (base C) O (lift h) = (settleU C O h).map lift := base_drain C O _ h

end SvelteElements.Pkg19CustomElements03
