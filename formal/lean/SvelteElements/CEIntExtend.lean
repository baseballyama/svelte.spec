/-
  Annex D.12 (SvelteElements), area "ce-int": the class returned by `extend` over whole programs, and
  what a closed shadow root lets the document observe over whole programs (ce.class.extend,
  ce.class.shadow-init, sec-annex-d-elements-ce-int).

  `ExtExtend.lean` states, for one state of the host, that a member of the extended class D
  shadows the accessor of a prop of the same name and that the other props keep the accessors of
  the host model. Here elements of D are run by programs of property reads, property writes and the
  other operations of the host machine (`erun`). A write `element[name] = v`, also the host
  operation `.setProp`, follows ECMA-262 OrdinarySet over the lookup of `ExtExtend.lean` (`setE`):
  an own data property, a field of D, an accessor of D (user code) or a data member of D (shadowed
  by a new own property), and otherwise the property write of the host machine. Without `extend`
  this is the host machine itself (`setE_none`, `erun_none_hrun`).

  * `hstep_ownSub`, `setStep_noOwn`: no host operation and no write of another name creates an own
    property `name` (ce.prop.expando creates one only for the name written);
  * `extend_conservative`: for every program whose property reads and writes name only names that
    D does not define, the run of an element of D and the run of an element of the class without
    `extend` (`Ext.none`) reach the same states and read the same values, at every step;
  * `extend_member_reach`: an accessor of D is found by the lookup in every state that any program
    reaches (ce.class.extend);
  * `extend_override`: for every program, a write to a name that D defines as an accessor never
    reaches the host model: the run is the run of the program without those writes;
  * `closed_unobservable`: for every program on an element whose shadow root is closed, no node of
    its shadow tree is observable from the document through `element.shadowRoot`,
    `assignedSlot` of a child or `composedPath()` of an event seen outside the shadow tree (the DOM
    accessors, an external standard, give them only for an open root), while the slots are
    rendered and the child nodes are assigned as with an open root. This is the parametricity of
    `x_closed` with a transcription of DOM: it adds nothing about the algorithms of Svelte.

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ce-int).
-/
import SvelteElements.CEIntHost
import SvelteElements.ExtExtend

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.CEInt

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-! ## Own properties of the host machine -/

/-- The own properties of `h'` include no name that `h` lacks: the operation created no own
    property (ce.prop.expando creates them; step 9 of sec-host-connected only removes them). -/
def OwnSub (h h' : Host V) : Prop := ∀ n, getAttr n h.own = none → getAttr n h'.own = none

theorem ownSub_eq {h h' : Host V} (e : h'.own = h.own) : OwnSub h h' := fun n hn => by rw [e]; exact hn

theorem ownSub_trans {h1 h2 h3 : Host V} (a : OwnSub h1 h2) (b : OwnSub h2 h3) : OwnSub h1 h3 :=
  fun n hn => b n (a n hn)

theorem schedule_own (h : Host V) : (schedule h).own = h.own := by
  unfold schedule; split <;> rfl

theorem writeProp_own (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (n : String) (v : V) :
    (writeProp C O h i n v).own = h.own := by
  unfold writeProp; simp only; split <;> simp [schedule_own]

theorem attributeChanged_own (C : Comp V) (O : Oracle V) (h h' : Host V) (n : String)
    (a : Option String) (hr : attributeChanged C O h n a = .ok h') : h'.own = h.own := by
  unfold attributeChanged at hr
  obtain ⟨v, _, h2⟩ := except_bind_ok hr
  simp only at h2
  split at h2
  · simp only [pure, Except.pure, Except.ok.injEq] at h2; rw [← h2]
  · simp only [pure, Except.pure, Except.ok.injEq] at h2; rw [← h2, writeProp_own]

theorem flush_own (C : Comp V) (O : Oracle V) (h h' : Host V) (hr : flush C O h = .ok h') :
    h'.own = h.own := by
  unfold flush at hr
  split at hr
  · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]
  · simp only at hr
    split at hr
    · rw [reflect_own C O _ _ hr]
    · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]

theorem flushSync_own (C : Comp V) (O : Oracle V) (h h' : Host V) (hr : flushSync C O h = .ok h') :
    h'.own = h.own := by
  unfold flushSync at hr; rw [flush_own C O _ _ hr]

theorem adopt_ownSub (O : Oracle V) : ∀ (ds : List PropDef) (h : Host V), OwnSub h (adopt O ds h)
  | [], _ => fun _ hn => hn
  | d :: ds, h => by
    unfold adopt
    split
    · split
      · exact adopt_ownSub O ds h
      · refine ownSub_trans ?_ (adopt_ownSub O ds _)
        intro n hn
        simp only
        by_cases e : n = d.name
        · subst e; exact getAttr_remAttr_same _ _
        · rw [getAttr_remAttr_ne e]; exact hn
    · exact adopt_ownSub O ds h

theorem createU_own (C : Comp V) (O : Oracle V) (h h' : Host V) (hr : createU C O h = .ok h') :
    OwnSub h h' := by
  unfold createU at hr
  split at hr
  · obtain ⟨ds, _, h2⟩ := except_bind_ok hr
    obtain ⟨h3, h3e, h4⟩ := except_bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h4
    rw [← h4]
    intro n hn
    rw [schedule_own, reflect_own C O _ _ h3e]
    exact adopt_ownSub O C.defs { h with data := ds } n hn
  · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x

/-- Every operation of the host machine other than a property write creates no own property: the
    attribute callbacks, the component's own assignments, the microtasks (step 9 of
    sec-host-connected removes own properties) and flushes write [[Data]], the instance and the
    attributes only. -/
theorem hstep_ownSub (C : Comp V) (O : Oracle V) (h h' : Host V) (o : XOp V)
    (ho : ∀ n v, o ≠ .setProp n v) (hr : hstep C O h o = .ok h') : OwnSub h h' := by
  cases o with
  | setProp n v => exact absurd rfl (ho n v)
  | setAttribute n s =>
    simp only [hstep, setAttribute] at hr
    split at hr
    · exact ownSub_eq (by have := attributeChanged_own C O _ _ _ _ hr; simpa using this)
    · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x
  | removeAttribute n =>
    simp only [hstep, removeAttribute] at hr
    split at hr
    · split at hr
      · exact ownSub_eq (by have := attributeChanged_own C O _ _ _ _ hr; simpa using this)
      · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x
    · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x
  | selfAssign n v =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hr
    rw [← hr]; unfold selfAssign
    split
    · exact fun _ x => x
    · split
      · exact fun _ x => x
      · exact ownSub_eq (schedule_own _)
  | connect =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hr
    rw [← hr]; unfold connect; simp only; split <;> exact fun _ x => x
  | disconnect =>
    simp only [hstep, pure, Except.pure, Except.ok.injEq] at hr
    rw [← hr]; exact fun _ x => x
  | microtask =>
    simp only [hstep] at hr
    split at hr
    · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x
    · rename_i t ts _
      cases t with
      | create => exact createU_own C O { h with queue := ts } h' hr
      | destroy =>
        simp only [runTaskU, pure, Except.pure, Except.ok.injEq] at hr
        rw [← hr]; unfold destroy; split <;> exact fun _ x => x
      | flush => exact ownSub_eq (flush_own C O { h with queue := ts } h' hr)
  | flushSync => exact ownSub_eq (flushSync_own C O _ _ hr)
  | add t l c => simp only [hstep, pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x
  | remove t l c => simp only [hstep, pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x
  | append c => simp only [hstep, pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x
  | removeChild k => simp only [hstep, pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact fun _ x => x

/-- A property write of the host machine creates at most an own property of the name written
    (ce.prop.expando; a prop of the definition is stored in [[Data]], sec-hostpropset). -/
theorem setProp_own (C : Comp V) (O : Oracle V) (h h' : Host V) (n m : String) (v : V)
    (hne : m ≠ n) (hr : hstep C O h (.setProp n v) = .ok h') (hm : getAttr m h.own = none) :
    getAttr m h'.own = none := by
  simp only [hstep, setPropU] at hr
  split at hr
  · simp only [pure, Except.pure, Except.ok.injEq] at hr
    rw [← hr]; simp only; rw [getAttr_setAttr_ne _ hne]; exact hm
  · unfold setProp at hr
    split at hr
    · simp only at hr
      split at hr
      · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]; exact hm
      · split at hr
        · rw [flushSync_own C O _ _ hr]; exact hm
        · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr, writeProp_own]; exact hm
    · simp only [pure, Except.pure, Except.ok.injEq] at hr
      rw [← hr]; simp only; rw [getAttr_setAttr_ne _ hne]; exact hm

/-! ## Programs on an element of the class returned by `extend` -/

/-- An operation of a program on an element of D = extend(C) (ce.class.extend): a read
    `element[name]`, a write `element[name] = v`, or an operation of the host machine
    (connections, microtasks, attributes, ...). A host operation `.setProp name v` is also the
    write `element[name] = v` and is looked up on D like `.set` (`estep`). -/
inductive EOp (V : Type) where
  | get (name : String)
  | set (name : String) (v : V)
  | op (o : XOp V)

/-- `element[name] = v` on an element of D
    ([ECMA-262 OrdinarySet](https://tc39.es/ecma262/#sec-ordinaryset), an external standard,
    with the property lookup of `ExtExtend.lean`): an own data property of the element (one that
    the program created, ce.prop.expando) gets the value; an instance field of D (an own data
    property outside the host model) gets it, and the host is unchanged (`none`); a prototype
    member of D is called when it is an accessor (`acc i`: its setter is user code, `none`) and is
    shadowed by a new own data property when it is a data property; any other name is
    `element[name] = v` of the host machine (`hstep` with `.setProp`: HostPropSet for a prop of
    the definition, sec-hostpropset, and an own property otherwise, ce.prop.expando). -/
def setE (C : Comp V) (O : Oracle V) (D : Ext) (acc : Nat → Bool) (h : Host V) (name : String)
    (v : V) : Option (Except V (Host V)) :=
  match getAttr name h.own with
  | some _ => some (pure { h with own := setAttr name v h.own })
  | none =>
    match D.fields.lookup name with
    | some _ => none
    | none =>
      match D.proto.lookup name with
      | some i => if acc i then none else some (pure { h with own := setAttr name v h.own })
      | none => some (hstep C O h (.setProp name v))

/-- A write on an element of D: `setE`, or nothing when user code handles it. -/
def setStep (C : Comp V) (O : Oracle V) (D : Ext) (acc : Nat → Bool) (h : Host V) (name : String)
    (v : V) : Except V (Host V × Option (Option V)) :=
  match setE C O D acc h name v with
  | some r => do let h' ← r; pure (h', none)
  | none => pure (h, none)

/-- One operation on an element of D (sec-hostpropget, sec-hostpropset with the lookup of
    `ExtExtend.lean`): a read returns `getX` (`none` when it finds a member of D, whose value user
    code decides); a write, also the host operation `.setProp`, performs `setStep`; the other
    operations are those of the host machine (`hstep`). -/
def estep (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext) (acc : Nat → Bool)
    (h : Host V) : EOp V → Except V (Host V × Option (Option V))
  | .get n => pure (h, some (getX C O exports html D h n))
  | .set n v => setStep C O D acc h n v
  | .op o => match o with
    | .setProp n v => setStep C O D acc h n v
    | o => do let h' ← hstep C O h o; pure (h', none)

/-- Run a program on an element of D; returns the final state and the results of the reads. -/
def erun (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext) (acc : Nat → Bool) :
    Host V → List (EOp V) → Except V (Host V × List (Option (Option V)))
  | h, [] => pure (h, [])
  | h, o :: os => do
    let (h', r) ← estep C O exports html D acc h o
    let (hf, rs) ← erun C O exports html D acc h' os
    pure (hf, r :: rs)

/-- The name that an operation reads or writes, if any (`.op (.setProp n v)` writes `n`). -/
def eName : EOp V → Option String
  | .get n => some n
  | .set n _ => some n
  | .op (.setProp n _) => some n
  | .op _ => none

/-- The names that the reads and writes of a program use. -/
def eNames (os : List (EOp V)) : List String := os.filterMap eName

/-- D does not define `name` as an instance field or a prototype member. -/
def Free (D : Ext) (name : String) : Prop := D.fields.lookup name = none ∧ D.proto.lookup name = none

theorem lookup_free (defs : List PropDef) (exports html : List String) (D : Ext) (h : Host V)
    (n : String) (hf : Free D n) :
    lookup defs exports html D h n = lookup defs exports html Ext.none h n := by
  simp [lookup, hf.1, hf.2, Ext.none]

theorem setE_free (C : Comp V) (O : Oracle V) (D : Ext) (acc : Nat → Bool) (h : Host V)
    (n : String) (v : V) (hf : Free D n) :
    setE C O D acc h n v = setE C O Ext.none acc h n v := by
  simp [setE, hf.1, hf.2, Ext.none]

/-- Without `extend`, a write is the property write of the host machine: `setE` is `hstep` with
    `.setProp` (sec-hostpropset, ce.prop.expando; `setPropU` writes an own property that is there). -/
theorem setE_none (C : Comp V) (O : Oracle V) (acc : Nat → Bool) (h : Host V) (n : String) (v : V) :
    setE C O Ext.none acc h n v = some (hstep C O h (.setProp n v)) := by
  unfold setE
  cases e : getAttr n h.own with
  | some w => simp [hstep, setPropU, e]
  | none => simp [Ext.none]

theorem estep_free (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
    (acc : Nat → Bool) (h : Host V) (o : EOp V) (hf : ∀ n ∈ (eName o).toList, Free D n) :
    estep C O exports html D acc h o = estep C O exports html Ext.none acc h o := by
  cases o with
  | get n =>
    have := lookup_free (V := V) C.defs exports html D h n (hf n (by simp [eName]))
    simp [estep, getX, this]
  | set n v => simp [estep, setStep, setE_free C O D acc h n v (hf n (by simp [eName]))]
  | op o =>
    cases o with
    | setProp n v => simp [estep, setStep, setE_free C O D acc h n v (hf n (by simp [eName]))]
    | _ => rfl

/-- ce.class.extend over whole programs: when the class returned by `extend` defines none of the
    names that a program reads or writes, every run of the program on an element of that class
    (connections, disconnections, microtasks, attribute changes, property reads and writes, in any
    order) reaches the same states of the host model and reads the same values as on an element of
    the class C itself, so every theorem of sec-annex-d-elements-theorems and
    sec-annex-d-elements-full about props holds for the elements of the extended class. -/
theorem extend_conservative (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
    (acc : Nat → Bool) :
    ∀ (ops : List (EOp V)) (h : Host V), (∀ n ∈ eNames ops, Free D n) →
      erun C O exports html D acc h ops = erun C O exports html Ext.none acc h ops
  | [], _, _ => rfl
  | o :: os, h, hf => by
    have h1 : ∀ n ∈ (eName o).toList, Free D n := by
      intro n hn; apply hf; simp only [eNames, List.filterMap_cons]
      cases e : eName o <;> simp_all
    have h2 : ∀ n ∈ eNames os, Free D n := by
      intro n hn; apply hf; simp only [eNames, List.filterMap_cons]
      cases eName o <;> simp_all [eNames]
    simp only [erun, estep_free C O exports html D acc h o h1]
    cases estep C O exports html Ext.none acc h o with
    | error e => rfl
    | ok r =>
      simp only [bind, Except.bind]
      rw [extend_conservative C O exports html D acc os r.1 h2]

/-- The final states and the reads of a run, forgetting the results of the dropped writes. -/
def finalOf (r : Except V (Host V × List (Option (Option V)))) : Except V (Host V) := r.map (·.1)

/-- The class without `extend` runs the host machine: a program of host operations on an element
    of C reaches the state of `hrun` (sec-annex-d-elements-ext). -/
theorem erun_none_hrun (C : Comp V) (O : Oracle V) (exports html : List String) (acc : Nat → Bool) :
    ∀ (ops : List (XOp V)) (h : Host V),
      finalOf (erun C O exports html Ext.none acc h (ops.map .op)) = hrun C O h ops
  | [], h => rfl
  | o :: os, h => by
    have e1 : estep C O exports html Ext.none acc h (.op o) =
        (do let h' ← hstep C O h o; pure (h', none)) := by
      cases o with
      | setProp n v => simp [estep, setStep, setE_none]
      | _ => rfl
    simp only [List.map_cons, erun, e1, hrun]
    cases hstep C O h o with
    | error e => rfl
    | ok h' =>
      simp only [bind, Except.bind, pure, Except.pure]
      rw [← erun_none_hrun C O exports html acc os h']
      simp only [finalOf]
      cases erun C O exports html Ext.none acc h' (os.map .op) <;> rfl

/-- The name that an operation writes, if any. -/
def wName : EOp V → Option String
  | .set n _ => some n
  | .op (.setProp n _) => some n
  | _ => none

/-- The program without its writes to `name` (`.set` and the host operation `.setProp`). -/
def dropSets (name : String) : List (EOp V) → List (EOp V)
  | [] => []
  | o :: os => if wName o = some name then dropSets name os else o :: dropSets name os

/-- The element has no own property named `name`. -/
def NoOwn (name : String) (h : Host V) : Prop := getAttr name h.own = none

theorem finalOf_cons (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
    (acc : Nat → Bool) (h : Host V) (o : EOp V) (os : List (EOp V)) :
    finalOf (erun C O exports html D acc h (o :: os)) =
      match estep C O exports html D acc h o with
      | .error e => .error e
      | .ok r => finalOf (erun C O exports html D acc r.1 os) := by
  simp only [erun, finalOf, bind, Except.bind]
  cases estep C O exports html D acc h o with
  | error e => rfl
  | ok r =>
    simp only
    cases erun C O exports html D acc r.1 os <;> rfl

/-- A write to another name keeps `NoOwn name` (it creates at most an own property of its own
    name, `setProp_own`). -/
theorem setE_noOwn (C : Comp V) (O : Oracle V) (D : Ext) (acc : Nat → Bool) (h : Host V)
    (n name : String) (v : V) (hne : name ≠ n) (hn : NoOwn name h) (h' : Host V)
    (hr : setE C O D acc h n v = some (.ok h')) : NoOwn name h' := by
  unfold setE at hr
  cases e1 : getAttr n h.own with
  | some w =>
    simp only [e1, pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hr
    rw [← hr]; unfold NoOwn; simp only; rw [getAttr_setAttr_ne _ hne]; exact hn
  | none =>
    simp only [e1] at hr
    cases e2 : D.fields.lookup n with
    | some j => simp [e2] at hr
    | none =>
      simp only [e2] at hr
      cases e3 : D.proto.lookup n with
      | some j =>
        simp only [e3] at hr
        split at hr
        · cases hr
        · simp only [pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hr
          rw [← hr]; unfold NoOwn; simp only; rw [getAttr_setAttr_ne _ hne]; exact hn
      | none =>
        simp only [e3, Option.some.injEq] at hr
        exact setProp_own C O h h' n name v hne hr hn

/-- A write to another name keeps `NoOwn name` (it creates at most an own property of its own
    name, `setProp_own`). -/
theorem setStep_noOwn (C : Comp V) (O : Oracle V) (D : Ext) (acc : Nat → Bool) (h : Host V)
    (n name : String) (v : V) (hne : name ≠ n) (hn : NoOwn name h) (r : Host V × Option (Option V))
    (hr : setStep C O D acc h n v = .ok r) : NoOwn name r.1 := by
  unfold setStep at hr
  cases e : setE C O D acc h n v with
  | none => rw [e] at hr; simp only [pure, Except.pure] at hr; cases hr; exact hn
  | some x =>
    rw [e] at hr
    cases x with
    | error err => simp [bind, Except.bind] at hr
    | ok h' =>
      simp only [bind, Except.bind, pure, Except.pure] at hr; cases hr
      exact setE_noOwn C O D acc h n name v hne hn h' e

/-- The NOTE of sec-createcustomelementclass with ce.class.extend, over whole programs: when D
    defines `name` as an accessor on its prototype (and not as a field), and the element has no
    own property `name` at the start, then in every state that a program reaches the element still
    has no own property `name` (no operation of the host machine, and no write of another name,
    creates one, `hstep_ownSub`, `setStep_noOwn`), so every write `element[name] = v` of the
    program, also as the host operation `.setProp`, calls the accessor of D and never HostPropSet
    of C: the run reaches the state that the program without those writes reaches. The setter of
    D is user code; the model takes it to leave the host model unchanged. -/
theorem extend_override (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
    (acc : Nat → Bool) (name : String) (i : Nat) (hp : D.proto.lookup name = some i)
    (ha : acc i = true) (hfd : D.fields.lookup name = none) :
    ∀ (ops : List (EOp V)) (h : Host V), NoOwn name h →
      finalOf (erun C O exports html D acc h ops) =
        finalOf (erun C O exports html D acc h (dropSets name ops))
  | [], _, _ => rfl
  | o :: os, h, hn => by
    have hself : ∀ v, setStep C O D acc h name v = .ok (h, none) := by
      intro v; unfold NoOwn at hn; simp [setStep, setE, hn, hfd, hp, ha, pure, Except.pure]
    have ih := extend_override C O exports html D acc name i hp ha hfd os
    -- the step keeps NoOwn
    have keep : ∀ r, estep C O exports html D acc h o = .ok r → NoOwn name r.1 := by
      intro r hr
      cases o with
      | get n => simp only [estep, pure, Except.pure] at hr; cases hr; exact hn
      | set n v =>
        by_cases e : name = n
        · subst e; simp only [estep, hself, Except.ok.injEq] at hr; rw [← hr]; exact hn
        · exact setStep_noOwn C O D acc h n name v e hn r hr
      | op o =>
        cases o with
        | setProp n v =>
          by_cases e : name = n
          · subst e; simp only [estep, hself, Except.ok.injEq] at hr; rw [← hr]; exact hn
          · exact setStep_noOwn C O D acc h n name v e hn r hr
        | _ =>
          simp only [estep] at hr
          obtain ⟨h', h1, h2⟩ := except_bind_ok hr
          simp only [pure, Except.pure, Except.ok.injEq] at h2
          rw [← h2]
          exact hstep_ownSub C O h h' _ (by intro n v e; cases e) h1 name hn
    by_cases hd : wName o = some name
    · simp only [dropSets, hd, ↓reduceIte]
      rw [finalOf_cons]
      have : estep C O exports html D acc h o = .ok (h, none) := by
        cases o with
        | get n => simp [wName] at hd
        | set n v => simp only [wName, Option.some.injEq] at hd; subst hd; exact hself v
        | op o =>
          cases o with
          | setProp n v => simp only [wName, Option.some.injEq] at hd; subst hd; exact hself v
          | _ => simp [wName] at hd
      rw [this]
      exact ih h hn
    · simp only [dropSets, hd, ↓reduceIte]
      rw [finalOf_cons, finalOf_cons]
      cases hr : estep C O exports html D acc h o with
      | error e => rfl
      | ok r => exact ih r.1 (keep r hr)

/-- ce.class.extend ("members added by the returned class are available on every element") over
    whole programs: a prototype accessor of D that is not shadowed at the start is found by the
    lookup of `element[name]` in every state that a program reaches, whatever the program writes,
    including `element[name] = v` itself. -/
theorem extend_member_reach (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
    (acc : Nat → Bool) (name : String) (i : Nat) (hp : D.proto.lookup name = some i)
    (ha : acc i = true) (hfd : D.fields.lookup name = none) :
    ∀ (ops : List (EOp V)) (h : Host V) (r : Host V × List (Option (Option V))), NoOwn name h →
      erun C O exports html D acc h ops = .ok r →
      lookup C.defs exports html D r.1 name = some (.user i)
  | [], h, r, hn, hr => by
    simp only [erun, pure, Except.pure, Except.ok.injEq] at hr
    rw [← hr]; exact extend_member C.defs exports html D name i hp hfd h hn
  | o :: os, h, r, hn, hr => by
    simp only [erun] at hr
    obtain ⟨⟨h', x⟩, h1, h2⟩ := except_bind_ok hr
    obtain ⟨⟨hf, rs⟩, h3, h4⟩ := except_bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h4
    rw [← h4]
    apply extend_member_reach C O exports html D acc name i hp ha hfd os h' _ _ h3
    have hself : ∀ v, setStep C O D acc h name v = .ok (h, none) := by
      intro v; unfold NoOwn at hn; simp [setStep, setE, hn, hfd, hp, ha, pure, Except.pure]
    cases o with
    | get n => simp only [estep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1; rw [← h1.1]; exact hn
    | set n v =>
      by_cases e : name = n
      · subst e; simp only [estep, hself, Except.ok.injEq, Prod.mk.injEq] at h1; rw [← h1.1]; exact hn
      · exact setStep_noOwn C O D acc h n name v e hn _ h1
    | op o =>
      cases o with
      | setProp n v =>
        by_cases e : name = n
        · subst e; simp only [estep, hself, Except.ok.injEq, Prod.mk.injEq] at h1; rw [← h1.1]; exact hn
        · exact setStep_noOwn C O D acc h n name v e hn _ h1
      | _ =>
        simp only [estep] at h1
        obtain ⟨h5, h6, h7⟩ := except_bind_ok h1
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h7
        rw [← h7.1]
        exact hstep_ownSub C O h h5 _ (by intro n v e; cases e) h6 name hn

/-! ## Closed shadow roots over whole programs -/

/-- A node of the shadow tree of an element (sec-instantiatehostedslot,
    sec-annex-d-elements-ce-int): the `k`-th native `slot` element rendered by the template, or the
    `k`-th other node of the template. -/
inductive SNode where
  | slotEl (k : Nat)
  | inner (k : Nat)
deriving DecidableEq, Repr

/-- The native `slot` elements that the template renders in the current instance, by position
    (`xrender`). -/
def slotIdx (tpl : List SlotEl) (xs : XHost V) : List Nat :=
  ((List.range (xrender tpl xs).length).zip (xrender tpl xs)).filterMap fun p =>
    match p.2 with
    | .slot _ _ => some p.1
    | _ => none

/-- The nodes of the shadow tree that the document can observe with the DOM accessors
    ([DOM](https://dom.spec.whatwg.org/#dom-element-shadowroot),
    [DOM assignedSlot](https://dom.spec.whatwg.org/#dom-slotable-assignedslot),
    [DOM composedPath](https://dom.spec.whatwg.org/#dom-event-composedpath)), for the template
    nodes `inner` through which a composed event is dispatched from inside: `element.shadowRoot`
    and everything below it, the `assignedSlot` of each child assigned to a native slot, and the
    nodes of the shadow tree in the `composedPath()` of the event seen by a listener of the
    element or of an ancestor. Each of them is given only when the shadow root is open: a closed
    root returns null from `shadowRoot`, `assignedSlot` finds a slot only with the open flag, and
    `composedPath()` leaves out the nodes of a closed tree that does not contain the listener. -/
def outsideView (tpl : List SlotEl) (inner : List Nat) (xs : XHost V) : List SNode :=
  if (publicShadowRoot xs.shadow).isSome then
    (slotIdx tpl xs).map SNode.slotEl ++ inner.map SNode.inner ++
      ((slotIdx tpl xs).filter fun _ => !xs.kids.isEmpty).map SNode.slotEl ++ inner.map SNode.inner
  else []

theorem xrunT_shadow_const (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp),
      xrunT C O tpl css xs ops = .ok r → r.1.shadow = xs.shadow :=
  fun ops xs r h => xrunT_ind C O tpl css (fun x => x.shadow = xs.shadow)
    (fun x h' op hx _ => by simp [xpost, hx]) ops xs r rfl h

/-- ce.class.shadow-init with the DOM accessors, over whole programs: on an element whose
    configuration gives `shadow: { mode: 'closed' }`, after any program (connections,
    disconnections, re-creations, child node changes, listeners, attribute and property writes),
    the document observes no node of the shadow tree through `element.shadowRoot`, `assignedSlot`
    or `composedPath()`, although the instance renders the same native `slot` elements and the
    same child nodes are assigned to them as with `mode: 'open'`, where they are observable. -/
theorem closed_unobservable (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s : Bool)
    (ops : List (XOp V)) (inner : List Nat) (r : XHost V × List EvOp)
    (hr : xrunT C O tpl css (XHost.new (.init .closed) s) ops = .ok r) :
    outsideView tpl inner r.1 = [] ∧
    ∃ r' : XHost V × List EvOp, xrunT C O tpl css (XHost.new (.init .open) s) ops = .ok r' ∧
      xrender tpl r.1 = xrender tpl r'.1 ∧ r.1.kids = r'.1.kids ∧
      outsideView tpl inner r'.1 =
        (slotIdx tpl r'.1).map SNode.slotEl ++ inner.map SNode.inner ++
          ((slotIdx tpl r'.1).filter fun _ => !r'.1.kids.isEmpty).map SNode.slotEl ++
            inner.map SNode.inner := by
  have hs := xrunT_shadow_const C O tpl css ops _ r hr
  refine ⟨by simp [outsideView, hs, XHost.new, ctorShadowRoot, shadowInit, publicShadowRoot], ?_⟩
  obtain ⟨e, e2⟩ := x_closed C O tpl css s ops
  rw [hr] at e
  cases ho : xrunT C O tpl css (XHost.new (.init .open) s) ops with
  | error err => rw [ho] at e; cases e
  | ok r' =>
    rw [ho] at e
    simp only [Except.map, Except.ok.injEq] at e
    have hs' := xrunT_shadow_const C O tpl css ops _ r' ho
    refine ⟨r', rfl, ?_, ?_, ?_⟩
    · rw [e]; exact (e2 r' ho).1
    · rw [e]; rfl
    · simp [outsideView, hs', XHost.new, ctorShadowRoot, shadowInit, publicShadowRoot]

end SvelteElements.CE.CEInt
