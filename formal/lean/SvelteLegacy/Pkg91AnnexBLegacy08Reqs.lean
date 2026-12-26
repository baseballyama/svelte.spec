/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-08): the requirements of sec-legacy-props-declarations
  about props and exports, of sec-legacy-dollar-props and of sec-legacy-accessors, stated on the
  executions of `Pkg91AnnexBLegacy08` (`exec`), which the subcommand `legacy-prop-forms` runs.
-/
import SvelteLegacy.Pkg91AnnexBLegacy08Run

namespace SvelteLegacy.Pkg91AnnexBLegacy08

open SvelteCore

variable {P : Prog}

/-! ## Assignments to the bindings of the parent -/

theorem setVar_vars (st : St) (x : Nat) (v : Val) : (setVar P st x v).vars = upd st.vars x v := rfl

/-- The binding `x` after several assignments: the value that all assignments to it have. -/
theorem setVars_hit {α : Type} (g : α → Nat) (v : α → Val) {x : Nat} {w : Val} :
    ∀ (l : List α) (st : St), (∀ e ∈ l, g e = x → v e = w) → (st.vars x = w ∨ ∃ e ∈ l, g e = x) →
      (l.foldl (fun s e => setVar P s (g e) (v e)) st).vars x = w
  | [], st, _, h => by simpa using h
  | e :: l, st, hu, h => by
    rw [List.foldl_cons]
    refine setVars_hit g v l _ (fun e' he' => hu e' (List.mem_cons_of_mem _ he')) ?_
    by_cases hx : g e = x
    · left
      simp only [setVar_vars, upd, hx, ↓reduceIte]
      exact hu e List.mem_cons_self hx
    · rcases h with h | ⟨e', he', hg⟩
      · left; simp [setVar_vars, upd, Ne.symm hx, h]
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact absurd hg hx
        · exact .inr ⟨e', he', hg⟩

theorem setVars_miss {α : Type} (g : α → Nat) (v : α → Val) {x : Nat} (l : List α) (st : St)
    (h : ∀ e ∈ l, g e ≠ x) : (l.foldl (fun s e => setVar P s (g e) (v e)) st).vars x = st.vars x :=
  setVars_hit g v l st (fun e he hx => absurd hx (h e he)) (.inl rfl)

theorem setVars_inst {α : Type} (g : α → Nat) (v : α → Val) : ∀ (l : List α) (st : St),
    st.inst.isSome → (l.foldl (fun s e => setVar P s (g e) (v e)) st).inst.isSome
  | [], _, h => h
  | _ :: l, _, h => setVars_inst g v l _ (by simpa [setVar] using h)

/-! ## The value of a binding of the child -/

theorem nameVal_props {vars : Nat → Val} {i i' : Inst} (h : i'.props = i.props) (x : String) :
    nameVal P vars i' x = nameVal P vars i x := by simp only [nameVal, propVal, h]

theorem flushInst_readVal (vars : Nat → Val) (i : Inst) (rd : Read) :
    readVal P vars (flushInst P vars i).1 rd = readVal P vars (runWriter P vars i) rd :=
  (clear_readVal vars _ rd).trans ((visits_core vars (readers P) (runWriter P vars i, [])).readVal rd)

/-- A flush changes the value of no binding of the child. -/
theorem flushInst_nameVal (vars : Nat → Val) (i : Inst) (x : String) :
    nameVal P vars (flushInst P vars i).1 x = nameVal P vars i x :=
  (flushInst_readVal vars i (.name x)).trans (nameVal_props (runWriter_props vars i) x)

theorem nameVal_prop {l n : String} (h : P.propOf l = some n) (vars : Nat → Val) (i : Inst) :
    nameVal P vars i l = propVal P vars i l n := by simp [nameVal, h]

theorem propVal_passed {vars : Nat → Val} {i : Inst} {l n : String} (ho : (i.props l).over = none)
    (hp : P.passed vars n ≠ .undef) : propVal P vars i l n = P.passed vars n := by
  simp [propVal, ho, propGet, (isUndefined_false _).mpr hp]

/-- The value of a prop after the parent has changed: the new value of its property if that is new
    (its default value if the new value is undefined and it still has one), otherwise as before. -/
theorem deliver_propVal {l n : String} (h : P.propOf l = some n) (old new : Nat → Val) (i : Inst) :
    propVal P new (deliver P old new i) l n =
      if P.passed old n = P.passed new n then propVal P old i l n
      else (propGet O (i.props l).fb (P.passed new n)).1 := by
  by_cases hp : P.passed old n = P.passed new n
  · simp [propVal, deliver, h, hp]
  · simp [propVal, deliver, h, hp]

/-- **A prop is the property with its prop name** (legacy.props.declare, legacy.props.specifier): when the
    parent assigns a binding, the prop takes the new value of the property `n` of the props object if it is
    new and not undefined, whatever the component assigned before; and if the property `n` keeps its value,
    the prop keeps its value, whatever happens to the other properties. -/
theorem prop_follows (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props) (st : St) {i : Inst}
    (hi : st.inst = some i) (x : Nat) (v : Val) :
    ∃ i', (step P st (.write x v)).inst = some i' ∧
      (P.passed st.vars n ≠ P.passed (upd st.vars x v) n → P.passed (upd st.vars x v) n ≠ .undef →
        nameVal P (upd st.vars x v) i' l = P.passed (upd st.vars x v) n) ∧
      (P.passed st.vars n = P.passed (upd st.vars x v) n →
        nameVal P (upd st.vars x v) i' l = nameVal P st.vars i l) := by
  have ho := propOf_eq hw hd
  refine ⟨_, by simp only [step, setVar, hi, Option.map_some]; rfl, fun h1 h2 => ?_, fun h => ?_⟩
  · rw [nameVal_prop ho, deliver_propVal ho, ite_eq_right h1]
    simp [propGet, (isUndefined_false _).mpr h2]
  · rw [nameVal_prop ho, deliver_propVal ho, ite_eq_left h, nameVal_prop ho]

/-! ## The props over whole executions -/

/-- The props of a new instance have no local value. -/
theorem createProps_over : ∀ (ds : List PropDecl) (s : (Nat → Val) × (String → PropSt)),
    (∀ x, (s.2 x).over = none) → ∀ x, ((ds.foldl (createProp P) s).2 x).over = none
  | [], _, h => h
  | d :: ds, s, h => createProps_over ds _ fun x => by
      simp only [createProp]; split
      · rfl
      · exact h x

theorem deliver_over {old new : Nat → Val} {i : Inst} {l : String} (h : (i.props l).over = none) :
    ((deliver P old new i).props l).over = none := by
  simp only [deliver]
  split
  · split
    · exact h
    · rfl
  · exact h

theorem flushInst_over {vars : Nat → Val} {i : Inst} {l : String} (h : (i.props l).over = none) :
    ((flushInst P vars i).1.props l).over = none := by
  have h1 : (((readers P).foldl (visit P vars) (runWriter P vars i, [])).1.props l).over = none := by
    rw [(visits_core vars (readers P) (runWriter P vars i, [])).1, runWriter_props]
    exact h
  simp only [flushInst, clearFallbacks]
  split
  · split
    · exact h1
    · exact h1
  · exact h1

/-- No operation of the list assigns the prop with the local name `l` and the prop name `n`, unless the
    parent bound it. -/
def NotAssigned (P : Prog) (l n : String) (ops : List Op) : Prop :=
  P.setterOf n = none → ∀ op ∈ ops, (∀ v, op ≠ .assign l v) ∧ ∀ v, op ≠ .iset n v

theorem exportsObject_acc {n x m : String} (h : (exportsObject P).lookup n = some (.acc x m)) :
    n = m ∧ ⟨x, m⟩ ∈ P.props ∧ P.hasAccessors = true := by
  have hm := lookup_mem h
  simp only [exportsObject, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨e, _, he⟩ | hm
  · simp at he
  · split at hm
    · rename_i ha
      simp only [List.mem_map, Prod.mk.injEq, Field.acc.injEq] at hm
      obtain ⟨d, hd, rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, hd, ha⟩
    · cases hm

theorem assignProp_over (hw : P.WF) {l n x m : String} (hd : ⟨l, n⟩ ∈ P.props) (hx : ⟨x, m⟩ ∈ P.props)
    (hn : P.setterOf n = none → x ≠ l) {st : St}
    (h : ∀ i, st.inst = some i → (i.props l).over = none) (v : Val) :
    ∀ i, (assignProp P st x m v).inst = some i → (i.props l).over = none := by
  intro i' hi'
  simp only [assignProp] at hi'
  split at hi'
  · simp only [setVar, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact deliver_over (h i hi)
  · rename_i hs
    simp only [Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    by_cases hxl : l = x
    · subst hxl
      have : n = m := by
        have := nodup_map_inj hw.locals hd hx rfl
        exact congrArg PropDecl.prop this
      subst this
      exact absurd rfl (hn hs)
    · simp only [hxl, ↓reduceIte]
      exact h i hi

theorem flush_over {st : St} {l : String} (h : ∀ i, st.inst = some i → (i.props l).over = none) :
    ∀ i, (flush P st).inst = some i → (i.props l).over = none := by
  intro i' hi'
  rw [flush_inst, Option.map_eq_some_iff] at hi'
  obtain ⟨i, hi, rfl⟩ := hi'
  exact flushInst_over (h i hi)

theorem setVars_over {α : Type} (g : α → Nat) (v : α → Val) {l : String} : ∀ (as : List α) (st : St),
    (∀ i, st.inst = some i → (i.props l).over = none) →
    ∀ i, (as.foldl (fun s e => setVar P s (g e) (v e)) st).inst = some i → (i.props l).over = none
  | [], _, h => h
  | e :: as, st, h => setVars_over g v as _ fun i' hi' => by
      simp only [setVar, Option.map_eq_some_iff] at hi'
      obtain ⟨i, hi, rfl⟩ := hi'
      exact deliver_over (h i hi)

theorem create_over (st : St) (l : String) :
    ∀ i, (create P st).inst = some i → (i.props l).over = none := by
  refine setVars_over _ _ _ _ fun i hi => ?_
  simp only [Option.some.injEq] at hi
  subst hi
  rw [(visits_core _ (readers P) (runWriter P _ _, [])).1, runWriter_props]
  exact createProps_over _ _ (fun _ => rfl) l

theorem step_over (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props) {op : Op}
    (hn : NotAssigned P l n [op]) {st : St} (h : ∀ i, st.inst = some i → (i.props l).over = none) :
    ∀ i, (step P st op).inst = some i → (i.props l).over = none := by
  cases op with
  | write x v =>
    intro i' hi'
    simp only [step, setVar, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact deliver_over (h i hi)
  | assign x v =>
    simp only [step]
    split
    · rename_i m _ hm
      refine assignProp_over hw hd (propOf_mem hm) (fun hs hx => ?_) h v
      exact (hn hs _ List.mem_cons_self).1 v (by rw [hx])
    · exact h
  | vset r k u =>
    intro i' hi'
    simp only [step, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact h i hi
  | vdel r k =>
    intro i' hi'
    simp only [step, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    rw [viewDelete_props]
    exact h i hi
  | iget m => simp only [step]; split <;> exact h
  | ihas m => exact h
  | iset m v =>
    simp only [step]
    split
    · simp only [instSet]
      split
      · rename_i x m' hm
        obtain ⟨rfl, hx, _⟩ := exportsObject_acc hm
        refine flush_over (assignProp_over hw hd hx (fun hs hxl => ?_) h v)
        subst hxl
        have : n = m := congrArg PropDecl.prop (nodup_map_inj hw.locals hd hx rfl)
        subst this
        exact (hn hs _ List.mem_cons_self).2 v rfl
      · exact h
    · exact h
  | dom => simp only [step]; split <;> exact h
  | toggle =>
    simp only [step]
    refine flush_over ?_
    split
    · intro i hi; rw [destroy_inst] at hi; cases hi
    · exact create_over st l
  | flush => exact flush_over h

theorem exec_over (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props) (ops : List Op)
    (hn : NotAssigned P l n ops) : ∀ i, (exec P ops).inst = some i → (i.props l).over = none := by
  have : ∀ (ops : List Op) (st : St), NotAssigned P l n ops →
      (∀ i, st.inst = some i → (i.props l).over = none) →
      ∀ i, (steps P st ops).inst = some i → (i.props l).over = none := by
    intro ops
    induction ops with
    | nil => intro st _ h; exact h
    | cons op ops ih =>
      intro st hn h
      refine ih _ (fun hs o ho => hn hs o (List.mem_cons_of_mem _ ho)) (step_over hw hd ?_ h)
      intro hs o ho
      rw [List.mem_singleton] at ho
      exact hn hs o (ho ▸ List.mem_cons_self)
  exact this ops _ hn (flush_over (create_over _ l))

/-- **Declared props** (legacy.props.declare). In every state that a program reaches, a declared prop to
    which the parent passes a value other than undefined has this value, the current value of the property
    of the props object named by the prop name, as long as the component and the instance did not assign
    the prop, or in any case if the parent bound it. -/
theorem declared_prop (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props) (ops : List Op)
    (hn : NotAssigned P l n ops) {i : Inst} (hi : (exec P ops).inst = some i)
    (hp : P.passed (exec P ops).vars n ≠ .undef) :
    nameVal P (exec P ops).vars i l = P.passed (exec P ops).vars n := by
  rw [nameVal_prop (propOf_eq hw hd)]
  exact propVal_passed (exec_over hw hd ops hn i hi) hp

/-! ## The first value of a prop -/

/-- The state of a prop created from the props object with the bindings `vars`, if the parent did not bind
    any prop. -/
theorem createProps_value (hb : ∀ k, P.setterOf k = none) (vars : Nat → Val) :
    ∀ (ds : List PropDecl) (s : String → PropSt), (ds.map (·.localName)).Nodup →
      (ds.foldl (createProp P) (vars, s)).1 = vars ∧
      (∀ d ∈ ds, (ds.foldl (createProp P) (vars, s)).2 d.localName = (createProp P (vars, s) d).2 d.localName) ∧
      ∀ x, x ∉ ds.map (·.localName) → (ds.foldl (createProp P) (vars, s)).2 x = s x
  | [], _, _ => ⟨rfl, by simp, fun _ _ => rfl⟩
  | d :: ds, s, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have h1 : (createProp P (vars, s) d).1 = vars := by simp [createProp, hb]
    have ih := createProps_value hb vars ds (createProp P (vars, s) d).2 hn.2
    have he : createProp P (vars, s) d = (vars, (createProp P (vars, s) d).2) :=
      Prod.ext h1 rfl
    rw [List.foldl_cons, he]
    refine ⟨ih.1, fun d' hd' => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hd' with rfl | hd'
      · rw [ih.2.2 _ hn.1]
      · rw [ih.2.1 d' hd']
        simp [createProp]
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [ih.2.2 x hx.2]
      simp [createProp, hx.1]

/-- **The value of a prop when it is created** (legacy.props.declare, legacy.props.destructuring), bound by
    the parent or not, in any state `s` of the creation of the props: the value of the property named by the
    prop name, or the initializer of the declaration if that is undefined (which a bound prop also writes to
    the binding of the parent, so that both agree). -/
theorem created_value (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props)
    (s : (Nat → Val) × (String → PropSt)) {i : Inst} (hi : i.props = (createProp P s ⟨l, n⟩).2) :
    nameVal P (createProp P s ⟨l, n⟩).1 i l =
      if P.passed s.1 n = .undef then (fallbackOf P.comp.script l).getD .undef else P.passed s.1 n := by
  rw [nameVal_prop (propOf_eq hw hd)]
  simp only [propVal, hi, createProp, ↓reduceIte]
  by_cases hu : P.passed s.1 n = .undef
  · rw [ite_eq_left hu]
    cases hs : P.setterOf n with
    | none =>
      cases hf : fallbackOf P.comp.script l <;> cases P.comp.runes <;>
        simp [createLegacyProp, propGet, hu, isUndefined, O, valTypeOf]
    | some x =>
      cases hf : fallbackOf P.comp.script l with
      | none => cases P.comp.runes <;> simp [createLegacyProp, propGet, hu, isUndefined, O, valTypeOf]
      | some w =>
        have hp : P.passed (upd s.1 x w) n = w := by rw [passed_bound hw hs]; simp [upd]
        by_cases hw' : w = .undef
        · subst hw'
          cases P.comp.runes <;> simp [createLegacyProp, propGet, hu, isUndefined, O, valTypeOf, hp]
        · have hn := (isUndefined_false w).mpr hw'
          have hu' := (isUndefined_iff _).mpr hu
          cases P.comp.runes <;> simp [createLegacyProp, propGet, hu', hp, hn]
  · rw [ite_eq_right hu]
    have hn := (isUndefined_false _).mpr hu
    cases P.setterOf n <;> cases fallbackOf P.comp.script l <;> cases P.comp.runes <;>
      simp [createLegacyProp, propGet, hn]

/-- **The value of a prop after `mount`** (legacy.props.declare, legacy.props.destructuring,
    legacy.props.default), when the parent does not use `bind:`: the value of the property named by the
    prop name, or the initializer of the declaration if that is undefined. -/
theorem mount_value (hw : P.WF) (hb : ∀ k, P.setterOf k = none) {l n : String} (hd : ⟨l, n⟩ ∈ P.props) :
    ∃ i, (mount P).inst = some i ∧ (mount P).vars = P.env ∧
      nameVal P P.env i l =
        if P.passed P.env n = .undef then (fallbackOf P.comp.script l).getD .undef else P.passed P.env n := by
  have hc := createProps_value hb P.env P.props (fun _ => ⟨.undef, none⟩) hw.locals
  have hbinds : exportBinds P = [] := by
    simp only [exportBinds]
    split
    · rfl
    · simp [hb]
  have hcv : (create P (start P)).vars = P.env := by
    simp only [create, hbinds, List.foldl_nil, newInst]
    exact hc.1
  have hci : ∃ i, (create P (start P)).inst = some i ∧ i.props l = (createProp P (P.env, fun _ => ⟨.undef, none⟩) ⟨l, n⟩).2 l := by
    simp only [create, hbinds, List.foldl_nil]
    refine ⟨_, rfl, ?_⟩
    rw [(visits_core _ (readers P) (runWriter P _ _, [])).1, runWriter_props]
    exact hc.2.1 ⟨l, n⟩ hd
  obtain ⟨i, hi, hp⟩ := hci
  refine ⟨(flushInst P P.env i).1, ?_, ?_, ?_⟩
  · simp only [mount, flush_inst, hi, hcv, Option.map_some]
  · simp only [mount, flush_vars, hcv]
  · rw [flushInst_nameVal, nameVal_prop (propOf_eq hw hd)]
    simp only [propVal, hp, createProp, ↓reduceIte]
    by_cases hu : P.passed P.env n = .undef
    · rw [ite_eq_left hu]
      cases hf : fallbackOf P.comp.script l <;> cases P.comp.runes <;>
        simp [createLegacyProp, propGet, hu, isUndefined, O, valTypeOf]
    · rw [ite_eq_right hu]
      simp [propGet, (isUndefined_false _).mpr hu]

/-! ## Assignments to a prop -/

/-- An assignment to a prop that the parent did not bind: the prop has the value, and no binding of the
    parent changes. -/
theorem assignProp_unbound (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props) (hs : P.setterOf n = none)
    {st : St} {i : Inst} (hi : st.inst = some i) (v : Val) :
    ∃ i', (assignProp P st l n v).inst = some i' ∧ (assignProp P st l n v).vars = st.vars ∧
      nameVal P st.vars i' l = v := by
  simp only [assignProp, hs, hi, Option.map_some]
  exact ⟨_, rfl, trivial, by simp [nameVal, propOf_eq hw hd, propVal]⟩

/-- An assignment to a prop that the parent bound to `x`: the binding `x` of the parent, and no other, has
    the value, and so has the prop. -/
theorem assignProp_bound (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props) {x : Nat}
    (hs : P.setterOf n = some x) {st : St} {i : Inst} (hi : st.inst = some i)
    (ho : (i.props l).over = none) (v : Val) :
    ∃ i', (assignProp P st l n v).inst = some i' ∧ (assignProp P st l n v).vars = upd st.vars x v ∧
      (v ≠ .undef → nameVal P (upd st.vars x v) i' l = v) := by
  simp only [assignProp, hs, setVar, hi, Option.map_some]
  refine ⟨_, rfl, trivial, fun hv => ?_⟩
  have hp : P.passed (upd st.vars x v) n = v := by rw [passed_bound hw hs]; simp [upd]
  rw [nameVal_prop (propOf_eq hw hd), propVal_passed (deliver_over ho) (by rw [hp]; exact hv), hp]

/-- **Specifiers** (legacy.props.specifier). In a legacy component, `export { l as n }` for a binding `l`
    that a `let` or `var` declaration declares makes `l` the prop named `n` and no export. In every state
    reached, an assignment to `l` in the component then writes the prop: the parent's binding `x` for
    `bind:n={x}`, and otherwise the value of `l` in the component only. What `l` reads is stated by
    `declared_prop`, `prop_follows` and `mount_value`. -/
theorem specifier_prop (hw : P.WF) (hl : P.comp.runes = false) {sp : List (String × String)} {l n : String}
    (hs : Item.specs sp ∈ P.comp.script) (hm : (l, n) ∈ sp)
    (hv : DeclaredBy P.comp.script .let_ l ∨ DeclaredBy P.comp.script .var_ l) (ops : List Op) {i : Inst}
    (hi : (exec P ops).inst = some i) (v : Val) :
    ⟨l, n⟩ ∈ P.props ∧ (∀ m, (l, m) ∉ P.exports) ∧
      ∃ i', (step P (exec P ops) (.assign l v)).inst = some i' ∧
        match P.setterOf n with
        | none => (step P (exec P ops) (.assign l v)).vars = (exec P ops).vars ∧
            nameVal P (exec P ops).vars i' l = v
        | some x => (step P (exec P ops) (.assign l v)).vars = upd (exec P ops).vars x v ∧
            (v ≠ .undef → nameVal P (upd (exec P ops).vars x v) i' l = v) := by
  have hd : ⟨l, n⟩ ∈ P.props := (mem_props hl l n).mpr (.inr ⟨sp, hs, hm, hv⟩)
  refine ⟨hd, fun m he => export_not_letVar hw hl he hv, ?_⟩
  have hstep : step P (exec P ops) (.assign l v) = assignProp P (exec P ops) l n v := by
    simp [step, hi, propOf_eq hw hd]
  rw [hstep]
  cases hset : P.setterOf n with
  | none =>
    obtain ⟨i', h1, h2, h3⟩ := assignProp_unbound hw hd hset hi v
    exact ⟨i', h1, h2, h3⟩
  | some x =>
    have ho := exec_over hw hd ops (fun h => by rw [hset] at h; cases h) i hi
    obtain ⟨i', h1, h2, h3⟩ := assignProp_bound hw hd hset hi ho v
    exact ⟨i', h1, h2, h3⟩

/-- `export let` and `export var` declare the same props (legacy.props.specifier, second sentence): every
    identifier of the declaration is a prop named by itself. -/
theorem export_var_prop (hw : P.WF) (hl : P.comp.runes = false) {k : VarKind} (hk : k ≠ .const_)
    {ds : List (Pat × Option Val)} (hs : Item.vars k true ds ∈ P.comp.script) {d : Pat × Option Val}
    (hd : d ∈ ds) {x : String} (hx : x ∈ d.1.names) :
    ⟨x, x⟩ ∈ P.props ∧ P.propOf x = some x ∧ fallbackOf P.comp.script x = declInit d x := by
  have hm : ⟨x, x⟩ ∈ P.props := (mem_props hl x x).mpr (.inl ⟨rfl, k, ds, hk, hs, d, hd, hx⟩)
  exact ⟨hm, propOf_eq hw hm, fallbackOf_eq hw (mem_vars_bindings hs hd hx)⟩

/-- **Destructured props** (legacy.props.destructuring). In `export let pattern = v`, every identifier `x` of
    the pattern is a prop named `x`. If the parent does not pass a value for `x`, its value after `mount` is
    the value `w` that the pattern takes from `v` for `x` (`Reaches`), and otherwise the value passed. The
    parent does not use `bind:` here, because a binding could be written again before the end of `mount`;
    `created_value` gives the same value when the prop is created for every element. -/
theorem destructured_prop (hw : P.WF) (hl : P.comp.runes = false) {k : VarKind} (hk : k ≠ .const_)
    {ds : List (Pat × Option Val)} (hs : Item.vars k true ds ∈ P.comp.script) {p : Pat} {v : Val}
    (hd : (p, some v) ∈ ds) {x : String} (hx : x ∈ p.names) (hb : ∀ k, P.setterOf k = none) :
    ⟨x, x⟩ ∈ P.props ∧ ∃ w, Reaches p v x w ∧ ∃ i, (mount P).inst = some i ∧ (mount P).vars = P.env ∧
      nameVal P P.env i x = if P.passed P.env x = .undef then w else P.passed P.env x := by
  obtain ⟨h1, _, h3⟩ := export_var_prop hw hl hk hs hd hx
  have hok : (p.bind v).isSome := by
    have := hw.inits _ hs
    simp only [Item.ok, List.all_eq_true] at this
    simpa using this _ hd
  obtain ⟨i, hi, he, hn⟩ := mount_value hw hb h1
  refine ⟨h1, declValue p v x, declValue_reaches hx hok, i, hi, he, ?_⟩
  rw [hn, h3]
  rfl

/-! ## Props that the parent does not pass -/

/-- A key that no attribute, `bind:` directive or spread attribute of the element passes is undefined in
    the props object in every state of the parent. -/
theorem passed_absent {n : String} (hr : n ∉ reserved) (h1 : ∀ s, Attr.attr n s ∉ P.attrs)
    (h2 : ∀ x, Attr.bind n x ∉ P.attrs)
    (h3 : ∀ s, Attr.spread s ∈ P.attrs → ∀ vars, n ∉ (s.val vars).entries.map (·.1)) (vars : Nat → Val) :
    P.passed vars n = .undef := by
  have : n ∉ P.propKeys vars := by
    rw [mem_propKeys vars hr]
    rintro (⟨s, h⟩ | ⟨x, h⟩ | ⟨s, h, h'⟩)
    · exact h1 s h
    · exact h2 x h
    · exact h3 s h vars h'
  simp [Prog.passed, lookup_eq_none_iff.mpr this]

theorem createProp_fb {l n : String} (hw : P.WF) (hd : ⟨l, n⟩ ∈ P.props)
    (hp : ∀ vars, P.passed vars n = .undef) {d : PropDecl} (hm : d ∈ P.props)
    (s : (Nat → Val) × (String → PropSt)) :
    ((createProp P s d).2 l).fb =
      if d.localName = l then (fallbackOf P.comp.script l).getD .undef else (s.2 l).fb := by
  by_cases hl : d.localName = l
  · have : d = ⟨l, n⟩ := nodup_map_inj hw.locals hm hd hl
    subst this
    cases hf : fallbackOf P.comp.script l <;> cases hr : P.comp.runes <;>
      simp [createProp, createLegacyProp, hf, hr, hp, isUndefined, O, valTypeOf]
  · simp [createProp, hl, Ne.symm hl]

theorem createProps_fb {l n : String} (hw : P.WF) (hd : ⟨l, n⟩ ∈ P.props)
    (hp : ∀ vars, P.passed vars n = .undef) : ∀ (ds : List PropDecl) (s : (Nat → Val) × (String → PropSt)),
    (∀ d ∈ ds, d ∈ P.props) →
    (⟨l, n⟩ ∈ ds ∨ (s.2 l).fb = (fallbackOf P.comp.script l).getD .undef) →
    ((ds.foldl (createProp P) s).2 l).fb = (fallbackOf P.comp.script l).getD .undef
  | [], _, _, h => by simpa using h
  | d :: ds, s, hs, h => by
    refine createProps_fb hw hd hp ds _ (fun e he => hs e (List.mem_cons_of_mem _ he)) ?_
    rw [createProp_fb hw hd hp (hs d List.mem_cons_self)]
    by_cases hl : d.localName = l
    · exact .inr (by simp [hl])
    · rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl hl
        · exact .inl h
      · exact .inr (by simp [hl, h])

/-- The prop with the local name `l` still has its default value. -/
def HasDefault (P : Prog) (l : String) (st : St) : Prop :=
  ∀ i, st.inst = some i → (i.props l).fb = (fallbackOf P.comp.script l).getD .undef

theorem deliver_fb (old new : Nat → Val) (i : Inst) (l : String) :
    ((deliver P old new i).props l).fb = (i.props l).fb := by
  simp only [deliver]
  split
  · split <;> rfl
  · rfl

theorem setVar_default {l : String} {st : St} (h : HasDefault P l st) (x : Nat) (v : Val) :
    HasDefault P l (setVar P st x v) := by
  intro i' hi'
  simp only [setVar, Option.map_eq_some_iff] at hi'
  obtain ⟨i, hi, rfl⟩ := hi'
  rw [deliver_fb]
  exact h i hi

theorem setVars_default {α : Type} (g : α → Nat) (v : α → Val) {l : String} : ∀ (as : List α) (st : St),
    HasDefault P l st → HasDefault P l (as.foldl (fun s e => setVar P s (g e) (v e)) st)
  | [], _, h => h
  | _ :: as, _, h => setVars_default g v as _ (setVar_default h _ _)

theorem assignProp_default {l : String} {st : St} (h : HasDefault P l st) (x n : String) (v : Val) :
    HasDefault P l (assignProp P st x n v) := by
  simp only [assignProp]
  split
  · exact setVar_default h _ _
  · intro i' hi'
    simp only [Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    by_cases hx : l = x
    · simp only [hx, ↓reduceIte]; exact hx ▸ h i hi
    · simp only [hx, ↓reduceIte]; exact h i hi

theorem flush_default {l n : String} (ho : P.propOf l = some n) (hp : ∀ vars, P.passed vars n = .undef)
    {st : St} (h : HasDefault P l st) : HasDefault P l (flush P st) := by
  intro i' hi'
  rw [flush_inst, Option.map_eq_some_iff] at hi'
  obtain ⟨i, hi, rfl⟩ := hi'
  have hu : isUndefined O (P.passed st.vars n) = true := (isUndefined_iff _).mpr (hp _)
  simp only [flushInst, clearFallbacks, ho, hu, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [(visits_core st.vars (readers P) (runWriter P st.vars i, [])).1, runWriter_props]
  exact h i hi

theorem create_default (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props)
    (hp : ∀ vars, P.passed vars n = .undef) (st : St) : HasDefault P l (create P st) := by
  refine setVars_default _ _ _ _ fun i hi => ?_
  simp only [Option.some.injEq] at hi
  subst hi
  rw [(visits_core _ (readers P) (runWriter P _ _, [])).1, runWriter_props]
  exact createProps_fb hw hd hp _ _ (fun _ h => h) (.inl hd)

theorem step_default (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props)
    (hp : ∀ vars, P.passed vars n = .undef) {st : St} (h : HasDefault P l st) (op : Op) :
    HasDefault P l (step P st op) := by
  have ho := propOf_eq hw hd
  cases op with
  | write x v => exact setVar_default h x v
  | assign x v =>
    simp only [step]; split
    · exact assignProp_default h _ _ _
    · exact h
  | vset r k u =>
    intro i' hi'
    simp only [step, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact h i hi
  | vdel r k =>
    intro i' hi'
    simp only [step, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    rw [viewDelete_props]
    exact h i hi
  | iget m => simp only [step]; split <;> exact h
  | ihas m => exact h
  | iset m v =>
    simp only [step]; split
    · simp only [instSet]; split
      · exact flush_default ho hp (assignProp_default h _ _ _)
      · exact h
    · exact h
  | dom => simp only [step]; split <;> exact h
  | toggle =>
    simp only [step]
    refine flush_default ho hp ?_
    split
    · intro i hi; rw [destroy_inst] at hi; cases hi
    · exact create_default hw hd hp st
  | flush => exact flush_default ho hp h

/-- **A prop that the parent never passes** (legacy.props.destructuring, legacy.props.default), in a program
    with any other attributes and `bind:` directives: in every state reached, as long as the prop is not
    assigned, it has the value of the initializer of its declaration. `passed_absent` gives `hp` for a
    name that no attribute has. -/
theorem default_lasts (hw : P.WF) {l n : String} (hd : ⟨l, n⟩ ∈ P.props)
    (hp : ∀ vars, P.passed vars n = .undef) (ops : List Op) (hn : NotAssigned P l n ops) {i : Inst}
    (hi : (exec P ops).inst = some i) :
    nameVal P (exec P ops).vars i l = (fallbackOf P.comp.script l).getD .undef := by
  have hall : ∀ (ops : List Op) (st : St), HasDefault P l st → HasDefault P l (steps P st ops) := by
    intro ops
    induction ops with
    | nil => intro st h; exact h
    | cons op ops ih => intro st h; exact ih _ (step_default hw hd hp h op)
  have hf := hall ops _ (flush_default (propOf_eq hw hd) hp (create_default hw hd hp (start P))) i hi
  rw [nameVal_prop (propOf_eq hw hd)]
  simp only [propVal, exec_over hw hd ops hn i hi, propGet, (isUndefined_iff _).mpr (hp _), ↓reduceIte]
  exact hf

/-- The default value of a destructured prop in every state reached, whatever the parent binds
    (legacy.props.destructuring): `destructured_prop` states the value after `mount` for a parent without
    `bind:`, whether it passes the prop or not. -/
theorem destructured_default (hw : P.WF) (hl : P.comp.runes = false) {k : VarKind} (hk : k ≠ .const_)
    {ds : List (Pat × Option Val)} (hs : Item.vars k true ds ∈ P.comp.script) {p : Pat} {v : Val}
    (hd : (p, some v) ∈ ds) {x : String} (hx : x ∈ p.names) (hp : ∀ vars, P.passed vars x = .undef)
    (ops : List Op) (hn : NotAssigned P x x ops) {i : Inst} (hi : (exec P ops).inst = some i) :
    Reaches p v x (nameVal P (exec P ops).vars i x) := by
  obtain ⟨h1, _, h3⟩ := export_var_prop hw hl hk hs hd hx
  have hok : (p.bind v).isSome := by
    have := hw.inits _ hs
    simp only [Item.ok, List.all_eq_true] at this
    simpa using this _ hd
  rw [default_lasts hw h1 hp ops hn hi, h3]
  exact declValue_reaches hx hok

/-! ## Exports -/

/-- An export is found under its exported name in the instance exports object. -/
theorem lookup_export (hw : P.WF) {l n : String} (h : (l, n) ∈ P.exports) :
    (exportsObject P).lookup n = some (.exp l) := by
  refine lookup_unique (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)) fun f hf => ?_
  simp only [exportsObject, List.mem_append, List.mem_map] at hf
  rcases hf with ⟨e, he, hq⟩ | hf
  · simp only [Prod.mk.injEq] at hq
    have : e = (l, n) := nodup_map_inj (List.nodup_append.mp hw.names).2.1 he h hq.1
    rw [← hq.2, this]
  · split at hf
    · obtain ⟨d, hd, hq⟩ := List.mem_map.mp hf
      simp only [Prod.mk.injEq] at hq
      exact absurd hq.1 (names_disjoint hw hd h)
    · cases hf

/-- With accessors, a declared prop is found under its prop name. -/
theorem lookup_accessor (hw : P.WF) (ha : P.hasAccessors = true) {l n : String} (h : ⟨l, n⟩ ∈ P.props) :
    (exportsObject P).lookup n = some (.acc l n) := by
  refine lookup_unique (List.mem_append_right _ (by rw [ha]; exact List.mem_map.mpr ⟨_, h, rfl⟩)) fun f hf => ?_
  simp only [exportsObject, ha, ↓reduceIte, List.mem_append, List.mem_map, Prod.mk.injEq] at hf
  rcases hf with ⟨e, he, hq, _⟩ | ⟨d, hd, hq, rfl⟩
  · exact absurd hq.symm (names_disjoint hw h he)
  · have : d = ⟨l, n⟩ := nodup_map_inj (List.nodup_append.mp hw.names).1 hd h hq
    rw [this]

theorem mem_keys (n : String) : n ∈ (exportsObject P).map (·.1) ↔
    (∃ l, (l, n) ∈ P.exports) ∨ (P.hasAccessors = true ∧ ∃ l, ⟨l, n⟩ ∈ P.props) := by
  simp only [exportsObject, List.map_append, List.mem_append, List.map_map, List.mem_map,
    Function.comp_apply]
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨⟨l, m⟩, h, rfl⟩; exact ⟨l, h⟩
  · rintro ⟨l, h⟩; exact ⟨_, h, rfl⟩
  · by_cases ha : P.hasAccessors = true
    · simp only [ha, ↓reduceIte, List.mem_map, true_and]
      constructor
      · rintro ⟨_, ⟨⟨l, m⟩, h, rfl⟩, rfl⟩; exact ⟨l, h⟩
      · rintro ⟨l, h⟩; exact ⟨_, ⟨_, h, rfl⟩, rfl⟩
    · simp [ha]

/-- The value of an exported function or class declaration is the function or class. -/
theorem declared_function (hw : P.WF) {x : String} {e : Bool}
    (h : Item.func x e ∈ P.comp.script ∨ Item.cls x e ∈ P.comp.script) : declared P x = .fn x := by
  rcases h with h | h
  · simp [declared, fallbackOf_eq hw (b := ⟨x, .function, some (.fn x)⟩) (mem_bindings h (by simp [Item.bindings]))]
  · simp [declared, fallbackOf_eq hw (b := ⟨x, .class, some (.fn x)⟩) (mem_bindings h (by simp [Item.bindings]))]

/-- The value of an import is the imported one. -/
theorem declared_import (hw : P.WF) {x : String} {v : Val} (h : Item.imp x v ∈ P.comp.script) :
    declared P x = v := by
  simp [declared, fallbackOf_eq hw (b := ⟨x, .import, some v⟩) (mem_bindings h (by simp [Item.bindings]))]

/-- The value of an identifier of a `const` declaration is the one that the pattern takes from the
    initializer. -/
theorem declared_const (hw : P.WF) {e : Bool} {ds : List (Pat × Option Val)}
    (h : Item.vars .const_ e ds ∈ P.comp.script) {p : Pat} {v : Val} (hd : (p, some v) ∈ ds) {x : String}
    (hx : x ∈ p.names) : Reaches p v x (declared P x) := by
  have hok : (p.bind v).isSome := by
    have := hw.inits _ h
    simp only [Item.ok, List.all_eq_true] at this
    simpa using this _ hd
  have := fallbackOf_eq hw (mem_vars_bindings h hd hx)
  simp only at this
  simp only [declared, this, declInit, Option.map_some, Option.getD_some]
  exact declValue_reaches hx hok

/-- **Exports** (legacy.props.exports). Let `n` be an exported name of a legacy component, whose exports
    `mem_exports` lists: the exported `const`, function and class declarations and the specifiers of other
    bindings. Then `n` is no prop name; the instance has a property `n`; and in every state, whatever the
    attributes of the component element are, the component reads from the local binding, and the parent
    from `instance.n`, the value that the declaration of the binding gives it (`declared_function`,
    `declared_const`, `declared_import`), not the value that the parent passes under this name. -/
theorem export_property (hw : P.WF) (hl : P.comp.runes = false) {l n : String} (h : (l, n) ∈ P.exports) :
    (∀ d ∈ P.props, d.prop ≠ n) ∧ n ∈ (exportsObject P).map (·.1) ∧
      ∀ (ops : List Op) (i : Inst), (exec P ops).inst = some i →
        nameVal P (exec P ops).vars i l = declared P l ∧
        step P (exec P ops) (.iget n) = out (exec P ops) [declared P l] ∧
        step P (exec P ops) (.ihas n) = out (exec P ops) [.bool true] := by
  have hk : n ∈ (exportsObject P).map (·.1) := (mem_keys n).mpr (.inl ⟨l, h⟩)
  refine ⟨fun d hd => names_disjoint hw hd h, hk, fun ops i hi => ?_⟩
  have hv : nameVal P (exec P ops).vars i l = declared P l := by simp [nameVal, propOf_export hw hl h]
  refine ⟨hv, ?_, ?_⟩
  · simp only [step, hi, instGet, lookup_export hw h, hv]
  · have hc : ((exportsObject P).map (·.1)).contains n = true := by simpa using hk
    simp only [step, hi, hc, Option.isSome_some, Bool.and_self]

/-- **Props are not properties of the instance** (legacy.props.exports, last sentence): without accessors,
    the instance has no property for a declared prop. -/
theorem prop_no_property (hw : P.WF) (ha : P.hasAccessors = false) {d : PropDecl} (hd : d ∈ P.props) :
    d.prop ∉ (exportsObject P).map (·.1) := by
  rw [mem_keys]
  rintro (⟨l, h⟩ | ⟨h, _⟩)
  · exact names_disjoint hw hd h rfl
  · rw [ha] at h; cases h

/-- **A specifier of a class** (legacy.props.specifier-class). For a class declaration `c` and
    `export { c as n }`, the class is an export and no prop, and in every state reached the component reads
    the class from `c`, and the parent from `instance.n`, whatever the parent passes. (Svelte 5.59.2 treats
    the class as a prop.) -/
theorem specifier_class (hw : P.WF) (hl : P.comp.runes = false) {c n : String} {e : Bool}
    {sp : List (String × String)} (hc : Item.cls c e ∈ P.comp.script) (hs : Item.specs sp ∈ P.comp.script)
    (hm : (c, n) ∈ sp) :
    (c, n) ∈ P.exports ∧ (∀ d ∈ P.props, d.localName ≠ c ∧ d.prop ≠ n) ∧
      ∀ (ops : List Op) (i : Inst), (exec P ops).inst = some i →
        nameVal P (exec P ops).vars i c = .fn c ∧
        step P (exec P ops) (.iget n) = out (exec P ops) [.fn c] := by
  have hx : (c, n) ∈ P.exports := (mem_exports hl c n).mpr (.inr (.inr (.inr ⟨sp, hs, hm,
    not_letVar hw (b := ⟨c, .class, some (.fn c)⟩) (mem_bindings hc (by simp [Item.bindings])) (by simp) (by simp)⟩)))
  obtain ⟨h1, _, h3⟩ := export_property hw hl hx
  refine ⟨hx, fun d hd => ⟨fun he => ?_, h1 d hd⟩, fun ops i hi => ?_⟩
  · have := propOf_eq hw (l := d.localName) (n := d.prop) hd
    rw [he, propOf_export hw hl hx] at this
    cases this
  · obtain ⟨h4, h5, _⟩ := h3 ops i hi
    rw [declared_function hw (.inr hc)] at h4 h5
    exact ⟨h4, h5⟩

/-! ## Bindings to exports -/

theorem mem_exportBinds (hl : P.comp.runes = false) (l : String) (x : Nat) :
    (l, x) ∈ exportBinds P ↔ ∃ n, (l, n) ∈ P.exports ∧ P.setterOf n = some x := by
  simp only [exportBinds, hl, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, Option.map_eq_some_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨l', n⟩, h, y, hy, rfl, rfl⟩; exact ⟨n, h, hy⟩
  · rintro ⟨n, h, hs⟩; exact ⟨(l, n), h, x, hs, rfl, rfl⟩

/-- The creation of the child writes the export to the binding of the parent. -/
theorem create_bind (hw : P.WF) (hl : P.comp.runes = false) {l n : String} (h : (l, n) ∈ P.exports) {x : Nat}
    (hs : P.setterOf n = some x) (hu : ∀ m, P.setterOf m = some x → m = n) (st : St) :
    (create P st).vars x = declared P l := by
  refine setVars_hit (·.2) (fun e => nameVal P (newInst P st.vars).1 (newInst P st.vars).2 e.1) _ _
    (fun e he hx => ?_) (.inr ⟨(l, x), (mem_exportBinds hl l x).mpr ⟨n, h, hs⟩, rfl⟩)
  obtain ⟨l', y⟩ := e
  simp only at hx
  subst hx
  obtain ⟨m, hm, hms⟩ := (mem_exportBinds hl l' y).mp he
  have hmn := hu m hms
  subst hmn
  have : (l', m) = (l, m) := nodup_map_inj (List.nodup_append.mp hw.names).2.1 hm h rfl
  cases this
  simp [nameVal, propOf_export hw hl h]

/-- **`bind:` on an export** (legacy.props.exports-bind). For `bind:n={x}`, where `n` is an export of the
    legacy child and `x` is bound under no other name, the binding `x` of the parent has the value of the
    export after `mount`, and again whenever the child is created again, and the template of the parent
    shows it. -/
theorem bind_export (hw : P.WF) (hl : P.comp.runes = false) {l n : String} (h : (l, n) ∈ P.exports) {x : Nat}
    (hs : P.setterOf n = some x) (hu : ∀ m, P.setterOf m = some x → m = n) :
    (mount P).vars x = declared P l ∧ (x ∈ P.watch → (mount P).plast x = some (declared P l)) ∧
      ∀ ops, (exec P ops).inst = none →
        (step P (exec P ops) .toggle).vars x = declared P l ∧
        (x ∈ P.watch → (step P (exec P ops) .toggle).plast x = some (declared P l)) := by
  have hc := create_bind hw hl h hs hu
  refine ⟨by rw [mount, flush_vars, hc], fun hx => by rw [mount, flush_parent _ hx, hc], fun ops hi => ?_⟩
  have ht : step P (exec P ops) .toggle = flush P (create P (exec P ops)) := by simp [step, hi]
  rw [ht]
  exact ⟨by rw [flush_vars, hc], fun hx => by rw [flush_parent _ hx, hc]⟩

/-- **The destruction of the child** (legacy.props.exports-bind.destroy). In every state reached with an
    instance, its destruction assigns null to every binding `x` of the parent that receives an export
    (`bind:n={x}`), which the template of the parent then shows, and changes no other binding. -/
theorem bind_export_destroy (hl : P.comp.runes = false) (ops : List Op) {i : Inst}
    (hi : (exec P ops).inst = some i) (x : Nat) :
    (step P (exec P ops) .toggle).inst = none ∧
    ((∃ l n, (l, n) ∈ P.exports ∧ P.setterOf n = some x) →
      (step P (exec P ops) .toggle).vars x = .null ∧
      (x ∈ P.watch → (step P (exec P ops) .toggle).plast x = some .null)) ∧
    ((¬∃ l n, (l, n) ∈ P.exports ∧ P.setterOf n = some x) →
      (step P (exec P ops) .toggle).vars x = (exec P ops).vars x) := by
  have ht : step P (exec P ops) .toggle = flush P (destroy P (exec P ops)) := by simp [step, hi]
  rw [ht]
  refine ⟨by rw [flush_inst, destroy_inst]; rfl, ?_, fun hn => ?_⟩
  · rintro ⟨l, n, h, hs⟩
    have hv : (destroy P (exec P ops)).vars x = .null :=
      setVars_hit (fun e : String × Nat => e.2) (fun _ => .null) _ _ (fun _ _ _ => rfl)
        (.inr ⟨(l, x), (mem_exportBinds hl l x).mpr ⟨n, h, hs⟩, rfl⟩)
    exact ⟨by rw [flush_vars, hv], fun hx => by rw [flush_parent _ hx, hv]⟩
  · rw [flush_vars]
    refine setVars_miss (fun e : String × Nat => e.2) (fun _ => .null) _ _ fun e he hx => hn ?_
    obtain ⟨l, y⟩ := e
    simp only at hx
    subst hx
    obtain ⟨n, h, hs⟩ := (mem_exportBinds hl l y).mp he
    exact ⟨l, n, h, hs⟩

/-! ## Accessors -/

/-- **Which components have accessors** (legacy.accessors.option, legacy.accessors.runes; the attribute wins
    over the option, legacy.accessors.svelte-options): with `compatibility.componentApi: 4`, whatever the
    attribute, the option and the mode are. -/
theorem hasAccessors_iff : P.hasAccessors = true ↔ P.comp.custom = true ∨ P.comp.api4 = true ∨
    (P.comp.runes = false ∧ (P.comp.attr = some true ∨ (P.comp.attr = none ∧ P.comp.option = true))) := by
  simp only [Prog.hasAccessors]
  cases P.comp.custom <;> cases P.comp.api4 <;> cases P.comp.runes <;> cases P.comp.attr with
    | none => simp
    | some b => simp

/-- What reader `e` of the child shows is what its expressions are worth now. -/
def Shows (P : Prog) (st : St) (i : Inst) (e : Reader × Nat) : Prop :=
  shown i e = e.1.reads.map (readVal P st.vars i)

theorem Current.shows {st : St} {i : Inst} {e : Reader × Nat} (h : Current P st.vars i e) : Shows P st i e := by
  obtain ⟨f, hf, hc⟩ := h
  simp only [Shows, shown, hf]
  exact List.map_congr_left hc

/-- After a flush of a state that satisfies the invariant, every reader of the child shows the current
    values. -/
theorem flush_shows {st : St} (h : StInv P st) {i : Inst} (hi : (flush P st).inst = some i) :
    ∀ e ∈ readers P, Shows P (flush P st) i e := by
  intro e he
  rw [flush_inst, Option.map_eq_some_iff] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  refine Current.shows ?_
  rw [flush_vars]
  exact flushInst_current (h j hj) e he

/-- **Accessors** (legacy.accessors.option). If the component has accessors, the instance has, for every
    declared prop `l` with the prop name `n`, a property `n`. In every state reached, reading it gives the
    current value of the prop. After `instance.n = v`, the prop has the value `v` (for a bound prop: the
    binding of the parent has it, and the prop too unless `v` is undefined), reading `instance.n` gives it,
    and every template expression and reactive statement of the child already shows the current values,
    before any other flush. -/
theorem accessor (hw : P.WF) (ha : P.hasAccessors = true) {l n : String} (hd : ⟨l, n⟩ ∈ P.props) :
    n ∈ (exportsObject P).map (·.1) ∧
    ∀ (ops : List Op) (i : Inst), (exec P ops).inst = some i →
      step P (exec P ops) (.iget n) = out (exec P ops) [nameVal P (exec P ops).vars i l] ∧
      ∀ v, ∃ i', (step P (exec P ops) (.iset n v)).inst = some i' ∧
        (P.setterOf n = none ∨ v ≠ .undef →
          nameVal P (step P (exec P ops) (.iset n v)).vars i' l = v ∧
          instGet P (step P (exec P ops) (.iset n v)).vars i' n = v) ∧
        (∀ x, P.setterOf n = some x → (step P (exec P ops) (.iset n v)).vars = upd (exec P ops).vars x v) ∧
        (P.setterOf n = none → (step P (exec P ops) (.iset n v)).vars = (exec P ops).vars) ∧
        ∀ e ∈ readers P, Shows P (step P (exec P ops) (.iset n v)) i' e := by
  have hlk := lookup_accessor hw ha hd
  have hpo := propOf_eq hw hd
  have hget : ∀ vars i, instGet P vars i n = nameVal P vars i l := fun vars i => by
    simp only [instGet, hlk, nameVal, hpo]
  refine ⟨(mem_keys n).mpr (.inr ⟨ha, l, hd⟩), fun ops i hi => ⟨by simp only [step, hi, hget], fun v => ?_⟩⟩
  have hstep : step P (exec P ops) (.iset n v) = flush P (assignProp P (exec P ops) l n v) := by
    simp only [step, hi, Option.isSome_some, ↓reduceIte, instSet, hlk]
  rw [hstep]
  have hinv := assignProp_inv (exec_inv (P := P) ops) l n v
  have key : ∃ j, (assignProp P (exec P ops) l n v).inst = some j ∧
      (P.setterOf n = none ∨ v ≠ .undef → nameVal P (assignProp P (exec P ops) l n v).vars j l = v) ∧
      (∀ x, P.setterOf n = some x → (assignProp P (exec P ops) l n v).vars = upd (exec P ops).vars x v) ∧
      (P.setterOf n = none → (assignProp P (exec P ops) l n v).vars = (exec P ops).vars) := by
    cases hset : P.setterOf n with
    | none =>
      obtain ⟨j, h1, h2, h3⟩ := assignProp_unbound hw hd hset hi v
      exact ⟨j, h1, fun _ => by rw [h2, h3], fun x hx => (by cases hx), fun _ => h2⟩
    | some y =>
      have ho := exec_over hw hd ops (fun h => by rw [hset] at h; cases h) i hi
      obtain ⟨j, h1, h2, h3⟩ := assignProp_bound hw hd hset hi ho v
      refine ⟨j, h1, fun h => ?_, fun x hx => by cases hx; exact h2, fun hx => by cases hx⟩
      rcases h with h | h
      · cases h
      · rw [h2, h3 h]
  obtain ⟨j, h1, h2, h3, h4⟩ := key
  have hf : (flush P (assignProp P (exec P ops) l n v)).inst =
      some (flushInst P (assignProp P (exec P ops) l n v).vars j).1 := by
    rw [flush_inst, h1]; rfl
  refine ⟨_, hf, fun h => ?_, fun x hx => by rw [flush_vars]; exact h3 x hx,
    fun hx => by rw [flush_vars]; exact h4 hx, flush_shows hinv hf⟩
  rw [hget, flush_vars, flushInst_nameVal, h2 h]
  exact ⟨rfl, rfl⟩

/-- The setter of an accessor performs Flush for the parent too (legacy.accessors.option): when it returns,
    the template of the parent shows the current value of each binding that it reads, for a bound prop the
    assigned one (`accessor`). -/
theorem accessor_parent (hw : P.WF) (ha : P.hasAccessors = true) {l n : String} (hd : ⟨l, n⟩ ∈ P.props)
    (ops : List Op) {i : Inst} (hi : (exec P ops).inst = some i) (v : Val) {x : Nat} (hx : x ∈ P.watch) :
    (step P (exec P ops) (.iset n v)).plast x = some ((step P (exec P ops) (.iset n v)).vars x) := by
  have hstep : step P (exec P ops) (.iset n v) = flush P (assignProp P (exec P ops) l n v) := by
    simp only [step, hi, Option.isSome_some, ↓reduceIte, instSet, lookup_accessor hw ha hd]
  rw [hstep, flush_parent _ hx, flush_vars]

/-- Without accessors, an assignment to the instance under a prop name changes nothing. -/
theorem no_accessor_set (ha : P.hasAccessors = false) (n : String) (v : Val) (st : St) :
    step P st (.iset n v) = st := by
  simp only [step]
  split
  · simp only [instSet]
    split
    · rename_i h
      have := (exportsObject_acc h).2.2
      rw [ha] at this; cases this
    · rfl
  · rfl

/-- The component with other values of the `accessors` option and attribute. -/
def withOptions (P : Prog) (o : Bool) (a : Option Bool) : Prog :=
  { P with comp := { P.comp with option := o, attr := a } }

/-- **Runes mode adds no accessors** (legacy.accessors.runes). In runes mode, for a component that is no custom
    element and is not compiled with `compatibility.componentApi: 4`, whatever the option and the attribute are: the properties of the instance are exactly the
    exported names; a declared prop that no specifier exports is not a property, and assigning it on the
    instance changes nothing; and the whole execution is the one without the option and the attribute. -/
theorem runes_no_accessors (hr : P.comp.runes = true) (hc : P.comp.custom = false) (h4 : P.comp.api4 = false) :
    (∀ n, n ∈ (exportsObject P).map (·.1) ↔ ∃ l, (l, n) ∈ P.exports) ∧
    (∀ (st : St) n v, step P st (.iset n v) = st) ∧
    ∀ (o : Bool) (a : Option Bool) (ops : List Op), exec (withOptions P o a) ops = exec P ops := by
  have hno : P.hasAccessors = false := by simp [Prog.hasAccessors, hr, hc, h4]
  refine ⟨fun n => by simp [mem_keys, hno], fun st n v => no_accessor_set hno n v st, fun o a ops => ?_⟩
  have hno' : (withOptions P o a).hasAccessors = false := by
    simp [Prog.hasAccessors, withOptions, hr, hc, h4]
  have hobj : exportsObject (withOptions P o a) = exportsObject P := by
    simp only [exportsObject, hno, hno']
    rfl
  have hstep : ∀ (st : St) (op : Op), step (withOptions P o a) st op = step P st op := by
    intro st op
    cases op with
    | iget n =>
      have : ∀ vars i, instGet (withOptions P o a) vars i n = instGet P vars i n := fun vars i => by
        simp only [instGet, hobj]; rfl
      simp only [step, this]
    | ihas n => simp only [step, hobj]
    | iset n v => rw [no_accessor_set hno, no_accessor_set hno']
    | _ => rfl
  have hm : mount (withOptions P o a) = mount P := rfl
  simp only [exec, steps, hm]
  congr 1
  funext st op
  exact hstep st op

end SvelteLegacy.Pkg91AnnexBLegacy08
