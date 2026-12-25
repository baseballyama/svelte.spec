/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": the exports of a hosted instance as
  getter-only properties of the element (ce.class.exports), over programs: what the property of an
  export reads (`export_current`, `export_initial`, `export_prop`, `export_none`), and that a write
  does nothing (`export_getter_only`).
-/
import SvelteElements.Pkg19CustomElements05Reqs

namespace SvelteElements.Pkg19CustomElements05

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements04

variable {V : Type}

/-- The export `e` of `K` with this source; it is neither a prop of the definition (then the behavior
    is implementation-defined, sec-createcustomelementclass step 5.a) nor a declared prop (which the
    definition always has). -/
structure IsExport (K : EComp V) (e : String) (src : Export V) : Prop where
  src : getAttr e K.exports = some src
  undefd : defOf K.defs e = none
  undeclared : e ∉ K.declared

theorem getAttr_mem {W : Type} (n : String) (w : W) :
    ∀ l : List (String × W), getAttr n l = some w → (n, w) ∈ l
  | [], h => by cases h
  | (k, v) :: l, h => by
    unfold getAttr at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (getAttr_mem n w l h)

theorem IsExport.mem {K : EComp V} {e : String} {s : Export V} (h : IsExport K e s) :
    ∃ x ∈ K.exports, x.1 = e := ⟨_, getAttr_mem e s _ h.src, rfl⟩

theorem IsExport.own {K : EComp V} {O : Oracle V} {e : String} {s : Export V} (h : IsExport K e s)
    {z : ESt V} (hz : EInv K O z) : getAttr e z.x.h.own = none := by
  obtain ⟨x, hx, rfl⟩ := h.mem
  exact hz.ownE x hx h.undefd

/-- The property of an export reads the export of the instance. -/
theorem elemGet_export (K : EComp V) (O : Oracle V) (z : ESt V) (hz : EInv K O z) (e : String)
    (s : Export V) (he : IsExport K e s) :
    elemGet K O z e = match z.x.h.inst with
      | none => O.undefined
      | some i => exportVal K O z i e := by
  obtain ⟨t, ht⟩ := returned_export K e he.mem he.undeclared
  unfold elemGet
  rw [he.own hz, proto_export K e he.undefd he.mem]
  dsimp only [Option.bind_some]
  unfold getObj
  rw [ht]
  cases z.x.h.inst with
  | none => rfl
  | some i => rfl

/-! ## What the steps do to the exported variables -/

/-- A step does not assign the export `e`. -/
def Spares (e : String) : EStep V → Prop
  | .export e' _ => e' ≠ e
  | .obj e' _ => e' ≠ e
  | _ => True

/-- From `z` to `z'` the export `e` keeps its value while the instance is the same one, and a new
    instance has a new generation. -/
def Keeps (e : String) (z z' : ESt V) : Prop :=
  z.x.h.nextGen ≤ z'.x.h.nextGen ∧
    ∀ i', z'.x.h.inst = some i' →
      (∃ i, z.x.h.inst = some i ∧ i.gen = i'.gen ∧ getAttr e z'.exps = getAttr e z.exps) ∨
        z.x.h.nextGen ≤ i'.gen

theorem Keeps.refl (e : String) (z : ESt V) : Keeps e z z :=
  ⟨Nat.le_refl _, fun i h => .inl ⟨i, h, rfl, rfl⟩⟩

theorem keeps_access (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : EInv K O z)
    (e n : String) (v : V) (h : accessE K O z n v = .ok z') : Keeps e z z' := by
  unfold accessE at h
  split at h
  · rw [← ok_inj h]; exact .refl e z
  · rename_i i hi
    dsimp only at h
    obtain ⟨_, _, s3, _, s5, _, s7⟩ :=
      flushSyncE_spec K O E _ z' (writeRef_pre K O E z hz.toPre i hi n _) h
    have hw : (writeRef K.toPComp O z.x i n (accV K.toPComp O n v)).h.nextGen = z.x.h.nextGen ∧
        ∃ j, (writeRef K.toPComp O z.x i n (accV K.toPComp O n v)).h.inst = some j ∧ j.gen = i.gen := by
      unfold writeRef
      split
      · obtain ⟨j, e1, e2, _⟩ := writeB_cache K.toPComp O z.x i n (accV K.toPComp O n v)
        exact ⟨(writeB_spec K.toPComp O z.x i n _).2.2.2.2.2.1, j, e1, e2⟩
      · exact ⟨rfl, _, rfl, (assignProp_props _ O i n _).2.2⟩
    obtain ⟨w1, j, w2, w3⟩ := hw
    obtain ⟨i', t1, t2, _⟩ := s7 j w2
    refine ⟨by rw [s5]; exact Nat.le_of_eq w1.symm, fun k hk => .inl ⟨i, hi, ?_, by rw [s3]⟩⟩
    rw [t1] at hk; cases hk
    exact (t2.trans w3).symm

theorem keeps_assign (K : EComp V) (O : Oracle V) (z : ESt V) (e n : String) (v : V) :
    Keeps e z (assignE K O z n v) := by
  unfold assignE
  split
  · exact .refl e z
  · rename_i i hi
    split
    · rename_i hd
      obtain ⟨_, j, a1, a2, _⟩ := assignP_spec K.toPComp O z.x i hi n hd v
      refine ⟨Nat.le_of_eq ?_, fun k hk => .inl ⟨i, hi, ?_, rfl⟩⟩
      · show z.x.h.nextGen = (assignP K.toPComp O z.x n v).h.nextGen
        unfold assignP
        simp only [hi]
        split
        · exact (writeB_spec K.toPComp O z.x i n v).2.2.2.2.2.1.symm
        · unfold selfAssign; rw [hi]; dsimp only; split
          · rfl
          · rw [(schedule_frame _).2.2.2.2.2]
      · have hk : (assignP K.toPComp O z.x n v).h.inst = some k := hk
        rw [a1] at hk; cases hk; exact a2.symm
    · exact .refl e z

theorem keeps_record (K : EComp V) (O : Oracle V) (z : ESt V) (e n : String) (v : V) :
    Keeps e z (recordE K O z n v) := by
  unfold recordE
  split
  · exact .refl e z
  · rename_i i hi
    obtain ⟨j, e1, e2, _⟩ := writeB_cache K.toPComp O z.x i n v
    refine ⟨Nat.le_of_eq (writeB_spec K.toPComp O z.x i n v).2.2.2.2.2.1.symm, fun k hk => .inl ⟨i, hi, ?_, rfl⟩⟩
    have hk : (writeB K.toPComp O z.x i n v).h.inst = some k := hk
    rw [e1] at hk; cases hk; exact e2.symm

theorem keeps_export (z : ESt V) (e n : String) (v : V) (hn : n ≠ e) : Keeps e z (setExportE z n v) := by
  unfold setExportE
  split
  · exact ⟨Nat.le_refl _, fun i h => .inl ⟨i, h, rfl, getAttr_setAttr_ne _ (Ne.symm hn) _⟩⟩
  · exact .refl e z

theorem keeps_obj (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : EInv K O z)
    (e n : String) (v : V) (hn : n ≠ e) (h : setObj K O z n v = .ok z') : Keeps e z z' := by
  have hc : ∀ m, (getAttr n (returned K)).bind (·.set) = some (.export m) → m = n := by
    intro m hm
    unfold returned at hm
    have key : ∀ (ms : List Member) (o : Obj),
        (∀ x ∈ ms, ∀ m, x = .set n (.export m) → m = n) →
        ((getAttr n o).bind (·.set) = some (.export m) → m = n) →
        (getAttr n (ms.foldl defMember o)).bind (·.set) = some (.export m) → m = n := by
      intro ms
      induction ms with
      | nil => intro o _ h h'; exact h h'
      | cons x ms ih =>
        intro o hx ho
        refine ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) fun h' => ?_
        cases x with
        | get k c =>
          by_cases hk : k = n
          · subst hk
            simp only [defMember, getAttr_setAttr_same, Option.bind_some] at h'
            exact ho h'
          · rw [defMember_ne o n (.get k c) hk] at h'; exact ho h'
        | set k c =>
          by_cases hk : k = n
          · subst hk
            simp only [defMember, getAttr_setAttr_same, Option.bind_some, Option.some.injEq] at h'
            exact hx _ (List.mem_cons_self ..) m (by rw [h'])
          · rw [defMember_ne o n (.set k c) hk] at h'; exact ho h'
    refine key _ [] (fun x hx m he => ?_) (fun h => by cases h) hm
    subst he
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
      unfold exportMembers at hy
      split at hy <;> simp at hy
      · exact hy.2.trans hy.1.symm
      · exact hy.2.trans hy.1.symm
    · split at hx
      · obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
        simp [propMembers] at hy
      · simp at hx
  unfold setObj at h
  split at h
  · exact keeps_access K O E z z' hz e _ v h
  · rename_i m hm
    split at h
    · rw [← ok_inj h]; exact keeps_assign K O z e _ v
    · rw [← ok_inj h]
      exact keeps_export z e m v (by rw [hc m hm]; exact hn)
  · rw [← ok_inj h]; exact .refl e z

theorem keeps_frame (e : String) (z z' : ESt V) (h1 : z'.x.h.nextGen = z.x.h.nextGen)
    (h2 : z'.exps = z.exps)
    (h3 : ∀ j, z'.x.h.inst = some j → ∃ i, z.x.h.inst = some i ∧ j.gen = i.gen) : Keeps e z z' :=
  ⟨Nat.le_of_eq h1.symm, fun j hj => by
    obtain ⟨i, hi, hg⟩ := h3 j hj
    exact .inl ⟨i, hi, hg.symm, by rw [h2]⟩⟩

theorem keeps_step (K : EComp V) (O : Oracle V) (E : EqLaws O) (z z' : ESt V) (hz : EInv K O z)
    (e : String) (he : defOf K.defs e = none) (s : EStep V) (hs : Spares e s)
    (h : stepE K O z s = .ok z') : Keeps e z z' := by
  cases s with
  | attr n s =>
    obtain ⟨y, hy, h⟩ := except_bind_ok h
    rw [← ok_inj h]
    obtain ⟨_, f2, f3⟩ := changeAttr_frame K.toPComp O z.x y n s hy
    exact keeps_frame e _ _ f2 rfl fun j hj => (f3 j hj).imp fun _ h => ⟨h.1, h.2.1⟩
  | elem n v =>
    have h : elemSet K O z n v = .ok z' := h
    unfold elemSet at h
    dsimp only at h
    have hid : ∀ j, z.x.h.inst = some j → ∃ i, z.x.h.inst = some i ∧ j.gen = i.gen :=
      fun j hj => ⟨j, hj, rfl⟩
    split at h
    · rw [← ok_inj h]; exact keeps_frame e _ _ rfl rfl hid
    · rw [← ok_inj h]; exact keeps_frame e _ _ rfl rfl hid
    · rename_i p _ hp
      split at h
      · rename_i m hm
        -- the setter is that of a prop of the definition
        have hmd : (defOf K.defs m).isSome = true := by
          cases hdn : defOf K.defs n with
          | some d =>
            rw [proto_prop K n (by rw [hdn]; rfl)] at hp
            cases hp
            simp only [Option.some.injEq, Code.host.injEq] at hm
            rw [← hm, hdn]; rfl
          | none =>
            exfalso
            by_cases hx : ∃ x ∈ K.exports, x.1 = n
            · rw [proto_export K n hdn hx] at hp; cases hp; cases hm
            · rw [proto_none K n hdn fun x hx' hn => hx ⟨x, hx', hn⟩] at hp; cases hp
        have hme : m ≠ e := by rintro rfl; rw [he] at hmd; cases hmd
        unfold hostSet at h
        dsimp only at h
        split at h
        · rw [← ok_inj h]; exact keeps_frame e _ _ rfl rfl hid
        · split at h
          · exact keeps_obj K O E _ z' (Pre.data hz (setAttr m (coerce O (defOf K.defs m) v) z.x.h.data)) e m _
              hme h
          · rw [← ok_inj h]; exact keeps_record K O { z with x := { z.x with h := { z.x.h with
              data := setAttr m (coerce O (defOf K.defs m) v) z.x.h.data } } } e m _
      · rw [← ok_inj h]; exact .refl e z
  | obj n v => exact keeps_obj K O E z z' hz e n v hs h
  | assign n v => rw [← ok_inj h]; exact keeps_assign K O z e n v
  | «export» n v => rw [← ok_inj h]; exact keeps_export z e n v hs
  | record n v => rw [← ok_inj h]; exact keeps_record K O z e n v
  | read n =>
    rw [← ok_inj h]
    show Keeps e z (readE K O z n)
    unfold readE
    split
    · exact .refl e z
    · rename_i i hi
      refine keeps_frame e _ _ rfl rfl fun j hj => ⟨i, hi, ?_⟩
      cases hj; exact (evalProp_props _ O i n).2.2.1
  | connect =>
    rw [← ok_inj h]
    have hx : (connectP z.x).h.nextGen = z.x.h.nextGen ∧ (connectP z.x).h.inst = z.x.h.inst := by
      unfold connectP connect
      dsimp only
      split <;> exact ⟨rfl, rfl⟩
    exact keeps_frame e _ _ hx.1 rfl fun j hj => ⟨j, hx.2.symm.trans hj, rfl⟩
  | disconnect => rw [← ok_inj h]; exact keeps_frame e _ _ rfl rfl fun j hj => ⟨j, hj, rfl⟩
  | flush =>
    obtain ⟨_, _, s3, _, s5, s6, s7⟩ := flushSyncE_spec K O E z z' hz.toPre h
    refine keeps_frame e _ _ s5 s3 fun j hj => ?_
    cases hi : z.x.h.inst with
    | none => rw [s6 hi] at hj; cases hj
    | some i =>
      obtain ⟨i', t1, t2, _⟩ := s7 i hi
      rw [t1] at hj; cases hj; exact ⟨i, rfl, t2⟩
  | micro =>
    have h : microE K O z = .ok z' := h
    unfold microE at h
    split at h
    · rw [← ok_inj h]; exact .refl e z
    · rename_i t ts hq
      cases t with
      | flush =>
        obtain ⟨_, _, s3, _, s5, s6, s7⟩ := flushE_spec K O E _ z' (hz.toPre.queue ts) h
        refine keeps_frame e _ _ s5 s3 fun j hj => ?_
        cases hi : z.x.h.inst with
        | none => rw [s6 hi] at hj; cases hj
        | some i =>
          obtain ⟨i', t1, t2, _⟩ := s7 i hi
          rw [t1] at hj; cases hj; exact ⟨i, rfl, t2⟩
      | destroy =>
        rw [← ok_inj h]
        refine keeps_frame e _ _ ?_ rfl fun j hj => ?_
        · dsimp only [destroy]; split <;> rfl
        · dsimp only [destroy] at hj
          split at hj
          · cases hj
          · exact ⟨j, hj, rfl⟩
      | create =>
        obtain ⟨y, hy, h⟩ := except_bind_ok h
        split at h
        · rename_i hc
          obtain ⟨c1, c2⟩ := (Bool.and_eq_true _ _).mp hc
          obtain ⟨_, r, _, _, _, a4, a5, _⟩ :=
            create_full K.toPComp O { z.x with h := { z.x.h with queue := ts } } y (by simpa using c2)
              c1 hz.own hy
          rw [← ok_inj h]
          have hx : ∀ z0 : ESt V, (born K O z0 y).x = y := by
            intro z0; unfold born firstRuns; split
            · rfl
            · rename_i i hi; simp only [hi]
          refine ⟨by rw [hx, a5]; exact Nat.le_succ _, fun j hj => .inr ?_⟩
          rw [hx, a4] at hj; cases hj; exact Nat.le_refl _
        · rw [← ok_inj h]; exact keeps_frame e _ _ rfl rfl fun j hj => ⟨j, hj, rfl⟩

theorem keeps_run (K : EComp V) (O : Oracle V) (E : EqLaws O) (e : String)
    (he : defOf K.defs e = none) : ∀ (ss : List (EStep V)) (z z' : ESt V), EInv K O z →
      (∀ s ∈ ss, Spares e s) → runE K O z ss = .ok z' → Keeps e z z'
  | [], z, z', _, _, h => by rw [← ok_inj h]; exact .refl e z
  | s :: ss, z, z', hz, hs, h => by
    obtain ⟨y, h1, h2⟩ := except_bind_ok h
    have k1 := keeps_step K O E z y hz e he s (hs s (List.mem_cons_self ..)) h1
    have k2 := keeps_run K O E e he ss y z' (stepE_inv K O E z y s hz h1)
      (fun s h => hs s (List.mem_cons_of_mem _ h)) h2
    refine ⟨Nat.le_trans k1.1 k2.1, fun j hj => ?_⟩
    rcases k2.2 j hj with ⟨i, hi, hg, hx⟩ | hg
    · rcases k1.2 i hi with ⟨i0, h0, hg0, hx0⟩ | hg0
      · exact .inl ⟨i0, h0, hg0.trans hg, hx.trans hx0⟩
      · exact .inr (by omega)
    · exact .inr (Nat.le_trans k1.1 hg)

/-! ## ce.class.exports -/

/-- ce.class.exports, "while there is no hosted instance": before the creation and after the destruction
    of an instance, in every state that a program reaches, the property of an export is undefined,
    whatever value the export had in an earlier instance. -/
theorem export_none (O : Oracle V) (E : EqLaws O) (K : EComp V) (hc : K.custom = true)
    (ss : List (EStep V)) (z : ESt V) (hr : runE K O ESt.new ss = .ok z) (e : String) (s : Export V)
    (he : IsExport K e s) (hi : z.x.h.inst = none) : elemGet K O z e = O.undefined := by
  rw [elemGet_export K O z (reach_inv O E K z (.host hc hr)) e s he, hi]

/-- ce.class.exports, "the current value of that export", for a variable: after an assignment of the
    component to the exported variable `e`, and any steps that do not assign it, the property of the
    element reads the assigned value while the instance is the same one. -/
theorem export_current (O : Oracle V) (E : EqLaws O) (K : EComp V) (hc : K.custom = true)
    (ss ss' : List (EStep V)) (z z' : ESt V) (hr : runE K O ESt.new ss = .ok z) (i i' : Inst V)
    (hi : z.x.h.inst = some i) (e : String) (init : List (String × V) → V) (set : Bool)
    (he : IsExport K e (.var init set)) (v : V) (hs : ∀ s ∈ ss', Spares e s)
    (hr' : runE K O z (.export e v :: ss') = .ok z') (hi' : z'.x.h.inst = some i')
    (hg : i'.gen = i.gen) : elemGet K O z' e = v := by
  have hz := reach_inv O E K z (.host hc hr)
  have hz' := runE_inv K O E _ z z' hz hr'
  obtain ⟨y, h1, h2⟩ := except_bind_ok hr'
  have h1 := ok_inj h1
  have hy := setExportE_inv K O z hz e v
  rw [h1] at hy
  have hyx : y.x = z.x ∧ getAttr e y.exps = some v := by
    rw [← h1]; unfold setExportE; rw [hi]; exact ⟨rfl, getAttr_setAttr_same _ _ _⟩
  rw [elemGet_export K O z' hz' e _ he, hi']
  dsimp only
  unfold exportVal
  rw [he.src]
  dsimp only
  rcases (keeps_run K O E e he.undefd ss' y z' hy hs h2).2 i' hi' with ⟨_, _, _, hx⟩ | hx
  · rw [hx, hyx.2]; rfl
  · have := (hz.inst i hi).2
    rw [hyx.1] at hx
    omega

/-- ce.class.exports, "the current value of that export", for a variable that is not assigned: after any
    steps that do not assign it the property reads what it read before, while the instance is the same
    one; with `export_initial` this is the initial value until the first assignment. -/
theorem export_kept (O : Oracle V) (E : EqLaws O) (K : EComp V) (hc : K.custom = true)
    (ss ss' : List (EStep V)) (z z' : ESt V) (hr : runE K O ESt.new ss = .ok z) (i i' : Inst V)
    (hi : z.x.h.inst = some i) (e : String) (init : List (String × V) → V) (set : Bool)
    (he : IsExport K e (.var init set)) (hs : ∀ s ∈ ss', Spares e s) (hr' : runE K O z ss' = .ok z')
    (hi' : z'.x.h.inst = some i') (hg : i'.gen = i.gen) : elemGet K O z' e = elemGet K O z e := by
  have hz := reach_inv O E K z (.host hc hr)
  rw [elemGet_export K O z' (runE_inv K O E _ z z' hz hr') e _ he, elemGet_export K O z hz e _ he, hi, hi']
  dsimp only
  unfold exportVal
  rw [he.src]
  dsimp only
  rcases (keeps_run K O E e he.undefd ss' z z' hz hs hr').2 i' hi' with ⟨_, _, _, hx⟩ | hx
  · rw [hx]
  · have := (hz.inst i hi).2
    omega

/-- ce.class.exports, "the current value of that export", for an exported prop (`export { a as b }`):
    in every state with an instance the property of the element reads the current value of the prop. -/
theorem export_prop (O : Oracle V) (E : EqLaws O) (K : EComp V) (hc : K.custom = true)
    (ss : List (EStep V)) (z : ESt V) (hr : runE K O ESt.new ss = .ok z) (i : Inst V)
    (hi : z.x.h.inst = some i) (e n : String) (he : IsExport K e (.prop n)) :
    elemGet K O z e = valOf K O z.x.bound i n := by
  rw [elemGet_export K O z (reach_inv O E K z (.host hc hr)) e _ he, hi]
  dsimp only
  unfold exportVal
  rw [he.src]

theorem initExports_get (e : String) (init : List (String × V) → V) (set : Bool) (r : List (String × V)) :
    ∀ l : List (String × Export V), getAttr e l = some (.var init set) →
      getAttr e (l.filterMap fun x => match x.2 with
        | .var init _ => some (x.1, init r)
        | .prop _ => none) = some (init r)
  | [], h => by cases h
  | (k, x) :: l, h => by
    unfold getAttr at h
    split at h
    · rename_i hk; cases h; subst hk; simp [getAttr]
    · rename_i hk
      have ih := initExports_get e init set r l h
      cases x with
      | var init' _ => simp only [List.filterMap_cons, getAttr, hk, ↓reduceIte]; exact ih
      | prop _ => simp only [List.filterMap_cons]; exact ih

/-- ce.class.exports, for a new instance: when the microtask that creates the instance has run, the
    property of an exported variable that the element read as undefined reads its initial value, for the
    props of the new instance; also for an instance that follows a destroyed one. -/
theorem export_initial (O : Oracle V) (E : EqLaws O) (K : EComp V) (hc : K.custom = true)
    (ss : List (EStep V)) (z z' : ESt V) (hr : runE K O ESt.new ss = .ok z)
    (hi : z.x.h.inst = none) (hm : microE K O z = .ok z') (i' : Inst V)
    (hi' : z'.x.h.inst = some i') (e : String) (init : List (String × V) → V) (set : Bool)
    (he : IsExport K e (.var init set)) :
    elemGet K O z e = O.undefined ∧ elemGet K O z' e = init i'.props := by
  have hz := reach_inv O E K z (.host hc hr)
  refine ⟨export_none O E K hc ss z hr e _ he hi, ?_⟩
  rw [elemGet_export K O z' (microE_inv K O E z z' hz hm) e _ he, hi']
  dsimp only
  unfold exportVal
  rw [he.src]
  dsimp only
  suffices h : z'.exps = initExports K i'.props by
    rw [h]
    exact congrArg (Option.getD · O.undefined) (initExports_get e init set i'.props K.exports he.src)
  unfold microE at hm
  split at hm
  · rw [← ok_inj hm, hi] at hi'; cases hi'
  · rename_i t ts hq
    cases t with
    | flush =>
      rw [(flushE_spec K O E _ z' (hz.toPre.queue ts) hm).2.2.2.2.2.1 hi] at hi'; cases hi'
    | destroy =>
      rw [← ok_inj hm] at hi'
      dsimp only [destroy] at hi'
      split at hi'
      · cases hi'
      · rw [hi] at hi'; cases hi'
    | create =>
      obtain ⟨y, hy, hm⟩ := except_bind_ok hm
      split at hm
      · have hm := ok_inj hm
        have key : ∀ z0 : ESt V, (born K O z0 y).x = y ∧
            ∀ i, y.h.inst = some i → (born K O z0 y).exps = initExports K i.props := by
          intro z0; unfold born firstRuns; split
          · rename_i hn; exact ⟨rfl, fun i h => by rw [hn] at h; cases h⟩
          · rename_i i hi; simp only [hi]; exact ⟨trivial, fun j h => by cases h; rfl⟩
        rw [← hm] at hi' ⊢
        exact (key _).2 i' (by rw [← (key _).1]; exact hi')
      · rw [← ok_inj hm] at hi'
        have hi' : z.x.h.inst = some i' := hi'
        rw [hi] at hi'; cases hi'

/-- ce.class.exports, "a getter-only property": the prototype of the class has an accessor property for
    the export with a getter and without setter, and in every state that a program reaches, writing the
    property of the element changes nothing: neither the element, nor the instance, nor what the
    property reads (in strict mode code the write throws a TypeError). -/
theorem export_getter_only (O : Oracle V) (E : EqLaws O) (K : EComp V) (hc : K.custom = true)
    (ss : List (EStep V)) (z : ESt V) (hr : runE K O ESt.new ss = .ok z) (e : String) (s : Export V)
    (he : IsExport K e s) (v : V) :
    (∃ d, getAttr e (proto K) = some d ∧ d.get.isSome = true ∧ d.set = none) ∧
      elemSet K O z e v = .ok z := by
  refine ⟨⟨_, proto_export K e he.undefd he.mem, rfl, rfl⟩, ?_⟩
  unfold elemSet
  rw [he.own (reach_inv O E K z (.host hc hr)), proto_export K e he.undefd he.mem]
  rfl

end SvelteElements.Pkg19CustomElements05
