/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": properties and attributes over
  programs: what the property of an element reads (ce.prop.get), the values that the creation of an
  instance gives to its props (ce.prop.set-before), a prop that is not declared
  (ce.prop.set-undeclared), and a change of an observed attribute (ce.attr.change).
-/
import SvelteElements.Pkg19CustomElements04Reflect

namespace SvelteElements.Pkg19CustomElements04

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03

variable {V : Type}

/-! ## Reading a property -/

/-- ce.prop.get, over every program `ss` on a new element: the run has a log of the values it stores
    (`runL`: by a property assignment, an attribute, the initial attributes or reflection, with the
    value of each, unconverted for reflection), and reading the prop property `n` gives

    * for a declared prop with an instance, the current value of the prop in the instance, which is
      also what the DOM of the instance shows when no flush is pending;
    * otherwise the value last stored for `n`, or undefined. -/
theorem prop_get (P : PComp V) (O : Oracle V) (E : EqLaws O) (ss : List (LStep V)) (x : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) :
    ∃ log, runL P O (PHost.new, []) ss = .ok (x, log) ∧
      ∀ n, (defOf P.defs n).isSome = true →
        (∀ i, x.h.inst = some i → P.isDeclared n = true →
          getPropP P O x n = cur (instComp P x.bound) O i n ∧
          (Task.flush ∉ x.h.queue → getAttr n i.shown = some (getPropP P O x n))) ∧
        (x.h.inst = none ∨ P.isDeclared n = false →
          getPropP P O x n = (lastStored log n).getD O.undefined) ∧
        getPropP P O x n = required P O (x, log) n := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  obtain ⟨log, h1, h2⟩ := run_stored P O E ss PHost.new x [] (fun _ => rfl) (Inv.new P O) hrun
  refine ⟨log, h1, fun n hr => ?_⟩
  have key : ∀ i, x.h.inst = some i → P.isDeclared n = true →
      getPropP P O x n = cur (instComp P x.bound) O i n := fun i hi hd =>
    getPropP_inst P O x i hi n hr hd
  have key2 : x.h.inst = none ∨ P.isDeclared n = false →
      getPropP P O x n = (lastStored log n).getD O.undefined := by
    intro hn
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hr
    have hd' : defOf (instComp P x.bound).defs n = some d := hd
    rw [← h2 n]
    unfold getPropP getProp
    simp only [hd']
    cases hi : x.h.inst with
    | none => rfl
    | some i =>
      have h3 : (instComp P x.bound).isDeclared n = false :=
        hn.resolve_left (by rw [hi]; simp)
      simp only [h3, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun i hi hd => ⟨key i hi hd, fun hq => ?_⟩, key2, ?_⟩
  · rw [key i hi hd]
    exact (hx.clean i hi hq).shown n ((isDeclared_iff P.toComp n).mp hd)
  · unfold required
    dsimp only
    cases hi : x.h.inst with
    | none => exact key2 (.inl hi)
    | some i =>
      dsimp only
      cases hd : P.isDeclared n with
      | true => exact key i hi hd
      | false => exact key2 (.inr hd)

/-- ce.prop.get, "the current value": over every program, after the component assigns `v` to a
    declared prop, the property of the element reads the assigned value at once, before any flush (or
    a value that the prop held and that its equality does not distinguish from it); undefined
    assigned to a prop whose assignments write the props record reads as its fallback
    (sec-propvalue). -/
theorem assign_read (P : PComp V) (O : Oracle V) (E : EqLaws O) (ss : List (LStep V)) (x : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) (i : Inst V) (hi : x.h.inst = some i) (n : String)
    (hr : (defOf P.defs n).isSome = true) (hd : P.isDeclared n = true) (v : V) :
    (x.bound.contains n = false → getPropP P O (assignP P O x n v) n = localV P n v ∨
      O.sameValue (localV P n v) (getPropP P O (assignP P O x n v) n) = true) ∧
    (x.bound.contains n = true → O.isUndefined v = false →
      Agree O (getPropP P O (assignP P O x n v) n) v) := by
  have hs := run_sync P O E ss _ x hrun (sync_new P O)
  obtain ⟨b, j, a1, _, _, a4, a5⟩ := assignP_spec P O x i hi n hd v
  rw [getPropP_inst P O _ j a1 n hr hd, b]
  refine ⟨fun hb => (a5 hb).2, fun hb hv => ?_⟩
  have h1 := (sync_assign P O E.safe x n v hs j a1 n (by rw [b]; exact hb)).2
  rw [b, (a4 hb).1, instGet_some _ O _ n v (getAttr_setAttr_same _ _ _) hv] at h1
  exact h1

/-! ## The creation of an instance -/

/-- The value that a prop has when `v` is passed for it: `v`, or for undefined the fallback value of
    the prop, if it has one (sec-propvalue). -/
def given (P : PComp V) (O : Oracle V) (n : String) (v : V) : V :=
  if O.isUndefined v then (P.fallback n).getD v else v

theorem initRecord_fallback (P : PComp V) (O : Oracle V) (n : String) (f : V)
    (hf : P.fallback n = some f) :
    ∀ (b : List String) (r r' : List (String × V)), initRecord P O b r = .ok r' →
      getAttr n r = some f → getAttr n r' = some f
  | [], r, r', h, hr => by
    simp only [initRecord, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hr
  | m :: ms, r, r', h, hr => by
    unfold initRecord at h
    split at h
    · rename_i w g hw hg
      split at h
      · split at h
        · cases h
        · refine initRecord_fallback P O n f hf ms _ r' h ?_
          by_cases e : n = m
          · subst e; rw [getAttr_setAttr_same, ← hg, hf]
          · rw [getAttr_setAttr_ne _ e]; exact hr
      · exact initRecord_fallback P O n f hf ms r r' h hr
    · exact initRecord_fallback P O n f hf ms r r' h hr

/-- The entry of the props record of a new instance for a stored value that is undefined: the value,
    or the fallback value that a bound prop writes back (sec-initializeprop step 4). -/
theorem initRecord_undefined (P : PComp V) (O : Oracle V) (n : String) (v : V)
    (hv : O.isUndefined v = true) :
    ∀ (b : List String) (r r' : List (String × V)), initRecord P O b r = .ok r' →
      getAttr n r = some v →
      (n ∈ b ∧ P.runes = false ∧ ∃ f, P.fallback n = some f ∧ getAttr n r' = some f) ∨
        ((n ∉ b ∨ P.fallback n = none) ∧ getAttr n r' = some v)
  | [], r, r', h, hr => by
    simp only [initRecord, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact .inr ⟨.inl (by simp), hr⟩
  | m :: ms, r, r', h, hr => by
    unfold initRecord at h
    by_cases e : n = m
    · subst e
      rw [hr] at h
      cases hf : P.fallback n with
      | none =>
        rw [hf] at h
        rcases initRecord_undefined P O n v hv ms r r' h hr with ⟨_, _, f, h1, _⟩ | ⟨_, h2⟩
        · rw [hf] at h1; cases h1
        · exact .inr ⟨.inr rfl, h2⟩
      | some f =>
        rw [hf] at h
        simp only [hv, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i hrn
          exact .inl ⟨by simp, by simpa using hrn, f, rfl,
            initRecord_fallback P O n f hf ms _ r' h (getAttr_setAttr_same _ _ _)⟩
    · have hrec : ∃ r1, initRecord P O ms r1 = .ok r' ∧ getAttr n r1 = some v := by
        split at h
        · split at h
          · split at h
            · cases h
            · exact ⟨_, h, by rw [getAttr_setAttr_ne _ e]; exact hr⟩
          · exact ⟨_, h, hr⟩
        · exact ⟨_, h, hr⟩
      obtain ⟨r1, h1, h2⟩ := hrec
      rcases initRecord_undefined P O n v hv ms r1 r' h1 h2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨by simp [a], b⟩
      · exact .inr ⟨a.imp_left fun h => by simp [e, h], b⟩

/-- The prop `n` of the instance of `y` was created with the value `v`: a declared prop has the value
    `given P O n v`, which the DOM of the instance shows; the props record holds `v`, and the DOM
    shows it for a prop that is not declared, unless `v` is undefined, a bound prop having then
    written its fallback value back (sec-initializeprop step 4). -/
def CreatedWith (P : PComp V) (O : Oracle V) (y : PHost V) (n : String) (v : V) : Prop :=
  ∃ j, y.h.inst = some j ∧
    (P.isDeclared n = true → cur (instComp P y.bound) O j n = given P O n v ∧
      getAttr n j.shown = some (given P O n v)) ∧
    (P.isDeclared n = false → getAttr n j.props = some v ∧ getAttr n j.shown = some v) ∧
    (O.isUndefined v = false → getAttr n j.props = some v)

/-- The creation microtask gives every prop the value stored for it, whatever the attributes are then,
    and whatever is queued after it (sec-host-connected steps 8 to 12). -/
theorem create_given (P : PComp V) (O : Oracle V) (x y : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (ho : ∀ d ∈ P.defs, getAttr d.name x.h.own = none)
    (h : createP P O x = .ok y) (n : String) (v : V) (hs : getAttr n x.h.data = some v) :
    CreatedWith P O y n v := by
  obtain ⟨ds, r, a1, a2, a3, a4, _⟩ := create_full P O x y hi hc ho h
  have hds := initialDataL_keeps P O n v _ _ ds a1 hs
  have hbd : ∀ m, y.bound.contains m = true → P.isDeclared m = true := by
    intro m hm
    rw [a2, List.contains_iff_mem] at hm
    exact (isDeclared_iff P.toComp m).mpr (List.mem_filter.mp hm).1
  have hval : instGet (instComp P y.bound) O r n = given P O n v ∧
      (P.isDeclared n = false ∨ O.isUndefined v = false → getAttr n r = some v) := by
    unfold given
    cases hv : O.isUndefined v with
    | false =>
      have hr := (initRecord_spec P O n _ _ r a3).1 v hv hds
      exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact instGet_some _ O _ _ _ hr hv,
        fun _ => hr⟩
    | true =>
      simp only [↓reduceIte]
      rcases initRecord_undefined P O n v hv _ _ r a3 hds with ⟨h1, h2, f, h3, h4⟩ | ⟨h1, h2⟩
      · have hb : y.bound.contains n = true := List.contains_iff_mem.mpr h1
        refine ⟨?_, fun h => ?_⟩
        · unfold instGet
          rw [h4, h3]
          simp only [instComp, h2, hb, Bool.not_false, Bool.true_and, ↓reduceIte, Option.getD_none,
            Option.getD_some, ite_self]
        · rcases h with h | h
          · rw [hbd n hb] at h; cases h
          · cases h
      · refine ⟨?_, fun _ => h2⟩
        unfold instGet
        rw [h2]
        simp only [hv, ↓reduceIte]
        have : (instComp P y.bound).fallback n = P.fallback n := by
          simp only [instComp]
          split
          · rename_i hb
            rcases h1 with h1 | h1
            · exact absurd (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hb).2) h1
            · exact h1.symm
          · rfl
        rw [this]
  refine ⟨_, a4, fun hd => ⟨by rw [cur_mk']; exact hval.1, ?_⟩, fun hd => ⟨hval.2 (.inl hd), ?_⟩,
    fun hv => hval.2 (.inr hv)⟩
  · rw [(shown_mk' (instComp P y.bound) O _ r n).1 ((isDeclared_iff P.toComp n).mp hd), hval.1]
  · have hn : n ∉ (instComp P y.bound).declared := fun h => by
      rw [(isDeclared_iff P.toComp n).mpr h] at hd; cases hd
    rw [(shown_mk' (instComp P y.bound) O _ r n).2 hn]; exact hval.2 (.inl hd)

/-- ce.prop.set-before, over every program: a program `ss` leaves the element without an instance,
    and `v` is the value that its log says was stored last for `n`. When the creation microtask runs
    then, with any queue after it, the instance is created with `v` as the prop. -/
theorem create_last_stored (P : PComp V) (O : Oracle V) (E : EqLaws O) (ss : List (LStep V))
    (x y : PHost V) (log : Log V) (hrun : runQ P O PHost.new ss = .ok x)
    (hlog : runL P O (PHost.new, []) ss = .ok (x, log)) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (q : List Task) (h : createP P O (withQueue x q) = .ok y)
    (n : String) (v : V) (hs : lastStored log n = some v) : CreatedWith P O y n v := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  obtain ⟨log', h1, h2⟩ := run_stored P O E ss PHost.new x [] (fun _ => rfl) (Inv.new P O) hrun
  rw [hlog] at h1; cases h1
  exact create_given P O (withQueue x q) y hi hc hx.own h n v ((h2 n).trans hs)

/-- ce.prop.set-before: after any program `ss` that leaves the element without an instance (also
    between its connection and the microtask that creates the instance), setting the property of a
    prop of the definition stores the value `w` (ConvertHostValue without direction: `v` itself, or a
    Boolean for the type `"Boolean"`), which the property then reads. When the instance is created
    from a later state `x2` in which `w` is still the stored value, with whatever attributes, it is
    created with `w` as the prop. -/
theorem set_before (P : PComp V) (O : Oracle V) (E : EqLaws O) (ss : List (LStep V)) (x x1 : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) (hi : x.h.inst = none) (d : PropDef) (n : String) (v : V)
    (hd : defOf P.defs n = some d) (h : setPropP P O x n v = .ok x1) :
    x1.h.inst = none ∧ x1.h.queue = x.h.queue ∧ getPropP P O x1 n = coerce O (some d) v ∧
      getAttr n x1.h.data = some (coerce O (some d) v) ∧
      (d.type ≠ some .boolean → coerce O (some d) v = v) ∧
      ∀ x2 y, x2.h.inst = none → x2.h.connected = true → x2.h.own = x1.h.own →
        getAttr n x2.h.data = getAttr n x1.h.data → createP P O x2 = .ok y →
        CreatedWith P O y n (coerce O (some d) v) := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  obtain ⟨s1, s2, s3⟩ := (setProp_passes P O x x1 d n v hd h).2.1 hi
  have hx1 := inv_setProp P O E x x1 n v h hx
  have hqu : x1.h.queue = x.h.queue := by
    unfold setPropP at h
    simp only [hd, hi, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]
  refine ⟨s1, hqu, s3, s2, fun ht => coerce_other O d ht v, fun x2 y h1 h2 h3 h4 h5 => ?_⟩
  exact create_given P O x2 y h1 h2 (fun e he => by rw [h3]; exact hx1.own e he) h5 n _ (h4.trans s2)

/-! ## A prop that is not declared -/

/-- ce.prop.set-undeclared, over every program `ss` that leaves the element with an instance: setting
    the property of a prop that is in the definition but not declared gives the converted value `w`
    to the props record, and when the assignment returns the DOM of the instance is unchanged, a
    flush being pending when `w` changes the record; the next flush makes the DOM show `w` (or the
    value shown before, when SafeEquals does not distinguish it from `w`). -/
theorem set_undeclared (P : PComp V) (O : Oracle V) (E : EqLaws O) (ss : List (LStep V))
    (x x1 : PHost V) (hrun : runQ P O PHost.new ss = .ok x) (i : Inst V) (hi : x.h.inst = some i)
    (d : PropDef) (n : String) (v : V) (hd : defOf P.defs n = some d)
    (hdecl : P.isDeclared n = false) (h : setPropP P O x n v = .ok x1) :
    let w := coerce O (some d) v
    (∃ j, x1.h.inst = some j ∧ j.gen = i.gen ∧ j.shown = i.shown ∧ getAttr n j.props = some w) ∧
    x1.h.attrs = x.h.attrs ∧
    (O.safeEq ((getAttr n i.props).getD O.undefined) w = false → Task.flush ∈ x1.h.queue) ∧
    ∀ y, Flushes P O x1 y → ∃ k, y.h.inst = some k ∧ k.gen = i.gen ∧ getAttr n k.props = some w ∧
      Agree O ((getAttr n k.shown).getD O.undefined) w ∧
      (O.safeEq ((getAttr n i.props).getD O.undefined) w = false → getAttr n k.shown = some w) := by
  intro w
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  have hx1 := inv_setProp P O E x x1 n v h hx
  obtain ⟨_, j, a1, a2, a3, a4, a5⟩ := (setProp_passes P O x x1 d n v hd h).2.2.1 i hi hdecl
  have hpr : getAttr n j.props = some w := by rw [a4]; exact getAttr_setAttr_same _ _ _
  have hnd : n ∉ P.declared := fun h => by
    rw [(isDeclared_iff P.toComp n).mpr h] at hdecl; cases hdecl
  refine ⟨⟨j, a1, a2, a3, hpr⟩,
    attrs_before_flush P O x x1 (.setProp n v) h (.inl hdecl), fun hq => (a5 hq).1, fun y hf => ?_⟩
  obtain ⟨q, hf⟩ := hf
  obtain ⟨h1, _⟩ := flushP_ok hf
  obtain ⟨k, k1, k2, k3, _, k5, _, _⟩ :=
    flush_inst _ O E.same (withQueue x1 q).h y.h j a1 (hx1.inst j a1).1 h1
  have hsh : getAttr n k.shown = getAttr n (if j.restChanged then j.props else j.shown) := by
    rw [k5]; exact snapshot_undeclared _ O j n hnd
  refine ⟨k, k1, k3.trans a2, by rw [k2]; exact hpr, ?_, fun hq => ?_⟩
  · rw [hsh]
    cases hr : j.restChanged with
    | true => simp only [↓reduceIte, hpr, Option.getD_some]; exact .inl rfl
    | false =>
      have := (hx1.inst j a1).1.rest hr n hnd
      rw [hpr] at this
      exact this
  · rw [hsh, (a5 hq).2]; exact hpr

/-! ## A change of an observed attribute -/

/-- ce.attr.change, over every program `ss` that leaves the element with an instance: setting,
    changing (`some s`) or removing (none) the attribute of a prop stores the converted value `v` and
    gives it to the props record; the DOM of the instance is unchanged when the operation returns.
    Unless `v` is SafeEquals to the entry of the record (ce.attr.change-same), a flush is pending,
    and after the next flush the DOM shows `v`, which the property of the element reads. For a
    removal `v` is null, or false for the type `"Boolean"`, and not the fallback value of the
    prop. -/
theorem attr_change (P : PComp V) (O : Oracle V) (L : DefinedLaws O) (x x1 : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (d : PropDef) (name : String) (s : Option String)
    (hd : AttrOf P.low P.defs (lower name) d)
    (hs : s.isSome = true ∨ (getAttr (lower name) x.h.attrs).isSome = true)
    (h : changeAttr P O x name s = .ok x1) :
    ∃ v, toProp O (some d) s = .ok v ∧
      (s = none → v = if d.type = some .boolean then O.bool false else O.null) ∧
      (∃ j, x1.h.inst = some j ∧ j.gen = i.gen ∧ j.shown = i.shown ∧ getAttr d.name j.props = some v) ∧
      (O.safeEq ((getAttr d.name i.props).getD O.undefined) v = false →
        Task.flush ∈ x1.h.queue ∧
        ∀ y, Flushes P O x1 y → ∃ k, y.h.inst = some k ∧ k.gen = i.gen ∧
          getAttr d.name k.shown = some v ∧ getAttr d.name k.props = some v ∧
          (P.isDeclared d.name = true → getPropP P O y d.name = v)) := by
  have hv : ∃ v, toProp O (some d) s = .ok v := by
    obtain ⟨a1, a2⟩ := attrOf_spec hd
    have hg : (s.isNone && (getAttr (lower name) x.h.attrs).isNone) = false := by
      rcases hs with h | h
      · cases s <;> simp at h ⊢
      · cases h' : getAttr (lower name) x.h.attrs <;> simp [h'] at h ⊢
    have h2 := h
    unfold changeAttr at h2
    simp only [hg, a2, Bool.false_eq_true, ↓reduceIte] at h2
    unfold attrChanged at h2
    obtain ⟨v, hv, _⟩ := except_bind_ok h2
    rw [a1, hd.record] at hv
    exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hv
  have hdef := toProp_defined O L _ _ v hv
  obtain ⟨b, _, _, w1⟩ := attr_inst P O x x1 i hi name s d hd hs v hv h
  obtain ⟨z, r1, _, _, _, _, _, r7⟩ := attr_sets_prop P O x name s d hd hs v hv
  rw [h] at r1; cases r1
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := r7 i hi
  have hpr : getAttr d.name j.props = some v := by rw [j4]; exact getAttr_setAttr_same _ _ _
  refine ⟨v, hv, ?_, ⟨j, j1, j3, j2, hpr⟩, fun hc => ⟨(j5 hc).1, fun y hf => ?_⟩⟩
  · rintro rfl
    unfold toProp at hv
    simp only [Option.bind_some] at hv
    split at hv <;> rename_i ht <;> simp_all [pure, Except.pure]
  · obtain ⟨q, hf⟩ := hf
    obtain ⟨h1, h2⟩ := flushP_ok hf
    obtain ⟨_, ⟨k, z1, z2, z3, z4, z5⟩, _⟩ := flush_reflects _ O (withQueue x1 q).h _ j j1 h1
    have hcur : P.isDeclared d.name = true → cur (instComp P x1.bound) O j d.name = v := by
      intro hdecl
      unfold cur
      rw [(j5 hc).2.1 hdecl]
      exact instGet_some _ O _ _ v hpr hdef
    refine ⟨k, z1, z4.trans j3, ?_, by rw [z2]; exact hpr, fun hdecl => ?_⟩
    · rw [z3]
      cases hdecl : P.isDeclared d.name with
      | true => exact (snapD P O _ j _ hdecl).trans (congrArg some (hcur hdecl))
      | false => rw [snapU P O _ j _ hdecl, (j5 hc).2.2 hdecl]; exact hpr
    · rw [getPropP_inst P O y k z1 d.name (defOf_mem hd.mem) hdecl, h2, z5 d.name]
      exact hcur hdecl

/-- ce.attr.change, "a microtask": when nothing else is pending, the microtasks that follow the change
    of the attribute are its flush, after which the DOM of the instance shows the converted value. -/
theorem attr_change_settles (P : PComp V) (O : Oracle V) (L : DefinedLaws O) (x x1 y : PHost V)
    (i : Inst V) (hi : x.h.inst = some i) (hq : x.h.queue = []) (d : PropDef) (name : String)
    (s : Option String) (hd : AttrOf P.low P.defs (lower name) d)
    (hs : s.isSome = true ∨ (getAttr (lower name) x.h.attrs).isSome = true) (v : V)
    (hv : toProp O (some d) s = .ok v)
    (hc : O.safeEq ((getAttr d.name i.props).getD O.undefined) v = false)
    (h : changeAttr P O x name s = .ok x1) (hy : settleP P O x1 = .ok y) :
    Flushes P O x1 y ∧ ∃ k, y.h.inst = some k ∧ getAttr d.name k.shown = some v := by
  have hq1 : x1.h.queue = [.flush] := by
    obtain ⟨h1, h2⟩ := attrOf_spec hd
    have hg : (s.isNone && (getAttr (lower name) x.h.attrs).isNone) = false := by
      rcases hs with h | h
      · cases s <;> simp at h ⊢
      · cases h' : getAttr (lower name) x.h.attrs <;> simp [h'] at h ⊢
    have hv' : toProp O (defOf P.defs (propNameL P.low P.defs (lower name))) s = .ok v := by
      rw [h1, hd.record]; exact hv
    unfold changeAttr at h
    simp only [hg, h2, Bool.false_eq_true, ↓reduceIte] at h
    unfold attrChanged at h
    simp only [hv', bind, Except.bind, hi, pure, Except.pure, Except.ok.injEq] at h
    rw [h1] at h
    rw [← h]
    unfold writeB writeProp schedule
    dsimp only
    rw [hc]
    simp only [Bool.not_false, Bool.true_and, ↓reduceIte, hq, List.contains_nil, Bool.false_eq_true,
      List.nil_append]
    split <;> rfl
  have hf := (step_flushes P O x1 y).2.2 hq1 hy
  obtain ⟨w, w1, _, _, w4⟩ := attr_change P O L x x1 i hi d name s hd hs h
  rw [hv] at w1; cases w1
  obtain ⟨k, k1, _, k3, _⟩ := (w4 hc).2 y hf
  exact ⟨hf, k, k1, k3⟩

end SvelteElements.Pkg19CustomElements04
