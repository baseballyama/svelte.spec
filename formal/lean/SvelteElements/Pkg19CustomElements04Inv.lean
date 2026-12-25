/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": what holds of a custom element host
  after every program (`runQ`) on a new element: the DOM of the instance shows the values of its
  props when no flush is pending (`run_inv`), and [[Data]] holds, for every name, the value that the
  log of the run says was stored last (`run_stored`).
-/
import SvelteElements.Pkg19CustomElements04Inst

namespace SvelteElements.Pkg19CustomElements04

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03

variable {V : Type}

/-- What the theorems on programs use of the equalities of ECMA-262 and sec-safeequals: SafeEquals
    is transitive and does not mix undefined with another value (`SafeLaws`), and the equality of
    the derived of a prop is transitive. -/
structure EqLaws (O : Oracle V) : Prop where
  safe : SafeLaws O
  same : SameTrans O

/-! ## Lemmas -/

theorem reflects_declared {P : PComp V} {d : PropDef} (h : P.reflects d = true) :
    P.isDeclared d.name = true := by
  unfold Comp.reflects at h; exact ((Bool.and_eq_true _ _).mp h).2

theorem reflectsName_of {P : PComp V} {d : PropDef} (hd : d ∈ P.defs) (h : P.reflects d = true) :
    P.reflectsName d.name = true := by
  unfold Comp.reflectsName; exact List.any_eq_true.mpr ⟨d, hd, by simp [h]⟩

theorem reflectsName_declared {C : CE.Comp V} {n : String} (h : C.reflectsName n = true) :
    n ∈ C.declared := by
  unfold Comp.reflectsName at h
  obtain ⟨d, _, h1⟩ := List.any_eq_true.mp h
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
  unfold Comp.reflects at h3
  rw [← beq_iff_eq.mp h2]
  exact (isDeclared_iff C _).mp ((Bool.and_eq_true _ _).mp h3).2

/-- A read of a derived leaves an instance for which nothing is pending so (sec-evaluatederived). -/
theorem clean_eval (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n : String) (h : Clean C O i) :
    Clean C O (evalProp C O i n) := by
  by_cases hn : n ∈ C.declared
  · rw [clean_evalProp C O i n hn h]; exact h
  · obtain ⟨_, p2, _, p4⟩ := evalProp_props C O i n
    refine ⟨fun m hm => ?_, ?_, p4.trans h.rest, fun m hm => ?_⟩
    · rw [(evalProp_cache_ne C O i n m (fun e => hn (e ▸ hm))).2]; exact h.fresh m hm
    · have hr : C.reflectsName n = false := by
        rw [Bool.eq_false_iff]; exact fun h => hn (reflectsName_declared h)
      unfold evalProp
      split
      · simp [h.changed, hr]
      · exact h.changed
    · rw [p2, cur_evalProp]; exact h.shown m hm

theorem clean_evalAll (C : CE.Comp V) (O : Oracle V) :
    ∀ (ns : List String) (i : Inst V), (∀ n ∈ ns, n ∈ C.declared) → Clean C O i →
      evalAll C O i ns = i
  | [], _, _, _ => rfl
  | n :: ns, i, hn, h => by
    unfold evalAll
    rw [clean_evalProp C O i n (hn n (by simp)) h]
    exact clean_evalAll C O ns i (fun m hm => hn m (by simp [hm])) h

theorem reflect_frame (C : CE.Comp V) (O : Oracle V) (h h' : Host V) (hr : reflect C O h = .ok h') :
    h'.own = h.own := by
  unfold reflect at hr
  split at hr
  · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]
  · obtain ⟨⟨as, ds⟩, _, h2⟩ := except_bind_ok hr
    simp only [pure, Except.pure, Except.ok.injEq] at h2; rw [← h2]

theorem flush_frame (C : CE.Comp V) (O : Oracle V) (h h' : Host V) (hf : CE.flush C O h = .ok h') :
    h'.own = h.own ∧ h'.nextGen = h.nextGen ∧ h'.connected = h.connected ∧ h'.queue = h.queue ∧
      (h.inst = none → h' = h) := by
  unfold CE.flush at hf
  split at hf
  · simp only [pure, Except.pure, Except.ok.injEq] at hf; rw [← hf]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rename_i i hi
    dsimp only at hf
    have hn : h.inst = none → h' = h := fun e => by rw [hi] at e; cases e
    split at hf
    · obtain ⟨r1, r2, r3, _⟩ := reflect_inst _ O _ _ hf
      have r4 := reflect_frame _ O _ _ hf
      exact ⟨r4, r3, r2, r1, hn⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at hf
      refine ⟨?_, ?_, ?_, ?_, hn⟩ <;> rw [← hf]

theorem flushP_ok {P : PComp V} {O : Oracle V} {x y : PHost V} (h : flushP P O x = .ok y) :
    CE.flush (instComp P x.bound) O x.h = .ok y.h ∧ y.bound = x.bound := by
  unfold flushP at h
  obtain ⟨h', hf, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h; exact ⟨hf, rfl⟩

/-- `flushSync()` is the flush without the queued microtask flush (batch.microtask). -/
theorem flushSyncP_ok {P : PComp V} {O : Oracle V} {x y : PHost V} (h : flushSyncP P O x = .ok y) :
    flushP P O { x with h := { x.h with queue := x.h.queue.filter (· != .flush) } } = .ok y := by
  unfold flushSyncP flushSync at h
  unfold flushP
  exact h

/-! ## The invariant of programs -/

/-- What holds of a host after every program: its instance satisfies `InstOk` and has a generation
    that no later instance gets, nothing is pending for the instance when no microtask flush is
    queued, and no own property of the element has the name of a prop. -/
structure Inv (P : PComp V) (O : Oracle V) (x : PHost V) : Prop where
  inst : ∀ i, x.h.inst = some i → InstOk (instComp P x.bound) O i ∧ i.gen < x.h.nextGen
  clean : ∀ i, x.h.inst = some i → Task.flush ∉ x.h.queue → Clean (instComp P x.bound) O i
  own : ∀ d ∈ P.defs, getAttr d.name x.h.own = none

theorem Inv.new (P : PComp V) (O : Oracle V) : Inv P O PHost.new :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ => rfl⟩

/-- An operation that changes neither the instance nor what is pending for it. -/
theorem Inv.congr {P : PComp V} {O : Oracle V} {x y : PHost V} (h : Inv P O x)
    (hi : y.h.inst = x.h.inst) (hb : y.bound = x.bound) (hg : y.h.nextGen = x.h.nextGen)
    (ho : y.h.own = x.h.own) (hq : Task.flush ∉ y.h.queue → Task.flush ∉ x.h.queue) : Inv P O y := by
  refine ⟨fun i e => ?_, fun i e q => ?_, fun d hd => by rw [ho]; exact h.own d hd⟩
  · rw [hi] at e; rw [hb, hg]; exact h.inst i e
  · rw [hi] at e; rw [hb]; exact h.clean i e (hq q)

theorem inv_flush (P : PComp V) (O : Oracle V) (E : EqLaws O) (x y : PHost V)
    (hi : ∀ i, x.h.inst = some i → InstOk (instComp P x.bound) O i ∧ i.gen < x.h.nextGen)
    (ho : ∀ d ∈ P.defs, getAttr d.name x.h.own = none) (h : flushP P O x = .ok y) :
    Inv P O y ∧ ∀ i, y.h.inst = some i → Clean (instComp P y.bound) O i := by
  obtain ⟨hf, hb⟩ := flushP_ok h
  obtain ⟨f1, f2, _, _, f5⟩ := flush_frame _ O _ _ hf
  have key : ∀ j, y.h.inst = some j → InstOk (instComp P y.bound) O j ∧ j.gen < y.h.nextGen ∧
      Clean (instComp P y.bound) O j := by
    intro j hj
    cases hx : x.h.inst with
    | none => rw [f5 hx, hx] at hj; cases hj
    | some i =>
      obtain ⟨o1, o2⟩ := hi i hx
      obtain ⟨i', a1, _, a3, _, _, a6, a7⟩ := flush_inst _ O E.same _ _ i hx o1 hf
      rw [hj] at a1; cases a1
      rw [hb]
      exact ⟨a7, by rw [a3, f2]; exact o2, a6⟩
  exact ⟨⟨fun j hj => ⟨(key j hj).1, (key j hj).2.1⟩, fun j hj _ => (key j hj).2.2,
    fun d hd => by rw [f1]; exact ho d hd⟩, fun j hj => (key j hj).2.2⟩

theorem inv_writeB (P : PComp V) (O : Oracle V) (E : EqLaws O) (x : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (n : String) (v : V) (h : Inv P O x) : Inv P O (writeB P O x i n v) := by
  obtain ⟨b, _, _, b3, _, b5, i', w1, _, _, w4, _, w6, w7⟩ := writeB_spec P O x i n v
  obtain ⟨o1, o2⟩ := h.inst i hi
  refine ⟨fun j hj => ?_, fun j hj hq => ?_, fun d hd => by rw [b3]; exact h.own d hd⟩
  · have hj' := hj
    rw [w1] at hj'; cases hj'
    rw [b, b5, w4]
    exact ⟨ok_writeB P O E.safe x i n v o1 _ hj, o2⟩
  · rw [b]
    cases hs : O.safeEq ((getAttr n i.props).getD O.undefined) v with
    | false => exact absurd (w6 hs).1 hq
    | true =>
      rw [(w7 hs).1] at hq
      exact (clean_writeB P O x i n v o1 (h.clean i hi hq) hs j hj).1

/-- What the creation microtask does to a connected element without instance and without own
    properties named like props (sec-host-connected steps 8 to 15). -/
theorem create_full (P : PComp V) (O : Oracle V) (x y : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (ho : ∀ d ∈ P.defs, getAttr d.name x.h.own = none)
    (h : createP P O x = .ok y) :
    ∃ ds r, initialDataL P O x.h.attrs x.h.data = .ok ds ∧ y.bound = boundAt P ds ∧
      initRecord P O y.bound ds = .ok r ∧
      y.h.inst = some (Inst.mk' (instComp P y.bound) O x.h.nextGen r) ∧
      y.h.nextGen = x.h.nextGen + 1 ∧ y.h.connected = true ∧ y.h.own = x.h.own ∧
      Task.flush ∈ y.h.queue ∧
      reflectL (instComp P y.bound) O
        (cur (instComp P y.bound) O (Inst.mk' (instComp P y.bound) O x.h.nextGen r))
        P.defs x.h.attrs ds = .ok (y.h.attrs, y.h.data) := by
  have hcond : (x.h.connected && x.h.inst.isNone) = true := by simp [hc, hi]
  unfold createP at h
  simp only [hcond, ↓reduceIte] at h
  obtain ⟨ds, hds, h⟩ := except_bind_ok h
  rw [adopt_noop O P.defs { x.h with data := ds } ho] at h
  obtain ⟨r, hr, h⟩ := except_bind_ok h
  obtain ⟨h2, hrf, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨_, q2, q3, _, _⟩ := reflect_inst _ O _ h2 hrf
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := schedule_frame h2
  have hinst := reflect_inst_eq _ O _ h2 _ rfl hrf
  have hcl := (clean_new (instComp P (boundAt P ds)) O x.h.nextGen r).2
  rw [clean_evalAll _ O _ _ (fun n hn => ?_) hcl] at hinst
  · have hown := reflect_frame _ O _ h2 hrf
    refine ⟨ds, r, hds, rfl, hr, ?_, s6.trans q3, (s5.trans q2).trans hc, s3.trans hown,
      flush_mem_schedule _, ?_⟩
    · rw [s4, hinst]; rfl
    · unfold reflect at hrf
      simp only at hrf
      obtain ⟨⟨as, dd⟩, h3, h4⟩ := except_bind_ok hrf
      simp only [pure, Except.pure, Except.ok.injEq] at h4
      show reflectL _ O _ P.defs x.h.attrs ds = .ok ((schedule h2).attrs, (schedule h2).data)
      rw [s1, s2, ← h4]
      exact h3
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
    exact reflectsName_declared (C := P.toComp)
      (reflectsName_of (List.mem_filter.mp hd).1 (List.mem_filter.mp hd).2)

theorem create_noop (P : PComp V) (O : Oracle V) (x y : PHost V)
    (hc : (x.h.connected && x.h.inst.isNone) = false) (h : createP P O x = .ok y) : y = x := by
  unfold createP at h
  simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

theorem inv_create (P : PComp V) (O : Oracle V) (x y : PHost V) (h : createP P O x = .ok y)
    (hx : Inv P O x) : Inv P O y := by
  cases hc : x.h.connected && x.h.inst.isNone with
  | false => rw [create_noop P O x y hc h]; exact hx
  | true =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    obtain ⟨_, r, _, _, _, a4, a5, _, a7, a8, _⟩ :=
      create_full P O x y (by simpa using h2) h1 hx.own h
    obtain ⟨n1, n2⟩ := clean_new (instComp P y.bound) O x.h.nextGen r
    refine ⟨fun i hi => ?_, fun i hi _ => ?_, fun d hd => by rw [a7]; exact hx.own d hd⟩
    · rw [a4] at hi; cases hi
      exact ⟨n1, by rw [a5]; exact Nat.lt_succ_self _⟩
    · rw [a4] at hi; cases hi; exact n2

theorem inv_task (P : PComp V) (O : Oracle V) (E : EqLaws O) (x y : PHost V) (t : Task)
    (ts : List Task) (hq : x.h.queue = t :: ts)
    (h : runTaskP P O { x with h := { x.h with queue := ts } } t = .ok y) (hx : Inv P O x) :
    Inv P O y := by
  have pop : t ≠ .flush → Inv P O { x with h := { x.h with queue := ts } } := fun ht =>
    hx.congr rfl rfl rfl rfl fun h' => by
      rw [hq]; simp only [List.mem_cons, not_or]; exact ⟨Ne.symm ht, h'⟩
  cases t with
  | create => exact inv_create P O _ y h (pop (by decide))
  | destroy =>
    simp only [runTaskP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold destroy
    split
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), hx.own⟩
    · exact pop (by decide)
  | flush => exact (inv_flush P O E { x with h := { x.h with queue := ts } } y hx.inst hx.own h).1

theorem inv_drain (P : PComp V) (O : Oracle V) (E : EqLaws O) :
    ∀ (k : Nat) (x y : PHost V), drainP P O k x = .ok y → Inv P O x → Inv P O y
  | 0, x, y, h, hx => by
    simp only [drainP, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx
  | k + 1, x, y, h, hx => by
    unfold drainP at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact hx
    · rename_i t ts hq
      obtain ⟨z, h1, h2⟩ := except_bind_ok h
      exact inv_drain P O E k z y h2 (inv_task P O E x z t ts hq h1 hx)

theorem inv_attr (P : PComp V) (O : Oracle V) (E : EqLaws O) (x y : PHost V) (name : String)
    (s : Option String) (h : changeAttr P O x name s = .ok y) (hx : Inv P O x) : Inv P O y := by
  unfold changeAttr at h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx
  · split at h
    · unfold attrChanged at h
      obtain ⟨v, _, h⟩ := except_bind_ok h
      dsimp only at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]; exact hx.congr rfl rfl rfl rfl id
      · rename_i i hi
        simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        refine inv_writeB P O E _ i ?_ _ v ?_
        · exact hi
        · exact hx.congr rfl rfl rfl rfl id
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact hx.congr rfl rfl rfl rfl id

theorem defOf_none_ne {defs : List PropDef} {n : String} (h : defOf defs n = none) :
    ∀ d ∈ defs, d.name ≠ n := by
  unfold defOf at h
  simpa only [List.find?_eq_none, beq_iff_eq] using h

theorem defOf_some_mem {defs : List PropDef} {n : String} {d : PropDef} (h : defOf defs n = some d) :
    d ∈ defs ∧ d.name = n := by
  unfold defOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem ok_writeRef (P : PComp V) (O : Oracle V) (E : EqLaws O) (x : PHost V) (i : Inst V)
    (n : String) (v : V) (h : InstOk (instComp P x.bound) O i) (hg : i.gen < x.h.nextGen) :
    (writeRef P O x i n v).bound = x.bound ∧ (writeRef P O x i n v).h.own = x.h.own ∧
      (writeRef P O x i n v).h.data = x.h.data ∧ (writeRef P O x i n v).h.attrs = x.h.attrs ∧
      ∀ j, (writeRef P O x i n v).h.inst = some j →
        InstOk (instComp P (writeRef P O x i n v).bound) O j ∧
          j.gen < (writeRef P O x i n v).h.nextGen := by
  unfold writeRef
  split
  · obtain ⟨b, b1, b2, b3, _, b5, i', w1, _, _, w4, _⟩ := writeB_spec P O x i n v
    refine ⟨b, b3, b2, b1, fun j hj => ?_⟩
    have hj' := hj
    rw [w1] at hj'; cases hj'
    rw [b, b5, w4]
    exact ⟨ok_writeB P O E.safe x i n v h _ hj, hg⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    cases hj
    exact ⟨ok_assignProp _ O E.same i n _ h, by
      rw [(assignProp_props (instComp P x.bound) O i n (localV P n v)).2.2]; exact hg⟩

/-- With an instance, a property assignment of a declared prop is a flush of the host in which the
    converted value is stored and the accessor has assigned the prop (sec-hostpropset steps 3 and 6,
    ce.compile.accessor-sync). -/
theorem setProp_flush (P : PComp V) (O : Oracle V) (x y : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (d : PropDef) (name : String) (v : V)
    (hd : defOf P.defs name = some d) (hdecl : P.isDeclared name = true)
    (h : setPropP P O x name v = .ok y) :
    ∃ x1 z : PHost V, x1.h.data = setAttr name (coerce O (some d) v) x.h.data ∧
      x1.h.attrs = x.h.attrs ∧ x1.h.own = x.h.own ∧ x1.h.inst = some i ∧
      x1.h.nextGen = x.h.nextGen ∧ x1.bound = x.bound ∧
      z = { writeRef P O x1 i name (accV P O name (coerce O (some d) v)) with
        h := { (writeRef P O x1 i name (accV P O name (coerce O (some d) v))).h with
          queue := (writeRef P O x1 i name (accV P O name (coerce O (some d) v))).h.queue.filter
            (· != .flush) } } ∧
      flushP P O z = .ok y := by
  unfold setPropP at h
  simp only [hd] at h
  split at h
  · rename_i hn
    have hn' : x.h.inst = none := hn
    rw [hi] at hn'; cases hn'
  · rename_i j hj
    have hj' : x.h.inst = some j := hj
    rw [hi] at hj'; cases hj'
    rw [hdecl] at h
    simp only [↓reduceIte] at h
    exact ⟨{ x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } }, _,
      rfl, rfl, rfl, hi, rfl, rfl, rfl, flushSyncP_ok h⟩

theorem inv_setProp (P : PComp V) (O : Oracle V) (E : EqLaws O) (x y : PHost V) (name : String)
    (v : V) (h : setPropP P O x name v = .ok y) (hx : Inv P O x) : Inv P O y := by
  have h0 := h
  unfold setPropP at h
  split at h
  · rename_i d hd
    dsimp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact hx.congr rfl rfl rfl rfl id
    · rename_i i hi
      split at h
      · rename_i hdecl
        obtain ⟨o1, o2⟩ := hx.inst i hi
        obtain ⟨x1, z, _, _, b3, _, b5, b6, b7, b8⟩ := setProp_flush P O x y i hi d name v hd hdecl h0
        obtain ⟨_, a2, _, _, a5⟩ := ok_writeRef P O E x1 i name (accV P O name (coerce O (some d) v))
          (by rw [b6]; exact o1) (by rw [b5]; exact o2)
        refine (inv_flush P O E z y ?_ ?_ b8).1
        · rw [b7]; exact a5
        · intro d hd
          rw [b7]
          exact (congrArg (getAttr d.name) (a2.trans b3)).trans (hx.own d hd)
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        refine inv_writeB P O E _ i ?_ _ _ ?_
        · exact hi
        · exact hx.congr rfl rfl rfl rfl id
  · rename_i hd
    simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]
    exact ⟨hx.inst, hx.clean, fun d hd' =>
      (getAttr_setAttr_ne _ (defOf_none_ne hd d hd') _).trans (hx.own d hd')⟩

theorem inv_assign (P : PComp V) (O : Oracle V) (E : EqLaws O) (x : PHost V) (name : String)
    (v : V) (hx : Inv P O x) : Inv P O (assignP P O x name v) := by
  unfold assignP
  split
  · exact hx
  · rename_i i hi
    obtain ⟨o1, o2⟩ := hx.inst i hi
    split
    · exact inv_writeB P O E x i hi name v hx
    · cases hs : assignSame (instComp P x.bound) O i name (localV P name v) with
      | true =>
        obtain ⟨s1, s2⟩ := selfAssign_same (instComp P x.bound) O x.h i name _ hi hs
        have s3 : (selfAssign (instComp P x.bound) O x.h name (localV P name v)).nextGen = x.h.nextGen ∧
            (selfAssign (instComp P x.bound) O x.h name (localV P name v)).own = x.h.own := by
          unfold selfAssign; rw [hi]; simp [hs]
        refine ⟨fun j hj => ?_, fun j hj hq => ?_, fun d hd => by
          show getAttr d.name (selfAssign _ O x.h name (localV P name v)).own = none
          rw [s3.2]; exact hx.own d hd⟩
        · have hj' : some (evalProp (instComp P x.bound) O i name) = some j := s2.symm.trans hj
          cases hj'
          refine ⟨ok_evalProp _ O E.same i name o1, ?_⟩
          rw [(evalProp_props _ O i name).2.2.1]
          show i.gen < (selfAssign _ O x.h name (localV P name v)).nextGen
          rw [s3.1]; exact o2
        · have hj' : some (evalProp (instComp P x.bound) O i name) = some j := s2.symm.trans hj
          cases hj'
          have hq' : Task.flush ∉ (selfAssign (instComp P x.bound) O x.h name (localV P name v)).queue := hq
          rw [s1] at hq'
          exact clean_eval _ O i name (hx.clean i hi hq')
      | false =>
        have hh : selfAssign (instComp P x.bound) O x.h name (localV P name v) =
            schedule { x.h with inst := some (assignProp (instComp P x.bound) O i name (localV P name v)) } := by
          unfold selfAssign; rw [hi]; simp [hs]
        rw [hh]
        obtain ⟨_, _, s3, s4, _, s6⟩ := schedule_frame
          { x.h with inst := some (assignProp (instComp P x.bound) O i name (localV P name v)) }
        refine ⟨fun j hj => ?_, fun j _ hq => absurd (flush_mem_schedule _) hq,
          fun d hd => by
            show getAttr d.name (schedule _).own = none
            rw [s3]; exact hx.own d hd⟩
        have hj' : some (assignProp (instComp P x.bound) O i name (localV P name v)) = some j :=
          s4.symm.trans hj
        cases hj'
        refine ⟨ok_assignProp _ O E.same i name _ o1, ?_⟩
        rw [(assignProp_props _ O i name _).2.2]
        show i.gen < (schedule _).nextGen
        rw [s6]; exact o2

theorem inv_read (P : PComp V) (O : Oracle V) (E : EqLaws O) (x : PHost V) (name : String)
    (hx : Inv P O x) : Inv P O (readPropP P O x name) := by
  unfold readPropP readProp
  split
  · rename_i d i _ hi
    obtain ⟨o1, o2⟩ := hx.inst i hi
    split
    · refine ⟨fun j hj => ?_, fun j hj hq => ?_, hx.own⟩
      · cases hj
        exact ⟨ok_evalProp _ O E.same i name o1, by
          rw [(evalProp_props _ O i name).2.2.1]; exact o2⟩
      · cases hj; exact clean_eval _ O i name (hx.clean i hi hq)
    · exact hx
  · exact hx

theorem inv_step (P : PComp V) (O : Oracle V) (E : EqLaws O) (x y : PHost V) (s : LStep V)
    (h : stepQ P O x s = .ok y) (hx : Inv P O x) : Inv P O y := by
  cases s with
  | micro =>
    unfold stepQ microP at h
    dsimp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact hx
    · rename_i t ts hq
      exact inv_task P O E x y t ts hq h hx
  | op s =>
    cases s with
    | attr n s => exact inv_attr P O E x y n s h hx
    | setProp n v => exact inv_setProp P O E x y n v h hx
    | assign n v =>
      simp only [stepQ, stepP, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact inv_assign P O E x n v hx
    | read n =>
      simp only [stepQ, stepP, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact inv_read P O E x n hx
    | connect =>
      simp only [stepQ, stepP, pure, Except.pure, Except.ok.injEq] at h
      subst h
      unfold connectP connect
      dsimp only
      split
      · exact hx.congr rfl rfl rfl rfl id
      · exact hx.congr rfl rfl rfl rfl fun hq hq' => hq (List.mem_append.mpr (.inl hq'))
    | disconnect =>
      simp only [stepQ, stepP, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact hx.congr rfl rfl rfl rfl fun hq hq' => hq (List.mem_append.mpr (.inl hq'))
    | settle => exact inv_drain P O E _ x y h hx
    | flush =>
      exact (inv_flush P O E { x with h := { x.h with queue := x.h.queue.filter (· != .flush) } } y
        hx.inst hx.own (flushSyncP_ok h)).1

/-- The invariant holds after every program on a new element. -/
theorem run_inv (P : PComp V) (O : Oracle V) (E : EqLaws O) :
    ∀ (ss : List (LStep V)) (x y : PHost V), runQ P O x ss = .ok y → Inv P O x → Inv P O y
  | [], x, y, h, hx => by
    simp only [runQ, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx
  | s :: ss, x, y, h, hx => by
    unfold runQ at h
    obtain ⟨z, h1, h2⟩ := except_bind_ok h
    exact run_inv P O E ss z y h2 (inv_step P O E x z s h1 hx)

/-- `bound_reads_record` of `Pkg19CustomElements03Sync.lean` for the programs of this package. -/
theorem run_sync (P : PComp V) (O : Oracle V) (E : EqLaws O) :
    ∀ (ss : List (LStep V)) (x y : PHost V), runQ P O x ss = .ok y → InSync P O x → InSync P O y
  | [], x, y, h, hx => by
    simp only [runQ, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx
  | s :: ss, x, y, h, hx => by
    unfold runQ at h
    obtain ⟨z, h1, h2⟩ := except_bind_ok h
    refine run_sync P O E ss z y h2 ?_
    cases s with
    | op s => exact sync_step P O E.safe x z s h1 hx
    | micro =>
      unfold stepQ microP at h1
      dsimp only at h1
      split at h1
      · simp only [pure, Except.pure, Except.ok.injEq] at h1
        rw [← h1]; exact hx
      · exact sync_task P O _ z _ h1 (hx.congr rfl rfl)

theorem sync_new (P : PComp V) (O : Oracle V) : InSync P O PHost.new := fun _ h => by cases h

/-! ## The stored values -/

/-- [[Data]] holds, for every name, the value that the log says was stored last. -/
def Stored (x : PHost V) (log : Log V) : Prop := ∀ n, getAttr n x.h.data = lastStored log n

theorem lastStored_append (a b : Log V) (n : String) :
    lastStored (a ++ b) n = (lastStored a n).or (lastStored b n) := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    simp only [List.cons_append, lastStored]
    split
    · rfl
    · exact ih

theorem stored_cons (r : List (String × V)) (log : Log V) (c : Cause) (n : String) (v : V)
    (h : ∀ m, getAttr m r = lastStored log m) :
    ∀ m, getAttr m (setAttr n v r) = lastStored (⟨c, n, v⟩ :: log) m := by
  intro m
  simp only [lastStored]
  by_cases e : n = m
  · subst e; simp [getAttr_setAttr_same]
  · simp only [e, ↓reduceIte]
    rw [getAttr_setAttr_ne _ (fun e' => e e'.symm)]; exact h m

/-- The values that a list of records stores from a function of the names. -/
theorem lastStored_map (get : String → V) (n : String) :
    ∀ l : List PropDef, lastStored (l.map fun d => ⟨Cause.reflection, d.name, get d.name⟩) n =
      if n ∈ l.map PropDef.name then some (get n) else none
  | [] => rfl
  | d :: l => by
    simp only [List.map_cons, lastStored, List.mem_cons]
    by_cases e : d.name = n
    · subst e; simp
    · simp only [e, Ne.symm e, ↓reduceIte, false_or]
      exact lastStored_map get n l

/-- The reflect effect stores the value of every reflected prop, and nothing else
    (sec-createreflecteffect step b.ii). -/
theorem reflectL_stores (C : CE.Comp V) (O : Oracle V) (get : String → V) (n : String) :
    ∀ (ds : List PropDef) (as : List (String × String)) (data : List (String × V)) as' data',
      reflectL C O get ds as data = .ok (as', data') →
      getAttr n data' = if n ∈ (ds.filter C.reflects).map PropDef.name then some (get n)
        else getAttr n data
  | [], as, data, as', data', h => by
    simp only [reflectL, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2]; rfl
  | e :: es, as, data, as', data', h => by
    unfold reflectL at h
    split at h
    · rename_i hr
      obtain ⟨a, _, h2⟩ := except_bind_ok h
      rw [reflectL_stores C O get n es _ _ as' data' h2]
      simp only [List.filter_cons, hr, ↓reduceIte, List.map_cons, List.mem_cons]
      by_cases e1 : n = e.name
      · subst e1
        rw [getAttr_setAttr_same]; simp
      · rw [getAttr_setAttr_ne _ e1]
        simp only [e1, false_or]
    · rename_i hr
      rw [reflectL_stores C O get n es as data as' data' h]
      simp only [List.filter_cons, hr, Bool.false_eq_true, ↓reduceIte]

theorem stored_reflect (P : PComp V) (b : List String) (O : Oracle V) (i : Inst V)
    (as : List (String × String)) (data : List (String × V)) as' data' (log : Log V)
    (hs : ∀ n, getAttr n data = lastStored log n)
    (h : reflectL (instComp P b) O (cur (instComp P b) O i) P.defs as data = .ok (as', data')) :
    ∀ n, getAttr n data' = lastStored (reflectStores P O b i ++ log) n := by
  intro n
  have hr : (instComp P b).reflects = P.reflects := rfl
  rw [reflectL_stores _ O _ n P.defs as data as' data' h, lastStored_append, hr]
  unfold reflectStores
  rw [lastStored_map (cur (instComp P b) O i) n (P.defs.filter P.reflects)]
  split
  · rfl
  · rw [hs]; rfl

/-- The stores of a flush are those of its reflect effect (sec-flush). -/
theorem stored_flush (P : PComp V) (O : Oracle V) (x y : PHost V) (log : Log V)
    (hs : Stored x log) (h : flushP P O x = .ok y) : Stored y (flushStores P O x ++ log) := by
  obtain ⟨hf, _⟩ := flushP_ok h
  unfold flushStores
  cases hi : x.h.inst with
  | none =>
    intro n
    rw [(flush_frame _ O _ _ hf).2.2.2.2 hi]
    exact hs n
  | some i =>
    obtain ⟨_, _, h1, h2⟩ := flush_reflects _ O _ _ i hi hf
    simp only
    have hd : due P O x.bound i = (evalAll (instComp P x.bound) O i (instComp P x.bound).declared).changed := rfl
    rw [hd]
    cases hc : (evalAll (instComp P x.bound) O i (instComp P x.bound).declared).changed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      intro n; rw [(h2 hc).2]; exact hs n
    | true =>
      have hr := h1 hc
      unfold reflect at hr
      simp only at hr
      obtain ⟨⟨as, dd⟩, h3, h4⟩ := except_bind_ok hr
      simp only [pure, Except.pure, Except.ok.injEq] at h4
      simp only [↓reduceIte]
      have hcur : cur (instComp P x.bound) O { evalAll (instComp P x.bound) O i (instComp P x.bound).declared with
          shown := snapshot (instComp P x.bound) O (evalAll (instComp P x.bound) O i (instComp P x.bound).declared),
          restChanged := false } = cur (instComp P x.bound) O i :=
        funext fun n => (evalAll_spec _ O _ i).2.2.2.2 n
      rw [hcur] at h3
      intro n
      rw [← h4]
      exact stored_reflect P x.bound O i _ _ as dd log hs h3 n

/-- The stores of the initial attributes (sec-host-connected step 8). -/
theorem stored_initial (P : PComp V) (O : Oracle V) :
    ∀ (as : List (String × String)) (ds ds' : List (String × V)) (log : Log V),
      (∀ n, getAttr n ds = lastStored log n) → initialDataL P O as ds = .ok ds' →
      ∃ log', initialStores P O as log = .ok log' ∧ ∀ n, getAttr n ds' = lastStored log' n
  | [], ds, ds', log, hs, h => by
    simp only [initialDataL, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨log, rfl, hs⟩
  | (a, s) :: as, ds, ds', log, hs, h => by
    unfold initialDataL at h
    unfold initialStores
    dsimp only at h ⊢
    rw [← hs]
    split at h
    · rename_i hn
      simp only [hn, ↓reduceIte]
      exact stored_initial P O as ds ds' log hs h
    · rename_i hn
      obtain ⟨v, hv, h⟩ := except_bind_ok h
      simp only [hn, hv, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
      exact stored_initial P O as _ ds' _ (stored_cons ds log _ _ v hs) h

theorem stored_task (P : PComp V) (O : Oracle V) (x y : PHost V) (log : Log V) (t : Task)
    (hs : Stored x log) (hx : ∀ d ∈ P.defs, getAttr d.name x.h.own = none)
    (h : runTaskP P O x t = .ok y) : ∃ log', taskL P O (x, log) t = .ok (y, log') ∧ Stored y log' := by
  unfold taskL
  simp only [h, bind, Except.bind]
  cases t with
  | destroy =>
    refine ⟨log, rfl, ?_⟩
    simp only [runTaskP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro n
    unfold destroy; split <;> exact hs n
  | flush => exact ⟨_, rfl, stored_flush P O x y log hs h⟩
  | create =>
    dsimp only
    cases hc : x.h.connected && x.h.inst.isNone with
    | false =>
      refine ⟨log, rfl, ?_⟩
      rw [create_noop P O x y hc h]; exact hs
    | true =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
      obtain ⟨ds, r, a1, _, _, a4, _, _, _, _, a9⟩ := create_full P O x y (by simpa using h2) h1 hx h
      obtain ⟨log1, b1, b2⟩ := stored_initial P O _ _ ds log hs a1
      simp only [↓reduceIte, b1, a4, pure, Except.pure]
      exact ⟨_, rfl, stored_reflect P y.bound O _ _ _ _ _ log1 b2 a9⟩

theorem stored_drain (P : PComp V) (O : Oracle V) (E : EqLaws O) :
    ∀ (k : Nat) (x y : PHost V) (log : Log V), Stored x log → Inv P O x → drainP P O k x = .ok y →
      ∃ log', drainL P O k (x, log) = .ok (y, log') ∧ Stored y log'
  | 0, x, y, log, hs, _, h => by
    simp only [drainP, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨log, rfl, hs⟩
  | k + 1, x, y, log, hs, hx, h => by
    unfold drainP at h
    unfold drainL
    dsimp only
    split at h
    · rename_i hq
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [hq]
      exact ⟨log, rfl, hs⟩
    · rename_i t ts hq
      rw [hq]
      obtain ⟨z, h1, h2⟩ := except_bind_ok h
      have hz := inv_task P O E x z t ts hq h1 hx
      obtain ⟨log1, b1, b2⟩ := stored_task P O { x with h := { x.h with queue := ts } } z log t hs hx.own h1
      obtain ⟨log2, b3, b4⟩ := stored_drain P O E k z y log1 b2 hz h2
      refine ⟨log2, ?_, b4⟩
      simp only [b1, bind, Except.bind]
      exact b3

theorem stored_attr (P : PComp V) (O : Oracle V) (x y : PHost V) (log : Log V) (name : String)
    (s : Option String) (hs : Stored x log) (h : changeAttr P O x name s = .ok y) :
    ∃ new, attrStores P O x name s = .ok new ∧ Stored y (new ++ log) := by
  unfold changeAttr at h
  unfold attrStores
  dsimp only at h
  have hc : (s.isNone && (getAttr (lower name) x.h.attrs).isNone) = true ↔
      (s = none ∧ getAttr (lower name) x.h.attrs = none) := by
    simp [Bool.and_eq_true]
  by_cases h0 : s = none ∧ getAttr (lower name) x.h.attrs = none
  · rw [hc.mpr h0] at h
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [h0, and_self, ↓reduceIte]
    exact ⟨[], rfl, hs⟩
  · have h0' : (s.isNone && (getAttr (lower name) x.h.attrs).isNone) = false := by
      rw [Bool.eq_false_iff]; exact fun h => h0 (hc.mp h)
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    split at h
    · rename_i ho
      simp only [List.contains_iff_mem.mp ho, ↓reduceIte]
      have hv := h
      unfold attrChanged at hv
      obtain ⟨v, hv, _⟩ := except_bind_ok hv
      simp only [hv, bind, Except.bind]
      refine ⟨_, rfl, ?_⟩
      unfold attrChanged at h
      simp only [hv, bind, Except.bind] at h
      have hd : y.h.data = setAttr (propNameL P.low P.defs (lower name)) v x.h.data := by
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; rw [← h]
        · rename_i i _
          simp only [pure, Except.pure, Except.ok.injEq] at h
          rw [← h]; exact (writeB_spec P O _ i _ v).2.2.1
      intro n
      rw [hd]
      exact stored_cons x.h.data log _ _ v hs n
    · rename_i ho
      have ho' : ¬ lower name ∈ observedL P.low P.defs := fun h => ho (List.contains_iff_mem.mpr h)
      simp only [ho', ↓reduceIte]
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨[], rfl, hs⟩

theorem flushStores_congr (P : PComp V) (O : Oracle V) (x y : PHost V) (hb : x.bound = y.bound)
    (hi : x.h.inst = y.h.inst) : flushStores P O x = flushStores P O y := by
  unfold flushStores; rw [hb, hi]

theorem writeB_congr (P : PComp V) (O : Oracle V) (x y : PHost V) (i : Inst V) (n : String) (v : V)
    (hb : x.bound = y.bound) : (writeB P O x i n v).h.inst = (writeB P O y i n v).h.inst := by
  rw [writeB_inst, writeB_inst, hb]

theorem writeRef_congr (P : PComp V) (O : Oracle V) (x y : PHost V) (i : Inst V) (n : String) (v : V)
    (hb : x.bound = y.bound) : (writeRef P O x i n v).h.inst = (writeRef P O y i n v).h.inst ∧
      (writeRef P O x i n v).bound = (writeRef P O y i n v).bound := by
  unfold writeRef
  rw [hb]
  split
  · exact ⟨writeB_congr P O x y i n v hb, by
      rw [(writeB_spec P O x i n v).1, (writeB_spec P O y i n v).1, hb]⟩
  · exact ⟨rfl, rfl⟩

theorem stored_setProp (P : PComp V) (O : Oracle V) (E : EqLaws O) (x y : PHost V) (log : Log V)
    (name : String) (v : V) (hs : Stored x log) (hx : Inv P O x)
    (h : setPropP P O x name v = .ok y) : Stored y (propStores P O x name v ++ log) := by
  unfold propStores
  cases hd : defOf P.defs name with
  | none =>
    unfold setPropP at h
    simp only [hd, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hs
  | some d =>
    obtain ⟨w, hw⟩ : ∃ w, w = coerce O (some d) v := ⟨_, rfl⟩
    obtain ⟨x1, hx1⟩ : ∃ x1 : PHost V,
      x1 = { x with h := { x.h with data := setAttr name w x.h.data } } := ⟨_, rfl⟩
    have e : setPropP P O x name v = match x1.h.inst with
        | none => .ok x1
        | some i => if P.isDeclared name then flushSyncP P O (writeRef P O x1 i name (accV P O name w))
          else .ok (writeB P O x1 i name w) := by
      unfold setPropP
      simp only [hd, hw, hx1]
      cases x.h.inst <;> rfl
    have h1 : Stored x1 (⟨.property, name, w⟩ :: log) := by
      rw [hx1]; exact stored_cons x.h.data log _ _ w hs
    have e1 : x1.bound = x.bound := by rw [hx1]
    have e2 : x1.h.nextGen = x.h.nextGen := by rw [hx1]
    have e3 : x1.h.inst = x.h.inst := by rw [hx1]
    rw [e, e3] at h
    simp only [← hw]
    clear e hx1 hw
    cases hi : x.h.inst with
    | none =>
      simp only [hi, Except.ok.injEq] at h
      subst h; exact h1
    | some i =>
      simp only [hi] at h
      cases hdecl : P.isDeclared name with
      | false =>
        simp only [hdecl, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
        intro n
        rw [(writeB_spec P O _ i name w).2.2.1]
        exact h1 n
      | true =>
        simp only [hdecl, ↓reduceIte] at h
        simp only [↓reduceIte]
        obtain ⟨o1, o2⟩ := hx.inst i hi
        obtain ⟨_, _, a3, _, _⟩ := ok_writeRef P O E x1 i name (accV P O name w)
          (by rw [e1]; exact o1) (by rw [e2]; exact o2)
        obtain ⟨c1, c2⟩ := writeRef_congr P O x x1 i name (accV P O name w) e1.symm
        rw [flushStores_congr P O _ (writeRef P O x1 i name (accV P O name w)) c2 c1, List.append_assoc]
        have h2 := stored_flush P O _ y (⟨.property, name, w⟩ :: log) (fun n => by
          show getAttr n (writeRef P O x1 i name (accV P O name w)).h.data = _
          rw [a3]; exact h1 n) (flushSyncP_ok h)
        exact h2

theorem assign_frame (P : PComp V) (O : Oracle V) (x : PHost V) (n : String) (v : V) :
    (assignP P O x n v).h.data = x.h.data ∧ (assignP P O x n v).h.attrs = x.h.attrs ∧
      (assignP P O x n v).bound = x.bound ∧ (assignP P O x n v).h.connected = x.h.connected ∧
      (assignP P O x n v).h.own = x.h.own ∧ (assignP P O x n v).h.nextGen = x.h.nextGen := by
  unfold assignP
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i i hi
    split
    · obtain ⟨b, b1, b2, b3, b4, b5, _⟩ := writeB_spec P O x i n v
      exact ⟨b2, b1, b, b4, b3, b5⟩
    · have : ∀ C : CE.Comp V, ∀ w, (selfAssign C O x.h n w).data = x.h.data ∧
          (selfAssign C O x.h n w).attrs = x.h.attrs ∧
          (selfAssign C O x.h n w).connected = x.h.connected ∧
          (selfAssign C O x.h n w).own = x.h.own ∧ (selfAssign C O x.h n w).nextGen = x.h.nextGen := by
        intro C w
        unfold selfAssign
        rw [hi]
        dsimp only
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨s1, s2, s3, _, s5, s6⟩ := schedule_frame { x.h with inst := some (assignProp C O i n w) }
          exact ⟨s2, s1, s5, s3, s6⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := this (instComp P x.bound) (localV P n v)
      exact ⟨a1, a2, rfl, a3, a4, a5⟩

theorem stored_step (P : PComp V) (O : Oracle V) (E : EqLaws O) (x y : PHost V) (log : Log V)
    (s : LStep V) (hs : Stored x log) (hx : Inv P O x) (h : stepQ P O x s = .ok y) :
    ∃ log', stepL P O (x, log) s = .ok (y, log') ∧ Stored y log' := by
  have hop : ∀ s : PStep V, s ≠ .settle → ∀ new, stepP P O x s = .ok y →
      (match s with
        | .attr n s => attrStores P O x n s
        | .setProp n v => pure (propStores P O x n v)
        | .flush => pure (flushStores P O x)
        | _ => pure []) = Except.ok new →
      stepL P O (x, log) (.op s) = .ok (y, new ++ log) := by
    intro s hne new h1 h2
    cases s with
    | settle => exact absurd rfl hne
    | _ =>
      unfold stepL
      simp only [h1, bind, Except.bind]
      dsimp only at h2
      first | rw [h2] | (cases h2)
      rfl
  cases s with
  | micro =>
    unfold stepQ microP at h
    dsimp only at h
    split at h
    · rename_i hq
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨log, by unfold stepL; dsimp only; rw [hq]; rfl, hs⟩
    · rename_i t ts hq
      obtain ⟨log', b1, b2⟩ := stored_task P O { x with h := { x.h with queue := ts } } y log t hs hx.own h
      exact ⟨log', by unfold stepL; dsimp only; rw [hq]; exact b1, b2⟩
  | op s =>
    cases s with
    | settle => exact stored_drain P O E _ x y log hs hx h
    | attr n s =>
      obtain ⟨new, b1, b2⟩ := stored_attr P O x y log n s hs h
      exact ⟨_, hop _ (by simp) new h b1, b2⟩
    | setProp n v =>
      exact ⟨_, hop _ (by simp) _ h rfl, stored_setProp P O E x y log n v hs hx h⟩
    | flush =>
      refine ⟨_, hop _ (by simp) _ h rfl, ?_⟩
      exact stored_flush P O { x with h := { x.h with queue := x.h.queue.filter (· != .flush) } } y log
        hs (flushSyncP_ok h)
    | assign n v =>
      refine ⟨_, hop _ (by simp) [] h rfl, ?_⟩
      simp only [stepQ, stepP, pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro m; rw [(assign_frame P O x n v).1]; exact hs m
    | read n =>
      refine ⟨_, hop _ (by simp) [] h rfl, ?_⟩
      simp only [stepQ, stepP, pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro m
      unfold readPropP readProp
      split
      · split <;> exact hs m
      · exact hs m
    | connect =>
      refine ⟨_, hop _ (by simp) [] h rfl, ?_⟩
      simp only [stepQ, stepP, pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro m
      unfold connectP connect
      dsimp only
      split <;> exact hs m
    | disconnect =>
      refine ⟨_, hop _ (by simp) [] h rfl, ?_⟩
      simp only [stepQ, stepP, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact hs

/-- Every program on a new element has a log, and [[Data]] holds the values that the log says were
    stored last (ce.prop.get). -/
theorem run_stored (P : PComp V) (O : Oracle V) (E : EqLaws O) :
    ∀ (ss : List (LStep V)) (x y : PHost V) (log : Log V), Stored x log → Inv P O x →
      runQ P O x ss = .ok y → ∃ log', runL P O (x, log) ss = .ok (y, log') ∧ Stored y log'
  | [], x, y, log, hs, _, h => by
    simp only [runQ, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨log, rfl, hs⟩
  | s :: ss, x, y, log, hs, hx, h => by
    unfold runQ at h
    obtain ⟨z, h1, h2⟩ := except_bind_ok h
    obtain ⟨log1, b1, b2⟩ := stored_step P O E x z log s hs hx h1
    obtain ⟨log2, b3, b4⟩ := run_stored P O E ss z y log1 b2 (inv_step P O E x z s h1 hx) h2
    exact ⟨log2, by unfold runL; simp only [b1, bind, Except.bind]; exact b3, b4⟩

end SvelteElements.Pkg19CustomElements04
