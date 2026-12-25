/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-03: how the objects of a world change. Every
  call, reaction and statement takes a map or a set of `svelte/reactivity` through a sequence of the
  operations of `Map.lean` (`Evo`), keeps every other object of its kind, and keeps the invariant. So a
  reaction that is notified stays notified, and the results of `MapTrack.lean` about later
  operations hold between any two states of a program.
-/
import SvelteStdlib.Pkg20StdlibReactivity03

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity03

/-! ### One object -/

theorem smap_run_append {K V : Type} [DecidableEq K] (seq : V → V → Bool) (m : SMap.St K V)
    (a b : List (SMap.Op K V)) : SMap.run seq m (a ++ b) = SMap.run seq (SMap.run seq m a) b := by
  induction a generalizing m with
  | nil => rfl
  | cons o a ih => exact ih _

theorem smap_run_le {K V : Type} [DecidableEq K] (seq : V → V → Bool) (m : SMap.St K V)
    (a : List (SMap.Op K V)) : Heap.Le m.heap (SMap.run seq m a).heap := by
  induction a generalizing m with
  | nil => exact Heap.Le.refl _
  | cons o a ih => exact (SMap.step_le seq m o).trans (ih _)

theorem smap_run_inv {K V : Type} [DecidableEq K] (seq : V → V → Bool) (m : SMap.St K V)
    (a : List (SMap.Op K V)) (hi : SMap.Inv m) : SMap.Inv (SMap.run seq m a) := by
  induction a generalizing m with
  | nil => exact hi
  | cons o a ih => exact ih _ (SMap.step_inv seq m hi o)

/-- The property sources of a proxy are allocated. -/
def Sigs.Inv (s : Sigs) : Prop := ∀ n x, alookup s.ks n = some x → x < s.heap.next

/-- The invariant of an object (sec-sveltemap, sec-svelteset). -/
def BInv : Body → Prop
  | .map m => SMap.Inv m
  | .set m => SMap.Inv m
  | .state s => s.Inv
  | _ => True

/-- How an object changes: a map or a set by operations of the class; a proxy gets property sources and new
    versions; the others do not change. In particular no object becomes a proxy. -/
inductive Evo : Body → Body → Prop where
  | map (m : SMap.St Val Val) (ops : List (SMap.Op Val Val)) : Evo (.map m) (.map (SMap.run Val.seq m ops))
  | set (m : SSet.St Val) (ops : List (SMap.Op Val Unit)) : Evo (.set m) (.set (SMap.run SSet.useq m ops))
  | alike (r : SetRec) : Evo (.alike r) (.alike r)
  | plain : Evo .plain .plain
  | state (s s' : Sigs) (hl : Heap.Le s.heap s'.heap) (hi : s.Inv → s'.Inv) : Evo (.state s) (.state s')

theorem Evo.refl (b : Body) : Evo b b := by
  cases b with
  | map m => exact .map m []
  | set m => exact .set m []
  | alike r => exact .alike r
  | plain => exact .plain
  | state s => exact .state s s (Heap.Le.refl _) id

theorem Evo.trans {a b c : Body} (h : Evo a b) (h' : Evo b c) : Evo a c := by
  cases h with
  | map m ops => cases h' with | map _ ops' => rw [← smap_run_append]; exact .map ..
  | set m ops => cases h' with | set _ ops' => rw [← smap_run_append]; exact .set ..
  | alike r => exact h'
  | plain => exact h'
  | state s s' hl hi => cases h' with | state _ s'' hl' hi' => exact .state _ _ (hl.trans hl') (hi' ∘ hi)

theorem Evo.le {a b : Body} (h : Evo a b) : Heap.Le a.heap b.heap := by
  cases h with
  | map m ops => exact smap_run_le ..
  | set m ops => exact smap_run_le ..
  | alike | plain => exact Heap.Le.refl _
  | state s s' hl hi => exact hl

theorem Evo.inv {a b : Body} (h : Evo a b) (hi : BInv a) : BInv b := by
  cases h with
  | map m ops => exact smap_run_inv _ _ _ hi
  | set m ops => exact smap_run_inv _ _ _ hi
  | alike | plain => trivial
  | state s s' hl h => exact h hi

theorem evo_map_read (m : SMap.St Val Val) (r : SMap.Read Val) : Evo (.map m) (.map (SMap.read m r).2.2) := .map m [.read r]
theorem evo_map_write (m : SMap.St Val Val) (x : SMap.Write Val Val) :
    Evo (.map m) (.map (SMap.write Val.seq m x)) := .map m [.write x]
theorem evo_set_read (m : SSet.St Val) (r : SSet.Read Val) : Evo (.set m) (.set (SSet.read m r).2.2) := .set m [.read r.toMap]
theorem evo_set_write (m : SSet.St Val) (x : SSet.Write Val) : Evo (.set m) (.set (SSet.write m x)) := .set m [.write x.toMap]

/-! ### Worlds -/

/-- The invariant of every object. -/
def WInv (w : World) : Prop := ∀ (i : Nat) (o : Obj), w[i]? = some o → BInv o.body

/-- `w'` is a later world: every object is still there and has changed as `Evo` says, and the
    invariant is kept. -/
def Later (w w' : World) : Prop :=
  (∀ (i : Nat) (o : Obj), w[i]? = some o → ∃ o' : Obj, w'[i]? = some o' ∧ Evo o.body o'.body) ∧ (WInv w → WInv w')

theorem Later.refl (w : World) : Later w w := ⟨fun _ o h => ⟨o, h, .refl _⟩, id⟩

theorem Later.trans {a b c : World} (h : Later a b) (h' : Later b c) : Later a c := by
  refine ⟨fun i o ho => ?_, h'.2 ∘ h.2⟩
  obtain ⟨o', ho', e⟩ := h.1 i o ho
  obtain ⟨o'', ho'', e'⟩ := h'.1 i o' ho'
  exact ⟨o'', ho'', e.trans e'⟩

theorem getElem?_lt {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) : i < w.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem later_set {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) (o' : Obj) (e : Evo o.body o'.body) :
    Later w (w.set i o') := by
  have hl := getElem?_lt h
  refine ⟨fun j x hx => ?_, fun hi j x hx => ?_⟩
  · by_cases hj : i = j
    · subst hj
      rw [h] at hx; cases hx
      exact ⟨o', by simp [hl], e⟩
    · exact ⟨x, by simp [hj, hx], .refl _⟩
  · by_cases hj : i = j
    · subst hj
      simp [hl] at hx; subst hx
      exact e.inv (hi i o h)
    · simp [hj] at hx; exact hi j x hx

theorem later_push (w : World) (o : Obj) (h : BInv o.body) : Later w (w ++ [o]) := by
  refine ⟨fun j x hx => ⟨x, ?_, .refl _⟩, fun hi j x hx => ?_⟩
  · rw [List.getElem?_append_left (getElem?_lt hx)]; exact hx
  · by_cases hj : j < w.length
    · rw [List.getElem?_append_left hj] at hx; exact hi j x hx
    · rw [List.getElem?_append_right (by omega)] at hx
      cases hk : j - w.length with
      | zero => simp [hk] at hx; subst hx; exact h
      | succ n => simp [hk] at hx

theorem heapAt_of {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) : heapAt w i = o.body.heap := by
  simp [heapAt, h]

/-- The dependencies were recorded in this world or in an earlier one. -/
def WRecorded (w : World) (D : List WDep) : Prop :=
  ∀ d ∈ D, d.dep.src < (heapAt w d.obj).next ∧ d.dep.ver ≤ (heapAt w d.obj).ver d.dep.src

theorem heapAt_later {w w' : World} (h : Later w w') (i : Nat) (s : Nat) (hs : s < (heapAt w i).next) :
    Heap.Le (heapAt w i) (heapAt w' i) := by
  cases ho : w[i]? with
  | none => simp [heapAt, ho, Heap.empty] at hs
  | some o =>
    obtain ⟨o', ho', e⟩ := h.1 i o ho
    rw [heapAt_of ho, heapAt_of ho']; exact e.le

theorem WRecorded.later {w w' : World} {D : List WDep} (hr : WRecorded w D) (h : Later w w') : WRecorded w' D := by
  intro d hd
  have hl := heapAt_later h d.obj d.dep.src (hr d hd).1
  exact ⟨Nat.lt_of_lt_of_le (hr d hd).1 hl.1, Nat.le_trans (hr d hd).2 (hl.2 _ (hr d hd).1).1⟩

/-- A reaction that is notified stays notified. -/
theorem WNotified.later {w w' : World} {D : List WDep} (hr : WRecorded w D) (h : Later w w')
    (hn : WNotified w D) : WNotified w' D := by
  intro hv; apply hn; intro d hd
  have hl := heapAt_later h d.obj d.dep.src (hr d hd).1
  have h1 := (hl.2 _ (hr d hd).1).1
  have h2 := hv d hd
  have h3 := (hr d hd).2
  omega

theorem WNotified.mono {w : World} {D D' : List WDep} (hs : ∀ d ∈ D, d ∈ D') (h : WNotified w D) : WNotified w D' :=
  fun hv => h fun d hd => hv d (hs d hd)

theorem validB_iff (w : World) (D : List WDep) : validB w D = true ↔ WValid w D := by simp [validB, WValid]

theorem wrecorded_nil (w : World) : WRecorded w [] := fun _ h => nomatch h

theorem WRecorded.append {w : World} {D D' : List WDep} (h : WRecorded w D) (h' : WRecorded w D') :
    WRecorded w (D ++ D') := fun d hd => (List.mem_append.mp hd).elim (h d) (h' d)

theorem wrecorded_tag {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) {D : List Dep}
    (hr : Recorded o.body.heap D) : WRecorded w (tag i D) := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  simp only [heapAt_of h]; exact hr e he

theorem wvalid_tag {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) (D : List Dep) :
    WValid w (tag i D) ↔ Valid o.body.heap D := by
  simp [WValid, tag, Valid, heapAt_of h]

/-! ### One call -/

/-- What every call satisfies: the world after it is later, and the dependencies are recorded in it. -/
def Ret.Good (w : World) (r : Ret) : Prop := Later w r.w ∧ (WInv w → WRecorded r.w r.deps)

theorem good_same (w : World) (x : Out) : Ret.Good w ⟨w, x, []⟩ := ⟨.refl w, fun _ => wrecorded_nil w⟩

theorem good_set {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) (o' : Obj) (e : Evo o.body o'.body) (x : Out)
    (D : List Dep) (hr : BInv o.body → Recorded o'.body.heap D) : Ret.Good w ⟨w.set i o', x, tag i D⟩ :=
  ⟨later_set h o' e, fun hi => wrecorded_tag (o := o') (by simp [getElem?_lt h]) (hr (hi i o h))⟩

theorem recorded_nil {β : Type} (h : Heap β) : Recorded h [] := fun _ hd => nomatch hd

theorem smap_read_recorded {K V : Type} [DecidableEq K] (seq : V → V → Bool) (m : SMap.St K V) (hi : SMap.Inv m)
    (r : SMap.Read K) : Recorded (SMap.read m r).2.2.heap (SMap.read m r).2.1 := (SMap.track_read seq m hi r).1

theorem readObj_good (w : World) (j : Nat) (r : SMap.Read Val) : Ret.Good w (readObj w j r) := by
  unfold readObj
  split
  · rename_i m p h
    exact good_set h ⟨.map _, p⟩ (evo_map_read m r) _ _ (fun hi => smap_read_recorded Val.seq m hi r)
  · rename_i m p h
    split
    · rename_i r' _
      exact good_set h ⟨.set _, p⟩ (evo_set_read m r') _ _ (fun hi => smap_read_recorded SSet.useq m hi r'.toMap)
    · exact good_same ..
  · exact good_same ..

/-- `Good` for the reads of the argument of a set method. -/
def GoodW (w : World) (D : List WDep) (w' : World) : Prop := Later w w' ∧ (WInv w → WRecorded w' D)

theorem GoodW.refl (w : World) : GoodW w [] w := ⟨.refl w, fun _ => wrecorded_nil w⟩

theorem GoodW.trans {w1 w2 w3 : World} {D D' : List WDep} (h : GoodW w1 D w2) (h' : GoodW w2 D' w3) :
    GoodW w1 (D ++ D') w3 :=
  ⟨h.1.trans h'.1, fun hi => ((h.2 hi).later h'.1).append (h'.2 (h.1.2 hi))⟩

theorem argSize_good (w : World) (j : Nat) : GoodW w (argSize w j).2.1 (argSize w j).2.2 := by
  unfold argSize; split
  · exact .refl w
  · exact readObj_good w j .size

theorem argHas_good (w : World) (j : Nat) (k : Val) : GoodW w (argHas w j k).2.1 (argHas w j k).2.2 := by
  unfold argHas; split
  · exact .refl w
  · exact readObj_good w j (.has k)

theorem argKeys_good (w : World) (j : Nat) : GoodW w (argKeys w j).2.1 (argKeys w j).2.2 := by
  unfold argKeys; split
  · exact .refl w
  · exact readObj_good w j .keys

theorem hasLoop_good (w : World) (j : Nat) (stop : Option Bool) (l : List Val) :
    GoodW w (hasLoop w j stop l).2.1 (hasLoop w j stop l).2.2 := by
  induction l generalizing w with
  | nil => exact .refl w
  | cons e l ih =>
    simp only [hasLoop]
    split
    · exact argHas_good w j e
    · exact (argHas_good w j e).trans (ih _)

theorem runOp_good (op : SetOp) (O : List Val) (w : World) (j : Nat) :
    GoodW w (runOp op O w j).2.1 (runOp op O w j).2.2 := by
  have hs := argSize_good w j
  have hk := hs.trans (argKeys_good (argSize w j).2.2 j)
  have hh := fun st => hs.trans (hasLoop_good (argSize w j).2.2 j st O)
  unfold runOp
  dsimp only
  split
  · exact hs
  · cases op <;> dsimp only <;> (try split) <;> first | exact hs | exact hk | exact hh _

/-- A new map satisfies the invariant (sec-sveltemap-constructor). -/
theorem smap_create_inv {K V : Type} [DecidableEq K] (l : List (K × V)) : SMap.Inv (SMap.create l : SMap.St K V) := by
  have hn : ∀ (l d : List (K × V)), (akeys d).Nodup → (akeys (l.foldl (fun d p => aset d p.1 p.2) d)).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons p l ih => exact fun d h => ih _ (nodup_aset d p.1 p.2 h)
  constructor
  · exact hn l [] (by simp [akeys])
  all_goals simp [SMap.create, alookup, Heap.empty, akeys]

theorem sset_create_inv (l : List Val) : SMap.Inv (SSet.create l) := by
  exact smap_create_inv _

theorem setCall_good {w : World} {i : Nat} {m : SSet.St Val} {p : List (String × Val)}
    (h : w[i]? = some ⟨.set m, p⟩) (c : Call) : Ret.Good w (setCall w i m p c) := by
  cases c with
  | read r => exact readObj_good w i r
  | add k => exact good_set h ⟨.set _, p⟩ (evo_set_write m _) _ [] fun _ => recorded_nil _
  | delete k => exact good_set h ⟨.set _, p⟩ (evo_set_write m _) _ [] fun _ => recorded_nil _
  | clear => exact good_set h ⟨.set _, p⟩ (evo_set_write m _) _ [] fun _ => recorded_nil _
  | setOp op a =>
    have h1 : Ret.Good w ⟨w.set i ⟨.set (SSet.read m .values).2.2, p⟩, .throws .typeError, tag i (SSet.read m .values).2.1⟩ :=
      good_set h ⟨.set _, p⟩ (evo_set_read m .values) _ _ fun hi => smap_read_recorded SSet.useq m hi _
    simp only [setCall]
    split
    · rename_i j
      have h2 : GoodW w _ _ := GoodW.trans h1 (runOp_good op (SSet.elems m) (w.set i ⟨.set (SSet.read m .values).2.2, p⟩) j)
      split
      · exact h2
      · exact h2
      · rename_i l _
        have h3 := later_push (runOp op (SSet.elems m) (w.set i ⟨.set (SSet.read m .values).2.2, p⟩) j).2.2
          ⟨.set (SSet.create l), []⟩ (sset_create_inv l)
        exact ⟨h2.1.trans h3, fun hi => (h2.2 hi).later h3⟩
    · exact h1
  | set | getOrInsert | getOrInsertComputed | getProp | setProp => exact good_same ..

theorem evo_getOrInsert (m : SMap.St Val Val) (k v : Val) (b : Bool) :
    Evo (.map m) (.map (SMap.getOrInsert Val.seq m k v b).2.2) := by
  unfold SMap.getOrInsert
  dsimp only
  split
  · exact evo_map_read ..
  · exact (evo_map_write ..).trans (evo_map_read ..)

theorem getOrInsert_recorded (m : SMap.St Val Val) (hi : SMap.Inv m) (k v : Val) (b : Bool) :
    Recorded (SMap.getOrInsert Val.seq m k v b).2.2.heap (SMap.getOrInsert Val.seq m k v b).2.1 := by
  unfold SMap.getOrInsert
  dsimp only
  split
  · exact smap_read_recorded Val.seq _ hi _
  · exact smap_read_recorded Val.seq _ (SMap.write_inv _ _ hi _) _

/-- `getOrInsertComputed` is `getOrInsert` of the value that the callback gives. -/
theorem computed_eq (m : SMap.St Val Val) (k : Val) (f : Val → Val) (b : Bool) :
    (SMap.getOrInsertComputed Val.seq m k f b).1 = SMap.getOrInsert Val.seq m k (f k) b := by
  unfold SMap.getOrInsertComputed SMap.getOrInsert
  split <;> simp_all

theorem mapCall_good {w : World} {i : Nat} {m : SMap.St Val Val} {p : List (String × Val)}
    (h : w[i]? = some ⟨.map m, p⟩) (c : Call) : Ret.Good w (mapCall w i m p c) := by
  cases c with
  | read r => exact readObj_good w i r
  | set k v b => exact good_set h ⟨.map _, p⟩ (evo_map_write m _) _ [] fun _ => recorded_nil _
  | delete k => exact good_set h ⟨.map _, p⟩ (evo_map_write m _) _ [] fun _ => recorded_nil _
  | clear => exact good_set h ⟨.map _, p⟩ (evo_map_write m _) _ [] fun _ => recorded_nil _
  | getOrInsert k v b =>
    exact good_set h ⟨.map _, p⟩ (evo_getOrInsert m k v b) _ _ fun hi => getOrInsert_recorded m hi k v b
  | getOrInsertComputed k f b =>
    simp only [mapCall, computed_eq]
    exact good_set h ⟨.map _, p⟩ (evo_getOrInsert m k (f k) b) _ _ fun hi => getOrInsert_recorded m hi k (f k) b
  | add | setOp | getProp | setProp => exact good_same ..

theorem getProp_good {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) (n : String) :
    Ret.Good w (getProp w i o n) := by
  unfold getProp
  split
  · rename_i s hs
    have hle : Heap.Le s.heap (s.source n).2.heap := by
      unfold Sigs.source; split
      · exact Heap.Le.refl _
      · exact Heap.alloc_le ..
    have hin : s.Inv → (s.source n).2.Inv ∧ (s.source n).1 < (s.source n).2.heap.next := by
      intro hi
      unfold Sigs.source; split
      · rename_i x hx; exact ⟨hi, hi n x hx⟩
      · refine ⟨fun n' x hx => ?_, by simp [Heap.alloc]⟩
        rw [alookup_append] at hx
        cases hy : alookup s.ks n' with
        | some y => simp [hy, Option.or] at hx; subst hx; have := hi n' y hy; simp; omega
        | none => simp [hy, Option.or, alookup_cons] at hx; simp [← hx.2]
    refine good_set h ⟨.state (s.source n).2, o.props⟩ ?_ _ [(s.source n).2.heap.dep (s.source n).1] ?_
    · rw [hs]; exact .state _ _ hle fun hi => (hin hi).1
    · rw [hs]; intro hi d hd
      simp at hd; subst hd
      exact ⟨(hin hi).2, Nat.le_refl _⟩
  · exact good_same ..

theorem setProp_good {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) (n : String) (v : Val) :
    Ret.Good w (setProp w i o n v) := by
  unfold setProp
  dsimp only
  split
  · rename_i s hs
    split
    · refine good_set h ⟨.state _, _⟩ ?_ _ [] fun _ => recorded_nil _
      rw [hs]
      refine .state _ _ ?_ ?_
      · dsimp only; split
        · exact Heap.Le.refl _
        · exact incr_le ..
      · intro hi n' x hx
        have := hi n' x hx
        dsimp only; split
        · exact this
        · simpa using this
    · refine good_set h ⟨.state _, _⟩ ?_ _ [] fun _ => recorded_nil _
      rw [hs]; exact .refl _
  · exact good_set h ⟨o.body, aset o.props n v⟩ (.refl _) _ [] fun _ => recorded_nil _

/-- A call keeps the invariant, changes objects only as `Evo` says, and records dependencies on
    allocated sources. -/
theorem call_good (w : World) (i : Nat) (c : Call) : Ret.Good w (call w i c) := by
  unfold call
  split
  · exact good_same ..
  · rename_i o h
    split
    · exact getProp_good h _
    · exact setProp_good h _ _
    · split
      · rename_i m hm
        exact mapCall_good (p := o.props) (by rw [h, ← hm]) _
      · rename_i m hm
        exact setCall_good (p := o.props) (by rw [h, ← hm]) _
      · exact good_same ..

/-! ### Lists of calls, reactions and programs -/

/-- The call `(i, c)` was made on an object that existed, at a state from which the world `w` is later,
    and its dependencies on objects that the run did not create are among `D`. -/
def Made (w : World) (D : List WDep) (own : Nat) (x : Nat × Call) : Prop :=
  ∃ w0, WInv w0 ∧ x.1 < w0.length ∧ Later (call w0 x.1 x.2).w w ∧
    ∀ d ∈ (call w0 x.1 x.2).deps, d.obj < own → d ∈ D

theorem Made.later {w w' : World} {D D' : List WDep} {own : Nat} {x : Nat × Call} (h : Made w D own x)
    (hl : Later w w') (hD : ∀ d ∈ D, d ∈ D') : Made w' D' own x := by
  obtain ⟨w0, a, b, c, d⟩ := h
  exact ⟨w0, a, b, c.trans hl, fun e he ho => hD e (d e he ho)⟩

theorem mem_tracked {own : Nat} {D : List WDep} {d : WDep} : d ∈ tracked own D ↔ d ∈ D ∧ d.obj < own := by
  simp [tracked]

theorem WRecorded.tracked {w : World} {D : List WDep} (h : WRecorded w D) (own : Nat) :
    WRecorded w (tracked own D) := fun d hd => h d (mem_tracked.mp hd).1

/-- The invariant of a list of calls that began in the world `w`. -/
structure RInv (w : World) (ρ : Run) : Prop where
  later : Later w ρ.w
  recd : WRecorded ρ.w ρ.deps
  made : ∀ x ∈ ρ.trace, Made ρ.w ρ.deps ρ.own x
  low : ∀ d ∈ ρ.deps, d.obj < ρ.own

theorem rinv_step {w : World} (hw : WInv w) {ρ : Run} (h : RInv w ρ) (b : BCall) : RInv w (ρ.step b) := by
  unfold Run.step
  split
  · exact ⟨h.later, h.recd, h.made, h.low⟩
  · rename_i i hr
    have hlt : i < ρ.w.length := by
      unfold resolve at hr
      simpa using (Option.filter_eq_some_iff.mp hr).2
    have hi := h.later.2 hw
    have hg := call_good ρ.w i b.c
    refine ⟨h.later.trans hg.1, (h.recd.later hg.1).append ((hg.2 hi).tracked _), fun x hx => ?_,
      fun d hd => (List.mem_append.mp hd).elim (h.low d) fun hd => (mem_tracked.mp hd).2⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact (h.made x hx).later hg.1 fun d hd => List.mem_append_left _ hd
    · simp at hx; subst hx
      exact ⟨ρ.w, hi, hlt, .refl _, fun d hd ho => List.mem_append_right _ (mem_tracked.mpr ⟨hd, ho⟩)⟩

theorem rinv_foldl {w : World} (hw : WInv w) (bs : List BCall) {ρ : Run} (h : RInv w ρ) :
    RInv w (bs.foldl Run.step ρ) := by
  induction bs generalizing ρ with
  | nil => exact h
  | cons b bs ih => exact ih (rinv_step hw h b)

theorem exec_inv {w : World} (hw : WInv w) (bs : List BCall) : RInv w (exec w bs) :=
  rinv_foldl hw bs ⟨.refl w, wrecorded_nil w, (fun _ h => nomatch h), fun _ h => nomatch h⟩

/-- What holds of a reaction between its last run and its next one. -/
structure RxInv (w : World) (R : Reaction) : Prop where
  recd : WRecorded w R.deps
  made : ∀ x ∈ R.trace, Made w R.deps R.own x
  low : ∀ d ∈ R.deps, d.obj < R.own

theorem RxInv.later {w w' : World} {R : Reaction} (h : RxInv w R) (hl : Later w w') : RxInv w' R :=
  ⟨h.recd.later hl, fun x hx => (h.made x hx).later hl fun _ hd => hd, h.low⟩

/-- The invariant of a program. -/
structure SInv (s : Sys) : Prop where
  w : WInv s.w
  rs : ∀ R ∈ s.rs, RxInv s.w R

theorem pass_inv (w : World) (hw : WInv w) (rs : List Reaction) (n : Nat) (h : ∀ R ∈ rs, RxInv w R) :
    Later w (pass w n rs).1 ∧ ∀ R ∈ (pass w n rs).2.1, RxInv (pass w n rs).1 R := by
  induction rs generalizing w n with
  | nil => exact ⟨.refl w, fun _ h => nomatch h⟩
  | cons R rs ih =>
    simp only [pass]
    split
    · obtain ⟨a, b⟩ := ih w hw (n + 1) fun R' hR => h R' (List.mem_cons_of_mem _ hR)
      refine ⟨a, fun R' hR => ?_⟩
      rcases List.mem_cons.mp hR with e | hR
      · subst e; exact (h _ (List.mem_cons_self ..)).later a
      · exact b R' hR
    · have hx := exec_inv hw R.body
      obtain ⟨a, b⟩ := ih (exec w R.body).w (hx.later.2 hw) (n + 1) fun R' hR =>
        (h R' (List.mem_cons_of_mem _ hR)).later hx.later
      refine ⟨hx.later.trans a, fun R' hR => ?_⟩
      rcases List.mem_cons.mp hR with e | hR
      · subst e; exact RxInv.later (R := .of R.body (exec w R.body)) ⟨hx.recd, hx.made, hx.low⟩ a
      · exact b R' hR

theorem flush_inv (w : World) (hw : WInv w) (rs : List Reaction) (h : ∀ R ∈ rs, RxInv w R) (outs : List Out) :
    SInv (Sys.flush w rs outs).1 ∧ Later w (Sys.flush w rs outs).1.w := by
  obtain ⟨a, b⟩ := pass_inv w hw rs 0 h
  exact ⟨⟨a.2 hw, b⟩, a⟩

theorem binv_init (i : Init) : BInv i.obj.body := by
  cases i with
  | map l => exact smap_create_inv l
  | set l => exact sset_create_inv l
  | alike | plain => trivial
  | state p => intro n x h; cases h

theorem step_inv {s : Sys} (h : SInv s) (c : Stmt) : SInv (s.step c).1 ∧ Later s.w (s.step c).1.w := by
  cases c with
  | new i =>
    have hl := later_push s.w i.obj (binv_init i)
    obtain ⟨a, b⟩ := flush_inv _ (hl.2 h.w) s.rs (fun R hR => (h.rs R hR).later hl) []
    exact ⟨a, hl.trans b⟩
  | react body =>
    have hx := exec_inv h.w body
    obtain ⟨a, b⟩ := flush_inv _ (hx.later.2 h.w) (s.rs ++ [.of body (exec s.w body)]) (fun R hR => by
      rcases List.mem_append.mp hR with hR | hR
      · exact (h.rs R hR).later hx.later
      · simp at hR; subst hR; exact ⟨hx.recd, hx.made, hx.low⟩) (exec s.w body).outs
    exact ⟨a, hx.later.trans b⟩
  | act body =>
    have hx := exec_inv h.w body
    obtain ⟨a, b⟩ := flush_inv _ (hx.later.2 h.w) s.rs (fun R hR => (h.rs R hR).later hx.later) (exec s.w body).outs
    exact ⟨a, hx.later.trans b⟩

theorem run_inv {s : Sys} (h : SInv s) (cs : List Stmt) : SInv (run s cs).1 ∧ Later s.w (run s cs).1.w := by
  induction cs generalizing s with
  | nil => exact ⟨h, .refl _⟩
  | cons c cs ih =>
    obtain ⟨a, b⟩ := step_inv h c
    obtain ⟨a', b'⟩ := ih a
    exact ⟨a', b.trans b'⟩

/-- Every program keeps the invariant. -/
theorem after_inv (cs : List Stmt) : SInv (after cs) :=
  (run_inv (s := ⟨[], []⟩) ⟨fun _ _ h => by simp at h, fun _ h => nomatch h⟩ cs).1

/-! ### Which reactions a flush runs -/

/-- A reaction that is notified runs in the flush. -/
theorem pass_runs (w : World) (hw : WInv w) (rs : List Reaction) (n j : Nat) (h : ∀ R ∈ rs, RxInv w R) (R : Reaction)
    (hj : rs[j]? = some R) (hn : WNotified w R.deps) : n + j ∈ (pass w n rs).2.2.map (·.1) := by
  induction rs generalizing w n j with
  | nil => simp at hj
  | cons R' rs ih =>
    simp only [pass]
    cases j with
    | zero =>
      simp at hj; subst hj
      have : validB w R'.deps = false := by
        cases hb : validB w R'.deps with
        | false => rfl
        | true => exact absurd ((validB_iff _ _).mp hb) hn
      simp [this]
    | succ j =>
      simp at hj
      have e : n + (j + 1) = n + 1 + j := by omega
      split
      · rw [e]; exact ih w hw (n + 1) j (fun R hR => h R (List.mem_cons_of_mem _ hR)) hj hn
      · have hx := exec_inv hw R'.body
        have := ih (exec w R'.body).w (hx.later.2 hw) (n + 1) j
          (fun R hR => (h R (List.mem_cons_of_mem _ hR)).later hx.later) hj
          (WNotified.later (h R (List.mem_cons_of_mem _ (List.mem_of_getElem? hj))).recd hx.later hn)
        rw [e]; simp only [List.map_cons]; exact List.mem_cons_of_mem _ this

/-- When every recorded version is current, no reaction runs and nothing changes. -/
theorem pass_quiet (w : World) (rs : List Reaction) (n : Nat) (h : ∀ R ∈ rs, WValid w R.deps) :
    pass w n rs = (w, rs, []) := by
  induction rs generalizing n with
  | nil => rfl
  | cons R rs ih =>
    have h1 := (validB_iff w R.deps).mpr (h R (List.mem_cons_self ..))
    simp [pass, h1, ih (n + 1) fun R hR => h R (List.mem_cons_of_mem _ hR)]

theorem stable_iff (s : Sys) : s.stable = true ↔ ∀ R ∈ s.rs, WValid s.w R.deps := by
  simp [Sys.stable, validB_iff]

/-- A statement whose calls give no new version to a source runs no reaction, if none was left to run. -/
theorem act_quiet (s : Sys) (hs : s.stable = true) (body : List BCall)
    (h : ∀ R ∈ s.rs, WValid s.w R.deps → WValid (exec s.w body).w R.deps) :
    s.step (.act body) = (⟨(exec s.w body).w, s.rs⟩, ⟨(exec s.w body).outs, []⟩) := by
  have := pass_quiet (exec s.w body).w s.rs 0 fun R hR => h R hR ((stable_iff s).mp hs R hR)
  simp [Sys.step, Sys.flush, this]

/-- A list with one call on an object of the program. -/
theorem exec_one (w : World) (i : Nat) (hi : i < w.length) (c : Call) :
    (exec w [⟨.obj i, c⟩]).w = (call w i c).w ∧ (exec w [⟨.obj i, c⟩]).outs = [(call w i c).out] := by
  simp [exec, Run.step, resolve, Option.filter, hi]

/-- A call in the middle of a list. -/
theorem exec_mid {w : World} (hw : WInv w) (pre post : List BCall) (i : Nat) (hi : i < (exec w pre).w.length) (c : Call) :
    Later (call (exec w pre).w i c).w (exec w (pre ++ ⟨.obj i, c⟩ :: post)).w := by
  have h1 := exec_inv hw pre
  have hw1 := h1.later.2 hw
  have hg := call_good (exec w pre).w i c
  let ρ := exec w pre
  have h2 : RInv (call ρ.w i c).w ⟨(call ρ.w i c).w, ρ.outs ++ [(call ρ.w i c).out], [], [], 0⟩ :=
    ⟨.refl _, wrecorded_nil _, (fun _ h => nomatch h), fun _ h => nomatch h⟩
  have key : ∀ (bs : List BCall) (a b : Run), a.w = b.w → a.outs = b.outs →
      (bs.foldl Run.step a).w = (bs.foldl Run.step b).w := by
    intro bs
    induction bs with
    | nil => intro a b h _; exact h
    | cons x bs ih =>
      intro a b h h'
      refine ih _ _ ?_ ?_ <;> (simp only [Run.step, h, h']; split <;> simp_all)
  have h3 := rinv_foldl (hg.1.2 hw1) post h2
  have e : (exec w (pre ++ ⟨.obj i, c⟩ :: post)).w =
      (post.foldl Run.step ⟨(call ρ.w i c).w, ρ.outs ++ [(call ρ.w i c).out], [], [], 0⟩).w := by
    unfold exec
    rw [List.foldl_append, List.foldl_cons]
    apply key <;> (simp only [Run.step, resolve]; simp [show i < (List.foldl Run.step ⟨w, [], [], [], w.length⟩ pre).w.length from hi, Option.filter, ρ, exec])
  rw [e]; exact h3.later

/-- The general form of "the reaction runs again": a call that notifies a reaction, anywhere in a list of
    calls, makes the flush after them run it. -/
theorem act_runs {s : Sys} (h : SInv s) (pre post : List BCall) (i : Nat) (c : Call) (j : Nat) (R : Reaction)
    (hj : s.rs[j]? = some R) (hi : i < (exec s.w pre).w.length)
    (hn : WNotified (call (exec s.w pre).w i c).w R.deps) :
    j ∈ (s.step (.act (pre ++ ⟨.obj i, c⟩ :: post))).2.runs.map (·.1) := by
  have hx := exec_inv h.w (pre ++ ⟨.obj i, c⟩ :: post)
  have h1 := exec_inv h.w pre
  have hR := h.rs R (List.mem_of_getElem? hj)
  have hr := (hR.recd.later h1.later).later (call_good (exec s.w pre).w i c).1
  have := pass_runs (exec s.w (pre ++ ⟨.obj i, c⟩ :: post)).w (hx.later.2 h.w) s.rs 0 j
    (fun R hR => (h.rs R hR).later hx.later) R hj (hn.later hr (exec_mid h.w pre post i hi c))
  rw [Nat.zero_add] at this
  exact this

/-- The dependencies on sources of the object `i`. -/
def onObj (i : Nat) (D : List WDep) : List WDep := D.filter fun d => decide (d.obj = i)

/-- `act_runs` for a reaction that made the call `(i, x)` in its last run, on an object that this run did
    not create, when `c` gives a new version to a source of `i` that the call read. -/
theorem act_runs_made {s : Sys} (h : SInv s) (pre post : List BCall) (i : Nat) (c x : Call) (j : Nat) (R : Reaction)
    (hj : s.rs[j]? = some R) (hi : i < (exec s.w pre).w.length) (hR : (i, x) ∈ R.trace) (ho : i < R.own)
    (hn : ∀ w0, WInv w0 → i < w0.length → Later (call w0 i x).w (exec s.w pre).w →
      WNotified (call (exec s.w pre).w i c).w (onObj i (call w0 i x).deps)) :
    j ∈ (s.step (.act (pre ++ ⟨.obj i, c⟩ :: post))).2.runs.map (·.1) := by
  obtain ⟨w0, hw0, hi0, hl, hD⟩ := (h.rs R (List.mem_of_getElem? hj)).made _ hR
  refine act_runs h pre post i c j R hj hi (WNotified.mono (fun d hd => ?_) (hn w0 hw0 hi0 (hl.trans (exec_inv h.w pre).later)))
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hd
  exact hD d h1 (by have : d.obj = i := by simpa using h2
                    omega)

/-- A list of calls with one more at the end. -/
theorem exec_snoc (w : World) (pre : List BCall) (b : BCall) : exec w (pre ++ [b]) = (exec w pre).step b := by
  simp [exec, List.foldl_append]

end Pkg20StdlibReactivity03
end SvelteStdlib
