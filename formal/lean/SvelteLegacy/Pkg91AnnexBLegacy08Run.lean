/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-08): the machine of `Pkg91AnnexBLegacy08`: what each
  part of an operation does to the props, to the two views and to the readers, and the invariant of the
  readers over whole executions (`exec_inv`), from which a flush shows the current values
  (`flushInst_current`) and runs exactly the readers for which something has changed (`mem_flushInst`).
-/
import SvelteLegacy.Pkg91AnnexBLegacy08Static

namespace SvelteLegacy.Pkg91AnnexBLegacy08

open SvelteCore

variable {P : Prog}

/-! ## Views -/

/-- The view that an expression reads. -/
def Read.side : Read → Option Bool
  | .name _ => none
  | .view r _ | .keys r | .has r _ => some r

/-- The view `r` has the same own keys, in the same order, and the same property values. -/
def SameView (P : Prog) (vars : Nat → Val) (i : Inst) (vars' : Nat → Val) (i' : Inst) (r : Bool) : Prop :=
  vkeys P vars' i' r = vkeys P vars i r ∧ ∀ k, vget P vars' i' r k = vget P vars i r k

theorem readVal_view {vars vars' : Nat → Val} {i i' : Inst} {r : Bool} (h : SameView P vars i vars' i' r)
    {rd : Read} (hs : rd.side = some r) : readVal P vars' i' rd = readVal P vars i rd := by
  cases rd <;> simp only [Read.side, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
    simp [readVal, h.1, h.2]

theorem lookup_filter : ∀ (l : List (String × Val)) (k j : String),
    (l.filter (·.1 != k)).lookup j = if j = k then none else l.lookup j
  | [], k, j => by simp
  | (a, b) :: l, k, j => by
    have ih := lookup_filter l k j
    by_cases ha : a = k
    · subst ha
      by_cases hj : j = a
      · subst hj; simpa using ih
      · have : (j == a) = false := by simp [hj]
        simpa [List.lookup, this] using ih
    · have h1 : (a != k) = true := by simp [ha]
      simp only [List.filter, h1, List.lookup]
      by_cases hj : j = a
      · subst hj; simp [ha]
      · have : (j == a) = false := by simp [hj]
        simp only [this]
        exact ih

/-- New values of the parent for the keys `ks` end their overrides and change nothing else. -/
theorem fold_parent (f : String → Val) : ∀ (ks : List String) (s : ViewState Val),
    (ks.foldl (fun s k => (viewStep (f, s) (.parent k (f k))).2) s).deleted = s.deleted ∧
      ∀ j, (ks.foldl (fun s k => (viewStep (f, s) (.parent k (f k))).2) s).overrides.lookup j =
        if j ∈ ks then none else s.overrides.lookup j
  | [], _ => ⟨rfl, fun j => by simp⟩
  | k :: ks, s => by
    have ih := fold_parent f ks (viewStep (f, s) (.parent k (f k))).2
    refine ⟨ih.1, fun j => ?_⟩
    simp only [List.foldl_cons]
    rw [ih.2]
    simp only [viewStep, lookup_filter, List.mem_cons]
    by_cases h1 : j ∈ ks <;> by_cases h2 : j = k <;> simp [h1, h2]

theorem mem_changedKeys (old new : Nat → Val) (k : String) :
    k ∈ changedKeys P old new ↔ (P.propsObject old).lookup k ≠ (P.propsObject new).lookup k := by
  simp only [changedKeys, List.mem_filter, List.mem_append, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  refine Classical.byContradiction fun hc => h ?_
  simp only [not_or, Prog.propKeys] at hc
  rw [lookup_eq_none_iff.mpr hc.1, lookup_eq_none_iff.mpr hc.2]

theorem passed_eq {old new : Nat → Val} {k : String}
    (h : (P.propsObject old).lookup k = (P.propsObject new).lookup k) :
    P.passed old k = P.passed new k := by simp [Prog.passed, h]

/-- What `deliver` does to a view: the deleted keys stay; the override of a key that the view contains
    ends if the parent passes something new for it; the view is invalidated, or nothing that it contains
    has changed. -/
theorem deliver_view (old new : Nat → Val) (i : Inst) (r : Bool) :
    ((deliver P old new i).views r).st.deleted = (i.views r).st.deleted ∧
      (∀ j, P.excluded r j = false → j ∉ (i.views r).st.deleted →
        ((deliver P old new i).views r).st.overrides.lookup j =
          if (P.propsObject old).lookup j ≠ (P.propsObject new).lookup j then none
          else (i.views r).st.overrides.lookup j) ∧
      (((deliver P old new i).views r).ver = (i.views r).ver + 1 ∨
        ((deliver P old new i).views r = i.views r ∧
          viewKeys (P.excluded r) (P.propKeys old) (i.views r).st =
            viewKeys (P.excluded r) (P.propKeys new) (i.views r).st ∧
          ∀ j, P.excluded r j = false → j ∉ (i.views r).st.deleted →
            (P.propsObject old).lookup j = (P.propsObject new).lookup j)) := by
  have hks : ∀ j, j ∈ ((changedKeys P old new).filter fun k =>
        !P.excluded r k && !(i.views r).st.deleted.contains k) ↔
      (P.propsObject old).lookup j ≠ (P.propsObject new).lookup j ∧ P.excluded r j = false ∧
        j ∉ (i.views r).st.deleted := by
    intro j
    rw [List.mem_filter, mem_changedKeys]
    simp
  simp only [deliver]
  split
  · rename_i h
    have hn : ∀ j, P.excluded r j = false → j ∉ (i.views r).st.deleted →
        (P.propsObject old).lookup j = (P.propsObject new).lookup j := by
      intro j h1 h2
      refine Classical.byContradiction fun hc => ?_
      have := (hks j).mpr ⟨hc, h1, h2⟩
      rw [h.1] at this
      cases this
    exact ⟨rfl, fun j h1 h2 => by simp [hn j h1 h2], .inr ⟨rfl, h.2, hn⟩⟩
  · refine ⟨(fold_parent _ _ _).1, fun j h1 h2 => ?_, .inl rfl⟩
    rw [(fold_parent _ _ _).2]
    by_cases hj : (P.propsObject old).lookup j ≠ (P.propsObject new).lookup j
    · rw [ite_eq_left ((hks j).mpr ⟨hj, h1, h2⟩), ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj ((hks j).mp h).1), ite_eq_right hj]

theorem vget_eq (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) (h1 : P.excluded r k = false)
    (h2 : k ∉ (i.views r).st.deleted) :
    vget P vars i r k = ((i.views r).st.overrides.lookup k).getD (P.passed vars k) := by
  simp [vget, h1, viewGet, h2]

theorem vget_absent (vars : Nat → Val) (i : Inst) (r : Bool) (k : String)
    (h : P.excluded r k = true ∨ k ∈ (i.views r).st.deleted) : vget P vars i r k = .undef := by
  rcases h with h | h
  · simp [vget, h]
  · cases he : P.excluded r k <;> simp [vget, he, viewGet, h, O]

theorem mem_vkeys (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) :
    k ∈ vkeys P vars i r ↔ k ∈ P.propKeys vars ∧ P.excluded r k = false ∧ k ∉ (i.views r).st.deleted :=
  (viewKeys_sublist _ _ _).2 k

/-- Reading a key of a view after the parent has changed: the value that the parent passes if it is new,
    otherwise as before. -/
theorem deliver_vget (old new : Nat → Val) (i : Inst) (r : Bool) (k : String)
    (h1 : P.excluded r k = false) (h2 : k ∉ (i.views r).st.deleted) :
    vget P new (deliver P old new i) r k =
      if (P.propsObject old).lookup k ≠ (P.propsObject new).lookup k then P.passed new k
      else vget P old i r k := by
  have hd := deliver_view (P := P) old new i r
  rw [vget_eq _ _ _ _ h1 (by rw [hd.1]; exact h2), hd.2.1 k h1 h2, vget_eq _ _ _ _ h1 h2]
  by_cases h : (P.propsObject old).lookup k = (P.propsObject new).lookup k
  · simp [h, passed_eq h]
  · simp [h]

/-! ## Progress of an instance -/

/-- Between two states of an instance, each view has been invalidated or is the same. -/
def Adv (P : Prog) (vars : Nat → Val) (i : Inst) (vars' : Nat → Val) (i' : Inst) : Prop :=
  ∀ r, ((i'.views r).ver = (i.views r).ver ∧ SameView P vars i vars' i' r) ∨
    (i.views r).ver < (i'.views r).ver

theorem Adv.of_views {vars : Nat → Val} {i i' : Inst} (h : i'.views = i.views) : Adv P vars i vars i' :=
  fun r => .inl ⟨by rw [h], by simp [vkeys, h], fun k => by simp [vget, h]⟩

theorem Adv.refl (vars : Nat → Val) (i : Inst) : Adv P vars i vars i := .of_views rfl

theorem Adv.trans {v v' v'' : Nat → Val} {i i' i'' : Inst} (h : Adv P v i v' i') (h' : Adv P v' i' v'' i'') :
    Adv P v i v'' i'' := by
  intro r
  rcases h r with ⟨a, b, c⟩ | a <;> rcases h' r with ⟨a', b', c'⟩ | a'
  · exact .inl ⟨a'.trans a, b'.trans b, fun k => (c' k).trans (c k)⟩
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inr (by omega)

theorem deliver_adv (old new : Nat → Val) (i : Inst) : Adv P old i new (deliver P old new i) := by
  intro r
  have hd := deliver_view (P := P) old new i r
  rcases hd.2.2 with h | ⟨h, hk, hl⟩
  · exact .inr (by omega)
  · refine .inl ⟨by rw [h], by simp only [vkeys, h]; exact hk.symm, fun k => ?_⟩
    by_cases h1 : P.excluded r k = false
    · by_cases h2 : k ∈ (i.views r).st.deleted
      · rw [vget_absent _ _ _ _ (.inr h2), vget_absent _ _ _ _ (.inr (by rw [hd.1]; exact h2))]
      · rw [deliver_vget _ _ _ _ _ h1 h2]
        simp [hl k h1 h2]
    · simp only [Bool.not_eq_false] at h1
      rw [vget_absent _ _ _ _ (.inl h1), vget_absent _ _ _ _ (.inl h1)]

theorem viewSet_views (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) (u : Upd) (r' : Bool) :
    (viewSet P vars i r k u).views r' = if r' = r then
      ⟨(viewStep (P.passed vars, (i.views r).st) (.write k (u.eval (vget P vars i r k)))).2, (i.views r).ver + 1⟩
      else i.views r' := by
  simp only [viewSet, setView]

theorem viewSet_adv (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) (u : Upd) :
    Adv P vars i vars (viewSet P vars i r k u) := by
  intro r'
  by_cases h : r' = r
  · subst h
    right
    rw [viewSet_views]
    simp
  · left
    have hv : (viewSet P vars i r k u).views r' = i.views r' := by rw [viewSet_views]; simp [h]
    exact ⟨by rw [hv], by simp only [vkeys, hv], fun j => by simp only [vget, hv]⟩

theorem viewDelete_adv (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) :
    Adv P vars i vars (viewDelete P vars i r k) := by
  simp only [viewDelete]
  split
  · exact .refl _ _
  · intro r'
    by_cases h : r' = r
    · subst h
      right
      simp [setView]
    · left
      have hv : (setView i r ⟨(viewStep (P.passed vars, (i.views r).st) (.delete k)).2, (i.views r).ver + 1⟩).views r' =
        i.views r' := by simp [setView, h]
      exact ⟨by rw [hv], by simp only [vkeys, hv], fun j => by simp only [vget, hv]⟩

theorem runWriter_adv (vars : Nat → Val) (i : Inst) : Adv P vars i vars (runWriter P vars i) := by
  simp only [runWriter]
  split
  · exact .refl _ _
  · split
    · exact .refl _ _
    · exact (viewSet_adv vars i _ _ _).trans (.of_views rfl)

theorem runWriter_props (vars : Nat → Val) (i : Inst) : (runWriter P vars i).props = i.props := by
  simp only [runWriter]
  split
  · rfl
  · split <;> rfl

theorem runWriter_last (vars : Nat → Val) (i : Inst) : (runWriter P vars i).last = i.last := by
  simp only [runWriter]
  split
  · rfl
  · split <;> rfl

theorem viewDelete_props (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) :
    (viewDelete P vars i r k).props = i.props := by simp only [viewDelete]; split <;> rfl

theorem viewDelete_last (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) :
    (viewDelete P vars i r k).last = i.last := by simp only [viewDelete]; split <;> rfl

/-! ## The invariant of the readers -/

/-- What the last run of a reader recorded for an expression is right: the value that it showed is the
    current one, or what it depends on has changed since. -/
def Good (P : Prog) (vars : Nat → Val) (i : Inst) (rd : Read) (p : Dep × Val) : Prop :=
  match rd.side with
  | none => p.1 = .v p.2
  | some r => ∃ n, p.1 = .ver n ∧ n ≤ (i.views r).ver ∧ (n = (i.views r).ver → p.2 = readVal P vars i rd)

theorem readDep_side (vars : Nat → Val) (i : Inst) (rd : Read) :
    readDep P vars i rd = match rd.side with
      | none => .v (readVal P vars i rd)
      | some r => .ver (i.views r).ver := by cases rd <;> rfl

theorem good_now (vars : Nat → Val) (i : Inst) (rd : Read) :
    Good P vars i rd (readDep P vars i rd, readVal P vars i rd) := by
  unfold Good
  rw [readDep_side]
  cases rd.side with
  | none => rfl
  | some r => exact ⟨_, rfl, Nat.le_refl _, fun _ => rfl⟩

theorem Good.adv {vars vars' : Nat → Val} {i i' : Inst} {rd : Read} {p : Dep × Val}
    (h : Good P vars i rd p) (ha : Adv P vars i vars' i') : Good P vars' i' rd p := by
  unfold Good at h ⊢
  cases hs : rd.side with
  | none => simpa [hs] using h
  | some r =>
    simp only [hs] at h ⊢
    obtain ⟨n, h1, h2, h3⟩ := h
    rcases ha r with ⟨hv, hsv⟩ | hv
    · exact ⟨n, h1, by omega, fun he => (h3 (by omega)).trans (readVal_view hsv hs).symm⟩
    · exact ⟨n, h1, by omega, fun he => by omega⟩

/-- An expression whose dependency has not changed has the value of the last run. -/
theorem Good.val {vars : Nat → Val} {i : Inst} {rd : Read} {p : Dep × Val} (h : Good P vars i rd p)
    (hd : p.1 = readDep P vars i rd) : p.2 = readVal P vars i rd := by
  unfold Good at h
  rw [readDep_side] at hd
  cases hs : rd.side with
  | none => simp only [hs] at h hd; rw [h] at hd; exact Dep.v.inj hd
  | some r =>
    simp only [hs] at h hd
    obtain ⟨n, h1, _, h3⟩ := h
    rw [h1] at hd
    exact h3 (Dep.ver.inj hd)

/-- The invariant of an instance. -/
def InstInv (P : Prog) (vars : Nat → Val) (i : Inst) : Prop :=
  ∀ n f, i.last n = some f → ∀ rd, Good P vars i rd (f rd)

theorem InstInv.adv {vars vars' : Nat → Val} {i i' : Inst} (h : InstInv P vars i) (hl : i'.last = i.last)
    (ha : Adv P vars i vars' i') : InstInv P vars' i' :=
  fun n f hf rd => (h n f (hl ▸ hf) rd).adv ha

/-! ## Flushes of the child -/

theorem readVal_last (vars : Nat → Val) (i : Inst) (l : Nat → Option (Read → Dep × Val)) (rd : Read) :
    readVal P vars { i with last := l } rd = readVal P vars i rd := by cases rd <;> rfl

theorem readDep_last (vars : Nat → Val) (i : Inst) (l : Nat → Option (Read → Dep × Val)) (rd : Read) :
    readDep P vars { i with last := l } rd = readDep P vars i rd := by cases rd <;> rfl

/-- The part of the instance that a run of a reader does not change. -/
def SameCore (i i' : Inst) : Prop := i'.props = i.props ∧ i'.views = i.views ∧ i'.wlast = i.wlast

theorem SameCore.readVal {vars : Nat → Val} {i i' : Inst} (h : SameCore i i') (rd : Read) :
    readVal P vars i' rd = readVal P vars i rd := by
  obtain ⟨h1, h2, h3⟩ := h
  cases i; cases i'
  simp only at h1 h2 h3
  subst h1 h2 h3
  cases rd <;> rfl

theorem SameCore.readDep {vars : Nat → Val} {i i' : Inst} (h : SameCore i i') (rd : Read) :
    readDep P vars i' rd = readDep P vars i rd := by
  obtain ⟨h1, h2, h3⟩ := h
  cases i; cases i'
  simp only at h1 h2 h3
  subst h1 h2 h3
  cases rd <;> rfl

theorem visit_core (vars : Nat → Val) (s : Inst × List Ev) (e : Reader × Nat) :
    SameCore s.1 (visit P vars s e).1 := by
  simp only [visit]; split <;> exact ⟨rfl, rfl, rfl⟩

theorem visits_core (vars : Nat → Val) : ∀ (l : List (Reader × Nat)) (s : Inst × List Ev),
    SameCore s.1 (l.foldl (visit P vars) s).1
  | [], _ => ⟨rfl, rfl, rfl⟩
  | e :: l, s => by
    have h1 := visit_core (P := P) vars s e
    have h2 := visits_core vars l (visit P vars s e)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Reader `e` has run, and what it shows is current. -/
def Current (P : Prog) (vars : Nat → Val) (i : Inst) (e : Reader × Nat) : Prop :=
  ∃ f, i.last e.2 = some f ∧ ∀ rd ∈ e.1.reads, (f rd).2 = readVal P vars i rd

theorem visit_inv {vars : Nat → Val} {s : Inst × List Ev} (h : InstInv P vars s.1) (e : Reader × Nat) :
    InstInv P vars (visit P vars s e).1 := by
  simp only [visit]
  split
  · intro n f hf rd
    refine Good.adv (i := s.1) ?_ (.of_views rfl)
    simp only [upd] at hf
    split at hf
    · cases hf; exact good_now _ _ _
    · exact h n f hf rd
  · exact h

theorem visit_current {vars : Nat → Val} {s : Inst × List Ev} (h : InstInv P vars s.1) (e : Reader × Nat) :
    Current P vars (visit P vars s e).1 e := by
  by_cases hs : stale P vars s.1 e.2 e.1 = true
  · refine ⟨fun rd => (readDep P vars s.1 rd, readVal P vars s.1 rd), by simp [visit, hs, upd], fun rd _ => ?_⟩
    simp only [visit, hs, ↓reduceIte, readVal_last]
  · have hv : visit P vars s e = s := by simp [visit, hs]
    rw [hv]
    simp only [stale] at hs
    cases hl : s.1.last e.2 with
    | none => simp [hl] at hs
    | some f =>
      simp only [hl, List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Decidable.not_not] at hs
      exact ⟨f, hl, fun rd hr => (h _ f hl rd).val (hs rd hr)⟩

theorem visit_keeps {vars : Nat → Val} {s : Inst × List Ev} {e e' : Reader × Nat}
    (h : Current P vars s.1 e) : Current P vars (visit P vars s e').1 e := by
  obtain ⟨f, hf, hc⟩ := h
  simp only [visit]
  split
  · by_cases he : e.2 = e'.2
    · exact ⟨fun rd => (readDep P vars s.1 rd, readVal P vars s.1 rd), by simp [upd, he],
        fun rd _ => by simp only [readVal_last]⟩
    · exact ⟨f, by simp [upd, he, hf], fun rd hr => by rw [readVal_last]; exact hc rd hr⟩
  · exact ⟨f, hf, hc⟩

theorem visits_inv {vars : Nat → Val} : ∀ (l : List (Reader × Nat)) (s : Inst × List Ev),
    InstInv P vars s.1 → InstInv P vars (l.foldl (visit P vars) s).1
  | [], _, h => h
  | e :: l, _, h => visits_inv l _ (visit_inv h e)

theorem visits_keep {vars : Nat → Val} {e : Reader × Nat} : ∀ (l : List (Reader × Nat)) (s : Inst × List Ev),
    Current P vars s.1 e → Current P vars (l.foldl (visit P vars) s).1 e
  | [], _, h => h
  | _ :: l, _, h => visits_keep l _ (visit_keeps h)

theorem visits_current {vars : Nat → Val} : ∀ (l : List (Reader × Nat)) (s : Inst × List Ev),
    InstInv P vars s.1 → ∀ e ∈ l, Current P vars (l.foldl (visit P vars) s).1 e
  | [], _, _, _, he => by cases he
  | e' :: l, s, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact visits_keep l _ (visit_current h e)
    · exact visits_current l _ (visit_inv h e') e he

theorem visit_last_ne {vars : Nat → Val} {s : Inst × List Ev} {e : Reader × Nat} {n : Nat} (h : n ≠ e.2) :
    (visit P vars s e).1.last n = s.1.last n := by
  simp only [visit]; split <;> simp [upd, h]

theorem stale_visit {vars : Nat → Val} {s : Inst × List Ev} {e : Reader × Nat} {n : Nat} (r : Reader)
    (h : n ≠ e.2) : stale P vars (visit P vars s e).1 n r = stale P vars s.1 n r := by
  simp only [stale, visit_last_ne h, (visit_core vars s e).readDep]

/-- The readers that a flush runs, each at most once: those that must run when the flush reaches the
    readers, with the current values. -/
theorem visits_log (vars : Nat → Val) : ∀ (l : List (Reader × Nat)) (s : Inst × List Ev),
    (l.map (·.2)).Nodup →
    (l.foldl (visit P vars) s).2 = s.2 ++ (l.filter fun e => stale P vars s.1 e.2 e.1).map fun e =>
      .run e.2 (e.1.reads.map (readVal P vars s.1))
  | [], s, _ => by simp
  | e :: l, s, hn => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rw [List.foldl_cons, visits_log vars l _ hn.2]
    have hf : (l.filter fun e' => stale P vars (visit P vars s e).1 e'.2 e'.1) =
        l.filter fun e' => stale P vars s.1 e'.2 e'.1 :=
      List.filter_congr fun e' he' => stale_visit e'.1 (hn.1 e' he')
    have hr : ∀ e' : Reader × Nat, e'.1.reads.map (readVal P vars (visit P vars s e).1) =
        e'.1.reads.map (readVal P vars s.1) := fun e' =>
      List.map_congr_left fun rd _ => (visit_core vars s e).readVal rd
    rw [hf]
    simp only [hr]
    by_cases hs : stale P vars s.1 e.2 e.1 = true
    · simp [visit, hs]
    · simp [visit, hs]

theorem readers_nodup : ((readers P).map (·.2)).Nodup := by
  have : ∀ (l : List Reader) (k : Nat), ((l.zipIdx k).map (·.2)) = List.range' k l.length := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons a l ih => intro k; simp [List.zipIdx_cons, ih, List.range'_succ]
  rw [readers, this]
  exact List.nodup_range'

/-- Step 5 of CreateLegacyProp does not change the value of a prop. -/
theorem clear_propVal (vars : Nat → Val) (i : Inst) (x n : String) (h : P.propOf x = some n) :
    propVal P vars (clearFallbacks P vars i) x n = propVal P vars i x n := by
  simp only [propVal, clearFallbacks, h]
  cases hu : isUndefined O (P.passed vars n) <;> cases P.comp.runes <;>
    simp [propGet, hu]

theorem clear_readVal (vars : Nat → Val) (i : Inst) (rd : Read) :
    readVal P vars (clearFallbacks P vars i) rd = readVal P vars i rd := by
  cases rd with
  | name x =>
    simp only [readVal, nameVal]
    cases h : P.propOf x with
    | none => rfl
    | some n => exact clear_propVal vars i x n h
  | _ => rfl

theorem flushInst_vars_adv (vars : Nat → Val) (i : Inst) : Adv P vars i vars (flushInst P vars i).1 := by
  refine (runWriter_adv vars i).trans (.of_views ?_)
  exact (visits_core vars (readers P) (runWriter P vars i, [])).2.1

theorem flushInst_inv {vars : Nat → Val} {i : Inst} (h : InstInv P vars i) :
    InstInv P vars (flushInst P vars i).1 := by
  have h1 : InstInv P vars (runWriter P vars i) := h.adv (runWriter_last _ _) (runWriter_adv _ _)
  exact (visits_inv (readers P) (runWriter P vars i, []) h1).adv rfl (.of_views rfl)

/-- **A flush shows the current values**: after a flush of the child, every reader shows the value that
    each of its expressions has now. -/
theorem flushInst_current {vars : Nat → Val} {i : Inst} (h : InstInv P vars i) (e : Reader × Nat)
    (he : e ∈ readers P) : Current P vars (flushInst P vars i).1 e := by
  have h1 : InstInv P vars (runWriter P vars i) := h.adv (runWriter_last _ _) (runWriter_adv _ _)
  obtain ⟨f, hf, hc⟩ := visits_current (readers P) (runWriter P vars i, []) h1 e he
  exact ⟨f, hf, fun rd hr => (hc rd hr).trans (clear_readVal vars _ rd).symm⟩

/-- **The runs of a flush**: reader `n` runs exactly if it must when the flush reaches the readers, and
    logs the current values. -/
theorem mem_flushInst (vars : Nat → Val) (i : Inst) (n : Nat) (vs : List Val) :
    Ev.run n vs ∈ (flushInst P vars i).2 ↔ ∃ r, (r, n) ∈ readers P ∧
      stale P vars (runWriter P vars i) n r = true ∧
      vs = r.reads.map (readVal P vars (runWriter P vars i)) := by
  simp only [flushInst, visits_log vars (readers P) _ readers_nodup, List.nil_append, List.mem_map,
    List.mem_filter, Ev.run.injEq]
  constructor
  · rintro ⟨⟨r, m⟩, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨r, h1, h2, rfl⟩
  · rintro ⟨r, h1, h2, rfl⟩; exact ⟨(r, n), ⟨h1, h2⟩, rfl, rfl⟩

/-- A reader of a view that has been invalidated since a state in which its invariant held must run. -/
theorem stale_of_lt {vars vars' : Nat → Val} {i i' : Inst} (h : InstInv P vars i) (hl : i'.last = i.last)
    {r : Bool} (hv : (i.views r).ver < (i'.views r).ver) {n : Nat} {e : Reader} {rd : Read}
    (hr : rd ∈ e.reads) (hs : rd.side = some r) : stale P vars' i' n e = true := by
  simp only [stale, hl]
  cases hf : i.last n with
  | none => rfl
  | some f =>
    simp only [List.any_eq_true, decide_eq_true_eq]
    refine ⟨rd, hr, fun he => ?_⟩
    have hg := h n f hf rd
    simp only [Good, hs] at hg
    obtain ⟨m, h1, h2, _⟩ := hg
    rw [h1, readDep_side, hs] at he
    have := Dep.ver.inj he
    omega

/-! ## Whole states -/

/-- The state after a flush, in which only the child instance and the log are of interest. -/
theorem parentVisits_eq : ∀ (l : List Nat) (st : St),
    (l.foldl visitParent st).vars = st.vars ∧ (l.foldl visitParent st).inst = st.inst
  | [], _ => ⟨rfl, rfl⟩
  | x :: l, st => by
    have h : (visitParent st x).vars = st.vars ∧ (visitParent st x).inst = st.inst := by
      simp only [visitParent]; split <;> exact ⟨rfl, rfl⟩
    have ih := parentVisits_eq l (visitParent st x)
    exact ⟨ih.1.trans h.1, ih.2.trans h.2⟩

theorem flush_vars (st : St) : (flush P st).vars = st.vars := by
  simp only [flush, (parentVisits_eq _ _).1]
  cases st.inst <;> rfl

theorem flush_inst (st : St) : (flush P st).inst = st.inst.map fun i => (flushInst P st.vars i).1 := by
  simp only [flush, (parentVisits_eq _ _).2]
  cases h : st.inst <;> simp [h]

theorem parentVisits_log : ∀ (l : List Nat) (st : St),
    ∃ m, (l.foldl visitParent st).log = st.log ++ m ∧ ∀ e ∈ m, ∃ x v, e = .prun x v
  | [], _ => ⟨[], by simp, by simp⟩
  | x :: l, st => by
    obtain ⟨m, hm, hp⟩ := parentVisits_log l (visitParent st x)
    simp only [List.foldl_cons, hm]
    simp only [visitParent]
    split
    · exact ⟨m, rfl, hp⟩
    · refine ⟨.prun x (st.vars x) :: m, by simp, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, _, rfl⟩
      · exact hp e he

/-- The runs of the child that a flush adds to the log. -/
theorem flush_log {st : St} {i : Inst} (h : st.inst = some i) :
    ∃ m, (flush P st).log = st.log ++ (flushInst P st.vars i).2 ++ m ∧ ∀ e ∈ m, ∃ x v, e = .prun x v := by
  simp only [flush, h]
  exact parentVisits_log _ _

/-- The reader of the parent shows the current value of the binding after a flush. -/
theorem flush_parent (st : St) {x : Nat} (hx : x ∈ P.watch) : (flush P st).plast x = some (st.vars x) := by
  have hstep : ∀ (st : St) (y : Nat), (visitParent st y).plast y = some (st.vars y) := by
    intro st y; simp only [visitParent]; split
    · assumption
    · simp [upd]
  have hvars : ∀ (st : St) (y : Nat), (visitParent st y).vars = st.vars := by
    intro st y; simp only [visitParent]; split <;> rfl
  have hkeep : ∀ (st : St) (y : Nat), st.plast x = some (st.vars x) →
      (visitParent st y).plast x = some (st.vars x) := by
    intro st y h; simp only [visitParent]; split
    · exact h
    · by_cases hy : x = y
      · subst hy; simp [upd]
      · simp [upd, hy, h]
  have hall : ∀ (l : List Nat) (st : St), st.plast x = some (st.vars x) →
      (l.foldl visitParent st).plast x = some (st.vars x) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons y l ih => intro st h; rw [List.foldl_cons, ih _ (by rw [hvars]; exact hkeep st y h), hvars]
  have hmain : ∀ (l : List Nat) (st : St), x ∈ l → (l.foldl visitParent st).plast x = some (st.vars x) := by
    intro l
    induction l with
    | nil => intro st h; cases h
    | cons y l ih =>
      intro st h
      by_cases hy : x = y
      · subst hy; rw [List.foldl_cons, hall l _ (by rw [hvars]; exact hstep st x), hvars]
      · rw [List.foldl_cons, ih _ (by simpa [hy] using h), hvars]
  simp only [flush]
  rw [hmain _ _ hx]
  cases st.inst <;> rfl

/-- The invariant of a state. -/
def StInv (P : Prog) (st : St) : Prop := ∀ i, st.inst = some i → InstInv P st.vars i

theorem setVar_inv {st : St} (h : StInv P st) (x : Nat) (v : Val) : StInv P (setVar P st x v) := by
  intro i' hi'
  simp only [setVar, Option.map_eq_some_iff] at hi'
  obtain ⟨i, hi, rfl⟩ := hi'
  exact (h i hi).adv rfl (deliver_adv _ _ _)

theorem setVars_inv {α : Type} (g : α → Nat) (v : α → Val) : ∀ (l : List α) (st : St), StInv P st →
    StInv P (l.foldl (fun s e => setVar P s (g e) (v e)) st)
  | [], _, h => h
  | _ :: l, _, h => setVars_inv g v l _ (setVar_inv h _ _)

theorem assignProp_inv {st : St} (h : StInv P st) (x n : String) (v : Val) :
    StInv P (assignProp P st x n v) := by
  simp only [assignProp]
  split
  · exact setVar_inv h _ _
  · intro i' hi'
    simp only [Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact (h i hi).adv rfl (.of_views rfl)

theorem flush_inv {st : St} (h : StInv P st) : StInv P (flush P st) := by
  intro i' hi'
  rw [flush_inst, Option.map_eq_some_iff] at hi'
  obtain ⟨i, hi, rfl⟩ := hi'
  rw [flush_vars]
  exact flushInst_inv (h i hi)

theorem create_inv (st : St) : StInv P (create P st) := by
  refine setVars_inv _ _ _ _ ?_
  intro i hi
  simp only [Option.some.injEq] at hi
  subst hi
  refine visits_inv (readers P) (runWriter P _ _, []) ?_
  refine InstInv.adv (i := (newInst P st.vars).2) ?_ (runWriter_last _ _) (runWriter_adv _ _)
  intro n f hf
  simp [newInst] at hf

theorem destroy_inst (st : St) : (destroy P st).inst = none := by
  have : ∀ (l : List (String × Nat)) (st : St), st.inst = none →
      (l.foldl (fun s e => setVar P s e.2 .null) st).inst = none := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons e l ih => intro st h; exact ih _ (by simp [setVar, h])
  exact this _ _ rfl

/-- Every operation preserves the invariant. -/
theorem step_inv {st : St} (h : StInv P st) (op : Op) : StInv P (step P st op) := by
  cases op with
  | write x v => exact setVar_inv h x v
  | assign x v =>
    simp only [step]
    split
    · exact assignProp_inv h _ _ _
    · exact h
  | vset r k u =>
    intro i' hi'
    simp only [step, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact (h i hi).adv rfl (viewSet_adv _ _ _ _ _)
  | vdel r k =>
    intro i' hi'
    simp only [step, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact (h i hi).adv (viewDelete_last _ _ _ _) (viewDelete_adv _ _ _ _)
  | iget n => simp only [step]; split <;> exact h
  | ihas n => exact h
  | iset n v =>
    simp only [step]
    split
    · simp only [instSet]
      split
      · exact flush_inv (assignProp_inv h _ _ _)
      · exact h
    · exact h
  | dom => simp only [step]; split <;> exact h
  | toggle =>
    simp only [step]
    refine flush_inv ?_
    split
    · intro i hi; rw [destroy_inst] at hi; cases hi
    · exact create_inv st
  | flush => exact flush_inv h

theorem steps_append (st : St) (a b : List Op) : steps P st (a ++ b) = steps P (steps P st a) b := by
  simp [steps]

theorem steps_inv : ∀ (ops : List Op) {st : St}, StInv P st → StInv P (steps P st ops)
  | [], _, h => h
  | op :: ops, _, h => steps_inv ops (step_inv h op)

/-- The invariant holds in every state that the program reaches. -/
theorem exec_inv (ops : List Op) : StInv P (exec P ops) := steps_inv ops (flush_inv (create_inv _))

end SvelteLegacy.Pkg91AnnexBLegacy08
