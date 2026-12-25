/-
  Annex D.1, package 05-derived-effects-05: the behavior of a derived variable on the machine of
  `Pkg05DerivedEffects05Machine.lean`: laziness, memoization, reactivity and assignment, for a derived with any
  function in any state of any history. The theorems about destructured variables and derived fields apply them.

  Clause references: sec-derived-runtime-client, sec-evaluatederived, sec-derived-override, sec-assignderived,
  sec-initializederiveddeclarator.
-/
import SvelteReactivity.Pkg05DerivedEffects05Update
import SvelteReactivity.Pkg05DerivedEffects05Lang

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-! ### Sequences -/

theorem exec_bind (up : Nat → St → St) (m : Mode) (f : Cmp → Code) : ∀ (c : Code) (st : St) (acc : List (Dep Cmp)),
    exec up m (c.bind f) st acc = exec up m (f (exec up m c st acc).res) (exec up m c st acc).st (exec up m c st acc).acc
  | .ret _, _, _ => rfl
  | .throw _, _, _ => rfl
  | .peek k, st, acc => exec_bind up m f (k st.host) st acc
  | .poke _ c, _, acc => exec_bind up m f c _ acc
  | .get _ _ k, _, _ => exec_bind up m f (k _) _ _
  | .set _ _ k, _, _ => by
    simp only [Code.bind, exec]; split
    · exact exec_bind up m f (k _) _ _
    · exact exec_bind up m f (k _) _ _
  | .assign _ _ k, _, _ => exec_bind up m f (k _) _ _
  | .mkSrc _ _ k, _, _ => by
    simp only [Code.bind, exec]; split
    · exact exec_bind up m f (k _) _ _
    · exact exec_bind up m f (k _) _ _
  | .mkDer _ _ _ k, _, _ => by
    simp only [Code.bind, exec]; split
    · exact exec_bind up m f (k _) _ _
    · exact exec_bind up m f (k _) _ _

/-- A sequence whose first part completes with a value. -/
theorem exec_then_ok {up : Nat → St → St} {m : Mode} {c : Code} {f : Val → Code} {st : St} {acc : List (Dep Cmp)} {v : Val}
    (h : (exec up m c st acc).res = .ok v) :
    exec up m (c.then f) st acc = exec up m (f v) (exec up m c st acc).st (exec up m c st acc).acc := by
  unfold Code.then; rw [exec_bind, h]

/-- A sequence whose first part throws. -/
theorem exec_then_error {up : Nat → St → St} {m : Mode} {c : Code} {f : Val → Code} {st : St} {acc : List (Dep Cmp)} {x : Val}
    (h : (exec up m c st acc).res = .error x) :
    exec up m (c.then f) st acc = ⟨(exec up m c st acc).st, .error x, (exec up m c st acc).acc⟩ := by
  unfold Code.then; rw [exec_bind, h]; rfl

/-! ### Laziness -/

/-- **An evaluated derived was read or assigned** (derived.lazy). -/
theorem evaluated_was_read {st : St} (hi : Inv st) (k : Nat) (h : 0 < st.d.runs k) : 0 < st.rd k ∨ 0 < st.asn k := hi.why k h

/-- **The first read evaluates the function, in the state of the read** (derived.lazy, derived.lazy.expression): the
  function of a derived that was never evaluated is called once, in the state `st` (with this read counted), so
  with the host state that the program has at that time; the read completes as the function does, and the host
  state after it is the one that the function leaves. -/
theorem first_read {st : St} (hi : Inv st) (k : Nat) (h : st.d.runs k = 0) :
    let o := exec (upBelow k) (.derived k) (st.fn k) { st with rd := fset st.rd k (st.rd k + 1) } []
    (readSt k st).d.cur (.der k) = o.res ∧ (readSt k st).host = o.st.host ∧ (readSt k st).d.runs k = 1 := by
  obtain ⟨_, _, _, ho⟩ := read_ok k hi
  have hn : st.d.dval k = none := (hi.noneIff k).2 h
  cases ho with
  | kept _ h1 _ => exact absurd hn h1
  | evaluated s _ _ hs _ hst _ =>
    have := hs hn
    subst this
    exact ⟨by simp only [XM.DS.cur]; rw [hst.dval]; rfl, hst.host, by rw [hst.runs]; show st.d.runs k + 1 = 1; omega⟩

/-! ### Memoization and reactivity -/

/-- Between two states, no dependency that derived `k` had in the first one changed. -/
def Unchanged (k : Nat) (a b : St) : Prop := ∀ e ∈ a.d.deps k, b.d.curVer e.sig = a.d.curVer e.sig

/-- **Memoization**: from a state in which `k` is up to date (as after a read), whatever the program does, if no
  dependency of `k` changed then the function of `k` was not called; and if `k` was not assigned, it has the same
  value. -/
theorem memo {k : Nat} {a b : St} (hf : XM.fresh a.d (.der k)) (hg : Grows a b) (hu : Unchanged k a b) :
    b.d.runs k = a.d.runs k ∧ (b.asn k = a.asn k → b.d.cur (.der k) = a.d.cur (.der k)) := by
  rcases hg.der k with h | h
  · exact ⟨h.runs, fun ha => by simp only [XM.DS.cur]; rw [(h.val ha).1]⟩
  · exfalso
    rw [XM.fresh_der] at hf
    rcases h.why with hw | ⟨e, he, hw⟩
    · rw [hw] at hf; cases hf.1
    · have := hu e he; have := (hf.2.2 e he).1; omega

/-- **Reactivity**: if a dependency that `k` had when it was up to date has changed at a later time at which `k` is
  up to date again (as after a read), then its function was called in between, and an assigned value does not
  remain. -/
theorem changed_reruns {k : Nat} {a b : St} (hg : Grows a b) (ha : XM.fresh a.d (.der k)) (hb : XM.fresh b.d (.der k))
    (hch : ∃ e ∈ a.d.deps k, b.d.curVer e.sig ≠ a.d.curVer e.sig) :
    a.d.runs k < b.d.runs k ∧ (b.asn k = a.asn k → b.d.asg k = false) := by
  obtain ⟨e, he, hne⟩ := hch
  rcases hg.der k with h | h
  · exfalso
    rw [XM.fresh_der] at ha hb
    have h1 := (hb.2.2 e (h.deps ▸ he)).1
    have h2 := (ha.2.2 e he).1
    exact hne (h1.trans h2.symm)
  · exact ⟨h.runs, h.asg⟩

/-- **A read returns the current value** (if the numbering is topological): after a read of `k`, unless `k` holds an assigned value, its value is a
  completion of its function on the current values of all signals that this completion reads (which are up to
  date and are its dependencies). -/
theorem read_current {st : St} (hi : Inv st) (k : Nat) (ha : (readSt k st).d.asg k = false) (hr : (readSt k st).bad = false) :
    Poss (readSt k st).d.cur (fun s => In ((readSt k st).d.deps k) s ∧ XM.fresh (readSt k st).d s) ((readSt k st).fn k)
      ((readSt k st).d.cur (.der k)) := by
  obtain ⟨_, b, c, _⟩ := read_ok k hi
  obtain ⟨r, h1, h2⟩ := consistent b c ha hr
  rw [fresh_cur c] at h1; cases h1; exact h2

/-- **At most one evaluation per change**: any number of reads of any deriveds, in any order, without a write in
  between, evaluate a derived at most once, whatever happened before. -/
theorem reads_once {st : St} (hi : Inv st) (ks : List Nat) (k : Nat) :
    (readAll ks st).d.runs k ≤ st.d.runs k + 1 := by
  obtain ⟨n, a, _, _⟩ := readAll_ok ks hi
  rcases a.once k with h | h
  · rw [h.runs]; exact Nat.le_succ _
  · exact Nat.le_of_eq h.1

/-- A write of another value to a state variable changes it (sec-internalset). -/
theorem set_changes {st : St} (hi : Inv st) (i : Nat) (v : Val) (h : strictEq v (st.d.sval i) = false) :
    (XM.setS store i v st.d).curVer (.src i) ≠ st.d.curVer (.src i) := by
  have := hi.sverLe i
  simp [XM.setS, XM.XGraph.srcEquals, store, h, XM.DS.curVer]; omega

/-! ### Assignment -/

/-- The state after AssignDerived(k, v) (sec-assignderived) by code outside deriveds. -/
def assignSt (k : Nat) (v : Val) (st : St) : St := (assignD upd .none k v st []).st

/-- The state in which AssignDerived compares: `k` is up to date (step 2). -/
def broughtUp (k : Nat) (st : St) : St := upd k { st with asn := fset st.asn k (st.asn k + 1) }

theorem broughtUp_ok (k : Nat) {st : St} (hi : Inv st) :
    Grows st (broughtUp k st) ∧ Inv (broughtUp k st) ∧ XM.fresh (broughtUp k st).d (.der k) ∧
      Eval (k + 1) { st with asn := fset st.asn k (st.asn k + 1) } (broughtUp k st) := by
  obtain ⟨g, i⟩ := asn_grows st k hi
  obtain ⟨a, b, c⟩ := upd_ok k _ i (.inr (by simp))
  exact ⟨g.trans a.toGrows, b, c, a⟩

theorem assign_eq {k : Nat} {st : St} (hl : st.lets k = true) (v : Val) :
    assignSt k v st = { broughtUp k st with d := XM.assignStep store (broughtUp k st).d k v } := by
  simp [assignSt, assignD, hl, Mode.isDer, broughtUp]

/-- An assignment by any code outside deriveds (an event handler or an effect) is `assignSt`, and its value is the
  assigned one. -/
theorem assign_run {m : Mode} (hm : m.isDer = false) {k : Nat} {st : St} (hl : st.lets k = true) (v : Val) (acc : List (Dep Cmp)) :
    assignD upd m k v st acc = ⟨assignSt k v st, .ok v, acc⟩ := by
  rw [assign_eq hl]; simp [assignD, hl, hm, broughtUp]

/-- A derived is up to date after its value was replaced, as are the others that do not depend on it. -/
theorem ovr_fresh {d : XM.DS Val Val Unit} {k : Nat} (v : Val) (h : XM.fresh d (.der k)) : XM.fresh (XM.ovr d k v) (.der k) := by
  have key : ∀ m, m < k → XM.fresh d (.der m) → XM.fresh (XM.ovr d k v) (.der m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm h
      rw [XM.fresh_der] at h ⊢
      refine ⟨by simpa [XM.ovr, fset, Nat.ne_of_lt hm] using h.1, h.2.1, fun e he => ?_⟩
      obtain ⟨h1, h2⟩ := h.2.2 e he
      refine ⟨?_, fun j hj => ?_⟩
      · rw [← h1]
        cases hs : e.sig with
        | src i => rfl
        | der j => obtain ⟨hjm, _⟩ := h2 j hs; simp [XM.DS.curVer, XM.ovr, fset, Nat.ne_of_lt (show j < k by omega)]
      · obtain ⟨hjm, hjf⟩ := h2 j hj
        exact ⟨hjm, ih j hjm (by omega) hjf⟩
  rw [XM.fresh_der] at h ⊢
  refine ⟨by simp [XM.ovr], h.2.1, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2 e he
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← h1]
    cases hs : e.sig with
    | src i => rfl
    | der j => obtain ⟨hjk, _⟩ := h2 j hs; simp [XM.DS.curVer, XM.ovr, fset, Nat.ne_of_lt hjk]
  · obtain ⟨hjk, hjf⟩ := h2 j hj
    exact ⟨hjk, key j hjk hjf⟩

/-- **An assignment overrides the value** (derived.override, derived.override.stale): after `k = v`, a read of `k`
  returns `v`, without an evaluation, whatever `k` held before, whether it was up to date, and whether it was
  ever evaluated. -/
theorem assign_read {st : St} (hi : Inv st) {k : Nat} (hl : st.lets k = true) (v : Val) :
    Inv (assignSt k v st) ∧ Grows st (assignSt k v st) ∧ XM.fresh (assignSt k v st).d (.der k) ∧
      (assignSt k v st).d.cur (.der k) = .ok v ∧
      (readSt k (assignSt k v st)).d.cur (.der k) = .ok v ∧
      (readSt k (assignSt k v st)).d.runs k = (assignSt k v st).d.runs k := by
  have post := assignD_ok (m := .none) (fun j _ => upd_ok j) (Pre.start hi) k v
  obtain ⟨_, _, hf, _⟩ := broughtUp_ok k hi
  have hfr : XM.fresh (assignSt k v st).d (.der k) ∧ (assignSt k v st).d.cur (.der k) = .ok v := by
    rw [assign_eq hl]
    rcases assignStep_cases (broughtUp k st).d k v with ⟨h, h'⟩ | ⟨h, _⟩
    · dsimp only; rw [h]; exact ⟨hf, by simp [XM.DS.cur, h']⟩
    · dsimp only; rw [h]; exact ⟨ovr_fresh v hf, by simp [XM.DS.cur, XM.ovr]⟩
  have hr : readSt k (assignSt k v st) = { assignSt k v st with rd := fset (assignSt k v st).rd k ((assignSt k v st).rd k + 1) } :=
    upd_fresh k _ hfr.1
  exact ⟨post.inv, post.grows, hfr.1, hfr.2, by rw [hr]; exact hfr.2, by rw [hr]⟩

/-- **An assigned value holds until a dependency changes** (sec-derived-override): whatever the program does after
  `k = v`, as long as no dependency of `k` changes and `k` is not assigned again, `k` holds `v` and is not
  evaluated. The dependencies are those of its last evaluation, which the assignment itself makes if `k` was not
  up to date. -/
theorem assign_holds {st b : St} (hi : Inv st) {k : Nat} (hl : st.lets k = true) (v : Val) (hg : Grows (assignSt k v st) b)
    (hu : Unchanged k (assignSt k v st) b) (ha : b.asn k = (assignSt k v st).asn k) :
    b.d.cur (.der k) = .ok v ∧ b.d.runs k = (assignSt k v st).d.runs k := by
  obtain ⟨_, _, hf, hv, _⟩ := assign_read hi hl v
  obtain ⟨h1, h2⟩ := memo hf hg hu
  exact ⟨(h2 ha).trans hv, h1⟩

/-- **After a change of a dependency the assigned value is discarded** (derived.override.reset). -/
theorem assign_reset {st b : St} (hi : Inv st) {k : Nat} (hl : st.lets k = true) (v : Val) (hg : Grows (assignSt k v st) b)
    (hb : XM.fresh b.d (.der k)) (ha : b.asn k = (assignSt k v st).asn k)
    (hch : ∃ e ∈ (assignSt k v st).d.deps k, b.d.curVer e.sig ≠ (assignSt k v st).d.curVer e.sig) :
    (assignSt k v st).d.runs k < b.d.runs k ∧ b.d.asg k = false := by
  obtain ⟨_, _, hf, _⟩ := assign_read hi hl v
  obtain ⟨h1, h2⟩ := changed_reruns hg hf hb hch
  exact ⟨h1, h2 ha⟩

/-- **An assignment notifies exactly if the value is another one** (derived.override): `k` gets a new version, so
  that every reaction that depends on it runs again, if and only if `v` is not strictly equal to the up-to-date
  value of `k`. -/
theorem assign_notifies {st : St} (hi : Inv st) {k : Nat} (hl : st.lets k = true) (v : Val) :
    (assignSt k v st).d.dver k ≠ (broughtUp k st).d.dver k ↔ ¬ ∃ w, (broughtUp k st).d.cur (.der k) = .ok w ∧ strictEq v w = true := by
  obtain ⟨_, i, hf, _⟩ := broughtUp_ok k hi
  have hc := fresh_cur hf
  rw [assign_eq hl]
  unfold XM.assignStep
  dsimp only
  have hle := i.dverLe k
  rw [hc]
  split
  · rename_i w hw
    have hw := Option.some.inj hw
    by_cases h : strictEq v w = true
    · rw [ite_eq_left (show store.strictEq v w = true from h)]
      exact ⟨fun h' => absurd rfl h', fun h' => absurd ⟨w, hw, h⟩ h'⟩
    · rw [ite_eq_right (show ¬ store.strictEq v w = true from h)]
      refine ⟨fun _ => ?_, fun _ => by simp [XM.ovr]; omega⟩
      rintro ⟨w', h1, h2⟩
      rw [hw] at h1; cases h1; exact h h2
  · rename_i h
    refine ⟨fun _ => ?_, fun _ => by simp [XM.ovr]; omega⟩
    rintro ⟨w, h1, _⟩
    exact h w (by rw [h1])

/-- Derived `j` depends on derived `x`: `j` is `x`, or a recorded dependency of `j` depends on `x`. -/
inductive Reach (st : St) (x : Nat) : Nat → Prop
  | self : Reach st x x
  | step {j m : Nat} (e : Dep Cmp) : e ∈ st.d.deps j → e.sig = .der m → Reach st x m → Reach st x j

/-- **An assignment changes nothing that does not depend on the variable**: an up-to-date derived that does not
  depend on `k` is the same after `k = v`, and still up to date, so that a read of it evaluates nothing. -/
theorem assign_frame {st : St} (hi : Inv st) {k : Nat} (hl : st.lets k = true) (v : Val) {j : Nat} (hf : XM.fresh st.d (.der j))
    (hn : ¬ Reach st k j) : Eq1 j st (assignSt k v st) ∧ XM.fresh (assignSt k v st).d (.der j) := by
  obtain ⟨_, _, _, hE⟩ := broughtUp_ok k hi
  have key : ∀ j, XM.fresh st.d (.der j) → ¬ Reach st k j →
      Eq1 j st (assignSt k v st) ∧ XM.fresh (assignSt k v st).d (.der j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hf hn
      have hjk : j ≠ k := by rintro rfl; exact hn .self
      obtain ⟨e1, f1⟩ := fresh_frame hE j hf
      have e2 : Eq1 j st (assignSt k v st) := by
        rw [assign_eq hl]
        rcases assignStep_cases (broughtUp k st).d k v with ⟨h, _⟩ | ⟨h, _⟩
        · dsimp only; exact ⟨by dsimp only; rw [h]; exact e1.runs, by dsimp only; rw [h]; exact e1.deps, by dsimp only; rw [h]; exact e1.dval,
            by dsimp only; rw [h]; exact e1.dver, by dsimp only; rw [h]; exact e1.asg⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [h]
          · exact e1.runs
          · exact e1.deps
          · simpa [XM.ovr, fset, hjk] using e1.dval
          · simpa [XM.ovr, fset, hjk] using e1.dver
          · simpa [XM.ovr, fset, hjk] using e1.asg
      refine ⟨e2, ?_⟩
      rw [XM.fresh_der] at hf ⊢
      refine ⟨by rw [e2.dval]; exact hf.1, ((assign_read hi hl v).1).force j, fun e he => ?_⟩
      rw [e2.deps] at he
      obtain ⟨h1, h2⟩ := hf.2.2 e he
      refine ⟨?_, fun m hm => ?_⟩
      · cases hs : e.sig with
        | src i =>
          rw [← h1, hs, assign_eq hl]
          simp only [XM.DS.curVer]
          rcases assignStep_cases (broughtUp k st).d k v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
          · exact congrFun hE.sver i
          · exact congrFun hE.sver i
        | der m =>
          obtain ⟨hmj, hmf⟩ := h2 m hs
          have := (ih m hmj hmf (fun h => hn (.step e he hs h))).1.dver
          rw [← h1, hs]; exact this
      · obtain ⟨hmj, hmf⟩ := h2 m hm
        exact ⟨hmj, (ih m hmj hmf (fun h => hn (.step e he hm h))).2⟩
  exact key j hf hn

/-- A derived depends only on deriveds with a smaller number. -/
theorem reach_le {st : St} (hi : Inv st) {x j : Nat} (h : Reach st x j) : x ≤ j := by
  induction h with
  | self => exact Nat.le_refl _
  | step e he hs _ ih => have := hi.below _ e he _ hs; omega

/-! ### Effects -/

/-- **Reactions run again for a change** (derived.override, derived.class-field): the visit of an effect that ran runs
  it again if and only if a signal that its last run read, brought up to date, has another version. -/
theorem effect_reruns_iff (eff : Nat → Code) {w : W} (hw : WInv w) (e : Nat) (hran : w.eran e = true) :
    let q := (checkDeps upd (w.edeps e) w.st).2
    (visit eff w e).eruns e ≠ w.eruns e ↔ ∃ d ∈ w.edeps e, q.d.curVer d.sig ≠ d.ver := by
  obtain ⟨_, _, h1, h2⟩ := effect_check hw e
  dsimp only
  unfold visit
  simp only [hran, ite_true]
  cases h : (checkDeps upd (w.edeps e) w.st).1 with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ne_eq, not_true, false_iff, not_exists, not_and, Classical.not_not]
    exact fun d hd => (h1 h d hd).2
  | true => simp only [ite_true]; exact ⟨fun _ => h2 h, fun _ => by simp [runE]⟩

end SvelteReactivity.Pkg05DerivedEffects05
