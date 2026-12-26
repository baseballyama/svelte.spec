/-
  Annex D.1, package 04-state-09: each internal method of an array state proxy does what that of an ordinary array does.

  * `Runs`: a run that completes. `set_index`, `del_index`, `set_length`: the contents after [[Set]] and [[Delete]] of an index and after [[Set]] of `length`.
  * `Sim`: an operation on the state proxy does to its contents what an operation does to an ordinary array, and its result stands for the other one. It is kept by sequencing
    (`Sim.bind`), and the internal methods have it (`len_sim`, `has_sim`, `get_sim`, `set_sim`, `del_sim`, `setLen_sim`).

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-stateproxyhas, sec-stateproxydelete, sec-state-proxy-arrays.
-/
import SvelteReactivity.Pkg04State09Rep

namespace SvelteReactivity.Pkg04State09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08
open SvelteReactivity.Pkg04State05 (delVal cur MayWrite setTo setTo_ne cur_setTo svEq_obj callSetter cur_written)
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.StateExt.Rows46 (aLen lenOfJ)
open SvelteReactivity.Pkg04State06 (Prm Ev EnvStays Stays StaysAt prm_stays bind_ok changes_or_same)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-- The run of `m` from the memory `h` and the values `σ` completes with `a`, `h'` and `σ'`. -/
def Runs (eq : Nat → SV P → SV P → Bool) {α : Type} (m : M P α) (h : H P) (σ : Nat → SV P) (a : α) (h' : H P) (σ' : Nat → SV P) : Prop :=
  ∃ A, (m h).exec eq σ = (.ok a h', A, σ')

namespace Runs
variable {α β : Type} {m : M P α} {f : α → M P β} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {a : α} {b : β}

theorem pure (a : α) (h : H P) (σ : Nat → SV P) : Runs eq (M.pure a) h σ a h σ := ⟨[], rfl⟩

theorem bind (r1 : Runs eq m h σ a h1 σ1) (r2 : Runs eq (f a) h1 σ1 b h2 σ2) : Runs eq (M.bind m f) h σ b h2 σ2 := by
  obtain ⟨A, e1⟩ := r1
  obtain ⟨B, e2⟩ := r2
  exact ⟨A ++ B, by rw [bind_ok e1, e2]⟩

theorem of_does {W : Nat → Prop} (hd : Does eq m h σ a h1 σ1 W) : Runs eq m h σ a h1 σ1 := by obtain ⟨A, e, _⟩ := hd; exact ⟨A, e⟩
theorem of_reads {l : List Nat} (hd : Reads eq m h σ a h1 l) : Runs eq m h σ a h1 σ := by obtain ⟨A, e, _⟩ := hd; exact ⟨A, e⟩

theorem later (hr : Runs eq m h σ a h1 σ1) (hf : Fit E m) (hk : Ok E h σ) (ho : h1.objs = h.objs) : Later h h1 ∧ Ok E h1 σ1 := by
  obtain ⟨A, e⟩ := hr; exact hf.later e hk ho

/-- A run is determined by its start. -/
theorem unique {a' : α} {h1' : H P} {σ1' : Nat → SV P} (hr : Runs eq m h σ a h1 σ1) (hr' : Runs eq m h σ a' h1' σ1') : a' = a ∧ h1' = h1 ∧ σ1' = σ1 := by
  obtain ⟨A, e⟩ := hr
  obtain ⟨B, e'⟩ := hr'
  rw [e] at e'
  injection e' with e1 e2
  injection e2 with _ e3
  injection e1 with e4 e5
  exact ⟨e4.symm, e5.symm, e3.symm⟩

end Runs

/-! ### Set of the source of `length` -/

/-- The value after the Set of step 10.a (sec-stateproxyset). -/
theorem setS_holds (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {s : Nat} (hs : s < h.nsrc) (v : XJ P) (σ : Nat → SV P) :
    Holds E.O (cur h ((M.setS s (.js v) h).exec eq σ).2.2 s) v := by
  simp only [M.setS, Prg.exec]
  split
  · simp only [Prg.exec]
    split
    · rename_i h1
      rw [hEq] at h1
      refine .inr ?_
      unfold Pkg04State05.cur
      cases hx : σ s with
      | js w => rw [hx] at h1; exact h1
      | _ => rw [hx] at h1; cases h1
    · exact .inl (cur_written h σ s v)
  · rename_i h1
    have h2 : σ s = .unset ∧ M.resolve h s (σ s) = .js v := Classical.byContradiction (fun h2 => h1 ⟨hs, h2⟩)
    exact .inl h2.2

/-- **Step 10 of sec-stateproxyset for a new index `n` of an array**: the length becomes `n + 1` when `n` is not below it, and is kept otherwise; [[Version]] is incremented; nothing else changes. -/
theorem grow_index (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) (ha : r.isArray = true) {ls : Nat} (hls : srcOf r.sources .length = some ls)
    (hv : r.version < h.nsrc) (hl : ls < h.nsrc) (hne : ls ≠ r.version) (n : Nat) (σ : Nat → SV P) :
    ∃ σ', Runs eq (grow E i (.idx n)) h σ () h σ' ∧ (lenOfSV E (cur h σ ls) ≤ n → Holds E.O (cur h σ' ls) (.prim (E.O.ofNat (n + 1)))) ∧ (n < lenOfSV E (cur h σ ls) → σ' ls = σ ls) ∧
      ∀ x, x ≠ ls → x ≠ r.version → σ' x = σ x := by
  have he : ∃ σ1, Runs eq (extendLen E r (.idx n)) h σ () h σ1 ∧ (lenOfSV E (cur h σ ls) ≤ n → Holds E.O (cur h σ1 ls) (.prim (E.O.ofNat (n + 1)))) ∧ (n < lenOfSV E (cur h σ ls) → σ1 ls = σ ls) ∧
      ∀ x, x ≠ ls → σ1 x = σ x := by
    unfold extendLen
    simp only [hls, ha, ite_true]
    by_cases hn : n ≥ lenOfSV E (cur h σ ls)
    · obtain ⟨σ1, d1, d2⟩ := setS_does (eq := eq) σ h ls (.js (.prim (E.O.ofNat (n + 1))))
      have hh := setS_holds (E := E) hEq hl (.prim (E.O.ofNat (n + 1))) σ
      have he : ((M.setS ls (.js (.prim (E.O.ofNat (n + 1)))) h).exec eq σ).2.2 = σ1 := by obtain ⟨A, e, _⟩ := d1; rw [e]
      rw [he] at hh
      refine ⟨σ1, .bind (.of_does (.peek _ _ _ (fun _ => True))) ?_, fun _ => hh, fun h1 => absurd hn (Nat.not_le.2 h1), d2⟩
      simp only [hn, ite_true]
      exact .of_does d1
    · refine ⟨σ, .bind (.of_does (.peek _ _ _ (fun _ => True))) ?_, fun h1 => absurd h1 hn, fun _ => rfl, fun _ _ => rfl⟩
      simp only [hn, ite_false]
      exact .pure _ _ _
  obtain ⟨σ1, d1, d2, d3, d4⟩ := he
  obtain ⟨σ2, e1, _, e3⟩ := bumpVersion_does (E := E) (eq := eq) hEq r h σ1 hv
  have hcl : σ2 ls = σ1 ls := e3 _ hne
  refine ⟨σ2, .bind (.of_does (.getH _ _ (fun _ => True))) ?_, fun h1 => ?_, fun h1 => hcl.trans (d3 h1), fun x h1 h2 => (e3 x h2).trans (d4 x h1)⟩
  · simp only [hr]; exact .bind d1 (.of_does e1)
  · have := d2 h1
    unfold Pkg04State05.cur at this ⊢; rw [hcl]; exact this

/-- A source that holds the Number of a length holds a primitive that is that length. -/
theorem holds_length {O : POracle P} {w : SV P} {n : Nat} (hh : Holds O w (.prim (O.ofNat n))) : ∃ q, w = .js (.prim q) ∧ LenIs O q n := by
  rcases hh with h1 | h1
  · exact ⟨_, h1, .inl rfl⟩
  · cases w with
    | js u => cases u with
      | prim q => exact ⟨q, rfl, .inr h1⟩
      | _ => cases h1
    | _ => cases h1

/-! ### The wrappers of a Proxy object -/

theorem ArrT.noSetter {h : H P} {r : PR P} (ht : ArrT E h.objs r.target) (n : Nat) : NoSetter E h r (.idx n) := by
  intro g f e c hd; obtain ⟨v, h1⟩ := ht.own n _ hd; cases h1

theorem ArrT.noSetterLen {h : H P} {r : PR P} (ht : ArrT E h.objs r.target) : NoSetter E h r .length := by
  intro g f e c hd; obtain ⟨v, e', c', h1⟩ := ht.len; rw [hd] at h1; cases h1

theorem setValY_runs {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {k : PKey} {v : XJ P} {h h' : H P} {σ σ' : Nat → SV P} (hd : Runs eq (setY E i k v) h σ () h' σ') {r : PR P}
    (hr : prxAt h' i = some r) (hv : E.inv.set (tGop E h'.objs r.target k) v = true) : Runs eq (setValY E o k v) h σ () h' σ' := by
  unfold setValY proxySetY
  simp only [ho]
  refine .bind hd (.bind (.of_does (.getH _ _ (fun _ => True))) ?_)
  simp only [hr, hv, verify, ite_true]
  exact .pure _ _ _

theorem setY_runs {i : Nat} {k : PKey} {v : XJ P} {h h' : H P} {σ σ' : Nat → SV P} {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) (hl : ¬ (r.isArray = true ∧ k = .length))
    (hd : Runs eq (setTail E i r k v (hasOwn E h r k)) h σ () h' σ') : Runs eq (setY E i k v) h σ () h' σ' := by
  have : Runs eq (M.bind (checkMutation r.version) (fun _ => M.bind M.getH (fun h =>
      if r.isArray = true ∧ k = PKey.length then
        M.bind (toLen E v) (fun n => M.bind (cut E i r n) (fun _ => setTail E i r k (.prim (E.O.ofNat n)) (hasOwn E h r k)))
      else setTail E i r k v (hasOwn E h r k)))) h σ () h' σ' := by
    refine .bind (.of_does (.ret hw _ (fun _ => True))) (.bind (.of_does (.getH _ _ (fun _ => True))) ?_)
    simp only [hl, ite_false]; exact hd
  obtain ⟨A, e⟩ := this
  exact ⟨A, by simp only [setY, hr]; exact e⟩

/-- `delete` completes when its steps do and the invariant holds. -/
theorem delVal_runs {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {k : PKey} {h h' : H P} {σ σ' : Nat → SV P} {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h)
    (hd : Runs eq (delTail E i r k) h σ () h' σ') (hv : E.inv.del (tExt E r.target) (tGop E h'.objs r.target k) = true) : Runs eq (delVal E o k) h σ () h' σ' := by
  have : Runs eq (M.bind (checkMutation r.version) (fun _ => M.bind (delTail E i r k) (fun _ => M.bind M.getH (fun h => verify (E.inv.del (tExt E r.target) (tGop E h.objs r.target k)))))) h σ () h' σ' := by
    refine .bind (.of_does (.ret hw _ (fun _ => True))) (.bind hd (.bind (.of_does (.getH _ _ (fun _ => True))) ?_))
    simp only [hv, verify, ite_true]; exact .pure _ _ _
  obtain ⟨A, e⟩ := this
  exact ⟨A, by simp only [delVal, ho, pdelete_eq hr]; exact e⟩

theorem setValY_fit (hB : Base E eq) (o : XJ P) (k : PKey) (v : XJ P) : Fit E (setValY E o k v) := fit_of hB (fun L => prm_setValY L o k v)
theorem delVal_fit (hB : Base E eq) (o : XJ P) (k : PKey) : Fit E (delVal E o k) := fit_of hB (fun L => L.delVal o k)
theorem vGet_fit (hB : Base E eq) (o : XJ P) (k : PKey) : Fit E (vGet E o k) := fit_of hB (fun L => L.vGet o k)
theorem vHas_fit (hB : Base E eq) (o : XJ P) (k : PKey) : Fit E (vHas E o k) := fit_of hB (fun L => prm_vHas L o k)

/-! ### [[Set]] of an index -/

/-- **The assignment of an index** (sec-stateproxyset): the state proxy then holds the contents of the ordinary array after the same assignment, also for an index at or beyond the length. -/
theorem set_index (hB : Base E eq) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A)
    (hw : MayWrite r.version h) {n : Nat} (hn : n + 1 < 2 ^ 32) {u w : XJ P} (hu : Img E.O h u w) :
    ∃ h' σ' s, Runs eq (setValY E o (.idx n) u) h σ () h' σ' ∧ Later h h' ∧ Ok E h' σ' ∧ RepR E h' σ' i { r with sources := addKey r.sources (.idx n) s } (A.set n w) ∧
      srcOf (addKey r.sources (.idx n) s) (.idx n) = some s := by
  obtain ⟨ls, q, l1, l2, l3⟩ := R.len
  have hls := hk.src R.rec_ l1
  have hvl := hk.ver R.rec_
  have hnl : ls ≠ r.version := Ne.symm (hk.ver_ne R.rec_ l1)
  have hT := R.tgt.noSetter n
  have hhad := R.had n
  -- the Set of the source of the index
  have h1 : ∃ s pv h1 σ1, Stored E h σ i r (.idx n) u s pv h1 σ1 ∧ ∀ σ2, Runs eq (if had E h σ r (.idx n) then M.pure () else grow E i (.idx n)) h1 σ1 () h1 σ2 →
      Runs eq (setTail E i r (.idx n) u (hasOwn E h r (.idx n))) h σ () h1 σ2 := by
    cases hc : srcOf r.sources (.idx n) with
    | some s =>
      obtain ⟨pv, h1, σ1, d, st⟩ := storeOld_does (eq := eq) hB.eqs (conv_nested (E := E) r u) hk R.rec_ hc
      refine ⟨s, pv, h1, σ1, st, fun σ2 hd => ?_⟩
      unfold setTail
      simp only [hc]
      refine .bind (.of_does d) (.bind (.of_does (.getH _ _ (fun _ => True))) ?_)
      rw [st.objs, callSetter_none hT]
      refine .bind (.pure _ _ _) ?_
      have : had E h σ r (.idx n) = decide (cur h σ s ≠ .missing) := by simp only [Pkg04State08.had, hc]
      rw [← this]; exact hd
    | none =>
      have hset : Settable E h r (.idx n) := by
        rcases R.tgt.untracked n with h1 | h1
        · refine .inr (.inr ⟨?_, by simp [inhIgnored, h1]⟩)
          rw [R.tgt.inh] at h1; simpa using h1
        · exact .inr (.inl h1)
      obtain ⟨e1, e2⟩ := hasOwn_eq hc hset
      obtain ⟨pv, h1, σ1, d, st⟩ := storeNew_does (eq := eq) hB.eqs u hk R.rec_ hc
      refine ⟨_, pv, h1, σ1, st, fun σ2 hd => ?_⟩
      unfold setTail
      simp only [hc]
      refine .bind (a := hasOwn E h r (.idx n)) (h1 := h1) (σ1 := σ1) (.bind (.of_does (.getH _ _ (fun _ => True))) ?_) (.bind (.of_does (.getH _ _ (fun _ => True))) ?_)
      · simp only [e2, ite_true]; exact .bind (.of_does d) (.pure _ _ _)
      · rw [st.objs, callSetter_none hT]
        refine .bind (.pure _ _ _) ?_
        have : had E h σ r (.idx n) = hasOwn E h r (.idx n) := by simp only [Pkg04State08.had, hc]; exact e1.symm
        rw [← this]; exact hd
  obtain ⟨s, pv, h1, σ1, st, hrun⟩ := h1
  have hsl := st.slot
  have hsv : s ≠ r.version := by
    rcases st.src with h2 | ⟨_, h2⟩
    · exact Ne.symm (hk.ver_ne R.rec_ h2)
    · rw [h2]; exact Nat.ne_of_gt hvl
  have hsls : s ≠ ls := by
    rcases st.src with h2 | ⟨_, h2⟩
    · exact src_ne hk R.rec_ h2 l1 (Ne.symm (len_ne n))
    · rw [h2]; exact Nat.ne_of_gt hls
  have hl1 : srcOf (addKey r.sources (.idx n) s) .length = some ls := by rw [addKey_ne (len_ne n)]; exact l1
  have hcl : cur h1 σ1 ls = cur h σ ls := st.cur hls (Ne.symm hsls)
  have hlen : lenOfSV E (cur h1 σ1 ls) = A.len := by rw [hcl, l2]; exact l3.u32 hB.prim R.small
  -- step 10
  have h2 : ∃ σ2, Runs eq (if had E h σ r (.idx n) then M.pure () else grow E i (.idx n)) h1 σ1 () h1 σ2 ∧ (∀ x, x ≠ ls → x ≠ r.version → σ2 x = σ1 x) ∧
      ∃ q, cur h1 σ2 ls = .js (.prim q) ∧ LenIs E.O q (max A.len (n + 1)) := by
    cases hh : had E h σ r (.idx n) with
    | true =>
      simp only [ite_true]
      refine ⟨σ1, .pure _ _ _, fun _ _ _ => rfl, q, hcl.trans l2, ?_⟩
      have : n < A.len := by
        rw [hhad] at hh
        refine Classical.byContradiction (fun h2 => ?_)
        rw [R.wf n (by omega)] at hh; cases hh
      rw [Nat.max_eq_left this]; exact l3
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨σ2, a, b, c, d⟩ := grow_index (E := E) (eq := eq) hB.eqs (r := { r with sources := addKey r.sources (.idx n) s }) st.rec_ R.arr hl1 (Nat.lt_of_lt_of_le hvl st.nsrc) (Nat.lt_of_lt_of_le hls st.nsrc) hnl n σ1
      refine ⟨σ2, a, d, ?_⟩
      rw [hlen] at b c
      by_cases hle : A.len ≤ n
      · obtain ⟨q', h3, h4⟩ := holds_length (b hle)
        exact ⟨q', h3, by rw [Nat.max_eq_right (by omega)]; exact h4⟩
      · refine ⟨q, ?_, by rw [Nat.max_eq_left (by omega)]; exact l3⟩
        rw [← l2, ← hcl]; unfold Pkg04State05.cur; rw [c (Nat.lt_of_not_le hle)]
  obtain ⟨σ2, d2, v2, q', hq1, hq2⟩ := h2
  have hrec : prxAt h1 i = some { r with sources := addKey r.sources (.idx n) s } := st.rec_
  have hinv : E.inv.set (tGop E h1.objs r.target (.idx n)) u = true := by
    rw [hB.inv, st.objs]
    cases hg : tGop E h.objs r.target (.idx n) with
    | none => rfl
    | some d => obtain ⟨v, rfl⟩ := R.tgt.own n d hg; rfl
  have hr := setValY_runs ho (setY_runs R.rec_ hw (by rintro ⟨_, h3⟩; exact len_ne n h3.symm) (hrun σ2 d2)) hrec hinv
  obtain ⟨hlat, hok⟩ := hr.later (setValY_fit hB o _ u) hk st.objs
  have hcs : cur h1 σ2 s = cur h1 σ1 s := by unfold Pkg04State05.cur; rw [v2 s hsls hsv]
  have hother : ∀ {k x}, k ≠ .idx n → k ≠ .length → srcOf r.sources k = some x → cur h1 σ2 x = cur h σ x := by
    intro k x hk1 hk2 hx
    have h3 : x ≠ ls := src_ne hk R.rec_ hx l1 hk2
    have h4 : x ≠ s := by
      rcases st.src with h5 | ⟨_, h5⟩
      · exact src_ne hk R.rec_ hx h5 hk1
      · rw [h5]; exact Nat.ne_of_lt (hk.src R.rec_ hx)
    rw [← st.cur (hk.src R.rec_ hx) h4]
    unfold Pkg04State05.cur; rw [v2 x h3 (Ne.symm (hk.ver_ne R.rec_ hx))]
  have hpr : ∀ w, Proxyable E h1 w ↔ Proxyable E h w := fun w => by unfold Proxyable; rw [st.objs]
  have hwr : Wrap E h h1 u pv := ⟨st.kept, fun hp => by obtain ⟨m, a, _, r', b, c, _⟩ := st.made hp; exact ⟨m, r', a, b, c⟩⟩
  obtain ⟨x, hx1, hx2⟩ := st.holds.same
  have hkey : ∀ m, m ≠ n → (PKey.idx m) ≠ .idx n := fun m hm h3 => hm (by cases h3; rfl)
  refine ⟨h1, σ2, s, hr, hlat, hok, ⟨hrec, R.arr, by rw [st.objs]; exact R.tgt, ⟨ls, q', hl1, hq1, hq2⟩, ?_, fun m => ?_, fun m hm => ?_, fun m y hy => ?_⟩, st.srcOf⟩
  · show max A.len (n + 1) < 2 ^ 32
    have := R.small; omega
  · by_cases hm : m = n
    · subst hm
      unfold elem
      simp only [st.srcOf, hcs, hx1, slotV, Arr.set, ite_true]
      exact Img.same hB.prim hx2 (hwr.img hlat hu)
    · rw [elem_same (h := h) (σ := σ) (r := r) (r' := { r with sources := addKey r.sources (.idx n) s }) (addKey_ne (hkey m hm)) rfl st.objs (fun y hy => hother (hkey m hm) (Ne.symm (len_ne m)) hy)]
      simp only [Arr.set, hm, ite_false]
      exact (R.els m).imp (fun _ _ h => h.later hlat)
  · have : A.len ≤ m ∧ m ≠ n := by simp only [Arr.set] at hm; omega
    simp only [Arr.set, this.2, ite_false]; exact R.wf m this.1
  · by_cases hm : m = n
    · subst hm
      have h3 : y = s := by have := st.srcOf; rw [this] at hy; exact (Option.some.inj hy).symm
      subst h3
      refine .inr ⟨x, by rw [hcs]; exact hx1, fun hp => ?_⟩
      have h4 : x = pv := by
        by_cases h5 : ∀ p, pv ≠ .prim p
        · exact hx2.obj h5
        · exact same_obj_left hx2 (not_prim hp)
      rw [h4] at hp; exact hwr.deep st.objs hp
    · have h3 : srcOf r.sources (.idx m) = some y := by rw [← addKey_ne (hkey m hm)]; exact hy
      rw [hother (hkey m hm) (Ne.symm (len_ne m)) h3]
      rcases R.vals m y h3 with h4 | ⟨v, h4, h5⟩
      · exact .inl h4
      · exact .inr ⟨v, h4, by rw [hpr]; exact h5⟩

/-! ### [[Delete]] of an index -/

/-- **The deletion of an index** (sec-stateproxydelete): the element is absent afterwards, and the length and the other elements are unchanged. -/
theorem del_index (hB : Base E eq) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A)
    (hw : MayWrite r.version h) (n : Nat) :
    ∃ h' σ' r', Runs eq (delVal E o (.idx n)) h σ () h' σ' ∧ Later h h' ∧ Ok E h' σ' ∧ RepR E h' σ' i r' (A.del n) ∧ r'.version = r.version := by
  have hinv : ∀ h' : H P, h'.objs = h.objs → E.inv.del (tExt E r.target) (tGop E h'.objs r.target (.idx n)) = true := by
    intro h' ho'
    rw [hB.inv, ho', R.tgt.ext]
    cases hg : tGop E h.objs r.target (.idx n) with
    | none => rfl
    | some d => obtain ⟨v, rfl⟩ := R.tgt.own n d hg; rfl
  by_cases hs : (srcOf r.sources (.idx n)).isSome = true ∨ tHas E h.objs r.target (.idx n) = true
  · obtain ⟨s, h1, σ1, d, g⟩ := delete_does (eq := eq) hB.eqs hk R.rec_ hs
    have hr := delVal_runs ho R.rec_ hw (.of_does d) (hinv h1 g.slot.objs)
    obtain ⟨hlat, hok⟩ := hr.later (delVal_fit hB o _) hk g.slot.objs
    have hother : ∀ {k x}, k ≠ .idx n → srcOf r.sources k = some x → cur h1 σ1 x = cur h σ x := by
      intro k x hk1 hx
      refine g.slot.cur (hk.src R.rec_ hx) (g.vals x ?_ (Ne.symm (hk.ver_ne R.rec_ hx)))
      rcases g.slot.src with h5 | ⟨_, h5⟩
      · exact src_ne hk R.rec_ hx h5 hk1
      · rw [h5]; exact Nat.ne_of_lt (hk.src R.rec_ hx)
    have hkey : ∀ m, m ≠ n → (PKey.idx m) ≠ .idx n := fun m hm h3 => hm (by cases h3; rfl)
    obtain ⟨ls, q, l1, l2, l3⟩ := R.len
    refine ⟨h1, σ1, _, hr, hlat, hok, ⟨g.slot.rec_, R.arr, by rw [g.slot.objs]; exact R.tgt, ⟨ls, q, by rw [← l1]; exact addKey_ne (len_ne n), (hother (len_ne n) l1).trans l2, l3⟩, R.small, fun m => ?_, fun m hm => ?_,
      fun m y hy => ?_⟩, rfl⟩
    · by_cases hm : m = n
      · subst hm
        unfold elem
        simp only [g.slot.srcOf, g.gone, slotV, Arr.del, ite_true]; trivial
      · rw [elem_same (h := h) (σ := σ) (r := r) (r' := { r with sources := addKey r.sources (.idx n) s }) (addKey_ne (hkey m hm)) rfl g.slot.objs (fun y hy => hother (hkey m hm) hy)]
        simp only [Arr.del, hm, ite_false]
        exact (R.els m).imp (fun _ _ h => h.later hlat)
    · simp only [Arr.del]; split
      · rfl
      · exact R.wf m hm
    · by_cases hm : m = n
      · subst hm
        have h3 : y = s := by have := g.slot.srcOf; rw [this] at hy; exact (Option.some.inj hy).symm
        subst h3; exact .inl g.gone
      · have h3 : srcOf r.sources (.idx m) = some y := by rw [← addKey_ne (hkey m hm)]; exact hy
        rw [hother (hkey m hm) h3]
        rcases R.vals m y h3 with h4 | ⟨v, h4, h5⟩
        · exact .inl h4
        · exact .inr ⟨v, h4, by unfold Proxyable at h5 ⊢; rw [g.slot.objs]; exact h5⟩
  · have h1 : srcOf r.sources (.idx n) = none := by
      cases h1 : srcOf r.sources (.idx n) with
      | none => rfl
      | some s => exact absurd (.inl (by rw [h1]; rfl)) hs
    have h2 : tHas E h.objs r.target (.idx n) = false := by simpa using fun h => hs (.inr h)
    have hr := delVal_runs (eq := eq) (σ := σ) ho R.rec_ hw (.of_does (.ret (delete_absent h1 h2) σ (fun _ => True))) (hinv h rfl)
    have h3 : A.el n = none := by
      have := R.had n
      simp only [Pkg04State08.had, h1] at this
      rw [R.tgt.inh] at h2
      rw [h2] at this; simpa using this.symm
    refine ⟨h, σ, r, hr, .refl h, hk, ⟨R.rec_, R.arr, R.tgt, R.len, R.small, fun m => ?_, fun m hm => ?_, R.vals⟩, rfl⟩
    · have := R.els m
      simp only [Arr.del]; split
      · rename_i hm; subst hm; rw [h3] at this; exact this
      · exact this
    · simp only [Arr.del]; split
      · rfl
      · exact R.wf m hm

/-! ### [[Set]] of `length` -/

/-- Steps 5.e to 11 of sec-stateproxyset for the new length `n`: the indices from `n` are removed, and `length` is `n`. -/
theorem cut_tail (hB : Base E eq) {i : Nat} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A) {n : Nat} (hn : n < 2 ^ 32) (has0 : Bool) :
    ∃ h' σ' r', Runs eq (M.bind (cut E i r n) (fun _ => setTail E i r .length (.prim (E.O.ofNat n)) has0)) h σ () h' σ' ∧ h'.objs = h.objs ∧ r'.version = r.version ∧ r'.target = r.target ∧
      (Later h h' → RepR E h' σ' i r' (A.setLen n)) := by
  obtain ⟨ls, q, l1, l2, l3⟩ := R.len
  have hlv : lenOfSV E (cur h σ ls) = A.len := by rw [l2]; exact l3.u32 hB.prim R.small
  have hh : cur h σ ls ≠ .missing := by rw [l2]; exact fun h => (by cases h)
  have hnd : (List.range' n (A.len - n)).Nodup := List.nodup_range'
  obtain ⟨b, h1, σ1, r1, d1, c1⟩ := truncate_does (eq := eq) hB.good hB.fresh hB.laws hB.eqs _ hnd hk R.rec_
  have hidx : ∀ {m}, m ∈ List.range' n (A.len - n) ↔ n ≤ m ∧ m < A.len := by intro m; simp only [List.mem_range'_1]; omega
  have hlver : ls ≠ r.version := Ne.symm (hk.ver_ne R.rec_ l1)
  have hsl : ∀ m, srcOf r.sources (.idx m) ≠ some ls := fun m h2 => len_ne m (hk.inj R.rec_ l1 h2)
  have hb : ∃ σ2, Runs eq (if b then bumpVersion r else M.pure ()) h1 σ1 () h1 σ2 ∧ ∀ x, x ≠ r.version → σ2 x = σ1 x := by
    cases b with
    | false => exact ⟨σ1, .pure _ _ _, fun _ _ => rfl⟩
    | true =>
      obtain ⟨σ2, e1, _, e3⟩ := bumpVersion_does (E := E) (eq := eq) hB.eqs r h1 σ1 (Nat.lt_of_lt_of_le (hk.ver R.rec_) c1.nsrc)
      exact ⟨σ2, .of_does e1, e3⟩
  obtain ⟨σ2, d2, e3⟩ := hb
  have hlt : ls < h1.nsrc := Nat.lt_of_lt_of_le (hk.src R.rec_ l1) c1.nsrc
  have hcl : cur h1 σ2 ls = cur h σ ls := by
    have h3 : σ2 ls = σ1 ls := e3 _ hlver
    have h4 : σ1 ls = σ ls := c1.vals _ (fun m _ => hsl m)
    rw [← c1.curs ls (hk.src R.rec_ l1) h4]; unfold Pkg04State05.cur; rw [h3]
  obtain ⟨pv, h3, e4, ht, d3⟩ := put_does (eq := eq) (s := ls) hB.eqs (conv_nested (E := E) r (.prim (E.O.ofNat n))) hlt σ2
  have hpv : pv = .prim (E.O.ofNat n) := ht.kept (fun hp => by rcases hp.2 with h | h <;> cases h)
  subst hpv
  have hvals : ∀ x, x ≠ ls → setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n))) x = σ2 x := fun x hx => setTo_ne _ _ _ _ _ _ hx
  have hcurs : ∀ x, x < h1.nsrc → x ≠ ls → x ≠ r.version → cur h3 (setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) x = cur h1 σ1 x := by
    intro x hx h5 h6
    rw [← ht.cur σ1 hx]; unfold Pkg04State05.cur; rw [hvals x h5, e3 x h6]
  have hobj : h3.objs = h.objs := ht.objs.trans c1.objs
  -- the value of the source of an index after the assignment
  have hval : ∀ {m x}, srcOf r1.sources (.idx m) = some x → cur h3 (setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) x = cur h1 σ1 x := by
    intro m x hs
    refine hcurs x (c1.ok.src c1.rec_ hs) ?_ ?_
    · rintro rfl; exact len_ne m (c1.ok.inj c1.rec_ (c1.srcs _ _ l1) hs)
    · rw [← c1.same.2.1]; exact Ne.symm (c1.ok.ver_ne c1.rec_ hs)
  have hkeep : ∀ m, ¬ (n ≤ m ∧ m < A.len) → srcOf r1.sources (.idx m) = srcOf r.sources (.idx m) := by
    intro m hm
    refine c1.others _ (fun m' hm' h5 => ?_)
    cases h5; exact hm (hidx.1 hm')
  have hold : ∀ {m x}, ¬ (n ≤ m ∧ m < A.len) → srcOf r.sources (.idx m) = some x → cur h1 σ1 x = cur h σ x := by
    intro m x hm hx
    refine c1.curs x (hk.src R.rec_ hx) (c1.vals x (fun m' hm' h5 => ?_))
    have := hk.inj R.rec_ hx h5
    cases this; exact hm (hidx.1 hm')
  have hgone : ∀ {m}, n ≤ m ∧ m < A.len → elem E h3 (setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) r1 (.idx m) = none ∧
      ∀ x, srcOf r1.sources (.idx m) = some x → cur h3 (setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) x = .missing := by
    intro m hm
    have h7 := c1.gone m (hidx.2 hm)
    unfold elem
    cases hs : srcOf r1.sources (.idx m) with
    | none =>
      simp only [Pkg04State08.had, hs, ht.objs] at h7 ⊢
      refine ⟨?_, fun x hx => by cases hx⟩
      cases hg : tGop E h1.objs r1.target (.idx m) with
      | none => rfl
      | some d => rw [hg] at h7; cases h7
    | some x =>
      have h8 : cur h1 σ1 x = .missing := by simpa [Pkg04State08.had, hs] using h7
      refine ⟨by simp only [hval hs, h8, slotV], fun y hy => ?_⟩
      cases hy; rw [hval hs]; exact h8
  refine ⟨h3, setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n))), r1, .bind (h1 := h1) (σ1 := σ2) (a := ()) ?_ ?_, hobj, c1.same.2.1, c1.same.1, fun hlat => ?_⟩
  · unfold cut
    simp only [l1]
    refine .bind (.of_does (.peek _ _ _ (fun _ => True))) ?_
    rw [hlv]
    exact .bind (.of_does d1) d2
  · unfold setTail
    simp only [l1]
    refine .bind (a := true) (h1 := h3) (σ1 := setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) (.bind (.of_does (.peek _ _ _ (fun _ => True))) (.bind (.of_does d3) ?_)) (.bind (.of_does (.getH _ _ (fun _ => True))) ?_)
    · rw [hcl]; have : decide (cur h σ ls ≠ .missing) = true := by simp [hh]
      rw [this]; exact .pure _ _ _
    · have : NoSetter E h3 r .length := by intro a b c d; rw [hobj]; exact R.tgt.noSetterLen a b c d
      rw [callSetter_none this]
      exact .bind (.pure _ _ _) (.pure _ _ _)
  · obtain ⟨q', hq1, hq2⟩ := holds_length (holds_setTo E.O h3 σ2 ls (.prim (E.O.ofNat n)))
    refine ⟨ht.prx i r1 c1.rec_, c1.same.2.2.trans R.arr, by rw [hobj, c1.same.1]; exact R.tgt, ⟨ls, q', c1.srcs _ _ l1, hq1, hq2⟩, hn, fun m => ?_, fun m hm => ?_, fun m x hx => ?_⟩
    · by_cases hm : n ≤ m ∧ m < A.len
      · rw [(hgone hm).1]; simp only [Arr.setLen, Nat.not_lt.2 hm.1, ite_false]; trivial
      · rw [elem_same (h := h) (σ := σ) (r := r) (hkeep m hm) c1.same.1 hobj (fun x hx => (hval ((hkeep m hm).trans hx)).trans (hold hm hx))]
        have h5 := (R.els m).imp (fun _ _ h => h.later hlat)
        by_cases h6 : m < n
        · simp only [Arr.setLen, h6, ite_true]; exact h5
        · rw [R.wf m (by omega)] at h5
          simp only [Arr.setLen, h6, ite_false]; exact h5
    · simp only [Arr.setLen] at hm ⊢; rw [ite_eq_right (Nat.not_lt.2 hm)]
    · by_cases hm : n ≤ m ∧ m < A.len
      · exact .inl ((hgone hm).2 x hx)
      · have hx' : srcOf r.sources (.idx m) = some x := by rw [← hkeep m hm]; exact hx
        rw [hval hx, hold hm hx']
        rcases R.vals m x hx' with h4 | ⟨v, h4, h5⟩
        · exact .inl h4
        · exact .inr ⟨v, h4, by unfold Proxyable at h5 ⊢; rw [hobj]; exact h5⟩

theorem setY_length {i : Nat} {v : XJ P} {h h1 h' : H P} {σ σ1 σ' : Nat → SV P} {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) (ha : r.isArray = true) {n : Nat}
    (hv : Runs eq (toLen E v) h σ n h1 σ1) (hd : Runs eq (M.bind (cut E i r n) (fun _ => setTail E i r .length (.prim (E.O.ofNat n)) (hasOwn E h r .length))) h1 σ1 () h' σ') :
    Runs eq (setY E i .length v) h σ () h' σ' := by
  have : Runs eq (M.bind (checkMutation r.version) (fun _ => M.bind M.getH (fun h =>
      M.bind (toLen E v) (fun n => M.bind (cut E i r n) (fun _ => setTail E i r .length (.prim (E.O.ofNat n)) (hasOwn E h r .length)))))) h σ () h' σ' :=
    .bind (.of_does (.ret hw _ (fun _ => True))) (.bind (.of_does (.getH _ _ (fun _ => True))) (.bind hv hd))
  obtain ⟨A, e⟩ := this
  exact ⟨A, by simp only [setY, hr, ha, and_self, ite_true]; exact e⟩

/-- The conversion of the new length may read state, and so create sources of the proxy: steps 5.e to 11 use of its record only what did not change. -/
theorem tail_congr {i n : Nat} {has0 : Bool} {r r1 : PR P} {ls : Nat} (h1 : srcOf r.sources .length = some ls) (h2 : srcOf r1.sources .length = some ls) (hv : r1.version = r.version) (ht : r1.target = r.target) :
    M.bind (cut E i r n) (fun _ => setTail E i r .length (.prim (E.O.ofNat n)) has0) = M.bind (cut E i r1 n) (fun _ => setTail E i r1 .length (.prim (E.O.ofNat n)) has0) := by
  have e1 : cut E i r n = cut E i r1 n := by unfold cut bumpVersion; simp only [h1, h2, hv]
  have e2 : nested E r (.prim (E.O.ofNat n)) = nested E r1 (.prim (E.O.ofNat n)) := by funext h; rfl
  have e3 : ∀ os, callSetter E i r .length (.prim (E.O.ofNat n)) os = callSetter E i r1 .length (.prim (E.O.ofNat n)) os := by intro os; unfold callSetter; rw [ht]
  rw [e1]
  congr 1
  funext _
  unfold setTail
  simp only [h1, h2, e2, e3]

/-- **The assignment of `length`** (sec-stateproxyset), to a value whose conversion gives the length `n`: `h1` and `σ1` are the memory and the values after the conversion, which may run a function of
  the program that reads and writes state, and `A` are the contents then. The state proxy holds the contents of the ordinary array after the same assignment. -/
theorem set_length (hB : Base E eq) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {h h1 : H P} {σ σ1 : Nat → SV P} (hk : Ok E h σ) {r r1 : PR P} {A0 A : Arr (XJ P)} (R0 : RepR E h σ i r A0)
    (hw : MayWrite r.version h) {v : XJ P} {n : Nat} (hn : n < 2 ^ 32) (hv : Runs eq (toLen E v) h σ n h1 σ1) (hobj : h1.objs = h.objs) (R : RepR E h1 σ1 i r1 A) :
    ∃ h' σ' r', Runs eq (setValY E o .length v) h σ () h' σ' ∧ Later h h' ∧ Ok E h' σ' ∧ Later h1 h' ∧ RepR E h' σ' i r' (A.setLen n) ∧ r'.version = r.version := by
  obtain ⟨hl1, hk1⟩ := hv.later (fit_of hB (fun L => L.toLen v)) hk hobj
  obtain ⟨h', σ', r', d, ho', hv', ht', hrep⟩ := cut_tail (eq := eq) hB hk1 R hn (hasOwn E h r .length)
  obtain ⟨hl2, hk2⟩ := d.later (fit_of hB (fun L => L.bind (fun _ => prm_setTail L _ _ _ _ _) (prm_cut L _ _ _))) hk1 ho'
  have R' := hrep hl2
  have hinv : E.inv.set (tGop E h'.objs r'.target .length) v = true := by
    rw [hB.inv]; obtain ⟨x, e, c, h3⟩ := R'.tgt.len; rw [h3]; rfl
  obtain ⟨ls, q, l1, _, _⟩ := R0.len
  obtain ⟨r2, a1, a2, _, a3⟩ := hl1.stays.prx i r R0.rec_
  obtain ⟨r3, b1, b2⟩ := hl1.tgt i r R0.rec_
  rw [R.rec_] at a1 b1; cases a1; cases b1
  rw [← tail_congr l1 (a3 _ _ l1) a2 b2] at d
  exact ⟨h', σ', r', setValY_runs ho (setY_length R0.rec_ hw R0.arr hv d) R'.rec_ hinv, hl1.trans hl2, hk2, hl2, R', hv'.trans a2⟩

theorem toLen_nat (hO : PLaws E.O) {n : Nat} (hn : n < 2 ^ 32) (h : H P) : toLen E (.prim (E.O.ofNat n)) h = .ret (.ok n h) := by
  simp only [toLen, hO.natU32 n hn, hO.natIs n hn, ite_true]; rfl

/-! ### Operations on both arrays -/

/-- The operation `m` on the state proxy `i` does what `q` does to an ordinary array, in every memory after `h0` (sec-state-proxy-arrays): from contents `A` for which `q` completes, `m` completes, the state
  proxy then holds the contents that `q` leaves, and the results are related. -/
def Sim (E : Env P) (eq : Nat → SV P → SV P → Bool) (i : Nat) (h0 : H P) {α β : Type} (R : H P → α → β → Prop) (m : M P α) (q : OM (XJ P) β) : Prop :=
  ∀ h σ A, Later h0 h → Holding E i h σ A → ∀ b A', q A = some (b, A') → ∃ a h' σ', Runs eq m h σ a h' σ' ∧ Holding E i h' σ' A' ∧ Later h h' ∧ R h' a b

theorem om_bind {V β δ : Type} (q : OM V β) (g : β → OM V δ) (A : Arr V) : (q >>= g) A = (match q A with | some (b, A1) => g b A1 | none => none) := by
  simp only [Bind.bind]
  cases q A <;> rfl

section sim
variable {i : Nat} {h0 : H P} {α β γ δ : Type}

theorem Sim.pure {R : H P → α → β → Prop} {a : α} {b : β} (hR : ∀ h, Later h0 h → R h a b) : Sim E eq i h0 R (Pure.pure a : M P α) (Pure.pure b : OM (XJ P) β) := by
  intro h σ A hl hS b' A' e
  cases e
  exact ⟨a, h, σ, .pure _ _ _, hS, .refl h, hR h hl⟩

theorem Sim.bind {R : H P → α → β → Prop} {S : H P → γ → δ → Prop} {m : M P α} {q : OM (XJ P) β} {f : α → M P γ} {g : β → OM (XJ P) δ} (hm : Sim E eq i h0 R m q)
    (hf : ∀ h1 a b, Later h0 h1 → R h1 a b → Sim E eq i h1 S (f a) (g b)) : Sim E eq i h0 S (m >>= f) (q >>= g) := by
  intro h σ A hl hS b A' e
  rw [om_bind] at e
  cases hq : q A with
  | none => rw [hq] at e; cases e
  | some p =>
    obtain ⟨b1, A1⟩ := p
    rw [hq] at e
    obtain ⟨a, h1, σ1, r1, s1, l1, x1⟩ := hm h σ A hl hS b1 A1 hq
    obtain ⟨c, h2, σ2, r2, s2, l2, x2⟩ := hf h1 a b1 (hl.trans l1) x1 h1 σ1 A1 (.refl h1) s1 b A' e
    exact ⟨c, h2, σ2, .bind r1 r2, s2, l1.trans l2, x2⟩

theorem Sim.mono {R S : H P → α → β → Prop} {m : M P α} {q : OM (XJ P) β} (hm : Sim E eq i h0 R m q) (hR : ∀ h a b, Later h0 h → R h a b → S h a b) : Sim E eq i h0 S m q := by
  intro h σ A hl hS b A' e
  obtain ⟨a, h1, σ1, r1, s1, l1, x1⟩ := hm h σ A hl hS b A' e
  exact ⟨a, h1, σ1, r1, s1, l1, hR _ _ _ (hl.trans l1) x1⟩

theorem Sim.later {R : H P → α → β → Prop} {m : M P α} {q : OM (XJ P) β} (hm : Sim E eq i h0 R m q) {h1 : H P} (hl : Later h0 h1) : Sim E eq i h1 R m q :=
  fun h σ A hl' hS b A' e => hm h σ A (hl.trans hl') hS b A' e

/-- The results are equal. -/
def EqR {α : Type} : H P → α → α → Prop := fun _ a b => a = b
/-- The result stands for the other. -/
def ImgR (E : Env P) : H P → XJ P → XJ P → Prop := fun h => Img E.O h

variable (hB : Base E eq) {o : XJ P} (ho : proxyOf E o = some i) (le : XJ P → XJ P → Bool) (cmp : XJ P → XJ P → M P Bool)
include hB ho

/-- `o.length`: the Number of the length of the contents, by one Get, of the source of `length`. -/
theorem length_value {h : H P} {σ : Nat → SV P} {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A) :
    ∃ ls l q, srcOf r.sources .length = some ls ∧ Reads eq (vGet E o .length) h σ (.prim q) h l ∧ LenIs E.O q A.len ∧ (Watch h r → l = [ls]) := by
  obtain ⟨ls, q, l1, l2, l3⟩ := R.len
  have h1 : ∃ l, Reads eq (M.getS ls) h σ (cur h σ ls) h l ∧ (Watch h r → l = [ls]) := by
    by_cases hw : Watch h r
    · exact ⟨[ls], .get σ hw.untrack (hw.srcs _ (srcOf_mem _ _ _ l1)), fun _ => rfl⟩
    · obtain ⟨l, hl⟩ := Reads.getAny (eq := eq) ls h σ
      exact ⟨l, hl, fun h => absurd h hw⟩
  obtain ⟨l, h2, h3⟩ := h1
  refine ⟨ls, l ++ [], q, l1, ?_, l3, fun hw => by simpa using h3 hw⟩
  obtain ⟨A, e, c⟩ := h2.bind (f := fun v => M.pure (decode v)) (.ret rfl σ)
  rw [vGet_eq ho]
  have hd : decode (cur h σ ls) = .prim q := by rw [l2]; rfl
  rw [hd] at e
  exact ⟨A, by simp only [pget, R.rec_, l1]; exact e, c⟩

/-- LengthOfArrayLike of the state proxy: one Get, of the source of `length`. -/
theorem len_read {h : H P} {σ : Nat → SV P} {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A) :
    ∃ ls l, srcOf r.sources .length = some ls ∧ Reads eq (aLen E o) h σ A.len h l ∧ (Watch h r → l = [ls]) := by
  obtain ⟨ls, q, l1, l2, l3⟩ := R.len
  have h1 : ∃ l, Reads eq (M.getS ls) h σ (cur h σ ls) h l ∧ (Watch h r → l = [ls]) := by
    by_cases hw : Watch h r
    · exact ⟨[ls], .get σ hw.untrack (hw.srcs _ (srcOf_mem _ _ _ l1)), fun _ => rfl⟩
    · obtain ⟨l, hl⟩ := Reads.getAny (eq := eq) ls h σ
      exact ⟨l, hl, fun h => absurd h hw⟩
  obtain ⟨l, h2, h3⟩ := h1
  have h4 : Reads eq (vGet E o .length) h σ (decode (cur h σ ls)) h (l ++ []) := by
    rw [vGet_eq ho]
    obtain ⟨A, e, c⟩ := h2.bind (f := fun v => M.pure (decode v)) (.ret rfl σ)
    exact ⟨A, by simp only [pget, R.rec_, l1]; exact e, c⟩
  refine ⟨ls, (l ++ []) ++ [], l1, ?_, fun hw => by simpa using h3 hw⟩
  have := h4.bind (f := fun l => M.pure (lenOfJ E l)) (.ret rfl σ)
  rw [l2] at this
  have e : lenOfJ E (decode (.js (.prim q))) = A.len := l3.u32 hB.prim R.small
  rw [e] at this
  exact this

theorem len_sim : Sim E eq i h0 EqR (proxyOps E o cmp).len (valOps le).len := by
  intro h σ A hl hS b A' e
  cases e
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨ls, l, _, h1, _⟩ := len_read hB ho R
  exact ⟨_, h, σ, .of_reads h1, hS, .refl h, rfl⟩

/-- `n in o` for an element: the answer is whether the array has it, and the contents are kept. -/
theorem has_read {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A) (n : Nat) :
    ∃ h' l r', Reads eq (vHas E o (.idx n)) h σ (A.el n).isSome h' l ∧ Later h h' ∧ Ok E h' σ ∧ RepR E h' σ i r' A ∧ r'.version = r.version ∧
      ((∃ s, Read1 E h σ i r n s h' ∧ r' = { r with sources := addKey r.sources (.idx n) s } ∧ (Watch h r → l = [s])) ∨ (h.rx = none ∧ h' = h ∧ r' = r)) := by
  by_cases hc : (srcOf r.sources (.idx n)).isSome = true ∨ h.rx.isSome = true
  · obtain ⟨s, h', l, a, b, c⟩ := has_read1 (eq := eq) hB.laws hk.fresh R.rec_ R.tgt n hc
    rw [← vHas_eq ho] at b
    obtain ⟨hl, hk'⟩ := (Runs.of_reads b).later (vHas_fit hB o _) hk a.seen.objs
    have R' := R.read hk a hl
    have : decide (cur h' σ s ≠ .missing) = (A.el n).isSome := by
      rw [← R'.had n]; simp only [Pkg04State08.had, a.seen.srcOf]
    rw [this] at b
    exact ⟨h', l, _, b, hl, hk', R', rfl, .inl ⟨s, a, rfl, c⟩⟩
  · have h1 : srcOf r.sources (.idx n) = none := by
      cases h1 : srcOf r.sources (.idx n) with
      | none => rfl
      | some s => exact absurd (.inl (by rw [h1]; rfl)) hc
    have h2 : h.rx = none := by
      cases h2 : h.rx with
      | none => rfl
      | some q => exact absurd (.inr (by rw [h2]; rfl)) hc
    have h3 := has_untracked (E := E) (eq := eq) R.rec_ h1 (.inl h2) σ
    have h4 : tHas E h.objs r.target (.idx n) = (A.el n).isSome := by
      rw [← R.had n, R.tgt.inh]; simp only [Pkg04State08.had, h1]
    rw [h4, ← vHas_eq ho] at h3
    exact ⟨h, [], r, h3, .refl h, hk, R, rfl, .inr ⟨h2, rfl, rfl⟩⟩

theorem has_sim (n : Nat) : Sim E eq i h0 EqR ((proxyOps E o cmp).has n) ((valOps le).has n) := by
  intro h σ A hl hS b A' e
  cases e
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨h', l, r', a, b, c, d, f, _⟩ := has_read hB ho hS.ok R n
  exact ⟨_, h', σ, .of_reads a, ⟨c, r', d, by rw [f]; exact b.may hw⟩, b, rfl⟩

/-- `o[n]` for an element: one Get, of its source; the value stands for the element, and is never a plain object or an array that is not a state proxy. -/
theorem get_read {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A) (n : Nat) :
    ∃ u s h' l, Reads eq (vGet E o (.idx n)) h σ u h' l ∧ Later h h' ∧ Ok E h' σ ∧ Read1 E h σ i r n s h' ∧ RepR E h' σ i { r with sources := addKey r.sources (.idx n) s } A ∧ (Watch h r → l = [s]) ∧
      Img E.O h' u ((A.el n).getD .undef) ∧ ¬ Proxyable E h' u ∧ u = decode (cur h' σ s) := by
  obtain ⟨s, h', l, a, b, c⟩ := get_read1 (eq := eq) hB.laws hk.fresh R.rec_ R.tgt n
  rw [← vGet_eq ho] at b
  obtain ⟨hl, hk'⟩ := (Runs.of_reads b).later (vGet_fit hB o _) hk a.seen.objs
  have R' := R.read hk a hl
  have h1 := R'.els n
  unfold elem at h1
  simp only [a.seen.srcOf] at h1
  refine ⟨_, s, h', l, b, hl, hk', a, R', c, ?_, ?_, rfl⟩
  · rcases R'.vals n s a.seen.srcOf with h2 | ⟨v, h2, _⟩
    · rw [h2] at h1 ⊢
      cases ha : A.el n with
      | none => exact .refl _ _ _
      | some w => rw [ha] at h1; exact h1.elim
    · rw [h2] at h1 ⊢
      cases ha : A.el n with
      | none => rw [ha] at h1; exact h1.elim
      | some w => rw [ha] at h1; exact h1
  · rcases R'.vals n s a.seen.srcOf with h2 | ⟨v, h2, h3⟩
    · rw [h2]; rintro ⟨_, h4 | h4⟩ <;> cases h4
    · rw [h2]; exact h3

theorem get_sim (n : Nat) : Sim E eq i h0 (ImgR E) ((proxyOps E o cmp).get n) ((valOps le).get n) := by
  intro h σ A hl hS b A' e
  cases e
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨u, s, h', l, a, b, c, _, d, _, f, _⟩ := get_read hB ho hS.ok R n
  exact ⟨_, h', σ, .of_reads a, ⟨c, _, d, b.may hw⟩, b, f⟩

theorem set_sim (n : Nat) {u w : XJ P} (hu : Img E.O h0 u w) : Sim E eq i h0 EqR ((proxyOps E o cmp).set n u) ((valOps le).set n w) := by
  intro h σ A hl hS b A' e
  obtain ⟨r, R, hw⟩ := hS.rep
  have e : (if n + 1 < 2 ^ 32 then some ((), A.set n w) else none) = some (b, A') := e
  split at e
  · rename_i hn
    cases e
    obtain ⟨h', σ', s, a, b, c, d, _⟩ := set_index hB ho hS.ok R hw hn (hu.later hl)
    exact ⟨_, h', σ', a, ⟨c, _, d, b.may hw⟩, b, rfl⟩
  · cases e

theorem del_sim (n : Nat) : Sim E eq i h0 EqR ((proxyOps E o cmp).del n) ((valOps le).del n) := by
  intro h σ A hl hS b A' e
  cases e
  obtain ⟨r, R, hw⟩ := hS.rep
  obtain ⟨h', σ', r', a, b, c, d, f⟩ := del_index hB ho hS.ok R hw n
  exact ⟨_, h', σ', a, ⟨c, r', d, by rw [f]; exact b.may hw⟩, b, rfl⟩

theorem setLen_sim (n : Nat) : Sim E eq i h0 EqR ((proxyOps E o cmp).setLen n) ((valOps le).setLen n) := by
  intro h σ A hl hS b A' e
  obtain ⟨r, R, hw⟩ := hS.rep
  have e : (if n < 2 ^ 32 then some ((), A.setLen n) else none) = some (b, A') := e
  split at e
  · rename_i hn
    cases e
    obtain ⟨h', σ', r', a, b, c, _, d, f⟩ := set_length hB ho hS.ok R hw hn ⟨[], by rw [toLen_nat hB.prim hn]; rfl⟩ rfl R
    exact ⟨_, h', σ', a, ⟨c, r', d, by rw [f]; exact b.may hw⟩, b, rfl⟩
  · cases e

end sim

end SvelteReactivity.Pkg04State09
