/-
  Annex D.1, package 05-derived-effects-05: SetDerivedValue, UpdateDerived, reads and histories of the machine
  of `Pkg05DerivedEffects05Machine.lean`.

  Clause references: sec-get, sec-isdirty, sec-updatederived, sec-executederived, sec-commitdependencies,
  sec-setderivedvalue, sec-assignderived, sec-flushbatch, sec-runeffect.
-/
import SvelteReactivity.Pkg05DerivedEffects05Eval

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-! ### SetDerivedValue -/

/-- What an evaluation of derived `k` with the outcome `o` stores (sec-setderivedvalue): one more evaluation, no
  assigned value, the completion, the recorded reads; the version changes exactly if the completion is not a
  value strictly equal to the previous one. -/
structure Stored (k : Nat) (a b : St) (o : Out) : Prop where
  runs : b.d.runs k = a.d.runs k + 1
  asg : b.d.asg k = false
  dval : b.d.dval k = some o.res
  deps : b.d.deps k = o.acc
  host : b.host = o.st.host
  ver : if same (a.d.dval k) o.res then b.d.dver k = a.d.dver k else a.d.dver k < b.d.dver k

theorem same_eq {x : Option Cmp} {r : Cmp} (h : same x r = true) : x = some r := by
  unfold same at h; split at h
  · rw [strictEq_eq h]
  · cases h

theorem commit_ok {k : Nat} {o : Out} (hi : Inv o.st) (hrec : RecOK o.st o.acc) (hrf : RecFresh k o.st o.acc)
    (hread : 0 < o.st.rd k ∨ 0 < o.st.asn k)
    (hwhy : o.st.d.dval k = none ∨ ∃ e ∈ o.st.d.deps k, e.ver < o.st.d.curVer e.sig)
    (hment : ∀ e ∈ o.acc, Mentions (o.st.fn k) e.sig)
    (hposs : o.st.bad = false → Poss (XM.oracleR o.acc) (In o.acc) (o.st.fn k) o.res) :
    Eval (k + 1) o.st (commit k o) ∧ Inv (commit k o) ∧ XM.fresh (commit k o).d (.der k) ∧ Stored k o.st (commit k o) o := by
  generalize hc : commit k o = c
  have hf : c.d.sval = o.st.d.sval ∧ c.d.sver = o.st.d.sver ∧ c.d.deps = fset o.st.d.deps k o.acc ∧
      c.d.asg = fset o.st.d.asg k false ∧ c.d.force = o.st.d.force ∧ c.d.runs = fset o.st.d.runs k (o.st.d.runs k + 1) ∧
      c.rd = o.st.rd ∧ c.asn = o.st.asn ∧ c.fn = o.st.fn ∧ c.made = o.st.made ∧ c.lets = o.st.lets ∧ c.host = o.st.host ∧ c.bad = o.st.bad := by
    subst hc; unfold commit; dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hv : (same (o.st.d.dval k) o.res = true ∧ c.d.dval = o.st.d.dval ∧ c.d.dver = o.st.d.dver ∧ c.d.wv = o.st.d.wv) ∨
      (same (o.st.d.dval k) o.res = false ∧ c.d.dval = fset o.st.d.dval k (some o.res) ∧
        c.d.dver = fset o.st.d.dver k (o.st.d.wv + 1) ∧ c.d.wv = o.st.d.wv + 1) := by
    subst hc; unfold commit; dsimp only
    split
    · rename_i h; exact .inl ⟨h, rfl, rfl, rfl⟩
    · rename_i h; exact .inr ⟨by simpa using h, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := hf
  have hwv : o.st.d.wv ≤ c.d.wv := by rcases hv with h | h <;> omega
  have hvk : c.d.dval k = some o.res := by
    rcases hv with ⟨h, h', _⟩ | ⟨_, h', _⟩
    · rw [h']; exact same_eq h
    · rw [h']; simp
  have hdk : c.d.dver k ≤ c.d.wv ∧ o.st.d.dver k ≤ c.d.dver k := by
    have := hi.dverLe k
    rcases hv with ⟨_, _, h, h'⟩ | ⟨_, _, h, h'⟩
    · rw [h, h']; exact ⟨this, Nat.le_refl _⟩
    · rw [h, h']; simp; omega
  have hne : ∀ m, m ≠ k → Eq1 m o.st c := by
    intro m hm
    refine ⟨by rw [f6, fset_ne _ _ hm], by rw [f3, fset_ne _ _ hm], ?_, ?_, by rw [f4, fset_ne _ _ hm]⟩
    · rcases hv with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [h]; rw [fset_ne _ _ hm]
    · rcases hv with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> rw [h]; rw [fset_ne _ _ hm]
  have hcv : ∀ s, o.st.d.curVer s ≤ c.d.curVer s := by
    intro s
    cases s with
    | src i => simp only [XM.DS.curVer]; rw [f2]; exact Nat.le_refl _
    | der m =>
      simp only [XM.DS.curVer]
      by_cases hm : m = k
      · subst hm; exact hdk.2
      · rw [(hne m hm).dver]; exact Nat.le_refl _
  have hcval : ∀ s, c.d.curVer s = o.st.d.curVer s → c.d.cur s = o.st.d.cur s := by
    intro s hs
    cases s with
    | src i => simp only [XM.DS.cur]; rw [f1]
    | der m =>
      simp only [XM.DS.cur]
      by_cases hm : m = k
      · subst hm
        rcases hv with ⟨_, h, _⟩ | ⟨_, _, h, _⟩
        · rw [h]
        · simp only [XM.DS.curVer] at hs; rw [h, fset_same] at hs
          have := hi.dverLe m; omega
      · rw [(hne m hm).dval]
  have hg : Grows o.st c := by
    refine ⟨hcv, hcval, fun j => by rw [f7]; exact Nat.le_refl _, fun j => by rw [f8]; exact Nat.le_refl _,
      fun j _ => ⟨by rw [f10], by rw [f9], by rw [f11]⟩, f5, fun h => by rw [f13]; exact h, fun m => ?_⟩
    by_cases hm : m = k
    · subst hm
      refine .inr ⟨by rw [f6]; simp, ?_, fun _ => by rw [f4]; simp⟩
      rcases hwhy with h | ⟨e, he, h⟩
      · exact .inl h
      · exact .inr ⟨e, he, Nat.lt_of_lt_of_le h (hcv _)⟩
    · exact .inl (hne m hm).kept
  have hdeps : c.d.deps k = o.acc := by rw [f3]; simp
  -- `k` is not below itself, so its records keep their versions
  have hrc : ∀ e ∈ o.acc, c.d.curVer e.sig = e.ver ∧ ∀ m, e.sig = .der m → m < k ∧ Eq1 m o.st c := by
    intro e he
    obtain ⟨_, h2, h3⟩ := hrf e he
    refine ⟨?_, fun m hm => ⟨h3 m hm, hne m (Nat.ne_of_lt (h3 m hm))⟩⟩
    rw [← h2]
    cases hs : e.sig with
    | src i => simp only [XM.DS.curVer]; rw [f2]
    | der m => exact (hne m (Nat.ne_of_lt (h3 m hs))).dver
  have hfr : ∀ m, m < k → XM.fresh o.st.d (.der m) → XM.fresh c.d (.der m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm h
      rw [XM.fresh_der] at h ⊢
      have e1 := hne m (Nat.ne_of_lt hm)
      refine ⟨by rw [e1.dval]; exact h.1, by rw [f5]; exact h.2.1, fun e he => ?_⟩
      rw [e1.deps] at he
      obtain ⟨h1, h2⟩ := h.2.2 e he
      refine ⟨?_, fun j hj => ?_⟩
      · rw [← h1]
        cases hs : e.sig with
        | src i => simp only [XM.DS.curVer]; rw [f2]
        | der j => obtain ⟨hjm, _⟩ := h2 j hs; exact (hne j (by omega)).dver
      · obtain ⟨hjm, hjf⟩ := h2 j hj
        exact ⟨hjm, ih j hjm (by omega) hjf⟩
  have hfk : XM.fresh c.d (.der k) := by
    rw [XM.fresh_der]
    refine ⟨by rw [hvk]; rfl, by rw [f5]; exact hi.force k, fun e he => ?_⟩
    rw [hdeps] at he
    refine ⟨(hrc e he).1, fun m hm => ⟨((hrc e he).2 m hm).1, hfr m ((hrc e he).2 m hm).1 ?_⟩⟩
    have := (hrf e he).1; rw [hm] at this; exact this
  refine ⟨⟨hg, f2, f1, f8, f9, f10, f11, fun m hm => hne m (by omega), fun m => ?_⟩, ?_, hfk,
    ⟨by rw [f6]; simp, by rw [f4]; simp, hvk, hdeps, f12, ?_⟩⟩
  · by_cases hm : m = k
    · subst hm; exact .inr ⟨by rw [f6]; simp, hfk⟩
    · exact .inl (hne m hm)
  · refine ⟨fun i => by rw [f2]; exact Nat.le_trans (hi.sverLe i) hwv, fun j => ?_, fun j e he => ?_, fun j e he m hm => ?_,
      fun j e he m hm => ?_, fun j => ?_, fun j hj => ?_, fun j => by rw [f5]; exact hi.force j, fun j hj => ?_, fun j e he => ?_,
      fun j hj => ?_, fun j r hr ha => ?_⟩
    · by_cases hj : j = k
      · subst hj; exact hdk.1
      · rw [(hne j hj).dver]; exact Nat.le_trans (hi.dverLe j) hwv
    · by_cases hj : j = k
      · subst hj; rw [hdeps] at he; exact (hrec e he).1.mono hg
      · rw [(hne j hj).deps] at he; exact (hi.dep j e he).mono hg
    · by_cases hj : j = k
      · subst hj; rw [hdeps] at he; exact (hrf e he).2.2 m hm
      · rw [(hne j hj).deps] at he; exact hi.below j e he m hm
    · rw [f7]
      by_cases hj : j = k
      · subst hj; rw [hdeps] at he; exact (hrec e he).2 m hm
      · rw [(hne j hj).deps] at he; exact hi.seen j e he m hm
    · by_cases hj : j = k
      · subst hj; rw [f6, hvk]; simp
      · rw [(hne j hj).dval, (hne j hj).runs]; exact hi.noneIff j
    · rw [f7, f8]
      by_cases hjk : j = k
      · subst hjk; exact hread
      · rw [(hne j hjk).runs] at hj; exact hi.why j hj
    · by_cases hjk : j = k
      · subst hjk; rw [f4] at hj; simp at hj
      · rw [(hne j hjk).asg] at hj; rw [f11, (hne j hjk).runs]; exact hi.asg j hj
    · rw [f9]
      by_cases hj : j = k
      · subst hj; rw [hdeps] at he; exact hment e he
      · rw [(hne j hj).deps] at he; exact hi.ment j e he
    · by_cases hjk : j = k
      · subst hjk; rw [f6] at hj; simp at hj
      · rw [(hne j hjk).runs] at hj; rw [(hne j hjk).deps]; exact hi.zero j hj
    · rw [f9]
      by_cases hj : j = k
      · subst hj; rw [hdeps]; rw [hvk] at hr; cases hr; rw [f13]; exact hposs
      · rw [(hne j hj).deps]
        rw [f13]; exact hi.val j r (by rw [← (hne j hj).dval]; exact hr) (by rw [← (hne j hj).asg]; exact ha)
  · rcases hv with ⟨h, _, h', _⟩ | ⟨h, _, h', _⟩
    · rw [ite_eq_left h, h']
    · rw [ite_eq_right (by simp [h]), h']; have := hi.dverLe k; simp; omega

/-! ### UpdateDerived -/

/-- The two outcomes of UpdateDerived of derived `k` from state `a` to state `b` (sec-updatederived):
  * `kept`: every recorded dependency, brought up to date, has its recorded version, and `k` is the same;
  * `evaluated`: `k` had no value, or a recorded dependency, brought up to date, has a newer version; then its
    function was called once, in the state `s`, and the outcome was stored. -/
inductive Outcome (up : Nat → St → St) (k : Nat) (a b : St) : Prop
  | kept : Eq1 k a b → a.d.dval k ≠ none →
      (∀ e ∈ a.d.deps k, XM.fresh b.d e.sig ∧ b.d.curVer e.sig = e.ver) → Outcome up k a b
  | evaluated (s : St) : Eval k a s → Inv s → (a.d.dval k = none → s = a) →
      (a.d.dval k = none ∨ ∃ e ∈ a.d.deps k, e.ver < s.d.curVer e.sig) →
      Stored k a b (exec up (.derived k) (a.fn k) s []) →
      Eval (k + 1) (exec up (.derived k) (a.fn k) s []).st b → Outcome up k a b

/-- UpdateDerived restricted to the deriveds below `k`, as the evaluation of `k` uses it. -/
def upBelow (k : Nat) : Nat → St → St := fun j st => if j < k then upd j st else st

theorem updStep_ok {up : Nat → St → St} {k : Nat} (hup : ∀ j, j < k → UpOK up j) (st : St) (hi : Inv st)
    (hr : 0 < st.rd k ∨ 0 < st.asn k) :
    (Eval (k + 1) st (updStep up k st) ∧ Inv (updStep up k st) ∧ XM.fresh (updStep up k st).d (.der k)) ∧
      Outcome up k st (updStep up k st) := by
  have hq : let q := (if (st.d.dval k).isNone then (true, st) else checkDeps up (st.d.deps k) st)
      Eval k st q.2 ∧ Inv q.2 ∧ (st.d.dval k = none → q.2 = st) ∧
      (q.1 = false → st.d.dval k ≠ none ∧ ∀ e ∈ st.d.deps k, XM.fresh q.2.d e.sig ∧ q.2.d.curVer e.sig = e.ver) ∧
      (q.1 = true → st.d.dval k = none ∨ ∃ e ∈ st.d.deps k, e.ver < q.2.d.curVer e.sig) := by
    dsimp only
    split
    · rename_i h
      exact ⟨Eval.refl _ st, hi, fun _ => rfl, fun h => (by cases h), fun _ => .inl (Option.isNone_iff_eq_none.mp h)⟩
    · rename_i h
      have h : st.d.dval k ≠ none := by simpa using h
      obtain ⟨a, b, c, d⟩ := checkDeps_ok (up := up) k (st.d.deps k) st hi
        (fun e he m hm => ⟨hi.below k e he m hm, hi.seen k e he m hm, hup m (hi.below k e he m hm)⟩)
      refine ⟨a, b, fun h' => absurd h' h, fun hf => ⟨h, c hf⟩, fun ht => ?_⟩
      obtain ⟨e, he, hne⟩ := d ht
      have h1 := (hi.dep k e he).1
      have h2 := a.ver e.sig
      exact .inr ⟨e, he, by omega⟩
  unfold updStep
  generalize (if (st.d.dval k).isNone then (true, st) else checkDeps up (st.d.deps k) st) = q at hq
  obtain ⟨b, s⟩ := q
  dsimp only at hq ⊢
  obtain ⟨hE, hi1, hnone, hfalse, htrue⟩ := hq
  have hk0 := hE.above k (Nat.le_refl _)
  cases b with
  | false =>
    obtain ⟨h1, h3⟩ := hfalse rfl
    refine ⟨⟨hE.weaken (by omega), hi1, ?_⟩, .kept hk0 h1 h3⟩
    show XM.fresh s.d (.der k)
    rw [XM.fresh_der]
    refine ⟨by rw [hk0.dval]; exact Option.isSome_iff_ne_none.mpr h1, hi1.force k, fun e he => ?_⟩
    rw [hk0.deps] at he
    refine ⟨(h3 e he).2, fun m hm => ⟨hi.below k e he m hm, ?_⟩⟩
    have := (h3 e he).1; rw [hm] at this; exact this
  | true =>
    have hw := htrue rfl
    simp only [↓reduceIte]
    have hup' : ∀ j, (Mode.derived k).below j = true → UpOK up j := fun j h => hup j (below_lt h)
    have hfn : s.fn k = st.fn k := by rw [hE.fnE]
    have post := exec_ok (m := .derived k) hup' (s.fn k) s [] (Pre.start hi1)
    have hrf0 : RecFresh k s [] := fun _ h => absurd h List.not_mem_nil
    obtain ⟨_, p2, p3⟩ := exec_poss hup (s.fn k) s [] (Pre.start hi1) hrf0
    obtain ⟨c1, c4⟩ := post.der k rfl
    have hk1 := c1.above k (Nat.le_refl _)
    have hkk := hk0.trans hk1
    generalize ho : exec up (.derived k) (s.fn k) s [] = o at post p2 p3 c1 c4 hk1 hkk
    have hread : 0 < o.st.rd k ∨ 0 < o.st.asn k := by
      rcases hr with h | h
      · exact .inl (Nat.lt_of_lt_of_le h (Nat.le_trans (hE.rd k) (c1.rd k)))
      · exact .inr (Nat.lt_of_lt_of_le h (Nat.le_trans (hE.asn k) (c1.asn k)))
    have hwhy : o.st.d.dval k = none ∨ ∃ e ∈ o.st.d.deps k, e.ver < o.st.d.curVer e.sig := by
      rw [hkk.dval, hkk.deps]
      rcases hw with h | ⟨e, he, h⟩
      · exact .inl h
      · exact .inr ⟨e, he, Nat.lt_of_lt_of_le h (c1.ver _)⟩
    obtain ⟨d1, d2, d3, d4⟩ := commit_ok post.inv post.recs (c4 hrf0) hread hwhy
      (fun e he => by
        rcases p2 e he with h | h
        · exact absurd h List.not_mem_nil
        · rw [c1.fnE]; exact h)
      (by rw [c1.fnE]; exact p3)
    refine ⟨⟨((hE.trans c1).weaken (by omega)).trans d1, d2, d3⟩, .evaluated s hE hi1 hnone hw ?_ ?_⟩
    · rw [← hfn, ho]
      exact ⟨by rw [d4.runs, hkk.runs], d4.asg, d4.dval, d4.deps, d4.host, by rw [← hkk.dval, ← hkk.dver]; exact d4.ver⟩
    · rw [← hfn, ho]; exact d1

/-- **UpdateDerived** (sec-updatederived) of `k` is an evaluation, keeps the invariant, and leaves `k` up to date. -/
theorem upd_ok (k : Nat) : UpOK upd k := by
  intro st hi hr
  rw [upd_eq]
  exact (updStep_ok (fun j hj st' hi' hr' => by simp only [hj, ite_true]; exact upd_ok j st' hi' hr') st hi hr).1
termination_by k

theorem upBelow_ok {k j : Nat} (hj : j < k) : UpOK (upBelow k) j := by
  intro st' hi' hr'; simp only [upBelow, hj, ite_true]; exact upd_ok j st' hi' hr'

/-- **UpdateDerived evaluates only for a changed dependency** (sec-isdirty, sec-updatederived). -/
theorem upd_cases (k : Nat) (st : St) (hi : Inv st) (hr : 0 < st.rd k ∨ 0 < st.asn k) :
    Outcome (upBelow k) k st (upd k st) := by
  rw [upd_eq]
  exact (updStep_ok (fun j hj => upBelow_ok hj) st hi hr).2

theorem checkDeps_id {up : Nat → St → St} {st : St} : ∀ (l : List (Dep Cmp)),
    (∀ e ∈ l, st.d.curVer e.sig = e.ver ∧ bring up e.sig st = st) → checkDeps up l st = (false, st)
  | [], _ => rfl
  | e :: rest, h => by
    obtain ⟨h1, h2⟩ := h e (List.mem_cons_self ..)
    unfold checkDeps
    simp only [h2, h1, ite_true]
    exact checkDeps_id rest (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- UpdateDerived of an up-to-date derived changes nothing, the host state included. -/
theorem upd_fresh (k : Nat) (st : St) (hf : XM.fresh st.d (.der k)) : upd k st = st := by
  rw [upd_eq]
  have hf' := hf
  rw [XM.fresh_der] at hf'
  obtain ⟨h1, h2, h3⟩ := hf'
  have hc : (st.d.dval k).isNone = false := by simp [h1]
  unfold updStep
  simp only [hc, Bool.false_eq_true, ite_false]
  rw [checkDeps_id]
  · rfl
  · intro e he
    obtain ⟨hv, hm⟩ := h3 e he
    refine ⟨hv, ?_⟩
    cases hs : e.sig with
    | src i => rfl
    | der m =>
      obtain ⟨hmk, hfm⟩ := hm m hs
      simp only [bring, hmk, ite_true]
      exact upd_fresh m st hfm
termination_by k

/-! ### Reads -/

/-- The state after a read of derived `k` (sec-get): the read is counted and `k` is brought up to date. -/
def readSt (k : Nat) (st : St) : St := upd k { st with rd := fset st.rd k (st.rd k + 1) }

/-- **A read** (sec-get) of a derived by any program that may read it, tracked or not, brings it up to date and
  completes with its value or by throwing its error. -/
theorem read_eq {m : Mode} {k : Nat} (hm : m.below k = true) (t : Bool) (st : St) (acc : List (Dep Cmp)) :
    (readSig upd m t (.der k) st acc).st = readSt k st ∧
      (readSig upd m t (.der k) st acc).res = (readSt k st).d.cur (.der k) := by
  simp [readSig, hm, readSt]

/-- A read: it is an evaluation that keeps the invariant and leaves the derived up to date, with a value. -/
theorem read_ok (k : Nat) {st : St} (hi : Inv st) :
    Eval (k + 1) st (readSt k st) ∧ Inv (readSt k st) ∧ XM.fresh (readSt k st).d (.der k) ∧
      Outcome (upBelow k) k { st with rd := fset st.rd k (st.rd k + 1) } (readSt k st) := by
  obtain ⟨a, b, c⟩ := upd_ok k _ (count_inv hi k) (.inl (by simp))
  exact ⟨(count_eval (k + 1) st k).trans a, b, c, upd_cases k _ (count_inv hi k) (.inl (by simp))⟩

theorem fresh_cur {st : St} {k : Nat} (h : XM.fresh st.d (.der k)) : st.d.dval k = some (st.d.cur (.der k)) := by
  rw [XM.fresh_der] at h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h.1
  simp [XM.DS.cur, hv]

/-- The reads of the deriveds `ks`, in order, by any readers. -/
def readAll (ks : List Nat) (st : St) : St := ks.foldl (fun s k => readSt k s) st

/-- Any number of reads, in any order, is an evaluation. -/
theorem readAll_ok : ∀ (ks : List Nat) {st : St}, Inv st → ∃ n, Eval n st (readAll ks st) ∧ Inv (readAll ks st) ∧
    ∀ k ∈ ks, XM.fresh (readAll ks st).d (.der k)
  | [], st, hi => ⟨0, Eval.refl 0 st, hi, fun _ h => absurd h List.not_mem_nil⟩
  | k :: ks, st, hi => by
    obtain ⟨a, b, c, _⟩ := read_ok k hi
    obtain ⟨n, a', b', c'⟩ := readAll_ok ks b
    refine ⟨max (k + 1) n, (a.weaken (Nat.le_max_left ..)).trans (a'.weaken (Nat.le_max_right ..)), b', fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | h
    · exact (fresh_frame a' j c).2
    · exact c' j h

/-! ### Histories -/

/-- The invariant of a program with effects. -/
structure WInv (w : W) : Prop where
  st : Inv w.st
  recs : ∀ e, RecOK w.st (w.edeps e)

theorem prog_ok {m : Mode} (c : Code) {st : St} (hi : Inv st) :
    Grows st (exec upd m c st []).st ∧ Inv (exec upd m c st []).st ∧ RecOK (exec upd m c st []).st (exec upd m c st []).acc := by
  have h := exec_ok (m := m) (fun j _ => upd_ok j) c st [] (Pre.start hi)
  exact ⟨h.grows, h.inv, h.recs⟩

theorem exists_bound (l : List (Dep Cmp)) : ∃ k, ∀ e ∈ l, ∀ m, e.sig = .der m → m < k := by
  induction l with
  | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons e l ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max k (XM.sigRank e.sig), fun e' he' m hm => ?_⟩
    rcases List.mem_cons.mp he' with h | h
    · subst h; rw [hm]; simp [XM.sigRank]; omega
    · have := hk e' h m hm; omega

theorem runE_ok (eff : Nat → Code) {w : W} (hw : WInv w) (e : Nat) :
    WInv (runE eff e w) ∧ Grows w.st (runE eff e w).st := by
  obtain ⟨a, b, c⟩ := prog_ok (m := .effect) (eff e) hw.st
  refine ⟨⟨b, fun i => ?_⟩, a⟩
  simp only [runE, fset]
  split
  · exact c
  · exact (hw.recs i).mono a

/-- IsDirty of an effect (sec-isdirty). -/
theorem effect_check {w : W} (hw : WInv w) (e : Nat) :
    let q := checkDeps upd (w.edeps e) w.st
    (∃ k, Eval k w.st q.2) ∧ Inv q.2 ∧
    (q.1 = false → ∀ d ∈ w.edeps e, XM.fresh q.2.d d.sig ∧ q.2.d.curVer d.sig = d.ver) ∧
    (q.1 = true → ∃ d ∈ w.edeps e, q.2.d.curVer d.sig ≠ d.ver) := by
  obtain ⟨k, hk⟩ := exists_bound (w.edeps e)
  obtain ⟨a, b, c, d⟩ := checkDeps_ok (up := upd) k (w.edeps e) w.st hw.st
    (fun x hx m hm => ⟨hk x hx m hm, (hw.recs e x hx).2 m hm, upd_ok m⟩)
  exact ⟨⟨k, a⟩, b, c, d⟩

theorem visit_ok (eff : Nat → Code) {w : W} (hw : WInv w) (e : Nat) :
    WInv (visit eff w e) ∧ Grows w.st (visit eff w e).st := by
  have hq : let q := (if w.eran e then checkDeps upd (w.edeps e) w.st else (true, w.st)); Grows w.st q.2 ∧ Inv q.2 := by
    dsimp only; split
    · obtain ⟨⟨_, a⟩, b, _⟩ := effect_check hw e; exact ⟨a.toGrows, b⟩
    · exact ⟨Grows.refl _, hw.st⟩
  unfold visit
  generalize (if w.eran e then checkDeps upd (w.edeps e) w.st else (true, w.st)) = q at hq
  dsimp only at hq ⊢
  have hw' : WInv { w with st := q.2 } := ⟨hq.2, fun i => (hw.recs i).mono hq.1⟩
  split
  · obtain ⟨a, b⟩ := runE_ok eff hw' e; exact ⟨a, hq.1.trans b⟩
  · exact ⟨hw', hq.1⟩

theorem visits_ok (eff : Nat → Code) : ∀ (l : List Nat) {w : W}, WInv w →
    WInv (l.foldl (visit eff) w) ∧ Grows w.st (l.foldl (visit eff) w).st
  | [], w, hw => ⟨hw, Grows.refl _⟩
  | e :: l, w, hw => by
    obtain ⟨a, b⟩ := visit_ok eff hw e
    obtain ⟨c, d⟩ := visits_ok eff l a
    exact ⟨c, b.trans d⟩

theorem flush_ok (eff : Nat → Code) (n : Nat) : ∀ (r : Nat) {w : W}, WInv w →
    WInv (flush eff n r w) ∧ Grows w.st (flush eff n r w).st
  | 0, w, hw => ⟨hw, Grows.refl _⟩
  | r + 1, w, hw => by
    obtain ⟨a, b⟩ := visits_ok eff (List.range n) hw
    unfold flush
    dsimp only
    split
    · exact ⟨a, b⟩
    · obtain ⟨c, d⟩ := flush_ok eff n r a
      exact ⟨c, b.trans d⟩

/-- Every operation of a history keeps the invariant and is a step. -/
theorem op_ok (eff : Nat → Code) (o : Op) {w : W} (hw : WInv w) : WInv (o.exec eff w).1 ∧ Grows w.st (o.exec eff w).1.st := by
  cases o with
  | run c =>
    obtain ⟨a, b, _⟩ := prog_ok (m := .none) c hw.st
    exact ⟨⟨b, fun e => (hw.recs e).mono a⟩, a⟩
  | flush n r => exact flush_ok eff n r hw

theorem runOps_ok (eff : Nat → Code) : ∀ (ops : List Op) {w : W}, WInv w →
    WInv (runOps eff w ops) ∧ Grows w.st (runOps eff w ops).st
  | [], w, hw => ⟨hw, Grows.refl _⟩
  | o :: ops, w, hw => by
    obtain ⟨a, b⟩ := op_ok eff o hw
    obtain ⟨c, d⟩ := runOps_ok eff ops a
    exact ⟨c, b.trans d⟩

theorem init_winv : WInv W.init := ⟨init_inv, fun _ _ h => absurd h List.not_mem_nil⟩

/-- Every state of a history satisfies the invariant. -/
theorem reach_inv (eff : Nat → Code) (ops : List Op) : WInv (runOps eff W.init ops) := (runOps_ok eff ops init_winv).1

end SvelteReactivity.Pkg05DerivedEffects05
