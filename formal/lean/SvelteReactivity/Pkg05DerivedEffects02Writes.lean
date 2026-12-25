/-
  Annex D.1, package 05-derived-effects-02: the theorems of `derived.override.reset`,
  `derived.override.update`, `derived.no-proxy` and `derived.unsafe-mutation` on the machine of
  `Pkg05DerivedEffects02Machine.lean`.

  Clause references: sec-assignderived, sec-derived-override, sec-createstateproxy, sec-stateproxyset,
  sec-checkmutation, sec-derived-unsafe-mutation, sec-executederived, sec-setderivedvalue.
-/
import SvelteReactivity.Pkg05DerivedEffects02Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects02

open SvelteReactivity SvelteReactivity.Values

variable {P : Type} [DecidableEq P]

/-! ### derived.override.reset -/

/-- The state after an assignment of `v` to derived `d` outside deriveds (AssignDerived, sec-assignderived). -/
def assignSt (g : Graph P) (d : Nat) (v : JV P) (st : St P) : St P :=
  let st1 := upd g d { st with asn := fset st.asn d (st.asn d + 1) }
  { st1 with d := XM.assignStep (store g.N) st1.d d v }

/-- An event handler that assigns `v` to derived `d`. -/
def assignOp (d : Nat) (v : JV P) : Op P := .handler (.act (.assign d v) Code.done)

theorem assignD_run' (g : Graph P) {m : Mode} (hm : m.isDer = false) {d : Nat} {st : St P} (r : Run P)
    (hd : st.made d = true) (v : JV P) : assignD g.N (upd g) m d v st r = ⟨assignSt g d v st, .ok v, r⟩ := by
  simp [assignD, hm, hd, assignSt]

theorem assignOp_run (g : Graph P) {d : Nat} {w : W P} (hd : w.st.made d = true) (v : JV P) :
    (assignOp d v).run g w = ({ w with st := assignSt g d v w.st }, .ok v) := by
  simp only [assignOp, Op.run, exec, step, assignD_run' g (m := .none) rfl {} hd, exec_done]

/-- What an assignment does: before the value is stored, UpdateDerived brings the derived up to date, so that
  its dependencies are those of its last evaluation (step 2 of sec-assignderived; `u`); then the derived holds
  the assigned value, or keeps its value if that is strictly equal (steps 3 and 4), and it is up to date. -/
theorem assign_ok (g : Graph P) (d : Nat) (v : JV P) {st : St P} (hi : Inv g.N st) :
    let u := upd g d { st with asn := fset st.asn d (st.asn d + 1) }
    let b := assignSt g d v st
    Inv g.N b ∧ XM.fresh b.d (.der d) ∧ b.d.deps d = u.d.deps d ∧ b.d.runs d = u.d.runs d ∧ 0 < b.d.runs d ∧
      ∃ v', b.d.dval d = some (.ok v') ∧ (v' = v ∨ jsEq g.N.toPrimOracle v v' = true) := by
  intro u b
  obtain ⟨g1, i1⟩ := asn_grows g.N st d hi
  obtain ⟨hE, hu, hf⟩ : _ ∧ Inv g.N u ∧ XM.fresh u.d (.der d) := upd_ok g d _ i1 (.inr (by simp))
  have hs : u.d.dval d ≠ none := by
    have := hf; rw [XM.fresh_der] at this; exact Option.isSome_iff_ne_none.mp this.1
  have hruns : 0 < u.d.runs d := Nat.pos_of_ne_zero (mt (hu.none_iff d).2 hs)
  rcases assignStep_cases g.N u.d d v with ⟨h, w, hw, he⟩ | ⟨h, _⟩
  · have hb : b = u := by show ({ u with d := XM.assignStep (store g.N) u.d d v } : St P) = u; rw [h]
    rw [hb]; exact ⟨hu, hf, rfl, rfl, hruns, w, hw, .inr he⟩
  · have hb : b = { u with d := XM.ovr u.d d v } := by
      show ({ u with d := XM.assignStep (store g.N) u.d d v } : St P) = _; rw [h]
    have hiB : Inv g.N b := by
      rw [hb]
      refine (ovr_ok (g1.trans hE.toGrows) hu d v (Nat.lt_of_lt_of_le (by simp) (hE.asn d)) hs).2
    refine ⟨hiB, ?_, by rw [hb]; rfl, by rw [hb]; rfl, by rw [hb]; exact hruns, v, by rw [hb]; simp [XM.ovr], .inl rfl⟩
    -- `d` is not one of its own dependencies, and the others are unchanged
    rw [hb]
    have hf' := hf
    rw [XM.fresh_der] at hf' ⊢
    obtain ⟨_, h2, h3⟩ := hf'
    refine ⟨by simp [XM.ovr], h2, fun e he => ?_⟩
    obtain ⟨hv, hm⟩ := h3 e he
    refine ⟨?_, fun m hs' => ?_⟩
    · cases hs' : e.sig with
      | src i => rw [hs'] at hv; exact hv
      | der m =>
        have : m ≠ d := by have := hu.below d e he m hs'; omega
        rw [hs'] at hv; simp only [XM.DS.curVer, XM.ovr] at hv ⊢; rw [fset_ne _ _ this]; exact hv
    · obtain ⟨hlt, hfm⟩ := hm m hs'
      refine ⟨hlt, XM.fresh_frame_lt (st := u.d) (st' := XM.ovr u.d d v) d (fun m' hm' => ?_) rfl m hlt hfm⟩
      have : m' ≠ d := by omega
      simp [XM.ovr, fset, this]

/-- **An assignment to a derived that was never evaluated evaluates it first** (derived.override.reset, step 2
  of sec-assignderived), once, so its dependencies are the signals that this evaluation read
  (`deps_are_reads`), and `override_reset` applies to it as to any other derived. -/
theorem assign_first (g : Graph P) (d : Nat) (v : JV P) {st : St P} (hi : Inv g.N st) (h : st.d.runs d = 0) (c : Code P)
    (hc : (g.decl d).code? = some c) :
    (assignSt g d v st).d.runs d = 1 ∧
    ∃ s, Grows st s ∧ ∀ x, (∃ e ∈ (assignSt g d v st).d.deps d, e.sig = x) ↔
      x ∈ treads g.N (upBelow g d) (.derived d) c s {} := by
  obtain ⟨_, _, h1, h2, h3, _⟩ := assign_ok g d v hi
  obtain ⟨g1, i1⟩ := asn_grows g.N st d hi
  have hr : (0 : Nat) < fset st.asn d (st.asn d + 1) d := by simp
  have ho := upd_cases g d _ i1 (.inr hr)
  have hrun : (upd g d { st with asn := fset st.asn d (st.asn d + 1) }).d.runs d = 1 := by
    cases ho with
    | kept h' => rw [h2, h'.runs] at h3; exact absurd h3 (by show ¬ 0 < st.d.runs d; omega)
    | evaluated _ _ _ _ _ h' => rw [h'.runs]; show st.d.runs d + 1 = 1; omega
  refine ⟨by rw [h2, hrun], ?_⟩
  rw [h1]
  obtain ⟨s, hg, hs⟩ := deps_are_reads g i1 d (.inr hr) c hc (by rw [hrun]; show 1 ≠ st.d.runs d; omega)
  exact ⟨s, g1.trans hg, hs⟩

/-- **An assigned value is discarded once a dependency changes** (derived.override.reset). Assign `v` to `d` in any
  state, also if `d` was never evaluated; let any operations follow, and read `d`. If one of the
  dependencies of `d` changed (a source, or a derived with another value), then the function of `d` was
  called again since the assignment; and if `d` was not assigned again, it holds no assigned value: the
  read completes with the completion `res` of its last evaluation, or with the value that it kept because
  `res` is strictly equal to it. -/
theorem override_reset (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true) (v : JV P)
    (ops : List (Op P)) :
    let w1 := ((assignOp d v).run g w).1
    let r := (readOp d).run g (runOps g w1 ops)
    (∃ e ∈ w1.st.d.deps d, r.1.st.d.curVer e.sig ≠ w1.st.d.curVer e.sig) →
    w1.st.d.runs d < r.1.st.d.runs d ∧
    (r.1.st.asn d = w1.st.asn d → r.1.st.d.asg d = false ∧
      ∃ res, r.1.st.last d = some res ∧ (r.2 = res ∨ same g.N (some r.2) res = true)) := by
  intro w1 r hch
  obtain ⟨hw1, hl1⟩ := op_ok g (assignOp d v) hw
  obtain ⟨hw2, hl2⟩ := runOps_ok g ops hw1
  obtain ⟨hw3, hl3⟩ := op_ok g (readOp d) hw2
  have hd2 : (runOps g w1 ops).st.made d = true := hl2.st.made d (hl1.st.made d hd)
  have f1 : XM.fresh w1.st.d (.der d) := by
    show XM.fresh ((assignOp d v).run g w).1.st.d _
    rw [assignOp_run g hd]; exact (assign_ok g d v hw.st).2.1
  have hr : r = _ := readOp_run g hd2
  obtain ⟨_, _, f3, hsome, _⟩ := read_ok g d hw2.st
  obtain ⟨h1, h2⟩ := changed_reruns (hl2.trans hl3).st f1 (show XM.fresh r.1.st.d (.der d) by rw [hr]; exact f3) hch
  refine ⟨h1, fun ha => ⟨h2 ha, ?_⟩⟩
  have hsome' : r.1.st.d.dval d ≠ none := by rw [hr]; exact hsome
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hsome'
  have h2r : r.2 = x := by
    have : r.2 = r.1.st.d.cur (.der d) := by rw [hr]
    rw [this]; simp only [XM.DS.cur]; rw [hx]; rfl
  obtain ⟨res, h3, h4⟩ := hw3.st.last d x hx (h2 ha)
  exact ⟨res, h3, by rw [h2r]; exact h4⟩

/-- **A direct dependency on a source** (derived.override.reset): the hypothesis of `override_reset` holds when a
  source that `d` depends on is written with a value that is not strictly equal to its value. -/
theorem write_changes (N : Ora P) (i : Nat) (v : JV P) (st : St P) (hi : Inv N st)
    (hne : jsEq N.toPrimOracle v (st.d.sval i) = false) {b : St P}
    (hg : Grows { st with d := XM.setS (store N) i v st.d } b) : b.d.curVer (.src i) ≠ st.d.curVer (.src i) := by
  have h1 := hg.ver (.src i)
  have h2 := hi.sverLe i
  have h3 : (XM.setS (store N) i v st.d).sver i = st.d.wv + 1 := by
    simp [XM.setS, XM.XGraph.srcEquals, store, hne]
  simp only [XM.DS.curVer] at h1 ⊢
  omega

/-- **The assigned value holds until then** (derived.override.reset, derived.override): if no dependency changed and
  `d` was not assigned again, a later read returns the assigned value (or the value strictly equal to it
  that `d` had), without an evaluation. -/
theorem override_holds (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true) (v : JV P)
    (ops : List (Op P)) :
    let w1 := ((assignOp d v).run g w).1
    let r := (readOp d).run g (runOps g w1 ops)
    r.1.st.cuts d = w1.st.cuts d → r.1.st.asn d = w1.st.asn d → Unchanged d w1.st r.1.st →
    r.1.st.d.runs d = w1.st.d.runs d ∧ ∃ v', r.2 = .ok v' ∧ (v' = v ∨ jsEq g.N.toPrimOracle v v' = true) := by
  intro w1 r hc ha hu
  obtain ⟨hw1, hl1⟩ := op_ok g (assignOp d v) hw
  obtain ⟨hw2, hl2⟩ := runOps_ok g ops hw1
  obtain ⟨_, hl3⟩ := op_ok g (readOp d) hw2
  have hd2 : (runOps g w1 ops).st.made d = true := hl2.st.made d (hl1.st.made d hd)
  have e1 : w1.st = assignSt g d v w.st := by
    show ((assignOp d v).run g w).1.st = _; rw [assignOp_run g hd]
  obtain ⟨_, f1, _, _, _, v', hv, hv'⟩ := assign_ok g d v hw.st
  have hr : r = _ := readOp_run g hd2
  have hk := no_eval (hl2.trans hl3).st (e1 ▸ f1) hc hu
  refine ⟨hk.runs, v', ?_, hv'⟩
  have h1 := (hk.val (hk.ver ha)).1
  have h2 : r.2 = r.1.st.d.cur (.der d) := by rw [hr]
  rw [h2]; simp only [XM.DS.cur]
  rw [show r.1.st.d.dval d = w1.st.d.dval d from h1, e1, hv]; rfl

/-! ### derived.override.update -/

/-- **Update expressions on Numbers** (derived.override.update, ECMA-262): `1` is added (or subtracted); a prefix
  expression is the new value, a postfix one the converted old value. -/
theorem updateExpr_num (N : Ora P) (pre inc : Bool) (v : JV P) (p : P) (h : N.toNumeric v = some (.num p)) :
    updateExpr N pre inc v = some (if pre then .prim (N.addNum p inc) else .prim p, .prim (N.addNum p inc)) := by
  cases pre <;> simp [updateExpr, h, Numeric.val]

/-- **Update expressions on BigInts** (derived.override.update): `1n` is added (or subtracted), with the addition of
  BigInts. -/
theorem updateExpr_big (N : Ora P) (pre inc : Bool) (v : JV P) (p : P) (h : N.toNumeric v = some (.big p)) :
    updateExpr N pre inc v = some (if pre then .prim (N.addBig p inc) else .prim p, .prim (N.addBig p inc)) := by
  cases pre <;> simp [updateExpr, h, Numeric.val]

/-- **Update expressions on a derived** (derived.override.update), in an event handler or an effect. The derived is
  read (`st1`: brought up to date). If the read throws, the expression throws the same value and assigns
  nothing. Otherwise, with `old` the value read, the expression evaluates like the one on an ordinary variable
  that holds `old` (`updateExpr`): it completes with the same value, and the new value is assigned with
  AssignDerived; if ToNumeric throws, so does the expression, and nothing is assigned. -/
theorem update_derived (g : Graph P) {m : Mode} (hm : m.isDer = false) {st : St P} (hi : Inv g.N st) (r : Run P)
    (d : Nat) (hd : st.made d = true) (pre inc : Bool) :
    let st1 := readSt g d st
    let o := step g.N (upd g) m (.update d pre inc) st r
    match st1.d.cur (.der d) with
    | .error x => o.res = .error x ∧ o.st = st1
    | .ok old =>
      match updateExpr g.N pre inc old with
      | none => o.res = .error (.obj st1.heap.length) ∧ o.st = { st1 with heap := st1.heap ++ [.err "TypeError"] }
      | some (res, new) => o.res = .ok res ∧ o.st = assignSt g d new st1 := by
  intro st1 o
  have hb : m.below d = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  obtain ⟨h1, h2⟩ := readSig_der g (m := m) true r hd hb
  have ho : o = step g.N (upd g) m (.update d pre inc) st r := rfl
  simp only [step] at ho
  generalize hq : readSig (upd g) m true (.der d) st r = q at h1 h2 ho
  have e1 : q.st = st1 := h1
  have e2 : q.res = st1.d.cur (.der d) := h2
  have hmade : st1.made d = true := by
    rw [(read_ok g d hi).1.madeE]; exact hd
  rw [← e2]
  split
  · rename_i x hx; rw [hx] at ho; rw [ho]; exact ⟨rfl, e1⟩
  · rename_i old hx
    rw [hx] at ho; dsimp only at ho
    split
    · rename_i hn; rw [hn] at ho; rw [ho]; simp only [throwErr, e1]; exact ⟨trivial, trivial⟩
    · rename_i res new hn
      rw [hn] at ho; dsimp only at ho
      rw [assignD_run' g hm _ (by rw [e1]; exact hmade)] at ho
      rw [ho, e1]; exact ⟨rfl, rfl⟩

/-! ### derived.no-proxy -/

/-- **The value of a derived is what its function returned** (derived.no-proxy). When a read evaluates `d`, whose
  function was called in the state `s` and returned `v`, and `v` is not strictly equal to the previous value,
  the read returns `v` itself (for an object, the same address), and the objects are those that existed when
  the function returned: no state proxy is created for `v` (compare `state_proxifies`). -/
theorem value_as_returned (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true)
    (hr : ((readOp d).run g w).1.st.d.runs d ≠ w.st.d.runs d) :
    ∃ s, Grows w.st s ∧ (call g.N (upBelow g d) d (g.decl d) s).st.heap = ((readOp d).run g w).1.st.heap ∧
      ∀ v, (call g.N (upBelow g d) d (g.decl d) s).res = .ok v → same g.N (w.st.d.dval d) (.ok v) = false →
        ((readOp d).run g w).2 = .ok v := by
  rw [readOp_run g hd] at hr ⊢
  dsimp only at hr ⊢
  obtain ⟨_, _, _, _, ho⟩ := read_ok g d hw.st
  have hq : Grows w.st { w.st with rd := fset w.st.rd d (w.st.rd d + 1) } := by
    have hq : Quiet 0 w.st { w.st with rd := fset w.st.rd d (w.st.rd d + 1) } :=
      { Quiet.refl 0 w.st with rd := fun i => by simp only [fset]; split <;> simp_all }
    exact (hq.eval (k := 0)).toGrows
  cases ho with
  | kept h => exact absurd h.runs hr
  | evaluated s h1 _ _ _ h2 _ h4 =>
    refine ⟨s, hq.trans h1.toGrows, h4.symm, fun v hv hne => ?_⟩
    rw [hv] at h2
    simp only [XM.DS.cur]; rw [(h2.ne hne).1]; rfl

/-- `$state(v)` of a plain object is, unlike the value of a derived, a new state proxy (sec-createstateproxy). -/
theorem state_proxifies (N : Ora P) (up : Nat → St P → St P) (m : Mode) (a : Nat) (ps : List (String × JV P)) (st : St P)
    (r : Run P) (h : st.heap[a]? = some (.plain ps)) :
    (step N up m (.state (.obj a)) st r).res = .ok (.obj st.heap.length) ∧ a ≠ st.heap.length ∧
      (step N up m (.state (.obj a)) st r).st.heap[st.heap.length]? = some (.proxy st.nsrc (ps.map (·.1))) := by
  refine ⟨by simp [step, proxify, h], ?_, by simp [step, proxify, h]⟩
  have := (List.getElem?_eq_some_iff.mp h).1; omega

/-- **A write to a property of a plain object** (derived.no-proxy): it changes the object and nothing else, for any
  running code; no value, no version and no dependency changes. -/
theorem plain_write (N : Ora P) (up : Nat → St P → St P) (m : Mode) (a : Nat) (ps : List (String × JV P)) (key : String)
    (v : JV P) (st : St P) (r : Run P) (h : st.heap[a]? = some (.plain ps)) :
    step N up m (.setProp (.obj a) key v) st r =
      ⟨{ st with heap := st.heap.set a (.plain (putProp ps key v)) }, .ok v, r⟩ := by
  simp [step, h]

/-- **A read of a property of a plain object is not a dependency** (derived.no-proxy). -/
theorem plain_read (N : Ora P) (up : Nat → St P → St P) (m : Mode) (a : Nat) (ps : List (String × JV P)) (key : String)
    (st : St P) (r : Run P) (h : st.heap[a]? = some (.plain ps)) :
    step N up m (.prop (.obj a) key) st r = ⟨st, .ok ((ps.lookup key).getD .undef), r⟩ := by
  simp [step, h]

/-- Every effect has run, and its dependencies are up to date with the recorded versions, as after a flush. -/
def Settled (g : Graph P) (w : W P) : Prop :=
  ∀ e, e < g.nEff → w.eran e = true ∧ ∀ dp ∈ w.edeps e, XM.fresh w.st.d dp.sig ∧ w.st.d.curVer dp.sig = dp.ver

/-- A visit that does not run its effect only evaluates deriveds, after which the dependencies of the effect are
  up to date. -/
theorem visit_kept (g : Graph P) {w : W P} (hw : WInv g.N w) (e : Nat) (h : (visit g w e).eruns e = w.eruns e) :
    (∃ k, Eval k 0 w.st (visit g w e).st) ∧ (visit g w e).eruns = w.eruns ∧ (visit g w e).edeps = w.edeps ∧
      (visit g w e).eran = w.eran ∧ w.eran e = true ∧
      ∀ dp ∈ w.edeps e, XM.fresh (visit g w e).st.d dp.sig ∧ (visit g w e).st.d.curVer dp.sig = dp.ver := by
  unfold visit at h ⊢
  by_cases hr : w.eran e = true
  · obtain ⟨k, hk⟩ := exists_bound (w.edeps e)
    obtain ⟨a, _, c, _⟩ := checkDeps_ok (N := g.N) (up := upd g) k 0 (w.edeps e) w.st hw.st (Nat.zero_le _)
      (fun dp hd m hm => ⟨hk dp hd m hm, (hw.recs e dp hd).2 m hm, upd_ok g m⟩)
    simp only [hr, ite_true] at h ⊢
    cases hq : (checkDeps (upd g) (w.edeps e) w.st).1 with
    | true => rw [hq] at h; simp [runE] at h
    | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨⟨k, a⟩, trivial, trivial, trivial, trivial, c hq⟩
  · simp only [Bool.not_eq_true] at hr
    simp [hr, runE] at h

theorem visits_kept (g : Graph P) : ∀ (l : List Nat) {w : W P}, WInv g.N w →
    (∀ e ∈ l, (l.foldl (visit g) w).eruns e = w.eruns e) →
    (l.foldl (visit g) w).edeps = w.edeps ∧ (l.foldl (visit g) w).eran = w.eran ∧
    (∀ s, XM.fresh w.st.d s → XM.fresh (l.foldl (visit g) w).st.d s ∧
      (l.foldl (visit g) w).st.d.curVer s = w.st.d.curVer s) ∧
    (∀ e ∈ l, w.eran e = true ∧ ∀ dp ∈ w.edeps e, XM.fresh (l.foldl (visit g) w).st.d dp.sig ∧
      (l.foldl (visit g) w).st.d.curVer dp.sig = dp.ver)
  | [], w, _, _ => ⟨rfl, rfl, fun _ h => ⟨h, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, w, hw, h => by
    rw [List.foldl_cons] at h ⊢
    obtain ⟨h1, h2⟩ := visit_ok g hw x
    have mono : ∀ e, (visit g w x).eruns e ≤ (l.foldl (visit g) (visit g w x)).eruns e := fun e => by
      rcases (visits_ok g l h1).2.eff e with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    have mono' : ∀ e, w.eruns e ≤ (visit g w x).eruns e := fun e => by
      rcases h2.eff e with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    obtain ⟨⟨k, hE⟩, e1, e2, e3, e4, e5⟩ := visit_kept g hw x (by
      have := h x (List.mem_cons_self ..); have := mono x; have := mono' x; omega)
    obtain ⟨f1, f2, f3, f4⟩ := visits_kept g l h1 (fun e he => by rw [e1]; exact h e (List.mem_cons_of_mem _ he))
    refine ⟨f1.trans e2, f2.trans e3, fun s hs => ?_, fun e he => ?_⟩
    · obtain ⟨g1, g2⟩ := fresh_sig hE hs
      obtain ⟨g3, g4⟩ := f3 s g1
      exact ⟨g3, g4.trans g2⟩
    · rcases List.mem_cons.mp he with he | he
      · subst he
        refine ⟨e4, fun dp hd => ?_⟩
        obtain ⟨g1, g2⟩ := e5 dp hd
        obtain ⟨g3, g4⟩ := f3 _ g1
        exact ⟨g3, g4.trans g2⟩
      · rw [← e3, ← e2]; exact f4 e he

/-- **A flush settles the effects**: when its last round runs no effect, the state after it is settled. So the
  hypothesis of `plain_not_reactive` is what a flush establishes. -/
theorem round_settles (g : Graph P) {w : W P} (hw : WInv g.N w) (h : ∀ e, e < g.nEff → (round g w).eruns e = w.eruns e) :
    Settled g (round g w) := by
  obtain ⟨h1, h2, _, h4⟩ := visits_kept g (List.range g.nEff) hw (fun e he => h e (List.mem_range.mp he))
  intro e he
  show (List.foldl (visit g) w (List.range g.nEff)).eran e = true ∧ _
  rw [show (round g w).edeps = w.edeps from h1, h2]
  exact h4 e (List.mem_range.mpr he)

theorem visit_settled (g : Graph P) (w : W P) (e : Nat) (h : w.eran e = true ∧ ∀ dp ∈ w.edeps e,
    XM.fresh w.st.d dp.sig ∧ w.st.d.curVer dp.sig = dp.ver) : visit g w e = w := by
  unfold visit
  rw [h.1]
  simp only [ite_true]
  rw [checkDeps_id]
  · rfl
  · intro dp hd
    obtain ⟨h1, h2⟩ := h.2 dp hd
    refine ⟨h2, ?_⟩
    cases hs : dp.sig with
    | src i => rfl
    | der m => rw [hs] at h1; exact upd_fresh g m w.st h1

theorem flush_settled (g : Graph P) (w : W P) (h : Settled g w) : ∀ n, flush g n w = w := by
  have hr : round g w = w := by
    unfold round
    have : ∀ l : List Nat, (∀ e ∈ l, e < g.nEff) → l.foldl (visit g) w = w := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons e l ih =>
        intro hl
        rw [List.foldl_cons, visit_settled g w e (h e (hl e (List.mem_cons_self ..)))]
        exact ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
    exact this _ (fun e he => List.mem_range.mp he)
  intro n
  cases n with
  | zero => rfl
  | succ n => simp only [flush, hr]; simp

/-- **Mutating a plain object that a derived returned is not reactive** (derived.no-proxy). In a settled state, an
  event handler writes a property of a plain object `a` (one that a derived returned, or any other), and a
  flush follows: no effect runs and no derived is evaluated; the only change is that of the object. And every
  derived that was up to date still is, so its next read evaluates nothing and returns the same object. -/
theorem plain_not_reactive (g : Graph P) {w : W P} (hs : Settled g w) (a : Nat) (ps : List (String × JV P)) (key : String)
    (v : JV P) (h : w.st.heap[a]? = some (.plain ps)) (n : Nat) :
    let w1 := runOps g w [.handler (.act (.setProp (.obj a) key v) Code.done), .flush n]
    w1 = { w with st := { w.st with heap := w.st.heap.set a (.plain (putProp ps key v)) } } ∧
    ∀ d, XM.fresh w.st.d (.der d) → (readSt g d w1.st).d = w.st.d := by
  have e : runOps g w [.handler (.act (.setProp (.obj a) key v) Code.done), .flush n] =
      { w with st := { w.st with heap := w.st.heap.set a (.plain (putProp ps key v)) } } := by
    simp only [runOps, List.foldl_cons, List.foldl_nil, Op.run, exec, plain_write _ _ _ _ _ _ _ _ _ h, exec_done]
    have hs' : Settled g { w with st := { w.st with heap := w.st.heap.set a (.plain (putProp ps key v)) } } := hs
    exact flush_settled g _ hs' n
  refine ⟨e, fun d hf => ?_⟩
  rw [e]
  have h1 := upd_fresh g d { w.st with heap := w.st.heap.set a (.plain (putProp ps key v)), rd := fset w.st.rd d (w.st.rd d + 1) } hf
  simp only [readSt, h1]

/-- **A read of a property of a state proxy is a dependency** on the source of the property (derived.no-proxy,
  sec-stateproxyget), for a running derived or effect that did not create the proxy, wherever the proxy comes
  from. -/
theorem proxy_read (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m ≠ .none) (a ver : Nat) (keys : List String)
    (key : String) (i : Nat) (st : St P) (r : Run P) (h : st.heap[a]? = some (.proxy ver keys))
    (hi : propSrc ver keys key = some i) (ho : i ∉ r.own) :
    (step N up m (.prop (.obj a) key) st r).res = .ok (st.d.sval i) ∧
      ∃ e ∈ (step N up m (.prop (.obj a) key) st r).run.acc, e.sig = .src i := by
  refine ⟨by simp [step, h, hi, readSig], ?_⟩
  rw [step_sigs N up hm]
  exact .inr (by simp [Act.reads, h, hi, recorded, ho, Option.filter])

/-- An effect that recorded source `i` with an older version runs when a flush visits it. -/
theorem visit_runs (g : Graph P) {w : W P} (hw : WInv g.N w) (e i : Nat)
    (h : ∃ dp ∈ w.edeps e, dp.sig = .src i ∧ dp.ver < w.st.d.sver i) : w.eruns e < (visit g w e).eruns e := by
  obtain ⟨dp, hd, hs, hv⟩ := h
  unfold visit
  by_cases hr : w.eran e = true
  · simp only [hr, ite_true]
    obtain ⟨a, _, c, _⟩ := checkAll_ok g w.st hw.st (w.edeps e) (hw.recs e)
    cases hq : (checkDeps (upd g) (w.edeps e) w.st).1 with
    | true => simp [runE]
    | false =>
      exfalso
      have h1 := (c hq dp hd).2
      have h2 := a.ver dp.sig
      rw [hs] at h1 h2; simp only [XM.DS.curVer] at h1 h2; omega
  · simp only [Bool.not_eq_true] at hr
    simp [hr, runE]

theorem visits_run (g : Graph P) (e i : Nat) : ∀ (l : List Nat) {w : W P}, WInv g.N w → e ∈ l →
    (∃ dp ∈ w.edeps e, dp.sig = .src i ∧ dp.ver < w.st.d.sver i) → w.eruns e < (l.foldl (visit g) w).eruns e
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | x :: l, w, hw, h, hd => by
    obtain ⟨h1, h2⟩ := visit_ok g hw x
    have h3 := (visits_ok g l h1).2.eff e
    have hle : (visit g w x).eruns e ≤ (l.foldl (visit g) (visit g w x)).eruns e := by
      rcases h3 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    rw [List.foldl_cons]
    rcases h2.eff e with ⟨x1, x2, _⟩ | ⟨x1, _⟩
    · by_cases hx : x = e
      · subst hx; have := visit_runs g hw x i hd; omega
      · have hl : e ∈ l := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hx
          · exact h
        have := visits_run g e i l h1 hl (by
          obtain ⟨dp, hd1, hd2, hd3⟩ := hd
          refine ⟨dp, x2 ▸ hd1, hd2, Nat.lt_of_lt_of_le hd3 ?_⟩
          exact h2.st.ver (.src i))
        omega
    · omega

/-- The source of a property of a state proxy exists. -/
theorem propSrc_lt {st : St P} (hx : ProxOK st) {a ver : Nat} {keys : List String} {key : String} {i : Nat}
    (h : st.heap[a]? = some (.proxy ver keys)) (hi : propSrc ver keys key = some i) : i < st.nsrc := by
  have h1 := hx a ver keys h
  simp only [propSrc, Option.map_eq_some_iff] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have : j < keys.length := by
    rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at hj
    exact hj.1
  omega

/-- **Mutating a state proxy that a derived returned is reactive** (derived.no-proxy, sec-stateproxyset). An event
  handler writes a property of the state proxy `a` whose source is `i`, and the assigned value (after
  CreateStateProxy) is not strictly equal to the value of the property. Then the property has the new value and
  a new version; every effect that depends on it runs in the next flush; and every up-to-date derived that
  depends on it is evaluated by its next read. -/
theorem proxy_reactive (g : Graph P) {w : W P} (hw : WInv g.N w) (a ver : Nat) (keys : List String) (key : String) (i : Nat)
    (v : JV P) (h : w.st.heap[a]? = some (.proxy ver keys)) (hp : propSrc ver keys key = some i)
    (hne : jsEq g.N.toPrimOracle (proxify v w.st {}).2.1 (w.st.d.sval i) = false) :
    let w1 := ((Op.handler (.act (.setProp (.obj a) key v) Code.done)).run g w).1
    w1.st.d.sval i = (proxify v w.st {}).2.1 ∧ w.st.d.sver i < w1.st.d.sver i ∧
    (∀ e n, e < g.nEff → (∃ dp ∈ w.edeps e, dp.sig = .src i) → w.eruns e < (flush g (n + 1) w1).eruns e) ∧
    (∀ d, XM.fresh w.st.d (.der d) → (∃ dp ∈ w.st.d.deps d, dp.sig = .src i) →
      w.st.d.runs d < (readSt g d w1.st).d.runs d) := by
  intro w1
  have hsrc : i < w.st.nsrc := propSrc_lt hw.st.prox h hp
  obtain ⟨hw1, hl⟩ : WInv g.N w1 ∧ Later w w1 := op_ok g (Op.handler (.act (.setProp (.obj a) key v) Code.done)) hw
  have e1 : w1 = { w with st := writeSrc g.N .none i (proxify v w.st {}).2.1 (proxify v w.st {}).1 } := by
    show ((Op.handler (.act (.setProp (.obj a) key v) Code.done)).run g w).1 = _
    simp [Op.run, exec, step, h, hp, rejects, Mode.isDer, exec_done]
  obtain ⟨hq, _, _⟩ := proxify_quiet (n := w.st.nsrc) v w.st {} (Nat.le_refl _)
  have hd1 : w1.st.d = { (proxify v w.st {}).1.d with
      sval := fset (proxify v w.st {}).1.d.sval i (proxify v w.st {}).2.1,
      sver := fset (proxify v w.st {}).1.d.sver i ((proxify v w.st {}).1.d.wv + 1), wv := (proxify v w.st {}).1.d.wv + 1 } := by
    rw [e1]
    have hs := hq.sval i hsrc
    simp [writeSrc, Mode.isDer, XM.setS, XM.XGraph.srcEquals, store, hs, hne]
  have hver : w.st.d.sver i < w1.st.d.sver i := by
    rw [hd1]; simp only [fset_same, hq.wv]; have := hw.st.sverLe i; omega
  have hed : w1.edeps = w.edeps ∧ w1.eruns = w.eruns := by rw [e1]; exact ⟨rfl, rfl⟩
  refine ⟨by rw [hd1]; simp, hver, fun e n he hdep => ?_, fun d hf hdep => ?_⟩
  · obtain ⟨dp, hd, hs⟩ := hdep
    have h1 := visits_run g e i (List.range g.nEff) hw1 (List.mem_range.mpr he)
      ⟨dp, by rw [hed.1]; exact hd, hs, by
        have := (hw.recs e dp hd).1; rw [hs] at this; simp only [XM.DS.curVer] at this
        exact Nat.lt_of_le_of_lt this hver⟩
    rw [hed.2] at h1
    unfold flush round
    dsimp only
    split
    · exact h1
    · have h2 := (flush_ok g n (visits_ok g (List.range g.nEff) hw1).1).2.eff e
      rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
  · obtain ⟨dp, hd, hs⟩ := hdep
    obtain ⟨hE, _, hf2, _, _⟩ := read_ok g d hw1.st
    refine (changed_reruns (hl.st.trans hE.toGrows) hf hf2 ⟨dp, hd, ?_⟩).1
    have := hE.ver (.src i)
    rw [hs]; simp only [XM.DS.curVer] at this ⊢; omega

/-! ### derived.unsafe-mutation -/

/-- The operation `a` writes state that existed when the running evaluation started, `n` being the number of sources
  then: a state variable, a property of a state proxy, or a derived (no derived is created during an evaluation
  in this model). -/
def WritesOld (n : Nat) (st : St P) : Act P → Prop
  | .set i _ => i < n
  | .setProp (.obj a) _ _ => ∃ ver keys, st.heap[a]? = some (.proxy ver keys) ∧ ver < n
  | .assign _ _ => True
  | _ => False

/-- **A write during the evaluation of a derived throws** (derived.unsafe-mutation). While derived `k` is the active
  reaction (`Pre` holds at every point of its evaluation, `exec_ok`; `n` is the number of sources when it
  started), a write to a state variable, to a state proxy or to a derived that was not created during the
  evaluation throws a new error with code `state_unsafe_mutation`, and writes nothing. The code of a function
  called by the function of the derived is part of its code, so the same holds for it. -/
theorem write_rejected {N : Ora P} (up : Nat → St P → St P) {k n : Nat} {st : St P} {r : Run P} (hp : Pre N (.derived k) n st r)
    (a : Act P) (ha : WritesOld n st a) : step N up (.derived k) a st r = throwErr "state_unsafe_mutation" st r := by
  have hrej : ∀ i, i < n → rejects (.derived k) r i = true := by
    intro i hi
    have : i ∉ r.own := fun h => by have := hp.own rfl i h; omega
    simp [rejects, Mode.isDer, this]
  cases a with
  | set i v => simp [step, hrej i ha]
  | setProp o key v =>
    cases o with
    | obj a => obtain ⟨ver, keys, h, hv⟩ := ha; simp [step, h, hrej ver hv]
    | undef => exact absurd ha id
    | prim _ => exact absurd ha id
  | assign d v => simp [step, assignD, Mode.isDer]
  | get _ _ => exact absurd ha id
  | prop _ _ => exact absurd ha id
  | update _ _ _ => exact absurd ha id
  | obj _ => exact absurd ha id
  | state _ => exact absurd ha id
  | signal => exact absurd ha id

/-- **An update expression on a derived during the evaluation of another one** (derived.unsafe-mutation): if the read
  completes with a value that ToNumeric converts, the assignment throws `state_unsafe_mutation`. -/
theorem update_rejected {N : Ora P} (up : Nat → St P → St P) (k d : Nat) (pre inc : Bool) (st : St P) (r : Run P) (old : JV P)
    (h : (readSig up (.derived k) true (.der d) st r).res = .ok old) (hn : N.toNumeric old ≠ none) :
    ∃ s : St P, s = (readSig up (.derived k) true (.der d) st r).st ∧
      (step N up (.derived k) (.update d pre inc) st r).res = .error (.obj s.heap.length) ∧
      (step N up (.derived k) (.update d pre inc) st r).st = { s with heap := s.heap ++ [.err "state_unsafe_mutation"] } := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
  have hu : ∃ y, updateExpr N pre inc old = some y := by simp [updateExpr, hx]
  obtain ⟨⟨a, b⟩, hu⟩ := hu
  simp [step, h, hu, assignD, Mode.isDer, throwErr, Except.map]

/-- **An evaluation of a derived writes no state that existed before it** (derived.unsafe-mutation), whatever its function
  and the functions that it calls do, and also if they catch the exceptions: the sources that existed keep
  their values and their versions, no assignment to a derived is performed, and a derived that is not evaluated is
  the same. It holds for every reader, since a read by an effect, by an event handler or by another derived is
  the same UpdateDerived (`readSig_der`). -/
theorem evaluation_writes_nothing (g : Graph P) {st : St P} (hi : Inv g.N st) (d : Nat) :
    let b := readSt g d st
    (∀ i, i < st.nsrc → b.d.sval i = st.d.sval i ∧ b.d.sver i = st.d.sver i) ∧ b.asn = st.asn ∧
      ∀ m, b.d.runs m = st.d.runs m → b.d.dval m = st.d.dval m ∧ b.d.dver m = st.d.dver m := by
  intro b
  obtain ⟨hE, _⟩ := read_ok g d hi
  exact ⟨fun i h => ⟨hE.sval i h, by rw [hE.sver]⟩, hE.asnE, fun m h => ⟨(hE.same m h).dval, (hE.same m h).dver⟩⟩

/-- State that existed still exists later: `WritesOld` holds for the same operation at every later point. -/
theorem WritesOld.mono {n : Nat} {a b : St P} (hg : Grows a b) {x : Act P} (h : WritesOld n a x) : WritesOld n b x := by
  cases x with
  | setProp o key v =>
    cases o with
    | obj o =>
      obtain ⟨ver, keys, h1, h2⟩ := h
      obtain ⟨y, hy, hk⟩ := hg.heap o _ h1
      simp only [SameKind] at hk; subst hk
      exact ⟨ver, keys, hy, h2⟩
    | undef => exact h
    | prim _ => exact h
  | _ => exact h

/-- `c` followed, if it completes normally with `v`, by `k v`. -/
def Code.andThen : Code P → (JV P → Code P) → Code P
  | .ret v, k => k v
  | .throw x, _ => .throw x
  | .act a k', k => .act a (fun r => (k' r).andThen k)
  | .var v k', k => .var v (fun i => (k' i).andThen k)

theorem exec_andThen (N : Ora P) (up : Nat → St P → St P) (m : Mode) (k : JV P → Code P) : ∀ (c : Code P) (st : St P) (r : Run P),
    exec N up m (c.andThen k) st r = match (exec N up m c st r).res with
      | .ok v => exec N up m (k v) (exec N up m c st r).st (exec N up m c st r).run
      | .error _ => exec N up m c st r
  | .ret v, st, r => rfl
  | .throw x, st, r => rfl
  | .act a k', st, r => by simp only [Code.andThen, exec]; exact exec_andThen N up m k (k' _) _ _
  | .var v k', st, r => by simp only [Code.andThen, exec]; exact exec_andThen N up m k (k' _) _ _

/-- **The exception reaches the readers of the derived** (derived.unsafe-mutation, derived.error). If the function of `d`
  runs any code `c` that completes normally, and then a write to state that existed when the evaluation started,
  without catching the exception, then the evaluation completes with an error with code
  `state_unsafe_mutation`. -/
theorem unsafe_completion (g : Graph P) (d : Nat) (c : Code P) (a : JV P → Act P) {st : St P} (hi : Inv g.N st) (v : JV P)
    (hc : (exec g.N (upBelow g d) (.derived d) c st {}).res = .ok v)
    (ha : WritesOld st.nsrc (exec g.N (upBelow g d) (.derived d) c st {}).st (a v)) :
    let o := call g.N (upBelow g d) d (.expr (c.andThen (fun v => .act (a v) Code.done))) st
    ∃ x, o.res = .error (.obj x) ∧ o.st.heap[x]? = some (.err "state_unsafe_mutation") := by
  intro o
  have hp := Pre.start (N := g.N) (.derived d) hi (Nat.le_refl _)
  have h1 := (exec_ok (fun j h => upBelow_ok g (below_lt h)) c st {} hp).pre hp
  have h2 := write_rejected (upBelow g d) h1 (a v) ha
  have ho : o = exec g.N (upBelow g d) (.derived d) (c.andThen (fun v => .act (a v) Code.done)) st {} := rfl
  rw [exec_andThen, hc] at ho
  simp only [exec, h2, exec_done] at ho
  rw [ho]
  exact ⟨_, rfl, by simp [throwErr]⟩

/-- **Every reader gets the exception of the function** (derived.error, derived.unsafe-mutation): an effect, an event
  handler, or another derived whose read evaluates `d`, when the function throws `x`, gets `x`. -/
theorem error_for_reader (g : Graph P) {m : Mode} (t : Bool) {st : St P} (hi : Inv g.N st) (r : Run P) (d : Nat)
    (hd : st.made d = true) (hm : m.below d = true) (x : JV P) (hr : (readSt g d st).d.runs d ≠ st.d.runs d)
    (hx : (readSt g d st).last d = some (.error x)) : (readSig (upd g) m t (.der d) st r).res = .error x := by
  rw [(readSig_der g t r hd hm).2]
  obtain ⟨_, _, _, _, ho⟩ := read_ok g d hi
  cases ho with
  | kept h => exact absurd h.runs hr
  | evaluated s _ _ _ _ h =>
    rw [h.last] at hx
    have h' := h.ne (by rw [Option.some.inj hx]; simp [same])
    simp only [XM.DS.cur]; rw [h'.1, Option.some.inj hx]; rfl

/-- **The value that the function throws is what the read throws** (derived.error). When a read evaluates `d`, its
  function is called in some later state `s`; if that call throws `x`, the read throws the same `x`, for every
  reader and whether the read is tracked or not, whatever `d` held before. -/
theorem error_as_thrown (g : Graph P) {m : Mode} (t : Bool) {st : St P} (hi : Inv g.N st) (r : Run P) (d : Nat)
    (hd : st.made d = true) (hm : m.below d = true) (hr : (readSt g d st).d.runs d ≠ st.d.runs d) :
    ∃ s, Grows st s ∧ Inv g.N s ∧ ∀ x, (call g.N (upBelow g d) d (g.decl d) s).res = .error x →
      (readSig (upd g) m t (.der d) st r).res = .error x := by
  rw [(readSig_der g t r hd hm).2]
  obtain ⟨_, _, _, _, ho⟩ := read_ok g d hi
  cases ho with
  | kept h => exact absurd h.runs hr
  | evaluated s h1 h2 _ _ h =>
    have hq : Quiet st.nsrc st { st with rd := fset st.rd d (st.rd d + 1) } :=
      { Quiet.refl st.nsrc st with rd := fun i => by simp only [fset]; split <;> simp_all }
    refine ⟨s, (hq.eval (k := 0)).toGrows.trans h1.toGrows, h2, fun x hx => ?_⟩
    rw [hx] at h
    simp only [XM.DS.cur]; rw [(h.ne (by simp [same])).1]; rfl

/-- **A derived that writes existing state throws at every reader** (derived.unsafe-mutation), from the read to the
  exception. The function of `d` runs any code `c` and then, if `c` completes normally, performs a write to a state
  variable, a state proxy or a derived that existed before the read, without catching its exception. Then a read
  that evaluates `d`, by an event handler, an effect or another derived, throws: an error with code
  `state_unsafe_mutation`, unless `c` itself threw. In both cases the state that existed is not written
  (`evaluation_writes_nothing`). -/
theorem unsafe_read (g : Graph P) {m : Mode} (t : Bool) {st : St P} (hi : Inv g.N st) (r : Run P) (d : Nat)
    (hd : st.made d = true) (hm : m.below d = true) (c : Code P) (a : JV P → Act P)
    (hf : (g.decl d).code? = some (c.andThen (fun v => .act (a v) Code.done)))
    (ha : ∀ v, WritesOld st.nsrc st (a v)) (hr : (readSt g d st).d.runs d ≠ st.d.runs d) :
    let o := readSig (upd g) m t (.der d) st r
    (∃ x, o.res = .error (.obj x) ∧ o.st.heap[x]? = some (.err "state_unsafe_mutation")) ∨
    (∃ s x, Grows st s ∧ (exec g.N (upBelow g d) (.derived d) c s {}).res = .error x ∧ o.res = .error x) := by
  intro o
  obtain ⟨e1, e2⟩ := readSig_der g (m := m) t r hd hm
  have e1 : o.st = readSt g d st := e1
  have e2 : o.res = (readSt g d st).d.cur (.der d) := e2
  obtain ⟨_, _, _, _, ho⟩ := read_ok g d hi
  cases ho with
  | kept h => exact absurd h.runs hr
  | evaluated s h1 h2 _ _ h _ hh =>
    have hq : Quiet st.nsrc st { st with rd := fset st.rd d (st.rd d + 1) } :=
      { Quiet.refl st.nsrc st with rd := fun i => by simp only [fset]; split <;> simp_all }
    have hg : Grows st s := (hq.eval (k := 0)).toGrows.trans h1.toGrows
    have hcall : call g.N (upBelow g d) d (g.decl d) s =
        exec g.N (upBelow g d) (.derived d) (c.andThen (fun v => .act (a v) Code.done)) s {} := by
      cases h' : g.decl d <;> rw [h'] at hf <;> simp [Decl.code?] at hf <;> subst hf <;> rfl
    have hthrow : ∀ x, (call g.N (upBelow g d) d (g.decl d) s).res = .error x → o.res = .error x := by
      intro x hx
      rw [hx] at h
      rw [e2]; simp only [XM.DS.cur]; rw [(h.ne (by simp [same])).1]; rfl
    have hp := Pre.start (N := g.N) (.derived d) h2 hg.nsrc
    have hx := exec_ok (fun j h => upBelow_ok g (below_lt h)) c s {} hp
    rw [hcall] at hthrow
    cases hc : (exec g.N (upBelow g d) (.derived d) c s {}).res with
    | error x =>
      refine .inr ⟨s, x, hg, hc, hthrow x ?_⟩
      rw [exec_andThen, hc]; exact hc
    | ok v =>
      have h3 := write_rejected (upBelow g d) (hx.pre hp) (a v) ((ha v).mono (hg.trans hx.grows))
      have h4 : exec g.N (upBelow g d) (.derived d) (c.andThen (fun v => .act (a v) Code.done)) s {} =
          throwErr "state_unsafe_mutation" (exec g.N (upBelow g d) (.derived d) c s {}).st
            (exec g.N (upBelow g d) (.derived d) c s {}).run := by
        rw [exec_andThen, hc]; simp only [exec, h3, exec_done]
      refine .inl ⟨_, hthrow _ (by rw [h4]; rfl), ?_⟩
      rw [e1, hh, hcall, h4]; simp [throwErr]

end SvelteReactivity.Pkg05DerivedEffects02
