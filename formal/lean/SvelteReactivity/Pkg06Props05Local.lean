/-
  Annex D.1, package 06-props-05: what a local assignment does (steps 2 to 4 of sec-writepropreference), in any state of the machine.

  * `write_local`: WritePropReference without a [[Setter]] is AssignDerived of [[Local]] with the stored value;
  * `ParentKept`: what it leaves unchanged: the sources, the deriveds of the parent and the objects;
  * `written_value`: a read after it, by any reader;
  * `get_again`: the properties of the props object after it;
  * `sig_change_runs`: a reaction that saw another version of a signal runs again.

  Clause references: sec-writepropreference, sec-assignderived, sec-readpropreference, sec-flushbatch.
-/
import SvelteReactivity.Pkg06Props05Deps

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props05

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg06Props04

variable {P : Type} [DecidableEq P] {g : Graph P} {n0 : Nat} {D : Nat → Bool} {u : P} {p : PRef P}

/-! ### The write -/

/-- The state, the value and the run after step 3 of WritePropReference: MaybeProxy for a bindable prop. -/
def storedSt (bindable : Bool) (v : JV P) (st : St P) (r : Run P) : St P × JV P × Run P := if bindable then proxify v st r else (st, v, r)

theorem exec_stored (N : Ora P) (up : Nat → St P → St P) (m : Mode) (b : Bool) (v : JV P) (st : St P) (r : Run P) :
    exec N up m (stored b v) st r = ⟨(storedSt b v st r).1, .ok (storedSt b v st r).2.1, (storedSt b v st r).2.2⟩ := by
  cases b
  · rfl
  · simp only [stored, storedSt, maybeProxy, ite_true, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, exec_done]

theorem storedSt_quiet (b : Bool) (v : JV P) (st : St P) (r : Run P) : Quiet st.nsrc st (storedSt b v st r).1 := by
  cases b
  · exact Quiet.refl _ _
  · exact (proxify_quiet v st r (Nat.le_refl _)).1

/-- **An assignment without a setter** (steps 2 to 5 of sec-writepropreference), by an event handler, an effect or the instance script: AssignDerived of
  [[Local]] with the stored value; the assignment expression completes with the assigned value. -/
theorem write_local (hs : p.setter = false) {d : Nat} (hl : p.ref.loc = some d) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P)
    (hd : st.made d = true) (v : JV P) :
    exec g.N (upd g) m (p.write u v) st r =
      ⟨assignSt g d (storedSt p.ref.bindable v st r).2.1 (storedSt p.ref.bindable v st r).1, .ok v, (storedSt p.ref.bindable v st r).2.2⟩ := by
  have hd' : (storedSt p.ref.bindable v st r).1.made d = true := by rw [(storedSt_quiet p.ref.bindable v st r).made]; exact hd
  have h1 := exec_stored g.N (upd g) m p.ref.bindable v st r
  simp only [PRef.write, hs, hl, Bool.false_eq_true, ite_false]
  rw [exec_andThen_ok (v := (storedSt p.ref.bindable v st r).2.1) (by rw [h1]), h1]
  simp only [assignC, Code.andThen, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, assignD_run' g hm _ hd']
  rfl

/-- What a local assignment of the derived `d` leaves unchanged between the states `a` and `b` (props.reassign.local): the value and the version of
  every state variable that existed; every derived with a smaller number (the deriveds of the parent exist before the ones of the prop) that was up to
  date, which still is; the kinds of the objects, and the objects themselves if `d` was up to date, so that nothing had to be evaluated. -/
structure ParentKept (d : Nat) (a b : St P) : Prop where
  sval : ∀ i, i < a.nsrc → b.d.sval i = a.d.sval i
  sver : ∀ i, b.d.sver i = a.d.sver i
  der : ∀ j, j < d → XM.fresh a.d (.der j) → Eq1 j a b ∧ XM.fresh b.d (.der j)
  heap : HeapLe a.heap b.heap
  nsrc : a.nsrc ≤ b.nsrc
  local_fresh : XM.fresh a.d (.der d) → XM.fresh b.d (.der d)
  same : XM.fresh a.d (.der d) → ∀ (i : Nat) (x : Obj P), a.heap[i]? = some x → b.heap[i]? = some x

theorem ParentKept.trans {d : Nat} {a b c : St P} (h1 : ParentKept d a b) (h2 : ParentKept d b c) : ParentKept d a c :=
  ⟨fun i hi => (h2.sval i (Nat.lt_of_lt_of_le hi h1.nsrc)).trans (h1.sval i hi), fun i => (h2.sver i).trans (h1.sver i),
   fun j hj hf => ⟨(h1.der j hj hf).1.trans (h2.der j hj (h1.der j hj hf).2).1, (h2.der j hj (h1.der j hj hf).2).2⟩,
   h1.heap.trans h2.heap, Nat.le_trans h1.nsrc h2.nsrc, fun h => h2.local_fresh (h1.local_fresh h),
   fun h i x hx => h2.same (h1.local_fresh h) i x (h1.same h i x hx)⟩

theorem storedSt_kept (d : Nat) (b : Bool) (v : JV P) (st : St P) (r : Run P) : ParentKept d st (storedSt b v st r).1 := by
  have hq := storedSt_quiet b v st r
  have hE : Eval 0 st.nsrc st (storedSt b v st r).1 := hq.eval
  refine ⟨hq.sval, fun i => by rw [hq.sver], fun j _ hf => fresh_frame hE j hf, hq.heap, hq.nsrc, fun h => (fresh_frame hE d h).2, fun _ i x hx => ?_⟩
  unfold storedSt; split
  · unfold proxify; split
    · split
      · show (st.heap ++ [_])[i]? = _
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
      · exact hx
    · exact hx
  · exact hx

theorem assignSt_kept (g : Graph P) (d : Nat) (v : JV P) {st : St P} (hi : Inv g.N st) : ParentKept d st (assignSt g d v st) := by
  obtain ⟨_, i1⟩ := asn_grows g.N st d hi
  obtain ⟨hE, hu, _⟩ := upd_ok g d _ i1 (.inr (by simp))
  have hfr := (assign_ok g d v hi).2.1
  have hsame : XM.fresh st.d (.der d) → upd g d { st with asn := fset st.asn d (st.asn d + 1) } = { st with asn := fset st.asn d (st.asn d + 1) } :=
    fun h => upd_fresh g d _ h
  unfold assignSt at hfr ⊢
  dsimp only at hfr ⊢
  generalize upd g d { st with asn := fset st.asn d (st.asn d + 1) } = s at *
  have hs1 : ∀ i, (XM.assignStep (store g.N) s.d d v).sval i = s.d.sval i ∧ (XM.assignStep (store g.N) s.d d v).sver i = s.d.sver i := fun i => by
    rcases assignStep_cases g.N s.d d v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩
  refine ⟨fun i hi => (hs1 i).1.trans (hE.sval i hi), fun i => (hs1 i).2.trans (by rw [hE.sver]), fun j hj hf => ?_, hE.heap, hE.nsrc, fun _ => hfr,
    fun h i x hx => ?_⟩
  · obtain ⟨e1, e2⟩ := fresh_frame hE j hf
    rcases assignStep_cases g.N s.d d v with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact ⟨⟨e1.runs, e1.deps, e1.last, e1.dval, e1.dver, e1.force, e1.asg⟩, e2⟩
    · rw [h]
      have hjd : j ≠ d := by omega
      refine ⟨⟨e1.runs, e1.deps, e1.last, ?_, ?_, e1.force, ?_⟩, XM.fresh_frame_lt (st := s.d) (st' := XM.ovr s.d d v) d (fun m hm => ?_) rfl j hj e2⟩
      · exact (fset_ne _ _ hjd).trans e1.dval
      · exact (fset_ne _ _ hjd).trans e1.dver
      · exact (fset_ne _ _ hjd).trans e1.asg
      · have : m ≠ d := by omega
        simp [XM.ovr, fset, this]
  · rw [hsame h]; exact hx

/-- The state after a local assignment: the invariant holds, [[Local]] is up to date and holds the stored value (or the strictly equal value that it had), and the
  state of the parent is unchanged. -/
theorem local_write (hs : p.setter = false) {d : Nat} (hl : p.ref.loc = some d) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P)
    (hi : Inv g.N st) (hd : st.made d = true) (v : JV P) :
    let o := exec g.N (upd g) m (p.write u v) st r
    o.res = .ok v ∧ Inv g.N o.st ∧ XM.fresh o.st.d (.der d) ∧ ParentKept d st o.st ∧ o.st.made = st.made ∧
      ∃ v', o.st.d.dval d = some (.ok v') ∧ Eqv g.N v' (storedSt p.ref.bindable v st r).2.1 := by
  intro o
  have e : o = _ := write_local (u := u) hs hl hm r hd v
  have hq := storedSt_quiet p.ref.bindable v st r
  have hi1 := hq.inv hi
  obtain ⟨a, b, _, _, _, v', c, c'⟩ := assign_ok g d (storedSt p.ref.bindable v st r).2.1 hi1
  rw [e]
  refine ⟨rfl, a, b, (storedSt_kept d _ v st r).trans (assignSt_kept g d _ hi1), ?_, v', c, c'⟩
  show (assignSt g d _ _).made = _
  rw [← hq.made]
  obtain ⟨_, i1⟩ := asn_grows g.N _ d hi1
  exact (upd_ok g d _ i1 (.inr (by simp))).1.madeE

/-- A read of [[Local]] when it is up to date: its value, and the read changes no signal. -/
theorem read_fresh {R : Ref P} {d : Nat} (hl : R.loc = some d) {m : Mode} (hb : m.below d = true) {st : St P} (r : Run P) (hd : st.made d = true)
    (hf : XM.fresh st.d (.der d)) :
    (exec g.N (upd g) m (R.read u) st r).res = st.d.cur (.der d) ∧ (exec g.N (upd g) m (R.read u) st r).st = { st with rd := fset st.rd d (st.rd d + 1) } := by
  obtain ⟨h1, h2⟩ := local_read (u := u) g r hl hb hd
  have h3 : readSt g d st = { st with rd := fset st.rd d (st.rd d + 1) } := upd_fresh g d _ hf
  rw [h3] at h1 h2
  exact ⟨h2, h1⟩

/-- **A read right after the assignment** (props.reassign.local), by any reader, before any flush: the stored value, or the strictly equal value that the
  derived had. -/
theorem written_value (hs : p.setter = false) {d : Nat} (hl : p.ref.loc = some d) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P)
    (hi : Inv g.N st) (hd : st.made d = true) (v : JV P) {m' : Mode} (hb : m'.below d = true) (r' : Run P) :
    ∃ v', (exec g.N (upd g) m' (p.ref.read u) (exec g.N (upd g) m (p.write u v) st r).st r').res = .ok v' ∧
      Eqv g.N v' (storedSt p.ref.bindable v st r).2.1 := by
  obtain ⟨_, _, h1, _, h2, v', h3, h4⟩ := local_write (g := g) (u := u) hs hl hm r hi hd v
  refine ⟨v', ?_, h4⟩
  rw [(read_fresh hl hb r' (by rw [h2]; exact hd) h1).1]
  simp only [XM.DS.cur, h3]; rfl

/-! ### The props object -/

/-- A program that only reads signals with a number below `k` does the same for every reader. -/
theorem pure_mode {k : Nat} {m : Mode} (hb : ∀ j, j < k → m.below j = true) {c : Code P} (hc : Pure n0 D k c) : ∀ (st : St P) (r r' : Run P),
    (exec g.N (upd g) m c st r).st = (exec g.N (upd g) (.derived k) c st r').st ∧
    (exec g.N (upd g) m c st r).res = (exec g.N (upd g) (.derived k) c st r').res := by
  induction hc with
  | ret => intro st r r'; exact ⟨rfl, rfl⟩
  | throw => intro st r r'; exact ⟨rfl, rfl⟩
  | src i f _ _ ih =>
    intro st r r'
    simp only [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.readSig]
    exact ih _ st _ _
  | der j f _ hj _ ih =>
    intro st r r'
    have h1 := hb j hj
    have h2 : (Mode.derived k).below j = true := by simpa [Mode.below] using hj
    simp only [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.readSig, h1, h2]
    cases st.made j
    · simp only [Bool.not_false, ite_true]; exact ih _ _ _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]; exact ih _ _ _ _

/-- What a program that only reads signals gave, it gives again in every state in which the signals that it read are unchanged. -/
theorem pure_rep {k : Nat} {m : Mode} (hb : ∀ j, j < k → m.below j = true) {c : Code P} (hc : Pure n0 D k c) {st : St P} (hi : Inv g.N st)
    (hs : SV g n0 D st) (r : Run P) :
    let o := exec g.N (upd g) m c st r
    ∃ L, Rep g n0 D c L o.res ∧ ∀ e ∈ L, XM.fresh o.st.d e.sig ∧ o.st.d.cur e.sig = e.val ∧ ∀ j, e.sig = .der j → j < k := by
  intro o
  obtain ⟨e1, e2⟩ := pure_mode (g := g) hb hc st r {}
  have hp : Pre g.N (.derived k) st.nsrc st {} := Pre.start _ hi (Nat.le_refl _)
  have hrv : RV n0 st ({} : Run P).acc := fun _ h => absurd h List.not_mem_nil
  have hrf : RecFresh k st ({} : Run P).acc := fun _ h => absurd h List.not_mem_nil
  obtain ⟨_, h1⟩ := replay (g := g) hs.n (fun j _ => upd_ok g j) (fun j _ => upd_v g n0 D j) hc st {} hp hs hrv hrf (fun _ h => absurd h List.not_mem_nil)
  have h2 := ((exec_ok (fun j _ => upd_ok g j) c st {} hp).der k rfl).2 hrf
  have h3 := (exec_v (g := g) hs.n (fun j _ => upd_ok g j) (fun j _ => upd_v g n0 D j) c st {} hp hs).2 hrv
  refine ⟨_, by rw [show o.res = _ from e2]; exact h1, fun e he => ?_⟩
  rw [show o.st = _ from e1]
  obtain ⟨a, b, c⟩ := h2 e he
  exact ⟨a, (h3 e he (h1.1 e he)).2 b, c⟩

/-- **The props object after a local assignment** (props.reassign.local): the [[Get]] of a key, by the code `c` of the parent, gave a completion; the
  component assigns a prop; the [[Get]] gives the same completion again. -/
theorem get_again (hs : p.setter = false) {d : Nat} (hl : p.ref.loc = some d) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P)
    (hi : Inv g.N st) (hsv : SV g n0 D st) (hd : st.made d = true) (v : JV P) {c : Code P} (hc : Pure n0 D d c)
    {m' : Mode} (hb : ∀ j, j < d → m'.below j = true) (r' r2 : Run P) :
    let o := exec g.N (upd g) m' c st r'
    (exec g.N (upd g) .none c (exec g.N (upd g) m (p.write u v) o.st r).st r2).res = o.res := by
  intro o
  obtain ⟨L, h1, h2⟩ := pure_rep (g := g) hb hc hi hsv r'
  obtain ⟨e1, _⟩ := pure_mode (g := g) hb hc st r' {}
  have hp : Pre g.N (.derived d) st.nsrc st {} := Pre.start _ hi (Nat.le_refl _)
  have h3 := exec_ok (fun j _ => upd_ok g j) c st {} hp
  have e1 : o.st = _ := e1
  have hg : Grows st o.st := by rw [e1]; exact h3.grows
  have hi' : Inv g.N o.st := by rw [e1]; exact h3.inv
  obtain ⟨_, _, _, hk, hmd, _⟩ := local_write (g := g) (u := u) hs hl hm r hi' (hg.made _ hd) v
  refine (h1.2 _ (fun j hj => ?_) (fun e he => ?_) r2).1
  · rw [hmd]; exact hg.made _ (hsv.made j hj)
  · obtain ⟨a, b, c'⟩ := h2 e he
    cases hsg : e.sig with
    | src i =>
      rw [hsg] at b
      have : i < o.st.nsrc := by have := h1.1 e he; rw [hsg] at this; exact Nat.lt_of_lt_of_le this (Nat.le_trans hsv.n hg.nsrc)
      refine ⟨fresh_src _ _, ?_⟩
      simp only [XM.DS.cur] at b ⊢
      rw [hk.sval i this]; exact b
    | der j =>
      rw [hsg] at a b
      obtain ⟨x, y⟩ := hk.der j (c' j hsg) a
      refine ⟨y, ?_⟩
      simp only [XM.DS.cur] at b ⊢
      rw [x.dval]; exact b

/-! ### Which effects run -/

theorem visit_runs_sig (g : Graph P) {w : W P} (hw : WInv g.N w) (e : Nat) (s : Sig)
    (h : ∃ dp ∈ w.edeps e, dp.sig = s ∧ dp.ver < w.st.d.curVer s) : w.eruns e < (visit g w e).eruns e := by
  obtain ⟨dp, hd, hs, hv⟩ := h
  unfold Pkg05DerivedEffects02.visit
  by_cases hr : w.eran e = true
  · simp only [hr, ite_true]
    obtain ⟨a, _, c, _⟩ := checkAll_ok g w.st hw.st (w.edeps e) (hw.recs e)
    cases hq : (checkDeps (upd g) (w.edeps e) w.st).1 with
    | true => simp [Pkg05DerivedEffects02.runE]
    | false =>
      exfalso
      have h1 := (c hq dp hd).2
      have h2 := a.ver dp.sig
      rw [hs] at h1 h2; omega
  · simp only [Bool.not_eq_true] at hr
    simp [hr, Pkg05DerivedEffects02.runE]

theorem visits_run_sig (g : Graph P) (e : Nat) (s : Sig) : ∀ (l : List Nat) {w : W P}, WInv g.N w → e ∈ l →
    (∃ dp ∈ w.edeps e, dp.sig = s ∧ dp.ver < w.st.d.curVer s) → w.eruns e < (l.foldl (visit g) w).eruns e
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | x :: l, w, hw, h, hd => by
    obtain ⟨h1, h2⟩ := visit_ok g hw x
    have hle := eruns_le (visits_ok g l h1).2 e
    rw [List.foldl_cons]
    rcases h2.eff e with ⟨x1, x2, _⟩ | ⟨x1, _⟩
    · by_cases hx : x = e
      · subst hx; have := visit_runs_sig g hw x s hd; omega
      · have hl : e ∈ l := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hx
          · exact h
        have := visits_run_sig g e s l h1 hl (by
          obtain ⟨dp, hd1, hd2, hd3⟩ := hd
          exact ⟨dp, x2 ▸ hd1, hd2, Nat.lt_of_lt_of_le hd3 (h2.st.ver s)⟩)
        omega
    · omega

/-- **A reaction that saw an older version of a signal runs in the next flush** (sec-flushbatch, sec-isdirty), a source or a derived. -/
theorem sig_change_runs (g : Graph P) {w : W P} (hw : WInv g.N w) {e : Nat} (he : e < g.nEff) (s : Sig)
    (h : ∃ dp ∈ w.edeps e, dp.sig = s ∧ dp.ver < w.st.d.curVer s) (n : Nat) : w.eruns e < (flush g (n + 1) w).eruns e := by
  have h3 := visits_run_sig g e s (List.range g.nEff) hw (List.mem_range.mpr he) h
  unfold Pkg05DerivedEffects02.flush Pkg05DerivedEffects02.round
  dsimp only
  split
  · exact h3
  · have := eruns_le (flush_ok g n (visits_ok g (List.range g.nEff) hw).1).2 e
    omega

/-- The state after code of an event handler, an effect or the instance script is a state of a history. -/
theorem after_ok {w : W P} (h : HInv g n0 D w) (hsrc : Src g w.st) (m : Mode) (c : Code P) {r : Run P} (hp : Pre g.N m w.st.nsrc w.st r) :
    HInv g n0 D (after g m c w r) ∧ Src g (after g m c w r).st ∧ Later w (after g m c w r) ∧ (after g m c w r).st.cuts = w.st.cuts := by
  have h1 := exec_i h.sv.n hp h.sv c
  have h2 := prog_keep g c hp
  exact ⟨h.ofSt h1.grows h1.pre.inv h1.step, h2.src hsrc, (Later.ofSt h.inv h1.grows h1.pre.inv).2, h2.cuts⟩

end SvelteReactivity.Pkg06Props05
