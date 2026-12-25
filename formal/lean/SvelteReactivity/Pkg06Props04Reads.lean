/-
  Annex D.1, package 06-props-04: what a read of a prop returns and records, and which effects run again.

  * `read_defined`, `read_undefined`, `local_defined`, `local_undefined`: the value of a read, for a prop without
    [[Local]] (never written, or bound) and for one with [[Local]] that holds no assigned value;
  * `getter_recorded`, `fallback_recorded`: the reaction that reads the prop depends on what the getter of the
    parent reads, and on FallbackDerived when the fallback is in use;
  * `source_change_runs`, `stale_reader_runs`, `settled_current`: a reader runs again, and after a flush every
    effect has seen the current values;
  * the [[Get]] of the layers of a props object.

  Clause references: sec-props-reading, sec-propvalue, sec-readpropreference, sec-component-props-layers,
  sec-adddependency, sec-flushbatch.
-/
import SvelteReactivity.Pkg06Props04Values

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props04

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02

variable {P : Type} [DecidableEq P] {g : Graph P} {n0 : Nat} {D : Nat → Bool} {u : P} {R : Ref P}

/-! ### The Get of the props object -/

/-- The last layer defines the key (sec-component-props-layers). -/
theorem get_static (u : P) (ls : List (Layer P)) (ds : List (String × Def P)) (key : String) (d : Def P)
    (h : lastDef ds key = some d) : (PropsObj.layers (ls ++ [.static ds])).get u key = d.read := by
  simp [PropsObj.get, getL, h]

/-- A static layer that does not define the key is skipped. -/
theorem get_skip (u : P) (ls : List (Layer P)) (ds : List (String × Def P)) (key : String) (h : lastDef ds key = none) :
    (PropsObj.layers (ls ++ [.static ds])).get u key = (PropsObj.layers ls).get u key := by
  simp [PropsObj.get, getL, h]

/-- The last layer is a spread: the object is consulted, and then the earlier layers if it does not have the key. -/
theorem get_spread (u : P) (ls : List (Layer P)) (look : String → Code P) (key : String) :
    (PropsObj.layers (ls ++ [.spread look])).get u key =
      (look key).andThen (fun v => if v = .prim u then (PropsObj.layers ls).get u key else .ret v) := by
  simp [PropsObj.get, getL]

/-- A key that no layer has is `undefined`. -/
theorem get_absent (u : P) (key : String) : ∀ ls : List (Layer P),
    (∀ l ∈ ls, ∃ ds, l = .static ds ∧ lastDef ds key = none) → (PropsObj.layers ls).get u key = .ret .undef := by
  intro ls h
  have : ∀ l : List (Layer P), (∀ x ∈ l, ∃ ds, x = .static ds ∧ lastDef ds key = none) → getL u key l = .ret .undef := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      obtain ⟨ds, rfl, hd⟩ := h x (List.mem_cons_self ..)
      simp only [getL, hd]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
  exact this _ (fun x hx => h x (List.mem_reverse.mp hx))

/-! ### Programs -/

theorem exec_getC (N : Ora P) (up : Nat → St P → St P) (m : Mode) (s : Sig) (st : St P) (r : Run P) :
    exec N up m (getC s) st r = readSig up m true s st r := by
  simp only [getC, Pkg05DerivedEffects02.exec, exec_done, Pkg05DerivedEffects02.step]

theorem exec_andThen_ok {N : Ora P} {up : Nat → St P → St P} {m : Mode} {c : Code P} {k : JV P → Code P} {st : St P} {r : Run P} {v : JV P}
    (h : (exec N up m c st r).res = .ok v) :
    exec N up m (c.andThen k) st r = exec N up m (k v) (exec N up m c st r).st (exec N up m c st r).run := by
  rw [exec_andThen, h]

/-- What a part of a program recorded stays recorded. -/
theorem acc_andThen (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m ≠ .none) (c : Code P) (k : JV P → Code P) (st : St P)
    (r : Run P) (x : Sig) (h : ∃ e ∈ (exec N up m c st r).run.acc, e.sig = x) :
    ∃ e ∈ (exec N up m (c.andThen k) st r).run.acc, e.sig = x := by
  rw [exec_andThen]
  split
  · rw [exec_sigs N up hm]; exact .inl h
  · exact h

/-! ### A prop without a local value -/

/-- PropValue when the props object has a value that is not `undefined`: the whole outcome (value, state, recorded reads) is
  that of the getter. -/
theorem value_defined (N : Ora P) (up : Nat → St P → St P) (m : Mode) (st : St P) (r : Run P) (v : JV P)
    (h : (exec N up m (R.get u) st r).res = .ok v) (hv : v ≠ .undef) :
    exec N up m (R.value u) st r = exec N up m (R.get u) st r := by
  unfold Ref.value
  rw [exec_andThen_ok h]
  simp only [Ref.orFallback, hv, ite_false, Pkg05DerivedEffects02.exec, ← h]

/-- PropValue when the value of the props object is `undefined` (sec-propvalue): FallbackValue, or `undefined` without a
  fallback. -/
theorem value_undefined (N : Ora P) (up : Nat → St P → St P) (m : Mode) (st : St P) (r : Run P)
    (h : (exec N up m (R.get u) st r).res = .ok .undef) :
    exec N up m (R.value u) st r =
      if R.fallback.isSome then readSig up m true (.der R.fd) (exec N up m (R.get u) st r).st (exec N up m (R.get u) st r).run
      else exec N up m (R.get u) st r := by
  unfold Ref.value
  rw [exec_andThen_ok h]
  simp only [Ref.orFallback, ite_true]
  split
  · exact exec_getC ..
  · simp only [Pkg05DerivedEffects02.exec, ← h]

/-- **A read of a prop whose value is not `undefined`** (props.read.value, props.fallback.undefined, bindable.bound.read), for a
  prop without [[Local]]: in every state and for every reader, the read has the outcome of the [[Get]] of the props object. -/
theorem read_defined (N : Ora P) (up : Nat → St P → St P) (m : Mode) (st : St P) (r : Run P) (v : JV P) (hl : R.loc = none)
    (h : (exec N up m (R.get u) st r).res = .ok v) (hv : v ≠ .undef) :
    exec N up m (R.read u) st r = exec N up m (R.get u) st r := by
  simp only [Ref.read, hl]; exact value_defined N up m st r v h hv

/-- **A read of a prop whose value is `undefined`** (props.fallback.undefined), for a prop without [[Local]]. -/
theorem read_undefined (N : Ora P) (up : Nat → St P → St P) (m : Mode) (st : St P) (r : Run P) (hl : R.loc = none)
    (h : (exec N up m (R.get u) st r).res = .ok .undef) :
    exec N up m (R.read u) st r =
      if R.fallback.isSome then readSig up m true (.der R.fd) (exec N up m (R.get u) st r).st (exec N up m (R.get u) st r).run
      else exec N up m (R.get u) st r := by
  simp only [Ref.read, hl]; exact value_undefined N up m st r h

/-! ### A prop with [[Local]] -/

theorem value_pure {k : Nat} (h : Pure n0 D k (R.get u)) (hd : D R.fd = true) (hk : R.fd < k) : Pure n0 D k (R.value u) := by
  refine h.andThen (fun v => ?_)
  unfold Ref.orFallback
  split
  · split
    · exact .der _ _ hd hk (fun x => Pure.done x)
    · exact .ret _
  · exact .ret _

/-- The read of a prop with [[Local]] is a read of that derived. -/
theorem local_read (g : Graph P) {m : Mode} {st : St P} (r : Run P) {d : Nat} (hl : R.loc = some d) (hm : m.below d = true)
    (hd : st.made d = true) :
    (exec g.N (upd g) m (R.read u) st r).st = readSt g d st ∧
      (exec g.N (upd g) m (R.read u) st r).res = (readSt g d st).d.cur (.der d) := by
  simp only [Ref.read, hl, exec_getC]
  exact readSig_der g true r hd hm

/-- The value of a prop with [[Local]] that holds no assigned value is PropValue, evaluated in the state after the read. -/
theorem local_now (hc : Created g u R) {st : St P} (hi : Inv g.N st) (hs : SV g n0 D st) {d : Nat}
    (hl : R.loc = some d) (hp : Pure n0 D d (R.get u)) (hfd : D R.fd = true)
    (ha : (readSt g d st).d.asg d = false) :
    let now := exec g.N (upd g) .none (R.value u) (readSt g d st) {}
    now.st.d = (readSt g d st).d ∧
      ((readSt g d st).d.cur (.der d) = now.res ∨ same g.N (some ((readSt g d st).d.cur (.der d))) now.res = true) := by
  obtain ⟨h1, h2⟩ := hc.loc d hl
  obtain ⟨_, hi', hf, _, _⟩ := read_ok g d hi
  have hs' : SV g n0 D (readSt g d st) := by
    have h3 := Step.rd (g := g) (n0 := n0) (D := D) st (fset st.rd d (st.rd d + 1))
    have hq : Quiet st.nsrc st { st with rd := fset st.rd d (st.rd d + 1) } :=
      { Quiet.refl st.nsrc st with rd := fun i => by simp only [fset]; split <;> simp_all }
    exact (h3.trans (upd_v g n0 D d _ (hq.inv hi) (.inl (by simp)) (h3.2 hs))).2 hs
  exact der_now g hi' hs' h2 (value_pure hp hfd h1) hf ha

/-- `v'` is `v`, or strictly equal to it: a derived that holds `0` keeps it when its function returns `-0`, and the reverse
  (derived.equality). -/
def Eqv (N : Ora P) (v' v : JV P) : Prop := v' = v ∨ jsEq N.toPrimOracle v v' = true

theorem same_ok {N : Ora P} {x : Cmp P} {v : JV P} (h : x = .ok v ∨ same N (some x) (.ok v) = true) : ∃ v', x = .ok v' ∧ Eqv N v' v := by
  rcases h with h | h
  · exact ⟨v, h, .inl rfl⟩
  · cases x with
    | ok w => exact ⟨w, rfl, .inr h⟩
    | error e => simp [same] at h

/-- **A read of a prop that the component writes, but that has no assigned value** (props.read.value, props.read.current). The
  read brings [[Local]] up to date; evaluated then, the [[Get]] of the props object changes no signal, and if its value `v` is
  not `undefined`, the read returned `v` (or the value strictly equal to `v` that the derived kept). -/
theorem local_defined (hc : Created g u R) {st : St P} (hi : Inv g.N st) (hs : SV g n0 D st) {m : Mode} (r : Run P) {d : Nat}
    (hl : R.loc = some d) (hm : m.below d = true) (hd : st.made d = true) (hp : Pure n0 D d (R.get u)) (hfd : D R.fd = true) :
    let o := exec g.N (upd g) m (R.read u) st r
    o.st.d.asg d = false → ∀ v, (exec g.N (upd g) .none (R.get u) o.st {}).res = .ok v → v ≠ .undef →
      ∃ v', o.res = .ok v' ∧ Eqv g.N v' v := by
  intro o ha v hv hne
  obtain ⟨e1, e2⟩ := local_read (u := u) g r hl hm hd
  have e1 : o.st = _ := e1
  have e2 : o.res = _ := e2
  rw [e1] at ha hv
  obtain ⟨_, h2⟩ := local_now hc hi hs hl hp hfd ha
  rw [value_defined _ _ _ _ _ v hv hne, hv] at h2
  rw [e2]; exact same_ok h2

/-- **The same when the value is `undefined`** (props.fallback.undefined, props.fallback.reapply): with a fallback, the read
  returned the completion of FallbackDerived, which is up to date; without one, `undefined`. -/
theorem local_undefined (hc : Created g u R) {st : St P} (hi : Inv g.N st) (hs : SV g n0 D st) {m : Mode} (r : Run P) {d : Nat}
    (hl : R.loc = some d) (hm : m.below d = true) (hd : st.made d = true) (hp : Pure n0 D d (R.get u)) (hfd : D R.fd = true) :
    let o := exec g.N (upd g) m (R.read u) st r
    o.st.d.asg d = false → (exec g.N (upd g) .none (R.get u) o.st {}).res = .ok .undef →
      (R.fallback.isSome = true → XM.fresh o.st.d (.der R.fd) ∧
        (o.res = o.st.d.cur (.der R.fd) ∨ same g.N (some o.res) (o.st.d.cur (.der R.fd)) = true)) ∧
      (R.fallback.isSome = false → o.res = .ok .undef) := by
  intro o ha hv
  obtain ⟨e1, e2⟩ := local_read (u := u) g r hl hm hd
  have e1 : o.st = _ := e1
  have e2 : o.res = _ := e2
  rw [e1] at ha hv
  obtain ⟨h1, h2⟩ := local_now hc hi hs hl hp hfd ha
  obtain ⟨hE, hi', _, _, _⟩ := read_ok g d hi
  rw [value_undefined _ _ _ _ _ hv] at h1 h2
  rw [e1, e2]
  refine ⟨fun hs' => ?_, fun hs' => ?_⟩
  · simp only [hs', ite_true] at h1 h2
    have hg := (prog_ok g (m := .none) (R.get u) (readSt g d st) hi')
    have hmade : (exec g.N (upd g) .none (R.get u) (readSt g d st) {}).st.made R.fd = true :=
      hg.1.made _ (hE.made _ (hs.made _ hfd))
    obtain ⟨a1, a2⟩ := readSig_der g (m := .none) true (exec g.N (upd g) .none (R.get u) (readSt g d st) {}).run hmade rfl
    rw [a1] at h1; rw [a2] at h2
    have hf := (read_ok g R.fd hg.2.1).2.2.1
    rw [h1] at h2 hf
    exact ⟨hf, h2⟩
  · simp only [hs', Bool.false_eq_true, ite_false, hv] at h2
    obtain ⟨v', h3, h4⟩ := same_ok h2
    rw [h3]
    rcases h4 with h4 | h4
    · rw [h4]
    · cases v' <;> simp [jsEq] at h4 ⊢

/-! ### Dependencies of the reader -/

/-- **The reader depends on what the getter reads** (props.read.reactive, bindable.bound.read). At any point of a run of an effect or a
  derived, a read of a prop without [[Local]], followed by any code, records every signal that the getter of the
  props object reads tracked. -/
theorem getter_recorded (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m ≠ .none) (hl : R.loc = none) (k : JV P → Code P)
    (st : St P) (r : Run P) (x : Sig) (hx : x ∈ treads N up m (R.get u) st r) :
    ∃ e ∈ (exec N up m ((R.read u).andThen k) st r).run.acc, e.sig = x := by
  refine acc_andThen N up hm _ k st r x ?_
  simp only [Ref.read, hl, Ref.value]
  exact acc_andThen N up hm _ _ st r x ((exec_sigs N up hm _ st r x).2 (.inr hx))

/-- **While the fallback is in use, the reader depends on FallbackDerived** (props.fallback.reactive). -/
theorem fallback_recorded (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m ≠ .none) (hl : R.loc = none) (hf : R.fallback.isSome = true)
    (k : JV P → Code P) (st : St P) (r : Run P) (h : (exec N up m (R.get u) st r).res = .ok .undef)
    (hmd : (exec N up m (R.get u) st r).st.made R.fd = true) (hb : m.below R.fd = true) :
    ∃ e ∈ (exec N up m ((R.read u).andThen k) st r).run.acc, e.sig = .der R.fd := by
  refine acc_andThen N up hm _ k st r _ ?_
  rw [read_undefined N up m st r hl h, hf]
  simp only [ite_true]
  exact (readSig_sigs up hm true _ _ _ _).2 (.inr ⟨rfl, by simp [recorded, hmd, hb], rfl⟩)

/-- **The reader of a prop with [[Local]] depends on it** (props.read.reactive). -/
theorem local_recorded (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m ≠ .none) {d : Nat} (hl : R.loc = some d)
    (k : JV P → Code P) (st : St P) (r : Run P) (hmd : st.made d = true) (hb : m.below d = true) :
    ∃ e ∈ (exec N up m ((R.read u).andThen k) st r).run.acc, e.sig = .der d := by
  refine acc_andThen N up hm _ k st r _ ?_
  simp only [Ref.read, hl, exec_getC]
  exact (readSig_sigs up hm true _ _ _ _).2 (.inr ⟨rfl, by simp [recorded, hmd, hb], rfl⟩)

/-- **[[Local]] depends on what the getter reads** (props.read.reactive): when a read evaluates it, its dependencies include every
  signal that the getter read in that evaluation. -/
theorem local_deps (hc : Created g u R) {st : St P} (hi : Inv g.N st) {d : Nat} (hl : R.loc = some d)
    (hr : (readSt g d st).d.runs d ≠ st.d.runs d) :
    ∃ s, Grows st s ∧ ∀ x ∈ treads g.N (upBelow g d) (.derived d) (R.get u) s {}, ∃ e ∈ (readSt g d st).d.deps d, e.sig = x := by
  have hq : Quiet st.nsrc st { st with rd := fset st.rd d (st.rd d + 1) } :=
    { Quiet.refl st.nsrc st with rd := fun i => by simp only [fset]; split <;> simp_all }
  obtain ⟨s, h1, h2⟩ := deps_are_reads g (hq.inv hi) d (.inl (by simp)) (R.value u) (by rw [(hc.loc d hl).2]; rfl) hr
  refine ⟨s, (hq.eval (k := 0)).toGrows.trans h1, fun x hx => (h2 x).2 ?_⟩
  have h3 := acc_andThen g.N (upBelow g d) (m := .derived d) (by simp) (R.get u) R.orFallback s {} x
    ((exec_sigs g.N (upBelow g d) (m := .derived d) (by simp) _ s {} x).2 (.inr hx))
  have h4 := (exec_sigs g.N (upBelow g d) (m := .derived d) (by simp) (R.value u) s {} x).1 h3
  simpa using h4

/-! ### Which effects run -/

theorem eruns_le {a b : W P} (h : Later a b) (e : Nat) : a.eruns e ≤ b.eruns e := by
  rcases h.eff e with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- **A reader of a source runs again when the source changed** (props.read.reactive). `w1` is a state after `w` in which effect
  `e` did not run and source `i`, a dependency of `e`, has a newer version; then the next flush runs `e`. -/
theorem source_change_runs (g : Graph P) {w w1 : W P} (hw : WInv g.N w) (hw1 : WInv g.N w1) {e i : Nat} (he : e < g.nEff)
    (hd : ∃ dp ∈ w.edeps e, dp.sig = .src i) (h1 : w1.edeps e = w.edeps e) (h2 : w.st.d.sver i < w1.st.d.sver i) (n : Nat) :
    w1.eruns e < (flush g (n + 1) w1).eruns e := by
  obtain ⟨dp, hd, hs⟩ := hd
  have h3 := visits_run g e i (List.range g.nEff) hw1 (List.mem_range.mpr he) ⟨dp, by rw [h1]; exact hd, hs, by
    have := (hw.recs e dp hd).1; rw [hs] at this; simp only [XM.DS.curVer] at this
    exact Nat.lt_of_le_of_lt this h2⟩
  unfold Pkg05DerivedEffects02.flush Pkg05DerivedEffects02.round
  dsimp only
  split
  · exact h3
  · have := eruns_le (flush_ok g n (visits_ok g (List.range g.nEff) hw1).1).2 e
    omega

/-- Whether a flush of at most `n` rounds ends because a round ran no effect (sec-flushbatch). -/
def flushDone (g : Graph P) : Nat → W P → Bool
  | 0, _ => false
  | n + 1, w => (List.range g.nEff).all (fun e => (round g w).eruns e == w.eruns e) || flushDone g n (round g w)

/-- A flush that ends leaves a settled state: every effect has run, and its dependencies are up to date. -/
theorem flush_settles (g : Graph P) : ∀ (n : Nat) {w : W P}, WInv g.N w → flushDone g n w = true → Settled g (flush g n w)
  | 0, _, _, h => by simp [flushDone] at h
  | n + 1, w, hw, h => by
    unfold Pkg05DerivedEffects02.flush
    unfold flushDone at h
    dsimp only
    split
    · rename_i h1
      refine round_settles g hw (fun e he => ?_)
      have := List.all_eq_true.mp h1 e (List.mem_range.mpr he)
      simpa using this
    · rename_i h1
      simp only [h1, Bool.false_or] at h
      exact flush_settles g n (visits_ok g _ hw).1 h

/-- **After a flush every effect has seen the current values** (props.read.reactive, props.fallback.reactive, bindable.bound.read): in a settled
  state, the value that the last run of an effect read from a signal is the value that the signal has now. -/
theorem settled_current {w : W P} (h : HInv g n0 D w) (hs : Settled g w) {e : Nat} (he : e < g.nEff) {dp : Dep (Cmp P)}
    (hd : dp ∈ w.edeps e) (hsm : Small n0 dp.sig) : XM.fresh w.st.d dp.sig ∧ dp.val = w.st.d.cur dp.sig := by
  obtain ⟨h1, h2⟩ := (hs e he).2 dp hd
  exact ⟨h1, ((h.eff e dp hd hsm).2 h2).symm⟩

/-- **An effect that saw another value runs again** (props.read.reactive, props.fallback.reactive): when the value of a signal that `e` read
  in `w` is not the one that `e` saw, in a later settled state, `e` has run in between. -/
theorem stale_reader_runs {w w' : W P} (hl : Later w w') (h : HInv g n0 D w') (hs : Settled g w') {e : Nat} (he : e < g.nEff)
    {dp : Dep (Cmp P)} (hd : dp ∈ w.edeps e) (hsm : Small n0 dp.sig) (hne : dp.val ≠ w'.st.d.cur dp.sig) : w.eruns e < w'.eruns e := by
  rcases hl.eff e with ⟨_, h1, _⟩ | ⟨h1, _⟩
  · exact absurd (settled_current h hs he (by rw [h1]; exact hd) hsm).2 hne
  · exact h1

/-! ### Writes of the parent -/

/-- An event handler that assigns `v` to the state variable of source `i`. -/
def setOp (i : Nat) (v : JV P) : HOp P := .op (.handler (.act (.set i v) Code.done))

/-- The state after `x = v` in an event handler: the variable has the assigned value (after CreateStateProxy), or keeps
  the value that is strictly equal to it; in the first case it has a new version. No effect has run. -/
theorem setOp_run {w : W P} (hi : Inv g.N w.st) {i : Nat} (h : i < w.st.nsrc) (v : JV P) :
    let w1 := (setOp i v).run g u w
    let v1 := (proxify v w.st {}).2.1
    w1.edeps = w.edeps ∧ w1.eruns = w.eruns ∧
    (jsEq g.N.toPrimOracle v1 (w.st.d.sval i) = true → w1.st.d.sval i = w.st.d.sval i) ∧
    (jsEq g.N.toPrimOracle v1 (w.st.d.sval i) = false → w1.st.d.sval i = v1 ∧ w.st.d.sver i < w1.st.d.sver i) := by
  intro w1 v1
  have e1 : w1 = { w with st := writeSrc g.N .none i v1 (proxify v w.st {}).1 } := by
    show ((Op.handler (.act (.set i v) Code.done)).run g w).1 = _
    simp [Op.run, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, rejects, Mode.isDer, exec_done, v1]
  obtain ⟨hq, _, _⟩ := proxify_quiet (n := w.st.nsrc) v w.st {} (Nat.le_refl _)
  have hs := hq.sval i h
  refine ⟨by rw [e1], by rw [e1], fun hj => ?_, fun hj => ?_⟩
  · rw [e1]; simp [writeSrc, Mode.isDer, XM.setS, XM.XGraph.srcEquals, store, hs, hj]
  · rw [e1]
    have := hi.sverLe i
    simp only [writeSrc, Mode.isDer, XM.setS, XM.XGraph.srcEquals, store, hs, hj, Bool.false_eq_true, ite_false, fset_same, hq.wv]
    exact ⟨trivial, by omega⟩

/-- A primitive, `undefined` or a state proxy is assigned as it is. -/
theorem proxify_id {st : St P} {r : Run P} {v : JV P} (h : ∀ a ps, v = .obj a → st.heap[a]? ≠ some (.plain ps)) : (proxify v st r).2.1 = v := by
  unfold proxify; split
  · split
    · rename_i a _ _ ps h'; exact absurd h' (h _ _ rfl)
    · rfl
  · rfl

end SvelteReactivity.Pkg06Props04
