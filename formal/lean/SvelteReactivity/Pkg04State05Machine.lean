/-
  Annex D.1, package 04-state-05: state equality, raw state and constant variables on the machine of
  `Theorems.lean`.

  * `topRun_acts`, `top_acts`: a program outside reactions changes the machine only by the Sets of its
    run, in order; `one_set_iff`: when that is one Set that is performed if and only if StrictEquals
    finds the values different, the reactions of the source are scheduled exactly in that case.
  * req state.equality.strict: `equality_strict_set`, `length_set`, `equality_strict_variable`,
    `equality_strict_property`, `equality_strict_setter`, `equality_strict_run`, `equality_nan`, `equality_zeros`;
    `compound_schedules`, `update_schedules`, `logic_short_schedules` for the other assignments.
  * req state.raw.mutation-not-reactive: `muts_exec`, `raw_mutation_not_reactive`.
  * req state.raw.contains-proxy: `raw_contains_proxy`.
  * req state.decl.const: `const_property`.

  Clause references: sec-state-equality, sec-state-raw, sec-set, sec-internalset, sec-markreactions,
  sec-scheduleeffect, sec-stateproxyset, sec-stateproxyget, sec-reactivity-agent-state.
-/
import SvelteReactivity.Pkg04State05Names

namespace SvelteReactivity.Pkg04State05

open SvelteReactivity SvelteReactivity.StateExt

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {E : Env P} {C : Prog P} {n : Nat}

/-! ### The Sets of a run -/

section machine
variable {g : Graph (SV P)}

/-- Performs a list of Sets on the machine (sec-set). -/
def setAll (g : Graph (SV P)) : List (Nat × SV P) → St (SV P) → St (SV P)
  | [], st => st
  | (s, v) :: l, st => setAll g l (set g st s v)

/-- A program outside reactions changes the machine only by the Sets of its run. -/
theorem topRun_acts {α : Type} (fin : α → Eff (SV P)) : ∀ (p : Prg (SV P) α) (st : St (SV P)),
    topRun g (p.toEff fin) st =
      topRun g (fin (p.exec g.srcEquals st.src.val).1) (setAll g (setsOf (p.exec g.srcEquals st.src.val).2.1) st)
  | .ret _, _ => rfl
  | .get t k, st => topRun_acts fin (k (st.src.val t)) st
  | .peek t k, st => topRun_acts fin (k (st.src.val t)) st
  | .set t v k, st => by
    simp only [Prg.toEff, topRun]
    rw [topRun_acts fin k (set g st t v), set_src_val_eq]
    rfl

/-- The same for an event handler (sec-reactivity-agent-state): the Sets of its body, and the memory
  written back. -/
theorem top_acts (body : M P Unit) (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) :
    topRun g (top body) st =
      set g (setAll g (setsOf ((body (endRun h)).exec g.srcEquals st.src.val).2.1) st) cell
        (.mem (endRun ((body (endRun h)).exec g.srcEquals st.src.val).1.mem)) := by
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h := hm
  rw [this]
  dsimp only
  have h1 := topRun_acts (g := g) finish (body (endRun h)) st
  refine Eq.trans h1 ?_
  cases ((body (endRun h)).exec g.srcEquals st.src.val).1 <;> rfl

theorem set_sched_mono (st : St (SV P)) (s : Nat) (v : SV P) {e : Nat} (h : e ∈ st.sched) : e ∈ (set g st s v).sched := by
  unfold set
  split
  · exact h
  · simp only [mark]; exact List.mem_append_left _ h

theorem setAll_sched_mono {e : Nat} : ∀ (l : List (Nat × SV P)) (st : St (SV P)), e ∈ st.sched → e ∈ (setAll g l st).sched
  | [], _, h => h
  | (s, v) :: l, st, h => setAll_sched_mono l _ (set_sched_mono st s v h)

/-- A program that performs no Set leaves the status and the place in the schedule of every effect that
  does not depend on the memory cell, which is no source of a program. -/
theorem no_set (body : M P Unit) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h)
    (hs : setsOf ((body (endRun h)).exec g.srcEquals st.src.val).2.1 = []) {e : Nat} (hc : ¬ EffDependsOn st (.src cell) e) :
    (topRun g (top body) st).effStatus e = st.effStatus e ∧ (e ∈ (topRun g (top body) st).sched ↔ e ∈ st.sched) := by
  rw [top_acts body st h hm, hs]
  obtain ⟨_, h2⟩ := propagation_exact (g := g) st cell (.mem (endRun ((body (endRun h)).exec g.srcEquals st.src.val).1.mem))
  exact ⟨(h2 e hc).1, (h2 e hc).2, set_sched_mono st _ _⟩

/-- StrictEquals against the value that the machine holds (step 1 of sec-internalset) for a value that
  differs from the current one. -/
theorem changes_machine {O : POracle P} (hO : ∀ s v w, g.srcEquals s v w = svEq O v w) {h : H P} {σ : Nat → SV P}
    {s : Nat} {v : SV P} (hc : svEq O v (cur h σ s) = false) : ¬ g.srcEquals s v (σ s) = true := by
  rw [hO]
  cases hx : σ s with
  | unset => rw [svEq_unset]; simp
  | _ => simpa [cur, M.resolve, hx] using hc

/-- **One Set, performed if and only if the value changes.** In every reachable state, let the run of an
  event handler perform, first, Set(s, v) when StrictEquals finds `v` different from the value that `s`
  has, and no Set at all when it finds them equal. Then a live effect that depends on `s`, directly
  or through deriveds, and is not scheduled yet, is scheduled by the handler if and only if the two
  values are different. -/
theorem one_set_iff {O : POracle P} (hgr : g.Acyclic) (hrm : g.Std) (hO : ∀ s v w, g.srcEquals s v w = svEq O v w)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) (body : M P Unit) {s : Nat} {v : SV P}
    {rest : List (Nat × SV P)}
    (hb : setsOf ((body (endRun h)).exec g.srcEquals st.src.val).2.1 =
      if svEq O v (cur h st.src.val s) = false then (s, v) :: rest else [])
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e)
    (hc : ¬ EffDependsOn st (.src cell) e) (hns : e ∉ st.sched) :
    e ∈ (topRun g (top body) st).sched ↔ svEq O v (cur h st.src.val s) = false := by
  constructor
  · intro hin
    cases hv : svEq O v (cur h st.src.val s) with
    | false => rfl
    | true =>
      rw [hv] at hb
      exact absurd (((no_set body hm (by simpa using hb) hc).2).mp hin) hns
  · intro hv
    rw [top_acts body st h hm, hb]
    simp only [hv, ite_true]
    refine set_sched_mono _ _ _ (setAll_sched_mono rest _ ?_)
    exact (propagation_effects hgr hrm hr s v (changes_machine hO hv) e he hl hh hd).2

end machine

/-! ### Programs as bodies -/

theorem toM_exec {α : Type} (m : X P α) (sl : Slots) (h : H P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) :
    ((toM m sl h).exec eq σ).2 = ((m sl h).exec eq σ).2 := by
  unfold toM; rw [Prg.exec_bind]; simp [Prg.exec]

theorem cur_endRun (h : H P) (σ : Nat → SV P) (s : Nat) : cur (endRun h) σ s = cur h σ s := rfl

/-! ### State equality -/

/-- **Set is a change if and only if StrictEquals is false** (req state.equality.strict), for any source
  that a program created, with its initial value or a later one, and any value. In every reachable
  state, a live effect that depends on `s`, directly or through deriveds, and is not scheduled yet, is
  scheduled by Set(s, v) if and only if StrictEquals(v, current value) is false. -/
theorem equality_strict_set {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) {s : Nat} (hs : s < h.nsrc)
    (v : SV P) {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e)
    (hc : ¬ EffDependsOn st (.src cell) e) (hns : e ∉ st.sched) :
    e ∈ (topRun g (top (setSrc E.O s v)) st).sched ↔ svEq E.O v (cur h st.src.val s) = false := by
  refine one_set_iff (O := E.O) hgr hrm hO hr hm _ (rest := []) ?_ he hl hh hd hc hns
  rw [setSrc_exec E.O g.srcEquals st.src.val (endRun h) s v hs (hO s), cur_endRun]
  simp only [setsOf]
  split <;> rfl

/-- **The `length` of an array** (req state.equality.strict). StateProxySet writes the source of `length` by
  the `setS` of `StateExtCore.lean`, which compares a first write structurally. For lengths that is
  the Set of `equality_strict_set`: from every state of the machine, both perform the same changes. The
  hypothesis `hN` is that StrictEquals tells apart the numbers of different lengths. -/
theorem length_set {g : Graph (SV P)} (hO : Strict E g.srcEquals)
    (hN : ∀ a b, E.O.strictEq (E.O.ofNat a) (E.O.ofNat b) = decide (a = b)) (st : St (SV P)) {h : H P} {s m : Nat}
    (hs : s < h.nsrc) (hv : cur h st.src.val s = .js (.prim (E.O.ofNat m))) (k : Nat) :
    setAll g (setsOf ((M.setS s (.js (.prim (E.O.ofNat k))) h).exec g.srcEquals st.src.val).2.1) st =
      setAll g (setsOf ((setSrc E.O s (.js (.prim (E.O.ofNat k))) h).exec g.srcEquals st.src.val).2.1) st := by
  rw [setSrc_exec E.O g.srcEquals st.src.val h s _ hs (hO s), hv]
  have hq : svEq E.O (.js (.prim (E.O.ofNat k))) (.js (.prim (E.O.ofNat m))) = decide (k = m) := hN k m
  rw [hq]
  unfold cur at hv
  simp only [M.setS, Prg.exec, hs, true_and, hv]
  by_cases hk : k = m
  · subst hk
    simp only [and_true, decide_true, Bool.true_eq_false, ite_false, setsOf]
    by_cases hu : st.src.val s = .unset
    · simp [hu, Prg.exec, setsOf]
    · simp only [hu, not_false_eq_true, ite_true, Prg.exec, setsOf, setAll]
      refine set_eq_self g st s _ ?_
      rw [hO]
      have : st.src.val s = .js (.prim (E.O.ofNat k)) := by
        cases hx : st.src.val s <;> simp_all [M.resolve]
      rw [this]; exact (hN k k).trans (by simp)
  · have hne : E.O.ofNat m ≠ E.O.ofNat k := fun hh => by
      have h1 := hN k m
      have h2 := hN k k
      rw [hh, h2] at h1
      simp [hk] at h1
    simp [hk, hne, Prg.exec, setsOf]

/-- The run of `x = w` outside reactions. -/
theorem assign_sets {eq : Nat → SV P → SV P → Bool} (hEq : Strict E eq) {x : Nm} {sl : Slots} {s : Nat}
    (hx : sl.at x = some s) {h : H P} (hs : s < h.nsrc) (hw : MayWrite s h) (σ : Nat → SV P) (w : XJ P) :
    ∃ pv h', conv E (C.raw x) w h = .ret (.ok pv h') ∧
      setsOf ((toM (eval E C n (.asg x (.host (M.pure w)))) sl h).exec eq σ).2.1 =
        if svEq E.O (.js pv) (cur h σ s) = false then [(s, .js pv)] else [] := by
  obtain ⟨pv, h', σ', h1, h2⟩ := putVar_exec (C := C) hEq hx hs hw σ w
  refine ⟨pv, h', h2.conv, ?_⟩
  rw [toM_exec]
  have : (eval E C n (.asg x (.host (M.pure w))) sl h).exec eq σ = _ := h1
  rw [this]
  simp only [setsOf]
  split <;> rfl

/-- **State equality, for a state variable** (req state.equality.strict). In every reachable state, let an
  event handler assign any value `w` to the state variable `x`, and let `pv` be what the variable stores
  for `w` (`conv`: CreateStateProxy(w) for `$state`, `w` for `$state.raw`). A live effect that depends on
  the variable, directly or through deriveds, and is not scheduled yet, is scheduled by the assignment
  if and only if StrictEquals(pv, current value) is false. The current value is the initial value
  when the variable has not been assigned before. -/
theorem equality_strict_variable {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) {x : Nm} {sl : Slots} {s : Nat}
    (hx : sl.at x = some s) (hs : s < h.nsrc) (w : XJ P) {e : Nat} (he : e < g.nEff) (hl : st.live e = true)
    (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e) (hc : ¬ EffDependsOn st (.src cell) e) (hns : e ∉ st.sched) :
    ∃ pv h', conv E (C.raw x) w (endRun h) = .ret (.ok pv h') ∧
      (e ∈ (topRun g (top (toM (eval E C n (.asg x (.host (M.pure w)))) sl)) st).sched ↔
        svEq E.O (.js pv) (cur h st.src.val s) = false) := by
  obtain ⟨pv, h', h1, h2⟩ := assign_sets (E := E) (C := C) (n := n) hO hx (h := endRun h) hs
    (mayWrite_of _ _ (.inl rfl)) st.src.val w
  exact ⟨pv, h', h1, one_set_iff (O := E.O) hgr hrm hO hr hm _ (rest := []) h2 he hl hh hd hc hns⟩

/-- **State equality, for any expression that writes one variable** (req state.equality.strict). In every
  reachable state, let an event handler evaluate an expression that performs reads and evaluations
  without Set (`A`) and then Set(s, pv) (`setActs`), as `assign_exec`, `compound_exec`, `update_exec`,
  `logic_takes` and `logic_short` describe. A live effect that depends on `s`, directly or through
  deriveds, and is not scheduled yet, is scheduled if and only if StrictEquals(pv, current value) is
  false. -/
theorem equality_strict_run {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) {ex : Ex P} {sl sl' : Slots} {s : Nat}
    {v pv : XJ P} {h' h1 : H P} {A : List (Prg.Act (SV P))} {σ' : Nat → SV P} (hA : setsOf A = [])
    (hc1 : cur h1 st.src.val s = cur h st.src.val s)
    (hev : Evals E C n g.srcEquals ex sl (endRun h) st.src.val v sl' h' (A ++ setActs E s pv h1 st.src.val) σ')
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e)
    (hc : ¬ EffDependsOn st (.src cell) e) (hns : e ∉ st.sched) :
    e ∈ (topRun g (top (toM (eval E C n ex) sl)) st).sched ↔ svEq E.O (.js pv) (cur h st.src.val s) = false := by
  refine one_set_iff (O := E.O) hgr hrm hO hr hm _ (rest := []) ?_ he hl hh hd hc hns
  rw [toM_exec]
  have hev' : (eval E C n ex sl (endRun h)).exec g.srcEquals st.src.val = _ := hev
  rw [hev']
  simp only [setsOf_append, hA, List.nil_append, setsOf_setActs, hc1]

/-- **`v op= right` updates if and only if the result is not strictly equal to the current value** (req
  state.decl.compound, req state.equality.strict), for a right operand and an operator that perform no Set.
  In particular `v += 1` updates when `v` is `NaN`. -/
theorem compound_schedules {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) {x : Nm} {op : String} {r : Ex P}
    {sl : Slots} {s : Nat} (hx : sl.at x = some s) (hs : s < h.nsrc) {b : XJ P} {q : P} {A A2 : List (Prg.Act (SV P))}
    (hr1 : Evals E C n g.srcEquals r sl (endRun h) st.src.val b sl (endRun h) A st.src.val) (hA : setsOf A = [])
    (hop : (C.js.bin op (val h st.src.val s) b (endRun h)).exec g.srcEquals st.src.val = (.ok (.prim q) (endRun h), A2, st.src.val))
    (hA2 : setsOf A2 = []) {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : EffDependsOn st (.src s) e) (hc : ¬ EffDependsOn st (.src cell) e) (hns : e ∉ st.sched) :
    e ∈ (topRun g (top (toM (eval E C n (.comp x op r)) sl)) st).sched ↔
      svEq E.O (.js (.prim q)) (cur h st.src.val s) = false := by
  obtain ⟨σ', A0, hA0, h1, _⟩ := compound_exec (E := E) (C := C) (n := n) hO (op := op) hx hr1 hop hx
    (show s < (endRun h).nsrc from hs) (mayWrite_of _ _ (.inl rfl))
  refine equality_strict_run hgr hrm hO hr hm (A := A0 ++ (A ++ A2)) (h1 := endRun h) ?_ rfl
    (by simpa only [List.append_assoc] using h1) he hl hh hd hc hns
  simp only [setsOf_append, hA0.1, hA, hA2, List.append_nil]

/-- **`v++` and the other update expressions update if and only if the new numeric value is not strictly
  equal to the current value** (req state.decl.compound, req state.equality.strict). -/
theorem update_schedules {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) {x : Nm} (inc pre : Bool)
    {sl : Slots} {s : Nat} (hx : sl.at x = some s) (hs : s < h.nsrc) {m : XJ P} {q : P} {A1 : List (Prg.Act (SV P))}
    (hnum : (C.js.numeric (val h st.src.val s) (endRun h)).exec g.srcEquals st.src.val = (.ok m (endRun h), A1, st.src.val))
    (hst : C.js.step inc m = .prim q) (hA1 : setsOf A1 = []) {e : Nat} (he : e < g.nEff) (hl : st.live e = true)
    (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e) (hc : ¬ EffDependsOn st (.src cell) e) (hns : e ∉ st.sched) :
    e ∈ (topRun g (top (toM (eval E C n (.upd x inc pre)) sl)) st).sched ↔
      svEq E.O (.js (.prim q)) (cur h st.src.val s) = false := by
  obtain ⟨σ', A0, hA0, h1, _⟩ := update_exec (E := E) (C := C) (n := n) (h := endRun h) (σ := st.src.val) hO inc pre hx hnum hst
    (show s < (endRun h).nsrc from hs) (mayWrite_of _ _ (.inl rfl))
  refine equality_strict_run hgr hrm hO hr hm (A := A0 ++ A1) (h1 := endRun h) ?_ rfl
    (by simpa only [List.append_assoc] using h1) he hl hh hd hc hns
  simp only [setsOf_append, hA0.1, hA1, List.append_nil]

/-- **A logical assignment that short-circuits updates if and only if the current value is not strictly
  equal to itself**, that is for `NaN` only (req state.decl.logical-assignment, req state.equality.strict). -/
theorem logic_short_schedules {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) {x : Nm} {op : LOp} (r : Ex P)
    {sl : Slots} {s : Nat} (hx : sl.at x = some s) (hs : s < h.nsrc) (ht : op.takes C.js (val h st.src.val s) = false)
    (hjs : ∃ v, cur h st.src.val s = .js v)
    (hst : C.raw x = true ∨ isStateProxy E (val h st.src.val s) = true ∨
      (kindOf E h.objs (val h st.src.val s) ≠ some .plain ∧ kindOf E h.objs (val h st.src.val s) ≠ some .array))
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e)
    (hc : ¬ EffDependsOn st (.src cell) e) (hns : e ∉ st.sched) :
    e ∈ (topRun g (top (toM (eval E C n (.logic x op r)) sl)) st).sched ↔
      ∃ q, val h st.src.val s = .prim q ∧ E.O.strictEq q q = false := by
  obtain ⟨A0, σ', hA0, h1, _⟩ := logic_short (E := E) (C := C) (n := n) hO (op := op) r (h := endRun h) hx ht hs
    (mayWrite_of _ _ (.inl rfl)) hjs hst
  refine (equality_strict_run hgr hrm hO hr hm (h1 := endRun h) hA0.1 rfl h1 he hl hh hd hc hns).trans ?_
  obtain ⟨v, hv⟩ := hjs
  have h2 : val h st.src.val s = v := by unfold val; rw [hv]; rfl
  show svEq E.O (.js (val h st.src.val s)) _ = false ↔ _
  rw [h2, hv]
  cases v with
  | prim q => exact ⟨fun h3 => ⟨q, rfl, h3⟩, fun ⟨q', h3, h4⟩ => by cases h3; exact h4⟩
  | _ => simp [svEq, xjEq]

/-- **`NaN` after `NaN` is a change** (req state.equality.strict), and so is any primitive that
  StrictEquals does not find equal to itself, whether or not the variable was assigned before. -/
theorem equality_nan {O : POracle P} {q : P} (hq : O.strictEq q q = false) :
    svEq O (.js (.prim q)) (.js (.prim q)) = false := hq

/-- **`-0` after `+0` is not a change** (req state.equality.strict): two primitives that StrictEquals finds
  equal, although they are different values. -/
theorem equality_zeros {O : POracle P} {p q : P} (hq : O.strictEq p q = true) :
    svEq O (.js (.prim p)) (.js (.prim q)) = true := hq

/-- The run of StateProxySet for a key with the source `s` (not `length` of an array), when the target
  has no setter for the key: when StrictEquals finds the stored value different from the current one,
  the first Set is that of `s`; otherwise no Set is performed. -/
theorem psetX_sets {eq : Nat → SV P → SV P → Bool} (hEq : Strict E eq) {h : H P} {i : Nat} {r : PR P} {k : PKey} {s : Nat}
    (hr : prxAt h i = some r) (hsr : srcOf r.sources k = some s) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hs : s < h.nsrc) (hw : MayWrite r.version h) (hacc : ∀ a f c d, tGop E h.objs r.target k ≠ some (.acc a (some f) c d))
    (σ : Nat → SV P) (w : XJ P) :
    ∃ pv h1 rest, proxify E w h = .ret (.ok pv h1) ∧ Conv E false w h pv h1 ∧
      setsOf ((psetX E i k w h).exec eq σ).2.1 =
        (if svEq E.O (.js pv) (cur h σ s) = false then (s, .js pv) :: rest else []) ∧
      (cur h σ s ≠ .missing → (psetX E i k w h).exec eq σ =
        (.ok () h1, [.peek s, .peek s] ++ (if svEq E.O (.js pv) (cur h σ s) = false then [.set s (.js pv)] else []),
          setTo E.O h σ s (.js pv))) := by
  obtain ⟨pv, h1, h2, h3⟩ := conv_ret E false w h
  have h2' : proxify E w h = .ret (.ok pv h1) := by simpa [conv] using h2
  have hset := setSrc_exec E.O eq σ h1 s (.js pv) (Nat.lt_of_lt_of_le hs h3.nsrc) (hEq s)
  have hcur1 : cur h1 σ s = cur h σ s := h3.cur σ hs
  have hto : setTo E.O h1 σ s (.js pv) = setTo E.O h σ s (.js pv) := by unfold setTo; rw [hcur1]
  rw [hcur1, hto] at hset
  -- after the Set of the source
  have hmatch : callSetter E i r k w h1.objs = M.pure () := by
    unfold callSetter
    rw [h3.objs]
    split
    · rename_i a f c d heq; exact absurd heq (hacc a f c d)
    · rfl
  let tail : M P Unit := if cur h σ s = .missing then M.bind M.getH (fun h => match prxAt h i with
        | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
        | none => M.pure ())
      else M.pure ()
  have hrun : (psetX E i k w h).exec eq σ =
      (((tail h1).exec eq (setTo E.O h σ s (.js pv))).1,
        [.peek s, .peek s] ++ (if svEq E.O (.js pv) (cur h σ s) = false then [.set s (.js pv)] else []) ++
          ((tail h1).exec eq (setTo E.O h σ s (.js pv))).2.1,
        ((tail h1).exec eq (setTo E.O h σ s (.js pv))).2.2) := by
    unfold psetX
    simp only [hr, hsr, hk, ite_false]
    unfold M.bind
    rw [hw]
    simp only [Prg.bind]
    unfold psetHit
    simp only [M.bind, M.peekS, Prg.bind, Prg.exec]
    rw [h2']
    simp only [Prg.bind]
    rw [Prg.exec_bind, hset]
    simp only [M.getH, Prg.bind]
    rw [hmatch]
    rfl
  refine ⟨pv, h1, setsOf ((tail h1).exec eq (setTo E.O h σ s (.js pv))).2.1, h2', h3, ?_, fun hm => ?_⟩
  · rw [hrun]
    simp only [setsOf_append, setsOf, List.nil_append]
    by_cases hv : svEq E.O (.js pv) (cur h σ s) = false
    · simp [hv, setsOf]
    · simp only [hv, ite_false, setsOf, List.nil_append, Bool.true_eq_false]
      have hm : cur h σ s ≠ .missing := by
        intro hm; rw [hm] at hv; exact hv rfl
      simp [tail, hm, Prg.exec, setsOf]
  · rw [hrun]
    simp [tail, hm, Prg.exec]

/-- What StateProxySet performs after the Set of the source: the setter of the target, if it has one for
  the key, and the change of the keys when the property was missing (steps 10 to 13). -/
def psetRest (E : Env P) (i : Nat) (r : PR P) (k : PKey) (w : XJ P) (miss : Bool) : M P Unit :=
  M.bind M.getH (fun h => M.bind (callSetter E i r k w h.objs) (fun _ =>
    if miss = true then M.bind M.getH (fun h => match prxAt h i with
      | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
      | none => M.pure ())
    else M.pure ()))

/-- The run of StateProxySet for a key with the source `s`, whether or not the target has a setter for the
  key: Set(s, CreateStateProxy(w)), and then `psetRest`, from the values that this Set left. -/
theorem psetX_run {eq : Nat → SV P → SV P → Bool} (hEq : Strict E eq) {h : H P} {i : Nat} {r : PR P} {k : PKey} {s : Nat}
    (hr : prxAt h i = some r) (hsr : srcOf r.sources k = some s) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hs : s < h.nsrc) (hw : MayWrite r.version h) (σ : Nat → SV P) (w : XJ P) :
    ∃ pv h1, proxify E w h = .ret (.ok pv h1) ∧ Conv E false w h pv h1 ∧
      (psetX E i k w h).exec eq σ =
        (((psetRest E i r k w (decide (cur h σ s = .missing)) h1).exec eq (setTo E.O h σ s (.js pv))).1,
          .peek s :: setActs E s pv h σ ++
            ((psetRest E i r k w (decide (cur h σ s = .missing)) h1).exec eq (setTo E.O h σ s (.js pv))).2.1,
          ((psetRest E i r k w (decide (cur h σ s = .missing)) h1).exec eq (setTo E.O h σ s (.js pv))).2.2) := by
  obtain ⟨pv, h1, h2, h3⟩ := conv_ret E false w h
  have h2' : proxify E w h = .ret (.ok pv h1) := by simpa [conv] using h2
  have hset := setSrc_exec E.O eq σ h1 s (.js pv) (Nat.lt_of_lt_of_le hs h3.nsrc) (hEq s)
  have hcur1 : cur h1 σ s = cur h σ s := h3.cur σ hs
  have hto : setTo E.O h1 σ s (.js pv) = setTo E.O h σ s (.js pv) := by unfold setTo; rw [hcur1]
  rw [hcur1, hto] at hset
  refine ⟨pv, h1, h2', h3, ?_⟩
  unfold psetX
  simp only [hr, hsr, hk, ite_false]
  unfold M.bind
  rw [hw]
  simp only [Prg.bind]
  unfold psetHit
  simp only [M.bind, M.peekS, Prg.bind, Prg.exec]
  rw [h2']
  simp only [Prg.bind]
  rw [Prg.exec_bind, hset]
  simp only [psetRest, decide_eq_true_eq]
  rfl

/-- [[Set]] of a proxy: the Sets of the trap; the check of the invariant performs none. -/
theorem proxySetX_sets (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (i : Nat) (k : PKey) (w : XJ P) :
    setsOf ((proxySetX E i k w h).exec eq σ).2.1 = setsOf ((psetX E i k w h).exec eq σ).2.1 ∧
      ((proxySetX E i k w h).exec eq σ).2.2 = ((psetX E i k w h).exec eq σ).2.2 := by
  unfold proxySetX
  unfold M.bind
  rw [Prg.exec_bind]
  generalize (psetX E i k w h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  rw [setsOf_append]
  cases res with
  | err y h' => simp [Prg.exec, setsOf]
  | ok a h' =>
    simp only [M.getH, Prg.bind]
    cases prxAt h' i with
    | none => simp [M.pure, Prg.exec, setsOf]
    | some r =>
      dsimp only
      split <;> simp [M.pure, M.throw, Prg.exec, setsOf]

/-- **State equality, for a property of a state proxy** (req state.equality.strict). In every reachable
  state, let an event handler assign any value `w` to a property of a state proxy that has the source
  `s` (a property that a reaction has read has one), other than `length` of an array (`length_set`),
  where the target has no setter; let `pv` be CreateStateProxy(w). A live effect that depends on `s`,
  directly or through deriveds, and is not scheduled yet, is scheduled if and only if
  StrictEquals(pv, current value) is false. A deleted property holds `~missing~`, which equals no
  value. -/
theorem equality_strict_property {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) {i : Nat} {r : PR P} {k : PKey} {s : Nat}
    (hp : prxAt h i = some r) (hsr : srcOf r.sources k = some s) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hs : s < h.nsrc) (hacc : ∀ a f c d, tGop E h.objs r.target k ≠ some (.acc a (some f) c d)) (w : XJ P)
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e)
    (hc : ¬ EffDependsOn st (.src cell) e) (hns : e ∉ st.sched) :
    ∃ pv h1, proxify E w (endRun h) = .ret (.ok pv h1) ∧
      (e ∈ (topRun g (top (setVal E (.prx i) k w)) st).sched ↔ svEq E.O (.js pv) (cur h st.src.val s) = false) := by
  obtain ⟨pv, h1, rest, h2, _, h3, _⟩ := psetX_sets (E := E) hO (h := endRun h) hp hsr hk hs
    (mayWrite_of _ _ (.inl rfl)) hacc st.src.val w
  refine ⟨pv, h1, h2, one_set_iff (O := E.O) hgr hrm hO hr hm _ (rest := rest) ?_ he hl hh hd hc hns⟩
  show setsOf ((proxySetX E i k w (endRun h)).exec g.srcEquals st.src.val).2.1 = _
  rw [(proxySetX_sets _ _ _ _ _ _).1]
  exact h3

/-- **State equality, for a property of a state proxy whose target has a setter for the key** (req
  state.equality.strict), or any other property that has a source. Assigning `w` performs Set(s, pv) first,
  with `pv` CreateStateProxy(w): it writes `s` and schedules the live effects that depend on `s` when
  StrictEquals(pv, current value) is false; when it is true, it writes nothing, so that all the Sets of the
  assignment are those of the setter (`psetRest`, which runs in both cases). -/
theorem equality_strict_setter {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals)
    {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h) {i : Nat} {r : PR P} {k : PKey} {s : Nat}
    (hp : prxAt h i = some r) (hsr : srcOf r.sources k = some s) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hs : s < h.nsrc) (w : XJ P) :
    ∃ pv h1, proxify E w (endRun h) = .ret (.ok pv h1) ∧
      setsOf ((setVal E (.prx i) k w (endRun h)).exec g.srcEquals st.src.val).2.1 =
        (if svEq E.O (.js pv) (cur h st.src.val s) = false then [(s, .js pv)] else []) ++
          setsOf ((psetRest E i r k w (decide (cur h st.src.val s = .missing)) h1).exec g.srcEquals
            (setTo E.O h st.src.val s (.js pv))).2.1 ∧
      (svEq E.O (.js pv) (cur h st.src.val s) = false → ∀ e, e < g.nEff → st.live e = true → e ∉ st.held →
        EffDependsOn st (.src s) e → e ∈ (topRun g (top (setVal E (.prx i) k w)) st).sched) := by
  obtain ⟨pv, h1, h2, _, h3⟩ := psetX_run (E := E) hO (h := endRun h) hp hsr hk hs (mayWrite_of _ _ (.inl rfl)) st.src.val w
  have h4 : setsOf ((setVal E (.prx i) k w (endRun h)).exec g.srcEquals st.src.val).2.1 =
      (if svEq E.O (.js pv) (cur h st.src.val s) = false then [(s, .js pv)] else []) ++
        setsOf ((psetRest E i r k w (decide (cur h st.src.val s = .missing)) h1).exec g.srcEquals
          (setTo E.O h st.src.val s (.js pv))).2.1 := by
    show setsOf ((proxySetX E i k w (endRun h)).exec g.srcEquals st.src.val).2.1 = _
    rw [(proxySetX_sets _ _ _ _ _ _).1, h3]
    simp only [List.cons_append, setsOf, setsOf_append, setsOf_setActs]
    rfl
  refine ⟨pv, h1, h2, h4, fun hv e he hl hh hd => ?_⟩
  rw [top_acts _ st h hm, h4]
  simp only [hv, ite_true, List.cons_append, List.nil_append]
  refine set_sched_mono _ _ _ (setAll_sched_mono _ (set g st s (.js pv)) ?_)
  exact (propagation_effects hgr hrm hr s _ (changes_machine hO hv) e he hl hh hd).2

/-! ### Mutating the value of a raw state variable -/

/-- A mutation of an object: the assignment of a property (`length` included), `delete`, or `push`. The
  other mutating methods of arrays (ECMA-262 23.1.3: `pop`, `shift`, `unshift`, `splice`, `reverse`, `sort`,
  `fill`, `copyWithin`) mutate their receiver only by sequences of [[Set]] and [[Delete]]; the values that
  they write are arbitrary here. -/
inductive Mut (P : Type) where
  | set (k : PKey) (w : XJ P)
  | del (k : PKey)
  | push (w : XJ P)

/-- The expression `x.k = w`, `delete x.k` or `x.push(w)`. -/
def Mut.ex (x : Nm) : Mut P → Ex P
  | .set k w => .setProp (.read x) k (.host (M.pure w))
  | .del k => .delProp (.read x) k
  | .push w => .push (.read x) (.host (M.pure w))

/-- The mutations in order, followed by `last`. -/
def mutate (x : Nm) (last : Ex P) : List (Mut P) → Ex P
  | [] => last
  | m :: ms => .seq (m.ex x) (mutate x last ms)

/-- The assignment of a property of an ordinary object writes no source (it is outside the runtime), and
  only changes that object. -/
theorem setVal_ho {i : Nat} {h : H P} {arr : Bool} {props : List (PKey × XJ P)} {len : Nat}
    (ho : h.objs[i]? = some (.ord arr props len)) (k : PKey) (w : XJ P) :
    ∃ h' props' len', setVal E (.ho i) k w h = .ret (.ok () h') ∧ h' = { h with objs := h'.objs } ∧
      h'.objs[i]? = some (.ord arr props' len') := by
  have h1 : setVal E (.ho i) k w h = .ret (.ok () { h with objs := lset h.objs i (ordSet E (.ord arr props len) k w) }) := by
    simp [setVal, proxyOf, objSet, ho]
  have h2 : ∃ p' l', ordSet E (.ord arr props len) k w = .ord arr p' l' := by
    unfold ordSet
    dsimp only
    split
    · split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨p', l', h2⟩ := h2
  exact ⟨_, p', l', h1, rfl, by rw [← h2]; exact lset_self _ _ _ _ ho⟩

/-- `delete` of a property of an ordinary object writes no source, and only changes that object. -/
theorem delVal_ho {i : Nat} {h : H P} {arr : Bool} {props : List (PKey × XJ P)} {len : Nat}
    (ho : h.objs[i]? = some (.ord arr props len)) (k : PKey) :
    ∃ h' props' len', delVal E (.ho i) k h = .ret (.ok () h') ∧ h' = { h with objs := h'.objs } ∧
      h'.objs[i]? = some (.ord arr props' len') := by
  have h1 : delVal E (.ho i) k h = .ret (.ok () { h with objs := lset h.objs i (ordDel (.ord arr props len) k) }) := by
    simp [delVal, proxyOf, objDel, ho]
  have h2 : ∃ p' l', ordDel (.ord arr props len) k = .ord arr p' l' := by
    unfold ordDel
    dsimp only
    split <;> exact ⟨_, _, rfl⟩
  obtain ⟨p', l', h2⟩ := h2
  exact ⟨_, p', l', h1, rfl, by rw [← h2]; exact lset_self _ _ _ _ ho⟩

/-- `push` on an ordinary array writes no source. -/
theorem pushVal_ho {i : Nat} {h : H P} {props : List (PKey × XJ P)} {len : Nat}
    (ho : h.objs[i]? = some (.ord true props len)) (w : XJ P) :
    ∃ v h' props' len', pushVal E (.ho i) w h = .ret (.ok v h') ∧ h' = { h with objs := h'.objs } ∧
      h'.objs[i]? = some (.ord true props' len') := by
  have hget : vGet E (.ho i) PKey.length h = .ret (.ok (.prim (E.O.ofNat len)) h) :=
    vGet_plain i _ h.objs _ (.inl ⟨true, false, false, by simp [tGop, ho]⟩) h rfl
  obtain ⟨h1, p1, l1, a1, a2, a3⟩ := setVal_ho (E := E) ho (.idx (E.O.toU32 (E.O.ofNat len))) w
  obtain ⟨h2, p2, l2, b1, b2, b3⟩ := setVal_ho (E := E) a3 PKey.length
    (.prim (E.O.ofNat (E.O.toU32 (E.O.ofNat len) + 1)))
  refine ⟨.prim (E.O.ofNat (E.O.toU32 (E.O.ofNat len) + 1)), h2, p2, l2, ?_, ?_, b3⟩
  · unfold pushVal M.bind
    rw [hget]
    simp only [Prg.bind]
    rw [a1]
    simp only [Prg.bind]
    rw [b1]
    exact rfl
  · rw [b2, a2]

/-- **The run of any mutations of the value of a variable** (req state.raw.mutation-not-reactive): when the
  variable holds an ordinary object (an array, when `push` is among the mutations), assigning
  properties of it, deleting them and calling `push`, in any number and order, performs no Set and changes nothing
  but that object. -/
theorem muts_exec {eq : Nat → SV P → SV P → Bool} {x : Nm} {sl : Slots} {s : Nat} (hx : sl.at x = some s) {i : Nat}
    {σ : Nat → SV P} (last : Ex P) : ∀ (ms : List (Mut P)) (h : H P), val h σ s = .ho i → ∀ {arr props len},
    h.objs[i]? = some (.ord arr props len) → ((∃ w, Mut.push w ∈ ms) → arr = true) →
    ∃ h' A props' len', h' = { h with objs := h'.objs } ∧ h'.objs[i]? = some (.ord arr props' len') ∧ setsOf A = [] ∧
      (eval E C n (mutate x last ms) sl h).exec eq σ =
        (((eval E C n last sl h').exec eq σ).1, A ++ ((eval E C n last sl h').exec eq σ).2.1,
          ((eval E C n last sl h').exec eq σ).2.2)
  | [], h, _, _, props, len, ho, _ => ⟨h, [], props, len, by cases h; rfl, ho, rfl, by simp [mutate]⟩
  | m :: ms, h, hv, arr, props, len, ho, ha => by
    have hone : ∃ v h1 A p1 l1, Evals E C n eq (m.ex x) sl h σ v sl h1 A σ ∧ setsOf A = [] ∧
        h1 = { h with objs := h1.objs } ∧ h1.objs[i]? = some (.ord arr p1 l1) := by
      obtain ⟨A0, hrd, hA0⟩ : ∃ A, Evals E C n eq (.read x) sl h σ (val h σ s) sl h A σ ∧ setsOf A = [] := by
        by_cases hq : h.untrack = true ∨ s ∈ h.owned
        · refine ⟨[.peek s], ?_, rfl⟩
          unfold Evals eval
          simp [evalF, readVar, hx, X.lift, getVar, M.bind, M.getS, hq, Prg.bind, Prg.exec, M.pure, val, cur, bind, pure]
        · refine ⟨[.get s], ?_, rfl⟩
          unfold Evals eval
          simp [evalF, readVar, hx, X.lift, getVar, M.bind, M.getS, hq, Prg.bind, Prg.exec, M.pure, val, cur, bind, pure]
      rw [hv] at hrd
      have hhost : ∀ w, Evals E C n eq (.host (M.pure w)) sl h σ w sl h [] σ := fun w => rfl
      cases m with
      | set k w =>
        obtain ⟨h1, p1, l1, a1, a2, a3⟩ := setVal_ho (E := E) ho k w
        refine ⟨w, h1, _, p1, l1, by
          show (X.bind (evalF E C (callN E C n) (.read x)) (fun o => X.bind (evalF E C (callN E C n) (.host (M.pure w)))
            (fun v => X.bind (X.lift (setVal E o k v)) (fun _ => X.pure v))) sl h).exec eq σ = _
          rw [hrd.then, (hhost w).then, X.exec_ok (by rw [X.lift_exec, a1]; rfl)]
          simp [X.pure_exec, Prg.exec], hA0, a2, a3⟩
      | del k =>
        obtain ⟨h1, p1, l1, a1, a2, a3⟩ := delVal_ho (E := E) ho k
        refine ⟨.undef, h1, _, p1, l1, by
          show (X.bind (evalF E C (callN E C n) (.read x)) (fun o => X.bind (X.lift (delVal E o k))
            (fun _ => X.pure XJ.undef)) sl h).exec eq σ = _
          rw [hrd.then, X.exec_ok (by rw [X.lift_exec, a1]; rfl)]
          simp [X.pure_exec, Prg.exec], hA0, a2, a3⟩
      | push w =>
        have harr : arr = true := ha ⟨w, .head _⟩
        subst harr
        obtain ⟨v, h1, p1, l1, a1, a2, a3⟩ := pushVal_ho (E := E) ho w
        refine ⟨v, h1, _, p1, l1, by
          show (X.bind (evalF E C (callN E C n) (.read x)) (fun o => X.bind (evalF E C (callN E C n) (.host (M.pure w)))
            (fun v => X.lift (pushVal E o v))) sl h).exec eq σ = _
          rw [hrd.then, (hhost w).then, X.lift_exec, a1]
          simp only [Prg.exec, List.append_nil], hA0, a2, a3⟩
    obtain ⟨v, h1, A, p1, l1, b1, b2, b3, b4⟩ := hone
    have hv1 : val h1 σ s = .ho i := by rw [b3]; exact hv
    obtain ⟨h', A', p', l', c1, c2, c3, c4⟩ := muts_exec hx last ms h1 hv1 b4
      (fun ⟨w, hw⟩ => ha ⟨w, .tail _ hw⟩)
    refine ⟨h', A ++ A', p', l', by rw [c1, b3], c2, by rw [setsOf_append, b2, c3]; rfl, ?_⟩
    show (X.bind (evalF E C (callN E C n) (m.ex x)) (fun _ => evalF E C (callN E C n) (mutate x last ms)) sl h).exec eq σ = _
    rw [b1.then]
    have c4' : (evalF E C (callN E C n) (mutate x last ms) sl h1).exec eq σ = _ := c4
    rw [c4']
    simp

/-- **Mutating the value of a raw state variable does not update** (req state.raw.mutation-not-reactive). In
  every state of the machine, let the raw state variable `x` hold an ordinary object, and let an event
  handler assign and delete properties of it and call `push` on it, in any number and order (which covers
  every mutating method of arrays, `Mut`), and then assign the variable its own value (`x = x`). No effect is scheduled by it, whether it reads `x` or not, and no
  source changes. That an assignment of a value that is not strictly equal schedules the effects
  that read `x` is `equality_strict_variable`. -/
theorem raw_mutation_not_reactive {g : Graph (SV P)} (hO : Strict E g.srcEquals) {st : St (SV P)} {h : H P}
    (hm : st.src.val cell = .mem h) {x : Nm} (hraw : C.raw x = true) {sl : Slots} {s : Nat} (hx : sl.at x = some s)
    (hs : s < h.nsrc) {i : Nat} (hv : cur h st.src.val s = .js (.ho i)) {arr : Bool} {props : List (PKey × XJ P)} {len : Nat}
    (ho : h.objs[i]? = some (.ord arr props len)) (ms : List (Mut P)) (ha : (∃ w, Mut.push w ∈ ms) → arr = true)
    {e : Nat} (hc : ¬ EffDependsOn st (.src cell) e) :
    ∀ last ∈ [Ex.host (M.pure XJ.undef), Ex.asg x (.read x)],
      setsOf ((toM (eval E C n (mutate x last ms)) sl (endRun h)).exec g.srcEquals st.src.val).2.1 = [] ∧
      (topRun g (top (toM (eval E C n (mutate x last ms)) sl)) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top (toM (eval E C n (mutate x last ms)) sl)) st).sched ↔ e ∈ st.sched) := by
  intro last hlast
  have key : setsOf ((toM (eval E C n (mutate x last ms)) sl (endRun h)).exec g.srcEquals st.src.val).2.1 = [] := by
    rw [toM_exec]
    have hv' : val (endRun h) st.src.val s = .ho i := by unfold val; rw [cur_endRun, hv]; rfl
    obtain ⟨h', A, p', l', h1, h2, h3, h4⟩ := muts_exec (E := E) (C := C) (n := n) (eq := g.srcEquals) hx last ms
      (endRun h) hv' ho ha
    rw [h4]
    simp only [setsOf_append, h3, List.nil_append]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlast
    rcases hlast with rfl | rfl
    · rfl
    · have hrx : h'.rx = none := by rw [h1]; rfl
      have hs' : s < h'.nsrc := by rw [h1]; exact hs
      have hcur' : cur h' st.src.val s = .js (.ho i) := by rw [h1]; exact hv
      have hval' : val h' st.src.val s = .ho i := by unfold val; rw [hcur']; rfl
      obtain ⟨A1, hrd, _⟩ := read_exec (E := E) (C := C) (n := n) (eq := g.srcEquals) hx h' st.src.val
      have hA1 : setsOf A1 = [] := by
        have : (readVar x sl h').exec g.srcEquals st.src.val = _ := hrd
        unfold readVar at this
        rw [hx] at this
        simp only at this
        rw [X.lift_exec] at this
        have h5 := congrArg (fun q => setsOf q.2.1) this
        simp only at h5
        rw [← h5]
        unfold getVar M.getS
        simp only [M.bind_eq, M.bind]
        split <;> simp [Prg.bind, Prg.exec, setsOf]
      rw [hval'] at hrd
      obtain ⟨pv, h2', σ', h5, h6⟩ := assign_exec (E := E) (C := C) (n := n) hO hrd hx hs' (mayWrite_of _ _ (.inl hrx))
      obtain ⟨rfl, rfl⟩ := h6.spec.same (.inl hraw)
      have h5' : (eval E C n (.asg x (.read x)) sl h2').exec g.srcEquals st.src.val = _ := h5
      rw [h5', hcur']
      simp only [setsOf_append, hA1, setsOf, List.nil_append]
      simp [svEq, xjEq, setsOf]
  exact ⟨key, no_set _ hm key hc⟩

/-! ### Reading and assigning a property of a proxy that a variable leads to -/

/-- A property of an ordinary object. -/
theorem prop_plain {eq : Nat → SV P → SV P → Bool} {o : Ex P} {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P} {j : Nat}
    {A : List (Prg.Act (SV P))} (ho : Evals E C n eq o sl h σ (.ho j) sl1 h1 A σ1) {k : PKey} {w : XJ P} {a b c : Bool}
    (hk : tGop E h1.objs (.ho j) k = some (.data w a b c)) : Evals E C n eq (.prop o k) sl h σ w sl1 h1 A σ1 := by
  show (X.bind (evalF E C (callN E C n) o) (fun o => X.lift (vGet E o k)) sl h).exec eq σ = _
  rw [ho.then, X.lift_exec, vGet_plain j k h1.objs w (.inl ⟨a, b, c, hk⟩) h1 rfl]
  simp [Prg.exec]

/-- A property of a state proxy that has a source is one Get of the source (sec-stateproxyget). -/
theorem prop_proxy {eq : Nat → SV P → SV P → Bool} {o : Ex P} {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P} {i : Nat}
    {A : List (Prg.Act (SV P))} (ho : Evals E C n eq o sl h σ (.prx i) sl1 h1 A σ1) {k : PKey} {r : PR P} {s : Nat}
    (hr : prxAt h1 i = some r) (hs : srcOf r.sources k = some s) :
    ∃ A', Evals E C n eq (.prop o k) sl h σ (val h1 σ1 s) sl1 h1 (A ++ A') σ1 ∧ setsOf A' = [] ∧
      (h1.untrack = false → s ∉ h1.owned → A' = [.get s]) := by
  have hget : ∀ A', (pget E i k h1).exec eq σ1 = (.ok (decode (M.resolve h1 s (σ1 s))) h1, A', σ1) →
      Evals E C n eq (.prop o k) sl h σ (val h1 σ1 s) sl1 h1 (A ++ A') σ1 := by
    intro A' hp
    show (X.bind (evalF E C (callN E C n) o) (fun o => X.lift (vGet E o k)) sl h).exec eq σ = _
    have : vGet E (.prx i) k = pget E i k := rfl
    rw [ho.then, X.lift_exec, this, hp]
    rfl
  by_cases hq : h1.untrack = true ∨ s ∈ h1.owned
  · refine ⟨[.peek s], hget _ (pget_src_untracked E eq σ1 h1 i r k s hr hs hq), rfl, fun h1 h2 => ?_⟩
    rcases hq with hq | hq
    · rw [h1] at hq; cases hq
    · exact absurd hq h2
  · simp only [not_or, Bool.not_eq_true] at hq
    exact ⟨[.get s], hget _ (pget_src E eq σ1 h1 i r k s hr hs hq.1 hq.2), rfl, fun _ _ => rfl⟩

/-- **A raw state variable that holds state proxies** (req state.raw.contains-proxy). Let the raw state
  variable `x` hold an ordinary object or array whose property `k0` is a state proxy `i` (`x[k0]`), which has
  the source `s` for its property `k`.

  * Reading `x[k0]` gives that proxy, not a copy.
  * An effect that reads `x[k0].k` depends on the source of `x` and on the source of the property.
  * In every reachable state, when an event handler assigns `x[k0].k = w`, a live effect that depends on
    the property and is not scheduled yet is scheduled if and only if the value that the proxy stores
    is not strictly equal to the current one, exactly as for a proxy that `$state` created. -/
theorem raw_contains_proxy {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hv : g.variant = .spec)
    (hO : Strict E g.srcEquals) {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h)
    {x : Nm} {sl : Slots} {s0 : Nat} (hx : sl.at x = some s0) {j : Nat} (hval : val h st.src.val s0 = .ho j)
    {k0 k : PKey} {i : Nat} {a b c : Bool} (hk0 : tGop E h.objs (.ho j) k0 = some (.data (.prx i) a b c)) {r : PR P} {s : Nat}
    (hp : prxAt h i = some r) (hsr : srcOf r.sources k = some s) (hne : s ≠ s0) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hs : s < h.nsrc) (hacc : ∀ a f c d, tGop E h.objs r.target k ≠ some (.acc a (some f) c d)) :
    (∃ A, Evals E C n g.srcEquals (.prop (.read x) k0) sl (endRun h) st.src.val (.prx i) sl (endRun h) A st.src.val) ∧
    (∀ e' kd, g.eff e' = react kd (toM (eval E C n (.prop (.prop (.read x) k0) k)) sl) →
      sigs ((runEff g e' st).effDeps e') = [.src s0, .src s]) ∧
    (∀ (w : XJ P) (e : Nat), e < g.nEff → st.live e = true → e ∉ st.held → EffDependsOn st (.src s) e →
      ¬ EffDependsOn st (.src cell) e → e ∉ st.sched →
      ∃ pv h1, proxify E w (endRun h) = .ret (.ok pv h1) ∧
        (e ∈ (topRun g (top (toM (eval E C n (.setProp (.prop (.read x) k0) k (.host (M.pure w)))) sl)) st).sched ↔
          svEq E.O (.js pv) (cur h st.src.val s) = false)) := by
  have hrd : ∀ h' : H P, val h' st.src.val s0 = .ho j → h'.objs = h.objs →
      ∃ A, Evals E C n g.srcEquals (.prop (.read x) k0) sl h' st.src.val (.prx i) sl h' A st.src.val ∧ setsOf A = [] ∧
        (h'.untrack = false → s0 ∉ h'.owned → A = [.get s0]) := by
    intro h' h1 h2
    obtain ⟨A, h3, h4, h5⟩ := read_sets (E := E) (C := C) (n := n) (eq := g.srcEquals) hx h' st.src.val
    rw [h1] at h3
    exact ⟨A, prop_plain h3 (by rw [h2]; exact hk0), h4, h5⟩
  refine ⟨?_, fun e' kd hge => ?_, fun w e he hl hh hd hc hns => ?_⟩
  · obtain ⟨A, h1, _⟩ := hrd (endRun h) hval rfl
    exact ⟨A, h1⟩
  · rw [react_run_deps g hv e' kd _ hge st h hm]
    obtain ⟨A, h1, _, h2⟩ := hrd (startRun kd h) hval rfl
    obtain ⟨A', h3, _, h4⟩ := prop_proxy h1 (k := k) (r := r) (s := s) hp hsr
    have h3' : (eval E C n (.prop (.prop (.read x) k0) k) sl (startRun kd h)).exec g.srcEquals st.src.val = _ := h3
    rw [toM_exec, h3', h2 rfl (by simp [startRun]), h4 rfl (by simp [startRun])]
    simp [Prg.Act.tracked, addSigs, hne]
  · obtain ⟨A, h1, hA, _⟩ := hrd (endRun h) hval rfl
    obtain ⟨pv, h2, rest, h3, _, h4, _⟩ := psetX_sets (E := E) hO (h := endRun h) hp hsr hk hs
      (mayWrite_of _ _ (.inl rfl)) hacc st.src.val w
    refine ⟨pv, h2, h3, one_set_iff (O := E.O) hgr hrm hO hr hm _ (rest := rest) ?_ he hl hh hd hc hns⟩
    rw [toM_exec]
    have hhost : Evals E C n g.srcEquals (.host (M.pure w)) sl (endRun h) st.src.val w sl (endRun h) [] st.src.val := rfl
    show setsOf ((X.bind (evalF E C (callN E C n) (.prop (.read x) k0)) (fun o => X.bind (evalF E C (callN E C n)
      (.host (M.pure w))) (fun v => X.bind (X.lift (setVal E o k v)) (fun _ => X.pure v))) sl (endRun h)).exec
      g.srcEquals st.src.val).2.1 = _
    rw [h1.then, hhost.then]
    simp only [setsOf_append, hA, List.nil_append]
    have h5 : ∀ (m : M P Unit), setsOf ((X.bind (X.lift m) (fun _ => X.pure w) sl (endRun h)).exec g.srcEquals st.src.val).2.1 =
        setsOf ((m (endRun h)).exec g.srcEquals st.src.val).2.1 := by
      intro m
      unfold X.bind
      rw [Prg.exec_bind, X.lift_exec, setsOf_append]
      cases ((m (endRun h)).exec g.srcEquals st.src.val).1 <;> simp [X.pure, Prg.exec, setsOf]
    rw [h5]
    show setsOf ((proxySetX E i k w (endRun h)).exec g.srcEquals st.src.val).2.1 = _
    rw [(proxySetX_sets _ _ _ _ _ _).1]
    exact h4

/-! ### Constant variables -/

/-- **The properties of the state proxy of a constant variable can be changed** (req state.decl.const,
  second half). Let the variable `x` hold the state proxy `i`, let its property `k` have the source `s` and a
  value, and let the invariant of [[Set]] hold (it does for a writable property). The assignment
  `x.k = w` completes with the value `w`; the variable has the same source and holds the same proxy
  afterwards; and a read of `x.k` gives the value that the proxy stores for `w`, or the old value when
  it is strictly equal to it. Nothing is assumed about how `x` was declared: the compile error for an
  assignment to a constant concerns the assignments whose target is the variable itself
  (`SvelteStatic.Pkg03Scoping03.component_constant`, `module_constant`, `assign_member`). -/
theorem const_property {eq : Nat → SV P → SV P → Bool} (hEq : Strict E eq) {x : Nm} {sl : Slots} {s0 : Nat}
    (hx : sl.at x = some s0) {h : H P} {σ : Nat → SV P} (h0 : s0 < h.nsrc) {i : Nat} (hv : val h σ s0 = .prx i) {r : PR P}
    {k : PKey} {s : Nat} (hr : prxAt h i = some r) (hsr : srcOf r.sources k = some s) (hne : s ≠ s0)
    (hk : ¬ (r.isArray = true ∧ k = PKey.length)) (hs : s < h.nsrc) (hw : MayWrite r.version h)
    (hacc : ∀ a f c d, tGop E h.objs r.target k ≠ some (.acc a (some f) c d)) (hmiss : cur h σ s ≠ .missing) (w : XJ P)
    (hinv : E.inv.set (tGop E h.objs r.target k) w = true) :
    ∃ pv h1 σ1 A, StoredAs E false w pv h1 ∧ Evals E C n eq (.setProp (.read x) k (.host (M.pure w))) sl h σ w sl h1 A σ1 ∧
      val h1 σ1 s0 = .prx i ∧
      (∃ v A', Evals E C n eq (.prop (.read x) k) sl h1 σ1 v sl h1 A' σ1 ∧
        ((svEq E.O (.js pv) (cur h σ s) = false ∧ v = pv) ∨ (svEq E.O (.js pv) (cur h σ s) = true ∧ v = val h σ s))) := by
  obtain ⟨pv, h1, rest, h2, h3, _, h4⟩ := psetX_sets (E := E) hEq hr hsr hk hs hw hacc σ w
  have h4 := h4 hmiss
  obtain ⟨A0, hrd, _, _⟩ := read_sets (E := E) (C := C) (n := n) (eq := eq) hx h σ
  rw [hv] at hrd
  obtain ⟨l, hl, _⟩ := h3.grown.prx
  have hr1 : prxAt h1 i = some r := by
    unfold prxAt at hr ⊢
    rw [hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]; exact hr
  have hset : ∃ A, (setVal E (.prx i) k w h).exec eq σ = (.ok () h1, A, setTo E.O h σ s (.js pv)) := by
    refine ⟨((setVal E (.prx i) k w h).exec eq σ).2.1, ?_⟩
    have : setVal E (.prx i) k w = proxySetX E i k w := rfl
    rw [this]
    unfold proxySetX M.bind
    rw [Prg.exec_bind, h4]
    simp only [M.getH, Prg.bind, hr1, h3.objs, hinv, ite_true, M.pure, Prg.exec]
  obtain ⟨A1, hset⟩ := hset
  have hcur : ∀ t, t < h.nsrc → t ≠ s → cur h1 (setTo E.O h σ s (.js pv)) t = cur h σ t := by
    intro t ht hts
    rw [h3.cur _ ht]; unfold cur; rw [setTo_ne _ _ _ _ _ _ hts]
  have hv1 : val h1 (setTo E.O h σ s (.js pv)) s0 = .prx i := by
    unfold val; rw [hcur s0 h0 (Ne.symm hne)]; exact hv
  have hhost : Evals E C n eq (.host (M.pure w)) sl h σ w sl h [] σ := rfl
  refine ⟨pv, h1, setTo E.O h σ s (.js pv), _, h3.stored, by
    show (X.bind (evalF E C (callN E C n) (.read x)) (fun o => X.bind (evalF E C (callN E C n)
      (.host (M.pure w))) (fun v => X.bind (X.lift (setVal E o k v)) (fun _ => X.pure v))) sl h).exec eq σ = _
    rw [hrd.then, hhost.then, X.exec_ok (by rw [X.lift_exec, hset])]
    simp only [X.pure_exec]
    rfl, hv1, ?_⟩
  obtain ⟨A2, hrd1, _, _⟩ := read_sets (E := E) (C := C) (n := n) (eq := eq) hx h1 (setTo E.O h σ s (.js pv))
  rw [hv1] at hrd1
  obtain ⟨A3, hp, _, _⟩ := prop_proxy hrd1 (k := k) (r := r) (s := s) hr1 hsr
  refine ⟨_, _, hp, ?_⟩
  unfold val
  rw [h3.cur _ hs, cur_setTo]
  cases hc : svEq E.O (.js pv) (cur h σ s)
  · exact .inl ⟨rfl, by simp [decode]⟩
  · exact .inr ⟨rfl, by simp⟩

end SvelteReactivity.Pkg04State05
