/-
  Annex D.1, package 06-props-04: the requirements of the reads and the fallbacks of props, on the definitions that
  `svelte-model pkg-06-props-04` runs.

  Requirement ids: props.read.value, props.decl.rename, props.read.current, props.read.reactive,
  props.fallback.undefined, props.fallback.reapply, props.fallback.init, props.fallback.lazy,
  props.fallback.reactive, props.fallback.memo, props.fallback.not-proxied, bindable.fallback.unbound,
  bindable.fallback.proxy, bindable.bind-undefined, bindable.bound.read.

  In each theorem `w` is a state of a history (`HInv`, which `Reach.hinv` gives for every history of any program), and
  `R` a prop reference whose deriveds are the created ones (`Created`). "Holds no assigned value" is
  `asg d = false` for the derived `d` of [[Local]].
-/
import SvelteReactivity.Pkg06Props04Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props04

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02
open SvelteStatic.Pkg06Props03 (PropKey propNameOf)

variable {P : Type} [DecidableEq P] {g : Graph P} {n0 : Nat} {D : Nat → Bool} {u : P} {R : Ref P}

/-! ### props.read.value, props.decl.rename -/

theorem find_name : ∀ (pat : List (PropDecl P)), (pat.map (·.name)).Nodup → ∀ d ∈ pat, pat.find? (fun x => x.name == d.name) = some d
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: pat, hn, d, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h
    · subst h; simp
    · have hne : x.name ≠ d.name := fun e => hn.1 (by rw [e]; exact List.mem_map_of_mem h)
      simp only [List.find?_cons, beq_iff_eq, hne, ite_false]
      have : (x.name == d.name) = false := by simpa using hne
      rw [this]
      exact find_name pat hn.2 d h

/-- **The local binding of a property** (props.decl.rename). In a pattern whose local names are distinct (an early error of
  ECMA-262 otherwise), the read of the local binding `name` of the property `key: name` is ReadPropReference for the prop
  PropNameOf(`key`), for a key that is an identifier name, a string or a number. -/
theorem local_binding (u : P) (O : PropsObj P) {pat : List (PropDecl P)} (hn : (pat.map (·.name)).Nodup) {d : PropDecl P} (hd : d ∈ pat) :
    readLocal u O pat d.name = some ((d.ref O).read u) ∧ (d.ref O).key = propNameOf d.key := by
  refine ⟨?_, rfl⟩
  simp [readLocal, find_name pat hn d hd]

/-- **The value of a prop** (props.read.value), read through its local binding, for a prop that the component does not write or that
  is bound: when the property of the props object named PropNameOf(`key`) has the value `v`, not `undefined`, the read of the local
  binding completes with `v`, in every state, for every reader (an event handler, an effect, a derived, the template), and does
  nothing else than the [[Get]]. -/
theorem read_value (N : Ora P) (O : PropsObj P) {pat : List (PropDecl P)} (hn : (pat.map (·.name)).Nodup) {d : PropDecl P} (hd : d ∈ pat)
    (hl : d.loc = none) (up : Nat → St P → St P) (m : Mode) (st : St P) (r : Run P) {v : JV P}
    (hv : (exec N up m (O.get u (propNameOf d.key)) st r).res = .ok v) (hne : v ≠ .undef) :
    ∃ c, readLocal u O pat d.name = some c ∧ exec N up m c st r = exec N up m (O.get u (propNameOf d.key)) st r ∧
      (exec N up m c st r).res = .ok v := by
  have h := read_defined (R := d.ref O) N up m st r v hl hv hne
  exact ⟨_, (local_binding u O hn hd).1, h, by rw [h]; exact hv⟩

/-- **The same for a prop that the component writes** (props.read.value), while it holds no assigned value: the read completes with the
  value `v` that the property has after the read (or with the value strictly equal to `v` that the derived kept). -/
theorem read_value_local {w : W P} (h : HInv g n0 D w) (O : PropsObj P) {pat : List (PropDecl P)} (hn : (pat.map (·.name)).Nodup)
    {d : PropDecl P} (hd : d ∈ pat) (hc : Created g u (d.ref O)) {k : Nat} (hl : d.loc = some k) (hmd : w.st.made k = true)
    (hp : Pure n0 D k (O.get u (propNameOf d.key))) (hfd : D d.fd = true) {m : Mode} (hm : m.below k = true) (r : Run P) :
    ∃ c, readLocal u O pat d.name = some c ∧
      let o := exec g.N (upd g) m c w.st r
      (o.st.d.asg k = false → ∀ v, (exec g.N (upd g) .none (O.get u (propNameOf d.key)) o.st {}).res = .ok v → v ≠ .undef →
        ∃ v', o.res = .ok v' ∧ Eqv g.N v' v) :=
  ⟨_, (local_binding u O hn hd).1, local_defined hc h.inv.st h.sv r hl hm hmd hp hfd⟩

/-- **Another prop with the name of the local binding is not read** (props.decl.rename): two props objects that agree on the prop
  named by the key give the same read of the local binding, whatever they hold for its name. -/
theorem rename_other (O O' : PropsObj P) {pat : List (PropDecl P)} (hn : (pat.map (·.name)).Nodup) {d : PropDecl P} (hd : d ∈ pat)
    (h : O.get u (propNameOf d.key) = O'.get u (propNameOf d.key)) : readLocal u O pat d.name = readLocal u O' pat d.name := by
  rw [(local_binding u O hn hd).1, (local_binding u O' hn hd).1]
  simp only [Ref.read, Ref.value, Ref.get, PropDecl.ref, h]
  rfl

/-! ### props.read.current -/

/-- **A read sees the state of the parent at that time** (props.read.current). In any state, an event handler runs any code `c`, which
  may write the state of the parent; nothing is flushed. Then a read of the prop completes with the value that the props object has in
  the state that `c` left. -/
theorem read_current (w : W P) (c : Code P) (hl : R.loc = none) (m : Mode) (r : Run P) {v : JV P} :
    let w1 := (HOp.op (.handler c)).run g u w
    w1.eruns = w.eruns ∧ ((exec g.N (upd g) m (R.get u) w1.st r).res = .ok v → v ≠ .undef →
      (exec g.N (upd g) m (R.read u) w1.st r).res = .ok v) := by
  intro w1
  exact ⟨rfl, fun hv hne => by rw [read_defined _ _ _ _ _ v hl hv hne]; exact hv⟩

/-- The value of a state variable of the parent that a prop reads, after a read of the prop. -/
theorem local_src {st : St P} (hi : Inv g.N st) {m : Mode} (r : Run P) {d i : Nat} (hl : R.loc = some d)
    (hm : m.below d = true) (hd : st.made d = true) (hs : i < st.nsrc) :
    (exec g.N (upd g) m (R.read u) st r).st.d.sval i = st.d.sval i := by
  rw [(local_read g r hl hm hd).1]
  exact (read_ok g d hi).1.sval i hs

/-- **A read right after a write of the parent** (props.read.current, bindable.bound.read). The attribute is an expression or a `bind:` whose
  getter reads the state variable of source `i` of the parent. An event handler assigns `v` to it, and before any flush the prop
  is read: the read returns `v` (or the value strictly equal to `v` that the variable kept), also if the component writes the
  prop but it holds no assigned value (its derived may then keep a value strictly equal to that of the variable); and no effect
  has run. -/
theorem read_after_write {w : W P} (h : HInv g n0 D w) (hc : Created g u R) {i : Nat} (hg : R.get u = getC (.src i)) (hi : i < n0) {v : JV P} (hv : v ≠ .undef)
    (hpl : ∀ a ps, v = .obj a → w.st.heap[a]? ≠ some (.plain ps)) {m : Mode} (r : Run P)
    (hl : ∀ d, R.loc = some d → m.below d = true ∧ w.st.made d = true ∧ D R.fd = true) :
    let w1 := (setOp i v).run g u w
    let o := exec g.N (upd g) m (R.read u) w1.st r
    ((∀ d, R.loc = some d → o.st.d.asg d = false) → ∃ v', o.res = .ok v' ∧ Eqv g.N v' (w1.st.d.sval i) ∧ Eqv g.N (w1.st.d.sval i) v) ∧
      w1.eruns = w.eruns := by
  intro w1 o
  have hs : i < w.st.nsrc := Nat.lt_of_lt_of_le hi h.sv.n
  obtain ⟨_, h2, h3, h4⟩ := setOp_run (g := g) (u := u) h.inv.st hs v
  rw [proxify_id hpl] at h3 h4
  refine ⟨fun ha => ?_, h2⟩
  have hx : Eqv g.N (w1.st.d.sval i) v ∧ w1.st.d.sval i ≠ .undef := by
    cases hj : jsEq g.N.toPrimOracle v (w.st.d.sval i) with
    | true =>
      have h3 : w1.st.d.sval i = w.st.d.sval i := h3 hj
      rw [h3]
      refine ⟨.inr hj, fun e => ?_⟩
      rw [e] at hj; cases v <;> simp [jsEq] at hj hv
    | false => exact ⟨.inl (h4 hj).1, by rw [(h4 hj).1]; exact hv⟩
  have hget : ∀ (m : Mode) (st : St P) (r : Run P), (exec g.N (upd g) m (R.get u) st r).res = .ok (st.d.sval i) := fun m st r => by
    rw [hg, exec_getC]; rfl
  cases hloc : R.loc with
  | none =>
    refine ⟨w1.st.d.sval i, ?_, .inl rfl, hx.1⟩
    show (exec g.N (upd g) m (R.read u) w1.st r).res = _
    rw [read_defined _ _ _ _ _ _ hloc (hget m w1.st r) hx.2]
    exact hget m w1.st r
  | some d =>
    obtain ⟨a1, a2, a3⟩ := hl d hloc
    obtain ⟨hw1, hl1⟩ := hop_v h u (setOp i v)
    have hm1 : w1.st.made d = true := hl1.st.made d a2
    have h5 : o.st.d.sval i = w1.st.d.sval i := local_src hw1.inv.st r hloc a1 hm1 (Nat.lt_of_lt_of_le hi hw1.sv.n)
    obtain ⟨v', e1, e2⟩ := local_defined hc hw1.inv.st hw1.sv r hloc a1 hm1 (by rw [hg]; exact .src i _ hi (fun x => Pure.done x)) a3
      (ha d hloc) (w1.st.d.sval i) (by rw [hget, h5]) hx.2
    exact ⟨v', e1, e2, hx.1⟩

/-! ### props.read.reactive -/

/-- The state of effect `e` after it ran. -/
theorem runE_deps (g : Graph P) (e : Nat) (w : W P) :
    (runE g e w).edeps e = (exec g.N (upd g) .effect (g.eff e) w.st {}).run.acc := by simp [Pkg05DerivedEffects02.runE]

/-- An effect that read the prop, after any code `pre`, depends on the signals that the getter of the parent read. -/
theorem effect_deps (g : Graph P) (hl : R.loc = none) (e : Nat) (w : W P) {pre : Code P} {k : JV P → JV P → Code P}
    (heff : g.eff e = pre.andThen (fun x => (R.read u).andThen (k x))) {x : JV P} (hx : (exec g.N (upd g) .effect pre w.st {}).res = .ok x) {s : Sig}
    (hs : s ∈ treads g.N (upd g) .effect (R.get u) (exec g.N (upd g) .effect pre w.st {}).st (exec g.N (upd g) .effect pre w.st {}).run) :
    ∃ dp ∈ (runE g e w).edeps e, dp.sig = s := by
  rw [runE_deps, heff, exec_andThen_ok hx]
  exact getter_recorded g.N (upd g) (by simp) hl (k x) _ _ s hs

/-- **The child runs again when the value passed by the parent changes** (props.read.reactive, bindable.bound.read). Effect `e` of the child
  runs any code `pre`, then reads the prop, then runs any code `k`. It ran in the state `w`, and the getter of the attribute (any
  expression of the parent) read the state variable of source `i`. Then an event handler assigns a value that is not strictly
  equal to the variable. The next flush runs `e` again, whatever other effects do. -/
theorem child_reruns {w : W P} (h : HInv g n0 D w) (hl : R.loc = none) {e : Nat} (he : e < g.nEff) {pre : Code P} {k : JV P → JV P → Code P}
    (heff : g.eff e = pre.andThen (fun x => (R.read u).andThen (k x))) {x : JV P} (hx : (exec g.N (upd g) .effect pre w.st {}).res = .ok x) {i : Nat}
    (hs : .src i ∈ treads g.N (upd g) .effect (R.get u) (exec g.N (upd g) .effect pre w.st {}).st (exec g.N (upd g) .effect pre w.st {}).run) (v : JV P)
    (hi : i < (runE g e w).st.nsrc) (hne : jsEq g.N.toPrimOracle (proxify v (runE g e w).st {}).2.1 ((runE g e w).st.d.sval i) = false) (n : Nat) :
    let w1 := runE g e w
    let w2 := (setOp i v).run g u w1
    w1.eruns e < (flush g (n + 1) w2).eruns e := by
  intro w1 w2
  have h1 := runE_v h e
  obtain ⟨a1, a2, _, a4⟩ := setOp_run (g := g) (u := u) h1.inv.st hi v
  have := source_change_runs g h1.inv (hop_v h1 u (setOp i v)).1.inv he (effect_deps g hl e w heff hx hs) (by rw [a1]) (a4 hne).2 n
  rwa [a2] at this

/-- **A derived of the child** that read the prop is evaluated again by its next read after such a change (props.read.reactive): the
  getter's signals are among its dependencies (`getter_recorded`, `deps_are_reads`), and one of them has another version. -/
theorem child_derived_reruns {w : W P} (h : HInv g n0 D w) {j i : Nat} (hf : XM.fresh w.st.d (.der j)) (hd : ∃ dp ∈ w.st.d.deps j, dp.sig = .src i)
    (v : JV P) (hi : i < w.st.nsrc) (hne : jsEq g.N.toPrimOracle (proxify v w.st {}).2.1 (w.st.d.sval i) = false) :
    let w1 := (setOp i v).run g u w
    w.st.d.runs j < (readSt g j w1.st).d.runs j := by
  intro w1
  obtain ⟨hw1, hl⟩ := hop_v h u (setOp i v)
  obtain ⟨_, _, _, a4⟩ := setOp_run (g := g) (u := u) h.inv.st hi v
  obtain ⟨dp, hd, hs⟩ := hd
  obtain ⟨hE, _, hf2, _, _⟩ := read_ok g j hw1.inv.st
  refine (changed_reruns (hl.st.trans hE.toGrows) hf hf2 ⟨dp, hd, ?_⟩).1
  have h1 := hE.ver (.src i)
  have h2 : w.st.d.sver i < w1.st.d.sver i := (a4 hne).2
  have h1 : w1.st.d.sver i ≤ (readSt g j w1.st).d.sver i := h1
  rw [hs]; show (readSt g j w1.st).d.sver i ≠ w.st.d.sver i; omega

/-- **What the readers have seen after a flush, for a prop that the component writes** (props.read.reactive). In a settled state (a flush
  leaves one, `flush_settles`), the value that an effect read from the prop, which holds no assigned value, is the value `v` that
  the props object has now. So when the value of the parent changed, the effect ran again (`stale_reader_runs`). -/
theorem local_reader_current {w : W P} (h : HInv g n0 D w) (hs : Settled g w) (hc : Created g u R) {d : Nat} (hl : R.loc = some d)
    (hp : Pure n0 D d (R.get u)) (hfd : D R.fd = true) (ha : w.st.d.asg d = false) {e : Nat} (he : e < g.nEff) {dp : Dep (Cmp P)}
    (hd : dp ∈ w.edeps e) (hsg : dp.sig = .der d) {v : JV P} (hv : (exec g.N (upd g) .none (R.get u) w.st {}).res = .ok v) (hne : v ≠ .undef) :
    ∃ v', dp.val = .ok v' ∧ Eqv g.N v' v := by
  obtain ⟨h1, h2⟩ := settled_current h hs he hd (by rw [hsg]; trivial)
  rw [hsg] at h1 h2
  obtain ⟨_, h3⟩ := der_now g h.inv.st h.sv (hc.loc d hl).2 (value_pure hp hfd (hc.loc d hl).1) h1 ha
  rw [value_defined _ _ _ _ _ v hv hne, hv] at h3
  rw [h2]; exact same_ok h3

/-- **The child runs again when the value of the parent changes, for a prop that the component writes** (props.read.reactive). Effect `e` read the prop in
  the state `w` and saw `dp.val`. In a later settled state, in which the prop holds no assigned value and the props object has the value `v`, if `e`
  had not seen `v`, it ran in between. -/
theorem local_reader_reruns {w w' : W P} (hl : Later w w') (h' : HInv g n0 D w') (hs : Settled g w') (hc : Created g u R) {d : Nat} (hloc : R.loc = some d)
    (hp : Pure n0 D d (R.get u)) (hfd : D R.fd = true) (ha : w'.st.d.asg d = false) {e : Nat} (he : e < g.nEff) {dp : Dep (Cmp P)}
    (hd : dp ∈ w.edeps e) (hsg : dp.sig = .der d) {v : JV P} (hv : (exec g.N (upd g) .none (R.get u) w'.st {}).res = .ok v) (hne : v ≠ .undef)
    (hdiff : ∀ v', dp.val = .ok v' → ¬Eqv g.N v' v) : w.eruns e < w'.eruns e := by
  rcases hl.eff e with ⟨_, h1, _⟩ | ⟨h1, _⟩
  · obtain ⟨v', e1, e2⟩ := local_reader_current h' hs hc hloc hp hfd ha he (by rw [h1]; exact hd) hsg hv hne
    exact absurd e2 (hdiff v' e1)
  · exact h1

/-- **The same while the fallback is in use** (props.fallback.reactive, props.fallback.reapply). In a settled state in which the value of the props object is
  `undefined`, FallbackDerived is up to date, and every effect that read a written prop without an assigned value has seen its current value. So a change
  of a signal that the fallback expression read, which evaluates it again (`fallback_reruns`), reaches the effect through [[Local]]. -/
theorem local_reader_fallback {w : W P} (h : HInv g n0 D w) (hs : Settled g w) (hc : Created g u R) {d : Nat} (hl : R.loc = some d)
    (hp : Pure n0 D d (R.get u)) (hfd : D R.fd = true) (ha : w.st.d.asg d = false) (hf : R.fallback.isSome = true) {e : Nat} (he : e < g.nEff)
    {dp : Dep (Cmp P)} (hd : dp ∈ w.edeps e) (hsg : dp.sig = .der d) (hv : (exec g.N (upd g) .none (R.get u) w.st {}).res = .ok .undef) :
    XM.fresh w.st.d (.der R.fd) ∧ (dp.val = w.st.d.cur (.der R.fd) ∨ same g.N (some dp.val) (w.st.d.cur (.der R.fd)) = true) := by
  obtain ⟨h1, h2⟩ := settled_current h hs he hd (by rw [hsg]; trivial)
  rw [hsg] at h1 h2
  obtain ⟨h3, h4⟩ := der_now g h.inv.st h.sv (hc.loc d hl).2 (value_pure hp hfd (hc.loc d hl).1) h1 ha
  rw [value_undefined _ _ _ _ _ hv] at h3 h4
  simp only [hf, ite_true] at h3 h4
  have hg := prog_ok g (m := .none) (R.get u) w.st h.inv.st
  obtain ⟨a1, a2⟩ := readSig_der g (m := .none) true (exec g.N (upd g) .none (R.get u) w.st {}).run (hg.1.made _ (h.sv.made _ hfd)) rfl
  rw [a1] at h3; rw [a2] at h4
  have h5 := (read_ok g R.fd hg.2.1).2.2.1
  rw [h3] at h4 h5
  rw [h2]; exact ⟨h5, h4⟩

/-- **A spread object is consulted for a key that it does not have** (props.read.reactive): the read of a prop whose last layer is the spread
  of a state proxy reads the source of the key, also when the proxy does not have the key. -/
theorem spread_reads (N : Ora P) (up : Nat → St P → St P) {m : Mode} (ls : List (Layer P)) (cell : String → Nat) (key : String)
    (st : St P) (r : Run P) (ho : cell key ∉ r.own) :
    .src (cell key) ∈ treads N up m ((PropsObj.layers (ls ++ [.spread (lookCells cell)])).get u key) st r := by
  rw [get_spread]
  simp [lookCells, getC, Code.andThen, treads, Act.reads, recorded, ho, Option.filter]

/-- **A property that the spread object acquires later** (props.read.reactive). The last layer of the props object is `{...obj}` for a state
  proxy `obj` without the key. Effect `e` of the child read the prop. Then the parent assigns `obj[key] = v`. The next flush runs
  `e`, and a read of the prop returns `v`. -/
theorem spread_key_added {w : W P} (h : HInv g n0 D w) (hl : R.loc = none) (ls : List (Layer P)) (cell : String → Nat)
    (hP : R.props = .layers (ls ++ [.spread (lookCells cell)])) {e : Nat} (he : e < g.nEff) {k : JV P → Code P} (heff : g.eff e = (R.read u).andThen k)
    (hi : cell R.key < n0) (habs : (runE g e w).st.d.sval (cell R.key) = .prim u) {p : P} (hp : g.N.strictEq p u = false) (hpu : p ≠ u) (n : Nat) :
    let w1 := runE g e w
    let w2 := (setOp (cell R.key) (.prim p)).run g u w1
    w1.eruns e < (flush g (n + 1) w2).eruns e ∧ ∀ (m : Mode) (r : Run P), (exec g.N (upd g) m (R.read u) w2.st r).res = .ok (.prim p) := by
  intro w1 w2
  have h1 := runE_v h e
  have hns : cell R.key < w1.st.nsrc := Nat.lt_of_lt_of_le hi h1.sv.n
  have hid : (proxify (.prim p) w1.st {}).2.1 = .prim p := rfl
  have hne : jsEq g.N.toPrimOracle (proxify (.prim p) w1.st {}).2.1 (w1.st.d.sval (cell R.key)) = false := by
    rw [hid, habs]; exact hp
  constructor
  · refine child_reruns (pre := .ret .undef) (k := fun _ => k) (x := .undef) (i := cell R.key) h hl he (by simpa [Code.andThen] using heff) rfl ?_ (.prim p) hns hne n
    simp only [Ref.get, hP]
    exact spread_reads g.N (upd g) ls cell R.key _ _ (by simp [Pkg05DerivedEffects02.exec])
  · intro m r
    have h2 := ((setOp_run (g := g) (u := u) h1.inv.st hns (.prim p)).2.2.2 hne).1
    have h2 : w2.st.d.sval (cell R.key) = .prim p := h2
    have hv : (exec g.N (upd g) m (R.get u) w2.st r).res = .ok (.prim p) := by
      have h3 : (exec g.N (upd g) m (lookCells cell R.key) w2.st r).res = .ok (.prim p) := by
        unfold lookCells; rw [exec_getC]; simp [Pkg05DerivedEffects02.readSig, h2]
      simp only [Ref.get, hP]
      rw [get_spread, exec_andThen_ok h3]
      simp [Pkg05DerivedEffects02.exec, hpu]
    rw [read_defined _ _ _ _ _ _ hl hv (by simp)]; exact hv

/-! ### props.fallback.undefined, props.fallback.reapply, bindable.fallback.unbound -/

/-- **When the fallback is used** (props.fallback.undefined, props.fallback.reapply, bindable.fallback.unbound), for a prop that the component does not
  write or that is bound, in every state and for every reader. If the value in the props object is `undefined`, the read completes
  as FallbackDerived does, brought up to date (`fallback_evaluated` and `fallback_now` say what that is), or with `undefined` without
  a fallback. If it is any other value, such as `null`, `0` or `""`, the read completes with it. The bindable flag plays no part, and
  nothing before the read does: the values that the parent passed earlier are not in the statement. -/
theorem fallback_used {st : St P} {m : Mode} (r : Run P) (hl : R.loc = none) :
    let o := exec g.N (upd g) m (R.get u) st r
    (o.res = .ok .undef → R.fallback.isSome = true → o.st.made R.fd = true → m.below R.fd = true →
      (exec g.N (upd g) m (R.read u) st r).res = (readSt g R.fd o.st).d.cur (.der R.fd) ∧
      (exec g.N (upd g) m (R.read u) st r).st = readSt g R.fd o.st) ∧
    (o.res = .ok .undef → R.fallback.isSome = false → (exec g.N (upd g) m (R.read u) st r).res = .ok .undef) ∧
    (∀ v, o.res = .ok v → v ≠ .undef → (exec g.N (upd g) m (R.read u) st r).res = .ok v) := by
  intro o
  refine ⟨fun h hf hmd hb => ?_, fun h hf => ?_, fun v h hv => ?_⟩
  · rw [read_undefined _ _ _ _ _ hl h, hf]
    obtain ⟨a, b⟩ := readSig_der g true o.run hmd hb
    exact ⟨b, a⟩
  · rw [read_undefined _ _ _ _ _ hl h, hf]; exact h
  · rw [read_defined _ _ _ _ _ v hl h hv]; exact h

/-- **An absent property** (props.fallback.undefined): a props object none of whose layers has the key gives `undefined`, so the fallback is
  used, as for a property whose value is `undefined`. -/
theorem absent_undefined (N : Ora P) (up : Nat → St P → St P) (m : Mode) (st : St P) (r : Run P) (ls : List (Layer P)) (hP : R.props = .layers ls)
    (h : ∀ l ∈ ls, ∃ ds, l = .static ds ∧ lastDef ds R.key = none) : (exec N up m (R.get u) st r).res = .ok .undef := by
  simp only [Ref.get, hP, get_absent u R.key ls h]; rfl

/-- **The value of the fallback** (props.fallback.reactive, sec-fallbackvalue): when a read evaluates FallbackDerived, its function was called once, in a
  later state `s`, where it evaluates the fallback expression `c` (followed by MaybeProxy for a bindable prop); FallbackDerived then has
  the value that this call returned (or the strictly equal value that it kept), or the exception that it threw; the objects and the
  values of the sources are those that the call left. -/
theorem fallback_evaluated (hc : Created g u R) {st : St P} (hi : Inv g.N st) {c : Code P} (hf : R.fallback = some c)
    (hr : (readSt g R.fd st).d.runs R.fd ≠ st.d.runs R.fd) :
    ∃ s, Grows st s ∧ Inv g.N s ∧
      let o := exec g.N (upBelow g R.fd) (.derived R.fd) (fallbackFn R.bindable c) s {}
      let b := readSt g R.fd st
      b.d.runs R.fd = st.d.runs R.fd + 1 ∧ b.heap = o.st.heap ∧ b.d.sval = o.st.d.sval ∧ b.nsrc = o.st.nsrc ∧
        (∀ x, o.res = .error x → b.d.cur (.der R.fd) = .error x) ∧
        (∀ v, o.res = .ok v → ∃ v', b.d.cur (.der R.fd) = .ok v' ∧ Eqv g.N v' v) := by
  obtain ⟨_, _, _, _, ho⟩ := read_ok g R.fd hi
  have hq : Quiet st.nsrc st { st with rd := fset st.rd R.fd (st.rd R.fd + 1) } :=
    { Quiet.refl st.nsrc st with rd := fun i => by simp only [fset]; split <;> simp_all }
  cases ho with
  | kept h => exact absurd h.runs hr
  | evaluated s h1 h2 _ h3 h4 _ h6 =>
    have hcall : call g.N (upBelow g R.fd) R.fd (g.decl R.fd) s = exec g.N (upBelow g R.fd) (.derived R.fd) (fallbackFn R.bindable c) s {} := by
      rw [hc.fd c hf]; rfl
    rw [hcall] at h3 h4 h6
    refine ⟨s, (hq.eval (k := 0)).toGrows.trans h1.toGrows, h2, h4.runs, h6, ?_, ?_, fun x hx => ?_, fun v hv => ?_⟩
    · rw [h3]; unfold Pkg05DerivedEffects02.commit; dsimp only; split <;> rfl
    · rw [h3]; rfl
    · rw [hx] at h4; simp only [XM.DS.cur]; rw [(h4.ne (by simp [same])).1]; rfl
    · rw [hv] at h4
      cases hs : same g.N (st.d.dval R.fd) (.ok v) with
      | false => exact ⟨v, by simp only [XM.DS.cur]; rw [(h4.ne hs).1]; rfl, .inl rfl⟩
      | true =>
        have h7 : (readSt g R.fd st).d.dval R.fd = st.d.dval R.fd := (h4.eq hs).1
        unfold same at hs
        split at hs
        · rename_i w _ e1 e2; cases e2
          exact ⟨w, by simp only [XM.DS.cur]; rw [h7, e1]; rfl, .inr hs⟩
        · exact absurd hs (by simp)

/-- **The fallback value is the value of the expression now** (props.fallback.reactive): for a fallback expression that only reads signals, of a prop
  that is not bindable, FallbackDerived has after any read the completion that the expression has when it is evaluated in that
  state. -/
theorem fallback_now (hc : Created g u R) {st : St P} (hi : Inv g.N st) (hs : SV g n0 D st) {c : Code P} (hf : R.fallback = some c) (hb : R.bindable = false)
    (hp : Pure n0 D R.fd c) (hfr : XM.fresh st.d (.der R.fd)) (ha : st.d.asg R.fd = false) :
    let now := exec g.N (upd g) .none c st {}
    st.d.cur (.der R.fd) = now.res ∨ same g.N (some (st.d.cur (.der R.fd))) now.res = true :=
  (der_now g hi hs (by rw [hc.fd c hf, hb]; rfl) hp hfr ha).2

/-- The prop can be read by a reader `m` in the state `st`: its deriveds were created, and, if it has a [[Local]], the getter of the parent
  only reads signals (state variables that exist from the start, and deriveds) and computes with their values. -/
structure Readable (g : Graph P) (n0 : Nat) (D : Nat → Bool) (u : P) (R : Ref P) (m : Mode) (st : St P) : Prop where
  created : Created g u R
  fd : R.fallback.isSome = true → st.made R.fd = true ∧ m.below R.fd = true
  loc : ∀ d, R.loc = some d → m.below d = true ∧ st.made d = true ∧ D R.fd = true ∧ Pure n0 D d (R.get u)

/-- The read of the prop by a reader `m`. -/
def readBy (g : Graph P) (u : P) (R : Ref P) (m : Mode) (st : St P) : Out P := exec g.N (upd g) m (R.read u) st {}

/-- The value of the props object for the prop at the time of a read: for a prop with [[Local]], in the state after the read, which differs
  from the one before only by evaluations of deriveds. -/
def passed (g : Graph P) (u : P) (R : Ref P) (m : Mode) (st : St P) : Cmp P :=
  match R.loc with
  | none => (exec g.N (upd g) m (R.get u) st {}).res
  | some _ => (exec g.N (upd g) .none (R.get u) (readBy g u R m st).st {}).res

/-- The prop holds no locally assigned value. -/
def Unassigned (R : Ref P) (st : St P) : Prop := ∀ d, R.loc = some d → st.d.asg d = false

/-- **The value of a read** (props.read.value, props.read.current, props.fallback.undefined, props.fallback.reapply, bindable.fallback.unbound,
  bindable.bound.read), for every kind of prop. In a state of a history, for every reader, while the prop holds no assigned value:
  if the props object has a value other than `undefined`, the read returns it (or, for a written prop, the strictly equal value that
  its derived kept); if the value is `undefined`, the read completes as the up-to-date FallbackDerived, or with `undefined`
  without a fallback. -/
theorem read_result {w : W P} (h : HInv g n0 D w) {m : Mode} (hr : Readable g n0 D u R m w.st) :
    let o := readBy g u R m w.st
    Unassigned R o.st →
    (∀ v, passed g u R m w.st = .ok v → v ≠ .undef → ∃ v', o.res = .ok v' ∧ Eqv g.N v' v) ∧
    (passed g u R m w.st = .ok .undef → R.fallback.isSome = true →
      XM.fresh o.st.d (.der R.fd) ∧ (o.res = o.st.d.cur (.der R.fd) ∨ same g.N (some o.res) (o.st.d.cur (.der R.fd)) = true)) ∧
    (passed g u R m w.st = .ok .undef → R.fallback.isSome = false → o.res = .ok .undef) := by
  intro o ha
  cases hloc : R.loc with
  | none =>
    simp only [passed, hloc]
    obtain ⟨h1, h2, h3⟩ := fallback_used (g := g) (u := u) (st := w.st) (m := m) {} hloc
    refine ⟨fun v hv hne => ⟨v, h3 v hv hne, .inl rfl⟩, fun hv hf => ?_, h2⟩
    obtain ⟨a, b, _⟩ := prog_ok g (m := m) (R.get u) w.st h.inv.st
    obtain ⟨c1, c2⟩ := h1 hv hf (a.made _ (hr.fd hf).1) (hr.fd hf).2
    have c1 : o.res = _ := c1
    have c2 : o.st = _ := c2
    rw [c1, c2]
    exact ⟨(read_ok g R.fd b).2.2.1, .inl rfl⟩
  | some d =>
    simp only [passed, hloc]
    obtain ⟨a1, a2, a3, a4⟩ := hr.loc d hloc
    obtain ⟨b1, b2⟩ := local_undefined hr.created h.inv.st h.sv {} hloc a1 a2 a4 a3 (ha d hloc) |> fun k => (⟨fun x => (k x).1, fun x => (k x).2⟩ : _ ∧ _)
    exact ⟨local_defined hr.created h.inv.st h.sv {} hloc a1 a2 a4 a3 (ha d hloc), b1, b2⟩

/-- Later, the prop can still be read. -/
theorem Readable.later {m : Mode} {a b : St P} (h : Readable g n0 D u R m a) (hg : Grows a b) : Readable g n0 D u R m b :=
  ⟨h.created, fun hf => ⟨hg.made _ (h.fd hf).1, (h.fd hf).2⟩, fun d hd => by
    obtain ⟨a1, a2, a3, a4⟩ := h.loc d hd; exact ⟨a1, hg.made _ a2, a3, a4⟩⟩

/-- **The fallback applies again** (props.fallback.reapply). `w` is any state in which the read gives the value `v` that the parent passes. Any operations
  follow (the parent may write any number of times, effects may run). If the value of the props object is `undefined` then, the read
  completes as the up-to-date FallbackDerived, while the prop holds no assigned value. -/
theorem fallback_again {w : W P} (h : HInv g n0 D w) {m : Mode} (hr : Readable g n0 D u R m w.st) (hf : R.fallback.isSome = true) (hs : List (HOp P))
    {v : JV P} (hv : passed g u R m w.st = .ok v) (hne : v ≠ .undef) (ha : Unassigned R (readBy g u R m w.st).st) :
    let w' := runH g u w hs
    let o := readBy g u R m w'.st
    (∃ v', (readBy g u R m w.st).res = .ok v' ∧ Eqv g.N v' v) ∧
    (passed g u R m w'.st = .ok .undef → Unassigned R o.st →
      XM.fresh o.st.d (.der R.fd) ∧ (o.res = o.st.d.cur (.der R.fd) ∨ same g.N (some o.res) (o.st.d.cur (.der R.fd)) = true)) := by
  intro w' o
  obtain ⟨hw', hl'⟩ := runH_v u hs h
  exact ⟨(read_result h hr ha).1 v hv hne, fun hu ha' => (read_result hw' (hr.later hl'.st) ha').2.1 hu hf⟩

/-- **After a local assignment the assigned value is read** (props.fallback.reapply), although the value in the props object is still `undefined`. The
  component assigns `v` to a prop with [[Local]]; any operations of the machine follow. If the prop was not assigned again, and no dependency of
  [[Local]] changed (the signals that the getter of the parent and the fallback read), a read returns `v` (or the strictly equal value
  that the derived had), whatever the props object holds. -/
theorem assigned_kept {w : W P} (h : HInv g n0 D w) {d : Nat} (hl : R.loc = some d) (hd : w.st.made d = true) (v : JV P) (ops : List (Op P)) :
    let w1 := ((assignOp d v).run g w).1
    let o := readBy g u R .none (runOps g w1 ops).st
    o.st.cuts d = w1.st.cuts d → o.st.asn d = w1.st.asn d → Unchanged d w1.st o.st →
    ∃ v', o.res = .ok v' ∧ Eqv g.N v' v := by
  intro w1 o h1 h2 h3
  have e : (readOp d).run g (runOps g w1 ops) = ({ (runOps g w1 ops) with st := o.st }, o.res) := by
    simp only [readOp, Op.run, o, readBy, Ref.read, hl, getC]
  have := override_holds g h.inv d hd v ops
  dsimp only at this
  rw [e] at this
  exact (this h1 h2 h3).2

/-! ### props.fallback.init, props.fallback.lazy -/

/-- An operation that uses no derived but those with a number below `d`. -/
def LowA (d : Nat) : Act P → Prop
  | .get _ (.der j) => j < d
  | .assign j _ => j < d
  | .update j _ _ => j < d
  | _ => True

/-- A program that, on every path, uses no derived but those with a number below `d`: for the code of the parent, those that existed before the
  child created the derived `d`. -/
def Low (d : Nat) : Code P → Prop
  | .ret _ => True
  | .throw _ => True
  | .act a k => LowA d a ∧ ∀ x, Low d (k x)
  | .var _ k => ∀ i, Low d (k i)

theorem Low.avoids {d : Nat} : ∀ {c : Code P}, Low d c → c.Avoids d
  | .ret _, _ => trivial
  | .throw _, _ => trivial
  | .act a k, h => ⟨by
      have h1 := h.1
      cases a with
      | get t s => cases s with
        | src i => simp [Act.Avoids]
        | der j => simp only [LowA] at h1; simp only [Act.Avoids, ne_eq, Sig.der.injEq]; omega
      | assign j v => simp only [LowA] at h1; simp only [Act.Avoids]; omega
      | update j a b => simp only [LowA] at h1; simp only [Act.Avoids]; omega
      | _ => trivial, fun x => (h.2 x).avoids⟩
  | .var _ k, h => fun i => (h i).avoids

/-- The program without the deriveds from `d` on. -/
def low (g : Graph P) (d : Nat) : Graph P := { g with decl := fun j => if j < d then g.decl j else .byVal .undef }

theorem upd_low (g : Graph P) (d k : Nat) (hk : k < d) : upd g k = upd (low g d) k := by
  funext st
  rw [upd_eq, upd_eq]
  have : (fun j st' => if j < k then upd g j st' else st') = (fun j st' => if j < k then upd (low g d) j st' else st') := by
    funext j st'
    split
    · rename_i h; rw [upd_low g d j (Nat.lt_trans h hk)]
    · rfl
  rw [this]
  have h2 : (low g d).decl k = g.decl k := by simp [low, hk]
  unfold Pkg05DerivedEffects02.updStep
  rw [h2]; rfl
termination_by k

theorem exec_congr (N : Ora P) {up up' : Nat → St P → St P} {d : Nat} (h : ∀ j, j < d → up j = up' j) (m : Mode) :
    ∀ {c : Code P}, Low d c → ∀ (st : St P) (r : Run P), exec N up m c st r = exec N up' m c st r
  | .ret _, _, _, _ => rfl
  | .throw _, _, _, _ => rfl
  | .act a k, hc, st, r => by
    have h1 : step N up m a st r = step N up' m a st r := by
      have h1 := hc.1
      cases a with
      | get t s => cases s with
        | src i => rfl
        | der j => simp only [LowA] at h1; simp only [Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.readSig, h j h1]
      | assign j v => simp only [LowA] at h1; simp only [Pkg05DerivedEffects02.step, assignD, h j h1]
      | update j a b =>
        simp only [LowA] at h1
        simp only [Pkg05DerivedEffects02.step, assignD, Pkg05DerivedEffects02.readSig, h j h1]
      | _ => rfl
    simp only [Pkg05DerivedEffects02.exec, h1]
    exact exec_congr N h m (hc.2 _) _ _
  | .var v k, hc, st, r => by
    simp only [Pkg05DerivedEffects02.exec]
    exact exec_congr N h m (hc _) _ _

/-- Code of the parent does not use the FallbackDerived `d`, which was created after its deriveds. -/
theorem low_unread (g : Graph P) {d : Nat} (hg : ∀ j, j < d → (g.decl j).Avoids d) {m : Mode} {n : Nat} {c : Code P} (hc : Low d c) {st : St P} {r : Run P}
    (hp : Pre g.N m n st r) (hu : Unread d st) : Unread d (exec g.N (upd g) m c st r).st := by
  rw [exec_congr g.N (up' := upd (low g d)) (fun j hj => upd_low g d j hj) m hc]
  refine exec_unread (N := g.N) (n := n) (fun j _ => upd_ok (low g d) j) (fun j _ => upd_unread (low g d) d (fun j _ => ?_) j) c st r hp hc.avoids hu
  simp only [low]; split
  · rename_i h; exact hg j h
  · trivial

/-- `made`, and the use of the fallback, from the start of InitializeProp to the end of its [[Get]]. -/
theorem begins_unread {w : W P} (h : HInv g n0 D w) {s : St P} {rs : Run P} {b : Bool} (hb : Begins g .effect u R w.st {} b s rs)
    (hg : ∀ j, j < R.fd → (g.decl j).Avoids R.fd) (hG : Low R.fd (R.get u)) (hL : AllLooks (Low R.fd) R.props R.key)
    (hu : Unread R.fd w.st) :
    let o := exec g.N (upd g) .effect (R.get u) s rs
    Grows w.st o.st ∧ Inv g.N o.st ∧ o.st.made R.fd = true ∧ Unread R.fd o.st := by
  intro o
  have hp := Pre.start (N := g.N) .effect h.inv.st (Nat.le_refl _)
  have hn := h.sv.n
  have h1 := makeD_i (g := g) (n0 := n0) (D := D) R.fd hp
  have hu1 : Unread R.fd (makeD R.fd w.st) := hu
  have hm1 : (makeD R.fd w.st).made R.fd = true := by simp [makeD, Pkg05DerivedEffects02.declare]
  have hup : ∀ j, Mode.effect.below j = true → UpOK g.N (upd g) j := fun j _ => upd_ok g j
  have hbl : ∀ (ls : List (Layer P)) (st : St P) (r : Run P), (∀ look, .spread look ∈ ls → Low R.fd (look R.key)) →
      Pre g.N .effect w.st.nsrc st r → SV g n0 D st → Unread R.fd st → Unread R.fd (boundL g.N (upd g) .effect u R.key ls st r).2.1 := by
    intro ls
    induction ls with
    | nil => intro st r _ _ _ h; exact h
    | cons l ls ih =>
      intro st r hl hp hs h
      cases l with
      | static ds =>
        unfold boundL; split
        · exact h
        · exact h
        · exact ih st r (fun look hm => hl look (List.mem_cons_of_mem _ hm)) hp hs h
      | spread look =>
        unfold boundL
        have h2 := low_unread g hg (hl look (List.mem_cons_self ..)) hp h
        have h3 := exec_i hn hp hs (look R.key)
        dsimp only
        split
        · exact h2
        · split
          · exact ih _ _ (fun look hm => hl look (List.mem_cons_of_mem _ hm)) h3.pre (h3.step.2 hs) h2
          · exact h2
  have h2 : InitOK g n0 D .effect w.st.nsrc w.st {} s rs ∧ Unread R.fd s ∧ Grows (makeD R.fd w.st) s := by
    have key : let b := boundOf g.N (upd g) .effect u R (makeD R.fd w.st) {}
        InitOK g n0 D .effect w.st.nsrc w.st {} b.2.1 b.2.2 ∧ Unread R.fd b.2.1 ∧ Grows (makeD R.fd w.st) b.2.1 := by
      dsimp only
      unfold boundOf; split
      · have h3 := isBound_i hn u R.props R.key h1.pre (h1.step.2 h.sv)
        refine ⟨h1.trans h3, ?_, h3.grows⟩
        cases ho : R.props with
        | layers ls =>
          unfold AllLooks at hL; rw [ho] at hL
          exact hbl _ _ _ (fun look hm => hL look (List.mem_reverse.mp hm)) h1.pre (h1.step.2 h.sv) hu1
        | proxy cell =>
          show Unread R.fd (exec g.N (upd g) .effect (getC (.src (cell R.key))) (makeD R.fd w.st) {}).st
          rw [exec_getC]; exact hu1
      · exact ⟨h1, hu1, Grows.refl _⟩
    unfold Begins at hb
    rw [hb] at key; exact key
  obtain ⟨h2, h3, h4⟩ := h2
  have h5 := exec_ok hup (R.get u) s rs h2.pre
  exact ⟨h2.grows.trans h5.grows, h5.inv, h5.grows.made _ (h4.made _ hm1), low_unread g hg hG h2.pre h3⟩

/-- **The fallback expression is evaluated during initialization** (props.fallback.init, step 4 of sec-initializeprop). The instance script
  initializes the prop in the state `w`, in which nothing has used its FallbackDerived (it is new); the deriveds with a smaller number, which
  existed before, and the code of the parent do not name it. If the value in the props object is
  `undefined`, the fallback expression has been evaluated exactly once when InitializeProp completes, for any expression, whether or not the
  prop is bindable, bound or written, and before any read of the prop: the statement does not mention one. -/
theorem init_runs_fallback {w : W P} (h : HInv g n0 D w) {s : St P} {rs : Run P} {b : Bool} (written : Bool) (hb : Begins g .effect u R w.st {} b s rs)
    (hf : R.fallback.isSome = true) (hg : ∀ j, j < R.fd → (g.decl j).Avoids R.fd) (hG : Low R.fd (R.get u))
    (hL : AllLooks (Low R.fd) R.props R.key) (hu : Unread R.fd w.st)
    (hv : (exec g.N (upd g) .effect (R.get u) s rs).res = .ok .undef) :
    w.st.d.runs R.fd = 0 ∧ ((HOp.init R written).run g u w).st.d.runs R.fd = 1 := by
  have h00 : ∀ {st : St P}, Inv g.N st → Unread R.fd st → st.d.runs R.fd = 0 := fun {st} hi hu => by
    by_cases h : st.d.runs R.fd = 0
    · exact h
    · have := hi.why R.fd (by omega)
      have := hu.1; have := hu.2; omega
  obtain ⟨_, h1, h2, h3⟩ := begins_unread h hb hg hG hL hu
  exact ⟨h00 h.inv.st hu, init_evaluates written hb hf rfl h1 hv h2 (h00 h1 h3)⟩

/-- **The fallback is evaluated later only when a read needs it** (props.fallback.lazy). (1) In every state of every history, a FallbackDerived whose
  function was called was read (nothing assigns it, `runH_counts`), and only FallbackValue reads it. (2) A read of the prop for which the
  props object has a value does nothing else than the [[Get]]: it leaves the same state, with the same evaluations. (3) A read that needs
  a fallback that was never evaluated evaluates it, once. `never_needed` puts (1) and (2) together for whole histories. -/
theorem fallback_on_demand {w : W P} (h : HInv g n0 D w) {m : Mode} (r : Run P) (hl : R.loc = none) :
    (0 < w.st.d.runs R.fd → 0 < w.st.rd R.fd ∨ 0 < w.st.asn R.fd) ∧
    (∀ v, (exec g.N (upd g) m (R.get u) w.st r).res = .ok v → v ≠ .undef →
      (exec g.N (upd g) m (R.read u) w.st r).st = (exec g.N (upd g) m (R.get u) w.st r).st) ∧
    ((exec g.N (upd g) m (R.get u) w.st {}).res = .ok .undef → R.fallback.isSome = true → w.st.made R.fd = true → m.below R.fd = true →
      (exec g.N (upd g) m (R.get u) w.st {}).st.d.runs R.fd = 0 → (exec g.N (upd g) m (R.read u) w.st {}).st.d.runs R.fd = 1) := by
  refine ⟨h.inv.st.why R.fd, fun v hv hne => by rw [read_defined _ _ _ _ _ v hl hv hne], fun hv hf hmd hb h0 => ?_⟩
  obtain ⟨a, b, _⟩ := prog_ok g (m := m) (R.get u) w.st h.inv.st
  rw [((fallback_used {} hl).1 hv hf (a.made _ hmd) hb).2]
  exact read_evaluates g _ b h0

/-- The hypothesis of `never_needed` for an attribute that is a state variable of the parent, with or without `bind:`: the variable is never
  `undefined`. -/
theorem defined_src (N : Ora P) {i : Nat} (hi : i < n0) (hg : R.get u = getC (.src i)) : Defined N n0 (fun σ => σ i ≠ .undef) u R := by
  intro st hI up m r
  rw [hg, exec_getC]
  simp only [cut, hi, ite_true] at hI
  simpa [Pkg05DerivedEffects02.readSig] using hI

/-- An assignment of a value that is not `undefined` keeps the variable defined, and so does any assignment to another variable. -/
theorem keeps_src (i j : Nat) (v : JV P) (h : j = i → v ≠ .undef) : Keeps n0 (fun σ => σ i ≠ .undef) (.set j v) := by
  intro _ σ v' hv' hσ
  simp only [fset]; split
  · rename_i he
    rcases hv' with hv' | ⟨a, b, _, hv'⟩
    · rw [hv']; exact h he.symm
    · rw [hv']; simp
  · exact hσ

/-! ### props.fallback.reactive, props.fallback.memo -/

/-- **While the fallback is in use, a change of a signal that it read updates the prop** (props.fallback.reactive). Effect `e` read the prop while its value was
  `undefined`, so FallbackDerived is one of its dependencies (`fallback_recorded`). In every later settled state (a flush leaves one), the
  value that the effect saw is the value that FallbackDerived has then; and if this value is not the one that `e` saw in `w`, `e` ran in
  between. -/
theorem fallback_update {w w' : W P} (hl : Later w w') (h' : HInv g n0 D w') (hs : Settled g w') {e : Nat} (he : e < g.nEff) :
    (∀ dp ∈ w'.edeps e, dp.sig = .der R.fd → XM.fresh w'.st.d (.der R.fd) ∧ dp.val = w'.st.d.cur (.der R.fd)) ∧
    (∀ dp ∈ w.edeps e, dp.sig = .der R.fd → dp.val ≠ w'.st.d.cur (.der R.fd) → w.eruns e < w'.eruns e) := by
  refine ⟨fun dp hd hsg => ?_, fun dp hd hsg hne => ?_⟩
  · have := settled_current h' hs he hd (by rw [hsg]; trivial)
    rwa [hsg] at this
  · exact stale_reader_runs hl h' hs he hd (by rw [hsg]; trivial) (by rw [hsg]; exact hne)

/-- **A changed signal evaluates the fallback expression again** (props.fallback.reactive): FallbackDerived was up to date in `w`; if a signal that its last
  evaluation read has another version after a later read, its function was called again. -/
theorem fallback_reruns {w w' : W P} (hl : Later w w') (hw' : WInv g.N w') (hf : XM.fresh w.st.d (.der R.fd))
    (hch : ∃ e ∈ w.st.d.deps R.fd, (readSt g R.fd w'.st).d.curVer e.sig ≠ w.st.d.curVer e.sig) :
    w.st.d.runs R.fd < (readSt g R.fd w'.st).d.runs R.fd := by
  obtain ⟨hE, _, hf2, _, _⟩ := read_ok g R.fd hw'.st
  exact (changed_reruns (hl.st.trans hE.toGrows) hf hf2 hch).1

/-- **An unchanged fallback is not evaluated again** (props.fallback.memo). The prop was read while its value was `undefined`, which left the state `a`. Any
  operations follow: the parent may pass other values and `undefined` again, any number of times, and the prop may be read. Then the prop
  is read while its value is `undefined`. If no signal that the fallback expression read has changed, the expression was not evaluated
  in between, and the second read completes as the first one: with the same value (the same object, if it is one). The hypotheses on `asn` and
  `cuts` hold when no code assigns FallbackDerived, which has no name, and none of its abort signals was aborted (`runH_counts`). -/
theorem fallback_memo {w : W P} (h : HInv g n0 D w) (hl : R.loc = none) (hf : R.fallback.isSome = true) (hmd : w.st.made R.fd = true)
    (hs : List (HOp P)) :
    let o1 := readBy g u R .none w.st
    let w1 : W P := { w with st := o1.st }
    let w2 := runH g u w1 hs
    let o2 := readBy g u R .none w2.st
    passed g u R .none w.st = .ok .undef → passed g u R .none w2.st = .ok .undef →
    o2.st.cuts R.fd = o1.st.cuts R.fd → o2.st.asn R.fd = o1.st.asn R.fd → Unchanged R.fd o1.st o2.st →
    o2.st.d.runs R.fd = o1.st.d.runs R.fd ∧ o2.res = o1.res := by
  intro o1 w1 w2 o2 hv1 hv2 hcu has hun
  simp only [passed, hl] at hv1 hv2
  obtain ⟨a1, b1, _⟩ := prog_ok g (m := .none) (R.get u) w.st h.inv.st
  obtain ⟨c1, d1⟩ := (fallback_used (g := g) (u := u) (st := w.st) (m := .none) {} hl).1 hv1 hf (a1.made _ hmd) rfl
  have c1 : o1.res = _ := c1
  have d1 : o1.st = _ := d1
  have hw1 : HInv g n0 D w1 := op_v (g := g) h (.handler (R.read u))
  have hl1 : Later w w1 := (op_ok g (.handler (R.read u)) h.inv).2
  obtain ⟨hw2, hl2⟩ := runH_v u hs hw1
  obtain ⟨a2, b2, _⟩ := prog_ok g (m := .none) (R.get u) w2.st hw2.inv.st
  obtain ⟨c2, d2⟩ := (fallback_used (g := g) (u := u) (st := w2.st) (m := .none) {} hl).1 hv2 hf
    (a2.made _ (hl2.st.made _ (hl1.st.made _ hmd))) rfl
  have c2 : o2.res = _ := c2
  have d2 : o2.st = _ := d2
  have hg2 : Grows w2.st o2.st := (prog_ok g (m := .none) (R.read u) w2.st hw2.inv.st).1
  have hfr : XM.fresh o1.st.d (.der R.fd) := by rw [d1]; exact (read_ok g R.fd b1).2.2.1
  have hk := no_eval (hl2.st.trans hg2) hfr hcu hun
  refine ⟨hk.runs, ?_⟩
  rw [c1, c2, ← d1, ← d2]
  simp only [XM.DS.cur]
  rw [show o2.st.d.dval R.fd = o1.st.d.dval R.fd from (hk.val (hk.ver has)).1]

/-- **The same for every kind of prop** (props.fallback.memo), one that the component writes included: from a state `a` in which FallbackDerived is up to
  date to a later state `b`, whatever happened in between, the expression was not evaluated and the fallback value is the same, if no signal that
  the expression read has changed. -/
theorem fallback_kept {a b : St P} (hg : Grows a b) (hf : XM.fresh a.d (.der R.fd)) (hcu : b.cuts R.fd = a.cuts R.fd) (has : b.asn R.fd = a.asn R.fd)
    (hun : Unchanged R.fd a b) : b.d.runs R.fd = a.d.runs R.fd ∧ b.d.cur (.der R.fd) = a.d.cur (.der R.fd) := by
  have hk := no_eval hg hf hcu hun
  refine ⟨hk.runs, ?_⟩
  simp only [XM.DS.cur]
  rw [show b.d.dval R.fd = a.d.dval R.fd from (hk.val (hk.ver has)).1]

/-! ### props.fallback.not-proxied, bindable.fallback.proxy -/

/-- **The fallback object of a prop that is not bindable is not converted** (props.fallback.not-proxied). A read evaluates FallbackDerived; if the
  fallback expression returned the object `a`, the value is `a` itself, and it is the plain object that the expression left. -/
theorem fallback_plain (hc : Created g u R) {st : St P} (hi : Inv g.N st) {c : Code P} (hf : R.fallback = some c) (hb : R.bindable = false)
    (hr : (readSt g R.fd st).d.runs R.fd ≠ st.d.runs R.fd) :
    ∃ s, Grows st s ∧ let o := exec g.N (upBelow g R.fd) (.derived R.fd) c s {}
      ∀ a ps, o.res = .ok (.obj a) → o.st.heap[a]? = some (.plain ps) →
        (readSt g R.fd st).d.cur (.der R.fd) = .ok (.obj a) ∧ (readSt g R.fd st).heap[a]? = some (.plain ps) := by
  obtain ⟨s, h1, _, _, h2, _, _, _, h3⟩ := fallback_evaluated hc hi hf hr
  simp only [fallbackFn, hb, Bool.false_eq_true, ite_false] at h2 h3
  refine ⟨s, h1, fun a ps ho hp => ?_⟩
  obtain ⟨v', e1, e2⟩ := h3 _ ho
  refine ⟨?_, by rw [h2]; exact hp⟩
  rcases e2 with e2 | e2
  · rw [e1, e2]
  · cases v' <;> simp [jsEq] at e2
    rw [e1, e2]

/-- **Mutating a plain fallback object updates nothing** (props.fallback.not-proxied): the prop has the plain object `a` in a settled state; code writes a
  property of `a`; a flush follows. No effect runs, and only the object changed; every derived that was up to date still is. -/
theorem plain_mutation {w : W P} (hs : Settled g w) {a : Nat} {ps : List (String × JV P)} (_hv : w.st.d.cur (.der R.fd) = .ok (.obj a))
    (hp : w.st.heap[a]? = some (.plain ps)) (key : String) (v : JV P) (n : Nat) :
    let w1 := runOps g w [.handler (.act (.setProp (.obj a) key v) Code.done), .flush n]
    w1.eruns = w.eruns ∧ w1.st.d = w.st.d ∧ w1.st.heap[a]? = some (.plain (putProp ps key v)) := by
  intro w1
  have h1 := (plain_not_reactive g hs a ps key v hp n).1
  have h1 : w1 = _ := h1
  rw [h1]
  have := (List.getElem?_eq_some_iff.mp hp).1
  exact ⟨rfl, rfl, by simp [List.getElem?_set, this]⟩

/-- **The fallback object of a bindable prop is converted to a state proxy** (bindable.fallback.proxy). A read evaluates FallbackDerived; if the fallback
  expression returned the plain object `a` with the properties `ps`, the value is a new state proxy (not `a`) with the same keys, and each
  key has a source that holds the value of the property. Any other value (a primitive, a state proxy) is unchanged. -/
theorem fallback_proxied (hc : Created g u R) {st : St P} (hi : Inv g.N st) {c : Code P} (hf : R.fallback = some c) (hb : R.bindable = true)
    (hr : (readSt g R.fd st).d.runs R.fd ≠ st.d.runs R.fd) :
    ∃ s, Grows st s ∧ let o := exec g.N (upBelow g R.fd) (.derived R.fd) c s {}
      let b := readSt g R.fd st
      (∀ a ps, o.res = .ok (.obj a) → o.st.heap[a]? = some (.plain ps) →
        ∃ a' ver, b.d.cur (.der R.fd) = .ok (.obj a') ∧ a' ≠ a ∧ b.heap[a']? = some (.proxy ver (ps.map (·.1))) ∧
          ∀ j (hj : j < ps.length), b.d.sval (ver + 1 + j) = (ps[j]).2) ∧
      (∀ v, o.res = .ok v → (∀ a ps, v = .obj a → o.st.heap[a]? ≠ some (.plain ps)) → ∃ v', b.d.cur (.der R.fd) = .ok v' ∧ Eqv g.N v' v) := by
  obtain ⟨s, h1, _, _, h2, h2', _, _, h3⟩ := fallback_evaluated hc hi hf hr
  simp only [fallbackFn, hb, ite_true] at h2 h2' h3
  refine ⟨s, h1, fun a ps ho hp => ?_, fun v ho hp => ?_⟩
  · rw [exec_andThen_ok ho] at h2 h2' h3
    simp only [maybeProxy, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, exec_done, proxify, hp] at h2 h2' h3
    obtain ⟨v', e1, e2⟩ := h3 _ rfl
    have hlt := (List.getElem?_eq_some_iff.mp hp).1
    refine ⟨(exec g.N (upBelow g R.fd) (.derived R.fd) c s {}).st.heap.length, (exec g.N (upBelow g R.fd) (.derived R.fd) c s {}).st.nsrc, ?_, ?_,
      by rw [h2]; simp, fun j hj => ?_⟩
    · rcases e2 with e2 | e2
      · rw [e1, e2]
      · cases v' <;> simp [jsEq] at e2
        rw [e1, e2]
    · omega
    · rw [h2']
      have h4 : ∀ n : Nat, n + 1 + j - n = j + 1 := by omega
      have h5 : ∀ n : Nat, n ≤ n + 1 + j := by omega
      simp only [allocVals, h4, h5, ite_true]
      simp [hj]
  · rw [exec_andThen_ok ho] at h3
    simp only [maybeProxy, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, exec_done, proxify_id hp] at h3
    exact h3 v rfl

mutual
/-- A nested object literal: a value, or an object with the properties `fs`. -/
inductive Lit (P : Type) where
  | val (v : JV P)
  | obj (fs : Fields P)
/-- The properties of a nested object literal, in order. -/
inductive Fields (P : Type) where
  | nil
  | cons (key : String) (l : Lit P) (fs : Fields P)
end

/-- The keys of the properties. -/
def Fields.keys : Fields P → List String
  | .nil => []
  | .cons key _ fs => key :: fs.keys

/-- An operation that completes normally, followed by the use of its value. -/
def actV (a : Act P) (k : JV P → Code P) : Code P := .act a (fun x => match x with | .ok v => k v | .error e => .throw e)

mutual
/-- The evaluation of a nested object literal: it creates one plain object for each object of the literal. -/
def Lit.build : Lit P → (JV P → Code P) → Code P
  | .val v, k => k v
  | .obj fs, k => fs.build [] (fun ps => actV (.obj ps) k)
/-- The evaluation of the properties, after the ones in `acc`. -/
def Fields.build : Fields P → List (String × JV P) → (List (String × JV P) → Code P) → Code P
  | .nil, acc, k => k acc
  | .cons key l fs, acc, k => l.build (fun v => fs.build (acc ++ [(key, v)]) k)
end

mutual
/-- CreateStateProxy of the value `v` that a nested object literal gave. A read of a property of a state proxy converts the value
  of the property too (sec-stateproxyget); the operation `.state` of the machine converts one object, so this program reads the
  properties of each plain object, converts their values, and then converts an object with the converted values. -/
def Lit.convert : Lit P → JV P → (JV P → Code P) → Code P
  | .val _, v, k => k v
  | .obj fs, v, k => fs.convert v [] (fun ps => actV (.obj ps) (fun o => actV (.state o) k))
/-- The conversion of the values of the properties of the plain object `o`, after the ones in `acc`. -/
def Fields.convert : Fields P → JV P → List (String × JV P) → (List (String × JV P) → Code P) → Code P
  | .nil, _, acc, k => k acc
  | .cons key l fs, o, acc, k => actV (.prop o key) (fun x => l.convert x (fun y => fs.convert o (acc ++ [(key, y)]) k))
end

mutual
/-- The value `v` is an ordinary form of the literal: every object of it, at any depth, is a plain object with the properties of the
  literal. -/
def Lit.Ordinary (st : St P) : Lit P → JV P → Prop
  | .val w, v => v = w
  | .obj fs, v => ∃ a ps, v = .obj a ∧ st.heap[a]? = some (.plain ps) ∧ fs.Ordinary st ps
def Fields.Ordinary (st : St P) : Fields P → List (String × JV P) → Prop
  | .nil, ps => ps = []
  | .cons key l fs, ps => ∃ v rest, ps = (key, v) :: rest ∧ l.Ordinary st v ∧ fs.Ordinary st rest
end

mutual
/-- The value `v` is a deeply reactive form of the literal: every object of it, at any depth, is a state proxy, whose source for each key
  holds the deeply reactive form of the value of the property. -/
def Lit.Deep (st : St P) : Lit P → JV P → Prop
  | .val w, v => v = w
  | .obj fs, v => ∃ a ver keys, v = .obj a ∧ st.heap[a]? = some (.proxy ver keys) ∧ ver + keys.length < st.nsrc ∧ fs.Deep st ver keys
def Fields.Deep (st : St P) (ver : Nat) (keys : List String) : Fields P → Prop
  | .nil => True
  | .cons key l fs => (∃ i, propSrc ver keys key = some i ∧ i < st.nsrc ∧ l.Deep st (st.d.sval i)) ∧ fs.Deep st ver keys
end

mutual
/-- The keys of every object of the literal are distinct. -/
def Lit.Distinct : Lit P → Prop
  | .val _ => True
  | .obj fs => fs.keys.Nodup ∧ fs.Distinct
def Fields.Distinct : Fields P → Prop
  | .nil => True
  | .cons _ l fs => l.Distinct ∧ fs.Distinct
end

/-- The objects and the sources of `a` are those of `b`, which may have more. -/
structure Ext (a b : St P) : Prop where
  heap : ∀ (i : Nat) (x : Obj P), a.heap[i]? = some x → b.heap[i]? = some x
  sval : ∀ i, i < a.nsrc → b.d.sval i = a.d.sval i
  nsrc : a.nsrc ≤ b.nsrc

theorem Ext.refl (a : St P) : Ext a a := ⟨fun _ _ h => h, fun _ _ => rfl, Nat.le_refl _⟩

theorem Ext.trans {a b c : St P} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨fun i x h => h2.heap i x (h1.heap i x h), fun i h => (h2.sval i (Nat.lt_of_lt_of_le h h1.nsrc)).trans (h1.sval i h), Nat.le_trans h1.nsrc h2.nsrc⟩

mutual
theorem Lit.Deep.ext {a b : St P} (h : Ext a b) : ∀ (l : Lit P) (v : JV P), l.Deep a v → l.Deep b v
  | .val _, _, hd => hd
  | .obj fs, v, hd => by
    simp only [Lit.Deep] at hd ⊢
    obtain ⟨x, ver, keys, h1, h2, h3, h4⟩ := hd
    exact ⟨x, ver, keys, h1, h.heap _ _ h2, Nat.lt_of_lt_of_le h3 h.nsrc, Fields.Deep.ext h ver keys fs h4⟩
theorem Fields.Deep.ext {a b : St P} (h : Ext a b) (ver : Nat) (keys : List String) : ∀ (fs : Fields P), fs.Deep a ver keys → fs.Deep b ver keys
  | .nil, _ => by simp only [Fields.Deep]
  | .cons key l fs, hd => by
    simp only [Fields.Deep] at hd ⊢
    obtain ⟨⟨i, h1, h2, h3⟩, h4⟩ := hd
    exact ⟨⟨i, h1, Nat.lt_of_lt_of_le h2 h.nsrc, by rw [h.sval i h2]; exact Lit.Deep.ext h l _ h3⟩, Fields.Deep.ext h ver keys fs h4⟩
end

/-- The properties `ps` that the evaluation of `fs` gave. -/
def Built (st : St P) : Fields P → List (String × JV P) → Prop
  | .nil, ps => ps = []
  | .cons key l fs, ps => ∃ v rest, ps = (key, v) :: rest ∧ l.Deep st v ∧ Built st fs rest

theorem Built.ext {a b : St P} (h : Ext a b) : ∀ (fs : Fields P) (ps : List (String × JV P)), Built a fs ps → Built b fs ps
  | .nil, _, hb => hb
  | .cons key l fs, ps, hb => by
    obtain ⟨v, rest, h1, h2, h3⟩ := hb
    exact ⟨v, rest, h1, Lit.Deep.ext h l v h2, Built.ext h fs rest h3⟩

theorem Built.keys {st : St P} : ∀ (fs : Fields P) (ps : List (String × JV P)), Built st fs ps → ps.map (·.1) = fs.keys
  | .nil, _, hb => by simp only [Built] at hb; subst hb; rfl
  | .cons key l fs, ps, hb => by
    obtain ⟨v, rest, h1, _, h3⟩ := hb
    subst h1; simp [Fields.keys, Built.keys fs rest h3]

theorem idxOf_append {key : String} {l t : List String} (h : key ∉ l) : (l ++ key :: t).idxOf? key = some l.length := by
  induction l with
  | nil => simp [List.idxOf?, List.findIdx?_cons]
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    simp only [List.idxOf?, List.cons_append, List.findIdx?_cons] at this ⊢
    have hx : (x == key) = false := by simpa using Ne.symm h.1
    simp [hx, this]

/-- The state proxy on the properties `pre ++ ps`: the source of each key of `ps` holds its value. -/
theorem fields_deep {st : St P} (ver : Nat) : ∀ (fs : Fields P) (pre ps : List (String × JV P)), Built st fs ps →
    ((pre ++ ps).map (·.1)).Nodup → (∀ j (hj : j < (pre ++ ps).length), ver + 1 + j < st.nsrc ∧ st.d.sval (ver + 1 + j) = ((pre ++ ps)[j]).2) →
    fs.Deep st ver ((pre ++ ps).map (·.1))
  | .nil, _, _, _, _, _ => by simp only [Fields.Deep]
  | .cons key l fs, pre, ps, hb, hn, hv => by
    obtain ⟨v, rest, h1, h2, h3⟩ := hb
    subst h1
    simp only [Fields.Deep]
    constructor
    · refine ⟨ver + 1 + pre.length, ?_, ?_⟩
      · have : key ∉ pre.map (·.1) := by
          rw [List.map_append, List.nodup_append] at hn
          intro hm; exact hn.2.2 key hm key (by simp) rfl
        simp only [propSrc, List.map_append, List.map_cons]
        rw [idxOf_append this]; simp
      · obtain ⟨h4, h5⟩ := hv pre.length (by simp)
        exact ⟨h4, by rw [h5]; simpa using h2⟩
    · have e : pre ++ (key, v) :: rest = (pre ++ [(key, v)]) ++ rest := by simp
      rw [e] at hn ⊢
      exact fields_deep ver fs (pre ++ [(key, v)]) rest h3 hn (fun j hj => by
        have h6 := hv j (by rw [e]; exact hj)
        refine ⟨h6.1, h6.2.trans ?_⟩
        simp only [e])

/-- The state after a plain object with the properties `ps` and a state proxy on it were allocated. -/
def allocProxy (st : St P) (ps : List (String × JV P)) : St P :=
  { st with
    d := { st.d with sval := allocVals st.d.sval st.nsrc (.undef :: ps.map (·.2)) }
    heap := st.heap ++ [.plain ps] ++ [.proxy st.nsrc (ps.map (·.1))]
    nsrc := st.nsrc + 1 + ps.length }

theorem allocProxy_ext (st : St P) (ps : List (String × JV P)) : Ext st (allocProxy st ps) := by
  refine ⟨fun i x h => ?_, fun i h => ?_, by show st.nsrc ≤ st.nsrc + 1 + _; omega⟩
  · have := (List.getElem?_eq_some_iff.mp h).1
    simp only [allocProxy]
    rw [List.append_assoc, List.getElem?_append_left this]; exact h
  · have : ¬ st.nsrc ≤ i := by omega
    simp [allocProxy, allocVals, this]

/-- The new state proxy is a deeply reactive form of the literal. -/
theorem Built.proxy {st : St P} {fs : Fields P} {ps : List (String × JV P)} (h : Built st fs ps) (hn : fs.keys.Nodup) :
    (Lit.obj fs).Deep (allocProxy st ps) (.obj (st.heap ++ [Obj.plain ps]).length) := by
  have hk := h.keys
  simp only [Lit.Deep]
  refine ⟨_, st.nsrc, ps.map (·.1), rfl, by simp [allocProxy], by simp only [List.length_map, allocProxy]; omega, ?_⟩
  exact fields_deep (st := allocProxy st ps) st.nsrc fs [] ps
    (h.ext (allocProxy_ext st ps)) (by simpa [hk] using hn) (fun j hj => by
      simp only [List.nil_append] at hj
      refine ⟨by show _ < st.nsrc + 1 + ps.length; omega, ?_⟩
      have h4 : st.nsrc + 1 + j - st.nsrc = j + 1 := by omega
      have h5 : st.nsrc ≤ st.nsrc + 1 + j := by omega
      simp only [allocProxy, allocVals, h4, h5, ite_true, List.nil_append]
      simp [hj])

mutual
theorem Lit.Ordinary.ext {a b : St P} (h : Ext a b) : ∀ (l : Lit P) (v : JV P), l.Ordinary a v → l.Ordinary b v
  | .val _, _, hd => by simp only [Lit.Ordinary] at hd ⊢; exact hd
  | .obj fs, v, hd => by
    simp only [Lit.Ordinary] at hd ⊢
    obtain ⟨x, ps, h1, h2, h3⟩ := hd
    exact ⟨x, ps, h1, h.heap _ _ h2, Fields.Ordinary.ext h fs ps h3⟩
theorem Fields.Ordinary.ext {a b : St P} (h : Ext a b) : ∀ (fs : Fields P) (ps : List (String × JV P)), fs.Ordinary a ps → fs.Ordinary b ps
  | .nil, _, hd => by simp only [Fields.Ordinary] at hd ⊢; exact hd
  | .cons key l fs, ps, hd => by
    simp only [Fields.Ordinary] at hd ⊢
    obtain ⟨v, rest, h1, h2, h3⟩ := hd
    exact ⟨v, rest, h1, Lit.Ordinary.ext h l v h2, Fields.Ordinary.ext h fs rest h3⟩
end

theorem Fields.Ordinary.keys {st : St P} : ∀ (fs : Fields P) (ps : List (String × JV P)), fs.Ordinary st ps → ps.map (·.1) = fs.keys
  | .nil, _, hb => by simp only [Fields.Ordinary] at hb; subst hb; rfl
  | .cons key l fs, ps, hb => by
    simp only [Fields.Ordinary] at hb
    obtain ⟨v, rest, h1, _, h3⟩ := hb
    subst h1; simp [Fields.keys, Fields.Ordinary.keys fs rest h3]

theorem lookup_mem : ∀ (ps : List (String × JV P)), (ps.map (·.1)).Nodup → ∀ p ∈ ps, ps.lookup p.1 = some p.2
  | [], _, _, h => absurd h List.not_mem_nil
  | (key, v) :: ps, hn, p, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h
    · subst h; simp [List.lookup]
    · have hne : (p.1 == key) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun e => hn.1 (by show key ∈ _; rw [← e]; exact List.mem_map_of_mem h)
      simp only [List.lookup, hne]
      exact lookup_mem ps hn.2 p h

/-- An object that is allocated keeps the others. -/
theorem push_ext (st : St P) (x : Obj P) : Ext st { st with heap := st.heap ++ [x] } :=
  ⟨fun i y h => by
    have := (List.getElem?_eq_some_iff.mp h).1
    show (st.heap ++ [x])[i]? = _
    rw [List.getElem?_append_left this]; exact h, fun _ _ => rfl, Nat.le_refl _⟩

mutual
/-- The evaluation of a literal gives an ordinary form of it, and reads no signal. -/
theorem Lit.build_ok (N : Ora P) (up : Nat → St P → St P) (m : Mode) : ∀ (l : Lit P) (k : JV P → Code P) (st : St P) (r : Run P),
    ∃ v st', exec N up m (l.build k) st r = exec N up m (k v) st' r ∧ l.Ordinary st' v ∧ Ext st st'
  | .val v, k, st, r => ⟨v, st, by simp only [Lit.build], by simp only [Lit.Ordinary], Ext.refl st⟩
  | .obj fs, k, st, r => by
    obtain ⟨ps, st1, h1, h2, h3⟩ := Fields.build_ok N up m fs [] (fun ps => actV (.obj ps) k) st r
    simp only [Lit.build]
    rw [h1]
    simp only [List.nil_append, actV, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step]
    refine ⟨_, _, rfl, ?_, h3.trans (push_ext st1 (.plain ps))⟩
    simp only [Lit.Ordinary]
    exact ⟨_, ps, rfl, by simp, Fields.Ordinary.ext (push_ext st1 (.plain ps)) fs ps h2⟩
theorem Fields.build_ok (N : Ora P) (up : Nat → St P → St P) (m : Mode) : ∀ (fs : Fields P) (acc : List (String × JV P))
    (k : List (String × JV P) → Code P) (st : St P) (r : Run P),
    ∃ ps st', exec N up m (fs.build acc k) st r = exec N up m (k (acc ++ ps)) st' r ∧ fs.Ordinary st' ps ∧ Ext st st'
  | .nil, acc, k, st, r => ⟨[], st, by simp only [Fields.build, List.append_nil], by simp only [Fields.Ordinary], Ext.refl st⟩
  | .cons key l fs, acc, k, st, r => by
    simp only [Fields.build]
    obtain ⟨v, st1, h1, h2, h3⟩ := Lit.build_ok N up m l (fun v => fs.build (acc ++ [(key, v)]) k) st r
    obtain ⟨ps, st2, g1, g2, g3⟩ := Fields.build_ok N up m fs (acc ++ [(key, v)]) k st1 r
    refine ⟨(key, v) :: ps, st2, by rw [h1, g1]; simp, ?_, h3.trans g3⟩
    simp only [Fields.Ordinary]
    exact ⟨v, ps, rfl, Lit.Ordinary.ext g3 l v h2, g2⟩
end

mutual
/-- The conversion of an ordinary form of a literal gives a deeply reactive form, and reads no signal. -/
theorem Lit.convert_ok (N : Ora P) (up : Nat → St P → St P) (m : Mode) : ∀ (l : Lit P), l.Distinct → ∀ (v : JV P) (k : JV P → Code P)
    (st : St P) (r : Run P), l.Ordinary st v →
    ∃ v' st' r', exec N up m (l.convert v k) st r = exec N up m (k v') st' r' ∧ l.Deep st' v' ∧ Ext st st' ∧ r'.acc = r.acc
  | .val w, _, v, k, st, r, ho => by
    simp only [Lit.Ordinary] at ho
    exact ⟨v, st, r, by simp only [Lit.convert], by simp only [Lit.Deep]; exact ho, Ext.refl st, rfl⟩
  | .obj fs, hd, v, k, st, r, ho => by
    simp only [Lit.Distinct] at hd
    simp only [Lit.Ordinary] at ho
    obtain ⟨a, ps0, rfl, ho1, ho2⟩ := ho
    obtain ⟨ps, st1, r1, h1, h2, h3, h4⟩ := Fields.convert_ok N up m fs hd.2 a ps0 ps0 [] (fun ps => actV (.obj ps) (fun o => actV (.state o) k)) st r
      ho1 (lookup_mem ps0 (by rw [ho2.keys]; exact hd.1)) ho2
    simp only [Lit.convert]
    rw [h1]
    simp only [List.nil_append, actV, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, proxify, List.getElem?_append_right (Nat.le_refl st1.heap.length),
      Nat.sub_self, List.getElem?_cons_zero]
    exact ⟨_, allocProxy st1 ps, _, rfl, h2.proxy hd.1, h3.trans (allocProxy_ext st1 ps), h4⟩
theorem Fields.convert_ok (N : Ora P) (up : Nat → St P → St P) (m : Mode) : ∀ (fs : Fields P), fs.Distinct → ∀ (a : Nat) (ps0 rest acc : List (String × JV P))
    (k : List (String × JV P) → Code P) (st : St P) (r : Run P), st.heap[a]? = some (.plain ps0) → (∀ p ∈ rest, ps0.lookup p.1 = some p.2) →
    fs.Ordinary st rest →
    ∃ ps st' r', exec N up m (fs.convert (.obj a) acc k) st r = exec N up m (k (acc ++ ps)) st' r' ∧ Built st' fs ps ∧ Ext st st' ∧ r'.acc = r.acc
  | .nil, _, a, ps0, rest, acc, k, st, r, _, _, _ =>
    ⟨[], st, r, by simp only [Fields.convert, List.append_nil], by simp only [Built], Ext.refl st, rfl⟩
  | .cons key l fs, hd, a, ps0, rest, acc, k, st, r, hp, hl, ho => by
    simp only [Fields.Distinct] at hd
    simp only [Fields.Ordinary] at ho
    obtain ⟨v, rest', rfl, ho1, ho2⟩ := ho
    have hv : ps0.lookup key = some v := hl (key, v) (List.mem_cons_self ..)
    simp only [Fields.convert, actV, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, hp, hv, Option.getD_some]
    obtain ⟨v', st1, r1, h1, h2, h3, h4⟩ := Lit.convert_ok N up m l hd.1 v (fun y => fs.convert (.obj a) (acc ++ [(key, y)]) k) st r ho1
    obtain ⟨ps, st2, r2, g1, g2, g3, g4⟩ := Fields.convert_ok N up m fs hd.2 a ps0 rest' (acc ++ [(key, v')]) k st1 r1 (h3.heap _ _ hp)
      (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (Fields.Ordinary.ext h3 fs rest' ho2)
    exact ⟨(key, v') :: ps, st2, r2, by rw [h1, g1]; simp, ⟨v', ps, rfl, Lit.Deep.ext g3 l v' h2, g2⟩, h3.trans g3, g4.trans h4⟩
end

/-- The object literal with the properties `fs`: the fallback expression, the same for every kind of prop. -/
def object (fs : Fields P) : Code P := fs.build [] (fun ps => actV (.obj ps) .ret)

/-- The part of CreateStateProxy that converts the values of the properties of the object that the literal gave. -/
def convertInner (fs : Fields P) (v : JV P) : Code P := fs.convert v [] (fun ps => actV (.obj ps) .ret)

/-- The object literal as the fallback of a prop. For a bindable prop, CreateStateProxy converts the values of its properties, and then, by
  `fallbackFn`, the object itself. For another prop nothing is converted. -/
def literal (bindable : Bool) (fs : Fields P) : Code P := if bindable then (object fs).andThen (convertInner fs) else object fs

theorem object_ok (N : Ora P) (up : Nat → St P → St P) (m : Mode) (fs : Fields P) (st : St P) (r : Run P) :
    ∃ v st', exec N up m (object fs) st r = ⟨st', .ok v, r⟩ ∧ (Lit.obj fs).Ordinary st' v ∧ Ext st st' := by
  obtain ⟨v, st', h1, h2, h3⟩ := Lit.build_ok N up m (.obj fs) .ret st r
  simp only [Lit.build] at h1
  exact ⟨v, st', h1, h2, h3⟩

/-- **A nested fallback object of a prop that is not bindable is not converted at any depth** (props.fallback.not-proxied): the function of
  FallbackDerived gives a value in which every object is a plain object, so `plain_mutation` applies to each of them. -/
theorem plain_literal (N : Ora P) (up : Nat → St P → St P) (m : Mode) (fs : Fields P) (st : St P) (r : Run P) :
    let o := exec N up m (fallbackFn false (literal false fs)) st r
    ∃ v, o.res = .ok v ∧ (Lit.obj fs).Ordinary o.st v := by
  intro o
  obtain ⟨v, st', h1, h2, _⟩ := object_ok N up m fs st r
  have h3 : o = _ := h1
  rw [h3]; exact ⟨v, rfl, h2⟩

/-- **A nested fallback object of a bindable prop is deeply reactive** (bindable.fallback.proxy). The expression `object fs` gives plain objects only
  (`object_ok`, `plain_literal`); after MaybeProxy, the function of FallbackDerived gives a value in which every object, at any depth, is a state proxy
  whose sources hold the properties, so `proxy_mutation` applies to each of them; and it reads no signal, so nothing makes FallbackDerived evaluate the
  literal again. -/
theorem deep_literal (N : Ora P) (up : Nat → St P → St P) (m : Mode) (fs : Fields P) (hl : (Lit.obj fs).Distinct) (st : St P) (r : Run P) :
    let o := exec N up m (fallbackFn true (literal true fs)) st r
    ∃ v, o.res = .ok v ∧ (Lit.obj fs).Deep o.st v ∧ o.run.acc = r.acc := by
  intro o
  have hl' := hl
  simp only [Lit.Distinct] at hl'
  obtain ⟨v, st0, e0, h0, _⟩ := object_ok N up m fs st r
  simp only [Lit.Ordinary] at h0
  obtain ⟨a, ps0, rfl, ho1, ho2⟩ := h0
  obtain ⟨ps, st1, r1, h1, h2, h3, h4⟩ := Fields.convert_ok N up m fs hl'.2 a ps0 ps0 [] (fun ps => actV (.obj ps) .ret) st0 r
    ho1 (lookup_mem ps0 (by rw [ho2.keys]; exact hl'.1)) ho2
  have h5 : exec N up m (literal true fs) st r = ⟨{ st1 with heap := st1.heap ++ [.plain ps] }, .ok (.obj st1.heap.length), r1⟩ := by
    simp only [literal, ite_true]
    rw [exec_andThen_ok (v := .obj a) (by rw [e0]), e0]
    unfold convertInner; rw [h1]; rfl
  have h6 : o = exec N up m (maybeProxy (.obj st1.heap.length)) { st1 with heap := st1.heap ++ [.plain ps] } r1 := by
    simp only [o, fallbackFn, ite_true]
    rw [exec_andThen_ok (v := .obj st1.heap.length) (by rw [h5]), h5]
  simp only [maybeProxy, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, exec_done, proxify, List.getElem?_append_right (Nat.le_refl st1.heap.length),
    Nat.sub_self, List.getElem?_cons_zero] at h6
  rw [h6]
  exact ⟨_, rfl, h2.proxy hl'.1, h4⟩

/-! ### Array fallbacks -/

/-- The elements `ls` of an array, from the index `i` on, before the properties `t`. -/
def elems (i : Nat) : List (Lit P) → Fields P → Fields P
  | [], t => t
  | l :: ls, t => .cons (toString i) l (elems (i + 1) ls t)

/-- An array literal with the elements `es`, as an object with the properties `0`, `1`, ... and `length`; `len` gives the Numbers. The machine
  gives a state proxy a source for each key that it has when it is created, while the reference creates the source of an index at or after the length when it is
  first read (sec-stateproxyget). So `spare` such indices are properties with the value `undefined`, which a read of `a[i]` cannot tell from an absent
  one, and no program of the machine tests for a key. -/
def array (len : Nat → P) (es : List (Lit P)) (spare : Nat) : Fields P :=
  elems 0 (es ++ List.replicate spare (.val .undef)) (.cons "length" (.val (.prim (len es.length))) .nil)

theorem index_inj {i j : Nat} (h : toString i = toString j) : i = j := by
  have h1 : i.repr.toList = j.repr.toList := by
    rw [Nat.toString_eq_repr, Nat.toString_eq_repr] at h; rw [h]
  rw [Nat.toList_repr, Nat.toList_repr] at h1
  rw [← Nat.ofDigitChars_ten_toDigits (n := i), h1, Nat.ofDigitChars_ten_toDigits]

theorem index_ne_length (i : Nat) : toString i ≠ "length" := by
  intro h
  rw [Nat.toString_eq_repr] at h
  have h1 : 'l' ∈ Nat.toDigits 10 i := by
    rw [← Nat.toList_repr, h]; decide
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h1
  exact absurd this (by decide)

theorem elems_keys (t : Fields P) : ∀ (ls : List (Lit P)) (i : Nat), (elems i ls t).keys = (List.range' i ls.length).map toString ++ t.keys
  | [], i => by simp [elems]
  | l :: ls, i => by simp [elems, Fields.keys, elems_keys t ls (i + 1), List.range'_succ]

theorem elems_distinct {t : Fields P} (ht : t.Distinct) : ∀ (ls : List (Lit P)) (i : Nat), (∀ l ∈ ls, l.Distinct) → (elems i ls t).Distinct
  | [], _, _ => ht
  | l :: ls, i, h => by
    simp only [elems, Fields.Distinct]
    exact ⟨h l (List.mem_cons_self ..), elems_distinct ht ls (i + 1) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-- An array literal is a literal with distinct keys. -/
theorem array_distinct (len : Nat → P) (es : List (Lit P)) (spare : Nat) (h : ∀ l ∈ es, l.Distinct) : (Lit.obj (array len es spare)).Distinct := by
  simp only [Lit.Distinct, array]
  constructor
  · rw [elems_keys, List.nodup_append]
    refine ⟨?_, by simp [Fields.keys], fun a ha b hb => ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp List.nodup_range').imp (fun h e => h (index_inj e))
    · simp only [Fields.keys, List.mem_singleton] at hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rw [hb]; exact index_ne_length i
  · refine elems_distinct (by simp only [Fields.Distinct, Lit.Distinct, and_self]) _ _ (fun l hl => ?_)
    rcases List.mem_append.mp hl with hl | hl
    · exact h l hl
    · rw [(List.mem_replicate.mp hl).2]; simp only [Lit.Distinct]

theorem elems_deep {st : St P} {ver : Nat} {keys : List String} {t : Fields P} : ∀ (ls : List (Lit P)) (i : Nat), (elems i ls t).Deep st ver keys →
    (∀ j (h : j < ls.length), ∃ s, propSrc ver keys (toString (i + j)) = some s ∧ (ls[j]).Deep st (st.d.sval s)) ∧ t.Deep st ver keys
  | [], _, h => ⟨fun j h => by simp at h, h⟩
  | l :: ls, i, h => by
    simp only [elems, Fields.Deep] at h
    obtain ⟨⟨s, h1, _, h2⟩, h3⟩ := h
    obtain ⟨h4, h5⟩ := elems_deep ls (i + 1) h3
    refine ⟨fun j hj => ?_, h5⟩
    cases j with
    | zero => exact ⟨s, h1, h2⟩
    | succ j =>
      obtain ⟨s', a, b⟩ := h4 j (by simpa using hj)
      exact ⟨s', by rw [← a]; congr 2; omega, by simpa using b⟩

/-- **An array fallback of a bindable prop is a deeply reactive state proxy** (bindable.fallback.proxy): the function of FallbackDerived gives a state proxy
  with a source for each index, which holds the deeply reactive form of the element, for `length`, and for the spare indices after the last
  element. `proxy_mutation` is about the assignment of an element, and `array_push` about `push`. -/
theorem array_proxied (N : Ora P) (up : Nat → St P → St P) (m : Mode) (len : Nat → P) (es : List (Lit P)) (spare : Nat) (h : ∀ l ∈ es, l.Distinct)
    (st : St P) (r : Run P) :
    let o := exec N up m (fallbackFn true (literal true (array len es spare))) st r
    ∃ a ver keys, o.res = .ok (.obj a) ∧ o.st.heap[a]? = some (.proxy ver keys) ∧ o.run.acc = r.acc ∧
      (∀ i (h : i < es.length), ∃ s, propSrc ver keys (toString i) = some s ∧ (es[i]).Deep o.st (o.st.d.sval s)) ∧
      (∀ i, es.length ≤ i → i < es.length + spare → ∃ s, propSrc ver keys (toString i) = some s ∧ o.st.d.sval s = .undef) ∧
      (∃ s, propSrc ver keys "length" = some s ∧ o.st.d.sval s = .prim (len es.length)) := by
  intro o
  obtain ⟨v, h1, h2, h3⟩ := deep_literal N up m (array len es spare) (array_distinct len es spare h) st r
  simp only [Lit.Deep] at h2
  obtain ⟨a, ver, keys, rfl, h4, _, h5⟩ := h2
  obtain ⟨h6, h7⟩ := elems_deep _ _ h5
  simp only [Fields.Deep, Lit.Deep, and_true] at h7
  obtain ⟨s, h8, _, h9⟩ := h7
  refine ⟨a, ver, keys, h1, h4, h3, fun i hi => ?_, fun i h1 h2 => ?_, s, h8, h9⟩
  · obtain ⟨s, a1, a2⟩ := h6 i (by simp only [List.length_append, List.length_replicate]; omega)
    rw [Nat.zero_add] at a1
    rw [List.getElem_append_left hi] at a2
    exact ⟨s, a1, a2⟩
  · obtain ⟨s, a1, a2⟩ := h6 i (by simp only [List.length_append, List.length_replicate]; omega)
    rw [Nat.zero_add] at a1
    rw [List.getElem_append_right h1, List.getElem_replicate] at a2
    simp only [Lit.Deep] at a2
    exact ⟨s, a1, a2⟩

/-- `o.push(v)` for an array `o` of length `n` (ECMA-262, Array.prototype.push): the Set of the property `n`, then the Set of `length`; its value is the
  new length. -/
def pushC (len : Nat → P) (o : JV P) (n : Nat) (v : JV P) (k : JV P → Code P) : Code P :=
  actV (.setProp o (toString n) v) (fun _ => actV (.setProp o "length" (.prim (len (n + 1)))) k)

theorem propSrc_inj {ver i : Nat} {keys : List String} {k1 k2 : String} (h1 : propSrc ver keys k1 = some i) (h2 : propSrc ver keys k2 = some i) : k1 = k2 := by
  simp only [propSrc, Option.map_eq_some_iff] at h1 h2
  obtain ⟨j1, a1, b1⟩ := h1
  obtain ⟨j2, a2, b2⟩ := h2
  have : j1 = j2 := by omega
  subst this
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at a1 a2
  obtain ⟨_, c1, _⟩ := a1
  obtain ⟨_, c2, _⟩ := a2
  simp only [beq_iff_eq] at c1 c2
  rw [← c1, ← c2]

theorem writeSrc_other (N : Ora P) {i j : Nat} (h : j ≠ i) (v : JV P) (st : St P) : (writeSrc N .none i v st).d.sval j = st.d.sval j := by
  simp only [writeSrc, Mode.isDer, Bool.false_eq_true, ite_false, XM.setS]
  split
  · rfl
  · simp [fset, h]

/-- **`push` on the fallback array of a bindable prop updates its readers** (bindable.fallback.proxy). An event handler calls `push(v)` on the state proxy
  `a` of an array of length `n`. Then the element `n` is `v` (after CreateStateProxy) and `length` is `n + 1`; the next flush runs every effect that read `length`,
  and every effect that read the element `n`, if its value changed. -/
theorem array_push {w : W P} (h : HInv g n0 D w) (len : Nat → P) {a ver i j n : Nat} {keys : List String} (hp : w.st.heap[a]? = some (.proxy ver keys))
    (hi : propSrc ver keys (toString n) = some i) (hj : propSrc ver keys "length" = some j) (v : JV P)
    (hlen : jsEq g.N.toPrimOracle (.prim (len (n + 1))) (w.st.d.sval j) = false)
    (hne : jsEq g.N.toPrimOracle (proxify v w.st {}).2.1 (w.st.d.sval i) = false) :
    let w1 := (HOp.op (.handler (pushC len (.obj a) n v .ret))).run g u w
    w1.st.d.sval i = (proxify v w.st {}).2.1 ∧ w1.st.d.sval j = .prim (len (n + 1)) ∧
    ∀ e m, e < g.nEff → (∃ dp ∈ w.edeps e, dp.sig = .src i ∨ dp.sig = .src j) → w.eruns e < (flush g (m + 1) w1).eruns e := by
  have hkl : toString n ≠ "length" := index_ne_length n
  unfold pushC
  generalize toString n = key at hi hkl
  intro w1
  let wa := ((Op.handler (.act (.setProp (.obj a) key v) Code.done)).run g w).1
  let wb := ((Op.handler (.act (.setProp (.obj a) "length" (.prim (len (n + 1)))) Code.done)).run g wa).1
  have hij : i ≠ j := fun e => hkl (propSrc_inj hi (e ▸ hj))
  have hrun : ∀ (c : Code P) (w : W P), ((Op.handler c).run g w).1 = { w with st := (exec g.N (upd g) .none c w.st {}).st } := fun _ _ => rfl
  have hjs : j < w.st.nsrc := propSrc_lt h.inv.st.prox hp hj
  have hsa : wa.st = writeSrc g.N .none i (proxify v w.st {}).2.1 (proxify v w.st {}).1 := by
    show (exec g.N (upd g) .none (.act (.setProp (.obj a) key v) Code.done) w.st {}).st = _
    simp [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, hp, hi, rejects, Mode.isDer, exec_done]
  obtain ⟨hwa, hla⟩ := op_ok g (Op.handler (.act (.setProp (.obj a) key v) Code.done)) h.inv
  have hwa : WInv g.N wa := hwa
  have hla : Later w wa := hla
  have hpa : wa.st.heap[a]? = some (.proxy ver keys) := by
    obtain ⟨y, hy, hk⟩ := hla.st.heap a _ hp
    simp only [SameKind] at hk; subst hk; exact hy
  obtain ⟨a1, a2, _, _⟩ := proxy_reactive g h.inv a ver keys key i v hp hi hne
  have a1 : wa.st.d.sval i = _ := a1
  have a2 : w.st.d.sver i < wa.st.d.sver i := a2
  obtain ⟨hq, _, _⟩ := proxify_quiet (n := w.st.nsrc) v w.st {} (Nat.le_refl _)
  have a3 : wa.st.d.sval j = w.st.d.sval j := by
    rw [hsa, writeSrc_other g.N (Ne.symm hij)]; exact hq.sval j hjs
  have hlen' : jsEq g.N.toPrimOracle (proxify (.prim (len (n + 1))) wa.st {}).2.1 (wa.st.d.sval j) = false := by rw [a3]; exact hlen
  obtain ⟨b1, b2, _, _⟩ := proxy_reactive g hwa a ver keys "length" j (.prim (len (n + 1))) hpa hj hlen'
  have b1 : wb.st.d.sval j = .prim (len (n + 1)) := b1
  have b2 : wa.st.d.sver j < wb.st.d.sver j := b2
  obtain ⟨hwb, hlb⟩ := op_ok g (Op.handler (.act (.setProp (.obj a) "length" (.prim (len (n + 1)))) Code.done)) hwa
  have hwb : WInv g.N wb := hwb
  have hlb : Later wa wb := hlb
  have hsb : wb.st = writeSrc g.N .none j (.prim (len (n + 1))) wa.st := by
    show (exec g.N (upd g) .none (.act (.setProp (.obj a) "length" (.prim (len (n + 1)))) Code.done) wa.st {}).st = _
    simp [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, hpa, hj, rejects, Mode.isDer, exec_done, proxify]
  have b3 : wb.st.d.sval i = wa.st.d.sval i := by
    rw [hsb, writeSrc_other g.N hij]
  have e : w1 = wb := by
    have h1 : w1.st = wb.st := by
      rw [hsb]
      show (exec g.N (upd g) .none (actV (.setProp (.obj a) key v) (fun _ => actV (.setProp (.obj a) "length" (.prim (len (n + 1)))) .ret)) w.st {}).st = _
      have s1 : Pkg05DerivedEffects02.step g.N (upd g) .none (.setProp (.obj a) key v) w.st {} = ⟨wa.st, .ok v, (proxify v w.st {}).2.2⟩ := by
        rw [hsa]; simp [Pkg05DerivedEffects02.step, hp, hi, rejects, Mode.isDer]
      simp only [actV, Pkg05DerivedEffects02.exec]
      rw [s1]
      simp [Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.exec, hpa, hj, rejects, Mode.isDer, proxify]
    show ({ w with st := w1.st } : W P) = { w with st := wb.st }
    rw [h1]
  rw [e]
  refine ⟨b3.trans a1, b1, fun x m hx ⟨dp, hd, hs⟩ => ?_⟩
  have hr : wb.eruns x = w.eruns x := rfl
  rw [← hr]
  rcases hs with hs | hs
  · exact source_change_runs g h.inv hwb hx ⟨dp, hd, hs⟩ rfl (Nat.lt_of_lt_of_le a2 (hlb.st.ver (.src i))) m
  · exact source_change_runs g h.inv hwb hx ⟨dp, hd, hs⟩ rfl (Nat.lt_of_le_of_lt (hla.st.ver (.src j)) b2) m

/-- **Mutating the fallback object of a bindable prop updates its readers** (bindable.fallback.proxy). Effect `e` reads the prop, whose value is a state proxy
  `a` (the converted fallback, or a state proxy that is the value of a property of it, at any depth: `deep_literal`), and then the property `key` of it. Then code
  writes a value that is not strictly equal to `a[key]`. The property has the new value, and the next flush runs `e`. -/
theorem proxy_mutation {w : W P} (h : HInv g n0 D w) {e : Nat} (he : e < g.nEff) {pre : Code P} {k : JV P → Code P} {a ver i : Nat} {keys : List String} {key : String}
    (heff : g.eff e = pre.andThen (fun o => (Code.act (.prop o key) Code.done).andThen k)) (hx : (exec g.N (upd g) .effect pre w.st {}).res = .ok (.obj a))
    (hp : (exec g.N (upd g) .effect pre w.st {}).st.heap[a]? = some (.proxy ver keys)) (hi : propSrc ver keys key = some i)
    (hown : i ∉ (exec g.N (upd g) .effect pre w.st {}).run.own) (v : JV P)
    (hne : jsEq g.N.toPrimOracle (proxify v (runE g e w).st {}).2.1 ((runE g e w).st.d.sval i) = false) (n : Nat) :
    let w1 := runE g e w
    let w2 := (HOp.op (.handler (.act (.setProp (.obj a) key v) Code.done))).run g u w1
    w2.st.d.sval i = (proxify v w1.st {}).2.1 ∧ w1.eruns e < (flush g (n + 1) w2).eruns e := by
  intro w1 w2
  have h1 := runE_v h e
  have e1 : w1.st = (exec g.N (upd g) .effect (g.eff e) w.st {}).st := rfl
  have hp0 := (exec_ok (n := w.st.nsrc) (fun j _ => upd_ok g j) pre w.st {} (Pre.start .effect h.inv.st (Nat.le_refl _))).pre (Pre.start .effect h.inv.st (Nat.le_refl _))
  have e2 : g.eff e = pre.andThen (fun o => (Code.act (.prop o key) Code.done).andThen k) := heff
  -- the proxy exists after the run of the effect
  have hheap : w1.st.heap[a]? = some (.proxy ver keys) := by
    have h2 := (exec_ok (fun j _ => upd_ok g j) ((Code.act (.prop (.obj a) key) Code.done).andThen k) _ _ hp0).grows.heap a _ hp
    obtain ⟨y, hy, hk⟩ := h2
    simp only [SameKind] at hk; subst hk
    rw [e1, e2, exec_andThen_ok hx]; exact hy
  have hdep : ∃ dp ∈ w1.edeps e, dp.sig = .src i := by
    rw [show w1.edeps e = _ from runE_deps g e w, e2, exec_andThen_ok hx]
    refine acc_andThen g.N (upd g) (by simp) _ k _ _ _ ?_
    have := (proxy_read g.N (upd g) (m := .effect) (by simp) a ver keys key i _ _ hp hi hown).2
    simpa only [Pkg05DerivedEffects02.exec, exec_done] using this
  obtain ⟨a1, _, a3, _⟩ := proxy_reactive g h1.inv a ver keys key i v hheap hi hne
  exact ⟨a1, a3 e n he hdep⟩

/-! ### bindable.bind-undefined, bindable.fallback.unbound, bindable.bound.read -/

/-- **A bound prop with the value `undefined`** (bindable.bind-undefined). InitializeProp found IsBoundProp to be `b`, and the value of the parent's binding is `v`.
  If FallbackValue, when it is needed, completes normally, then InitializeProp throws a new runtime error with code `props_invalid_value` exactly if the
  prop is bound, `v` is `undefined` and there is a fallback expression. Without a fallback expression, or with another value (`null` included), or if the
  prop is not bound, it completes normally. Development mode does not occur in the statement: the operation does not depend on it. -/
theorem bind_undefined_iff {st s : St P} {r rs : Run P} {b : Bool} {m : Mode} (written : Bool) (hb : Begins g m u R st r b s rs) {v : JV P}
    (hv : (exec g.N (upd g) m (R.get u) s rs).res = .ok v)
    (hf : v = .undef → R.fallback.isSome = true →
      ∃ x, (exec g.N (upd g) m (fallbackRead R) (exec g.N (upd g) m (R.get u) s rs).st (exec g.N (upd g) m (R.get u) s rs).run).res = .ok x) :
    let o := (initProp g.N (upd g) m u R written st r).out
    ((∃ a, o.res = .error (.obj a) ∧ o.st.heap[a]? = some (.err "props_invalid_value")) ↔ (b = true ∧ v = .undef ∧ R.fallback.isSome = true)) ∧
    (¬(b = true ∧ v = .undef ∧ R.fallback.isSome = true) → o.res = .ok .undef) := by
  intro o
  obtain ⟨_, h1, h2⟩ := init_outcome written hb hv hf
  refine ⟨⟨fun ⟨a, ha, _⟩ => ?_, h1⟩, fun hn => (h2 hn).1⟩
  by_cases hc : b = true ∧ v = .undef ∧ R.fallback.isSome = true
  · exact hc
  · have h3 : o.res = _ := (h2 hc).1
    rw [h3] at ha; cases ha

/-- **An unbound bindable prop is initialized with its fallback** (bindable.fallback.unbound): InitializeProp completes normally, without a setter, when the prop is
  not bound, also when its value is `undefined`; so the reads of the prop are those of `read_result`, as for a prop that is not bindable. -/
theorem unbound_init {st s : St P} {r rs : Run P} {m : Mode} (written : Bool) (hb : Begins g m u R st r false s rs) {v : JV P}
    (hv : (exec g.N (upd g) m (R.get u) s rs).res = .ok v)
    (hf : v = .undef → R.fallback.isSome = true →
      ∃ x, (exec g.N (upd g) m (fallbackRead R) (exec g.N (upd g) m (R.get u) s rs).st (exec g.N (upd g) m (R.get u) s rs).run).res = .ok x) :
    let i := initProp g.N (upd g) m u R written st r
    i.out.res = .ok .undef ∧ i.setter = false ∧ i.isLocal = written := by
  intro i
  obtain ⟨h1, _, h2⟩ := init_outcome written hb hv hf
  obtain ⟨h3, h4⟩ := h2 (by simp)
  exact ⟨h3, h1, by rw [show i.isLocal = _ from h4]; simp⟩

/-- **A bound prop reads the binding of the parent** (bindable.bound.read). The parent passes the prop with `bind:`, whose accessor has the getter `c` (a state
  variable, a member of a state proxy, a store subscription, the getter of a function binding, or the own accessor of an object passed to `mount`).
  Then the prop has a setter and no [[Local]], whether it is written or not, and in every state and for every reader the read of the prop has the outcome of
  `c` when its value is not `undefined`: the value, and the recorded dependencies, so the reader runs again when a signal that `c` read
  changes (`child_reruns` with `R.get u = c`). -/
theorem bound_read (ls : List (Layer P)) (ds : List (String × Def P)) {c : Code P} {set : JV P → Code P} (hP : R.props = .layers (ls ++ [.static ds]))
    (hd : lastDef ds R.key = some (.accessor c set)) (hb : R.bindable = true) (written : Bool) (m : Mode) (st : St P) (r : Run P) :
    Begins g m u R st r true (makeD R.fd st) r ∧ R.get u = c ∧ (initProp g.N (upd g) m u R written st r).isLocal = false ∧
    (R.loc = none → ∀ (m' : Mode) (st' : St P) (r' : Run P) (v : JV P), (exec g.N (upd g) m' c st' r').res = .ok v → v ≠ .undef →
      exec g.N (upd g) m' (R.read u) st' r' = exec g.N (upd g) m' c st' r') := by
  have h1 : Begins g m u R st r true (makeD R.fd st) r := by
    unfold Begins boundOf
    rw [hb, hP]; exact (bound_accessor g.N (upd g) m u ls ds R.key c set hd _ r).1
  have h2 : R.get u = c := by
    simp only [Ref.get, hP]; exact (bound_accessor g.N (upd g) m u ls ds R.key c set hd st r).2
  refine ⟨h1, h2, ?_, fun hl m' st' r' v hv hne => ?_⟩
  · unfold Begins at h1
    simp only [initProp, h1]
    unfold initRest
    dsimp only
    split
    · rfl
    · split
      · split
        · rfl
        · simp
      · simp
  · rw [read_defined _ _ _ _ _ v hl (by rw [h2]; exact hv) hne, h2]

/-- **The reference that InitializeProp leaves for a bound prop reads the binding of the parent** (bindable.bound.read), for a prop that the component writes
  too. `R` is the reference with the [[Local]] that a written prop would get, and `R.after i` the one that InitializeProp leaves: it has none, so in every
  state and for every reader a read has the outcome of the getter `c` of the binding if its value is not `undefined`, and if it is
  `undefined` and there is no fallback, `undefined`. -/
theorem bound_read_after (ls : List (Layer P)) (ds : List (String × Def P)) {c : Code P} {set : JV P → Code P} (hP : R.props = .layers (ls ++ [.static ds]))
    (hd : lastDef ds R.key = some (.accessor c set)) (hb : R.bindable = true) (written : Bool) (m : Mode) (st : St P) (r : Run P) :
    let R' := R.after (initProp g.N (upd g) m u R written st r)
    R'.loc = none ∧ ∀ (m' : Mode) (st' : St P) (r' : Run P) (v : JV P), (exec g.N (upd g) m' c st' r').res = .ok v →
      (v ≠ .undef → exec g.N (upd g) m' (R'.read u) st' r' = exec g.N (upd g) m' c st' r') ∧
      (R.fallback.isSome = false → (exec g.N (upd g) m' (R'.read u) st' r').res = .ok v) := by
  intro R'
  obtain ⟨_, h2, h3, _⟩ := bound_read (g := g) (u := u) ls ds hP hd hb written m st r
  have hl : R'.loc = none := by simp only [R', Ref.after, h3, Bool.false_eq_true, ite_false]
  have hg : R'.get u = c := h2
  refine ⟨hl, fun m' st' r' v hv => ?_⟩
  have h4 : v ≠ .undef → exec g.N (upd g) m' (R'.read u) st' r' = exec g.N (upd g) m' c st' r' := fun hne => by
    rw [read_defined _ _ _ _ _ v hl (by rw [hg]; exact hv) hne, hg]
  refine ⟨h4, fun hf => ?_⟩
  by_cases hne : v = .undef
  · subst hne
    exact (fallback_used (R := R') r' hl).2.1 (by rw [hg]; exact hv) hf
  · rw [h4 hne]; exact hv

/-- **The reference of a prop that is not bound** has a [[Local]] exactly if the component writes it (bindable.fallback.unbound, sec-initializeprop), so `read_result`
  is about its reads. -/
theorem unbound_after {st s : St P} {r rs : Run P} {m : Mode} (written : Bool) (hb : Begins g m u R st r false s rs) {v : JV P}
    (hv : (exec g.N (upd g) m (R.get u) s rs).res = .ok v)
    (hf : v = .undef → R.fallback.isSome = true →
      ∃ x, (exec g.N (upd g) m (fallbackRead R) (exec g.N (upd g) m (R.get u) s rs).st (exec g.N (upd g) m (R.get u) s rs).run).res = .ok x) :
    R.after (initProp g.N (upd g) m u R written st r) = { R with loc := if written then R.loc else none } := by
  simp only [Ref.after, (unbound_init written hb hv hf).2.2]

/-- **The same for a state proxy passed as the props object** (bindable.bound.read, sec-props-conventions): a key that the proxy has is bound, and the read of the
  prop reads the property of the proxy. -/
theorem bound_read_proxy (cell : String → Nat) (hP : R.props = .proxy cell) (hb : R.bindable = true) (hl : R.loc = none) (m : Mode) (st : St P) (r : Run P)
    (hk : st.d.sval (cell R.key) ≠ .prim u) (hne : st.d.sval (cell R.key) ≠ .undef) :
    (∃ rs, Begins g m u R st r true (makeD R.fd st) rs) ∧ (exec g.N (upd g) m (R.read u) st r).res = .ok (st.d.sval (cell R.key)) := by
  constructor
  · refine ⟨(Pkg05DerivedEffects02.readSig (upd g) m true (.src (cell R.key)) (makeD R.fd st) r).run, ?_⟩
    unfold Begins boundOf
    rw [hb, hP]
    simp only [ite_true, isBound, exec_getC, Pkg05DerivedEffects02.readSig, Except.map]
    have : (makeD R.fd st).d = st.d := rfl
    simp only [this, hk, decide_false, Bool.not_false]
  · have h1 := (bound_proxy g.N (upd g) m u cell R.key st r).2
    simp only [hk, ite_false] at h1
    have h2 : (exec g.N (upd g) m (R.get u) st r).res = .ok (st.d.sval (cell R.key)) := by
      simp only [Ref.get, hP]; exact h1
    rw [read_defined _ _ _ _ _ _ hl h2 hne]; exact h2

end SvelteReactivity.Pkg06Props04
