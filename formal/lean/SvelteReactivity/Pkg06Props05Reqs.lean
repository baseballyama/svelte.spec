/-
  Annex D.1, package 06-props-05: the requirements of the assignments to the local binding of a prop, on the definitions that
  `svelte-model pkg-06-props-05` runs.

  Requirement ids: props.reassign.local, props.reassign.parent-wins, props.reassign.fallback, props.reassign.element-binding,
  props.reassign.not-proxied, props.reassign.for-head, props.reassign.update-expression, bindable.unbound.local,
  bindable.assign.proxy, bindable.not-bindable.

  In each theorem `w` is a state of a history (`HInv` and `Src`, which `Reach.hinv` and `reach_src` give for every history of any
  program), `p` is the prop reference that InitializeProp left, and an assignment is made by an event handler, an effect or the
  instance script (`m`), at any point of its run (`r`).
-/
import SvelteReactivity.Pkg06Props05Local

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props05

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg06Props04

variable {P : Type} [DecidableEq P] {g : Graph P} {n0 : Nat} {D : Nat → Bool} {u : P} {R : Ref P} {p : PRef P}

/-! ### InitializeProp -/

/-- InitializeProp gives a reference with a [[Setter]] exactly if the prop is `$bindable` and bound (step 2 of sec-initializeprop). -/
theorem init_setter {m : Mode} {st s : St P} {r rs : Run P} {b : Bool} (written : Bool) (hb : Begins g m u R st r b s rs) :
    (initRef g m u R written st r).1.setter = b := by
  unfold Begins at hb
  simp only [initRef, initProp, hb]
  unfold initRest
  dsimp only
  split
  · rfl
  · split
    · split
      · rfl
      · split <;> rfl
    · rfl

/-- **A written prop that is not bound gets a [[Local]]** (props.reassign.local, bindable.unbound.local, steps 5 to 8 of sec-initializeprop), without a [[Setter]]. The
  [[Get]] of the props object completes with `v`, and the fallback, if it is needed, does not throw. -/
theorem init_unbound {m : Mode} {st s : St P} {r rs : Run P} (hb : Begins g m u R st r false s rs) {v : JV P}
    (hv : (exec g.N (upd g) m (R.get u) s rs).res = .ok v)
    (hf : v = .undef → R.fallback.isSome = true →
      ∃ x, (exec g.N (upd g) m (fallbackRead R) (exec g.N (upd g) m (R.get u) s rs).st (exec g.N (upd g) m (R.get u) s rs).run).res = .ok x) :
    let q := initRef g m u R true st r
    q.2.res = .ok .undef ∧ q.1 = ⟨R, false⟩ ∧ ∀ d, R.loc = some d → q.2.st.made d = true := by
  intro q
  obtain ⟨h1, h2, h3⟩ := unbound_init true hb hv hf
  refine ⟨h1, ?_, fun d hd => ?_⟩
  · show (⟨R.after _, _⟩ : PRef P) = _
    rw [h2]; simp only [Ref.after, h3, ite_true]
  · show (initProp g.N (upd g) m u R true st r).out.st.made d = true
    unfold Begins at hb
    simp only [initProp, hb]
    unfold initRest
    simp only [hv]
    split
    · rename_i hc
      obtain ⟨x, hx⟩ := hf hc.1 hc.2
      simp [hx, makeLocal, hd, makeD, Pkg05DerivedEffects02.declare]
    · simp [makeLocal, hd, makeD, Pkg05DerivedEffects02.declare]

/-- The prop is written and not bound, and can be read and assigned in the state `st`: its [[Local]] is the derived `d`. `init_unbound` gives `setter` and
  `made`; the other fields say that the deriveds of the prop are the ones of the operations, and that the getter of the parent only reads signals. -/
structure IsLocal (g : Graph P) (n0 : Nat) (D : Nat → Bool) (u : P) (p : PRef P) (d : Nat) (st : St P) : Prop where
  setter : p.setter = false
  loc : p.ref.loc = some d
  created : Created g u p.ref
  made : st.made d = true
  fd : D p.ref.fd = true
  pure : Pure n0 D d (p.ref.get u)

theorem IsLocal.later {d : Nat} {a b : St P} (h : IsLocal g n0 D u p d a) (hg : Grows a b) : IsLocal g n0 D u p d b :=
  { h with made := hg.made _ h.made }

theorem IsLocal.readable {d : Nat} {st : St P} (h : IsLocal g n0 D u p d st) (hsv : SV g n0 D st) {m : Mode} (hb : m.below d = true)
    (hb' : m.below p.ref.fd = true) : Readable g n0 D u p.ref m st :=
  ⟨h.created, fun _ => ⟨hsv.made _ h.fd, hb'⟩, fun d' hd => by
    rw [h.loc] at hd; cases hd; exact ⟨hb, h.made, h.fd, h.pure⟩⟩

/-- An event handler or an effect can read every derived. -/
theorem below_of {m : Mode} (hm : m.isDer = false) (j : Nat) : m.below j = true := by cases m <;> simp_all [Mode.isDer, Mode.below]

/-! ### props.reassign.local -/

/-- **An assignment to a prop that is not bound is local** (props.reassign.local). Code of the component (`m`: an event handler, an effect or the instance script)
  performs `name = v`. The expression completes with `v`. Every read of the prop then gives the stored value (`v`, or the state proxy on it for a bindable
  prop; or the strictly equal value that the prop had), before any flush. The state of the parent is unchanged (`ParentKept`): no state variable has
  another value or version, and no derived of the parent. No effect has run, and a flush does not run an effect that depends on the state of the parent only. -/
theorem local_assign {w : W P} (h : HInv g n0 D w) {d : Nat} (hp : IsLocal g n0 D u p d w.st) {m : Mode} (hm : m.isDer = false)
    {r : Run P} (v : JV P) :
    let w1 := after g m (p.write u v) w r
    (exec g.N (upd g) m (p.write u v) w.st r).res = .ok v ∧
    (∀ (m' : Mode) (r' : Run P), m'.below d = true →
      ∃ v', (exec g.N (upd g) m' (p.ref.read u) w1.st r').res = .ok v' ∧ Eqv g.N v' (storedSt p.ref.bindable v w.st r).2.1) ∧
    ParentKept d w.st w1.st ∧ w1.eruns = w.eruns ∧
    (∀ e, w.eran e = true → (∀ dp ∈ w.edeps e, (∀ j, dp.sig = .der j → j < d) ∧ XM.fresh w.st.d dp.sig ∧ w.st.d.curVer dp.sig = dp.ver) →
      visit g w1 e = w1) := by
  intro w1
  obtain ⟨h1, _, _, h2, _⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm r h.inv.st hp.made v
  refine ⟨h1, fun m' r' hb => written_value hp.setter hp.loc hm r h.inv.st hp.made v hb r', h2, rfl, fun e he hd => ?_⟩
  refine visit_settled g w1 e ⟨he, fun dp hdp => ?_⟩
  obtain ⟨a, b, c⟩ := hd dp hdp
  cases hs : dp.sig with
  | src i => exact ⟨fresh_src _ _, by rw [hs] at c; exact (h2.sver i).trans c⟩
  | der j =>
    rw [hs] at b c
    obtain ⟨x, y⟩ := h2.der j (a j hs) b
    exact ⟨y, x.dver.trans c⟩

/-- **The readers of the prop run again** (props.reassign.local): effect `e` (of the script or the template of the component) read the prop and saw a value that is not the
  assigned one; the next flush runs it, and every effect that read the prop has, when the flush ends, the value that the prop has then. -/
theorem local_readers_run {w : W P} (h : HInv g n0 D w) (hsrc : Src g w.st) {d : Nat} (hp : IsLocal g n0 D u p d w.st) {m : Mode} (hm : m.isDer = false)
    {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (v : JV P) {e : Nat} (he : e < g.nEff) {dp : Dep (Cmp P)} (hd : dp ∈ w.edeps e) (hsg : dp.sig = .der d)
    (hdiff : ∀ v', dp.val = .ok v' → ¬Eqv g.N v' (storedSt p.ref.bindable v w.st r).2.1) (n : Nat) :
    let w1 := after g m (p.write u v) w r
    let w2 := flush g (n + 1) w1
    w1.eruns e < w2.eruns e ∧ (flushDone g (n + 1) w1 = true → ∀ dp' ∈ w2.edeps e, dp'.sig = .der d → dp'.val = w2.st.d.cur (.der d)) := by
  intro w1 w2
  obtain ⟨hw1, _, _, _⟩ := after_ok h hsrc m (p.write u v) hr
  obtain ⟨_, _, _, _, _, v', h1, h2⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm r h.inv.st hp.made v
  refine ⟨sig_change_runs g hw1.inv he (.der d) ⟨dp, hd, hsg, ?_⟩ n, fun hdone dp' hd' hs' => ?_⟩
  · obtain ⟨a, b⟩ := hw1.eff e dp hd (by rw [hsg]; trivial)
    rw [hsg] at a b
    refine Nat.lt_of_le_of_ne a (fun he => hdiff v' ?_ h2)
    rw [← b he.symm]
    show (exec g.N (upd g) m (p.write u v) w.st r).st.d.cur (.der d) = _
    simp only [XM.DS.cur, h1]; rfl
  · have := (settled_current (flush_v (n + 1) hw1) (flush_settles g _ hw1.inv hdone) he hd' (by rw [hs']; trivial)).2
    rw [hs'] at this; exact this

/-! ### props.reassign.not-proxied -/

/-- **An object assigned to a prop that is not bindable is not converted** (props.reassign.not-proxied). After `name = o`, for an ordinary object `a`, every read of the
  prop gives `a` itself, the address of the object that was assigned; the object is still an ordinary object; and a prop that is up to date keeps its
  properties. -/
theorem not_proxied {w : W P} (h : HInv g n0 D w) {d : Nat} (hp : IsLocal g n0 D u p d w.st) (hb : p.ref.bindable = false) {m : Mode}
    (hm : m.isDer = false) {r : Run P} {a : Nat} {ps : List (String × JV P)} (ha : w.st.heap[a]? = some (.plain ps)) :
    let w1 := after g m (p.write u (.obj a)) w r
    (∀ (m' : Mode) (r' : Run P), m'.below d = true → (exec g.N (upd g) m' (p.ref.read u) w1.st r').res = .ok (.obj a)) ∧
    (∃ qs, w1.st.heap[a]? = some (.plain qs)) ∧ (XM.fresh w.st.d (.der d) → w1.st.heap[a]? = some (.plain ps)) := by
  intro w1
  obtain ⟨_, h1, h2, _⟩ := local_assign (r := r) h hp hm (.obj a)
  refine ⟨fun m' r' hb' => ?_, ?_, fun hf => h2.same hf a _ ha⟩
  · obtain ⟨v', e1, e2⟩ := h1 m' r' hb'
    simp only [hb, storedSt, Bool.false_eq_true, ite_false] at e2
    rw [e1]
    rcases e2 with e2 | e2
    · rw [e2]
    · cases v' <;> simp [jsEq] at e2
      rw [e2]
  · obtain ⟨y, hy, hk⟩ := h2.heap a _ ha
    cases y with
    | plain qs => exact ⟨qs, hy⟩
    | proxy _ _ => exact absurd hk (by simp [SameKind])
    | err _ => exact absurd hk (by simp [SameKind])

/-- **A mutation of the assigned object updates nothing** (props.reassign.not-proxied): in a settled state in which the prop holds an ordinary object `a`, code of any component
  writes a property of the object that the prop gives; a flush runs no effect, and the object has the new property. -/
theorem not_proxied_mutation {w : W P} (hs : Settled g w) {d : Nat} (hp : IsLocal g n0 D u p d w.st)
    (hf : XM.fresh w.st.d (.der d)) {a : Nat} {ps : List (String × JV P)} (hv : w.st.d.cur (.der d) = .ok (.obj a)) (ha : w.st.heap[a]? = some (.plain ps)) (key : String) (v : JV P) (n : Nat) :
    let w1 := (HOp.op (.handler ((p.ref.read u).andThen (fun o => .act (.setProp o key v) Code.done)))).run g u w
    let w2 := flush g n w1
    w2.eruns = w.eruns ∧ w2.st.d = w.st.d ∧ w2.st.heap[a]? = some (.plain (putProp ps key v)) := by
  intro w1 w2
  obtain ⟨e1, e2⟩ := read_fresh (g := g) (u := u) hp.loc (m := .none) rfl {} hp.made hf
  have h1 : w1.st = { w.st with rd := fset w.st.rd d (w.st.rd d + 1), heap := w.st.heap.set a (.plain (putProp ps key v)) } := by
    show (exec g.N (upd g) .none _ w.st {}).st = _
    rw [exec_andThen_ok (v := .obj a) (by rw [e1, hv]), e2]
    simp only [Pkg05DerivedEffects02.exec]
    rw [plain_write g.N (upd g) .none a ps key v _ _ (by exact ha)]; rfl
  have h2 : Settled g w1 := fun e he => by
    have := hs e he
    show w.eran e = true ∧ ∀ dp ∈ w.edeps e, XM.fresh w1.st.d dp.sig ∧ w1.st.d.curVer dp.sig = dp.ver
    rw [h1]; exact this
  have h3 : w2 = w1 := flush_settled g w1 h2 n
  have h4 := (List.getElem?_eq_some_iff.mp ha).1
  rw [h3]
  refine ⟨rfl, by rw [h1], by rw [h1]; simp [List.getElem?_set, h4]⟩

/-! ### bindable.assign.proxy -/

/-- **An object assigned to an unbound bindable prop is converted to a state proxy** (bindable.assign.proxy). After `name = o` for an ordinary object `a` with the properties
  `ps`, every read gives a new state proxy `a'`, not `a`, with the keys of `ps`, whose source for each key holds the value of the property. The statement is about
  the conversion of one object; `assigned_deep` and `assigned_object_deep` are about the objects in its properties. -/
theorem assigned_proxied {w : W P} (h : HInv g n0 D w) {d : Nat} (hp : IsLocal g n0 D u p d w.st) (hb : p.ref.bindable = true) {m : Mode}
    (hm : m.isDer = false) {r : Run P} {a : Nat} {ps : List (String × JV P)} (ha : w.st.heap[a]? = some (.plain ps)) :
    let w1 := after g m (p.write u (.obj a)) w r
    ∃ a' ver, a' ≠ a ∧ w.st.heap[a']? = none ∧ w1.st.heap[a']? = some (.proxy ver (ps.map (·.1))) ∧
      (∀ j (hj : j < ps.length), w1.st.d.sval (ver + 1 + j) = (ps[j]).2) ∧
      ∀ (m' : Mode) (r' : Run P), m'.below d = true → (exec g.N (upd g) m' (p.ref.read u) w1.st r').res = .ok (.obj a') := by
  intro w1
  have hlt := (List.getElem?_eq_some_iff.mp ha).1
  have hq := storedSt_quiet true (.obj a) w.st r
  have hst : storedSt true (.obj a) w.st r = proxify (.obj a) w.st r := rfl
  have e1 : w1.st = assignSt g d (.obj w.st.heap.length) (proxify (.obj a) w.st r).1 := by
    show (exec g.N (upd g) m (p.write u (.obj a)) w.st r).st = _
    rw [write_local hp.setter hp.loc hm r hp.made, hb, hst]
    simp only [proxify, ha]
  have hk := assignSt_kept g d (.obj w.st.heap.length) (hq.inv h.inv.st)
  rw [hst, ← e1] at hk
  refine ⟨w.st.heap.length, w.st.nsrc, by omega, by simp, ?_, fun j hj => ?_, fun m' r' hb' => ?_⟩
  · obtain ⟨y, hy, hkd⟩ := hk.heap w.st.heap.length (.proxy w.st.nsrc (ps.map (·.1))) (by simp [proxify, ha])
    simp only [SameKind] at hkd; subst hkd; exact hy
  · rw [hk.sval _ (by simp only [proxify, ha]; omega)]
    have h4 : w.st.nsrc + 1 + j - w.st.nsrc = j + 1 := by omega
    have h5 : w.st.nsrc ≤ w.st.nsrc + 1 + j := by omega
    simp only [proxify, ha, allocVals, h4, h5, ite_true]
    simp [hj]
  · obtain ⟨v', e2, e3⟩ := (local_assign (r := r) h hp hm (.obj a)).2.1 m' r' hb'
    have e4 : (storedSt p.ref.bindable (.obj a) w.st r).2.1 = .obj w.st.heap.length := by rw [hb, hst]; simp [proxify, ha]
    rw [e4] at e3
    rw [e2]
    rcases e3 with e3 | e3
    · rw [e3]
    · cases v' <;> simp [jsEq] at e3
      rw [e3]

/-- **A later mutation of the assigned object updates its readers** (bindable.assign.proxy). The prop holds a state proxy `a'` with a source `i` for `key` (`assigned_proxied`, and
  `assigned_deep` for the nested objects). Effect `e` reads the property `key` of the prop and runs any code `k`. Then code of the component performs
  `name.key = x` for a value that is not strictly equal: the property has the new value, and the next flush runs `e`. -/
theorem assigned_mutation {w : W P} (h : HInv g n0 D w) {d : Nat} (hp : IsLocal g n0 D u p d w.st) (hf : XM.fresh w.st.d (.der d))
    {a' ver i : Nat} {keys : List String} {key : String} (hv : w.st.d.cur (.der d) = .ok (.obj a')) (ha : w.st.heap[a']? = some (.proxy ver keys))
    (hi : propSrc ver keys key = some i) {e : Nat} (he : e < g.nEff) {k : JV P → Code P}
    (heff : g.eff e = (p.ref.read u).andThen (fun o => (Code.act (.prop o key) Code.done).andThen k)) (x : JV P)
    (hne : jsEq g.N.toPrimOracle (proxify x (runE g e w).st {}).2.1 ((runE g e w).st.d.sval i) = false) (n : Nat) :
    let w1 := runE g e w
    let w2 := (HOp.op (.handler (.act (.setProp (.obj a') key x) Code.done))).run g u w1
    w2.st.d.sval i = (proxify x w1.st {}).2.1 ∧ w1.eruns e < (flush g (n + 1) w2).eruns e := by
  obtain ⟨e1, e2⟩ := read_fresh (g := g) (u := u) hp.loc (m := .effect) rfl {} hp.made hf
  have hrun : (exec g.N (upd g) .effect (p.ref.read u) w.st {}).run.own = [] := by
    simp only [Ref.read, hp.loc, exec_getC, Pkg05DerivedEffects02.readSig]
    split
    · rfl
    · split
      · rfl
      · exact (note_acc ..).1
  exact proxy_mutation h he heff (by rw [e1, hv]) (by rw [e2]; exact ha) hi (by rw [hrun]; simp) x hne n

mutual
/-- State proxies and the values of their sources stay when the program goes on. -/
theorem deep_later {a b : St P} (hh : HeapLe a.heap b.heap) (hs : ∀ i, i < a.nsrc → b.d.sval i = a.d.sval i) (hn : a.nsrc ≤ b.nsrc) :
    ∀ (l : Lit P) (v : JV P), l.Deep a v → l.Deep b v
  | .val _, _, hd => by simp only [Lit.Deep] at hd ⊢; exact hd
  | .obj fs, v, hd => by
    simp only [Lit.Deep] at hd ⊢
    obtain ⟨x, ver, keys, h1, h2, h3, h4⟩ := hd
    obtain ⟨y, hy, hk⟩ := hh x _ h2
    simp only [SameKind] at hk; subst hk
    exact ⟨x, ver, keys, h1, hy, Nat.lt_of_lt_of_le h3 hn, deep_later_fields hh hs hn ver keys fs h4⟩
theorem deep_later_fields {a b : St P} (hh : HeapLe a.heap b.heap) (hs : ∀ i, i < a.nsrc → b.d.sval i = a.d.sval i) (hn : a.nsrc ≤ b.nsrc)
    (ver : Nat) (keys : List String) : ∀ (fs : Fields P), fs.Deep a ver keys → fs.Deep b ver keys
  | .nil, _ => by simp only [Fields.Deep]
  | .cons key l fs, hd => by
    simp only [Fields.Deep] at hd ⊢
    obtain ⟨⟨i, h1, h2, h3⟩, h4⟩ := hd
    exact ⟨⟨i, h1, Nat.lt_of_lt_of_le h2 hn, by rw [hs i h2]; exact deep_later hh hs hn l _ h3⟩, deep_later_fields hh hs hn ver keys fs h4⟩
end

/-- An assignment of the value `v0` of the code `c`, when MaybeProxy(`v0`) is a deeply reactive form of the literal `fs`: every read gives such a value. -/
theorem assign_converted {w : W P} {d : Nat} (hp : IsLocal g n0 D u p d w.st) (hb : p.ref.bindable = true) {m : Mode}
    (hm : m.isDer = false) {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (fs : Fields P) {c : Code P}
    (hc : ∃ v, (exec g.N (upd g) m (c.andThen maybeProxy) w.st r).res = .ok v ∧ (Lit.obj fs).Deep (exec g.N (upd g) m (c.andThen maybeProxy) w.st r).st v) :
    let w1 := after g m (c.andThen (p.write u)) w r
    ∃ v, (Lit.obj fs).Deep w1.st v ∧
      ∀ (m' : Mode) (r' : Run P), m'.below d = true → (exec g.N (upd g) m' (p.ref.read u) w1.st r').res = .ok v := by
  intro w1
  obtain ⟨v, h1, h2⟩ := hc
  have hlit : ∃ v0, (exec g.N (upd g) m c w.st r).res = .ok v0 := by
    cases hres : (exec g.N (upd g) m c w.st r).res with
    | ok v0 => exact ⟨v0, rfl⟩
    | error x =>
      exfalso
      rw [exec_andThen, hres] at h1
      simp only [hres] at h1; cases h1
  obtain ⟨v0, h0⟩ := hlit
  have hok := exec_ok (fun j _ => upd_ok g j) c w.st r hr
  rw [exec_andThen_ok h0] at h1 h2
  have e1 : w1.st = (exec g.N (upd g) m (p.write u v0) (exec g.N (upd g) m c w.st r).st (exec g.N (upd g) m c w.st r).run).st := by
    show (exec g.N (upd g) m (c.andThen (p.write u)) w.st r).st = _
    rw [exec_andThen_ok h0]
  generalize exec g.N (upd g) m c w.st r = o at *
  have hmade := hok.grows.made _ hp.made
  have h3 := exec_stored g.N (upd g) m true v0 o.st o.run
  have h4 : stored true v0 = maybeProxy v0 := rfl
  rw [h4] at h3
  rw [h3] at h1 h2
  have hv : (storedSt true v0 o.st o.run).2.1 = v := by simpa using h1
  obtain ⟨v', e2, e3⟩ : ∃ v', w1.st.d.dval d = some (.ok v') ∧ Eqv g.N v' v := by
    obtain ⟨_, _, _, _, _, v', a, b⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm o.run hok.inv hmade v0
    rw [hb, hv] at b
    exact ⟨v', by rw [e1]; exact a, b⟩
  have hvv : v' = v := by
    simp only [Lit.Deep] at h2
    obtain ⟨x, _, _, rfl, _⟩ := h2
    rcases e3 with e3 | e3
    · exact e3
    · cases v' <;> simp [jsEq] at e3
      rw [e3]
  subst hvv
  refine ⟨v', ?_, fun m' r' hb' => ?_⟩
  · have hk := assignSt_kept g d v' ((storedSt_quiet true v0 o.st o.run).inv hok.inv)
    have e4 : w1.st = assignSt g d v' (storedSt true v0 o.st o.run).1 := by
      rw [e1, write_local hp.setter hp.loc hm o.run hmade, hb, hv]
    rw [e4]
    exact deep_later hk.heap hk.sval hk.nsrc _ _ h2
  · obtain ⟨_, _, hf, _, hmd, _⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm o.run hok.inv hmade v0
    rw [e1, (read_fresh hp.loc hb' r' (by rw [hmd]; exact hmade) hf).1, ← e1]
    simp only [XM.DS.cur, e2]; rfl

/-- **The nested objects of an assigned object literal or array literal are converted too** (bindable.assign.proxy): after `name = { ... }` (or `name = [...]`, `array`) for
  an unbound bindable prop, every read gives a value in which every object, at any depth, is a state proxy whose sources hold the properties, so
  `proxy_mutation` applies to each of them. -/
theorem assigned_deep {w : W P} {d : Nat} (hp : IsLocal g n0 D u p d w.st) (hb : p.ref.bindable = true) {m : Mode}
    (hm : m.isDer = false) {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (fs : Fields P) (hl : (Lit.obj fs).Distinct) :
    let w1 := after g m (p.assignLiteral u fs) w r
    ∃ v, (Lit.obj fs).Deep w1.st v ∧
      ∀ (m' : Mode) (r' : Run P), m'.below d = true → (exec g.N (upd g) m' (p.ref.read u) w1.st r').res = .ok v := by
  obtain ⟨v, h1, h2, _⟩ := deep_literal g.N (upd g) m fs hl w.st r
  simp only [fallbackFn, ite_true] at h1 h2
  simp only [PRef.assignLiteral, hb]
  exact assign_converted hp hb hm hr fs ⟨v, h1, h2⟩

/-- **An object that was built before the assignment is converted at every depth** (bindable.assign.proxy): `v` is an ordinary object whose properties are values or ordinary
  objects, as `fs` says, in the state of the assignment `name = v`. Every read of the unbound bindable prop then gives a value in which every object, at any depth, is a state proxy
  whose sources hold the properties, so `proxy_mutation` applies to each of them. -/
theorem assigned_object_deep {w : W P} {d : Nat} (hp : IsLocal g n0 D u p d w.st) (hb : p.ref.bindable = true) {m : Mode}
    (hm : m.isDer = false) {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (fs : Fields P) (hl : (Lit.obj fs).Distinct) {v : JV P} (hv : (Lit.obj fs).Ordinary w.st v) :
    let w1 := after g m (p.assignObject u fs v) w r
    ∃ v', (Lit.obj fs).Deep w1.st v' ∧
      ∀ (m' : Mode) (r' : Run P), m'.below d = true → (exec g.N (upd g) m' (p.ref.read u) w1.st r').res = .ok v' := by
  simp only [Lit.Distinct] at hl
  simp only [Lit.Ordinary] at hv
  obtain ⟨a, ps0, rfl, ho1, ho2⟩ := hv
  obtain ⟨ps, st1, r1, h1, h2, _, _⟩ := Fields.convert_ok g.N (upd g) m fs hl.2 a ps0 ps0 [] (fun ps => actV (.obj ps) .ret) w.st r
    ho1 (Pkg06Props04.lookup_mem ps0 (by rw [ho2.keys]; exact hl.1)) ho2
  have h5 : exec g.N (upd g) m (convertInner fs (.obj a)) w.st r = ⟨{ st1 with heap := st1.heap ++ [.plain ps] }, .ok (.obj st1.heap.length), r1⟩ := by
    unfold convertInner; rw [h1]; rfl
  have h6 : exec g.N (upd g) m ((convertInner fs (.obj a)).andThen maybeProxy) w.st r =
      exec g.N (upd g) m (maybeProxy (.obj st1.heap.length)) { st1 with heap := st1.heap ++ [.plain ps] } r1 := by
    rw [exec_andThen_ok (v := .obj st1.heap.length) (by rw [h5]), h5]
  simp only [maybeProxy, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, exec_done, proxify, List.getElem?_append_right (Nat.le_refl st1.heap.length),
    Nat.sub_self, List.getElem?_cons_zero] at h6
  simp only [PRef.assignObject, hb, ite_true]
  refine assign_converted hp hb hm hr fs ⟨.obj (st1.heap ++ [Obj.plain ps]).length, by rw [h6], ?_⟩
  rw [h6]; exact h2.proxy hl.1

/-! ### props.reassign.parent-wins, props.reassign.fallback -/

/-- The prop reads the props object: the value of the property if it is not `undefined`, and the up-to-date FallbackDerived, or `undefined` without a
  fallback, otherwise (`read_result`). `o` is the outcome of the read. -/
def ReadsProps (g : Graph P) (u : P) (R : Ref P) (m : Mode) (st : St P) : Prop :=
  let o := readBy g u R m st
  (∀ x, passed g u R m st = .ok x → x ≠ .undef → ∃ v', o.res = .ok v' ∧ Eqv g.N v' x) ∧
  (passed g u R m st = .ok .undef → R.fallback.isSome = true →
    XM.fresh o.st.d (.der R.fd) ∧ (o.res = o.st.d.cur (.der R.fd) ∨ same g.N (some o.res) (o.st.d.cur (.der R.fd)) = true)) ∧
  (passed g u R m st = .ok .undef → R.fallback.isSome = false → o.res = .ok .undef)

/-- **The assigned value is discarded when a dependency of [[Local]] changed** (props.reassign.parent-wins, props.reassign.fallback). The component assigns `v`; any operations
  follow. If a dependency of [[Local]] has another version (the signals that the getter of the props object read are such dependencies, `getter_dep`), and the
  prop was not assigned again, then a read gives what the props object, or the fallback, has now; `v` is not in the statement. -/
theorem discarded {w : W P} (h : HInv g n0 D w) (hsrc : Src g w.st) {d : Nat} (hp : IsLocal g n0 D u p d w.st) {m : Mode} (hm : m.isDer = false)
    {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (v : JV P) (hs : List (HOp P)) {m' : Mode} (hb : m'.below d = true) (hb' : m'.below p.ref.fd = true) :
    let w1 := after g m (p.write u v) w r
    let w2 := runH g u w1 hs
    let o := readBy g u p.ref m' w2.st
    (∃ e ∈ w1.st.d.deps d, o.st.d.curVer e.sig ≠ w1.st.d.curVer e.sig) → o.st.asn d = w1.st.asn d → ReadsProps g u p.ref m' w2.st := by
  intro w1 w2 o hch hasn
  obtain ⟨hw1, _, hl1, _⟩ := after_ok h hsrc m (p.write u v) hr
  obtain ⟨hw2, hl2⟩ := runH_v u hs hw1
  have hp2 := (hp.later hl1.st).later hl2.st
  obtain ⟨_, _, hf, _⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm r h.inv.st hp.made v
  have e1 : o.st = readSt g d w2.st := (local_read (u := u) g {} hp.loc hb hp2.made).1
  obtain ⟨hE, _, hf2, _⟩ := read_ok g d hw2.inv.st
  have ha := (changed_reruns (hl2.st.trans hE.toGrows) hf hf2 (by rw [← e1]; exact hch)).2 (by rw [← e1]; exact hasn)
  exact read_result hw2 (hp2.readable hw2.sv hb hb') (fun d' hd => by
    rw [hp.loc] at hd; cases hd; show o.st.d.asg d = false; rw [e1]; exact ha)

/-- **The assigned value is kept until then** (props.reassign.parent-wins). The component assigns `v`; any operations follow: writes of the parent, flushes, effects. If no dependency of
  [[Local]] has another version, and the prop was not assigned again, a read gives the assigned value. By `dep_getter` the dependencies are the signals that
  the getter of the props object read, and FallbackDerived if the getter gave `undefined`. -/
theorem kept {w : W P} (h : HInv g n0 D w) (hsrc : Src g w.st) {d : Nat} (hp : IsLocal g n0 D u p d w.st) {m : Mode} (hm : m.isDer = false)
    {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (v : JV P) (hs : List (HOp P)) {m' : Mode} (hb : m'.below d = true) :
    let w1 := after g m (p.write u v) w r
    let w2 := runH g u w1 hs
    let o := readBy g u p.ref m' w2.st
    Unchanged d w1.st o.st → o.st.asn d = w1.st.asn d →
    ∃ v', o.res = .ok v' ∧ Eqv g.N v' (storedSt p.ref.bindable v w.st r).2.1 := by
  intro w1 w2 o hun hasn
  obtain ⟨hw1, hs1, hl1, _⟩ := after_ok h hsrc m (p.write u v) hr
  obtain ⟨hw2, hl2⟩ := runH_v u hs hw1
  have hp2 := (hp.later hl1.st).later hl2.st
  obtain ⟨_, _, hf, _, _, v', e2, e3⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm r h.inv.st hp.made v
  have e2 : w1.st.d.dval d = some (.ok v') := e2
  obtain ⟨e1, e1'⟩ := local_read (u := u) g (m := m') {} hp.loc hb hp2.made
  have e1 : o.st = readSt g d w2.st := e1
  obtain ⟨hE, _⟩ := read_ok g d hw2.inv.st
  have hc : o.st.cuts d = w1.st.cuts d := by
    rw [e1, hE.cutsE]
    exact (hist_src u hs hw1 hs1).2 d (local_noSignal hp.created hp.loc hp.pure hp.fd) (by rw [e2]; simp)
  have hk := no_eval (by rw [e1]; exact hl2.st.trans hE.toGrows) hf hc hun
  refine ⟨v', ?_, e3⟩
  show (exec g.N (upd g) m' (p.ref.read u) w2.st {}).res = _
  rw [e1', ← e1]
  simp only [XM.DS.cur]
  rw [show o.st.d.dval d = w1.st.d.dval d from (hk.val (hk.ver hasn)).1, e2]; rfl

/-- Nothing that an event handler of the parent does with its state variable assigns the prop. -/
theorem setOp_asn (i : Nat) (x : JV P) (w : W P) : ((setOp i x).run g u w).st.asn = w.st.asn := by
  have e1 : ((setOp i x).run g u w).st = writeSrc g.N .none i (proxify x w.st {}).2.1 (proxify x w.st {}).1 := by
    show (exec g.N (upd g) .none (.act (.set i x) Code.done) w.st {}).st = _
    simp [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, rejects, Mode.isDer, exec_done]
  rw [e1, (writeSrc_counts ..).2, (proxify_counts ..).2]

/-- **The next change of the parent wins** (props.reassign.parent-wins, props.reassign.fallback, bindable.unbound.local). The getter of the props object reads the state variable of source `i`
  (`a={x}`, `a={x % 2}`, `a={x > 1 ? 1 : undefined}`). The component assigns any value `v` to the prop. Then an event handler of the parent assigns to the
  variable a value that is not strictly equal to it. A read of the prop, before any flush, gives the value that the props object has now, or, when it is `undefined`,
  the up-to-date fallback value. -/
theorem parent_write_wins {w : W P} (h : HInv g n0 D w) (hsrc : Src g w.st) {d : Nat} (hp : IsLocal g n0 D u p d w.st) {m : Mode} (hm : m.isDer = false)
    {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (v : JV P) {i : Nat} (hi : i < n0)
    (hread : ∀ s, .src i ∈ treads g.N (upBelow g d) (.derived d) (p.ref.get u) s {}) (x : JV P)
    (hne : jsEq g.N.toPrimOracle (proxify x (after g m (p.write u v) w r).st {}).2.1 ((after g m (p.write u v) w r).st.d.sval i) = false)
    {m' : Mode} (hb : m'.below d = true) (hb' : m'.below p.ref.fd = true) :
    ReadsProps g u p.ref m' ((setOp i x).run g u (after g m (p.write u v) w r)).st := by
  obtain ⟨hw1, hs1, hl1, _⟩ := after_ok h hsrc m (p.write u v) hr
  obtain ⟨hw2, hl2⟩ := hop_v hw1 u (setOp i x)
  have hp2 := (hp.later hl1.st).later hl2.st
  obtain ⟨_, _, _, _, _, v', e2, _⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm r h.inv.st hp.made v
  have e1 := (local_read (u := u) g (m := m') {} hp.loc hb hp2.made).1
  obtain ⟨hE, _⟩ := read_ok g d hw2.inv.st
  refine discarded h hsrc hp hm hr v [setOp i x] hb hb' ?_ ?_
  · obtain ⟨s, h1⟩ := getter_dep hp.created hs1 hp.loc (show (after g m (p.write u v) w r).st.d.dval d ≠ none by
      show (exec g.N (upd g) m (p.write u v) w.st r).st.d.dval d ≠ none
      rw [e2]; simp)
    obtain ⟨e, he, hsg⟩ := h1 _ (hread s)
    refine ⟨e, he, ?_⟩
    have h2 := ((setOp_run (g := g) (u := u) hw1.inv.st (Nat.lt_of_lt_of_le hi hw1.sv.n) x).2.2.2 hne).2
    have h3 : (readBy g u p.ref m' ((setOp i x).run g u (after g m (p.write u v) w r)).st).st = _ := e1
    show (readBy g u p.ref m' ((setOp i x).run g u (after g m (p.write u v) w r)).st).st.d.curVer e.sig ≠ _
    rw [h3, hsg]
    show (readSt g d _).d.sver i ≠ _
    rw [hE.sver]; simp only [XM.DS.curVer]; omega
  · show (readBy g u p.ref m' ((setOp i x).run g u (after g m (p.write u v) w r)).st).st.asn d = _
    have h3 : (readBy g u p.ref m' ((setOp i x).run g u (after g m (p.write u v) w r)).st).st = _ := e1
    rw [h3, hE.asnE, setOp_asn]

/-- **For an attribute that is a state variable of the parent** (props.reassign.parent-wins): after the assignment of the component and a change of the variable, a read gives the
  value of the variable; and when the variable is `undefined`, the fallback value (props.reassign.fallback). -/
theorem parent_variable_wins {w : W P} (h : HInv g n0 D w) (hsrc : Src g w.st) {d : Nat} (hp : IsLocal g n0 D u p d w.st) {m : Mode} (hm : m.isDer = false)
    {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (v : JV P) {i : Nat} (hi : i < n0) (hget : p.ref.get u = getC (.src i)) (x : JV P)
    (hne : jsEq g.N.toPrimOracle (proxify x (after g m (p.write u v) w r).st {}).2.1 ((after g m (p.write u v) w r).st.d.sval i) = false)
    {m' : Mode} (hb : m'.below d = true) (hb' : m'.below p.ref.fd = true) :
    let w1 := after g m (p.write u v) w r
    let w2 := (setOp i x).run g u w1
    let o := readBy g u p.ref m' w2.st
    w2.st.d.sval i = (proxify x w1.st {}).2.1 ∧
    (w2.st.d.sval i ≠ .undef → ∃ v', o.res = .ok v' ∧ Eqv g.N v' (w2.st.d.sval i)) ∧
    (w2.st.d.sval i = .undef → p.ref.fallback.isSome = true →
      XM.fresh o.st.d (.der p.ref.fd) ∧ (o.res = o.st.d.cur (.der p.ref.fd) ∨ same g.N (some o.res) (o.st.d.cur (.der p.ref.fd)) = true)) := by
  intro w1 w2 o
  obtain ⟨hw1, hs1, hl1, _⟩ := after_ok h hsrc m (p.write u v) hr
  obtain ⟨hw2, hl2⟩ := hop_v hw1 u (setOp i x)
  have hp2 := (hp.later hl1.st).later hl2.st
  have hii : i < w1.st.nsrc := Nat.lt_of_lt_of_le hi hw1.sv.n
  have h1 := ((setOp_run (g := g) (u := u) hw1.inv.st hii x).2.2.2 hne).1
  have hkey : passed g u p.ref m' w2.st = .ok (w2.st.d.sval i) := by
    simp only [passed, hp.loc]
    rw [hget, exec_getC]
    show Except.ok ((readBy g u p.ref m' w2.st).st.d.sval i) = _
    rw [show (readBy g u p.ref m' w2.st).st.d.sval i = w2.st.d.sval i from
      local_src hw2.inv.st {} hp.loc hb hp2.made (Nat.lt_of_lt_of_le hi hw2.sv.n)]
  obtain ⟨a, b, _⟩ := parent_write_wins h hsrc hp hm hr v hi (fun s => by rw [hget]; simp [getC, treads, Act.reads, recorded, Option.filter]) x hne hb hb'
  exact ⟨h1, fun hu => a _ hkey hu, fun hu hf => b (by rw [hkey, hu]) hf⟩

/-- **A write of the parent that changes nothing keeps the assigned value** (props.reassign.parent-wins): the component assigns `v`, the parent performs `x = x` (or assigns any value that is strictly equal
  to the variable, whether or not the getter reads it), and the prop still gives the assigned value. -/
theorem same_write_kept {w : W P} (h : HInv g n0 D w) {d : Nat} (hp : IsLocal g n0 D u p d w.st) {m : Mode} (hm : m.isDer = false)
    {r : Run P} (v : JV P) {i : Nat} (x : JV P) (hi : i < (after g m (p.write u v) w r).st.nsrc)
    (hsame : jsEq g.N.toPrimOracle (proxify x (after g m (p.write u v) w r).st {}).2.1 ((after g m (p.write u v) w r).st.d.sval i) = true)
    {m' : Mode} (hb : m'.below d = true) (r' : Run P) :
    ∃ v', (exec g.N (upd g) m' (p.ref.read u) ((setOp i x).run g u (after g m (p.write u v) w r)).st r').res = .ok v' ∧
      Eqv g.N v' (storedSt p.ref.bindable v w.st r).2.1 := by
  obtain ⟨_, _, hf, _, hmd, v', e2, e3⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm r h.inv.st hp.made v
  have hq := (proxify_quiet x (after g m (p.write u v) w r).st {} (Nat.le_refl _)).1
  have e1 : ((setOp i x).run g u (after g m (p.write u v) w r)).st = (proxify x (after g m (p.write u v) w r).st {}).1 := by
    show (exec g.N (upd g) .none (.act (.set i x) Code.done) (after g m (p.write u v) w r).st {}).st = _
    simp [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, rejects, Mode.isDer, exec_done, writeSrc, XM.setS, XM.XGraph.srcEquals, store, hq.sval i hi, hsame]
  have hf : XM.fresh (after g m (p.write u v) w r).st.d (.der d) := hf
  refine ⟨v', ?_, e3⟩
  rw [e1, (read_fresh hp.loc hb r' (by rw [hq.made]; show (exec g.N (upd g) m (p.write u v) w.st r).st.made d = true; rw [hmd]; exact hp.made)
    (fresh_frame (hq.eval (k := 0)) d hf).2).1]
  simp only [XM.DS.cur, hq.dval]
  rw [show (after g m (p.write u v) w r).st.d.dval d = some (.ok v') from e2]; rfl

end SvelteReactivity.Pkg06Props05
