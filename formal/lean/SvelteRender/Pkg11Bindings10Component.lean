/-
  Annex D.6 (SvelteRender), work package 11-bindings-10: bindings on components.

  Requirement ids: bind.component.get, bind.component.set, bind.component.function, bind.component.dynamic, bind.component.precedence.

  The theorems are about every state `s` that a page reaches (`Page.run`), after any operations, which may have changed the component any number of
  times. `BoundProp p s k d t` says that the current instance declares the property `d`, its prop number `k`, with `$bindable`, and that the component element
  has the directive `bind:d.key={t}`. A part of the code of the child is any program of the machine that uses `q.ref.read` and `q.write`, and "in every
  state" is: for every state of the machine, every reader (an event handler, an effect, or a derived) and every record of its reads.

  Clause references: sec-bind-component-props, sec-bindingaccessors, sec-component-props-layers, sec-createcomponentprops, sec-instantiatecomponentelement.
-/
import SvelteRender.Pkg11Bindings10Inv

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg11Bindings10

open SvelteReactivity (Sig Dep)
open SvelteReactivity.Values SvelteReactivity.Pkg06Props04
open SvelteReactivity.Pkg05DerivedEffects02 hiding round
open SvelteReactivity.Pkg06Props05 (typeError assignC PRef Binding initRef after set_run)

variable {P : Type} [DecidableEq P]

/-! ### bind.component.precedence -/

/-- **A directive wins over the spread attributes** (bind.component.precedence). The items `pre` and `post` before and after the directive are any
  attributes, spread attributes and directives for other props. In every state, with any programs of the spread expressions: [[Get]] of the prop is the getter of the
  directive and evaluates no spread expression, [[Set]] is its setter, and the prop is bound (sec-props-conventions). -/
theorem precedence (K : JV P → String) (u : P) (pre post : List (Item P)) (n : String) (t : Target P) (hpost : ∀ x ∈ post, x.NoBind n) :
    let O := propsObj K (pre ++ .bind n t :: post)
    O.get u n = (t.accessors K).get ∧ (∀ v, SvelteReactivity.Pkg06Props05.PropsObj.set u O n v = (t.accessors K).set v) ∧
      ∀ N up m st r, isBound N up m u O n st r = (.ok true, st, r) := by
  obtain ⟨ls, ds, h1, h2⟩ := bound_layer K pre post n t hpost
  dsimp only
  rw [h1]
  refine ⟨?_, fun v => ?_, fun N up m st r => ?_⟩
  · simp [PropsObj.get, getL, h2, Def.read]
  · exact SvelteReactivity.Pkg06Props05.set_accessor u ls ds n _ _ h2 v
  · simp [isBound, boundL, h2]

/-! ### Bound props of the current instance -/

/-- In the state `s`, the prop number `k` of the current instance is `d`, declared with `$bindable`, and the component element binds it to `t`. -/
def BoundProp (p : Page P) (s : PSt P) (k : Nat) (d : Decl' P) (t : Target P) : Prop :=
  ∃ c i C, p.comp = some c ∧ s.cur = some i ∧ c.table i.comp = some C ∧ C.decls[k]? = some d ∧ d.bindable = true ∧ Binds c.items d.key t

/-- In the state `s`, the prop number `k` of the current instance is `d`, declared with or without `$bindable`, and the component element has the directive `bind:d.key={t}`. -/
def Passed (p : Page P) (s : PSt P) (k : Nat) (d : Decl' P) (t : Target P) : Prop :=
  ∃ c i C, p.comp = some c ∧ s.cur = some i ∧ c.table i.comp = some C ∧ C.decls[k]? = some d ∧ Binds c.items d.key t

omit [DecidableEq P] in
theorem BoundProp.passed {p : Page P} {s : PSt P} {k : Nat} {d : Decl' P} {t : Target P} (h : BoundProp p s k d t) : Passed p s k d t :=
  let ⟨c, i, C, h1, h2, h3, h4, _, h6⟩ := h
  ⟨c, i, C, h1, h2, h3, h4, h6⟩

/-- What the child has for a bound prop: a reference whose read is [[Get]] of the directive, then the fallback for `undefined` (step 3 of sec-propvalue), and
  whose assignment is [[Set]] of the directive, once, with the value `v` of the expression. -/
theorem bound_prop {p : Page P} {s : PSt P} (h : PInv p s) {k : Nat} {d : Decl' P} {t : Target P} (hb : BoundProp p s k d t) :
    ∃ q : PRef P, (∀ f, s.onProp k f = f q) ∧ q.ref.fallback = d.fallback ∧ q.ref.loc = none ∧ q.ref.get p.u = (t.accessors p.K).get ∧
      q.ref.read p.u = (t.accessors p.K).get.andThen q.ref.orFallback ∧ ∀ v, q.write p.u v = ((t.accessors p.K).set v).andThen (fun _ => .ret v) := by
  obtain ⟨c, i, C, hc, hi, hC, hd, hbd, pre, post, hit, hpost⟩ := hb
  obtain ⟨c', hc', C', hC', hl, hm⟩ := h.made i hi
  rw [hc] at hc'; cases hc'
  rw [hC] at hC'; cases hC'
  have hk : k < i.refs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hd).1
  have hq : i.refs[k]? = some i.refs[k] := List.getElem?_eq_getElem hk
  obtain ⟨g, R, st, hg, e, h1, h2, h3, h4⟩ := hm k d _ hd hq
  obtain ⟨ls, ds, h5, h6⟩ := bound_layer p.K pre post d.key t hpost
  obtain ⟨g1, g2, _⟩ := precedence p.K p.u pre post d.key t hpost
  rw [← hit] at h5 g1 g2
  obtain ⟨a1, a2, _⟩ := SvelteReactivity.Pkg06Props05.bound_write (g := g) (u := p.u) (R := R) ls ds (h1.trans h5) (h2 ▸ h6) (h3.trans hbd) d.written .effect st {}
  rw [← e] at a1 a2
  have hrf : i.refs[k].ref.props = propsObj p.K c.items ∧ i.refs[k].ref.key = d.key ∧ i.refs[k].ref.fallback = d.fallback := by
    rw [e]; exact ⟨h1, h2, h4⟩
  have hget : i.refs[k].ref.get p.u = (t.accessors p.K).get := by unfold Ref.get; rw [hrf.1, hrf.2.1]; exact g1
  refine ⟨i.refs[k], fun f => by simp [PSt.onProp, hi, hq], hrf.2.2, a2, hget, ?_, fun v => ?_⟩
  · unfold Ref.read Ref.value; rw [a2, hget]
  · unfold PRef.write; rw [a1, hrf.1, hrf.2.1, g2]; rfl

/-- The same for the reads of a prop that the child does not assign, whether it is declared with `$bindable` or not: a reference without [[Local]], whose read is [[Get]] of the directive, then the fallback for `undefined`. -/
theorem passed_prop {p : Page P} {s : PSt P} (h : PInv p s) {k : Nat} {d : Decl' P} {t : Target P} (hb : Passed p s k d t) (hw : d.written = false) :
    ∃ q : PRef P, (∀ f, s.onProp k f = f q) ∧ q.ref.fallback = d.fallback ∧ q.ref.loc = none ∧ q.ref.get p.u = (t.accessors p.K).get ∧
      q.ref.read p.u = (t.accessors p.K).get.andThen q.ref.orFallback := by
  obtain ⟨c, i, C, hc, hi, hC, hd, pre, post, hit, hpost⟩ := hb
  obtain ⟨c', hc', C', hC', hl, hm⟩ := h.made i hi
  rw [hc] at hc'; cases hc'
  rw [hC] at hC'; cases hC'
  have hk : k < i.refs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hd).1
  have hq : i.refs[k]? = some i.refs[k] := List.getElem?_eq_getElem hk
  obtain ⟨g, R, st, hg, e, h1, h2, h3, h4⟩ := hm k d _ hd hq
  obtain ⟨g1, _, _⟩ := precedence p.K p.u pre post d.key t hpost
  rw [← hit] at g1
  have hloc : i.refs[k].ref.loc = none := by
    rw [e, hw]
    have : (initProp g.N (upd g) .effect p.u R false st {}).isLocal = false := by
      unfold initProp; dsimp only; split
      · rfl
      · unfold initRest; dsimp only; split
        · rfl
        · split
          · split
            · rfl
            · split <;> simp
          · simp
    simp [initRef, Ref.after, this]
  have hrf : i.refs[k].ref.props = propsObj p.K c.items ∧ i.refs[k].ref.key = d.key ∧ i.refs[k].ref.fallback = d.fallback := by
    rw [e]; exact ⟨h1, h2, h4⟩
  have hget : i.refs[k].ref.get p.u = (t.accessors p.K).get := by unfold Ref.get; rw [hrf.1, hrf.2.1]; exact g1
  exact ⟨i.refs[k], fun f => by simp [PSt.onProp, hi, hq], hrf.2.2, hloc, hget, by unfold Ref.read Ref.value; rw [hloc, hget]⟩

/-! ### bind.component.get -/

/-- The read of a prop whose reference has no [[Local]] and the [[Get]] of the directive. -/
theorem read_place {p : Page P} {s : PSt P} {k : Nat} {d : Decl' P} {t : Target P} (g : Graph P)
    (hq : ∃ q : PRef P, (∀ f, s.onProp k f = f q) ∧ q.ref.fallback = d.fallback ∧ q.ref.loc = none ∧ q.ref.get p.u = (t.accessors p.K).get ∧
      q.ref.read p.u = (t.accessors p.K).get.andThen q.ref.orFallback) :
    let B := t.accessors p.K
    let read := s.onProp k (fun q => q.ref.read p.u)
    ∀ (m : Mode) (st : St P) (r : Run P),
      let o := exec g.N (upd g) m read st r
      let e := exec g.N (upd g) m B.get st r
      (∀ v, e.res = .ok v → v ≠ .undef ∨ d.fallback = none → o = e) ∧ (∀ x, e.res = .error x → o = e) ∧
      (m ≠ .none → ∀ x ∈ treads g.N (upd g) m B.get st r, ∀ next : JV P → Code P,
        ∃ dp ∈ (exec g.N (upd g) m (read.andThen next) st r).run.acc, dp.sig = x) := by
  intro B read m st r o e
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := hq
  have hr : read = q.ref.read p.u := h1 _
  have ho : o = exec g.N (upd g) m (B.get.andThen q.ref.orFallback) st r := by simp only [o, hr, h5, B]
  refine ⟨fun v hv hne => ?_, fun x hx => ?_, fun hm x hx next => ?_⟩
  · rw [ho, exec_andThen_ok hv]
    have hc : exec g.N (upd g) m (q.ref.orFallback v) e.st e.run = ⟨e.st, .ok v, e.run⟩ := by
      unfold Ref.orFallback
      by_cases hu : v = .undef
      · have : q.ref.fallback.isSome = false := by
          rcases hne with hne | hne
          · exact absurd hu hne
          · rw [h2, hne]; rfl
        subst hu; simp [this, exec]
      · simp [hu, exec]
    rw [show exec g.N (upd g) m (q.ref.orFallback v) (exec g.N (upd g) m B.get st r).st (exec g.N (upd g) m B.get st r).run = _ from hc, ← hv]
  · rw [ho, exec_andThen, show (exec g.N (upd g) m B.get st r).res = _ from hx]
  · rw [hr]
    exact getter_recorded g.N (upd g) hm h3 next st r x (by rw [h4]; exact hx)

/-- **A read of a bound prop evaluates the binding expression, or calls the getter, at the time of the read** (bind.component.get, bind.component.function). `B.get` is the evaluation of the
  expression of the directive in the parent, or the function of the parent, with everything that it does. In every state `st` and for every reader, the read by the child runs it once, there:
  * if it gives a value, the read gives this value, with the state and the records that `B.get` leaves (for `undefined`: if the prop has no fallback, step 3 of sec-propvalue);
  * if it throws, the read throws the same, with the state that `B.get` leaves;
  * in an effect or a derived of the child, with any code after the read, every signal that `B.get` reads becomes a dependency. -/
theorem component_get {p : Page P} {s : PSt P} (h : PInv p s) {k : Nat} {d : Decl' P} {t : Target P} (hb : BoundProp p s k d t) (g : Graph P) :
    let B := t.accessors p.K
    let read := s.onProp k (fun q => q.ref.read p.u)
    ∀ (m : Mode) (st : St P) (r : Run P),
      let o := exec g.N (upd g) m read st r
      let e := exec g.N (upd g) m B.get st r
      (∀ v, e.res = .ok v → v ≠ .undef ∨ d.fallback = none → o = e) ∧ (∀ x, e.res = .error x → o = e) ∧
      (m ≠ .none → ∀ x ∈ treads g.N (upd g) m B.get st r, ∀ next : JV P → Code P,
        ∃ dp ∈ (exec g.N (upd g) m (read.andThen next) st r).run.acc, dp.sig = x) := by
  obtain ⟨q, h1, h2, h3, h4, h5, _⟩ := bound_prop h hb
  exact read_place g ⟨q, h1, h2, h3, h4, h5⟩

/-- **The same without `$bindable`** (bind.component.get): a prop that the child does not assign, declared in any way. (For a prop that the child assigns and that is not declared with `$bindable`, a read is that of [[Local]], see bindable.not-bindable.) -/
theorem component_get_unassigned {p : Page P} {s : PSt P} (h : PInv p s) {k : Nat} {d : Decl' P} {t : Target P} (hb : Passed p s k d t) (hw : d.written = false) (g : Graph P) :
    let B := t.accessors p.K
    let read := s.onProp k (fun q => q.ref.read p.u)
    ∀ (m : Mode) (st : St P) (r : Run P),
      let o := exec g.N (upd g) m read st r
      let e := exec g.N (upd g) m B.get st r
      (∀ v, e.res = .ok v → v ≠ .undef ∨ d.fallback = none → o = e) ∧ (∀ x, e.res = .error x → o = e) ∧
      (m ≠ .none → ∀ x ∈ treads g.N (upd g) m B.get st r, ∀ next : JV P → Code P,
        ∃ dp ∈ (exec g.N (upd g) m (read.andThen next) st r).run.acc, dp.sig = x) := by
  exact read_place g (passed_prop h hb hw)

/-- **The child runs again when such a signal changes** (bind.component.get): the effect number `e` of a graph runs any code `pre`, then reads the bound prop, then runs any code. It ran in the state `w`, and
  the evaluation of the binding expression read the source `i`. In a later state `w1`, in which the effect did not run again, `i` has a newer version. Then the next flush runs the effect. -/
theorem component_get_reruns {p : Page P} {s : PSt P} (h : PInv p s) {k : Nat} {d : Decl' P} {t : Target P} (hb : BoundProp p s k d t) (g : Graph P) {e : Nat} {w w1 : W P} (hw : WInv g.N (runE g e w))
    (hw1 : WInv g.N w1) (he : e < g.nEff) {pre : Code P} {next : JV P → JV P → Code P} (heff : g.eff e = pre.andThen (fun x => (s.onProp k (fun q => q.ref.read p.u)).andThen (next x)))
    {x : JV P} (hx : (exec g.N (upd g) .effect pre w.st {}).res = .ok x) {i : Nat}
    (hs : .src i ∈ treads g.N (upd g) .effect (t.accessors p.K).get (exec g.N (upd g) .effect pre w.st {}).st (exec g.N (upd g) .effect pre w.st {}).run)
    (h1 : w1.edeps e = (runE g e w).edeps e) (h2 : (runE g e w).st.d.sver i < w1.st.d.sver i) (n : Nat) : w1.eruns e < (flush g (n + 1) w1).eruns e := by
  refine source_change_runs g hw hw1 he ?_ h1 h2 n
  rw [runE_deps, heff, exec_andThen_ok hx]
  exact (component_get h hb g .effect _ _).2.2 (by simp) _ hs _

/-! ### bind.component.set, bind.component.function -/

/-- **An assignment of a bound prop calls [[Set]] of the directive with the assigned value** (bind.component.set, bind.component.function): `B.set v` is the assignment `expression = v` in the parent, or the call `setter(v)`.
  In every state, also while the instance script of the child runs, the assignment by the child does what `B.set v` does, once and nothing else, and its value is `v`; if that throws, the assignment throws
  the same. After it, the child reads what `B.get` gives in the state that `B.set v` left, whatever that is. -/
theorem component_set {p : Page P} {s : PSt P} (h : PInv p s) {k : Nat} {d : Decl' P} {t : Target P} (hb : BoundProp p s k d t) (g : Graph P) (v : JV P) :
    let B := t.accessors p.K
    let write := s.onProp k (fun q => q.write p.u v)
    ∀ (m : Mode) (st : St P) (r : Run P),
      let o := exec g.N (upd g) m write st r
      let e := exec g.N (upd g) m (B.set v) st r
      o.st = e.st ∧ o.run = e.run ∧ (∀ x, e.res = .ok x → o.res = .ok v) ∧ (∀ x, e.res = .error x → o.res = .error x) ∧
      ∀ (m' : Mode) (r' : Run P) (x : JV P), (exec g.N (upd g) m' B.get e.st r').res = .ok x → x ≠ .undef ∨ d.fallback = none →
        (exec g.N (upd g) m' (s.onProp k (fun q => q.ref.read p.u)) o.st r').res = .ok x := by
  intro B write m st r o e
  obtain ⟨q, h1, _, _, _, _, h6⟩ := bound_prop h hb
  have ho : o = exec g.N (upd g) m ((B.set v).andThen (fun _ => .ret v)) st r := by simp only [o, write, h1, h6, B]
  have hst : o.st = e.st := by rw [ho, exec_andThen]; split <;> rfl
  refine ⟨hst, by rw [ho, exec_andThen]; split <;> rfl, fun x hx => ?_, fun x hx => ?_, fun m' r' x hx hne => ?_⟩
  · rw [ho, exec_andThen_ok (show (exec g.N (upd g) m (B.set v) st r).res = _ from hx)]; rfl
  · rw [ho, exec_andThen, show (exec g.N (upd g) m (B.set v) st r).res = _ from hx]; exact hx
  · rw [hst, (component_get h hb g m' e.st r').1 x hx hne]; exact hx

/-- **`bind:n={x}` for a state variable `x` of the parent** (bind.component.set): in every state, after the child assigned `v` in an event handler, an effect or its instance script, the variable of the parent holds `v` (after CreateStateProxy; or the strictly
  equal value that it had) and, if that is not strictly equal to the old value, has a newer version; the parent and the child read it, before any flush; no other state variable changed. -/
theorem component_set_variable {p : Page P} {s : PSt P} (h : PInv p s) {k : Nat} {d : Decl' P} {i : Nat} (hb : BoundProp p s k d (.expr (.var i))) (g : Graph P) (v : JV P) {m : Mode} (hm : m.isDer = false)
    {st : St P} (r : Run P) (hi : Inv g.N st) (hn : i < st.nsrc) :
    let o := exec g.N (upd g) m (s.onProp k (fun q => q.write p.u v)) st r
    let new := (proxify v st r).2.1
    o.res = .ok v ∧ Eqv g.N (o.st.d.sval i) new ∧
    (∀ m' r', (exec g.N (upd g) m' ((Expr.var i).get p.K) o.st r').res = .ok (o.st.d.sval i) ∧
      (o.st.d.sval i ≠ .undef ∨ d.fallback = none → (exec g.N (upd g) m' (s.onProp k (fun q => q.ref.read p.u)) o.st r').res = .ok (o.st.d.sval i))) ∧
    (jsEq g.N.toPrimOracle new (st.d.sval i) = false → st.d.sver i < o.st.d.sver i) ∧
    (∀ j, j < st.nsrc → j ≠ i → o.st.d.sval j = st.d.sval j ∧ o.st.d.sver j = st.d.sver j) := by
  intro o new
  obtain ⟨a1, _, a3, _, a5⟩ := component_set h hb g v m st r
  obtain ⟨b1, b2, b3, b4⟩ := set_run g hm r hi hn v
  have a1 : o.st = _ := a1
  have hget : ∀ m' r', (exec g.N (upd g) m' ((Expr.var i).get p.K) o.st r').res = .ok (o.st.d.sval i) := fun m' r' => by
    simp only [Expr.get, exec_getC]; rfl
  refine ⟨a3 _ b1, by rw [a1]; exact b2, fun m' r' => ⟨hget m' r', fun hne => a5 m' r' _ (by rw [← a1]; exact hget m' r') hne⟩, fun hj => ?_, fun j hj hne => ?_⟩
  · rw [a1]; exact (b3 hj).2
  · rw [a1]; exact b4 j hj hne

/-! ### Readers -/

theorem outside_eff (g : Graph P) (c : Code P) (w : W P) :
    (outside g c w).edeps = w.edeps ∧ (outside g c w).eruns = w.eruns ∧ (outside g c w).eran = w.eran := ⟨rfl, rfl, rfl⟩

theorem leave_eff (p : Page P) (nul : JV P) (c : CompEl P) (old : Option (Inst P)) (s : PSt P) :
    (leave p nul c old s).w.edeps = s.w.edeps ∧ (leave p nul c old s).w.eruns = s.w.eruns := by
  unfold leave; split <;> exact ⟨rfl, rfl⟩

/-- The component element keeps the records of the effects of the page, and those of its own effects unless the component changes. -/
theorem showComp_eff (p : Page P) (nul : JV P) (s : PSt P) {e : Nat} (he : e < p.pageEffs.length ∨ upToDate p s = true) :
    (showComp p nul s).w.edeps e = s.w.edeps e ∧ (showComp p nul s).w.eruns e = s.w.eruns e ∧ (upToDate p s = true → (showComp p nul s).cur = s.cur) := by
  have hm : ∀ (c : CompEl P) (C : Comp P) (s : PSt P), e < p.pageEffs.length → (mounted p c C s).edeps e = s.w.edeps e ∧ (mounted p c C s).eruns e = s.w.eruns e := by
    intro c C s h
    have : ¬ p.pageEffs.length ≤ e := by omega
    simp [mounted, renew, this]
  unfold showComp
  split
  · rename_i c hc
    unfold switch
    dsimp only
    split
    · exact ⟨rfl, rfl, fun _ => rfl⟩
    · rename_i v hv
      have hu : upToDate p s = shows p.N c s.cur v := by unfold upToDate; simp [hc, hv]
      split
      · exact ⟨rfl, rfl, fun _ => rfl⟩
      · rename_i hs
        rw [hu] at he
        have he := he.resolve_right hs
        rw [hu]
        refine ⟨?_, ?_, fun h => absurd h hs⟩
        · unfold create
          rw [(leave_eff ..).1]
          split
          · rename_i C _
            unfold mountInst; split
            · split
              · exact (hm c C { s with w := { s.w with st := (evalWhich p c s).st } } he).1
              · exact (hm c C { s with w := { s.w with st := (evalWhich p c s).st } } he).1
            · rfl
          · rfl
        · unfold create
          rw [(leave_eff ..).2]
          split
          · rename_i C _
            unfold mountInst; split
            · split
              · exact (hm c C { s with w := { s.w with st := (evalWhich p c s).st } } he).2
              · exact (hm c C { s with w := { s.w with st := (evalWhich p c s).st } } he).2
            · rfl
          · rfl
  · exact ⟨rfl, rfl, fun _ => rfl⟩

theorem eruns_mono {N : Ora P} {g : Graph P} (hg : g.N = N) (n : Nat) {w : W P} (hw : WInv N w) (e : Nat) : w.eruns e ≤ (flush g n w).eruns e := by
  subst hg
  rcases (flush_ok g n hw).2.eff e with ⟨h, _⟩ | ⟨h, _⟩
  · exact Nat.le_of_eq h.symm
  · exact Nat.le_of_lt h

theorem flushP_mono (p : Page P) (nul : JV P) {e : Nat} (he : e < p.pageEffs.length) : ∀ (n : Nat) (s : PSt P), PInv p s → s.w.eruns e ≤ (s.flush p nul n).w.eruns e
  | 0, _, _ => Nat.le_refl _
  | n + 1, s, h => by
    have h1 : s.w.eruns e ≤ (round p nul s).w.eruns e := by
      rw [← (showComp_eff p nul s (.inl he)).2.1]
      exact eruns_mono (graph_N p _) 100 (showComp_adv p nul s h).1.winv e
    unfold PSt.flush
    split
    · exact h1
    · exact Nat.le_trans h1 (flushP_mono p nul he n _ (round_adv p nul s h).1)

/-- **Every other reader observes the assignment** (bind.component.set): `s` is a state of a page, and the operation `o`, for example an assignment of the bound prop by the child, or an event of a bound element, gave the source `i` a newer
  version. Then the first round of the next flush runs every effect that had read `i`: those of the page (of the parent, and the binding effects of its elements), and those of the current instance, unless the component changes. -/
theorem readers_round (p : Page P) (nul : JV P) {s : PSt P} (h : PInv p s) {o : POp P} (ho : o ≠ .flush) {i : Nat} (hv : s.w.st.d.sver i < (s.step p nul o).w.st.d.sver i) {e : Nat}
    (he : e < p.pageEffs.length ∨ e < (s.graph p).nEff ∧ upToDate p (s.step p nul o) = true) (hd : ∃ dp ∈ s.w.edeps e, dp.sig = .src i) :
    (s.step p nul o).w.eruns e < (round p nul (s.step p nul o)).w.eruns e := by
  have h1 := (step_adv p nul s o h).1
  have hr : (s.step p nul o).w.edeps = s.w.edeps ∧ (s.step p nul o).cur = s.cur := by cases o <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl ho
  obtain ⟨a1, a2, a3⟩ := showComp_eff p nul (s.step p nul o) (he.imp id And.right)
  obtain ⟨b1, b2⟩ := showComp_adv p nul _ h1
  have hlen : e < ((showComp p nul (s.step p nul o)).graph p).nEff := by
    rcases he with he | ⟨he, hu⟩
    · unfold PSt.graph Page.graph; split <;> simp only [List.length_append] <;> omega
    · unfold PSt.graph; rw [a3 hu, hr.2]; exact he
  have hv2 : s.w.st.d.sver i < (showComp p nul (s.step p nul o)).w.st.d.sver i := Nat.lt_of_lt_of_le hv (b2.grows.ver (.src i))
  have key := source_change_runs ((showComp p nul (s.step p nul o)).graph p) (w := s.w) (w1 := (showComp p nul (s.step p nul o)).w) (by rw [graph_N]; exact h.winv)
    (by rw [graph_N]; exact b1.winv) hlen hd (by rw [a1, hr.1]) hv2 99
  rw [a2] at key
  exact key

/-- The same for a whole flush and the effects of the page (bind.component.set). -/
theorem readers_run (p : Page P) (nul : JV P) {s : PSt P} (h : PInv p s) {o : POp P} (ho : o ≠ .flush) {i : Nat} (hv : s.w.st.d.sver i < (s.step p nul o).w.st.d.sver i) {e : Nat}
    (he : e < p.pageEffs.length) (hd : ∃ dp ∈ s.w.edeps e, dp.sig = .src i) : (s.step p nul o).w.eruns e < ((s.step p nul o).flush p nul 20).w.eruns e := by
  have key := readers_round p nul h ho hv (.inl he) hd
  unfold PSt.flush
  split
  · exact key
  · exact Nat.lt_of_lt_of_le key (flushP_mono p nul he 19 _ (round_adv p nul _ (step_adv p nul s o h).1).1)

/-- **A function binding on a component** (bind.component.function): `bind:n={g, f}`, with any functions. The child assigns `v` in an event handler: the state of the page after it is the one that the call `f(v)` leaves, so the state of the parent changes only as
  `f` changes it; no effect has run, and the instance is the same. A read by the child, in every state, is a call of `g`, with its value and all that it does (`component_get`). -/
theorem component_function (p : Page P) (nul : JV P) {s : PSt P} (h : PInv p s) {k : Nat} {d : Decl' P} {get : Code P} {f : JV P → Code P} (hb : BoundProp p s k d (.fn (some get) f)) (v : JV P) :
    let s1 := s.step p nul (.child k v)
    s1.w = { s.w with st := (exec p.N (upd (s.graph p)) .none (f v) s.w.st {}).st } ∧ s1.cur = s.cur ∧
    ∀ (m : Mode) (st : St P) (r : Run P) (x : JV P), (exec p.N (upd (s.graph p)) m get st r).res = .ok x → x ≠ .undef ∨ d.fallback = none →
      exec p.N (upd (s.graph p)) m (s.onProp k (fun q => q.ref.read p.u)) st r = exec p.N (upd (s.graph p)) m get st r := by
  intro s1
  have h1 := (component_set h hb (s.graph p) v .none s.w.st {}).1
  have h2 := fun m st r => (component_get h hb (s.graph p) m st r).1
  rw [graph_N] at h1
  refine ⟨?_, rfl, fun m st r x hx hne => ?_⟩
  · show ({ s.w with st := (exec (s.graph p).N (upd (s.graph p)) .none _ s.w.st {}).st } : W P) = _
    rw [graph_N]
    exact congrArg (fun st => ({ s.w with st := st } : W P)) h1
  · have := h2 m st r x (by rw [graph_N]; exact hx) hne
    rwa [graph_N] at this

/-! ### bind.component.dynamic -/

/-- Whether the flush ended within `n` rounds: a round after which the component is the one that its expression gives. -/
def flushEnds (p : Page P) (nul : JV P) : Nat → PSt P → Bool
  | 0, _ => false
  | n + 1, s => upToDate p (round p nul s) || flushEnds p nul n (round p nul s)

theorem flush_upToDate (p : Page P) (nul : JV P) : ∀ (n : Nat) (s : PSt P), flushEnds p nul n s = true → upToDate p (s.flush p nul n) = true
  | 0, _, h => by simp [flushEnds] at h
  | n + 1, s, h => by
    unfold flushEnds at h
    unfold PSt.flush
    split
    · assumption
    · rename_i hn
      simp only [hn, Bool.false_or] at h
      exact flush_upToDate p nul n _ h

/-- **After a change of the component, the new instance reads and assigns the same binding expressions** (bind.component.dynamic). `s` and `s'` are two states of the page, for example before and after flushes that changed the component any number of
  times; the current instances may be of different components, with the props `d` and `d'` of the same name, at any place of their patterns, declared bindable. In every state of the machine, an assignment by the one and by the other has the same outcome, that of [[Set]] of the
  directive; and a read by either is [[Get]] of the directive. -/
theorem same_place {p : Page P} {s s' : PSt P} (h : PInv p s) (h' : PInv p s') {k k' : Nat} {d d' : Decl' P} {t : Target P} (hb : BoundProp p s k d t) (hb' : BoundProp p s' k' d' t) (g : Graph P) (m : Mode)
    (st : St P) (r : Run P) :
    (∀ v, exec g.N (upd g) m (s'.onProp k' (fun q => q.write p.u v)) st r = exec g.N (upd g) m (s.onProp k (fun q => q.write p.u v)) st r) ∧
    ∀ x, (exec g.N (upd g) m (t.accessors p.K).get st r).res = .ok x → (x ≠ .undef ∨ d.fallback = none ∧ d'.fallback = none) →
      exec g.N (upd g) m (s'.onProp k' (fun q => q.ref.read p.u)) st r = exec g.N (upd g) m (t.accessors p.K).get st r ∧
      exec g.N (upd g) m (s.onProp k (fun q => q.ref.read p.u)) st r = exec g.N (upd g) m (t.accessors p.K).get st r := by
  obtain ⟨q, a1, _, _, _, _, a6⟩ := bound_prop h hb
  obtain ⟨q', b1, _, _, _, _, b6⟩ := bound_prop h' hb'
  refine ⟨fun v => by rw [a1, b1, a6, b6], fun x hx hne => ⟨?_, ?_⟩⟩
  · exact (component_get h' hb' g m st r).1 x hx (hne.imp id And.right)
  · exact (component_get h hb g m st r).1 x hx (hne.imp id And.left)

/-- **The instance is the current one** (bind.component.dynamic): after the creation of the page and any operations, and a flush that ended, the component element shows an instance of the component that its expression gives in that state (or nothing, if the value is no component). For
  every property that the component declares and that a directive of the element binds, this instance has the prop with the target of the directive (`component_get_unassigned`), and bound to it if it is declared with `$bindable` (`component_get`, `component_set`, `same_place`). -/
theorem current_instance (p : Page P) (nul : JV P) {c : CompEl P} (hc : p.comp = some c) (ops : List (POp P)) (hend : flushEnds p nul 20 (p.run nul ops) = true) :
    let s := (p.run nul ops).flush p nul 20
    PInv p s ∧ ∀ v, (evalWhich p c s).res = .ok v →
      match s.cur with
      | none => c.table v = none
      | some i => jsEq p.N.toPrimOracle v i.comp = true ∧
        ∃ C, c.table i.comp = some C ∧ ∀ (k : Nat) (d : Decl' P) (t : Target P), C.decls[k]? = some d → Binds c.items d.key t →
          Passed p s k d t ∧ (d.bindable = true → BoundProp p s k d t) := by
  intro s
  have h1 : PInv p s := (flushP_adv p nul 20 _ (run_ok p nul ops).1).1
  refine ⟨h1, fun v hv => ?_⟩
  have h2 : upToDate p s = true := flush_upToDate p nul 20 _ hend
  unfold upToDate at h2
  simp only [hc, hv, shows] at h2
  cases hi : s.cur with
  | none => rw [hi] at h2; simpa using h2
  | some i =>
    rw [hi] at h2
    obtain ⟨c', hc', C, hC, _⟩ := h1.made i hi
    rw [hc] at hc'; cases hc'
    exact ⟨h2, C, hC, fun k d t hd hB => ⟨⟨c, i, C, hc, hi, hC, hd, hB⟩, fun hb => ⟨c, i, C, hc, hi, hC, hd, hb, hB⟩⟩⟩

/-- An object is strictly equal to itself only. -/
theorem jsEq_obj (N : Ora P) (a : Nat) (v : JV P) (h : jsEq N.toPrimOracle (.obj a) v = true) : v = .obj a := by
  cases v with
  | obj b => simp only [jsEq, decide_eq_true_eq] at h; rw [h]
  | _ => simp [jsEq] at h

/-- **`bind:this` assigns the new instance** (bind.component.dynamic, bind.this.component): the component expression gives another component `v`, whose instance is created. In the state after that, the current instance is one of `v`, and:
  * for any target of `bind:this`, [[Set]] was performed with the new instance (once, unless the bound value was this object already), after the props were initialized, and then the old instance left (which assigns null only if the place still has the old one);
  * for a state variable, it holds the new instance. -/
theorem bind_this_new (p : Page P) (nul : JV P) {c : CompEl P} {s : PSt P} (h : PInv p s) {t : Target P} (ht : c.this = some t) {v : JV P} {C : Comp P} (hC : c.table v = some C)
    (hok : (newInit p c C s).2.2 = true) :
    let s1 := create p nul c v s
    ∃ i, s1.cur = some i ∧ i.comp = v ∧ (∀ old, s.cur = some old → old.self ≠ i.self) ∧
      (∀ x, let e := exec p.N (upd (p.graph (newRefs p c C s) [])) .none (t.accessors p.K).get (mounted p c C s).st {}
        e.res = .ok x → x ≠ i.self → ∃ w, w.st = (exec p.N (upd (p.graph (newRefs p c C s) [])) .none ((t.accessors p.K).set i.self) e.st e.run).st ∧
          s1 = leave p nul c s.cur ⟨w, s.next + 2 * C.decls.length, some i⟩) ∧
      (∀ j, t = .expr (.var j) → j < s.w.st.nsrc → s1.w.st.d.sval j = i.self) := by
  intro s1
  let i := newInst p c v C s
  let G := p.graph (newRefs p c C s) []
  let wt := outside G (bindThis (t.accessors p.K) i.self) (mounted p c C s)
  have e1 : s1 = leave p nul c s.cur ⟨wt, s.next + 2 * C.decls.length, some i⟩ := by
    simp only [s1, create, hC, mountInst, hok, ite_true, ht]; rfl
  obtain ⟨hs1, hs2⟩ := mounted_self p c v C s
  obtain ⟨hm1, hm2⟩ := mounted_adv p c C s h.winv
  have hlt : ∀ old, s.cur = some old → ∃ a, old.self = .obj a ∧ a < (newInit p c C s).2.1.heap.length := by
    intro old ho
    obtain ⟨a, x, ha, hx⟩ := h.self old ho
    obtain ⟨y, hy, _⟩ := (newInit_ok p c C s h.winv.st).2.grows.heap a x hx
    exact ⟨a, ha, (List.getElem?_eq_some_iff.mp hy).1⟩
  have hne : ∀ old, s.cur = some old → old.self ≠ i.self := by
    intro old ho e
    obtain ⟨a, ha, hl⟩ := hlt old ho
    rw [ha, show i.self = _ from hs1] at e
    injection e with e
    omega
  refine ⟨i, by rw [e1]; unfold leave; split <;> rfl, rfl, hne, fun x => ?_, fun j hj hn => ?_⟩
  · intro e hx hxi
    refine ⟨wt, ?_, e1⟩
    show (exec G.N (upd G) .none (bindThis (t.accessors p.K) i.self) (mounted p c C s).st {}).st = _
    unfold bindThis
    rw [exec_andThen_ok (show (exec G.N (upd G) .none (t.accessors p.K).get (mounted p c C s).st {}).res = _ from hx)]
    simp only [hxi, ite_false]; rfl
  · subst hj
    have hj' : j < (mounted p c C s).st.nsrc := Nat.lt_of_lt_of_le hn hm2.grows.nsrc
    have hpr : ∀ r, proxify i.self (mounted p c C s).st r = ((mounted p c C s).st, i.self, r) := by
      intro r
      rw [show i.self = _ from hs1]; unfold proxify; dsimp only; rw [hs2]
    have h3 : wt.st.d.sval j = i.self := by
      show (exec G.N (upd G) .none (bindThis ⟨getC (.src j), fun v => .act (.set j v) Code.done⟩ i.self) (mounted p c C s).st {}).st.d.sval j = _
      unfold bindThis
      have hg : (exec G.N (upd G) .none (getC (.src j)) (mounted p c C s).st {}) =
          ⟨(mounted p c C s).st, .ok ((mounted p c C s).st.d.sval j), SvelteReactivity.Pkg05DerivedEffects02.note .none true (.src j) (mounted p c C s).st {}⟩ := by rw [exec_getC]; rfl
      dsimp only
      rw [exec_andThen_ok (by rw [hg]), hg]
      dsimp only
      split
      · rename_i hv; exact hv
      · obtain ⟨_, b2, _⟩ := set_run (m := .none) G rfl (SvelteReactivity.Pkg05DerivedEffects02.note .none true (.src j) (mounted p c C s).st {}) hm1.st hj' i.self
        rw [hpr] at b2
        rcases b2 with b2 | b2
        · exact b2
        · rw [show i.self = _ from hs1] at b2
          have := jsEq_obj _ _ _ b2
          rw [← hs1] at this; exact this
    rw [e1]
    unfold leave
    split
    · rename_i old t' ho ht'
      rw [ht] at ht'; cases ht'
      show (exec _ (upd _) .none (unbindThis ⟨getC (.src j), fun v => .act (.set j v) Code.done⟩ nul old.self) wt.st {}).st.d.sval j = _
      unfold unbindThis
      dsimp only
      have hg : ∀ g : Graph P, (exec g.N (upd g) .none (getC (.src j)) wt.st {}) =
          ⟨wt.st, .ok (wt.st.d.sval j), SvelteReactivity.Pkg05DerivedEffects02.note .none true (.src j) wt.st {}⟩ := fun g => by rw [exec_getC]; rfl
      rw [exec_andThen_ok (by rw [hg]), hg]
      dsimp only
      rw [h3]
      simp only [show i.self ≠ old.self from fun e => hne old ho e.symm, ite_false]
      exact h3
    · exact h3

end SvelteRender.Pkg11Bindings10
