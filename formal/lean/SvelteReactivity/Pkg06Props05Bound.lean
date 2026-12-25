/-
  Annex D.1, package 06-props-05: bound props, props objects passed to `mount`, props that are not bindable, `bind:` directives on elements,
  the heads of `for`-`in` and `for`-`of` statements, and update expressions.

  Requirement ids: bindable.bound.write, bindable.unbound.local, bindable.not-bindable, props.bound.own-setter, props.bound.state-proxy,
  props.reassign.element-binding, props.reassign.for-head, props.reassign.update-expression.

  Clause references: sec-props-conventions, sec-initializeprop, sec-writepropreference, sec-bindable-rune-client, sec-bind-component-props,
  sec-bind-directive.
-/
import SvelteReactivity.Pkg06Props05Reqs
import SvelteStatic.Pkg06Props03Warn

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props05

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg06Props04

variable {P : Type} [DecidableEq P] {g : Graph P} {n0 : Nat} {D : Nat → Bool} {u : P} {R : Ref P} {p : PRef P}

/-! ### bindable.bound.write -/

/-- The [[Set]] of a key that an accessor of the last layer defines calls its setter. -/
theorem set_accessor (u : P) (ls : List (Layer P)) (ds : List (String × Def P)) (key : String) (c : Code P) (set : JV P → Code P)
    (h : lastDef ds key = some (.accessor c set)) (v : JV P) : PropsObj.set u (.layers (ls ++ [.static ds])) key v = set v := by
  simp [PropsObj.set, setL, h]

/-- **An assignment to a prop with a setter** (step 1 of sec-writepropreference): the program `s` that the [[Set]] of the props object is runs once, with nothing
  before or after it; the expression completes with the assigned value, or throws what `s` throws. -/
theorem write_setter (N : Ora P) (up : Nat → St P → St P) (hs : p.setter = true) (m : Mode) (st : St P) (r : Run P) (v : JV P) :
    let o := exec N up m (p.write u v) st r
    let s := exec N up m (PropsObj.set u p.ref.props p.ref.key v) st r
    o.st = s.st ∧ o.run = s.run ∧ (∀ x, s.res = .ok x → o.res = .ok v) ∧ (∀ x, s.res = .error x → o.res = .error x) := by
  intro o s
  have h : o = exec N up m ((PropsObj.set u p.ref.props p.ref.key v).andThen (fun _ => .ret v)) st r := by
    simp only [o, PRef.write, hs, ite_true]
  rw [exec_andThen] at h
  split at h
  · rename_i y hy
    rw [h]; exact ⟨rfl, rfl, fun _ _ => rfl, fun x hx => by rw [show s.res = _ from hx] at hy; cases hy⟩
  · rename_i hy
    rw [h]; exact ⟨rfl, rfl, fun x hx => (by rw [show s.res = _ from hx] at hy; cases hy), fun _ hx => hx⟩

/-- **A bound prop is assigned through the setter of the parent** (bindable.bound.write). The parent passes the prop with `bind:`, whose accessor has the getter `c` and the
  setter `set` (of a state variable, a member, a store subscription, or the functions of a function binding), and the child declares it with `$bindable`.
  Then InitializeProp leaves a reference with a [[Setter]], whether or not it completes normally, and in every state, for every code that performs `name = v`, the instance script included, the assignment
  does what `set v` does, once, and nothing else. A read of the prop in any state is what the getter `c` gives, so after the assignment it is the value that the getter returns
  after the setter call, whatever the setter did with `v`. -/
theorem bound_write (ls : List (Layer P)) (ds : List (String × Def P)) {c : Code P} {set : JV P → Code P} (hP : R.props = .layers (ls ++ [.static ds]))
    (hd : lastDef ds R.key = some (.accessor c set)) (hb : R.bindable = true) (written : Bool) (m0 : Mode) (st0 : St P) (r0 : Run P) :
    let q := (initRef g m0 u R written st0 r0).1
    q.setter = true ∧ q.ref.loc = none ∧
    ∀ (m : Mode) (st : St P) (r : Run P) (v : JV P),
      let o := exec g.N (upd g) m (q.write u v) st r
      let s := exec g.N (upd g) m (set v) st r
      o.st = s.st ∧ o.run = s.run ∧ (∀ x, s.res = .ok x → o.res = .ok v) ∧ (∀ x, s.res = .error x → o.res = .error x) ∧
      ∀ (m' : Mode) (r' : Run P) (x : JV P), (exec g.N (upd g) m' c o.st r').res = .ok x → (x ≠ .undef ∨ R.fallback.isSome = false) →
        (exec g.N (upd g) m' (q.ref.read u) o.st r').res = .ok x := by
  intro q
  have h1 : q.setter = true := init_setter written (bound_read (g := g) (u := u) ls ds hP hd hb written m0 st0 r0).1
  obtain ⟨h2, h3⟩ := bound_read_after (g := g) (u := u) ls ds hP hd hb written m0 st0 r0
  refine ⟨h1, h2, fun m st r v => ?_⟩
  have h4 : PropsObj.set u q.ref.props q.ref.key v = set v := by
    show PropsObj.set u R.props R.key v = _
    rw [hP]; exact set_accessor u ls ds R.key c set hd v
  obtain ⟨a1, a2, a3, a4⟩ := write_setter (u := u) g.N (upd g) h1 m st r v
  rw [h4] at a1 a2 a3 a4
  refine ⟨a1, a2, a3, a4, fun m' r' x hx hne => ?_⟩
  obtain ⟨b1, b2⟩ := h3 m' _ r' x hx
  rcases hne with hne | hf
  · show (exec g.N (upd g) m' (Ref.read u (R.after _)) _ r').res = _
    rw [b1 hne]; exact hx
  · exact b2 hf

theorem layers_skip (u : P) (key : String) {post : List (Layer P)} (hpost : ∀ l ∈ post, Layer.Lacks u key l) :
    ∀ pre : List (Layer P), getL u key (post ++ pre) = getL u key pre ∧ (∀ v, setL u key v (post ++ pre) = setL u key v pre) ∧
      ∀ (N : Ora P) (up : Nat → St P → St P) (m : Mode) (st : St P) (r : Run P), boundL N up m u key (post ++ pre) st r = boundL N up m u key pre st r := by
  intro pre
  induction post with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  | cons l post ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hpost x (List.mem_cons_of_mem _ hx))
    have hl := hpost l (List.mem_cons_self ..)
    cases l with
    | static ds =>
      have hl : lastDef ds key = none := hl
      simp only [List.cons_append, getL, setL, boundL, hl]
      exact ⟨h1, h2, h3⟩
    | spread look =>
      have hl : look key = .ret (.prim u) := hl
      simp only [List.cons_append, getL, setL, boundL, hl, Code.andThen, ite_true, Pkg05DerivedEffects02.exec]
      exact ⟨h1, h2, h3⟩

/-- **A prop is bound by an accessor of any layer** (bindable.bound.write, sec-props-conventions): the accessor `(c, set)` is the definition of the key in a layer that is followed by layers without the key.
  A component element puts its `bind:` directives in the last layer (`bound_write`); here the accessor may also be an own one of an object that the parent spreads, `<Child {...object} x={1} />`.
  Every assignment of the bindable prop is one call of `set`, and a read of the prop gives what `c` gives. -/
theorem bound_layer (ls post : List (Layer P)) (ds : List (String × Def P)) {c : Code P} {set : JV P → Code P} (hP : R.props = .layers (ls ++ [.static ds] ++ post))
    (hpost : ∀ l ∈ post, Layer.Lacks u R.key l) (hd : lastDef ds R.key = some (.accessor c set)) (hb : R.bindable = true) (written : Bool) (m0 : Mode) (st0 : St P) (r0 : Run P) :
    let q := (initRef g m0 u R written st0 r0).1
    q.setter = true ∧ q.ref.loc = none ∧
    ∀ (m : Mode) (st : St P) (r : Run P) (v : JV P),
      let o := exec g.N (upd g) m (q.write u v) st r
      let s := exec g.N (upd g) m (set v) st r
      o.st = s.st ∧ o.run = s.run ∧ (∀ x, s.res = .ok x → o.res = .ok v) ∧ (∀ x, s.res = .error x → o.res = .error x) ∧
      ∀ (m' : Mode) (r' : Run P) (x : JV P), (exec g.N (upd g) m' c o.st r').res = .ok x → (x ≠ .undef ∨ R.fallback.isSome = false) →
        (exec g.N (upd g) m' (q.ref.read u) o.st r').res = .ok x := by
  intro q
  have hrev : (ls ++ [Layer.static ds] ++ post).reverse = post.reverse ++ (.static ds :: ls.reverse) := by simp
  obtain ⟨e1, e2, e3⟩ := layers_skip u R.key (post := post.reverse) (fun l hl => hpost l (List.mem_reverse.mp hl)) (Layer.static ds :: ls.reverse)
  have hget : R.get u = c := by
    simp only [Ref.get, hP, PropsObj.get, hrev, e1, getL, hd]; rfl
  have h0 : Begins g m0 u R st0 r0 true (makeD R.fd st0) r0 := by
    unfold Begins boundOf
    simp only [hb, ite_true, hP, isBound, hrev, e3, boundL, hd]
  have h1 : q.setter = true := init_setter written h0
  have h2 : q.ref.loc = none := by
    have h3 : (initProp g.N (upd g) m0 u R written st0 r0).isLocal = false := by
      unfold Begins at h0
      simp only [initProp, h0]
      unfold initRest
      dsimp only
      split
      · rfl
      · split
        · split
          · rfl
          · simp
        · simp
    show (R.after _).loc = none
    simp only [Ref.after, h3, Bool.false_eq_true, ite_false]
  refine ⟨h1, h2, fun m st r v => ?_⟩
  have h4 : PropsObj.set u q.ref.props q.ref.key v = set v := by
    show PropsObj.set u R.props R.key v = _
    simp only [hP, PropsObj.set, hrev, e2, setL, hd]
  obtain ⟨a1, a2, a3, a4⟩ := write_setter (u := u) g.N (upd g) h1 m st r v
  rw [h4] at a1 a2 a3 a4
  refine ⟨a1, a2, a3, a4, fun m' r' x hx hne => ?_⟩
  have hg : q.ref.get u = c := hget
  by_cases hu : x = .undef
  · subst hu
    rcases hne with hne | hf
    · exact absurd rfl hne
    · exact (fallback_used (R := q.ref) r' h2).2.1 (by rw [hg]; exact hx) hf
  · rw [read_defined _ _ _ _ _ x h2 (by rw [hg]; exact hx) hu, hg]; exact hx

/-- **Every reader of what the setter changed runs again** (bindable.bound.write), for any setter: `w1` is the state after the child assigned the prop. For every signal source `i` that has a
  newer version, each effect that read it, of the parent or of the child, runs in the next flush, and each derived that read it is evaluated by its next read; when the flush ends, every effect
  that read `i`, a variable that exists from the start, has seen the value that it has then. -/
theorem bound_write_readers {w : W P} (h : HInv g n0 D w) (hsrc : Src g w.st) {m : Mode} {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (v : JV P) :
    let w1 := after g m (p.write u v) w r
    ∀ i, w.st.d.sver i < w1.st.d.sver i →
      (∀ e n, e < g.nEff → (∃ dp ∈ w.edeps e, dp.sig = .src i) → w.eruns e < (flush g (n + 1) w1).eruns e) ∧
      (∀ j, XM.fresh w.st.d (.der j) → (∃ dp ∈ w.st.d.deps j, dp.sig = .src i) → w.st.d.runs j < (readSt g j w1.st).d.runs j) ∧
      (i < n0 → ∀ n, flushDone g n w1 = true → ∀ e, e < g.nEff → ∀ dp ∈ (flush g n w1).edeps e, dp.sig = .src i → dp.val = .ok ((flush g n w1).st.d.sval i)) := by
  intro w1 i hv
  obtain ⟨hw1, _, hl1, _⟩ := after_ok h hsrc m (p.write u v) hr
  refine ⟨fun e n he hd => source_change_runs g h.inv hw1.inv he hd rfl hv n, fun j hf ⟨dp, hd, hs⟩ => ?_, fun hi n hdone e he dp hd hs => ?_⟩
  · obtain ⟨hE, _, hf2, _, _⟩ := read_ok g j hw1.inv.st
    refine (changed_reruns (hl1.st.trans hE.toGrows) hf hf2 ⟨dp, hd, ?_⟩).1
    have h1 : w1.st.d.sver i ≤ (readSt g j w1.st).d.sver i := hE.ver (.src i)
    rw [hs]; show (readSt g j w1.st).d.sver i ≠ w.st.d.sver i
    have : w.st.d.sver i < w1.st.d.sver i := hv
    omega
  · have := (settled_current (flush_v n hw1) (flush_settles g n hw1.inv hdone) he hd (by rw [hs]; exact hi)).2
    rw [hs] at this; exact this

theorem ite_both {α : Type _} {Q : α → Prop} (c : Prop) [Decidable c] {a b : α} (ha : Q a) (hb : Q b) : Q (if c then a else b) := by
  split <;> assumption

/-- The write of a state variable of source `i`, by code that is not in a derived: the variable holds the value (after CreateStateProxy) with a new version, or keeps
  the strictly equal value that it had; no other source changes. -/
theorem set_run (g : Graph P) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P) (hi : Inv g.N st) {i : Nat} (h : i < st.nsrc) (v : JV P) :
    let o := exec g.N (upd g) m (.act (.set i v) Code.done) st r
    let v1 := (proxify v st r).2.1
    o.res = .ok v ∧ Eqv g.N (o.st.d.sval i) v1 ∧
    (jsEq g.N.toPrimOracle v1 (st.d.sval i) = false → o.st.d.sval i = v1 ∧ st.d.sver i < o.st.d.sver i) ∧
    (∀ j, j < st.nsrc → j ≠ i → o.st.d.sval j = st.d.sval j ∧ o.st.d.sver j = st.d.sver j) := by
  intro o v1
  have e1 : o = ⟨writeSrc g.N m i v1 (proxify v st r).1, .ok v, (proxify v st r).2.2⟩ := by
    simp only [o, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, rejects, hm, Bool.false_and, Bool.false_eq_true, ite_false, exec_done, v1]
  obtain ⟨hq, _, _⟩ := proxify_quiet (n := st.nsrc) v st r (Nat.le_refl _)
  have hs := hq.sval i h
  rw [e1]
  refine ⟨rfl, ?_, fun hj => ?_, fun j hj hne => ?_⟩
  · cases hj : jsEq g.N.toPrimOracle v1 (st.d.sval i) with
    | true => right; simp [writeSrc, hm, XM.setS, XM.XGraph.srcEquals, store, hs, hj]
    | false => left; simp [writeSrc, hm, XM.setS, XM.XGraph.srcEquals, store, hs, hj]
  · have := hi.sverLe i
    simp only [writeSrc, hm, XM.setS, XM.XGraph.srcEquals, store, hs, hj, Bool.false_eq_true, ite_false, fset_same, hq.wv]
    exact ⟨trivial, by omega⟩
  · have h1 := hq.sval j hj
    simp only [writeSrc, hm, XM.setS, XM.XGraph.srcEquals, store, Bool.false_eq_true, ite_false]
    refine ite_both (Q := fun d : XM.DS _ _ _ => d.sval j = st.d.sval j ∧ d.sver j = st.d.sver j) _ ⟨h1, by rw [hq.sver]⟩ ⟨?_, ?_⟩
    · simp only [fset, hne, ite_false]; exact h1
    · simp only [fset, hne, ite_false, hq.sver]

/-- `o[key] = v` for a state proxy `o` is the write of the source of `key` (sec-stateproxyset): so what is said about a bound state variable holds for a bound member
  `bind:name={o.key}`. -/
theorem member_set (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P) {a ver i : Nat} {keys : List String} {key : String}
    (ha : st.heap[a]? = some (.proxy ver keys)) (hi : propSrc ver keys key = some i) (v : JV P) :
    exec N up m (.act (.setProp (.obj a) key v) Code.done) st r = exec N up m (.act (.set i v) Code.done) st r := by
  simp [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, ha, hi, rejects, hm]

/-- **`bind:name={x}` for a state variable `x` of the parent** (bindable.bound.write). The child assigns `v` to the bound prop, in an event handler, an effect, or its instance script at any point. The assignment
  assigns the variable: it holds `v` (after CreateStateProxy; or the strictly equal value that it had). A read of the variable by the parent, or of the prop by the
  child, before any flush, gives this value; if it is not the old value, `bound_write_readers` applies to `i`: the variable has a newer version. No other state variable changes. -/
theorem bound_variable (ls : List (Layer P)) (ds : List (String × Def P)) {i : Nat} (hP : R.props = .layers (ls ++ [.static ds]))
    (hd : lastDef ds R.key = some (.accessor (getC (.src i)) (fun v => .act (.set i v) Code.done))) (hb : R.bindable = true) (written : Bool)
    (m0 : Mode) (st0 : St P) (r0 : Run P) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P) (hi : Inv g.N st) (h : i < st.nsrc) (v : JV P) :
    let q := (initRef g m0 u R written st0 r0).1
    let o := exec g.N (upd g) m (q.write u v) st r
    o.res = .ok v ∧ Eqv g.N (o.st.d.sval i) (proxify v st r).2.1 ∧
    (∀ (m' : Mode) (r' : Run P), (exec g.N (upd g) m' (getC (.src i)) o.st r').res = .ok (o.st.d.sval i) ∧
      ((o.st.d.sval i ≠ .undef ∨ R.fallback.isSome = false) → (exec g.N (upd g) m' (q.ref.read u) o.st r').res = .ok (o.st.d.sval i))) ∧
    (jsEq g.N.toPrimOracle (proxify v st r).2.1 (st.d.sval i) = false → st.d.sver i < o.st.d.sver i) ∧
    (∀ j, j < st.nsrc → j ≠ i → o.st.d.sval j = st.d.sval j ∧ o.st.d.sver j = st.d.sver j) := by
  intro q o
  obtain ⟨_, _, h1⟩ := bound_write (g := g) (u := u) ls ds hP hd hb written m0 st0 r0
  obtain ⟨a1, _, a3, _, a5⟩ := h1 m st r v
  obtain ⟨b1, b2, b3, b4⟩ := set_run g hm r hi h v
  have a1 : o.st = _ := a1
  have hget : ∀ (m' : Mode) (r' : Run P), (exec g.N (upd g) m' (getC (.src i)) o.st r').res = .ok (o.st.d.sval i) := fun m' r' => by
    rw [exec_getC]; rfl
  refine ⟨a3 _ b1, by rw [a1]; exact b2, fun m' r' => ⟨hget m' r', fun hne => a5 m' r' _ (hget m' r') hne⟩, fun hj => ?_, fun j hj hne => ?_⟩
  · rw [a1]; exact (b3 hj).2
  · rw [a1]; exact b4 j hj hne

/-! ### props.bound.own-setter -/

theorem chain_inherited (key : String) (ds : List (String × Def P)) :
    lastDef (ds.map (fun q => (q.1, Def.inherited q.2))) key = (lastDef ds key).map Def.inherited := by
  unfold lastDef
  rw [← List.map_reverse]
  induction ds.reverse with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.map_cons, List.lookup_cons]
    cases h : key == a
    · exact ih
    · rfl

theorem read_inherited (d : Def P) : (Def.inherited d).read = d.read := by cases d <;> rfl

/-- **The props object of the machine for an ordinary object is right**: its [[Get]] of a key is OrdinaryGet, along the prototype chain, and IsBoundProp is true exactly if [[GetOwnProperty]]
  gives an accessor with a setter (sec-props-conventions). -/
theorem jsObj_props (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (o : JsObj P) (key : String) (st : St P) (r : Run P) :
    o.toProps.get u key = o.get key ∧ isBound N up m u o.toProps key st r = (.ok (o.isBoundProp key), st, r) := by
  have h1 : ∀ protos : List (List (String × Def P)),
      getL u key (protos.map (fun ds => Layer.static (ds.map (fun q => (q.1, Def.inherited q.2))))) = chainGet key protos := by
    intro protos
    induction protos with
    | nil => rfl
    | cons ds protos ih =>
      simp only [List.map_cons, getL, chainGet, chain_inherited]
      cases h : lastDef ds key with
      | none => exact ih
      | some d => exact read_inherited d
  have h2 : ∀ protos : List (List (String × Def P)),
      boundL N up m u key (protos.map (fun ds => Layer.static (ds.map (fun q => (q.1, Def.inherited q.2))))) st r = (.ok false, st, r) := by
    intro protos
    induction protos with
    | nil => rfl
    | cons ds protos ih =>
      simp only [List.map_cons, boundL, chain_inherited]
      cases h : lastDef ds key with
      | none => exact ih
      | some d => cases d <;> rfl
  constructor
  · simp only [JsObj.toProps, PropsObj.get, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, getL, JsObj.get, chainGet]
    cases h : lastDef o.own key with
    | none => exact h1 _
    | some d => rfl
  · simp only [JsObj.toProps, isBound, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, boundL, JsObj.isBoundProp, JsObj.getOwnProperty]
    cases h : lastDef o.own key with
    | none => simpa using h2 _
    | some d => cases d <;> rfl

/-- InitializeProp finds an ordinary props object bound exactly for an own accessor with a setter, for a bindable prop. -/
theorem jsObj_begins {o : JsObj P} (hP : R.props = o.toProps) (m : Mode) (st : St P) (r : Run P) :
    Begins g m u R st r (R.bindable && o.isBoundProp R.key) (makeD R.fd st) r := by
  unfold Begins boundOf
  cases hb : R.bindable
  · simp
  · simp only [ite_true, Bool.true_and, hP]; exact (jsObj_props g.N (upd g) m u o R.key _ r).2

/-- **An own accessor with a setter makes its key bound** (props.bound.own-setter). The object passed to `mount` has the own accessor `(c, set)` for the key. Then every assignment of the bindable prop
  is one call of `set` with the assigned value, and nothing else, in any state. -/
theorem own_setter {o : JsObj P} (hP : R.props = o.toProps) {c : Code P} {set : JV P → Code P} (hd : o.getOwnProperty R.key = some (.accessor c set)) (hb : R.bindable = true)
    (written : Bool) (m0 : Mode) (st0 : St P) (r0 : Run P) :
    let q := (initRef g m0 u R written st0 r0).1
    q.setter = true ∧ ∀ (m : Mode) (st : St P) (r : Run P) (v : JV P),
      let w := exec g.N (upd g) m (q.write u v) st r
      let s := exec g.N (upd g) m (set v) st r
      w.st = s.st ∧ w.run = s.run ∧ (∀ x, s.res = .ok x → w.res = .ok v) ∧ (∀ x, s.res = .error x → w.res = .error x) := by
  intro q
  obtain ⟨h1, _, h2⟩ := bound_write (g := g) (u := u) _ o.own hP hd hb written m0 st0 r0
  exact ⟨h1, fun m st r v => ⟨(h2 m st r v).1, (h2 m st r v).2.1, (h2 m st r v).2.2.1, (h2 m st r v).2.2.2.1⟩⟩

/-- **An inherited accessor does not** (props.bound.own-setter). The key is not an own accessor with a setter: the object inherits an accessor `(c, set)` from its prototype chain, or has a value or a getter. Then
  InitializeProp gives a reference without a [[Setter]], and with a [[Local]], so an assignment is a local one: `local_assign` holds for it, and `write_local` gives the state after it, in which no code of the props object ran but
  the getter. Its reads use the inherited getter. -/
theorem inherited_setter {o : JsObj P} (hP : R.props = o.toProps) (hown : o.isBoundProp R.key = false) {m0 : Mode} {st0 : St P} {r0 : Run P} {x : JV P}
    (hv : (exec g.N (upd g) m0 (o.get R.key) (makeD R.fd st0) r0).res = .ok x)
    (hf : x = .undef → R.fallback.isSome = true →
      ∃ y, (exec g.N (upd g) m0 (fallbackRead R) (exec g.N (upd g) m0 (o.get R.key) (makeD R.fd st0) r0).st (exec g.N (upd g) m0 (o.get R.key) (makeD R.fd st0) r0).run).res = .ok y) :
    let q := initRef g m0 u R true st0 r0
    q.2.res = .ok .undef ∧ q.1 = ⟨R, false⟩ ∧ (∀ d, R.loc = some d → q.2.st.made d = true) ∧ R.get u = o.get R.key ∧
    ∀ d, R.loc = some d → ∀ (m : Mode) (st : St P) (r : Run P) (v : JV P), m.isDer = false → st.made d = true →
      exec g.N (upd g) m (q.1.write u v) st r = ⟨assignSt g d (storedSt R.bindable v st r).2.1 (storedSt R.bindable v st r).1, .ok v, (storedSt R.bindable v st r).2.2⟩ := by
  intro q
  have hg : R.get u = o.get R.key := by unfold Ref.get; rw [hP]; exact (jsObj_props g.N (upd g) m0 u o R.key st0 r0).1
  have h0 := jsObj_begins (g := g) (u := u) hP m0 st0 r0
  rw [hown, Bool.and_false] at h0
  obtain ⟨h1, h2, h3⟩ := init_unbound h0 (v := x) (by rw [hg]; exact hv) (by rw [hg]; exact hf)
  refine ⟨h1, h2, h3, hg, fun d hd m st r v hm hmd => ?_⟩
  have h2 : q.1 = _ := h2
  rw [h2]
  exact write_local (p := ⟨R, false⟩) rfl hd hm r hmd v

/-! ### props.bound.state-proxy -/

/-- **A state proxy as the props object, with the key** (props.bound.state-proxy). The value of the source of the key is not the marker of an absent property when the prop is initialized. Then an assignment of the bindable prop
  is the [[Set]] of that property of the proxy, in every later state: the source of the key holds the value (after CreateStateProxy; or the strictly equal value that it had), the prop reads it, and no
  other property changes. -/
theorem proxy_write {cell : String → Nat} (hP : R.props = .proxy cell) (hb : R.bindable = true) (written : Bool) (m0 : Mode) (st0 : St P) (r0 : Run P)
    (hk : st0.d.sval (cell R.key) ≠ .prim u) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P) (hi : Inv g.N st) (h : cell R.key < st.nsrc) (v : JV P) :
    let q := (initRef g m0 u R written st0 r0).1
    let o := exec g.N (upd g) m (q.write u v) st r
    q.setter = true ∧ o.res = .ok v ∧ Eqv g.N (o.st.d.sval (cell R.key)) (proxify v st r).2.1 ∧
    (jsEq g.N.toPrimOracle (proxify v st r).2.1 (st.d.sval (cell R.key)) = false →
      o.st.d.sval (cell R.key) = (proxify v st r).2.1 ∧ st.d.sver (cell R.key) < o.st.d.sver (cell R.key)) ∧
    (∀ j, j < st.nsrc → j ≠ cell R.key → o.st.d.sval j = st.d.sval j ∧ o.st.d.sver j = st.d.sver j) := by
  intro q o
  have h0 : Begins g m0 u R st0 r0 true (makeD R.fd st0) (Pkg05DerivedEffects02.readSig (upd g) m0 true (.src (cell R.key)) (makeD R.fd st0) r0).run := by
    unfold Begins boundOf
    rw [hb, hP]
    simp only [ite_true, isBound, exec_getC, Pkg05DerivedEffects02.readSig, Except.map]
    have : (makeD R.fd st0).d = st0.d := rfl
    simp only [this, hk, decide_false, Bool.not_false]
  have h1 : q.setter = true := init_setter written h0
  obtain ⟨a1, _, a3, _⟩ := write_setter (u := u) g.N (upd g) h1 m st r v
  have h4 : PropsObj.set u q.ref.props q.ref.key v = .act (.set (cell R.key) v) Code.done := by
    show PropsObj.set u R.props R.key v = _
    rw [hP]; rfl
  rw [h4] at a1 a3
  obtain ⟨b1, b2, b3, b4⟩ := set_run g hm r hi h v
  have a1 : o.st = _ := a1
  rw [a1]
  exact ⟨h1, a3 _ b1, b2, b3, b4⟩

/-- **A state proxy as the props object, without the key** (props.bound.state-proxy). InitializeProp gives a reference with a [[Local]] and no [[Setter]]; an assignment of the prop is local (`local_assign`), and
  the proxy still does not have the property, nor another value for any other property. -/
theorem proxy_absent {cell : String → Nat} (hP : R.props = .proxy cell) {m0 : Mode} {st0 : St P} {r0 : Run P} (hk : st0.d.sval (cell R.key) = .prim u)
    (hf : R.fallback.isSome = true → ∀ r, ∃ y, (exec g.N (upd g) m0 (fallbackRead R) (makeD R.fd st0) r).res = .ok y) :
    let q := initRef g m0 u R true st0 r0
    q.2.res = .ok .undef ∧ q.1 = ⟨R, false⟩ ∧ (∀ d, R.loc = some d → q.2.st.made d = true) ∧
    ∀ {w : W P}, HInv g n0 D w → ∀ {d : Nat}, IsLocal g n0 D u q.1 d w.st → ∀ {m : Mode} {r : Run P} (v : JV P), m.isDer = false →
      ∀ key, cell key < w.st.nsrc → (after g m (q.1.write u v) w r).st.d.sval (cell key) = w.st.d.sval (cell key) ∧
        (after g m (q.1.write u v) w r).st.d.sver (cell key) = w.st.d.sver (cell key) := by
  intro q
  have hread : ∀ (c : JV P → Code P) (r : Run P), exec g.N (upd g) m0 ((getC (.src (cell R.key))).andThen c) (makeD R.fd st0) r =
      exec g.N (upd g) m0 (c (.prim u)) (makeD R.fd st0) (Pkg05DerivedEffects02.readSig (upd g) m0 true (.src (cell R.key)) (makeD R.fd st0) r).run := by
    intro c r
    have : (exec g.N (upd g) m0 (getC (.src (cell R.key))) (makeD R.fd st0) r).res = .ok (.prim u) := by
      rw [exec_getC]; show Except.ok (st0.d.sval (cell R.key)) = _; rw [hk]
    rw [exec_andThen_ok this, exec_getC]; rfl
  have h0 : ∃ rs, Begins g m0 u R st0 r0 false (makeD R.fd st0) rs := by
    unfold Begins boundOf
    cases hb : R.bindable
    · exact ⟨r0, by simp⟩
    · refine ⟨(Pkg05DerivedEffects02.readSig (upd g) m0 true (.src (cell R.key)) (makeD R.fd st0) r0).run, ?_⟩
      rw [hP]
      simp only [ite_true, isBound, exec_getC, Pkg05DerivedEffects02.readSig, Except.map]
      have : (makeD R.fd st0).d = st0.d := rfl
      simp only [this, hk, decide_true, Bool.not_true]
  obtain ⟨rs, h0⟩ := h0
  have hget : exec g.N (upd g) m0 (R.get u) (makeD R.fd st0) rs =
      ⟨makeD R.fd st0, .ok .undef, (Pkg05DerivedEffects02.readSig (upd g) m0 true (.src (cell R.key)) (makeD R.fd st0) rs).run⟩ := by
    unfold Ref.get; rw [hP]; simp only [PropsObj.get]; rw [hread]; simp [Pkg05DerivedEffects02.exec]
  obtain ⟨h1, h2, h3⟩ := init_unbound h0 (v := .undef) (by rw [hget]) (fun _ hs => by rw [hget]; exact hf hs _)
  refine ⟨h1, h2, h3, fun {w} h {d} hp {m} {r} v hm key hc => ?_⟩
  obtain ⟨_, _, hk', _⟩ := local_assign (r := r) h hp hm v
  exact ⟨hk'.sval _ hc, hk'.sver _⟩

/-! ### bindable.not-bindable, bindable.unbound.local -/

/-- **`bind:` on a prop that the child did not declare bindable** (bindable.not-bindable). For any props object, whatever its accessors are, InitializeProp of a prop that is not bindable never looks for a setter: it
  completes normally when the [[Get]] and the fallback do (no error `props_invalid_value`, also if the value is `undefined`), and gives a reference without a [[Setter]]. Its reads are those of any prop
  (`read_result`), and its assignments are local (`local_assign`: the state of the parent is unchanged). -/
theorem not_bindable (hb : R.bindable = false) {m0 : Mode} {st0 : St P} {r0 : Run P} {x : JV P}
    (hv : (exec g.N (upd g) m0 (R.get u) (makeD R.fd st0) r0).res = .ok x)
    (hf : x = .undef → R.fallback.isSome = true →
      ∃ y, (exec g.N (upd g) m0 (fallbackRead R) (exec g.N (upd g) m0 (R.get u) (makeD R.fd st0) r0).st (exec g.N (upd g) m0 (R.get u) (makeD R.fd st0) r0).run).res = .ok y) :
    let q := initRef g m0 u R true st0 r0
    q.2.res = .ok .undef ∧ q.1 = ⟨R, false⟩ ∧ ∀ d, R.loc = some d → q.2.st.made d = true := by
  have h0 : Begins g m0 u R st0 r0 false (makeD R.fd st0) r0 := by
    unfold Begins boundOf; rw [hb]; rfl
  exact init_unbound h0 hv hf

/-- **The parent's variable and a prop that is not bound** (bindable.not-bindable, bindable.unbound.local). The attribute reads the state variable of source `i`, with `bind:` or not. After the component assigned `v`:
  the variable has its old value and version, and the prop reads the assigned value. When the parent then assigns a value that is not strictly equal to the variable, the prop reads the variable again. -/
theorem unbound_round {w : W P} (h : HInv g n0 D w) (hsrc : Src g w.st) {d : Nat} (hp : IsLocal g n0 D u p d w.st) {m : Mode} (hm : m.isDer = false)
    {r : Run P} (hr : Pre g.N m w.st.nsrc w.st r) (v : JV P) {i : Nat} (hi : i < n0) (hget : p.ref.get u = getC (.src i)) (x : JV P)
    (hne : jsEq g.N.toPrimOracle (proxify x (after g m (p.write u v) w r).st {}).2.1 ((after g m (p.write u v) w r).st.d.sval i) = false)
    {m' : Mode} (hb : m'.below d = true) (hb' : m'.below p.ref.fd = true) :
    let w1 := after g m (p.write u v) w r
    let w2 := (setOp i x).run g u w1
    (w1.st.d.sval i = w.st.d.sval i ∧ w1.st.d.sver i = w.st.d.sver i) ∧
    (∃ v', (readBy g u p.ref m' w1.st).res = .ok v' ∧ Eqv g.N v' (storedSt p.ref.bindable v w.st r).2.1) ∧
    w2.st.d.sval i = (proxify x w1.st {}).2.1 ∧
    (w2.st.d.sval i ≠ .undef → ∃ v', (readBy g u p.ref m' w2.st).res = .ok v' ∧ Eqv g.N v' (w2.st.d.sval i)) := by
  intro w1 w2
  obtain ⟨_, a, b, _⟩ := local_assign (r := r) h hp hm v
  obtain ⟨c, e, _⟩ := parent_variable_wins h hsrc hp hm hr v hi hget x hne hb hb'
  exact ⟨⟨b.sval i (Nat.lt_of_lt_of_le hi h.sv.n), b.sver i⟩, a m' {} hb, c, e⟩

/-! ### props.reassign.element-binding -/

section static
open SvelteStatic.Pkg05DerivedEffects01 SvelteStatic.Pkg06Props03

/-- **A `bind:` directive makes the prop written** (props.reassign.element-binding): the component has a `bind:` directive whose expression is an identifier that denotes the binding declared at `b`.
  Then the component assigns the binding (`isReassigned`), so InitializeProp is performed with *written* true (sec-props-rune-static). -/
theorem bind_is_written {q : SvelteStatic.Pkg05DerivedEffects01.Prog} (hok : q.ok = true) {b s : SvelteCore.Span} (hbind : SvelteStatic.Pkg06Props03.Bound q s) (hd : Denotes q s b) :
    isReassigned q b = true := (isReassigned_iff hok).mpr ⟨s, .inr hbind, hd⟩

end static

/-- **What the user enters is a local assignment** (props.reassign.element-binding). The prop is not bindable, and written because of the `bind:` directive. InitializeProp gives a reference `q` without a setter, for any props object, also if the
  parent used `bind:`. In any later state, an event of the element, after the user gave it the value `v`, makes the component read `v` (or the strictly equal value that the prop had), through the script and through
  the expression of the directive; the state of the parent is unchanged, and so is every value that the props object gives for a key (`c` is the [[Get]] of a key). -/
theorem element_binding (hb : R.bindable = false) {m0 : Mode} {st0 : St P} {r0 : Run P} (written : Bool) (hwr : written = true) {x : JV P}
    (hv : (exec g.N (upd g) m0 (R.get u) (makeD R.fd st0) r0).res = .ok x)
    (hf : x = .undef → R.fallback.isSome = true →
      ∃ y, (exec g.N (upd g) m0 (fallbackRead R) (exec g.N (upd g) m0 (R.get u) (makeD R.fd st0) r0).st (exec g.N (upd g) m0 (R.get u) (makeD R.fd st0) r0).run).res = .ok y) :
    let q := (initRef g m0 u R written st0 r0).1
    q = ⟨R, false⟩ ∧
    ∀ {w : W P}, HInv g n0 D w → ∀ {d : Nat}, IsLocal g n0 D u q d w.st → ∀ v : JV P,
      let w1 := (inputEvent (elementBinding u q) v).run g u w
      (∀ (m' : Mode) (r' : Run P), m'.below d = true → ∃ v', (exec g.N (upd g) m' (q.ref.read u) w1.st r').res = .ok v' ∧
        (exec g.N (upd g) m' (elementBinding u q).get w1.st r').res = .ok v' ∧ Eqv g.N v' v) ∧
      ParentKept d w.st w1.st ∧
      ∀ {c : Code P}, Pure n0 D d c → ∀ r', let o := exec g.N (upd g) .none c w.st r'
        (exec g.N (upd g) .none c ((inputEvent (elementBinding u q) v).run g u { w with st := o.st }).st {}).res = o.res := by
  subst hwr
  intro q
  have hq : q = ⟨R, false⟩ := (not_bindable (g := g) (u := u) hb hv hf).2.1
  refine ⟨hq, fun {w} h {d} hp v => ?_⟩
  intro w1
  obtain ⟨_, a, b, _⟩ := local_assign (m := .none) (r := {}) h hp rfl v
  refine ⟨fun m' r' hb' => ?_, b, fun {c} hc r' => ?_⟩
  · obtain ⟨v', e1, e2⟩ := a m' r' hb'
    refine ⟨v', e1, e1, ?_⟩
    rw [hq] at e2
    simpa only [hb, storedSt, Bool.false_eq_true, ite_false] using e2
  · exact get_again hp.setter hp.loc (m := .none) rfl {} h.inv.st h.sv hp.made v hc (fun _ _ => rfl) r' {}

/-! ### props.reassign.for-head -/

theorem andThen_assoc (k k' : JV P → Code P) : ∀ c : Code P, (c.andThen k).andThen k' = c.andThen (fun v => (k v).andThen k')
  | .ret _ => rfl
  | .throw _ => rfl
  | .act a c => by simp only [Code.andThen]; congr 1; funext x; exact andThen_assoc k k' (c x)
  | .var v c => by simp only [Code.andThen]; congr 1; funext x; exact andThen_assoc k k' (c x)

/-- The statement for the values `vs ++ ws` is the statement for `vs`, and then the one for `ws`. -/
theorem forHead_append (u : P) (p : PRef P) (body : Code P) (ws : List (JV P)) : ∀ vs : List (JV P),
    forHead u p body (vs ++ ws) = (forHead u p body vs).andThen (fun _ => forHead u p body ws)
  | [] => rfl
  | v :: vs => by simp only [List.cons_append, forHead, forHead_append u p body ws vs, andThen_assoc]

/-- **Each value is assigned as by an assignment expression** (props.reassign.for-head), for every kind of prop, bound props included. `for (name of vs) body` or `for (name in ...) body`, where the iteration gives `pre`, then `v`, then `post`. When the iterations for
  `pre` completed normally, in the state `a`, the statement goes on by performing `name = v` there (`p.write`, the program of an assignment expression), then the body, in the state `b` that the assignment left, and then the iterations for `post`; an exception of the assignment ends it. -/
theorem for_head_each (N : Ora P) (up : Nat → St P → St P) (m : Mode) (body : Code P) (pre : List (JV P)) (v : JV P) (post : List (JV P)) (st : St P) (r : Run P) {x : JV P} :
    let a := exec N up m (forHead u p body pre) st r
    let b := exec N up m (p.write u v) a.st a.run
    let o := exec N up m (forHead u p body (pre ++ v :: post)) st r
    a.res = .ok x → (∀ y, b.res = .ok y → o = exec N up m (body.andThen (fun _ => forHead u p body post)) b.st b.run) ∧ (∀ y, b.res = .error y → o = b) := by
  intro a b o ha
  have h1 : o = exec N up m ((p.write u v).andThen (fun _ => body.andThen (fun _ => forHead u p body post))) a.st a.run := by
    show exec N up m (forHead u p body (pre ++ v :: post)) st r = _
    rw [forHead_append, exec_andThen_ok ha]; rfl
  refine ⟨fun y hy => by rw [h1, exec_andThen_ok hy], fun y hy => ?_⟩
  rw [h1, exec_andThen, show (exec N up m (p.write u v) a.st a.run).res = _ from hy]

/-- **During each iteration the prop has the value of the iteration** (props.reassign.for-head, props.reassign.local), when the prop is not bound: in the state `b` in which the body starts, every read gives the value (or the
  state proxy on it for a bindable prop, or the strictly equal value that the prop had), and the state of the parent is what it was before the assignment. -/
theorem for_head_local {d : Nat} {st : St P} (hp : IsLocal g n0 D u p d st) {m : Mode} (hm : m.isDer = false) {r : Run P} (hr : Pre g.N m st.nsrc st r) (body : Code P)
    (pre : List (JV P)) (v : JV P) :
    let a := exec g.N (upd g) m (forHead u p body pre) st r
    let b := exec g.N (upd g) m (p.write u v) a.st a.run
    b.res = .ok v ∧ ParentKept d a.st b.st ∧ ∀ (m' : Mode) (r' : Run P), m'.below d = true →
      ∃ v', (exec g.N (upd g) m' (p.ref.read u) b.st r').res = .ok v' ∧ Eqv g.N v' (storedSt p.ref.bindable v a.st a.run).2.1 := by
  intro a b
  have h1 := exec_ok (fun j _ => upd_ok g j) (forHead u p body pre) st r hr
  have hmd := h1.grows.made _ hp.made
  obtain ⟨c1, _, _, c2, _⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm a.run h1.inv hmd v
  exact ⟨c1, c2, fun m' r' hb => written_value hp.setter hp.loc hm a.run h1.inv hmd v hb r'⟩

/-- **After the statement the prop has the last value** (props.reassign.for-head): the statement completes normally, `v` is the last value of the iteration, and the last body did not assign the prop, nor change a
  signal that its [[Local]] depends on. -/
theorem for_head_last {d : Nat} {st : St P} (hp : IsLocal g n0 D u p d st) {m : Mode} (hm : m.isDer = false) {r : Run P} (hr : Pre g.N m st.nsrc st r) (body : Code P)
    (pre : List (JV P)) (v : JV P) {m' : Mode} (hb : m'.below d = true) (r' : Run P) :
    let a := exec g.N (upd g) m (forHead u p body pre) st r
    let b := exec g.N (upd g) m (p.write u v) a.st a.run
    let c := exec g.N (upd g) m body b.st b.run
    let o := exec g.N (upd g) m (forHead u p body (pre ++ [v])) st r
    let q := exec g.N (upd g) m' (p.ref.read u) o.st r'
    (∃ x, o.res = .ok x) → c.st.asn d = b.st.asn d → Unchanged d b.st q.st →
    ∃ v', q.res = .ok v' ∧ Eqv g.N v' (storedSt p.ref.bindable v a.st a.run).2.1 := by
  intro a b c o q ⟨x, hx⟩ hasn hun
  have h1 := exec_ok (fun j _ => upd_ok g j) (forHead u p body pre) st r hr
  have hmd := h1.grows.made _ hp.made
  have ha : ∃ y, a.res = .ok y := by
    cases hy : a.res with
    | ok y => exact ⟨y, rfl⟩
    | error y =>
      exfalso
      have : o = exec g.N (upd g) m ((forHead u p body pre).andThen (fun _ => forHead u p body [v])) st r := by
        show exec g.N (upd g) m (forHead u p body (pre ++ [v])) st r = _; rw [forHead_append]
      rw [exec_andThen, show (exec g.N (upd g) m (forHead u p body pre) st r).res = _ from hy] at this
      rw [this] at hx
      rw [show (exec g.N (upd g) m (forHead u p body pre) st r).res = _ from hy] at hx; cases hx
  obtain ⟨y, ha⟩ := ha
  obtain ⟨c1, c2, c3, _, c4, v', c5, c6⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm a.run h1.inv hmd v
  have hbp : Pre g.N m st.nsrc b.st b.run := (exec_ok (fun j _ => upd_ok g j) (p.write u v) a.st a.run (h1.pre hr)).pre (h1.pre hr)
  have ho : o = exec g.N (upd g) m (body.andThen (fun _ => .ret .undef)) b.st b.run := ((for_head_each (u := u) (p := p) g.N (upd g) m body pre v [] st r ha).1 v c1)
  have hc : o.st = c.st := by
    rw [ho, exec_andThen]; split <;> rfl
  have hcok := exec_ok (fun j _ => upd_ok g j) body b.st b.run hbp
  have hbm : b.st.made d = true := by rw [show b.st.made = _ from c4]; exact hmd
  have hq := (local_read (u := u) g r' hp.loc hb (show o.st.made d = true by rw [hc]; exact hcok.grows.made _ hbm))
  obtain ⟨q1, q2⟩ := hq
  have q1 : q.st = readSt g d o.st := q1
  obtain ⟨hE, _⟩ := read_ok g d (st := o.st) (by rw [hc]; exact hcok.inv)
  have hk := no_eval (a := b.st) (b := q.st) (d := d) (by rw [q1]; rw [hc] at hE ⊢; exact hcok.grows.trans hE.toGrows) c3
    (by rw [q1, hE.cutsE, hc]; exact congrFun (prog_keep g body hbp).cuts d) hun
  refine ⟨v', ?_, c6⟩
  show (exec g.N (upd g) m' (p.ref.read u) o.st r').res = _
  rw [q2, ← q1]
  simp only [XM.DS.cur]
  rw [show q.st.d.dval d = b.st.d.dval d from (hk.val (hk.ver (by rw [q1, hE.asnE, hc]; exact hasn))).1, show b.st.d.dval d = _ from c5]; rfl

/-! ### props.reassign.update-expression -/

/-- **An update expression on a prop** (props.reassign.update-expression), of any kind, in any state. The prop is read; let `old` be its value and `s` the state after the read. If ToNumeric of `old` throws, the expression throws a TypeError and
  assigns nothing. Otherwise the expression evaluates like the one on an ordinary variable that holds `old` (`updateExpr`): the new value is assigned with WritePropReference, and it completes with the new
  value if it is a prefix expression, and with the converted old value otherwise. -/
theorem update_prop (N : Ora P) (up : Nat → St P → St P) (m : Mode) (pre inc : Bool) (st : St P) (r : Run P) {old : JV P} :
    let s := exec N up m (p.ref.read u) st r
    let o := exec N up m (p.update N u pre inc) st r
    s.res = .ok old →
    (N.toNumeric old = none → o.res = .error (.obj s.st.heap.length) ∧ o.st = { s.st with heap := s.st.heap ++ [.err "TypeError"] }) ∧
    (∀ n, N.toNumeric old = some (.num n) →
      let w := exec N up m (p.write u (.prim (N.addNum n inc))) s.st s.run
      o.st = w.st ∧ ∀ y, w.res = .ok y → o.res = .ok (.prim (if pre then N.addNum n inc else n))) ∧
    (∀ n, N.toNumeric old = some (.big n) →
      let w := exec N up m (p.write u (.prim (N.addBig n inc))) s.st s.run
      o.st = w.st ∧ ∀ y, w.res = .ok y → o.res = .ok (.prim (if pre then N.addBig n inc else n))) := by
  intro s o hs
  have h1 : o = exec N up m (match updateExpr N pre inc old with
      | none => typeError
      | some (res, new) => (p.write u new).andThen (fun _ => .ret res)) s.st s.run := exec_andThen_ok hs
  have key : ∀ res new, updateExpr N pre inc old = some (res, new) →
      let w := exec N up m (p.write u new) s.st s.run
      o.st = w.st ∧ ∀ y, w.res = .ok y → o.res = .ok res := by
    intro res new hu w
    rw [h1, hu]
    dsimp only
    rw [exec_andThen]
    split
    · exact ⟨rfl, fun _ _ => rfl⟩
    · rename_i hn; exact ⟨rfl, fun y hy => by rw [show (exec N up m (p.write u new) s.st s.run).res = _ from hy] at hn; cases hn⟩
  refine ⟨fun hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · have hu : updateExpr N pre inc old = none := by simp [updateExpr, hn]
    rw [h1, hu]
    simp only [typeError, Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, throwErr, exec_done]
    exact ⟨trivial, trivial⟩
  · have := key _ _ (updateExpr_num N pre inc old n hn)
    cases pre <;> exact this
  · have := key _ _ (updateExpr_big N pre inc old n hn)
    cases pre <;> exact this

/-- **After an update expression on a prop that is not bound** (props.reassign.update-expression, props.reassign.local) every read gives the new Number or BigInt `n'` (or the value strictly equal to it), and the state of the parent is what it was after the
  read of the prop. `update_prop` says which `n'` it is. -/
theorem updated_value {d : Nat} {st : St P} (hp : IsLocal g n0 D u p d st) {m : Mode} (hm : m.isDer = false) {r : Run P} (hr : Pre g.N m st.nsrc st r) (pre inc : Bool) {old : JV P} {n' : P}
    (hs : (exec g.N (upd g) m (p.ref.read u) st r).res = .ok old)
    (hn : (∃ n, g.N.toNumeric old = some (.num n) ∧ n' = g.N.addNum n inc) ∨ (∃ n, g.N.toNumeric old = some (.big n) ∧ n' = g.N.addBig n inc)) :
    let s := exec g.N (upd g) m (p.ref.read u) st r
    let o := exec g.N (upd g) m (p.update g.N u pre inc) st r
    (∃ x, o.res = .ok x) ∧ ParentKept d s.st o.st ∧
    ∀ (m' : Mode) (r' : Run P), m'.below d = true → ∃ v', (exec g.N (upd g) m' (p.ref.read u) o.st r').res = .ok v' ∧ Eqv g.N v' (.prim n') := by
  intro s o
  have h1 := exec_ok (fun j _ => upd_ok g j) (p.ref.read u) st r hr
  have hmd := h1.grows.made _ hp.made
  obtain ⟨c1, _, _, c2, _⟩ := local_write (g := g) (u := u) hp.setter hp.loc hm s.run h1.inv hmd (.prim n')
  have c3 := fun (m' : Mode) (r' : Run P) (hb : m'.below d = true) => written_value (g := g) (u := u) hp.setter hp.loc hm s.run h1.inv hmd (.prim n') hb r'
  have hsto : (storedSt p.ref.bindable (.prim n') s.st s.run).2.1 = .prim n' := by cases p.ref.bindable <;> rfl
  obtain ⟨_, h2, h3⟩ := update_prop (p := p) (u := u) g.N (upd g) m pre inc st r hs
  have key : o.st = (exec g.N (upd g) m (p.write u (.prim n')) s.st s.run).st ∧ ∃ x, o.res = .ok x := by
    rcases hn with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · exact ⟨(h2 n hn).1, _, (h2 n hn).2 _ c1⟩
    · exact ⟨(h3 n hn).1, _, (h3 n hn).2 _ c1⟩
  refine ⟨key.2, by rw [key.1]; exact c2, fun m' r' hb => ?_⟩
  obtain ⟨v', e1, e2⟩ := c3 m' r' hb
  rw [hsto] at e2
  exact ⟨v', by rw [key.1]; exact e1, e2⟩

end SvelteReactivity.Pkg06Props05
