/-
  Annex D.6 (SvelteRender), work package 11-bindings-10: bindings on elements: function bindings, read-only function bindings, member expressions,
  and deriveds.

  Requirement ids: bind.runtime.function, bind.runtime.function-readonly, bind.runtime.member, bind.accessors.derived.

  An event is dispatched in any state `s` that a page reaches; the theorems of member expressions and deriveds hold for the assignments of a bound prop too, since
  both perform `Target.accessors.set` (`event_sets`, `component_set`).

  Clause references: sec-bind-runtime, sec-bindproperty, sec-bindingaccessors, sec-assignderived, sec-stateproxyset.
-/
import SvelteRender.Pkg11Bindings10Component

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg11Bindings10

open SvelteReactivity (Sig Dep)
open SvelteReactivity.Values SvelteReactivity.Pkg06Props04
open SvelteReactivity.Pkg05DerivedEffects02 hiding round
open SvelteReactivity.Pkg06Props05 (typeError assignC PRef Binding initRef after set_run)

variable {P : Type} [DecidableEq P]

/-! ### Properties of objects -/

omit [DecidableEq P] in
theorem lookup_putProp (ps : List (String × JV P)) (key : String) (v : JV P) : (putProp ps key v).lookup key = some v := by
  unfold putProp
  split
  · rename_i h
    induction ps with
    | nil => simp at h
    | cons x ps ih =>
      obtain ⟨a, b⟩ := x
      by_cases ha : a = key
      · subst ha; simp
      · have hk : (key == a) = false := by simpa using fun e : key = a => ha e.symm
        have ha' : (a == key) = false := by simpa using ha
        simp only [List.any_cons, ha', Bool.false_or] at h
        simp only [List.map_cons, ha', List.lookup_cons, Bool.false_eq_true, ite_false, hk]
        exact ih h
  · rename_i h
    induction ps with
    | nil => simp
    | cons x ps ih =>
      obtain ⟨a, b⟩ := x
      simp only [List.any_cons, Bool.or_eq_true, not_or] at h
      have hk : (key == a) = false := by
        have := h.1; simp only [beq_iff_eq] at this
        simpa using fun e : key = a => this e.symm
      simp only [List.cons_append, List.lookup_cons, hk]
      exact ih h.2

omit [DecidableEq P] in
/-- The other properties are unchanged. -/
theorem lookup_putProp_ne (ps : List (String × JV P)) {key k : String} (v : JV P) (hk : k ≠ key) : (putProp ps key v).lookup k = ps.lookup k := by
  have h1 : (k == key) = false := by simpa using hk
  unfold putProp
  split
  · induction ps with
    | nil => rfl
    | cons x ps ih =>
      obtain ⟨a, b⟩ := x
      simp only [List.map_cons, List.lookup_cons]
      by_cases ha : a = key
      · subst ha
        simp only [beq_self_eq_true, ite_true, List.lookup_cons, h1]
        by_cases hr : ps.any (fun p => p.1 == a) = true
        · exact ih hr
        · have : ps.map (fun p => if (p.1 == a) = true then (a, v) else p) = ps := by
            rw [List.map_congr_left (g := id) fun p hp => ?_, List.map_id]
            have : (p.1 == a) = false := by
              simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hr
              exact hr p hp
            simp [this]
          rw [this]
      · have ha' : (a == key) = false := by simpa using ha
        rename_i hs
        simp only [List.any_cons, ha', Bool.false_or] at hs
        simp only [ha', Bool.false_eq_true, ite_false, List.lookup_cons]
        rw [ih hs]
  · induction ps with
    | nil => simp [List.lookup_cons, h1]
    | cons x ps ih =>
      obtain ⟨a, b⟩ := x
      rename_i hs
      simp only [List.any_cons, Bool.or_eq_true, not_or] at hs
      simp only [List.cons_append, List.lookup_cons]
      split
      · rfl
      · exact ih hs.2

/-- The element `e` has the value `v` in its property (the user or the host gave it). -/
def setEl (e : Nat) (prop : String) (v : JV P) (st : St P) : St P :=
  match st.heap[e]? with
  | some (.plain ps) => { st with heap := st.heap.set e (.plain (putProp ps prop v)) }
  | _ => st

/-- The value of the property of the element. -/
def elProp (e : Nat) (prop : String) (st : St P) : JV P :=
  match st.heap[e]? with
  | some (.plain ps) => (ps.lookup prop).getD .undef
  | _ => .undef

theorem elProp_setEl {e : Nat} {prop : String} {v : JV P} {st : St P} {ps : List (String × JV P)} (h : st.heap[e]? = some (.plain ps)) :
    elProp e prop (setEl e prop v st) = v := by
  have hl : e < st.heap.length := (List.getElem?_eq_some_iff.mp h).1
  simp [elProp, setEl, h, List.getElem?_set_self hl, lookup_putProp]

/-! ### bind.runtime.function -/

/-- **An event calls [[Set]] once, with the value of the element, and does nothing else** (bind.runtime.function). In any state `s` of a page the user gives the property of the element `e` the value `v`, and the event is dispatched. The state after it is the one that
  the program `B.set v` leaves, run once, outside any reaction, in the state in which only the property has changed. For `bind:prop={g, f}`, `B.set v` is the call `f(v)`, any function; nothing else is assigned. No effect has run. -/
theorem event_sets (p : Page P) (nul : JV P) {s : PSt P} (h : Fwd p.blank.w.st s.w.st) {e : Nat} {el : El P} (he : p.els[e]? = some el) (v : JV P) :
    let s1 := s.step p nul (.event e v)
    s1.w = { s.w with st := (exec p.N (upd (s.graph p)) .none ((el.target.accessors p.K).set v) (setEl e el.prop v s.w.st) {}).st } ∧ s1.cur = s.cur ∧
      elProp e el.prop (setEl e el.prop v s.w.st) = v := by
  obtain ⟨ps, hps⟩ := element_plain p h he
  have hl : e < s.w.st.heap.length := (List.getElem?_eq_some_iff.mp hps).1
  have hh : (p.setup e el).handler = handler e el.prop (el.target.accessors p.K) := by unfold Page.setup bindProperty; split <;> rfl
  refine ⟨?_, rfl, elProp_setEl hps⟩
  show ({ s.w with st := (exec (s.graph p).N (upd (s.graph p)) .none (POp.run p s (.event e v)) s.w.st {}).st } : W P) = _
  have h1 : (POp.run p s (.event e v)) = .act (.setProp (.obj e) el.prop v) (fun _ => handler e el.prop (el.target.accessors p.K)) := by
    simp only [POp.run, he, hh]
  rw [h1, graph_N]
  congr 2
  simp [exec, step, hps, handler, setEl, List.getElem?_set_self hl, lookup_putProp]

/-- **The value written to the element is what a call of the getter returned** (bind.runtime.function): a run of the binding effect of a two-way binding, in any state `w`, runs `B.get` once (for `bind:prop={g, f}`: the call `g()`, any function): if it returns
  `v`, the property of the element is `v` afterwards and nothing else changed after the call; if it throws, the element is not written. The setter is not called. The dependencies of the effect are what the call read. -/
theorem effect_writes (p : Page P) (raw : List (Ref P)) (ieffs : List (Code P)) {w : W P} (h : Fwd p.blank.w.st w.st) (hw : WInv p.N w) {e : Nat} {el : El P} (he : p.els[e]? = some el) (h2 : el.twoWay = true) :
    let g := p.graph raw ieffs
    let c := exec p.N (upd g) .effect (el.target.accessors p.K).get w.st {}
    (∀ v, c.res = .ok v → (runE g e w).st = setEl e el.prop v c.st ∧ elProp e el.prop (runE g e w).st = v) ∧ (∀ x, c.res = .error x → (runE g e w).st = c.st) ∧
      (runE g e w).edeps e = c.run.acc := by
  intro g c
  have hle : e < p.els.length := (List.getElem?_eq_some_iff.mp he).1
  have heff : g.eff e = bindEffect e el.prop (el.target.accessors p.K) := by
    show (p.pageEffs ++ ieffs).getD e (.ret .undef) = _
    have hz : (p.els.zipIdx.map (fun x => (p.setup x.2 x.1).effect.getD (.ret .undef)))[e]? = some (bindEffect e el.prop (el.target.accessors p.K)) := by
      rw [List.getElem?_map, List.getElem?_zipIdx, he]
      simp [Page.setup, bindProperty, h2]
    have hl2 : e < (p.els.zipIdx.map (fun x => (p.setup x.2 x.1).effect.getD (.ret .undef))).length := by simpa using hle
    rw [List.getD_eq_getElem?_getD]
    unfold Page.pageEffs
    rw [List.append_assoc, List.getElem?_append_left hl2, hz]; rfl
  have hst : ∀ q, (runE g e w).st = q ↔ (exec p.N (upd g) .effect (bindEffect e el.prop (el.target.accessors p.K)) w.st {}).st = q := by
    intro q; simp only [runE, heff]; exact Iff.rfl
  have hrun : (runE g e w).edeps e = (exec p.N (upd g) .effect (bindEffect e el.prop (el.target.accessors p.K)) w.st {}).run.acc := by simp only [runE, heff, SvelteReactivity.fset_same]; rfl
  have hpl : ∃ ps, c.st.heap[e]? = some (.plain ps) := by
    have : Grows w.st c.st := (prog_ok g (m := .effect) (el.target.accessors p.K).get w.st hw.st).1
    exact element_plain p (h.trans ⟨this, (SvelteReactivity.Pkg06Props05.prog_keep g (m := .effect) (el.target.accessors p.K).get (Pre.start .effect hw.st (Nat.le_refl _))).cuts⟩) he
  obtain ⟨ps, hps⟩ := hpl
  refine ⟨fun v hv => ?_, fun x hx => ?_, ?_⟩
  · have key : (runE g e w).st = setEl e el.prop v c.st := by
      rw [hst]; unfold bindEffect
      rw [exec_andThen_ok hv]
      show (exec p.N (upd g) .effect (.act (.setProp (.obj e) el.prop v) Code.done) c.st c.run).st = _
      simp [exec, step, hps, setEl, exec_done]
    exact ⟨key, by rw [key]; exact elProp_setEl hps⟩
  · rw [hst]; unfold bindEffect; rw [exec_andThen, show (exec p.N (upd g) .effect (el.target.accessors p.K).get w.st {}).res = _ from hx]
  · rw [hrun]; unfold bindEffect
    rw [exec_andThen]
    split
    · rename_i v hv
      show (exec p.N (upd g) .effect (.act (.setProp (.obj e) el.prop v) Code.done) c.st c.run).run.acc = _
      simp [exec, step, hps, exec_done]
    · rfl

/-! ### bind.runtime.function-readonly -/

/-- The page in which the getter of each read-only function binding is `f e` instead: another function, or an expression that is not callable (`none`), such as `null`. -/
def Page.regetter (p : Page P) (f : Nat → Option (Code P)) : Page P :=
  { p with els := p.els.mapIdx (fun e el => match el.twoWay, el.target with
      | false, .fn _ s => { el with target := .fn (f e) s }
      | _, _ => el) }

/-- **A read-only binding does not call the getter** (bind.runtime.function-readonly): with any other getters, also ones that throw, write state, or are not callable, the page has the same state after its creation and any operations: the same values, objects, dependencies and
  runs of effects, and so the same assignments. A call of a getter at any point would make a difference for a getter that writes state. -/
theorem readonly_no_getter (p : Page P) (f : Nat → Option (Code P)) (nul : JV P) (ops : List (POp P)) : (p.regetter f).run nul ops = p.run nul ops := by
  let q := p.regetter f
  let F : Nat → El P → El P := fun e el => match el.twoWay, el.target with
    | false, .fn _ s => { el with target := .fn (f e) s }
    | _, _ => el
  have hF : ∀ e el, (F e el).prop = el.prop ∧ (F e el).init = el.init ∧ q.setup e (F e el) = p.setup e el := by
    intro e el
    simp only [F]
    split
    · rename_i s h1 h2
      refine ⟨rfl, rfl, ?_⟩
      simp only [Page.setup, bindProperty, h1, h2, Bool.false_eq_true, ite_false, handler, Target.accessors]
    · exact ⟨rfl, rfl, rfl⟩
  have hels : q.els = p.els.mapIdx F := rfl
  have hz : ∀ {β : Type} (φ : El P × Nat → β) (ψ : El P × Nat → β), (∀ e el, φ (F e el, e) = ψ (el, e)) → q.els.zipIdx.map φ = p.els.zipIdx.map ψ := by
    intro β φ ψ h
    apply List.ext_getElem?
    intro n
    rw [hels]
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_mapIdx]
    cases p.els[n]? with
    | none => rfl
    | some el => simp [h]
  have h1 : q.pageEffs = p.pageEffs := by
    unfold Page.pageEffs
    rw [hz _ (fun x => (p.setup x.2 x.1).effect.getD (.ret .undef)) (fun e el => by simp only [(hF e el).2.2])]; rfl
  have h2 : q.blank = p.blank := by
    have : q.els.map (fun el => Obj.plain [(el.prop, el.init)]) = p.els.map (fun el => Obj.plain [(el.prop, el.init)]) := by
      rw [hels]
      apply List.ext_getElem?
      intro n
      simp only [List.getElem?_map, List.getElem?_mapIdx]
      cases p.els[n]? with
      | none => rfl
      | some el => simp [(hF n el).1, (hF n el).2.1]
    unfold Page.blank; rw [this]; rfl
  have h3 : ∀ raw effs, q.graph raw effs = p.graph raw effs := fun raw effs => by unfold Page.graph; rw [h1]; rfl
  have h4 : ∀ s : PSt P, s.graph q = s.graph p := fun s => by unfold PSt.graph; split <;> exact h3 _ _
  have h5 : ∀ s c, evalWhich q c s = evalWhich p c s := fun s c => by unfold evalWhich; rw [h4]; rfl
  have h6 : ∀ c C (s : PSt P), newInit q c C s = newInit p c C s := fun c C s => by unfold newInit; rw [h3]; rfl
  have h7 : ∀ c v C (s : PSt P), mountInst q c v C s = mountInst p c v C s := fun c v C s => by
    unfold mountInst newInst mounted; rw [h6, h1, h3]; rfl
  have h8 : ∀ c v (s : PSt P), create q nul c v s = create p nul c v s := fun c v s => by
    unfold create; simp only [h7]; unfold leave; simp only [h4]; rfl
  have h9 : ∀ s : PSt P, showComp q nul s = showComp p nul s := fun s => by
    have h : ∀ c, switch q nul c s = switch p nul c s := fun c => by unfold switch; simp only [h5, h8]; rfl
    have hc : q.comp = p.comp := rfl
    unfold showComp; rw [hc]; split
    · exact h _
    · rfl
  have h10 : ∀ s : PSt P, round q nul s = round p nul s := fun s => by unfold round; simp only [h9, h4]
  have h11 : ∀ s : PSt P, upToDate q s = upToDate p s := fun s => by unfold upToDate; simp only [h5]; rfl
  have h12 : ∀ n (s : PSt P), s.flush q nul n = s.flush p nul n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro s; unfold PSt.flush; simp only [h10, h11, ih]
  have h13 : ∀ (s : PSt P) o, s.step q nul o = s.step p nul o := by
    intro s o
    cases o with
    | flush => exact h12 20 s
    | event e v =>
      show ({ s with w := outside (s.graph q) (POp.run q s (.event e v)) s.w } : PSt P) = { s with w := outside (s.graph p) (POp.run p s (.event e v)) s.w }
      have : POp.run q s (.event e v) = POp.run p s (.event e v) := by
        simp only [POp.run, hels, List.getElem?_mapIdx]
        cases p.els[e]? with
        | none => rfl
        | some el => simp only [Option.map_some, (hF e el).1, (hF e el).2.2]
      rw [h4, this]
    | code c => simp only [PSt.step, h4]; rfl
    | child k v => simp only [PSt.step, h4]; rfl
    | childRead k => simp only [PSt.step, h4]; rfl
  have h14 : q.start nul = p.start nul := by
    unfold Page.start
    simp only [h2, h4, h9]
    rw [hz _ (fun x => (p.setup x.2 x.1).now) (fun e el => by simp only [(hF e el).2.2])]; rfl
  show ((q.start nul).steps q nul ops) = (p.start nul).steps p nul ops
  rw [h14]
  unfold PSt.steps
  have : PSt.step q nul = PSt.step p nul := by funext s o; exact h13 s o
  rw [this]

/-! ### bind.runtime.member -/

/-- **[[Get]] and [[Set]] of a member expression `o[k]` use the property that the expression denotes when they are performed** (bind.runtime.member). In every state, both evaluate `o`, then `k`, there. If these give the object `a` and the key value `b`, [[Set]] with the value `v` is the
  assignment of the property `K b` of `a`, and [[Get]] is the read of this property. If one of the evaluations throws, nothing is assigned or read. `o` and `k` are any expressions, so `o` may be a member expression with a computed key too. -/
theorem member_place (K : JV P → String) (N : Ora P) (up : Nat → St P → St P) (o k : Expr P) (v : JV P) (m : Mode) (st : St P) (r : Run P) :
    let o1 := exec N up m (o.get K) st r
    (∀ x, o1.res = .error x → exec N up m ((Expr.mem o k).set K v) st r = o1 ∧ exec N up m ((Expr.mem o k).get K) st r = o1) ∧
    ∀ a, o1.res = .ok a →
      let o2 := exec N up m (k.get K) o1.st o1.run
      (∀ x, o2.res = .error x → exec N up m ((Expr.mem o k).set K v) st r = o2 ∧ exec N up m ((Expr.mem o k).get K) st r = o2) ∧
      ∀ b, o2.res = .ok b → exec N up m ((Expr.mem o k).set K v) st r = step N up m (.setProp a (K b) v) o2.st o2.run ∧
        exec N up m ((Expr.mem o k).get K) st r = step N up m (.prop a (K b)) o2.st o2.run := by
  intro o1
  have hd : ∀ a (st : St P) (r : Run P), exec N up m (.act a Code.done) st r = step N up m a st r := fun a st r => by
    simp only [exec]; cases h : step N up m a st r with
    | mk s c r => cases c <;> rfl
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun a ha => ⟨fun x hx => ⟨?_, ?_⟩, fun b hb => ⟨?_, ?_⟩⟩⟩
  · simp only [Expr.set]; rw [exec_andThen, show (exec N up m (o.get K) st r).res = _ from hx]
  · simp only [Expr.get]; rw [exec_andThen, show (exec N up m (o.get K) st r).res = _ from hx]
  · simp only [Expr.set]; rw [exec_andThen_ok ha, exec_andThen, show (exec N up m (k.get K) _ _).res = _ from hx]
  · simp only [Expr.get]; rw [exec_andThen_ok ha, exec_andThen, show (exec N up m (k.get K) _ _).res = _ from hx]
  · simp only [Expr.set]; rw [exec_andThen_ok ha, exec_andThen_ok hb, hd]
  · simp only [Expr.get]; rw [exec_andThen_ok ha, exec_andThen_ok hb, hd]

/-- The property `key` of the object `a` holds `v` in `b`, and nothing else differs from `st`: in an ordinary object the property was replaced or added; in a state proxy the source of the property was set (CreateStateProxy(`v`), or the strictly equal value that it had), and no other source and no object that existed changed. -/
def Assigned (N : Ora P) (a : Nat) (key : String) (v : JV P) (st b : St P) : Prop :=
  (∀ ps, st.heap[a]? = some (.plain ps) → b = { st with heap := st.heap.set a (.plain (putProp ps key v)) }) ∧
  ∀ ver keys, st.heap[a]? = some (.proxy ver keys) → ∀ i, propSrc ver keys key = some i →
    Eqv N (b.d.sval i) (proxify v st {}).2.1 ∧ (∀ j, j < st.nsrc → j ≠ i → b.d.sval j = st.d.sval j ∧ b.d.sver j = st.d.sver j) ∧
      ∀ x, x < st.heap.length → b.heap[x]? = st.heap[x]?

theorem proxify_run (v : JV P) (st : St P) (r r' : Run P) : (proxify v st r).1 = (proxify v st r').1 ∧ (proxify v st r).2.1 = (proxify v st r').2.1 := by
  unfold proxify; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- CreateStateProxy changes no object that exists. -/
theorem proxify_heap (v : JV P) (st : St P) (r : Run P) {x : Nat} (hx : x < st.heap.length) : (proxify v st r).1.heap[x]? = st.heap[x]? := by
  unfold proxify; split
  · split
    · exact List.getElem?_append_left hx
    · rfl
  · rfl

/-- The assignment of the property of an object, and a read of it after that. -/
theorem setProp_assigned (g : Graph P) {m : Mode} (hm : m.isDer = false) {st : St P} (hi : Inv g.N st) (r : Run P) (a : Nat) (key : String) (v : JV P) :
    let o := step g.N (upd g) m (.setProp (.obj a) key v) st r
    Assigned g.N a key v st o.st ∧ ((∃ ps, st.heap[a]? = some (.plain ps)) → ∀ m' r', (step g.N (upd g) m' (.prop (.obj a) key) o.st r').res = .ok v) ∧
      ∀ ver keys, st.heap[a]? = some (.proxy ver keys) → ∀ i, propSrc ver keys key = some i →
        ∀ m' r', (step g.N (upd g) m' (.prop (.obj a) key) o.st r').res = .ok (o.st.d.sval i) := by
  intro o
  have hpr : ∀ ver keys, st.heap[a]? = some (.proxy ver keys) → ∀ i, propSrc ver keys key = some i → i < st.nsrc := by
    intro ver keys ha i hs
    have := hi.prox a ver keys ha
    unfold propSrc at hs
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hs
    have : j < keys.length := by
      have := List.of_findIdx?_eq_some (List.idxOf?_eq_some_iff.mp hj |> fun _ => hj)
      exact (List.findIdx?_eq_some_iff_getElem.mp hj).1
    omega
  refine ⟨⟨fun ps ha => ?_, fun ver keys ha i hs => ?_⟩, fun ⟨ps, ha⟩ m' r' => ?_, fun ver keys ha i hs m' r' => ?_⟩
  · simp only [o, step, ha]
  · have e : o = exec g.N (upd g) m (.act (.set i v) Code.done) st r := by
      rw [← SvelteReactivity.Pkg06Props05.member_set g.N (upd g) hm r ha hs v]
      simp only [exec, o]; cases h : step g.N (upd g) m (.setProp (.obj a) key v) st r with
      | mk s c r => cases c <;> rfl
    obtain ⟨_, b2, _, b4⟩ := set_run g hm r hi (hpr ver keys ha i hs) v
    have hh : ∀ x, x < st.heap.length → o.st.heap[x]? = st.heap[x]? := fun x hx => by
      have : o.st.heap = (proxify v st r).1.heap := by
        have h1 : rejects m r ver = false := by simp [rejects, hm]
        simp only [o, step, ha, h1, hs, Bool.false_eq_true, ite_false]
        unfold writeSrc; split <;> rfl
      rw [this]; exact proxify_heap v st r hx
    refine ⟨?_, ?_, hh⟩
    · rw [e]; rw [(proxify_run v st r {}).2] at b2; exact b2
    · rw [e]; exact b4
  · have hl : a < st.heap.length := (List.getElem?_eq_some_iff.mp ha).1
    simp [o, step, ha, List.getElem?_set_self hl, lookup_putProp]
  · have hh : ∃ keysok, o.st.heap[a]? = some (.proxy ver keysok) ∧ keysok = keys := by
      have hp : Pre g.N m st.nsrc st {} := Pre.start m hi (Nat.le_refl _)
      have hst : o.st = (step g.N (upd g) m (.setProp (.obj a) key v) st {}).st := by
        have h1 : ∀ r : Run P, rejects m r ver = false := fun r => by simp [rejects, hm]
        simp only [o, step, ha, h1, hs, Bool.false_eq_true, ite_false, (proxify_run v st r {}).1, (proxify_run v st r {}).2]
      have := (step_ok (fun j _ => upd_ok g j) hp (.setProp (.obj a) key v)).grows.heap a _ ha
      obtain ⟨y, hy, hk⟩ := this
      rw [hst]
      exact ⟨keys, by rw [hy]; cases y <;> simp_all [SameKind], rfl⟩
    obtain ⟨_, hh, rfl⟩ := hh
    simp [step, hh, hs, SvelteReactivity.Pkg05DerivedEffects02.readSig]

/-- An expression that a program reads without evaluating a derived: a constant or a state variable; its value in a state. -/
def Expr.now (st : St P) : Expr P → Option (JV P)
  | .val v => some v
  | .var i => some (st.d.sval i)
  | _ => none

theorem now_get (K : JV P → String) (N : Ora P) (up : Nat → St P → St P) (m : Mode) (e : Expr P) (st : St P) (r : Run P) {v : JV P} (h : e.now st = some v) :
    (exec N up m (e.get K) st r).res = .ok v ∧ (exec N up m (e.get K) st r).st = st := by
  cases e with
  | val x => cases h; exact ⟨rfl, rfl⟩
  | var i => cases h; simp only [Expr.get, exec_getC]; exact ⟨rfl, rfl⟩
  | _ => cases h

/-- **An event assigns the property that `o[k]` denotes at the time of the event** (bind.runtime.member): `bind:prop={o[k]}` on the element `e`, where `o` and `k` are variables (or constants, for `o.name`) of the parent, in any state `s` that a page reaches: whatever happened before, and which keys
  the variable `k` had, the object is the one `a` that `o` holds now and the key is the value `b` that `k` holds now. The event assigns the property `K b` of `a` and nothing else. An evaluation of `o[k]` after the event, before `o` or `k` change, reads this property: the value that the user gave, or for
  a state proxy what its source holds. -/
theorem member_event (p : Page P) (nul : JV P) {s : PSt P} (hs : PInv p s) (h : Fwd p.blank.w.st s.w.st) {e : Nat} {el : El P} (he : p.els[e]? = some el) {o k : Expr P} (ht : el.target = .expr (.mem o k)) {a : Nat} {b : JV P}
    (ho : o.now s.w.st = some (.obj a)) (hk : k.now s.w.st = some b) (v : JV P) :
    let s0 := setEl e el.prop v s.w.st
    let s1 := (s.step p nul (.event e v)).w.st
    Assigned p.N a (p.K b) v s0 s1 ∧
    (o.now s1 = some (.obj a) → k.now s1 = some b → ∀ (m : Mode) (r : Run P), let g := exec p.N (upd (s.graph p)) m ((Expr.mem o k).get p.K) s1 r
      ((∃ ps, s0.heap[a]? = some (.plain ps)) → g.res = .ok v) ∧
      ∀ ver keys, s0.heap[a]? = some (.proxy ver keys) → ∀ i, propSrc ver keys (p.K b) = some i → g.res = .ok (s1.d.sval i)) := by
  intro s0 s1
  have hd : s0.d = s.w.st.d := by simp only [s0, setEl]; split <;> rfl
  have hnow : ∀ x : Expr P, x.now s0 = x.now s.w.st := fun x => by cases x <;> simp [Expr.now, hd]
  have hi : Inv p.N s0 := by
    obtain ⟨ps, hps⟩ := element_plain p h he
    have := (step_ok (N := p.N) (up := upd (s.graph p)) (m := .none) (fun j _ => by have := upd_ok (s.graph p) j; rwa [graph_N] at this) (Pre.start .none hs.winv.st (Nat.le_refl _)) (.setProp (.obj e) el.prop v)).inv
    simpa [step, hps, s0, setEl] using this
  have e1 : s1 = (step p.N (upd (s.graph p)) .none (.setProp (.obj a) (p.K b) v) s0 (exec p.N (upd (s.graph p)) .none (k.get p.K) s0 (exec p.N (upd (s.graph p)) .none (o.get p.K) s0 {}).run).run).st := by
    have := (event_sets p nul h he v).1
    simp only [s1, this, ht, Target.accessors]
    obtain ⟨a1, a2⟩ := now_get p.K p.N (upd (s.graph p)) .none o s0 {} (by rw [hnow]; exact ho)
    obtain ⟨b1, b2⟩ := now_get p.K p.N (upd (s.graph p)) .none k s0 (exec p.N (upd (s.graph p)) .none (o.get p.K) s0 {}).run (by rw [hnow]; exact hk)
    have := ((member_place p.K p.N (upd (s.graph p)) o k v .none s0 {}).2 _ a1).2 b (by rw [a2]; exact b1)
    rw [this.1, a2, b2]
  have hN := graph_N p s
  have key := fun r => setProp_assigned (s.graph p) (m := .none) rfl (st := s0) (by rw [hN]; exact hi) r a (p.K b) v
  rw [hN] at key
  obtain ⟨k1, k2, k3⟩ := key _
  rw [← e1] at k1 k2 k3
  refine ⟨k1, fun ho' hk' m r => ?_⟩
  obtain ⟨a1, a2⟩ := now_get p.K p.N (upd (s.graph p)) m o s1 r ho'
  obtain ⟨b1, b2⟩ := now_get p.K p.N (upd (s.graph p)) m k s1 (exec p.N (upd (s.graph p)) m (o.get p.K) s1 r).run hk'
  have h3 := (((member_place p.K p.N (upd (s.graph p)) o k v m s1 r).2 _ a1).2 b (by rw [a2]; exact b1)).2
  rw [a2, b2] at h3
  dsimp only
  rw [h3]
  exact ⟨fun hp => k2 hp _ _, fun ver keys hp i hx => k3 ver keys hp i hx _ _⟩

/-! ### bind.accessors.derived -/

/-- The state after [[Set]] of a derived with the value `v`: AssignDerived (sec-assignderived). -/
theorem set_derived (g : Graph P) (K : JV P → String) {d : Nat} (v : JV P) {m : Mode} (hm : m.isDer = false) {st : St P} (r : Run P) (hd : st.made d = true) :
    exec g.N (upd g) m (((Target.expr (.der d)).accessors K).set v) st r = ⟨assignSt g d v st, .ok v, r⟩ := by
  show exec g.N (upd g) m (.act (.assign d v) Code.done) st r = _
  simp only [exec, step, assignD_run' g hm r hd, exec_done]

/-- What a read of the derived gives in the state `st`: a [[Get]] of the binding, by the binding effect, the child or any other reader. -/
def readsDer (g : Graph P) (d : Nat) (st : St P) : Cmp P := (readSt g d st).d.cur (.der d)

/-- **The value that a binding assigns overrides the derived until a dependency changes** (bind.accessors.derived). `t` is `d`, a derived of the page declared with `let` (and declared before). In a state `s`, an operation `o` of the page performs [[Set]] of the binding with `v`: `hset` says that the state after it is the one of
  AssignDerived(d, v) in a state `st0`; `event_overrides` and `child_overrides` give it for an event of a bound element and for an assignment of a bound prop. Then any operations `ops` follow: events, assignments, flushes, changes of the component. Every read of the binding in the state `s2` after them:
  * gives `v` (or the strictly equal value that the derived had) if no dependency of the derived has another version and the derived was not assigned again;
  * and if a dependency has another version, the derived was evaluated again, and unless it was assigned again, the read gives the result `res` of its last evaluation (or the value that it kept because `res` is strictly equal to it). -/
theorem derived_place (p : Page P) (nul : JV P) {s1 : PSt P} (h : PInv p s1) {d : Nat} {v : JV P} (hset : ∃ (g : Graph P) (st0 : St P), g.N = p.N ∧ Inv p.N st0 ∧ s1.w.st = assignSt g d v st0) (ops : List (POp P)) :
    let s2 := s1.steps p nul ops
    let g := s2.graph p
    let e := readSt g d s2.w.st
    (e.asn d = s1.w.st.asn d → (∀ x ∈ s1.w.st.d.deps d, e.d.curVer x.sig = s1.w.st.d.curVer x.sig) → ∃ v', readsDer g d s2.w.st = .ok v' ∧ Eqv p.N v' v) ∧
    ((∃ x ∈ s1.w.st.d.deps d, e.d.curVer x.sig ≠ s1.w.st.d.curVer x.sig) → s1.w.st.d.runs d < e.d.runs d ∧
      (e.asn d = s1.w.st.asn d → ∃ res, e.last d = some res ∧ (readsDer g d s2.w.st = res ∨ same p.N (some (readsDer g d s2.w.st)) res = true))) := by
  intro s2 g e
  obtain ⟨g0, st0, hg0, hi0, hst⟩ := hset
  obtain ⟨_, f1, _, _, _, v', hv, hv'⟩ := assign_ok g0 d v (by rw [hg0]; exact hi0)
  rw [← hst] at f1 hv
  obtain ⟨h2, hf⟩ := steps_adv p nul ops s1 h
  have hgN : g.N = p.N := graph_N p s2
  obtain ⟨hE, hiE, f3, hsome, _⟩ := read_ok g d (by rw [hgN]; exact h2.winv.st)
  have hgr : Grows s1.w.st e := hf.grows.trans hE.toGrows
  have hcut : e.cuts d = s1.w.st.cuts d := by rw [show e.cuts = s2.w.st.cuts from hE.cutsE, hf.cuts]
  refine ⟨fun ha hu => ⟨v', ?_, by rw [← hg0]; exact hv'⟩, fun hch => ?_⟩
  · have hk := no_eval hgr f1 hcut hu
    show e.d.cur (.der d) = _
    simp only [SvelteReactivity.XM.DS.cur, (hk.val (hk.ver ha)).1, hv]; rfl
  · obtain ⟨c1, c2⟩ := changed_reruns hgr f1 f3 hch
    refine ⟨c1, fun ha => ?_⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hsome
    have hx : e.d.dval d = some x := hx
    obtain ⟨res, e1, e2⟩ := hiE.last d x hx (c2 ha)
    have hr : readsDer g d s2.w.st = x := by
      show e.d.cur (.der d) = _; simp only [SvelteReactivity.XM.DS.cur, hx]; rfl
    exact ⟨res, e1, by rw [hr, ← hgN]; exact e2⟩

/-- The deriveds of the page are declared in every state. -/
theorem made_derived (p : Page P) {st : St P} (h : Fwd p.blank.w.st st) {d : Nat} (hd : d < p.nd) : st.made d = true :=
  h.grows.made d (by show decide (d < p.nd) = true; simpa using hd)

/-- **An event of an element with `bind:prop={d}`** (bind.accessors.derived) is such an operation, in every state of the page. -/
theorem event_overrides (p : Page P) (nul : JV P) {s : PSt P} (hs : PInv p s) (h : Fwd p.blank.w.st s.w.st) {e : Nat} {el : El P} (he : p.els[e]? = some el) {d : Nat} (hd : d < p.nd) (ht : el.target = .expr (.der d)) (v : JV P) :
    let s1 := s.step p nul (.event e v)
    PInv p s1 ∧ ∃ (g : Graph P) (st0 : St P), g.N = p.N ∧ Inv p.N st0 ∧ s1.w.st = assignSt g d v st0 := by
  intro s1
  refine ⟨(step_adv p nul s _ hs).1, s.graph p, setEl e el.prop v s.w.st, graph_N p s, ?_, ?_⟩
  · obtain ⟨ps, hps⟩ := element_plain p h he
    have := (step_ok (N := p.N) (up := upd (s.graph p)) (m := .none) (fun j _ => by have := upd_ok (s.graph p) j; rwa [graph_N] at this) (Pre.start .none hs.winv.st (Nat.le_refl _)) (.setProp (.obj e) el.prop v)).inv
    simpa [step, hps, setEl] using this
  · have hm : (setEl e el.prop v s.w.st).made d = true := by
      have : (setEl e el.prop v s.w.st).made = s.w.st.made := by unfold setEl; split <;> rfl
      rw [this]; exact made_derived p h hd
    have h1 := (event_sets p nul h he v).1
    have h2 := set_derived (s.graph p) p.K v (m := .none) rfl {} hm
    rw [graph_N] at h2
    simp only [s1, h1, ht, h2]

/-- **An assignment of a prop bound with `bind:n={d}`** (bind.accessors.derived, bind.component.set) is such an operation too. -/
theorem child_overrides (p : Page P) (nul : JV P) {s : PSt P} (hs : PInv p s) (h : Fwd p.blank.w.st s.w.st) {k : Nat} {c : Decl' P} {d : Nat} (hd : d < p.nd) (hb : BoundProp p s k c (.expr (.der d))) (v : JV P) :
    let s1 := s.step p nul (.child k v)
    PInv p s1 ∧ ∃ (g : Graph P) (st0 : St P), g.N = p.N ∧ Inv p.N st0 ∧ s1.w.st = assignSt g d v st0 := by
  intro s1
  refine ⟨(step_adv p nul s _ hs).1, s.graph p, s.w.st, graph_N p s, hs.winv.st, ?_⟩
  have h1 := (component_set hs hb (s.graph p) v .none s.w.st {}).1
  rw [set_derived (s.graph p) p.K v (m := .none) rfl {} (made_derived p h hd)] at h1
  exact h1

end SvelteRender.Pkg11Bindings10
