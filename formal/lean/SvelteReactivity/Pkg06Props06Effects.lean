/-
  Annex D.1, package 06-props-06: what a mutation of a prop value updates.

  Requirement ids: props.mutate.plain, props.mutate.proxy, bindable.mutation.notify (sec-props-mutation, sec-bindable).

  * `mutate_run`: the run of a mutation, in the order of its parts;
  * `plain_mutation`: a value that is not a state proxy: the object changes, and no Set is performed;
  * `proxy_mutation_schedules`, `proxy_mutation_current`, `reader_depends`: a value that is a state proxy: every reader of the property, in the parent and in
    the child, is scheduled and has the new value after the flush;
  * `mutate_notified`, `mutate_not_notified`, `store_notify_schedules`: the call of the setter of the props object.

  Clause references: sec-props-mutation, sec-bindable, sec-stateproxyset, sec-stateproxyget, sec-set, sec-internalset, sec-markreactions, sec-safeequals.
-/
import SvelteReactivity.Pkg06Props06Warn
import SvelteReactivity.Rows46Track

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteReactivity.Pkg06Props06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

variable {P : Type} [DecidableEq P] {E : Env P}

/-! ### The reads of a mutation -/

/-- The getters of the program are reads: they perform Get, and create sources, state proxies and objects (a hypothesis about the program). -/
def EnvQuiet (E : Env P) : Prop := ∀ f t args, QuietOp (E.fns f t args)

theorem quiet_warn (c : String) : QuietOp (warn c : M P Unit) :=
  ⟨fun _ _ h => ⟨rfl, rfl, ⟨⟨[], by simp [warn, Prg.exec, Res.mem]⟩, fun _ r hr => ⟨r, hr, rfl⟩, rfl, Nat.le_refl _, ⟨[], by simp [warn, Prg.exec, Res.mem], by simp⟩⟩⟩,
    fresh_warn c⟩

theorem quiet_getMember (hE : EnvQuiet E) (o : XJ P) (k : PKey) : QuietOp (getMember E o k) := by
  unfold getMember; split
  · exact .throw _
  · exact .vGet hE o k

theorem quiet_walk (hE : EnvQuiet E) : ∀ (ks : List PKey) (o : XJ P), QuietOp (walk E o ks)
  | [], _ => .pure _
  | k :: ks, o => .bind (quiet_getMember hE o k) (fun v => quiet_walk hE ks v)

theorem quiet_follow (hE : EnvQuiet E) : ∀ (ks : List PKey) (o : XJ P), QuietOp (follow E o ks)
  | [], _ => .pure _
  | k :: ks, o => by
    unfold follow; split
    · exact .bind (.vGet hE o k) (fun v => quiet_follow hE ks v)
    · exact .pure _

section reads
variable {A : Args P} (hA : ∀ k, QuietOp (propGet A k))
include hA

theorem quiet_propValue (d : Field P) : QuietOp (propValue A d) := .bind (hA _) (fun _ => .pure _)

theorem quiet_readLocal (d : Field P) : QuietOp (readLocal A d) := by
  unfold readLocal
  cases setterOf A d with
  | some _ => exact quiet_propValue hA d
  | none =>
    cases d.over with
    | none => exact quiet_propValue hA d
    | some l =>
      refine .bind (.getS l) (fun v => ?_)
      cases v with
      | js x => exact .pure x
      | _ => exact quiet_propValue hA d

theorem quiet_receiver (hE : EnvQuiet E) (m : Mutation P) : QuietOp (receiver E A m) := by
  refine .bind ?_ (fun o => quiet_walk hE _ o)
  cases m.root with
  | prop d => exact quiet_readLocal hA d
  | rest k => exact hA k

end reads

theorem quiet_check {I : Inst P} (hA : ∀ k, QuietOp (propGet I.args k)) (hE : EnvQuiet E) (m : Mutation P) : QuietOp (check E I m) := by
  unfold check
  cases m.root with
  | rest _ => exact .pure _
  | prop d =>
    dsimp only
    split
    · refine .bind (hA _) (fun v => .bind (quiet_follow hE _ v) (fun b => ?_))
      split
      · exact quiet_warn _
      · exact .pure _
    · exact .pure _

/-- The run of a quiet operation that completes. -/
theorem QuietOp.run {α : Type} {m : M P α} (hm : QuietOp m) {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h h1 : H P} {a : α}
    (hr : ((m h).exec eq σ).1 = .ok a h1) : ∃ B, (m h).exec eq σ = (.ok a h1, B, σ) ∧ setsOf B = [] ∧ Ext h h1 := by
  obtain ⟨q1, q2, q3⟩ := hm.quiet eq σ h
  rw [hr] at q3
  exact ⟨_, Prod.ext hr (Prod.ext rfl q1), q2, q3⟩

/-! ### Runs of a mutation -/

/-- The object and the value of a mutation: the member chain without its last property gives `r`, in the memory `h1`, and the right side of the assignment, or the
  operator of the update expression, gives `v`, in the memory `h2`. -/
def Computes (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (A : Args P) (m : Mutation P) (h : H P) (r v : XJ P) (h2 : H P) : Prop :=
  ∃ h1, ((receiver E A m h).exec eq σ).1 = .ok r h1 ∧ ((m.upd.run E r m.last.key h1).exec eq σ).1 = .ok v h2

/-- The operation of an update expression performs only reads (`++`, `+=` on primitives, or objects whose conversion writes no state). -/
def Upd.Quiet : Upd P → Prop
  | .assign _ => True
  | .update f => ∀ v, QuietOp (f v)

theorem quiet_upd (hE : EnvQuiet E) {u : Upd P} (hu : u.Quiet) (o : XJ P) (k : PKey) : QuietOp (u.run E o k) := by
  cases u with
  | assign v => exact .pure v
  | update f => exact .bind (quiet_getMember hE o k) hu

/-- **The Sets of a mutation** are those of PutValue on the member expression, from the memory in which its object and its value were computed, followed by those of what
  comes after it, the call of the setter and the check of development mode. -/
theorem mutate_run (hE : EnvQuiet E) {I : Inst P} (hA : ∀ k, QuietOp (propGet I.args k)) {m : Mutation P} (hu : m.upd.Quiet)
    {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h h2 : H P} {r v : XJ P} (hc : Computes E eq σ I.args m h r v h2) :
    Ext h h2 ∧ ∃ B, setsOf B = [] ∧
      (mutate E I m h).exec eq σ =
        (((M.bind (putMember E r m.last.key v) (fun _ => M.bind (notify I m.root) (fun _ => check E I m)) h2).exec eq σ).1,
          B ++ ((M.bind (putMember E r m.last.key v) (fun _ => M.bind (notify I m.root) (fun _ => check E I m)) h2).exec eq σ).2.1,
          ((M.bind (putMember E r m.last.key v) (fun _ => M.bind (notify I m.root) (fun _ => check E I m)) h2).exec eq σ).2.2) := by
  obtain ⟨h1, c1, c2⟩ := hc
  obtain ⟨B1, e1, s1, x1⟩ := QuietOp.run (quiet_receiver hA hE m) c1
  obtain ⟨B2, e2, s2, x2⟩ := QuietOp.run (quiet_upd hE hu r m.last.key) c2
  refine ⟨x1.trans x2, B1 ++ B2, by rw [setsOf_append, s1, s2]; rfl, ?_⟩
  unfold mutate plain
  rw [bind_assoc, bind_ok e1]
  rw [bind_assoc, bind_ok e2]
  simp only [List.append_assoc]

/-! ### Values that are not state proxies -/

/-- The value is an object for which PutValue runs no code of the program: it is not `undefined` or a primitive, not a state proxy, and not an object outside the runtime with a setter for the
  key, as a class instance with state fields. -/
def PlainFor (E : Env P) (h : H P) (o : XJ P) (k : PKey) : Prop := (o ≠ .undef ∧ ∀ p, o ≠ .prim p) ∧ proxyOf E o = none ∧ extSetter E h.objs o k = none

/-- An ordinary object is such a value for every key that its prototype has no setter for. -/
theorem plainFor_ho (h : H P) (i : Nat) (k : PKey) (hi : ∀ a f e c, tInh E h.objs (.ho i) k ≠ some (.acc a (some f) e c)) : PlainFor E h (.ho i) k := by
  refine ⟨⟨by simp, by simp⟩, rfl, ?_⟩
  unfold extSetter
  have h1 : ∀ a f e c, tGop E h.objs (.ho i) k ≠ some (.acc a (some f) e c) := by
    intro a f e c hh
    simp only [tGop] at hh
    split at hh
    · split at hh
      · cases hh
      · rename_i props _ _ _; cases hq : propOf props k <;> simp [hq] at hh
    · cases hh
  cases h2 : tGop E h.objs (.ho i) k with
  | some q =>
    cases q with
    | data _ _ _ _ => rfl
    | acc a f e c => cases f with
      | none => rfl
      | some f => exact absurd h2 (h1 a f e c)
  | none =>
    cases h3 : tInh E h.objs (.ho i) k with
    | none => rfl
    | some q => cases q with
      | data _ _ _ _ => rfl
      | acc a f e c => cases f with
        | none => rfl
        | some f => exact absurd h3 (hi a f e c)

theorem ret_eta (h : H P) : (Prg.ret (Res.ok () h) : Prg (SV P) (Res P Unit)) =
    Prg.ret (Res.ok () (H.mk h.prx h.objs h.nsrc h.rx h.run h.untrack h.owned h.warns h.log h.inits)) := by cases h; rfl

/-- PutValue on such a value: only the objects of the memory change. -/
theorem putMember_plain {h : H P} {o : XJ P} {k : PKey} (hp : PlainFor E h o k) (v : XJ P) :
    ∃ os, putMember E o k v h = .ret (.ok () { h with objs := os }) ∧
      ∀ i ob, o = .ho i → h.objs[i]? = some ob → os = lset h.objs i (ordSet E ob k v) := by
  obtain ⟨h1, h2, h3⟩ := hp
  cases o with
  | undef => exact absurd rfl h1.1
  | prim p => exact absurd rfl (h1.2 p)
  | prx i => cases h2
  | ext a =>
    refine ⟨h.objs, ?_, fun _ _ hh => by cases hh⟩
    simp only [putMember, h2, h3]
    exact ret_eta h
  | ho i =>
    cases ho : h.objs[i]? with
    | none =>
      refine ⟨h.objs, ?_, fun j ob hh hj => ?_⟩
      · show objSet E i k v h = _
        unfold objSet; simp only [ho]
        exact ret_eta h
      · cases hh; rw [ho] at hj; cases hj
    | some ob =>
      refine ⟨lset h.objs i (ordSet E ob k v), ?_, fun j ob' hh hj => ?_⟩
      · simp [putMember, setVal, proxyOf, objSet, ho]
      · cases hh; rw [ho] at hj; cases hj; rfl

theorem propOf_putKey (l : List (PKey × XJ P)) (k : PKey) (v : XJ P) : propOf (putKey l k v) k = some v := by
  induction l with
  | nil => simp [putKey, propOf]
  | cons q l ih =>
    obtain ⟨k', w⟩ := q
    unfold putKey
    split
    · simp [propOf]
    · rename_i hne; simp [propOf, hne, ih]

/-- The machine after a program whose run performs no Set: every source of the program has its value and version, every derived its status, and every effect its status and its
  place in the schedule. (The memory cell is not a source of a program; the hypothesis `hc` says that the reaction does not depend on it.) -/
theorem no_set_machine {g : Graph (SV P)} (body : M P Unit) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h)
    (hs : setsOf ((body (endRun h)).exec g.srcEquals st.src.val).2.1 = []) :
    (∀ s, s ≠ cell → (topRun g (top body) st).src.val s = st.src.val s) ∧
    (∀ j, ¬ DependsOn st.ds (.src cell) j → (topRun g (top body) st).ds.status j = st.ds.status j) ∧
    (∀ e, ¬ EffDependsOn st (.src cell) e → (topRun g (top body) st).effStatus e = st.effStatus e ∧ (e ∈ (topRun g (top body) st).sched ↔ e ∈ st.sched)) := by
  refine ⟨fun s hne => ?_, fun j hj => ?_, fun e he => no_set body hm hs he⟩
  · rw [top_acts body st h hm, hs, set_src_val_eq]
    split
    · rfl
    · exact fset_ne _ _ hne
  · rw [top_acts body st h hm, hs]
    exact (propagation_exact (g := g) st cell _).1 j hj

/-- **A mutation of a prop value that is not a state proxy changes the object, and updates nothing** (props.mutate.plain). In every state of the machine, let a component evaluate, outside
  reactions, an assignment or an update expression rooted at a prop, with a member chain of any length, whose object `r` is not a state proxy; and let no setter of the props object be called for it (the
  exception of bindable.mutation.notify, `mutate_notified`). Then the run performs no Set at all: every source of the program keeps its value, every derived its status, and every effect, of the parent, of the child or of another component,
  its status and its place in the schedule, so that nothing that reads the value runs again. If `r` is an ordinary object `i`, the object has the new property afterwards. Development mode does not
  change this. -/
theorem plain_mutation {g : Graph (SV P)} (hE : EnvQuiet E) {I : Inst P} (hA : ∀ k, QuietOp (propGet I.args k)) {m : Mutation P} (hu : m.upd.Quiet)
    {st : St (SV P)} {h h2 : H P} (hm : st.src.val cell = .mem h) {r v : XJ P} (hc : Computes E g.srcEquals st.src.val I.args m (endRun h) r v h2)
    (hp : PlainFor E h2 r m.last.key) (hn : notified I m.root = none) :
    setsOf ((mutate E I m (endRun h)).exec g.srcEquals st.src.val).2.1 = [] ∧
    ((∀ s, s ≠ cell → (topRun g (top (mutate E I m)) st).src.val s = st.src.val s) ∧
      (∀ j, ¬ DependsOn st.ds (.src cell) j → (topRun g (top (mutate E I m)) st).ds.status j = st.ds.status j) ∧
      (∀ e, ¬ EffDependsOn st (.src cell) e → (topRun g (top (mutate E I m)) st).effStatus e = st.effStatus e ∧
        (e ∈ (topRun g (top (mutate E I m)) st).sched ↔ e ∈ st.sched))) ∧
    (∀ i ob, r = .ho i → h2.objs[i]? = some ob →
      ((mutate E I m (endRun h)).exec g.srcEquals st.src.val).1.mem.objs[i]? = some (ordSet E ob m.last.key v)) := by
  obtain ⟨_, B, hB, hrun⟩ := mutate_run hE hA hu hc
  obtain ⟨os, hput, hobj⟩ := putMember_plain hp v
  have hq : QuietOp (M.bind (notify I m.root) (fun _ => check E I m)) := by
    refine .bind ?_ (fun _ => quiet_check hA hE m)
    unfold notify; rw [hn]; exact .pure _
  obtain ⟨q1, q2, q3⟩ := hq.quiet g.srcEquals st.src.val { h2 with objs := os }
  have hput' : (putMember E r m.last.key v h2).exec g.srcEquals st.src.val = (.ok () { h2 with objs := os }, [], st.src.val) := by rw [hput]; rfl
  rw [bind_ok hput'] at hrun
  have hs : setsOf ((mutate E I m (endRun h)).exec g.srcEquals st.src.val).2.1 = [] := by
    rw [hrun]; simp only [setsOf_append, hB, q2, List.nil_append]
  refine ⟨hs, no_set_machine _ hm hs, fun i ob hr ho => ?_⟩
  rw [hrun]
  obtain ⟨l, hl⟩ := q3.objs
  simp only [hl]
  have h3 : os[i]? = some (ordSet E ob m.last.key v) := by rw [hobj i ob hr ho]; exact lset_self _ _ _ _ ho
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h3).1).trans h3

/-- The new property of an ordinary object is what a later read of it gives (props.mutate.plain: the object is changed). -/
theorem ordSet_read (os : List (HObj P)) {i : Nat} {arr : Bool} {props : List (PKey × XJ P)} {len : Nat} {k : PKey} (hk : ¬ (arr = true ∧ k = PKey.length)) (v : XJ P)
    {h : H P} (hi : h.objs[i]? = some (ordSet E (.ord arr props len) k v)) : vGet E (.ho i) k h = .ret (.ok v h) := by
  refine vGet_plain i k h.objs v (.inl ⟨true, true, true, ?_⟩) h rfl
  simp only [ordSet, hk, ite_false] at hi
  simp [tGop, hi, hk, propOf_putKey]

/-! ### Values that are state proxies -/

/-- PutValue on a state proxy is StateProxySet. -/
theorem putMember_proxy {o : XJ P} {i : Nat} (hp : proxyOf E o = some i) (k : PKey) (v : XJ P) : putMember E o k v = proxySetX E i k v := by
  cases o with
  | prx j => cases hp; rfl
  | ext a => simp only [putMember, hp]
  | _ => cases hp

/-- **A mutation of a prop value that is a state proxy updates every reader of the property** (props.mutate.proxy). In every reachable state, let a component evaluate, outside reactions, an assignment or
  an update expression rooted at a prop, with a member chain of any length, whose object `r` is the state proxy `i`; let the property have the source `s` (a property that a reaction has read has one,
  `reader_depends`), and let `pv` be CreateStateProxy(v). If StrictEquals finds `pv` different from the current value, every live effect that depends on the property, directly or through deriveds, is scheduled
  after the mutation: the theorem does not distinguish the effects of the parent, of the child, or of any other component. It holds whether the prop is bound or not, in development and production mode, and whatever a
  setter that is called after the mutation does, also when the mutation throws after the write. -/
theorem proxy_mutation_schedules {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals) (hE : EnvQuiet E) {I : Inst P}
    (hA : ∀ k, QuietOp (propGet I.args k)) {m : Mutation P} (hu : m.upd.Quiet) {st : St (SV P)} (hr : Reachable g st) {h h2 : H P} (hm : st.src.val cell = .mem h)
    {o v : XJ P} (hc : Computes E g.srcEquals st.src.val I.args m (endRun h) o v h2) {i : Nat} (hi : proxyOf E o = some i) {r : PR P} (hp : prxAt h2 i = some r) {s : Nat}
    (hsr : srcOf r.sources m.last.key = some s) (hk : ¬ (r.isArray = true ∧ m.last.key = PKey.length)) (hs : s < h.nsrc) :
    ∃ pv h3, proxify E v h2 = .ret (.ok pv h3) ∧
      (svEq E.O (.js pv) (cur h st.src.val s) = false → ∀ e, e < g.nEff → st.live e = true → e ∉ st.held → EffDependsOn st (.src s) e →
        e ∈ (topRun g (top (mutate E I m)) st).sched) := by
  obtain ⟨hx, B, hB, hrun⟩ := mutate_run hE hA hu hc
  have hs2 : s < h2.nsrc := Nat.lt_of_lt_of_le hs hx.nsrc
  have hcur : cur h2 st.src.val s = cur h st.src.val s := hx.cur st.src.val hs
  obtain ⟨pv, h3, h4, _, h5⟩ := psetX_run (E := E) hO hp hsr hk hs2 (mayWrite_of _ _ (.inl hx.rx)) st.src.val v
  refine ⟨pv, h3, h4, fun hv e he hl hh hd => ?_⟩
  have hput : ∃ L, setsOf ((putMember E o m.last.key v h2).exec g.srcEquals st.src.val).2.1 = (s, .js pv) :: L := by
    rw [putMember_proxy hi, (proxySetX_sets _ _ _ _ _ _).1, h5]
    simp only [List.cons_append, setsOf, setsOf_append, setsOf_setActs, hcur, hv, ite_true]
    exact ⟨_, rfl⟩
  have hall : ∃ L, setsOf ((mutate E I m (endRun h)).exec g.srcEquals st.src.val).2.1 = (s, .js pv) :: L := by
    obtain ⟨L, hL⟩ := hput
    rw [hrun]
    simp only [setsOf_append, hB, List.nil_append]
    unfold M.bind
    rw [Prg.exec_bind]
    simp only [setsOf_append, hL, List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := hall
  rw [top_acts _ st h hm, hL]
  refine set_sched_mono _ _ _ (setAll_sched_mono L (set g st s (.js pv)) ?_)
  exact (propagation_effects hgr hrm hr s _ (changes_machine hO hv) e he hl hh hd).2

/-- Set does not change what an effect depends on. -/
theorem dependsOn_set {g : Graph (SV P)} (st : St (SV P)) (t : Nat) (v : SV P) {q : Sig} {e : Nat} (hd : EffDependsOn st q e) : EffDependsOn (set g st t v) q e := by
  obtain ⟨d, h1, h2⟩ := hd
  have key : ∀ (ds' : DSt (SV P)), ds'.deps = st.ds.deps → ∀ j, DependsOn st.ds q j → DependsOn ds' q j := by
    intro ds' hds j hj
    induction hj with
    | direct h5 h6 => exact .direct (by rw [hds]; exact h5) h6
    | trans h5 h6 _ ih => exact .trans (by rw [hds]; exact h5) h6 ih
  obtain ⟨_, _, _, a4, _, a6, _⟩ := set_ds (g := g) st t v
  exact ⟨d, by rw [a6]; exact h1, h2.imp id (fun ⟨j, h3, h4⟩ => ⟨j, h3, key _ a4 j h4⟩)⟩

/-- A list of Sets after which a source has another value schedules every live effect that depends on it. -/
theorem setAll_change {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {s e : Nat} (he : e < g.nEff) : ∀ (l : List (Nat × SV P)) (st : St (SV P)), Reachable g st →
    st.live e = true → e ∉ st.held → EffDependsOn st (.src s) e → (setAll g l st).src.val s ≠ st.src.val s → e ∈ (setAll g l st).sched
  | [], _, _, _, _, _, hne => absurd rfl hne
  | (t, v) :: l, st, hr, hl, hh, hd, hne => by
    unfold setAll at hne ⊢
    by_cases ht : t = s ∧ g.srcEquals t v (st.src.val t) = false
    · obtain ⟨rfl, hv⟩ := ht
      exact setAll_sched_mono l _ (propagation_effects hgr hrm hr t v (by rw [hv]; simp) e he hl hh hd).2
    · have hval : (set g st t v).src.val s = st.src.val s := by
        rw [set_src_val_eq]
        split
        · rfl
        · rename_i hv
          exact fset_ne _ _ (fun hst => ht ⟨hst.symm, by simpa using hv⟩)
      obtain ⟨a1, a2, _⟩ := set_life g st t v
      refine setAll_change hgr hrm he l _ (.set t v hr) ?_ ?_ (dependsOn_set st t v hd) (by rw [hval]; exact hne)
      · simp only [St.live, a1, a2]; exact hl
      · rw [set_held]; exact hh

/-- **Whatever state a mutation changes, all its readers are updated** (props.mutate.proxy), with no assumption about the prop, the member chain, the key or the values: `length` of an array, whose assignment also removes elements, a key that did not
  exist, a setter of the object that writes other state, and a setter of the props object that is called afterwards. If a source has another value after the mutation, every live effect that depends on it, directly or through deriveds, in whatever component,
  is scheduled. -/
theorem mutation_change_schedules {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (I : Inst P) (m : Mutation P) {st : St (SV P)} (hr : Reachable g st) {h : H P}
    (hm : st.src.val cell = .mem h) {s : Nat} (hs : s ≠ cell) (hne : (topRun g (top (mutate E I m)) st).src.val s ≠ st.src.val s) {e : Nat} (he : e < g.nEff) (hl : st.live e = true)
    (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e) : e ∈ (topRun g (top (mutate E I m)) st).sched := by
  rw [top_acts _ st h hm] at hne ⊢
  refine set_sched_mono _ _ _ (setAll_change hgr hrm he _ st hr hl hh hd ?_)
  rw [set_src_val_eq] at hne
  split at hne
  · exact hne
  · rwa [fset_ne _ _ hs] at hne

/-- **After the flush, every reader has the current values** (props.mutate.proxy). In every state of the extended machine, let a component perform any mutation of a prop value, and let the flush after it complete. Then every live effect
  that is not held back, suspended or failed is clean, and every value that its last run read is the current one: also those of the state that the mutation changed, in the parent and in the child. -/
theorem proxy_mutation_current {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (I : Inst P) (m : Mutation P) {st st' : St (SV P)} (hx : SReach g st) (n : Nat)
    (hf : flush g n (topRun g (top (mutate E I m)) st) = .ok st') (e : Nat) (he : e < g.nEff) (hl : st'.live e = true) (hh : e ∉ st'.held)
    (hs : st'.susp e = false ∨ st'.effDeps e ≠ []) (hfl : e ∉ st'.failed) :
    st'.effStatus e = .clean ∧ ∀ d ∈ st'.effDeps e, d.val = trueVal g st'.src d.sig :=
  let h1 := sx_no_lost_updates hgr hrm (.top (mutate E I m) hx) n hf e he hl hh hs hfl
  ⟨h1.1, fun d hd => (h1.2.2.1 d hd).2.1⟩

/-- CreateStateProxy with sources that the running reaction does not own. -/
theorem proxifyO_ret (v : XJ P) (h : H P) : ∃ pv h', proxifyO E false v h = .ret (.ok pv h') ∧ h'.untrack = h.untrack ∧ h'.run = h.run ∧ h'.rx = h.rx ∧ h'.owned = h.owned ∧
    ∃ l, h'.prx = h.prx ++ l := by
  have hmk : ∀ arr, ∃ pv h', mkProxyO E false v arr h = .ret (.ok pv h') ∧ h'.untrack = h.untrack ∧ h'.run = h.run ∧ h'.rx = h.rx ∧ h'.owned = h.owned ∧
      ∃ l, h'.prx = h.prx ++ l := by
    intro arr
    cases arr
    · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
    · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
  unfold proxifyO
  split
  · exact ⟨v, h, rfl, rfl, rfl, rfl, rfl, [], by simp⟩
  · split
    · exact hmk false
    · exact hmk true
    · exact ⟨v, h, rfl, rfl, rfl, rfl, rfl, [], by simp⟩

/-- A property of a target for which a read by a reaction gives a source (sec-stateproxyget step 4): one that the target does not have, or a writable own data property. -/
def Sourced (E : Env P) (h : H P) (t : XJ P) (k : PKey) : Prop := tHas E h.objs t k = false ∨ ∃ v en c, tGop E h.objs t k = some (.data v true en c)

/-- [[Get]] of a state proxy that was not created by the running reaction: afterwards the property has a source, and the read recorded it. -/
theorem pget_records {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {k : PKey} (hp : prxAt h i = some r) (hu : h.untrack = false)
    (hown : ∀ s ∈ h.owned, s < h.nsrc) (hsrc : ∀ s, srcOf r.sources k = some s → s ∉ h.owned) (hb : ownAs h r.born = false) (ht : Sourced E h r.target k) :
    ∃ s v h' A, (pget E i k h).exec eq σ = (.ok v h', A, σ) ∧ s ∈ Prg.Act.tracked A ∧ ∃ r', prxAt h' i = some r' ∧ srcOf r'.sources k = some s := by
  cases hsr : srcOf r.sources k with
  | some s =>
    exact ⟨s, _, h, [.get s], pget_src E eq σ h i r k s hp hsr hu (hsrc s hsr), by simp [Prg.Act.tracked], r, hp, hsr⟩
  | none =>
    -- the initial value
    have hinit : ∃ x h1, initial E r.born r.target k (tHas E h.objs r.target k) h = .ret (.ok x h1) ∧ h1.untrack = h.untrack ∧ h1.run = h.run ∧ h1.rx = h.rx ∧
        h1.owned = h.owned ∧ (∃ l, h1.prx = h.prx ++ l) ∧ h.nsrc ≤ h1.nsrc := by
      cases hh : tHas E h.objs r.target k with
      | false => exact ⟨.missing, h, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp⟩, Nat.le_refl _⟩
      | true =>
        rcases ht with ht | ⟨v, en, c, ht⟩
        · rw [hh] at ht; cases ht
        · obtain ⟨pv, h1, e1, e2, e3, e4, e5, e6⟩ := proxifyO_ret (E := E) v h
          have hle : h.nsrc ≤ h1.nsrc := by
            have := ((QuietOp.proxifyO E false v).quiet eq σ h).2.2.nsrc
            rw [e1] at this; exact this
          refine ⟨.js pv, h1, ?_, e2, e3, e4, e5, e6, hle⟩
          simp only [initial, ite_true, bind, pure, M.bind, tGet, ht, M.pure, Prg.bind, hb, e1]
    obtain ⟨x, h1, e1, e2, e3, e4, e5, ⟨l, e6⟩, e7⟩ := hinit
    have hp1 : prxAt h1 i = some r := by
      unfold prxAt at hp ⊢; rw [e6]
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1).trans hp
    have hb1 : ownAs h1 r.born = false := by unfold ownAs inReaction at hb ⊢; rw [e4, e3]; exact hb
    have hcond : (!tHas E h.objs r.target k || tracked E h.objs r.target k) = true := by
      rcases ht with ht | ⟨v, en, c, ht⟩
      · simp [ht]
      · simp [tracked, ht]
    have hno : h1.nsrc ∉ h1.owned := fun hin => by
      rw [e5] at hin; exact absurd (hown _ hin) (by omega)
    have happ : ∀ l : List (PKey × Nat), srcOf l k = none → srcOf (l ++ [(k, h1.nsrc)]) k = some h1.nsrc := by
      intro l; induction l with
      | nil => intro _; simp [srcOf]
      | cons q l ih =>
        obtain ⟨k', s'⟩ := q
        intro hq
        simp only [srcOf, List.cons_append] at hq ⊢
        split at hq
        · cases hq
        · rename_i hne; simp only [hne, ite_false]; exact ih hq
    let r' : PR P := { r with sources := r.sources ++ [(k, h1.nsrc)] }
    let h2 : H P := { h1 with nsrc := h1.nsrc + 1, inits := h1.inits ++ [(h1.nsrc, x)] }
    let h3 : H P := { h2 with prx := lset h1.prx i r' }
    refine ⟨h1.nsrc, decode (M.resolve h3 h1.nsrc (σ h1.nsrc)), h3, [.get h1.nsrc], ?_, by simp [Prg.Act.tracked], r', lset_self _ _ _ _ hp1, happ _ hsr⟩
    unfold pget
    simp only [hp, hsr, hcond, ite_true]
    unfold M.bind
    rw [e1]
    simp only [Prg.bind, createProp, hp1, hb1, M.bind, M.newSrc, Bool.false_eq_true, ite_false]
    have hadd : addSource i k h1.nsrc h2 = .ret (.ok () h3) := by
      unfold addSource
      have : prxAt h2 i = some r := hp1
      rw [this]
    have hadd' : addSource i k h1.nsrc { h1 with nsrc := h1.nsrc + 1, owned := h1.owned, inits := h1.inits ++ [(h1.nsrc, x)] } = .ret (.ok () h3) := hadd
    rw [hadd']
    have hu3 : h3.untrack = false := e2.trans hu
    have ho3 : h1.nsrc ∉ h3.owned := hno
    simp [Prg.bind, M.pure, M.getS, hu3, ho3, Prg.exec]

/-- **Whatever reads a property of a state proxy through a prop, or through the variable of the ancestor that owns it, depends on the source of the property** (props.mutate.proxy), so that `proxy_mutation_schedules` applies to it. In
  every state of the machine, let the function of the effect `e` evaluate `rd`, any reads that give the state proxy `i`: the read of the parent's variable, of the child's prop and a chain of members of it, or of the prop of a grandchild; then
  read the property `k`, and then do anything. The proxy was not created by this run. After the run, the property has a source, and the effect depends on it. -/
theorem reader_depends {g : Graph (SV P)} (hv : g.variant = .spec) {e : Nat} {kd : RK} {rd : M P (XJ P)} {k : PKey} {rest : XJ P → M P Unit}
    (hge : g.eff e = react kd (M.bind rd (fun o => M.bind (getMember E o k) rest))) {st : St (SV P)} {h h1 : H P} (hm : st.src.val cell = .mem h) {o : XJ P} {B : List (Prg.Act (SV P))}
    (hrd : (rd (startRun kd h)).exec g.srcEquals st.src.val = (.ok o h1, B, st.src.val)) {i : Nat} (hi : proxyOf E o = some i) {r : PR P} (hp : prxAt h1 i = some r)
    (hu : h1.untrack = false) (hown : ∀ s ∈ h1.owned, s < h1.nsrc) (hsrc : ∀ s, srcOf r.sources k = some s → s ∉ h1.owned) (hb : ownAs h1 r.born = false)
    (ht : Sourced E h1 r.target k) :
    ∃ s h2 r', EffDependsOn (runEff g e st) (.src s) e ∧ prxAt h2 i = some r' ∧ srcOf r'.sources k = some s ∧
      ∃ v B1, (getMember E o k h1).exec g.srcEquals st.src.val = (.ok v h2, B1, st.src.val) := by
  obtain ⟨s, v, h2, A, h3, h4, r', h5, h6⟩ := pget_records (E := E) (eq := g.srcEquals) (σ := st.src.val) hp hu hown hsrc hb ht
  have hg : (getMember E o k h1).exec g.srcEquals st.src.val = (.ok v h2, A, st.src.val) := by
    have h7 : o ≠ .undef := by rintro rfl; cases hi
    simp only [getMember, h7, ite_false, vGet, hi]; exact h3
  refine ⟨s, h2, r', ?_, h5, h6, v, A, hg⟩
  have hd := react_run_deps g hv e kd _ hge st h hm
  have hmem : Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
    rw [hd]
    refine Rows46.mem_addSigs _ _ _ (List.mem_map_of_mem ?_)
    rw [bind_ok hrd, bind_ok hg]
    have happ : ∀ l l' : List (Prg.Act (SV P)), Prg.Act.tracked (l ++ l') = Prg.Act.tracked l ++ Prg.Act.tracked l' := by
      intro l l'; induction l with
      | nil => rfl
      | cons a l ih => cases a <;> simp [Prg.Act.tracked, ih]
    simp only [happ]
    exact List.mem_append_right _ (List.mem_append_left _ h4)
  obtain ⟨d, hd1, hd2⟩ := List.mem_map.mp hmem
  exact ⟨d, hd1, .inl hd2⟩

/-! ### The call of the setter of the props object -/

/-- **The setter is called once, with the current value, after a mutation of a bound bindable prop whose binding is a store subscription, or whose parent is in legacy mode** (bindable.mutation.notify). For every member chain rooted at the local
  binding, every assignment and update expression, every getter and every setter, the evaluation is: the evaluation of the expression itself, a read of the prop, and one call of the setter with the value read. Nothing else is
  performed, also in development mode. The value is read after the mutation, and it does not matter whether it is a state proxy, nor whether the mutation changed anything. -/
theorem mutate_notified {I : Inst P} {m : Mutation P} {d : Field P} (hroot : m.root = .prop d) (hbd : d.bindable = true) {store : Bool} {get : M P (XJ P)} {set : XJ P → M P Unit}
    (hb : argOf I.args d.key = some (.bind store get set)) (hs : store = true ∨ I.legacyParent = true) :
    mutate E I m = M.bind (plain E I.args m) (fun _ => M.bind (readLocal I.args d) set) := by
  have h1 : check E I m = M.pure () := by unfold check; rw [hroot]; simp [boundOrUnset, hb]
  have h2 : notify I m.root = M.bind (readLocal I.args d) set := by
    unfold notify notified
    rw [hroot]
    have h3 : setterOf I.args d = some (store, set) := by simp [setterOf, hbd, hb]
    have h4 : (store || I.legacyParent) = true := by simpa using hs
    simp only [h3, h4, ite_true]
  unfold mutate
  rw [h1, h2]
  refine congrArg (M.bind _) (funext fun _ => ?_)
  exact bind_unit _

/-- A prop `d` of `I` is bound to a store subscription whose setter is `set`: by the parent, or by a parent that passes on, with `bind:`, a bindable prop that is itself bound to it in this way
  (bindable.mutation.notify). -/
inductive ToStore (set : XJ P → M P Unit) : Inst P → Field P → Prop where
  | direct {I : Inst P} {d : Field P} {get : M P (XJ P)} : argOf I.args d.key = some (.bind true get set) → ToStore set I d
  | through {I J : Inst P} {d e : Field P} : ToStore set I d → d.bindable = true → argOf J.args e.key = some (bindAttr E I d) → ToStore set J e

/-- Such a prop has a binding that counts as a store subscription, and its setter is the one of the store. -/
theorem ToStore.arg {set : XJ P → M P Unit} {I : Inst P} {d : Field P} (h : ToStore (E := E) set I d) : ∃ get, argOf I.args d.key = some (.bind true get set) := by
  induction h with
  | direct hb => exact ⟨_, hb⟩
  | @through I J d e _ hbd hb ih =>
    obtain ⟨get, ih⟩ := ih
    have h3 : setterOf I.args d = some (true, set) := by simp [setterOf, hbd, ih]
    have h4 : writeLocal E I.args d = set := by funext v; simp [writeLocal, h3]
    exact ⟨readLocal I.args d, by rw [hb, bindAttr, h3, h4]⟩

/-- **A mutation sets the store also at the end of a chain of bound props** (bindable.mutation.notify): the evaluation is that of the expression, a read of the prop, and one call of the setter of the
  store with the value read, for every number of components between the store subscription and the prop. -/
theorem mutate_notified_store {set : XJ P → M P Unit} {I : Inst P} {d : Field P} (h : ToStore (E := E) set I d) (hbd : d.bindable = true) {m : Mutation P} (hroot : m.root = .prop d) :
    mutate E I m = M.bind (plain E I.args m) (fun _ => M.bind (readLocal I.args d) set) := by
  obtain ⟨get, hb⟩ := h.arg
  exact mutate_notified hroot hbd hb (.inl rfl)

/-- The converse, for the last sentence: a prop that is passed on with `bind:` counts as a store subscription only if it is bindable and its own binding does. (An unbound prop, one that is not bindable
  and one whose binding is no store subscription give a binding to which `mutate_not_notified` applies.) -/
theorem bindAttr_store (E : Env P) (I : Inst P) (d : Field P) : (∃ get set, bindAttr E I d = .bind true get set) ↔
    d.bindable = true ∧ ∃ get set, argOf I.args d.key = some (.bind true get set) := by
  unfold bindAttr setterOf
  cases hbd : d.bindable with
  | false => simp
  | true =>
    cases ha : argOf I.args d.key with
    | none => simp
    | some a => cases a <;> simp

/-- Two lists of attributes with the same names, the same getters, and the same props bound: they differ in setters, and in which bindings are store subscriptions. -/
structure SameGet (A A' : Args P) (d : Field P) : Prop where
  read : ∀ k, propGet A k = propGet A' k
  bound : (setterOf A d).isSome = (setterOf A' d).isSome

/-- **The setter is not called when the parent is in runes mode and the binding is not a store subscription, nor bound to one through bound props (`bindAttr_store`)** (bindable.mutation.notify, last sentence; bindable.mutation). For every member chain rooted at the local binding of a bound prop, and every assignment
  and update expression, the evaluation is that of the expression itself, and it is the same for every setter: replacing the setter of the binding by any other one, for example one that throws, changes nothing. -/
theorem mutate_not_notified {I : Inst P} {m : Mutation P} {d : Field P} (hroot : m.root = .prop d) {get : M P (XJ P)} {set : XJ P → M P Unit}
    (hb : argOf I.args d.key = some (.bind false get set)) (hl : I.legacyParent = false) {A' : Args P} (hA' : SameGet I.args A' d) :
    mutate E I m = plain E A' m := by
  have h1 : check E I m = M.pure () := by unfold check; rw [hroot]; simp [boundOrUnset, hb]
  have h2 : notify I m.root = M.pure () := by
    unfold notify notified setterOf
    rw [hroot]
    cases hbd : d.bindable <;> simp [hb, hl, hbd]
  have h3 : readLocal I.args d = readLocal A' d := by
    have h4 : propValue I.args d = propValue A' d := by unfold propValue; rw [hA'.read]
    have h5 := hA'.bound
    unfold readLocal
    rw [h4]
    cases h6 : setterOf I.args d <;> cases h7 : setterOf A' d <;> simp_all
  have h4 : plain E I.args m = plain E A' m := by unfold plain receiver; rw [hroot]; simp only [readRoot, h3]
  unfold mutate
  rw [h1, h2, h4]
  exact bind_unit _

/-- Set by SafeEquals of an object always writes: an object is equal to nothing, itself included. -/
theorem setSafe_object {O : POracle P} {s : Nat} {v : XJ P} (hv1 : v ≠ .undef) (hv2 : ∀ p, v ≠ .prim p) {h : H P} (hs : s < h.nsrc) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) :
    setsOf ((setSafe O s v h).exec eq σ).2.1 = [(s, .js v)] := by
  have : ∀ w, safeEq O (.js v) w = false := by intro w; cases v <;> simp_all [safeEq]
  simp [setSafe, Prg.exec, hs, this, setsOf]

/-- **The readers of the bound variable update, also when the value is not a state proxy** (bindable.mutation.notify, the exception of props.mutate.plain). In every reachable state, let a component mutate the value of a bindable prop, whose
  object `r` is not a state proxy; let the binding be a store subscription, or the parent be in legacy mode, so that the setter of the binding is Set of the source `s` of the subscription or variable, whose [[Equals]] is
  SafeEquals. Then every live effect that depends on `s`, directly or through deriveds, is scheduled, although the object is the same one as before and the mutation itself performs no Set: the only Set is that of the
  setter, with the value of the prop. -/
theorem store_notify_schedules {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hE : EnvQuiet E) {I : Inst P} (hA : ∀ k, QuietOp (propGet I.args k)) {m : Mutation P} (hu : m.upd.Quiet)
    {d : Field P} (hroot : m.root = .prop d) (hbd : d.bindable = true) {store : Bool} {get : M P (XJ P)} {s : Nat}
    (hb : argOf I.args d.key = some (.bind store get (setSafe E.O s))) (hs : store = true ∨ I.legacyParent = true) (hq : ∀ v w, g.srcEquals s v w = safeEq E.O v w)
    {st : St (SV P)} (hr : Reachable g st) {h h2 : H P} (hm : st.src.val cell = .mem h) {r v : XJ P} (hc : Computes E g.srcEquals st.src.val I.args m (endRun h) r v h2)
    (hp : PlainFor E h2 r m.last.key) (hsn : s < h.nsrc)
    {x : XJ P} {h3 h4 : H P} (hput : putMember E r m.last.key v h2 = .ret (.ok () h3)) (hx : ((readLocal I.args d h3).exec g.srcEquals st.src.val).1 = .ok x h4)
    (hx1 : x ≠ .undef) (hx2 : ∀ p, x ≠ .prim p) :
    setsOf ((mutate E I m (endRun h)).exec g.srcEquals st.src.val).2.1 = [(s, .js x)] ∧
    ∀ e, e < g.nEff → st.live e = true → e ∉ st.held → EffDependsOn st (.src s) e → e ∈ (topRun g (top (mutate E I m)) st).sched := by
  obtain ⟨hext, B, hB, hrun⟩ := mutate_run hE hA hu hc
  obtain ⟨os, hput', _⟩ := putMember_plain hp v
  have h3n : h3.nsrc = h2.nsrc := by rw [hput] at hput'; cases hput'; rfl
  obtain ⟨B1, e1, s1, x1⟩ := QuietOp.run (quiet_readLocal hA d) hx
  have hsets : setsOf ((mutate E I m (endRun h)).exec g.srcEquals st.src.val).2.1 = [(s, .js x)] := by
    have h5 : M.bind (notify I m.root) (fun _ => check E I m) = M.bind (M.bind (readLocal I.args d) (setSafe E.O s)) (fun _ => M.pure ()) := by
      have h6 : check E I m = M.pure () := by unfold check; rw [hroot]; simp [boundOrUnset, hb]
      have h7 : setterOf I.args d = some (store, setSafe E.O s) := by simp [setterOf, hbd, hb]
      have h8 : (store || I.legacyParent) = true := by simpa using hs
      rw [h6]; unfold notify notified; rw [hroot]; simp only [h7, h8, ite_true]
    rw [hrun, h5]
    have h9 : (putMember E r m.last.key v h2).exec g.srcEquals st.src.val = (.ok () h3, [], st.src.val) := by rw [hput]; rfl
    rw [bind_ok h9, bind_assoc, bind_ok e1]
    simp only [setsOf_append, hB, s1, List.nil_append]
    have hs4 : s < h4.nsrc := by
      have h10 : h.nsrc ≤ h2.nsrc := hext.nsrc
      have := x1.nsrc; omega
    unfold M.bind
    rw [Prg.exec_bind, setsOf_append, setSafe_object hx1 hx2 hs4]
    cases ((setSafe E.O s x h4).exec g.srcEquals st.src.val).1 <;> simp [M.pure, Prg.exec, setsOf]
  refine ⟨hsets, fun e he hl hh hd => ?_⟩
  rw [top_acts _ st h hm, hsets]
  refine set_sched_mono _ _ _ ?_
  refine (propagation_effects hgr hrm hr s _ ?_ e he hl hh hd).2
  rw [hq]
  cases x <;> simp_all [safeEq]

end SvelteReactivity.Pkg06Props06
