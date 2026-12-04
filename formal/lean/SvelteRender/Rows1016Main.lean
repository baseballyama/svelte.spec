/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 (sec-annex-d-render-rows-1016): the theorems of
  the update machine (`SvelteRender/Rows1016Machine.lean`).

  * `machine_updates`: for every template, every initial value of the sources, every caller and
    `context` option, and every sequence of writes, flushes and `unmount`, the machine logs the
    events of the instance tree driven by the same operations: the instantiation of the mount, and
    for each flush `step` with the values of the sources at that time.
  * `machine_reach`, `machine_flushed`: every state that the machine reaches corresponds to a state
    of the instance tree, and after a flush that state is a state of a run of the instance tree
    (`Reach`) for the current values of the sources, so the theorems of
    `SvelteRender/ComponentsLaws.lean` about runs apply to the machine: the callbacks of a flush in
    post-order (`machine_flush_order`), no event for a flush after which no key changed
    (`machine_flush_same`), the teardowns of `unmount` once each, in post-order, for the current
    instances (`machine_unmount_spec`).
  * `machine_flush_render`: the callbacks of every flush of the machine are those of instances
    whose content `render` puts in the DOM for the current values of the sources.
  * `machine_flush_phases`: in every reachable state, a flush logs the work of the block effects
    and then the callbacks of the user effects (reactivity.effect.order-update).
  * `machine_store`: in every reachable state, the [[Parent]] links go down and every operation
    keeps every existing context record (records are only added).
  * `machine_d1_mount`, `machine_d1_unmount`: on a mount, its flush and `unmount`, the machine
    runs the callbacks and teardowns that the reactivity machine of Annex D.1 runs for the static
    effect tree of the instances (`machine_mount`, `machine_unmount`). The D.1 graph is that of
    the instance tree of the mount; no update of the machine is connected to D.1.
-/
import SvelteRender.Rows1016Sim
import SvelteRender.LinkRender

namespace SvelteRender.Upd

open SvelteRender.Comp

set_option linter.unusedSectionVars false

variable {K V : Type}

/-! ## States -/

/-- A state of the machine corresponds to a state of the instance tree
    (sec-annex-d-render-components): the same keys (sec-reactivity-sources) and events, a store
    whose [[Parent]] links go down (sec-component-context-record), and corresponding effects whose
    statuses meet the invariant of MarkReactions (sec-markreactions). -/
def SimS (st : MS K V) (ts : TS K V) : Prop :=
  st.src = ts.keys ∧ st.log = ts.log ∧ WF st.store ∧
    match st.root, ts.effs with
    | some r, some es => corrL st.store r.2 es ∧ curL st.src r.2
    | none, none => True
    | _, _ => False

section ops
variable [DecidableEq K]

/-- The store of the root context of `mount` (sec-mount step 2.b). -/
theorem mount_store (caller : List (Option (CMap K V))) (opt : Option (CMap K V)) :
    WF (storeOf caller ++ [⟨topOf caller, opt⟩]) ∧
      CtxOk (storeOf caller ++ [⟨topOf caller, opt⟩]) (some caller.length) ∧
      chainOpt (storeOf caller ++ [⟨topOf caller, opt⟩]) (some caller.length) = opt :: caller := by
  have hl := storeOf_length caller
  have hp : ∀ j, topOf caller = some j → j < (storeOf caller).length := by
    intro j hj; have := topOf_ok caller; rw [hj] at this; exact this
  refine ⟨wf_append (storeOf_wf caller) hp, by simp [CtxOk, hl], ?_⟩
  have hget : (storeOf caller ++ [⟨topOf caller, opt⟩] : Store K V)[caller.length]? =
      some ⟨topOf caller, opt⟩ := by
    rw [List.getElem?_append_right (by omega)]; simp [hl]
  show chainOf _ caller.length = _
  rw [chainOf_rec hget (fun j hj => by have := hp j hj; omega)]
  rw [chainOpt_ext (Ext.append (storeOf caller) _) (topOf_ok caller), chain_storeOf]

theorem sim_mount (src : Nat → Option Nat) (caller : List (Option (CMap K V))) (opt : Option (CMap K V))
    (t : Tmpl K V) : SimS (mountM src caller opt t) (treeMount src caller opt t) := by
  obtain ⟨hw, hc, hch⟩ := mount_store caller opt
  have h := inst_sim src t (some caller.length) [] _ hw hc
  rw [hch] at h
  exact ⟨rfl, h.ev, h.wf, h.corr, okL_cur src _ h.ok⟩

theorem sim_set {st : MS K V} {ts : TS K V} (h : SimS st ts) (i : Nat) (v : Option Nat) :
    SimS (setM i v st) (treeOp (.set i v) ts) := by
  obtain ⟨src, store, root, log⟩ := st
  obtain ⟨keys, effs, tlog⟩ := ts
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2
  by_cases hv : src i = v
  · have hk : (fun j => if j = i then v else src j) = src := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hv]
      · simp [hj]
    simp only [setM, hv, ite_true, treeOp, hk]
    exact ⟨rfl, rfl, h3, h4⟩
  · simp only [setM, hv, ite_false, treeOp]
    refine ⟨rfl, rfl, h3, ?_⟩
    cases root with
    | none => cases effs with
      | none => trivial
      | some _ => exact h4.elim
    | some r => cases effs with
      | none => exact h4.elim
      | some es => exact ⟨markL_corr i r.2 es h4.1, markL_cur src i v r.2 h4.2⟩

theorem sim_flush {st : MS K V} {ts : TS K V} (h : SimS st ts) : SimS (flushM st) (treeOp .flush ts) := by
  obtain ⟨src, store, root, log⟩ := st
  obtain ⟨keys, effs, tlog⟩ := ts
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2
  cases root with
  | none => cases effs with
    | none => exact ⟨rfl, rfl, h3, trivial⟩
    | some _ => exact h4.elim
  | some r => cases effs with
    | none => exact h4.elim
    | some es =>
      obtain ⟨cx, ns⟩ := r
      obtain ⟨a, b⟩ := h4
      have x := travL_sim src ns es store h3 a b
      have y := runL_sim (store := (travL src ns store).1) src _ _ x.corr
      simp only [flushM, treeOp, step]
      refine ⟨rfl, ?_, x.wf, y.2.1, okL_cur _ _ (y.2.2 x.ok)⟩
      rw [List.append_assoc, x.ev, y.1]

theorem sim_unmount {st : MS K V} {ts : TS K V} (h : SimS st ts) :
    SimS (unmountM st) (treeOp .unmount ts) := by
  obtain ⟨src, store, root, log⟩ := st
  obtain ⟨keys, effs, tlog⟩ := ts
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2
  cases root with
  | none => cases effs with
    | none => exact ⟨rfl, rfl, h3, trivial⟩
    | some _ => exact h4.elim
  | some r => cases effs with
    | none => exact h4.elim
    | some es =>
      simp only [unmountM, treeOp, unmount]
      refine ⟨rfl, ?_, h3, trivial⟩
      rw [destroyL_corr r.2 es h4.1]

theorem sim_op {st : MS K V} {ts : TS K V} (h : SimS st ts) : ∀ o : Op, SimS (o.run st) (treeOp o ts)
  | .set i v => sim_set h i v
  | .flush => sim_flush h
  | .unmount => sim_unmount h

/-- **The machine runs the updates of the instance tree** (sec-mount, sec-set,
    sec-markreactions, sec-flush, sec-traverseeffecttree, sec-isdirty, sec-runeffect,
    sec-updatebranchslot, sec-createeffect, sec-destroyeffect, sec-runusereffects,
    sec-instantiatecomponent, sec-getcontextmap, sec-unmount): for every template, every initial
    value of the sources, every caller and `context` option and every sequence of writes, flushes
    and `unmount`, the events that the machine logs (the instance scripts' `console.log` calls and
    context reads, the callbacks of user effects, the removals of DOM and the teardowns) are those
    of the instance tree driven by the same operations, in the same order. The machine decides which
    block effects run from the statuses that MarkReactions sets, which branch to keep from the key
    of its branch, and which context map a script reads by walking the [[Parent]] links of its
    store; the instance tree compares the keys of the slots with the new keys and carries the
    chains of maps. -/
theorem machine_updates (src : Nat → Option Nat) (caller : List (Option (CMap K V)))
    (opt : Option (CMap K V)) (t : Tmpl K V) (ops : List Op) :
    SimS (ops.foldl (fun st o => o.run st) (mountM src caller opt t))
      (ops.foldl (fun ts o => treeOp o ts) (treeMount src caller opt t)) := by
  have : ∀ (ops : List Op) (st : MS K V) (ts : TS K V), SimS st ts →
      SimS (ops.foldl (fun st o => o.run st) st) (ops.foldl (fun ts o => treeOp o ts) ts) := by
    intro ops
    induction ops with
    | nil => intro st ts h; exact h
    | cons o os ih => intro st ts h; exact ih _ _ (sim_op h o)
  exact this ops _ _ (sim_mount src caller opt t)

end ops

/-! ## Reachable states -/

section reach
variable [DecidableEq K] {src : Nat → Option Nat} {caller : List (Option (CMap K V))}
  {opt : Option (CMap K V)} {t : Tmpl K V}

/-- The states of the instance tree driven by the operations from a mount (sec-mount, sec-set,
    sec-flush, sec-unmount). -/
inductive TReach (src : Nat → Option Nat) (caller : List (Option (CMap K V))) (opt : Option (CMap K V))
    (t : Tmpl K V) : TS K V → Prop
  | mount : TReach src caller opt t (treeMount src caller opt t)
  | op {ts : TS K V} (o : Op) : TReach src caller opt t ts → TReach src caller opt t (treeOp o ts)

/-- **Every reachable state of the machine corresponds to a state of the instance tree** driven by
    the same operations (sec-annex-d-render-rows-1016). -/
theorem machine_reach {st : MS K V} (h : MReach src caller opt t st) :
    ∃ ts, TReach src caller opt t ts ∧ SimS st ts := by
  induction h with
  | mount => exact ⟨_, .mount, sim_mount src caller opt t⟩
  | op o _ ih =>
    obtain ⟨ts, hr, hs⟩ := ih
    exact ⟨_, .op o hr, sim_op hs o⟩

/-- An operation keeps every record of the store of a state that corresponds to the instance tree
    (sec-annex-d-render-rows-1016). -/
theorem ext_op {st : MS K V} {ts : TS K V} (h : SimS st ts) : ∀ o : Op, Ext st.store (o.run st).store
  | .set i v => by
    show Ext st.store (setM i v st).store
    unfold setM; split
    · exact Ext.refl _
    · exact Ext.refl _
  | .unmount => by
    show Ext st.store (unmountM st).store
    unfold unmountM; split
    · exact Ext.refl _
    · exact Ext.refl _
  | .flush => by
    obtain ⟨src, store, root, log⟩ := st
    obtain ⟨keys, effs, tlog⟩ := ts
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    cases root with
    | none => exact Ext.refl _
    | some r =>
      cases effs with
      | none => exact h4.elim
      | some es =>
        obtain ⟨cx, ns⟩ := r
        exact (travL_sim src ns es store h3 h4.1 h4.2).ext

/-- **The context records are only added** (sec-component-context-record,
    sec-instantiatecomponent step 2, sec-getcontextmap step 3.c, sec-setcontext step 3,
    sec-currentcomponentcontext, context.set.no-effect-on-ancestors): in every reachable state, the
    [[Parent]] links of the store go to earlier records; the store extends the store of the
    caller's contexts and the root context of `mount`; and every operation (a write from an event
    handler, `flushSync()`, `unmount`) keeps every existing record, [[Parent]] and [[Contexts]],
    and so the chain of [[Contexts]] of every existing context. A context function writes only the
    record of the component being initialized (GetContextMap step 3.c, setContext step 3), and
    after a component's initialization no statement of its script runs again (a write from an
    event handler has no current component context); only the instances that a flush creates add
    records. -/
theorem machine_store {st : MS K V} (h : MReach src caller opt t st) :
    WF st.store ∧ Ext (storeOf caller ++ [⟨topOf caller, opt⟩]) st.store ∧
      ∀ o : Op, Ext st.store (o.run st).store ∧ WF (o.run st).store ∧
        ∀ i, i < st.store.length → chainOf (o.run st).store i = chainOf st.store i := by
  have hx : Ext (storeOf caller ++ [⟨topOf caller, opt⟩]) st.store := by
    induction h with
    | mount =>
      obtain ⟨hw, hc, _⟩ := mount_store caller opt
      exact (inst_sim src t (some caller.length) [] _ hw hc).ext
    | op o h' ih =>
      obtain ⟨ts', _, hs'⟩ := machine_reach h'
      exact ih.trans (ext_op hs' o)
  obtain ⟨ts, _, hs⟩ := machine_reach h
  exact ⟨hs.2.2.1, hx, fun o => ⟨ext_op hs o, (sim_op hs o).2.2.1,
    fun i hi => chainOf_ext (ext_op hs o) hi⟩⟩

mutual
theorem updE_erased (σ' : Nat → Option Nat) : ∀ (e : Eff K V), eraseE e = e → eraseE (updE σ' e).2 = (updE σ' e).2
  | .user _ _ _ _, h => h
  | .slot s c ch alts key br, h => by
    simp only [eraseE, Eff.slot.injEq] at h
    simp only [updE]
    split
    · simp only [eraseE]; rw [updL_erased σ' br h.2.2.2.2.2]
    · simp only [eraseE]; rw [instSel_erase]

theorem updL_erased (σ' : Nat → Option Nat) : ∀ (es : List (Eff K V)), eraseL es = es → eraseL (updL σ' es).2 = (updL σ' es).2
  | [], _ => rfl
  | e :: es, h => by
    simp only [eraseL, List.cons.injEq] at h
    simp only [updL, eraseL]
    rw [updE_erased σ' e h.1, updL_erased σ' es h.2]
end

/-- The first update of a mount that has not been flushed gives the effects of a mount with the
    new keys, none of whose user effects has run (sec-updatebranchslot). -/
theorem upd_mount (σ σ' : Nat → Option Nat) :
    (updL σ' (Comp.mount σ caller opt t).2).2 = (Comp.mount σ' caller opt t).2 := by
  have h1 := inst_upd σ' σ t (opt :: caller) []
  have h2 := updL_erased σ' (inst σ (opt :: caller) [] t).2 (inst_erase σ t _ [])
  show (updL σ' (inst σ (opt :: caller) [] t).2).2 = (inst σ' (opt :: caller) [] t).2
  rw [← h2]; exact h1

/-- The states of the instance tree driven by the operations: destroyed (sec-unmount), mounted and
    not flushed (sec-mount), or a state of a run (`Reach`, sec-annex-d-render-components). -/
def TInv (caller : List (Option (CMap K V))) (opt : Option (CMap K V)) (t : Tmpl K V) (ts : TS K V) : Prop :=
  match ts.effs with
  | none => True
  | some es => (∃ σ, es = (Comp.mount σ caller opt t).2) ∨ ∃ σ, Reach caller opt t σ es

/-- After a flush, the instance tree is in a state of a run for the keys of the flush. -/
theorem tinv_flush {ts : TS K V} (h : TInv caller opt t ts) {es : List (Eff K V)}
    (he : (treeOp .flush ts).effs = some es) : Reach caller opt t ts.keys es := by
  obtain ⟨keys, effs, log⟩ := ts
  cases effs with
  | none => simp [treeOp] at he
  | some es0 =>
    simp only [treeOp, Option.some.injEq] at he
    subst he
    unfold TInv at h
    simp only at h
    rcases h with ⟨σ, rfl⟩ | ⟨σ, hr⟩
    · simp only [step]; rw [upd_mount]; exact .mount keys
    · exact .step keys hr

theorem tinv_reach {ts : TS K V} (h : TReach src caller opt t ts) : TInv caller opt t ts := by
  induction h with
  | mount => exact Or.inl ⟨src, rfl⟩
  | @op ts o _ ih =>
    obtain ⟨keys, effs, log⟩ := ts
    cases o with
    | set i v => exact ih
    | unmount => cases effs <;> trivial
    | flush =>
      cases effs with
      | none => exact ih
      | some es =>
        exact Or.inr ⟨keys, tinv_flush ih (es := (step keys es).2) rfl⟩

/-- **After a flush, the machine is in a state of a run of the instance tree for the current values
    of the sources** (sec-flush, sec-annex-d-render-components): for every reachable state of the
    machine whose root effect exists, the effects of the machine after `flushSync()` correspond to a
    state `Reach` of the instance tree for the values of the sources. -/
theorem machine_flushed {st : MS K V} (h : MReach src caller opt t st) (r : Option Nat × List (MNode K V))
    (hr : (flushM st).root = some r) :
    ∃ es, Reach caller opt t st.src es ∧ corrL (flushM st).store r.2 es := by
  obtain ⟨ts, ht, hs⟩ := machine_reach h
  have hs' := sim_flush hs
  obtain ⟨h1, _, _, h4⟩ := hs'
  revert h4
  rw [hr]
  cases he : (treeOp .flush ts).effs with
  | none => simp
  | some es =>
    intro ⟨a, _⟩
    refine ⟨es, ?_, a⟩
    have := tinv_flush (tinv_reach ht) he
    rw [hs.1]; exact this

/-- Whether an event is the callback of a user effect (sec-runusereffects). -/
def isRun : Ev K V → Bool
  | .run .. => true
  | _ => false

theorem tdL_no_run (es : List (Eff K V)) : ∀ e ∈ tdL es, isRun e = false := by
  intro e he
  rw [tdL_users] at he
  obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp he
  simp only [tdEv] at hu
  split at hu <;> simp at hu
  subst hu; rfl

theorem instSel_no_run' (σ : Nat → Option Nat) (alts : List (Tmpl K V)) (ch : List (Option (CMap K V)))
    (p : Path) (key : Option Nat) : ∀ e ∈ (instSel σ ch p key 0 alts).1, isRun e = false := by
  intro e he
  have := (instSel_no_run σ alts ch p key 0 e he).1
  cases e <;> simp_all [isRun]

mutual
/-- The events of the update of the block effects contain no callback of a user effect: the new
    instances' callbacks run in RunUserEffects (reactivity.effect.user-after-mount). -/
theorem updE_no_run (σ : Nat → Option Nat) : ∀ (e : Eff K V), ∀ x ∈ (updE σ e).1, isRun x = false
  | .user .., x, hx => by simp [updE] at hx
  | .slot s c ch alts key br, x, hx => by
    simp only [updE] at hx
    split at hx
    · exact updL_no_run σ br x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact instSel_no_run' σ alts ch c (σ s) x hx
      · unfold destroyBranch at hx
        split at hx
        · split at hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · rfl
            · exact tdL_no_run br x hx
          · exact tdL_no_run br x hx
        · exact tdL_no_run br x hx

theorem updL_no_run (σ : Nat → Option Nat) : ∀ (es : List (Eff K V)), ∀ x ∈ (updL σ es).1, isRun x = false
  | [], x, hx => by simp [updL] at hx
  | e :: es, x, hx => by
    simp only [updL] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact updE_no_run σ e x hx
    · exact updL_no_run σ es x hx
end

theorem flushL_all_run (es : List (Eff K V)) : ∀ x ∈ (flushL es).1, isRun x = true := by
  intro x hx
  rw [flushL_events] at hx
  obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hx
  simp only [runEv] at hu
  split at hu <;> simp at hu
  subst hu; rfl

/-- The callbacks of a step are those of `flushL` after the update. -/
theorem step_runs (σ : Nat → Option Nat) (es : List (Eff K V)) :
    (step σ es).1.filter isRun = (flushL (updL σ es).2).1 := by
  simp only [step, List.filter_append]
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [updL_no_run σ es x hx]),
    List.filter_eq_self.mpr (fun x hx => by simp [flushL_all_run _ x hx]), List.nil_append]

/-- The events that a flush of a reachable state adds to the log, and the state of a run of the
    instance tree that it reaches. -/
theorem flush_events {st : MS K V} (h : MReach src caller opt t st) :
    st.root = none ∨ ∃ es, Reach caller opt t st.src (step st.src es).2 ∧
      (flushM st).log = st.log ++ (step st.src es).1 ∧
      ((∃ σ, es = (Comp.mount σ caller opt t).2) ∨ ∃ σ, Reach caller opt t σ es) := by
  obtain ⟨ts, ht, hs⟩ := machine_reach h
  have hf := sim_flush hs
  have hi := tinv_reach ht
  obtain ⟨keys, effs, tlog⟩ := ts
  obtain ⟨h1, h2, _, h4⟩ := hs
  simp only at h1 h2 h4
  cases hr : st.root with
  | none => exact Or.inl rfl
  | some r =>
    rw [hr] at h4
    cases effs with
    | none => exact h4.elim
    | some es =>
      right
      refine ⟨es, ?_, ?_, hi⟩
      · rw [h1]; exact tinv_flush hi (es := (step keys es).2) rfl
      · rw [hf.2.1, h1, h2]; rfl

/-- **Post-order of the callbacks of every flush** (lifecycle.onmount.order,
    component.instance.effects-order, reactivity.effect.order-mount, sec-runusereffects): in every
    reachable state, the callbacks of user effects that `flushSync()` runs on the machine, after
    any writes, are in post-order of the instances. -/
theorem machine_flush_order {st : MS K V} (h : MReach src caller opt t st) :
    ∃ evs, (flushM st).log = st.log ++ evs ∧ (evs.filter isRun).Pairwise (fun a b => PostOrd a.pos b.pos) := by
  rcases flush_events h with hr | ⟨es, _, hl, hi⟩
  · refine ⟨[], ?_, by simp⟩
    simp [flushM, hr]
  · refine ⟨_, hl, ?_⟩
    rw [step_runs]
    rcases hi with ⟨σ, rfl⟩ | ⟨σ, hr⟩
    · rw [upd_mount]; exact mount_runs_order st.src
    · exact step_runs_order hr st.src

theorem flushM_none {a : MS K V} (h : a.root = none) : flushM a = a := by
  unfold flushM; rw [h]

/-- **The two phases of every flush** (reactivity.effect.order-update, reactivity.inv.effect-order,
    sec-flush, sec-processbatch, sec-traverseeffecttree, sec-runusereffects): in every reachable
    state, the events that `flushSync()` logs are those of the runs of the dirty block effects
    (the instance scripts of the branches they create, the removals of the old branches and the
    teardowns of their user effects), none of which is the callback of a user effect, followed by
    the callbacks of the user effects, in post-order of their instances. So no user effect runs
    before every dirty block effect of the batch has run, and no block effect work happens after
    a user effect has run. -/
theorem machine_flush_phases {st : MS K V} (h : MReach src caller opt t st) :
    ∃ xs ys, (flushM st).log = st.log ++ xs ++ ys ∧ (∀ e ∈ xs, isRun e = false) ∧
      (∀ e ∈ ys, isRun e = true) ∧ ys.Pairwise (fun a b => PostOrd a.pos b.pos) := by
  rcases flush_events h with hr | ⟨es, _, hl, hi⟩
  · exact ⟨[], [], by simp [flushM_none hr], by simp, by simp, by simp⟩
  · refine ⟨(updL st.src es).1, (flushL (updL st.src es).2).1, ?_, updL_no_run st.src es,
      flushL_all_run _, ?_⟩
    · rw [hl, List.append_assoc]; rfl
    · rcases hi with ⟨σ, rfl⟩ | ⟨σ, hr⟩
      · rw [upd_mount]; exact mount_runs_order st.src
      · exact step_runs_order hr st.src

theorem sim_sets : ∀ (ws : List (Nat × Option Nat)) {a : MS K V} {ts : TS K V}, SimS a ts →
    SimS (ws.foldl (fun a w => setM w.1 w.2 a) a) (ws.foldl (fun ts w => treeOp (.set w.1 w.2) ts) ts)
  | [], _, _, h => h
  | w :: ws, _, _, h => sim_sets ws (sim_set h w.1 w.2)

theorem treeSets_effs : ∀ (ws : List (Nat × Option Nat)) (ts : TS K V),
    (ws.foldl (fun ts w => treeOp (.set w.1 w.2) ts) ts).effs = ts.effs ∧
    (ws.foldl (fun ts w => treeOp (.set w.1 w.2) ts) ts).log = ts.log
  | [], _ => ⟨rfl, rfl⟩
  | w :: ws, ts => treeSets_effs ws (treeOp (.set w.1 w.2) ts)

/-- **A flush after which no key has changed logs nothing** (reactivity.inv.no-spurious-reruns,
    component.dynamic.same, if.update.same, reactivity.effect.no-dependencies): in every reachable
    state, after `flushSync()`, any sequence of writes that leaves every source with the value it
    had at the flush (writes of the same value, or a write and a write back), followed by
    `flushSync()`, logs no event: the block effects that the writes marked run again and keep
    their branches, and no user effect runs again. -/
theorem machine_flush_same {st : MS K V} (h : MReach src caller opt t st) (ws : List (Nat × Option Nat))
    (hw : (ws.foldl (fun a w => setM w.1 w.2 a) (flushM st)).src = (flushM st).src) :
    (flushM (ws.foldl (fun a w => setM w.1 w.2 a) (flushM st))).log =
      (ws.foldl (fun a w => setM w.1 w.2 a) (flushM st)).log := by
  obtain ⟨ts0, ht0, hs0⟩ := machine_reach h
  have hs1 := sim_flush hs0
  have hs2 := sim_sets ws hs1
  have hs3 := sim_flush hs2
  obtain ⟨e1, l1⟩ := treeSets_effs ws (treeOp .flush ts0)
  have hk2 : (ws.foldl (fun ts w => treeOp (.set w.1 w.2) ts) (treeOp .flush ts0)).keys = ts0.keys := by
    rw [← hs2.1, hw, hs1.1]
    obtain ⟨k, e, l⟩ := ts0
    cases e <;> rfl
  rw [hs3.2.1, hs2.2.1]
  generalize hT : (ws.foldl (fun ts w => treeOp (.set w.1 w.2) ts) (treeOp .flush ts0)) = T at *
  obtain ⟨keys, effs, log⟩ := T
  simp only at e1 l1 hk2 ⊢
  cases he : effs with
  | none => rfl
  | some E =>
    rw [he] at e1
    have hr := tinv_flush (tinv_reach ht0) e1.symm
    rw [← hk2] at hr
    simp only [treeOp]
    rw [step_same hr]; simp

/-- **`unmount` after any run of the machine** (lifecycle.ondestroy, lifecycle.onmount.cleanup,
    lifecycle.ondestroy.after-removal, lifecycle.ondestroy.order, component.unmount,
    reactivity.inv.teardown-once): in every reachable state, after `flushSync()`, `unmount` removes
    the DOM of the root instance and then runs exactly the teardowns of the user effects of the
    instances of the current keys that have one, once each, in post-order. -/
theorem machine_unmount_spec {st : MS K V} (h : MReach src caller opt t st)
    (hr : (flushM st).root.isSome = true) :
    ∃ tds, (unmountM (flushM st)).log = (flushM st).log ++ (.removed [] :: tds) ∧
      tds = (usersL (Comp.mount st.src caller opt t).2).filterMap
        (fun u => if u.2.2.1.teardown then some (.teardown u.1 u.2.1) else none) ∧
      tds.Pairwise (fun a b => PostOrd a.pos b.pos) := by
  obtain ⟨ts0, ht0, hs0⟩ := machine_reach h
  have hs1 := sim_flush hs0
  have hs2 := sim_unmount hs1
  have hk : ts0.keys = st.src := hs0.1.symm
  have h4 := hs1.2.2.2
  cases hrt : (flushM st).root with
  | none => rw [hrt] at hr; cases hr
  | some r =>
    rw [hrt] at h4
    cases he : (treeOp .flush ts0).effs with
    | none => rw [he] at h4; exact h4.elim
    | some E =>
      have hre := tinv_flush (tinv_reach ht0) he
      rw [hk] at hre
      obtain ⟨tds, hu, hpo⟩ := unmount_order hre
      refine ⟨tds, ?_, ?_, hpo⟩
      · rw [hs2.2.1, hs1.2.1]
        generalize treeOp .flush ts0 = T at he
        obtain ⟨k, e, l⟩ := T
        simp only at he; subst he
        simp only [treeOp]; rw [hu]
      · have := unmount_spec hre
        rw [hu] at this
        exact (List.cons.inj this).2

end reach

/-! ## `render` and the machine of Annex D.1 -/

section link
variable [DecidableEq K] {J : Type} {M : Type} [Inhabited M] [DecidableEq M]
variable {src : Nat → Option Nat} {caller : List (Option (CMap K V))} {opt : Option (CMap K V)}
  {t : Tmpl K V}

/-- **The callbacks of every flush are those of instances in the DOM of `render`**
    (sec-flush, sec-runusereffects, sec-updatebranchslot, component.instance.in-place,
    if.update.switch, component.dynamic.switch): in every reachable state of the machine, for every
    program that defines the components of the translation `tr` and every evaluation in which the
    tests of the slots select the current values of the sources, `render` succeeds, and every
    callback that `flushSync()` runs is that of an instance whose marker is in the DOM that
    `render` gives for those values. The machine runs the update; `render` is evaluated for the
    keys after it. -/
theorem machine_flush_render {st : MS K V} (h : MReach src caller opt t st) (P : Prog) (C : RCtx J)
    (nm : Path → String) (keyJs : Nat → Nat → SvelteCore.Js) (mark : Path → String) (n : Nat)
    (sc : Scope J) (hk : Integ.KeysOK C keyJs st.src) (hP : Integ.CompsOK nm keyJs mark P [] t)
    (hd : Integ.depth t < n) :
    ∃ evs ts, (flushM st).log = st.log ++ evs ∧ render P C n sc [Integ.tr nm keyJs [] t] = .ok ts ∧
      ∀ e ∈ evs, isRun e = true → mark (Link.evPath e) ∈ Integ.marksL ts := by
  obtain ⟨ts, hts, hm⟩ := Integ.render_marks P C nm keyJs mark st.src hk t n sc hP hd
  rcases flush_events h with hr | ⟨es, hre, hl, _⟩
  · exact ⟨[], ts, by simp [flushM_none hr], hts, by simp⟩
  · refine ⟨_, ts, hl, hts, fun e he hrun => ?_⟩
    have he' : e ∈ (step st.src es).1.filter isRun := List.mem_filter.mpr ⟨he, by simp [hrun]⟩
    rw [step_runs] at he'
    rw [hm]
    exact List.mem_map_of_mem (Link.flush_paths hre e he')

/-- **The mount on the machine agrees with the reactivity machine of Annex D.1**
    (sec-mount, sec-flush, sec-runusereffects): `mount` and `flushSync()` on the update machine
    log the events of the instance scripts and then exactly the callbacks that the machine of
    Annex D.1 runs when it flushes the static effect tree of the instances from its initial state
    (`machine_mount`), in the same order. -/
theorem machine_d1_mount (σ : Nat → Option Nat) (vals : Nat → M) (k : Nat) :
    ∃ st1, SvelteReactivity.flush (Link.graphOf (Link.rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (Link.graphOf (Link.rows (Comp.mount σ caller opt t).2)) vals) = .ok st1 ∧
      (flushM (mountM σ caller opt t)).log =
        (Comp.mount σ caller opt t).1 ++
          st1.ev.filterMap (Link.runOf (Link.rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Event → Option (Comp.Ev K V)) := by
  obtain ⟨st1, hf, _, _, hr⟩ := Link.machine_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  refine ⟨st1, hf, ?_⟩
  have h := (machine_updates σ caller opt t [.flush]).2.1
  simp only [List.foldl] at h
  rw [show flushM (mountM σ caller opt t) = Op.run .flush (mountM σ caller opt t) from rfl, h, hr]
  simp only [treeOp, treeMount, step]
  rw [show updL σ (Comp.mount σ caller opt t).2 = ([], (Comp.mount σ caller opt t).2) from
    updL_ok σ _ (inst_ok σ t _ [])]
  rfl

/-- **`unmount` on the machine agrees with the reactivity machine of Annex D.1** (sec-unmount,
    sec-destroyeffect, lifecycle.ondestroy): after `mount` and `flushSync()`, `unmount` on the
    update machine removes the DOM and runs exactly the teardowns that DestroyEffect of the root
    effect runs on the machine of Annex D.1 in the state of `machine_d1_mount`, in the same order. -/
theorem machine_d1_unmount (σ : Nat → Option Nat) (vals : Nat → M) (k : Nat) :
    ∃ st1 evs, SvelteReactivity.flush (Link.graphOf (Link.rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (Link.graphOf (Link.rows (Comp.mount σ caller opt t).2)) vals) = .ok st1 ∧
      (SvelteReactivity.destroyTop (Link.graphOf (Link.rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M)
        0 st1).ev = st1.ev ++ evs ∧
      (unmountM (flushM (mountM σ caller opt t))).log =
        (flushM (mountM σ caller opt t)).log ++
          (.removed [] :: evs.filterMap (Link.tdOfEv (Link.rows (Comp.mount σ caller opt t).2) :
            SvelteReactivity.Event → Option (Comp.Ev K V))) := by
  obtain ⟨st1, hf, hr, hM, _⟩ := Link.machine_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  obtain ⟨_, _, evs, he, hu⟩ := Link.machine_unmount (M := M) σ st1 hr hM
  refine ⟨st1, evs, hf, he, ?_⟩
  have h1 := (machine_updates σ caller opt t [.flush]).2.1
  have h2 := (machine_updates σ caller opt t [.flush, .unmount]).2.1
  simp only [List.foldl] at h1 h2
  rw [show unmountM (flushM (mountM σ caller opt t)) = Op.run .unmount (Op.run .flush (mountM σ caller opt t)) from rfl,
    show flushM (mountM σ caller opt t) = Op.run .flush (mountM σ caller opt t) from rfl, h2, h1, ← hu]
  simp only [treeOp, treeMount, step]
  rw [show updL σ (Comp.mount σ caller opt t).2 = ([], (Comp.mount σ caller opt t).2) from
    updL_ok σ _ (inst_ok σ t _ [])]

end link

end SvelteRender.Upd
