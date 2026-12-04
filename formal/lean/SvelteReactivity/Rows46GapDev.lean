/-
  Annex D.1, chapters 04 and 06 on the machine, second part (sec-annex-d-lean-rows-04-06-gaps): the
  development diagnostics `console_log_state` and `ownership_invalid_mutation` as steps of the
  machine.

  `Rows46Dev.lean` and `Rows46Props.lean` proved them for one execution of a body from a memory
  given as a hypothesis (with the value of the variable given). Here two event handlers run on the
  machine (`topRun`), from any state whose memory cell holds a memory:

  * the first assigns a plain object or an array to a `$state` variable of the parent (`x = o`);
    what the variable then holds is computed from the state that it leaves: the state proxy that
    CreateStateProxy made (`assign_proxy`, sec-state-variables, sec-createstateproxy);
  * the second is `console.log(x)` (`console_assign_log`): the memory cell of the state it leaves
    holds the memory of the first state with exactly one `console_log_state` more in development
    mode on the client (state.dev.console-log), and none in production or on the server
    (`console_assign_quiet`, state.dev.production);
  * or the second is an event handler of a child that mutates the prop through which the parent
    passes `x` (`ownership_assign_warns`): the state it leaves is the state that the same mutation
    without the check leaves, with exactly one `ownership_invalid_mutation` more when the parent
    passes the prop without `bind:` and the mutation completes, and none when it passes it with
    `bind:` (`ownership_assign_bound`) (state.dev.ownership-mutation,
    state.dev.ownership-mutation-bound).

  Simplifications: the call of `console.log` itself is an instrumentation entry of the memory
  (`H.log`); the mutation is one level deep (`obj.key = v`), and whether it completes is the result
  of StateProxySet, not computed here.

  Clause references: sec-reactivity-agent-state, sec-state-variables, sec-createstateproxy,
  sec-state-dev-console, sec-state-dev-ownership, sec-props-reading, sec-props-mutation, state.dev.console-log,
  state.dev.production, state.dev.ownership-mutation, state.dev.ownership-mutation-bound.
-/
import SvelteReactivity.Rows46GapTop

namespace SvelteReactivity.StateExt.Rows46Gap

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### The assignment of an object to a `$state` variable -/

/-- CreateStateProxy of a plain object or an array, outside any reaction (sec-createstateproxy):
  it reads no source and returns a state proxy, with a memory that has the same ActiveReaction,
  Untracking, owned sources, warnings and log, and at least as many sources. -/
theorem proxify_ret (E : Env P) (o : XJ P) (h : H P) (hrx : h.rx = none)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array) :
    ∃ n h1, proxify E o h = .ret (.ok (.prx n) h1) ∧ h1.rx = h.rx ∧
      h1.warns = h.warns ∧ h1.log = h.log ∧ h.nsrc ≤ h1.nsrc := by
  unfold proxify proxifyO
  split
  · rename_i hp
    exfalso
    cases o with
    | ext a =>
      rcases hk with hk | hk <;> simp only [kindOf, Option.some.injEq] at hk <;> simp [isStateProxy, hk] at hp
    | _ => simp [kindOf] at hk <;> simp [isStateProxy] at hp
  · rcases hk with hk | hk <;> simp only [hk]
    · refine ⟨_, _, rfl, ?_⟩
      simp [mkProxyO, M.bind, M.getH, M.newSrc, M.setH, M.pure, inReaction, hrx]
    · refine ⟨_, _, rfl, ?_⟩
      simp [mkProxyO, M.bind, M.getH, M.newSrc, M.setH, M.pure, inReaction, hrx]
      omega

/-- StrictEquals finds a state proxy equal only to itself (sec-strictequals,
  reactivity.equality.object-identity). -/
theorem xjEq_proxy (E : Env P) (p x : XJ P) (hp : isStateProxy E p = true)
    (he : xjEq E.O p x = true) : x = p := by
  cases p with
  | prim q => simp [isStateProxy] at hp
  | undef => simp [isStateProxy] at hp
  | ho a => simp [isStateProxy] at hp
  | ext a => cases x <;> simp_all [xjEq]
  | prx a => cases x <;> simp_all [xjEq]

/-- After InternalSet of a state proxy `p` to an existing source, the value of the source, as the
  memory resolves it, is `p`, whether the Set was performed or found the value equal (step 1 of
  sec-internalset, sec-createsource). -/
theorem setS_proxy_value (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h1 : H P)
    (s : Nat) (hs : s < h1.nsrc) (p : XJ P) (hp : isStateProxy E p = true)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) :
    M.resolve (endRun h1) s (((M.setS s (.js p) h1).exec eq σ).2.2 s) = .js p := by
  simp only [M.setS, Prg.exec]
  split
  · simp only [Prg.exec]
    split
    · rename_i he
      rw [hEq] at he
      cases hv : σ s with
      | js x =>
        rw [hv] at he
        simp only [svEq] at he
        rw [xjEq_proxy E p x hp he]; rfl
      | _ => rw [hv] at he; simp [svEq] at he
    · simp [M.resolve]
  · rename_i hc
    have : σ s = .unset ∧ M.resolve h1 s (σ s) = .js p :=
      Decidable.byContradiction (fun hn => hc ⟨hs, hn⟩)
    obtain ⟨h1', h2'⟩ := this
    show M.resolve (endRun h1) s (σ s) = .js p
    rw [h1'] at h2' ⊢
    simpa [M.resolve, endRun] using h2'

/-- **An assigned object is held as a state proxy (sec-state-variables, sec-createstateproxy).** An
  event handler that assigns a plain object or an array to the `$state` variable `s` (an existing
  source other than the memory cell, whose [[Equals]] is StrictEquals) leaves, on the machine, an
  idle memory `m` in the memory cell from which the value of `s` is a state proxy, whatever `s`
  held before; the warnings and the log of the memory are unchanged. -/
theorem assign_proxy (E : Env P) (g : Graph (SV P))
    (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (s : Nat) (hs0 : s ≠ cell) (hs : s < h.nsrc) (o : XJ P)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) :
    ∃ m n, (topRun g (top (setVar E s false o)) st).src.val cell = .mem m ∧ endRun m = m ∧
      M.resolve m s ((topRun g (top (setVar E s false o)) st).src.val s) = .js (.prx n) ∧
      m.warns = h.warns ∧ m.log = h.log := by
  obtain ⟨hcell, hother⟩ := top_cell g hc (setVar E s false o) st h hm
  obtain ⟨n, h1, hpx, hrx1, hw1, hl1, hn1⟩ := proxify_ret E o (endRun h) rfl hk
  have hpp : isStateProxy E (.prx n) = true := rfl
  have hcm := checkMutation_ok (endRun h) s (Or.inl rfl)
  have hsv : setVar E s false o (endRun h) = M.setS s (.js (.prx n)) h1 := by
    unfold setVar
    simp only [M.bind_eq, M.bind, hcm, Prg.bind, Bool.false_eq_true, ite_false, hpx]
  rw [hsv] at hcell hother
  have hm1 : ((M.setS s (.js (.prx n)) h1).exec g.srcEquals st.src.val).1.mem = h1 := by
    simp only [M.setS, Prg.exec]
    split <;> simp [Prg.exec, Res.mem]
  rw [hm1] at hcell
  refine ⟨endRun h1, n, hcell, rfl, ?_, by simp [endRun, hw1], by simp [endRun, hl1]⟩
  rw [hother s hs0]
  exact setS_proxy_value E g.srcEquals st.src.val h1 s (Nat.lt_of_lt_of_le hs hn1) _ hpp hEq

/-! ### `console.log` of the variable -/

/-- The call of the global `console.log` itself, as instrumentation: an entry of the log of the
  memory (the console is outside the specification; sec-state-dev-console). -/
def nativeLog (args : List (XJ P)) : M P Unit := fun h =>
  .ret (.ok () { h with log := h.log ++ ["console.log"] })

/-- The event handler `console.log(x)` for the state variable `s` (sec-state-dev-console): a read of
  `s`, then the call, with the check of `console_log_state`. -/
def logVar (E : Env P) (client : Bool) (bound : String → Bool) (s : Nat) : M P Unit :=
  M.bind (getVar s) (fun p => consoleCall E client bound (.member "console" (.dot "log")) [p] (nativeLog [p]))

/-- The run of `console.log(x)` from an idle memory in which `x` holds the value `v`. -/
theorem logVar_exec (E : Env P) (client : Bool) (bound : String → Bool) (s : Nat)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (m : H P) (v : XJ P)
    (hv : M.resolve m s (σ s) = .js v) :
    ((logVar E client bound s m).exec eq σ).1.mem =
      { (if E.dev && client && isConsoleCall bound (.member "console" (.dot "log")) && [v].any (isStateProxy E)
          then { m with warns := m.warns ++ ["console_log_state"] } else m) with
        log := m.log ++ ["console.log"] } ∧
      ((logVar E client bound s m).exec eq σ).2.2 = σ := by
  unfold logVar
  unfold M.bind
  rw [Prg.exec_bind]
  obtain ⟨g1, g2⟩ := getVar_exec eq σ m s
  have hd : decode (M.resolve m s (σ s)) = v := by rw [hv]; rfl
  generalize hq : (getVar s m).exec eq σ = q at g1 g2
  obtain ⟨res, acts, σ1⟩ := q
  simp only at g1 g2
  subst g1; subst g2
  simp only
  rw [hd, console_exec]
  split <;> simp [nativeLog, Prg.exec, Res.mem]

/-- **`console.log` of state warns, on the machine (state.dev.console-log).** From any state of the
  machine whose memory cell holds `h`, an event handler `x = o` (a plain object or an array, `x` a
  `$state` variable) followed by an event handler `console.log(x)` (the global `console`), in
  development mode on the client, leaves in the memory cell a memory whose warnings are those of `h`
  followed by exactly one `console_log_state`. That `x` then holds a state proxy is computed from the
  state that the first handler leaves (`assign_proxy`), not assumed. -/
theorem console_assign_log (E : Env P) (hd : E.dev = true) (g : Graph (SV P))
    (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (s : Nat) (hs0 : s ≠ cell) (hs : s < h.nsrc) (o : XJ P)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (bound : String → Bool) (hb : bound "console" = false) :
    ∃ m2, (topRun g (top (logVar E true bound s)) (topRun g (top (setVar E s false o)) st)).src.val cell =
        .mem m2 ∧ m2.warns = h.warns ++ ["console_log_state"] ∧ m2.log = h.log ++ ["console.log"] := by
  obtain ⟨m, n, hm1, hid, hv, hw, hl⟩ := assign_proxy E g hc st h hm s hs0 hs o hk hEq
  obtain ⟨hcell, _⟩ := top_cell g hc (logVar E true bound s) _ m hm1
  rw [hid] at hcell
  refine ⟨_, hcell, ?_⟩
  rw [(logVar_exec E true bound s g.srcEquals _ m _ hv).1]
  simp [hd, isConsoleCall, hb, consoleMethods, isStateProxy, endRun, hw, hl]

/-- **No warning in production or on the server, on the machine (state.dev.production).** The same
  two event handlers in production mode, or on the server, leave the warnings of `h` unchanged. -/
theorem console_assign_quiet (E : Env P) (client : Bool) (hq : E.dev = false ∨ client = false)
    (g : Graph (SV P)) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) (st : St (SV P))
    (h : H P) (hm : st.src.val cell = .mem h) (s : Nat) (hs0 : s ≠ cell) (hs : s < h.nsrc) (o : XJ P)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (bound : String → Bool) :
    ∃ m2, (topRun g (top (logVar E client bound s)) (topRun g (top (setVar E s false o)) st)).src.val cell =
        .mem m2 ∧ m2.warns = h.warns := by
  obtain ⟨m, n, hm1, hid, hv, hw, hl⟩ := assign_proxy E g hc st h hm s hs0 hs o hk hEq
  obtain ⟨hcell, _⟩ := top_cell g hc (logVar E client bound s) _ m hm1
  rw [hid] at hcell
  refine ⟨_, hcell, ?_⟩
  rw [(logVar_exec E client bound s g.srcEquals _ m _ hv).1]
  rcases hq with hq | hq <;> simp [hq, endRun, hw]

/-! ### The ownership check, on the machine -/

/-- The same mutation as `childMutate` without the check of sec-state-dev-ownership (production
  mode): the root is read from the props object and, if it is a state proxy, assigned with
  StateProxySet. -/
def childMutatePlain (E : Env P) (C : Child P) (l : PKey) (viaRest : Option PKey) (key : PKey)
    (v : XJ P) : M P Unit :=
  let k := match viaRest with
    | some k1 => k1
    | none => (propOfLocal C.pattern l).getD l
  M.bind ((propsOf C.attrs).get k) (fun root =>
    match root with
    | .prx i => proxySet E i key v
    | _ => M.pure ())

/-- Whether an operation completed normally (sec-reactivity-error-operations). -/
def resOk {α : Type} : Res P α → Bool
  | .ok _ _ => true
  | .err _ _ => false

/-- The run of a read of a prop whose attribute reads `s`, followed by `f` (sec-props-reading). -/
theorem propGet_then (C : Child P) (k : PKey) (s : Nat)
    (ha : attrFind C.attrs k = some (.expr s) ∨ attrFind C.attrs k = some (.bound s))
    (f : XJ P → M P Unit) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (m : H P) (v : XJ P)
    (hv : M.resolve m s (σ s) = .js v) :
    ((M.bind ((propsOf C.attrs).get k) f m).exec eq σ).1 = ((f v m).exec eq σ).1 ∧
      ((M.bind ((propsOf C.attrs).get k) f m).exec eq σ).2.2 = ((f v m).exec eq σ).2.2 := by
  have hget : (propsOf C.attrs).get k = getVar s := by
    rcases ha with ha | ha <;> simp [propsOf, ha, argGet]
  rw [hget]
  obtain ⟨g1, g2⟩ := getVar_exec eq σ m s
  have hd : decode (M.resolve m s (σ s)) = v := by rw [hv]; rfl
  rw [hd] at g1
  exact exec_bind_ok _ f eq σ m v g1 g2

/-- The checked and the unchecked mutation from the same memory and values: the same values of the
  sources, and the same memory but for one `ownership_invalid_mutation` more exactly when the
  mutation completes and `ownWarns` holds (sec-state-dev-ownership). -/
theorem childMutate_vs_plain (E : Env P) (C : Child P) (l k : PKey) (hl : propOfLocal C.pattern l = some k)
    (key : PKey) (v : XJ P) (ign : Bool) (s : Nat)
    (ha : attrFind C.attrs k = some (.expr s) ∨ attrFind C.attrs k = some (.bound s))
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (m : H P) (n : Nat)
    (hv : M.resolve m s (σ s) = .js (.prx n)) :
    ((childMutate E C l none key v ign m).exec eq σ).2.2 = ((childMutatePlain E C l none key v m).exec eq σ).2.2 ∧
    ((childMutate E C l none key v ign m).exec eq σ).1.mem =
      (if resOk ((childMutatePlain E C l none key v m).exec eq σ).1 &&
          ownWarns (⟨C.dev, C.client, false, k, l, boundOrUnset C.attrs, C.hasParent, [.prx n], ign⟩ : OwnCtx P) then
        { ((childMutatePlain E C l none key v m).exec eq σ).1.mem with
          warns := ((childMutatePlain E C l none key v m).exec eq σ).1.mem.warns ++ ["ownership_invalid_mutation"] }
      else ((childMutatePlain E C l none key v m).exec eq σ).1.mem) := by
  have hk : ((match (none : Option PKey) with | some k1 => k1 | none => (propOfLocal C.pattern l).getD l) : PKey) = k := by
    simp [hl]
  unfold childMutate childMutatePlain
  simp only [hk]
  obtain ⟨a1, a2⟩ := propGet_then C k s ha _ eq σ m _ hv
  obtain ⟨b1, b2⟩ := propGet_then C k s ha (fun root => match root with
    | .prx i => proxySet E i key v
    | _ => M.pure ()) eq σ m _ hv
  rw [a1, a2, b1, b2]
  simp only [Option.isSome_none]
  rw [own_mutation_exec]
  generalize (proxySet E n key v m).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | ok u h' => cases ownWarns _ <;> simp [Res.mem, resOk]
  | err e h' => simp [Res.mem, resOk]

/-- **A child that mutates a prop holding the parent's state warns, on the machine
  (state.dev.ownership-mutation).** From any state of the machine whose memory cell holds `h`, after
  an event handler of the parent that assigns a plain object or an array to its `$state` variable
  `s`, an event handler of a child whose parent passes `s` as the expression of the prop `k`
  (without `bind:`), in development mode on the client, mutating `obj.key = v` through the local
  binding `l` of the pattern for `k` (renamed or not), leaves the same values in every source but
  the memory cell as the same mutation without the check, and in the memory cell the same memory
  with exactly one `ownership_invalid_mutation` more when the mutation completes (unless a
  `svelte-ignore` comment names it), and the same memory when it throws. That the prop holds a state
  proxy is computed from the state that the parent's handler leaves (`assign_proxy`). -/
theorem ownership_assign_warns (E : Env P) (g : Graph (SV P))
    (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (s : Nat) (hs0 : s ≠ cell) (hs : s < h.nsrc) (o : XJ P)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w)
    (C : Child P) (l k : PKey) (hl : propOfLocal C.pattern l = some k) (ha : attrFind C.attrs k = some (.expr s))
    (hdev : C.dev = true) (hcl : C.client = true) (hpar : C.hasParent = true) (key : PKey) (v : XJ P)
    (ign : Bool) :
    let st1 := topRun g (top (setVar E s false o)) st
    (∀ x, x ≠ cell → (topRun g (top (childMutate E C l none key v ign)) st1).src.val x =
      (topRun g (top (childMutatePlain E C l none key v)) st1).src.val x) ∧
    ∃ m b ma mb, st1.src.val cell = .mem m ∧
      (topRun g (top (childMutate E C l none key v ign)) st1).src.val cell = .mem ma ∧
      (topRun g (top (childMutatePlain E C l none key v)) st1).src.val cell = .mem mb ∧
      b = resOk ((childMutatePlain E C l none key v m).exec g.srcEquals st1.src.val).1 ∧
      ma = if b && !ign then { mb with warns := mb.warns ++ ["ownership_invalid_mutation"] } else mb := by
  intro st1
  obtain ⟨m, n, hm1, hid, hv, hw, hl'⟩ := assign_proxy E g hc st h hm s hs0 hs o hk hEq
  obtain ⟨ca, oa⟩ := top_cell g hc (childMutate E C l none key v ign) st1 m hm1
  obtain ⟨cb, ob⟩ := top_cell g hc (childMutatePlain E C l none key v) st1 m hm1
  rw [hid] at ca oa cb ob
  obtain ⟨e1, e2⟩ := childMutate_vs_plain E C l k hl key v ign s (Or.inl ha) g.srcEquals st1.src.val m n hv
  refine ⟨fun x hx => by rw [oa x hx, ob x hx, e1], m, _, _, _, hm1, ca, cb, rfl, ?_⟩
  rw [e2]
  have hb : boundOrUnset C.attrs k = false := by simp [boundOrUnset, ha]
  cases hok : resOk ((childMutatePlain E C l none key v m).exec g.srcEquals st1.src.val).1 <;>
    cases ign <;> simp [ownWarns, hdev, hcl, hpar, hb, allProxies, endRun]

/-- **A prop passed with `bind:` never warns, on the machine (state.dev.ownership-mutation-bound).**
  The same two event handlers, when the parent passes `s` with `bind:`, leave the same state as the
  mutation without the check. -/
theorem ownership_assign_bound (E : Env P) (g : Graph (SV P))
    (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (s : Nat) (hs0 : s ≠ cell) (hs : s < h.nsrc) (o : XJ P)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w)
    (C : Child P) (l k : PKey) (hl : propOfLocal C.pattern l = some k) (ha : attrFind C.attrs k = some (.bound s))
    (key : PKey) (v : XJ P) (ign : Bool) :
    let st1 := topRun g (top (setVar E s false o)) st
    (topRun g (top (childMutate E C l none key v ign)) st1).src.val =
      (topRun g (top (childMutatePlain E C l none key v)) st1).src.val := by
  intro st1
  obtain ⟨m, n, hm1, hid, hv, hw, hl'⟩ := assign_proxy E g hc st h hm s hs0 hs o hk hEq
  obtain ⟨ca, oa⟩ := top_cell g hc (childMutate E C l none key v ign) st1 m hm1
  obtain ⟨cb, ob⟩ := top_cell g hc (childMutatePlain E C l none key v) st1 m hm1
  rw [hid] at ca oa cb ob
  obtain ⟨e1, e2⟩ := childMutate_vs_plain E C l k hl key v ign s (Or.inr ha) g.srcEquals st1.src.val m n hv
  have hb : boundOrUnset C.attrs k = true := by simp [boundOrUnset, ha]
  funext x
  by_cases hx : x = cell
  · subst hx
    rw [ca, cb, e2]
    simp [ownWarns, hb]
  · rw [oa x hx, ob x hx, e1]

end SvelteReactivity.StateExt.Rows46Gap
