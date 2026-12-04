/-
  Annex D.1, chapters 04 and 06 on the machine, third part (sec-annex-d-lean-rows-04-06-fin): the
  results of Rows46FinDefine and Rows46FinRest that were stated for one execution, or under
  hypotheses on the state after a run, lifted to every state that programs reach with teardowns
  (`TReach`).

  * `pget_holdsEq`, `pget_holdsEq_mem`: StateProxyGet of a key whose source holds a primitive (as the
    memory resolves it) returns it (step 5 of sec-stateproxyget), from any memory with the same
    records and initial values, so from the memory of a later event handler (`endRun`) or of a run
    of a reaction (`startRun`);
  * `treach_define_present_read`, `treach_define_target_read`: in every state of `TReach`, after the
    event handler `Object.defineProperty(p, k, { value })` with a primitive, for a present key or a
    key that only the target has (an index below the length, an accessor of the target), a read of
    `p[k]` from the state the handler leaves returns the value or a primitive StrictEquals to it
    (state.proxy.define-value, state.proxy.get-tracking); the getter of an accessor is not called;
  * `treach_define_missing_value`, `treach_define_missing_read`: the same for a deleted key that is
    not an index (steps 6, 7 and 8 of sec-stateproxydefineownproperty), where `pdefine_missing_exec`
    stated the value for one execution only;
  * `treach_child_rest_hidden_quiet`, `treach_child_rest_mixed_quiet`: the rest object of `$props()`
    from every state of `TReach`, with the memory cell before and after the run of the child derived
    from Theorem F' (`treach_inv`, `cellOk_runEff`) instead of assumed (props.rest.contents).

  Clause references: sec-stateproxyget, sec-stateproxydefineownproperty, sec-internalset,
  sec-createpropertysource, sec-createrestprops, sec-updatereaction, sec-reactivity-agent-state,
  state.proxy.define-value, state.proxy.get-tracking, state.proxy.get-accessor, props.rest.contents.
-/
import SvelteReactivity.Rows46FinRest
import SvelteReactivity.Rows46FinArray

namespace SvelteReactivity.StateExt.Rows46Fin

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### Reads -/

/-- **A read of a key whose source holds a primitive (step 5 of sec-stateproxyget,
  state.proxy.get-tracking).** When the source `s` of key `k` holds, as the memory resolves it, a
  primitive `q` with `HoldsEq` to `p` (sec-internalset step 1), StateProxyGet returns `q`, inside or
  outside `untrack`, and leaves the memory as it is. -/
theorem pget_holdsEq (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (s : Nat) (p : P) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hh : HoldsEq E.O (M.resolve h s (σ s)) p) :
    ∃ q, ((pget E i k h).exec eq σ).1 = .ok (.prim q) h ∧ (q = p ∨ E.O.strictEq p q = true) := by
  obtain ⟨q, hq, hqp⟩ := hh
  refine ⟨q, ?_, hqp⟩
  by_cases hc : h.untrack = true ∨ s ∈ h.owned
  · rw [pget_src_untracked E eq σ h i r k s hr hs hc, hq]; rfl
  · have hu : h.untrack = false := by cases hh : h.untrack; rfl; exact absurd (Or.inl hh) hc
    rw [pget_src E eq σ h i r k s hr hs hu (fun hm => hc (Or.inr hm)), hq]; rfl

/-- **The same read from another memory with the same records (sec-stateproxyget,
  sec-updatereaction).** A memory `h1` with the records of proxies and the initial values of `m`,
  such as `endRun m` (a later event handler) or `startRun k m` (a run of a reaction, which then
  depends on `s`, Theorem D), reads the same value. -/
theorem pget_holdsEq_mem (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (m h1 : H P)
    (hp : h1.prx = m.prx) (hi : h1.inits = m.inits) (i : Nat) (r : PR P) (k : PKey) (s : Nat) (p : P)
    (hr : prxAt m i = some r) (hs : srcOf r.sources k = some s)
    (hh : HoldsEq E.O (M.resolve m s (σ s)) p) :
    ∃ q, ((pget E i k h1).exec eq σ).1 = .ok (.prim q) h1 ∧ (q = p ∨ E.O.strictEq p q = true) := by
  have hr1 : prxAt h1 i = some r := by unfold prxAt; rw [hp]; exact hr
  have hres : ∀ v, M.resolve h1 s v = M.resolve m s v := by
    intro v; cases v <;> simp [M.resolve, hi]
  exact pget_holdsEq E eq σ h1 i r k s p hr1 hs (by rw [hres]; exact hh)

/-! ### `Object.defineProperty` on the machine: the value read after it -/

/-- **The value read after a definition of a present key, on the machine (state.proxy.define-value,
  state.proxy.get-tracking).** In every state that programs reach with teardowns, after the event
  handler `Object.defineProperty(p, k, { value })` with a primitive, for a key (not `length` of an
  array) whose source does not hold `~missing~`, a read of `p[k]` from the state the handler leaves,
  by a later event handler or by a run of a reaction (any memory with the records and initial values
  of the memory cell), returns the value or a primitive that StrictEquals finds equal to it. -/
theorem treach_define_present_read {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat)
    (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s)
    (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hpres : M.resolve h s (st.src.val s) ≠ .missing)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) :
    ∃ m, (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val cell = .mem m ∧
      ∀ (h1 : H P), h1.prx = m.prx → h1.inits = m.inits → ∀ eq : Nat → SV P → SV P → Bool,
        ∃ q, ((pget E i k h1).exec eq (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val).1 =
          .ok (.prim q) h1 ∧ (q = p ∨ E.O.strictEq p q = true) := by
  obtain ⟨⟨m, hm1, hr1, hh⟩, _⟩ := treach_define_present hg hreach hm i r k p s hr hs hnl hpres hinv hEq
  exact ⟨m, hm1, fun h1 hp hi eq => pget_holdsEq_mem E eq _ m h1 hp hi i r k s p hr1 hs hh⟩

/-- **The value read after defining a key that only the target has, on the machine
  (state.proxy.define-value, state.proxy.get-accessor).** In every state that programs reach with
  teardowns, after the event handler `Object.defineProperty(p, k, { value })` with a primitive, for a
  key (not `length` of an array) that has no source and that the target has as an own property (an
  index below the length, or an accessor), a read of `p[k]` from the state the handler leaves
  returns the value or a primitive StrictEquals to it. The read finds the new source (step 5 of
  sec-stateproxyget), so it does not call a getter of the target. -/
theorem treach_define_target_read {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat)
    (r : PR P) (k : PKey) (p : P) (hr : prxAt h i = some r) (hs : srcOf r.sources k = none)
    (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hd : (tGop E h.objs r.target k).isSome = true)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, g.srcEquals h.nsrc v w = svEq E.O v w) :
    ∃ m, (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val cell = .mem m ∧
      ∀ (h1 : H P), h1.prx = m.prx → h1.inits = m.inits → ∀ eq : Nat → SV P → SV P → Bool,
        ∃ q, ((pget E i k h1).exec eq (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val).1 =
          .ok (.prim q) h1 ∧ (q = p ∨ E.O.strictEq p q = true) := by
  obtain ⟨⟨m, r', hm1, hr1, hs1, hh⟩, _⟩ := treach_define_target hg hreach hm i r k p hr hs hnl hd hinv hEq
  exact ⟨m, hm1, fun h1 hp hi eq => pget_holdsEq_mem E eq _ m h1 hp hi i r' k h.nsrc p hr1 hs1 hh⟩

/-- **The value after defining a deleted key, on the machine (state.proxy.define-value, steps 6, 7
  and 8 of sec-stateproxydefineownproperty).** In every state that programs reach with teardowns,
  the event handler `Object.defineProperty(p, k, { value })` with a primitive, for a key that is not
  an index and whose source holds `~missing~` (as after `delete p[k]`), leaves in the memory cell a
  memory in which the proxy has the same record and the source of the key holds, as the memory
  resolves it, the value or a primitive StrictEquals to it. -/
theorem treach_define_missing_value {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat)
    (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s)
    (hk : ∀ n, k ≠ .idx n) (hnl : ¬ (r.isArray = true ∧ k = PKey.length))
    (hmiss : M.resolve h s (st.src.val s) = .missing)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) :
    ∃ m, (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val cell = .mem m ∧
      prxAt m i = some r ∧
      HoldsEq E.O (M.resolve m s ((topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val s)) p := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have ⟨hs0, hlt⟩ := srcOf_lt E h hw i r hr k s hs
  have hvs := version_ne_src E h hw i r hr k s hs
  obtain ⟨a1, a3⟩ := pdefine_missing_exec E g.srcEquals st.src.val (endRun h) i r k p s hr hs hk hnl rfl hlt hvs
    (by simpa [M.resolve, endRun] using hmiss) hinv hEq
  obtain ⟨c1, c2⟩ := top_cell g hg.cell (pdefine E i k (valDesc (.prim p))) st h hm
  refine ⟨endRun h, ?_, hr, ?_⟩
  · rw [c1, a1]; rfl
  · rw [c2 s (by unfold cell; omega)]; simpa [M.resolve, endRun] using a3

/-- **The value read after defining a deleted key, on the machine (state.proxy.define-value,
  state.proxy.get-tracking).** In every state that programs reach with teardowns, after the same
  event handler as `treach_define_missing_value`, a read of `p[k]` from the state it leaves returns the
  value or a primitive StrictEquals to it. -/
theorem treach_define_missing_read {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat)
    (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s)
    (hk : ∀ n, k ≠ .idx n) (hnl : ¬ (r.isArray = true ∧ k = PKey.length))
    (hmiss : M.resolve h s (st.src.val s) = .missing)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) :
    ∃ m, (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val cell = .mem m ∧
      ∀ (h1 : H P), h1.prx = m.prx → h1.inits = m.inits → ∀ eq : Nat → SV P → SV P → Bool,
        ∃ q, ((pget E i k h1).exec eq (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val).1 =
          .ok (.prim q) h1 ∧ (q = p ∨ E.O.strictEq p q = true) := by
  obtain ⟨m, hm1, hr1, hh⟩ := treach_define_missing_value hg hreach hm i r k p s hr hs hk hnl hmiss hinv hEq
  exact ⟨m, hm1, fun h1 hp hi eq => pget_holdsEq_mem E eq _ m h1 hp hi i r k s p hr1 hs hh⟩

/-! ### The rest object from every reachable state -/

/-- **A hidden key of the rest object is not a dependency, from every reachable state
  (props.rest.contents).** In every state that programs reach with teardowns, after a run of the
  child's effect `console.log(rest.k)` for a key `k` of the pattern, the effect has no dependency
  (Theorem D on the run; step 2.a of sec-createrestprops performs no Get), so no event handler of
  the parent schedules it. The memory cell holds a memory before and after the run (Theorem F'). -/
theorem treach_child_rest_hidden_quiet {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (A : Attrs P) (hidden : List PKey) (key : PKey) (hkey : key ∈ hidden)
    (hge : g.eff e = react k (logRest1 A hidden key)) (body : M P Unit) :
    (runEff g e st).effDeps e = [] ∧
      (e ∈ (topRun g (top body) (runEff g e st)).sched → e ∈ (runEff g e st).sched) := by
  obtain ⟨hc, _⟩ := treach_inv hg hreach
  obtain ⟨m, hm1, _⟩ := cellOk_runEff E n0 g hg e st hc
  obtain ⟨h, hm, _⟩ := hc
  exact child_rest_hidden_quiet g hv e k A hidden key hkey hge st h hm m hm1 body

/-- **Only the visible key is a dependency, from every reachable state (props.rest.contents,
  props.rest.reactive).** In every state that programs reach with teardowns, after a run of the
  child's effect `console.log(rest.k, rest.j)`, where `k` is a key of the pattern and the parent
  passes `j={t}`, every dependency of the effect is `t`, and an event handler of the parent that
  assigns a primitive to the variable `s` behind `k` (`s ≠ t`) does not schedule it. -/
theorem treach_child_rest_mixed_quiet {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) (hv : g.variant = .spec) (e : Nat)
    (k : RK) (A : Attrs P) (hidden : List PKey) (key key2 : PKey) (hkey : key ∈ hidden)
    (hkey2 : key2 ∉ hidden) (t : Nat) (ht : attrFind A key2 = some (.expr t))
    (hge : g.eff e = react k (logRest2 A hidden key key2)) (s : Nat) (hst : s ≠ t) (ht0 : t ≠ cell)
    (raw : Bool) (p : P) :
    (∀ d ∈ (runEff g e st).effDeps e, d.sig = .src t) ∧
      (e ∈ (topRun g (top (setVar E s raw (.prim p))) (runEff g e st)).sched → e ∈ (runEff g e st).sched) := by
  obtain ⟨hc, _⟩ := treach_inv hg hreach
  obtain ⟨m, hm1, _⟩ := cellOk_runEff E n0 g hg e st hc
  obtain ⟨h, hm, _⟩ := hc
  exact child_rest_mixed_quiet E g hv e k A hidden key key2 hkey hkey2 t ht hge st h hm m hm1 s hst ht0 raw p

end SvelteReactivity.StateExt.Rows46Fin
