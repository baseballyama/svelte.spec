/-
  Annex D.1, chapters 04 and 06 on the machine, second part (sec-annex-d-lean-rows-04-06-gaps): the
  properties of an exported state proxy whose sources the reading reaction creates
  (state.module.import-reactive).

  `Rows46Modules.lean` proved that a reaction of any instance that reads an exported state variable
  depends on it (`module_dep`); a property of an exported state proxy that has no source yet was not
  covered: its first read inside a reaction creates the property source (step 4 of
  sec-stateproxyget, CreatePropertySource), and whether the reaction then depends on it depends on
  whether that source is owned by the reaction (sec-reactivity-owned-sources). Here:

  * `pget_present_exec`: from a fresh memory, StateProxyGet of a key that has no source and that the
    target has as a writable data property holding a primitive, in a run that did not create the
    proxy, reads with Get exactly the new source, which holds that primitive (step 4.a:
    CreatePropertySource is performed as if by the reaction in which P was created, so the source
    is not owned by the reader);
  * `module_first_read_deps` (state.module.import-reactive, every state of `MReach`): a run of an
    effect of any component instance whose function reads an exported `$state` variable holding a
    state proxy and then, for the first time, a property of it, records exactly two dependencies:
    the variable and the source that the read creates;
  * `treach_first_read_deps`: the same in every state of `TReach`, for any variable.

  The value of the variable is its value as the memory resolves it (`M.resolve`): an exported
  `export const store = $state({...})` is never written by a Set, so it holds the initial value
  that CreateSource gave it (sec-createsource).

  Simplifications: the property holds a primitive (an object would also create a nested proxy,
  whose sources are numbered before the property source); the reader did not create the proxy
  (`born`), as for a proxy that a module created at its top level.

  Clause references: sec-state-modules-runtime, sec-stateproxyget, sec-createpropertysource,
  sec-createsource, sec-reactivity-owned-sources, sec-get, sec-state-variables,
  state.module.import-reactive, state.module.shared, state.proxy.get-tracking.
-/
import SvelteReactivity.Rows46GapTop

namespace SvelteReactivity.StateExt.Rows46Gap

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- The initial value of the source that CreateSource has just created (sec-createsource). -/
theorem initOf_app_fresh : ∀ (l : List (Nat × SV P)) (n : Nat) (v : SV P), (∀ q ∈ l, q.1 ≠ n) →
    M.initOf (l ++ [(n, v)]) n = v
  | [], n, v, _ => by simp [M.initOf]
  | (a, b) :: l, n, v, hl => by
    simp only [List.cons_append, M.initOf]
    have : a ≠ n := hl (a, b) List.mem_cons_self
    simp only [this, ite_false]
    exact initOf_app_fresh l n v (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- **The first read of a present property creates a source and reads it (step 4 of
  sec-stateproxyget, sec-createpropertysource, state.proxy.get-tracking).** From a fresh memory,
  StateProxyGet of a key that has no source, that the target has, as a writable data property
  holding a primitive `v`, in a run that did not create the proxy and outside `untrack`, performs
  exactly one Get, of the next source, and returns `v`. -/
theorem pget_present_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (hf : Fresh h σ) (i : Nat) (r : PR P) (k : PKey) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = none) (q : P) (en c : Bool)
    (hd : tGop E h.objs r.target k = some (.data (.prim q) true en c))
    (hx : tHas E h.objs r.target k = true) (hu : h.untrack = false) (hown : ownAs h r.born = false) :
    Prg.Act.tracked ((pget E i k h).exec eq σ).2.1 = [h.nsrc] ∧
      (match ((pget E i k h).exec eq σ).1 with | .ok v _ => v = .prim q | .err _ _ => False) := by
  obtain ⟨hun, hin, hno⟩ := hf.next
  have htr : tracked E h.objs r.target k = true := by simp [tracked, hd]
  have hini : M.initOf (h.inits ++ [(h.nsrc, SV.js (XJ.prim q))]) h.nsrc = .js (.prim q) :=
    initOf_app_fresh _ _ _ hin
  simp only [pget, hr, hs, hx, htr, Bool.not_true, Bool.true_or, Bool.or_true, ite_true, initial, tGet, hd,
    M.bind_eq, M.bind, M.pure, M.pureStd_app, Prg.bind, proxifyO, isStateProxy, kindOf, createProp, hown,
    M.newSrc, addSource, M.getS]
  have hr' : h.prx[i]? = some r := hr
  simp only [ite_self, Prg.bind, prxAt, hr']
  have hl : (lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] })[i]? =
      some { r with sources := r.sources ++ [(k, h.nsrc)] } := lset_self _ _ _ r hr'
  simp only [Prg.bind, hr', hl, show ownAs h r.born = false from hown, Bool.false_eq_true, ite_false, hu,
    hno, false_or, Prg.exec, Prg.Act.tracked, M.resolve, hun, hini, decode]
  exact ⟨trivial, trivial⟩

/-- A reaction that reads the state variable `x` and then the property `key` of its value
  (`obj.key`, sec-state-variables, sec-stateproxyget). -/
def readKey (E : Env P) (x : Nat) (key : PKey) : M P Unit :=
  M.bind (getVar x) (fun v => M.bind (vGet E v key) (fun _ => M.pure ()))

/-- The reads of `readKey` from a fresh memory at the start of a run, when `x` holds a state proxy
  (as the memory resolves it: a variable that no Set has written holds its initial value,
  sec-createsource, as an exported `$state` variable that is never reassigned does) whose `key` has
  no source and is a writable data property of its target holding a primitive:
  `x`, then the new source. -/
theorem readKey_tracked (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (k : RK) (h : H P)
    (hf : Fresh (startRun k h) σ) (x : Nat) (i : Nat) (hxv : M.resolve h x (σ x) = .js (.prx i)) (r : PR P)
    (hr : prxAt h i = some r) (key : PKey) (hs : srcOf r.sources key = none) (q : P) (en c : Bool)
    (hd : tGop E h.objs r.target key = some (.data (.prim q) true en c))
    (hx : tHas E h.objs r.target key = true) (hown : r.born ≠ h.run + 1) :
    Prg.Act.tracked ((readKey E x key (startRun k h)).exec eq σ).2.1 = [x, h.nsrc] := by
  have hown' : ownAs (startRun k h) r.born = false := by simp [ownAs, startRun, hown]
  have hget : ((getVar x (startRun k h)).exec eq σ).1 = .ok (.prx i) (startRun k h) ∧
      ((getVar x (startRun k h)).exec eq σ).2.2 = σ ∧
      Prg.Act.tracked ((getVar x (startRun k h)).exec eq σ).2.1 = [x] := by
    have hxv' : M.resolve { h with rx := some k, run := h.run + 1, untrack := false, owned := [] } x (σ x) =
        .js (.prx i) := hxv
    simp [getVar, M.getS, startRun, M.bind, M.pure, Prg.bind, Prg.exec, Prg.Act.tracked, hxv', decode]
  obtain ⟨p1, p2⟩ := pget_present_exec E eq σ (startRun k h) hf i r key hr hs q en c hd hx rfl hown'
  unfold readKey M.bind
  rw [Prg.exec_bind, tracked_append]
  revert hget
  generalize (getVar x (startRun k h)).exec eq σ = q1
  obtain ⟨res1, acts1, σ1⟩ := q1
  rintro ⟨g1, g2, g3⟩
  simp only at g1 g2 g3
  subst g1; subst g2
  rw [g3]
  simp only
  have hv : vGet E (.prx i) key = pget E i key := rfl
  rw [hv, Prg.exec_bind, tracked_append]
  revert p1 p2
  generalize (pget E i key (startRun k h)).exec eq _ = q2
  obtain ⟨res2, acts2, σ2⟩ := q2
  intro p1 p2
  simp only at p1 p2
  rw [p1]
  cases res2 <;> simp [M.pure, Prg.exec, Prg.Act.tracked, startRun]

/-- **A first read of a property creates a dependency, in every reachable state
  (state.proxy.get-tracking, state.module.import-reactive).** In every state that programs reach with
  teardowns, a run of an effect whose function is a reaction that reads a state variable `x` (an
  existing source) holding a state proxy that the run did not create (as the memory resolves it: the
  initial value of a variable that no Set has written, sec-createsource), then a property of it that has
  no source and that its target has as a writable data property holding a primitive, records exactly
  two dependencies: `x` and the source that the read creates. -/
theorem treach_first_read_deps {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hv : g.variant = .spec) {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (e : Nat) (k : RK) (x : Nat) (key : PKey)
    (hge : g.eff e = react k (readKey E x key)) (hxn : x < h.nsrc) (i : Nat)
    (hxv : M.resolve h x (st.src.val x) = .js (.prx i)) (r : PR P) (hr : prxAt h i = some r)
    (hs : srcOf r.sources key = none) (q : P) (en c : Bool)
    (hd : tGop E h.objs r.target key = some (.data (.prim q) true en c))
    (hx : tHas E h.objs r.target key = true) (hown : r.born ≠ h.run + 1) :
    sigs ((runEff g e st).effDeps e) = [.src x, .src h.nsrc] := by
  rw [react_run_deps g hv e k _ hge st h hm]
  have hf := (trun_ok hg hreach hm k).2.1
  rw [readKey_tracked E g.srcEquals st.src.val k h hf x i hxv r hr key hs q en c hd hx hown]
  have hne : ¬ h.nsrc = x := by omega
  simp [addSigs, hne]

/-- **The properties of an exported state proxy are reactive in every instance
  (state.module.import-reactive, state.module.shared).** In every state of a program with modules,
  for every module in the map whose evaluation completed and every exported `$state` variable `x`
  that holds a state proxy that the reading run did not create (as the memory resolves it: an
  exported `$state` variable cannot be reassigned, so the machine never writes it and it holds the
  initial value that CreateSource gave it, sec-createsource) (as a proxy created at the top level of
  the module), a run of an effect of any component instance whose function reads `x` and then, for
  the first time, a property that has no source and that the target has as a writable data property
  holding a primitive, records exactly two dependencies: `x` and the property source that the read
  creates. That `x` exists is Theorem MOD. -/
theorem module_first_read_deps {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hv : g.variant = .spec) {D : Mods E} {reg : Reg} {st : St (SV P)} (hreach : MReach E n0 g D reg st)
    (m : Nat) (xs : List Nat) (hmr : (m, some xs) ∈ reg) (x : Nat) (hxs : x ∈ xs) {h : H P}
    (hm : st.src.val cell = .mem h) (e : Nat) (k : RK) (key : PKey)
    (hge : g.eff e = react k (readKey E x key)) (i : Nat)
    (hxv : M.resolve h x (st.src.val x) = .js (.prx i)) (r : PR P) (hr : prxAt h i = some r)
    (hs : srcOf r.sources key = none) (q : P) (en c : Bool)
    (hd : tGop E h.objs r.target key = some (.data (.prim q) true en c))
    (hx : tHas E h.objs r.target key = true) (hown : r.born ≠ h.run + 1) :
    sigs ((runEff g e st).effDeps e) = [.src x, .src h.nsrc] := by
  obtain ⟨h', hm', _, _, hn⟩ := (mreach_inv hg hreach).2 m xs hmr x hxs
  rw [hm] at hm'; cases hm'
  have hxn : x < h.nsrc := by have := Nat.le_max_right n0 (x + 1); omega
  exact treach_first_read_deps hg hv (mreach_treach hreach) hm e k x key hge hxn i hxv r hr hs q en c hd hx hown

end SvelteReactivity.StateExt.Rows46Gap
