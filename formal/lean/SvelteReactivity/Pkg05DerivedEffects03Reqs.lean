/-
  Annex D.1, package 05-derived-effects-03: the requirements about the owner of a derived
  (sec-evaluatederived, sec-derived-modules).

  * derived.inert, derived.inert.paused: `inert_changed`, `inert_warns_once`, `inert_silent`, `read_unchanged`,
    `inert_unchanged`, `inert_never_evaluated`, `inert_sources`, `inert_dep_changed`, `destroy_freezes`,
    `pause_freezes` (with `muted_steps` and `write_unmutes` of the module `Quiet`);
  * derived.inert.unevaluated: `unevaluated_first`, `recompute`, `error_dead_owner` (with `fixed_forever` of the
    module `Steps`);
  * derived.error.boundary: `error_boundary`, `error_unowned`, `error_first_run`, `error_no_boundary`;
  * derived.self-reference: `on_stack_throws`, `read_on_stack` (with `self_reference` of `Steps`, and
    `server_self_reference` and `server_read_on_stack` of `Server`);
  * derived.deps.created-in-reaction: `created_not_dep`, `created_dep_async`, `reaction_deps`;
  * derived.module: `create_lazy`, `write_lazy`, `recompute`, `open_needs`, `unowned_needs`, `read_unchanged`,
    `memo`, `unowned_never_warns`.

  All theorems hold for every program, graph, configuration and call depth, unless they say otherwise. The
  read can be made by any code: `stk` are the deriveds being evaluated and `chk` those whose dependencies
  are being checked when it is made; both are empty for a read by an effect, an event handler or an
  initialization (`get c n` is `getM c (updD c n [] [])`).
-/
import SvelteReactivity.Pkg05DerivedEffects03Quiet

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects03

open SvelteReactivity

variable {V X : Type} {stk chk : List Nat}

theorem getM_some {c : Cfg V X} {upd : Nat → St V X → St V X × Option X} {d : Nat} {st st' : St V X} {x : X}
    (hd : d < st.nd) (h : upd d st = (st', some x)) : getM c upd (.der d) st = (st', .error x, none) := by
  simp only [getM, ite_eq_left hd, h]

theorem getM_none {c : Cfg V X} {upd : Nat → St V X → St V X × Option X} {d : Nat} {st st' : St V X}
    (hd : d < st.nd) (h : upd d st = (st', none)) :
    getM c upd (.der d) st = (st', (st'.ders d).cur c, some (st'.ders d).ver) := by
  simp only [getM, ite_eq_left hd, h]

/-! ### The check of the dependencies, declaratively -/

/-- Every dependency, brought up to date in order, has the recorded version: none has changed
  (step 4 of sec-isdirty). -/
inductive Passes (upd : Nat → St V X → St V X × Option X) : List Dp → St V X → St V X → Prop where
  | nil (st : St V X) : Passes upd [] st st
  | src {i v : Nat} {rest : List Dp} {st st' : St V X} (h : st.sver i = v) (hr : Passes upd rest st st') :
      Passes upd (⟨.src i, v⟩ :: rest) st st'
  | der {e v : Nat} {rest : List Dp} {st st1 st' : St V X} (hu : upd e st = (st1, none))
      (h : (st1.ders e).ver = v) (hr : Passes upd rest st1 st') : Passes upd (⟨.der e, v⟩ :: rest) st st'

/-- The dependencies in `pre` have not changed, and the one after them, brought up to date, has another
  version than the recorded one: a dependency has changed. -/
def Changed (upd : Nat → St V X → St V X × Option X) (deps : List Dp) (st st' : St V X) : Prop :=
  ∃ pre p post st1, deps = pre ++ p :: post ∧ Passes upd pre st st1 ∧
    ((∃ i, p.sig = .src i ∧ st' = st1) ∨ ∃ e, p.sig = .der e ∧ upd e st1 = (st', none)) ∧
    st'.curVer p.sig ≠ p.ver

theorem check_passes {upd : Nat → St V X → St V X × Option X} {deps : List Dp} {st st' : St V X}
    (h : Passes upd deps st st') : checkDeps upd deps st = (st', .clean) := by
  induction h with
  | nil st => rfl
  | src h _ ih => rw [checkDeps]; simp only [ite_eq_left h, ih]
  | der hu h _ ih => rw [checkDeps]; simp only [hu, ite_eq_left h, ih]

theorem check_changed {upd : Nat → St V X → St V X × Option X} {deps : List Dp} {st st' : St V X}
    (h : Changed upd deps st st') : checkDeps upd deps st = (st', .dirty) := by
  obtain ⟨pre, p, post, st1, rfl, hp, hc, hne⟩ := h
  induction hp with
  | nil st =>
    rw [List.nil_append, checkDeps]
    rcases hc with ⟨i, hs, rfl⟩ | ⟨e, hs, hu⟩
    · rw [hs] at hne; simp only [hs]; exact ite_eq_right hne
    · rw [hs] at hne; simp only [hs, hu]; exact ite_eq_right hne
  | src h _ ih => rw [List.cons_append, checkDeps]; simp only [ite_eq_left h, ih hc]
  | der hu h _ ih => rw [List.cons_append, checkDeps]; simp only [hu, ite_eq_left h, ih hc]

/-- The three outcomes of the check: nothing changed, something changed, or bringing a dependency up to
  date threw. -/
theorem check_cases (upd : Nat → St V X → St V X × Option X) : ∀ (deps : List Dp) (st : St V X),
    (∃ st', Passes upd deps st st') ∨ (∃ st', Changed upd deps st st') ∨
    ∃ st' x, checkDeps upd deps st = (st', .abrupt x) := by
  intro deps
  induction deps with
  | nil => intro st; exact .inl ⟨st, .nil st⟩
  | cons p rest ih =>
    intro st
    obtain ⟨s, v⟩ := p
    cases s with
    | src i =>
      by_cases h : st.sver i = v
      · rcases ih st with ⟨st', h'⟩ | ⟨st', pre, p, post, st1, rfl, h1, h2⟩ | ⟨st', x, h'⟩
        · exact .inl ⟨st', .src h h'⟩
        · exact .inr (.inl ⟨st', ⟨.src i, v⟩ :: pre, p, post, st1, rfl, .src h h1, h2⟩)
        · exact .inr (.inr ⟨st', x, by rw [checkDeps]; simp only [ite_eq_left h, h']⟩)
      · exact .inr (.inl ⟨st, [], _, rest, st, rfl, .nil st, .inl ⟨i, rfl, rfl⟩, h⟩)
    | der e =>
      rcases hu : upd e st with ⟨st1, _ | x⟩
      · by_cases h : (st1.ders e).ver = v
        · rcases ih st1 with ⟨st', h'⟩ | ⟨st', pre, p, post, st2, rfl, h1, h2⟩ | ⟨st', x, h'⟩
          · exact .inl ⟨st', .der hu h h'⟩
          · exact .inr (.inl ⟨st', ⟨.der e, v⟩ :: pre, p, post, st2, rfl, .der hu h h1, h2⟩)
          · exact .inr (.inr ⟨st', x, by rw [checkDeps]; simp only [hu, ite_eq_left h, h']⟩)
        · exact .inr (.inl ⟨st1, [], _, rest, st, rfl, .nil st, .inr ⟨e, rfl, hu⟩, h⟩)
      · exact .inr (.inr ⟨st1, x, by rw [checkDeps]; simp only [hu]⟩)

/-! ### Owners that are destroyed or paused -/

theorem Opens.check {st : St V X} {d : Nat} (h : Opens stk chk st) (hd : d < st.nd) : Opens stk (d :: chk) st :=
  ⟨h.1, fun m hm => by rcases List.mem_cons.1 hm with rfl | hm; exact hd; exact h.2 m hm⟩

theorem frozen_dirty {st : St V X} {d : Nat} (hf : Frozen st d) (upd : Nat → St V X → St V X × Option X) :
    isDirty upd d st = checkDeps upd (st.ders d).deps st := by
  unfold isDirty
  rw [ite_eq_right]
  have := hf.2
  cases hx : (st.ders d).val <;> simp_all

/-- The record of a derived whose owner is destroyed or inert is not changed by the check. -/
theorem frozen_check (c : Cfg V X) (n : Nat) {st st' : St V X} {d : Nat} {q : Chk X} (hi : Inv st)
    (ho : Opens stk chk st) (hf : Frozen st d) (h : checkDeps (updD c n stk (d :: chk)) (st.ders d).deps st = (st', q)) :
    st'.ders d = st.ders d ∧ Frozen st' d := by
  have h1 := (check_ok (upd_ok c n stk (d :: chk)) (st.ders d).deps st hi (ho.check (hf.lt hi))
    (fun p hp => (hi.dep d p hp).1)).fr
  rw [h] at h1
  exact ⟨h1.frozen d hf, h1.frozenKeep hf⟩

/-- **An inert derived whose dependency changed** (req derived.inert, req derived.inert.paused): Get of a
  derived that has been evaluated and whose owner is destroyed or inert, when one of its dependencies
  has changed since, returns the last value and performs step 2 of ExecuteDerived (`warnS`: it emits
  `derived_inert`, see `inert_warns_once` and `inert_silent`); the function is not called.
  `st'` is the state after the dependencies up to the changed one were brought up to date. -/
theorem inert_changed (c : Cfg V X) (n : Nat) {st st' : St V X} {d : Nat} {v : Except X V} (hi : Inv st)
    (ho : Opens stk chk st) (hk : d ∉ chk)
    (hf : Frozen st d) (hv : (st.ders d).val = some v)
    (hc : Changed (updD c n stk (d :: chk)) (st.ders d).deps st st') :
    getM c (updD c (n + 1) stk chk) (.der d) st = (warnS c d st', v, some (st.ders d).ver) := by
  have hq := check_changed hc
  obtain ⟨he, hz⟩ := frozen_check c n hi ho hf hq
  have hu : updD c (n + 1) stk chk d st = (warnS c d st', none) := by
    show updStep c (updD c n) stk chk d st = _
    unfold updStep
    rw [ite_eq_right hk, frozen_dirty hf, hq]
    show exec c (updD c n) stk chk d st' = _
    unfold exec
    exact ite_eq_left (by rw [hz.1, hz.2]; rfl)
  rw [getM_none (hf.lt hi) hu]
  show (_, ((warnS c d st').ders d).cur c, some ((warnS c d st').ders d).ver) = _
  rw [warnS_ders, he]; simp [DR.cur, hv]

/-- **An inert derived none of whose dependencies changed** (req derived.inert, req
  derived.inert.paused): Get returns the memoized value. The derived emits no warning (the event is `upd d none`) and
  its function is not called. -/
theorem inert_unchanged (c : Cfg V X) (n : Nat) {st st' : St V X} {d : Nat} {v : Except X V} (hi : Inv st)
    (ho : Opens stk chk st) (hk : d ∉ chk)
    (hf : Frozen st d) (hv : (st.ders d).val = some v)
    (hc : Passes (updD c n stk (d :: chk)) (st.ders d).deps st st') :
    getM c (updD c (n + 1) stk chk) (.der d) st = (st'.emit (.upd d none), v, some (st.ders d).ver) := by
  have hq := check_passes hc
  obtain ⟨he, hz⟩ := frozen_check c n hi ho hf hq
  have hu : updD c (n + 1) stk chk d st = (st'.emit (.upd d none), none) := by
    show updStep c (updD c n) stk chk d st = _
    unfold updStep
    rw [ite_eq_right hk, frozen_dirty hf, hq]
  rw [getM_none (hf.lt hi) hu]
  show (_, (st'.ders d).cur c, some (st'.ders d).ver) = _
  rw [he]; simp [DR.cur, hv]

/-- **An inert derived is never evaluated** (req derived.inert, req derived.inert.paused). In every case,
  with no hypothesis about its dependencies: Get of a derived that has been evaluated and whose owner
  is destroyed or inert does not call its function, directly or through other deriveds, and does not
  change its record. The read returns the last value, or it throws what bringing another derived, on
  which it depends, up to date threw. -/
theorem inert_never_evaluated (c : Cfg V X) (n : Nat) {st : St V X} {d : Nat} {v : Except X V} (hi : Inv st)
    (ho : Opens stk chk st) (hk : d ∉ chk)
    (hf : Frozen st d) (hv : (st.ders d).val = some v) :
    (∃ L, (getM c (updD c (n + 1) stk chk) (.der d) st).1.log = st.log ++ L ∧ Ev.eval d ∉ L) ∧
    (getM c (updD c (n + 1) stk chk) (.der d) st).1.ders d = st.ders d ∧
    ((getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = v ∨
      ∃ st' x, checkDeps (updD c n stk (d :: chk)) (st.ders d).deps st = (st', .abrupt x) ∧
        (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .error x) := by
  have hfr := (readerOk c (upd_ok c (n + 1) stk chk) (.der d) st hi ho).fr
  refine ⟨?_, hfr.frozen d hf, ?_⟩
  · obtain ⟨L, e, -, f, -⟩ := hfr.log; exact ⟨L, e, f d (.inl hf)⟩
  · rcases check_cases (updD c n stk (d :: chk)) (st.ders d).deps st with ⟨st', h⟩ | ⟨st', h⟩ | ⟨st', x, h⟩
    · rw [inert_unchanged c n hi ho hk hf hv h]; exact .inl rfl
    · rw [inert_changed c n hi ho hk hf hv h]; exact .inl rfl
    · refine .inr ⟨st', x, h, ?_⟩
      have hu : updD c (n + 1) stk chk d st = (st'.emit (.upd d (some x)), some x) := by
        show updStep c (updD c n) stk chk d st = _
        unfold updStep
        rw [ite_eq_right hk, frozen_dirty hf, h]
      rw [getM_some (hf.lt hi) hu]

/-- The check of the dependencies of `d` does not evaluate `d` and emits no `derived_inert` for it. -/
theorem quiet_outcome (c : Cfg V X) (n : Nat) {st st' : St V X} {d : Nat}
    (hc : Changed (updD c n stk (d :: chk)) (st.ders d).deps st st' ∨
      Passes (updD c n stk (d :: chk)) (st.ders d).deps st st') : Quiet d st st' := by
  have h := quiet_check d (quiet_upd c d n stk (d :: chk) List.mem_cons_self) (st.ders d).deps st
  rcases hc with hc | hc
  · rw [check_changed hc] at h; exact h
  · rw [check_passes hc] at h; exact h

/-- **The warning** (req derived.inert, req derived.inert.paused): in the case of `inert_changed`, if `d` is
  not silent, the events of the read contain exactly one `derived_inert` for `d`, the last one, and no
  evaluation of `d`. (Dependencies of `d` that are inert too can emit their own.) Afterwards `d` is silent
  exactly if it is connected (step 2.b of sec-executederived). A derived that never warned, or whose
  sources were written since, is not silent (`muted_steps`, `write_unmutes`); one that is not connected
  never is, so that each of its reads emits the warning. -/
theorem inert_warns_once (c : Cfg V X) (n : Nat) {st st' : St V X} {d : Nat} {v : Except X V} (hi : Inv st)
    (ho : Opens stk chk st) (hk : d ∉ chk) (hf : Frozen st d) (hv : (st.ders d).val = some v)
    (hc : Changed (updD c n stk (d :: chk)) (st.ders d).deps st st')
    (hm : st.muted d = false ∨ c.conn st' d = false) :
    (∃ L, (getM c (updD c (n + 1) stk chk) (.der d) st).1.log = st.log ++ L ++ [.warn d] ∧
      Ev.eval d ∉ L ∧ Ev.warn d ∉ L) ∧
    (getM c (updD c (n + 1) stk chk) (.der d) st).1.muted d = c.conn st' d := by
  obtain ⟨hq, L, e, h1, h2⟩ := quiet_outcome c n (.inl hc)
  have hw : warnS c d st' = { st' with muted := fset st'.muted d (c.conn st' d) }.emit (.warn d) := by
    rcases warnS_cases c d st' with ⟨a, b, -⟩ | ⟨-, h⟩
    · rcases hm with hm | hm
      · rw [hq, hm] at a; cases a
      · rw [hm] at b; cases b
    · exact h
  rw [inert_changed c n hi ho hk hf hv hc, hw]
  exact ⟨⟨L, by simp [St.emit, e], h1, h2⟩, by simp [St.emit, fset]⟩

/-- **The warning is not repeated** (step 2.b of sec-executederived): while `d` is connected and silent, a
  read returns the last value and emits no `derived_inert` for it. -/
theorem inert_silent (c : Cfg V X) (n : Nat) {st st' : St V X} {d : Nat} {v : Except X V} (hi : Inv st)
    (ho : Opens stk chk st) (hk : d ∉ chk) (hf : Frozen st d) (hv : (st.ders d).val = some v)
    (hc : Changed (updD c n stk (d :: chk)) (st.ders d).deps st st')
    (hm : st.muted d = true) (hn : c.conn st' d = true) :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = v ∧
    ∃ L, (getM c (updD c (n + 1) stk chk) (.der d) st).1.log = st.log ++ L ∧ Ev.eval d ∉ L ∧ Ev.warn d ∉ L := by
  obtain ⟨hq, L, e, h1, h2⟩ := quiet_outcome c n (.inl hc)
  have hw : warnS c d st' = st'.emit (.muted d) := by
    rcases warnS_cases c d st' with ⟨-, -, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hq, hm, hn] at h; cases h
  rw [inert_changed c n hi ho hk hf hv hc, hw]
  exact ⟨rfl, L ++ [.muted d], by simp [St.emit, e], by simp [h1], by simp [h2]⟩

/-- **No change, no evaluation and no warning** (req derived.module, req derived.inert, req
  derived.inert.paused). For every derived that has a value, whatever its owner is: when no dependency
  has changed (`Passes`), Get returns the value, keeps the record of the derived, does not call the
  function and emits no `derived_inert` for it. -/
theorem read_unchanged (c : Cfg V X) (n : Nat) {st st' : St V X} {d : Nat} {v : Except X V} (hi : Inv st)
    (ho : Opens stk chk st) (hk : d ∉ chk) (hd : d < st.nd) (hv : (st.ders d).val = some v)
    (hc : Passes (updD c n stk (d :: chk)) (st.ders d).deps st st') :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = v ∧
    (getM c (updD c (n + 1) stk chk) (.der d) st).1.ders d = st.ders d ∧
    ∃ L, (getM c (updD c (n + 1) stk chk) (.der d) st).1.log = st.log ++ L ∧ Ev.eval d ∉ L ∧ Ev.warn d ∉ L := by
  have hq := check_passes hc
  have hfr := (check_ok (upd_ok c n stk (d :: chk)) (st.ders d).deps st hi (ho.check hd)
    (fun p hp => (hi.dep d p hp).1)).fr
  rw [hq] at hfr
  have he : st'.ders d = st.ders d := hfr.keep d (.inr List.mem_cons_self) hd
  have hu : updD c (n + 1) stk chk d st = (st'.emit (.upd d none), none) := by
    show updStep c (updD c n) stk chk d st = _
    unfold updStep isDirty
    rw [ite_eq_right hk, ite_eq_right (by simp [hv]), hq]
  rw [getM_none hd hu]
  refine ⟨?_, he, ?_⟩
  · show (st'.ders d).cur c = v
    rw [he]; simp [DR.cur, hv]
  · obtain ⟨-, L, e, h1, h2⟩ := (quiet_outcome c n (.inr hc)).trans (Quiet.emit st' (.upd d none) (by simp) (by simp))
    exact ⟨L, e, h1, h2⟩

theorem check_sources (upd : Nat → St V X → St V X × Option X) (st : St V X) : ∀ (deps : List Dp),
    (∀ p ∈ deps, ∃ i, p.sig = .src i) →
    checkDeps upd deps st = (st, if ∀ p ∈ deps, p.ver = st.curVer p.sig then .clean else .dirty) := by
  intro deps
  induction deps with
  | nil => intro _; simp [checkDeps]
  | cons p rest ih =>
    intro h
    obtain ⟨i, hs⟩ := h p List.mem_cons_self
    rw [checkDeps]; simp only [hs]
    by_cases hv : st.sver i = p.ver
    · rw [ite_eq_left hv, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
      have : p.ver = st.curVer p.sig := by rw [hs]; exact hv.symm
      simp [this]
    · rw [ite_eq_right hv]
      have : ¬ p.ver = st.curVer p.sig := by rw [hs]; exact fun h => hv h.symm
      simp [this]

/-- **An inert derived of sources** (req derived.inert, req derived.inert.paused): if the last evaluation
  read sources only, Get returns the last value; it performs step 2 of ExecuteDerived (`warnS`) if a source
  was written since (it has a newer version), and only ends a clean check otherwise. -/
theorem inert_sources (c : Cfg V X) (n : Nat) {st : St V X} {d : Nat} {v : Except X V} (hi : Inv st)
    (hk : d ∉ chk) (hf : Frozen st d) (hv : (st.ders d).val = some v) (hs : ∀ p ∈ (st.ders d).deps, ∃ i, p.sig = .src i) :
    getM c (updD c (n + 1) stk chk) (.der d) st =
      (if ∀ p ∈ (st.ders d).deps, p.ver = st.curVer p.sig then st.emit (.upd d none) else warnS c d st, v,
        some (st.ders d).ver) := by
  have hq := check_sources (updD c n stk (d :: chk)) st _ hs
  have hcur : (st.ders d).cur c = v := by simp [DR.cur, hv]
  have hu : updD c (n + 1) stk chk d st =
      (if ∀ p ∈ (st.ders d).deps, p.ver = st.curVer p.sig then st.emit (.upd d none) else warnS c d st, none) := by
    show updStep c (updD c n) stk chk d st = _
    unfold updStep
    rw [ite_eq_right hk, frozen_dirty hf, hq]
    split
    · next h => split at h <;> cases h
    · next h =>
      split at h
      · next h' => cases h; rw [ite_eq_left h']
      · cases h
    · next h =>
      split at h
      · cases h
      · next h' =>
        cases h; rw [ite_eq_right h']; unfold exec
        exact ite_eq_left (by rw [hf.1, hf.2]; rfl)
  rw [getM_none (hf.lt hi) hu]
  have hd : (if ∀ p ∈ (st.ders d).deps, p.ver = st.curVer p.sig then st.emit (.upd d none) else warnS c d st).ders =
      st.ders := by split; exact rfl; exact warnS_ders c d st
  rw [hd, hcur]

/-- An inert derived one of whose dependencies already has a newer version warns, whatever its other
  dependencies are (req derived.inert, req derived.inert.paused): the read returns the last value with
  the warning, or bringing another dependency up to date threw. -/
theorem inert_dep_changed (c : Cfg V X) (n : Nat) {st : St V X} {d : Nat} {v : Except X V} (hi : Inv st)
    (ho : Opens stk chk st) (hk : d ∉ chk)
    (hf : Frozen st d) (hv : (st.ders d).val = some v)
    (hc : ∃ p ∈ (st.ders d).deps, p.ver ≠ st.curVer p.sig) :
    (∃ st' : St V X, getM c (updD c (n + 1) stk chk) (.der d) st = (warnS c d st', v, some (st.ders d).ver)) ∨
      ∃ st' x, checkDeps (updD c n stk (d :: chk)) (st.ders d).deps st = (st', .abrupt x) := by
  have q := check_ok (upd_ok c n stk (d :: chk)) (st.ders d).deps st hi (ho.check (hf.lt hi))
    (fun p hp => (hi.dep d p hp).1)
  rcases check_cases (updD c n stk (d :: chk)) (st.ders d).deps st with ⟨st', h⟩ | ⟨st', h⟩ | ⟨st', x, h⟩
  · obtain ⟨p, hp, hne⟩ := hc
    have := (hi.dep d p hp).2
    exact absurd (by rw [check_passes h]) (q.stale ⟨p, hp, by omega⟩)
  · exact .inl ⟨st', inert_changed c n hi ho hk hf hv h⟩
  · exact .inr ⟨st', x, h⟩

theorem runTds_keep (c : Cfg V X) (n : Nat) : ∀ (l : List (Nat × Prog V X)) {st : St V X}, Good st →
    (∀ d, d < st.nd → (runTds c n l st).ders d = st.ders d) ∧ EffLe st (runTds c n l st) := by
  intro l
  induction l with
  | nil => intro st _; exact ⟨fun _ _ => rfl, .refl _⟩
  | cons a rest ih =>
    obtain ⟨e, p⟩ := a
    intro st h
    have h1 := runTd_nx c n e p h
    have hf := runTd_fr c n e p h.inv
    have he : EffLe st (runTd c n e p st).1 := hf.eff
    have hd : ∀ d, d < st.nd → (runTd c n e p st).1.ders d = st.ders d := hf.ders
    unfold runTds
    dsimp only
    split
    · obtain ⟨i1, i2⟩ := ih h1.good
      exact ⟨fun d hn => (i1 d (Nat.lt_of_lt_of_le hn h1.nd)).trans (hd d hn), he.trans i2⟩
    · next x _ =>
      have h2 : Good ((runTd c n e p st).1.emit (.out (.error x))) :=
        ⟨⟨h1.good.inv.sv, h1.good.inv.dv, h1.good.inv.dep, h1.good.inv.new⟩, h1.good.eff⟩
      obtain ⟨i1, i2⟩ := ih h2
      exact ⟨fun d hn => (i1 d (Nat.lt_of_lt_of_le hn h1.nd)).trans (hd d hn), he.trans i2⟩

/-- **DestroyEffect freezes the deriveds of the subtree** (req derived.inert): after `destroy e`, every
  derived that has a value and whose owner is `e` or a descendant of `e` is in the case of the theorems
  about inert deriveds, with the value and the dependencies that it had. -/
theorem destroy_freezes (c : Cfg V X) (n : Nat) {st : St V X} (h : Good st) {e o d : Nat}
    (ho : (st.ders d).owner = some o) (hu : under st.effs e o = true) (hv : (st.ders d).val.isSome = true) :
    Frozen (step c n (.destroy e) st) d ∧ (step c n (.destroy e) st).ders d = st.ders d ∧
      ((step c n (.destroy e) st).effs o).dead = true := by
  have h0 : Nx st { st with old := fun _ => none } := nx_of h rfl rfl rfl rfl h.eff (.inl rfl)
  have h1 := markUnder_nx h0.good (fun r => { r with dead := true }) (fun _ => rfl) e
  obtain ⟨k1, k2⟩ := runTds_keep c n (tds e st) h1.good
  have hd : (step c n (.destroy e) st).ders d = st.ders d := k1 d (fixed_lt h.inv hv)
  have hdead : ((step c n (.destroy e) st).effs o).dead = true := by
    refine (k2 o).dead ?_
    show (if under st.effs e o then { st.effs o with dead := true } else st.effs o).dead = true
    rw [ite_eq_left hu]
  exact ⟨⟨by rw [hd, ho]; simp [St.stopped, hdead], by rw [hd]; exact hv⟩, hd, hdead⟩

/-- **PauseEffect freezes the deriveds of the subtree** (req derived.inert.paused), as `destroy_freezes`. -/
theorem pause_freezes (c : Cfg V X) (n : Nat) {st : St V X} {e o d : Nat}
    (ho : (st.ders d).owner = some o) (hu : under st.effs e o = true) (hv : (st.ders d).val.isSome = true) :
    Frozen (step c n (.pause e) st) d ∧ (step c n (.pause e) st).ders d = st.ders d ∧
      ((step c n (.pause e) st).effs o).dead = (st.effs o).dead := by
  have he : (step c n (.pause e) st).effs o = { st.effs o with inert := true } := by
    show (if under st.effs e o then { st.effs o with inert := true } else st.effs o) = _
    rw [ite_eq_left hu]
  exact ⟨⟨by show St.stopped _ (st.ders d).owner = true; rw [ho]; simp [St.stopped, he], hv⟩, rfl, by rw [he]⟩

/-! ### The evaluation of a derived -/

/-- The call of the function of `d` made by a read during the evaluations
  `stk` and the checks `chk`. -/
def runD (c : Cfg V X) (n : Nat) (stk chk : List Nat) (d : Nat) (st : St V X) : Res V X :=
  runP c (getM c (updD c n (d :: stk) chk)) true (st.ders d).owner (st.ders d).fn [] [] (st.emit (.eval d))

/-- The derived needs an evaluation: the check of its dependencies ends in `st1`, and it has no value or a
  dependency has changed; and the evaluation is allowed (it has no value, or its owner is live). -/
def Needs (c : Cfg V X) (n : Nat) (stk chk : List Nat) (d : Nat) (st st1 : St V X) : Prop :=
  ((st.ders d).val = none ∧ st1 = st) ∨
  ((st.ders d).val.isSome = true ∧ Changed (updD c n stk (d :: chk)) (st.ders d).deps st st1 ∧
    st1.stopped (st1.ders d).owner = false)

theorem read_eval (c : Cfg V X) (n : Nat) {d : Nat} {st st1 : St V X} (hs : d ∉ stk) (hk : d ∉ chk) (h : Needs c n stk chk d st st1) :
    updD c (n + 1) stk chk d st =
      (((finishD c d (st1.ders d).owner (runD c n stk chk d st1)).1.emit (.done d)).emit
          (.upd d (finishD c d (st1.ders d).owner (runD c n stk chk d st1)).2),
        (finishD c d (st1.ders d).owner (runD c n stk chk d st1)).2) := by
  show updStep c (updD c n) stk chk d st = _
  have hq : isDirty (updD c n stk (d :: chk)) d st = (st1, .dirty) := by
    unfold isDirty
    rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, -⟩
    · exact ite_eq_left (by simp [h1])
    · rw [ite_eq_right (by cases hx : (st.ders d).val <;> simp_all)]; exact check_changed h2
  unfold updStep
  rw [ite_eq_right hk, hq]
  show exec c (updD c n) stk chk d st1 = _
  unfold exec
  have hz : ¬ ((st1.stopped (st1.ders d).owner && (st1.ders d).val.isSome) = true) := by
    rcases h with ⟨h1, rfl⟩ | ⟨-, -, h3⟩
    · simp [h1]
    · simp [h3]
  dsimp only
  rw [ite_eq_right hz, ite_eq_right hs]
  rfl

theorem runD_ok (c : Cfg V X) (n : Nat) {d : Nat} {st st1 : St V X} (hi : Inv st) (ho : Opens stk chk st)
    (hd : d < st.nd) (h : Needs c n stk chk d st st1) : Fr stk (d :: chk) st st1 ∧ RunOk (d :: stk) chk (st1.emit (.eval d)) [] (runD c n stk chk d st1) ∧
      Open st1 d := by
  have q := isDirty_ok (chk := chk) (upd_ok c n stk (d :: chk)) (d := d) hi (ho.check hd)
  have hq : isDirty (updD c n stk (d :: chk)) d st = (st1, .dirty) := by
    unfold isDirty
    rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, -⟩
    · exact ite_eq_left (by simp [h1])
    · rw [ite_eq_right (by cases hx : (st.ders d).val <;> simp_all)]; exact check_changed h2
  have hop := q.dirty (by rw [hq])
  have hf := q.fr
  rw [hq] at hop hf
  exact ⟨hf, run_ok c (readerOk c (upd_ok c n (d :: stk) chk)) true _ _ [] [] _
    ⟨hf.inv.sv, hf.inv.dv, hf.inv.dep, hf.inv.new⟩
    ((ho.keep (Fr.mono hf)).push (Nat.lt_of_lt_of_le hd hf.nd) hop _) (by intro p hp; cases hp), hop⟩

/-! ### A derived first read after the destruction of its owner -/

/-- A run whose current effect is destroyed records no dependency (step 1.a of sec-get). -/
theorem run_dead (c : Cfg V X) {stk chk : List Nat} {rd : Reader V X} (hr : ReaderOk stk chk rd) (trk : Bool)
    (ae : Option Nat) : ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X), Inv st →
    Opens stk chk st → st.isDead ae = true → (runP c rd trk ae p acc own st).acc = acc := by
  intro p
  induction p with
  | ret v => intros; rfl
  | throw x => intros; rfl
  | read s k ih =>
    intro acc own st hi ho hd
    have hf := fr_rd (hr s st hi ho)
    show (runP c rd trk ae (k (rd s st).2.1) (if tracks trk ae own s st then _ else acc) own _).acc = acc
    rw [ite_eq_right (by simp [tracks, hd])]
    exact ih _ acc own _ hf.inv (ho.keep hf) (hf.eff.isDead hd)
  | readU s k ih =>
    intro acc own st hi ho hd
    have hf := fr_rd (hr s st hi ho)
    exact ih _ acc own _ hf.inv (ho.keep hf) (hf.eff.isDead hd)
  | create fn k _ ih =>
    intro acc own st hi ho hd
    have hf := fr_create (stk := stk) (chk := chk) hi fn ae
    exact ih _ acc _ _ hf.inv (ho.keep hf) (hf.eff.isDead hd)
  | say v next ih =>
    intro acc own st hi ho hd
    have hf := Fr.emit (stk := stk) (chk := chk) hi (.say v) (fun w => ⟨none, rfl⟩) (by simp) (by simp)
    exact ih acc own _ hf.inv (ho.keep hf) (hf.eff.isDead hd)

theorem finishD_deps (c : Cfg V X) (d : Nat) (o : Option Nat) (r : Res V X) (hi : Inv r.st) :
    ((finishD c d o r).1.ders d).val.isSome = true ∧
      ((finishD c d o r).1.ders d).deps.map (·.sig) = r.acc.map (·.1) ∧
      ((finishD c d o r).1.ders d).fn = (r.st.ders d).fn ∧
      ((finishD c d o r).1.ders d).owner = (r.st.ders d).owner := by
  obtain ⟨v, st', e, e2, -⟩ := finishD_spec c d o r hi
  obtain ⟨h1, h2, h3, h4⟩ := commit_self c d r.acc v st'
  rw [e]
  exact ⟨h4, by rw [h3]; simp [resolve], by rw [h1, e2], by rw [h2, e2]⟩

/-- **The first read after the destruction of the owner** (req derived.inert.unevaluated): Get of a
  derived that was never evaluated and whose owner is destroyed evaluates it (the evaluation is the
  first event), emits no `derived_inert` for it, and leaves it with a value and no dependencies.
  `fixed_forever` then says that, whatever happens later, it is not evaluated again, keeps this value
  and never warns; `fixed_read` that every later Get returns the value. -/
theorem unevaluated_first (c : Cfg V X) (n : Nat) {st : St V X} {d o : Nat} (hi : Inv st)
    (hop' : Opens stk chk st) (hs : d ∉ stk) (hk : d ∉ chk) (hd : d < st.nd)
    (ho : (st.ders d).owner = some o) (hdead : (st.effs o).dead = true) (hv : (st.ders d).val = none) :
    Fixed (getM c (updD c (n + 1) stk chk) (.der d) st).1 d ∧
    ∃ L, (getM c (updD c (n + 1) stk chk) (.der d) st).1.log = st.log ++ .eval d :: L ∧ Ev.warn d ∉ L := by
  have hn : Needs c n stk chk d st st := .inl ⟨hv, rfl⟩
  obtain ⟨-, q, hop⟩ := runD_ok c n hi hop' hd hn
  have hu := read_eval c n hs hk hn
  have hacc : (runD c n stk chk d st).acc = [] :=
    run_dead c (readerOk c (upd_ok c n (d :: stk) chk)) true _ _ [] [] _ ⟨hi.sv, hi.dv, hi.dep, hi.new⟩
      (hop'.push hd hop _) (by rw [ho]; exact hdead)
  obtain ⟨f1, f2, -⟩ := finishD_deps c d (st.ders d).owner (runD c n stk chk d st) q.fr.inv
  obtain ⟨v, st', e, e2, hf⟩ := finishD_spec c d (st.ders d).owner (runD c n stk chk d st) q.fr.inv
  have hfr := q.fr.trans (hf (d :: stk) chk)
  obtain ⟨L1, l1, -, -, w1⟩ := hfr.log
  have hw : Ev.warn d ∉ L1 := by
    intro hm
    have h1 := (w1 d hm).2.2.2
    rw [hfr.keep d (.inl List.mem_cons_self) hd] at h1
    have h1 : (st.ders d).val.isSome = true := h1
    rw [hv] at h1; cases h1
  have hlog : (finishD c d (st.ders d).owner (runD c n stk chk d st)).1.log = st.log ++ .eval d :: L1 := by
    rw [e, (commit_rest c d _ v st').2.2.2.2.1, l1]; simp [St.emit]
  have hst : (getM c (updD c (n + 1) stk chk) (.der d) st).1 = (updD c (n + 1) stk chk d st).1 := by
    rcases hx : updD c (n + 1) stk chk d st with ⟨s, _ | x⟩
    · rw [getM_none hd hx]
    · rw [getM_some hd hx]
  rw [hst, hu]
  refine ⟨⟨f1, ?_⟩, L1 ++ [.done d, .upd d (finishD c d (st.ders d).owner (runD c n stk chk d st)).2], ?_, ?_⟩
  · have f3 : ((finishD c d (st.ders d).owner (runD c n stk chk d st)).1.ders d).deps = [] := by
      rw [hacc] at f2; simpa using f2
    exact f3
  · simp [St.emit, hlog]
  · simp [hw]

/-- Every read of a derived that has a value and no dependencies returns the value; the only event is
  the end of the check (req derived.inert.unevaluated). -/
theorem fixed_read (c : Cfg V X) (n : Nat) {st : St V X} {d : Nat} {v : Except X V} (hk : d ∉ chk)
    (hd : d < st.nd) (hv : (st.ders d).val = some v) (he : (st.ders d).deps = []) :
    getM c (updD c (n + 1) stk chk) (.der d) st = (st.emit (.upd d none), v, some (st.ders d).ver) := by
  have hu : updD c (n + 1) stk chk d st = (st.emit (.upd d none), none) := by
    show updStep c (updD c n) stk chk d st = _
    unfold updStep isDirty
    rw [ite_eq_right hk, ite_eq_right (by simp [hv]), he]; rfl
  rw [getM_none hd hu]
  simp [St.emit, DR.cur, hv]

/-! ### Errors and error boundaries -/

/-- `HandledBy effs o b`: `b` is the effect of the error boundary, among `o` and its ancestors, that
  handles an exception from `o` (sec-invokeerrorboundary): it is live, it has completed its first run
  and has a handler, and every effect passed on the way up is not a boundary, or is a boundary that is
  destroyed or has no handler. -/
inductive HandledBy (effs : Nat → ER V X) : Nat → Nat → Prop where
  | here {b : Nat} (hk : (effs b).kind = .boundary true) (hr : (effs b).ran = true)
      (hd : (effs b).dead = false) : HandledBy effs b b
  | up {o p b : Nat} (hp : (effs o).parent = some p) (hlt : p < o)
      (hs : (∀ h, (effs o).kind ≠ .boundary h) ∨ (effs o).dead = true ∨
        ((effs o).kind = .boundary false ∧ (effs o).ran = true)) (h : HandledBy effs p b) : HandledBy effs o b

theorem climb_iff (effs : Nat → ER V X) (o : Nat) : ∀ b, climb effs o = some b ↔ HandledBy effs o b := by
  induction o using Nat.strongRecOn with
  | _ o ih =>
    intro b
    have hup : (match (effs o).parent with
        | none => none
        | some p => if _h : p < o then climb effs p else none) = some b ↔
        ∃ p, (effs o).parent = some p ∧ p < o ∧ HandledBy effs p b := by
      cases hp : (effs o).parent with
      | none => simp
      | some p =>
        by_cases h : p < o
        · simp [h, ih p h]
        · simp [h]
    have key : ∀ (hs : (∀ h, (effs o).kind ≠ .boundary h) ∨ (effs o).dead = true ∨
        ((effs o).kind = .boundary false ∧ (effs o).ran = true)),
        (∃ p, (effs o).parent = some p ∧ p < o ∧ HandledBy effs p b) ↔ HandledBy effs o b := by
      intro hs
      constructor
      · rintro ⟨p, h1, h2, h3⟩; exact .up h1 h2 hs h3
      · intro h
        cases h with
        | here hk hr hd =>
          rcases hs with hs | hs | hs
          · exact absurd hk (hs true)
          · rw [hd] at hs; cases hs
          · rw [hk] at hs; cases hs.1
        | up h1 h2 _ h3 => exact ⟨_, h1, h2, h3⟩
    rw [climb]
    cases hk : (effs o).kind with
    | user => exact hup.trans (key (.inl (by simp [hk])))
    | plain => exact hup.trans (key (.inl (by simp [hk])))
    | boundary handles =>
      dsimp only
      cases hd : (effs o).dead with
      | true => simp only [ite_true]; exact hup.trans (key (.inr (.inl hd)))
      | false =>
        cases hr : (effs o).ran with
        | false =>
          simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
          constructor
          · intro h; cases h
          · intro h
            cases h with
            | here _ hr' _ => rw [hr] at hr'; cases hr'
            | up _ _ hs _ =>
              rcases hs with hs | hs | hs
              · exact absurd hk (hs handles)
              · rw [hd] at hs; cases hs
              · rw [hr] at hs; cases hs.2
        | true =>
          cases handles with
          | false =>
            simp only [Bool.not_true, ite_false, Bool.false_eq_true]
            exact hup.trans (key (.inr (.inr ⟨hk, hr⟩)))
          | true =>
            simp only [Bool.not_true, ite_false, ite_true, Bool.false_eq_true]
            constructor
            · intro h; cases h; exact .here hk hr hd
            · intro h
              cases h with
              | here _ _ _ => rfl
              | up _ _ hs _ =>
                rcases hs with hs | hs | hs
                · exact absurd hk (hs true)
                · rw [hd] at hs; cases hs
                · rw [hk] at hs; cases hs.1

theorem commit_val {c : Cfg V X} (d : Nat) (acc : Acc) (r : Except X V) (st : St V X)
    (h : ∀ v w, r = .ok v → (st.ders d).val = some (.ok w) → c.eqv v w = true → v = w) :
    ((commit c d acc r st).ders d).val = some r := by
  unfold commit
  dsimp only
  split
  · next hs =>
    simp only [fset, ite_true]
    unfold sameV at hs
    split at hs
    · next w v hv => rw [hv, h v w rfl hv hs]
    · cases hs
  · simp [fset]

/-- **The exception of a derived goes to the boundary of its owner** (req derived.error.boundary). `d` is
  read and needs an evaluation, its function throws `x`, its owner `o` is live and has completed its first
  run, or is a user effect (step 3 of sec-handleerror), and the boundary `b` handles the exception. Then:
  * the read does not throw: it returns `undefined`, so any reader, `k`, goes on with `undefined` and has
    nothing to catch;
  * `undefined` is the value of the derived;
  * `b` shows its failed content with `x`, and the effects of its content are destroyed.
  `hu`: IsStrictlyEqual(`undefined`, w) is true for `undefined` only. -/
theorem error_boundary (c : Cfg V X) (n : Nat) {d o b : Nat} {x : X} {st st1 : St V X}
    (hs : d ∉ stk) (hk : d ∉ chk) (hd : d < st.nd) (hn : Needs c n stk chk d st st1)
    (hx : (runD c n stk chk d st1).res = .error x)
    (ho : (st1.ders d).owner = some o) (hran : ((runD c n stk chk d st1).st.effs o).ran = true ∨
      ((runD c n stk chk d st1).st.effs o).kind = .user)
    (hlive : ((runD c n stk chk d st1).st.effs o).dead = false) (hb : HandledBy (runD c n stk chk d st1).st.effs o b)
    (hu : ∀ w, c.eqv c.undef w = true → c.undef = w) :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .ok c.undef ∧
    ((getM c (updD c (n + 1) stk chk) (.der d) st).1.ders d).val = some (.ok c.undef) ∧
    ((getM c (updD c (n + 1) stk chk) (.der d) st).1.effs b).failed = some x ∧
    (∀ e, e ≠ b → under (runD c n stk chk d st1).st.effs b e = true →
      ((getM c (updD c (n + 1) stk chk) (.der d) st).1.effs e).dead = true) ∧
    (∀ trk ae k acc own, ∃ acc',
      runP c (getM c (updD c (n + 1) stk chk)) trk ae (.read (.der d) k) acc own st =
        runP c (getM c (updD c (n + 1) stk chk)) trk ae (k (.ok c.undef)) acc' own
          ((getM c (updD c (n + 1) stk chk) (.der d) st).1.emit (.rd (.der d) (.ok c.undef)))) := by
  have hh : handleErr (some o) x (runD c n stk chk d st1).st = (failB b x (runD c n stk chk d st1).st, .undef) := by
    unfold handleErr
    rcases hran with h | h <;> simp [h, hlive, (climb_iff _ o b).2 hb]
  have hf : finishD c d (st1.ders d).owner (runD c n stk chk d st1) =
      (commit c d (runD c n stk chk d st1).acc (.ok c.undef) (failB b x (runD c n stk chk d st1).st), none) := by
    unfold finishD; rw [hx, ho]; dsimp only; rw [hh]
  have hv := commit_val (c := c) d (runD c n stk chk d st1).acc (.ok c.undef) (failB b x (runD c n stk chk d st1).st)
    (fun v w hv _ he => by cases hv; exact hu w he)
  have he := (commit_rest c d (runD c n stk chk d st1).acc (.ok c.undef) (failB b x (runD c n stk chk d st1).st)).2.2.2.1
  have hg := getM_none (c := c) hd ((read_eval c n hs hk hn).trans (by rw [hf]))
  have hval : (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .ok c.undef := by
    show (getM c _ _ _).2.1 = _
    rw [hg]
    show ((commit c d (runD c n stk chk d st1).acc (.ok c.undef) (failB b x (runD c n stk chk d st1).st)).ders d).cur c = _
    unfold DR.cur; rw [hv]; rfl
  refine ⟨hval, ?_, ?_, ?_, ?_⟩
  · show ((getM c _ _ _).1.ders d).val = _
    rw [hg]; exact hv
  · show ((getM c _ _ _).1.effs b).failed = _
    rw [hg]
    show ((commit c d _ _ _).effs b).failed = _
    rw [he]; simp [failB]
  · intro e hne hun
    show ((getM c _ _ _).1.effs e).dead = _
    rw [hg]
    show ((commit c d _ _ _).effs e).dead = _
    rw [he]; simp [failB, hne, hun]
  · intro trk ae k acc own
    refine ⟨if tracks trk ae own (.der d) st then stamp (note acc (.der d)) (.der d)
      (getM c (updD c (n + 1) stk chk) (.der d) st).2.2 else acc, ?_⟩
    rw [runP, hval]

theorem finishD_throw (c : Cfg V X) (n : Nat) {d : Nat} {x : X} {o : Option X} {st st1 : St V X}
    (hs : d ∉ stk) (hk : d ∉ chk) (hd : d < st.nd) (hn : Needs c n stk chk d st st1)
    (hf : finishD c d (st1.ders d).owner (runD c n stk chk d st1) =
      (commit c d (runD c n stk chk d st1).acc (.error x) (runD c n stk chk d st1).st, o)) (ho : o = none ∨ o = some x) :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .error x ∧
    ((getM c (updD c (n + 1) stk chk) (.der d) st).1.ders d).val = some (.error x) ∧
    (getM c (updD c (n + 1) stk chk) (.der d) st).1.effs = (runD c n stk chk d st1).st.effs := by
  have hv := commit_val (c := c) d (runD c n stk chk d st1).acc (.error x) (runD c n stk chk d st1).st
    (fun v w hv _ _ => by cases hv)
  have he := (commit_rest c d (runD c n stk chk d st1).acc (.error x) (runD c n stk chk d st1).st).2.2.2.1
  have hu := read_eval c n hs hk hn
  rw [hf] at hu
  have hst : (getM c (updD c (n + 1) stk chk) (.der d) st).1 = (updD c (n + 1) stk chk d st).1 ∧
      (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .error x := by
    rcases ho with rfl | rfl
    · rw [getM_none hd hu]
      refine ⟨by rw [hu], ?_⟩
      show ((commit c d (runD c n stk chk d st1).acc (.error x) (runD c n stk chk d st1).st).ders d).cur c = _
      unfold DR.cur; rw [hv]; rfl
    · rw [getM_some hd hu]; exact ⟨by rw [hu], rfl⟩
  rw [hst.1, hu]
  exact ⟨hst.2, hv, he⟩

/-- **A derived without owner** (req derived.error.boundary): the read throws the exception, which is the
  value of the derived; no boundary gets it, wherever the reader is. -/
theorem error_unowned (c : Cfg V X) (n : Nat) {d : Nat} {x : X} {st st1 : St V X}
    (hs : d ∉ stk) (hk : d ∉ chk) (hd : d < st.nd) (hn : Needs c n stk chk d st st1)
    (hx : (runD c n stk chk d st1).res = .error x)
    (ho : (st1.ders d).owner = none) :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .error x ∧
    ((getM c (updD c (n + 1) stk chk) (.der d) st).1.ders d).val = some (.error x) ∧
    (getM c (updD c (n + 1) stk chk) (.der d) st).1.effs = (runD c n stk chk d st1).st.effs :=
  finishD_throw c n hs hk hd hn (o := none) (by unfold finishD; rw [hx, ho]; rfl) (.inl rfl)

/-- **A derived whose owner has not completed its first run** (req derived.error.boundary): the read throws
  the exception, and no boundary gets it. -/
theorem error_first_run (c : Cfg V X) (n : Nat) {d o : Nat} {x : X} {st st1 : St V X}
    (hs : d ∉ stk) (hk : d ∉ chk) (hd : d < st.nd) (hn : Needs c n stk chk d st st1)
    (hx : (runD c n stk chk d st1).res = .error x)
    (ho : (st1.ders d).owner = some o)
    (hran : ((runD c n stk chk d st1).st.effs o).ran = false)
    (hku : ((runD c n stk chk d st1).st.effs o).kind ≠ .user) :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .error x ∧
    ((getM c (updD c (n + 1) stk chk) (.der d) st).1.ders d).val = some (.error x) ∧
    (getM c (updD c (n + 1) stk chk) (.der d) st).1.effs = (runD c n stk chk d st1).st.effs := by
  refine finishD_throw c n hs hk hd hn (o := some x) ?_ (.inr rfl)
  unfold finishD; rw [hx, ho]; dsimp only
  have : handleErr (some o) x (runD c n stk chk d st1).st = ((runD c n stk chk d st1).st, .thrown) := by
    unfold handleErr
    simp [hran, hku]
  rw [this]

/-- When no boundary among the owner and its ancestors handles the exception, the read throws it
  (req derived.error.boundary). -/
theorem error_no_boundary (c : Cfg V X) (n : Nat) {d o : Nat} {x : X} {st st1 : St V X}
    (hs : d ∉ stk) (hk : d ∉ chk) (hd : d < st.nd) (hn : Needs c n stk chk d st st1)
    (hx : (runD c n stk chk d st1).res = .error x)
    (ho : (st1.ders d).owner = some o)
    (hlive : ((runD c n stk chk d st1).st.effs o).dead = false) (hb : ∀ b, ¬ HandledBy (runD c n stk chk d st1).st.effs o b) :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .error x ∧
    ((getM c (updD c (n + 1) stk chk) (.der d) st).1.ders d).val = some (.error x) ∧
    (getM c (updD c (n + 1) stk chk) (.der d) st).1.effs = (runD c n stk chk d st1).st.effs := by
  refine finishD_throw c n hs hk hd hn (o := some x) ?_ (.inr rfl)
  unfold finishD; rw [hx, ho]; dsimp only
  have hc : climb (runD c n stk chk d st1).st.effs o = none := by
    cases h : climb (runD c n stk chk d st1).st.effs o with
    | none => rfl
    | some b => exact absurd ((climb_iff _ o b).1 h) (hb b)
  have : handleErr (some o) x (runD c n stk chk d st1).st = ((runD c n stk chk d st1).st, .thrown) := by
    unfold handleErr
    simp only [hlive, hc]; split <;> rfl
  rw [this]

/-- **A derived whose owner is destroyed** (step 1 of sec-invokeerrorboundary; the first read after the
  destruction, req derived.inert.unevaluated): the exception is dropped, no boundary gets it, and the
  value is `undefined`. -/
theorem error_dead_owner (c : Cfg V X) (n : Nat) {d o : Nat} {x : X} {st st1 : St V X}
    (hs : d ∉ stk) (hk : d ∉ chk) (hd : d < st.nd) (hn : Needs c n stk chk d st st1)
    (hx : (runD c n stk chk d st1).res = .error x)
    (ho : (st1.ders d).owner = some o)
    (hran : ((runD c n stk chk d st1).st.effs o).ran = true)
    (hdead : ((runD c n stk chk d st1).st.effs o).dead = true) (hu : ∀ w, c.eqv c.undef w = true → c.undef = w) :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .ok c.undef ∧
    (getM c (updD c (n + 1) stk chk) (.der d) st).1.effs = (runD c n stk chk d st1).st.effs := by
  have hh : handleErr (some o) x (runD c n stk chk d st1).st = ((runD c n stk chk d st1).st, .undef) := by
    unfold handleErr; simp [hran, hdead]
  have hf : finishD c d (st1.ders d).owner (runD c n stk chk d st1) =
      (commit c d (runD c n stk chk d st1).acc (.ok c.undef) (runD c n stk chk d st1).st, none) := by
    unfold finishD; rw [hx, ho]; dsimp only; rw [hh]
  have hv := commit_val (c := c) d (runD c n stk chk d st1).acc (.ok c.undef) (runD c n stk chk d st1).st
    (fun v w hv _ he => by cases hv; exact hu w he)
  rw [getM_none (c := c) hd ((read_eval c n hs hk hn).trans (by rw [hf]))]
  refine ⟨?_, (commit_rest c d _ _ _).2.2.2.1⟩
  show ((commit c d (runD c n stk chk d st1).acc (.ok c.undef) (runD c n stk chk d st1).st).ders d).cur c = _
  unfold DR.cur; rw [hv]; rfl

/-! ### Self reference -/

/-- **UpdateDerived of a derived that is being evaluated or checked throws** (req derived.self-reference),
  if the derived has no value yet or a dependency has changed (`Open`, which holds during every
  evaluation, `runD_ok`): the exception is the one of step 3 of sec-executederived, or one thrown by
  bringing its dependencies up to date again; in the first evaluation it is always the former. The only
  exception to this is `derived_inert`, when the run destroyed the owner. -/
theorem on_stack_throws (c : Cfg V X) (n : Nat) {stk chk : List Nat} {d : Nat} {st : St V X} (hi : Inv st)
    (ho : Opens stk chk st) (hs : d ∈ stk) :
    (updD c n stk chk d st).2 ≠ none ∨ LastWarn stk d st (updD c n stk chk d st).1 := by
  have q := upd_ok c n stk chk d st hi ho (ho.1 d hs).1
  cases h : (updD c n stk chk d st).2 with
  | none => exact .inr (q.self hs h)
  | some x => exact .inl (by simp)

/-- **The read that closes the cycle** (req derived.self-reference): during the first evaluation of `d`,
  a read of `d`, made by its function or by a derived that the function reads, throws
  `derived_references_self` in development mode, and the implementation-defined exception otherwise. -/
theorem read_on_stack (c : Cfg V X) (n : Nat) {stk chk : List Nat} {d : Nat} {st : St V X}
    (hs : d ∈ stk) (hd : d < st.nd) (hv : (st.ders d).val = none) :
    getM c (updD c (n + 1) stk chk) (.der d) st =
      (st.emit (.upd d (some (if c.dev then c.referencesSelf else c.hostError))),
        .error (if c.dev then c.referencesSelf else c.hostError), none) := by
  refine getM_some hd ?_
  show updStep c (updD c n) stk chk d st = _
  unfold updStep
  split
  · rfl
  · unfold isDirty
    rw [ite_eq_left (by simp [hv])]
    show exec c (updD c n) stk chk d st = _
    unfold exec
    simp [hv, hs, Cfg.selfErr]

/-! ### Deriveds created by a reaction -/

/-- Signals recorded so far stay recorded. -/
theorem acc_mem_read {acc : Acc} {s t : Sig} {v : Option Nat} (h : t ∈ acc.map (·.1)) :
    t ∈ (stamp (note acc s) s v).map (·.1) := by
  have h1 : (stamp (note acc s) s v).map (·.1) = (note acc s).map (·.1) := by
    unfold stamp; rw [List.map_map]; apply List.map_congr_left; intro p _; simp only [Function.comp]; split <;> rfl
  rw [h1]; unfold note; split
  · exact h
  · simp only [List.map_append]; exact List.mem_append_left _ h

theorem mem_read_self (acc : Acc) (s : Sig) (v : Option Nat) : s ∈ (stamp (note acc s) s v).map (·.1) := by
  have h1 : (stamp (note acc s) s v).map (·.1) = (note acc s).map (·.1) := by
    unfold stamp; rw [List.map_map]; apply List.map_congr_left; intro p _; simp only [Function.comp]; split <;> rfl
  rw [h1]; unfold note; split
  · next h =>
    obtain ⟨p, hp, he⟩ := List.any_eq_true.1 h
    exact List.mem_map.2 ⟨p, hp, of_decide_eq_true he⟩
  · simp

theorem read_mem {acc : Acc} {s t : Sig} {v : Option Nat} (h : t ∈ (stamp (note acc s) s v).map (·.1)) :
    t ∈ acc.map (·.1) ∨ t = s := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  rcases mem_stamp hp with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact .inl (List.mem_map.2 ⟨p, h1, rfl⟩)
  · exact .inr h1

theorem acc_grows (c : Cfg V X) (rd : Reader V X) (trk : Bool) (ae : Option Nat) (t : Sig) :
    ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X), t ∈ acc.map (·.1) →
    t ∈ (runP c rd trk ae p acc own st).acc.map (·.1) := by
  intro p
  induction p with
  | ret v => intro _ _ _ h; exact h
  | throw x => intro _ _ _ h; exact h
  | read s k ih =>
    intro acc own st h
    refine ih _ _ own _ ?_
    split
    · exact acc_mem_read h
    · exact h
  | readU s k ih => intro acc own st h; exact ih _ acc own _ h
  | create fn k _ ih => intro acc own st h; exact ih _ acc _ _ h
  | say v next ih => intro acc own st h; exact ih acc own _ h

/-- An owned source of the run that was not recorded is never recorded (step 1.b of sec-get). -/
theorem own_not_recorded (c : Cfg V X) (rd : Reader V X) (trk : Bool) (ae : Option Nat) (d : Nat) :
    ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X), d ∈ own → .der d ∉ acc.map (·.1) →
    .der d ∉ (runP c rd trk ae p acc own st).acc.map (·.1) := by
  intro p
  induction p with
  | ret v => intro _ _ _ _ h; exact h
  | throw x => intro _ _ _ _ h; exact h
  | read s k ih =>
    intro acc own st ho h
    refine ih _ _ own _ ho ?_
    split
    · next ht =>
      intro hm
      rcases read_mem hm with hm | rfl
      · exact h hm
      · simp [tracks, ho] at ht
    · exact h
  | readU s k ih => intro acc own st ho h; exact ih _ acc own _ ho h
  | create fn k _ ih =>
    intro acc own st ho h
    refine ih _ acc _ _ ?_ h
    split
    · exact ho
    · exact List.mem_append_left _ ho
  | say v next ih => intro acc own st ho h; exact ih acc own _ ho h

/-- **Without `experimental.async`** (req derived.deps.created-in-reaction): a derived that a reaction
  creates while it runs is not among the signals that the run records, whatever the run does with it
  afterwards (`k`), reads included. -/
theorem created_not_dep (c : Cfg V X) (hc : c.async = false) (rd : Reader V X) (ae : Option Nat)
    (fn : Prog V X) (k : Nat → Prog V X) (acc : Acc) (own : List Nat) {st : St V X} (ha : AccOk st acc) :
    .der st.nd ∉ (runP c rd true ae (.create fn k) acc own st).acc.map (·.1) := by
  refine own_not_recorded c rd true ae st.nd (k st.nd) acc _ _ (by simp [hc]) ?_
  intro hm
  obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
  have := (ha p hp).1
  rw [he] at this; simp [St.has] at this

/-- **With `experimental.async`** (req derived.deps.created-in-reaction): no derived is an owned source,
  so a read outside `untrack` of any signal, a derived created by the same run included, is recorded,
  unless the current effect is destroyed (step 1.a of sec-get). -/
theorem created_dep_async (c : Cfg V X) (hc : c.async = true) (rd : Reader V X) (ae : Option Nat) (s : Sig)
    (k : Except X V → Prog V X) (acc : Acc) {st : St V X} (hs : st.has s = true) (hd : st.isDead ae = false) :
    s ∈ (runP c rd true ae (.read s k) acc [] st).acc.map (·.1) ∧
    ∀ fn k', runP c rd true ae (.create fn k') acc [] st = runP c rd true ae (k' st.nd) acc [] (createD fn ae st) := by
  constructor
  · show s ∈ (runP c rd true ae (k (rd s st).2.1) (if tracks true ae [] s st then
      stamp (note acc s) s (rd s st).2.2 else acc) [] _).acc.map (·.1)
    refine acc_grows c rd true ae s _ _ [] _ ?_
    have : tracks true ae [] s st = true := by simp only [tracks, hs, hd]; cases s <;> simp
    rw [ite_eq_left this]
    exact mem_read_self _ _ _
  · intro fn k'; rw [runP]; simp [hc]

/-- The dependencies of a reaction after a run are the signals that the run recorded: for a derived
  (after an evaluation) and for an effect (req derived.deps.created-in-reaction,
  sec-commitdependencies). -/
theorem reaction_deps (c : Cfg V X) (n : Nat) {st st1 : St V X} (h : Good st) :
    (∀ d, d < st.nd → Needs c n [] [] d st st1 →
      ((updD c (n + 1) [] [] d st).1.ders d).deps.map (·.sig) = (runD c n [] [] d st1).acc.map (·.1)) ∧
    ∀ e, ((runE c n e st).1.effs e).deps.map (·.sig) =
      (runP c (get c n) true (some e) (st.effs e).fn [] [] ({ tdAgain c n e st with running := true }.emit (.run e))).acc.map (·.1) := by
  constructor
  · intro d hd hn
    rw [read_eval c n (by simp) (by simp) hn]
    exact (finishD_deps c d _ _ (runD_ok c n h.inv (opens_nil st) hd hn).2.1.fr.inv).2.1
  · intro e
    unfold runE
    dsimp only
    split
    · simp [resolve, dropMuted]
    · split <;> simp [resolve, dropMuted]

/-- An effect that has run and has no dependencies does not run in a flush; one of whose sources has
  another version runs, unless bringing a dependency up to date throws or destroys it
  (req derived.deps.created-in-reaction). -/
theorem visit_runs (c : Cfg V X) (n : Nat) (e : Nat) {st : St V X} (hk : (st.effs e).kind = .user)
    (hd : (st.effs e).dead = false) (hi : (st.effs e).inert = false) (hr : (st.effs e).ran = true) :
    ((st.effs e).deps = [] → visit c n e st = (st, none)) ∧
    ∀ st', Changed (updD c n [] []) (st.effs e).deps st st' → (st'.effs e).dead = false →
      visit c n e st = runE c n e st' := by
  have h0 : visit c n e st = match checkDeps (updD c n [] []) (st.effs e).deps st with
    | (st', .clean) => (st', none)
    | (st', .abrupt x) => (st', some x)
    | (st', .dirty) => if (st'.effs e).dead then (st', none) else runE c n e st' := by
    unfold visit
    simp only [hk, hd, hi, hr]
    rfl
  constructor
  · intro h; rw [h0, h]; rfl
  · intro st' h hd'; rw [h0, check_changed h]; simp [hd']

/-! ### Deriveds of modules -/

/-- **A derived is lazy, and its owner is the current effect** (req derived.module): the declaration does
  not call the function; it creates a derived without a value whose owner is the effect that is current
  when the declaration is evaluated, null at the top level of a module (`ae = none`). -/
theorem create_lazy (c : Cfg V X) (rd : Reader V X) (trk : Bool) (ae : Option Nat) (fn : Prog V X)
    (k : Nat → Prog V X) (acc : Acc) (own : List Nat) (st : St V X) :
    (∃ own', runP c rd trk ae (.create fn k) acc own st = runP c rd trk ae (k st.nd) acc own' (createD fn ae st)) ∧
    (createD fn ae st).ders st.nd = ⟨fn, ae, none, 0, []⟩ ∧
    (createD fn ae st).log = st.log ++ [.create st.nd ae] :=
  ⟨⟨_, rfl⟩, by simp [createD, fset], rfl⟩

/-- **A write evaluates nothing** (req derived.module): it only stores the value and a new version. -/
theorem write_lazy (c : Cfg V X) (i : Nat) (v : V) (st : St V X) :
    (write c i v st).log = st.log ∧ (write c i v st).ders = st.ders := by
  unfold write; split <;> exact ⟨rfl, rfl⟩

/-- **A read evaluates a derived that needs it** (req derived.module), with the values of the sources at
  the time of the read, and returns the result: at the first read, and after a dependency changed if the
  derived has no owner or its owner is live. (`heq`: the equality of deriveds, IsStrictlyEqual,
  identifies the result with the previous value only if they are the same; otherwise the read returns
  the previous value, req derived.equality.) -/
theorem recompute (c : Cfg V X) (n : Nat) {d : Nat} {v : V} {st st1 : St V X} (hi : Inv st)
    (ho : Opens stk chk st) (hs : d ∉ stk) (hk : d ∉ chk) (hd : d < st.nd) (hn : Needs c n stk chk d st st1)
    (hv : (runD c n stk chk d st1).res = .ok v)
    (heq : ∀ w, c.eqv v w = true → v = w) :
    (getM c (updD c (n + 1) stk chk) (.der d) st).2.1 = .ok v ∧
    (runD c n stk chk d st1).st.sval = st.sval ∧
    ∃ L L', (getM c (updD c (n + 1) stk chk) (.der d) st).1.log = st.log ++ L ++ .eval d :: L' := by
  obtain ⟨hf, q, -⟩ := runD_ok c n hi ho hd hn
  have hfin : finishD c d (st1.ders d).owner (runD c n stk chk d st1) =
      (commit c d (runD c n stk chk d st1).acc (.ok v) (runD c n stk chk d st1).st, none) := by unfold finishD; rw [hv]
  have hu := read_eval c n hs hk hn
  rw [hfin] at hu
  have hc := commit_val (c := c) d (runD c n stk chk d st1).acc (.ok v) (runD c n stk chk d st1).st
    (fun v' w h1 _ h2 => by cases h1; exact heq w h2)
  obtain ⟨L, l1, -⟩ := hf.log
  obtain ⟨L', l2, -⟩ := q.fr.log
  rw [getM_none hd hu]
  refine ⟨?_, q.fr.sval.trans hf.sval, L, L' ++ [.done d, .upd d none], ?_⟩
  · show ((commit c d (runD c n stk chk d st1).acc (.ok v) (runD c n stk chk d st1).st).ders d).cur c = _
    unfold DR.cur; rw [hc]; rfl
  · show ((commit c d _ _ _).log ++ [_]) ++ [_] = _
    rw [(commit_rest c d _ _ _).2.2.2.2.1, l2]; simp [St.emit, l1]

/-- **A derived that has not been evaluated, or one of whose dependencies has a newer version, needs an
  evaluation** (req derived.module), unless its owner is destroyed or inert (then `inert_dep_changed`
  applies), possibly by the boundary of a dependency that throws during the check, or bringing an earlier
  dependency up to date throws. -/
theorem open_needs (c : Cfg V X) (n : Nat) {d : Nat} {st : St V X} (hi : Inv st) (ho : Opens stk chk st)
    (hd : d < st.nd) (h : Open st d) :
    (∃ st1, Needs c n stk chk d st st1) ∨
      (∃ st1, Changed (updD c n stk (d :: chk)) (st.ders d).deps st st1 ∧ Frozen st1 d) ∨
      ∃ st1 x, checkDeps (updD c n stk (d :: chk)) (st.ders d).deps st = (st1, .abrupt x) := by
  cases hv : (st.ders d).val with
  | none => exact .inl ⟨st, .inl ⟨hv, rfl⟩⟩
  | some v =>
    have q := check_ok (upd_ok c n stk (d :: chk)) (st.ders d).deps st hi (ho.check hd)
      (fun p hp => (hi.dep d p hp).1)
    rcases check_cases (updD c n stk (d :: chk)) (st.ders d).deps st with ⟨st', h'⟩ | ⟨st', h'⟩ | ⟨st', x, h'⟩
    · rcases h with h | h
      · rw [hv] at h; cases h
      · exact absurd (by rw [check_passes h']) (q.stale h)
    · have hf := q.fr
      rw [check_changed h'] at hf
      cases hz : st'.stopped (st'.ders d).owner with
      | false => exact .inl ⟨st', .inr ⟨by rw [hv]; rfl, h', hz⟩⟩
      | true => exact .inr (.inl ⟨st', h', hz, hf.val d (by rw [hv]; rfl)⟩)
    · exact .inr (.inr ⟨st', x, h'⟩)

/-- For a derived without owner, the case of an inert owner does not exist (req derived.module). -/
theorem unowned_needs (c : Cfg V X) (n : Nat) {d : Nat} {st : St V X} (hi : Inv st) (ho : Opens stk chk st)
    (hd : d < st.nd) (hn : (st.ders d).owner = none) (h : Open st d) :
    (∃ st1, Needs c n stk chk d st st1) ∨
      ∃ st1 x, checkDeps (updD c n stk (d :: chk)) (st.ders d).deps st = (st1, .abrupt x) := by
  rcases open_needs c n hi ho hd h with h | ⟨st1, h, hf⟩ | h
  · exact .inl h
  · have q := (check_ok (upd_ok c n stk (d :: chk)) (st.ders d).deps st hi (ho.check hd)
      (fun p hp => (hi.dep d p hp).1)).fr
    rw [check_changed h] at q
    have := hf.1
    rw [(q.stat d hd).2, hn] at this; cases this
  · exact .inr h

/-- **Memoization** (req derived.module). After a read of `d` whose events are clean (no update threw and
  nothing was inert), nothing that `d` depends on has changed (`Cur`). In such a state, no code, whatever
  it reads, evaluates `d` or changes its value, until a source is written. -/
theorem memo (c : Cfg V X) (n : Nat) {d : Nat} {st : St V X} (h : Good st) (hd : d < st.nd) :
    (Cl st (get c n (.der d) st).1 → Cur (get c n (.der d) st).1 (.der d)) ∧
    (Cur st (.der d) → ∀ (m : Nat) (trk : Bool) (ae : Option Nat) (p : Prog V X),
      let r := runP c (get c m) trk ae p [] [] st
      Cur r.st (.der d) ∧ r.st.ders d = st.ders d ∧
      ∃ L, r.st.log = st.log ++ L ∧ Ev.eval d ∉ L ∧ Ev.warn d ∉ L) := by
  constructor
  · intro hc
    exact ((readerOk c (updsOk_nil c n) (.der d) st h.inv (opens_nil st)).clean hc (by simp [St.has, hd])).2
  · intro hc m trk ae p r
    have hf := (run_top c m trk ae p h).fr
    obtain ⟨L, e, -, f, w⟩ := hf.log
    exact ⟨hf.curKeep hc, hf.cur d hc, L, e, f d (.inr hc), fun hm => (w d hm).2.2.1 hc⟩

/-- A derived without owner never emits `derived_inert` (req derived.module, step 2 of
  sec-executederived), whatever the code does. -/
theorem unowned_never_warns (c : Cfg V X) (n : Nat) {d : Nat} {st : St V X} (h : Good st) (hd : d < st.nd)
    (ho : (st.ders d).owner = none) (trk : Bool) (ae : Option Nat) (p : Prog V X) :
    ∃ L, (runP c (get c n) trk ae p [] [] st).st.log = st.log ++ L ∧ Ev.warn d ∉ L := by
  have hf := (run_top c n trk ae p h).fr
  obtain ⟨L, e, -, -, w⟩ := hf.log
  refine ⟨L, e, fun hm => ?_⟩
  have := (w d hm).2.1
  rw [(hf.stat d hd).2, ho] at this; cases this

end SvelteReactivity.Pkg05DerivedEffects03
