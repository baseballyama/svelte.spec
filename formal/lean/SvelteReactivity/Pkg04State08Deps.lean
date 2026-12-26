/-
  Annex D.1, package 04-state-08: what makes a reaction depend on a property of a state proxy or on its keys, and what runs it again.

  * `Reader`: an effect has in [[Deps]] the source of a property, or [[Version]], of the proxy that the memory holds.
  * `get_depends` (req state.proxy.get-tracking, get-missing), `has_depends` (req state.proxy.has), `keys_depends` (req state.proxy.ownkeys): a run that reads a property, tests it with
    `in`, or enumerates the keys leaves the effect such a reader, and of nothing else when it reads nothing else.
  * `set_reruns` (req state.proxy.set-notify, get-missing), `define_reruns` (req state.proxy.define-value), `delete_reruns` (req state.proxy.delete): the operations schedule the
    readers whose property changes, and those of the keys when a property is added or deleted.
  * `other_quiet` (req state.proxy.get-tracking): the assignment of another property does not.

  Clause references: sec-get, sec-set, sec-markreactions, sec-updatereaction, sec-stateproxyget, sec-stateproxyset, sec-stateproxyhas,
  sec-stateproxydefineownproperty, sec-stateproxydelete, sec-stateproxyownkeys.
-/
import SvelteReactivity.Pkg04State08Reqs

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (bind_ok bind_err Ev Stays StaysAt Gets mono_gets mono_changes changes_or_same)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool} {g : Graph (SV P)}

/-! ### Dependencies -/

/-- What a reaction reads of a state proxy: the source of a property (`some k`), or [[Version]] (`none`). -/
def srcAt (r : PR P) : Option PKey → Option Nat
  | some k => srcOf r.sources k
  | none => some r.version

/-- In the state `st`, the effect `e` depends on the source `s`, which is that of the property `q` of the proxy `i`, or its [[Version]]. -/
def Reader (st : St (SV P)) (e i : Nat) (q : Option PKey) (s : Nat) : Prop :=
  Sig.src s ∈ sigs (st.effDeps e) ∧ ∃ h r, st.src.val cell = .mem h ∧ prxAt h i = some r ∧ srcAt r q = some s

theorem srcAt_stays {h h' : H P} (hs : Stays h h') {i : Nat} {r : PR P} (hr : prxAt h i = some r) {q : Option PKey} {s : Nat} (hq : srcAt r q = some s) :
    ∃ r', prxAt h' i = some r' ∧ srcAt r' q = some s := by
  obtain ⟨r', h1, h2, _, h3⟩ := hs.prx i r hr
  refine ⟨r', h1, ?_⟩
  cases q with
  | some k => exact h3 k s hq
  | none => simp only [srcAt] at hq ⊢; rw [h2]; exact hq

/-- The memory after a run of an effect: that at the end of its function. -/
theorem runEff_mem (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {e : Nat} {kd : RK} {body : M P Unit} (hge : g.eff e = react kd body)
    {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) :
    (runEff g e st).src.val cell = .mem (endRun ((body (startRun kd h)).exec g.srcEquals st.src.val).1.mem) := by
  rw [runEff_src, hge]
  simp only [react, execEff, getU]
  have : (runStart e st).src.val cell = .mem h := hm
  rw [this]
  dsimp only
  obtain ⟨acc', ws', st', h1, _, h3, _⟩ := execEff_toEff g e finish (body (startRun kd h)) [] [] { runStart e st with ds := (runStart e st).ds }
  rw [h1]
  have hs : st'.src.val = ((body (startRun kd h)).exec g.srcEquals st.src.val).2.2 := h3
  show (execEff g e (finish ((body (startRun kd h)).exec g.srcEquals st.src.val).1) acc' ws' st').1.src.val cell = _
  generalize (body (startRun kd h)).exec g.srcEquals st.src.val = r at hs ⊢
  obtain ⟨res, acts, σ1⟩ := r
  cases res <;>
  · simp only [finish, execEff, Res.mem]
    rw [setBy_src, set_src_val_eq, hs]
    split
    · rename_i hq; exact hc _ _ hq
    · simp

/-- A run whose function first performs `m`, which reads the source `s` with a Get, makes the effect a reader of it. -/
theorem run_reader (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {e : Nat} {kd : RK} {α : Type} {m : M P α} {f : α → M P Unit}
    (hge : g.eff e = react kd (M.bind m f)) (hf : ∀ a, Ev StaysAt (f a)) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h)
    {i : Nat} {q : Option PKey} {s : Nat} {res : Res P α} {A : List (Prg.Act (SV P))} (hr : (m (startRun kd h)).exec g.srcEquals st.src.val = (res, A, st.src.val))
    (hs : Prg.Act.tracked A = [s]) {r : PR P} (hr1 : prxAt res.mem i = some r) (hq : srcAt r q = some s) :
    Reader (runEff g e st) e i q s ∧ ((∀ a h' σ, Prg.Act.tracked ((f a h').exec g.srcEquals σ).2.1 = []) → sigs ((runEff g e st).effDeps e) = [Sig.src s]) := by
  have hd := react_run_deps g hv e kd _ hge st h hm
  have hmem := runEff_mem hc hge hm
  cases res with
  | ok a h1 =>
    rw [bind_ok hr] at hd hmem
    simp only [tracked_append, hs] at hd
    have hst : Stays h1 (((f a h1).exec g.srcEquals st.src.val).1.mem) := Prg.All.exec g.srcEquals st.src.val _ (hf a h1)
    obtain ⟨r', c1, c2⟩ := srcAt_stays hst hr1 hq
    refine ⟨⟨by rw [hd]; exact Pkg04State06.mem_map_sigs (List.mem_append_left _ List.mem_cons_self), _, r', hmem, c1, c2⟩, fun hn => ?_⟩
    rw [hd, hn]; rfl
  | err x h1 =>
    rw [bind_err_run hr] at hd hmem
    simp only [hs] at hd
    exact ⟨⟨by rw [hd]; exact Pkg04State06.mem_map_sigs List.mem_cons_self, _, r, hmem, hr1, hq⟩, fun _ => by rw [hd]; rfl⟩

/-- A run that starts did not create a proxy that exists, and reads its sources with Get (step 1 of sec-get, sec-reactivity-owned-sources). -/
theorem watch_start {h : H P} {r : PR P} (hb : r.born ≤ h.run) (kd : RK) : Watch (startRun kd h) r where
  untrack := rfl
  born := by
    have : r.born ≠ h.run + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hb)
    simp [ownAs, startRun, this]
  srcs := fun _ _ h => absurd h List.not_mem_nil
  ver := List.not_mem_nil

theorem Ok.start {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) (kd : RK) : Ok E (startRun kd h) σ := ⟨⟨hk.wf.pos, hk.wf.prx, hk.wf.srcs, hk.wf.nodup⟩, hk.fresh.startRun kd⟩
theorem Ok.finish {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) : Ok E (endRun h) σ := ⟨⟨hk.wf.pos, hk.wf.prx, hk.wf.srcs, hk.wf.nodup⟩, hk.fresh.endRun⟩

section reads
variable {e i : Nat} {kd : RK} {o : XJ P} {st : St (SV P)} {h : H P} {r : PR P} {k : PKey}

/-- **Reading an own writable data property makes the reaction depend on that property only** (req state.proxy.get-tracking), and so does **reading a property that the proxy does not have** (req
  state.proxy.get-missing); also a property that was assigned, defined or deleted through the proxy. The function of the effect `e` reads `o[k]` and then does anything (`f`); the
  proxy existed before the run (`hb`). After the run [[Deps]] has the source of the property, and it is the whole of [[Deps]] when `f` reads nothing. -/
theorem get_depends (hT : TLaws E.T) (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {f : XJ P → M P Unit} (hf : ∀ a, Ev StaysAt (f a))
    (hge : g.eff e = react kd (M.bind (vGet E o k) f)) (hm : st.src.val cell = .mem h) (hk : Ok E h st.src.val) (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (hb : r.born ≤ h.run)
    (hq : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true) :
    ∃ s, Reader (runEff g e st) e i (some k) s ∧ ((∀ a h' σ, Prg.Act.tracked ((f a h').exec g.srcEquals σ).2.1 = []) → sigs ((runEff g e st).effDeps e) = [Sig.src s]) := by
  obtain ⟨s, h1, l, a, ⟨A, b1, b2, _⟩, c⟩ := get_reads (eq := g.srcEquals) hT (hk.start kd).fresh (r := r) hr hq
  rw [← vGet_eq ho] at b1
  exact ⟨s, run_reader hv hc hge hf hm b1 (by rw [b2]; exact c (watch_start hb kd)) a.rec_ a.srcOf⟩

/-- **`k in o` in a reaction makes it depend on `k`** (req state.proxy.has), when the property has a source, or the target has it as an own writable data property, or no object has it. A property that the
  target has in another way (as an accessor, as non-writable, or by inheritance) is not tracked by step 4 of sec-stateproxyhas: `has_untracked` says that nothing is read then. -/
theorem has_depends (hT : TLaws E.T) (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {f : Bool → M P Unit} (hf : ∀ a, Ev StaysAt (f a))
    (hge : g.eff e = react kd (M.bind (vHas E o k) f)) (hm : st.src.val cell = .mem h) (hk : Ok E h st.src.val) (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (hb : r.born ≤ h.run)
    (hq : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true) :
    ∃ s, Reader (runEff g e st) e i (some k) s ∧ ((∀ a h' σ, Prg.Act.tracked ((f a h').exec g.srcEquals σ).2.1 = []) → sigs ((runEff g e st).effDeps e) = [Sig.src s]) := by
  obtain ⟨s, h1, l, a, ⟨A, b1, b2, _⟩, c⟩ := has_reads (eq := g.srcEquals) hT (hk.start kd).fresh (r := r) hr (hq.imp id (fun h => ⟨rfl, h⟩))
  rw [← vHas_eq ho] at b1
  exact ⟨s, run_reader hv hc hge hf hm b1 (by rw [b2]; exact c (watch_start hb kd)) a.rec_ a.srcOf⟩

/-- **Enumerating the keys of a state proxy makes the reaction depend on the set of keys** (req state.proxy.ownkeys): on [[Version]]. `Object.keys`, `for...in`, spread and `JSON.stringify` start with
  [[OwnPropertyKeys]] and then read the properties (`f`). -/
theorem keys_depends (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {f : List PKey → M P Unit} (hf : ∀ a, Ev StaysAt (f a))
    (hge : g.eff e = react kd (M.bind (vOwnKeys E o) f)) (hm : st.src.val cell = .mem h) (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (hb : r.born ≤ h.run) :
    Reader (runEff g e st) e i none r.version ∧ ((∀ a h' σ, Prg.Act.tracked ((f a h').exec g.srcEquals σ).2.1 = []) → sigs ((runEff g e st).effDeps e) = [Sig.src r.version]) := by
  obtain ⟨A, a, b, _⟩ := keys_run (E := E) (eq := g.srcEquals) false (h := startRun kd h) (r := r) hr st.src.val
  rw [← pownKeys_eq, ← vOwnKeys_eq ho] at a
  refine run_reader hv hc hge hf hm a (b (watch_start hb kd)) (r := r) ?_ rfl
  split <;> exact hr

/-- `Object.keys(o)` is such an enumeration. -/
theorem keys_first (o : XJ P) : ∃ f : List PKey → M P (List PKey), vKeys E o = M.bind (vOwnKeys E o) f := ⟨_, rfl⟩

end reads

/-! ### Running again -/

/-- The state `st` of a program between two flushes, with the memory `h` (sec-reactivity-agent-state). -/
structure World (E : Env P) (g : Graph (SV P)) (st : St (SV P)) (h : H P) : Prop where
  acyclic : g.Acyclic
  std : g.Std
  eqs : ∀ s v w, g.srcEquals s v w = svEq E.O v w
  reach : SReach g st
  mem : st.src.val cell = .mem h
  ok : Ok E h st.src.val

/-- An effect that exists: it is not destroyed, and no dropped batch holds it. -/
structure Awake (g : Graph (SV P)) (st : St (SV P)) (e : Nat) : Prop where
  lt : e < g.nEff
  live : st.live e = true
  held : e ∉ st.held

theorem reader_sched {st : St (SV P)} {h : H P} (W : World E g st h) {e i s : Nat} {q : Option PKey} (A : Awake g st e) (hr : Reader st e i q s) {m : M P Unit} {b : Bool}
    {h' : H P} {σ' : Nat → SV P} {F : Nat → Prop} (he : Ends g.srcEquals m (endRun h) st.src.val b h' σ' F) (hne : σ' s ≠ st.src.val s) : e ∈ (topRun g (top m) st).sched := by
  have : ∃ d ∈ st.effDeps e, d.sig = .src s := by
    have := hr.1
    simpa [sigs] using this
  exact top_write_schedules W.acyclic W.std W.reach W.mem m s e A.lt A.live A.held this (he.changes hne)

/-- The value `v` that is assigned differs from what the source `s` holds: it is stored as itself and StrictEquals tells it apart; or it is proxyable, so that a new state proxy is stored, and
  the source holds no proxy that does not exist. -/
structure Differs (E : Env P) (h : H P) (σ : Nat → SV P) (s : Nat) (v : XJ P) : Prop where
  ne : ¬ Proxyable E h v → ¬ Holds E.O (cur h σ s) v
  old : ∀ n, cur h σ s = .js (.prx n) → prxAt h n ≠ none

theorem Differs.missing {h : H P} {σ : Nat → SV P} {s : Nat} (hm : cur h σ s = .missing) (v : XJ P) : Differs E h σ s v :=
  ⟨fun _ h1 => h1.not_missing hm, fun n h1 => by rw [hm] at h1; cases h1⟩

theorem Wrote.moved {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat} (w : Wrote E h σ i r k v s pv h' σ') (hs : s < h.nsrc) (hd : Differs E h σ s v) :
    σ' s ≠ σ s := by
  intro he
  have hh := w.holds
  rw [w.slot.cur hs he] at hh
  by_cases hp : Proxyable E h v
  · obtain ⟨n, h1, h2, _⟩ := w.made hp
    subst h1
    exact hd.old n (hh.obj (fun p hp => (by cases hp))) h2
  · rw [w.kept hp] at hh
    exact hd.ne hp hh

/-- The readers that a write of the property `k` with the value `v` runs again: of the property, when the value differs; and of the keys, when the proxy does not have the property. -/
def Hit (E : Env P) (h : H P) (σ : Nat → SV P) (r : PR P) (k : PKey) (v : XJ P) (q : Option PKey) (s : Nat) : Prop :=
  (q = some k ∧ Differs E h σ s v) ∨ (q = none ∧ had E h σ r k = false)

theorem Hit.finish {h : H P} {σ : Nat → SV P} {r : PR P} {k : PKey} {v : XJ P} {q : Option PKey} {s : Nat} (hh : Hit E h σ r k v q s) : Hit E (endRun h) σ r k v q s :=
  hh.imp (fun h => ⟨h.1, h.2.ne, h.2.old⟩) id

theorem Wrote.hit (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h h' : H P} {σ σ' : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {v pv : XJ P} {t : Nat}
    (w : Wrote E h σ i r k v t pv h' σ') {q : Option PKey} {s : Nat} (hq : srcAt r q = some s) (hh : Hit E h σ r k v q s) : σ' s ≠ σ s := by
  rcases hh with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · have hs : srcOf r.sources k = some s := hq
    have : t = s := by
      rcases w.slot.src with h1 | ⟨h1, _⟩
      · rw [hs] at h1; exact (Option.some.inj h1).symm
      · rw [hs] at h1; cases h1
    subst this
    exact w.moved (hk.src hr hs) hd
  · simp only [srcAt, Option.some.injEq] at hq
    subst hq
    exact ver_moved (eq := eq) hEq w.slot (hk.ver hr) (w.ver hd)

section writes
variable {st : St (SV P)} {h : H P} {e i s : Nat} {q : Option PKey} {o : XJ P} {r : PR P} {k : PKey}

theorem Reader.at_ {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) (hr : prxAt h i = some r) (hd : Reader st e i q s) : srcAt r q = some s := by
  obtain ⟨_, h1, r1, a, b, c⟩ := hd
  rw [hm] at a; cases a
  rw [hr] at b; cases b
  exact c

/-- **Assigning a property runs the reactions again that read it, and, if the proxy did not have it, those that enumerated the keys or tested for it with `in`** (req state.proxy.set-notify, req
  state.proxy.get-missing). `Reader` says what the effect depends on, which `get_depends`, `has_depends` and `keys_depends` give; `Hit` that the assignment gives the property another
  value, or adds it: for a property that the proxy does not have both always hold (`hit_missing`). `Settable` excludes only the assignments that have no effect (`set_ignored`); the `length`
  of an array is in `Pkg04State08Length.lean`. -/
theorem set_reruns (W : World E g st h) (A : Awake g st e) (hd : Reader st e i q s) (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (hl : ¬ (r.isArray = true ∧ k = .length))
    (hs : Settable E h r k) (hn : NoSetter E h r k) {v : XJ P} (hh : Hit E h st.src.val r k v q s) : e ∈ (topRun g (top (setValY E o k v)) st).sched := by
  obtain ⟨t, pv, h', σ', a, w⟩ := set_run (eq := g.srcEquals) W.eqs W.ok.finish ho (r := r) hr (mayWrite_of _ _ (.inl rfl)) hl hs hn v
  exact reader_sched W A hd a (w.hit W.eqs W.ok.finish (r := r) hr (hd.at_ W.mem hr) hh.finish)

/-- **`Object.defineProperty` runs the same reactions again as an assignment** (req state.proxy.define-value): with a new key, those that enumerate the keys. Also for a property that the target has as
  an accessor. -/
theorem define_reruns (W : World E g st h) (A : Awake g st e) (hd : Reader st e i q s) (hr : prxAt h i = some r) (hl : ¬ (r.isArray = true ∧ k = .length))
    {d : DIn P} (hf : fixed d = false) {v : XJ P} (hv : d.value = some v) (hh : Hit E h st.src.val r k v q s) : e ∈ (topRun g (top (defineY E i k d)) st).sched := by
  obtain ⟨t, pv, h', σ', a, w⟩ := define_run (eq := g.srcEquals) W.eqs W.ok.finish (r := r) hr (mayWrite_of _ _ (.inl rfl)) hl hf hv
  exact reader_sched W A hd a (w.hit W.eqs W.ok.finish (r := r) hr (hd.at_ W.mem hr) hh.finish)

/-- A property that the proxy does not have: its readers, and those of the keys, run again for every value. -/
theorem hit_missing (W : World E g st h) (hd : Reader st e i q s) (hr : prxAt h i = some r) (hq : q = some k ∨ q = none) (hm : had E h st.src.val r k = false) (v : XJ P) : Hit E h st.src.val r k v q s := by
  rcases hq with rfl | rfl
  · refine .inl ⟨rfl, .missing ?_ v⟩
    have hs : srcOf r.sources k = some s := hd.at_ W.mem hr
    simpa [had, hs] using hm
  · exact .inr ⟨rfl, hm⟩

/-- **Deleting a property runs the reactions again that read it or tested it with `in`, and those that enumerated the keys** (req state.proxy.delete, req state.proxy.has, req state.proxy.ownkeys). The first need that the
  source does not hold `~missing~` already, that is, that the property was not deleted before. -/
theorem delete_reruns (W : World E g st h) (A : Awake g st e) (hd : Reader st e i q s) (ho : proxyOf E o = some i) (hr : prxAt h i = some r)
    (hs : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = true) (hq : (q = some k ∧ cur h st.src.val s ≠ .missing) ∨ q = none) : e ∈ (topRun g (top (delVal E o k)) st).sched := by
  obtain ⟨t, h', σ', a, w⟩ := delete_run (eq := g.srcEquals) W.eqs W.ok.finish ho (r := r) hr (mayWrite_of _ _ (.inl rfl)) hs
  have hq' := hd.at_ W.mem hr
  refine reader_sched W A hd a ?_
  rcases hq with ⟨rfl, hc⟩ | rfl
  · have hs : srcOf r.sources k = some s := hq'
    have : t = s := by
      rcases w.slot.src with h1 | ⟨h1, _⟩
      · rw [hs] at h1; exact (Option.some.inj h1).symm
      · rw [hs] at h1; cases h1
    subst this
    intro he
    have h2 := w.slot.cur (E := E) (W.ok.finish.src (r := r) hr hs) he
    rw [w.gone] at h2
    exact hc h2.symm
  · simp only [srcAt, Option.some.injEq] at hq'
    subst hq'
    exact ver_moved (eq := g.srcEquals) W.eqs w.slot (W.ok.finish.ver (r := r) hr) w.ver

/-- **Assigning another property does not run the reaction again** (req state.proxy.get-tracking). Every dependency of the effect is the source of a property `k'` other than `k` of the proxy, or the
  keys when the proxy has `k` already. For an array, `k'` is not `length` when `k` is a new index, which may change the length; and `k` is not `length`, whose assignment removes indices. The
  assignment stores the value or is ignored; a setter may write anything. -/
theorem other_quiet (W : World E g st h) (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (hl : ¬ (r.isArray = true ∧ k = .length)) (hn : NoSetter E h r k) (v : XJ P)
    (hd : ∀ d ∈ st.effDeps e, ∃ q s, d.sig = .src s ∧ srcAt r q = some s ∧
      ((∃ k', q = some k' ∧ k' ≠ k ∧ ¬ (r.isArray = true ∧ k' = .length ∧ ∃ n, k = .idx n)) ∨ (q = none ∧ had E h st.src.val r k = true)))
    (hs : e ∈ (topRun g (top (setValY E o k v)) st).sched) : e ∈ st.sched := by
  have hk := W.ok.finish
  have hr' : prxAt (endRun h) i = some r := hr
  have hw : MayWrite r.version (endRun h) := mayWrite_of _ _ (.inl rfl)
  refine Rows46Fin.top_quiet st h W.mem _ e (fun d hdm => ?_) hs
  obtain ⟨q, s, h1, h2, h3⟩ := hd d hdm
  have hpos : s < h.nsrc ∧ s ≠ cell := by
    have : s ∈ allSrcs h.prx := by
      cases q with
      | some k' => exact (allSrcs_mem hr).2 _ (srcOf_mem _ _ _ h2)
      | none => simp only [srcAt, Option.some.injEq] at h2; subst h2; exact (allSrcs_mem hr).1
    have := W.ok.wf.srcs _ this
    exact ⟨this.2, Nat.ne_of_gt this.1⟩
  refine ⟨s, h1, hpos.2, ?_⟩
  by_cases hset : Settable E h r k
  · obtain ⟨t, pv, h', σ', a, w⟩ := set_run (eq := g.srcEquals) W.eqs hk ho hr' hw hl hset hn v
    refine a.quiet ?_
    rcases h3 with ⟨k', rfl, hne, ha⟩ | ⟨rfl, hh⟩
    · have hs' : srcOf r.sources k' = some s := h2
      rintro (h4 | ⟨_, h4 | ⟨h5, ⟨n, h6⟩, h7⟩⟩)
      · cases hc : srcOf r.sources k with
        | some x => rw [hc] at h4; subst h4; exact hne (hk.inj hr' hs' hc)
        | none => rw [hc] at h4; exact absurd hpos.1 (by rw [h4]; exact Nat.lt_irrefl _)
      · exact hk.ver_ne hr' hs' h4.symm
      · exact ha ⟨h5, hk.inj hr' hs' h7, n, h6⟩
    · simp only [srcAt, Option.some.injEq] at h2
      subst h2
      rintro (h4 | ⟨h4, _⟩)
      · cases hc : srcOf r.sources k with
        | some x => rw [hc] at h4; exact hk.ver_ne hr' hc h4
        | none => rw [hc] at h4; exact absurd hpos.1 (by rw [h4]; exact Nat.lt_irrefl _)
      · have h4 : had E h st.src.val r k = false := h4
        rw [hh] at h4; cases h4
  · have hc : srcOf r.sources k = none := by
      cases hc : srcOf r.sources k with
      | none => rfl
      | some x => exact absurd (.inl (by rw [hc]; rfl)) hset
    have ht : tracked E h.objs r.target k = false := by
      cases ht : tracked E h.objs r.target k with
      | false => rfl
      | true => exact absurd (.inr (.inl ht)) hset
    have hx : hasOwn E h r k = true := by
      cases hx : hasOwn E h r k with
      | true => rfl
      | false =>
        unfold hasOwn at hx
        simp only [Bool.or_eq_false_iff] at hx
        exact absurd (.inr (.inr ⟨by simpa using hx.1, hx.2⟩)) hset
    rw [set_ignored (h := endRun h) ho hr' hw hl hc hx ht hn v]
    split <;> exact fun h => h

end writes

end SvelteReactivity.Pkg04State08
