/-
  Annex D.6 (SvelteRender), bindings and events, integrated: two-way bindings on the reactivity
  machine of Annex D.1 and in `render` (chapter 11, sec-bind-runtime, sec-bindvalue,
  sec-bindchecked).

  The models of `SvelteRender/BindEventsBindings.lean` take one step for an assignment followed by
  the binding effect. Here the timing is that of the reactivity machine (`SvelteReactivity`): the
  bound state is a source `src` of a graph, the binding effect is a `render` effect `eff` of the
  graph whose function reads the bound value with Get (BindingAccessors [[Get]], step 5 of
  sec-bindvalue), and

  * an assignment by the program is Set on the machine (sec-set);
  * an input of the user changes the element and the binding's event listener assigns the value
    it reads with Set (bind.runtime.update, bind.value.input-event);
  * the binding effect runs in a flush of the machine (sec-flush), and its write of the element is
    `TwoWay.effect` of the value its run read, applied when the run recorded a new dependency.

  Every state of this composed system is a reachable state of the machine (`mreach_reachable`), so
  every theorem of Annex D.1 holds for it. Theorems:

  * `bind_input_schedules` (bind.runtime.update): an input whose value changes the bound value
    marks the binding effect and schedules it (Theorem E' of the machine), when the binding effect
    exists, is not inert, was not dropped by an earlier flush, and its last run read the source;
  * `bind_input_equal` (sec-set step 2, reactivity.inv.equality-cutoff): an input whose value
    the [[Equals]] of the source finds equal to the bound value changes no state of the machine, so
    no effect runs and the element keeps what the user entered (a one-step lemma, `set_equal` of
    the machine);
  * `bind_after_flush` (bind.runtime.update): after a completed flush, the binding effect is clean
    and its last run read the current bound value (Theorem C of the machine, `no_lost_updates`);
  * `bind_flush_shows` (bind.runtime.update, bind.value.initial): when the flush ran the binding
    effect (detected by a new recorded dependency, `elAfter`), the element is a fixed point of the
    binding effect for the current bound value. The binding effect's write of the element is not a
    step of the machine: `elAfter` applies it after the flush when the effect's recorded
    dependency changed. That the element shows the bound value after every completed flush is not
    proved (sec-annex-d-render-bindings-events-int-not-proved);
  * `render_bind_value` and `render_bind_checked` (bind.value.initial, bind.value.property,
    bind.checked.initial): the bound property that `render` (sec-annex-d-render-core) gives an
    element with `bind:value` or `bind:checked` is what the binding effect of `textValue` or
    `checked` writes for the bound value, whatever the element showed before. With
    `dom_after_flush_current` (`SvelteRender/Reactive.lean`), the DOM after a completed flush is the
    render of the current state; so every bound property in it is the binding effect of the current
    bound value.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-int.
-/
import SvelteReactivity
import SvelteRender.BindEventsBindings

namespace SvelteRender.BindEventsInt

open SvelteRender.BindEvents
open SvelteReactivity (Sig Graph St Reachable flush trueVal lookup Outcome Kind Eff)

variable {V : Type} [Inhabited V] [DecidableEq V] {E : Type}

/-! ## A binding on the reactivity machine -/

/-- A two-way binding on the machine (sec-bind-runtime): the graph of the program, the source of
    the bound state, the binding effect, and the binding (`TwoWay`). -/
structure MBind (V E : Type) where
  g : Graph V
  src : Nat
  eff : Nat
  B : TwoWay V E

/-- The shape of the binding effect (sec-bindvalue step 5, sec-bindchecked): a top-level `render`
    effect whose function reads the bound value with Get and writes no source (its write of the
    element is outside the machine). -/
def MBind.Shape (M : MBind V E) : Prop :=
  M.eff < M.g.nEff ∧ M.g.eff M.eff = .read (.src M.src) (fun _ => .done) ∧ M.g.kind M.eff = .render

/-- The state of the composed system: the machine and the element. -/
structure MSt (V E : Type) where
  st : St V
  el : E

/-- The dependency of the binding effect on the bound state that its last run recorded: version and
    value (sec-commitdependencies). -/
def recDep (M : MBind V E) (st : St V) : Option (Nat × V) :=
  ((st.effDeps M.eff).find? (fun d => d.sig = .src M.src)).map (fun d => (d.ver, d.val))

/-- The element after a flush (sec-bindvalue step 5): when the flush ran the binding effect, which
    recorded a new dependency, it wrote the element for the value read; otherwise the element is
    unchanged. -/
def elAfter (M : MBind V E) (before after : St V) (el : E) : E :=
  match recDep M after with
  | some (_, v) => if recDep M after = recDep M before then el else M.B.effect v el
  | none => el

/-- A step of the composed system: an assignment of a source by the program (sec-set), an input of
    the user (the element changes, then the binding's event listener assigns the value it reads,
    bind.runtime.update), or a flush (sec-flush). -/
inductive MStep (V E : Type) where
  | prog (i : Nat) (v : V)
  | user (e : E)
  | flush (n : Nat)

/-- The flush of the composed system (sec-flush): the machine's flush, then the element as the
    binding effect leaves it. -/
def mFlush (M : MBind V E) (n : Nat) (s : MSt V E) : MSt V E :=
  match flush M.g n s.st with
  | .ok st' => ⟨st', elAfter M s.st st' s.el⟩
  | .depthExceeded st' => ⟨st', elAfter M s.st st' s.el⟩
  | .error st' => ⟨st', elAfter M s.st st' s.el⟩

/-- One step of the composed system. -/
def mStep (M : MBind V E) (s : MSt V E) : MStep V E → MSt V E
  | .prog i v => ⟨SvelteReactivity.set M.g s.st i v, s.el⟩
  | .user e => ⟨SvelteReactivity.set M.g s.st M.src (M.B.read e), e⟩
  | .flush n => mFlush M n s

/-- The reachable states of the composed system: the initial state of the machine (the binding
    effect is created by the mount and scheduled, sec-term-mount) with an element, then any steps. -/
inductive MReach (M : MBind V E) : MSt V E → Prop
  | init (vals : Nat → V) (e0 : E) : MReach M ⟨SvelteReactivity.init M.g vals, e0⟩
  | step {s : MSt V E} (x : MStep V E) : MReach M s → MReach M (mStep M s x)

/-- **The composed system runs on the machine**: the machine part of every reachable state of the
    composed system is a reachable state of the reactivity machine of Annex D.1, so all its theorems
    hold for it. -/
theorem mreach_reachable (M : MBind V E) {s : MSt V E} (h : MReach M s) : Reachable M.g s.st := by
  induction h with
  | init vals e0 => exact .init vals
  | step x _ ih =>
    rename_i s _
    cases x with
    | prog i v => exact .set i v ih
    | user e => exact .set M.src _ ih
    | flush n =>
      simp only [mStep, mFlush]
      cases hf : flush M.g n s.st with
      | ok st' => exact .flushOk n ih hf
      | depthExceeded st' => exact .flushDepth n ih hf
      | error st' => exact .flushError n ih hf

/-- **An input that changes the bound value schedules the binding effect** (bind.runtime.update,
    sec-markreactions): when the binding effect exists, is not inert, was not dropped by an earlier
    flush, and its last run read the source, an input whose value the [[Equals]] of the source does
    not find equal to the bound value leaves the binding effect not clean and scheduled, so the next
    flush runs it. -/
theorem bind_input_schedules (M : MBind V E) (hg : M.g.Acyclic) (hrm : M.g.Std) {s : MSt V E}
    (h : MReach M s) (e : E) (hv : ¬ M.g.srcEquals M.src (M.B.read e) (s.st.src.val M.src) = true)
    (he : M.eff < M.g.nEff) (hl : s.st.live M.eff = true) (hh : M.eff ∉ s.st.held)
    (hd : ∃ d ∈ s.st.effDeps M.eff, d.sig = .src M.src) :
    (mStep M s (.user e)).st.effStatus M.eff ≠ .clean ∧ M.eff ∈ (mStep M s (.user e)).st.sched := by
  obtain ⟨d, hdm, hds⟩ := hd
  exact SvelteReactivity.propagation_effects hg hrm (mreach_reachable M h) M.src (M.B.read e) hv M.eff he hl hh
    ⟨d, hdm, Or.inl hds⟩

/-- **An input equal to the bound value changes nothing on the machine** (sec-set step 2,
    reactivity.inv.equality-cutoff): when the [[Equals]] of the source finds the value that the
    listener reads equal to the bound value, the machine state is unchanged, no effect is
    scheduled, and the element keeps what the user entered. A one-step lemma: `set_equal` of the
    machine applied to the binding. -/
theorem bind_input_equal (M : MBind V E) (s : MSt V E) (e : E)
    (hv : M.g.srcEquals M.src (M.B.read e) (s.st.src.val M.src) = true) :
    (mStep M s (.user e)).st = s.st ∧ (mStep M s (.user e)).el = e := by
  exact ⟨(SvelteReactivity.set_equal s.st M.src (M.B.read e) hv).1, rfl⟩

omit [Inhabited V] [DecidableEq V] in
theorem pre_shape (M : MBind V E) (hs : M.Shape) (o : Sig → V) :
    (M.g.eff M.eff).pre o = [.src M.src] := by
  rw [hs.2.1]; rfl

/-- **After a flush, the binding effect has read the current bound value** (bind.runtime.update,
    sec-reactivity-invariant-no-lost-updates): after a completed flush from a reachable state of the
    composed system, the binding effect, if it exists, is not inert, was not dropped and did not
    throw, is clean, and the value that its last run read is the current bound value. -/
theorem bind_after_flush (M : MBind V E) (hs : M.Shape) (hg : M.g.Acyclic) (hrm : M.g.Std)
    {s : MSt V E} (h : MReach M s) (n : Nat) {st' : St V} (hf : flush M.g n s.st = .ok st')
    (hl : st'.live M.eff = true) (hh : M.eff ∉ st'.held) (hsu : st'.susp M.eff = false)
    (hfl : M.eff ∉ st'.failed) :
    st'.effStatus M.eff = .clean ∧
      lookup (st'.effDeps M.eff) (.src M.src) = some (trueVal M.g st'.src (.src M.src)) := by
  obtain ⟨hc, _, _, hpre, _⟩ := SvelteReactivity.no_lost_updates hg hrm (mreach_reachable M h) n hf
    M.eff hs.1 hl hh (Or.inl hsu) hfl
  refine ⟨hc, (hpre (.src M.src) ?_).1⟩
  rw [pre_shape M hs]; exact List.mem_singleton_self _

omit [Inhabited V] [DecidableEq V] in
theorem lookup_find {l : List (SvelteReactivity.Dep V)} {s : Sig} {v : V} (h : lookup l s = some v) :
    ∃ d, l.find? (fun d => d.sig = s) = some d ∧ d.val = v := by
  induction l with
  | nil => simp [lookup] at h
  | cons d l ih =>
    simp only [lookup] at h
    by_cases hd : d.sig = s
    · simp only [hd, ite_true, Option.some.injEq] at h
      exact ⟨d, by simp [hd], h⟩
    · simp only [hd, ite_false] at h
      obtain ⟨d', h1, h2⟩ := ih h
      exact ⟨d', by simp [hd, h1], h2⟩

/-- **When the flush ran the binding effect, the element shows the current bound value**
    (bind.runtime.update, bind.value.initial): after a completed flush from a reachable state, in
    which the binding effect recorded a new dependency (it ran), the element is a fixed point of the
    binding effect for the current bound value, for every binding whose effect is idempotent
    (`TwoWay.Idem`, which `textValue`, `numberValue`, `checked` and the other bindings satisfy,
    `SvelteRender/BindEventsBindings.lean`). When it did not run, the element is unchanged. -/
theorem bind_flush_shows (M : MBind V E) (hs : M.Shape) (hI : M.B.Idem) (hg : M.g.Acyclic)
    (hrm : M.g.Std) {s : MSt V E} (h : MReach M s) (n : Nat) {st' : St V}
    (hf : flush M.g n s.st = .ok st') (hl : st'.live M.eff = true) (hh : M.eff ∉ st'.held)
    (hsu : st'.susp M.eff = false) (hfl : M.eff ∉ st'.failed) :
    (recDep M st' ≠ recDep M s.st →
      M.B.effect (trueVal M.g st'.src (.src M.src)) (mStep M s (.flush n)).el = (mStep M s (.flush n)).el) ∧
    (recDep M st' = recDep M s.st → (mStep M s (.flush n)).el = s.el) := by
  obtain ⟨_, hlk⟩ := bind_after_flush M hs hg hrm h n hf hl hh hsu hfl
  obtain ⟨d, hd1, hd2⟩ := lookup_find hlk
  have hr : recDep M st' = some (d.ver, d.val) := by simp [recDep, hd1]
  have hel : (mStep M s (.flush n)).el = elAfter M s.st st' s.el := by
    simp [mStep, mFlush, hf]
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · rw [hel]
    unfold elAfter
    rw [hr]
    simp only
    have hne' : ¬ (some (d.ver, d.val) = recDep M s.st) := by rw [← hr]; exact hne
    simp only [hne', ↓reduceIte]
    rw [hd2]
    exact hI _ _
  · rw [hel]
    unfold elAfter
    rw [hr]
    simp only
    have heq' : some (d.ver, d.val) = recDep M s.st := by rw [← hr]; exact heq
    simp only [heq', ↓reduceIte]

/-! ## The bound properties of `render` -/

/-- The facts that relate the operations of `render` (`RCtx`) and of the binding models
    (`BOracle`) on the same values (hypotheses, not axioms): they agree on nullish values and on
    ToBoolean, and the String that the value property holds after it is set to a value is the
    String itself for a String and ToString otherwise. -/
structure RBLaws (C : RCtx V) (O : BOracle V) : Prop where
  nullish : ∀ v, C.nullish v = O.nullish v
  truthy : ∀ v, C.truthy v = O.toBool v
  string : ∀ v s, C.string? v = some s → O.domString v = s
  text : ∀ v, C.string? v = none → O.nullish v = false → C.text v = .ok (O.domString v)

omit [Inhabited V] [DecidableEq V] in
/-- **`render` gives `bind:value` the value that the binding effect writes** (bind.value.initial,
    bind.value.property): the bound property that `render` gives an element with `bind:value` bound
    to `v` (`bindString`, which `attrStringV` uses for the names that start with `bind:`) is
    `(textValue O).effect v e`, whatever the value property `e` was before. -/
theorem render_bind_value (C : RCtx V) (O : BOracle V) (L : BLaws O) (RL : RBLaws C O) (v : V)
    (e : String) : bindString C "bind:value" v = .ok (some ((textValue O).effect v e)) := by
  have hc : ("bind:value" == "bind:checked") = false := by simp
  simp only [bindString, textValue, hc, Bool.false_eq_true, ite_false, RL.nullish]
  by_cases hs : O.strictEq v (O.str e) = true
  · have hn : O.nullish v = false := by
      cases hn : O.nullish v
      · rfl
      · have := L.nullish_not_str v e hn; rw [this] at hs; cases hs
    have hd := L.domString_of_strictEq v e hs
    simp only [hs, ite_true, hn, Bool.false_eq_true, ite_false]
    cases hsv : C.string? v with
    | some s => rw [← RL.string v s hsv, hd]; rfl
    | none => simp only [RL.text v hsv hn, hd]; rfl
  · simp only [hs, Bool.false_eq_true, ite_false]
    cases hn : O.nullish v
    · simp only [Bool.false_eq_true, ite_false]
      cases hsv : C.string? v with
      | some s => rw [← RL.string v s hsv]; rfl
      | none => simp only [RL.text v hsv hn]; rfl
    · rfl

omit [Inhabited V] [DecidableEq V] in
/-- **`render` gives `bind:checked` the value that the binding effect writes**
    (bind.checked.initial): the checked property that `render` gives a checkbox bound to `v` is
    `(checked O).effect v c`, whatever it was before. -/
theorem render_bind_checked (C : RCtx V) (O : BOracle V) (RL : RBLaws C O) (v : V) (c : Bool) :
    bindString C "bind:checked" v = .ok (some (if (checked O).effect v c then "true" else "false")) := by
  simp [bindString, checked, RL.truthy]
  rfl

end SvelteRender.BindEventsInt
