/-
  Annex D.6 (SvelteRender): client rendering on top of the reactivity model of Annex D.1
  (`SvelteReactivity`). The template expressions of a component are evaluated by the render and
  block effects of the reactivity model (sec-effects, sec-reactivity-effect-kinds); the DOM after
  a completed flush is built from the values that these effects computed at their last runs; and
  the main theorem `dom_after_flush` shows, from `SvelteReactivity.no_lost_updates`, that this
  DOM is the denotation `render` of the fragment in the current state.

  * `Rd V α` is a read program: a JavaScript evaluation that reads signals with Get (sec-get) and
    returns a result. `Rd.toEff` is the effect function (`SvelteReactivity.Eff`) that runs it;
    such an effect never writes a source (render and block effects only read state,
    sec-reactivity-effect-kinds).
  * A `Wiring` says which effect evaluates an expression in a scope (`site`) and the read program
    of each effect (`prog`). `Realizes G ev W` states that the effects of the graph `G` are these
    read programs and that each computes the evaluation `ev σ sc e` of its expression for every
    valuation `σ` of the signals: JavaScript is the parameter `ev`, and the realization is a
    property of that parameter (it reads state only through Get), not an axiom.
  * `effCtx C W st` is the `RCtx` whose evaluations are answered by the effects: the value that
    the read program of the effect computed from the values its last run read (the dependencies
    `st.effDeps e` that the run recorded, with the value each read returned). An evaluation
    without a served effect (`served`: live, not dropped by a flush stopped by the round limit,
    not suspended without a run since, and whose last run did not throw) is a model error.
  * `stateCtx C ev W G st` is the `RCtx` of the current state: the same evaluations answered by
    `ev` on the current values of the signals (`trueVal`).
  * `dom_after_flush` holds trivially for a wiring that leaves an evaluated expression without a
    served effect: both sides are then the same model error. `dom_after_flush_current` states the
    content: when the render of the current state through the served effects succeeds, the update
    gives that DOM, and it is the render of the current state with every expression evaluated by
    `ev` (`render_restrict_ok`, `SvelteRender/Restrict.lean`).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-reactive.
-/
import SvelteReactivity
import SvelteRender.Fresh
import SvelteRender.Restrict

namespace SvelteRender

open SvelteCore
open SvelteReactivity (Sig Graph St Reachable flush trueVal oracle lookup)

set_option linter.unusedSectionVars false

/-! ## Read programs -/

/-- A read program (sec-get, sec-reactivity-tracking): it reads signals one after the other, each
    continuation choosing the next read from the value read (dependencies are dynamic,
    reactivity.get.dynamic), and ends with a result. -/
inductive Rd (V α : Type) where
  | pure (a : α)
  | read (s : Sig) (k : V → Rd V α)

namespace Rd

variable {V α : Type}

/-- The result of a read program when every read of `s` returns `o s` (sec-get). -/
def eval (o : Sig → V) : Rd V α → α
  | .pure a => a
  | .read s k => eval o (k (o s))

/-- The signals a read program reads, in order, when every read of `s` returns `o s` (sec-get). -/
def reads (o : Sig → V) : Rd V α → List Sig
  | .pure _ => []
  | .read s k => s :: reads o (k (o s))

/-- The effect function that runs a read program (sec-updatereaction step 6): each read is a
    tracked Get, and the result is the DOM update of a render or block effect, which the
    reactivity model does not represent (sec-reactivity-effect-kinds). -/
def toEff : Rd V α → SvelteReactivity.Eff V
  | .pure _ => .done
  | .read s k => .read s (fun v => toEff (k v))

theorem pre_toEff (o : Sig → V) : ∀ p : Rd V α, (toEff p).pre o = p.reads o
  | .pure _ => rfl
  | .read s k => by
    simp only [toEff, SvelteReactivity.Eff.pre, reads]
    rw [pre_toEff o (k (o s))]

theorem reachesWrite_toEff (o : Sig → V) : ∀ p : Rd V α, (toEff p).reachesWrite o = false
  | .pure _ => rfl
  | .read s k => by
    simp only [toEff, SvelteReactivity.Eff.reachesWrite]
    exact reachesWrite_toEff o (k (o s))

/-- The effect of a read program writes no source (render and block effects,
    sec-reactivity-effect-kinds). -/
theorem noWrite_toEff : ∀ p : Rd V α, (toEff p).NoWrite
  | .pure _ => trivial
  | .read _ k => fun v => noWrite_toEff (k v)

/-- The result of a read program depends only on the values of the signals it reads. -/
theorem eval_congr (o₁ o₂ : Sig → V) : ∀ p : Rd V α,
    (∀ s ∈ p.reads o₁, o₁ s = o₂ s) → p.eval o₁ = p.eval o₂
  | .pure _, _ => rfl
  | .read s k, h => by
    have hs : o₁ s = o₂ s := h s (List.mem_cons_self ..)
    simp only [eval]
    rw [eval_congr o₁ o₂ (k (o₁ s)) (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')), hs]

end Rd

/-! ## Effects that evaluate the template -/

/-- Which effect evaluates which template expression (sec-effects, sec-reactivity-effect-kinds):
    `site sc e` is the render or block effect that evaluates the expression `e` in the scope `sc`
    (a text run, an attribute, the test of an if block, the collection of an each block, ...),
    or `none`; `prog x` is the read program that effect `x` runs. -/
structure Wiring (V : Type) where
  site : Scope V → Js → Option Nat
  prog : Nat → Rd V (R V V)

section
variable {V : Type} [Inhabited V] [DecidableEq V]

/-- Whether effect `x` serves its expressions in state `st` (sec-reactivity-invariants): it is
    live (not destroyed and not inert), was not dropped by a flush stopped by the round limit
    (`held`, reactivity.error.effect-no-boundary-ends-flush), is not a suspended effect that
    has not run since its suspension (sec-suspendownedeffects), and did not throw in its last run
    (`failed`: its exception propagates, sec-reactivity-errors, so its output does not give the
    DOM). These are the effects that reactivity.inv.no-lost-updates covers. -/
def served (st : St V) (x : Nat) : Bool :=
  st.live x && !(st.held.contains x) && (!(st.susp x) || !(st.effDeps x).isEmpty) &&
    !(st.failed.contains x)

/-- The evaluations of the DOM in state `st` (sec-effects, sec-updatereaction): an expression is
    answered by the effect that evaluates it, with the result its read program computes from the
    values that the last run of the effect read (`st.effDeps x`, recorded by step 4 of sec-get
    with the value each read returned). -/
def effCtx (C : RCtx V) (W : Wiring V) (st : St V) : RCtx V :=
  withEval C fun sc e => match W.site sc e with
    | some x => if served st x then (W.prog x).eval (oracle (st.effDeps x))
      else throw (.model "no live effect evaluates this expression")
    | none => throw (.model "no effect evaluates this expression")

/-- The evaluations of the current state of `G` (sec-reactivity-invariant-no-lost-updates): the
    same expressions as `effCtx`, answered by the evaluation `ev` on the current values of the
    signals (`trueVal`: sources and the meaning of deriveds). -/
def stateCtx (C : RCtx V) (ev : (Sig → V) → Scope V → Js → R V V) (W : Wiring V) (G : Graph V)
    (st : St V) : RCtx V :=
  withEval C fun sc e => match W.site sc e with
    | some x => if served st x then ev (trueVal G st.src) sc e
      else throw (.model "no live effect evaluates this expression")
    | none => throw (.model "no effect evaluates this expression")

/-- The effects of `G` realize the evaluation `ev` through the wiring `W`
    (sec-reactivity-effect-kinds, sec-get): every effect that evaluates an expression exists in
    `G`, runs the read program of the wiring (so it reads state only with Get and writes no
    source), and that program computes the evaluation of its expression for every valuation of
    the signals. This is a property of the JavaScript parameter `ev`, not an axiom. -/
structure Realizes (G : Graph V) (ev : (Sig → V) → Scope V → Js → R V V) (W : Wiring V) :
    Prop where
  bound : ∀ sc e x, W.site sc e = some x → x < G.nEff
  eff : ∀ sc e x, W.site sc e = some x → G.eff x = (W.prog x).toEff
  val : ∀ sc e x, W.site sc e = some x → ∀ σ : Sig → V, (W.prog x).eval σ = ev σ sc e

theorem served_parts {st : St V} {x : Nat} (h : served st x = true) :
    st.live x = true ∧ x ∉ st.held ∧ (st.susp x = false ∨ st.effDeps x ≠ []) ∧
      x ∉ st.failed := by
  unfold served at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun hm => ?_, ?_, fun hm => ?_⟩
  · have : st.held.contains x = true := by simpa using hm
    rw [this] at h2; cases h2
  · rcases h3 with h3 | h3
    · exact .inl h3
    · exact .inr (fun he => by rw [he] at h3; cases h3)
  · have : st.failed.contains x = true := by simpa using hm
    rw [this] at h4; cases h4

/-- **The output of an effect after a flush is current** (reactivity.inv.no-lost-updates,
    batch.inv.flush-completeness): when a flush completes, the result that the read program of a
    served effect computes from the values its last run read is the result it computes from the
    current values of the signals. -/
theorem effect_output_current {α : Type} {G : Graph V} (hg : G.Acyclic)
    (hrm : G.Std) {st st' : St V} (hr : Reachable G st) (n : Nat)
    (hf : flush G n st = .ok st') {x : Nat} {q : Rd V α} (hx : x < G.nEff)
    (hq : G.eff x = q.toEff) (hs : served st' x = true) :
    q.eval (oracle (st'.effDeps x)) = q.eval (trueVal G st'.src) := by
  obtain ⟨hl, hh, hsu, hfl⟩ := served_parts hs
  obtain ⟨-, -, -, hpre, -⟩ := SvelteReactivity.no_lost_updates hg hrm hr n hf x hx hl hh hsu hfl
  rw [hq, Rd.pre_toEff] at hpre
  refine (Rd.eval_congr _ _ q (fun s hs' => ?_)).symm
  simp only [oracle, (hpre s hs').1, Option.getD_some]

/-- **After a flush the effects answer with the current state**: when a flush of a reachable
    state completes, the evaluations answered by the effects are the evaluations of the current
    state (reactivity.inv.no-lost-updates). -/
theorem effCtx_after_flush {G : Graph V} {ev : (Sig → V) → Scope V → Js → R V V}
    {W : Wiring V} (C : RCtx V) (hg : G.Acyclic) (hrm : G.Std)
    (hR : Realizes G ev W) {st st' : St V} (hr : Reachable G st) (n : Nat)
    (hf : flush G n st = .ok st') : effCtx C W st' = stateCtx C ev W G st' := by
  unfold effCtx stateCtx
  congr 1
  funext sc e
  cases h : W.site sc e with
  | none => rfl
  | some x =>
    by_cases hs : served st' x = true
    · simp only [hs, ite_true]
      rw [effect_output_current hg hrm hr n hf (hR.bound _ _ _ h) (hR.eff _ _ _ h) hs,
        hR.val _ _ _ h]
    · simp only [hs, Bool.false_eq_true, ite_false]

/-- **The DOM after a completed flush is the render of the current state** (sec-term-flush,
    sec-effects, reactivity.inv.no-lost-updates, batch.inv.flush-completeness,
    markup.expression-tag.update, attr.runtime.update, if.select, each.render, key.initial,
    component.props.live): let the render and block effects of the reactivity model `G`
    evaluate the template expressions (`Realizes`). For every reachable state `st` and every
    flush of it that completes in `st'`, the DOM of an instance whose expressions are answered by
    the effects of `st'` (each with the value it computed at its last run, whether that run was
    in this flush or earlier) is the DOM that `render` gives for the fragment in the current
    state of `st'`. The instance `is` can come from any earlier state: it is any well-formed
    instance in which no boundary shows its `failed` snippet. -/
theorem dom_after_flush (P : Prog) (C : RCtx V) {G : Graph V}
    {ev : (Sig → V) → Scope V → Js → R V V} {W : Wiring V} (hg : G.Acyclic)
    (hrm : G.Std) (hR : Realizes G ev W) {st st' : St V} (hr : Reachable G st)
    (n : Nat) (hf : flush G n st = .ok st') (gen fuel : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is : List (Inst V)) (hw : WFs P ns is) (hh : Inst.healthyL is = true) :
    (update P (effCtx C W st') gen fuel p sc ns is).map Inst.viewL =
      render P (stateCtx C ev W G st') fuel sc ns := by
  rw [effCtx_after_flush C hg hrm hR hr n hf]
  exact update_view P _ gen fuel p sc ns is hw hh

/-- The evaluations of `stateCtx` restrict the evaluation `ev` of the current state
    (sec-annex-d-render-javascript): each is the evaluation of `ev` on the current values of the
    signals, or a model error for an expression that no served effect evaluates. -/
theorem stateCtx_ext (C : RCtx V) (ev : (Sig → V) → Scope V → Js → R V V) (W : Wiring V)
    (G : Graph V) (st : St V) (sc : Scope V) (e : Js) :
    Ext ((stateCtx C ev W G st).eval sc e) (ev (trueVal G st.src) sc e) := by
  simp only [stateCtx]
  split
  · split
    · exact Ext.refl _
    · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- **The DOM after a completed flush is the render of the current state, with every
    expression evaluated** (sec-term-flush, sec-effects, reactivity.inv.no-lost-updates,
    batch.inv.flush-completeness): under the hypotheses of `dom_after_flush`, when the render of
    the current state through the served effects succeeds with the DOM `ts` (every expression that
    the render evaluates has a served effect), the update of the instance gives `ts`, and `ts` is
    also the render of the current state with the evaluation `ev` of every expression on the
    current values of the signals (`render_restrict_ok`). -/
theorem dom_after_flush_current (P : Prog) (C : RCtx V) {G : Graph V}
    {ev : (Sig → V) → Scope V → Js → R V V} {W : Wiring V} (hg : G.Acyclic)
    (hrm : G.Std) (hR : Realizes G ev W) {st st' : St V} (hr : Reachable G st)
    (n : Nat) (hf : flush G n st = .ok st') (gen fuel : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is : List (Inst V)) (hw : WFs P ns is) (hh : Inst.healthyL is = true)
    {ts : List (Tree V)} (hok : render P (stateCtx C ev W G st') fuel sc ns = .ok ts) :
    (update P (effCtx C W st') gen fuel p sc ns is).map Inst.viewL = .ok ts ∧
      render P (withEval C (ev (trueVal G st'.src))) fuel sc ns = .ok ts := by
  refine ⟨by rw [dom_after_flush P C hg hrm hR hr n hf gen fuel p sc ns is hw hh, hok], ?_⟩
  exact render_restrict_ok P C _ _ (stateCtx_ext C ev W G st') fuel sc ns hok

/-- **Mount after a flush**: the DOM that the effects of `st'` create (sec-term-mount) is the
    render of the current state. -/
theorem mount_after_flush (P : Prog) (C : RCtx V) {G : Graph V}
    {ev : (Sig → V) → Scope V → Js → R V V} {W : Wiring V} (hg : G.Acyclic)
    (hrm : G.Std) (hR : Realizes G ev W) {st st' : St V} (hr : Reachable G st)
    (n : Nat) (hf : flush G n st = .ok st') (gen fuel : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) :
    (mount P (effCtx C W st') gen fuel p sc ns).map Inst.viewL =
      render P (stateCtx C ev W G st') fuel sc ns := by
  rw [effCtx_after_flush C hg hrm hR hr n hf]
  exact mount_view P _ gen fuel p sc ns

/-! ## Events and bindings: writes, then a flush -/

/-- The writes of an event handler (sec-set): each `(i, v)` is Set(source `i`, `v`), in order. A
    two-way binding (sec-bind-runtime, bind.runtime.update) is such a handler: after an event
    it writes the value of the element's property to the bound source. -/
def writes (G : Graph V) : List (Nat × V) → St V → St V
  | [], st => st
  | (i, v) :: ws, st => writes G ws (SvelteReactivity.set G st i v)

theorem reachable_writes {G : Graph V} : ∀ (ws : List (Nat × V)) {st : St V}, Reachable G st →
    Reachable G (writes G ws st)
  | [], _, h => h
  | (i, v) :: ws, _, h => reachable_writes ws (.set i v h)

/-- Set writes the value (sec-set, sec-internalset): after Set(source `i`, `v`) with a value that
    the equality of the source does not consider equal to the current one, the value of source
    `i` is `v` (reactivity.source.read-after-write). -/
theorem set_src_val (G : Graph V) (st : St V) (i : Nat) (v : V)
    (hne : G.srcEquals i v (st.src.val i) = false) :
    (SvelteReactivity.set G st i v).src.val i = v := by
  unfold SvelteReactivity.set
  rw [hne]
  simp [SvelteReactivity.mark, SvelteReactivity.fset]

/-- With the default equality of sources (strict equality, reactivity.equality.strict), after
    Set(source `i`, `v`) the value of source `i` is `v`, whether or not it changed. -/
theorem set_src_val_std (G : Graph V) (hs : G.srcEq = none) (st : St V) (i : Nat) (v : V) :
    (SvelteReactivity.set G st i v).src.val i = v := by
  cases h : G.srcEquals i v (st.src.val i)
  · exact set_src_val G st i v h
  · unfold SvelteReactivity.set
    rw [h]
    simp only [SvelteReactivity.Graph.srcEquals, hs, decide_eq_true_eq] at h
    simp [h]

/-- **An event, then a flush** (sec-event-attributes, sec-set, sec-term-flush): when an event
    handler writes sources and the next flush completes, the DOM is the render of the state after
    the flush. -/
theorem event_then_flush (P : Prog) (C : RCtx V) {G : Graph V}
    {ev : (Sig → V) → Scope V → Js → R V V} {W : Wiring V} (hg : G.Acyclic)
    (hrm : G.Std) (hR : Realizes G ev W) {st st' : St V} (hr : Reachable G st)
    (ws : List (Nat × V)) (n : Nat) (hf : flush G n (writes G ws st) = .ok st')
    (gen fuel : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (hw : WFs P ns is) (hh : Inst.healthyL is = true) :
    (update P (effCtx C W st') gen fuel p sc ns is).map Inst.viewL =
      render P (stateCtx C ev W G st') fuel sc ns :=
  dom_after_flush P C hg hrm hR (reachable_writes ws hr) n hf gen fuel p sc ns is hw hh

/-- **Two-way bindings** (bind.runtime.update, bind.value.input-event, bind.value.property,
    sec-bind-runtime): let `e` be the binding expression of a bound element, evaluated in the
    scope `sc` by the effect `x` (`W.site sc e = some x`), and let it designate source `i`: its
    evaluation is the value of source `i` in every valuation of the signals (`bind:value={s}` for
    a state `s`). After an event on the element, the binding does Set(source `i`, `v`) with the
    element's value `v` (sources compare with strict equality, reactivity.equality.strict). Then:
    the binding expression evaluates to `v` in the state after the Set (DOM to state); once the
    next flush completes, the effect that evaluates the binding expression, when served, answers
    the value of source `i` in the state after the flush, which the bound property is set to
    (state to DOM); and the DOM is the render of that state (`dom_after_flush`). -/
theorem bind_roundtrip (P : Prog) (C : RCtx V) {G : Graph V}
    {ev : (Sig → V) → Scope V → Js → R V V} {W : Wiring V} (hg : G.Acyclic)
    (hrm : G.Std) (hseq : G.srcEq = none) (hR : Realizes G ev W) {st st' : St V}
    (hr : Reachable G st) (sc : Scope V) (e : Js) (x i : Nat) (hsite : W.site sc e = some x)
    (hev : ∀ σ : Sig → V, ev σ sc e = .ok (σ (.src i))) (v : V) (n : Nat)
    (hf : flush G n (SvelteReactivity.set G st i v) = .ok st')
    (gen fuel : Nat) (p : List Nat) (ns : List RNode) (is : List (Inst V))
    (hw : WFs P ns is) (hh : Inst.healthyL is = true) :
    ev (trueVal G (SvelteReactivity.set G st i v).src) sc e = .ok v ∧
    (served st' x = true → (effCtx C W st').eval sc e = .ok (st'.src.val i)) ∧
    (update P (effCtx C W st') gen fuel p sc ns is).map Inst.viewL =
      render P (stateCtx C ev W G st') fuel sc ns := by
  refine ⟨?_, fun hs => ?_,
    dom_after_flush P C hg hrm hR (.set i v hr) n hf gen fuel p sc ns is hw hh⟩
  · rw [hev]
    exact congrArg Except.ok (set_src_val_std G hseq st i v)
  · rw [effCtx_after_flush C hg hrm hR (.set i v hr) n hf]
    simp only [stateCtx, hsite, hs, ite_true, hev]
    rfl

end

end SvelteRender
