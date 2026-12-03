/-
  Annex D.6 (SvelteRender): an instance of the reactive rendering of `SvelteRender/Reactive.lean`,
  which shows that the hypotheses of `dom_after_flush` can be met, and `#guard` checks of a run.

  The template is `<p>{a}</p>`; the state `a` is source 0 of a reactivity graph with one render
  effect (effect 0), which reads `a` with Get and gives the value of the expression tag
  (sec-expression-tag-runtime, sec-reactivity-effect-kinds). Values are natural numbers.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-reactive.
-/
import SvelteRender.Reactive
import SvelteRender.Command

namespace SvelteRender.ReactiveExamples

open SvelteCore
open SvelteReactivity (Sig Graph St Reachable flush)

/-- An expression fragment (sec-annex-d-render-javascript). -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- The read program of the render effect of `{a}`: Get(a), then its value (sec-get). -/
def readA : Rd Nat (R Nat Nat) := .read (.src 0) (fun v => .pure (.ok v))

/-- The reactivity graph: no derived, one render effect at the top level
    (sec-reactivity-effect-kinds). -/
def G : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun x => if x = 0 then readA.toEff else .done
  nEff := 1
  kind := fun _ => .render

/-- The wiring: the expression `a` is evaluated by effect 0, in any scope (sec-effects). -/
def W : Wiring Nat where
  site := fun _ e => if e.text = "a" then some 0 else none
  prog := fun x => if x = 0 then readA else .pure (.error (.model "no program"))

/-- The evaluation of the template expressions in a valuation of the signals: `a` is the value
    of source 0 (sec-resolvebinding, sec-get). -/
def ev (σ : Sig → Nat) (_ : Scope Nat) (e : Js) : R Nat Nat :=
  if e.text = "a" then .ok (σ (.src 0)) else .error (.model "unknown expression")

/-- The other operations on values (sec-annex-d-render-javascript), for natural numbers. -/
def C : RCtx Nat where
  eval := fun _ _ => .error (.model "replaced")
  text := fun v => .ok (toString v)
  truthy := (· != 0)
  nullish := fun _ => false
  string? := fun _ => none
  list := fun _ => .ok []
  bind := fun _ _ _ => .ok []
  bindParams := fun _ _ _ => .ok []
  sameValueZero := (· == ·)
  strictEq := (· == ·)
  isUndefined := fun _ => false
  classOf := fun _ _ => .ok none
  awaitState := fun v => .ok (.value v)
  index := id
  ofString := fun _ => 0
  true_ := 1
  undefined := 0
  duplicateKey := 0
  reset := 0

/-- The program: no snippet and no component (sec-annex-d-render-core). -/
def P : Prog := { snippets := [], comps := [] }

/-- The template `<p>{a}</p>` in the core language (sec-annex-d-render-core,
    sec-expression-tag-runtime). -/
def tmpl : List RNode := [.element .html "p" [] [.text [.expr (js "a")]]]

/-- The graph is acyclic (it has no derived). -/
theorem acyclic : G.Acyclic := fun _ => trivial

/-- The graph runs the algorithms of the specification with the default equalities. -/
theorem std : G.Std := ⟨rfl, fun _ _ _ h _ _ => by simpa [Graph.derEquals, G] using h⟩

/-- The effects of `G` realize `ev` through `W`. -/
theorem realizes : Realizes G ev W where
  bound := fun sc e x h => by
    simp only [W] at h
    split at h
    · cases h; decide
    · cases h
  eff := fun sc e x h => by
    simp only [W] at h
    split at h
    · cases h; rfl
    · cases h
  val := fun sc e x h σ => by
    simp only [W] at h
    split at h
    · rename_i ht
      cases h
      simp [W, readA, Rd.eval, ev, ht]
    · cases h

/-- The state after the first flush of the mount, with `a` = 3 (sec-term-mount, sec-term-flush). -/
def mounted : Option (St Nat) :=
  match flush G 4 (SvelteReactivity.init G (fun _ => 3)) with
  | .ok st => some st
  | _ => none

/-- The canonical DOM of `tmpl` mounted with the evaluations of a state (sec-annex-d-render-executable). -/
def domOf (Cx : RCtx Nat) : String :=
  match mount P Cx 0 4 [] [] tmpl with
  | .ok is => Cmd.canon (Inst.viewL is)
  | .error _ => "error"

-- After the flush, the effect answers with the current value of `a`.
#guard (mounted.map fun st => domOf (effCtx C W st)) == some "<p>3</p>"

-- A write of `a` before the next flush: the effect still holds the value of its last run, so the
-- DOM is stale (`effCtx`), while the current state gives the new value (`stateCtx`).
#guard (mounted.map fun st => domOf (effCtx C W (SvelteReactivity.set G st 0 5))) == some "<p>3</p>"
#guard (mounted.map fun st => domOf (stateCtx C ev W G (SvelteReactivity.set G st 0 5))) ==
  some "<p>5</p>"

-- After the next flush, the DOM is current again, as `dom_after_flush` states.
#guard (mounted.bind fun st => match flush G 4 (SvelteReactivity.set G st 0 5) with
  | .ok st' => some (domOf (effCtx C W st'))
  | _ => none) == some "<p>5</p>"

/-- Every effect of the graph is a render effect that writes no source, and it returns no
    teardown (sec-reactivity-effect-kinds). -/
theorem noWrite (x : Nat) : (G.eff x).NoWrite := by
  simp only [G]
  split
  · exact Rd.noWrite_toEff readA
  · trivial

/-- **The hypotheses can be met**: every flush of every reachable state of this graph with a
    round limit of at least one completes (`SvelteReactivity.flush_terminates_no_writes`), so the
    hypothesis `flush G n st = .ok st'` of `dom_after_flush` holds for some `st'`; in particular
    for the mount with `a` = 3. -/
theorem flush_completes {st : St Nat} (hr : Reachable G st) (n : Nat) :
    ∃ st', flush G (n + 1) st = .ok st' :=
  let ⟨st', h, _⟩ := SvelteReactivity.flush_terminates_no_writes acyclic std (fun _ => rfl)
    noWrite (fun _ _ _ h => by cases h) hr n
  ⟨st', h⟩

theorem mount_flush_completes :
    ∃ st', flush G 4 (SvelteReactivity.init G (fun _ => 3)) = .ok st' :=
  flush_completes (.init _) 3

/-- `dom_after_flush` applies to this graph: for every flush of a reachable state that completes,
    the DOM after an update of any well-formed instance of `tmpl` with no failed boundary is the
    render of the current state. -/
theorem example_dom_after_flush {st st' : St Nat} (hr : Reachable G st) (n : Nat)
    (hf : flush G n st = .ok st') (is : List (Inst Nat)) (hw : WFs P tmpl is)
    (hh : Inst.healthyL is = true) :
    (update P (effCtx C W st') 1 4 [] [] tmpl is).map Inst.viewL =
      render P (stateCtx C ev W G st') 4 [] tmpl :=
  dom_after_flush P C acyclic std realizes hr n hf 1 4 [] [] tmpl is hw hh

-- The hypothesis `hok` of `dom_after_flush_current` holds after the mount: the render of the
-- current state through the served effects succeeds.
#guard (mounted.map fun st => match render P (stateCtx C ev W G st) 4 [] tmpl with
  | .ok ts => Cmd.canon ts
  | .error _ => "error") == some "<p>3</p>"

/-! ## A block: `{#if a}<p>{b}</p>{/if}`

  The state `a` is source 0 and `b` source 1. Effect 0 is the block effect of the if block, which
  reads `a` (sec-createifblock); effect 1 is the render effect of the expression tag `{b}`, which
  reads `b` (sec-reactivity-effect-kinds). Both are at the top level of the graph: the model
  does not create and destroy the effect of the branch with the branch (Annex D.6, Not proved). -/

/-- The read program of the block effect of the if block: Get(a) (sec-get). -/
def readIfA : Rd Nat (R Nat Nat) := .read (.src 0) (fun v => .pure (.ok v))

/-- The read program of the render effect of `{b}`: Get(b) (sec-get). -/
def readB : Rd Nat (R Nat Nat) := .read (.src 1) (fun v => .pure (.ok v))

/-- The reactivity graph of the block: two effects, no derived (sec-reactivity-effect-kinds). -/
def G2 : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun x => if x = 0 then readIfA.toEff else if x = 1 then readB.toEff else .done
  nEff := 2
  kind := fun x => if x = 0 then .block else .render

/-- The wiring: the test `a` is evaluated by effect 0 and `b` by effect 1, in any scope
    (sec-effects). -/
def W2 : Wiring Nat where
  site := fun _ e => if e.text = "a" then some 0 else if e.text = "b" then some 1 else none
  prog := fun x => if x = 0 then readIfA else if x = 1 then readB
    else .pure (.error (.model "no program"))

/-- The evaluation of the expressions of the block in a valuation of the signals
    (sec-resolvebinding, sec-get). -/
def ev2 (σ : Sig → Nat) (_ : Scope Nat) (e : Js) : R Nat Nat :=
  if e.text = "a" then .ok (σ (.src 0)) else if e.text = "b" then .ok (σ (.src 1))
  else .error (.model "unknown expression")

/-- The template `{#if a}<p>{b}</p>{/if}` in the core language (sec-createifblock). -/
def tmpl2 : List RNode := [.ifb (js "a") [.element .html "p" [] [.text [.expr (js "b")]]] []]

theorem acyclic2 : G2.Acyclic := fun _ => trivial

theorem std2 : G2.Std := ⟨rfl, fun _ _ _ h _ _ => by simpa [Graph.derEquals, G2] using h⟩

theorem realizes2 : Realizes G2 ev2 W2 where
  bound := fun sc e x h => by
    simp only [W2] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · cases h
  eff := fun sc e x h => by
    simp only [W2] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
  val := fun sc e x h σ => by
    simp only [W2] at h
    split at h
    · rename_i ht
      cases h
      simp [W2, readIfA, Rd.eval, ev2, ht]
    · split at h
      · rename_i hb
        cases h
        simp [W2, readB, Rd.eval, ev2, hb]
      · cases h

theorem noWrite2 (x : Nat) : (G2.eff x).NoWrite := by
  simp only [G2]
  split
  · exact Rd.noWrite_toEff readIfA
  · split
    · exact Rd.noWrite_toEff readB
    · trivial

/-- Every flush of a reachable state of `G2` completes (Theorem D' of the reactivity model). -/
theorem flush_completes2 {st : St Nat} (hr : Reachable G2 st) (n : Nat) :
    ∃ st', flush G2 (n + 1) st = .ok st' :=
  let ⟨st', h, _⟩ := SvelteReactivity.flush_terminates_no_writes acyclic2 std2 (fun _ => rfl)
    noWrite2 (fun _ _ _ h => by cases h) hr n
  ⟨st', h⟩

/-- The state after the first flush of the mount, with `a` = 0 and `b` = 7 (sec-term-mount). -/
def mounted2 : Option (St Nat) :=
  match flush G2 4 (SvelteReactivity.init G2 (fun i => if i = 0 then 0 else 7)) with
  | .ok st => some st
  | _ => none

/-- The state after Set(`a`, 1), Set(`b`, 8) and a flush, from `mounted2` (sec-set,
    sec-term-flush). -/
def opened2 : Option (St Nat) :=
  mounted2.bind fun st =>
    match flush G2 4 (SvelteReactivity.set G2 (SvelteReactivity.set G2 st 0 1) 1 8) with
    | .ok st' => some st'
    | _ => none

/-- The canonical DOM of an update, in the evaluations `Cx`, of the instance that the mount in
    the evaluations `C0` created (sec-annex-d-render-executable). -/
def updOf (C0 Cx : RCtx Nat) : String :=
  match mount P C0 0 4 [] [] tmpl2 with
  | .ok is => match update P Cx 1 4 [] [] tmpl2 is with
    | .ok is' => Cmd.canon (Inst.viewL is')
    | .error _ => "error"
  | .error _ => "error"

-- The mount shows no branch (`a` = 0); after the writes and the flush, the update of that
-- instance by the effects creates the branch with the current value of `b`, as the render of the
-- current state with every expression evaluated does.
#guard (mounted2.map fun st => match mount P (effCtx C W2 st) 0 4 [] [] tmpl2 with
  | .ok is => Cmd.canon (Inst.viewL is)
  | .error _ => "error") == some ""
#guard (mounted2.bind fun st0 => opened2.map fun st => updOf (effCtx C W2 st0) (effCtx C W2 st)) ==
  some "<p>8</p>"
#guard (opened2.map fun st => match render P (withEval C (ev2 (SvelteReactivity.trueVal G2 st.src)))
  4 [] tmpl2 with
  | .ok ts => Cmd.canon ts
  | .error _ => "error") == some "<p>8</p>"

/-- `dom_after_flush_current` applies to the block: after every completed flush of a reachable
    state, when the render through the effects succeeds, an update of any well-formed instance
    of `tmpl2` with no failed boundary gives that DOM, which is the render of the current state
    with every expression evaluated. -/
theorem example_block_dom_after_flush {st st' : St Nat} (hr : Reachable G2 st) (n : Nat)
    (hf : flush G2 n st = .ok st') (is : List (Inst Nat)) (hw : WFs P tmpl2 is)
    (hh : Inst.healthyL is = true) {ts : List (Tree Nat)}
    (hok : render P (stateCtx C ev2 W2 G2 st') 4 [] tmpl2 = .ok ts) :
    (update P (effCtx C W2 st') 1 4 [] [] tmpl2 is).map Inst.viewL = .ok ts ∧
      render P (withEval C (ev2 (SvelteReactivity.trueVal G2 st'.src))) 4 [] tmpl2 = .ok ts :=
  dom_after_flush_current P C acyclic2 std2 realizes2 hr n hf 1 4 [] [] tmpl2 is hw hh hok

end SvelteRender.ReactiveExamples
