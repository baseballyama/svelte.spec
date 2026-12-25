/-
  Annex D.6 (SvelteRender), package 15-components-03: the component elements of a component on the
  reactivity machine of Annex D.1 (sec-instantiatecomponentelement, sec-updatebranchslot).

  * `Program`: a component (its abstract syntax with the answers of the static oracles, the compiler
    options), its component elements with their scopes and cells, its deriveds, and its world.
    `dyn P e` is IsDynamicComponentElement of element `e`, computed by the static semantics.
  * `mount`, `perform`, `performAll`: the element is instantiated; variables are assigned; a flush
    runs. A static element evaluates its expression at `mount` (step 2). A dynamic element has a
    block effect (step 4): whenever the machine of Annex D.1 runs it, its expression is evaluated
    and UpdateBranchSlot is performed with the result.

  Requirements: component.name.evaluation, component.dynamic.static, component.dynamic.legacy,
  component.dynamic.reactive.
-/
import SvelteRender.Pkg15Components03

namespace SvelteRender.Pkg15Components03

open SvelteCore
open SvelteReactivity (Sig Src St Dep Graph Event trueVal)
open SvelteStatic (Binding CheckOptions JsStatic Mode determineMode bindingRune)
open SvelteStatic.Pkg15Components03 (rootName pathOf joinName isDotted name_plain name_parts isDynamic
  dynamic_legacy let_static)

set_option linter.unusedSectionVars false

variable {V H : Type}

/-- A component whose component elements are observed (sec-instantiatecomponentelement): the static
    semantics' view of it (`syn`, `st`, `opts`, `c`, and `dr`, see
    `SvelteStatic.Pkg15Components03.reactiveBinding`), the evaluation of JavaScript (`O`, `W`), its
    component elements in the order in which they are instantiated, and the functions of its
    deriveds. -/
structure Program (V H : Type) where
  syn : JsSyntax
  st : JsStatic
  opts : CheckOptions
  c : Component
  dr : Span → Bool
  O : JsOracle V H
  W : World V H
  els : List Elem
  fn : Nat → SvelteReactivity.Prog V

section
variable (P : Program V H)

/-- IsDynamicComponentElement of element `e` (sec-isdynamiccomponentelement). -/
def dyn (e : Nat) : Bool := match P.els[e]? with
  | some el => isDynamic P.syn P.st P.opts P.c P.dr el.env el.name
  | none => false

/-- The program of the block effect of element `e` (step 4.a of sec-instantiatecomponentelement);
    a static element has no effect. -/
def blockProg (e : Nat) : RP V (Except (Err V) V) := match P.els[e]? with
  | some el => if dyn P e then el.expr P.O P.W else .pure (.ok P.O.undefined)
  | none => .pure (.ok P.O.undefined)

/-- Whether a completion is normal (sec-algorithm-completions). -/
def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- The graph of the machine of Annex D.1: one top-level block effect for each element
    (sec-createeffect, step 4 of sec-instantiatecomponentelement). -/
def graph : Graph V where
  fn := P.fn
  eff e := (blockProg P e).toEff isOk
  nEff := P.els.length
  kind _ := .block

/-- What an element shows: the last value of its expression, the component of the current instance
    (`none`: nothing is rendered), the number of instances created so far, and `at_`, the values of
    the sources when the expression was last evaluated (sec-updatebranchslot). -/
structure Shown (V : Type) where
  val : Option V := none
  cur : Option V := none
  insts : Nat := 0
  at_ : Src V

/-- UpdateBranchSlot with the value `v` (steps 4.b and 4.c of sec-instantiatecomponentelement,
    sec-updatebranchslot): undefined and null render nothing; a component that is SameValueZero to
    the current one keeps the instance; another component gives a new instance. -/
def switch (O : JsOracle V H) (sh : Shown V) (v : V) (σ : Src V) : Shown V :=
  if isNullish O v then { val := some v, cur := none, insts := sh.insts, at_ := σ }
  else match sh.cur with
    | some c => if O.sameValueZero c v then { sh with val := some v, at_ := σ }
      else { val := some v, cur := some v, insts := sh.insts + 1, at_ := σ }
    | none => { val := some v, cur := some v, insts := sh.insts + 1, at_ := σ }

/-- The state of the component: the machine of Annex D.1 and what each element shows
    (sec-reactivity-agent-state). -/
structure State (V : Type) where
  st : St V
  shown : Nat → Shown V

section machine
variable [Inhabited V] [DecidableEq V]

/-- The value of the expression of element `e` when the sources are `σ`: a signal has its current
    value (a derived the value of its function, `trueVal`), a plain variable the value of its
    source (sec-component-reference). -/
def valueAt (σ : Src V) (e : Nat) : Except (Err V) V := match P.els[e]? with
  | some el => el.value P.O P.W (trueVal (graph P) σ) σ.val
  | none => .ok P.O.undefined

/-- The exception of the first of these elements whose expression throws
    (sec-algorithm-completions). -/
def firstError (σ : Src V) (es : List Nat) : Option (Err V) :=
  es.findSome? (fun e => match valueAt P σ e with | .error x => some x | .ok _ => none)

/-- The number of traversals that a flush performs at most (batch.depth-limit). -/
def limit : Nat := 1000

/-- Whether the events contain a run of effect `e` (sec-runeffect). -/
def ranIn (L : List Event) (e : Nat) : Bool :=
  L.any (fun x => match x with | .run e' _ => e' == e | _ => false)

/-- What element `e` shows after a flush with the events `L`: if its block effect ran, its
    expression is evaluated again and UpdateBranchSlot is performed (sec-updatebranchslot). -/
def refresh (L : List Event) (σ : Src V) (shown : Nat → Shown V) (e : Nat) : Shown V :=
  if dyn P e && ranIn L e then
    match valueAt P σ e with
    | .ok v => switch P.O (shown e) v σ
    | .error _ => shown e
  else shown e

/-- A flush (sec-flush) and the updates of the elements whose block effects it ran. -/
def flush (S : State V) : Except (Err V) (State V) :=
  match SvelteReactivity.flush (graph P) limit S.st with
  | .ok st' =>
    let L := st'.ev.drop S.st.ev.length
    match firstError P st'.src ((List.range P.els.length).filter (fun e => dyn P e && ranIn L e)) with
    | some x => .error x
    | none => .ok ⟨st', refresh P L st'.src S.shown⟩
  | .error st' => .error (((firstError P st'.src
      ((List.range P.els.length).filter (dyn P)))).getD (.model "error"))
  | .depthExceeded _ => .error (.model "effect_update_depth_exceeded")

/-- Instantiation (sec-instantiatecomponentelement) with the initial values `vals` of the sources:
    each static element evaluates its expression and instantiates the component (step 2); the block
    effects of the dynamic elements are created and run (step 4). -/
def mount (vals : Nat → V) : Except (Err V) (State V) :=
  let st := SvelteReactivity.init (graph P) vals
  match firstError P st.src ((List.range P.els.length).filter (fun e => !dyn P e)) with
  | some x => .error x
  | none => flush P ⟨st, fun e =>
      if dyn P e then { at_ := st.src }
      else match valueAt P st.src e with
        | .ok v => { val := some v, cur := some v, insts := 1, at_ := st.src }
        | .error _ => { at_ := st.src }⟩

/-- An operation after the instantiation: the assignment of a variable, a prop or a property of a
    state proxy (Set, sec-set; for a plain variable, no effect depends on it), or a flush. -/
inductive Op (V : Type) where
  | set (i : Nat) (v : V)
  | flush

/-- Perform one operation (sec-set, sec-flush). -/
def perform (S : State V) : Op V → Except (Err V) (State V)
  | .set i v => .ok { S with st := SvelteReactivity.set (graph P) S.st i v }
  | .flush => flush P S

/-- Perform operations in order (sec-set, sec-flush). -/
def performAll (S : State V) : List (Op V) → Except (Err V) (State V)
  | [] => .ok S
  | op :: ops => match perform P S op with
    | .ok S' => performAll S' ops
    | .error e => .error e

/-! ## Static elements -/

theorem flush_eq {S S' : State V} (h : flush P S = .ok S') :
    SvelteReactivity.flush (graph P) limit S.st = .ok S'.st ∧
      S'.shown = refresh P (S'.st.ev.drop S.st.ev.length) S'.st.src S.shown ∧
      ∀ e < P.els.length, dyn P e = true → ranIn (S'.st.ev.drop S.st.ev.length) e = true →
        ∃ v, valueAt P S'.st.src e = .ok v := by
  unfold flush at h
  split at h
  · rename_i st' hf
    dsimp only at h
    split at h
    · cases h
    · rename_i hn
      cases h
      refine ⟨hf, rfl, fun e he hd hr => ?_⟩
      have := List.findSome?_eq_none_iff.mp hn e
        (List.mem_filter.mpr ⟨List.mem_range.mpr he, by rw [hd]; exact hr⟩)
      cases hv : valueAt P st'.src e with
      | ok v => exact ⟨v, rfl⟩
      | error x => rw [hv] at this; cases this
  · cases h
  · cases h

/-- **component.dynamic.static**: a static component element never switches. Whatever is assigned
    after the instantiation (its own binding included) and whatever flushes run, it keeps its
    instance, creates no other, and does not evaluate its expression again. -/
theorem static_never_switches {e : Nat} (hd : dyn P e = false) : ∀ (ops : List (Op V))
    (S S' : State V), performAll P S ops = .ok S' → S'.shown e = S.shown e
  | [], S, S', h => by cases h; rfl
  | op :: ops, S, S', h => by
    unfold performAll at h
    split at h
    · rename_i S1 h1
      rw [static_never_switches hd ops S1 S' h]
      cases op with
      | set i v => cases h1; rfl
      | flush => rw [(flush_eq P h1).2.1]; unfold refresh; rw [hd]; rfl
    · cases h

/-- **component.dynamic.legacy**: in legacy mode no component element switches, whatever its name,
    its scope and its binding, a reassigned top-level variable included. -/
theorem legacy_never_switches (hm : determineMode P.syn P.st P.opts P.c = .legacy)
    (ops : List (Op V)) {S S' : State V} (h : performAll P S ops = .ok S') (e : Nat) :
    S'.shown e = S.shown e := by
  refine static_never_switches P ?_ ops S S' h
  unfold dyn
  split
  · exact dynamic_legacy _ _ _ _ hm _ _ _
  · rfl

/-- **component.dynamic.static, a plain `let`**: in both modes, an element whose name has no `.`
    and denotes a `let` or `var` variable of a script without a rune never switches; that the
    variable is reassigned makes the static semantics warn
    (`SvelteStatic.Pkg15Components03.component_non_reactive`), and nothing else. -/
theorem let_never_switches {e : Nat} {el : Elem} (he : P.els[e]? = some el)
    (hd : '.' ∉ el.name.toList) {b : Binding} (hb : SvelteStatic.resolve el.env el.name = some b)
    (hf : b.form = .let_ ∨ b.form = .var_) (hn : bindingRune P.syn P.c b = none)
    (ops : List (Op V)) {S S' : State V} (h : performAll P S ops = .ok S') :
    S'.shown e = S.shown e := by
  refine static_never_switches P ?_ ops S S' h
  unfold dyn
  rw [he]
  exact let_static _ _ _ _ _ hd hb hf hn

/-- **component.name.evaluation, static elements**: after the instantiation a static element shows
    the component that its expression gives in the scope of the element with the initial values of
    the variables, and by `static_never_switches` it shows it from then on. -/
theorem static_component {vals : Nat → V} {S : State V} (h : mount P vals = .ok S) {e : Nat}
    {el : Elem} (he : P.els[e]? = some el) (hd : dyn P e = false) :
    ∃ v, el.value P.O P.W (trueVal (graph P) (SvelteReactivity.init (graph P) vals).src) vals = .ok v ∧
      (S.shown e).cur = some v ∧ (S.shown e).insts = 1 := by
  unfold mount at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    have hl : e < P.els.length := by
      rcases Nat.lt_or_ge e P.els.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at he; cases he
    have := List.findSome?_eq_none_iff.mp hn e
      (List.mem_filter.mpr ⟨List.mem_range.mpr hl, by rw [hd]; rfl⟩)
    rw [(flush_eq P h).2.1]
    unfold refresh
    rw [hd]
    cases hv : valueAt P (SvelteReactivity.init (graph P) vals).src e with
    | error x => rw [hv] at this; cases this
    | ok v =>
      refine ⟨v, ?_, ?_⟩
      · unfold valueAt at hv; rw [he] at hv; exact hv
      · simp only [hd, hv, Bool.false_and, Bool.false_eq_true, ite_false, and_self]

/-! ## Dynamic elements -/

/-- The conditions on the deriveds of the program that the machine of Annex D.1 needs: a derived
    reads deriveds declared before it (sec-reactivity-deriveds). -/
def Program.Ordered : Prop := (graph P).Acyclic

theorem graph_blocks (h : P.Ordered) : Blocks (graph P) isOk (blockProg P) where
  acyclic := h
  std := ⟨rfl, fun _ v w h _ _ => by
    simpa [SvelteReactivity.Graph.derEquals, graph] using h⟩
  flat _ := rfl
  eff _ := rfl
  teardown _ _ := rfl
  boundary _ := rfl

theorem blockProg_dyn {e : Nat} {el : Elem} (he : P.els[e]? = some el) (hd : dyn P e = true) :
    blockProg P e = el.expr P.O P.W := by unfold blockProg; rw [he]; simp [hd]

/-- The element shows the component `v`: nothing when `v` is undefined or null, otherwise an
    instance of a component that is `v` or SameValueZero to `v` (sec-updatebranchslot). -/
def Shows (O : JsOracle V H) (sh : Shown V) (v : V) : Prop :=
  if isNullish O v then sh.cur = none
  else ∃ c, sh.cur = some c ∧ (c = v ∨ O.sameValueZero c v = true)

theorem switch_shows (O : JsOracle V H) (sh : Shown V) (v : V) (σ : Src V) :
    Shows O (switch O sh v σ) v ∧ (switch O sh v σ).val = some v ∧ (switch O sh v σ).at_ = σ := by
  unfold Shows switch
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · rename_i c hc
      split
      · rename_i hs; exact ⟨⟨c, hc, .inr hs⟩, rfl, rfl⟩
      · exact ⟨⟨v, rfl, .inl rfl⟩, rfl, rfl⟩
    · exact ⟨⟨v, rfl, .inl rfl⟩, rfl, rfl⟩

/-- What holds of a dynamic element between operations: it shows the value that its expression had
    when it was last evaluated, and its block effect has recorded the signals read then
    (component.dynamic.reactive). -/
def Follows (S : State V) (e : Nat) : Prop :=
  ∃ v, valueAt P (S.shown e).at_ e = .ok v ∧ (S.shown e).val = some v ∧ Shows P.O (S.shown e) v ∧
    Ran (graph P) (blockProg P e) (S.st.effDeps e) (S.shown e).at_

/-- The states of the component between operations (component.dynamic.reactive). -/
structure Good (S : State V) : Prop where
  calm : Calm (graph P) S.st
  follows : ∀ e < P.els.length, dyn P e = true → Follows P S e

theorem ranIn_iff (L : List Event) (e : Nat) : ranIn L e = true ↔ ∃ t, Event.run e t ∈ L := by
  unfold ranIn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp at h
    subst h; exact ⟨_, hx⟩
  · rintro ⟨t, h⟩; exact ⟨_, h, by simp⟩

/-- A completed flush: an element whose effect ran is evaluated with the current sources, another
    keeps what it shows. -/
theorem flush_good (hP : P.Ordered) {S S' : State V} (hc : Calm (graph P) S.st)
    (h : flush P S = .ok S')
    (hold : ∀ e < P.els.length, dyn P e = true → Follows P S e ∨ S.st.effRan e = false) :
    Good P S' ∧ ∀ e < P.els.length, dyn P e = true →
      ((S'.shown e).at_ = S'.st.src ∨
        (S'.shown e = S.shown e ∧ S'.st.effDeps e = S.st.effDeps e)) := by
  obtain ⟨hf, hs, hv⟩ := flush_eq P h
  have hB := graph_blocks P hP
  obtain ⟨hc', hk⟩ := flush_runs hB hc _ hf
  obtain ⟨L, hL, hp⟩ := hk.ev
  rw [hL, List.drop_left] at hs hv
  have key : ∀ e < P.els.length, dyn P e = true → Follows P S' e ∧
      ((S'.shown e).at_ = S'.st.src ∨
        (S'.shown e = S.shown e ∧ S'.st.effDeps e = S.st.effDeps e)) := by
    intro e he hd
    by_cases hr : ranIn L e = true
    · obtain ⟨v, hv⟩ := hv e he hd hr
      have hsh : S'.shown e = switch P.O (S.shown e) v S'.st.src := by
        rw [hs]; unfold refresh; rw [hd, hr, hv]; rfl
      obtain ⟨h1, h2, h3⟩ := switch_shows P.O (S.shown e) v S'.st.src
      rw [← hsh] at h1 h2 h3
      refine ⟨⟨v, by rw [h3]; exact hv, h2, h1, ?_⟩, .inl h3⟩
      rw [h3]
      exact ran_now hB hc _ hf he ((hp e).2 ((ranIn_iff L e).mp hr))
    · have hsh : S'.shown e = S.shown e := by
        rw [hs]; unfold refresh; simp only [Bool.not_eq_true] at hr; rw [hr]; simp
      obtain ⟨hd1, hd2⟩ := (hp e).1 (fun t ht => hr ((ranIn_iff L e).mpr ⟨t, ht⟩))
      refine ⟨?_, .inr ⟨hsh, hd1⟩⟩
      rcases hold e he hd with ho | ho
      · obtain ⟨v, h1, h2, h3, h4⟩ := ho
        exact ⟨v, by rw [hsh]; exact h1, by rw [hsh]; exact h2, by rw [hsh]; exact h3,
          by rw [hsh, hd1]; exact h4⟩
      · have := (deps_current hB hc _ hf he).1
        rw [hd2, ho] at this; cases this
  exact ⟨⟨hc', fun e he hd => (key e he hd).1⟩, fun e he hd => (key e he hd).2⟩

/-- The state after the instantiation is good. -/
theorem mount_good (hP : P.Ordered) {vals : Nat → V} {S : State V} (h : mount P vals = .ok S) :
    Good P S := by
  unfold mount at h
  dsimp only at h
  split at h
  · cases h
  · exact (flush_good P hP (Calm.init (graph_blocks P hP) vals) h (fun _ _ _ => .inr rfl)).1

theorem perform_good (hP : P.Ordered) {S S' : State V} (hg : Good P S) (op : Op V)
    (h : perform P S op = .ok S') : Good P S' := by
  cases op with
  | flush => exact (flush_good P hP hg.calm h (fun e he hd => .inl (hg.follows e he hd))).1
  | set i v =>
    cases h
    refine ⟨hg.calm.set i v, fun e he hd => ?_⟩
    obtain ⟨w, h1, h2, h3, h4⟩ := hg.follows e he hd
    refine ⟨w, h1, h2, h3, ?_⟩
    show Ran _ _ ((SvelteReactivity.set (graph P) S.st i v).effDeps e) _
    rw [(SvelteReactivity.set_ds (graph P) S.st i v).2.2.2.2.2.1]
    exact h4

/-- Every state that operations reach from an instantiation is good. -/
theorem performAll_good (hP : P.Ordered) : ∀ (ops : List (Op V)) (S S' : State V), Good P S →
    performAll P S ops = .ok S' → Good P S'
  | [], S, S', hg, h => by cases h; exact hg
  | op :: ops, S, S', hg, h => by
    unfold performAll at h
    split at h
    · rename_i S1 h1; exact performAll_good hP ops S1 S' (perform_good P hP hg op h1) h
    · cases h

/-- **component.dynamic.reactive, component.name.evaluation**: after the instantiation, any
    operations and a completed flush, a dynamic component element shows the value `v` of its
    component name expression for the current values of all signals (states, deriveds, props,
    properties of state proxies, bindings of blocks). The variables that are no signals have the
    values that they had when the expression was last evaluated (`at_`): their assignment alone does
    not make it evaluated again. -/
theorem dynamic_follows (hP : P.Ordered) {vals : Nat → V} {S0 S S' : State V}
    (hm : mount P vals = .ok S0) {ops : List (Op V)} (ho : performAll P S0 ops = .ok S) (hf : flush P S = .ok S') {e : Nat}
    {el : Elem} (he : P.els[e]? = some el) (hd : dyn P e = true) :
    ∃ v, el.value P.O P.W (trueVal (graph P) S'.st.src) (S'.shown e).at_.val = .ok v ∧
      (S'.shown e).val = some v ∧ Shows P.O (S'.shown e) v := by
  have hl : e < P.els.length := by
    rcases Nat.lt_or_ge e P.els.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; cases he
  have hg := performAll_good P hP ops S0 S (mount_good P hP hm) ho
  have hg' := (flush_good P hP hg.calm hf (fun e he hd => .inl (hg.follows e he hd))).1
  obtain ⟨v, h1, h2, h3, h4⟩ := hg'.follows e hl hd
  refine ⟨v, ?_, h2, h3⟩
  have hc := output_current (graph_blocks P hP) hg.calm _ (flush_eq P hf).1 hl h4
  rw [blockProg_dyn P he hd] at hc
  unfold valueAt at h1
  rw [he] at h1
  exact hc.symm.trans h1

/-- **component.dynamic.reactive, "when a signal read by that expression changes, the expression is
    evaluated again"**: if the last evaluation read the signal `s` and its value is not the value it
    had then, the next completed flush evaluates the expression again, with the current values of all
    variables, and the element shows the result. -/
theorem dynamic_reevaluates (hP : P.Ordered) {vals : Nat → V} {S0 S S' : State V}
    (hm : mount P vals = .ok S0) {ops : List (Op V)} (ho : performAll P S0 ops = .ok S)
    (hf : flush P S = .ok S') {e : Nat} {el : Elem} (he : P.els[e]? = some el) (hd : dyn P e = true) {s : Sig}
    (hs : s ∈ (el.expr P.O P.W).reads (trueVal (graph P) (S.shown e).at_) (S.shown e).at_.val)
    (hv : trueVal (graph P) S.st.src s ≠ trueVal (graph P) (S.shown e).at_ s) :
    (S'.shown e).at_ = S'.st.src ∧ S'.st.src = S.st.src ∧
      ∃ v, el.value P.O P.W (trueVal (graph P) S.st.src) S.st.src.val = .ok v ∧
        (S'.shown e).val = some v ∧ Shows P.O (S'.shown e) v := by
  have hg := performAll_good P hP ops S0 S (mount_good P hP hm) ho
  have hl : e < P.els.length := by
    rcases Nat.lt_or_ge e P.els.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; cases he
  have hB := graph_blocks P hP
  obtain ⟨_, -, -, -, h4⟩ := hg.follows e hl hd
  rw [← blockProg_dyn P he hd] at hs
  obtain ⟨d, hdm, hds, hdv⟩ := h4 s hs
  obtain ⟨hf1, hs1, hv1⟩ := flush_eq P hf
  obtain ⟨L, t, hL, hr⟩ := rerun hB hg.calm _ hf1 hl hdm (by rw [hds, hdv]; exact hv)
  have hsrc := (flush_runs hB hg.calm _ hf1).2.src
  rw [hL, List.drop_left] at hs1 hv1
  have hr' := (ranIn_iff L e).mpr ⟨t, hr⟩
  obtain ⟨v, hv2⟩ := hv1 e hl hd hr'
  have hsh : S'.shown e = switch P.O (S.shown e) v S'.st.src := by
    rw [hs1]; unfold refresh; rw [hd, hr', hv2]; rfl
  obtain ⟨g1, g2, g3⟩ := switch_shows P.O (S.shown e) v S'.st.src
  rw [← hsh] at g1 g2 g3
  refine ⟨g3, hsrc, v, ?_, g2, g1⟩
  unfold valueAt at hv2
  rw [he, hsrc] at hv2
  exact hv2

/-- **component.dynamic.reactive for an undotted name**: an element whose name denotes a reactive
    binding held in the signal `s` shows, after every completed flush, the current value of the
    signal. -/
theorem dynamic_binding (hP : P.Ordered) {vals : Nat → V} {S0 S S' : State V}
    (hm : mount P vals = .ok S0) {ops : List (Op V)} (ho : performAll P S0 ops = .ok S)
    (hf : flush P S = .ok S') {e : Nat} {el : Elem} (he : P.els[e]? = some el)
    (hd : dyn P e = true) (hn : '.' ∉ el.name.toList) {b : Binding}
    (hb : SvelteStatic.resolve el.env el.name = some b) {s : Sig} (hs : el.cell b = .signal s) :
    Shows P.O (S'.shown e) (trueVal (graph P) S'.st.src s) := by
  obtain ⟨v, h1, -, h3⟩ := dynamic_follows P hP hm ho hf he hd
  rw [capitalized P.O P.W el hn hb, hs] at h1
  cases h1
  exact h3

end machine
end

end SvelteRender.Pkg15Components03
