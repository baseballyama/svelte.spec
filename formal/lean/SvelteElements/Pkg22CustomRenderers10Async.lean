/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": `await` expressions in custom renderer components
  (renderer.construct.async).

  A `Machine` decides when a batch commits and which values are then shown (`dom`), or that nothing is shown before the root content is
  inserted. This file renders these values: the template of a component is one of package 22-custom-renderers-07, with elements,
  blocks and components of any renderers, whose scope is what the machine shows. The first commit instantiates it before its anchor (`mk`), and
  every commit that changes the scope updates it (`upd`). `machine_life`, `machine_shows` and `machine_as_dom` hold for every machine.

  The first machine is that of `SvelteAsync` (`batches`), with overlapping batches and forks, for `await` expressions that exist from the mount on:

  * `async_shows`: what the renderers hold is the content of the template for the committed values;
  * `async_settled`: when all promises are settled the content is inserted, with the latest values;
  * `async_as_dom`: with any renderers the content is the same as that of a DOM component.

  The second machine is in `Pkg22CustomRenderers10Late.lean`: `await` expressions in content that an update creates.
-/
import SvelteElements.Pkg22CustomRenderers07Reqs
import SvelteAsync.Theorems

namespace SvelteElements.Pkg22CustomRenderers10.Async

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Conn Answers Err Tm Inst Of Good Reg Ready At Step Connects tops mk upd mount life ups anchored last own look Linked life_in_place)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## Any machine that commits batches -/

/-- What decides when a batch commits: its states and inputs, the state after the mount, and what is shown. Content stays inserted. No renderer
    occurs in it. -/
structure Machine (D : Type) where
  S : Type
  E : Type
  init : S
  step : S → E → S
  dom : S → Option D
  stays : ∀ a e, (dom a).isSome → (dom (step a e)).isSome

section machine
variable {D : Type} [DecidableEq D] {M : Machine D}

/-- The state of the machine after inputs. -/
def Machine.exec (M : Machine D) : M.S → List M.E → M.S
  | a, [] => a
  | a, e :: es => M.exec (M.step a e) es

/-- A root instance in async mode: the state of the machine; the nodes; and the content, when it is inserted, with the exception that ended the
    updates, if there was one. -/
structure Mounted (M : Machine D) where
  a : M.S
  w : World
  i : Option (Inst D) := none
  err : Option Err := none

/-- **Show the committed values** after a step of the machine, with the renderer `r` in the node `p`: the first time the template is
    mounted; later it is updated if the values changed (sec-commitbatch). -/
def shown (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) (m : Mounted M) (a : M.S) : Mounted M := match M.dom a with
  | none => { m with a := a }
  | some d => match m.i with
    | none =>
      let o := (mount P t r d p anchor m.w).2
      { a := a, w := o.w, i := some o.i, err := o.err }
    | some i => if M.dom a = M.dom m.a ∨ m.err ≠ none then { m with a := a } else
        let o := upd P i r d m.w
        { a := a, w := o.w, i := some o.i, err := o.err }

/-- **`mount` of a component with `await` expressions**: the root content is inserted when the first batch commits. -/
def amount (M : Machine D) (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) (w : World) : Mounted M :=
  shown P t r p anchor { a := M.init, w := w } M.init

/-- Inputs of the machine, one after the other, each with the update of the content. -/
def runs (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) : List M.E → Mounted M → Mounted M
  | [], m => m
  | e :: es, m => runs P t r p anchor es (shown P t r p anchor m (M.step m.a e))

/-- A run from the mount on. -/
def run (M : Machine D) (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) (w : World) (es : List M.E) : Mounted M :=
  runs P t r p anchor es (amount M P t r p anchor w)

/-! ### The commits are a mount and updates -/

/-- The content `m` is that of one mount and the updates `l` after it, and its last scope is what the machine shows; or nothing is shown, and no
    renderer was used. -/
def IsLife (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) (w : World) (m : Mounted M) : Prop :=
  (M.dom m.a = none ∧ m.i = none ∧ m.w = w ∧ m.err = none) ∨
    ∃ d l, (M.dom m.a).isSome ∧ m.w = (life P t r d p anchor l w).w ∧ m.i = some (life P t r d p anchor l w).i ∧
      m.err = (life P t r d p anchor l w).err ∧ (m.err = none → M.dom m.a = some (last d l))

theorem ups_snoc (P : Answers) (r : Rd) (σ : D) : ∀ (l : List D) (i : Inst D) (w : World), (ups P r l i w).err = none →
    ups P r (l ++ [σ]) i w = upd P (ups P r l i w).i r σ (ups P r l i w).w
  | [], i, w, _ => by
    simp only [List.nil_append, ups]
    rcases upd P i r σ w with ⟨w', i', _ | e⟩ <;> rfl
  | σ' :: l, i, w, h => by
    simp only [List.cons_append, ups] at h ⊢
    cases e : (upd P i r σ' w).err with
    | some e' => rw [e] at h; cases h
    | none => rw [e] at h; exact ups_snoc P r σ l _ _ h

theorem life_snoc (P : Answers) (t : Tm D) (r : Rd) (d σ : D) (p : Nat) (anchor : Option Nat) (l : List D) (w : World)
    (h : (life P t r d p anchor l w).err = none) :
    life P t r d p anchor (l ++ [σ]) w = upd P (life P t r d p anchor l w).i r σ (life P t r d p anchor l w).w := by
  unfold life at h ⊢
  dsimp only at h ⊢
  cases e : (mount P t r d p anchor w).2.err with
  | some e' => rw [e] at h; cases h
  | none => rw [e] at h; exact ups_snoc P r σ l _ _ h

theorem life_nil (P : Answers) (t : Tm D) (r : Rd) (d : D) (p : Nat) (anchor : Option Nat) (w : World) :
    life P t r d p anchor [] w = (mount P t r d p anchor w).2 := by
  unfold life
  dsimp only
  rcases (mount P t r d p anchor w).2 with ⟨w', i', _ | e⟩ <;> rfl

/-- The first time. -/
theorem shown_first {P : Answers} {t : Tm D} {r : Rd} {p : Nat} {anchor : Option Nat} {w : World} {m : Mounted M} (h1 : m.i = none) (h2 : m.w = w)
    (h3 : m.err = none) (a : M.S) : IsLife P t r p anchor w (shown P t r p anchor m a) := by
  unfold shown
  cases e : M.dom a with
  | none => exact .inl ⟨e, h1, h2, h3⟩
  | some d =>
    rw [h1]
    dsimp only
    refine .inr ⟨d, [], by simp [e], ?_, ?_, ?_, fun _ => by simp [last, e]⟩ <;> rw [life_nil, h2]

theorem shown_life {P : Answers} {t : Tm D} {r : Rd} {p : Nat} {anchor : Option Nat} {w : World} {m : Mounted M} (h : IsLife P t r p anchor w m)
    (a : M.S) (ha : (M.dom m.a).isSome → (M.dom a).isSome) : IsLife P t r p anchor w (shown P t r p anchor m a) := by
  rcases h with ⟨_, h2, h3, h4⟩ | ⟨d, l, h1, h2, h3, h4, h5⟩
  · exact shown_first h2 h3 h4 a
  · have ha := ha h1
    unfold shown
    cases e : M.dom a with
    | none => rw [e] at ha; cases ha
    | some d' =>
      rw [h3]
      dsimp only
      split
      · rename_i hc
        refine .inr ⟨d, l, by simp [e], h2, rfl, h4, fun he => ?_⟩
        rcases hc with hc | hc
        · exact e.trans (hc.trans (h5 he))
        · exact absurd he hc
      · rename_i hc
        have he : m.err = none := Decidable.byContradiction fun h => hc (.inr h)
        have hs := life_snoc P t r d d' p anchor l w (by rw [← h4]; exact he)
        rw [h2]
        refine .inr ⟨d, l ++ [d'], by simp [e], ?_, ?_, ?_, fun _ => by simp [last, e]⟩ <;> rw [hs]

theorem runs_life {P : Answers} {t : Tm D} {r : Rd} {p : Nat} {anchor : Option Nat} {w : World} :
    ∀ (es : List M.E) (m : Mounted M), IsLife P t r p anchor w m → IsLife P t r p anchor w (runs P t r p anchor es m)
  | [], _, h => h
  | e :: es, m, h => runs_life es _ (shown_life h _ (M.stays m.a e))

theorem shown_a (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) (m : Mounted M) (a : M.S) : (shown P t r p anchor m a).a = a := by
  unfold shown
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem runs_a (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) :
    ∀ (es : List M.E) (m : Mounted M), (runs P t r p anchor es m).a = M.exec m.a es
  | [], _ => rfl
  | e :: es, m => by unfold runs Machine.exec; rw [runs_a P t r p anchor es, shown_a]

/-- **The renderers do not matter for the batches**: when they commit, and with which values. -/
theorem run_a (M : Machine D) (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) (w : World) (es : List M.E) :
    (run M P t r p anchor w es).a = M.exec M.init es := by
  unfold run amount
  rw [runs_a, shown_a]

/-- **A run is one mount and the updates of its commits.** -/
theorem machine_life (M : Machine D) (P : Answers) (t : Tm D) (r : Rd) (p : Nat) (anchor : Option Nat) (w : World) (es : List M.E) :
    IsLife P t r p anchor w (run M P t r p anchor w es) :=
  runs_life es _ (shown_first rfl rfl rfl _)

/-- **The renderers hold what the machine shows**: before the first commit nothing is inserted and no renderer did anything; afterwards, unless
    the template throws, the content is that of the template (`Of`) for what is shown, in the stores of the renderers to which its parts belong
    (`Good`), and its nodes are the children of `p` before the anchor. -/
theorem machine_shows (M : Machine D) (P : Answers) (t : Tm D) {r : Rd} {p : Nat} {anchor : Option Nat} {w : World} {pre post : List Nat}
    (h : At w r p pre anchor post) (es : List M.E) :
    let m := run M P t r p anchor w es
    (M.dom (M.exec M.init es) = none → m.i = none ∧ m.w = w) ∧
      ∀ d, M.dom (M.exec M.init es) = some d → m.i.isSome ∧ (m.err = none → ∃ i, m.i = some i ∧ Of r t d i ∧ Good m.w.st r (some p) i ∧
        ∃ K x, w.st r p = some ⟨K, pre ++ (if anchor.isSome then [(anchored r p anchor w).1] else []) ++ post, x⟩ ∧
          m.w.st r p = some ⟨K, pre ++ (tops i ++ (anchored r p anchor w).1 :: post), x⟩) := by
  have hm := run_a M P t r p anchor w es
  have hl := machine_life M P t r p anchor w es
  refine ⟨fun hd => ?_, fun d' hd => ?_⟩
  · rcases hl with ⟨_, h2, h3, _⟩ | ⟨d, l, h1, _⟩
    · exact ⟨h2, h3⟩
    · rw [hm, hd] at h1; cases h1
  · rcases hl with ⟨h1, _⟩ | ⟨d, l, _, h2, h3, h4, h5⟩
    · rw [hm, hd] at h1; cases h1
    · refine ⟨by rw [h3]; rfl, fun he => ?_⟩
      have h6 := h5 he
      rw [hm, hd] at h6
      have h8 : last d l = d' := (Option.some.inj h6).symm
      have s := Pkg22CustomRenderers07.life_step P t d l h
      have o := Pkg22CustomRenderers07.life_of (r := r) (p := p) P t d l anchor w (h4.symm.trans he)
      refine ⟨_, h3, h8 ▸ o, by rw [h2]; exact s.good, ?_⟩
      · obtain ⟨g, _⟩ := h.reg (E := D)
        obtain ⟨K, x, e⟩ := g.ex
        have e2 := s.par
        rw [e] at e2
        refine ⟨K, x, ?_, by rw [h2, e2]; rfl⟩
        unfold At at h
        cases anchor with
        | some a =>
          obtain ⟨K', x', e'⟩ := h.ex
          have : w.st r p = some ⟨K, pre ++ (tops (.nil : Inst D) ++ a :: post), x⟩ := e
          rw [this]
          simp [anchored, tops]
        | none =>
          obtain ⟨h, rfl⟩ := h
          obtain ⟨K', x', e'⟩ := h.ex
          have hp := h.lt p (by simp)
          have h1 := Pkg22CustomRenderers07.app_at (w := w.new r Pkg22CustomRenderers07.cm) (r := r) (p := p) (c := w.next) (L := pre) (K := K') (o := x')
            (Kc := Pkg22CustomRenderers07.cm.kind) (Lc := [])
            (by rw [Pkg22CustomRenderers07.new_at]; simp) (by rw [Pkg22CustomRenderers07.new_at]; simp [Nat.ne_of_lt hp, e']) (Ne.symm (Nat.ne_of_lt hp))
          have h2 := h1 r p
          simp only [Nat.ne_of_lt hp, and_false, ite_false, and_self, ite_true] at h2
          have h3 : ((w.new r Pkg22CustomRenderers07.cm).app r p w.next).st r p = _ := e
          rw [h2] at h3
          obtain ⟨rfl, _, rfl⟩ := Rec.mk.inj (Option.some.inj h3)
          simp [e']

/-- Two runs with the same batches, with the template `t` and with its copy in the DOM: nothing is shown in both, or both are lives of the same
    scopes. -/
def Both (P P0 : Answers) (t : Tm D) (r : Rd) (p p0 : Nat) (anchor anchor0 : Option Nat) (w w0 : World) (m d : Mounted M) : Prop :=
  m.a = d.a ∧ ((M.dom m.a = none ∧ m.i = none ∧ d.i = none ∧ m.w = w ∧ d.w = w0 ∧ m.err = none ∧ d.err = none) ∨
    ∃ x l, (M.dom m.a).isSome ∧
      (m.w = (life P t r x p anchor l w).w ∧ m.i = some (life P t r x p anchor l w).i ∧ m.err = (life P t r x p anchor l w).err) ∧
      let u := own .dom t
      d.w = (life P0 u .dom x p0 anchor0 l w0).w ∧ d.i = some (life P0 u .dom x p0 anchor0 l w0).i ∧ d.err = (life P0 u .dom x p0 anchor0 l w0).err)

section
variable {P P0 : Answers} {r : Rd} {t : Tm D} {p p0 : Nat} {anchor anchor0 : Option Nat} {w w0 : World}

theorem both_err (hP : Connects P) (hP0 : Connects P0) (hl : Linked r t) {m d : Mounted M} (h : Both P P0 t r p p0 anchor anchor0 w w0 m d) :
    m.err = d.err ∧ m.i.map look = d.i.map look := by
  rcases h with ⟨_, ⟨_, h1, h2, _, _, h3, h4⟩ | ⟨x, l, _, ⟨_, a2, a3⟩, _, b2, b3⟩⟩
  · rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩
  · have := life_in_place hP hP0 .dom hl x l p p0 anchor anchor0 w w0
    rw [a2, a3, b2, b3]
    exact ⟨this.2, congrArg some this.1⟩

theorem both_first (a : M.S) {m d : Mounted M}
    (h : m.i = none ∧ d.i = none ∧ m.w = w ∧ d.w = w0 ∧ m.err = none ∧ d.err = none) :
    Both P P0 t r p p0 anchor anchor0 w w0 (shown P t r p anchor m a) (shown P0 (own .dom t) .dom p0 anchor0 d a) := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [shown_a, shown_a], ?_⟩
  rw [shown_a]
  unfold shown
  cases e : M.dom a with
  | none => exact .inl ⟨rfl, h2, h3, h4, h5, h6, h7⟩
  | some x =>
    rw [h2, h3, h4, h5]
    exact .inr ⟨x, [], rfl, by rw [life_nil]; exact ⟨rfl, rfl, rfl⟩, by dsimp only; rw [life_nil]; exact ⟨rfl, rfl, rfl⟩⟩

theorem both_shown (hP : Connects P) (hP0 : Connects P0) (hl : Linked r t) {m d : Mounted M} (h : Both P P0 t r p p0 anchor anchor0 w w0 m d)
    (a : M.S) (ha : (M.dom m.a).isSome → (M.dom a).isSome) :
    Both P P0 t r p p0 anchor anchor0 w w0 (shown P t r p anchor m a) (shown P0 (own .dom t) .dom p0 anchor0 d a) := by
  have herr := (both_err hP hP0 hl h).1
  refine ⟨by rw [shown_a, shown_a], ?_⟩
  rw [shown_a]
  unfold shown
  rcases h with ⟨h0, ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨x, l, h1, ⟨a1, a2, a3⟩, b1, b2, b3⟩⟩
  · cases e : M.dom a with
    | none => exact .inl ⟨rfl, h2, h3, h4, h5, h6, h7⟩
    | some x =>
      rw [h2, h3, h4, h5]
      exact .inr ⟨x, [], rfl, by rw [life_nil]; exact ⟨rfl, rfl, rfl⟩, by dsimp only; rw [life_nil]; exact ⟨rfl, rfl, rfl⟩⟩
  · have ha := ha h1
    cases e : M.dom a with
    | none => rw [e] at ha; cases ha
    | some y =>
      rw [a2, b2]
      dsimp only
      rw [← h0, ← herr]
      split
      · exact .inr ⟨x, l, rfl, ⟨a1, rfl, a3⟩, b1, rfl, herr.trans b3⟩
      · rename_i hc
        have he : m.err = none := Decidable.byContradiction fun h => hc (.inr h)
        have s1 := life_snoc P t r x y p anchor l w (by rw [← a3]; exact he)
        have s2 := life_snoc P0 (own .dom t) .dom x y p0 anchor0 l w0 (by rw [← b3, ← herr]; exact he)
        rw [a1, b1]
        exact .inr ⟨x, l ++ [y], rfl, by rw [s1]; exact ⟨rfl, rfl, rfl⟩, by dsimp only; rw [s2]; exact ⟨rfl, rfl, rfl⟩⟩

theorem both_runs (hP : Connects P) (hP0 : Connects P0) (hl : Linked r t) : ∀ (es : List M.E) (m d : Mounted M),
    Both P P0 t r p p0 anchor anchor0 w w0 m d →
      Both P P0 t r p p0 anchor anchor0 w w0 (runs P t r p anchor es m) (runs P0 (own .dom t) .dom p0 anchor0 es d)
  | [], _, _, h => h
  | e :: es, m, d, h => by
    have k := both_shown hP hP0 hl h (M.step m.a e) (M.stays m.a e)
    unfold runs
    rw [← h.1]
    exact both_runs hP hP0 hl es _ _ k

end

/-- **The content is the same as in the DOM, for every machine**: for the same inputs the same batches are committed at the same time, and the content is
    the same but for its nodes and crossings (`look`), also when the template throws. -/
theorem machine_as_dom (M : Machine D) {P P0 : Answers} (hP : Connects P) (hP0 : Connects P0) {r : Rd} {t : Tm D} (hl : Linked r t)
    (p p0 : Nat) (anchor anchor0 : Option Nat) (w w0 : World) (es : List M.E) :
    let m := run M P t r p anchor w es
    let d := run M P0 (own .dom t) .dom p0 anchor0 w0 es
    m.a = d.a ∧ m.err = d.err ∧ m.i.map look = d.i.map look := by
  have k := both_runs hP hP0 hl es _ _ (both_first M.init (m := { a := M.init, w := w }) (d := { a := M.init, w := w0 }) (p := p) (p0 := p0) (anchor := anchor)
    (anchor0 := anchor0) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact ⟨k.1, both_err hP hP0 hl k⟩

end machine

/-! ## The machine of `SvelteAsync` -/

open SvelteAsync (App St Event step init Reach render)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- What the template of a component reads: the committed values of its signals and `await` expressions. -/
abbrev Dom (V : Type) := List (Option V)

/-- Committed content stays inserted. -/
theorem dom_stays (A : App V) (st : St V) (e : Event V) (h : st.dom.isSome) : (step A st e).dom.isSome := by
  cases h1 : (step A st e).dom with
  | some d => rfl
  | none =>
    obtain ⟨_, _, h2, _⟩ := SvelteAsync.quiet_step A e st
    dsimp only at h2
    rw [h1] at h2
    rcases h2 with h2 | h2
    · rw [← h2] at h; cases h
    · cases h2

/-- The batches of `SvelteAsync`: the inputs are updates of state, forks, and promises that settle. -/
def batches (A : App V) : Machine (Dom V) where
  S := St V
  E := Event V
  init := init A
  step := step A
  dom := St.dom
  stays := dom_stays A

theorem exec_batches (A : App V) : ∀ (es : List (Event V)) (st : St V), (batches A).exec st es = SvelteAsync.exec A st es
  | [], _ => rfl
  | e :: es, st => exec_batches A es (step A st e)

theorem exec_reach (A : App V) : ∀ (es : List (Event V)) (st : St V), Reach A st → Reach A (SvelteAsync.exec A st es)
  | [], _, h => h
  | e :: es, _, h => exec_reach A es _ (.step e h)

/-! ## renderer.construct.async -/

/-- **`await` expressions work with every renderer** (renderer.construct.async). For every component, order of updates and order in which
    promises settle, mounted with the renderer `r` at the end of a node `p` or before an anchor, and with components of any renderers in its
    template:

    * before the first commit nothing is inserted, and no renderer has done anything;
    * afterwards, unless the template throws, the content is that of the template (`Of`) for the committed values, in the stores of the renderers to
      which its parts belong (`Good`), and its nodes are the children of `p` before the anchor. These values are those of the committed state: no value
      is shown of a batch that still waits, and every `await` expression has a value that was computed from the values shown. -/
theorem async_shows (A : App V) (hA : A.variant = .model) (P : Answers) (t : Tm (Dom V)) {r : Rd} {p : Nat} {anchor : Option Nat} {w : World} {pre post : List Nat}
    (h : At w r p pre anchor post) (es : List (Event V)) :
    let m := run (batches A) P t r p anchor w es
    let a := SvelteAsync.exec A (init A) es
    m.a = a ∧ (a.dom = none → m.i = none ∧ m.w = w) ∧
      (a.dom ≠ none → m.err = none → ∃ i, m.i = some i ∧ Of r t (render A a) i ∧ Good m.w.st r (some p) i ∧
        (∃ K x, w.st r p = some ⟨K, pre ++ (if anchor.isSome then [(anchored r p anchor w).1] else []) ++ post, x⟩ ∧
          m.w.st r p = some ⟨K, pre ++ (tops i ++ (anchored r p anchor w).1 :: post), x⟩) ∧
        ∀ j < A.nA, ∃ c, a.shown j = some c ∧ c.req = (A.areq j).eval (SvelteAsync.ov A (SvelteAsync.sigma A a))) := by
  have hr := exec_reach A es _ (.init)
  have hx := exec_batches A es (init A)
  obtain ⟨h1, h2⟩ := machine_shows (batches A) P t h es
  dsimp only
  refine ⟨(run_a (batches A) P t r p anchor w es).trans hx, fun hd => h1 ((congrArg St.dom hx).trans hd), fun hd he => ?_⟩
  have h3 : (SvelteAsync.exec A (init A) es).dom = some (render A (SvelteAsync.exec A (init A) es)) := (SvelteAsync.no_torn_reads A hA hr).1.resolve_left hd
  obtain ⟨i, a1, a2, a3, a4⟩ := (h2 _ ((congrArg St.dom hx).trans h3)).2 he
  refine ⟨i, a1, a2, a3, a4, fun j hj => ?_⟩
  obtain ⟨c, hc⟩ := SvelteAsync.root_waits A hA hr hd j hj
  exact ⟨c, hc, ((SvelteAsync.no_torn_reads A hA hr).2 j c hc).2.2⟩

/-! ## The end of the waiting -/

/-- Something is inserted, or a batch that is not a fork is left, which is going to insert it. -/
def Coming (st : St V) : Prop := st.dom.isSome ∨ ∃ b ∈ st.bs, b.fork = false

theorem startJ_fork (A : App V) (shown : Nat → Option (SvelteAsync.Shown V)) (ot o : SvelteReactivity.Sig → V) (b : SvelteAsync.Batch V) (j : Nat) :
    (SvelteAsync.startJ A shown ot o b j).1.fork = b.fork := by
  unfold SvelteAsync.startJ
  split
  · split <;> rfl
  · rfl

theorem revalJ_fork (A : App V) (shown : Nat → Option (SvelteAsync.Shown V)) (ot o : SvelteReactivity.Sig → V) (b : SvelteAsync.Batch V) (j : Nat) :
    (SvelteAsync.revalJ A shown ot o b j).1.fork = b.fork := by
  unfold SvelteAsync.revalJ
  split
  · split <;> rfl
  · exact startJ_fork ..

theorem revalB_fork (A : App V) (st : St V) (b : SvelteAsync.Batch V) : (SvelteAsync.revalB A st b).1.fork = b.fork := by
  unfold SvelteAsync.revalB
  dsimp only
  generalize (List.range A.nA) = l
  suffices h : ∀ acc : SvelteAsync.Batch V × List SvelteAsync.Ev, (l.foldl (fun acc j =>
      ((SvelteAsync.revalJ A st.shown (SvelteAsync.ov A (SvelteAsync.ownView A st b)) (SvelteAsync.ov A (SvelteAsync.view A st b)) acc.1 j).1,
        acc.2 ++ (SvelteAsync.revalJ A st.shown (SvelteAsync.ov A (SvelteAsync.ownView A st b)) (SvelteAsync.ov A (SvelteAsync.view A st b)) acc.1 j).2)) acc).1.fork = acc.1.fork from h (b, [])
  induction l with
  | nil => intro acc; rfl
  | cons j l ih => intro acc; exact (ih _).trans (revalJ_fork ..)

theorem revalAll_coming (A : App V) {st : St V} (h : Coming st) : Coming (SvelteAsync.revalAll A st) := by
  rcases h with h | ⟨b, hb, hf⟩
  · exact .inl h
  · exact .inr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩, (revalB_fork A st b).trans hf⟩

theorem advance_coming {A : App V} (hA : A.variant = .model) {st : St V} (c : SvelteAsync.Batch V) : Coming (SvelteAsync.advance A st c) := by
  unfold SvelteAsync.advance
  rw [hA]
  dsimp only
  split
  · rename_i a ha
    refine revalAll_coming A (.inr ?_)
    have h1 := List.mem_filter.mp (List.mem_of_getLast? ha)
    have h2 := h1.2
    simp only [SvelteAsync.earlierInter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    refine ⟨SvelteAsync.mergeInto a c, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨h1.1, ?_⟩, by simp⟩, ?_⟩
    · have : a.id ≠ c.id := by omega
      simpa using this
    · show a.fork = false
      simp_all
  · exact revalAll_coming A (.inl rfl)

theorem stab_coming {A : App V} (hA : A.variant = .model) : ∀ (n : Nat) {st : St V}, Coming st → Coming (SvelteAsync.stab A n st)
  | 0, _, h => h
  | n + 1, st, h => by
    unfold SvelteAsync.stab
    split
    · exact h
    · exact stab_coming hA n (advance_coming hA _)

theorem pre_coming {st : St V} (hi : (st.bs.map (·.id)).Nodup) (e : Event V) (h : Coming st) : Coming (SvelteAsync.pre st e) := by
  rcases h with h | ⟨b, hb, hf⟩
  · left
    cases e with
    | resolve => exact h
    | _ => simp only [SvelteAsync.pre]; split <;> exact h
  · right
    cases e with
    | update t ws =>
      simp only [SvelteAsync.pre]
      split
      · exact ⟨b, List.mem_append_left _ hb, hf⟩
      · exact ⟨b, hb, hf⟩
    | fork t ws =>
      simp only [SvelteAsync.pre]
      split
      · exact ⟨b, List.mem_append_left _ hb, hf⟩
      · exact ⟨b, hb, hf⟩
    | commitFork t =>
      simp only [SvelteAsync.pre]
      split
      · refine ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
        split
        · rfl
        · exact hf
      · exact ⟨b, hb, hf⟩
    | discard t =>
      simp only [SvelteAsync.pre]
      split
      · rename_i f h1
        have h2 := List.mem_of_find?_eq_some h1
        have h3 := List.find?_some h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        refine ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, hf⟩
        simp only [decide_eq_true_eq]
        intro h4
        have := SvelteAsync.nodup_id_eq hi hb h2 (h4.trans h3.2.symm)
        rw [this, h3.1] at hf
        cases hf
      · exact ⟨b, hb, hf⟩
    | resolve r v => exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, hf⟩

theorem reach_coming {A : App V} (hA : A.variant = .model) {st : St V} (h : Reach A st) : Coming st := by
  induction h with
  | init =>
    refine stab_coming hA _ (revalAll_coming A (.inr ⟨SvelteAsync.newBatch 0 [] false, ?_, rfl⟩))
    simp [SvelteAsync.pre, SvelteAsync.addBatch, St.empty]
  | step e h ih => exact stab_coming hA _ (revalAll_coming A (pre_coming (SvelteAsync.reach_inv A hA h).1.ids e ih))

/-- **When all promises are settled the content is inserted and current** (renderer.construct.async): whatever the updates were and in
    which order the promises settled, the content is that of the template for the state in which every source has the value of the write to it by the
    latest batch, or its initial value. So the waiting ends. -/
theorem async_settled (A : App V) (hA : A.variant = .model) (P : Answers) (t : Tm (Dom V)) {r : Rd} {p : Nat} {anchor : Option Nat} {w : World} {pre post : List Nat}
    (h : At w r p pre anchor post) (es : List (Event V)) :
    let m := run (batches A) P t r p anchor w es
    let a := SvelteAsync.exec A (init A) es
    (∀ b ∈ a.bs, ∀ x ∈ b.runs, x.out.isSome) →
      a.dom ≠ none ∧ m.i.isSome ∧ (m.err = none → ∃ i, m.i = some i ∧ Of r t (render A a) i ∧ Good m.w.st r (some p) i) ∧
        ∀ i, ((∀ x ∈ a.hist, x.src ≠ i) ∧ SvelteAsync.sigma A a i = A.init i) ∨
          ∃ x ∈ a.hist, x.src = i ∧ SvelteAsync.sigma A a i = x.val ∧ ∀ y ∈ a.hist, y.src = i → y.bid ≤ x.bid := by
  intro m a hs
  have hr := exec_reach A es _ (.init)
  obtain ⟨h1, h2⟩ := SvelteAsync.no_lost_updates A hA hr hs
  have hd : a.dom ≠ none := by
    rcases reach_coming hA hr with h3 | ⟨b, hb, hf⟩
    · intro h4
      rw [show (SvelteAsync.exec A (init A) es).dom = none from h4] at h3
      cases h3
    · rw [h1 b hb] at hf; cases hf
  obtain ⟨_, _, h5⟩ := async_shows A hA P t h es
  refine ⟨hd, ?_, fun he => ?_, h2⟩
  · obtain ⟨_, h6⟩ := machine_shows (batches A) P t h es
    obtain ⟨d, h7⟩ := Option.ne_none_iff_exists'.mp hd
    exact (h6 d ((congrArg St.dom (exec_batches A es (init A))).trans h7)).1
  · obtain ⟨i, h6, h7, h8, _⟩ := h5 hd he
    exact ⟨i, h6, h7, h8⟩

/-- **A custom renderer component with `await` expressions shows what a DOM component shows** (renderer.construct.async): for the same updates and
    promises, the same batches are committed at the same time, and the content is the same but for its nodes and crossings (`look`), also when
    the template throws. -/
theorem async_as_dom (A : App V) {P P0 : Answers} (hP : Connects P) (hP0 : Connects P0) {r : Rd} {t : Tm (Dom V)} (hl : Linked r t)
    (p p0 : Nat) (anchor anchor0 : Option Nat) (w w0 : World) (es : List (Event V)) :
    let m := run (batches A) P t r p anchor w es
    let d := run (batches A) P0 (own .dom t) .dom p0 anchor0 w0 es
    m.a = d.a ∧ m.err = d.err ∧ m.i.map look = d.i.map look :=
  machine_as_dom (batches A) hP hP0 hl p p0 anchor anchor0 w w0 es

end SvelteElements.Pkg22CustomRenderers10.Async
