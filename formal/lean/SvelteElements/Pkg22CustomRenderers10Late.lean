/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": `await` expressions in content that an update creates, such as that of an if block
  (renderer.construct.async).

  `Late`: every `await` expression has a condition; it exists while the condition holds. A batch evaluates the expressions that it creates
  and those whose request changed, and commits when all of them are settled, with all of its writes. Here batches do not overlap: an update during a batch is
  no input of this machine (the machine of `SvelteAsync` has overlapping batches). `late` is this as a `Machine`, so that `machine_shows` and
  `machine_as_dom` hold; `late_shows` says which values are shown, and `late_settled` that the waiting ends.
-/
import SvelteElements.Pkg22CustomRenderers10Async

namespace SvelteElements.Pkg22CustomRenderers10.Async

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Answers Tm Of Good At Connects look own Linked)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-- A component with `n` `await` expressions: `on j` is whether the content with the expression `j` exists, `req j` the argument of its call, both for the
    values of the sources; the template shows sources (`inl`) and results (`inr`). -/
structure Late (V : Type) where
  init : Nat → V
  n : Nat
  on : Nat → (Nat → V) → Bool
  req : Nat → (Nat → V) → V
  nodes : List (Nat ⊕ Nat)

/-- What a batch knows of an `await` expression: nothing, when it does not exist; or its request, and the result when it is settled. -/
abbrev Got (V : Type) := Option (V × Option V)

/-- The committed sources and results, whether a batch was committed, and the batch that waits, with its sources and results. -/
structure Late.S (V : Type) where
  σ : Nat → V
  got : Nat → Got V
  live : Bool
  wait : Option ((Nat → V) × (Nat → Got V))

inductive Late.E (V : Type) where
  | update (ws : List (Nat × V))
  | resolve (j : Nat) (v : V)

/-- Evaluate the expressions for new sources: one with the same request keeps its result, one that does not exist any more loses it. -/
def Late.eval (A : Late V) (old : Nat → Got V) (σ : Nat → V) (j : Nat) : Got V :=
  if A.on j σ then match old j with
    | some (q, v) => if q = A.req j σ then some (q, v) else some (A.req j σ, none)
    | none => some (A.req j σ, none)
  else none

/-- Whether nothing is pending. -/
def Late.ready (A : Late V) (got : Nat → Got V) : Bool := (List.range A.n).all fun j => match got j with
  | some (_, none) => false
  | _ => true

/-- Commit a batch, or let it wait. -/
def Late.settle (A : Late V) (s : Late.S V) (σ : Nat → V) (got : Nat → Got V) : Late.S V :=
  if A.ready got then ⟨σ, got, true, none⟩ else { s with wait := some (σ, got) }

def Late.start (A : Late V) : Late.S V := A.settle ⟨A.init, fun _ => none, false, none⟩ A.init (A.eval (fun _ => none) A.init)

def Late.step (A : Late V) (s : Late.S V) : Late.E V → Late.S V
  | .update ws => match s.wait with
    | some _ => s
    | none => let σ := fun i => (ws.reverse.lookup i).getD (s.σ i); A.settle s σ (A.eval s.got σ)
  | .resolve j v => match s.wait with
    | none => s
    | some (σ, got) => A.settle s σ fun k => if k = j then match got k with
        | some (q, none) => some (q, some v)
        | x => x
      else got k

/-- The values of the nodes. -/
def Late.view (A : Late V) (s : Late.S V) : Dom V := A.nodes.map fun
  | .inl i => some (s.σ i)
  | .inr j => (s.got j).bind (·.2)

theorem settle_live (A : Late V) (s : Late.S V) (σ : Nat → V) (got : Nat → Got V) (h : s.live = true) : (A.settle s σ got).live = true := by
  unfold Late.settle
  split
  · rfl
  · exact h

/-- The machine. -/
def late (A : Late V) : Machine (Dom V) where
  S := Late.S V
  E := Late.E V
  init := A.start
  step := A.step
  dom s := if s.live then some (A.view s) else none
  stays s e h := by
    have h : s.live = true := by
      cases hl : s.live with
      | true => rfl
      | false => simp [hl] at h
    have : (A.step s e).live = true := by
      cases e with
      | update ws => unfold Late.step; dsimp only; split <;> first | exact h | exact settle_live A s _ _ h
      | resolve j v => unfold Late.step; dsimp only; split <;> first | exact h | exact settle_live A s _ _ h
    simp [this]

/-- The results are those of the expressions that exist, for the requests of these sources. -/
def Fits (A : Late V) (σ : Nat → V) (got : Nat → Got V) : Prop :=
  ∀ j, (A.on j σ = false → got j = none) ∧ (A.on j σ = true → ∃ v, got j = some (A.req j σ, v))

/-- The invariant of the machine. -/
structure LateOk (A : Late V) (s : Late.S V) : Prop where
  shown : s.live = true → Fits A s.σ s.got ∧ A.ready s.got = true
  waits : ∀ σ got, s.wait = some (σ, got) → Fits A σ got ∧ A.ready got = false
  comes : s.wait = none → s.live = true

theorem eval_fits (A : Late V) (old : Nat → Got V) (σ : Nat → V) : Fits A σ (A.eval old σ) := by
  intro j
  unfold Late.eval
  constructor
  · intro h
    simp [h]
  · intro h
    rw [ite_eq_left h]
    split
    · split
      · rename_i q v _ hq
        exact ⟨v, by rw [hq]⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem settle_ok {A : Late V} {s : Late.S V} {σ : Nat → V} {got : Nat → Got V} (h : Fits A σ got)
    (hs : s.live = true → Fits A s.σ s.got ∧ A.ready s.got = true) : LateOk A (A.settle s σ got) := by
  unfold Late.settle
  split
  · rename_i hr
    exact ⟨fun _ => ⟨h, hr⟩, fun _ _ h => (nomatch h), fun _ => rfl⟩
  · rename_i hr
    refine ⟨hs, fun σ' got' h' => ?_, fun h => by cases h⟩
    cases h'
    exact ⟨h, by simpa using hr⟩

theorem step_ok {A : Late V} {s : Late.S V} (e : Late.E V) (h : LateOk A s) : LateOk A (A.step s e) := by
  cases e with
  | update ws =>
    unfold Late.step
    dsimp only
    split
    · exact h
    · exact settle_ok (eval_fits A _ _) h.shown
  | resolve j v =>
    unfold Late.step
    dsimp only
    split
    · exact h
    · rename_i σ got hw
      refine settle_ok (fun k => ?_) h.shown
      obtain ⟨h1, h2⟩ := (h.waits σ got hw).1 k
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rw [h1 hk]; split <;> rfl
      · obtain ⟨u, hu⟩ := h2 hk
        rw [hu]
        split
        · cases u <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩

theorem late_ok (A : Late V) (es : List (Late.E V)) : LateOk A ((late A).exec (late A).init es) := by
  have h : ∀ (es : List (Late.E V)) (s : Late.S V), LateOk A s → LateOk A ((late A).exec s es) := by
    intro es
    induction es with
    | nil => intro s h; exact h
    | cons e es ih => intro s h; exact ih _ (step_ok e h)
  exact h es _ (settle_ok (eval_fits A _ _) fun h => by cases h)

theorem ready_got {A : Late V} {got : Nat → Got V} (h : A.ready got = true) {j : Nat} (hj : j < A.n) {q : V} {v : Option V} (hg : got j = some (q, v)) :
    ∃ u, v = some u := by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  rw [hg] at this
  cases v with
  | none => cases this
  | some u => exact ⟨u, rfl⟩

/-- **`await` expressions in content that an update creates work with every renderer** (renderer.construct.async). For any component, renderers in its
    template, and order of updates and settling promises: once something is shown, and unless the template throws, the content is that of the template for
    the committed values, in the stores of the renderers to which its parts belong. Every `await` expression whose content exists for these
    values has a result, that of the request for these values; those whose content does not exist have none. -/
theorem late_shows (A : Late V) (P : Answers) (t : Tm (Dom V)) {r : Rd} {p : Nat} {anchor : Option Nat} {w : World} {pre post : List Nat}
    (h : At w r p pre anchor post) (es : List (Late.E V)) :
    let m := run (late A) P t r p anchor w es
    let s := (late A).exec (late A).init es
    (s.live = false → m.i = none ∧ m.w = w) ∧
      (s.live = true → m.i.isSome ∧ (m.err = none → ∃ i, m.i = some i ∧ Of r t (A.view s) i ∧ Good m.w.st r (some p) i) ∧
        ∀ j < A.n, (A.on j s.σ = false → s.got j = none) ∧ (A.on j s.σ = true → ∃ v, s.got j = some (A.req j s.σ, some v))) := by
  have ho := late_ok A es
  obtain ⟨h1, h2⟩ := machine_shows (late A) P t h es
  dsimp only
  refine ⟨fun hl => h1 (by show (if _ then _ else _) = _; rw [hl]; rfl), fun hl => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (A.view ((late A).exec (late A).init es)) (by show (if _ then _ else _) = _; rw [ite_eq_left hl])
  refine ⟨h3, fun he => ?_, fun j hj => ?_⟩
  · obtain ⟨i, a1, a2, a3, _⟩ := h4 he
    exact ⟨i, a1, a2, a3⟩
  · obtain ⟨⟨f, r⟩⟩ := And.intro (ho.shown hl) trivial
    refine ⟨(f j).1, fun hj' => ?_⟩
    obtain ⟨v, hv⟩ := (f j).2 hj'
    obtain ⟨u, rfl⟩ := ready_got r hj hv
    exact ⟨u, hv⟩

/-- **The waiting ends**: while a batch waits, an expression that exists for its sources is pending; and without a waiting batch the content is
    inserted. -/
theorem late_settled (A : Late V) (es : List (Late.E V)) :
    let s := (late A).exec (late A).init es
    (∀ σ got, s.wait = some (σ, got) → ∃ j < A.n, A.on j σ = true ∧ got j = some (A.req j σ, none)) ∧ (s.wait = none → s.live = true) := by
  have ho := late_ok A es
  refine ⟨fun σ got hw => ?_, ho.comes⟩
  obtain ⟨f, r⟩ := ho.waits σ got hw
  obtain ⟨j, hj, hn⟩ := List.all_eq_false.mp r
  refine ⟨j, List.mem_range.mp hj, ?_⟩
  cases hon : A.on j σ with
  | false => rw [(f j).1 hon] at hn; simp at hn
  | true =>
    obtain ⟨v, hv⟩ := (f j).2 hon
    rw [hv] at hn
    cases v with
    | none => exact ⟨rfl, hv⟩
    | some u => simp at hn

/-- **The same content as in the DOM, at the same time**, also with `await` expressions in content that an update creates. -/
theorem late_as_dom (A : Late V) {P P0 : Answers} (hP : Connects P) (hP0 : Connects P0) {r : Rd} {t : Tm (Dom V)} (hl : Linked r t)
    (p p0 : Nat) (anchor anchor0 : Option Nat) (w w0 : World) (es : List (Late.E V)) :
    let m := run (late A) P t r p anchor w es
    let d := run (late A) P0 (own .dom t) .dom p0 anchor0 w0 es
    m.a = d.a ∧ m.err = d.err ∧ m.i.map look = d.i.map look :=
  machine_as_dom (late A) hP hP0 hl p p0 anchor anchor0 w w0 es

end SvelteElements.Pkg22CustomRenderers10.Async
