/-
  Annex D.12 (SvelteElements), package "00-front-20": what the program of a legacy component does
  (conformance.profile.legacy), from the source text to the DOM.

  * `legacy_program`: when DetermineComponentMode returns legacy for an accepted component that `lower`
    reads, the program is the machine of Annex B on that component.
  * `statements_mount`, `statements_step`, `statement_runs_iff`: its reactive statements run in the order of
    OrderReactiveStatements, which exists because the compiler accepted the source text.
  * `template_mount`, `template_step`, `template_invalidated`: what the template shows.

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg00Front20Accept
import SvelteElements.Pkg00Front20Flush

namespace SvelteElements.Pkg00Front20

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteElements.Pkg00Front12 (Source Outcome)
open SvelteElements.Pkg00Front07 (LegacyMode)
open SvelteStatic.Pkg01SourceText01 (Ready)
open SvelteLegacy (RStmt orderReactiveStatements order_perm order_good flush initial
  length_le_of_nodup_subset)
open SvelteLegacy.Pkg91AnnexBLegacy04

variable {s : Source} {c : Component} {k : Comp}

/-- `s` is a source text that the compiler accepts, `c` its component, for which
    DetermineComponentMode returns legacy (the condition of conformance.profile.legacy), and `k` what
    `lower` reads. -/
structure Legacy (s : Source) (c : Component) (k : Comp) : Prop where
  ok : s.Ok
  component : s.component = some c
  accepted : s.compile = .accepted
  ready : Ready s.facts.u.groups s.facts.u.syntax s.facts.u.static c
  mode : LegacyMode s.facts.u c
  lowered : lower s.facts.u c = some k

/-- **A component in legacy mode is compiled to the machine of Annex B** (conformance.profile.legacy),
    on the component as it is written: with its props, its reactive statements and its legacy state. -/
theorem legacy_program (h : Legacy s c k) : program s = some { c := k } := by
  unfold program
  rw [h.accepted, h.component]
  dsimp only
  rw [h.lowered, Option.bind_some, show (s.facts.u.ctx c).mode = .legacy from
    Pkg00Front07.legacy_mode h.ready h.mode]
  rfl

/-- The statements of an accepted component run in an order that OrderReactiveStatements returns. -/
theorem Legacy.order (h : Legacy s c k) : orderReactiveStatements k.rstmts = .ok k.order := by
  obtain ⟨o, ho⟩ := order_exists h.ok h.component h.accepted
    (Pkg00Front07.legacy_mode h.ready h.mode) h.lowered
  unfold Comp.order
  rw [ho]

/-- **The initial run of the reactive statements** (conformance.profile.legacy,
    legacy.reactive.initial-run, legacy.reactive.topological): at `mount` every reactive statement of
    the component runs exactly once, in an order in which a statement comes after every other statement
    that assigns one of its dependencies, and it reads the final values of its dependencies (except of
    one that it assigns itself). `hu`: a binding that a statement both reads and assigns, as in
    `$: n += a`, is assigned by no other statement. -/
theorem statements_mount (h : Legacy s c k) (hu : k.UniqueAssigns) {g : Cfg} (hg : program s = some g) :
    g.mount.rs.trace.map Prod.fst = g.c.order ∧ (∀ r, r ∈ g.c.order ↔ r ∈ k.rstmts) ∧
      g.c.order.Nodup ∧
      (∀ p r q, g.c.order = p ++ r :: q → ∀ n ∈ r.deps, n ∉ r.assigns →
        ∀ r' ∈ k.rstmts, n ∈ r'.assigns → r' ∈ p) ∧
      ∀ e ∈ g.mount.rs.trace, ∀ d ∈ e.1.deps, d ∉ e.1.assigns → e.2 d = g.mount.rs.env d := by
  rw [legacy_program h] at hg; cases hg
  have ho := h.order
  have hnd := (order_good ho).1.nodup
  obtain ⟨T, ht, hs, hf, ha, _⟩ := flush_runs (g := ⟨k, false, true⟩) ho hu k.heap
    (initial k.order k.env0) (fun _ => rfl) (fun r h => by simpa [initial] using h)
  have ht' : (Cfg.mount ⟨k, false, true⟩).rs.trace = T := ht.trans (by simp [initial])
  have hall : ∀ r ∈ k.order, r ∈ T.map Prod.fst := fun r hr =>
    ha r hr (.inl (by simp [initial, hr]))
  refine ⟨?_, (order_perm ho).2, hnd, ?_, by rw [ht']; exact hf⟩
  · rw [ht']
    exact hs.eq_of_length (Nat.le_antisymm hs.length_le
      (length_le_of_nodup_subset k.order (T.map Prod.fst) hnd hall))
  · intro p r q he n hn hna r' hr' hn'
    exact SvelteLegacy.order_topological ho he hn hna hr' hn'

/-- **The reactive statements after an event** (conformance.profile.legacy, legacy.reactive.rerun,
    legacy.reactive.once-per-flush, legacy.reactive.topological). In a reachable state, an event runs
    the reactive statements `T`:

    * each at most once, in the order of the initial run;
    * on the final values of their dependencies (except of one that the statement assigns itself);
    * every statement of which the handler invalidated a dependency, and every statement of which an
      earlier statement invalidated a dependency that it does not assign itself;
    * no other statement: a dependency of each of them was invalidated. -/
theorem statements_step (h : Legacy s c k) (hu : k.UniqueAssigns) {g : Cfg} (hg : program s = some g)
    {m : MState} (hm : Reach g m) (ev : Event) :
    ∃ T, (g.step m ev).rs.trace = m.rs.trace ++ T ∧ (T.map Prod.fst).Sublist g.c.order ∧
      (∀ e ∈ T, ∀ d ∈ e.1.deps, d ∉ e.1.assigns → e.2 d = (g.step m ev).rs.env d) ∧
      (∀ r ∈ k.rstmts, ((∃ d ∈ r.deps, (m.rs.env d).2 < ((g.fire m ev).rs.env d).2) ∨
        ∃ d ∈ r.deps, d ∉ r.assigns ∧ g.Invalidated m ev d) → r ∈ T.map Prod.fst) ∧
      ∀ r ∈ T.map Prod.fst, ∃ d ∈ r.deps, g.Invalidated m ev d := by
  rw [legacy_program h] at hg; cases hg
  have hcl := reach_clean (g := ⟨k, false, true⟩) hu hm
  have hcore := (steps_fire (g := ⟨k, false, true⟩) m ev).core
  have hmk := marks_fire (g := ⟨k, false, true⟩) m ev
  have hd : ∀ r, (Cfg.fire ⟨k, false, true⟩ m ev).rs.dirty r = true →
      r ∈ k.order ∧ ∃ n ∈ r.deps, (m.rs.env n).2 < ((Cfg.fire ⟨k, false, true⟩ m ev).rs.env n).2 := by
    intro r hr
    rcases hcore.dirty r hr with h | h
    · have := (hcl r).2; simp only [MState.start] at h; rw [this] at h; cases h
    · exact h
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := flush_runs (g := ⟨k, false, true⟩) h.order hu
    (Cfg.fire ⟨k, false, true⟩ m ev).heap (Cfg.fire ⟨k, false, true⟩ m ev).rs
    (by intro r; rw [hcore.ran]; exact (hcl r).1) (fun r hr => (hd r hr).1)
  have hfin := fun n => (flush_later (g := ⟨k, false, true⟩) (Cfg.fire ⟨k, false, true⟩ m ev).heap
    (Cfg.fire ⟨k, false, true⟩ m ev).rs n).le
  refine ⟨T, h1.trans (by rw [hcore.trace]; rfl), h2, h3, fun r hr hx => ?_, fun r hr => ?_⟩
  · have hro : r ∈ k.order := ((order_perm h.order).2 r).mpr hr
    rcases hx with ⟨d, hdd, hlt⟩ | ⟨d, hdd, hna, hlt⟩
    · exact h4 r hro (.inl (hmk.hit r hro d hdd hlt))
    · by_cases hf : (m.rs.env d).2 < ((Cfg.fire ⟨k, false, true⟩ m ev).rs.env d).2
      · exact h4 r hro (.inl (hmk.hit r hro d hdd hf))
      · exact h4 r hro (.inr ⟨d, hdd, hna, Nat.lt_of_le_of_lt (Nat.le_of_not_lt hf) hlt⟩)
  · rcases h5 r hr with hx | ⟨d, hdd, hlt⟩
    · obtain ⟨_, d, hdd, hlt⟩ := hd r hx
      exact ⟨d, hdd, Nat.lt_of_lt_of_le hlt (hfin d)⟩
    · exact ⟨d, hdd, Nat.lt_of_le_of_lt (hmk.le d) hlt⟩

/-- **When a reactive statement runs** (conformance.profile.legacy, legacy.reactive.rerun): a statement
    that does not read what it assigns runs after an event exactly when a dependency of it was
    invalidated, by the handler or by another statement. -/
theorem statement_runs_iff (h : Legacy s c k) (hu : k.UniqueAssigns) {g : Cfg} (hg : program s = some g)
    {m : MState} (hm : Reach g m) (ev : Event) {r : RStmt} (hr : r ∈ k.rstmts)
    (hna : ∀ d ∈ r.deps, d ∉ r.assigns) :
    r ∈ ((g.step m ev).rs.trace.drop m.rs.trace.length).map Prod.fst ↔
      ∃ d ∈ r.deps, g.Invalidated m ev d := by
  obtain ⟨T, h1, _, _, h4, h5⟩ := statements_step h hu hg hm ev
  rw [h1, List.drop_left]
  exact ⟨h5 r, fun ⟨d, hd, hi⟩ => h4 r hr (.inr ⟨d, hd, hna d hd, hi⟩)⟩

/-- **What a legacy component shows after `mount`** (conformance.profile.legacy): every expression of the
    template has its value for the bindings after the reactive statements ran. -/
theorem template_mount (h : Legacy s c k) {g : Cfg} (hg : program s = some g) {p : List Dir}
    {fs : List RFrame} {kd : SvelteLegacy.Pkg91AnnexBLegacy04.Kind} {e : Expr} {l : Leaf} (hl : g.at g.mount p = some (fs, kd, e, l)) :
    g.c = k ∧ l.v = (g.eval g.mount.snap fs e).1 := by
  rw [legacy_program h] at hg; cases hg
  have := leafAt_mount _ (Cfg.mount ⟨k, false, true⟩).snap k.tpl [0] [] p fs kd e l hl
  exact ⟨rfl, by rw [this]; rfl⟩

/-- **What an event does to the template of a legacy component** (conformance.profile.legacy,
    sec-legacy-template-expressions): an expression is evaluated again exactly when a signal that its
    last evaluation recorded changed, and an expression of a new iteration is evaluated. -/
theorem template_step (_h : Legacy s c k) {g : Cfg} (_hg : program s = some g) (m : MState) (ev : Event)
    {p : List Dir} {fs : List RFrame} {kd : SvelteLegacy.Pkg91AnnexBLegacy04.Kind} {e : Expr} {l' : Leaf}
    (hl : g.at (g.step m ev) p = some (fs, kd, e, l')) :
    (∃ os l, g.at m p = some (os, kd, e, l) ∧ scopeOf os = scopeOf fs ∧ ipath os = ipath fs ∧
        l' = if l.deps.any (g.Changed m ev os fs) then g.fresh (g.step m ev).snap fs kd e l.runs
          else l) ∨
      (g.at m p = none ∧ l' = g.fresh (g.step m ev).snap fs kd e 0) :=
  step_at m ev p fs kd e l' hl

/-- **An invalidated binding updates the template of a legacy component** (conformance.profile.legacy,
    legacy.state.assignment): after an event that invalidates a binding of the component (a legacy
    state binding, a prop, an implicitly declared binding, a store subscription or a mutated import),
    every template expression that reads the binding shows its current value. -/
theorem template_invalidated (h : Legacy s c k) {g : Cfg} (hg : program s = some g) {m : MState}
    (hm : Reach g m) {ev : Event} {n : String} (hr : k.reactive n = true)
    (hi : g.Invalidated m ev n) : Updated g m ev n := by
  rw [legacy_program h] at hg; cases hg
  exact updated_of_invalidated hm hr hi

end SvelteElements.Pkg00Front20
