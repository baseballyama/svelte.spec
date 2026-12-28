/-
  Annex D.7 (SvelteSSR), work package 00-front-27: `render` and `hydrate` for any component of the joined language
  (conformance.profile.hydration, conformance.runtime.client).

  `hydrate_mount_z`: with the output of `render` in the document, `hydrate` succeeds and leaves the machine of `mount` for the program that is
  hydrated, with the same tasks, promises and exceptions. So the two runs are the same for all operations (`hydrate_html_z`), every state
  after hydration is one that `ReachedZ true` has, and `client_all_z` holds after it (`hydrate_settled_z`). `render_source_z`: what the
  server output shows, or which exception leaves `render`.
-/
import SvelteSSR.Pkg00Front27Hand

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (ReadBackY renderY renderHeadY bodyY headY cliL propsL stampL srvL)
open SvelteSSR.Pkg00Front26 (W serverThrow)

set_option autoImplicit false

/-- **`hydrate` on the output of `render`** (conformance.profile.hydration, sec-hydrate): if the HTML parser reads the two strings back, `hydrate`
    succeeds. The signals, the effect tree, the batch, the tasks, the promises that are waited for, the exceptions that boundaries took and the
    side effects are those of `mount` for the hydrated program. -/
theorem hydrate_mount_z (M : Markers) (thr : Bool) (p : AppZ) (h : ReadBackZ M thr p) :
    hydrateW M thr p (parseHtml (renderY M (p.prog true thr).lower)) (parseHtml (renderHeadY M (p.prog true thr).lower)) = some (p.mount true thr) := by
  obtain ⟨r, h1, h2, h3, -, -⟩ := Pkg00Front22.hydrate_runs M (p.prog true thr).lower [] [] (fun _ h => by cases h) []
  simp only [List.nil_append, List.append_nil, Pkg00Front22.runHydrate, Option.map_eq_some_iff] at h1
  obtain ⟨x, hx, rfl⟩ := h1
  have he : x.2 = (Pkg00Front22.mountApp (p.prog true thr).lower).2 := by
    obtain ⟨r', g1, -, -, -, g5⟩ := Pkg00Front22.hydrate_runs M (p.prog true thr).lower [] [] (fun _ h => by cases h) []
    simp only [List.nil_append, List.append_nil, Pkg00Front22.runHydrate, hx, Option.map_some, Option.some.injEq] at g1
    subst g1
    simp only [Pkg00Front22.runOps, Pkg00Front22.runClient, plain, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at g5
    exact g5.1.1
  have h2 : x.1.S = (Pkg00Front22.mountApp (p.prog true thr).lower).1.S := h2
  have h3 : x.1.tree = some (Pkg00Front22.inst (p.prog true thr).lower.tm [] [] .empty).n := h3
  unfold hydrateW
  dsimp only
  rw [ite_eq_left ⟨h.1, h.2.1⟩, hx, Option.bind_some, h3, Option.map_some, h2, he]
  rfl

/-- **The hydrated component behaves like its program started without a document** (conformance.profile.hydration): this is `AppZ.mount true`, in which `{#await}` blocks and
    boundaries start with their pending clause; `hydrate_agrees_z` compares with `mount`. For all operations, also events with inputs of the user, promises that
    settle before or after them, and a `reset()`, each step has the same side effects in the same order, the same nodes, the same
    properties of the elements, the same head and title, the same focus and the same outcome as after `mount` of the hydrated program. -/
theorem hydrate_html_z (M : Markers) (thr : Bool) (p : AppZ) (h : ReadBackZ M thr p) (ops : List OpZ) :
    runHydrateZ M thr p (renderY M (p.prog true thr).lower) (renderHeadY M (p.prog true thr).lower) ops = some (runZ true thr p ops) := by
  unfold runHydrateZ
  rw [hydrate_mount_z M thr p h]; rfl

/-- **Any component after hydration** (conformance.profile.hydration, conformance.runtime.client): `render` returns, the parser reads its output back, `hydrate` runs on it and any operations follow.
    If the next `flushSync()` returns and throws nothing, no task is left, and the nodes and the properties of the elements are the
    views of what the source means for the current values, with what the user gave to the elements. -/
theorem hydrate_settled_z (M : Markers) (thr : Bool) (p : AppZ) (h : ReadBackZ M thr p) {s : Str × Str} (hs : renderZ M thr p = .ok s) (ops : List OpZ) :
    ∃ r, runHydrateZ M thr p s.1 s.2 ops = some r ∧ ReachedZ true thr p r.1 ∧
      ∀ k, (opZ (.flush k) r.1).1.w.dead = false → (opZ (.flush k) r.1).1.w.halt = none →
        let z' := (opZ (.flush k) r.1).1
        let m := (p.prog true thr).sem (seeA z'.w.S)
        z'.w.tasks = [] ∧ m.cur ∧ z'.y.body = cliL (stampL z'.y.ovsAt 0 (liveL true m.dom)) ∧ z'.y.props = propsL (stampL z'.y.ovsAt 0 (liveL true m.dom)) := by
  have hs' : s = (renderY M (p.prog true thr).lower, renderHeadY M (p.prog true thr).lower) := by
    unfold renderZ at hs; dsimp only at hs; split at hs
    · cases hs
    · exact (Except.ok.inj hs).symm
  subst hs'
  have hr : ReachedZ true thr p (runZ true thr p ops).1 := reachedZ_ops ops .start
  refine ⟨_, hydrate_html_z M thr p h ops, hr, fun k hd hn => ?_⟩
  obtain ⟨⟨a, _, b⟩, c, d, _⟩ := client_all_z hr k hd hn
  exact ⟨a, b, c, d⟩

/-- **`render`** (conformance.profile.hydration, svelte-boundary.server.default-rethrow, await.server.pending): it throws the first exception of the scripts
    and of the template in the order of the document, and otherwise returns the serialization of the server view of what the source means for the first values: an `{#await}`
    with a promise shows its pending clause, a boundary its pending snippet or its content, and a property of an element is an
    attribute or content. The nodes of which this is the view are, without comments and empty texts, those that the source means. -/
theorem render_source_z (M : Markers) (thr : Bool) (p : AppZ) :
    let r := Pkg00Front22.inst (p.prog true thr true).lower.tm [] [] .empty
    (∀ v, renderZ M thr p = .error v ↔ serverThrow r.n r.evs = some v) ∧
    ∀ s, renderZ M thr p = .ok s → ReadBackZ M thr p →
      parseHtml s.1 = srvL none (liveL true (Pkg00Front22.outNodes M (p.prog true thr).lower)) ∧
      parseHtml s.2 = headY true M (p.prog true thr).lower ∧
      stripList (showL (Pkg00Front22.outNodes M (p.prog true thr).lower)) =
        trimL ((p.prog true thr).sem (seeA (Pkg00Front22.mountApp (p.prog true thr).lower).1.S)).dom := by
  intro r
  simp only [renderZ]
  constructor
  · intro v; split
    · rename_i x hx; exact ⟨fun h => by cases h; exact hx, fun h => by rw [show serverThrow r.n r.evs = some x from hx] at h; cases h; rfl⟩
    · rename_i hx; exact ⟨fun h => (by cases h), fun h => by rw [show serverThrow r.n r.evs = none from hx] at h; cases h⟩
  · intro s hs hb
    split at hs
    · cases hs
    · cases hs
      refine ⟨hb.1, hb.2.1, ?_⟩
      obtain ⟨n, g1, g2, _⟩ := Pkg00Front22.client_mount (p.prog true thr)
      rw [← g2]
      cases g1
      simp only [Pkg00Front22.outNodes, rootOut, showL, showN, showL_append, stripList, stripNode, List.cons_append, List.nil_append, stripList_append,
        List.append_nil, Pkg00Front22.srv_dom]

end SvelteSSR.Pkg00Front27
