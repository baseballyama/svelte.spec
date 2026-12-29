/-
  Annex D.7 (SvelteSSR), work package 00-front-37: head content of the server that hydration does not claim (if.hydrate.mismatch, each.hydrate.mismatch,
  await.hydrate.mismatch, svelte-head.hydrate).

  `repairRoot` of package 00-front-28 leaves the contents of `<svelte:head>` elements that no element of the client claims in `document.head`, as svelte 5.59.2 does
  (sec-annex-f-mismatch-hydrate-head). The requirements demand that they are removed: they are content that the block of the server rendered. `headAfter` is `document.head` without them.

  * `unclaimed_last`: what `headAfter` removes are contents of the server that nothing claimed, and nothing else;
  * `head_after`: whatever the server rendered in `document.head`, the head has the contents of the client, each once, also after an attempt that is given up;
  * `any_head`: the same for `hydrate` of a whole component of the joined language on any target.
-/
import SvelteSSR.Pkg00Front37Any

namespace SvelteSSR.Pkg00Front37

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front22 (Nd)
open SvelteSSR.Pkg00Front24 (NN AOut oldL mendsN)
open SvelteSSR.Pkg00Front27 (AppZ)
open SvelteSSR.Pkg00Front28 (repairRoot Left mounted hydrateDoc Emb)

set_option autoImplicit false

/-- `document.head` after `hydrate` (if.hydrate.mismatch, each.hydrate.mismatch, await.hydrate.mismatch): the contents of the `<svelte:head>` elements of the client, whose tree is `n`. The others in
    `l.heads` are of branches or items that only the server had, and are removed. -/
def headAfter (n : Nd) (l : Left) : List (List NN) := l.heads.take (piecesL true n.dom).length

/-- **Only contents that nothing claimed are removed**: `hs` begins with those that were claimed (`used`), the others are what `headAfter` leaves out, and the nodes of the claimed ones that are still
    there have their order and parents. -/
theorem unclaimed_last {M : Markers} {n : Nd} (hm : mendsN n = true) {ns : List NN} {hs : List (List NN)} {o : AOut} (h : repairRoot M n ns hs = some o) :
    ∃ used rest, hs = used ++ rest ∧ o.heads = o.heads.take (piecesL true n.dom).length ++ rest ∧ Emb ((o.heads.take (piecesL true n.dom).length).flatMap oldL) (used.flatMap oldL) := by
  have key : ∀ (x : AOut) (used : List (List NN)), x.heads.map (fun h => stripList (Pkg00Front24.plainL h)) = piecesL true n.dom → hs = used ++ x.rest.heads →
      Emb (x.heads.flatMap oldL) (used.flatMap oldL) → o.heads = x.heads ++ x.rest.heads →
      ∃ used rest, hs = used ++ rest ∧ o.heads = o.heads.take (piecesL true n.dom).length ++ rest ∧ Emb ((o.heads.take (piecesL true n.dom).length).flatMap oldL) (used.flatMap oldL) := by
    intro x used h1 h2 h3 h4
    have hl : (piecesL true n.dom).length = x.heads.length := by rw [← h1, List.length_map]
    have ht : o.heads.take (piecesL true n.dom).length = x.heads := by rw [h4, hl, List.take_left]
    exact ⟨used, x.rest.heads, h2, by rw [ht]; exact h4, by rw [ht]; exact h3⟩
  unfold repairRoot at h
  cases ha : Pkg00Front24.adoptRoot M n ns hs with
  | some o' =>
    rw [ha] at h; cases h
    simp only [Pkg00Front24.adoptRoot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ha
    obtain ⟨r, -, x, h2, q, -, rfl⟩ := ha
    obtain ⟨-, used, k3, k4⟩ := Pkg00Front24.adopt_keeps M n _ _ _ h2
    exact key x used (Pkg00Front24.adopt_dom M n _ _ _ hm h2).2 k3 (by rw [List.flatMap_def, List.flatMap_def, k4]; exact .refl _) rfl
  | none =>
    rw [ha] at h
    replace h : (do
      let r ← Pkg00Front24.rootAt M ns
      let o ← Pkg00Front28.repair M false n ⟨r.2.2, hs⟩
      let q ← Pkg00Front24.claimM M.close o.rest.here
      pure ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩ : Option AOut) = some o := h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, -, x, h2, q, -, rfl⟩ := h
    obtain ⟨-, used, k3, k4⟩ := Pkg00Front28.repair_holds M n _ _ _ h2
    exact key x used (Pkg00Front28.repair_dom M n _ _ _ hm h2).2 k3 k4 rfl

/-- **The head has the contents of the client, each once** (if.hydrate.mismatch, each.hydrate.mismatch, await.hydrate.mismatch, svelte-head.hydrate): for a component whose tree is `n`, with blocks of any
    kind in any branch, and whatever the server rendered in the target (`ns`) and in `document.head` (`hs`). -/
theorem head_after {M : Markers} {n : Nd} (hm : mendsN n = true) (ns : List NN) (hs : List (List NN)) :
    (headAfter n (hydrateDoc M n ns hs)).map (fun h => stripList (Pkg00Front24.plainL h)) = piecesL true n.dom := by
  have hf : ∀ ws, (headAfter n (mounted n ws)).map (fun h => stripList (Pkg00Front24.plainL h)) = piecesL true n.dom := by
    intro ws
    unfold headAfter mounted
    rw [List.take_of_length_le (by simp), List.map_map]
    exact (Pkg00Front28.new_shows n hm).2
  unfold hydrateDoc
  split
  · exact hf _
  · split
    · rename_i o ho
      obtain ⟨⟨pre, post, hr, -, h1⟩, -, -⟩ := Pkg00Front28.repaired hm ho
      unfold headAfter
      rw [List.map_take, h1, List.take_left]
    · exact hf _

/-- **`hydrate` of a whole component leaves no head content of the server's other branches** (if.hydrate.mismatch, each.hydrate.mismatch, await.hydrate.mismatch, svelte-head.hydrate): for every
    component of the joined language, on any target and any contents of `document.head`, the head has what the machine shows, each content once; titles are not among them (`clearN`). -/
theorem any_head {M : Markers} {thr : Bool} {p : AppZ} {ns : List NN} {hs : List (List NN)} {d : DidZ} (h : hydrateZ M true thr p ns hs = .ok d) (hm : mendsN d.w.t = true) :
    (d.left.failed = false → (headAfter (clearN d.w.t) d.left).map (fun h => stripList (Pkg00Front24.plainL h)) = piecesL true (clearN d.w.t).dom) ∧
      (d.left.failed = true → (headAfter d.w.t d.left).map (fun h => stripList (Pkg00Front24.plainL h)) = piecesL true d.w.t.dom) := by
  obtain ⟨d', h1, h2⟩ := any_total M thr p ns hs
  cases h.symm.trans h1
  rcases h2 with ⟨h3, -, -, -, o, h4, h5⟩ | ⟨h3, -, ws, h4⟩
  · refine ⟨fun _ => ?_, fun h => (by rw [h3] at h; cases h)⟩
    obtain ⟨⟨pre, post, hr, -, k1⟩, -, -⟩ := Pkg00Front28.repaired (mends_clear _ hm) h4
    unfold headAfter
    rw [h5, List.map_take, k1, List.take_left]
  · refine ⟨fun h => (by rw [h3] at h; cases h), fun _ => ?_⟩
    unfold headAfter mounted at *
    rw [h4, List.take_of_length_le (by simp), List.map_map]
    exact (Pkg00Front28.new_shows _ hm).2

end SvelteSSR.Pkg00Front37
