/-
  Annex D.6 (SvelteRender), work package 12-events-08: event.attach.teardown-media.

  "The managed listeners that the event attributes of a media element (`audio`, `video`) add, including the
  handlers of its spread attributes, those that a later update adds and those of a media element created by
  `svelte:element`, MUST be removed when the effect that created the element is destroyed: an event dispatched
  on the element afterwards does not call the handler. The same holds for `svelte:window`, `svelte:document`
  and `svelte:body`."

  * `teardown_media`: once the unit is not live any more, none of its listeners is requested or on a node, no
    later operation adds one, and no later dispatch calls one. The unit is any live unit that the requirement
    names (`What.tear`), at any page that a program reaches; whether its listeners were added when it was
    created or by an update makes no difference.
  * `calls_while_live`: all dispatches, including those made by actions in the Flush that destroyed the unit.
  * `holds_listeners`, `listeners_current`: which listeners a live unit has. They follow the present values of
    its event attributes, so an update adds and removes them, and `teardown_media` is not true for want of
    listeners.
  * `teardown_all`: the same for every listener of an event attribute of the unit, whatever its mark in `Src` is.
  * `flush_destroys`: a Flush that begins when the key of a block around a unit is gone destroys the unit; it
    needs no assumption on how the Flush ends.
  * `block_destroys`, `if_destroys`, `tag_destroys`, `unmount_destroys`, `failed_mount`: what destroys units.
-/
import SvelteRender.Pkg12Events08Keys

namespace SvelteRender.Pkg12Events08

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn)
open SvelteRender.Pkg12Events05 (Obj Status)

variable {dl : String → Bool} {n : Nat} {W : World}

/-! ## Teardown -/

/-- The managed listeners of the unit `u` that the requirement names are gone for good, seen from the page `W`:
    after any further operations `os` the unit is not live, none of its listeners is on a node or requested,
    and no dispatch since `W` has called one. -/
def GoneFrom (dl : String → Bool) (n : Nat) (W : World) (u : Nat) : Prop :=
  ∀ os, (∀ i ∈ (W.steps dl n os).units, i.u ≠ u) ∧
    (∀ r k, r.h.src = .attr u k true → ¬ Req (W.steps dl n os).m r) ∧
    ∀ f ∈ (W.steps dl n os).m.out.drop W.m.out.length, ∀ c ∈ f.log, ∀ k, c.h.src ≠ .attr u k true

/-- A unit that has been created and is not live is gone for good. -/
theorem gone (hr : Reach dl n W) {u : Nat} (hu : u < W.m.next) (hd : ∀ i ∈ W.units, i.u ≠ u) :
    GoneFrom dl n W u := by
  intro os
  have g := steps_good (dl := dl) (n := n) os hr.ok
  have hd' : ∀ i ∈ (W.steps dl n os).units, i.u ≠ u := by
    intro i hi e
    rcases g.old i hi with ⟨j, hj, e', _⟩ | hn
    · exact hd j hj (e'.trans e)
    · omega
  refine ⟨hd', fun r k hs hq => ?_, fun f hf c hc k hs => ?_⟩
  · obtain ⟨i, hi, _, t2⟩ := (g.inv.own r u k hs).mp hq
    obtain ⟨k', e⟩ := (g.inv.tab i hi).src t2
    rw [hs] at e
    simp only [Src.attr.injEq] at e
    exact hd' i hi e.1.symm
  · obtain ⟨more, e, p⟩ := g.out
    rw [e, List.drop_left] at hf
    have ho := g.ok f (by rw [e]; exact List.mem_append_right _ hf) c hc u k hs
    rcases (p f hf).1 u ho with ⟨i, hi, e'⟩ | hn
    · exact hd i hi e'
    · omega

/-- **event.attach.teardown-media.** Let `i` be a live media element or special element of a page that a
    program reaches, whether its event attributes are written on it, are in a merged object, or belong to a
    `svelte:element`. If it is not live after the operations `os`, its managed listeners are gone for good, the
    ones that updates added included. -/
theorem teardown_media (hr : Reach dl n W) {i : It} (hi : i ∈ W.units) {os : List WOp}
    (hd : ∀ j ∈ (W.steps dl n os).units, j.u ≠ i.u) : GoneFrom dl n (W.steps dl n os) i.u :=
  gone (hr.steps os) (Nat.lt_of_lt_of_le (hr.ok.1.lt i hi).1 (steps_good os hr.ok).next) hd

/-- A live media element or special element has no listener of an event attribute that is not marked as one that
    the requirement names, and will not get one. -/
theorem not_loose (hr : Reach dl n W) {i : It} (hi : i ∈ W.units) (ht : i.what.tear = true) : ¬ Loose W.m W.units i.u := by
  have h := hr.ok.1
  rintro (⟨r, k, hs, hq⟩ | ⟨j, hj, e, hf⟩ | hn)
  · exact (h.flag r i.u k hs hq).2 i hi ht rfl
  · rw [h.unique hj hi e, ht] at hf; cases hf
  · have := (h.lt i hi).1; omega

/-- **event.attach.teardown-media, for all listeners of the unit.** The mark in `Src.attr` makes no difference:
    when the media element or special element `i` is not live after the operations `os`, no managed listener of
    any of its event attributes is on a node or requested after any further operations `os'`, and no dispatch
    since has called one. -/
theorem teardown_all (hr : Reach dl n W) {i : It} (hi : i ∈ W.units) (ht : i.what.tear = true) {os : List WOp}
    (hd : ∀ j ∈ (W.steps dl n os).units, j.u ≠ i.u) (os' : List WOp) :
    let W1 := W.steps dl n os
    (∀ r k b, r.h.src = .attr i.u k b → ¬ Req (W1.steps dl n os').m r) ∧
      ∀ f ∈ (W1.steps dl n os').m.out.drop W1.m.out.length, ∀ c ∈ f.log, ∀ k b, c.h.src ≠ .attr i.u k b := by
  intro W1
  have g0 := steps_good (dl := dl) (n := n) os hr.ok
  have g := steps_good (dl := dl) (n := n) os' (hr.steps os).ok
  obtain ⟨_, a, b⟩ := teardown_media hr hi hd os'
  refine ⟨fun r k e hs hq => ?_, fun f hf c hc k e hs => ?_⟩
  · cases e with
    | true => exact a r k hs hq
    | false => exact not_loose hr hi ht ((g.loose r i.u k hs hq).back g0.next g0.old g0.loose)
  · cases e with
    | true => exact b f hf c hc k hs
    | false =>
      obtain ⟨more, e, p⟩ := g.out
      rw [e, List.drop_left] at hf
      exact not_loose hr hi ht (((p f hf).2 c hc i.u k hs).back g0.next g0.old g0.loose)

/-- The units that the requirement names: the elements with the tag `audio` or `video`, and the special
    elements. -/
theorem names (i : It) : i.what.tear = true ↔ (∃ tag, i.what = .element tag ∧ isMedia tag = true) ∨ ∃ o, i.what = .special o := by
  cases h : i.what <;> simp [What.tear]

/-- **An event calls the managed listener of a media element or a special element only while it is live**:
    every dispatch of every program, those of the actions that run in the Flush that destroyed it included
    (event.attach.teardown-media). -/
theorem calls_while_live (hr : Reach dl n W) : ∀ f ∈ W.m.out, ∀ c ∈ f.log, ∀ u k, c.h.src = .attr u k true → u ∈ f.live :=
  hr.ok.2

/-- The handler that a dispatch would call now belongs to a live unit, and the event is of the type of one of
    its attributes on its node. -/
theorem dispatch_live (hr : Reach dl n W) {x : Nat} {t : String} {b : Bool} {c : Call H} (hc : c ∈ W.m.log x t b)
    {u : Nat} {k : String} (hs : c.h.src = .attr u k true) : ∃ i ∈ W.units, i.u = u ∧ i.x = c.node ∧ i.what.tear = true := by
  obtain ⟨i, hi, a, b, c', _⟩ := call_live hr.ok.1 hc hs
  exact ⟨i, hi, a, c'.symm, b⟩

/-! ## The listeners of a live unit -/

/-- **A live media element or special element has the managed listeners of its event attributes**: for a name
    that is not handled by event delegation, a listener is requested exactly when the value applied last is not
    nullish; it is on the node of the unit, for the type and the phase of the name (event.attach.direct,
    event.spread.delegated, event.spread.update). -/
theorem holds_listeners (hr : Reach dl n W) {i : It} (hi : i ∈ W.units) (ht : i.what.tear = true) {k : String}
    (hk : managed i.what k = true) :
    ((∃ m, Req W.m (i.ref k m)) ↔ (val i.obj k).isSome = true) ∧
      ∀ r b, r.h.src = .attr i.u k b → Req W.m r → ∃ m, r = i.ref k m := by
  have h := hr.ok.1
  have key : ∀ r, r.h.src = .attr i.u k true → Req W.m r → r ∈ i.tds := by
    intro r hs hq
    obtain ⟨j, hj, _, t2⟩ := (h.own r i.u k hs).mp hq
    obtain ⟨k', e⟩ := (h.tab j hj).src t2
    rw [hs] at e
    simp only [Src.attr.injEq] at e
    rw [h.unique hi hj e.1]; exact t2
  have hs : ∀ m, (i.ref k m).h.src = .attr i.u k true := fun m => by simp [It.ref, ht]
  refine ⟨(exists_congr fun m => ?_).trans ((h.tab i hi).2 k hk), fun r b hs' hq => ?_⟩
  · exact ⟨key _ (hs m), fun hm => (h.own _ i.u k (hs m)).mpr ⟨i, hi, ht, hm⟩⟩
  · cases b with
    | false => exact absurd (.inl ⟨r, k, hs', hq⟩) (not_loose hr hi ht)
    | true =>
    obtain ⟨k', m, _, e⟩ := (h.tab i hi).1 r (key r hs' hq)
    rw [e] at hs'
    simp only [It.ref, Src.attr.injEq] at hs'
    exact ⟨m, by rw [e, hs'.2.1]⟩

/-! ## A page after a Flush -/

/-- When nothing has to be updated, the values of a unit are the present ones, and every block around it has its key. -/
theorem clean_unit (σ : Nat → Bool) : ∀ (L : Live) (K : Keys) (ctx : List (Keys × String)), L.dirty σ K = false →
    ∀ i ∈ flat K ctx L, i.obj = i.attrs.obj σ ∧ ∀ c ∈ i.ctx, c ∈ ctx ∨ c.2 ∈ c.1 σ := by
  intro L
  induction L with
  | nil => intro K ctx _ i hi; cases hi
  | el u x d ran obj tds b r ihb ihr =>
    intro K ctx h i hi
    simp only [Live.dirty, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨h.1.1.symm, fun c hc => .inl hc⟩
    · rcases List.mem_append.mp hi with hi | hi
      · exact ihb K ctx h.1.2 i hi
      · exact ihr K ctx h.2 i hi
  | sp u o as tds r ihr =>
    intro K ctx h i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨rfl, fun c hc => .inl hc⟩
    · exact ihr K ctx h i hi
  | blk keys body its r ihi ihr =>
    intro K ctx h i hi
    simp only [Live.dirty, Bool.or_eq_false_iff] at h
    rcases List.mem_append.mp hi with hi | hi
    · exact ihi keys ctx h.1.2 i hi
    · exact ihr K ctx h.2 i hi
  | item k b r ihb ihr =>
    intro K ctx h i hi
    simp only [Live.dirty, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨a, b⟩ := ihb K _ h.1.2 i hi
      refine ⟨a, fun c hc => (b c hc).elim (fun hc => ?_) .inr⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr (List.contains_iff_mem.mp h.1.1)
      · exact .inl hc
    · exact ihr K ctx h.2 i hi

/-- The same for a page after a Flush. -/
theorem quiet_unit (h : W.quiet = true) {i : It} (hi : i ∈ W.units) :
    i.obj = i.attrs.obj W.m.sig ∧ ∀ c ∈ i.ctx, c.2 ∈ c.1 W.m.sig := by
  obtain ⟨t, ht, hi⟩ := List.mem_flatMap.mp hi
  unfold World.quiet at h
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t ht
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨a, b⟩ := clean_unit _ t.live noKeys [] this.1 i hi
  exact ⟨a, fun c hc => (b c hc).elim (fun h => (by cases h)) id⟩

/-- A Flush that completes, without an update that throws, leaves nothing to do (sec-flush). -/
theorem flush_quiet : ∀ (n : Nat) (W : World), (flush dl n W).broken = false → (flush dl n W).finished = true →
    (flush dl n W).quiet = true
  | 0, _, _, h => h
  | n + 1, W, hb, hf => by
    unfold flush at hb hf ⊢
    split
    · rename_i h; rw [ite_eq_left h] at hb; rw [h] at hb; cases hb
    · rename_i h
      rw [ite_eq_right h] at hb hf
      split
      · rename_i hq; exact hq
      · rename_i hq
        rw [ite_eq_right hq] at hb hf
        exact flush_quiet n _ hb hf

/-- **Later updates.** After a completed Flush, a live media element or special element has a managed listener
    for a name exactly when the value of the event attribute in the present state is not nullish. An update that
    changes the value from nullish to a function has added the listener, and one that changes it to nullish has
    removed it (sec-applyspreadeventhandler). -/
theorem listeners_current (hr : Reach dl n W) (hq : W.quiet = true) {i : It} (hi : i ∈ W.units)
    (ht : i.what.tear = true) {k : String} (hk : managed i.what k = true) :
    (∃ m, Req W.m (i.ref k m)) ↔ (val (i.attrs.obj W.m.sig) k).isSome = true := by
  rw [← (quiet_unit hq hi).1]; exact (holds_listeners hr hi ht hk).1

/-! ## What destroys a unit -/

/-- **A Flush destroys the units in an item whose key is gone.** When the Flush, or the microtask checkpoint that
    performs one, begins, the block `K` does not have the key `k` of an item around the unit. Afterwards the unit
    is gone for good, whether the Flush completed, or an update threw, or a handler has brought the key back
    meanwhile (sec-flush, sec-if-block, sec-each-block, sec-key-block, sec-svelte-element). -/
theorem flush_destroys (hr : Reach dl (n + 1) W) (hb : W.broken = false) {i : It} (hi : i ∈ W.units) {K : Keys}
    {k : String} (hc : (K, k) ∈ i.ctx) (hk : k ∉ K W.m.sig) {o : WOp} (ho : o = .flush ∨ o = .microtask) :
    GoneFrom dl (n + 1) (stepW dl (n + 1) W o) i.u := by
  refine teardown_media (os := [o]) hr hi ?_
  show ∀ j ∈ (stepW dl (n + 1) W o).units, j.u ≠ i.u
  have main : ∀ W' : World, W'.Ok → W'.broken = false → W'.units = W.units → W'.m.sig = W.m.sig →
      ∀ j ∈ (flush dl (n + 1) W').units, j.u ≠ i.u := by
    intro W' ok' b' u' s'
    have hi' : i ∈ W'.units := by rw [u']; exact hi
    have hq : W'.quiet ≠ true := fun hq => hk (s' ▸ (quiet_unit hq hi').2 _ hc)
    unfold flush
    simp only [b', hq, Bool.false_eq_true, ite_false]
    have g1 := round_good (dl := dl) ok'
    have g2 := flush_good (dl := dl) n g1.ok'
    have hn := (ok'.1.lt i hi').1
    have dead : ∀ j ∈ (round dl W').units, j.u ≠ i.u := by
      intro j hj e
      rcases g1.old j hj with ⟨i', hi1, a, _, _, _, b⟩ | h
      · have := ok'.1.unique hi' hi1 (e.symm.trans a.symm)
        subst this
        exact hk (s' ▸ round_keys j hj _ (b ▸ hc))
      · omega
    intro j hj e
    rcases g2.old j hj with ⟨i', hi1, a, _⟩ | h
    · exact dead i' hi1 (a.trans e)
    · have := g1.next; omega
  unfold stepW
  rcases ho with rfl | rfl
  · simp only [hb, Bool.false_eq_true, ite_false]
    exact main W hr.ok hb rfl rfl
  · rw [ite_eq_right (by rw [hb]; exact Bool.false_ne_true)]
    have g : W.Good { W with m := drain W.m } := (drain_ev hr.ok.1).good hr.ok.2
    exact main { W with m := drain W.m } g.ok' hb rfl rfl

/-- **The units in an item whose key is not among the present keys of its block are destroyed** when nothing is
    left for a Flush to do, which is so after a completed Flush (`flush_quiet`) (sec-if-block, sec-each-block,
    sec-key-block, sec-svelte-element). -/
theorem block_destroys (hr : Reach dl n W) {i : It} (hi : i ∈ W.units) {K : Keys} {k : String}
    (hc : (K, k) ∈ i.ctx) {os : List WOp} (hq : (W.steps dl n os).quiet = true)
    (hk : k ∉ K (W.steps dl n os).m.sig) : ∀ j ∈ (W.steps dl n os).units, j.u ≠ i.u := by
  intro j hj e
  rcases (steps_good os hr.ok).old j hj with ⟨i', hi', a, _, _, _, b⟩ | hn
  · have := hr.ok.1.unique hi hi' (e.symm.trans a.symm)
    subst this
    exact hk ((quiet_unit hq hj).2 _ (b ▸ hc))
  · have := (hr.ok.1.lt i hi).1; omega

/-- **An if block destroys the units of a branch when its condition has another value** at the end of a Flush
    (sec-if-block); `b` is the value for which the branch was shown. With `teardown_media`, the listeners of
    the media elements and special elements in it are gone for good. -/
theorem if_destroys (hr : Reach dl n W) {i : It} (hi : i ∈ W.units) {c : (Nat → Bool) → Bool} {b : Bool}
    (hc : (ifKeys c, if b then "then" else "else") ∈ i.ctx) {os : List WOp}
    (hq : (W.steps dl n os).quiet = true) (hb : c (W.steps dl n os).m.sig ≠ b) :
    GoneFrom dl n (W.steps dl n os) i.u := by
  refine teardown_media hr hi (block_destroys hr hi hc hq ?_)
  cases b <;> simp_all [ifKeys]

/-- **A `svelte:element` whose tag has changed**, or has become nullish, has destroyed the element that it had
    created (sec-svelte-element): if that was a media element, its listeners are gone for good. -/
theorem tag_destroys (hr : Reach dl n W) {i : It} (hi : i ∈ W.units) {tag : (Nat → Bool) → Option String}
    {t : String} (hc : (tagKeys tag, t) ∈ i.ctx) {os : List WOp} (hq : (W.steps dl n os).quiet = true)
    (hb : tag (W.steps dl n os).m.sig ≠ some t) : GoneFrom dl n (W.steps dl n os) i.u :=
  teardown_media hr hi (block_destroys hr hi hc hq (by simpa [tagKeys] using hb))

/-- **`unmount` destroys the units of the component** (sec-unmount). -/
theorem unmount_destroys (hr : Reach dl n W) (hb : W.broken = false) {j : Nat} {t : Mt} (ht : W.mounts[j]? = some t)
    {i : It} (hi : i ∈ flat noKeys [] t.live) : GoneFrom dl n (stepW dl n W (.unmount j)) i.u := by
  have p := perm_eraseIdx ht
  have hm : i ∈ W.units := p.mem_iff.mpr (List.mem_append_left _ hi)
  refine teardown_media (os := [.unmount j]) hr hm ?_
  have e : (W.steps dl n [.unmount j]).units = unitsOf (W.mounts.eraseIdx j) := by
    simp only [World.steps, List.foldl_cons, List.foldl_nil, stepW, hb, unmountW, ht, World.units]
    rfl
  rw [e]
  intro a ha
  have hn := (hr.ok.1.perm p).nodup
  rw [List.map_append, List.nodup_append] at hn
  exact fun h => hn.2.2 _ (List.mem_map.mpr ⟨i, hi, rfl⟩) _ (List.mem_map.mpr ⟨a, ha, rfl⟩) h.symm

/-- **A `mount` or `hydrate` that throws leaves no unit**: every unit `u` that it created before it threw is gone
    for good (sec-mount step 2.e). -/
theorem failed_mount (hr : Reach dl n W) {o : WOp} (ho : (∃ c tg, o = .mount c tg) ∨ ∃ c tg, o = .hydrate c tg)
    (he : (stepW dl n W o).errors ≠ W.errors) {u : Nat} (h1 : W.m.next ≤ u) (h2 : u < (stepW dl n W o).m.next) :
    GoneFrom dl n (stepW dl n W o) u := by
  have fin : ∀ r q (W' : World), W'.mounts = W.mounts → W'.errors = W.errors →
      (finishMount r q W').errors ≠ W.errors → (finishMount r q W').mounts = W.mounts := by
    intro r q W' e1 e2 h
    unfold finishMount at h ⊢
    split
    · rename_i hq; rw [ite_eq_left hq] at h; exact absurd e2 h
    · exact e1
  have hm : (stepW dl n W o).mounts = W.mounts := by
    unfold stepW at he ⊢
    split
    · rfl
    · rename_i hb
      rw [ite_eq_right hb] at he
      rcases ho with ⟨c, tg, rfl⟩ | ⟨c, tg, rfl⟩
      · simp only at he ⊢
        split
        · rename_i r hx; simp only [hx] at he; exact fin _ _ _ rfl rfl he
        · rfl
      · simp only at he ⊢
        split
        · rename_i r hx
          simp only [hx, hydrateW] at he ⊢
          split
          · rename_i hq; rw [ite_eq_left hq] at he; exact fin _ _ _ rfl rfl he
          · rename_i hq; rw [ite_eq_right hq] at he; exact fin _ _ _ rfl rfl he
        · rfl
  refine gone (hr.steps [o]) h2 fun i hi => ?_
  have hi : i ∈ W.units := by unfold World.units; rw [← hm]; exact hi
  have := (hr.ok.1.lt i hi).1
  omega

end SvelteRender.Pkg12Events08
