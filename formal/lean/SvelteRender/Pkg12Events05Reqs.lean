/-
  Annex D.6 (SvelteRender), work package 12-events-05: the requirements
  event.attach.before-actions, event.attach.after-bindings, event.attach.timing,
  event.attach.teardown-media, event.managed.pointer-timing, event.special.parent-first and
  event.special.failed-mount-teardown.

  All theorems are about `Page.step`, which `svelte-model event-timing` runs, for every page that a program
  can reach (`Reach`), every program after it, and every choice `dl` of the types whose managed listeners
  the implementation delays (sec-addmanagedlistener).
-/
import SvelteRender.Pkg12Events05Calls

namespace SvelteRender.Pkg12Events05

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn isDelegatedEventType ownCall)
open SvelteRender.Pkg12Events03 (delegates Prevented managed_or_prevented)

/-- The live units of a page: the elements and the component instances whose effects are not destroyed. -/
def Page.units (P : Page) : List It := flats P.world.mounts

/-- The page. -/
abbrev Page.m (P : Page) : M := P.world.m

variable {dl : String → Bool} {n : Nat}

theorem Reach.step {P : Page} (h : Reach dl n P) (o : WOp) : Reach dl n (P.step dl n o) := h.steps [o]

/-- The operations after a page. -/
theorem Reach.later {P : Page} (h : Reach dl n P) (os : List WOp) :
    Tr dl (fun _ => True) P.m P.units (P.steps dl n os).m (P.steps dl n os).units :=
  (page_steps dl n os h.inv (onlyOff_true dl n os P)).2

/-- A dispatch of the program records the calls `M.log` of the page. The theorems about `P.m.log` are about
    these dispatches. -/
theorem fire_records {P : Page} (hb : P.world.broken = false) {tg : Tg} {x : Nat} (hx : P.m.node tg = some x)
    (t : String) (bub : Bool) (v : Option Bool) : ∃ f, (P.step dl n (.fire tg t bub v)).m.out = P.m.out ++ [f] ∧
      f.node = x ∧ f.type = t ∧ f.bubbles = bub ∧ f.log = P.m.log x t bub := by
  refine ⟨⟨none, x, t, bub, P.m.log x t bub,
    (play (fun i => if i = x then v.getD (P.m.prop i) else P.m.prop i) (P.m.log x t bub) P.m.sig).2⟩,
    ?_, rfl, rfl, rfl, rfl⟩
  simp only [Page.step, hb, stepW, Page.m] at hx ⊢
  rw [hx]; rfl

/-! ## event.attach.timing -/

/-- A managed listener that was requested before a time at which none was still to be added is on its
    node. -/
theorem placed {R : Ref → Prop} {m0 m : M} (h : Evo R m0 m) {N : Nat} (hN : N ≤ m0.next)
    (hq : ∀ p ∈ m0.queue, p.removed = false → N ≤ p.h.id) {y : Nat} {t : String} {e : Bool × H}
    (he : e ∈ m.ms y t) (hi : e.2.id < N) : .managed t e.1 e.2 ∈ (m.doc.nd y).listeners := by
  rcases mem_ms.mp he with h1 | ⟨p, hp, hr, _, _, _, e5⟩
  · exact h1
  · exfalso
    rcases h.queue p hp hr with ⟨q, hq', hr', e6⟩ | h2
    · have := hq q hq' hr'
      rw [e6, e5] at this; omega
    · rw [e5] at h2; omega

/-- A completed Flush, alone or at a microtask checkpoint, leaves no listener to be added. -/
theorem flushed {P : Page} {o : WOp} (ho : o = .flush ∨ o = .microtask)
    (hb : (P.step dl n o).world.broken = false) (hf : (P.step dl n o).world.finished = true) :
    (P.step dl n o).m.queue = [] := by
  have hb0 : P.world.broken = false := by
    cases hc : P.world.broken with
    | false => rfl
    | true => simp only [Page.step, hc, ite_true] at hb; cases hb
  have key : (P.step dl n o).world.quiet = true := by
    rcases ho with rfl | rfl
    · simp only [Page.step, hb0, stepW, Bool.false_eq_true, ite_false] at hb hf ⊢
      exact flush_quiet dl n _ hb hf
    · simp only [Page.step, hb0, stepW, Bool.false_eq_true, ite_false] at hb hf ⊢
      exact flush_quiet dl n _ hb hf
  simp only [World.quiet, Bool.and_eq_true, List.isEmpty_iff] at key
  exact key.1

/-- **After an element has been created and the next Flush has completed, events dispatched on it reach its
    event attributes' handlers** (event.attach.timing). `o` is the Flush, alone or at a microtask
    checkpoint; the unit was created before it completed (`hu`): an element, or an instance with its
    special elements. After any further operations `os`, as long as the unit is not destroyed (`hi`), an
    event of the type of its event attribute `a` whose path contains the node `x` calls the handler, or a
    call before it prevented that (`Reached`). `hb`, `hd`: the phases of a dispatch, and
    event.delegate.bubbles-only. -/
theorem attach_timing {P : Page} (h : Reach dl n P) {o : WOp} (ho : o = .flush ∨ o = .microtask)
    (hb : (P.step dl n o).world.broken = false) (hf : (P.step dl n o).world.finished = true) (os : List WOp)
    {it : It} (hi : it ∈ ((P.step dl n o).steps dl n os).units) (hu : it.u < (P.step dl n o).m.next)
    {k x : Nat} {a : At} (hk : it.ats[k]? = some (x, a)) {z : Nat}
    (hz : z < ((P.step dl n o).steps dl n os).m.doc.size)
    (hx : x ∈ nodesOf (((P.step dl n o).steps dl n os).m.path z)) {bub : Bool}
    (hb' : a.cap = true ∨ bub = true ∨ z = x) (hd : it.reg = true → delegates a.name = true → bub = true) :
    Reached (((P.step dl n o).steps dl n os).m.path z) (((P.step dl n o).steps dl n os).m.log z a.type bub)
      it.u k x a := by
  have h1 := h.step o
  have h2 := h1.steps os
  have ht := h1.later os
  have hq := flushed ho hb hf
  refine attr_reached h2.inv.world.inv h2.inv.world.rooted hi hk (fun e he hs => ?_) hz hx hb' hd
  obtain ⟨tr, hs⟩ := hs
  refine placed ht.evo (Nat.le_refl _) (by rw [show (P.step dl n o).m.queue = [] from hq]; simp) he ?_
  rcases ht.evo.ms _ _ e he with h3 | ⟨_, h3⟩
  · exact h1.inv.world.inv.bound _ _ e h3
  · have := h3 _ _ _ hs; omega

/-- **Events dispatched on the element itself** (event.attach.timing). -/
theorem attach_timing_element {P : Page} (h : Reach dl n P) {o : WOp} (ho : o = .flush ∨ o = .microtask)
    (hb : (P.step dl n o).world.broken = false) (hf : (P.step dl n o).world.finished = true) (os : List WOp)
    {it : It} (hi : it ∈ ((P.step dl n o).steps dl n os).units) (hu : it.u < (P.step dl n o).m.next)
    {x : Nat} (hn : it.node = some x) {k : Nat} {a : At} (hk : it.ats[k]? = some (x, a)) {bub : Bool}
    (hd : it.reg = true → delegates a.name = true → bub = true) :
    Reached (((P.step dl n o).steps dl n os).m.path x) (((P.step dl n o).steps dl n os).m.log x a.type bub)
      it.u k x a := by
  have hv := ((h.step o).steps os).inv.world.inv
  exact attach_timing h ho hb hf os hi hu hk (hv.tree it hi x hn).2.1
    (List.mem_of_getElem? (target_entry hv.dinv x bub).2) (.inr (.inr rfl)) hd

/-! ## event.attach.before-actions -/

/-- **An event that an action or attachment dispatches on its element when it is set up reaches the
    handlers of the element's event attributes** (event.attach.before-actions,
    event.managed.pointer-timing), in every program and for every type, also a delayed one: `u` is the unit
    and `as` are the event attributes of the element, `x` is its node, and the type of the event is that of
    the attribute `a`. `m` is the page at the time of the dispatch. -/
theorem before_actions {P : Page} (h : Reach dl n P) : ∀ f ∈ P.m.out, ∀ u x as, f.by_ = some (u, x, as) →
    ∃ m : M, f.log = m.log x f.type f.bubbles ∧ ∀ (k : Nat) (a : At), as[k]? = some a → a.type = f.type →
      (delegates a.name = true → f.bubbles = true) → Reached (m.path x) f.log u k x a := by
  intro f hf u x as hby
  obtain ⟨m, E, d⟩ := h.fires f hf
  obtain ⟨hn, hq, it, hi, rfl, hx, hr, ha⟩ := d.act u x as hby
  refine ⟨m, by rw [← hn]; exact d.log, fun k a hk hty hdel => ?_⟩
  rw [d.log, hn, ← hty]
  refine attr_reached d.inv d.rooted hi (by rw [ha, List.getElem?_map, hk]; rfl) (fun e he hs => ?_)
    (d.inv.tree it hi x hx).2.1 (List.mem_of_getElem? (target_entry d.inv.dinv x f.bubbles).2)
    (.inr (.inr rfl)) (fun _ => hdel)
  rcases mem_ms.mp he with h1 | ⟨p, hp, _, _, _, _, e5⟩
  · exact h1
  · obtain ⟨tr, hs⟩ := hs
    have := hq p hp
    rw [e5, hs] at this; cases this

/-- **When an action or attachment runs, the listeners of all event attributes have been added**
    (event.attach.before-actions): `m` is the page at a dispatch by an action and `E` are its live units
    (`Inv`), elements and instances with their special elements. No listener of an event attribute is still
    to be added, and an event on any node at that time reaches every event attribute of every live unit, not
    only those of the element of the action. -/
theorem attached_before_actions {P : Page} (h : Reach dl n P) : ∀ f ∈ P.m.out, f.by_ ≠ none →
    ∃ (m : M) (E : List It), Inv dl m E ∧ f.log = m.log f.node f.type f.bubbles ∧
      (∀ y t e, e ∈ m.ms y t → e.2.src ≠ .user → .managed t e.1 e.2 ∈ (m.doc.nd y).listeners) ∧
      ∀ it ∈ E, ∀ (k x : Nat) (a : At), it.ats[k]? = some (x, a) → ∀ z, z < m.doc.size → x ∈ nodesOf (m.path z) →
        ∀ bub, (a.cap = true ∨ bub = true ∨ z = x) → (it.reg = true → delegates a.name = true → bub = true) →
          Reached (m.path z) (m.log z a.type bub) it.u k x a := by
  intro f hf hby
  obtain ⟨m, E, d⟩ := h.fires f hf
  obtain ⟨⟨u, x, as⟩, hby⟩ := Option.ne_none_iff_exists'.mp hby
  obtain ⟨_, hq, _⟩ := d.act u x as hby
  have hon : ∀ y t e, e ∈ m.ms y t → e.2.src ≠ .user → .managed t e.1 e.2 ∈ (m.doc.nd y).listeners := by
    intro y t e he hs
    rcases mem_ms.mp he with h1 | ⟨p, hp, _, _, _, _, e5⟩
    · exact h1
    · exact absurd (by rw [← e5]; exact hq p hp) hs
  refine ⟨m, E, d.inv, d.log, hon, fun it hi k x a hk z hz hx bub hb hd => ?_⟩
  exact attr_reached d.inv d.rooted hi hk (fun e he ⟨tr, hs⟩ => hon x a.type e he (by rw [hs]; simp)) hz hx hb hd

/-! ## event.attach.after-bindings -/

/-- The call is that of the handler of an event attribute. -/
def IsAttr (c : Call H) : Prop := ∃ u k, ByAttr u k c

/-- The call is that of a listener of a binding to the state variable `s`. -/
def IsBind (s : Nat) (c : Call H) : Prop := ∃ u, c.h.src = .bind u s

theorem pair_split {α : Type} {a b : α} : ∀ {l : List α}, [a, b].Sublist l → ∃ p q r, l = p ++ a :: (q ++ b :: r)
  | [], h => by cases h
  | x :: l, h => by
    cases h with
    | cons _ h =>
      obtain ⟨p, q, r, e⟩ := pair_split h
      exact ⟨x :: p, q, r, by rw [e]; rfl⟩
    | cons_cons _ h =>
      obtain ⟨q, r, e⟩ := List.append_of_mem (List.singleton_sublist.mp h)
      exact ⟨[], q, r, by rw [e]; rfl⟩

theorem bind_first {m : M} {E : List It} (h : Inv dl m E) (z : Nat) (t : String) (bub : Bool) :
    (m.log z t bub).Pairwise fun c1 c2 => ¬ (IsAttr c1 ∧ c1.capture = false ∧ (∃ s, IsBind s c2) ∧ c1.node = c2.node) := by
  have ho := log_order h z t bub
  rw [List.pairwise_iff_forall_sublist] at ho ⊢
  rintro c1 c2 hs ⟨⟨u, k, h1⟩, hc, ⟨s, v, h2⟩, hn⟩
  have m1 := hs.subset (List.mem_cons_self ..)
  have m2 := hs.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨n2, k2, hl2, cap2⟩ : c2.node = c2.at_ ∧ c2.kind = .native ∧
      .native t c2.capture c2.h ∈ (m.doc.nd c2.node).listeners ∧ c2.capture = false := by
    rcases call_cases h m2 with ⟨_, e, _⟩ | ⟨e, ⟨_, _, hm, _⟩ | ⟨a, b, c, _⟩⟩
    · rw [h2] at e; cases e
    · rcases h.src _ _ _ hm with e' | ⟨_, _, _, e', _⟩ <;> simp only at e' <;> rw [h2] at e' <;> cases e'
    · exact ⟨e, a, b, c⟩
  rcases call_cases h m1 with ⟨k1, _, _, _⟩ | ⟨_, ⟨k1, hl1, _, e1⟩ | ⟨_, _, _, _, _, e⟩⟩
  · -- a delegated handler
    obtain ⟨p, q, r, e⟩ := pair_split hs
    have hp := eventPath_ok h.dinv false z
    obtain ⟨j, l1, l, l2, a1, _, _, ⟨i, hij, a2⟩, _, a3⟩ :=
      Pkg12Events02.after_native (m.doc.env H.eff t false z) hp bub {} e k1
    rcases (a3 c2 (by simp) k2).2 with ⟨i', h3, h4⟩ | ⟨h3, _⟩
    · have := inj_of hp.nodup a2 (by rw [hn]; exact h4); omega
    · have := inj_of hp.nodup a2 (by rw [hn, h3]; exact a1); omega
  · -- a managed listener
    obtain ⟨l1, l2, hsl, a1, a2⟩ := ho hs e1 (by rw [h2]; rfl) hn (by rw [hc, cap2])
    have e2 : l1 = .managed t c1.capture c1.h := by
      cases l1 with
      | root u => cases a1
      | native u c' g =>
        simp only [ownCall] at a1; split at a1
        · rw [List.mem_singleton.mp a1] at k1; cases k1
        · cases a1
      | managed u c' g =>
        simp only [ownCall] at a1; split at a1
        · rename_i e; obtain ⟨rfl, rfl⟩ := e; rw [List.mem_singleton.mp a1]
        · cases a1
    have e3 : ∃ u c g, l2 = .native u c g := by
      cases l2 with
      | root u => cases a2
      | native u c' g => exact ⟨_, _, _, rfl⟩
      | managed u c' g =>
        simp only [ownCall] at a2; split at a2
        · rw [List.mem_singleton.mp a2] at k2; cases k2
        · cases a2
    exact List.pairwise_iff_forall_sublist.mp (h.bfirst c1.node) hsl ⟨⟨_, _, _, e2⟩, e3⟩
  · rcases h1 with h1 | ⟨_, h1⟩ <;> rw [h1] at e <;> cases e

/-- **The handler of an event attribute without a `capture` suffix is called after the listeners of the
    bindings of the same element** (event.attach.after-bindings), in every dispatch of every program: no
    call of such a handler on a node comes before a call of a binding's listener on this node. The type may
    be delegated or not. -/
theorem after_bindings {P : Page} (h : Reach dl n P) : ∀ f ∈ P.m.out,
    f.log.Pairwise fun c1 c2 => ¬ (IsAttr c1 ∧ c1.capture = false ∧ (∃ s, IsBind s c2) ∧ c1.node = c2.node) := by
  intro f hf
  obtain ⟨m, E, d⟩ := h.fires f hf
  rw [d.log]; exact bind_first d.inv f.node f.type f.bubbles

theorem play_state (prop : Nat → Bool) (s x : Nat) : ∀ (l : List (Call H)) (σ : Nat → Bool),
    (∀ c ∈ l, IsBind s c → c.node = x) → ((∃ c ∈ l, IsBind s c) ∨ σ s = prop x) → (play prop l σ).1 s = prop x
  | [], σ, _, h => by
    rcases h with ⟨_, h, _⟩ | h
    · cases h
    · exact h
  | c :: l, σ, hx, h => by
    simp only [play]
    split
    · rename_i u s' hs
      refine play_state prop s x l _ (fun c hc => hx c (List.mem_cons_of_mem _ hc)) ?_
      by_cases e : s = s'
      · subst e; right; simp [hx c (by simp) ⟨u, hs⟩]
      · rcases h with ⟨c', hc', hb⟩ | h
        · rcases List.mem_cons.mp hc' with rfl | hc'
          · obtain ⟨_, hb⟩ := hb; rw [hs] at hb; cases hb; exact absurd rfl e
          · exact .inl ⟨c', hc', hb⟩
        · right; simp [e, h]
    · rename_i hs
      refine play_state prop s x l _ (fun c hc => hx c (List.mem_cons_of_mem _ hc)) ?_
      rcases h with ⟨c', hc', hb⟩ | h
      · rcases List.mem_cons.mp hc' with rfl | hc'
        · obtain ⟨u, hb⟩ := hb; exact absurd hb (hs u s)
        · exact .inl ⟨c', hc', hb⟩
      · exact .inr h

theorem play_seen (prop : Nat → Bool) {c : Call H} (hc : ∀ u s, c.h.src ≠ .bind u s) : ∀ (l1 l2 : List (Call H))
    (σ : Nat → Bool), (c, (play prop l1 σ).1) ∈ (play prop (l1 ++ c :: l2) σ).2
  | [], l2, σ => by
    simp only [List.nil_append, play]
    exact List.mem_cons_self ..
  | d :: l1, l2, σ => by
    simp only [List.cons_append, play]
    split
    · exact play_seen prop hc l1 l2 _
    · exact List.mem_cons_of_mem _ (play_seen prop hc l1 l2 _)

/-- The state that the handler of an event attribute sees in one dispatch, when `prop` are the values of the
    bound properties. -/
theorem seen_state {m : M} {E : List It} (hI : Inv dl m E) (z : Nat) (t : String) (bub : Bool) (prop : Nat → Bool)
    {c : Call H} (hc : c ∈ m.log z t bub) (ha : IsAttr c) (hcap : c.capture = false) {s : Nat}
    (hs : ∃ b ∈ m.log z t bub, IsBind s b) (hall : ∀ b ∈ m.log z t bub, IsBind s b → b.node = c.node) :
    ∃ σ, (c, σ) ∈ (play prop (m.log z t bub) m.sig).2 ∧ σ s = prop c.node := by
  have ho := bind_first hI z t bub
  obtain ⟨l1, l2, e⟩ := List.append_of_mem hc
  rw [e] at ho hs hall ⊢
  refine ⟨_, play_seen prop ?_ l1 l2 m.sig, play_state prop s c.node l1 m.sig
    (fun b hb => hall b (List.mem_append_left _ hb)) (.inl ?_)⟩
  · intro u s' e'
    obtain ⟨_, _, ha | ⟨_, ha⟩⟩ := ha <;> rw [e'] at ha <;> cases ha
  · obtain ⟨b, hb, hbs⟩ := hs
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨b, hb, hbs⟩
    · exfalso
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨_, _, ha | ⟨_, ha⟩⟩ := ha <;> obtain ⟨_, hbs⟩ := hbs <;> rw [hbs] at ha <;> cases ha
      · have := (List.pairwise_append.mp ho).2.1
        exact (List.pairwise_cons.mp this).1 b hb
          ⟨ha, hcap, ⟨s, hbs⟩, (hall b (by simp [hb]) hbs).symm⟩

/-- **The handler observes the state already updated by the binding** (event.attach.after-bindings): the
    program dispatches an event on the node `x`, before which the user has set the bound property of `x` to
    `v`, if any. When a binding of the element with the handler to the state variable `s` is called, and no
    other element's binding to `s`, the handler of each event attribute without a `capture` suffix is called
    with the state in which `s` is the value of the bound property of its element: `v` for `x`. -/
theorem observes_binding {P : Page} (h : Reach dl n P) (hb : P.world.broken = false) {tg : Tg} {x : Nat}
    (hx : P.m.node tg = some x) (t : String) (bub : Bool) (v : Option Bool) :
    ∃ f, (P.step dl n (.fire tg t bub v)).m.out = P.m.out ++ [f] ∧ f.node = x ∧ f.type = t ∧ f.bubbles = bub ∧
      f.log = P.m.log x t bub ∧ ∀ c ∈ f.log, IsAttr c → c.capture = false → ∀ s, (∃ b ∈ f.log, IsBind s b) →
        (∀ b ∈ f.log, IsBind s b → b.node = c.node) →
        ∃ σ, (c, σ) ∈ f.seen ∧ σ s = if c.node = x then v.getD (P.m.prop x) else P.m.prop c.node := by
  refine ⟨⟨none, x, t, bub, P.m.log x t bub,
    (play (fun i => if i = x then v.getD (P.m.prop i) else P.m.prop i) (P.m.log x t bub) P.m.sig).2⟩,
    ?_, rfl, rfl, rfl, rfl, fun c hc ha hcap s hs hall => ?_⟩
  · simp only [Page.step, hb, stepW, Page.m] at hx ⊢
    rw [hx]; rfl
  · obtain ⟨σ, h1, h2⟩ := seen_state h.inv.world.inv x t bub
      (fun i => if i = x then v.getD (P.m.prop i) else P.m.prop i) hc ha hcap hs hall
    refine ⟨σ, h1, h2.trans ?_⟩
    split
    · rename_i e; rw [e]
    · rfl

/-- The listeners of the bindings of a live element are on it. -/
theorem binding_listens {P : Page} (h : Reach dl n P) {it : It} (hi : it ∈ P.units) {x : Nat}
    (hx : it.node = some x) : ∀ b ∈ it.bs, ∃ i, Lis.native b.1 false ⟨i, .bind it.u b.2, 0, {}⟩ ∈
      (P.m.doc.nd x).listeners := by
  intro b hb
  obtain ⟨i, hl⟩ := h.inv.world.inv.pbind it hi x hx b hb
  exact ⟨i, (mem_lis.mp hl).1⟩

/-! ## event.attach.teardown-media -/

/-- The units whose destruction removes the listeners of their event attributes: the media elements, and the
    instances with their special elements (event.attach.teardown-media). -/
theorem tear_units : ∀ (L : Live) (p : Nat), ∀ it ∈ flat p L, it.reg = false → it.tear = true
  | .nil, _, it, h, _ => by cases h
  | .el _ x _ _ _ b r, p, it, h, hr => by
    simp only [flat, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · cases hr
    · exact tear_units b x it h hr
    · exact tear_units r p it h hr
  | .inst _ _ _ _ b r, p, it, h, hr => by
    simp only [flat, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · rfl
    · exact tear_units b p it h hr
    · exact tear_units r p it h hr
  | .ifb _ _ _ _ b r, p, it, h, hr => by
    simp only [flat, List.mem_append] at h
    rcases h with h | h
    · exact tear_units b p it h hr
    · exact tear_units r p it h hr

/-- **Which listeners are removed**: every managed listener of an event attribute of a live unit is one that
    the destruction of the unit removes (`Src.attr` with `true`) exactly when the unit is a media element or
    an instance with its special elements (`It.tear`, see `flat` and `tear_units`). -/
theorem attr_tear {P : Page} (h : Reach dl n P) {it : It} (hi : it ∈ P.units) {y : Nat} {t : String} {e : Bool × H}
    (he : e ∈ P.m.ms y t) {k : Nat} {tr : Bool} (hs : e.2.src = .attr it.u k tr) : tr = it.tear := by
  rcases h.inv.world.inv.src y t e he with e1 | ⟨u, k', tr', e1, _, _, h4⟩
  · rw [hs] at e1; cases e1
  · rw [hs] at e1; cases e1; exact (h4 it hi rfl).tear_eq.symm

/-- A destroyed unit is never live again. -/
theorem destroyed_forever {P : Page} (h : Reach dl n P) {u : Nat} (hu : u < P.m.next)
    (hd : ∀ it ∈ P.units, it.u ≠ u) (os : List WOp) : ∀ it ∈ (P.steps dl n os).units, it.u ≠ u := by
  intro it hi e
  rcases (h.later os).units it hi with h1 | h1
  · obtain ⟨i, h2, h3⟩ := List.mem_map.mp h1
    exact hd i h2 (h3.trans e)
  · omega

/-- **The managed listeners of the event attributes of a destroyed media element, and of the special
    elements of a destroyed instance, are removed** (event.attach.teardown-media): when the effect of the
    unit `u` is destroyed (`hd`: `u` was created and is not live), then, after any operations `os`, no such
    listener is requested or on a node, and no event dispatched since, by the program or by an action, on
    any node, calls the handler of one. -/
theorem teardown_media {P : Page} (h : Reach dl n P) {u : Nat} (hu : u < P.m.next)
    (hd : ∀ it ∈ P.units, it.u ≠ u) (os : List WOp) (k : Nat) :
    (∀ y t e, e ∈ (P.steps dl n os).m.ms y t → e.2.src ≠ .attr u k true) ∧
    (∀ z t bub, ∀ c ∈ (P.steps dl n os).m.log z t bub, c.h.src ≠ .attr u k true) ∧
    ∃ new, (P.steps dl n os).m.out = P.m.out ++ new ∧ ∀ f ∈ new, ∀ c ∈ f.log, c.h.src ≠ .attr u k true := by
  have hI := (h.steps os).inv.world.inv
  have hd' := destroyed_forever h hu hd os
  obtain ⟨new, e, hf⟩ := (h.later os).out
  refine ⟨fun y t e he hs => ?_, fun z t bub c hc hs => ?_, new, e, fun f hm c hc hs => ?_⟩
  · rcases hI.src y t e he with e' | ⟨u', k', tr, e', _, h3, _⟩
    · rw [hs] at e'; cases e'
    · rw [hs] at e'; cases e'
      obtain ⟨it, hi, h4⟩ := h3 rfl
      exact hd' it hi h4
  · obtain ⟨it, hi, h4⟩ := attr_live hI hc hs
    exact hd' it hi h4
  · obtain ⟨m, E, d⟩ := hf f hm
    rw [d.log] at hc
    obtain ⟨it, hi, h4⟩ := attr_live d.inv hc hs
    rcases d.units it hi with h1 | h1
    · obtain ⟨i, h2, h3⟩ := List.mem_map.mp h1
      exact hd i h2 (h3.trans h4)
    · omega

/-- **No managed listener at all of a destroyed media element or instance is left**
    (event.attach.teardown-media): `it` is a live unit of the page `P` whose listeners its destruction
    removes, a media element (`flat`) or an instance (`tear_units`). When it is not live any more after the
    operations `os`, then after any further operations `os'` no managed listener of any of its event
    attributes is requested or on a node, whatever the mark `tr` that the model gave to the listener, and no
    event dispatched since `os` calls one. -/
theorem teardown_unit {P : Page} (h : Reach dl n P) {it : It} (hi : it ∈ P.units) (ht : it.tear = true)
    {os : List WOp} (hd : ∀ i ∈ (P.steps dl n os).units, i.u ≠ it.u) (os' : List WOp) (k : Nat) (tr : Bool) :
    (∀ y t e, e ∈ ((P.steps dl n os).steps dl n os').m.ms y t → e.2.src ≠ .attr it.u k tr) ∧
    (∀ z t bub, ∀ c ∈ ((P.steps dl n os).steps dl n os').m.log z t bub, c.h.src ≠ .attr it.u k tr) ∧
    ∃ new, ((P.steps dl n os).steps dl n os').m.out = (P.steps dl n os).m.out ++ new ∧
      ∀ f ∈ new, ∀ c ∈ f.log, c.h.src ≠ .attr it.u k tr := by
  have hu := (h.inv.world.inv.ltU it hi).1
  have e0 := (h.later os).evo
  cases tr with
  | true => exact teardown_media (h.steps os) (Nat.lt_of_lt_of_le hu e0.next) hd os' k
  | false =>
    have base : ∀ {m}, Evo (fun _ => True) P.m m → ∀ y t e, e ∈ m.ms y t → e.2.src ≠ .attr it.u k false := by
      intro m hv y t e he hs
      rcases hv.ms y t e he with h1 | ⟨_, h1⟩
      · have := attr_tear h hi h1 hs
        rw [ht] at this; cases this
      · have : P.world.m.next ≤ it.u := h1 _ _ _ hs
        omega
    have calls : ∀ {m E}, Inv dl m E → Evo (fun _ => True) P.m m → ∀ z t bub, ∀ c ∈ m.log z t bub,
        c.h.src ≠ .attr it.u k false := by
      intro m E hI hv z t bub c hc hs
      rcases call_cases hI hc with ⟨_, e, _⟩ | ⟨_, ⟨_, _, hm, _⟩ | ⟨_, _, _, _, _, e⟩⟩
      · rw [hs] at e; cases e
      · exact base hv _ _ _ hm hs
      · rw [hs] at e; cases e
    have ht' := (h.steps os).later os'
    obtain ⟨new, e, hf⟩ := ht'.out
    refine ⟨base (e0.trans ht'.evo), calls ((h.steps os).steps os').inv.world.inv (e0.trans ht'.evo), new, e,
      fun f hm c hc => ?_⟩
    obtain ⟨m, E, d⟩ := hf f hm
    rw [d.log] at hc
    exact calls d.inv (e0.trans d.evo) _ _ _ c hc

/-- `unmount` destroys the effects of the component (sec-unmount), so `teardown_media` applies to its
    units. -/
theorem unmount_destroys {P : Page} (h : Reach dl n P) (hb : P.world.broken = false) {i : Nat} {t : Mt}
    (ht : P.world.mounts[i]? = some t) : ∀ v ∈ us t.live, v < (P.step dl n (.unmount i)).m.next ∧
      ∀ it ∈ (P.step dl n (.unmount i)).units, it.u ≠ v := by
  obtain ⟨p1, _⟩ := flats_erase ht
  have h0 : Inv dl P.m (flat t.root t.live ++ flats (P.world.mounts.eraseIdx i)) := h.inv.world.inv.perm p1.symm
  have hu : (P.step dl n (.unmount i)).units = flats (P.world.mounts.eraseIdx i) := by
    simp only [Page.step, hb, stepW, unmountW, ht, Page.units]; rfl
  intro v hv
  rw [← flat_us t.live t.root] at hv
  obtain ⟨i0, h1, rfl⟩ := List.mem_map.mp hv
  refine ⟨Nat.lt_of_lt_of_le (h0.ltU i0 (List.mem_append_left _ h1)).1
    (page_step dl n h.inv (R := fun _ => True) (.unmount i) (fun _ _ => trivial)).2.evo.next, fun it hi e => ?_⟩
  rw [hu] at hi
  have := h0.nodupU
  rw [List.map_append, List.nodup_append] at this
  exact this.2.2 _ (List.mem_map_of_mem h1) _ (List.mem_map_of_mem hi) e.symm

/-- The unit `u` is in the branch for the value `cur` of an if block on the state variable `s`. -/
def Under (s : Nat) (cur : Bool) (u : Nat) : Live → Prop
  | .nil => False
  | .el _ _ _ _ _ b r | .inst _ _ _ _ b r => Under s cur u b ∨ Under s cur u r
  | .ifb s' cur' _ _ b r => (s = s' ∧ cur = cur' ∧ u ∈ us b) ∨ Under s cur u b ∨ Under s cur u r

theorem under_us {s : Nat} {cur : Bool} {u : Nat} : ∀ {L : Live}, Under s cur u L → u ∈ us L
  | .el _ _ _ _ _ b r, h | .inst _ _ _ _ b r, h => by
    simp only [us, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact .inr (.inl (under_us h))
    · exact .inr (.inr (under_us h))
  | .ifb _ _ _ _ b r, h => by
    simp only [us, List.mem_append]
    rcases h with ⟨_, _, h⟩ | h | h
    · exact .inl h
    · exact .inl (under_us h)
    · exact .inr (under_us h)

theorem nodup_us {m : M} {p : Nat} {L : Live} {E : List It} (h : Inv dl m (flat p L ++ E)) : (us L).Nodup := by
  have := h.nodupU
  rw [List.map_append, List.nodup_append, flat_us] at this
  exact this.1

/-- A unit that an update leaves live is in the same branches. -/
theorem upd_under {s : Nat} {cur : Bool} {u : Nat} : ∀ (L : Live) (p : Nat) (m : M) (E : List It), LOk L → Ord L →
    Inv dl m (flat p L ++ E) → p < m.doc.size → p ≠ 1 → u < m.next → Under s cur u L →
    u ∈ us (upd dl p L m).2.1 → Under s cur u (upd dl p L m).2.1
  | .el u' x d ran tds b r, p, m, E, hk, ho, h, hp, hp1, hu, hun, hl => by
    have hnd := nodup_us h
    simp only [us, List.nodup_cons, List.mem_append, List.nodup_append] at hnd
    obtain ⟨x3, xsz, _⟩ := h.tree _ (by simp only [flat]; exact List.mem_cons_self ..) x rfl
    have h1 : Inv dl m (flat x b ++ (⟨u', some x, p, true, d.media, none, d.attrs.map fun a => (x, a),
      bindPairs d.binds, tds⟩ :: (flat p r ++ E))) := h.perm (by perm_units)
    have hb := upd_inv dl b x m _ hk.1 ho.1 h1 xsz (by omega)
    have ib := upd_under (s := s) (cur := cur) (u := u) b x m _ hk.1 ho.1 h1 xsz (by omega) hu
    simp only [upd] at hl ⊢
    generalize upd dl x b m = q at *
    have h2 : Inv dl q.1 (flat p r ++ (⟨u', some x, p, true, d.media, none, d.attrs.map fun a => (x, a),
      bindPairs d.binds, tds⟩ :: (flat x q.2.1 ++ E))) := hb.inv.perm (by perm_units)
    have hp' := Nat.lt_of_lt_of_le hp (hb.evo fun _ => True).size
    have hu' := Nat.lt_of_lt_of_le hu (hb.evo fun _ => True).next
    have hr := upd_inv dl r p q.1 _ hk.2 ho.2 h2 hp' hp1
    have ir := upd_under (s := s) (cur := cur) (u := u) r p q.1 _ hk.2 ho.2 h2 hp' hp1 hu'
    generalize upd dl p r q.1 = w at *
    simp only [us, List.mem_cons, List.mem_append] at hl
    rcases hun with hun | hun
    · have hm := under_us hun
      rcases hl with rfl | hl | hl
      · exact absurd (.inl hm) hnd.1
      · exact .inl (ib hun hl)
      · rcases hr.units u hl with hl | hl
        · exact absurd rfl (hnd.2.2.2 u hm u hl)
        · omega
    · have hm := under_us hun
      rcases hl with rfl | hl | hl
      · exact absurd (.inr hm) hnd.1
      · rcases hb.units u hl with hl | hl
        · exact absurd rfl (hnd.2.2.2 u hl u hm)
        · omega
      · exact .inr (ir hun hl)
  | .inst u' hi sp tds b r, p, m, E, hk, ho, h, hp, hp1, hu, hun, hl => by
    have hnd := nodup_us h
    simp only [us, List.nodup_cons, List.mem_append, List.nodup_append] at hnd
    have h1 : Inv dl m (flat p b ++ (⟨u', none, p, false, true, some hi, sp, [], tds⟩ :: (flat p r ++ E))) :=
      h.perm (by perm_units)
    have hb := upd_inv dl b p m _ hk.1 ho.2.1 h1 hp hp1
    have ib := upd_under (s := s) (cur := cur) (u := u) b p m _ hk.1 ho.2.1 h1 hp hp1 hu
    simp only [upd] at hl ⊢
    generalize upd dl p b m = q at *
    have h2 : Inv dl q.1 (flat p r ++ (⟨u', none, p, false, true, some hi, sp, [], tds⟩ :: (flat p q.2.1 ++ E))) :=
      hb.inv.perm (by perm_units)
    have hp' := Nat.lt_of_lt_of_le hp (hb.evo fun _ => True).size
    have hu' := Nat.lt_of_lt_of_le hu (hb.evo fun _ => True).next
    have hr := upd_inv dl r p q.1 _ hk.2 ho.2.2 h2 hp' hp1
    have ir := upd_under (s := s) (cur := cur) (u := u) r p q.1 _ hk.2 ho.2.2 h2 hp' hp1 hu'
    generalize upd dl p r q.1 = w at *
    simp only [us, List.mem_cons, List.mem_append] at hl
    rcases hun with hun | hun
    · have hm := under_us hun
      rcases hl with rfl | hl | hl
      · exact absurd (.inl hm) hnd.1
      · exact .inl (ib hun hl)
      · rcases hr.units u hl with hl | hl
        · exact absurd rfl (hnd.2.2.2 u hm u hl)
        · omega
    · have hm := under_us hun
      rcases hl with rfl | hl | hl
      · exact absurd (.inr hm) hnd.1
      · rcases hb.units u hl with hl | hl
        · exact absurd rfl (hnd.2.2.2 u hl u hm)
        · omega
      · exact .inr (ir hun hl)
  | .ifb s' cur' a c b r, p, m, E, hk, ho, h, hp, hp1, hu, hun, hl => by
    have hnd := nodup_us h
    simp only [us, List.nodup_append] at hnd
    have h1 : Inv dl m (flat p b ++ (flat p r ++ E)) := h.perm (by perm_units)
    simp only [upd] at hl ⊢
    split at hl
    · rename_i hs
      rw [ite_eq_left hs]
      have hb := upd_inv dl b p m _ hk.2.2.1 ho.1 h1 hp hp1
      have ib := upd_under (s := s) (cur := cur) (u := u) b p m _ hk.2.2.1 ho.1 h1 hp hp1 hu
      generalize upd dl p b m = q at *
      have h2 : Inv dl q.1 (flat p r ++ (flat p q.2.1 ++ E)) := hb.inv.perm (by perm_units)
      have hp' := Nat.lt_of_lt_of_le hp (hb.evo fun _ => True).size
      have hu' := Nat.lt_of_lt_of_le hu (hb.evo fun _ => True).next
      have hr := upd_inv dl r p q.1 _ hk.2.2.2 ho.2 h2 hp' hp1
      have ir := upd_under (s := s) (cur := cur) (u := u) r p q.1 _ hk.2.2.2 ho.2 h2 hp' hp1 hu'
      generalize upd dl p r q.1 = w at *
      simp only [us, List.mem_append] at hl
      have inb : u ∈ us b → u ∈ us q.2.1 := fun hm => by
        rcases hl with hl | hl
        · exact hl
        · rcases hr.units u hl with hl | hl
          · exact absurd rfl (hnd.2.2 u hm u hl)
          · omega
      rcases hun with ⟨e1, e2, hm⟩ | hun | hun
      · exact .inl ⟨e1, e2, inb hm⟩
      · exact .inr (.inl (ib hun (inb (under_us hun))))
      · have hm := under_us hun
        rcases hl with hl | hl
        · rcases hb.units u hl with hl | hl
          · exact absurd rfl (hnd.2.2 u hl u hm)
          · omega
        · exact .inr (.inr (ir hun hl))
    · rename_i hs
      rw [ite_eq_right hs]
      have hd := destroy_inv h1
      have hg := gone_destroy h1
      generalize destroy b m = m1 at *
      have hb := build_inv dl false (if m.sig s' then a else c) p m1 (flat p r ++ E)
        (by split; exact hk.1; exact hk.2.1) hd.1 (by rw [hg.size]; exact hp) hp1
      generalize build dl false p (if m.sig s' then a else c) m1 = q at *
      have hq0 := (hd.2 fun _ => True).trans (hb.evo _)
      -- the units of the new branch are new
      have hnew : ∀ v ∈ us q.2.1, m.next ≤ v := by
        intro v hv
        rw [← flat_us q.2.1 p] at hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        exact Nat.le_trans (hd.2 fun _ => True).next (hb.newU i hi).1
      have hm : ∀ v ∈ us (if q.2.2 = .ok then q.2.1 else Live.nil), m.next ≤ v := by
        intro v hv; split at hv
        · exact hnew v hv
        · cases hv
      have rest : ∀ m2 E2, Inv dl m2 (flat p r ++ E2) → Evo (fun _ => True) m m2 → u ∈ us (upd dl p r m2).2.1 →
          Under s cur u r := by
        intro m2 E2 h2 ev hl2
        have hr := upd_inv dl r p m2 _ hk.2.2.2 ho.2 h2 (Nat.lt_of_lt_of_le hp ev.size) hp1
        have hmr : u ∈ us r := by
          rcases hr.units u hl2 with hl2 | hl2
          · exact hl2
          · have := ev.next; omega
        rcases hun with ⟨_, _, hm⟩ | hun | hun
        · exact absurd rfl (hnd.2.2 u hm u hmr)
        · exact absurd rfl (hnd.2.2 u (under_us hun) u hmr)
        · exact hun
      simp only [us, List.mem_append] at hl
      rcases hl with hl | hl
      · have := hm u hl; omega
      · split at hl
        · rename_i hok
          have h2 : Inv dl q.1 (flat p r ++ (flat p q.2.1 ++ E)) := hb.inv.perm (by perm_units)
          rw [ite_eq_left hok]
          exact .inr (.inr (upd_under r p q.1 _ hk.2.2.2 ho.2 h2 (Nat.lt_of_lt_of_le hp hq0.size) hp1
            (Nat.lt_of_lt_of_le hu hq0.next) (rest _ _ h2 hq0 hl) hl))
        · rename_i hok
          have hd' := destroy_inv hb.inv
          have hq1 := hq0.trans (hd'.2 _)
          rw [ite_eq_right hok]
          exact .inr (.inr (upd_under r p _ _ hk.2.2.2 ho.2 hd'.1 (Nat.lt_of_lt_of_le hp hq1.size) hp1
            (Nat.lt_of_lt_of_le hu hq1.next) (rest _ _ hd'.1 hq1 hl) hl))

/-- After a completed Flush, a unit that is still live was not in a branch for the other value of the
    condition: **a Flush destroys the effects of the branch of an if block whose condition changed**
    (sec-if-block), so `teardown_media` applies to its units. -/
theorem updAll_under {s : Nat} {cur : Bool} {u : Nat} : ∀ (ts : List Mt) (m : M) (E : List It),
    Inv dl m (flats ts ++ E) → (∀ t ∈ ts, LOk t.live ∧ Ord t.live) →
    (∀ t ∈ ts, t.root < m.doc.size ∧ t.root ≠ 1) → u < m.next → (∃ t ∈ ts, Under s cur u t.live) →
    (∃ t ∈ (updAll dl ts m).2.1, u ∈ us t.live) → ∃ t ∈ (updAll dl ts m).2.1, Under s cur u t.live
  | [], _, _, _, _, _, _, ⟨_, h, _⟩, _ => by cases h
  | t :: ts, m, E, h, hg, hr, hu, hun, hl => by
    have h0 : Inv dl m (flat t.root t.live ++ (flats ts ++ E)) := by simpa [flats] using h
    obtain ⟨g1, g2⟩ := hg t (by simp)
    obtain ⟨r1, r2⟩ := hr t (by simp)
    have hdis : ∀ v ∈ us t.live, ∀ t' ∈ ts, v ∉ us t'.live := by
      intro v hv t' ht' hv'
      have := h0.nodupU
      rw [List.map_append, List.nodup_append, flat_us] at this
      refine this.2.2 v hv v ?_ rfl
      rw [List.map_append]
      refine List.mem_append_left _ ?_
      rw [← flat_us t'.live t'.root] at hv'
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hv'
      exact List.mem_map.mpr ⟨i, mem_flats.mpr ⟨t', ht', hi⟩, e⟩
    have hq := upd_inv dl t.live t.root m _ g1 g2 h0 r1 r2
    have iq := upd_under (s := s) (cur := cur) (u := u) t.live t.root m _ g1 g2 h0 r1 r2 hu
    simp only [updAll] at hl ⊢
    generalize upd dl t.root t.live m = q at *
    have h1 : Inv dl q.1 (flats ts ++ (flat t.root q.2.1 ++ E)) :=
      hq.inv.perm (by rw [List.perm_iff_count]; intro z; simp only [List.count_append]; omega)
    have hg1 := fun t ht => hg t (List.mem_cons_of_mem _ ht)
    have hr1 : ∀ t ∈ ts, t.root < q.1.doc.size ∧ t.root ≠ 1 := fun t ht =>
      ⟨Nat.lt_of_lt_of_le (hr t (List.mem_cons_of_mem _ ht)).1 (hq.evo fun _ => True).size,
        (hr t (List.mem_cons_of_mem _ ht)).2⟩
    have hu1 := Nat.lt_of_lt_of_le hu (hq.evo fun _ => True).next
    have hw := (updAll_inv dl ts q.1 _ h1 hg1 hr1).2.2.2.2.2
    have iw := updAll_under (s := s) (cur := cur) (u := u) ts q.1 _ h1 hg1 hr1 hu1
    generalize updAll dl ts q.1 = w at *
    have hw' : ∀ t' ∈ w.2.1, u ∈ us t'.live → ∃ t ∈ ts, u ∈ us t.live := by
      intro t' ht' hv'
      rw [← flat_us t'.live t'.root] at hv'
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hv'
      rcases hw i (mem_flats.mpr ⟨t', ht', hi⟩) with h2 | h2
      · obtain ⟨i', h3, h4⟩ := List.mem_map.mp h2
        obtain ⟨t2, h5, h6⟩ := mem_flats.mp h3
        exact ⟨t2, h5, by rw [← e, ← h4]; exact mem_us h6⟩
      · omega
    obtain ⟨t1, ht1, hun⟩ := hun
    obtain ⟨t2, ht2, hl⟩ := hl
    rcases List.mem_cons.mp ht1 with rfl | ht1
    · rcases List.mem_cons.mp ht2 with rfl | ht2
      · exact ⟨_, List.mem_cons_self .., iq hun hl⟩
      · obtain ⟨t3, h3, h4⟩ := hw' t2 ht2 hl
        exact absurd h4 (hdis u (under_us hun) t3 h3)
    · rcases List.mem_cons.mp ht2 with rfl | ht2
      · rcases hq.units u hl with hl | hl
        · exact absurd (under_us hun) (hdis u hl t1 ht1)
        · omega
      · obtain ⟨t3, h3, h4⟩ := iw ⟨t1, ht1, hun⟩ ⟨t2, ht2, hl⟩
        exact ⟨t3, List.mem_cons_of_mem _ h3, h4⟩

theorem under_ranAll {s : Nat} {cur : Bool} {u : Nat} : ∀ {L : Live}, Under s cur u L → Under s cur u L.ranAll
  | .el _ _ _ _ _ b r, h | .inst _ _ _ _ b r, h => h.imp under_ranAll under_ranAll
  | .ifb _ _ _ _ b r, h => h.imp (fun ⟨a, b, c⟩ => ⟨a, b, by rw [us_ranAll]; exact c⟩)
      (fun h => h.imp under_ranAll under_ranAll)

theorem round_under {s : Nat} {cur : Bool} {u : Nat} {hs : List Nat} {W : World} (h : WInv dl hs W)
    (hu : u < W.m.next) (hun : ∃ t ∈ W.mounts, Under s cur u t.live)
    (hl : ∃ t ∈ (round dl W).mounts, u ∈ us t.live) : ∃ t ∈ (round dl W).mounts, Under s cur u t.live := by
  have h1 := (h.drained (R := fun _ => True)).1
  have key := updAll_under (s := s) (cur := cur) (u := u) W.mounts (drain W.m) [] (by simpa using h1.inv) h1.good
    (fun t ht => by have := h1.hosts _ (h1.roots t ht); exact ⟨this.2, by omega⟩) hu hun
  simp only [round] at hl ⊢
  generalize updAll dl W.mounts (drain W.m) = q at *
  split at hl
  · rename_i hc
    rw [ite_eq_left hc]
    obtain ⟨t, ht, hl⟩ := hl
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    obtain ⟨t2, h2, h3⟩ := key ⟨t', ht', by rwa [us_ranAll] at hl⟩
    exact ⟨_, List.mem_map_of_mem h2, under_ranAll h3⟩
  · rename_i hc
    rw [ite_eq_right hc]; exact key hl

theorem live_back {R : Ref → Prop} {hs : List Nat} {W W' : World} (h : Step dl R hs W W') {u : Nat} (hu : u < W.m.next)
    (hl : ∃ t ∈ W'.mounts, u ∈ us t.live) : ∃ t ∈ W.mounts, u ∈ us t.live := by
  obtain ⟨t', ht', hv'⟩ := hl
  rw [← flat_us t'.live t'.root] at hv'
  obtain ⟨i, hi, e⟩ := List.mem_map.mp hv'
  rcases h.2.units i (mem_flats.mpr ⟨t', ht', hi⟩) with h2 | h2
  · obtain ⟨i', h3, h4⟩ := List.mem_map.mp h2
    obtain ⟨t2, h5, h6⟩ := mem_flats.mp h3
    exact ⟨t2, h5, by rw [← e, ← h4]; exact mem_us h6⟩
  · omega

theorem flush_under {s : Nat} {cur : Bool} {u : Nat} {hs : List Nat} : ∀ (n : Nat) {W : World}, WInv dl hs W →
    u < W.m.next → (∃ t ∈ W.mounts, Under s cur u t.live) → (∃ t ∈ (flush dl n W).mounts, u ∈ us t.live) →
    ∃ t ∈ (flush dl n W).mounts, Under s cur u t.live
  | 0, _, _, _, hun, _ => hun
  | n + 1, W, h, hu, hun, hl => by
    unfold flush at hl ⊢
    split at hl
    · rename_i hc; rw [ite_eq_left hc]; exact hun
    · rename_i hc
      rw [ite_eq_right hc]
      split at hl
      · rename_i hq; rw [ite_eq_left hq]; exact hun
      · rename_i hq
        rw [ite_eq_right hq]
        have h1 := round_step dl (fun _ => True) h
        have hu1 := Nat.lt_of_lt_of_le hu h1.2.evo.next
        have hb := live_back (flush_step dl (fun _ => True) n h1.1) hu1 hl
        exact flush_under n h1.1 hu1 (round_under h hu hun hb) hl

theorem under_cur {σ : Nat → Bool} {s : Nat} {cur : Bool} {u : Nat} : ∀ {L : Live}, Under s cur u L →
    L.dirty σ = false → σ s = cur
  | .el _ _ _ _ _ b r, h, hd | .inst _ _ _ _ b r, h, hd => by
    simp only [Live.dirty, Bool.or_eq_false_iff] at hd
    rcases h with h | h
    · exact under_cur h hd.1
    · exact under_cur h hd.2
  | .ifb _ _ _ _ b r, h, hd => by
    simp only [Live.dirty, Bool.or_eq_false_iff] at hd
    rcases h with ⟨rfl, rfl, _⟩ | h | h
    · simpa using hd.1.1
    · exact under_cur h hd.1.2
    · exact under_cur h hd.2

/-- **A completed Flush destroys the effects of the branch of an if block whose condition has changed**
    (sec-if-block): when `u` was in the branch for the value `cur` of the state variable `s`, and `s` has
    another value after the Flush, `u` is not live, so `teardown_media` applies to it. -/
theorem if_destroys {P : Page} (h : Reach dl n P) {o : WOp} (ho : o = .flush ∨ o = .microtask)
    (hb : (P.step dl n o).world.broken = false) (hf : (P.step dl n o).world.finished = true) {s : Nat}
    {cur : Bool} {u : Nat} (hu : ∃ t ∈ P.world.mounts, Under s cur u t.live) (hs : (P.step dl n o).m.sig s ≠ cur) :
    u < (P.step dl n o).m.next ∧ ∀ it ∈ (P.step dl n o).units, it.u ≠ u := by
  have hb0 : P.world.broken = false := by
    cases hc : P.world.broken with
    | false => rfl
    | true => simp only [Page.step, hc, ite_true] at hb; cases hb
  have hw := h.inv.world
  have hun : u < P.m.next := by
    obtain ⟨t, ht, hu⟩ := hu
    have := under_us hu
    rw [← flat_us t.live t.root] at this
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp this
    exact (hw.inv.ltU i (mem_flats.mpr ⟨t, ht, hi⟩)).1
  refine ⟨Nat.lt_of_lt_of_le hun (h.later [o]).evo.next, fun it hi e => ?_⟩
  obtain ⟨t, ht, hi⟩ := mem_flats.mp hi
  have hl : ∃ t ∈ (P.step dl n o).world.mounts, u ∈ us t.live := ⟨t, ht, by rw [← e]; exact mem_us hi⟩
  have key : ∃ W : World, (P.step dl n o).world = flush dl n W ∧
      ((∃ t ∈ (flush dl n W).mounts, u ∈ us t.live) → ∃ t ∈ (flush dl n W).mounts, Under s cur u t.live) := by
    rcases ho with rfl | rfl
    · exact ⟨P.world, by simp only [Page.step, hb0, stepW]; rfl, flush_under n hw hun hu⟩
    · exact ⟨{ P.world with m := drain P.world.m }, by simp only [Page.step, hb0, stepW]; rfl,
        flush_under n (hw.drained (R := fun _ => True)).1 hun hu⟩
  obtain ⟨W, e1, hk⟩ := key
  simp only [Page.m] at hs
  rw [e1] at hb hf hl hs
  obtain ⟨t', ht', hu'⟩ := hk hl
  have hq := flush_quiet dl n W hb hf
  simp only [World.quiet, Bool.and_eq_true, List.all_eq_true] at hq
  have := (hq.2 t' ht').1
  exact hs (under_cur hu' (by simpa using this))

/-! ## event.managed.pointer-timing -/

/-- Only the listeners of `pointer`, `touch` and `wheel` event types are delayed. -/
theorem only_delayed {P : Page} (h : Reach dl n P) : ∀ p ∈ P.m.queue, dl p.type = true ∧ mayDelay p.type = true := by
  intro p hp
  simpa [defers] using (h.inv.world.inv.qok p hp).1

/-- The operation `o` is a microtask checkpoint, or a Flush that completes. -/
def Checkpoint (dl : String → Bool) (n : Nat) (P : Page) (o : WOp) : Prop := P.world.broken = false ∧
  (o = .microtask ∨ (o = .flush ∧ (P.step dl n o).world.broken = false ∧ (P.step dl n o).world.finished = true))

theorem checkpoint_queue {P : Page} (h : Reach dl n P) {o : WOp} (hc : Checkpoint dl n P o) :
    ∀ p ∈ (P.step dl n o).m.queue, p.removed = false → P.m.next ≤ p.h.id := by
  obtain ⟨hb, rfl | ⟨rfl, h1, h2⟩⟩ := hc
  · have hd := h.inv.world.drained (R := fun _ => True)
    have hf := (flush_step dl (fun _ => True) n hd.1).2.evo
    have e : (P.step dl n .microtask).m = (flush dl n { P.world with m := drain P.world.m }).m := by
      simp only [Page.step, hb, stepW]; rfl
    intro p hp hr
    rw [e] at hp
    rcases hf.queue p hp hr with ⟨q, hq, _⟩ | h3
    · cases hq
    · exact h3
  · rw [flushed (.inl rfl) h1 h2]; simp

/-- **A managed listener is added no later than the next microtask checkpoint or the end of the next
    Flush** (event.managed.pointer-timing): each managed listener that was requested before (`hi`), of user
    code or of an event attribute, and that is not removed (`he`, `M.ms`), is on its node after the
    checkpoint `o`, and after all later operations `os` as long as it is not removed. -/
theorem listener_added {P : Page} (h : Reach dl n P) {o : WOp} (hc : Checkpoint dl n P o) (os : List WOp)
    {y : Nat} {t : String} {e : Bool × H} (he : e ∈ ((P.step dl n o).steps dl n os).m.ms y t)
    (hi : e.2.id < P.m.next) :
    .managed t e.1 e.2 ∈ (((P.step dl n o).steps dl n os).m.doc.nd y).listeners :=
  placed ((h.step o).later os).evo (h.later [o]).evo.next (checkpoint_queue h hc) he hi

theorem idx_unique {l : List Ref} (hp : (l.map (·.id)).Pairwise (· < ·)) {i j : Nat} {r : Ref} (hi : l[i]? = some r)
    (hj : l[j]? = some r) : i = j := by
  have hn : (l.map (·.id)).Nodup := hp.imp (fun h e => by omega)
  exact inj_of hn (x := r.id) (by rw [List.getElem?_map, hi]; rfl) (by rw [List.getElem?_map, hj]; rfl)

/-- A program that does not call the function that `on` returned as its `i`-th result removes no other
    listener. -/
theorem onlyOff_index {i : Nat} {r : Ref} : ∀ (os : List WOp) {P : Page}, PInv dl P → P.m.handles[i]? = some r →
    (∀ o ∈ os, o ≠ .off i) → OnlyOff dl n (· ≠ r) P os
  | [], _, _, _, _ => trivial
  | o :: os, P, h, hi, ho => by
    have hs := page_step dl n h (R := fun _ => True) o (fun _ _ => trivial)
    refine ⟨?_, onlyOff_index os hs.1 ?_ (fun o ho' => ho o (List.mem_cons_of_mem _ ho'))⟩
    · rintro r' ⟨j, rfl, hj⟩ rfl
      exact ho _ (List.mem_cons_self ..) (by rw [idx_unique h.world.handles hj hi])
    · obtain ⟨more, e⟩ := hs.2.handles
      show ((P.step dl n o).world.m.handles)[i]? = _
      rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi

/-- **A listener that `on` requested receives events from the next microtask checkpoint or completed Flush
    on, until the program removes it** (event.managed.pointer-timing): `P0` is the page after
    `on(x, t, …)`, `os` the operations before the checkpoint `o`, which may be none, and `os'` those after
    it; none of them calls the function that `on` returned. Every event of the type `t` whose path contains
    `x` calls the handler, or a call before it prevented that. -/
theorem on_reached {P : Page} (h : Reach dl n P) (hb : P.world.broken = false) {tg : Tg} {x : Nat}
    (hx : P.m.node tg = some x) (t : String) (c : Bool) (lab : Nat) (os os' : List WOp) {o : WOp}
    (hos : ∀ w ∈ os ++ o :: os', w ≠ .off P.m.handles.length)
    (hc : Checkpoint dl n ((P.step dl n (.on tg t c lab)).steps dl n os) o) :
    let m := ((((P.step dl n (.on tg t c lab)).steps dl n os).step dl n o).steps dl n os').m
    let g : H := ⟨P.m.next, .user, lab, {}⟩
    .managed t c g ∈ (m.doc.nd x).listeners ∧
      ∀ (z : Nat) (bub : Bool) (j : Nat), (nodesOf (m.path z))[j]? = some x → c = true ∨ j ∈ bubbleEntries (m.path z) bub →
        (⟨g, x, x, .managed, c⟩ : Call H) ∈ m.log z t bub ∨ Prevented H.eff (m.path z) c j (m.log z t bub) := by
  intro m g
  have hx0 := h.inv.node hx
  have h0 := h.step (.on tg t c lab)
  have hdo : (P.step dl n (.on tg t c lab)).m = userOn dl x t c lab P.m := by
    simp only [Page.step, hb, stepW, Page.m] at hx ⊢
    rw [hx]; rfl
  obtain ⟨_, _, _, _, _, nx, _, _, _, _, ms, _⟩ :=
    addManaged_eq dl x t c .user lab {} h.inv.world.inv.dinv hx0 h.inv.world.inv.qok
  have hin : (c, g) ∈ (P.step dl n (.on tg t c lab)).m.ms x t := by
    rw [hdo, show (userOn dl x t c lab P.m).ms x t = (addManaged dl x t c .user lab {} P.m).ms x t from rfl, ms,
      ite_eq_left ⟨rfl, rfl⟩]
    simp [g]
  have hlt : g.id < (P.step dl n (.on tg t c lab)).m.next := by
    rw [hdo]; show P.m.next < (addManaged dl x t c .user lab {} P.m).next
    rw [nx]; exact Nat.lt_succ_self _
  have hh : (P.step dl n (.on tg t c lab)).m.handles[P.m.handles.length]? = some ⟨x, P.m.next⟩ := by
    rw [hdo]; simp [userOn]
  have hall : ((P.step dl n (.on tg t c lab)).steps dl n (os ++ o :: os')) =
      (((P.step dl n (.on tg t c lab)).steps dl n os).step dl n o).steps dl n os' := by simp [Page.steps]
  have hoff := onlyOff_index (n := n) (os ++ o :: os') h0.inv hh hos
  have ht := (page_steps dl n _ h0.inv hoff).2
  rw [hall] at ht
  have hm : (c, g) ∈ m.ms x t := (ht.evo.user x t _ hin rfl).resolve_right (by simp [g])
  have hl : .managed t c g ∈ (m.doc.nd x).listeners :=
    listener_added (h0.steps os) hc os' hm (Nat.lt_of_lt_of_le hlt (h0.later os).evo.next)
  have hd := (((h0.steps os).step o).steps os').inv.world.inv.dinv
  exact ⟨hl, fun z bub j hj hph =>
    managed_or_prevented (m.doc.env H.eff t false z) (eventPath_ok hd false z) bub {} hj hl hph⟩

/-- **A listener that user code removes never receives events afterwards, also when it had not been added
    yet** (event.managed.pointer-timing): `i` is the index of the call of `on`, `r` its node and number.
    After its function is called and any operations `os`, the listener is not on its node nor still to be
    added, and no dispatch since calls it. -/
theorem removed_never {P : Page} (h : Reach dl n P) (hb : P.world.broken = false) {i : Nat} {r : Ref}
    (hr : P.m.handles[i]? = some r) (os : List WOp) :
    let P' := (P.step dl n (.off i)).steps dl n os
    (∀ t e, e ∈ P'.m.ms r.node t → e.2.id ≠ r.id) ∧
    (∀ z t bub, ∀ c ∈ P'.m.log z t bub, c.kind = .managed → c.node = r.node → c.h.id ≠ r.id) ∧
    ∃ new, P'.m.out = P.m.out ++ new ∧ ∀ f ∈ new, ∀ c ∈ f.log, c.kind = .managed → c.node = r.node → c.h.id ≠ r.id := by
  intro P'
  have h0 := h.step (.off i)
  have hdo : (P.step dl n (.off i)).m = removeRef P.m r := by
    simp only [Page.step, hb, stepW, Page.m] at hr ⊢
    rw [hr]; rfl
  have g := gone_refs dl [r] P.m h.inv.world.inv.dinv h.inv.world.inv.qok
  simp only [List.foldl_cons, List.foldl_nil] at g
  have hlt := (h.inv.world.inv.handles r (List.mem_of_getElem? hr)).1
  have base : ∀ m, Evo (fun _ => True) (P.step dl n (.off i)).m m → ∀ t e, e ∈ m.ms r.node t → e.2.id ≠ r.id := by
    intro m hv t e he hid
    rw [hdo] at hv
    rcases hv.ms _ _ e he with h1 | ⟨h1, _⟩
    · rw [g.ms] at h1
      have := (List.mem_filter.mp h1).2
      simp [hid] at this
    · rw [g.next] at h1; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (by rw [← hid]; exact h1))
  have calls : ∀ {m E}, Inv dl m E → Evo (fun _ => True) (P.step dl n (.off i)).m m → ∀ z t bub, ∀ c ∈ m.log z t bub,
      c.kind = .managed → c.node = r.node → c.h.id ≠ r.id := by
    intro m E hI hv z t bub c hc hk hn
    rcases call_cases hI hc with ⟨e, _⟩ | ⟨_, ⟨_, _, hm, _⟩ | ⟨e, _⟩⟩
    · rw [hk] at e; cases e
    · rw [hn] at hm; exact base m hv t _ hm
    · rw [hk] at e; cases e
  have ht := h0.later os
  obtain ⟨new, e, hf⟩ := ht.out
  refine ⟨base _ ht.evo, calls (h0.steps os).inv.world.inv ht.evo, new, ?_, fun f hm c hc => ?_⟩
  · rw [show P'.m.out = _ from e, hdo]; rfl
  · obtain ⟨m, E, d⟩ := hf f hm
    rw [d.log] at hc
    exact calls d.inv d.evo _ _ _ c hc

/-! ## event.special.parent-first -/

/-- The instance `u` renders the unit `v`, directly or through other instances and blocks. -/
def Renders : Live → Nat → Nat → Prop
  | .nil, _, _ => False
  | .el _ _ _ _ _ b r, u, v | .ifb _ _ _ _ b r, u, v => Renders b u v ∨ Renders r u v
  | .inst u' _ _ _ b r, u, v => (u = u' ∧ v ∈ us b) ∨ Renders b u v ∨ Renders r u v

theorem renders_ids : ∀ {L : Live} {p u v : Nat}, Ord L → Renders L u v →
    ∃ it ∈ flat p L, it.u = u ∧ it.reg = false ∧ ∃ h, it.hi = some h ∧ h ≤ v
  | .el _ x _ _ _ b r, p, u, v, ho, hr => by
    rcases hr with hr | hr
    · obtain ⟨it, a, b⟩ := renders_ids (p := x) ho.1 hr; exact ⟨it, by simp [flat, a], b⟩
    · obtain ⟨it, a, b⟩ := renders_ids (p := p) ho.2 hr; exact ⟨it, by simp [flat, a], b⟩
  | .ifb _ _ _ _ b r, p, u, v, ho, hr => by
    rcases hr with hr | hr
    · obtain ⟨it, a, b⟩ := renders_ids (p := p) ho.1 hr; exact ⟨it, by simp [flat, a], b⟩
    · obtain ⟨it, a, b⟩ := renders_ids (p := p) ho.2 hr; exact ⟨it, by simp [flat, a], b⟩
  | .inst u' hi sp tds b r, p, u, v, ho, hr => by
    rcases hr with ⟨rfl, hv⟩ | hr | hr
    · exact ⟨_, by simp only [flat]; exact List.mem_cons_self .., rfl, rfl, hi, rfl, ho.1 v hv⟩
    · obtain ⟨it, a, b⟩ := renders_ids (p := p) ho.2.1 hr; exact ⟨it, by simp [flat, a], b⟩
    · obtain ⟨it, a, b⟩ := renders_ids (p := p) ho.2.2 hr; exact ⟨it, by simp [flat, a], b⟩

/-- **The listeners of the special elements of an instance are requested when it is initialized, before
    anything that it renders is instantiated** (event.special.parent-first): the numbers of listeners and
    units are given in the order in which they are created, and every listener of the instance `u` has a
    smaller number than every unit `v` that it renders, and so than every listener of `v`, whatever the
    position of the special elements in the template, and also when `v` was instantiated later by an if
    block. -/
theorem parent_listeners_first {P : Page} (h : Reach dl n P) {t : Mt} (ht : t ∈ P.world.mounts) {u v : Nat}
    (hr : Renders t.live u v) {y y' : Nat} {ty ty' : String} {e e' : Bool × H} (he : e ∈ P.m.ms y ty)
    (he' : e' ∈ P.m.ms y' ty') {k k' : Nat} {tr tr' : Bool} (hs : e.2.src = .attr u k tr)
    (hs' : e'.2.src = .attr v k' tr') : e.2.id < v ∧ v < e'.2.id := by
  have hw := h.inv.world
  obtain ⟨it, hi, rfl, _, hh, h1, h2⟩ := renders_ids (p := t.root) (hw.good t ht).2 hr
  constructor
  · rcases hw.inv.src _ _ e he with e1 | ⟨u', k1, tr1, e1, _, _, h4⟩
    · rw [hs] at e1; cases e1
    · rw [hs] at e1; cases e1
      have := (h4 it (mem_flats.mpr ⟨t, ht, hi⟩) rfl).hi hh h1
      omega
  · rcases hw.inv.src _ _ e' he' with e1 | ⟨u', k1, tr1, e1, h5, _⟩
    · rw [hs'] at e1; cases e1
    · rw [hs'] at e1; cases e1; exact h5

/-- **For one object and phase, the handlers of an ancestor component run before those of the components that
    it renders** (event.special.parent-first): in every dispatch, on any node `z`, no call of a listener of a
    unit `v` that the instance `u` renders comes before a call of a listener of `u` on the same node in the
    same phase. -/
theorem parent_first {P : Page} (h : Reach dl n P) {t : Mt} (ht : t ∈ P.world.mounts) {u v : Nat}
    (hr : Renders t.live u v) (z : Nat) (ty : String) (bub : Bool) :
    (P.m.log z ty bub).Pairwise fun c1 c2 => ¬ ((∃ k tr, c1.h.src = .attr v k tr) ∧ (∃ k tr, c2.h.src = .attr u k tr) ∧
      c1.node = c2.node ∧ c1.capture = c2.capture) := by
  have hI := h.inv.world.inv
  refine (managed_order hI z ty bub).imp_of_mem ?_
  rintro c1 c2 m1 m2 ho ⟨⟨k, tr, h1⟩, ⟨k', tr', h2⟩, hn, hc⟩
  have hm : ∀ {c u k tr}, c ∈ P.m.log z ty bub → c.h.src = .attr u k tr →
      c.kind = .managed ∧ (c.capture, c.h) ∈ P.m.ms c.node ty := by
    intro c u k tr hc hs
    rcases call_cases hI hc with ⟨_, e, _⟩ | ⟨_, ⟨a, _, b, _⟩ | ⟨_, _, _, _, _, e⟩⟩
    · rw [hs] at e; cases e
    · exact ⟨a, b⟩
    · rw [hs] at e; cases e
  obtain ⟨k1, l1⟩ := hm m1 h1
  obtain ⟨k2, l2⟩ := hm m2 h2
  have a := ho k1 k2 hn hc
  have b := parent_listeners_first h ht hr l2 l1 h2 h1
  simp only at b
  omega

/-- In every dispatch of the program, also by an action, the managed listeners of one node and phase are
    called in the order in which they were requested. -/
theorem request_order {P : Page} (h : Reach dl n P) : ∀ f ∈ P.m.out, f.log.Pairwise fun c1 c2 =>
    c1.kind = .managed → c2.kind = .managed → c1.node = c2.node → c1.capture = c2.capture → c1.h.id < c2.h.id := by
  intro f hf
  obtain ⟨m, E, d⟩ := h.fires f hf
  rw [d.log]; exact managed_order d.inv f.node f.type f.bubbles

/-! ## event.special.failed-mount-teardown -/

/-- After an instantiation is given up and its effects are destroyed, every node that existed before has
    exactly the managed listeners that it had before. -/
theorem abandon_ms {m : M} {E : List It} (h : Inv dl m E) {p : Nat} {q : M × Live × Status} (hq : Built dl m E p q) :
    ∀ y t, y < m.doc.size → (destroy q.2.1 q.1).ms y t = m.ms y t := by
  intro y t hy
  have g := gone_destroy hq.inv
  obtain ⟨added, e1, p1⟩ := hq.grow.ms y t
  rw [g.ms, e1, List.filter_append]
  have h1 : (m.ms y t).filter (fun e => decide ((⟨y, e.2.id⟩ : Ref) ∉ q.2.1.refs)) = m.ms y t := by
    rw [List.filter_eq_self]
    intro e he
    simp only [decide_eq_true_eq]
    intro hc
    have := hq.newR _ hc
    have := h.bound y t e he
    simp only at *; omega
  have h2 : added.filter (fun e => decide ((⟨y, e.2.id⟩ : Ref) ∉ q.2.1.refs)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp only [decide_eq_true_eq, Classical.not_not]
    have hin : e ∈ q.1.ms y t := by rw [e1]; exact List.mem_append_right _ he
    rcases hq.added y t e hin with ho | ⟨it, hi, k, hs⟩
    · have := h.bound y t e ho; have := p1 e he; omega
    · rcases hq.inv.src y t e hin with e2 | ⟨u, k', tr, e2, _, _, h4⟩
      · rw [hs] at e2; cases e2
      · rw [hs] at e2; cases e2
        have ho := h4 it (List.mem_append_left _ hi) rfl
        cases htr : it.tear with
        | true => exact mem_refs.mpr ⟨it, hi, ho.td htr⟩
        | false =>
          exfalso
          have hr : it.reg = true := by
            cases hr : it.reg with
            | true => rfl
            | false => rw [tear_units _ _ it hi hr] at htr; cases htr
          obtain ⟨a, ha, _⟩ := ho.at_
          obtain ⟨⟨x, hx, hp⟩, _⟩ := hq.inv.reg it (List.mem_append_left _ hi) hr
          have : y = x := (hp _ (List.mem_of_getElem? ha)).1
          have := (hq.newU it hi).2 x hx
          omega
  rw [h1, h2, List.append_nil]

/-- **After `mount` or `hydrate` threw, no listener of the instances created so far is left**
    (event.special.failed-mount-teardown): when the number of errors grows, the mounted components are the
    same, and every node that existed before, so also the Window, the document and the body, has exactly the
    managed listeners that it had before, added or still to be added. -/
theorem failed_mount {P : Page} (h : Reach dl n P) {c : Tm} {tg : Tg} {o : WOp}
    (ho : o = .mount c tg ∨ o = .hydrate c tg) (hf : (P.step dl n o).world.errors ≠ P.world.errors) :
    (P.step dl n o).world.mounts = P.world.mounts ∧
      ∀ y t, y < P.m.doc.size → (P.step dl n o).m.ms y t = P.m.ms y t := by
  have hw := h.inv.world
  have fin : ∀ {W : World}, WInv dl P.hosts W → ∀ {r : Nat} {q : M × Live × Status}, Built dl W.m (flats W.mounts) r q →
      (finishMount r q W).errors ≠ W.errors → (finishMount r q W).mounts = W.mounts ∧
        ∀ y t, y < W.m.doc.size → (finishMount r q W).m.ms y t = W.m.ms y t := by
    intro W hW r q hq he
    unfold finishMount at he ⊢
    split at he
    · exact absurd rfl he
    · rename_i hc; rw [ite_eq_right hc]
      exact ⟨rfl, abandon_ms hW.inv hq⟩
  unfold Page.step at hf ⊢
  split at hf
  · exact absurd rfl hf
  rename_i hb
  rw [ite_eq_right hb]
  rcases ho with rfl | rfl
  · simp only [stepW, Page.m] at hf ⊢
    split at hf
    · split at hf
      · rename_i r _ hc
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        exact fin hw (mount_built hw hc.2 hc.1 false) hf
      · exact absurd rfl hf
    · exact absurd rfl hf
  · simp only [stepW, Page.m] at hf ⊢
    split at hf
    · split at hf
      · rename_i r _ hc
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        have hq := mount_built hw hc.2 hc.1 true
        simp only [hydrateW] at hf ⊢
        split at hf
        · rename_i hm
          rw [ite_eq_left hm]
          have hs := (abandon_step (fun _ => True) hw hc.2 hq).1
          obtain ⟨a, b⟩ := fin hs (mount_built hs hc.2 hc.1 false) hf
          refine ⟨a, fun y t hy => ?_⟩
          have := b y t (by
            show y < (destroy _ _).doc.size
            rw [(gone_destroy hq.inv).size]; exact Nat.lt_of_lt_of_le hy hq.grow.size)
          exact Eq.trans this (abandon_ms hw.inv hq y t hy)
        · rename_i hm
          rw [ite_eq_right hm]
          exact fin hw hq hf
      · exact absurd rfl hf
    · exact absurd rfl hf

/-- **A call of `mount` or `hydrate` that mounts nothing leaves no listener**
    (event.special.failed-mount-teardown), whether or not the error was reported: `failed_mount` for every
    call after which the mounted components are the same. -/
theorem not_mounted {P : Page} (h : Reach dl n P) {c : Tm} {tg : Tg} {o : WOp}
    (ho : o = .mount c tg ∨ o = .hydrate c tg) (hf : (P.step dl n o).world.mounts = P.world.mounts) :
    ∀ y t, y < P.m.doc.size → (P.step dl n o).m.ms y t = P.m.ms y t := by
  by_cases he : (P.step dl n o).world.errors = P.world.errors
  · have fin : ∀ {W : World} {r : Nat} {q : M × Live × Status}, (finishMount r q W).errors = W.errors →
        (finishMount r q W).mounts ≠ W.mounts := by
      intro W r q he hm
      unfold finishMount at he hm
      split at he
      · rename_i hc; rw [ite_eq_left hc] at hm
        have := congrArg List.length hm
        simp at this
      · simp at he
    intro y t _
    unfold Page.step at hf he ⊢
    split at hf
    · rename_i hb; rw [ite_eq_left hb]
    rename_i hb
    rw [ite_eq_right hb] at he ⊢
    rcases ho with rfl | rfl
    · simp only [stepW, Page.m] at hf he ⊢
      split
      · rename_i r hr
        rw [hr] at hf he
        simp only at hf he
        split
        · rename_i hc
          rw [ite_eq_left hc] at hf he
          exact absurd hf (fin he)
        · rfl
      · rfl
    · simp only [stepW, Page.m] at hf he ⊢
      split
      · rename_i r hr
        rw [hr] at hf he
        simp only at hf he
        split
        · rename_i hc
          rw [ite_eq_left hc] at hf he
          simp only [hydrateW] at hf he
          split at hf
          · rename_i hm; rw [ite_eq_left hm] at he
            exact absurd hf (fin he)
          · rename_i hm; rw [ite_eq_right hm] at he
            exact absurd hf (fin he)
        · rfl
      · rfl
  · exact (failed_mount h ho he).2

/-- The listeners of the special elements that an instantiation adds: one for each event attribute of each
    special element of the instances `L`, and no other. `ms` and `ms'` are the listeners of the node `y` for
    the type `t` before and after. -/
def Exact (L : Live) (r y : Nat) (t : String) (ms ms' : List (Bool × H)) : Prop :=
  ∃ added, ms' = ms ++ added ∧
    (∀ e ∈ added, ∃ it ∈ flat r L, it.reg = false ∧ ∃ k a, it.ats[k]? = some (y, a) ∧ a.type = t ∧ a.cap = e.1 ∧
      a.lab = e.2.lab ∧ e.2.src = .attr it.u k true) ∧
    ∀ it ∈ flat r L, it.reg = false → ∀ k a, it.ats[k]? = some (y, a) → a.type = t →
      ∃ e ∈ added, e.2.src = .attr it.u k true ∧ e.1 = a.cap ∧ e.2.lab = a.lab ∧
        ∀ e' ∈ ms', e'.2.src = .attr it.u k true → e' = e

theorem built_exact {m : M} {E : List It} (h : Inv dl m E) {p : Nat} {q : M × Live × Status} (hq : Built dl m E p q)
    {y : Nat} (hy : y < 3) (t : String) : Exact q.2.1 p y t (m.ms y t) (q.1.ms y t) := by
  obtain ⟨added, e1, p1⟩ := hq.grow.ms y t
  refine ⟨added, e1, fun e he => ?_, fun it hi hr k a hk ht => ?_⟩
  · have hin : e ∈ q.1.ms y t := by rw [e1]; exact List.mem_append_right _ he
    rcases hq.added y t e hin with ho | ⟨it, hi, k, hs⟩
    · have := h.bound y t e ho; have := p1 e he; omega
    · rcases hq.inv.src y t e hin with e2 | ⟨u, k', tr, e2, _, _, h4⟩
      · rw [hs] at e2; cases e2
      · rw [hs] at e2; cases e2
        obtain ⟨a, ha, h5, h6, h7, _⟩ := (h4 it (List.mem_append_left _ hi) rfl).at_
        have hr : it.reg = false := by
          cases hr : it.reg with
          | false => rfl
          | true =>
            obtain ⟨⟨x, hx, hp⟩, _⟩ := hq.inv.reg it (List.mem_append_left _ hi) hr
            have : y = x := (hp _ (List.mem_of_getElem? ha)).1
            have := (hq.newU it hi).2 x hx
            have := h.size; omega
        exact ⟨it, hi, hr, k, a, ha, h5, h6, h7, by rw [hs, tear_units _ _ it hi hr]⟩
  · have h0 := hq.inv.pres it (List.mem_append_left _ hi) k y a hk
    unfold Has at h0
    rw [ite_eq_right (by simp [hr]), ht, tear_units _ _ it hi hr] at h0
    obtain ⟨i, h0⟩ := h0
    refine ⟨_, ?_, rfl, rfl, rfl, fun e' he' hs => hq.inv.uniq y t e' _ he' h0 ⟨_, _, _, hs⟩ hs⟩
    have h1 := h0
    rw [e1] at h1
    rcases List.mem_append.mp h1 with h1 | h1
    · exfalso
      have a1 := h.bound y t _ h1
      have a2 := (hq.newU it hi).1
      rcases hq.inv.src y t _ h0 with e2 | ⟨u, k', tr, e2, h3, _⟩
      · cases e2
      · simp only at e2 a1 h3; cases e2; omega
    · exact h1

theorem build_shape (hyd : Bool) (c : Tm) (r : Nat) (m : M) : ∃ u hi tds b,
    (build dl hyd r (.comp false c .nil) m).2.1 = .inst u hi c.specials tds b .nil := by
  simp only [build, Bool.false_eq_true, ite_false]
  split <;> exact ⟨_, _, _, _, rfl⟩

/-- **After a hydration that recovers from a mismatch, each event attribute of a special element has exactly
    one managed listener** (event.special.failed-mount-teardown); the same holds for `mount` and for a
    hydration without a mismatch. When the component is mounted, its effects `L` are those of an instance
    with the event attributes `c.specials`, and the listeners of the Window, the document and the body
    (`y < 3`) are those before and, for each event attribute of a special element of an instance of `L`, one
    more, with its phase and handler (`Exact`): the instances of the failed hydration left none. -/
theorem mounted_once {P : Page} (h : Reach dl n P) {c : Tm} {tg : Tg} {o : WOp}
    (ho : o = .mount c tg ∨ o = .hydrate c tg) (hf : (P.step dl n o).world.mounts ≠ P.world.mounts) :
    ∃ r L, (P.step dl n o).world.mounts = P.world.mounts ++ [⟨r, L⟩] ∧
      (∃ u hi tds b, L = .inst u hi c.specials tds b .nil) ∧
      ∀ y t, y < 3 → Exact L r y t (P.m.ms y t) ((P.step dl n o).m.ms y t) := by
  have hw := h.inv.world
  have fin : ∀ {W : World}, WInv dl P.hosts W → ∀ {r : Nat} {q : M × Live × Status}, r ∈ P.hosts →
      Built dl W.m (flats W.mounts) r q →
      (finishMount r q W).mounts ≠ W.mounts → (finishMount r q W).mounts = W.mounts ++ [⟨r, q.2.1⟩] ∧
        ∀ y t, y < 3 → Exact q.2.1 r y t (W.m.ms y t) ((finishMount r q W).m.ms y t) := by
    intro W hW r q hr hq he
    unfold finishMount at he ⊢
    split at he
    · rename_i hc; rw [ite_eq_left hc]
      refine ⟨rfl, fun y t hy => ?_⟩
      obtain ⟨r2, rs⟩ := hW.hosts r hr
      obtain ⟨_, _, _, l⟩ := step_mount (d := q.1.doc) (r := r) (by omega) (Nat.lt_of_lt_of_le rs hq.grow.size)
      have : (q.1.op (.mount r)).ms y t = q.1.ms y t := by simp only [M.ms, M.op]; rw [l]
      show Exact _ _ _ _ _ ((q.1.op (.mount r)).ms y t)
      rw [this]; exact built_exact hW.inv hq hy t
    · exact absurd rfl he
  unfold Page.step at hf ⊢
  split at hf
  · exact absurd rfl hf
  rename_i hb
  rw [ite_eq_right hb]
  rcases ho with rfl | rfl
  · simp only [stepW, Page.m] at hf ⊢
    split at hf
    · split at hf
      · rename_i r _ hc
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        obtain ⟨a, b⟩ := fin hw hc.2 (mount_built hw hc.2 hc.1 false) hf
        exact ⟨r, _, a, build_shape false c r _, b⟩
      · exact absurd rfl hf
    · exact absurd rfl hf
  · simp only [stepW, Page.m] at hf ⊢
    split at hf
    · split at hf
      · rename_i r _ hc
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        have hq := mount_built hw hc.2 hc.1 true
        simp only [hydrateW] at hf ⊢
        split at hf
        · rename_i hm
          rw [ite_eq_left hm]
          have hs := (abandon_step (fun _ => True) hw hc.2 hq).1
          obtain ⟨a, b⟩ := fin hs hc.2 (mount_built hs hc.2 hc.1 false) hf
          refine ⟨r, _, a, build_shape false c r _, fun y t hy => ?_⟩
          have := b y t hy
          rwa [show ({ P.world with m := destroy _ _ } : World).m.ms y t = P.world.m.ms y t from
            abandon_ms hw.inv hq y t (by have := hw.inv.size; omega)] at this
        · rename_i hm
          rw [ite_eq_right hm]
          obtain ⟨a, b⟩ := fin hw hc.2 hq hf
          exact ⟨r, _, a, build_shape true c r _, b⟩
      · exact absurd rfl hf
    · exact absurd rfl hf

end SvelteRender.Pkg12Events05
