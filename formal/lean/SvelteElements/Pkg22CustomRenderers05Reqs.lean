/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": the requirements of
  sec-custom-renderer-events and sec-custom-renderer-on, for every run (`runR`): any sequence of trees to
  show (the mount, the updates, the unmount) and of calls of the functions that `on` returned.

  `attrCalls x cs` are the calls of `addEventListener` and `removeEventListener` for the event attributes of the
  element `x` among the calls `cs`, each with the renderer that it is made on; `onCalls x cs` are those of `on`.
-/
import SvelteElements.Pkg22CustomRenderers05Tags

namespace SvelteElements.Pkg22CustomRenderers05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Rd place)
open SvelteRender.BindEventsExt.Markup (lastOf)
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn)
open SvelteElements.Pkg22CustomRenderers03
open SvelteElements.Pkg22CustomRenderers04

set_option autoImplicit false

variable {V : Type} (c : CfgE V)

/-- The listener calls for the event attributes of the element `x`. -/
def attrCalls (x : Nat) (cs : List (Rd × Cl V)) : List (Rd × LOp V) := (lisOn x cs).filter fun a => a.2.isAttr

/-- The listener calls of `on` for the element `x`. -/
def onCalls (x : Nat) (cs : List (Rd × Cl V)) : List (Rd × LOp V) := (lisOn x cs).filter fun a => !a.2.isAttr

/-- The trees that a run shows are such that every element has distinct names of event attributes: this holds for
    evaluated templates (`shown_ok`). -/
def Shown (r : Rd) (is : List (Inp V)) : Prop := ∀ ts, Inp.show ts ∈ is → ∀ q ∈ tagsL r ts, q.2.names.Nodup

/-- The steps of the update that shows `ts` after the run `s`. -/
def updSteps (r : Rd) (p : Nat) (s : RunSt V) (ts : List (T V (Evs V))) : List (Step V) := (upL c r p s.lay ts s.len).steps

variable {c}

/-- **Runs of evaluated templates** satisfy the hypothesis `Shown`. -/
theorem shown_ok {r : Rd} {is : List (Inp V)}
    (h : ∀ ts, Inp.show ts ∈ is → ts = [] ∨ ∃ n o root sc, evRootE c n r o root sc = .ok ts) : Shown r is := by
  intro ts hts q hq
  rcases h ts hts with rfl | ⟨n, o, root, sc, h⟩
  · cases hq
  · exact fromTag_nodup (eval_tags h q hq)

/-! ## Lives in runs -/

theorem attrCalls_life {r : Rd} {x : Nat} {ss : List (Step V)} {st : ElSt V} {b : Bool} (h : Life c r x (onEl x ss) st b) :
    attrCalls x (callsOf c ss) = (attrOps c (onEl x ss)).map fun a => (r, a) := by
  unfold attrCalls attrOps
  rw [lisOn_calls, life_rd h, List.filter_map]; rfl

theorem onCalls_life {r : Rd} {x : Nat} {ss : List (Step V)} {st : ElSt V} {b : Bool} (h : Life c r x (onEl x ss) st b) :
    onCalls x (callsOf c ss) = ((opsOf c (onEl x ss)).filter fun a => !a.isAttr).map fun a => (r, a) := by
  unfold onCalls
  rw [lisOn_calls, life_rd h, List.filter_map]; rfl

theorem callsOf_append (a b : List (Step V)) : callsOf c (a ++ b) = callsOf c a ++ callsOf c b := List.flatMap_append ..

theorem attrCalls_append (x : Nat) (a b : List (Rd × Cl V)) : attrCalls x (a ++ b) = attrCalls x a ++ attrCalls x b := by
  unfold attrCalls; rw [lisOn_append, List.filter_append]

theorem runR_snoc (r : Rd) (p len : Nat) (is : List (Inp V)) (i : Inp V) :
    runR c r p len (is ++ [i]) = stepR c r p (runR c r p len is) i := by
  simp [runR, List.foldl_append]

/-- Every start tag in the steps of a run comes from a tree that it shows. -/
theorem run_always {P : Evs V → Prop} {r : Rd} {p len : Nat} : ∀ (is : List (Inp V)),
    (∀ ts, Inp.show ts ∈ is → ∀ q ∈ tagsL r ts, P q.2) →
      ∀ s ∈ (runR c r p len is).tr, ∀ r' e, s = Step.el r' e → ∀ ev, e.ev? = some ev → P ev := by
  intro is
  have key : ∀ (is : List (Inp V)) (s : RunSt V), (∀ ts, Inp.show ts ∈ is → ∀ q ∈ tagsL r ts, P q.2) →
      (∀ t ∈ s.tr, ∀ r' e, t = Step.el r' e → ∀ ev, e.ev? = some ev → P ev) →
      ∀ t ∈ (is.foldl (stepR c r p) s).tr, ∀ r' e, t = Step.el r' e → ∀ ev, e.ev? = some ev → P ev := by
    intro is
    induction is with
    | nil => intro s _ h; exact h
    | cons i is ih =>
      intro s hs h
      refine ih _ (fun ts hts => hs ts (List.mem_cons_of_mem _ hts)) ?_
      cases i with
      | off x g i =>
        simp only [stepR]
        split
        · intro t ht r' e he ev hev
          rcases List.mem_append.mp ht with ht | ht
          · exact h t ht r' e he ev hev
          · rw [List.mem_singleton.mp ht] at he
            cases he; cases hev
        · exact h
      | «show» ts =>
        intro t ht r' e he ev hev
        rcases List.mem_append.mp ht with ht | ht
        · exact h t ht r' e he ev hev
        · subst he
          have E := upL_evo (c := c) r p s.lay ts s.len
          have hm : (r', ev) ∈ tagsL r ts := by
            rw [← E.src, ← E.aft]
            cases e with
            | new x ev' =>
              cases hev
              exact List.mem_map.mpr ⟨⟨r', x, (elUpd c x ElSt.init ev).2⟩, List.mem_filterMap.mpr ⟨_, ht, rfl⟩, rfl⟩
            | upd x st ev' =>
              cases hev
              exact List.mem_map.mpr ⟨⟨r', x, (elUpd c x st ev).2⟩, List.mem_filterMap.mpr ⟨_, ht, rfl⟩, rfl⟩
            | del => cases hev
            | off => cases hev
          exact hs ts List.mem_cons_self _ hm
  exact fun h => key is _ h (by simp)

/-- An element of a run, mounted or destroyed: its life. -/
theorem el_life {r : Rd} {p len : Nat} {is : List (Inp V)} {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay ++ (runR c r p len is).dead) :
    ∃ b, Life c e.r e.x (onEl e.x (runR c r p len is).tr) e.st b := by
  have h := run_life (c := c) r p len is
  rcases List.mem_append.mp he with he | he
  · exact ⟨true, h.alive e he⟩
  · exact ⟨false, h.dead e he⟩

theorem el_always {r : Rd} {p len : Nat} {is : List (Inp V)} (hs : Shown r is) (x : Nat) :
    Always (fun ev => ev.names.Nodup) (onEl x (runR c r p len is).tr) := by
  intro e he ev hev
  obtain ⟨s, h1, h2⟩ := List.mem_filterMap.mp he
  cases s with
  | node => cases h2
  | el r' e' =>
    dsimp only at h2
    split at h2
    · cases h2
      exact run_always (P := fun ev => ev.names.Nodup) is hs _ h1 r' e' rfl ev hev
    · cases h2

/-- What holds for all start tags of a life holds for the present one. -/
theorem life_src {P : Evs V → Prop} {r : Rd} {x : Nat} {l : List (Rd × ElEv V)} {st : ElSt V} {b : Bool}
    (h : Life c r x l st b) : Always P l → P st.src := by
  induction h with
  | new ev => intro hl; exact hl _ List.mem_cons_self ev rfl
  | upd ev _ _ _ => intro hl; exact hl _ (List.mem_append_right _ List.mem_cons_self) ev rfl
  | del _ ih => intro hl; exact ih hl.left
  | off _ _ _ ih => intro hl; exact ih hl.left

/-- Mounted elements with the same variable are the same. -/
theorem mounted_unique {r : Rd} {p len : Nat} {is : List (Inp V)} {a b : El V} (ha : a ∈ eltsL r (runR c r p len is).lay)
    (hb : b ∈ eltsL r (runR c r p len is).lay) (hx : a.x = b.x) : a = b :=
  ids_unique (run_life (c := c) r p len is).nodup (List.mem_append_left _ ha) (List.mem_append_left _ hb) hx

/-- **What an update does to one element**: an element that is mounted before and after it is updated once; one
    that is not mounted any more is destroyed; and nothing happens to one that was destroyed before. -/
theorem update_el {r : Rd} {p len : Nat} {is : List (Inp V)} (ts : List (T V (Evs V))) {e : El V} :
    (e ∈ eltsL r (runR c r p len is).lay →
      (∃ e' ∈ eltsL r (runR c r p len (is ++ [.show ts])).lay, e'.x = e.x ∧ e'.r = e.r ∧
        (e'.r, e'.st.src) ∈ tagsL r ts ∧ e'.st = (elUpd c e.x e.st e'.st.src).2 ∧ sameTag e.st.src e'.st.src = true ∧
        onEl e.x (updSteps c r p (runR c r p len is) ts) = [(e.r, .upd e.x e.st e'.st.src)]) ∨
      (∀ e' ∈ eltsL r (runR c r p len (is ++ [.show ts])).lay, e'.x ≠ e.x) ∧
        onEl e.x (updSteps c r p (runR c r p len is) ts) = [(e.r, .del e.x e.st)]) ∧
    (e ∈ (runR c r p len is).dead → onEl e.x (updSteps c r p (runR c r p len is) ts) = []) := by
  have L := run_life (c := c) r p len is
  have L' := run_life (c := c) r p len (is ++ [.show ts])
  rw [runR_snoc] at L' ⊢
  generalize runR c r p len is = s at L L' ⊢
  have E := upL_evo (c := c) r p s.lay ts s.len
  have hnd := L.nodup
  rw [List.map_append, List.nodup_append] at hnd
  obtain ⟨n1, _, n3⟩ := hnd
  have hp := subj_perm _ E.good
  have hsub : ((updSteps c r p s ts).filterMap subj).Nodup := by
    show ((upL c r p s.lay ts s.len).steps.filterMap subj).Nodup
    rw [hp.nodup_iff, List.nodup_append]
    refine ⟨(E.bef.map _).nodup_iff.mpr n1, E.nd, ?_⟩
    rintro x hx y hy rfl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := L.below e (List.mem_append_left _ (E.bef.mem_iff.mp he))
    have := (E.bd _ hy).1
    omega
  constructor
  · intro he
    obtain ⟨t, ht, hb⟩ := List.mem_filterMap.mp (E.bef.mem_iff.mpr he)
    cases t with
    | node => cases hb
    | el r' a =>
      cases a with
      | new => cases hb
      | off => cases hb
      | upd x st ev =>
        cases hb
        refine .inl ⟨⟨r', x, (elUpd c x st ev).2⟩, ?_, rfl, rfl, ?_, rfl, E.good _ ht, onEl_one hsub ht rfl⟩
        · show _ ∈ eltsL r (upL c r p s.lay ts s.len).lay
          rw [← E.aft]; exact List.mem_filterMap.mpr ⟨_, ht, rfl⟩
        · rw [← E.src, ← E.aft]
          exact List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, ht, rfl⟩, rfl⟩
      | del x st =>
        cases hb
        refine .inr ⟨fun e' he' hx => ?_, onEl_one hsub ht rfl⟩
        have hnd' := L'.nodup
        rw [List.map_append, List.nodup_append] at hnd'
        have hd : (⟨r', x, st⟩ : El V) ∈ deadOf (upL c r p s.lay ts s.len).steps := mem_deadOf.mpr ht
        exact hnd'.2.2 _ (List.mem_map_of_mem he') _ (List.mem_map_of_mem (List.mem_append_right _ hd)) hx
  · intro he
    refine onEl_nil fun hx => ?_
    rcases List.mem_append.mp (hp.mem_iff.mp hx) with hx | hx
    · obtain ⟨e', he', hxx⟩ := List.mem_map.mp hx
      exact n3 _ (List.mem_map_of_mem (E.bef.mem_iff.mp he')) _ (List.mem_map_of_mem he) hxx
    · have := L.below e (List.mem_append_right _ he)
      have := (E.bd _ hx).1
      omega

theorem updSteps_calls {r : Rd} {p len : Nat} {is : List (Inp V)} (ts : List (T V (Evs V))) :
    (runR c r p len (is ++ [.show ts])).tr = (runR c r p len is).tr ++ updSteps c r p (runR c r p len is) ts := by
  rw [runR_snoc]; rfl

/-! ## renderer.event.listener, renderer.event.capture -/

/-- **One `addEventListener` for each event attribute** (renderer.event.listener, renderer.event.capture,
    renderer.event.handler-update, renderer.event.no-remove-on-destroy): for an element without a spread
    attribute, at any time of any run, whether it is mounted or was destroyed, the listener calls for its event
    attributes so far are exactly one `addEventListener(element, type, listener, options)` for each of them, in
    order, on the renderer of the content that the element is in, with the type and the options of its name
    (`target_cases`), whatever the values of the handlers are and were (also nullish ones), and with a listener
    function of its own. In particular there is never a `removeEventListener`. -/
theorem listener_once {r : Rd} {p len : Nat} {is : List (Inp V)} {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay ++ (runR c r p len is).dead) (hm : e.st.src.merged = false) :
    attrCalls e.x (callsOf c (runR c r p len is).tr) = e.st.src.names.zipIdx.map fun a =>
      (e.r, .add e.x (eventAttributeTarget a.1).type (.capture (eventAttributeTarget a.1).capture) (.attr a.2)) := by
  obtain ⟨b, h⟩ := el_life he
  rw [attrCalls_life h, (late_life h hm).1, List.map_map]; rfl

/-- **The listener calls the current handler** (renderer.event.listener): in every state of a run, each event
    attribute of a mounted element has the listener with its number (`listener_once`), and that listener calls the
    handler that the start tag has for this attribute in the trees that are shown now (`shown_tags`). -/
theorem listener_current {r : Rd} {p len : Nat} {is : List (Inp V)} (hs : Shown r is) {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay) (hm : e.st.src.merged = false) {i : Nat} {k : String} {f : Hd V}
    (hi : e.st.src.hs[i]? = some (k, f)) : handlerOf e.st (.attr i) = some f := by
  have h := (run_life (c := c) r p len is).alive e he
  have ha := (attached_life h (el_always hs e.x)).2
  have hat := (late_life h hm).2
  have hn : e.st.src.names.Nodup := by
    have := ha.names
    rwa [hat, List.zipIdx_map_fst] at this
  refine att_handler (c := c) (a := (k, i)) ha hn ?_ (List.mem_of_getElem? hi)
  rw [hat, List.mem_zipIdx_iff_getElem?]
  simp [Evs.names, hi]

/-! ## renderer.event.handler-update -/

/-- **A new handler makes no listener call** (renderer.event.handler-update): when an update shows the trees `ts`,
    an element without a spread attribute that is mounted before and after it gets no call of `addEventListener`
    or `removeEventListener` for its event attributes, whatever their handlers are now; the event attributes are
    the same, and the listener that each of them had calls the new handler. -/
theorem handler_update {r : Rd} {p len : Nat} {is : List (Inp V)} {ts : List (T V (Evs V))} (hs : Shown r (is ++ [.show ts]))
    {e e' : El V} (he : e ∈ eltsL r (runR c r p len is).lay)
    (he' : e' ∈ eltsL r (runR c r p len (is ++ [.show ts])).lay) (hx : e'.x = e.x) (hm : e.st.src.merged = false) :
    attrCalls e.x (callsOf c (updSteps c r p (runR c r p len is) ts)) = [] ∧
      e'.st.src.names = e.st.src.names ∧ (e'.r, e'.st.src) ∈ tagsL r ts ∧
      ∀ i k f, e'.st.src.hs[i]? = some (k, f) → handlerOf e'.st (.attr i) = some f := by
  rcases (update_el (c := c) (p := p) (len := len) ts).1 he with ⟨e2, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, _⟩
  · cases mounted_unique (c := c) he' h1 (hx.trans h2.symm)
    have hat := (late_life ((run_life (c := c) r p len is).alive e he) hm).2
    obtain ⟨u1, u2, u3, _⟩ := late_upd (c := c) (x := e.x) h6 hm hat
    refine ⟨?_, u2, h4, fun i k f hi => listener_current hs he' u1 hi⟩
    unfold attrCalls
    rw [lisOn_calls, h7]
    simp only [lifeCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map]
    have : ((ElEv.upd e.x e.st e'.st.src).ops c).filter ((fun a : Rd × LOp V => a.2.isAttr) ∘ fun a => (e.r, a)) = [] := u3
    rw [this]; rfl
  · exact absurd hx (h1 e' he')

/-! ## renderer.event.spread -/

/-- **The listeners of a merged object** (renderer.event.spread): for an element with a spread attribute, at any
    time of any run, whether it is mounted or was destroyed, the listener calls for its event handlers are
    balanced (`Attached`): each `removeEventListener` has the type, the options and the function of an
    `addEventListener` before it that was not removed yet; all are made on the renderer of its content. The
    listeners that are attached then are one for each property whose key begins with `on` and whose value is not
    nullish now: none for a nullish value or for a property that is not there any more. -/
theorem spread_attached {r : Rd} {p len : Nat} {is : List (Inp V)} (hs : Shown r is) {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay ++ (runR c r p len is).dead) (hm : e.st.src.merged = true) :
    (∃ ops, attrCalls e.x (callsOf c (runR c r p len is).tr) = ops.map (fun a => (e.r, a)) ∧
      Attached e.x ops (e.st.att.map fun a =>
        ((eventAttributeTarget a.1).type, .capture (eventAttributeTarget a.1).capture, .attr a.2))) ∧
      (e.st.att.map (·.1)).Nodup ∧ (e.st.att.map (·.2)).Nodup ∧
      ∀ k, k ∈ e.st.att.map (·.1) ↔ ∃ f, (k, f) ∈ e.st.src.hs ∧ live c f = true := by
  obtain ⟨b, h⟩ := el_life he
  obtain ⟨h1, h2⟩ := attached_life h (el_always hs e.x)
  refine ⟨⟨_, attrCalls_life h, h1⟩, h2.names, h2.nums, fun k => ?_⟩
  rw [h2.mem k, mem_wanted]
  constructor
  · rintro ⟨f, h3, h4⟩; exact ⟨f, h3, h4 hm⟩
  · rintro ⟨f, h3, h4⟩; exact ⟨f, h3, fun _ => h4⟩

/-- **Each attached listener calls the current handler of its property** (renderer.event.spread). -/
theorem spread_current {r : Rd} {p len : Nat} {is : List (Inp V)} (hs : Shown r is) {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay) {k : String} {j : Nat} (ha : (k, j) ∈ e.st.att) :
    ∃ f, (k, f) ∈ e.st.src.hs ∧ (e.st.src.merged = true → live c f = true) ∧ handlerOf e.st (.attr j) = some f := by
  have h := (run_life (c := c) r p len is).alive e he
  have h2 := (attached_life h (el_always hs e.x)).2
  obtain ⟨f, h3, h4⟩ := mem_wanted.mp ((h2.mem k).mp (List.mem_map_of_mem (f := (·.1)) ha))
  have hn := life_src h (el_always hs e.x)
  exact ⟨f, h3, h4, att_handler (c := c) (a := (k, j)) h2 hn ha h3⟩

/-- **An update of a merged object** (renderer.event.spread): when an update shows the trees `ts` and the element
    stays mounted, for each property `k` that has the listener with the number `j`:

    * if the property still has a handler, `k` keeps this listener, which is not removed, and no other is added
      for `k`;
    * otherwise the update calls `removeEventListener(element, type, listener, options)` with this listener and
      the type and options of `k`, and `k` has no listener;

    and for each property without a listener that has a handler now, `addEventListener` is called. -/
theorem spread_update {r : Rd} {p len : Nat} {is : List (Inp V)} {ts : List (T V (Evs V))} (hs : Shown r (is ++ [.show ts]))
    {e e' : El V} (he : e ∈ eltsL r (runR c r p len is).lay)
    (he' : e' ∈ eltsL r (runR c r p len (is ++ [.show ts])).lay) (hx : e'.x = e.x) (hm : e.st.src.merged = true) :
    (e'.r, e'.st.src) ∈ tagsL r ts ∧ e'.st.src.merged = true ∧
    (∀ k j, (k, j) ∈ e.st.att → (∃ f, (k, f) ∈ e'.st.src.hs ∧ live c f = true) →
      (k, j) ∈ e'.st.att ∧ (∀ j', (k, j') ∈ e'.st.att → j' = j) ∧
        ∀ a ∈ attrCalls e.x (callsOf c (updSteps c r p (runR c r p len is) ts)), a.2.lis ≠ .attr j) ∧
    (∀ k j, (k, j) ∈ e.st.att → (∀ f, (k, f) ∈ e'.st.src.hs → live c f = false) →
      (e.r, LOp.rem e.x (eventAttributeTarget k).type (.capture (eventAttributeTarget k).capture) (.attr j)) ∈
        attrCalls e.x (callsOf c (updSteps c r p (runR c r p len is) ts)) ∧ k ∉ e'.st.att.map (·.1)) ∧
    ∀ k, k ∉ e.st.att.map (·.1) → (∃ f, (k, f) ∈ e'.st.src.hs ∧ live c f = true) → ∃ j, (k, j) ∈ e'.st.att ∧
      (e.r, LOp.add e.x (eventAttributeTarget k).type (.capture (eventAttributeTarget k).capture) (.attr j)) ∈
        attrCalls e.x (callsOf c (updSteps c r p (runR c r p len is) ts)) := by
  rcases (update_el (c := c) (p := p) (len := len) ts).1 he with ⟨e2, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, _⟩
  · cases mounted_unique (c := c) he' h1 (hx.trans h2.symm)
    have hm' : e'.st.src.merged = true := by
      simp only [sameTag, Bool.and_eq_true, beq_iff_eq] at h6
      rw [← h6.1.1]; exact hm
    have hs0 : Shown r is := fun ts hts => hs ts (List.mem_append_left _ hts)
    have A := (attached_life ((run_life (c := c) r p len is).alive e he) (el_always hs0 e.x)).2
    have A' := (attached_life ((run_life (c := c) r p len (is ++ [.show ts])).alive e' he') (el_always hs e'.x)).2
    have hc : attrCalls e.x (callsOf c (updSteps c r p (runR c r p len is) ts)) =
        (syncOps e.x (wanted c e'.st.src) e.st.att e.st.next : List (LOp V)).map fun a => (e.r, a) := by
      unfold attrCalls
      rw [lisOn_calls, h7]
      simp only [lifeCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map]
      rw [← elUpd_attr (c := c)]; rfl
    have hatt : e'.st.att = stay (wanted c e'.st.src) e.st.att ++ fresh (wanted c e'.st.src) e.st.att e.st.next := by
      have := congrArg ElSt.att h5; exact this
    have hw : ∀ k, k ∈ wanted c e'.st.src ↔ ∃ f, (k, f) ∈ e'.st.src.hs ∧ live c f = true := by
      intro k; rw [mem_wanted]
      exact ⟨fun ⟨f, a, b⟩ => ⟨f, a, b hm'⟩, fun ⟨f, a, b⟩ => ⟨f, a, fun _ => b⟩⟩
    refine ⟨h4, hm', fun k j hk hl => ?_, fun k j hk hl => ?_, fun k hk hl => ?_⟩
    · have hin : (k, j) ∈ e'.st.att := by rw [hatt]; exact List.mem_append_left _ (mem_stay.mpr ⟨hk, (hw k).mpr hl⟩)
      refine ⟨hin, fun j' hj' => ?_, fun a ha => ?_⟩
      · have a1 := find_unique (fun a : String × Nat => a.1) A'.names hin
        have a2 := find_unique (fun a : String × Nat => a.1) A'.names hj'
        dsimp only at a1 a2
        rw [a1] at a2; cases a2; rfl
      · rw [hc, syncOps_attr] at ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        rcases List.mem_append.mp hb with hb | hb <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb <;>
          simp only [remOf, addOf, LOp.lis, ne_eq, Lis.attr.injEq]
        · intro hj
          obtain ⟨d1, d2⟩ := List.mem_filter.mp hd
          have a1 := find_unique (fun a : String × Nat => a.2) A.nums hk
          have a2 := find_unique (fun a : String × Nat => a.2) A.nums d1
          dsimp only at a1 a2
          rw [hj, a1] at a2; cases a2
          rw [List.contains_iff_mem.mpr ((hw k).mpr hl)] at d2; cases d2
        · have := (mem_fresh hd).2.2.1
          have := A.lt _ hk
          dsimp only at this; omega
    · have hnw : k ∉ wanted c e'.st.src := fun h => by
        obtain ⟨f, a, b⟩ := (hw k).mp h; rw [hl f a] at b; cases b
      refine ⟨?_, fun h => hnw ((A'.mem k).mp h)⟩
      rw [hc, syncOps_attr]
      refine List.mem_map.mpr ⟨remOf e.x (k, j), List.mem_append_left _ (List.mem_map_of_mem ?_), rfl⟩
      exact List.mem_filter.mpr ⟨hk, by simpa using hnw⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((A'.mem k).mpr ((hw k).mpr hl))
      refine ⟨a.2, ha, ?_⟩
      rw [hatt] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact absurd (List.mem_map_of_mem (mem_stay.mp ha).1) hk
      · rw [hc, syncOps_attr]
        exact List.mem_map.mpr ⟨addOf e.x a, List.mem_append_right _ (List.mem_map_of_mem ha), rfl⟩
  · exact absurd hx (h1 e' he')

/-! ## renderer.event.no-remove-on-destroy -/

/-- **No `removeEventListener` when content is destroyed** (renderer.event.no-remove-on-destroy): when an update
    shows the trees `ts` (none for an unmount), an element that was mounted and is not any more gets no call of
    `removeEventListener`, nor of `addEventListener`, for its event attributes, also not for those of a spread. The
    only listener calls about it are those of the functions of `on` that the teardowns of its actions and
    attachments call. -/
theorem destroy_no_remove {r : Rd} {p len : Nat} {is : List (Inp V)} {ts : List (T V (Evs V))} {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay)
    (hx : ∀ e' ∈ eltsL r (runR c r p len (is ++ [.show ts])).lay, e'.x ≠ e.x) :
    attrCalls e.x (callsOf c (updSteps c r p (runR c r p len is) ts)) = [] ∧
      ∀ a ∈ lisOn e.x (callsOf c (updSteps c r p (runR c r p len is) ts)), ∃ g i u rec,
        g ∈ e.st.cur ∧ e.st.runs[g]? = some u ∧ i ∈ u.tear ∧ u.ons[i]? = some rec ∧ a = (e.r, remOn e.x g i rec) := by
  rcases (update_el (c := c) (p := p) (len := len) ts).1 he with ⟨e2, h1, h2, _⟩ | ⟨_, h7⟩
  · exact absurd h2 (hx e2 h1)
  · unfold attrCalls
    rw [lisOn_calls, h7]
    simp only [lifeCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map]
    constructor
    · have : ((ElEv.del e.x e.st).ops c).filter ((fun a : Rd × LOp V => a.2.isAttr) ∘ fun a => (e.r, a)) = [] :=
        elDel_attr e.x e.st
      rw [this]; rfl
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨g, hg, hb⟩ := List.mem_flatMap.mp (show b ∈ elDel e.x e.st from hb)
      split at hb
      · rename_i u hu
        obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨rec, h8, rfl⟩ := offOp_user hb
        exact ⟨g, i, u, rec, hg, hu, hi, h8, rfl⟩
      · cases hb

/-- **When a listener of an event attribute is removed** (renderer.event.no-remove-on-destroy,
    renderer.event.spread): if an update calls `removeEventListener` for an event attribute of a mounted element,
    the element is still mounted after it, it has a spread attribute, and the property has no handler any
    more. -/
theorem remove_only_nullish {r : Rd} {p len : Nat} {is : List (Inp V)} {ts : List (T V (Evs V))} {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay) {q : Rd} {x j : Nat} {t : String} {o : Opts V}
    (ha : (q, LOp.rem x t o (.attr j)) ∈ attrCalls e.x (callsOf c (updSteps c r p (runR c r p len is) ts))) :
    ∃ e' ∈ eltsL r (runR c r p len (is ++ [.show ts])).lay, e'.x = e.x ∧ e'.st.src.merged = true ∧
      ∃ k, (k, j) ∈ e.st.att ∧ ∀ f, (k, f) ∈ e'.st.src.hs → live c f = false := by
  rcases (update_el (c := c) (p := p) (len := len) ts).1 he with ⟨e2, h1, h2, _, _, _, h6, h7⟩ | ⟨h1, _⟩
  · refine ⟨e2, h1, h2, ?_⟩
    have hm : e2.st.src.merged = true := by
      cases hm : e.st.src.merged with
      | true =>
        simp only [sameTag, Bool.and_eq_true, beq_iff_eq] at h6
        rw [← h6.1.1]; exact hm
      | false =>
        have hat := (late_life ((run_life (c := c) r p len is).alive e he) hm).2
        have := (late_upd (c := c) (x := e.x) h6 hm hat).2.2.1
        unfold attrCalls at ha
        rw [lisOn_calls, h7] at ha
        simp only [lifeCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map] at ha
        have h8 : ((ElEv.upd e.x e.st e2.st.src).ops c).filter ((fun a : Rd × LOp V => a.2.isAttr) ∘ fun a => (e.r, a)) = [] := this
        rw [h8] at ha; cases ha
    refine ⟨hm, ?_⟩
    unfold attrCalls at ha
    rw [lisOn_calls, h7] at ha
    simp only [lifeCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map] at ha
    have h8 : ((ElEv.upd e.x e.st e2.st.src).ops c).filter ((fun a : Rd × LOp V => a.2.isAttr) ∘ fun a => (e.r, a)) = _ :=
      elUpd_attr e.x e.st e2.st.src
    rw [h8, syncOps_attr] at ha
    obtain ⟨b, hb, hq⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb | hb <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    · cases hq
      obtain ⟨d1, d2⟩ := List.mem_filter.mp hd
      refine ⟨d.1, d1, fun f hf => ?_⟩
      cases hl : live c f with
      | false => rfl
      | true => rw [List.contains_iff_mem.mpr (mem_wanted.mpr ⟨f, hf, fun _ => hl⟩)] at d2; cases d2
    · cases hq
  · rw [(destroy_no_remove he h1).1] at ha; cases ha

/-- **Nor later** (renderer.event.no-remove-on-destroy): after its destruction no listener call is made for the
    event attributes of an element in the rest of the run. -/
theorem destroyed_for_good {r : Rd} {p len : Nat} {e : El V} : ∀ (is2 is : List (Inp V)),
    e ∈ (runR c r p len is).dead →
      attrCalls e.x (callsOf c (runR c r p len (is ++ is2)).tr) = attrCalls e.x (callsOf c (runR c r p len is).tr) ∧
        e ∈ (runR c r p len (is ++ is2)).dead
  | [], is, he => by simp [he]
  | i :: is2, is, he => by
    have h1 : attrCalls e.x (callsOf c (runR c r p len (is ++ [i])).tr) = attrCalls e.x (callsOf c (runR c r p len is).tr) ∧
        e ∈ (runR c r p len (is ++ [i])).dead := by
      cases i with
      | «show» ts =>
        refine ⟨?_, by rw [runR_snoc]; exact List.mem_append_left _ he⟩
        rw [updSteps_calls, callsOf_append, attrCalls_append]
        have : attrCalls e.x (callsOf c (updSteps c r p (runR c r p len is) ts)) = [] := by
          unfold attrCalls
          rw [lisOn_calls, (update_el (c := c) ts).2 he]; rfl
        rw [this, List.append_nil]
      | off x g i =>
        rw [runR_snoc]
        simp only [stepR]
        split
        · rename_i e2 h2
          refine ⟨?_, he⟩
          rw [callsOf_append, attrCalls_append]
          have : attrCalls e.x (callsOf c [Step.el e2.r (.off e2.x e2.st g i)]) = [] := by
            unfold attrCalls
            rw [List.filter_eq_nil_iff]
            intro a ha
            rw [lisOn_calls] at ha
            obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
            have hb : b = (e2.r, .off e2.x e2.st g i) := by
              unfold onEl at hb
              simp only [List.filterMap_cons, List.filterMap_nil] at hb
              split at hb
              · cases hb
              · rename_i h3
                split at h3
                · cases h3; exact List.mem_singleton.mp hb
                · cases h3
            subst hb
            obtain ⟨_, _, _, _, rfl⟩ := elOff_user (show d ∈ elOff e2.x e2.st g i from hd)
            exact Bool.false_ne_true
          rw [this, List.append_nil]
        · exact ⟨rfl, he⟩
    obtain ⟨h2, h3⟩ := destroyed_for_good is2 (is ++ [i]) h1.2
    rw [List.append_assoc] at h2 h3
    exact ⟨h2.trans h1.1, h3⟩

/-! ## renderer.event.on -/

/-- **`on` in an action or attachment** (renderer.event.on): for every element of a run, mounted or destroyed, all
    listener calls about it are made on the renderer of its content, the one that is current when its actions and
    attachments run; `ops` are these calls. For the runs of its actions and attachments so far, `u` being the
    `g`-th one, of the function `u.fn`:

    * `u.ons` are the calls of `on` that the function makes, in order, and the additions among `ops` for `on` are
      exactly one `addEventListener(element, type, listener, options)` for each of them, in the order of the runs,
      with the type and the options that `on` was called with;
    * every removal of a listener of `on` has the type, the options and the function of an addition before it;
    * the listener calls the handler that `on` was called with. -/
theorem on_run {r : Rd} {p len : Nat} {is : List (Inp V)} {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay ++ (runR c r p len is).dead) :
    ∃ ops, lisOn e.x (callsOf c (runR c r p len is).tr) = ops.map (fun a => (e.r, a)) ∧
      (∀ u ∈ e.st.runs, u.ons = onsOf (c.user u.fn).1 ∧ u.tear = (c.user u.fn).2) ∧
      ops.filter LOp.isOn = onAdds e.x 0 e.st.runs ∧
      (∀ a b t o g i, ops = a ++ LOp.rem e.x t o (.user g i) :: b → LOp.add e.x t o (.user g i) ∈ a) ∧
      ∀ g i u rec, e.st.runs[g]? = some u → u.ons[i]? = some rec → handlerOf e.st (.user g i) = some (.val rec.h) := by
  obtain ⟨b, h⟩ := el_life he
  have hu := user_life h
  refine ⟨_, by rw [lisOn_calls, life_rd h], hu.user, hu.adds, fun a b t o g i he => ?_, fun g i u rec h1 h2 => ?_⟩
  · simpa using hu.rems a b t o g i he
  · simp [handlerOf, h1, h2]

/-- **The function that `on` returned** (renderer.event.on): calling the function of the `i`-th `on` in the run `g`
    of an action or attachment of an element, at any time, also after the destruction of the element, makes one
    call: `removeEventListener(element, type, listener, options)` on the renderer on which `on` added the listener,
    with the same arguments. -/
theorem on_off {r : Rd} {p len : Nat} {is : List (Inp V)} {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay ++ (runR c r p len is).dead) {g i : Nat} {u : URun V} {rec : OnRec V}
    (hu : e.st.runs[g]? = some u) (hr : u.ons[i]? = some rec) :
    callsOf c (runR c r p len (is ++ [.off e.x g i])).tr =
        callsOf c (runR c r p len is).tr ++ [(e.r, .lis (.rem e.x rec.type (.given rec.opts) (.user g i)))] ∧
      (e.r, LOp.add e.x rec.type (.given rec.opts) (.user g i)) ∈ lisOn e.x (callsOf c (runR c r p len is).tr) := by
  have L := run_life (c := c) r p len is
  constructor
  · rw [runR_snoc]
    have hf : findEl e.x (eltsL r (runR c r p len is).lay ++ (runR c r p len is).dead) = some e :=
      find_unique (fun e : El V => e.x) L.nodup he
    simp only [stepR, hf]
    rw [callsOf_append]
    congr 1
    simp [callsOf, Step.calls, ElEv.ops, elOff, hu, offOp, hr]
  · obtain ⟨b, h⟩ := el_life he
    rw [lisOn_calls, life_rd h]
    exact List.mem_map_of_mem ((user_life h).mem hu hr)

/-! ## renderer.event.arguments -/

variable (c) (F : Fns V)

/-- **A call of a listener of an event attribute** (renderer.event.arguments, renderer.event.listener,
    renderer.event.spread): in every state of a run, when the renderer calls the listener of the event attribute
    `k` of a mounted element, with any this value and any arguments, in any state `w` (also synchronously from an
    effect or a derived), and the handler `f` that the start tag has for `k` in the trees shown now has the value
    `v`: if `v` is not nullish, the first call is that of `v` with the same this value and the same arguments, and
    the listener returns or throws what `v` does; if it is nullish, nothing happens. The reactive context is null
    during the call and is there again afterwards; no dependency of a reaction and no child effect is recorded. -/
theorem event_called {r : Rd} {p len : Nat} {is : List (Inp V)} (hs : Shown r is) {e : El V}
    (he : e ∈ eltsL r (runR c r p len is).lay) {k : String} {j : Nat} (ha : (k, j) ∈ e.st.att)
    {n : Nat} {this : V} {args : List V} {w w' : World V} {res : Except (Err V) V}
    (hc : callL c.x.base.C F (n + 1) e.st (.attr j) this args w = some (w', res)) :
    ∃ f, (k, f) ∈ e.st.src.hs ∧
      (∀ v, f.value c.x.base.C = .ok v → c.x.base.C.nullish v = false →
        (∃ later, w'.log = w.log ++ ⟨v, this, args⟩ :: later) ∧
        ∃ w1, execP c.x.base.C F n (F.body v this args) { w.quiet with log := w.log ++ [⟨v, this, args⟩] } = some (w1, res)) ∧
      (∀ v, f.value c.x.base.C = .ok v → c.x.base.C.nullish v = true → w' = w ∧ res = .ok c.x.base.C.undefined) ∧
      w'.act = w.act ∧ w'.eff = w.eff ∧ w'.deps = w.deps ∧ w'.effs = w.effs := by
  obtain ⟨f, h1, _, h3⟩ := spread_current hs he ha
  unfold callL at hc
  rw [h3] at hc
  refine ⟨f, h1, fun v hv hn => (listener_call c.x.base.C F hc hv).1 hn, fun v hv hn => (listener_call c.x.base.C F hc hv).2 hn, ?_⟩
  exact (listener_context c.x.base.C F hc).2

/-- **A call of a listener of `on`** (renderer.event.on, renderer.event.arguments): the handler that `on` was
    called with is called with the same this value and the same arguments, without a reactive context. -/
theorem on_called {e : El V} {g i : Nat} {u : URun V} {rec : OnRec V} (hu : e.st.runs[g]? = some u) (hr : u.ons[i]? = some rec)
    (hn : c.x.base.C.nullish rec.h = false) {n : Nat} {this : V} {args : List V} {w w' : World V} {res : Except (Err V) V}
    (hc : callL c.x.base.C F (n + 1) e.st (.user g i) this args w = some (w', res)) :
    (∃ later, w'.log = w.log ++ ⟨rec.h, this, args⟩ :: later) ∧
      (∃ w1, execP c.x.base.C F n (F.body rec.h this args) { w.quiet with log := w.log ++ [⟨rec.h, this, args⟩] } = some (w1, res)) ∧
      w'.act = w.act ∧ w'.eff = w.eff ∧ w'.deps = w.deps ∧ w'.effs = w.effs := by
  have h3 : handlerOf e.st (.user g i) = some (.val rec.h) := by simp [handlerOf, hu, hr]
  unfold callL at hc
  rw [h3] at hc
  obtain ⟨h1, h2⟩ := (listener_call c.x.base.C F hc rfl).1 hn
  exact ⟨h1, h2, (listener_context c.x.base.C F hc).2⟩

end SvelteElements.Pkg22CustomRenderers05
