/-
  Annex D.6 (SvelteRender), work package 12-events-01: the requirements of
  sec-event-delegation-requirements about delegation roots, for every document that operations can
  produce (`Reach`), every event path in it, and the dispatch that `svelte-model event-document` runs.

  * `event_path_order`: event.delegate.path-order;
  * `nested_roots`, `once_below_root`: event.delegate.nested-roots;
  * `shadow_root`: event.delegate.shadow-root;
  * `outside_root`, `outside_root_moved`: event.delegate.outside-root;
  * `late_listens`, `late_registration`: event.delegate.late-registration;
  * `redispatch`: event.delegate.redispatch;
  * `root_listener_after`, `root_listener_before`: event.delegate.root-listener-order.

  The hypothesis `NoStop` says that no handler of a node of the path stops propagation: what a stop
  does is stated by other requirements (event.delegate.stop, event.delegate.native-stop). `Runs` leaves
  out the elements whose handler event.delegate.disabled skips.
-/
import SvelteRender.Pkg12Events01Doc

namespace SvelteRender.Pkg12Events01

open SvelteRender.BindEvents (Lis Call CallKind)

variable {V : Type}

/-- The element `x` lies in the mount target `r` of a mounted component: `r` is the target of a live
    delegation root and an ancestor of `x` in its tree (sec-createdelegationroot). -/
def InTarget (d : Doc V) (x r : Nat) : Prop := r ∈ d.roots ∧ ∃ l, l ≠ [] ∧ Below d x l r

/-- The log of the dispatch of an event of type `ty` on the node `t` (sec-event-delegation). -/
def Doc.log (d : Doc V) (fx : V → Eff) (ty : String) (composed bubbles : Bool) (t : Nat) (s : Slots) :
    List (Call V) := (dispatch (d.env fx ty composed t) bubbles s).log

theorem below_lt {d : Doc V} (h : DInv d) {x z : Nat} {l : List Nat} (hb : Below d x l z) (hl : l ≠ []) :
    x < d.size := by
  cases hb with
  | here => exact absurd rfl hl
  | up _ hp _ => exact (h.parent hp).2.1

theorem below_mem {d : Doc V} {t z : Nat} {l : List Nat} (h : Below d t l z) :
    ∀ x ∈ l, ∃ l', l' ≠ [] ∧ Below d x l' z := by
  induction h with
  | here => simp
  | @up x p z l h1 h2 h3 ih =>
    intro y hy
    rcases List.mem_cons.mp hy with e | hy
    · subst e; exact ⟨_, by simp, .up h1 h2 h3⟩
    · exact ih y hy

theorem path_target (d : Doc V) (h : DInv d) (c : Bool) (t : Nat) :
    (nodesOf (eventPath d c t))[0]? = some t := by
  have := h.size
  unfold eventPath; rw [pathFrom_head, ite_eq_right (by omega)]

/-- **Every live root and the document listen for every registered type**
    (event.delegate.late-registration, sec-createdelegationroot step 2, sec-setdelegatedhandler
    step 2), in whatever order the types were registered and the roots created and removed. -/
theorem late_listens {d : Doc V} (h : Reach d) {r : Nat} (hr : r ∈ d.roots) {ty : String}
    (ht : ty ∈ d.registered) :
    .root ty ∈ (d.nd r).listeners ∧ .root ty ∈ (d.nd 0).listeners := by
  have hd := h.inv
  refine ⟨hd.listens ?_ ht, hd.listens ?_ ht⟩
  · simp [listening, hr]
  · have : d.roots ≠ [] := fun e => by rw [e] at hr; cases hr
    simp [listening, this]

/-- **The delegated handlers of one dispatch run in the order of the event path, from the target
    outwards, each at most once** (event.delegate.path-order): for every document, event and target,
    whatever the listeners do, and also when the Event object was dispatched before (`s`). The nodes of
    the delegated calls form a sublist of the event path, whose nodes are distinct, and each call is
    that of the delegated handler of its node. -/
theorem event_path_order {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String)
    (composed bubbles : Bool) (t : Nat) (s : Slots) :
    (dn (d.log fx ty composed bubbles t s)).Sublist (nodesOf (eventPath d composed t)) ∧
      (nodesOf (eventPath d composed t)).Nodup ∧
      ∀ c ∈ d.log fx ty composed bubbles t s, c.kind = .delegated →
        (d.nd c.node).dels.lookup ty = some c.h := by
  have hp := eventPath_ok h.inv composed t
  exact ⟨path_order (d.env fx ty composed t) hp bubbles s, hp.nodup,
    fun c hc hk => (calls_good (d.env fx ty composed t) hp bubbles s c hc hk).1⟩

/-- **The delegated handler of an element of a mounted component runs exactly once**
    (event.delegate.nested-roots, sec-dispatchdelegated step 7): for a bubbling event dispatched
    anywhere, composed or not, whose path contains the element `x`, when `x` lies in the mount target `r`
    of a mounted component, other than the global document, and no handler stops propagation. The path
    may cross any number of other delegation roots and of open or closed shadow roots. It holds for a
    new event, and for one whose slot holds the global document or the Window. -/
theorem once_below_root {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    {t x r : Nat} (ht : t < d.size) (s : Slots) (hs : Clean s.handledAt) {g : V}
    (hdel : (d.nd x).dels.lookup ty = some g) (hr : Runs (d.env fx ty composed t) x)
    (hin : InTarget d x r) (hr0 : r ≠ 0) (hx : x ∈ nodesOf (eventPath d composed t))
    (hn : NoStop (d.env fx ty composed t)) :
    ran (d.log fx ty composed true t s) x = [g] := by
  have hd := h.inv
  obtain ⟨hroot, l, hl, hb⟩ := hin
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨h1, h2⟩ := below_on_path hd composed ht hb hl hi
  have hg : isGlobal r = false := by
    have := (hd.roots hroot).1
    simp only [isGlobal, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hr0, this⟩
  have hlen : 0 < l.length := List.length_pos_iff.mpr hl
  exact ran_eq _ (eventPath_ok hd composed t) true s hdel
    (covered_called _ (eventPath_ok hd composed t) hn s hs h1 hg
      ⟨_, (late_listens h hroot (hd.dels hdel)).1, rfl⟩ (by omega) h2 hi hr)

/-- **An event that crosses several delegation roots runs each delegated handler on its path once**
    (event.delegate.nested-roots, event.delegate.path-order): when every element of the path with a
    delegated handler for the type lies in the mount target of a mounted component, other than the
    global document, and no handler stops propagation, the elements whose handlers run are exactly those
    elements, in the order of the path. -/
theorem nested_roots {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    {t : Nat} (ht : t < d.size) (s : Slots) (hs : Clean s.handledAt)
    (hall : ∀ x ∈ nodesOf (eventPath d composed t), ((d.nd x).dels.lookup ty).isSome = true →
      Runs (d.env fx ty composed t) x ∧ ∃ r, r ≠ 0 ∧ InTarget d x r)
    (hn : NoStop (d.env fx ty composed t)) :
    dn (d.log fx ty composed true t s) =
        (nodesOf (eventPath d composed t)).filter (fun x => ((d.nd x).dels.lookup ty).isSome) ∧
      ∀ x ∈ nodesOf (eventPath d composed t), ∀ hx, (d.nd x).dels.lookup ty = some hx →
        ran (d.log fx ty composed true t s) x = [hx] := by
  have honce : ∀ x ∈ nodesOf (eventPath d composed t), ∀ hx, (d.nd x).dels.lookup ty = some hx →
      ran (d.log fx ty composed true t s) x = [hx] := by
    intro x hx k hk
    obtain ⟨hr, r, hr0, hin⟩ := hall x hx (by rw [hk]; rfl)
    exact once_below_root h fx ty composed ht s hs hk hr hin hr0 hx hn
  refine ⟨?_, honce⟩
  obtain ⟨h1, h2, h3⟩ := event_path_order h fx ty composed true t s
  refine eq_of_sublist_of_mem ?_ (h2.sublist List.filter_sublist) ?_
  · have := h1.filter (fun x => ((d.nd x).dels.lookup ty).isSome)
    rwa [List.filter_eq_self.mpr] at this
    intro x hx
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hx
    simp only [dcalls, List.mem_filter, beq_iff_eq] at hc
    subst e; rw [h3 c hc.1 hc.2]; rfl
  · intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hx2
    have := honce x hx1 k hk
    cases hf : (dcalls (d.log fx ty composed true t s)).filter (fun c => c.node == x) with
    | nil => unfold ran at this; rw [hf] at this; cases this
    | cons c cs =>
      have hm : c ∈ (dcalls (d.log fx ty composed true t s)).filter (fun c => c.node == x) := by
        rw [hf]; simp
      obtain ⟨m1, m2⟩ := List.mem_filter.mp hm
      exact List.mem_map.mpr ⟨c, m1, by simpa using m2⟩

/-- **A component mounted into a ShadowRoot** (event.delegate.shadow-root): for a bubbling event
    dispatched on an element `t` inside the ShadowRoot `r`, composed or not, the delegated handler of
    every element `x` from `t` up to `r` runs exactly once, whether `r` is open or closed and whatever
    contains its host, when no handler stops propagation. -/
theorem shadow_root {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    {t r : Nat} {l : List Nat} (hroot : r ∈ d.roots) (hsr : (d.nd r).host.isSome = true)
    (ht : Below d t l r) {x : Nat} (hx : x ∈ l) {hd : V} (hdel : (d.nd x).dels.lookup ty = some hd)
    (hr : Runs (d.env fx ty composed t) x) (hn : NoStop (d.env fx ty composed t)) :
    ran (d.log fx ty composed true t {}) x = [hd] := by
  have hi := h.inv
  have hl : l ≠ [] := fun e => by rw [e] at hx; cases hx
  have htl := below_lt hi ht hl
  obtain ⟨host, hh⟩ := Option.isSome_iff_exists.mp hsr
  have hr0 : r ≠ 0 := by have := (hi.host hh).1; omega
  -- the event path contains the elements up to the shadow root, composed or not
  have hxp : x ∈ nodesOf (eventPath d composed t) := by
    have hlen : l.length < d.size := by
      have := chain_length hi htl (l.length + 1)
      rw [below_chain ht] at this; simp at this; omega
    obtain ⟨p1, _⟩ := below_path ht composed d.size true hlen
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hx
    have hil := (List.getElem?_eq_some_iff.mp hi').1
    exact List.mem_of_getElem? ((p1 i hil).1.trans hi')
  exact once_below_root h fx ty composed htl {} (fun _ e => by cases e) hdel hr
    ⟨hroot, below_mem ht x hx⟩ hr0 hxp hn

/-- Below the document, only the first entry of the path is a target. -/
theorem light_target {d : Doc V} (h : DInv d) {x z : Nat} {l : List Nat} (hb : Below d x l z)
    (hz : z = 0) (c : Bool) : ∀ (f : Nat) (adj : Bool) (k : Nat) (e : PEntry), 1 ≤ k →
      (pathFrom d c f x adj)[k]? = some e → e.isTarget = false := by
  induction hb with
  | here z =>
    subst hz
    intro f adj k e hk he
    have h1 : (d.nd 0).host = none := by
      cases hh : (d.nd 0).host with
      | none => rfl
      | some y => have := (h.host hh).1; omega
    have h2 : (d.nd 0).parent = none := by
      cases hh : (d.nd 0).parent with
      | none => rfl
      | some y => have := (h.parent hh).1; omega
    cases f with
    | zero => simp [pathFrom] at he
    | succ f =>
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [pathFrom, h1, h2, ite_true, List.getElem?_cons_succ] at he
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; rfl
      | succ k => simp at he
  | @up x p z l h1 h2 _ ih =>
    intro f adj k e hk he
    cases f with
    | zero => simp [pathFrom] at he
    | succ f =>
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [pathFrom, h1, h2, List.getElem?_cons_succ] at he
      cases k with
      | zero =>
        cases f with
        | zero => simp [pathFrom] at he
        | succ f =>
          simp only [pathFrom, List.getElem?_cons_zero, Option.some.injEq] at he
          subst he; rfl
      | succ k => exact ih hz f false (k + 1) e (by omega) he

/-- `event.target` is the target for every listener when no later entry is one. -/
theorem tgtAt_first {path : List PEntry} {x : Nat} (h0 : (nodesOf path)[0]? = some x)
    (h : ∀ k e, 1 ≤ k → path[k]? = some e → e.isTarget = false) : ∀ j, tgtAt path j = some x
  | 0 => by simpa [tgtAt, nodesOf] using h0
  | j + 1 => by
    simp only [tgtAt]
    split
    · rename_i e he
      rw [h (j + 1) e (by omega) he]; exact tgtAt_first h0 h j
    · exact tgtAt_first h0 h j

/-- **An element outside the mount target** (event.delegate.outside-root): as long as a component is
    mounted (`d.roots` is not empty), the delegated handler of an element `x` runs exactly once for a
    bubbling event dispatched on `x`, wherever `x` is in the tree of the global document, when no
    handler stops propagation. No mount target needs to contain `x`, and `x` may be disabled or be a
    mount target itself. -/
theorem outside_root {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    (hroots : d.roots ≠ []) {x : Nat} {l : List Nat} (hb : Below d x l 0) (hx0 : x ≠ 0) {g : V}
    (hdel : (d.nd x).dels.lookup ty = some g) (hn : NoStop (d.env fx ty composed x)) :
    ran (d.log fx ty composed true x {}) x = [g] := by
  have hi := h.inv
  have hl : l ≠ [] := fun e => by subst e; cases hb; exact hx0 rfl
  have hxl := below_lt hi hb hl
  have hpt := path_target d hi composed x
  obtain ⟨h1, h2⟩ := below_on_path hi composed hxl hb hl hpt
  obtain ⟨r, rs, hr⟩ : ∃ r rs, d.roots = r :: rs := by
    cases hc : d.roots with
    | nil => exact absurd hc hroots
    | cons r rs => exact ⟨r, rs, rfl⟩
  exact ran_eq _ (eventPath_ok hi composed x) true {} hdel
    (target_called _ (eventPath_ok hi composed x) hn h1
      ⟨_, (late_listens h (r := r) (by rw [hr]; simp) (hi.dels hdel)).2, rfl⟩ (Nat.le_zero.mp h2) hpt hx0
      ⟨by rw [show (d.env fx ty composed x).deleg x = some g from hdel]; rfl,
        .inr (fun j _ => tgtAt_first hpt (light_target hi hb rfl composed d.size true) j)⟩)

/-- The parents and hosts away from a changed node. -/
theorem below_congr {d d' : Doc V} {x z : Nat} {l : List Nat} (hb : Below d x l z)
    (h : ∀ y ∈ l, (d'.nd y).parent = (d.nd y).parent ∧ (d'.nd y).host = (d.nd y).host) :
    Below d' x l z := by
  induction hb with
  | here => exact .here _
  | @up x p z l h1 h2 _ ih =>
    obtain ⟨a, b⟩ := h x (by simp)
    exact .up (b.trans h1) (a.trans h2) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- **User code moves an element out of the mount target** (event.delegate.outside-root): after any
    operations that leave a component mounted, moving an element `x` with a delegated handler to a node
    `p` of the tree of the global document keeps its handler running, exactly once, for a bubbling event
    dispatched on `x`. -/
theorem outside_root_moved {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    (hroots : d.roots ≠ []) {x p : Nat} {l : List Nat} (hp : Below d p l 0)
    (hok : (Op.insert x p : Op V).ok d = true) {g : V} (hdel : (d.nd x).dels.lookup ty = some g)
    (hn : NoStop ((step d (.insert x p)).env fx ty composed x)) :
    ran ((step d (.insert x p)).log fx ty composed true x {}) x = [g] := by
  have hi := h.inv
  have hst : step d (.insert x p) = (Op.insert x p).run d := by unfold step; rw [ite_eq_left hok]
  simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne,
    Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have hxl : x ∉ l := by
    intro hm
    have hc : x ∈ d.chain (l.length + 1) p := by rw [below_chain hp]; simp [hm]
    have := chain_complete hi h5 (mem_chain hc)
    rw [List.contains_iff_mem.mpr this] at h6; cases h6
  have hself : ((step d (.insert x p)).nd x) = { d.nd x with parent := some p } := by
    rw [hst]; simp [Op.run, Doc.upd]
  refine outside_root (h.step _) fx ty composed ?_ (l := x :: l) (.up (p := p) ?_ ?_ ?_) (by omega) ?_ hn
  · rw [hst]; exact hroots
  · rw [hself]; exact h3
  · rw [hself]
  · refine below_congr hp (fun y hy => ?_)
    have hyx : y ≠ x := fun e => hxl (e ▸ hy)
    rw [hst]; simp [Op.run, Doc.upd, hyx]
  · rw [hself]; exact hdel

/-- **A type that is registered after the root was created** (event.delegate.late-registration): when
    SetDelegatedHandler gives an element `x` below a live delegation root `r` its first handler of a
    type, registered or not before, the handler runs exactly once for a bubbling event of the type
    dispatched on `x` or on an element of its tree below it. -/
theorem late_registration {d : Doc V} (h : Reach d) (fx : V → Eff) (ty : String) (composed : Bool)
    {r x t : Nat} {l : List Nat} (hroot : r ∈ d.roots) (hr0 : r ≠ 0) (hb : Below d t l r) (hx : x ∈ l)
    (hdis : (d.nd x).disabled = false) (g : V)
    (hn : NoStop ((step d (.delegate x ty (some g))).env fx ty composed t)) :
    ran ((step d (.delegate x ty (some g))).log fx ty composed true t {}) x = [g] := by
  have hi := h.inv
  have hl : l ≠ [] := fun e => by rw [e] at hx; cases hx
  obtain ⟨l', hl', hb'⟩ := below_mem hb x hx
  obtain ⟨hx2, hxl, hxh⟩ : 2 ≤ x ∧ x < d.size ∧ (d.nd x).host = none := by
    cases hb' with
    | here => exact absurd rfl hl'
    | up a b _ => exact ⟨(hi.parent b).1, (hi.parent b).2.1, a⟩
  have hst : step d (.delegate x ty (some g)) =
      (d.upd x fun n => { n with dels := setDel n.dels ty (some g) }).register ty := by
    unfold step; rw [ite_eq_left (by simp [Op.ok, hx2, hxl, hxh])]; rfl
  have hnd := register_nd (d.upd x fun n => { n with dels := setDel n.dels ty (some g) }) ty
  have hsame : ∀ y, ((step d (.delegate x ty (some g))).nd y).parent = (d.nd y).parent ∧
      ((step d (.delegate x ty (some g))).nd y).host = (d.nd y).host := by
    intro y
    rw [hst, (hnd y).1, (hnd y).2.1]
    by_cases e : y = x
    · subst e; rw [upd_self]; exact ⟨rfl, rfl⟩
    · rw [upd_other d _ e]; exact ⟨rfl, rfl⟩
  have hroot' : r ∈ (step d (.delegate x ty (some g))).roots := by
    rw [hst, (hnd 0).2.2.2.2.2.2.1]; exact hroot
  have hdel : ((step d (.delegate x ty (some g))).nd x).dels.lookup ty = some g := by
    rw [hst, (hnd x).2.2.1, upd_self]; exact lookup_setDel_self _ ty g
  have hdis' : ((step d (.delegate x ty (some g))).nd x).disabled = false := by
    rw [hst, (hnd x).2.2.2.1, upd_self]; exact hdis
  have hbt := below_congr (d' := step d (.delegate x ty (some g))) hb (fun y _ => hsame y)
  have hi' := (h.step (.delegate x ty (some g))).inv
  have htl := below_lt hi' hbt hl
  have hxp : x ∈ nodesOf (eventPath (step d (.delegate x ty (some g))) composed t) := by
    have hlen : l.length < (step d (.delegate x ty (some g))).size := by
      have := chain_length hi' htl (l.length + 1)
      rw [below_chain hbt] at this; simp at this; omega
    obtain ⟨p1, _⟩ := below_path hbt composed _ true hlen
    obtain ⟨i, hi''⟩ := List.mem_iff_getElem?.mp hx
    exact List.mem_of_getElem? ((p1 i (List.getElem?_eq_some_iff.mp hi'').1).1.trans hi'')
  exact once_below_root (h.step _) fx ty composed htl {} (fun _ e => by cases e) hdel
    ⟨by rw [show ((step d (.delegate x ty (some g))).env fx ty composed t).deleg x = some g from hdel]; rfl,
      .inl hdis'⟩
    ⟨hroot', below_mem hbt x hx⟩ hr0 hxp hn

/-- **The same Event object dispatched again** (event.delegate.redispatch). The first dispatch, on
    `t1`, reached the delegation listener of the document: the document is on its path, a component is
    mounted, and nothing stopped propagation. It started from any slots, so it may itself be a
    redispatch; if it was dispatched on the document itself, the slot must have been clean. Then a
    second dispatch of the object, on any node `t2` of the document as it is by then (`d2`), runs the
    delegated handler of every element of its path that lies in the mount target of a mounted component,
    other than the global document, exactly once, as for a new event. -/
theorem redispatch {d1 d2 : Doc V} (h1 : Reach d1) (h2 : Reach d2) (fx : V → Eff) (ty : String)
    (c1 c2 : Bool) {t1 t2 : Nat} (s : Slots)
    (hdoc : 0 ∈ nodesOf (eventPath d1 c1 t1)) (hm : d1.roots ≠ []) (hreg : ty ∈ d1.registered)
    (hstop : (dispatch (d1.env fx ty c1 t1) true s).stop = false) (h0 : t1 ≠ 0 ∨ Clean s.handledAt)
    (ht : t2 < d2.size) {x r : Nat} {g : V} (hdel : (d2.nd x).dels.lookup ty = some g)
    (hr : Runs (d2.env fx ty c2 t2) x) (hin : InTarget d2 x r) (hr0 : r ≠ 0)
    (hxp : x ∈ nodesOf (eventPath d2 c2 t2)) (hn : NoStop (d2.env fx ty c2 t2)) :
    ran (d2.log fx ty c2 true t2 (dispatch (d1.env fx ty c1 t1) true s).slots) x = [g] := by
  have hi := h1.inv
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hdoc
  obtain ⟨r1, rs, hr1⟩ : ∃ r rs, d1.roots = r :: rs := by
    cases hc : d1.roots with
    | nil => exact absurd hc hm
    | cons r rs => exact ⟨r, rs, rfl⟩
  refine once_below_root h2 fx ty c2 ht _ ?_ hdel hr hin hr0 hxp hn
  refine reached_clean (d1.env fx ty c1 t1) (eventPath_ok hi c1 t1) s hj
    ⟨_, (late_listens h1 (r := r1) (by rw [hr1]; simp) hreg).2, rfl⟩ hstop ?_
  rcases h0 with h0 | h0
  · refine .inl (fun e => ?_)
    subst e
    rw [path_target d1 hi c1 t1] at hj
    cases hj; exact h0 rfl
  · exact .inr h0

/-! ## Listeners of user code at the mount target -/

/-- The node `r` stays the target of a live delegation root through the operations `os`. -/
def Stays (r : Nat) : Doc V → List (Op V) → Prop
  | d, [] => r ∈ d.roots
  | d, o :: os => r ∈ d.roots ∧ Stays r (step d o) os

/-- As long as a node is a mount target, its listeners stay in the order in which they were added. -/
theorem step_listeners {d : Doc V} (hd : DInv d) (o : Op V) {r : Nat} (hr : r ∈ (step d o).roots) :
    ∃ more, ((step d o).nd r).listeners = (d.nd r).listeners ++ more := by
  have hself : ∃ more, (d.nd r).listeners = (d.nd r).listeners ++ more := ⟨[], by simp⟩
  have hupd : ∀ (x : Nat) (f : Nd V → Nd V), (∀ n, ∃ more, (f n).listeners = n.listeners ++ more) →
      ∃ more, ((d.upd x f).nd r).listeners = (d.nd r).listeners ++ more := by
    intro x f hf
    by_cases e : r = x
    · subst e; rw [upd_self]; exact hf _
    · rw [upd_other d f e]; exact hself
  have hreg : ∀ (d' : Doc V) (t : String), ∃ more,
      ((d'.register t).nd r).listeners = (d'.nd r).listeners ++ more := by
    intro d' t
    unfold Doc.register; split
    · exact ⟨[], by simp⟩
    · rw [(listen_nd _ _ _).2.2.2.2.2]; split
      · obtain ⟨m, e, _⟩ := addRoots_append [t] (d'.nd r).listeners; exact ⟨m, e⟩
      · exact ⟨[], by simp⟩
  unfold step at hr ⊢
  split
  · rename_i ho
    rw [ite_eq_left ho] at hr
    cases o with
    | create =>
      simp only [Op.run]; split
      · rename_i e; rw [e, hd.fresh (Nat.le_refl _)]; exact ⟨[], rfl⟩
      · exact hself
    | attachShadow h c =>
      simp only [Op.run]; split
      · rename_i e; rw [e, hd.fresh (Nat.le_refl _)]; exact ⟨[], rfl⟩
      · exact hself
    | insert x p => exact hupd x (fun n => { n with parent := some p }) (fun n => ⟨[], by simp⟩)
    | remove x => exact hupd x (fun n => { n with parent := none }) (fun n => ⟨[], by simp⟩)
    | disable x b => exact hupd x (fun n => { n with disabled := b }) (fun n => ⟨[], by simp⟩)
    | native x t c h => exact hupd x (fun n => { n with listeners := n.listeners ++ [.native t c h] }) (fun n => ⟨_, rfl⟩)
    | managed x t c h => exact hupd x (fun n => { n with listeners := n.listeners ++ [.managed t c h] }) (fun n => ⟨_, rfl⟩)
    | register t => exact hreg d t
    | delegate x t h =>
      obtain ⟨m1, e1⟩ := hreg (d.upd x fun n => { n with dels := setDel n.dels t h }) t
      obtain ⟨m2, e2⟩ := hupd x (fun n => { n with dels := setDel n.dels t h }) (fun n => ⟨[], by simp⟩)
      exact ⟨m2 ++ m1, by simp only [Op.run]; rw [e1, e2, List.append_assoc]⟩
    | mount q =>
      simp only [Op.run]
      rw [(listen_nd _ _ _).2.2.2.2.2]; split
      · obtain ⟨m, e, _⟩ := addRoots_append d.registered (d.nd r).listeners; exact ⟨m, e⟩
      · exact hself
    | unmount q =>
      have hl : listening (d.roots.erase q) r = true := by
        have : r ∈ d.roots.erase q := hr
        simp [listening, this]
      simp only [Op.run, hl, ite_true]; exact hself
  · exact hself

theorem steps_listeners : ∀ (os : List (Op V)) {d : Doc V}, DInv d → ∀ {r : Nat}, Stays r d os →
    ∃ more, ((steps d os).nd r).listeners = (d.nd r).listeners ++ more
  | [], _, _, _, _ => ⟨[], by simp [steps]⟩
  | o :: os, d, hd, r, hs => by
    have hnext : r ∈ (step d o).roots := by
      cases os with
      | nil => exact hs.2
      | cons => exact hs.2.1
    obtain ⟨m1, e1⟩ := step_listeners hd o hnext
    obtain ⟨m2, e2⟩ := steps_listeners os (dinv_step hd o) hs.2
    exact ⟨m1 ++ m2, by
      show ((steps (step d o) os).nd r).listeners = _
      rw [e2, e1, List.append_assoc]⟩

/-- The listener that `addEventListener` adds is the last one. -/
theorem native_step {d : Doc V} (hd : DInv d) {r : Nat} (hr : r ∈ d.roots) (ty : String) (hu : V) :
    ((step d (.native r ty false hu)).nd r).listeners = (d.nd r).listeners ++ [.native ty false hu] ∧
      (step d (.native r ty false hu)).roots = d.roots := by
  have : (Op.native r ty false hu : Op V).ok d = true := by simp [Op.ok, (hd.roots hr).2]
  unfold step; rw [ite_eq_left this]
  exact ⟨by simp only [Op.run]; rw [upd_self], rfl⟩

/-- **User listeners at the mount target run after the delegated handlers**
    (event.delegate.root-listener-order, first sentence). User code adds a bubble-phase listener `hu`
    for the type to the target `r` of a live delegation root, after the type was registered; then any
    operations follow, during which `r` stays a mount target. For a bubbling event of the type whose
    path contains `r`, when no handler stops propagation, `hu` is called, no delegated handler of a node
    before `r` on the path runs after that call, and the delegated handler of every element of the path
    in the mount target runs before it (for a target other than the global document). -/
theorem root_listener_after {d : Doc V} (h : Reach d) (fx : V → Eff) {ty : String} (composed : Bool)
    {r : Nat} (hroot : r ∈ d.roots) (hreg : ty ∈ d.registered) (hu : V) (os : List (Op V))
    (hstay : Stays r (step d (.native r ty false hu)) os) {t j : Nat} (s : Slots) (d2 : Doc V)
    (hd2 : d2 = steps (step d (.native r ty false hu)) os) (ht : t < d2.size)
    (hj : (nodesOf (eventPath d2 composed t))[j]? = some r) (hn : NoStop (d2.env fx ty composed t)) :
    ∃ pre post, d2.log fx ty composed true t s = pre ++ ⟨hu, r, r, .native, false⟩ :: post ∧
      From (eventPath d2 composed t) j post ∧
      (r ≠ 0 → Clean s.handledAt → ∀ x ∈ nodesOf (eventPath d2 composed t), ∀ l, l ≠ [] →
        Below d2 x l r → Runs (d2.env fx ty composed t) x → Called pre x) := by
  have hi := h.inv
  have h2 : Reach d2 := by rw [hd2]; exact (h.step _).steps os
  have hi2 := h2.inv
  obtain ⟨more, e⟩ := steps_listeners os (dinv_step hi (.native r ty false hu)) hstay
  rw [← hd2, (native_step hi hroot ty hu).1, List.append_assoc, List.singleton_append] at e
  obtain ⟨pre, post, p1, p2, p3⟩ := after_root (d2.env fx ty composed t) (eventPath_ok hi2 composed t) hn s
    hj e ⟨_, (late_listens h hroot hreg).1, rfl⟩
  refine ⟨pre, post, p1, p2, fun hr0 hc x hx l hl hb hr => ?_⟩
  obtain ⟨i, hxi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨b1, b2⟩ := below_on_path hi2 composed ht hb hl hxi
  have hjj := inj_of (eventPath_ok hi2 composed t).nodup b1 hj
  have hlen : 0 < l.length := List.length_pos_iff.mpr hl
  have hg : isGlobal r = false := by
    simp only [isGlobal, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hr0, (hi.roots hroot).1⟩
  exact p3 hg hc i x (by show cstart (eventPath d2 composed t) j ≤ i; rw [← hjj]; exact b2)
    (by omega) hxi hr

/-- **When the type is registered later, the user listener runs before the delegated handlers**
    (event.delegate.root-listener-order, second sentence, event.delegate.late-registration). User code
    adds a bubble-phase listener `hu` for a type that is not registered to the target `r` of a live
    delegation root, on which there is no managed listener for the type; then any operations follow,
    during which `r` stays a mount target. For a bubbling event of the type whose path contains `r`, when
    no handler stops propagation, `hu` is called, and every delegated handler that runs before that call
    was run by a listener of a node inside `r`: an inner delegation root or a managed listener. In
    particular, when no node before `r` has such a listener, the delegated handler of every element of
    the path in the mount target runs after `hu`, and none before. -/
theorem root_listener_before {d : Doc V} (h : Reach d) (fx : V → Eff) {ty : String} (composed : Bool)
    {r : Nat} (hroot : r ∈ d.roots) (hreg : ty ∉ d.registered)
    (hman : ∀ l ∈ (d.nd r).listeners, ∀ g, l ≠ .managed ty false g) (hu : V) (os : List (Op V))
    (hstay : Stays r (step d (.native r ty false hu)) os) {t j : Nat} (s : Slots) (d2 : Doc V)
    (hd2 : d2 = steps (step d (.native r ty false hu)) os) (ht : t < d2.size)
    (hj : (nodesOf (eventPath d2 composed t))[j]? = some r) (hn : NoStop (d2.env fx ty composed t)) :
    ∃ pre post, d2.log fx ty composed true t s = pre ++ ⟨hu, r, r, .native, false⟩ :: post ∧
      (∀ c ∈ pre, c.kind = .delegated → ∃ i < j, (nodesOf (eventPath d2 composed t))[i]? = some c.at_ ∧
        ∃ l ∈ (d2.nd c.at_).listeners, isBoundary ty l) ∧
      ((∀ i < j, ∀ y, (nodesOf (eventPath d2 composed t))[i]? = some y →
          ∀ l ∈ (d2.nd y).listeners, ¬ isBoundary ty l) →
        dn pre = [] ∧ (r ≠ 0 → Clean s.handledAt → ∀ x ∈ nodesOf (eventPath d2 composed t), ∀ l, l ≠ [] →
          Below d2 x l r → Runs (d2.env fx ty composed t) x → Called post x)) := by
  have hi := h.inv
  have h2 : Reach d2 := by rw [hd2]; exact (h.step _).steps os
  have hi2 := h2.inv
  obtain ⟨more, e⟩ := steps_listeners os (dinv_step hi (.native r ty false hu)) hstay
  rw [← hd2, (native_step hi hroot ty hu).1, List.append_assoc, List.singleton_append] at e
  obtain ⟨pre, post, p1, p2⟩ := before_root (d2.env fx ty composed t) (eventPath_ok hi2 composed t) hn s
    hj e (fun l hl hb => by
      cases l with
      | native => exact hb
      | root u => simp only [isBoundary] at hb; subst hb; exact hreg (hi.only hl).2
      | managed u c g =>
        simp only [isBoundary] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hman _ hl g rfl)
  refine ⟨pre, post, p1, p2, fun hnb => ?_⟩
  have hpre : dn pre = [] := by
    simp only [dn, dcalls, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
    intro c hc hk
    obtain ⟨i, hij, hy, l, hl, hb⟩ := p2 c hc hk
    exact hnb i hij _ hy l hl hb
  refine ⟨hpre, fun hr0 hc x hx l hl hb hr => ?_⟩
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hr.1
  have hroot2 : r ∈ d2.roots := by
    have : ∀ (os : List (Op V)) (d : Doc V), Stays r d os → r ∈ (steps d os).roots := by
      intro os
      induction os with
      | nil => intro d h; exact h
      | cons o os ih => intro d h; exact ih _ h.2
    rw [hd2]; exact this os _ hstay
  have hone := once_below_root h2 fx ty composed ht s hc (show (d2.nd x).dels.lookup ty = some g from hg)
    hr ⟨hroot2, l, hl, hb⟩ hr0 hx hn
  have hcall : Called (d2.log fx ty composed true t s) x := by
    cases hf : (dcalls (d2.log fx ty composed true t s)).filter (fun c => c.node == x) with
    | nil => unfold ran at hone; rw [hf] at hone; cases hone
    | cons c cs =>
      have hm : c ∈ (dcalls (d2.log fx ty composed true t s)).filter (fun c => c.node == x) := by
        rw [hf]; simp
      obtain ⟨m1, m2⟩ := List.mem_filter.mp hm
      exact List.mem_map.mpr ⟨c, m1, by simpa using m2⟩
  have p1' : d2.log fx ty composed true t s = pre ++ ⟨hu, r, r, .native, false⟩ :: post := p1
  unfold Called at hcall ⊢
  rw [p1', dn_append, hpre] at hcall
  simpa [dn, dcalls] using hcall

end SvelteRender.Pkg12Events01
