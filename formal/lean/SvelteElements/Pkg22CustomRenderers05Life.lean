/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": the listener calls of a life
  (`Life` of `Pkg22CustomRenderers05Trace.lean`).

  * `late_life`: without a spread, one `addEventListener` for each event attribute and nothing else;
  * `Attached`, `attached_life`: with a spread, each removal has the type, the options and the function of the
    addition, and the attached listeners are those of the properties with a handler;
  * `att_handler`: the handler that an attached listener calls;
  * `user_life`: the listeners of `on`.
-/
import SvelteElements.Pkg22CustomRenderers05Trace

namespace SvelteElements.Pkg22CustomRenderers05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Rd place)
open SvelteElements.Pkg22CustomRenderers03
open SvelteElements.Pkg22CustomRenderers04

set_option autoImplicit false

variable {V : Type} (c : CfgE V)

/-! ## Calls for event attributes and calls of `on` -/

/-- The listener function of a call. -/
def LOp.lis : LOp V → Lis
  | .add _ _ _ l | .rem _ _ _ l => l

/-- Whether a call is about a listener of an event attribute. -/
def LOp.isAttr (a : LOp V) : Bool := match a.lis with
  | .attr _ => true
  | .user _ _ => false

/-- The names of event attributes. -/
def Evs.names (ev : Evs V) : List String := ev.hs.map (·.1)

/-- The call that adds the listener of an event attribute: its name and the number of the listener. -/
def addOf (x : Nat) (a : String × Nat) : LOp V := .add x (attrType a.1) (attrOpts a.1) (.attr a.2)
/-- The call that removes it. -/
def remOf (x : Nat) (a : String × Nat) : LOp V := .rem x (attrType a.1) (attrOpts a.1) (.attr a.2)

/-- What happened to an element says only this about its start tags. -/
def ElEv.ev? : ElEv V → Option (Evs V)
  | .new _ ev | .upd _ _ ev => some ev
  | _ => none

/-- The listener calls of a life, without the renderer. -/
def opsOf (l : List (Rd × ElEv V)) : List (LOp V) := l.flatMap fun e => e.2.ops c

/-- The calls of a life that are about its event attributes. -/
def attrOps (l : List (Rd × ElEv V)) : List (LOp V) := (opsOf c l).filter LOp.isAttr

variable {c}

theorem offOp_user {x g i : Nat} {ons : List (OnRec V)} {a : LOp V} (h : a ∈ offOp x g ons i) :
    ∃ r, ons[i]? = some r ∧ a = .rem x r.type (.given r.opts) (.user g i) := by
  unfold offOp at h
  split at h
  · rename_i r hr; exact ⟨r, hr, by simpa using h⟩
  · cases h

theorem tearRun_user {x g : Nat} {u : URun V} {a : LOp V} (h : a ∈ tearRun x g u) :
    ∃ i r, u.ons[i]? = some r ∧ a = .rem x r.type (.given r.opts) (.user g i) := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨r, h⟩ := offOp_user h
  exact ⟨i, r, h⟩

theorem runOps_user {x g : Nat} : ∀ (us : List (UOp V)) (ons : List (OnRec V)), ∀ a ∈ (runOps x g us ons).1,
    a.isAttr = false ∧ a.x = x
  | [], _, a, h => by cases h
  | .on t f o :: us, ons, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, rfl⟩
    · exact runOps_user us _ a h
  | .off i :: us, ons, a, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨r, _, rfl⟩ := offOp_user h; exact ⟨rfl, rfl⟩
    · exact runOps_user us _ a h

theorem tearActs_user {x : Nat} {runs : List (URun V)} {as : List (Option Nat × Act V)} {a : LOp V}
    (h : a ∈ tearActs c x runs as) :
    ∃ g i u r, runs[g]? = some u ∧ u.ons[i]? = some r ∧ a = .rem x r.type (.given r.opts) (.user g i) := by
  obtain ⟨q, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · rename_i g u _ hu
    obtain ⟨i, r, h1, h2⟩ := tearRun_user h
    refine ⟨g, i, u, r, ?_, h1, h2⟩
    cases hq : q.1 with
    | none => rw [hq] at hu; cases hu
    | some g' =>
      rw [hq] at hu
      simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hu
      obtain ⟨u', h3, rfl, rfl⟩ := hu
      exact h3
  · cases h

/-- The calls for actions and attachments are not about listeners of event attributes. -/
theorem stepActs_user (x : Nat) : ∀ (as : List (Option Nat × Act V)) (runs : List (URun V)),
    ∀ a ∈ (stepActs c x runs as).1, a.isAttr = false ∧ a.x = x
  | [], _, a, h => by cases h
  | (g, b) :: rest, runs, a, h => by
    unfold stepActs at h
    split at h
    · exact stepActs_user x rest _ a h
    · rcases List.mem_append.mp h with h | h
      · exact runOps_user _ _ a h
      · exact stepActs_user x rest _ a h

/-- `stepActs_user` for the teardowns and the new runs. -/
theorem acts_user {x : Nat} {as : List (Option Nat × Act V)} {runs : List (URun V)} {a : LOp V}
    (h : a ∈ tearActs c x runs as ++ (stepActs c x runs as).1) : a.isAttr = false ∧ a.x = x := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := tearActs_user h; exact ⟨rfl, rfl⟩
  · exact stepActs_user x _ _ a h

theorem elDel_user {x : Nat} {st : ElSt V} {a : LOp V} (h : a ∈ elDel x st) :
    ∃ g i u r, st.runs[g]? = some u ∧ u.ons[i]? = some r ∧ a = .rem x r.type (.given r.opts) (.user g i) := by
  obtain ⟨g, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · rename_i u hu
    obtain ⟨i, r, h1, h2⟩ := tearRun_user h
    exact ⟨g, i, u, r, hu, h1, h2⟩
  · cases h

theorem elOff_user {x g i : Nat} {st : ElSt V} {a : LOp V} (h : a ∈ elOff x st g i) :
    ∃ u r, st.runs[g]? = some u ∧ u.ons[i]? = some r ∧ a = .rem x r.type (.given r.opts) (.user g i) := by
  unfold elOff at h
  split at h
  · rename_i u hu
    obtain ⟨r, h1, h2⟩ := offOp_user h
    exact ⟨u, r, hu, h1, h2⟩
  · cases h

theorem syncOps_attr (x : Nat) (w : List String) (att : List (String × Nat)) (n : Nat) :
    (syncOps x w att n : List (LOp V)) = (dropped w att).map (remOf x) ++ (fresh w att n).map (addOf x) := rfl

/-- The calls for event attributes of an update are those of `syncOps`. -/
theorem elUpd_attr (x : Nat) (st : ElSt V) (ev : Evs V) :
    ((elUpd c x st ev).1).filter LOp.isAttr = syncOps x (wanted c ev) st.att st.next := by
  unfold elUpd
  dsimp only
  rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro a ha; rw [(acts_user ha).1]; decide
  · intro a ha
    rw [syncOps_attr] at ha
    rcases List.mem_append.mp ha with h | h <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp h <;> rfl

theorem elDel_attr (x : Nat) (st : ElSt V) : (elDel x st).filter LOp.isAttr = [] := by
  rw [List.filter_eq_nil_iff]
  intro a ha; obtain ⟨_, _, _, _, _, _, rfl⟩ := elDel_user ha; exact Bool.false_ne_true

theorem elOff_attr (x : Nat) (st : ElSt V) (g i : Nat) : (elOff x st g i).filter LOp.isAttr = [] := by
  rw [List.filter_eq_nil_iff]
  intro a ha; obtain ⟨_, _, _, _, rfl⟩ := elOff_user ha; exact Bool.false_ne_true

/-- Every call of what happens to an element is about this element. -/
theorem ops_x (e : ElEv V) : ∀ a ∈ e.ops c, subj (Step.el .dom e) = some a.x := by
  intro a ha
  have hu : ∀ x st ev, a ∈ (elUpd c x st ev).1 → a.x = x := by
    intro x st ev ha
    rcases List.mem_append.mp ha with h | h
    · rw [syncOps_attr] at h
      rcases List.mem_append.mp h with h | h <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp h <;> rfl
    · exact (acts_user h).2
  cases e with
  | new x ev => rw [hu _ _ _ ha]; rfl
  | upd x st ev => rw [hu _ _ _ ha]; rfl
  | del x st => obtain ⟨_, _, _, _, _, _, rfl⟩ := elDel_user ha; rfl
  | off x st g i => obtain ⟨_, _, _, _, rfl⟩ := elOff_user ha; rfl

theorem fmap_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self, fmap_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem flat_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, flat_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem lisOn_step (x : Nat) (s : Step V) : lisOn x (s.calls c) = lifeCalls c (onEl x [s]) := by
  cases s with
  | node r a => rfl
  | el r e =>
    have h : ∀ a ∈ e.ops c, subj (Step.el r e) = some a.x := fun a ha => by
      rw [← ops_x e a ha]; cases e <;> rfl
    unfold lisOn
    simp only [Step.calls, List.filterMap_map]
    by_cases hx : subj (Step.el r e) = some x
    · have h1 : lifeCalls c (onEl x [Step.el r e]) = (e.ops c).map fun a => (r, a) := by
        simp [lifeCalls, onEl, hx]
      rw [h1, ← List.filterMap_eq_map]
      refine fmap_congr fun a ha => ?_
      have := h a ha
      rw [hx] at this
      simp [Option.some.inj this]
    · have h1 : lifeCalls c (onEl x [Step.el r e]) = [] := by simp [lifeCalls, onEl, hx]
      rw [h1, List.filterMap_eq_nil_iff]
      intro a ha
      have : a.x ≠ x := fun h' => hx (h' ▸ h a ha)
      simp [this]

theorem lisOn_append (x : Nat) (a b : List (Rd × Cl V)) : lisOn x (a ++ b) = lisOn x a ++ lisOn x b :=
  List.filterMap_append ..

/-- **The listener calls about an element in a run are those of its life.** -/
theorem lisOn_calls (x : Nat) (ss : List (Step V)) : lisOn x (callsOf c ss) = lifeCalls c (onEl x ss) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h1 : callsOf c (s :: ss) = s.calls c ++ callsOf c ss := rfl
    rw [h1, lisOn_append, ih, lisOn_step, show s :: ss = [s] ++ ss from rfl, onEl_append]
    simp [lifeCalls]

/-- All calls of a life are made on the renderer of the element. -/
theorem life_rd {r : Rd} {x : Nat} {l : List (Rd × ElEv V)} {st : ElSt V} {b : Bool} (h : Life c r x l st b) :
    lifeCalls c l = (opsOf c l).map fun a => (r, a) := by
  have key : ∀ e ∈ l, e.1 = r := by
    have one : ∀ (l : List (Rd × ElEv V)) (a : ElEv V), (∀ e ∈ l, e.1 = r) → ∀ e ∈ l ++ [(r, a)], e.1 = r := by
      intro l a h e he
      rcases List.mem_append.mp he with he | he
      · exact h e he
      · rw [List.mem_singleton.mp he]
    induction h with
    | new ev => intro e he; rw [List.mem_singleton.mp he]
    | upd _ _ _ ih => exact one _ _ ih
    | del _ ih => exact one _ _ ih
    | off _ _ _ ih => exact one _ _ ih
  unfold lifeCalls opsOf
  rw [List.map_flatMap]
  exact flat_congr fun e he => by rw [key e he]

theorem opsOf_append (a b : List (Rd × ElEv V)) : opsOf c (a ++ b) = opsOf c a ++ opsOf c b := List.flatMap_append ..

theorem attrOps_append (a b : List (Rd × ElEv V)) : attrOps c (a ++ b) = attrOps c a ++ attrOps c b := by
  unfold attrOps; rw [opsOf_append, List.filter_append]

theorem attrOps_one (r : Rd) (e : ElEv V) : attrOps c [(r, e)] = (e.ops c).filter LOp.isAttr := by
  simp [attrOps, opsOf]

/-! ## Without a spread -/

theorem wanted_late {ev : Evs V} (h : ev.merged = false) : wanted c ev = ev.names := by
  unfold wanted Evs.names
  rw [List.filter_eq_self.mpr]
  intro a _; rw [h]; rfl

theorem sync_same (x : Nat) (w : List String) (n m : Nat) :
    (syncOps x w (w.zipIdx n) m : List (LOp V)) = [] ∧ stay w (w.zipIdx n) = w.zipIdx n ∧ fresh w (w.zipIdx n) m = [] := by
  have h1 : ∀ a ∈ w.zipIdx n, w.contains a.1 = true := by
    intro a ha
    simp only [List.contains_iff_mem]
    exact List.fst_mem_of_mem_zipIdx ha
  have h2 : dropped w (w.zipIdx n) = [] := by
    rw [dropped, List.filter_eq_nil_iff]; intro a ha; rw [h1 a ha]; decide
  have h3 : fresh w (w.zipIdx n) m = [] := by
    have : (w.filter fun k => !(w.zipIdx n).any (·.1 == k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      have : k ∈ (w.zipIdx n).map (·.1) := by rw [List.zipIdx_map_fst]; exact hk
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp this
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq]
      exact ⟨a, ha, rfl⟩
    rw [fresh, this]; rfl
  refine ⟨by rw [syncOps_attr, h2, h3]; rfl, ?_, h3⟩
  rw [stay, List.filter_eq_self]; exact h1

theorem fresh_nil (w : List String) (n : Nat) : fresh w [] n = w.zipIdx n := by
  rw [fresh, List.filter_eq_self.mpr]
  intro a _; rfl

/-- An update of an element without a spread makes no call for its event attributes. -/
theorem late_upd {x : Nat} {st : ElSt V} {ev : Evs V} (hs : sameTag st.src ev = true) (hm : st.src.merged = false)
    (ha : st.att = st.src.names.zipIdx) :
    ev.merged = false ∧ ev.names = st.src.names ∧ ((elUpd c x st ev).1).filter LOp.isAttr = [] ∧
      (elUpd c x st ev).2.att = ev.names.zipIdx := by
  simp only [sameTag, hm, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨h1, h2⟩, _⟩ := hs
  have h2 : ev.names = st.src.names := h2.symm
  obtain ⟨s1, s2, s3⟩ := sync_same (V := V) x ev.names 0 st.next
  refine ⟨h1.symm, h2, ?_, ?_⟩
  · rw [elUpd_attr, wanted_late h1.symm, ha, ← h2]; exact s1
  · simp only [elUpd]; rw [wanted_late h1.symm, ha, ← h2, s2, s3, List.append_nil]

/-- **Without a spread** (renderer.event.listener, renderer.event.handler-update,
    renderer.event.no-remove-on-destroy): in a whole life of an element, also after its destruction, the calls
    for its event attributes are one `addEventListener` for each of them, in order, with a function of its own. -/
theorem late_life {r : Rd} {x : Nat} {l : List (Rd × ElEv V)} {st : ElSt V} {b : Bool} (h : Life c r x l st b)
    (hm : st.src.merged = false) :
    attrOps c l = st.src.names.zipIdx.map (addOf x) ∧ st.att = st.src.names.zipIdx := by
  induction h with
  | new ev =>
    have hw : wanted c ev = ev.names := wanted_late hm
    constructor
    · rw [attrOps_one]
      show ((elUpd c x ElSt.init ev).1).filter LOp.isAttr = _
      rw [elUpd_attr, hw, syncOps_attr]
      show [] ++ (fresh ev.names [] 0).map (addOf x) = _
      rw [fresh_nil]; rfl
    · show stay _ [] ++ fresh (wanted c ev) [] 0 = _
      rw [hw, fresh_nil]; rfl
  | @upd l st ev h hs ih =>
    have hm0 : st.src.merged = false := by
      simp only [sameTag, Bool.and_eq_true, beq_iff_eq] at hs
      rw [hs.1.1]; exact hm
    obtain ⟨i1, i2⟩ := ih hm0
    obtain ⟨_, u2, u3, u4⟩ := late_upd (c := c) (x := x) hs hm0 i2
    refine ⟨?_, u4⟩
    rw [attrOps_append, attrOps_one, i1]
    show _ ++ ((elUpd c x st ev).1).filter LOp.isAttr = _
    rw [u3, List.append_nil]
    show _ = ev.names.zipIdx.map (addOf x)
    rw [u2]
  | @del l st h ih =>
    obtain ⟨i1, i2⟩ := ih hm
    refine ⟨?_, i2⟩
    rw [attrOps_append, attrOps_one, i1]
    show _ ++ (elDel x st).filter LOp.isAttr = _
    rw [elDel_attr, List.append_nil]
  | @off l st b g i h ih =>
    obtain ⟨i1, i2⟩ := ih hm
    refine ⟨?_, i2⟩
    rw [attrOps_append, attrOps_one, i1]
    show _ ++ (elOff x st g i).filter LOp.isAttr = _
    rw [elOff_attr, List.append_nil]

/-! ## With a spread -/

/-- **The attached listeners after some calls** (sec-renderer-objects): `addEventListener` with a function that
    is not attached attaches it with the type and the options; `removeEventListener` is called with the type,
    the options and the function of an attached listener, and detaches it. -/
inductive Attached (x : Nat) : List (LOp V) → List (String × Opts V × Lis) → Prop where
  | nil : Attached x [] []
  | add {ops : List (LOp V)} {l : List (String × Opts V × Lis)} (t : String) (o : Opts V) (f : Lis)
      (h : Attached x ops l) (hf : f ∉ l.map (·.2.2)) : Attached x (ops ++ [.add x t o f]) (l ++ [(t, o, f)])
  | rem {ops : List (LOp V)} {l1 l2 : List (String × Opts V × Lis)} (t : String) (o : Opts V) (f : Lis)
      (h : Attached x ops (l1 ++ (t, o, f) :: l2)) : Attached x (ops ++ [.rem x t o f]) (l1 ++ l2)

/-- The listener of an event attribute as the renderer has it. -/
def regOf (a : String × Nat) : String × Opts V × Lis := (attrType a.1, attrOpts a.1, .attr a.2)

theorem attached_rems {x : Nat} (p : String × Nat → Bool) : ∀ (att pre : List (String × Nat)) (ops : List (LOp V)),
    Attached x ops ((pre ++ att).map regOf) →
      Attached x (ops ++ (att.filter p).map (remOf x)) ((pre ++ att.filter fun a => !p a).map regOf)
  | [], pre, ops, h => by simpa using h
  | a :: att, pre, ops, h => by
    cases hp : p a with
    | true =>
      have h1 : Attached x (ops ++ [remOf x a]) ((pre ++ att).map regOf) := by
        rw [List.map_append] at h ⊢
        exact Attached.rem _ _ _ h
      have h2 := attached_rems p att pre _ h1
      simpa [List.filter_cons, hp] using h2
    | false =>
      have h1 : Attached x ops (((pre ++ [a]) ++ att).map regOf) := by simpa using h
      have h2 := attached_rems p att _ _ h1
      simpa [List.filter_cons, hp] using h2

theorem attached_adds {x : Nat} : ∀ (ks : List String) (n : Nat) (att : List (String × Nat)) (ops : List (LOp V)),
    (∀ a ∈ att, a.2 < n) → Attached x ops (att.map regOf) →
      Attached x (ops ++ (ks.zipIdx n).map (addOf x)) ((att ++ ks.zipIdx n).map regOf)
  | [], n, att, ops, _, h => by simpa using h
  | k :: ks, n, att, ops, hn, h => by
    have h1 : Attached x (ops ++ [addOf x (k, n)]) ((att ++ [(k, n)]).map regOf) := by
      rw [List.map_append]
      refine Attached.add _ _ _ h ?_
      simp only [List.map_map, List.mem_map, not_exists, not_and]
      intro a ha he
      have := hn a ha
      simp [regOf] at he
      omega
    have h2 := attached_adds ks (n + 1) (att ++ [(k, n)]) _ (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · have := hn a ha; omega
      · simp at ha; subst ha; dsimp only; omega) h1
    simpa [List.zipIdx_cons] using h2

/-- What the state of an element says about the listeners of its event attributes. -/
structure AttOK (st : ElSt V) : Prop where
  names : (st.att.map (·.1)).Nodup
  nums : (st.att.map (·.2)).Nodup
  lt : ∀ a ∈ st.att, a.2 < st.next
  mem : ∀ k, k ∈ st.att.map (·.1) ↔ k ∈ wanted c st.src

theorem mem_stay {w : List String} {att : List (String × Nat)} {a : String × Nat} : a ∈ stay w att ↔ a ∈ att ∧ a.1 ∈ w := by
  simp [stay, List.mem_filter]

theorem mem_fresh {w : List String} {att : List (String × Nat)} {n : Nat} {a : String × Nat} (h : a ∈ fresh w att n) :
    a.1 ∈ w ∧ a.1 ∉ att.map (·.1) ∧ n ≤ a.2 ∧ a.2 < n + (fresh w att n).length := by
  have h1 := List.fst_mem_of_mem_zipIdx h
  obtain ⟨h2, h3⟩ := List.mem_filter.mp h1
  have h4 := List.snd_lt_add_of_mem_zipIdx h
  refine ⟨h2, ?_, List.le_snd_of_mem_zipIdx h, by simpa [fresh] using h4⟩
  intro hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  have : (att.any fun b => b.1 == a.1) = true := List.any_eq_true.mpr ⟨b, hb, by simpa using he⟩
  rw [this] at h3; cases h3

theorem wanted_nodup {ev : Evs V} (h : ev.names.Nodup) : (wanted c ev).Nodup :=
  (List.filter_sublist.map _).nodup h

theorem attOK_upd {x : Nat} {st : ElSt V} {ev : Evs V} (h : AttOK (c := c) st ∨ st = ElSt.init) (hn : ev.names.Nodup) :
    AttOK (c := c) (elUpd c x st ev).2 := by
  obtain ⟨h1, h2, h3⟩ : (st.att.map (·.1)).Nodup ∧ (st.att.map (·.2)).Nodup ∧ ∀ a ∈ st.att, a.2 < st.next := by
    rcases h with h | rfl
    · exact ⟨h.names, h.nums, h.lt⟩
    · simp [ElSt.init]
  have hw := wanted_nodup (c := c) hn
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · show ((stay (wanted c ev) st.att ++ fresh (wanted c ev) st.att st.next).map (·.1)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨(List.filter_sublist.map _).nodup h1, ?_, ?_⟩
    · rw [fresh, List.zipIdx_map_fst]; exact List.filter_sublist.nodup hw
    · rintro k hk k' hk' rfl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
      obtain ⟨b, hb, hab⟩ := List.mem_map.mp hk'
      exact (mem_fresh hb).2.1 (hab ▸ List.mem_map_of_mem (mem_stay.mp ha).1)
  · show ((stay (wanted c ev) st.att ++ fresh (wanted c ev) st.att st.next).map (·.2)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨(List.filter_sublist.map _).nodup h2, ?_, ?_⟩
    · rw [fresh, List.zipIdx_map_snd]; exact List.nodup_range'
    · rintro k hk k' hk' rfl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
      obtain ⟨b, hb, hab⟩ := List.mem_map.mp hk'
      have := h3 a (mem_stay.mp ha).1
      have := (mem_fresh hb).2.2.1
      omega
  · intro a ha
    show a.2 < st.next + (fresh (wanted c ev) st.att st.next).length
    rcases List.mem_append.mp ha with ha | ha
    · have := h3 a (mem_stay.mp ha).1; omega
    · exact (mem_fresh ha).2.2.2
  · show k ∈ ((stay (wanted c ev) st.att ++ fresh (wanted c ev) st.att st.next).map (·.1)) ↔ k ∈ wanted c ev
    rw [List.map_append, List.mem_append]
    constructor
    · rintro (h | h) <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      · exact (mem_stay.mp ha).2
      · exact (mem_fresh ha).1
    · intro hk
      by_cases hq : k ∈ st.att.map (·.1)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        exact .inl (List.mem_map_of_mem (mem_stay.mpr ⟨ha, hk⟩))
      · refine .inr ?_
        rw [fresh, List.zipIdx_map_fst, List.mem_filter]
        refine ⟨hk, ?_⟩
        cases hn : st.att.any fun b => b.1 == k with
        | false => rfl
        | true =>
          obtain ⟨b, hb, he⟩ := List.any_eq_true.mp hn
          exact absurd (List.mem_map.mpr ⟨b, hb, by simpa using he⟩) hq

/-- What holds for the start tags of an element at all times. -/
def Always (P : Evs V → Prop) (l : List (Rd × ElEv V)) : Prop := ∀ e ∈ l, ∀ ev, e.2.ev? = some ev → P ev

theorem Always.left {P : Evs V → Prop} {a b : List (Rd × ElEv V)} (h : Always P (a ++ b)) : Always P a :=
  fun e he => h e (List.mem_append_left _ he)

/-- **The listeners of the event attributes** (renderer.event.spread): in a whole life of an element whose event
    attributes have distinct names at every time, the calls are balanced (`Attached`), and the attached
    listeners are those of the state. -/
theorem attached_life {r : Rd} {x : Nat} {l : List (Rd × ElEv V)} {st : ElSt V} {b : Bool} (h : Life c r x l st b)
    (hn : Always (fun ev => ev.names.Nodup) l) :
    Attached x (attrOps c l) (st.att.map regOf) ∧ AttOK (c := c) st := by
  have upd : ∀ (ops : List (LOp V)) (st : ElSt V) (ev : Evs V), Attached x ops (st.att.map regOf) →
      (∀ a ∈ st.att, a.2 < st.next) →
      Attached x (ops ++ ((elUpd c x st ev).1).filter LOp.isAttr) ((elUpd c x st ev).2.att.map regOf) := by
    intro ops st ev h hl
    rw [elUpd_attr, syncOps_attr, ← List.append_assoc]
    have h1 := attached_rems (x := x) (fun a => !(wanted c ev).contains a.1) st.att [] ops (by simpa using h)
    simp only [List.nil_append, Bool.not_not] at h1
    exact attached_adds _ _ _ _ (fun a ha => hl a (mem_stay.mp ha).1) h1
  induction h with
  | new ev =>
    refine ⟨?_, attOK_upd (.inr rfl) (hn _ List.mem_cons_self ev rfl)⟩
    rw [attrOps_one]
    exact upd [] ElSt.init ev .nil (by simp [ElSt.init])
  | @upd l st ev h hs ih =>
    obtain ⟨i1, i2⟩ := ih hn.left
    refine ⟨?_, attOK_upd (.inl i2) (hn _ (List.mem_append_right _ List.mem_cons_self) ev rfl)⟩
    rw [attrOps_append, attrOps_one]
    exact upd _ st ev i1 i2.lt
  | @del l st h ih =>
    obtain ⟨i1, i2⟩ := ih hn.left
    refine ⟨?_, i2⟩
    rw [attrOps_append, attrOps_one]
    show Attached x (_ ++ (elDel x st).filter LOp.isAttr) _
    rw [elDel_attr, List.append_nil]; exact i1
  | @off l st b g i h ih =>
    obtain ⟨i1, i2⟩ := ih hn.left
    refine ⟨?_, i2⟩
    rw [attrOps_append, attrOps_one]
    show Attached x (_ ++ (elOff x st g i).filter LOp.isAttr) _
    rw [elOff_attr, List.append_nil]; exact i1

theorem find_unique {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) : ∀ {l : List α} {a : α}, (l.map f).Nodup → a ∈ l →
    l.find? (fun b => f b == f a) = some a
  | b :: l, a, h, ha => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · have : (f b == f a) = false := by
        rw [beq_eq_false_iff_ne]; intro he; exact h.1 (he ▸ List.mem_map_of_mem ha)
      rw [List.find?_cons, this]
      exact find_unique f h.2 ha

/-- **An attached listener calls the current handler of its name** (renderer.event.listener,
    renderer.event.spread). -/
theorem att_handler {st : ElSt V} (h : AttOK (c := c) st) (hn : st.src.names.Nodup) {a : String × Nat} (ha : a ∈ st.att)
    {f : Hd V} (hf : (a.1, f) ∈ st.src.hs) : handlerOf st (.attr a.2) = some f := by
  show (match st.att.find? (fun b => b.2 == a.2) with
    | some a => (st.src.hs.find? (·.1 == a.1)).map (·.2)
    | none => none) = some f
  rw [find_unique (·.2) h.nums ha]
  dsimp only
  rw [find_unique (fun p : String × Hd V => p.1) (a := (a.1, f)) hn hf]
  rfl

theorem mem_wanted {ev : Evs V} {k : String} : k ∈ wanted c ev ↔ ∃ f, (k, f) ∈ ev.hs ∧ (ev.merged = true → live c f = true) := by
  unfold wanted
  simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨k', f⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨f, h1, fun hm => h2.resolve_left (by simp [hm])⟩
  · rintro ⟨f, h1, h2⟩
    refine ⟨(k, f), ⟨h1, ?_⟩, rfl⟩
    cases hm : ev.merged with
    | false => exact .inl rfl
    | true => exact .inr (h2 hm)

/-! ## The listeners of `on` -/

/-- The calls of `on` that an action or attachment makes. -/
def onsOf (us : List (UOp V)) : List (OnRec V) := us.filterMap fun u => match u with
  | .on t h o => some ⟨t, h, o⟩
  | .off _ => none

/-- The call that adds the listener of the `i`-th `on` of the run `g`. -/
def addOn (x g i : Nat) (r : OnRec V) : LOp V := .add x r.type (.given r.opts) (.user g i)
/-- The call that removes it. -/
def remOn (x g i : Nat) (r : OnRec V) : LOp V := .rem x r.type (.given r.opts) (.user g i)

/-- Whether a call adds a listener of `on`. -/
def LOp.isOn : LOp V → Bool
  | .add _ _ _ (.user _ _) => true
  | _ => false

/-- The additions for all calls of `on` of the runs from the number `g` on. -/
def onAdds (x : Nat) : Nat → List (URun V) → List (LOp V)
  | _, [] => []
  | g, u :: us => (u.ons.zipIdx.map fun r => addOn x g r.2 r.1) ++ onAdds x (g + 1) us

theorem onAdds_append (x : Nat) : ∀ (a b : List (URun V)) (g : Nat), onAdds x g (a ++ b) = onAdds x g a ++ onAdds x (g + a.length) b
  | [], b, g => by simp [onAdds]
  | u :: a, b, g => by
    simp only [List.cons_append, onAdds, onAdds_append x a b, List.length_cons, List.append_assoc]
    rw [show g + 1 + a.length = g + (a.length + 1) by omega]

/-- Each removal in `new` of a listener of `on` has the arguments of its addition, which comes before it, in
    `old` or in `new`. -/
def Matched (x : Nat) (old new : List (LOp V)) : Prop :=
  ∀ a b t o g i, new = a ++ LOp.rem x t o (.user g i) :: b → LOp.add x t o (.user g i) ∈ old ++ a

theorem Matched.append {x : Nat} {old n1 n2 : List (LOp V)} (h1 : Matched x old n1) (h2 : Matched x (old ++ n1) n2) :
    Matched x old (n1 ++ n2) := by
  intro a b t o g i he
  rcases List.append_eq_append_iff.mp he with ⟨c', rfl, h⟩ | ⟨c', rfl, h⟩
  · have := h2 c' b t o g i h
    rwa [List.append_assoc] at this
  · cases c' with
    | nil =>
      have := h2 [] b t o g i h.symm
      simpa using this
    | cons d c' =>
      rw [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact h1 a c' t o g i rfl

theorem Matched.of_mem {x : Nat} {old new : List (LOp V)}
    (h : ∀ t o g i, LOp.rem x t o (.user g i) ∈ new → LOp.add x t o (.user g i) ∈ old) : Matched x old new :=
  fun _ _ t o g i he => List.mem_append_left _ (h t o g i (he ▸ List.mem_append_right _ List.mem_cons_self))

theorem Matched.mono {x : Nat} {old old' new : List (LOp V)} (h : Matched x old new) (hs : ∀ a ∈ old, a ∈ old') :
    Matched x old' new := fun a b t o g i he => by
  rcases List.mem_append.mp (h a b t o g i he) with h | h
  · exact List.mem_append_left _ (hs _ h)
  · exact List.mem_append_right _ h

/-- One run of an action or attachment (renderer.event.on): the calls of `on` are recorded in order, each
    makes one `addEventListener` with its arguments, and each removal matches one of them. -/
theorem runOps_on (x g : Nat) : ∀ (us : List (UOp V)) (ons : List (OnRec V)) (old : List (LOp V)),
    (∀ i r, ons[i]? = some r → addOn x g i r ∈ old) →
      (runOps x g us ons).2 = ons ++ onsOf us ∧
      ((runOps x g us ons).1).filter LOp.isOn = ((onsOf us).zipIdx ons.length).map (fun r => addOn x g r.2 r.1) ∧
      Matched x old (runOps x g us ons).1
  | [], ons, old, _ => ⟨by simp [runOps, onsOf], rfl, fun a b _ _ _ _ he => by cases a <;> cases he⟩
  | .on t h o :: us, ons, old, ho => by
    obtain ⟨h1, h2, h3⟩ := runOps_on x g us (ons ++ [⟨t, h, o⟩]) (old ++ [addOn x g ons.length ⟨t, h, o⟩]) (by
      intro i r hr
      rw [List.getElem?_append] at hr
      split at hr
      · exact List.mem_append_left _ (ho i r hr)
      · rename_i hi
        have : i = ons.length := by
          cases hd : i - ons.length with
          | zero => omega
          | succ n => rw [hd] at hr; simp at hr
        subst this
        simp at hr; subst hr
        exact List.mem_append_right _ List.mem_cons_self)
    refine ⟨by simp [runOps, h1, onsOf], ?_, ?_⟩
    · simp only [runOps, List.filter_cons, LOp.isOn, ite_true, h2]
      simp [onsOf, addOn, List.zipIdx_cons]
    · have : (runOps x g (.on t h o :: us) ons).1 = [addOn x g ons.length ⟨t, h, o⟩] ++ (runOps x g us (ons ++ [⟨t, h, o⟩])).1 := rfl
      rw [this]
      exact Matched.append (Matched.of_mem (by intro t o g i hm; simp [addOn] at hm)) h3
  | .off i :: us, ons, old, ho => by
    have hoff : ∀ t o g' i', LOp.rem x t o (.user g' i') ∈ offOp x g ons i → LOp.add x t o (.user g' i') ∈ old := by
      intro t o g' i' hm
      obtain ⟨r, hr, he⟩ := offOp_user hm
      cases he
      exact ho i r hr
    obtain ⟨h1, h2, h3⟩ := runOps_on x g us ons old ho
    refine ⟨by simp [runOps, h1, onsOf], ?_, ?_⟩
    · simp only [runOps, List.filter_append, h2]
      rw [List.filter_eq_nil_iff.mpr]
      · simp [onsOf]
      · intro a ha; obtain ⟨r, _, rfl⟩ := offOp_user ha; exact Bool.false_ne_true
    · exact Matched.append (Matched.of_mem hoff) (h3.mono fun a ha => List.mem_append_left _ ha)

/-- The state of the listeners of `on` after the calls `ops`: each call of `on` that was made (in the runs)
    made one addition, in order, and each removal matches one of them. -/
structure OnOK (x : Nat) (ops : List (LOp V)) (runs : List (URun V)) : Prop where
  adds : ops.filter LOp.isOn = onAdds x 0 runs
  rems : Matched x [] ops
  user : ∀ u ∈ runs, u.ons = onsOf (c.user u.fn).1 ∧ u.tear = (c.user u.fn).2

theorem OnOK.mem {x : Nat} {ops : List (LOp V)} {runs : List (URun V)} (h : OnOK (c := c) x ops runs) {g i : Nat} {u : URun V}
    {r : OnRec V} (hu : runs[g]? = some u) (hr : u.ons[i]? = some r) : addOn x g i r ∈ ops := by
  have h1 : ∀ (runs : List (URun V)) (n g : Nat), runs[g]? = some u → addOn x (n + g) i r ∈ onAdds x n runs := by
    intro runs
    induction runs with
    | nil => intro n g h; simp at h
    | cons w runs ih =>
      intro n g h
      cases g with
      | zero =>
        simp at h; subst h
        refine List.mem_append_left _ (List.mem_map.mpr ⟨(r, i), ?_, rfl⟩)
        rw [List.mem_zipIdx_iff_getElem?]; exact hr
      | succ g =>
        have := ih (n + 1) g (by simpa using h)
        rw [show n + 1 + g = n + (g + 1) by omega] at this
        exact List.mem_append_right _ this
  have := h1 runs 0 g hu
  rw [← h.adds, Nat.zero_add] at this
  exact (List.mem_filter.mp this).1

/-- More removals of listeners of `on`. -/
theorem OnOK.more {x : Nat} {ops new : List (LOp V)} {runs : List (URun V)} (h : OnOK (c := c) x ops runs)
    (hn : ∀ a ∈ new, a.isAttr = true ∨
      ∃ (g i : Nat) (u : URun V) (r : OnRec V), runs[g]? = some u ∧ u.ons[i]? = some r ∧ a = remOn x g i r) :
    OnOK (c := c) x (ops ++ new) runs := by
  refine ⟨?_, ?_, h.user⟩
  · rw [List.filter_append, h.adds, List.filter_eq_nil_iff.mpr, List.append_nil]
    intro a ha
    rcases hn a ha with h | ⟨g, i, u, r, _, _, rfl⟩
    · cases a with
      | add x t o l => cases l with
        | attr => exact Bool.false_ne_true
        | user => cases h
      | rem => exact Bool.false_ne_true
    · exact Bool.false_ne_true
  · refine Matched.append h.rems (Matched.of_mem fun t o g i hm => ?_)
    rcases hn _ hm with h' | ⟨g', i', u, r, hu, hr, he⟩
    · cases h'
    · cases he
      exact List.mem_append_right _ (h.mem hu hr)

theorem startRun_on {x : Nat} {ops : List (LOp V)} {runs : List (URun V)} (h : OnOK (c := c) x ops runs) (fn : V) :
    OnOK (c := c) x (ops ++ (startRun c x runs.length fn).1) (runs ++ [(startRun c x runs.length fn).2]) := by
  obtain ⟨h1, h2, h3⟩ := runOps_on x runs.length (c.user fn).1 [] ops (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.filter_append, h.adds, onAdds_append, Nat.zero_add]
    show _ ++ ((runOps x runs.length (c.user fn).1 []).1).filter LOp.isOn = _
    rw [h2]
    simp only [startRun, onAdds, h1, List.nil_append, List.append_nil, List.length_nil]
  · exact Matched.append h.rems (h3.mono fun a ha => List.mem_append_right _ ha)
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact h.user u hu
    · simp at hu; subst hu
      exact ⟨by simp [startRun, h1], rfl⟩

theorem stepActs_on (x : Nat) : ∀ (as : List (Option Nat × Act V)) (runs : List (URun V)) (ops : List (LOp V)),
    OnOK (c := c) x ops runs → OnOK (c := c) x (ops ++ (stepActs c x runs as).1) (stepActs c x runs as).2.1
  | [], runs, ops, h => by simpa [stepActs] using h
  | (g, a) :: rest, runs, ops, h => by
    unfold stepActs
    split
    · exact stepActs_on x rest runs ops h
    · have h2 := stepActs_on x rest _ _ (startRun_on h a.fn)
      simpa only [List.append_assoc] using h2

theorem elUpd_on {x : Nat} {ops : List (LOp V)} {st : ElSt V} (h : OnOK (c := c) x ops st.runs) (ev : Evs V) :
    OnOK (c := c) x (ops ++ (elUpd c x st ev).1) (elUpd c x st ev).2.runs := by
  have h1 : OnOK (c := c) x (ops ++ syncOps x (wanted c ev) st.att st.next) st.runs := h.more fun a ha => by
    rw [syncOps_attr] at ha
    rcases List.mem_append.mp ha with h | h <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp h <;> exact .inl rfl
  have h3 := h1.more (new := tearActs c x st.runs ((List.range ev.acts.length).map (fun i => st.cur[i]?) |>.zip ev.acts))
    fun a ha => by
      obtain ⟨g, i, u, r, h4, h5, rfl⟩ := tearActs_user ha
      exact .inr ⟨g, i, u, r, h4, h5, rfl⟩
  have h2 := stepActs_on x ((List.range ev.acts.length).map (fun i => st.cur[i]?) |>.zip ev.acts) _ _ h3
  simpa only [elUpd, List.append_assoc] using h2

/-- **The listeners of `on` in a life** (renderer.event.on). -/
theorem user_life {r : Rd} {x : Nat} {l : List (Rd × ElEv V)} {st : ElSt V} {b : Bool} (h : Life c r x l st b) :
    OnOK (c := c) x (opsOf c l) st.runs := by
  induction h with
  | new ev =>
    have h0 : OnOK (c := c) x ([] : List (LOp V)) (ElSt.init : ElSt V).runs :=
      ⟨rfl, (fun a b _ _ _ _ he => by cases a <;> cases he), (by simp [ElSt.init])⟩
    simpa [opsOf, ElEv.ops] using elUpd_on h0 ev
  | @upd l st ev h hs ih =>
    rw [opsOf_append]
    simpa [opsOf, ElEv.ops] using elUpd_on ih ev
  | @del l st h ih =>
    rw [opsOf_append]
    refine ih.more fun a ha => .inr ?_
    have ha : a ∈ elDel x st := by simpa [opsOf, ElEv.ops] using ha
    obtain ⟨g, i, u, r, h1, h2, rfl⟩ := elDel_user ha
    exact ⟨g, i, u, r, h1, h2, rfl⟩
  | @off l st b g i h ih =>
    rw [opsOf_append]
    refine ih.more fun a ha => .inr ?_
    have ha : a ∈ elOff x st g i := by simpa [opsOf, ElEv.ops] using ha
    obtain ⟨u, r, h1, h2, rfl⟩ := elOff_user ha
    exact ⟨g, i, u, r, h1, h2, rfl⟩

end SvelteElements.Pkg22CustomRenderers05
