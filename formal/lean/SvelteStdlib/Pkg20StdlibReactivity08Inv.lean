/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: the invariant `HI` of every execution of `runP`.

  * `RegOK`: the callbacks that `fromStore` has subscribed to the stores are exactly one for each record of createSubscriber with
    [[Count]] > 0, at the store of the object, and [[Stop]] removes exactly this one. `get` leaves none.
  * [[Count]] of a record is positive exactly if the trace has a call of its start function that ended normally and that no end
    of the subscription follows (`active`).
  * Every render effect of createSubscriber belongs to a reaction that called *subscribe* in its last run.
-/
import SvelteStdlib.Pkg20StdlibReactivity08
import SvelteStdlib.Pkg20StdlibReactivity08Open

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace From

open Pkg20StdlibReactivity06
open Pkg20StdlibReactivity07 (Host HostOp Target Callback Reg owned filter_ids shape Alive record_eqs)

/-! ### The registrations -/

structure RegOK (W : World) (h : Host Val) (count : Nat → Nat) (stop : Nat → Option Val) : Prop where
  regs : ∀ s, (owned h s).map (fun r => (r.target, r.cb)) = if 0 < count s then [(.list (W.source s), .update s)] else []
  stop : ∀ s, stop s = if 0 < count s then some (.off ((owned h s).map (·.id))) else none
  nodup : (h.regs.map (·.id)).Nodup
  fresh : ∀ r ∈ h.regs, r.id < h.next

variable {W : World}

theorem RegOK.congr {h h' : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : RegOK W h n st) (h1 : h'.regs = h.regs)
    (h2 : h'.next = h.next) : RegOK W h' n st := by
  have e : ∀ s, owned h' s = owned h s := fun s => by simp only [owned, h1]
  exact ⟨fun s => by rw [e]; exact H.regs s, fun s => by rw [e]; exact H.stop s, by rw [h1]; exact H.nodup,
    fun r hr => by rw [h2]; exact H.fresh r (h1 ▸ hr)⟩

/-- The start function of an idle record registers its callback. -/
theorem RegOK.start {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : RegOK W h n st) {s : Nat} (hs : n s = 0) :
    RegOK W ((HostOp.listen (.list (W.source s)) (.update s)).apply h) (put n s 1) (put st s (some (.off [h.next]))) := by
  have h0 := H.regs s
  simp only [hs, Nat.lt_irrefl, ite_false, List.map_eq_nil_iff] at h0
  generalize hh : (HostOp.listen (.list (W.source s)) (.update s)).apply h = h'
  have er : h'.regs = h.regs ++ [⟨h.next, .list (W.source s), .update s⟩] := by rw [← hh]; rfl
  have en : h'.next = h.next + 1 := by rw [← hh]; rfl
  have hself : owned h' s = [⟨h.next, .list (W.source s), .update s⟩] := by
    unfold owned at h0 ⊢; rw [er, List.filter_append, h0]; simp [Callback.owner]
  have hother : ∀ s', s' ≠ s → owned h' s' = owned h s' := by
    intro s' hs'
    unfold owned; rw [er, List.filter_append]; simp [Callback.owner, Ne.symm hs']
  refine ⟨fun s' => ?_, fun s' => ?_, ?_, fun r hr => ?_⟩
  · by_cases hs' : s' = s
    · subst hs'; rw [hself]; simp [put]
    · rw [hother s' hs']; simp only [put, hs', ite_false]; exact H.regs s'
  · by_cases hs' : s' = s
    · subst hs'; rw [hself]; simp [put]
    · rw [hother s' hs']; simp only [put, hs', ite_false]; exact H.stop s'
  · rw [er, List.map_append, List.nodup_append]
    refine ⟨H.nodup, by simp, fun a ha b hb hab => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have := H.fresh r hr
    simp at hb; omega
  · rw [en]; rw [er] at hr
    rcases List.mem_append.mp hr with hr | hr
    · have := H.fresh r hr; omega
    · simp at hr; subst hr; simp

/-- [[Stop]] of a record that ends its subscription removes the registration of the record and no other one. -/
theorem RegOK.release {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : RegOK W h n st) (s : Nat) :
    RegOK W ((HostOp.remove ((owned h s).map (·.id))).apply h) (put n s 0) (put st s none) := by
  have er : ((HostOp.remove ((owned h s).map (·.id))).apply h).regs = h.regs.filter (fun r => !decide (r.cb.owner = some s)) := by
    simp only [HostOp.apply, owned]; exact filter_ids H.nodup _
  generalize hh : (HostOp.remove ((owned h s).map (·.id))).apply h = h' at er
  have en : h'.next = h.next := by rw [← hh]; rfl
  have hself : owned h' s = [] := by
    unfold owned; rw [er, List.filter_filter, List.filter_eq_nil_iff]; intro r _; simp
  have hother : ∀ s', s' ≠ s → owned h' s' = owned h s' := by
    intro s' hs'
    unfold owned; rw [er, List.filter_filter]
    refine List.filter_congr fun r _ => ?_
    by_cases h : r.cb.owner = some s'
    · simp [h, hs']
    · simp [h]
  refine ⟨fun s' => ?_, fun s' => ?_, ?_, fun r hr => en ▸ H.fresh r (List.mem_filter.mp (er ▸ hr)).1⟩
  · by_cases hs' : s' = s
    · subst hs'; rw [hself]; simp [put]
    · rw [hother s' hs']; simp only [put, hs', ite_false]; exact H.regs s'
  · by_cases hs' : s' = s
    · subst hs'; simp [put]
    · rw [hother s' hs']; simp only [put, hs', ite_false]; exact H.stop s'
  · rw [er]; exact H.nodup.sublist ((List.filter_sublist).map _)

theorem RegOK.count {h : Host Val} {n n' : Nat → Nat} {st : Nat → Option Val} (H : RegOK W h n st) (e : ∀ s, 0 < n' s ↔ 0 < n s) : RegOK W h n' st :=
  { H with regs := fun s => by simp only [e]; exact H.regs s, stop := fun s => by simp only [e]; exact H.stop s }

/-- The registration of `get` is removed again. -/
theorem listen_remove {h : Host Val} (hf : ∀ r ∈ h.regs, r.id < h.next) (tg : Target) (cb : Callback) :
    ((HostOp.remove [((HostOp.listen tg cb).apply h).next - 1]).apply ((HostOp.listen tg cb).apply h)).regs = h.regs := by
  simp only [HostOp.apply, Nat.add_sub_cancel, List.filter_append]
  rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · simp
  · intro r hr; have := hf r hr
    simp; omega

theorem RegOK.getter {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : RegOK W h n st) (tg : Target) :
    RegOK W ((HostOp.remove [((HostOp.listen tg .resolution).apply h).next - 1]).apply ((HostOp.listen tg .resolution).apply h)) n st := by
  have er := listen_remove H.fresh tg .resolution
  generalize hh : (HostOp.remove [((HostOp.listen tg .resolution).apply h).next - 1]).apply ((HostOp.listen tg .resolution).apply h) = h' at er
  have en : h'.next = h.next + 1 := by rw [← hh]; rfl
  have e : ∀ s, owned h' s = owned h s := fun s => by simp only [owned, er]
  exact ⟨fun s => by rw [e]; exact H.regs s, fun s => by rw [e]; exact H.stop s, by rw [er]; exact H.nodup,
    fun r hr => by rw [en]; exact Nat.lt_succ_of_lt (H.fresh r (er ▸ hr))⟩

/-! ### The trace -/

/-- The last call of the start function of `s` that ended normally has not been followed by the end of the subscription. -/
def nextActive (s : Nat) (p : Bool) : Ev → Bool
  | .started s' _ _ (.ok _) => if s' = s then true else p
  | .released s' _ => if s' = s then false else p
  | _ => p

def active (s : Nat) (tr : List Ev) : Bool := tr.foldl (nextActive s) false

theorem active_append (s : Nat) (t t' : List Ev) : active s (t ++ t') = t'.foldl (nextActive s) (active s t) := by simp [active]

/-- An event of the code of a store, or another one that says nothing about runs and subscriptions. -/
def calm : Ev → Prop
  | .began _ | .started .. | .released .. | .subscribed .. => False
  | _ => True

theorem calm_active {s : Nat} : ∀ (t : List Ev) (p : Bool), (∀ ev ∈ t, calm ev) → t.foldl (nextActive s) p = p
  | [], _, _ => rfl
  | ev :: t, p, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.foldl_cons, calm_active t _ h.2]
    cases ev <;> first | rfl | exact h.1.elim

/-- `x` called *subscribe* of `s` in its last run. -/
def Called (E : Env) (x : Rx) (s : Nat) (tr : List Ev) : Prop := phase E x s tr ≠ .out

variable {E : Env}

theorem Called.append {x : Rx} {s : Nat} {t t' : List Ev} (h : Called E x s t) (hn : .began x ∉ t') : Called E x s (t ++ t') := by
  unfold Called phase at *
  rw [List.foldl_append]
  exact (fold_keeps (E := E) t' _ hn).1 h

/-! ### Deliveries -/

/-- *update* of the record `s` was called and did not throw, before any reaction ran. -/
def Reaches (s : Nat) (t : List Ev) : Prop := ∃ y p q z, t = y ++ .updated p s (.ok .undef) q :: z ∧ ∀ x, .began x ∉ y

theorem Reaches.append {s : Nat} {t : List Ev} (h : Reaches s t) (t' : List Ev) : Reaches s (t ++ t') := by
  obtain ⟨y, p, q, z, e, h⟩ := h
  exact ⟨y, p, q, z ++ t', by rw [e]; simp, h⟩

theorem Reaches.before {s : Nat} {t : List Ev} (h : Reaches s t) {t' : List Ev} (hb : ∀ x, .began x ∉ t') : Reaches s (t' ++ t) := by
  obtain ⟨y, p, q, z, e, h⟩ := h
  exact ⟨t' ++ y, p, q, z, by rw [e]; simp, fun x hx => (List.mem_append.mp hx).elim (hb x) (h x)⟩

theorem append_split {t t' t1 t2 : List Ev} {ev : Ev} (h : t ++ t' = t1 ++ ev :: t2) (hn : ev ∉ t') : ∃ u, t = t1 ++ ev :: u ∧ t2 = u ++ t' := by
  rcases List.append_eq_append_iff.mp h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
  · exact absurd (by rw [hu2]; simp) hn
  · cases u with
    | nil => simp only [List.nil_append] at hu2; exact absurd (by rw [← hu2]; simp) hn
    | cons a u => cases hu2; exact ⟨u, hu1, rfl⟩

theorem append_split' {t t' t1 t2 : List Ev} {ev : Ev} (h : t ++ t' = t1 ++ ev :: t2) :
    (∃ u, t = t1 ++ ev :: u ∧ t2 = u ++ t') ∨ ∃ u, t1 = t ++ u ∧ t' = u ++ ev :: t2 := by
  rcases List.append_eq_append_iff.mp h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
  · exact .inr ⟨u, hu1, hu2⟩
  · cases u with
    | nil => simp only [List.nil_append, List.append_nil] at hu1 hu2; exact .inr ⟨[], by simp [hu1], hu2.symm⟩
    | cons a u => cases hu2; exact .inl ⟨u, hu1, rfl⟩

/-- Every delivery in a trace calls *update* of the objects that were subscribed when it began, unless it was made where a source must not be written (`blocked`,
    sec-checkmutation: directly in the evaluation of a derived in runes mode; there the first *update* throws). -/
def Delivers (W : World) (tr : List Ev) : Prop :=
  ∀ t1 pre s t2, tr = t1 ++ .hosted pre (.fire (.list (W.source s))) :: t2 → active s t1 = true → pre.blocked = false → Reaches s t2

/-- When *subscribe* has come to its end in a reaction, the subscription is active. -/
def Subscribes (v : Variant) (tr : List Ev) : Prop :=
  ∀ t1 pre s i a post t2, tr = t1 ++ .subscribed pre s i (.ok a) post :: t2 → v = .client → pre.active ≠ none → active s t1 = true

theorem Delivers.append {W : World} {t t' : List Ev} (h : Delivers W t) (hn : ∀ ev ∈ t', ∀ pre g, ev ≠ .hosted pre (.fire g)) : Delivers W (t ++ t') := by
  intro t1 pre s t2 e ha hb
  obtain ⟨u, h1, h2⟩ := append_split e (fun hm => hn _ hm _ _ rfl)
  rw [h2]; exact (h t1 pre s u h1 ha hb).append t'

theorem Subscribes.append {v : Variant} {t t' : List Ev} (h : Subscribes v t) (hn : ∀ ev ∈ t', ∀ pre s i r post, ev ≠ .subscribed pre s i r post) : Subscribes v (t ++ t') := by
  intro t1 pre s i a post t2 e
  obtain ⟨u, h1, _⟩ := append_split e (fun hm => hn _ hm _ _ _ _ _ rfl)
  exact h t1 pre s i a post u h1

/-- What a trace says about the subscriptions of `fromStore`. `idle`: the last subscriber leaves while no reaction runs. -/
structure TraceOK (W : World) (v : Variant) (tr : List Ev) : Prop where
  delivers : Delivers W tr
  subs : Subscribes v tr
  idle : ∀ t1 s f t2, tr = t1 ++ .released s f :: t2 → ∀ x, opened x t1 = false

theorem TraceOK.append {W : World} {v : Variant} {t t' : List Ev} (h : TraceOK W v t) (hn : ∀ ev ∈ t', (∀ pre g, ev ≠ .hosted pre (.fire g)) ∧
    (∀ pre s i r post, ev ≠ .subscribed pre s i r post) ∧ ∀ s f, ev ≠ .released s f) : TraceOK W v (t ++ t') :=
  ⟨h.delivers.append fun ev he => (hn ev he).1, h.subs.append fun ev he => (hn ev he).2.1, fun t1 s f t2 e => by
    obtain ⟨u, h1, _⟩ := append_split e (fun hm => (hn _ hm).2.2 _ _ rfl)
    exact h.idle t1 s f u h1⟩

/-! ### The invariant -/

/-- `ex` is a render effect that has just been made, while *subscribe* has not come to its end. -/
structure HI (P : Prog) (ex : Option (Rx × Nat)) (w : St) : Prop where
  regs : RegOK P.toWorld w.c.host w.c.count w.c.stop
  act : ∀ s, active s w.tr = true ↔ 0 < w.c.count s
  live : ∀ p ∈ w.c.live, (Called P.env p.1 p.2 w.tr ∨ ex = some p) ∧ Alive w.c p.1
  susp : ∀ p ∈ w.c.susp, Called P.env (.der p.1) p.2 w.tr
  runs : ∀ f ∈ w.c.frames, Alive w.c f.rx
  bodies : ∀ y ∈ w.c.effs, ∃ u : UCode, y.body = u.code P.toWorld
  probe : w.c.count 0 = 0
  trace : TraceOK P.toWorld P.variant w.tr

variable {P : Prog}

theorem alive_congr {c c' : Core} (h : shape c' = shape c) {x : Rx} : Alive c' x ↔ Alive c x := by
  cases x with
  | eff e => unfold Alive; rw [h]
  | der d => exact Iff.rfl

theorem bodies_congr {c c' : Core} (h : shape c' = shape c) {p : Code → Prop} (hb : ∀ y ∈ c.effs, p y.body) : ∀ y ∈ c'.effs, p y.body := by
  intro y hy
  have : (y.body, y.alive) ∈ shape c := by rw [← h]; exact List.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨z, hz, e⟩ := List.mem_map.mp this
  have := hb z hz
  rwa [show z.body = y.body from congrArg Prod.fst e] at this

/-- Calm events after the state `a`. While they happen, the registrations of `fromStore` are those of `a`, and a delivery reaches them. -/
structure Seg (a : St) (t : List Ev) : Prop where
  calm : ∀ ev ∈ t, calm ev
  fires : ∀ t1 pre g t2, t = t1 ++ .hosted pre (.fire g) :: t2 → (∀ W n st, RegOK W a.c.host n st → RegOK W pre.host n st) ∧
    (pre.blocked = false → ∀ r ∈ pre.host.regs, r.target = g → ∀ s, r.cb = .update s → Reaches s t2)

theorem seg_nil (a : St) : Seg a [] := ⟨by simp, fun t1 _ _ _ h => by simp at h⟩

theorem seg_none {a : St} {t : List Ev} (h : ∀ ev ∈ t, From.calm ev) (hn : ∀ ev ∈ t, ∀ pre g, ev ≠ .hosted pre (.fire g)) : Seg a t :=
  ⟨h, fun t1 pre g t2 e => absurd rfl (hn (.hosted pre (.fire g)) (by rw [e]; simp) pre g)⟩

theorem seg_one {a : St} {ev : Ev} (h : From.calm ev) (hn : ∀ pre g, ev ≠ .hosted pre (.fire g)) : Seg a [ev] :=
  seg_none (by simpa using h) (by simpa using hn)

theorem Seg.append {a b : St} {t t' : List Ev} (h : Seg a t) (hr : ∀ W n st, RegOK W a.c.host n st → RegOK W b.c.host n st) (h' : Seg b t') : Seg a (t ++ t') := by
  refine ⟨fun ev he => (List.mem_append.mp he).elim (h.calm ev) (h'.calm ev), fun t1 pre g t2 e => ?_⟩
  rcases List.append_eq_append_iff.mp e with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
  · obtain ⟨h1, h2⟩ := h'.fires u pre g t2 hu2
    exact ⟨fun W n st H => h1 W n st (hr W n st H), h2⟩
  · cases u with
    | nil =>
      simp only [List.nil_append, List.append_nil] at hu1 hu2
      obtain ⟨h1, h2⟩ := h'.fires [] pre g t2 hu2.symm
      exact ⟨fun W n st H => h1 W n st (hr W n st H), h2⟩
    | cons ev u =>
      cases hu2
      obtain ⟨h1, h2⟩ := h.fires t1 pre g u hu1
      exact ⟨h1, fun hb r hr ht s hs => (h2 hb r hr ht s hs).append t'⟩

/-- A change that makes no new render effect and no new run, with calm events. -/
structure Calm (a b : St) : Prop where
  regs : ∀ W n st, RegOK W a.c.host n st → RegOK W b.c.host n st
  count : b.c.count = a.c.count
  stop : b.c.stop = a.c.stop
  live : ∀ p ∈ b.c.live, p ∈ a.c.live
  susp : ∀ p ∈ b.c.susp, p ∈ a.c.susp ∨ (.der p.1, p.2) ∈ a.c.live
  frames : ∀ f ∈ b.c.frames, ∃ g ∈ a.c.frames, f.rx = g.rx
  shape : shape b.c = shape a.c
  tr : ∃ t, b.tr = a.tr ++ t ∧ Seg a t

theorem Calm.refl (a : St) : Calm a a :=
  ⟨fun _ _ _ h => h, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [], by simp, seg_nil _⟩

theorem Calm.trans {a b c : St} (h1 : Calm a b) (h2 : Calm b c) : Calm a c := by
  obtain ⟨t, e, h⟩ := h1.tr
  obtain ⟨t', e', h'⟩ := h2.tr
  refine ⟨fun W n st h => h2.regs W n st (h1.regs W n st h), h2.count.trans h1.count, h2.stop.trans h1.stop, fun p h => h1.live p (h2.live p h), fun p h => ?_, fun f h => ?_, h2.shape.trans h1.shape,
    t ++ t', by rw [e', e, List.append_assoc], h.append h1.regs h'⟩
  · rcases h2.susp p h with h | h
    · exact h1.susp p h
    · exact .inr (h1.live _ h)
  · obtain ⟨g, hg, e⟩ := h2.frames f h
    obtain ⟨k, hk, e'⟩ := h1.frames g hg
    exact ⟨k, hk, e.trans e'⟩

theorem no_began {t : List Ev} (h : ∀ ev ∈ t, calm ev) (x : Rx) : .began x ∉ t := fun hm => h _ hm

theorem HI.calm {a b : St} (h : HI P none a) (q : Calm a b) : HI P none b := by
  obtain ⟨t, e, hseg⟩ := q.tr
  have ht := hseg.calm
  refine ⟨by rw [q.count, q.stop]; exact q.regs _ _ _ h.regs, fun s => ?_, fun p hp => ?_, fun p hp => ?_, fun f hf => ?_, bodies_congr (p := fun b => ∃ u : UCode, b = u.code P.toWorld) q.shape h.bodies, by rw [q.count]; exact h.probe, ?_, ?_, ?_⟩
  · rw [e, active_append, calm_active t _ ht, q.count]; exact h.act s
  · obtain ⟨h1, h2⟩ := h.live p (q.live p hp)
    exact ⟨h1.imp (fun h1 => by rw [e]; exact h1.append (no_began ht _)) id, (alive_congr q.shape).mpr h2⟩
  · rw [e]
    refine Called.append ?_ (no_began ht _)
    rcases q.susp p hp with hp | hp
    · exact h.susp p hp
    · rcases (h.live _ hp).1 with h1 | h1
      · exact h1
      · cases h1
  · obtain ⟨g, hg, e⟩ := q.frames f hf
    rw [e]; exact (alive_congr q.shape).mpr (h.runs g hg)
  · intro t1 pre s t2 e1 ha hb
    rw [e] at e1
    rcases append_split' e1 with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
    · rw [h2]; exact (h.trace.delivers t1 pre s u h1 ha hb).append t
    · obtain ⟨h3, h4⟩ := hseg.fires u pre _ t2 h2
      rw [h1, active_append, calm_active u _ (fun ev he => ht ev (by rw [h2]; exact List.mem_append_left _ he))] at ha
      have hr := (h3 _ _ _ h.regs).regs s
      simp only [(h.act s).mp ha, ite_true] at hr
      have hm : (Target.list (P.source s), Callback.update s) ∈ (owned pre.host s).map (fun r => (r.target, r.cb)) := by rw [hr]; exact List.mem_singleton.mpr rfl
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
      obtain ⟨he1, he2⟩ := Prod.mk.inj he
      exact h4 hb r (List.mem_filter.mp hr).1 he1 s he2
  · rw [e]
    exact h.trace.subs.append (fun ev he pre s i r post h => by subst h; exact ht _ he)
  · intro t1 s f t2 e1
    rw [e] at e1
    obtain ⟨u, h1, _⟩ := append_split e1 (fun hm => ht _ hm)
    exact h.trace.idle t1 s f u h1

/-! ### The code of stores -/

/-- A calm change that leaves deriveds, effects and render effects as they are. -/
structure Aside (a b : St) : Prop where
  calm : Calm a b
  ders : b.c.ders = a.c.ders
  effs : b.c.effs = a.c.effs
  live : b.c.live = a.c.live

theorem Aside.refl (a : St) : Aside a a := ⟨.refl a, rfl, rfl, rfl⟩
theorem Aside.trans {a b c : St} (h1 : Aside a b) (h2 : Aside b c) : Aside a c :=
  ⟨h1.calm.trans h2.calm, h2.ders.trans h1.ders, h2.effs.trans h1.effs, h2.live.trans h1.live⟩


theorem calm_event {a : St} (op : HostOp Val) (hop : ∀ g, op ≠ .fire g) (h : (op.apply a.c.host).regs = a.c.host.regs) (h' : (op.apply a.c.host).next = a.c.host.next) :
    Aside a (a.browser op) :=
  ⟨⟨fun _ _ _ H => H.congr h h', rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [_], rfl, seg_one trivial (fun _ g h => by cases h; exact hop g rfl)⟩, rfl, rfl, rfl⟩

theorem calm_record (a : St) (x : Sig) : Aside a (a.on (·.record x)) := by
  obtain ⟨e1, e2, _, e4, e5, e6⟩ := record_eqs a.c x
  refine ⟨⟨fun _ _ _ H => by show RegOK _ (a.c.record x).host _ _; rw [e1]; exact H, record_count a.c x, e2, fun p h => e4 ▸ h, fun p h => .inl (e5 ▸ h),
    fun f h => ?_, e6, [], by simp [St.on], seg_nil _⟩, by simp only [St.on, Core.record]; split <;> rfl, by simp only [St.on, Core.record]; split <;> rfl, e4⟩
  revert h
  simp only [St.on, Core.record]
  split
  · exact fun h => ⟨f, h, rfl⟩
  · cases hf : a.c.frames with
    | nil => simp [onTop]
    | cons g gs =>
      simp only [onTop, List.mem_cons]
      rintro (rfl | h)
      · exact ⟨g, .inl rfl, by unfold Frame.read; split <;> rfl⟩
      · exact ⟨f, .inr h, rfl⟩

theorem calm_write (x : Nat) (v : Val) (a : St) : Aside a (write x v a).2 := by
  unfold write
  split
  · exact .refl a
  · split
    · exact .refl a
    · exact ⟨⟨fun _ _ _ H => H, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [_], rfl, seg_one (by simp [calm]) (by simp)⟩, rfl, rfl, rfl⟩

theorem calm_update (s : Nat) (a : St) : Aside a (update s a).2 := by
  unfold update
  split <;> exact ⟨⟨fun _ _ _ H => H, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [_], rfl, seg_one (by simp [calm]) (by simp)⟩, rfl, rfl, rfl⟩

theorem calm_untracking (a : St) (b : Bool) : Aside a (a.on ({ · with untracking := b })) :=
  ⟨⟨fun _ _ _ H => H, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [], by simp [St.on], seg_nil _⟩, rfl, rfl, rfl⟩

theorem calm_exts (a : St) (x : Nat) (v : Val) : Aside a (a.on fun c => { c with exts := put c.exts x v }) :=
  ⟨⟨fun _ _ _ H => H, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [], by simp [St.on], seg_nil _⟩, rfl, rfl, rfl⟩

/-- The calls of the callbacks `rs`: each *update* is called and does not throw, unless the calls are made where a source must not be written. -/
theorem deliverTo_exec {E : Env} (L : Lvl) (v : Val) : ∀ (rs : List Reg) (w : St), ∃ w1 r, (∀ k, exec E L (deliverTo v rs k) w = exec E L (k r) w1) ∧ Aside w w1 ∧
    w1.c.host.regs = w.c.host.regs ∧ w1.c.host.next = w.c.host.next ∧
    ∃ t, w1.tr = w.tr ++ t ∧ (∀ ev ∈ t, calm ev) ∧ (∀ ev ∈ t, ∀ pre g, ev ≠ .hosted pre (.fire g) ∧ (∀ cb, ev ≠ .hosted pre (.listen g cb)) ∧ (∀ ids, ev ≠ .hosted pre (.remove ids)) ∧ ∀ v, ev ≠ .hosted pre (.watch v)) ∧
      (w.c.blocked = false → ∀ r ∈ rs, ∀ s, r.cb = .update s → Reaches s t)
  | [], w => ⟨w, .ok .undef, fun _ => rfl, .refl w, rfl, rfl, [], by simp, by simp, by simp, by simp⟩
  | r :: rs, w => by
    unfold deliverTo
    have other : (∀ s, r.cb ≠ .update s) → ∃ w1 r', (∀ k, exec E L (deliverTo v rs k) w = exec E L (k r') w1) ∧ Aside w w1 ∧
        w1.c.host.regs = w.c.host.regs ∧ w1.c.host.next = w.c.host.next ∧
        ∃ t, w1.tr = w.tr ++ t ∧ (∀ ev ∈ t, calm ev) ∧ (∀ ev ∈ t, ∀ pre g, ev ≠ .hosted pre (.fire g) ∧ (∀ cb, ev ≠ .hosted pre (.listen g cb)) ∧ (∀ ids, ev ≠ .hosted pre (.remove ids)) ∧ ∀ v, ev ≠ .hosted pre (.watch v)) ∧
          (w.c.blocked = false → ∀ r' ∈ r :: rs, ∀ s, r'.cb = .update s → Reaches s t) := by
      intro hn
      obtain ⟨w1, r1, h1, h2, h3, h3', t, h4, h5, h6, h7⟩ := deliverTo_exec (E := E) L v rs w
      refine ⟨w1, r1, h1, h2, h3, h3', t, h4, h5, h6, fun hb r' hr s hs => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact absurd hs (hn s)
      · exact h7 hb r' hr s hs
    cases hc : r.cb with
    | update s =>
      have h1 : Aside w (update s (w.browser (.setLast s v))).2 := (calm_event (.setLast s v) (by simp) rfl rfl).trans (calm_update s _)
      have hreg : (update s (w.browser (.setLast s v))).2.c.host.regs = w.c.host.regs ∧ (update s (w.browser (.setLast s v))).2.c.host.next = w.c.host.next := by
        unfold update; split <;> exact ⟨rfl, rfl⟩
      have ht : ∃ p, ∃ r' q, (update s (w.browser (.setLast s v))).2.tr = w.tr ++ [.hosted w.c (.setLast s v), .updated p s r' q] ∧
          (update s (w.browser (.setLast s v))).1 = r' ∧ ((r' = .ok .undef ∧ (update s (w.browser (.setLast s v))).2.c.blocked = w.c.blocked) ∨ (∃ e, r' = .error e) ∧ w.c.blocked = true) := by
        unfold update
        split
        · exact ⟨_, _, _, by simp only [St.browser, St.on, St.emit, List.append_assoc, List.cons_append, List.nil_append]; rfl, rfl, .inr ⟨⟨_, rfl⟩, by assumption⟩⟩
        · exact ⟨_, _, _, by simp only [St.browser, St.on, St.emit, List.append_assoc, List.cons_append, List.nil_append]; rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      obtain ⟨p, r', q, e1, e2, e3⟩ := ht
      rcases e3 with ⟨rfl, e4⟩ | ⟨⟨e, rfl⟩, e4⟩
      · obtain ⟨w1, r1, h2, h3, h3', h3'', t, h4, h5, h6, h7⟩ := deliverTo_exec (E := E) L v rs (update s (w.browser (.setLast s v))).2
        refine ⟨w1, r1, fun k => by simp only [exec, callVal, e2]; exact h2 k, h1.trans h3, h3'.trans hreg.1, h3''.trans hreg.2, _, by rw [h4, e1, List.append_assoc], ?_, ?_, ?_⟩
        · intro ev he
          rcases List.mem_append.mp he with he | he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
          · exact h5 ev he
        · intro ev he
          rcases List.mem_append.mp he with he | he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> simp
          · exact h6 ev he
        · intro hb r2 hr s2 hs
          rcases List.mem_cons.mp hr with rfl | hr
          · rw [hc] at hs; cases hs
            exact ⟨[.hosted w.c (.setLast s v)], p, q, t, rfl, by simp⟩
          · exact (h7 (e4.trans hb) r2 hr s2 hs).before (by simp)
      · refine ⟨_, .error e, fun k => by simp only [exec, callVal, e2], h1, hreg.1, hreg.2, _, e1, ?_, ?_, fun hb => absurd hb (by rw [e4]; decide)⟩
        · intro ev he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
        · intro ev he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> simp
    | check s => exact other (by rw [hc]; simp)
    | resolution => exact other (by rw [hc]; simp)

/-- A delivery. -/
theorem deliver_exec {E : Env} (L : Lvl) (v : Val) (t : Nat) (w : St) : ∃ w1 r,
    (∀ k, exec E L (.host (.fire (.list t)) fun h => deliverTo v (h.regs.filter (·.target = .list t)) k) w = exec E L (k r) w1) ∧ Aside w w1 ∧
    w1.c.host.regs = w.c.host.regs ∧ w1.c.host.next = w.c.host.next ∧
    ∃ t', w1.tr = w.tr ++ .hosted w.c (.fire (.list t)) :: t' ∧
      ∀ ev ∈ t', ∀ pre g, ev ≠ .hosted pre (.fire g) ∧ (∀ cb, ev ≠ .hosted pre (.listen g cb)) ∧ (∀ ids, ev ≠ .hosted pre (.remove ids)) ∧ ∀ v, ev ≠ .hosted pre (.watch v) := by
  obtain ⟨w1, r, h1, h2, h3, h3', t', h4, h5, h6, h7⟩ := deliverTo_exec (E := E) L v (w.c.host.regs.filter (·.target = .list t)) (w.browser (.fire (.list t)))
  have e : w1.tr = w.tr ++ .hosted w.c (.fire (.list t)) :: t' := by rw [h4]; simp [St.browser, St.on, St.emit]
  refine ⟨w1, r, h1, ⟨⟨fun W n st H => H.congr h3 h3', h2.calm.count, h2.calm.stop, h2.calm.live, h2.calm.susp, h2.calm.frames, h2.calm.shape, _, e, ?_, ?_⟩, h2.ders, h2.effs, h2.live⟩,
    h3, h3', t', e, h6⟩
  · intro ev he
    rcases List.mem_cons.mp he with rfl | he
    · trivial
    · exact h5 ev he
  · intro t1 pre g t2 he
    cases t1 with
    | nil =>
      cases he
      exact ⟨fun _ _ _ H => H, fun hb r hr ht s hs => h7 hb r (List.mem_filter.mpr ⟨hr, by simpa using ht⟩) s hs⟩
    | cons ev t1 =>
      cases he
      exact absurd rfl (h6 (.hosted pre (.fire g)) (by simp) pre g).1

/-- Code of a store ends (all its calls are calls of callbacks), and it changes no registration, runs no reaction and makes no subscription of `fromStore`. -/
theorem scode_exec {E : Env} (L : Lvl) (t : Nat) (on : Val → HostOp Val) (hon : ∀ v (h : Host Val), (∀ g, on v ≠ .fire g) ∧ ((on v).apply h).regs = h.regs ∧ ((on v).apply h).next = h.next) :
    ∀ (c : SCode) (a : Option Val) (w : St), ∃ w1 a1 r, (∀ k, exec E L (c.code t on a k) w = exec E L (k a1 r) w1) ∧ Aside w w1 := by
  intro c
  induction c with
  | ret => exact fun a w => ⟨w, a, _, fun _ => rfl, .refl w⟩
  | throw n => exact fun a w => ⟨w, a, _, fun _ => rfl, .refl w⟩
  | ext x f ih => exact fun a w => ih _ a w
  | assign x v f ih =>
    intro a w
    obtain ⟨w1, a1, r, h1, h2⟩ := ih a (w.on fun c => { c with exts := put c.exts x v })
    exact ⟨w1, a1, r, h1, (calm_exts w x v).trans h2⟩
  | state x f ih =>
    intro a w
    obtain ⟨w1, a1, r, h1, h2⟩ := ih (w.c.vars x).1 a (w.on (·.record (.st x)))
    exact ⟨w1, a1, r, h1, (calm_record w _).trans h2⟩
  | write x v f ih =>
    intro a w
    obtain ⟨w1, a1, r, h1, h2⟩ := ih (write x v w).1 a (write x v w).2
    exact ⟨w1, a1, r, h1, (calm_write x v w).trans h2⟩
  | run v f ih =>
    intro a w
    obtain ⟨w1, a1, r, h1, h2⟩ := ih (some v) (w.browser (on v))
    exact ⟨w1, a1, r, h1, (calm_event _ (hon v w.c.host).1 (hon v _).2.1 (hon v _).2.2).trans h2⟩
  | deliver v f ih =>
    intro a w
    obtain ⟨w1, r1, h1, h2, _⟩ := deliver_exec (E := E) L v t w
    obtain ⟨w2, a2, r2, h3, h4⟩ := ih r1 a w1
    exact ⟨w2, a2, r2, fun k => (h1 _).trans (h3 k), h2.trans h4⟩

theorem calm_three (w : St) (l : List Ev) {p1 p2 p3 : Core} {o1 o2 o3 : HostOp Val} (h1 : ∀ g, o1 ≠ .fire g) (h2 : ∀ g, o2 ≠ .fire g) (h3 : ∀ g, o3 ≠ .fire g) :
    ∃ t, l ++ [.hosted p1 o1] ++ [.hosted p2 o2] ++ [.hosted p3 o3] = l ++ t ∧ Seg w t :=
  ⟨[.hosted p1 o1, .hosted p2 o2, .hosted p3 o3], by simp, seg_none (by simp [calm]) (by simp [h1, h2, h3])⟩

theorem getter_aside (w : St) (t : Nat) (u : Bool) : Aside w ((((w.browser (.listen (.list t) .resolution)).on ({ · with untracking := u })).browser .look).browser
      (.remove [((HostOp.listen (.list t) .resolution).apply w.c.host).next - 1])) := by
  obtain ⟨⟨count, stop, sver, live, susp, tasks, vars, ders, effs, frames, untracking, exts, host⟩, tr⟩ := w
  simp only [St.browser, St.on, St.emit]
  generalize hh : (HostOp.remove [((HostOp.listen (.list t) .resolution).apply host).next - 1]).apply (HostOp.look.apply ((HostOp.listen (.list t) .resolution).apply host)) = h'
  refine ⟨⟨fun W n st H => ?_, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, calm_three _ _ (by simp) (by simp) (by simp)⟩, rfl, rfl, rfl⟩
  rw [← hh]; exact H.getter _

/-- `get`, and code of a store that a program calls. -/
theorem get_calm {E : Env} (L : Lvl) (W : World) (t : Nat) (w : St) :
    ∃ w1 r, (∀ k, exec E L (W.get t k) w = exec E L (k r) w1) ∧ Aside w w1 := by
  obtain ⟨w1, a, r, h1, h2⟩ := scode_exec (E := E) L t .watch (fun _ _ => ⟨by simp, rfl, rfl⟩) (W.stores t).subscribe none (w.on ({ · with untracking := true }))
  have h3 : Aside w w1 := (calm_untracking w true).trans h2
  cases r with
  | error e =>
    exact ⟨w1.on ({ · with untracking := w.c.untracking }), .error e, fun k => by simp only [World.get, exec, h1], h3.trans (calm_untracking _ _)⟩
  | ok v =>
    refine ⟨((((w1.browser (.listen (.list t) .resolution)).on ({ · with untracking := w.c.untracking })).browser .look).browser
      (.remove [((HostOp.listen (.list t) .resolution).apply w1.c.host).next - 1])), .ok (a.getD .undef), fun k => by simp only [World.get, exec, h1, callVal]; rfl, ?_⟩
    exact h3.trans (getter_aside w1 t _)

theorem callStore_calm {E : Env} (L : Lvl) (t : Nat) (c : SCode) (w : St) : ∃ w1 r, (∀ k, exec E L (callStore t c k) w = exec E L (k r) w1) ∧ Aside w w1 := by
  obtain ⟨w1, a, r, h1, h2⟩ := scode_exec (E := E) L t (fun _ => .look) (fun _ _ => ⟨by simp, rfl, rfl⟩) c none w
  exact ⟨w1, r, fun k => h1 _, h2⟩

/-- The start function of an object: it throws, or it registers one callback. -/
theorem start_exec {E : Env} (L : Lvl) (W : World) (s : Nat) (w : St) : ∃ w1, Aside w w1 ∧
    ((∃ e, exec E L (W.start s) w = (.error e, w1)) ∨ s ≠ 0 ∧
      exec E L (W.start s) w = (.ok (.off [w1.c.host.next]), w1.browser (.listen (.list (W.source s)) (.update s)))) := by
  unfold World.start
  split
  · exact ⟨w, .refl w, .inl ⟨_, rfl⟩⟩
  · obtain ⟨w1, a, r, h1, h2⟩ := scode_exec (E := E) L (W.source s) (.setLast s) (fun _ _ => ⟨by simp, rfl, rfl⟩) (W.stores (W.source s)).subscribe none w
    refine ⟨w1, h2, ?_⟩
    cases r with
    | error e => exact .inl ⟨e, by rw [h1]; rfl⟩
    | ok v => exact .inr ⟨by assumption, by rw [h1]; rfl⟩

/-! ### What `get` returns -/

/-- The last value that the store passed to the callback of `get`. -/
def nextWatch (a : Option Val) : Ev → Option Val
  | .hosted _ (.watch v) => some v
  | _ => a

def lastWatch (t : List Ev) : Option Val := t.foldl nextWatch none

/-- Registrations are not made and not removed. -/
def quietReg : Ev → Prop
  | .hosted _ (.listen _ _) | .hosted _ (.remove _) => False
  | _ => True

/-- `subscribe` of a store that `get` calls: the callback gets the values of the `.watch` events, and no registration is made or removed. The runs in progress, with what they
    have read so far, stay as they are, and no write is refused: Untracking is true. -/
theorem watch_exec {E : Env} (n t : Nat) : ∀ (c : SCode) (a : Option Val) (w : St), w.c.untracking = true → ∃ w1 r tr,
    (∀ k, exec E (lvl E n) (c.code t .watch a k) w = exec E (lvl E n) (k (tr.foldl nextWatch a) r) w1) ∧ w1.tr = w.tr ++ tr ∧ (∀ ev ∈ tr, quietReg ev) ∧
    w1.c.host.regs = w.c.host.regs ∧ w1.c.host.next = w.c.host.next ∧ w1.c.frames = w.c.frames ∧ w1.c.untracking = true := by
  intro c
  induction c with
  | ret => exact fun a w hu => ⟨w, _, [], fun _ => rfl, by simp, by simp, rfl, rfl, rfl, hu⟩
  | throw n => exact fun a w hu => ⟨w, _, [], fun _ => rfl, by simp, by simp, rfl, rfl, rfl, hu⟩
  | ext x f ih => exact fun a w hu => ih _ a w hu
  | assign x v f ih => exact fun a w hu => ih a (w.on fun c => { c with exts := put c.exts x v }) hu
  | state x f ih =>
    intro a w hu
    have e : w.on (·.record (.st x)) = w := by simp [St.on, Core.record, hu]
    obtain ⟨w1, r, tr, h⟩ := ih (w.c.vars x).1 a w hu
    exact ⟨w1, r, tr, fun k => by simp only [SCode.code, exec, e]; exact h.1 k, h.2⟩
  | write x v f ih =>
    intro a w hu
    have hb : w.c.blocked = false := by unfold Core.blocked; split <;> simp [hu]
    by_cases hv : (w.c.vars x).1 = v
    · have e : write x v w = (.ok v, w) := by simp [write, hb, hv]
      obtain ⟨w1, r, tr, h⟩ := ih (.ok v) a w hu
      exact ⟨w1, r, tr, fun k => by simp only [SCode.code, exec, e]; exact h.1 k, h.2⟩
    · have e : write x v w = (.ok v, (w.on fun c => { c with vars := put c.vars x (v, (c.vars x).2 + 1) }).emit (.wrote x)) := by simp [write, hb, hv]
      obtain ⟨w1, r, tr, h1, h2, h3, h4⟩ := ih (.ok v) a ((w.on fun c => { c with vars := put c.vars x (v, (c.vars x).2 + 1) }).emit (.wrote x)) hu
      exact ⟨w1, r, .wrote x :: tr, fun k => by simp only [SCode.code, exec, e]; exact h1 k, by rw [h2]; simp [St.emit, St.on], by simpa [quietReg] using h3, h4⟩
  | run v f ih =>
    intro a w hu
    obtain ⟨w1, r, tr, h1, h2, h3, h4⟩ := ih (some v) (w.browser (.watch v)) hu
    exact ⟨w1, r, .hosted w.c (.watch v) :: tr, fun k => h1 k, by rw [h2]; simp [St.browser, St.emit, St.on], by simpa [quietReg] using h3, h4⟩
  | deliver v f ih =>
    intro a w hu
    obtain ⟨w1, r1, h1, h2, h3, h3', t', h4, h5⟩ := deliver_exec (E := E) (lvl E n) v t w
    have hs := (exec_good (E := E) (lvl_ok n) (.host (.fire (.list t)) fun h => deliverTo v (h.regs.filter (·.target = .list t)) fun _ => .ret .undef) w).same
    rw [h1 fun _ => .ret .undef] at hs
    have hf : w1.c.frames = w.c.frames := hs.silent hu
    have hu1 : w1.c.untracking = w.c.untracking := hs.untracking
    obtain ⟨w2, r2, tr, g1, g2, g3, g4, g5, g6, g7⟩ := ih r1 a w1 (hu1.trans hu)
    have hno : ∀ (l : List Ev) (a : Option Val), (∀ ev ∈ l, ∀ pre v, ev ≠ .hosted pre (.watch v)) → l.foldl nextWatch a = a := by
      intro l
      induction l with
      | nil => exact fun _ _ => rfl
      | cons ev l ih =>
        intro a h
        rw [List.foldl_cons, ih _ (fun ev he => h ev (List.mem_cons_of_mem _ he))]
        unfold nextWatch; split
        · next pre v => exact absurd rfl (h _ List.mem_cons_self pre v)
        · rfl
    refine ⟨w2, r2, .hosted w.c (.fire (.list t)) :: t' ++ tr, fun k => ?_, by rw [g2, h4, List.append_assoc], fun ev he => ?_, g4.trans h3, g5.trans h3', g6.trans hf, g7⟩
    · have e : (.hosted w.c (.fire (.list t)) :: t' ++ tr).foldl nextWatch a = tr.foldl nextWatch a := by
        rw [List.cons_append, List.foldl_cons, List.foldl_append, hno t' _ (fun ev he pre v => (h5 ev he pre (.list 0)).2.2.2 v)]; rfl
      rw [e]; exact (h1 _).trans (g1 k)
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_cons.mp he with rfl | he
        · trivial
        · unfold quietReg; split
          · exact (h5 _ (by assumption) _ _).2.1 _ rfl
          · exact (h5 _ (by assumption) _ (.list 0)).2.2.1 _ rfl
          · trivial
      · exact g3 ev he

end From
end Pkg20StdlibReactivity08
end SvelteStdlib
