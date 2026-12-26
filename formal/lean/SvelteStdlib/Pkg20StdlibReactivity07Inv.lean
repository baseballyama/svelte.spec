/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: the invariant `WI` of every execution of `runP`.

  * `HostOK`: the browser holds exactly the registrations that the start functions of the records with [[Count]] > 0 made, and
    [[Stop]] removes exactly those; no `MediaQuery` object shares its list with another one or with devicePixelRatio.
  * A reaction that has read [[VersionSource]] of a record, at its current version, keeps the subscription alive; and
    every render effect of createSubscriber belongs to a reaction that depends on [[VersionSource]].

  The lemmas say that each change of the state of the model of createSubscriber keeps it.
-/
import SvelteStdlib.Pkg20StdlibReactivity07
import SvelteStdlib.Pkg20StdlibReactivity06Proofs

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

open Pkg20StdlibReactivity06

/-- The registrations of a record. -/
def owned (h : Host Val) (s : Nat) : List Reg := h.regs.filter (·.cb.owner = some s)

def Obj.list? : Obj Val → Option Nat
  | .list l => some l
  | .own _ => none

/-- The lists of the `MediaQuery` objects. -/
def objLists (h : Host Val) : List Nat := h.objs.filterMap Obj.list?

structure HostOK (h : Host Val) (count : Nat → Nat) (stop : Nat → Option Val) : Prop where
  regs : ∀ s, (owned h s).map (fun r => (r.target, r.cb)) = if 0 < count s then wants s else []
  stop : ∀ s, stop s = if 0 < count s then some (.off ((owned h s).map (·.id))) else none
  nodup : (h.regs.map (·.id)).Nodup
  fresh : ∀ r ∈ h.regs, r.id < h.next
  objs : (objLists h).Nodup ∧ ∀ l ∈ objLists h, l < h.lists.length
  res : ∀ r ∈ h.regs, r.cb = .resolution → ∃ l, r.target = .list l ∧ l < h.lists.length ∧ l ∉ objLists h

/-- The reaction `x` depends on [[VersionSource]] of `s`: the run in progress has read it, or, if there is none, the last run did. -/
def Dep (c : Core) (x : Rx) (s : Nat) : Prop :=
  (∃ b ∈ c.runs, b.1 = x ∧ .ver s ∈ b.2.2.map (·.1)) ∨ (c.running x = false ∧ .ver s ∈ (c.depsOf x).map (·.1))

/-- What the invariant sees of the effects. -/
def shape (c : Core) : List (Code × Bool) := c.effs.map fun y => (y.body, y.alive)

/-- An effect that has not been destroyed. -/
def Alive (c : Core) : Rx → Prop
  | .eff e => ∃ b, (shape c)[e]? = some (b, true)
  | .der _ => True

/-- The invariant. `ov` says that a call has exceeded the call stack: a call of a start function that failed so leaves a dependency without
    a subscription. `ex` is a record whose version was just read, while *subscribe* has not come to its end. -/
structure WI (v : Variant) (ov : Prop) (ex : Option Nat) (c : Core) : Prop where
  inv : Inv c
  host : HostOK c.host c.count c.stop
  runs : ov ∨ ∀ b ∈ c.runs, ∀ s, .ver s ∈ b.2.2.map (·.1) → 0 < c.count s ∨ ex = some s
  deps : ov ∨ ∀ x s u, (.ver s, u) ∈ c.depsOf x → c.sver s ≤ u → 0 < c.count s
  live : ∀ p ∈ c.live, Dep c p.1 p.2
  susp : ∀ p ∈ c.susp, Dep c (.der p.1) p.2
  alive : (∀ p ∈ c.live, Alive c p.1) ∧ ∀ b ∈ c.runs, Alive c b.1
  bodies : ∀ y ∈ shape c, ∃ u : UCode, y.1 = u.code v
  server : v = .server → c.host.regs = []

variable {v : Variant} {ov : Prop} {ex : Option Nat} {c c' : Core}

theorem WI.mono {ov' : Prop} (h : WI v ov ex c) (ho : ov → ov') : WI v ov' ex c :=
  { h with runs := h.runs.imp ho id, deps := h.deps.imp ho id }

/-! ### Changes of the browser -/

theorem HostOK.congr {h h' : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) (h1 : h'.regs = h.regs)
    (h2 : h.next ≤ h'.next) (h3 : h'.objs = h.objs) (h4 : h.lists.length ≤ h'.lists.length) : HostOK h' n st := by
  have e : ∀ s, owned h' s = owned h s := fun s => by simp only [owned, h1]
  have eo : objLists h' = objLists h := by simp only [objLists, h3]
  refine ⟨fun s => by rw [e]; exact H.regs s, fun s => by rw [e]; exact H.stop s, by rw [h1]; exact H.nodup,
    fun r hr => Nat.lt_of_lt_of_le (H.fresh r (h1 ▸ hr)) h2, ?_, fun r hr hc => ?_⟩
  · rw [eo]; exact ⟨H.objs.1, fun l hl => Nat.lt_of_lt_of_le (H.objs.2 l hl) h4⟩
  · obtain ⟨l, a, b, d⟩ := H.res r (h1 ▸ hr) hc
    exact ⟨l, a, Nat.lt_of_lt_of_le b h4, eo ▸ d⟩

/-- The registrations that `listenAll` makes. -/
def listens (h : Host Val) (l : List (Target × Callback)) : Host Val := l.foldl (fun h p => (HostOp.listen p.1 p.2).apply h) h

theorem listens_eq : ∀ (l : List (Target × Callback)) (h : Host Val), ∃ rs : List Reg, (listens h l) = { h with regs := h.regs ++ rs, next := h.next + l.length } ∧
    rs.map (fun r => (r.target, r.cb)) = l ∧ (rs.map (·.id)).Nodup ∧ ∀ r ∈ rs, h.next ≤ r.id ∧ r.id < h.next + l.length
  | [], h => ⟨[], by simp [listens], rfl, by simp, by simp⟩
  | (t, cb) :: l, h => by
    obtain ⟨rs, e, h1, h2, h3⟩ := listens_eq l ((HostOp.listen t cb).apply h)
    refine ⟨⟨h.next, t, cb⟩ :: rs, ?_, by simp [h1], ?_, ?_⟩
    · show listens ((HostOp.listen t cb).apply h) l = _
      rw [e]; simp [HostOp.apply]; omega
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, h2⟩
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
      have := (h3 r hr).1
      simp only [HostOp.apply] at this; omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp
      · have := h3 r hr; simp only [HostOp.apply] at this; simp only [List.length_cons]; omega

theorem wants_owner (s : Nat) : ∀ p ∈ wants s, p.2.owner = some s := by
  intro p hp
  unfold wants at hp
  split at hp
  · simp at hp; subst hp; rfl
  · split at hp <;> simp at hp <;> (first | (rcases hp with rfl | rfl <;> rfl) | (subst hp; rfl))

/-- The start function of an idle record registers what the record wants. -/
theorem HostOK.start {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) {s : Nat} (hs : n s = 0) (h' : Host Val)
    (e : h' = listens { h with last := h'.last } (wants s)) :
    HostOK h' (put n s 1) (put st s (some (.off ((owned h' s).map (·.id))))) := by
  obtain ⟨rs, e', h1, h2, h3⟩ := listens_eq (wants s) { h with last := h'.last }
  rw [e'] at e
  have er : h'.regs = h.regs ++ rs := by rw [e]
  have en : h'.next = h.next + (wants s).length := by rw [e]
  have eo : h'.objs = h.objs := by rw [e]
  have el : h'.lists = h.lists := by rw [e]
  have eol : objLists h' = objLists h := by simp only [objLists, eo]
  have ho : ∀ r ∈ rs, r.cb.owner = some s := fun r hr =>
    wants_owner s (r.target, r.cb) (h1 ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hself : owned h' s = rs := by
    have h0 := H.regs s
    simp only [hs, Nat.lt_irrefl, ite_false, List.map_eq_nil_iff] at h0
    unfold owned at h0 ⊢
    rw [er, List.filter_append, h0, List.nil_append, List.filter_eq_self]
    intro r hr; simpa using ho r hr
  have hother : ∀ s', s' ≠ s → owned h' s' = owned h s' := by
    intro s' hs'
    have h0 : rs.filter (·.cb.owner = some s') = [] := List.filter_eq_nil_iff.mpr (fun r hr => by simp [ho r hr, Ne.symm hs'])
    unfold owned
    rw [er, List.filter_append, h0, List.append_nil]
  refine ⟨fun s' => ?_, fun s' => ?_, ?_, fun r hr => ?_, ?_, fun r hr hc => ?_⟩
  · by_cases hs' : s' = s
    · subst hs'; rw [hself]; simp [put, h1]
    · rw [hother s' hs']; simp only [put, hs', ite_false]; exact H.regs s'
  · by_cases hs' : s' = s
    · subst hs'; simp [put]
    · rw [hother s' hs']; simp only [put, hs', ite_false]; exact H.stop s'
  · rw [er, List.map_append, List.nodup_append]
    refine ⟨H.nodup, h2, fun a ha b hb hab => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
    have := H.fresh r hr; have := (h3 r' hr').1
    simp only at this; omega
  · rw [en]; rw [er] at hr
    rcases List.mem_append.mp hr with hr | hr
    · have := H.fresh r hr; omega
    · exact (h3 r hr).2
  · rw [eol, el]; exact H.objs
  · rw [er] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [eol, el]; exact H.res r hr hc
    · have := ho r hr; rw [hc] at this; cases this

theorem filter_ids {l : List Reg} (h : (l.map (·.id)).Nodup) (p : Reg → Bool) :
    l.filter (!((l.filter p).map (·.id)).contains ·.id) = l.filter (!p ·) := by
  refine List.filter_congr fun r hr => ?_
  congr 1
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨r', hr', e⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hr'
    have : r' = r := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have := (List.Nodup.getElem_inj h (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e)
      subst this; rfl
    rw [← this]; exact h2
  · exact fun hp => ⟨r, List.mem_filter.mpr ⟨hr, hp⟩, rfl⟩

/-- [[Stop]] of a record that ends its subscription removes the registrations of the record and no other one. -/
theorem HostOK.release {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) (s : Nat) :
    HostOK ((HostOp.remove ((owned h s).map (·.id))).apply h) (put n s 0) (put st s none) := by
  have er : ((HostOp.remove ((owned h s).map (·.id))).apply h).regs = h.regs.filter (fun r => !decide (r.cb.owner = some s)) := by
    simp only [HostOp.apply, owned]; exact filter_ids H.nodup _
  generalize hh : (HostOp.remove ((owned h s).map (·.id))).apply h = h' at er
  have en : h'.next = h.next := by rw [← hh]; rfl
  have eo : objLists h' = objLists h := by rw [← hh]; rfl
  have el : h'.lists = h.lists := by rw [← hh]; rfl
  have hsub : ∀ r ∈ h'.regs, r ∈ h.regs := fun r hr => (List.mem_filter.mp (er ▸ hr)).1
  have hself : owned h' s = [] := by
    unfold owned; rw [er, List.filter_filter, List.filter_eq_nil_iff]; intro r _; simp
  have hother : ∀ s', s' ≠ s → owned h' s' = owned h s' := by
    intro s' hs'
    unfold owned; rw [er, List.filter_filter]
    refine List.filter_congr fun r _ => ?_
    by_cases h : r.cb.owner = some s'
    · simp [h, hs']
    · simp [h]
  refine ⟨fun s' => ?_, fun s' => ?_, ?_, fun r hr => en ▸ H.fresh r (hsub r hr), by rw [eo, el]; exact H.objs, fun r hr hc => by
    rw [eo, el]; exact H.res r (hsub r hr) hc⟩
  · by_cases hs' : s' = s
    · subst hs'; rw [hself]; simp [put]
    · rw [hother s' hs']; simp only [put, hs', ite_false]; exact H.regs s'
  · by_cases hs' : s' = s
    · subst hs'; simp [put]
    · rw [hother s' hs']; simp only [put, hs', ite_false]; exact H.stop s'
  · rw [er]; exact H.nodup.sublist ((List.filter_sublist).map _)

/-- [[Count]] changes, but not between 0 and a positive number. -/
theorem HostOK.count {h : Host Val} {n n' : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) (e : ∀ s, 0 < n' s ↔ 0 < n s) : HostOK h n' st :=
  { H with regs := fun s => by simp only [e]; exact H.regs s, stop := fun s => by simp only [e]; exact H.stop s }

/-- The handler of WatchResolution removes its registration. -/
theorem HostOK.unwatch {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) (i : Nat)
    (hi : ∀ r ∈ h.regs, r.id = i → r.cb = .resolution) : HostOK ((HostOp.remove [i]).apply h) n st := by
  have hsub : ∀ r ∈ ((HostOp.remove [i]).apply h).regs, r ∈ h.regs := fun r hr => (List.mem_filter.mp hr).1
  have ho : ∀ s, owned ((HostOp.remove [i]).apply h) s = owned h s := by
    intro s
    simp only [owned, HostOp.apply, List.filter_filter]
    refine List.filter_congr fun r hr => ?_
    by_cases h : r.id = i
    · simp [hi r hr h, Callback.owner]
    · simp [h]
  exact ⟨fun s => by rw [ho]; exact H.regs s, fun s => by rw [ho]; exact H.stop s, H.nodup.sublist ((List.filter_sublist).map _),
    fun r hr => H.fresh r (hsub r hr), H.objs, fun r hr => H.res r (hsub r hr)⟩

/-- WatchResolution: a new list and a listener for it. -/
theorem HostOK.watch {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) (m : List Nat) :
    HostOK ((HostOp.listen (.list h.lists.length) .resolution).apply ((HostOp.matchMedia m).apply h)) n st := by
  generalize hh : (HostOp.listen (.list h.lists.length) .resolution).apply ((HostOp.matchMedia m).apply h) = h'
  have er : h'.regs = h.regs ++ [⟨h.next, .list h.lists.length, .resolution⟩] := by rw [← hh]; rfl
  have en : h'.next = h.next + 1 := by rw [← hh]; rfl
  have eo : objLists h' = objLists h := by rw [← hh]; rfl
  have el : h'.lists.length = h.lists.length + 1 := by rw [← hh]; simp [HostOp.apply]
  have ho : ∀ s, owned h' s = owned h s := by
    intro s; unfold owned; rw [er, List.filter_append]; simp [Callback.owner]
  refine ⟨fun s => by rw [ho]; exact H.regs s, fun s => by rw [ho]; exact H.stop s, ?_, fun r hr => ?_, ?_, fun r hr hc => ?_⟩
  · rw [er, List.map_append, List.nodup_append]
    refine ⟨H.nodup, by simp, fun a ha b hb hab => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have := H.fresh r hr
    simp at hb; omega
  · rw [en]; rw [er] at hr
    rcases List.mem_append.mp hr with hr | hr
    · have := H.fresh r hr; omega
    · simp at hr; subst hr; simp
  · rw [eo, el]; exact ⟨H.objs.1, fun l hl => Nat.lt_succ_of_lt (H.objs.2 l hl)⟩
  · rw [eo, el]; rw [er] at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨l, a, b, d⟩ := H.res r hr hc; exact ⟨l, a, Nat.lt_succ_of_lt b, d⟩
    · simp at hr; subst hr
      exact ⟨_, rfl, Nat.lt_succ_self _, fun hl => Nat.lt_irrefl _ (H.objs.2 _ hl)⟩

/-- The constructor of `MediaQuery`: a new list for a new object. -/
theorem HostOK.construct {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) (m : List Nat) :
    HostOK ((HostOp.object (.list h.lists.length)).apply ((HostOp.matchMedia m).apply h)) n st := by
  generalize hh : (HostOp.object (.list h.lists.length)).apply ((HostOp.matchMedia m).apply h) = h'
  have er : h'.regs = h.regs := by rw [← hh]; rfl
  have en : h'.next = h.next := by rw [← hh]; rfl
  have eo : objLists h' = objLists h ++ [h.lists.length] := by rw [← hh]; simp [objLists, HostOp.apply, Obj.list?]
  have el : h'.lists.length = h.lists.length + 1 := by rw [← hh]; simp [HostOp.apply]
  have ho : ∀ s, owned h' s = owned h s := fun s => by simp only [owned, er]
  refine ⟨fun s => by rw [ho]; exact H.regs s, fun s => by rw [ho]; exact H.stop s, er ▸ H.nodup, fun r hr => en ▸ H.fresh r (er ▸ hr), ?_, fun r hr hc => ?_⟩
  · rw [eo, el]
    refine ⟨?_, fun l hl => ?_⟩
    · rw [List.nodup_append]
      refine ⟨H.objs.1, by simp, fun a ha b hb hab => ?_⟩
      have := H.objs.2 a ha
      simp at hb; omega
    · rcases List.mem_append.mp hl with hl | hl
      · exact Nat.lt_succ_of_lt (H.objs.2 l hl)
      · simp at hl; omega
  · obtain ⟨l, a, b, d⟩ := H.res r (er ▸ hr) hc
    refine ⟨l, a, by omega, ?_⟩
    rw [eo]; simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨d, by omega⟩

/-- The server variant: an object without a list. -/
theorem HostOK.own {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) (a : Val) :
    HostOK ((HostOp.object (.own a)).apply h) n st := by
  have eo : objLists ((HostOp.object (.own a)).apply h) = objLists h := by simp [objLists, HostOp.apply, Obj.list?]
  exact ⟨H.regs, H.stop, H.nodup, H.fresh, by rw [eo]; exact H.objs, fun r hr hc => by rw [eo]; exact H.res r hr hc⟩

/-- `WI` after a change of the browser alone. -/
theorem WI.setHost {ov : Prop} {ex : Option Nat} (h : WI v ov ex c) (g : Host Val) (hg : HostOK g c.count c.stop)
    (hs : v = .server → g.regs = []) : WI v ov ex { c with host := g } := by
  have hd : ∀ x s, Dep c x s → Dep { c with host := g } x s := by
    rintro x s (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by cases x <;> exact h.2⟩
  exact ⟨h.inv.congr rfl (Nat.le_refl _) (fun x => by cases x <;> exact Nat.le_refl _) (fun x => by cases x <;> rfl) h.inv.bal,
    hg, h.runs, h.deps.imp id (fun h x s u hu => h x s u (by cases x <;> exact hu)),
    fun p hp => hd _ _ (h.live p hp), fun p hp => hd _ _ (h.susp p hp),
    ⟨fun p hp => by have := h.alive.1 p hp; cases h : p.1 <;> rw [h] at this <;> exact this,
     fun p hp => by have := h.alive.2 p hp; cases h : p.1 <;> rw [h] at this <;> exact this⟩, h.bodies, hs⟩

/-! ### Changes that keep what the invariant looks at -/

structure Calm (c c' : Core) : Prop where
  host : c'.host = c.host
  count : c'.count = c.count
  stop : c'.stop = c.stop
  sver : c'.sver = c.sver
  runs : c'.runs = c.runs
  deps : ∀ x, c'.depsOf x = c.depsOf x
  effs : shape c' = shape c
  live : ∀ p ∈ c'.live, p ∈ c.live
  susp : ∀ p ∈ c'.susp, p ∈ c.susp ∨ (.der p.1, p.2) ∈ c.live

theorem running_congr' (h : c'.runs = c.runs) (x : Rx) : c'.running x = c.running x := running_of_runs (by rw [h]) x

theorem Alive.congr (h : shape c' = shape c) {x : Rx} (ha : Alive c x) : Alive c' x := by
  cases x with
  | eff e => unfold Alive; rw [h]; exact ha
  | der d => trivial

theorem Calm.dep (q : Calm c c') {x : Rx} {s : Nat} (h : Dep c x s) : Dep c' x s := by
  unfold Dep; rw [q.runs, q.deps, running_congr' q.runs]; exact h

theorem WI.calm (h : WI v ov ex c) (q : Calm c c') (hi : Inv c') : WI v ov ex c' := by
  refine ⟨hi, ?_, ?_, ?_, fun p hp => q.dep (h.live p (q.live p hp)), fun p hp => ?_, ?_, ?_, ?_⟩
  · rw [q.host, q.count, q.stop]; exact h.host
  · rw [q.runs, q.count]; exact h.runs
  · simp only [q.deps, q.sver, q.count]; exact h.deps
  · rcases q.susp p hp with hp | hp
    · exact q.dep (h.susp p hp)
    · exact q.dep (h.live _ hp)
  · exact ⟨fun p hp => (h.alive.1 p (q.live p hp)).congr q.effs, fun b hb => (h.alive.2 b (q.runs ▸ hb)).congr q.effs⟩
  · rw [q.effs]; exact h.bodies
  · rw [q.host]; exact h.server

theorem Calm.refl (c : Core) : Calm c c := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ h => h, fun _ h => .inl h⟩

theorem Calm.trans {a b d : Core} (h1 : Calm a b) (h2 : Calm b d) : Calm a d := by
  refine ⟨h2.host.trans h1.host, h2.count.trans h1.count, h2.stop.trans h1.stop, h2.sver.trans h1.sver, h2.runs.trans h1.runs,
    fun x => (h2.deps x).trans (h1.deps x), h2.effs.trans h1.effs, fun p hp => h1.live p (h2.live p hp), fun p hp => ?_⟩
  rcases h2.susp p hp with hp | hp
  · exact h1.susp p hp
  · exact .inr (h1.live _ hp)

/-- Changes of Untracking and of the variables that are not reactive. -/
theorem Calm.untracking (c : Core) (b : Bool) : Calm c { c with untracking := b } :=
  { Calm.refl c with deps := fun x => by cases x <;> rfl }

theorem Calm.exts (c : Core) (f : Nat → Val) : Calm c { c with exts := f } :=
  { Calm.refl c with deps := fun x => by cases x <;> rfl }

theorem Calm.vars (c : Core) (f : Nat → Val × Nat) : Calm c { c with vars := f } :=
  { Calm.refl c with deps := fun x => by cases x <;> rfl }

theorem Calm.note (c : Core) (d : Nat) : Calm c (c.note d) := by
  have q := (Quiet.note c d)
  refine { Calm.refl c with runs := q.runs, deps := q.depsOf, host := ?_, count := ?_, stop := ?_, sver := q.sver, effs := ?_, live := ?_, susp := ?_ }
  all_goals (unfold Core.note; split) <;> first | rfl | exact fun _ h => h | exact fun _ h => .inl h

theorem Calm.setConn (c : Core) (d : Nat) (b : Bool) : Calm c (c.setConn d b) :=
  { Calm.refl c with deps := (Quiet.setConn c d b).depsOf }

theorem Calm.dropOwned (c : Core) (x : Rx) : Calm c (c.dropOwned x) :=
  { Calm.refl c with
    deps := (Quiet.dropOwned c x).depsOf
    live := fun _ h => (List.mem_filter.mp h).1
    susp := fun _ h => .inl (List.mem_filter.mp h).1 }

theorem Calm.disconnect (c : Core) (d : Nat) : Calm c (c.disconnect d) :=
  { Calm.refl c with
    deps := (Quiet.disconnect c d).depsOf
    live := fun _ h => (List.mem_filter.mp h).1
    susp := fun p h => by
      rcases List.mem_append.mp h with h | h
      · exact .inl h
      · right
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
        have h2 : q.1 = .der d := by simpa using h2
        rw [← h2]; exact h1 }

theorem Calm.settle (E : Env) (c : Core) : Calm c (c.settle E) := by
  unfold Core.settle
  generalize c.reach E.nd c.roots = l
  generalize List.range E.nd = ds
  induction ds generalizing c with
  | nil => exact Calm.refl c
  | cons d ds ih =>
    simp only [List.foldl_cons]
    split
    · exact (Calm.disconnect c d).trans (ih _)
    · exact ih _

/-! ### The other changes -/

theorem record_eqs (c : Core) (x : Sig) : (c.record x).host = c.host ∧ (c.record x).stop = c.stop ∧ (c.record x).sver = c.sver ∧
    (c.record x).live = c.live ∧ (c.record x).susp = c.susp ∧ shape (c.record x) = shape c := by
  unfold Core.record; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem record_running (c : Core) (x : Sig) (y : Rx) : (c.record x).running y = c.running y := by
  refine running_of_runs ?_ y
  rcases record_runs c x with h | ⟨y, b, l, bs, h, _, h'⟩
  · rw [h]
  · rw [h, h']; rfl

/-- What a read adds to the record of the run. -/
theorem record_mem (c : Core) (x : Sig) : (∀ b ∈ c.runs, ∃ b' ∈ (c.record x).runs, b'.1 = b.1 ∧ ∀ y ∈ b.2.2.map (·.1), y ∈ b'.2.2.map (·.1)) ∧
    ∀ b' ∈ (c.record x).runs, ∃ b ∈ c.runs, b'.1 = b.1 ∧ ∀ y ∈ b'.2.2.map (·.1), y ∈ b.2.2.map (·.1) ∨ y = x := by
  rcases record_runs c x with h | ⟨y, a, l, bs, h, _, h'⟩
  · rw [h]; exact ⟨fun b hb => ⟨b, hb, rfl, fun _ h => h⟩, fun b hb => ⟨b, hb, rfl, fun _ h => .inl h⟩⟩
  · rw [h, h']
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, rfl, fun z hz => by simp only [List.map_append, List.mem_append]; exact .inl hz⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, rfl, fun _ h => h⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨_, List.mem_cons_self, rfl, fun z hz => ?_⟩
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hz
        exact hz
      · exact ⟨b, List.mem_cons_of_mem _ hb, rfl, fun _ h => .inl h⟩

theorem Dep.record {x : Sig} {y : Rx} {s : Nat} (h : Dep c y s) : Dep (c.record x) y s := by
  rcases h with ⟨b, hb, e, h⟩ | ⟨h1, h2⟩
  · obtain ⟨b', hb', e', h'⟩ := (record_mem c x).1 b hb
    exact .inl ⟨b', hb', e'.trans e, h' _ h⟩
  · exact .inr ⟨(record_running c x y).trans h1, by rw [record_depsOf]; exact h2⟩

/-- The record of a version that is read. -/
def Sig.rec? : Sig → Option Nat
  | .ver s => some s
  | _ => none

/-- A read. That of a [[VersionSource]] is only made by *subscribe*, which then makes the subscription (`WI.attach`). -/
theorem WI.record (h : WI v ov none c) (x : Sig) (hi : Inv (c.record x)) : WI v ov (Sig.rec? x) (c.record x) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := record_eqs c x
  have ec := record_count c x
  refine ⟨hi, by rw [e1, ec, e2]; exact h.host, ?_, ?_, fun p hp => (h.live p (e4 ▸ hp)).record, fun p hp => (h.susp p (e5 ▸ hp)).record,
    ⟨fun p hp => (h.alive.1 p (e4 ▸ hp)).congr e6, fun b hb => ?_⟩, by rw [e6]; exact h.bodies, by rw [e1]; exact h.server⟩
  · refine h.runs.imp id (fun hr b hb s hs => ?_)
    obtain ⟨b', hb', _, h'⟩ := (record_mem c x).2 b hb
    rw [ec]
    rcases h' _ hs with hs | hs
    · exact .inl ((hr b' hb' s hs).resolve_right (by simp))
    · right; rw [← hs]; rfl
  · rw [ec, e3]; simp only [record_depsOf]; exact h.deps
  · obtain ⟨b', hb', e, _⟩ := (record_mem c x).2 b hb
    rw [e]; exact (h.alive.2 b' hb').congr e6

/-- A run starts: the render effects of the reaction are destroyed first. -/
theorem WI.push (h : WI v ov none c) (x : Rx) (r : Bool) (ha : Alive c x)
    (hi : Inv ({ c.dropOwned x with frames := ⟨x, r, [], [], (c.dropOwned x).verOf⟩ :: (c.dropOwned x).frames, untracking := false } : Core)) :
    WI v ov none { c.dropOwned x with frames := ⟨x, r, [], [], (c.dropOwned x).verOf⟩ :: (c.dropOwned x).frames, untracking := false } := by
  generalize hc : ({ c.dropOwned x with frames := ⟨x, r, [], [], (c.dropOwned x).verOf⟩ :: (c.dropOwned x).frames, untracking := false } : Core) = c' at hi ⊢
  have hruns : c'.runs = (x, (r, (c.dropOwned x).verOf), []) :: c.runs := by rw [← hc]; rfl
  have hdeps : ∀ y, c'.depsOf y = c.depsOf y := by rw [← hc]; intro y; cases y <;> rfl
  have hrun : ∀ y, y ≠ x → c'.running y = c.running y := by
    intro y hy
    rw [← hc]
    show ((x :: c.frames.map (·.rx)).contains y) = _
    simp [Core.running, hy]
  have hdep : ∀ y s, y ≠ x → Dep c y s → Dep c' y s := by
    rintro y s hy (⟨b, hb, e, h⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨b, by rw [hruns]; exact List.mem_cons_of_mem _ hb, e, h⟩
    · exact .inr ⟨(hrun y hy).trans h1, hdeps y ▸ h2⟩
  have hsh : shape c' = shape c := by rw [← hc]; rfl
  have hl : ∀ p ∈ c'.live, p ∈ c.live ∧ p.1 ≠ x := by
    rw [← hc]; intro p hp; simpa [Core.dropOwned] using hp
  have hs : ∀ p ∈ c'.susp, p ∈ c.susp ∧ .der p.1 ≠ x := by
    rw [← hc]; intro p hp; simpa [Core.dropOwned] using hp
  refine ⟨hi, by rw [← hc]; exact h.host, ?_, ?_, fun p hp => hdep _ _ (hl p hp).2 (h.live p (hl p hp).1),
    fun p hp => hdep _ _ (hs p hp).2 (h.susp p (hs p hp).1), ⟨fun p hp => (h.alive.1 p (hl p hp).1).congr hsh, fun b hb => ?_⟩,
    by rw [hsh]; exact h.bodies, by rw [← hc]; exact h.server⟩
  · refine h.runs.imp id (fun hr' b hb s hs => ?_)
    rw [hruns] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simp at hs
    · have := hr' b hb s hs; rw [← hc]; exact this
  · refine h.deps.imp id (fun hd y s u hu => ?_)
    have := hd y s u (hdeps y ▸ hu); rw [← hc]; exact this
  · rw [hruns] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha.congr hsh
    · exact (h.alive.2 b hb).congr hsh

/-- A run ends: what it read becomes the dependencies of the reaction, with a version that is not newer than the current one. -/
theorem WI.commit (h : WI v ov none c) {f : Frame} {fs : List Frame} (hf : c.frames = f :: fs) (hi : Inv c')
    (h1 : c'.host = c.host ∧ c'.count = c.count ∧ c'.stop = c.stop ∧ c'.live = c.live ∧ c'.susp = c.susp ∧ shape c' = shape c ∧ c'.sver = c.sver)
    (h2 : c'.runs = fs.map Frame.bare) (h3 : (c'.depsOf f.rx).map (·.1) = f.reads.map (·.1)) (h4 : ∀ x, x ≠ f.rx → c'.depsOf x = c.depsOf x) :
    WI v ov none c' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h1
  have hruns : c.runs = f.bare :: fs.map Frame.bare := by simp [Core.runs, hf]
  have hn := h.inv.nodup
  simp only [hruns, List.map_cons, List.nodup_cons] at hn
  have hnot : c'.running f.rx = false := by
    rw [running_false, h2]; intro b hb he
    exact hn.1 (List.mem_map.mpr ⟨b, hb, he⟩)
  have hrun : ∀ x, x ≠ f.rx → c.running x = false → c'.running x = false := by
    intro x _ hc
    rw [running_false] at hc ⊢
    rw [h2]; intro b hb; exact hc b (by rw [hruns]; exact List.mem_cons_of_mem _ hb)
  have hdep : ∀ x s, Dep c x s → Dep c' x s := by
    rintro x s (⟨b, hb, e, hs⟩ | ⟨h5, h6⟩)
    · rw [hruns] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have e : f.rx = x := e
        subst e; exact .inr ⟨hnot, by rw [h3]; exact hs⟩
      · exact .inl ⟨b, h2 ▸ hb, e, hs⟩
    · have hx : x ≠ f.rx := by
        rintro rfl
        exact (running_false _ _).mp h5 f.bare (by rw [hruns]; exact List.mem_cons_self) rfl
      exact .inr ⟨hrun x hx h5, by rw [h4 x hx]; exact h6⟩
  refine ⟨hi, by rw [e1, e2, e3]; exact h.host, ?_, ?_, fun p hp => hdep _ _ (h.live p (e4 ▸ hp)), fun p hp => hdep _ _ (h.susp p (e5 ▸ hp)),
    ⟨fun p hp => (h.alive.1 p (e4 ▸ hp)).congr e6, fun b hb => (h.alive.2 b (by rw [hruns, ← h2]; exact List.mem_cons_of_mem _ hb)).congr e6⟩,
    by rw [e6]; exact h.bodies, by rw [e1]; exact h.server⟩
  · refine h.runs.imp id (fun hr b hb s hs => ?_)
    rw [e2]; exact hr b (by rw [hruns, ← h2]; exact List.mem_cons_of_mem _ hb) s hs
  · rcases h.runs with ho | hr
    · exact .inl ho
    · refine h.deps.imp id (fun hd x s u hu hle => ?_)
      rw [e2]
      by_cases hx : x = f.rx
      · subst hx
        have : .ver s ∈ f.reads.map (·.1) := by rw [← h3]; exact List.mem_map.mpr ⟨_, hu, rfl⟩
        exact (hr f.bare (by rw [hruns]; exact List.mem_cons_self) s this).resolve_right (by simp)
      · exact hd x s u (h4 x hx ▸ hu) (e7 ▸ hle)

theorem WI.commitEff (h : WI v ov none c) {f : Frame} {fs : List Frame} (e : Nat) (u : Bool) (hf : c.frames = f :: fs) (hx : f.rx = .eff e)
    (hi : Inv (c.commitEff e u)) : WI v ov none (c.commitEff e u) := by
  have he : e < c.effs.length := h.inv.valid f.bare (by simp [Core.runs, hf]) e hx
  obtain ⟨e1, _, e3, e4⟩ := commitEff_eq e u hf he
  refine h.commit hf hi ?_ e1 (by rw [hx, e3]; simp [Function.comp_def, Frame.seen]) (fun x h => e4 x (hx ▸ h))
  unfold Core.commitEff; rw [hf]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  unfold shape
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getElem?_modify]
  by_cases hi : e = i <;> cases c.effs[i]? <;> simp [hi]

theorem WI.commitDer (h : WI v ov none c) {f : Frame} {fs : List Frame} (d : Nat) (r : Res) (u : Bool) (hf : c.frames = f :: fs) (hx : f.rx = .der d)
    (hi : Inv (c.commitDer d r u)) : WI v ov none (c.commitDer d r u) := by
  obtain ⟨e1, _, _, e4, e5, _⟩ := commitDer_eq d r u hf
  refine h.commit hf hi ?_ e1 (by rw [hx, e4]; simp [Function.comp_def]) (fun x h => e5 x (hx ▸ h))
  unfold Core.commitDer; rw [hf]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- *update*. -/
theorem WI.bump (h : WI v ov none c) (s : Nat) (hi : Inv (c.bump s)) : WI v ov none (c.bump s) := by
  have hd : ∀ x s', Dep c x s' → Dep (c.bump s) x s' := by
    rintro x s' (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by cases x <;> exact h.2⟩
  refine ⟨hi, h.host, h.runs, ?_, fun p hp => hd _ _ (h.live p hp), fun p hp => hd _ _ (h.susp p hp),
    ⟨fun p hp => (h.alive.1 p hp).congr rfl, fun p hp => (h.alive.2 p hp).congr rfl⟩, h.bodies, h.server⟩
  refine h.deps.imp id (fun hd x s' u hu hle => hd x s' u (by cases x <;> exact hu) (Nat.le_trans ?_ hle))
  simp only [Core.bump, put]; split <;> simp_all

/-- Step 2.c.ii of createSubscriber for a record without a subscription (`start` has run), or with one. -/
theorem WI.attach (h : WI v ov ex c) (x : Rx) (s : Nat) (g : Host Val) (st : Option Val)
    (hH : HostOK g (put c.count s (c.count s + 1)) (put c.stop s st)) (hd : Dep c x s) (ha : Alive c x) (hex : ex = none ∨ ex = some s)
    (hv : v = .client) (hi : Inv (({ c with host := g, stop := put c.stop s st } : Core).attach x s)) :
    WI v ov none (({ c with host := g, stop := put c.stop s st } : Core).attach x s) := by
  have hd' : ∀ y s', Dep c y s' → Dep (({ c with host := g, stop := put c.stop s st } : Core).attach x s) y s' := by
    rintro y s' (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by cases y <;> exact h.2⟩
  have hpos : ∀ s', 0 < c.count s' ∨ s' = s → 0 < put c.count s (c.count s + 1) s' := by
    intro s' h; unfold put; split
    · omega
    · next hn => exact h.resolve_right hn
  refine ⟨hi, hH, ?_, ?_, fun p hp => ?_, fun p hp => hd' _ _ (h.susp p hp), ⟨fun p hp => ?_, fun p hp => (h.alive.2 p hp).congr rfl⟩, h.bodies,
    fun h => by rw [hv] at h; cases h⟩
  · refine h.runs.imp id (fun hr b hb s' hs => .inl (hpos s' ?_))
    rcases hr b hb s' hs with h | h
    · exact .inl h
    · rcases hex with he | he <;> rw [he] at h <;> cases h
      exact .inr rfl
  · exact h.deps.imp id (fun hd y s' u hu hle => hpos s' (.inl (hd y s' u (by cases y <;> exact hu) hle)))
  · rcases List.mem_append.mp hp with hp | hp
    · exact hd' _ _ (h.live p hp)
    · simp at hp; subst hp; exact hd' _ _ hd
  · rcases List.mem_append.mp hp with hp | hp
    · exact (h.alive.1 p hp).congr rfl
    · simp at hp; subst hp; exact ha.congr rfl

/-- A new effect. -/
theorem WI.create (h : WI v ov none c) (u : UCode) (hi : Inv ({ c with effs := c.effs ++ [⟨u.code v, true, false, []⟩] } : Core)) :
    WI v ov none { c with effs := c.effs ++ [⟨u.code v, true, false, []⟩] } := by
  have hs : shape { c with effs := c.effs ++ [⟨u.code v, true, false, []⟩] } = shape c ++ [(u.code v, true)] := by simp [shape]
  have hd : ∀ y s', Dep c y s' → Dep { c with effs := c.effs ++ [⟨u.code v, true, false, []⟩] } y s' := by
    rintro y s' (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by rw [create_depsOf]; exact h.2⟩
  have ha : ∀ y, Alive c y → Alive { c with effs := c.effs ++ [⟨u.code v, true, false, []⟩] } y := by
    intro y hy
    cases y with
    | der d => trivial
    | eff e =>
      obtain ⟨b, hb⟩ := hy
      refine ⟨b, ?_⟩
      rw [hs, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]; exact hb
  refine ⟨hi, h.host, h.runs, ?_, fun p hp => hd _ _ (h.live p hp), fun p hp => hd _ _ (h.susp p hp),
    ⟨fun p hp => ha _ (h.alive.1 p hp), fun p hp => ha _ (h.alive.2 p hp)⟩, fun y hy => ?_, h.server⟩
  · simp only [create_depsOf]; exact h.deps
  · rw [hs] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.bodies y hy
    · simp at hy; subst hy; exact ⟨u, rfl⟩

/-- The destruction of an effect outside every run, after its render effects were destroyed. -/
theorem WI.kill (h : WI v ov none c) (e : Nat) (hf : c.frames = []) (hl : ∀ p ∈ c.live, p.1 ≠ .eff e)
    (hi : Inv ({ c with effs := c.effs.modify e fun x => { x with alive := false } } : Core)) :
    WI v ov none { c with effs := c.effs.modify e fun x => { x with alive := false } } := by
  have hd : ∀ y s', Dep c y s' → Dep { c with effs := c.effs.modify e fun x => { x with alive := false } } y s' := by
    rintro y s' (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by rw [kill_depsOf]; exact h.2⟩
  refine ⟨hi, h.host, h.runs, ?_, fun p hp => hd _ _ (h.live p hp), fun p hp => hd _ _ (h.susp p hp),
    ⟨fun p hp => ?_, fun p hp => by simp [Core.runs, hf] at hp⟩, fun y hy => ?_, h.server⟩
  · simp only [kill_depsOf]; exact h.deps
  · have h1 := h.alive.1 p hp
    have h2 := hl p hp
    cases hx : p.1 with
    | der d => trivial
    | eff e' =>
      rw [hx] at h1 h2
      obtain ⟨b, hb⟩ := h1
      refine ⟨b, ?_⟩
      have : e ≠ e' := fun h => h2 (by rw [h])
      simp only [shape, List.getElem?_map, List.getElem?_modify, this, ite_false] at hb ⊢
      simpa using hb
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    simp only [List.length_modify] at hi
    obtain ⟨u, hu⟩ := h.bodies ((c.effs[i]).body, (c.effs[i]).alive) (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
    refine ⟨u, ?_⟩
    simp only [List.getElem_modify]; split <;> exact hu

/-- A queued task (sec-createsubscriber-function step 2.c.iii.1) that does not end the subscription. -/
theorem WI.task (h : WI v ov none c) {s : Nat} {ts : List Nat} (h0 : c.count s - 1 ≠ 0)
    (hi : Inv ({ c with tasks := ts, count := put c.count s (c.count s - 1) } : Core)) :
    WI v ov none { c with tasks := ts, count := put c.count s (c.count s - 1) } := by
  have hpos : ∀ s', 0 < put c.count s (c.count s - 1) s' ↔ 0 < c.count s' := by
    intro s'; unfold put; split
    · next h => subst h; omega
    · exact Iff.rfl
  have hd : ∀ y s', Dep c y s' → Dep { c with tasks := ts, count := put c.count s (c.count s - 1) } y s' := by
    rintro y s' (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by cases y <;> exact h.2⟩
  refine ⟨hi, h.host.count hpos, ?_, ?_, fun p hp => hd _ _ (h.live p hp), fun p hp => hd _ _ (h.susp p hp),
    ⟨fun p hp => (h.alive.1 p hp).congr rfl, fun p hp => (h.alive.2 p hp).congr rfl⟩, h.bodies, h.server⟩
  · simp only [hpos]; exact h.runs
  · simp only [hpos]
    exact h.deps.imp id (fun hd x s' u hu => hd x s' u (by cases x <;> exact hu))

/-- The task that ends the subscription, outside every run: [[Stop]] was called, and [[VersionSource]] is incremented, so that no
    reaction has recorded the current version. -/
theorem WI.release (h : WI v ov none c) {s : Nat} {ts : List Nat} (hf : c.frames = []) (h0 : c.count s - 1 = 0) (g : Host Val)
    (hg : HostOK g (put c.count s 0) (put c.stop s none)) (hs : v = .server → g.regs = [])
    (hi : Inv (({ c with tasks := ts, count := put c.count s (c.count s - 1), host := g, stop := put c.stop s none } : Core).bump s)) :
    WI v ov none (({ c with tasks := ts, count := put c.count s (c.count s - 1), host := g, stop := put c.stop s none } : Core).bump s) := by
  have hd : ∀ y s', Dep c y s' → Dep (({ c with tasks := ts, count := put c.count s (c.count s - 1), host := g, stop := put c.stop s none } : Core).bump s) y s' := by
    rintro y s' (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by cases y <;> exact h.2⟩
  refine ⟨hi, by rw [h0]; exact hg, .inr (fun b hb => by simp [Core.runs, Core.bump, hf] at hb), ?_, fun p hp => hd _ _ (h.live p hp),
    fun p hp => hd _ _ (h.susp p hp), ⟨fun p hp => (h.alive.1 p hp).congr rfl, fun p hp => (h.alive.2 p hp).congr rfl⟩, h.bodies, hs⟩
  refine h.deps.imp id (fun hd x s' u hu hle => ?_)
  have hu : (.ver s', u) ∈ c.depsOf x := by cases x <;> exact hu
  have := h.inv.deps x _ hu
  simp only [Core.verOf, Core.bump, put] at this hle ⊢
  split
  · next he => subst he; simp at hle; omega
  · next he => simp only [he, ite_false] at hle; exact hd x s' u hu hle

end Pkg20StdlibReactivity07
end SvelteStdlib
