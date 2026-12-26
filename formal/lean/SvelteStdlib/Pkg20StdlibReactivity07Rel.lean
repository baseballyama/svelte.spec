/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: what holds between two states of an execution (`Rel`): the invariant
  `WI`, and for the events in between: every `matchMedia` belongs to a constructor or to WatchResolution, every dispatched
  event reaches the callbacks that are registered, and the objects are those that the constructor made. `runP_rel` says that
  it holds for every program that the command runs.
-/
import SvelteStdlib.Pkg20StdlibReactivity07Inv

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

open Pkg20StdlibReactivity06

/-- A call has exceeded the call stack. -/
def ovf (w : St) : Prop := .overflow ∈ w.tr

/-- The events that concern `window.matchMedia`. -/
inductive Mark where
  | construct (query : List Nat) (fallback : Val)
  | watch (ratio : Val)
  | matchMedia (media : List Nat)

def Ev.mark : Ev → Option Mark
  | .hosted _ (.construct q fb) => some (.construct q fb)
  | .hosted _ (.watch a) => some (.watch a)
  | .hosted _ (.matchMedia m) => some (.matchMedia m)
  | _ => none

/-- A call of the constructor of `MediaQuery` or a performance of WatchResolution. -/
inductive Caller where
  | construct (query : List Nat) (fallback : Val)
  | watch (ratio : Val)

/-- What such a call does with `matchMedia`: it calls it once, except for the constructor of the server variant. -/
def Caller.marks (v : Variant) : Caller → List Mark
  | .construct q fb => .construct q fb :: match v with | .client => [.matchMedia (normalize q)] | .server => []
  | .watch a => [.watch a, .matchMedia (resolutionQuery a)]

def Paired (v : Variant) (t : List Ev) : Prop := ∃ cs : List Caller, t.filterMap Ev.mark = cs.flatMap (·.marks v)

/-- The arguments of a call of the constructor. -/
def Ev.ctor : Ev → Option (List Nat × Val)
  | .hosted _ (.construct q fb) => some (q, fb)
  | _ => none

/-- What a `MediaQuery` object is: the media of its list, or its own property. -/
inductive Desc where
  | media (m : Option (List Nat))
  | own (a : Val)

def desc (h : Host Val) : Obj Val → Desc
  | .list l => .media (h.lists[l]?.map (·.media))
  | .own a => .own a

def expected (v : Variant) (a : List Nat × Val) : Desc :=
  match v with
  | .client => .media (some (normalize a.1))
  | .server => .own (ownCurrent a.2)

def descs (h : Host Val) : List Desc := h.objs.map (desc h)

/-- What holds for the events. -/
def EvW (v : Variant) (ov : Prop) : Ev → Prop
  | .subscribed pre s _ r post => WI v ov none pre ∧ WI v ov none post ∧
      (v = .client → pre.active ≠ none → (∃ a, r = .ok a) → 0 < post.count s) ∧ post.host.objs = pre.host.objs
  | .hosted _ (.listen _ _) => v = .client
  | .hosted _ (.matchMedia _) => v = .client
  | _ => True

theorem EvW.mono {v : Variant} {ov ov' : Prop} (ho : ov → ov') {ev : Ev} (h : EvW v ov ev) : EvW v ov' ev := by
  unfold EvW at h ⊢
  split <;> simp_all
  exact ⟨h.1.mono ho, h.2.1.mono ho⟩

/-- An event of the browser is dispatched in a reachable state of the invariant, and every *update* that is registered for it is
    called and does not throw, before any other run begins. -/
def FireOK (P : Prog) (a b : St) (t : List Ev) : Prop :=
  ∀ t1 pre tgt t2, t = t1 ++ .hosted pre (.fire tgt) :: t2 →
    (∃ m, Steps P.env a m ∧ Steps P.env m b ∧ m.c = pre ∧ m.tr = a.tr ++ t1) ∧ WI P.variant (ovf b) none pre ∧
    (∀ r ∈ pre.host.regs, r.target = tgt → ∀ s, r.cb = .update s →
      ∃ x pre' post' y, t2 = x ++ .updated pre' s (.ok .undef) post' :: y ∧ ∀ z, .began z ∉ x)

structure Rel (P : Prog) (a b : St) : Prop where
  steps : Steps P.env a b
  wi : WI P.variant (ovf b) none b.c
  alive : ∀ (e : Nat) (b' : Code), (shape a.c)[e]? = some (b', true) → (shape b.c)[e]? = some (b', true)
  seg : ∃ t, b.tr = a.tr ++ t ∧ Paired P.variant t ∧ (∀ ev ∈ t, EvW P.variant (ovf b) ev) ∧ FireOK P a b t ∧
    descs b.c.host = descs a.c.host ++ (t.filterMap Ev.ctor).map (expected P.variant)

variable {P : Prog}

theorem ovf_mono {a b : St} (h : Steps P.env a b) : ovf a → ovf b := fun h' => h.prefix.subset h'

/-- The events of `Rel` compose, whether or not an effect is destroyed in between. -/
theorem seg_trans {a b d : St} (h1 : Steps P.env a b) (h2 : Steps P.env b d)
    (s1 : ∃ t, b.tr = a.tr ++ t ∧ Paired P.variant t ∧ (∀ ev ∈ t, EvW P.variant (ovf b) ev) ∧ FireOK P a b t ∧
      descs b.c.host = descs a.c.host ++ (t.filterMap Ev.ctor).map (expected P.variant))
    (s2 : ∃ t, d.tr = b.tr ++ t ∧ Paired P.variant t ∧ (∀ ev ∈ t, EvW P.variant (ovf d) ev) ∧ FireOK P b d t ∧
      descs d.c.host = descs b.c.host ++ (t.filterMap Ev.ctor).map (expected P.variant)) :
    ∃ t, d.tr = a.tr ++ t ∧ Paired P.variant t ∧ (∀ ev ∈ t, EvW P.variant (ovf d) ev) ∧ FireOK P a d t ∧
      descs d.c.host = descs a.c.host ++ (t.filterMap Ev.ctor).map (expected P.variant) := by
  obtain ⟨t, e, ⟨cs, p⟩, w, f, o⟩ := s1
  obtain ⟨t', e', ⟨cs', p'⟩, w', f', o'⟩ := s2
  refine ⟨t ++ t', by rw [e', e, List.append_assoc], ⟨cs ++ cs', by rw [List.filterMap_append, p, p', List.flatMap_append]⟩, ?_, ?_, ?_⟩
  · intro ev he
    rcases List.mem_append.mp he with he | he
    · exact (w ev he).mono (ovf_mono h2)
    · exact w' ev he
  · intro t1 pre tgt t2 h
    rcases List.append_eq_append_iff.mp h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
    · obtain ⟨⟨m, m1, m2, m3, m4⟩, f2, f3⟩ := f' u pre tgt t2 hu2
      exact ⟨⟨m, h1.trans m1, m2, m3, by rw [m4, e, hu1, List.append_assoc]⟩, f2, f3⟩
    · cases u with
      | nil =>
        simp only [List.nil_append, List.append_nil] at hu1 hu2
        obtain ⟨⟨m, m1, m2, m3, m4⟩, f2, f3⟩ := f' [] pre tgt t2 hu2.symm
        exact ⟨⟨m, h1.trans m1, m2, m3, by rw [m4, e, ← hu1, List.append_nil]⟩, f2, f3⟩
      | cons ev u =>
        cases hu2
        obtain ⟨⟨m, m1, m2, m3, m4⟩, f2, f3⟩ := f t1 pre tgt u hu1
        refine ⟨⟨m, m1, m2.trans h2, m3, m4⟩, f2.mono (ovf_mono h2), fun r hr ht s hs => ?_⟩
        obtain ⟨x, p1, p2, y, h3, h4⟩ := f3 r hr ht s hs
        exact ⟨x, p1, p2, y ++ t', by rw [h3]; exact List.append_assoc x _ t', h4⟩
  · rw [o', o, List.filterMap_append, List.map_append, List.append_assoc]

theorem Rel.trans {a b d : St} (h1 : Rel P a b) (h2 : Rel P b d) : Rel P a d :=
  ⟨h1.steps.trans h2.steps, h2.wi, fun e b h => h2.alive e b (h1.alive e b h), seg_trans h1.steps h2.steps h1.seg h2.seg⟩

/-- An event that says nothing about `matchMedia`, the constructor or a dispatch. -/
def Ev.dull (v : Variant) (ov : Prop) (ev : Ev) : Prop :=
  Ev.mark ev = none ∧ Ev.ctor ev = none ∧ (∀ pre tgt, ev ≠ .hosted pre (.fire tgt)) ∧ EvW v ov ev

/-- The browser has the same objects, and lists with the same media. -/
def SameObjs (h h' : Host Val) : Prop := h'.objs = h.objs ∧ ∀ l : Nat, h'.lists[l]?.map MediaList.media = h.lists[l]?.map MediaList.media

theorem SameObjs.descs {h h' : Host Val} (e : SameObjs h h') : descs h' = descs h := by
  unfold Pkg20StdlibReactivity07.descs
  rw [e.1]
  refine List.map_congr_left fun o _ => ?_
  cases o <;> simp [desc, e.2]

theorem SameObjs.refl (h : Host Val) : SameObjs h h := ⟨rfl, fun _ => rfl⟩

theorem dull_seg {a b : St} {t : List Ev} (e : b.tr = a.tr ++ t) (hd : ∀ ev ∈ t, Ev.dull P.variant (ovf b) ev)
    (ho : SameObjs a.c.host b.c.host) : ∃ t, b.tr = a.tr ++ t ∧ Paired P.variant t ∧ (∀ ev ∈ t, EvW P.variant (ovf b) ev) ∧ FireOK P a b t ∧
      descs b.c.host = descs a.c.host ++ (t.filterMap Ev.ctor).map (expected P.variant) := by
  refine ⟨t, e, ⟨[], List.filterMap_eq_nil_iff.mpr fun ev he => (hd ev he).1⟩, fun ev he => (hd ev he).2.2.2, ?_, ?_⟩
  · intro t1 pre tgt t2 h
    exact absurd rfl ((hd (.hosted pre (.fire tgt)) (by rw [h]; simp)).2.2.1 pre tgt)
  · rw [List.filterMap_eq_nil_iff.mpr fun ev he => (hd ev he).2.1, ho.descs]; simp

theorem Rel.dull {a b : St} (hs : Steps P.env a b) (hw : WI P.variant (ovf b) none b.c) (ha : shape b.c = shape a.c) {t : List Ev}
    (e : b.tr = a.tr ++ t) (hd : ∀ ev ∈ t, Ev.dull P.variant (ovf b) ev) (ho : SameObjs a.c.host b.c.host) : Rel P a b :=
  ⟨hs, hw, fun _ _ h => by rw [ha]; exact h, dull_seg e hd ho⟩

/-- `Rel` for code that starts in a state of the invariant. -/
def R (P : Prog) (a b : St) : Prop := WI P.variant (ovf a) none a.c → Rel P a b

theorem R.refl (a : St) : R P a a := fun h => .dull .refl h rfl (t := []) (by simp) (by simp) (.refl _)
theorem R.trans {a b d : St} (h1 : R P a b) (h2 : R P b d) : R P a d := fun h => (h1 h).trans (h2 (h1 h).wi)

/-- A calm change without an event. -/
theorem R.calm {a : St} (g : Core → Core) (hq : Quiet a.c (g a.c)) (hc : Calm a.c (g a.c)) : R P a (a.on g) := fun h =>
  have hs : Steps P.env a (a.on g) := .quiet g .refl hq
  .dull hs (h.calm hc (inv_steps hs h.inv)) hc.effs (t := []) (by simp [St.on]) (by simp) (by
    show SameObjs a.c.host (g a.c).host; rw [hc.host]; exact .refl _)

/-- An operation of the browser that is not about `matchMedia`, objects or a dispatch. -/
theorem R.browser {a : St} (op : HostOp Val) (hd : ∀ pre, Ev.dull P.variant (ovf (a.browser op)) (.hosted pre op)) (ho : SameObjs a.c.host (op.apply a.c.host))
    (hH : HostOK a.c.host a.c.count a.c.stop → HostOK (op.apply a.c.host) a.c.count a.c.stop)
    (hr : P.variant = .server → a.c.host.regs = [] → (op.apply a.c.host).regs = []) : R P a (a.browser op) := fun h =>
  have hs : Steps P.env a (a.browser op) := (browser_good op a).steps
  .dull hs ((h.setHost _ (hH h.host) (fun e => hr e (h.server e))).mono (ovf_mono hs)) rfl (t := [_]) rfl (by simpa using hd _) ho

theorem R.emit {a : St} (ev : Ev) (hp : ev.plain) (hd : Ev.dull P.variant (ovf (a.emit ev)) ev) : R P a (a.emit ev) := fun h =>
  have hs : Steps P.env a (a.emit ev) := .plain ev .refl hp
  .dull hs (h.mono (ovf_mono hs)) rfl (t := [_]) rfl (by simpa using hd) (.refl _)

/-! ### The operations of the runtime -/

theorem record_rel (w : St) (x : Sig) (hx : Sig.rec? x = none) : R P w (w.on (·.record x)) := fun h => by
  have hs : Steps P.env w (w.on (·.record x)) := .record x .refl
  have := h.record x (inv_steps hs h.inv)
  rw [hx] at this
  exact .dull hs this (record_eqs w.c x).2.2.2.2.2 (t := []) (by simp [St.on]) (by simp) (by
    show SameObjs w.c.host (w.c.record x).host; rw [(record_eqs w.c x).1]; exact .refl _)

theorem write_rel (x : Nat) (a : Val) (w : St) : R P w (write x a w).2 := by
  intro h
  have hs := (write_good (E := P.env) x a w).steps
  unfold write at hs ⊢
  split
  · exact R.refl w h
  · next hb =>
    split
    · exact R.refl w h
    · next hv =>
      simp only [hb, hv, Bool.false_eq_true, ite_false] at hs
      have hw : WI P.variant (ovf w) none ((w.on fun c => { c with vars := put c.vars x (a, (c.vars x).2 + 1) }).emit (.wrote x)).c :=
        h.calm (Calm.vars w.c _) (inv_steps hs h.inv)
      exact .dull hs (hw.mono (ovf_mono hs)) rfl (t := [.wrote x]) rfl (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) (.refl _)

/-- *update*: the runs in progress stay, and unless it throws, the event `updated` is recorded. -/
theorem update_rel (s : Nat) (w : St) : R P w (update s w).2 ∧ (update s w).2.c.frames = w.c.frames ∧ (update s w).2.c.untracking = w.c.untracking ∧
    (update s w).2.c.host = w.c.host ∧ ∃ r post, (update s w).2.tr = w.tr ++ [.updated w.c s r post] ∧ (w.c.blocked = false → r = .ok .undef) := by
  have hg := callVal_good (E := P.env) (.update s) w
  have hs : Steps P.env w (update s w).2 := hg.steps
  refine ⟨fun h => ?_, hg.frames, hg.untracking, ?_, ?_⟩ <;> unfold update at hs ⊢ <;> split
  · exact .dull (by simpa [*] using hs) (h.mono (ovf_mono (by simpa [*] using hs))) rfl (t := [_]) rfl
      (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) (.refl _)
  · have hs : Steps P.env w ((w.on (·.bump s)).emit (.updated w.c s (.ok .undef) (w.c.bump s))) := by simpa [*] using hs
    exact .dull hs ((h.bump s (inv_steps hs h.inv)).mono (ovf_mono hs)) rfl (t := [_]) rfl
      (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) (.refl _)
  · rfl
  · rfl
  · next hb => exact ⟨_, _, rfl, fun h => by rw [h] at hb; cases hb⟩
  · exact ⟨_, _, rfl, fun _ => rfl⟩

/-! ### The start functions -/

def Ev.isListen : Ev → Prop
  | .hosted _ (.listen _ _) => True
  | .hosted _ .look => True
  | .hosted _ (.setLast _ _) => True
  | _ => False

theorem listens_cons (h : Host Val) (t : Target) (cb : Callback) (l : List (Target × Callback)) :
    listens h ((t, cb) :: l) = listens ((HostOp.listen t cb).apply h) l := rfl

theorem listenAll_exec {E : Env} (L : Lvl) : ∀ (l : List (Target × Callback)) (ids : List Nat) (w : St), ∃ t,
    exec E L (listenAll l ids) w = (.ok (.off (ids ++ ((listens w.c.host l).regs.drop w.c.host.regs.length).map (·.id))),
      ⟨{ w.c with host := listens w.c.host l }, w.tr ++ t⟩) ∧ ∀ ev ∈ t, Ev.isListen ev
  | [], ids, w => ⟨[], by simp [listenAll, exec, listens], by simp⟩
  | (tg, cb) :: l, ids, w => by
    obtain ⟨t, h1, h2⟩ := listenAll_exec (E := E) L l (ids ++ [w.c.host.next]) (w.browser (.listen tg cb))
    refine ⟨.hosted w.c (.listen tg cb) :: t, ?_, by simpa [Ev.isListen] using h2⟩
    unfold listenAll exec
    rw [h1, listens_cons]
    obtain ⟨rs, e, _⟩ := listens_eq l ((HostOp.listen tg cb).apply w.c.host)
    have hh : (w.browser (.listen tg cb)).c.host = (HostOp.listen tg cb).apply w.c.host := rfl
    rw [hh, e]
    simp [HostOp.apply, St.browser, St.on, St.emit, List.drop_append]

theorem start_exec {E : Env} (L : Lvl) (s : Nat) (w : St) : ∃ t h', exec E L (startCode s) w =
      (.ok (.off ((h'.regs.drop w.c.host.regs.length).map (·.id))), ⟨{ w.c with host := h' }, w.tr ++ t⟩) ∧ (∀ ev ∈ t, Ev.isListen ev) ∧
    h' = listens { w.c.host with last := h'.last } (wants s) := by
  have hlast : ∀ l h, (listens h l).last = h.last := fun l h => by obtain ⟨rs, e, _⟩ := listens_eq l h; rw [e]
  unfold startCode
  split
  · obtain ⟨t, h1, h2⟩ := listenAll_exec (E := E) L (wants s) [] ((w.browser .look).browser (.setLast s (w.c.host.props s)))
    refine ⟨.hosted w.c .look :: .hosted (w.browser .look).c (.setLast s (w.c.host.props s)) :: t,
      listens ((HostOp.setLast s (w.c.host.props s)).apply w.c.host) (wants s), ?_, by simpa [Ev.isListen] using h2, ?_⟩
    · unfold exec exec; rw [h1]; simp [St.browser, St.on, St.emit, HostOp.apply]
    · rw [hlast]; rfl
  · obtain ⟨t, h1, h2⟩ := listenAll_exec (E := E) L (wants s) [] w
    exact ⟨t, listens w.c.host (wants s), by rw [h1]; simp, h2, by rw [hlast]⟩

theorem start_owned {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) {s : Nat} (hs : n s = 0) (h' : Host Val)
    (e : h' = listens { h with last := h'.last } (wants s)) : owned h' s = h'.regs.drop h.regs.length := by
  obtain ⟨rs, e', h1, _⟩ := listens_eq (wants s) { h with last := h'.last }
  rw [e'] at e
  have er : h'.regs = h.regs ++ rs := by rw [e]
  have h0 := H.regs s
  simp only [hs, Nat.lt_irrefl, ite_false, List.map_eq_nil_iff] at h0
  rw [er, List.drop_left]
  unfold owned at h0 ⊢
  rw [er, List.filter_append, h0, List.nil_append, List.filter_eq_self]
  intro r hr
  simpa using wants_owner s (r.target, r.cb) (h1 ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem listen_dull (hv : P.variant = .client) {ov : Prop} {ev : Ev} (h : Ev.isListen ev) : Ev.dull P.variant ov ev := by
  unfold Ev.isListen at h
  split at h <;> first | exact h.elim | simp [Ev.dull, Ev.mark, Ev.ctor, EvW, hv]

/-- `Rel` without a dispatch, from a state in which the version of `s` may just have been read. -/
structure Sub (P : Prog) (a b : St) : Prop where
  steps : Steps P.env a b
  wi : WI P.variant (ovf b) none b.c
  shape : shape b.c = shape a.c
  seg : ∃ t, b.tr = a.tr ++ t ∧ ∀ ev ∈ t, Ev.dull P.variant (ovf b) ev
  objs : SameObjs a.c.host b.c.host

theorem Sub.rel {a b : St} (h : Sub P a b) : Rel P a b := by
  obtain ⟨t, e, hd⟩ := h.seg
  exact .dull h.steps h.wi h.shape e hd h.objs

theorem listens_objs (h : Host Val) (l : Nat → Val) (ws : List (Target × Callback)) : SameObjs h (listens { h with last := l } ws) := by
  obtain ⟨rs, e, _⟩ := listens_eq ws { h with last := l }
  rw [e]; exact ⟨rfl, fun _ => rfl⟩

/-- Step 2.c of createSubscriber, for a reaction that depends on [[VersionSource]]. -/
theorem effectFn_sub (n : Nat) (x : Rx) (s : Nat) (w : St) {ex : Option Nat} (h : WI P.variant (ovf w) ex w.c) (hex : ex = none ∨ ex = some s)
    (hv : P.variant = .client) (hd : Dep w.c x s) (ha : Alive w.c x) :
    Sub P w (effectFn P.env (lvl P.env n) x s w).2 ∧ (∀ a, (effectFn P.env (lvl P.env n) x s w).1 = .ok a → 0 < (effectFn P.env (lvl P.env n) x s w).2.c.count s) := by
  have hs := (started_good (E := P.env) (n := n) rfl (lvl_ok n) hv x s w).1.steps
  have hi := inv_steps hs h.inv
  unfold effectFn at hs hi ⊢
  by_cases h0 : w.c.count s = 0
  · simp only [h0, ite_true] at hs hi ⊢
    cases n with
    | zero =>
      simp only [lvl, St.emit, St.on, List.drop_left] at hs hi ⊢
      have ho : ovf ⟨w.c, (w.tr ++ [.overflow]) ++ [.started s [.update s] [.overflow] (.error .overflow)]⟩ := by simp [ovf]
      exact ⟨⟨hs, { h with runs := .inl ho, deps := .inl ho }, rfl, ⟨[.overflow, .started s [.update s] [.overflow] (.error .overflow)],
        by simp, by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]⟩, .refl _⟩, fun a h => by cases h⟩
    | succ n =>
      obtain ⟨t, h', e1, e2, e3⟩ := start_exec (E := P.env) (lvl P.env n) s (w.on ({ · with untracking := true }))
      have e1 : (lvl P.env (n + 1)).call (P.env.start s [.update s]) (w.on ({ · with untracking := true })) = _ := e1
      have hown := start_owned h.host h0 h' e3
      have hst := h.host.start h0 h' e3
      rw [hown] at hst
      rw [e1] at hs hi ⊢
      simp only [St.emit, St.on, List.drop_left] at hs hi ⊢
      have hw := h.attach x s h' (some (.off ((h'.regs.drop w.c.host.regs.length).map (fun r : Reg => r.id)))) (by rw [h0]; exact hst) hd ha hex hv hi
      refine ⟨⟨hs, hw.mono (ovf_mono hs), rfl, ⟨t ++ [_], by rw [← List.append_assoc], ?_⟩, ?_⟩, fun a _ => by simp [Core.attach, Core.setStop, put]⟩
      · intro ev he
        rcases List.mem_append.mp he with he | he
        · exact listen_dull hv (e2 ev he)
        · simp only [List.mem_singleton] at he; subst he; simp [Ev.dull, Ev.mark, Ev.ctor, EvW]
      · show SameObjs w.c.host h'
        rw [e3]; exact listens_objs w.c.host h'.last (wants s)
  · simp only [h0, ite_false] at hs hi ⊢
    have hp : put w.c.stop s (w.c.stop s) = w.c.stop := by funext i; unfold put; split <;> simp_all
    have hc : HostOK w.c.host (put w.c.count s (w.c.count s + 1)) (put w.c.stop s (w.c.stop s)) := by
      rw [hp]; refine h.host.count fun s' => ?_
      unfold put; split
      · next h => subst h; omega
      · exact Iff.rfl
    have he : (({ w.c with host := w.c.host, stop := put w.c.stop s (w.c.stop s) } : Core).attach x s) = w.c.attach x s := by rw [hp]
    have hw := h.attach x s w.c.host (w.c.stop s) hc hd ha hex hv (by rw [he]; exact hi)
    rw [he] at hw
    exact ⟨⟨hs, hw, rfl, ⟨[], by simp [St.on], by simp⟩, .refl _⟩, fun a _ => by simp [St.on, Core.attach, put]⟩

/-- *subscribe*. -/
theorem subscribe_sub (n : Nat) (s : Nat) (w : St) (h : WI P.variant (ovf w) none w.c) :
    Sub P w (subscribe P.env (lvl P.env n) s w).2 ∧
    (P.variant = .client → w.c.active ≠ none → (∃ a, (subscribe P.env (lvl P.env n) s w).1 = .ok a) → 0 < (subscribe P.env (lvl P.env n) s w).2.c.count s) := by
  unfold subscribe
  split
  · next x hv hx =>
    have hs : Steps P.env w (w.on (·.record (.ver s))) := .record _ .refl
    have h1 := h.record (.ver s) (inv_steps hs h.inv)
    have hf : ∃ f fs, w.c.frames = f :: fs ∧ f.rx = x ∧ w.c.untracking = false := by
      unfold Core.active at hx
      cases hu : w.c.untracking <;> simp [hu] at hx
      obtain ⟨f, hf, rfl⟩ := hx
      cases hw : w.c.frames with
      | nil => simp [hw] at hf
      | cons g gs => simp [hw] at hf; subst hf; exact ⟨g, gs, rfl, rfl, rfl⟩
    obtain ⟨f, fs, hf, hfx, hu⟩ := hf
    have hd : Dep (w.c.record (.ver s)) x s := by
      left
      simp only [Core.record, hu, hf, onTop, Core.runs, Bool.false_eq_true, ite_false, List.map_cons]
      refine ⟨_, List.mem_cons_self, ?_, ?_⟩ <;> simp only [Frame.bare, Frame.read] <;> split
      · exact hfx
      · exact hfx
      · assumption
      · simp
    have ha : Alive (w.c.record (.ver s)) x := by
      refine Alive.congr (record_eqs w.c (.ver s)).2.2.2.2.2 ?_
      have := h.alive.2 f.bare (by simp [Core.runs, hf])
      rwa [show f.bare.1 = x from hfx] at this
    obtain ⟨h2, h3⟩ := effectFn_sub (P := P) n x s (w.on (·.record (.ver s))) h1 (.inr rfl) hv hd ha
    obtain ⟨t, e1, e2⟩ := h2.seg
    refine ⟨⟨hs.trans h2.steps, h2.wi, h2.shape.trans (record_eqs w.c (.ver s)).2.2.2.2.2, ⟨t, e1, e2⟩, ?_⟩, fun _ _ ⟨a, ha⟩ => h3 a ha⟩
    have := h2.objs
    rwa [show (w.on (·.record (.ver s))).c.host = w.c.host from (record_eqs w.c (.ver s)).1] at this
  · next hno =>
    refine ⟨⟨.refl, h, rfl, ⟨[], by simp, by simp⟩, .refl _⟩, fun hv ha _ => ?_⟩
    cases hq : w.c.active with
    | none => exact absurd hq ha
    | some x => exact absurd hq (hno x hv)

/-- *subscribe* with its event, as `exec` performs it. -/
theorem subscribed_rel (n : Nat) (s : Nat) (w : St) : R P w ((subscribe P.env (lvl P.env n) s w).2.emit
      (.subscribed w.c s ((subscribe P.env (lvl P.env n) s w).2.tr.drop w.tr.length) (subscribe P.env (lvl P.env n) s w).1 (subscribe P.env (lvl P.env n) s w).2.c)) := by
  intro h
  obtain ⟨h1, h2⟩ := subscribe_good (E := P.env) (n := n) rfl (lvl_ok n) s w
  obtain ⟨h3, h4⟩ := subscribe_sub (P := P) n s w h
  generalize subscribe P.env (lvl P.env n) s w = r at h1 h2 h3 h4 ⊢
  have hs := Steps.subscribed s _ _ .refl h1.steps h1.steps.append h2
  have hm : ovf r.2 → ovf (r.2.emit (.subscribed w.c s (r.2.tr.drop w.tr.length) r.1 r.2.c)) := fun h => List.mem_append_left _ h
  obtain ⟨t, e1, e2⟩ := h3.seg
  refine .dull hs (h3.wi.mono hm) h3.shape (t := t ++ [.subscribed w.c s (r.2.tr.drop w.tr.length) r.1 r.2.c])
    (by simp only [St.emit]; rw [← List.append_assoc]; exact congrArg (· ++ _) e1) ?_ h3.objs
  intro ev he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨a, b, d, e⟩ := e2 ev he; exact ⟨a, b, d, e.mono hm⟩
  · simp only [List.mem_singleton] at he; subst he
    exact ⟨rfl, rfl, by simp, h.mono (ovf_mono hs), h3.wi.mono hm, h4, h3.objs.1⟩

/-! ### Deriveds -/

/-- What holds for the operations at a depth of the call stack. -/
structure LvlR (P : Prog) (L : Lvl) : Prop where
  call : ∀ (u : UCode) w, R P w (L.call (u.code P.variant) w).2
  refresh : ∀ d w, R P w (L.refresh d w)
  connect : ∀ d w, R P w (L.connect d w).2

/-- A run of a reaction: its render effects are destroyed, its code runs, and what it read is committed. -/
theorem run_rel {L : Lvl} (hok : L.OK P.env) (hL : LvlR P L) (x : Rx) (b : Bool) (u : UCode) (w : St) (hr : w.c.running x = false) (ha : Alive w.c x)
    (g : Res → Core → Core)
    (hg : ∀ r (w' : St) f fs, w'.c.frames = f :: fs → f.rx = x → R P w' ((w'.on (g r)).emit (.ended x r))) :
    R P w (((L.call (u.code P.variant) ((w.on (·.dropOwned x)).push x b)).2.on (g (L.call (u.code P.variant) ((w.on (·.dropOwned x)).push x b)).1)).emit
      (.ended x (L.call (u.code P.variant) ((w.on (·.dropOwned x)).push x b)).1)) := by
  intro h
  have he : ∀ e, x = .eff e → e < w.c.effs.length := by
    rintro e rfl
    obtain ⟨_, hb⟩ := ha
    simpa [shape] using (List.getElem?_eq_some_iff.mp hb).1
  have hs := push_steps (E := P.env) x b hr he
  have h1 : Rel P w ((w.on (·.dropOwned x)).push x b) :=
    .dull hs ((h.push x b ha (inv_steps hs h.inv)).mono (ovf_mono hs)) rfl (t := [.began x]) rfl
      (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) (.refl _)
  have h2 := h1.trans (hL.call u _ h1.wi)
  obtain ⟨f, hf, h3, _⟩ := (hok.call (u.code P.variant) ((w.on (·.dropOwned x)).push x b)).same.cons _ _ rfl
  exact h2.trans (hg _ _ f _ hf h3 h2.wi)

theorem settle_rel (w : St) : R P w (w.on (·.settle P.env)) := .calm _ (Quiet.settle _ _) (Calm.settle _ _)

theorem commitDer_rel (d : Nat) (r : Res) (u : Bool) (w : St) (f : Frame) (fs : List Frame) (hf : w.c.frames = f :: fs) (hx : f.rx = .der d) :
    R P w ((w.on (·.commitDer d r u)).emit (.ended (.der d) r)) := by
  intro h
  have hs : Steps P.env w _ := .commitDer d r u .refl hf hx
  refine .dull hs ((h.commitDer d r u hf hx (inv_steps hs h.inv)).mono (ovf_mono hs)) ?_ (t := [_]) rfl (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) ?_
  · simp [St.on, St.emit, Core.commitDer, hf, shape]
  · simp only [St.on, St.emit, Core.commitDer, hf]; exact .refl _

theorem commitEff_rel (e : Nat) (r : Res) (u : Bool) (w : St) (f : Frame) (fs : List Frame) (hf : w.c.frames = f :: fs) (hx : f.rx = .eff e) :
    R P w ((w.on (·.commitEff e u)).emit (.ended (.eff e) r)) := by
  intro h
  have hs : Steps P.env w _ := .commitEff e r u .refl hf hx
  refine .dull hs ((h.commitEff e u hf hx (inv_steps hs h.inv)).mono (ovf_mono hs)) ?_ (t := [_]) rfl (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) ?_
  · unfold shape
    refine List.ext_getElem? fun i => ?_
    simp only [St.on, St.emit, Core.commitEff, hf, List.getElem?_map, List.getElem?_modify]
    by_cases hi : e = i <;> cases w.c.effs[i]? <;> simp [hi]
  · simp only [St.on, St.emit, Core.commitEff, hf]; exact .refl _

theorem evaluate_rel {L : Lvl} (hok : L.OK P.env) (hL : LvlR P L) (d : Nat) (w : St) (hr : w.c.running (.der d) = false) :
    R P w (evaluate P.env L d w) :=
  (run_rel hok hL (.der d) (P.der d).1 (P.der d).2 w hr trivial (fun r c => c.commitDer d r w.c.untracking)
    (fun r w' f fs h1 h2 => commitDer_rel d r _ w' f fs h1 h2)).trans (settle_rel _)

theorem bring_rel {L : Lvl} (hL : LvlR P L) (x : Sig) (w : St) : R P w (bring L x w) := by
  unfold bring; split
  · exact hL.refresh _ w
  · exact .refl w

theorem checkDeps_rel {L : Lvl} (hL : LvlR P L) : ∀ l w, R P w (checkDeps L l w).2
  | [], w => .refl w
  | (x, u) :: l, w => by
    unfold checkDeps; split
    · exact (bring_rel hL x w).trans (checkDeps_rel hL l _)
    · exact bring_rel hL x w

theorem refresh_rel {L : Lvl} (hok : L.OK P.env) (hL : LvlR P L) (d : Nat) (w : St) : R P w (refresh P.env L d w) := by
  unfold refresh
  split
  · exact .refl w
  · next h =>
    have h : w.c.running (.der d) = false := by simpa using h
    split
    · exact evaluate_rel hok hL d w h
    · have hd := checkDeps_rel hL (w.c.ders d).deps w
      dsimp only
      split
      · exact hd.trans (evaluate_rel hok hL d _ ((running_congr (checkDeps_good hok (w.c.ders d).deps w).frames _).trans h))
      · exact hd

theorem Sub.trans {a b d : St} (h1 : Sub P a b) (h2 : Sub P b d) : Sub P a d := by
  obtain ⟨t, e, hd⟩ := h1.seg
  obtain ⟨t', e', hd'⟩ := h2.seg
  refine ⟨h1.steps.trans h2.steps, h2.wi, h2.shape.trans h1.shape, ⟨t ++ t', by rw [e', e, List.append_assoc], fun ev he => ?_⟩,
    ⟨h2.objs.1.trans h1.objs.1, fun l => (h2.objs.2 l).trans (h1.objs.2 l)⟩⟩
  rcases List.mem_append.mp he with he | he
  · obtain ⟨a, b, d, e⟩ := hd ev he; exact ⟨a, b, d, e.mono (ovf_mono h2.steps)⟩
  · exact hd' ev he

/-- ResumeOwnedEffects: the suspended render effects of a derived run again. -/
theorem resume_rel (n : Nat) (hv : P.variant = .client) (d : Nat) : ∀ (l : List Nat) (w : St), WI P.variant (ovf w) none w.c →
    (∀ s ∈ l, Dep w.c (.der d) s) → Sub P w (each (effectFn P.env (lvl P.env n) (.der d)) l w).2
  | [], w, h, _ => ⟨.refl, h, rfl, ⟨[], by simp [each], by simp⟩, .refl _⟩
  | s :: l, w, h, hl => by
    have h1 := (effectFn_sub (P := P) n (.der d) s w h (.inl rfl) hv (hl s List.mem_cons_self) trivial).1
    have hg := (started_good (E := P.env) (n := n) rfl (lvl_ok n) hv (.der d) s w).1
    have hd : (effectFn P.env (lvl P.env n) (.der d) s w).2.c.ders = w.c.ders := by
      unfold effectFn
      split
      · cases n with
        | zero => rfl
        | succ n =>
          obtain ⟨t, h', e1, _⟩ := start_exec (E := P.env) (lvl P.env n) s (w.on ({ · with untracking := true }))
          have e1 : (lvl P.env (n + 1)).call (P.env.start s [.update s]) (w.on ({ · with untracking := true })) = _ := e1
          rw [e1]; rfl
      · rfl
    unfold each
    split
    · next a w1 heq =>
      rw [heq] at h1 hg hd
      have hf : w1.c.frames = w.c.frames := hg.frames
      have hd : w1.c.ders = w.c.ders := hd
      refine h1.trans (resume_rel n hv d l _ h1.wi (fun s hs => ?_))
      have := hl s (List.mem_cons_of_mem _ hs)
      unfold Dep at this ⊢
      simp only [Core.runs, Core.depsOf, running_congr hf, hf, hd] at this ⊢
      exact this
    · next heq => rw [heq] at h1; exact h1

theorem each_rel {α : Type} (g : α → Act) (h : ∀ a w, R P w (g a w).2) : ∀ l w, R P w (each g l w).2
  | [], w => .refl w
  | a :: l, w => by
    unfold each
    have := h a w
    split
    · next heq => rw [heq] at this; exact this.trans (each_rel g h l _)
    · next heq => rw [heq] at this; exact this

theorem connect_rel (n : Nat) (hL : LvlR P (lvl P.env n)) (d : Nat) (w : St) :
    R P w (connect P.env (lvl P.env n) d w).2 := by
  intro h
  unfold connect
  split
  · exact R.refl w h
  · next hv =>
    have hv : P.variant = .client := by
      have hv : ¬ P.variant = .server := hv
      cases h : P.variant <;> simp_all
    dsimp only
    have hq : Quiet w.c { (w.c.setConn d true) with susp := w.c.susp.filter (·.1 ≠ d) } := (Quiet.setConn _ _ _).trans (Quiet.susp _ _)
    have hc : Calm w.c { (w.c.setConn d true) with susp := w.c.susp.filter (·.1 ≠ d) } :=
      { Calm.setConn w.c d true with susp := fun p hp => .inl (List.mem_filter.mp hp).1, deps := hq.depsOf }
    have h0 : Rel P w (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }) := R.calm _ hq hc h
    have hdeps : ∀ s ∈ (w.c.susp.filter (·.1 = d)).map (·.2), Dep (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }).c (.der d) s := by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      have h2 : p.1 = d := by simpa using h2
      have := hc.dep (h.susp p h1)
      rw [h2] at this; exact this
    have h1 := resume_rel n hv d _ (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }) h0.wi hdeps
    split
    · next heq => rw [heq] at h1; exact h0.trans h1.rel
    · next w2 heq =>
      rw [heq] at h1
      refine (h0.trans h1.rel).trans (each_rel _ (fun a w => ?_) _ _ h1.wi)
      split
      · exact .refl w
      · exact hL.connect a w

theorem getDerived_rel {L : Lvl} (hL : LvlR P L) (d : Nat) (w : St) : R P w (getDerived L d w).2 := by
  have hrec : ∀ w : St, R P w (w.on (·.record (.der d))) := fun w => record_rel w _ rfl
  unfold getDerived
  split
  · exact hrec w
  · dsimp only
    have h0 : R P w (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) := by
      split
      · exact .calm _ ((Quiet.note _ _).trans (Quiet.setConn _ _ _)) ((Calm.note _ _).trans (Calm.setConn _ _ _))
      · exact .calm _ (Quiet.note _ _) (Calm.note _ _)
    generalize (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) = w1 at h0
    have h1 := h0.trans (hL.refresh d w1)
    generalize L.refresh d w1 = w2 at h1
    have h2 : ∀ b : Bool, R P w (if b = true then L.connect d w2 else (.ok .undef, w2)).2 := by
      intro b
      split
      · exact h1.trans (hL.connect d w2)
      · exact h1
    have h3 := (h2 (w.c.readerConnected && !(w.c.ders d).conn && (w.c.ders d).val.isSome)).trans (hrec _)
    split <;> exact h3

/-! ### The browser -/

theorem paired_one (a : Caller) (t : List Ev) (h : t.filterMap Ev.mark = a.marks P.variant) : Paired P.variant t := ⟨[a], by simpa using h⟩

/-- The descriptions of the objects do not change when a list is added: the lists of the objects are older. -/
theorem descs_add {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) (m : List Nat) :
    h.objs.map (desc ((HostOp.matchMedia m).apply h)) = descs h := by
  refine List.map_congr_left fun o ho => ?_
  cases o with
  | own a => rfl
  | list l =>
    have : l < h.lists.length := H.objs.2 l (List.mem_filterMap.mpr ⟨_, ho, rfl⟩)
    simp [desc, HostOp.apply, List.getElem?_append_left this]

theorem no_fire {a b : St} {t : List Ev} (h : ∀ ev ∈ t, ∀ pre tgt, ev ≠ .hosted pre (.fire tgt)) : FireOK P a b t :=
  fun t1 pre tgt t2 e => absurd rfl (h (.hosted pre (.fire tgt)) (by rw [e]; simp) pre tgt)

theorem look_eq (w : St) : w.browser .look = w.emit (.hosted w.c .look) := rfl

/-- WatchResolution, in a browser. -/
theorem watch_rel {E : Env} (L : Lvl) (hv : P.variant = .client) (w : St) : ∃ w1, (∀ k, exec E L (watchCode k) w = exec E L k w1) ∧ R P w w1 ∧
    w1.c.frames = w.c.frames ∧ w1.c.untracking = w.c.untracking ∧ (∃ t, w1.tr = w.tr ++ t ∧ ∀ z, .began z ∉ t) ∧ w.c.host.next ≤ w1.c.host.next ∧
    ∀ i, i < w.c.host.next → (∀ r ∈ w.c.host.regs, r.id = i → r.cb = .resolution) → ∀ r ∈ w1.c.host.regs, r.id = i → r.cb = .resolution := by
  let w1 := (((w.browser .look).browser (.watch (w.c.host.props 9))).browser (.matchMedia (resolutionQuery (w.c.host.props 9)))).browser
    (.listen (.list w.c.host.lists.length) .resolution)
  have hs : Steps P.env w w1 := (((browser_good _ _).trans (browser_good _ _)).trans (browser_good _ _)).trans (browser_good _ _) |>.steps
  have htr : ∃ p1 p2 p3 p4, w1.tr = w.tr ++ [.hosted p1 .look, .hosted p2 (.watch (w.c.host.props 9)),
      .hosted p3 (.matchMedia (resolutionQuery (w.c.host.props 9))), .hosted p4 (.listen (.list w.c.host.lists.length) .resolution)] :=
    ⟨_, _, _, _, by simp [w1, St.browser, St.on, St.emit]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  refine ⟨w1, fun k => rfl, fun h => ⟨hs, ?_, fun _ _ h => h, ?_⟩, rfl, rfl, ?_, Nat.le_succ _, ?_⟩
  · exact (h.setHost _ (h.host.watch (resolutionQuery (w.c.host.props 9))) (fun e => by rw [hv] at e; cases e)).mono (ovf_mono hs)
  · obtain ⟨p1, p2, p3, p4, e⟩ := htr
    refine ⟨_, e, paired_one (.watch (w.c.host.props 9)) _ rfl, by simp [EvW, hv], no_fire (by simp), ?_⟩
    simp only [Ev.ctor, List.filterMap_cons, List.filterMap_nil, List.map_nil, List.append_nil]
    exact descs_add h.host _
  · obtain ⟨p1, p2, p3, p4, e⟩ := htr; exact ⟨_, e, by simp⟩
  · intro i hi hr r hr' e
    rcases List.mem_append.mp (show r ∈ w.c.host.regs ++ _ from hr') with h | h
    · exact hr r h e
    · simp only [List.mem_singleton] at h; subst h; rfl

/-- The constructor of `MediaQuery`. -/
theorem construct_rel {E : Env} (L : Lvl) (q : List Nat) (fb : Val) (w : St) : ∃ w1, (∀ k, exec E L (constructCode P.variant q fb k) w =
      exec E L (k (.ok (.num w.c.host.objs.length))) w1) ∧ R P w w1 := by
  cases hv : P.variant with
  | client =>
    let w1 := ((w.browser (.construct q fb)).browser (.matchMedia (normalize q))).browser (.object (.list w.c.host.lists.length))
    have hs : Steps P.env w w1 := ((browser_good _ _).trans (browser_good _ _)).trans (browser_good _ _) |>.steps
    refine ⟨w1, fun k => rfl, fun h => ⟨hs, ?_, fun _ _ h => h, ?_⟩⟩
    · exact (h.setHost _ (h.host.construct (normalize q)) (fun e => by rw [hv] at e; cases e)).mono (ovf_mono hs)
    · refine ⟨[.hosted _ (.construct q fb), .hosted _ (.matchMedia (normalize q)), .hosted _ (.object (.list w.c.host.lists.length))],
        by simp [w1, St.browser, St.on, St.emit]; exact ⟨rfl, rfl, rfl⟩, paired_one (.construct q fb) _ (by simp [Ev.mark, Caller.marks, hv]),
        by simp [EvW, hv], no_fire (by simp), ?_⟩
      have := descs_add h.host (normalize q)
      simp only [Ev.ctor, List.filterMap_cons, List.filterMap_nil, List.map_nil, List.map_cons, expected, hv]
      show (w.c.host.objs ++ [_]).map (desc ((HostOp.matchMedia (normalize q)).apply w.c.host)) = _
      rw [List.map_append, this]
      simp [desc, HostOp.apply]
  | server =>
    let w1 := (w.browser (.construct q fb)).browser (.object (.own (ownCurrent fb)))
    have hs : Steps P.env w w1 := (browser_good _ _).trans (browser_good _ _) |>.steps
    refine ⟨w1, fun k => rfl, fun h => ⟨hs, ?_, fun _ _ h => h, ?_⟩⟩
    · exact (h.setHost _ (h.host.own (ownCurrent fb)) h.server).mono (ovf_mono hs)
    · refine ⟨[.hosted _ (.construct q fb), .hosted _ (.object (.own (ownCurrent fb)))],
        by simp [w1, St.browser, St.on, St.emit]; exact ⟨rfl, rfl⟩, paired_one (.construct q fb) _ (by simp [Ev.mark, Caller.marks, hv]),
        by simp [EvW, hv], no_fire (by simp), ?_⟩
      simp only [Ev.ctor, List.filterMap_cons, List.filterMap_nil, List.map_nil, List.map_cons, expected, hv]
      show (w.c.host.objs ++ [_]).map (desc w.c.host) = _
      rw [List.map_append]; rfl

/-- What the calls of the callbacks of a dispatched event leave as it is, and what they do. -/
structure Invoked (P : Prog) (rs : List Reg) (w w1 : St) : Prop where
  rel : R P w w1
  frames : w1.c.frames = w.c.frames
  untracking : w1.c.untracking = w.c.untracking
  seg : ∃ t, w1.tr = w.tr ++ t ∧ (∀ z, .began z ∉ t) ∧ (w.c.blocked = false → ∀ r ∈ rs, ∀ s, r.cb = .update s →
    ∃ x pre' post' y, t = x ++ .updated pre' s (.ok .undef) post' :: y)
  next : w.c.host.next ≤ w1.c.host.next
  ids : ∀ i, i < w.c.host.next → (∀ r ∈ w.c.host.regs, r.id = i → r.cb = .resolution) → ∀ r ∈ w1.c.host.regs, r.id = i → r.cb = .resolution

theorem blocked_congr {c c' : Core} (h1 : c'.frames = c.frames) (h2 : c'.untracking = c.untracking) : c'.blocked = c.blocked := by
  unfold Core.blocked; rw [h1, h2]

theorem Invoked.trans {rs rs' : List Reg} {a b d : St} (h1 : Invoked P rs a b) (h2 : Invoked P rs' b d) : Invoked P (rs ++ rs') a d := by
  obtain ⟨t, e, n, u⟩ := h1.seg
  obtain ⟨t', e', n', u'⟩ := h2.seg
  refine ⟨h1.rel.trans h2.rel, h2.frames.trans h1.frames, h2.untracking.trans h1.untracking, ⟨t ++ t', by rw [e', e, List.append_assoc], ?_, ?_⟩,
    Nat.le_trans h1.next h2.next, fun i hi hr => h2.ids i (Nat.lt_of_lt_of_le hi h1.next) (h1.ids i hi hr)⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact n z hz
    · exact n' z hz
  · intro hb r hr s hs
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨x, p1, p2, y, h⟩ := u hb r hr s hs
      exact ⟨x, p1, p2, y ++ t', by rw [h]; exact List.append_assoc x _ t'⟩
    · obtain ⟨x, p1, p2, y, h⟩ := u' ((blocked_congr h1.frames h1.untracking).trans hb) r hr s hs
      exact ⟨t ++ x, p1, p2, y, by rw [h, List.append_assoc]⟩

/-- A step with one event that is no `updated`. -/
theorem Invoked.simple {w w1 : St} (h : R P w w1) (h1 : w1.c.frames = w.c.frames) (h2 : w1.c.untracking = w.c.untracking) (h3 : ∃ t, w1.tr = w.tr ++ t ∧ ∀ z, .began z ∉ t)
    (h4 : w.c.host.next ≤ w1.c.host.next) (h5 : ∀ i, i < w.c.host.next → (∀ r ∈ w.c.host.regs, r.id = i → r.cb = .resolution) →
      ∀ r ∈ w1.c.host.regs, r.id = i → r.cb = .resolution) : Invoked P [] w w1 := by
  obtain ⟨t, e, n⟩ := h3
  exact ⟨h, h1, h2, ⟨t, e, n, fun _ r hr => by cases hr⟩, h4, h5⟩

theorem look_rel (w : St) : R P w (w.browser .look) := .browser .look (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) (.refl _) id (fun _ h => h)

theorem invoked_look (w : St) : Invoked P [] w (w.browser .look) :=
  .simple (look_rel w) rfl rfl ⟨[_], rfl, by simp⟩ (Nat.le_refl _) (fun _ _ h => h)

theorem invoked_update (s : Nat) (w : St) (r : Reg) (hr : ∀ s', r.cb = .update s' → s' = s) : Invoked P [r] w (update s w).2 := by
  obtain ⟨h1, h2, h3, h4, res, post, h5, h6⟩ := update_rel (P := P) s w
  refine ⟨h1, h2, h3, ⟨_, h5, by simp, fun hb r' hr' s' hs => ?_⟩, by rw [h4]; exact Nat.le_refl _, fun _ _ h => by rw [h4]; exact h⟩
  simp only [List.mem_singleton] at hr'; subst hr'
  rw [hr s' hs, h6 hb]
  exact ⟨[], _, _, [], rfl⟩

theorem setLast_rel (s : Nat) (a : Val) (w : St) : R P w (w.browser (.setLast s a)) :=
  .browser _ (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) ⟨rfl, fun _ => rfl⟩ (fun h => h.congr rfl (Nat.le_refl _) rfl (Nat.le_refl _)) (fun _ h => h)

theorem Invoked.other {r : Reg} {w w1 : St} (h : Invoked P [] w w1) (hn : ∀ s, r.cb ≠ .update s) : Invoked P [r] w w1 := by
  obtain ⟨t, e, n, _⟩ := h.seg
  refine { h with seg := ⟨t, e, n, fun _ r' hr s hs => ?_⟩ }
  simp only [List.mem_singleton] at hr; subst hr
  exact absurd hs (hn s)

/-- A call of one callback. -/
theorem invoke_exec {E : Env} (L : Lvl) (hv : P.variant = .client) (r : Reg) (w : St)
    (hr : r.cb = .resolution → r.id < w.c.host.next ∧ ∀ r' ∈ w.c.host.regs, r'.id = r.id → r'.cb = .resolution) :
    ∃ w1, (∀ k, exec E L (invoke r k) w = exec E L k w1) ∧ Invoked P [r] w w1 := by
  unfold invoke
  cases hc : r.cb with
  | update s => exact ⟨(update s w).2, fun k => rfl, invoked_update s w r (fun s' h => by rw [hc] at h; cases h; rfl)⟩
  | check s =>
    by_cases he : w.c.host.props s = w.c.host.last s
    · refine ⟨w.browser .look, fun k => by simp only [exec, he, ite_true], ?_⟩
      exact (invoked_look w).other (fun s' h => by rw [hc] at h; cases h)
    · refine ⟨(update s ((w.browser .look).browser (.setLast s (w.c.host.props s)))).2, fun k => by simp only [exec, he, ite_false, callVal], ?_⟩
      have h2 : Invoked P [] (w.browser .look) ((w.browser .look).browser (.setLast s (w.c.host.props s))) :=
        .simple (setLast_rel _ _ _) rfl rfl ⟨[_], rfl, by simp⟩ (Nat.le_refl _) (fun _ _ h => h)
      exact ((invoked_look w).trans h2).trans (invoked_update s _ r (fun s' h => by rw [hc] at h; cases h))
  | resolution =>
    obtain ⟨hid, hreg⟩ := hr hc
    have nilr : ∀ {w w1 : St}, Invoked P [] w w1 → Invoked P [r] w w1 := fun h => h.other (fun s h => by rw [hc] at h; cases h)
    have hg := write_good (E := P.env) 0 (w.c.host.props 9) (w.browser .look)
    have hhost : (write 0 (w.c.host.props 9) (w.browser .look)).2.c.host = w.c.host := by
      unfold write; split
      · rfl
      · split <;> rfl
    have hev : ∃ t, (write 0 (w.c.host.props 9) (w.browser .look)).2.tr = (w.browser .look).tr ++ t ∧ ∀ z, .began z ∉ t := by
      unfold write; split
      · exact ⟨[], by simp, by simp⟩
      · split
        · exact ⟨[], by simp, by simp⟩
        · exact ⟨[.wrote 0], rfl, by simp⟩
    have h1 : Invoked P [] w (write 0 (w.c.host.props 9) (w.browser .look)).2 := by
      have h2 : Invoked P [] (w.browser .look) (write 0 (w.c.host.props 9) (w.browser .look)).2 :=
        .simple (write_rel _ _ _) hg.frames hg.untracking hev (by rw [hhost]; exact Nat.le_refl _) (fun _ _ h => by rw [hhost]; exact h)
      exact (invoked_look w).trans h2
    cases hw : (write 0 (w.c.host.props 9) (w.browser .look)).1 with
    | error e => exact ⟨_, fun k => by simp only [exec, hw], nilr h1⟩
    | ok a =>
      have hwe : ∀ k, exec E L (.host .look fun h => .write 0 (h.props 9) fun
          | .error _ => k
          | .ok _ => .call (.off [r.id]) fun _ => watchCode k) w =
          exec E L (watchCode k) ((write 0 (w.c.host.props 9) (w.browser .look)).2.browser (.remove [r.id])) := fun k => by
        simp only [exec, hw, callVal]
      generalize (write 0 (w.c.host.props 9) (w.browser .look)).2 = w2 at h1 hhost hwe
      have h2 : Invoked P [] w2 (w2.browser (.remove [r.id])) := by
        refine .simple (.browser _ (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) ⟨rfl, fun _ => rfl⟩
          (fun h => h.unwatch r.id (by rw [hhost]; exact hreg)) (fun _ h => ?_)) rfl rfl ⟨[_], rfl, by simp⟩ (Nat.le_refl _) (fun i _ h r' hr' => ?_)
        · simp [HostOp.apply, h]
        · exact h r' (List.mem_filter.mp hr').1
      obtain ⟨w3, h3, h4, h5, h6, h7, h8, h9⟩ := watch_rel (E := E) L hv (w2.browser (.remove [r.id]))
      exact ⟨w3, fun k => (hwe k).trans (h3 k), nilr ((h1.trans h2).trans (.simple h4 h5 h6 h7 h8 h9))⟩

/-- The calls of all callbacks. -/
theorem invokeAll_exec {E : Env} (L : Lvl) (hv : P.variant = .client) : ∀ (rs : List Reg) (w : St),
    (∀ r ∈ rs, r.cb = .resolution → r.id < w.c.host.next ∧ ∀ r' ∈ w.c.host.regs, r'.id = r.id → r'.cb = .resolution) →
    ∃ w1, (∀ k, exec E L (rs.foldr invoke k) w = exec E L k w1) ∧ Invoked P rs w w1
  | [], w, _ => ⟨w, fun _ => rfl, .simple (.refl w) rfl rfl ⟨[], by simp, by simp⟩ (Nat.le_refl _) (fun _ _ h => h)⟩
  | r :: rs, w, hr => by
    obtain ⟨w1, h1, h2⟩ := invoke_exec (E := E) L hv r w (hr r List.mem_cons_self)
    obtain ⟨w2, h3, h4⟩ := invokeAll_exec (E := E) L hv rs w1 (fun r' hr' hc => by
      obtain ⟨a, b⟩ := hr r' (List.mem_cons_of_mem _ hr') hc
      exact ⟨Nat.lt_of_lt_of_le a h2.next, h2.ids _ a b⟩)
    exact ⟨w2, fun k => by rw [List.foldr_cons, h1, h3], h2.trans h4⟩

theorem same_id {l : List Reg} (h : (l.map (·.id)).Nodup) {r r' : Reg} (h1 : r ∈ l) (h2 : r' ∈ l) (e : r'.id = r.id) : r' = r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h2
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1
  have := (List.Nodup.getElem_inj h (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e)
  subst this; rfl

/-- The dispatch of an event. -/
theorem fire_rel {E : Env} (L : Lvl) (tgt : Target) (w : St) (hw : WI P.variant (ovf w) none w.c) :
    ∃ w1, (∀ k, exec E L (fireCode tgt k) w = exec E L k w1) ∧ Rel P w w1 := by
  have hs : Steps P.env w (w.browser (.fire tgt)) := (browser_good _ _).steps
  have h0 : WI P.variant (ovf (w.browser (.fire tgt))) none (w.browser (.fire tgt)).c := hw.mono (ovf_mono hs)
  have key : ∃ w1, (∀ k, exec E L ((w.c.host.regs.filter (·.target = tgt)).foldr invoke k) ((w.browser (.fire tgt)).on ({ · with untracking := true })) = exec E L k w1) ∧
      Invoked P (w.c.host.regs.filter (·.target = tgt)) ((w.browser (.fire tgt)).on ({ · with untracking := true })) w1 := by
    cases hv : P.variant with
    | client =>
      refine invokeAll_exec (E := E) L hv _ _ (fun r hr hc => ?_)
      have hr := (List.mem_filter.mp hr).1
      exact ⟨hw.host.fresh r hr, fun r' hr' e => by rw [same_id hw.host.nodup hr hr' e]; exact hc⟩
    | server =>
      rw [hw.server hv]
      exact ⟨_, fun _ => rfl, .simple (.refl _) rfl rfl ⟨[], by simp, by simp⟩ (Nat.le_refl _) (fun _ _ h => h)⟩
  obtain ⟨w1, h1, h2⟩ := key
  have hb : ((w.browser (.fire tgt)).on ({ · with untracking := true })).c.blocked = false := by
    unfold Core.blocked; split <;> rfl
  have h3 := (((R.calm (P := P) (a := w.browser (.fire tgt)) ({ · with untracking := true }) (Quiet.untracking _ _) (Calm.untracking _ _)).trans h2.rel).trans
    (R.calm (P := P) ({ · with untracking := w.c.untracking }) (Quiet.untracking _ _) (Calm.untracking _ _))) h0
  refine ⟨w1.on ({ · with untracking := w.c.untracking }), fun k => ?_, ⟨hs.trans h3.steps, h3.wi, h3.alive, ?_⟩⟩
  · have h4 := h1 (.ret .undef)
    simp only [fireCode, exec]
    exact congrArg (fun r : Res × St => exec E L k (r.2.on ({ · with untracking := w.c.untracking }))) h4
  obtain ⟨t, e, p, ev, f, o⟩ := h3.seg
  obtain ⟨t', e', n, u⟩ := h2.seg
  have : t' = t := List.append_cancel_left (e'.symm.trans e)
  subst this
  refine ⟨.hosted w.c (.fire tgt) :: t', by rw [e]; simp [St.browser, St.on, St.emit], p, ?_, ?_, o⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · trivial
    · exact ev x hx
  · intro t1 pre tgt' t2 h
    cases t1 with
    | nil =>
      cases h
      refine ⟨⟨w, .refl, hs.trans h3.steps, rfl, by simp⟩, h0.mono (ovf_mono h3.steps), fun r hr ht s hs => ?_⟩
      obtain ⟨x, p1, p2, y, e1⟩ := u hb r (List.mem_filter.mpr ⟨hr, by simpa using ht⟩) s hs
      exact ⟨x, p1, p2, y, e1, fun z hz => n z (by rw [e1]; exact List.mem_append_left _ hz)⟩
    | cons ev t1 =>
      cases h
      obtain ⟨⟨m, m1, m2, m3, m4⟩, f2, f3⟩ := f t1 pre tgt' t2 rfl
      exact ⟨⟨m, hs.trans m1, m2, m3, by rw [m4]; simp [St.browser, St.on, St.emit]⟩, f2, f3⟩

/-! ### User code -/

theorem getter_rel (n s : Nat) (read : Host Val → Val) (k : Res → Code) (hk : ∀ r w, R P w (exec P.env (lvl P.env n) (k r) w).2) (w : St) :
    R P w (exec P.env (lvl P.env n) (getter s read k) w).2 := by
  have h1 := subscribed_rel (P := P) n s w
  show R P w (exec P.env (lvl P.env n) (match (subscribe P.env (lvl P.env n) s w).1 with
    | .error e => k (.error e)
    | .ok _ => .host .look fun h => k (.ok (read h))) _).2
  split
  · exact h1.trans (hk _ _)
  · exact (h1.trans (look_rel _)).trans (hk _ _)

theorem current_rel (n : Nat) (r : Ref) (k : Res → Code) (hk : ∀ r w, R P w (exec P.env (lvl P.env n) (k r) w).2) (w : St) :
    R P w (exec P.env (lvl P.env n) (currentCode P.variant r k) w).2 := by
  unfold currentCode
  dsimp only
  split
  · exact ((record_rel w (.st 0) rfl).trans (look_rel _)).trans (hk _ _)
  · exact getter_rel n _ _ k hk w
  · refine (look_rel w).trans ?_
    show R P _ (exec P.env (lvl P.env n) (match w.c.host.objs[_]? with
      | none => k (.error .typeError)
      | some (Obj.own v) => k (.ok v)
      | some (Obj.list l) => getter (mqRecord l) (matchesOf l) k) _).2
    split
    · exact hk _ _
    · exact hk _ _
    · exact getter_rel n _ _ k hk _

theorem exec_rel (n : Nat) (hL : LvlR P (lvl P.env n)) : ∀ (u : UCode) (w : St), R P w (exec P.env (lvl P.env n) (u.code P.variant) w).2 := by
  intro u
  induction u with
  | ret a => exact fun w => .refl w
  | throw e => exact fun w => .refl w
  | state x k ih => exact fun w => (record_rel w (.st (x + 1)) rfl).trans (ih _ _)
  | write x a k ih => exact fun w => (write_rel (x + 1) a w).trans (ih _ _)
  | derived d k ih => exact fun w => (getDerived_rel hL d w).trans (ih _ _)
  | ext x k ih => exact fun w => ih _ w
  | assign x a k ih => exact fun w => (R.calm (P := P) (a := w) _ (Quiet.exts w.c x a) (Calm.exts _ _)).trans (ih _)
  | untrack b k ihb ih =>
    exact fun w => (((R.calm (P := P) (a := w) ({ · with untracking := true }) (Quiet.untracking _ _) (Calm.untracking _ _)).trans (ihb _)).trans
      (R.calm ({ · with untracking := w.c.untracking }) (Quiet.untracking _ _) (Calm.untracking _ _))).trans (ih _ _)
  | construct q fb k ih =>
    intro w
    obtain ⟨w1, h1, h2⟩ := construct_rel (P := P) (E := P.env) (lvl P.env n) q fb w
    unfold UCode.code
    rw [h1]
    exact h2.trans (ih _ _)
  | current r k ih => exact fun w => current_rel n r _ ih w
  | setProp e a k ih =>
    exact fun w => (R.browser (P := P) (a := w) (.setProp e.row a) (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) ⟨rfl, fun _ => rfl⟩
      (fun h => h.congr rfl (Nat.le_refl _) rfl (Nat.le_refl _)) (fun _ h => h)).trans (ih _)
  | setMatches l b k ih =>
    refine fun w => (R.browser (P := P) (a := w) (.setMatches l b) (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) ⟨rfl, fun i => ?_⟩
      (fun h => h.congr rfl (Nat.le_refl _) rfl (by simp [HostOp.apply])) (fun _ h => h)).trans (ih _)
    simp only [HostOp.apply, List.getElem?_modify]
    by_cases h : l = i <;> cases w.c.host.lists[i]? <;> simp [h]
  | fire t k ih =>
    intro w h
    obtain ⟨w1, h1, h2⟩ := fire_rel (P := P) (E := P.env) (lvl P.env n) t w h
    unfold UCode.code
    rw [h1]
    exact h2.trans (ih _ h2.wi)

theorem overflow_rel (w : St) : R P w (w.emit .overflow) := .emit _ trivial (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW])

theorem lvl_rel : ∀ n, LvlR P (lvl P.env n)
  | 0 => ⟨fun _ w => overflow_rel w, fun _ w => overflow_rel w, fun _ w => overflow_rel w⟩
  | n + 1 => ⟨exec_rel n (lvl_rel n), refresh_rel (lvl_ok n) (lvl_rel n), connect_rel n (lvl_rel n)⟩

/-! ### Effects, tasks, flushes, programs -/

theorem runEff_rel (e : Nat) (b : Code) (w : St) (hr : w.c.running (.eff e) = false) (ha : (shape w.c)[e]? = some (b, true)) :
    R P w (runEff P.env e b w) := by
  intro h
  obtain ⟨u, rfl⟩ := h.bodies _ (List.mem_of_getElem? ha)
  exact ((run_rel (lvl_ok P.env.depth) (lvl_rel P.env.depth) (.eff e) true u w hr ⟨_, ha⟩ (fun _ c => c.commitEff e w.c.untracking)
    (fun r w' f fs h1 h2 => commitEff_rel e r _ w' f fs h1 h2)).trans (settle_rel _)) h



theorem visit_rel (e : Nat) (w : St) (hf : w.c.frames = []) : R P w (visit P.env w e) := by
  unfold visit
  split
  · exact .refl w
  · next x hx =>
    split
    · next ha =>
      have hsh : (shape w.c)[e]? = some (x.body, true) := by simp [shape, hx, ha]
      split
      · have hd := checkDeps_rel (lvl_rel (P := P) P.env.depth) x.deps w
        have hg := checkDeps_good (lvl_ok (E := P.env) P.env.depth) x.deps w
        dsimp only
        intro h
        split
        · exact (hd h).trans (runEff_rel e _ _ (running_nil (hg.frames.trans hf) _) ((hd h).alive _ _ hsh) (hd h).wi)
        · exact hd h
      · exact runEff_rel e _ _ (running_nil hf _) hsh
    · exact .refl w

theorem pass_rel (w : St) (hf : w.c.frames = []) : R P w (pass P.env w) := by
  unfold pass
  generalize List.range w.c.effs.length = l
  induction l generalizing w with
  | nil => exact .refl w
  | cons e l ih => exact (visit_rel e w hf).trans (ih _ ((visit_good e w hf).frames.trans hf))

theorem put_self {α : Type} (f : Nat → α) (i : Nat) (a : α) (h : f i = a) : put f i a = f := by
  funext j; unfold put; split
  · next e => rw [e, h]
  · rfl

/-- A queued task: the last one of a record removes the registrations. -/
theorem runTask_rel (w : St) (hf : w.c.frames = []) : R P w (runTask w) := by
  intro h
  have hs := (runTask_good (E := P.env) w).steps
  have hi := inv_steps hs h.inv
  unfold runTask at hs hi ⊢
  split
  · exact R.refl w h
  · next s ts ht =>
    simp only [ht, St.on, put, ite_true] at hs hi ⊢
    by_cases h0 : w.c.count s - 1 = 0
    · simp only [h0, ite_true] at hs hi ⊢
      by_cases hc : 0 < w.c.count s
      · have hst : w.c.stop s = some (.off ((owned w.c.host s).map (·.id))) := by rw [h.host.stop s]; simp [hc]
        have hw := h.release (ts := ts) hf h0 _ (h.host.release s) (fun e => by simp [HostOp.apply, h.server e]) (by
          simp only [hst, callVal, St.browser, St.on, St.emit] at hi; simpa only [h0] using hi)
        simp only [hst, callVal, St.browser, St.on, St.emit] at hs ⊢
        refine .dull hs ?_ rfl (t := [.hosted _ _, .released s _]) (by rw [List.append_assoc]; rfl) (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) ⟨rfl, fun _ => rfl⟩
        simp only [h0] at hw
        exact hw.mono (ovf_mono hs)
      · have hst : w.c.stop s = none := by rw [h.host.stop s]; simp [hc]
        have hz : w.c.count s = 0 := by omega
        have hw := h.release (ts := ts) hf h0 w.c.host (by rw [put_self _ _ _ hz, put_self _ _ _ hst]; exact h.host) h.server (by
          simp only [hst, St.on, St.emit] at hi; simpa only [h0] using hi)
        simp only [hst, St.on, St.emit] at hs ⊢
        refine .dull hs ?_ rfl (t := [.released s _]) rfl (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) (.refl _)
        simp only [h0] at hw
        exact hw.mono (ovf_mono hs)
    · simp only [h0, ite_false] at hs hi ⊢
      exact .dull hs (h.task h0 hi) rfl (t := []) (by simp) (by simp) (.refl _)

theorem runTasks_rel : ∀ n (w : St), w.c.frames = [] → R P w (runTasks n w)
  | 0, w, _ => .refl w
  | n + 1, w, h => (runTask_rel w h).trans (runTasks_rel n _ ((runTask_good (E := P.env) w).frames.trans h))

theorem flush_rel : ∀ n (w : St), w.c.frames = [] → R P w (flush P.env n w).2
  | 0, w, _ => .refl w
  | n + 1, w, h => by
    unfold flush
    have hg := runTasks_good (E := P.env) w.c.tasks.length w
    have hf := hg.frames.trans h
    have h2 := (runTasks_rel (P := P) w.c.tasks.length w h).trans (pass_rel _ hf)
    dsimp only
    split
    · exact h2
    · exact h2.trans (flush_rel n _ ((pass_good _ hf).frames.trans hf))

/-- What holds between two states between the statements of a program: `Rel` without the effects, which can be destroyed. -/
structure Run (P : Prog) (a b : St) : Prop where
  steps : Steps P.env a b
  wi : WI P.variant (ovf b) none b.c
  seg : ∃ t, b.tr = a.tr ++ t ∧ Paired P.variant t ∧ (∀ ev ∈ t, EvW P.variant (ovf b) ev) ∧ FireOK P a b t ∧
    descs b.c.host = descs a.c.host ++ (t.filterMap Ev.ctor).map (expected P.variant)

theorem Rel.run {a b : St} (h : Rel P a b) : Run P a b := ⟨h.steps, h.wi, h.seg⟩
theorem Run.trans {a b d : St} (h1 : Run P a b) (h2 : Run P b d) : Run P a d :=
  ⟨h1.steps.trans h2.steps, h2.wi, seg_trans h1.steps h2.steps h1.seg h2.seg⟩

theorem acted_rel (r : Res) (w : St) : R P w (w.emit (.acted r)) := .emit _ trivial (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW])

theorem destroy_run (e : Nat) (w : St) (hf : w.c.frames = []) (h : WI P.variant (ovf w) none w.c) : Run P w (step P.env w (.destroy e)) := by
  have h1 : Rel P w (w.on (·.dropOwned (.eff e))) := R.calm _ (Quiet.dropOwned _ _) (Calm.dropOwned _ _) h
  have hs : Steps P.env (w.on (·.dropOwned (.eff e))) ((w.on (·.dropOwned (.eff e))).on fun c => { c with effs := c.effs.modify e fun x => { x with alive := false } }) :=
    .kill e .refl
  have hw := h1.wi.kill e hf (fun p hp => by simpa [St.on, Core.dropOwned] using (List.mem_filter.mp hp).2) (inv_steps hs h1.wi.inv)
  have h2 : Run P (w.on (·.dropOwned (.eff e))) ((w.on (·.dropOwned (.eff e))).on fun c => { c with effs := c.effs.modify e fun x => { x with alive := false } }) :=
    ⟨hs, hw, dull_seg (t := []) (by simp [St.on]) (by simp) (.refl _)⟩
  have h3 := (settle_rel (P := P) ((w.on (·.dropOwned (.eff e))).on fun c => { c with effs := c.effs.modify e fun x => { x with alive := false } })).trans
    (.emit (.destroyed e) trivial (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW])) h2.wi
  exact (h1.run.trans h2).trans h3.run

theorem step_run (o : UStmt) (w : St) (hf : w.c.frames = []) (h : WI P.variant (ovf w) none w.c) : Run P w (step P.env w (o.stmt P.variant)) := by
  cases o with
  | act b => exact (((lvl_rel (P := P) P.env.depth).call b w).trans (acted_rel _ _) h).run
  | effect b =>
    have hs := (step_good (E := P.env) w (.effect (b.code P.variant)) hf).1
    exact ⟨hs, h.create b (inv_steps hs h.inv), dull_seg (t := []) (by simp [UStmt.stmt, step, St.on]) (by simp) (.refl _)⟩
  | destroy e => exact destroy_run e w hf h
  | flush =>
    have := flush_rel (P := P) P.env.limit w hf h
    unfold UStmt.stmt step
    dsimp only
    split
    · exact this.run
    · exact (R.refl w h).run

theorem boot_run (w : St) (h : WI P.variant (ovf w) none w.c) : Run P w (step P.env w (.act (bootCode P))) := by
  have hb : R P w (w.browser (.begin P.props P.matching)) := .browser _ (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) ⟨rfl, fun _ => rfl⟩
    (fun h => h.congr rfl (Nat.le_refl _) rfl (Nat.le_refl _)) (fun _ h => h)
  have h1 : R P w ((lvl P.env P.env.depth).call (bootCode P) w).2 := by
    cases P.env.depth with
    | zero => exact overflow_rel w
    | succ n =>
      show R P w (exec P.env (lvl P.env n) (bootCode P) w).2
      cases hv : P.variant with
      | server => simp only [bootCode, hv, exec]; exact hb
      | client =>
        have hw := write_rel (P := P) 0 (P.props 9) (w.browser (.begin P.props P.matching))
        obtain ⟨w1, e, h2, _⟩ := watch_rel (P := P) (E := P.env) (lvl P.env n) hv (write 0 (P.props 9) (w.browser (.begin P.props P.matching))).2
        simp only [bootCode, hv, exec, e]
        exact (hb.trans hw).trans h2
  exact ((h1.trans (acted_rel _ _)) h).run

theorem init_wi : WI P.variant (ovf init) none init.c := by
  refine ⟨inv_init, ⟨fun s => rfl, fun s => rfl, by simp [init, Host.empty], by simp [init, Host.empty], ⟨by simp [init, Host.empty, objLists], by simp [init, Host.empty, objLists]⟩,
    by simp [init, Host.empty]⟩, .inr (by simp [init, Core.runs]), .inr (fun x s u hu => ?_), by simp [init], by simp [init],
    ⟨by simp [init], by simp [init, Core.runs]⟩, by simp [init, shape], fun _ => rfl⟩
  cases x <;> simp [init, Core.depsOf] at hu

theorem foldl_run : ∀ (p : List UStmt) (w : St), w.c.frames = [] → WI P.variant (ovf w) none w.c →
    Run P w ((p.map (UStmt.stmt P.variant)).foldl (step P.env) w)
  | [], w, _, h => (R.refl w h).run
  | o :: p, w, hf, h =>
    have h1 := step_run o w hf h
    h1.trans (foldl_run p _ (step_good (E := P.env) w (o.stmt P.variant) hf).2 h1.wi)

/-- Every program that the command runs. -/
theorem runP_run (P : Prog) (p : List UStmt) : Run P init (runP P p) := by
  have h0 := boot_run (P := P) init init_wi
  exact h0.trans (foldl_run p _ (step_good (E := P.env) init (.act (bootCode P)) rfl).2 h0.wi)

/-- The program after a further flush is a program as well. -/
theorem flushed_eq {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) : w = runP P (p ++ [.flush]) := by
  rw [h.eq]; unfold runP Prog.stmts; simp [UStmt.stmt]

end Pkg20StdlibReactivity07
end SvelteStdlib
