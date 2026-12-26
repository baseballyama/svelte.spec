/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-06: `start` is called once
  (lib.reactivity.subscriber.start), also if it reads deriveds.

  While `start` of the record `s` runs, [[Count]] of `s` is 0, so a call of *subscribe* of `s` from there would call `start`
  again. `Avoids` says that this cannot happen: `start` reads only deriveds of a set `D` that is closed under "reads", and
  they, and the start functions of the records `S` that they subscribe to, never call *subscribe* of `s` in a tracking
  context. The invariant `Scoped` follows the deriveds of `D` through a whole program, since a derived that is
  connected again runs its suspended render effects without a call of *subscribe*.
-/
import SvelteStdlib.Pkg20StdlibReactivity06Proofs

namespace SvelteStdlib
namespace Pkg20StdlibReactivity06

/-- A call of the start function of the record `s`. -/
def Ev.startsOf (s : Nat) : Ev → Bool
  | .started s' .. => s' = s
  | _ => false

/-- Code that reads only deriveds of `D`, and calls *subscribe* in a tracking context only for records of `S`. The
    Boolean says whether the code runs untracked. -/
def Code.only (D S : Nat → Prop) : Bool → Code → Prop
  | _, .ret _ => True
  | _, .throw _ => True
  | u, .state _ k => ∀ v, (k v).only D S u
  | u, .ext _ k => ∀ v, (k v).only D S u
  | u, .write _ _ k => ∀ r, (k r).only D S u
  | u, .call _ k => ∀ r, (k r).only D S u
  | u, .derived d k => D d ∧ ∀ r, (k r).only D S u
  | u, .assign _ _ k => k.only D S u
  | u, .subscribe s k => (u = false → S s) ∧ ∀ r, (k r).only D S u
  | u, .untrack b k => b.only D S true ∧ ∀ r, (k r).only D S u
  | u, .host _ k => ∀ h, (k h).only D S u

/-- The start function of `s` reads no derived that calls *subscribe* of `s`, directly or through other deriveds and start
    functions: `D` has the deriveds that it reaches and `S` the records that they subscribe to. -/
structure Avoids (E : Env) (s : Nat) (D S : Nat → Prop) : Prop where
  self : ¬ S s
  start : (E.start s [.update s]).only D S true
  der : ∀ d, D d → (E.der d).2.only D S false
  starts : ∀ s', S s' → (E.start s' [.update s']).only D S true

/-- The render effects of the deriveds of `D` belong to records of `S`, and they depend only on deriveds of `D`. -/
structure Scoped (D S : Nat → Prop) (c : Core) : Prop where
  live : ∀ d s, D d → (Rx.der d, s) ∈ c.live → S s
  susp : ∀ d s, D d → (d, s) ∈ c.susp → S s
  deps : ∀ d, D d → ∀ d' v, (Sig.der d', v) ∈ (c.ders d).deps → D d'
  reads : ∀ f ∈ c.frames, ∀ d, f.rx = .der d → D d → ∀ d' v, (Sig.der d', v) ∈ f.reads → D d'

/-- What holds for an event: nothing that happened in a call of *subscribe* of `s` before its last event is a call of `start` of `s`. -/
def Once (s : Nat) : Ev → Prop
  | .subscribed _ s' inner _ _ => s' = s → ∀ ev ∈ inner.dropLast, ev.startsOf s = false
  | _ => True

/-- What holds for an operation; if `m`, it runs inside `start` of `s`, and does not call that function. -/
def Post (D S : Nat → Prop) (s : Nat) (m : Prop) (w w' : St) : Prop :=
  Scoped D S w'.c ∧ ∃ t, w'.tr = w.tr ++ t ∧ ∀ ev ∈ t, Once s ev ∧ (m → ev.startsOf s = false)

variable {E : Env} {D S : Nat → Prop} {s : Nat} {m : Prop}

theorem Post.refl {w : St} (h : Scoped D S w.c) : Post D S s m w w := ⟨h, [], by simp, by simp⟩

theorem Post.trans {a b c : St} (h1 : Post D S s m a b) (h2 : Post D S s m b c) : Post D S s m a c := by
  obtain ⟨_, t, e1, p1⟩ := h1
  obtain ⟨h, t', e2, p2⟩ := h2
  refine ⟨h, t ++ t', by rw [e2, e1, List.append_assoc], fun ev he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact p1 ev he
  · exact p2 ev he

/-- A change of the state without an event. -/
theorem Post.on {w : St} (g : Core → Core) (h : Scoped D S (g w.c)) : Post D S s m w (w.on g) := ⟨h, [], by simp [St.on], by simp⟩

/-- An event. -/
theorem Post.emit {w w' : St} {ev : Ev} (h : Post D S s m w w') (h1 : Once s ev) (h2 : m → ev.startsOf s = false) :
    Post D S s m w (w'.emit ev) :=
  h.trans ⟨h.1, [ev], rfl, by simpa using ⟨h1, h2⟩⟩

theorem Scoped.congr {c c' : Core} (h : Scoped D S c) (h1 : ∀ p ∈ c'.live, p ∈ c.live) (h2 : ∀ p ∈ c'.susp, p ∈ c.susp)
    (h3 : ∀ d, (c'.ders d).deps = (c.ders d).deps) (h4 : c'.frames = c.frames) : Scoped D S c' :=
  ⟨fun d s' hd hp => h.live d s' hd (h1 _ hp), fun d s' hd hp => h.susp d s' hd (h2 _ hp),
   fun d hd => by rw [h3]; exact h.deps d hd, by rw [h4]; exact h.reads⟩

/-! ### Changes of the state -/

theorem Scoped.dropOwned {c : Core} (h : Scoped D S c) (x : Rx) : Scoped D S (c.dropOwned x) :=
  h.congr (fun _ hp => (List.mem_filter.mp hp).1) (fun _ hp => (List.mem_filter.mp hp).1) (fun _ => rfl) rfl

theorem Scoped.disconnect {c : Core} (h : Scoped D S c) (d : Nat) : Scoped D S (c.disconnect d) := by
  refine ⟨fun d' s' hd hp => h.live d' s' hd (List.mem_filter.mp hp).1, fun d' s' hd hp => ?_,
    fun d' hd => by rw [show ((c.disconnect d).ders d').deps = (c.ders d').deps from (setConn_ders c d false d').2.2]; exact h.deps d' hd,
    h.reads⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact h.susp d' s' hd hp
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hp
    cases he
    obtain ⟨⟨x, b⟩, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hq, hx⟩ := List.mem_filter.mp hq
    have hx : x = .der d := by simpa using hx
    subst hx
    exact h.live d b hd hq

theorem Scoped.settle {c : Core} (h : Scoped D S c) (E : Env) : Scoped D S (c.settle E) := by
  unfold Core.settle
  generalize c.reach E.nd c.roots = l
  generalize List.range E.nd = ds
  induction ds generalizing c with
  | nil => exact h
  | cons d ds ih =>
    simp only [List.foldl_cons]
    split
    · exact ih (h.disconnect d)
    · exact ih h

theorem Scoped.attach {c : Core} (h : Scoped D S c) {x : Rx} {s' : Nat} (hx : ∀ d, x = .der d → D d → S s') :
    Scoped D S (c.attach x s') := by
  refine ⟨fun d a hd hp => ?_, h.susp, h.deps, h.reads⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact h.live d a hd hp
  · cases List.mem_singleton.mp hp
    exact hx d rfl hd

theorem Scoped.setConn {c : Core} (h : Scoped D S c) (d : Nat) (b : Bool) : Scoped D S (c.setConn d b) :=
  h.congr (fun _ h => h) (fun _ h => h) (fun d' => (setConn_ders c d b d').2.2) rfl

theorem Scoped.note {c : Core} (h : Scoped D S c) (d : Nat) : Scoped D S (c.note d) := by
  unfold Core.note
  split
  · exact h
  · refine ⟨h.live, h.susp, h.deps, ?_⟩
    have := h.reads
    cases hf : c.frames with
    | nil => simp [onTop]
    | cons f fs =>
      simp only [hf, List.mem_cons, forall_eq_or_imp] at this
      simp only [onTop, List.mem_cons, forall_eq_or_imp]
      exact this

/-- The reaction whose run gets the dependencies of the code that runs. -/
theorem active_cons {c : Core} (hu : c.untracking = false) {f : Frame} {fs : List Frame} (hf : c.frames = f :: fs) :
    c.active = some f.rx := by simp [Core.active, hu, hf]

theorem Scoped.record {c : Core} (h : Scoped D S c) (x : Sig)
    (hx : ∀ d, c.active = some (.der d) → D d → ∀ d', x = .der d' → D d') : Scoped D S (c.record x) := by
  unfold Core.record
  split
  · exact h
  · next hu =>
    have hu : c.untracking = false := by simpa using hu
    refine ⟨h.live, h.susp, h.deps, ?_⟩
    have := h.reads
    cases hf : c.frames with
    | nil => simp [onTop]
    | cons f fs =>
      simp only [hf, List.mem_cons, forall_eq_or_imp] at this
      simp only [onTop, List.mem_cons, forall_eq_or_imp]
      refine ⟨fun d hr hd d' v hm => ?_, this.2⟩
      unfold Frame.read at hr hm
      split at hm
      · next hc => rw [ite_eq_left hc] at hr; exact this.1 d hr hd d' v hm
      · next hc =>
        rw [ite_eq_right hc] at hr
        rcases List.mem_append.mp hm with hm | hm
        · exact this.1 d hr hd d' v hm
        · refine hx d ((active_cons hu hf).trans (congrArg some hr)) hd d' ?_
          exact (Prod.mk.inj (List.mem_singleton.mp hm)).1.symm

theorem Scoped.push {w : St} (h : Scoped D S w.c) (x : Rx) (b : Bool) : Scoped D S (w.push x b).c := by
  refine ⟨h.live, h.susp, h.deps, ?_⟩
  simp only [St.push, St.on, St.emit, List.mem_cons, forall_eq_or_imp]
  exact ⟨fun _ _ _ _ _ hm => by simp at hm, h.reads⟩

theorem Scoped.commitDer {c : Core} (h : Scoped D S c) (d : Nat) (r : Res) (u : Bool)
    (hf : ∀ f fs, c.frames = f :: fs → f.rx = .der d) : Scoped D S (c.commitDer d r u) := by
  unfold Core.commitDer
  split
  · exact h
  · next f fs hc =>
    refine ⟨h.live, h.susp, fun d' hd d1 v hm => ?_, fun f' hf' => h.reads f' (by rw [hc]; exact List.mem_cons_of_mem _ hf')⟩
    by_cases hd' : d' = d
    · subst hd'
      simp only [put, ite_true] at hm
      obtain ⟨⟨x, v'⟩, hp, he⟩ := List.mem_map.mp hm
      cases he
      exact h.reads f (by rw [hc]; exact List.mem_cons_self) d' (hf f fs hc) hd d1 v' hp
    · simp only [put, hd', ite_false] at hm
      exact h.deps d' hd d1 v hm

theorem Scoped.commitEff {c : Core} (h : Scoped D S c) (e : Nat) (u : Bool) : Scoped D S (c.commitEff e u) := by
  unfold Core.commitEff
  split
  · exact h
  · next f fs hc => exact ⟨h.live, h.susp, h.deps, fun f' hf' => h.reads f' (by rw [hc]; exact List.mem_cons_of_mem _ hf')⟩

theorem Same.active {c c' : Core} (h : Same c c') : c'.active = c.active := by
  unfold Core.active
  rw [h.untracking]
  split
  · rfl
  · cases hf : c.frames with
    | nil => rw [h.nil hf]
    | cons f fs => obtain ⟨f', h1, h2, _⟩ := h.cons f fs hf; simp [h1, h2]

/-! ### Code -/

/-- What the code that runs in the state `c` must satisfy: inside `start` of `s`, and in the evaluation of a derived of
    `D`, it stays in `D` and `S`. -/
def Fits (D S : Nat → Prop) (m : Prop) (c : Core) (b : Code) : Prop :=
  (m ∨ ∃ d, D d ∧ c.active = some (.der d)) → b.only D S c.untracking

structure Lvl.Once (D S : Nat → Prop) (s : Nat) (L : Lvl) : Prop where
  call : ∀ (m : Prop) b w, Scoped D S w.c → Fits D S m w.c b → Post D S s m w (L.call b w).2
  refresh : ∀ (m : Prop) d w, Scoped D S w.c → (m → D d) → Post D S s m w (L.refresh d w)
  connect : ∀ (m : Prop) d w, Scoped D S w.c → (m → D d) → Post D S s m w (L.connect d w).2

theorem each_once {α : Type} (g : α → Act) : ∀ (l : List α) (w : St), (∀ a ∈ l, ∀ w, Scoped D S w.c → Post D S s m w (g a w).2) →
    Scoped D S w.c → Post D S s m w (each g l w).2
  | [], w, _, hw => .refl hw
  | a :: l, w, h, hw => by
    unfold each
    have h1 := h a List.mem_cons_self w hw
    split
    · next heq => rw [heq] at h1; exact h1.trans (each_once g l _ (fun a ha => h a (List.mem_cons_of_mem _ ha)) h1.1)
    · next heq => rw [heq] at h1; exact h1

theorem write_once (x : Nat) (v : Val) (w : St) (h : Scoped D S w.c) : Post D S s m w (write x v w).2 := by
  unfold write
  split
  · exact .refl h
  · split
    · exact .refl h
    · exact (Post.on _ (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl)).emit trivial (fun _ => rfl)

/-- An operation of the browser. -/
theorem browser_once (op : Pkg20StdlibReactivity07.HostOp Val) (w : St) (h : Scoped D S w.c) : Post D S s m w (w.browser op) :=
  (Post.on _ (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl)).emit trivial (fun _ => rfl)

theorem callVal_once (f : Val) (w : St) (h : Scoped D S w.c) : Post D S s m w (callVal f w).2 := by
  unfold callVal
  split
  · unfold update
    split
    · exact (Post.refl h).emit trivial (fun _ => rfl)
    · exact (Post.on _ (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl)).emit trivial (fun _ => rfl)
  · exact (Post.refl h).emit trivial (fun _ => rfl)
  · exact browser_once _ w h
  · exact .refl h

/-- The new render effect of a record of `S` or, outside `start` of `s`, of any record. -/
theorem effectFn_once (ha : Avoids E s D S) {L : Lvl} (hL : L.Once D S s) (x : Rx) (s' : Nat) (w : St) (h : Scoped D S w.c)
    (hm : m → S s') (hx : ∀ d, x = .der d → D d → S s') :
    Post D S s m w (effectFn E L x s' w).2 ∧
    (s' = s → ∀ ev ∈ ((effectFn E L x s' w).2.tr.drop w.tr.length).dropLast, ev.startsOf s = false) := by
  unfold effectFn
  split
  · -- `start` runs inside `start` of `s` if `m` or if it is that function
    have hc := hL.call (m ∨ s' = s) (E.start s' [.update s']) (w.on ({ · with untracking := true }))
      (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl) (fun hf => by
        show Code.only D S true _
        rcases hf with (hm' | he) | ⟨d, _, hd⟩
        · exact ha.starts s' (hm hm')
        · rw [he]; exact ha.start
        · simp [St.on, Core.active] at hd)
    generalize L.call (E.start s' [.update s']) (w.on ({ · with untracking := true })) = r at hc
    obtain ⟨h1, t, ht, hev⟩ := hc
    have ht : r.2.tr = w.tr ++ t := ht
    have hdrop : r.2.tr.drop w.tr.length = t := by rw [ht]; simp
    have hp : Post D S s m w ((r.2.on ({ · with untracking := w.c.untracking })).emit
        (.started s' [.update s'] (r.2.tr.drop w.tr.length) r.1)) := by
      refine Post.emit ⟨h1.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl, t, ht, fun ev he => ⟨(hev ev he).1, fun hm' => (hev ev he).2 (.inl hm')⟩⟩
        trivial (fun hm' => ?_)
      simp only [Ev.startsOf, decide_eq_false_iff_not]
      exact fun he => ha.self (he ▸ hm hm')
    have hl : s' = s → ∀ ev ∈ ((((r.2.on ({ · with untracking := w.c.untracking })).emit
        (.started s' [.update s'] (r.2.tr.drop w.tr.length) r.1)).tr).drop w.tr.length).dropLast, ev.startsOf s = false := by
      intro he ev hev'
      have e1 : (((r.2.on ({ · with untracking := w.c.untracking })).emit
        (.started s' [.update s'] (r.2.tr.drop w.tr.length) r.1)).tr).drop w.tr.length = t ++ [.started s' [.update s'] t r.1] := by
        simp [St.emit, St.on, ht]
      rw [e1, List.dropLast_concat] at hev'
      exact (hev ev hev').2 (.inr he)
    dsimp only
    split
    · exact ⟨hp, hl⟩
    · next v _ =>
      refine ⟨hp.trans (Post.on (fun c => (c.setStop s' v).attach x s') (Scoped.attach ?_ hx)), hl⟩
      exact hp.1.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl
  · exact ⟨Post.on _ (h.attach hx), fun _ ev he => by simp [St.on] at he⟩

theorem subscribe_once (ha : Avoids E s D S) {L : Lvl} (hL : L.Once D S s) (s' : Nat) (w : St) (h : Scoped D S w.c)
    (hf : (m ∨ ∃ d, D d ∧ w.c.active = some (.der d)) → w.c.untracking = false → S s') :
    Post D S s m w (subscribe E L s' w).2 ∧
    (s' = s → ∀ ev ∈ ((subscribe E L s' w).2.tr.drop w.tr.length).dropLast, ev.startsOf s = false) := by
  unfold subscribe
  split
  · next x _ hx =>
    have hu : w.c.untracking = false := by
      cases hu : w.c.untracking
      · rfl
      · simp [Core.active, hu] at hx
    have h0 : Scoped D S (w.on (·.record (.ver s'))).c := h.record _ (fun _ _ _ _ he => by cases he)
    obtain ⟨h1, h2⟩ := effectFn_once (m := m) ha hL x s' _ h0 (fun hm => hf (.inl hm) hu)
      (fun d he hd => hf (.inr ⟨d, hd, by rw [hx, he]⟩) hu)
    exact ⟨(Post.on _ h0).trans h1, h2⟩
  · exact ⟨.refl h, fun _ ev he => by simp at he⟩

theorem bring_once {L : Lvl} (hL : L.Once D S s) (x : Sig) (w : St) (h : Scoped D S w.c) (hx : m → ∀ d, x = .der d → D d) :
    Post D S s m w (bring L x w) := by
  unfold bring
  split
  · exact hL.refresh m _ w h (fun hm => hx hm _ rfl)
  · exact .refl h

theorem checkDeps_once {L : Lvl} (hL : L.Once D S s) : ∀ (l : List (Sig × Nat)) (w : St), Scoped D S w.c →
    (m → ∀ d v, (Sig.der d, v) ∈ l → D d) → Post D S s m w (checkDeps L l w).2
  | [], w, h, _ => .refl h
  | (x, v) :: l, w, h, hl => by
    unfold checkDeps
    have h1 := bring_once (m := m) hL x w h (fun hm d he => hl hm d v (by rw [he]; exact List.mem_cons_self))
    split
    · exact h1.trans (checkDeps_once hL l _ h1.1 (fun hm d v' hv => hl hm d v' (List.mem_cons_of_mem _ hv)))
    · exact h1

theorem evaluate_once (ha : Avoids E s D S) {L : Lvl} (hO : L.OK E) (hL : L.Once D S s) (d : Nat) (w : St) (h : Scoped D S w.c) (hd : m → D d) :
    Post D S s m w (evaluate E L d w) := by
  unfold evaluate
  have h0 : Post D S s m w ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1) :=
    ⟨Scoped.push (h.dropOwned _) _ _, [.began (.der d)], rfl, by simp [Once, Ev.startsOf]⟩
  have hr := (hO.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)).same
  have h1 := hL.call m (E.der d).2 _ h0.1 (fun hf => by
    show Code.only D S false _
    rcases hf with hm | ⟨d', hd', he⟩
    · exact ha.der d (hd hm)
    · have : d = d' := by simpa [Core.active, St.push, St.on, St.emit] using he
      exact ha.der d (this ▸ hd'))
  generalize L.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1) = r at hr h1
  obtain ⟨f, hf, e1, _⟩ := hr.cons _ _ rfl
  have h2 : Post D S s m w ((r.2.on (·.commitDer d r.1 w.c.untracking)).emit (.ended (.der d) r.1)) :=
    ((h0.trans h1).trans (Post.on _ (h1.1.commitDer d r.1 w.c.untracking (fun f' fs' he => by
      rw [hf] at he; cases he; exact e1)))).emit trivial (fun _ => rfl)
  exact h2.trans (Post.on _ (h2.1.settle E))

theorem refresh_once (ha : Avoids E s D S) {L : Lvl} (hO : L.OK E) (hL : L.Once D S s) (d : Nat) (w : St) (h : Scoped D S w.c) (hd : m → D d) :
    Post D S s m w (refresh E L d w) := by
  unfold refresh
  split
  · exact .refl h
  · split
    · exact evaluate_once ha hO hL d w h hd
    · have h1 := checkDeps_once (m := m) hL (w.c.ders d).deps w h (fun hm d' v hv => h.deps d (hd hm) d' v hv)
      dsimp only
      split
      · exact h1.trans (evaluate_once ha hO hL d _ h1.1 hd)
      · exact h1

theorem mem_derDeps {l : List (Sig × Nat)} {d : Nat} (h : d ∈ derDeps l) : ∃ v, (Sig.der d, v) ∈ l := by
  obtain ⟨⟨x, v⟩, hm, he⟩ := List.mem_filterMap.mp h
  cases x with
  | der d' => cases he; exact ⟨v, hm⟩
  | _ => cases he

theorem connect_once (ha : Avoids E s D S) {L : Lvl} (hL : L.Once D S s) (d : Nat) (w : St) (h : Scoped D S w.c) (hd : m → D d) :
    Post D S s m w (connect E L d w).2 := by
  unfold connect
  split
  · exact .refl h
  · dsimp only
    have h0 : Scoped D S (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }).c :=
      (h.setConn d true).congr (fun _ h => h) (fun _ hp => (List.mem_filter.mp hp).1) (fun _ => rfl) rfl
    have h1 := each_once (s := s) (m := m) (effectFn E L (.der d)) ((w.c.susp.filter (·.1 = d)).map (·.2))
      (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }) (fun a hm w' hw' => by
        obtain ⟨⟨d', b⟩, hq0, rfl⟩ := List.mem_map.mp hm
        have he := (List.mem_filter.mp hq0).2
        have he : d' = d := by simpa using he
        subst he
        have hq := (List.mem_filter.mp hq0).1
        exact (effectFn_once ha hL (.der d') b w' hw' (fun hm => h.susp d' b (hd hm) hq)
          (fun d1 e hd1 => by cases e; exact h.susp d' b hd1 hq)).1) h0
    split
    · next heq => rw [heq] at h1; exact (Post.on _ h0).trans h1
    · next w2 heq =>
      rw [heq] at h1
      refine ((Post.on _ h0).trans h1).trans (each_once _ _ _ (fun a ham w' hw' => ?_) h1.1)
      obtain ⟨v, hv⟩ := mem_derDeps ham
      split
      · exact .refl hw'
      · exact hL.connect m a w' hw' (fun hm => h1.1.deps d (hd hm) a v hv)

theorem getDerived_once {L : Lvl} (hO : L.OK E) (hL : L.Once D S s) (d : Nat) (w : St) (h : Scoped D S w.c)
    (hd : (m ∨ ∃ d, D d ∧ w.c.active = some (.der d)) → D d) : Post D S s m w (getDerived L d w).2 := by
  have hrec : ∀ w' : St, w'.c.active = w.c.active → Scoped D S w'.c → Post D S s m w' (w'.on (·.record (.der d))) := fun w' hw' h' =>
    Post.on _ (h'.record _ (fun d1 h1 hd1 d2 he => by cases he; exact hd (.inr ⟨d1, hd1, hw' ▸ h1⟩)))
  unfold getDerived
  split
  · exact hrec w rfl h
  · dsimp only
    have h0 : Post D S s m w (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) ∧
        Same w.c (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d).c := by
      split
      · exact ⟨Post.on _ ((h.note d).setConn d true), (Same.note _ _).trans (.of_eq rfl rfl)⟩
      · exact ⟨Post.on _ (h.note d), Same.note _ _⟩
    generalize (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) = w1 at h0
    have h1 := h0.1.trans (hL.refresh m d w1 h0.1.1 (fun hm => hd (.inl hm)))
    have s1 := h0.2.trans (hO.refresh d w1).good.same
    generalize L.refresh d w1 = w2 at h1 s1
    have h2 : ∀ b : Bool, Post D S s m w (if b = true then L.connect d w2 else (.ok .undef, w2)).2 ∧
        Same w.c (if b = true then L.connect d w2 else (.ok .undef, w2)).2.c := by
      intro b
      split
      · exact ⟨h1.trans (hL.connect m d w2 h1.1 (fun hm => hd (.inl hm))), s1.trans (hO.connect d w2).good.same⟩
      · exact ⟨h1, s1⟩
    obtain ⟨h3, s3⟩ := h2 (w.c.readerConnected && !(w.c.ders d).conn && (w.c.ders d).val.isSome)
    have h4 := h3.trans (hrec _ s3.active h3.1)
    split <;> exact h4

theorem Fits.next {c c' : Core} {b b' : Code} (h : Fits D S m c b) (hs : Same c c') (hb : b.only D S c.untracking → b'.only D S c.untracking) :
    Fits D S m c' b' := fun hf => by
  rw [hs.untracking]
  exact hb (h (hs.active ▸ hf))

theorem exec_once (ha : Avoids E s D S) {n : Nat} (hO : (lvl E n).OK E) (hL : (lvl E n).Once D S s) :
    ∀ (b : Code) (m : Prop) (w : St), Scoped D S w.c → Fits D S m w.c b → Post D S s m w (exec E (lvl E n) b w).2 := by
  intro b
  induction b with
  | ret v => exact fun m w h _ => .refl h
  | throw e => exact fun m w h _ => .refl h
  | state x k ih =>
    intro m w h hf
    have h0 : Post D S s m w (w.on (·.record (.st x))) := Post.on _ (h.record _ (fun _ _ _ _ he => by cases he))
    exact h0.trans (ih _ m _ h0.1 (hf.next (Same.record _ _) (fun hb => hb _)))
  | write x v k ih =>
    intro m w h hf
    have h0 := write_once (s := s) (m := m) x v w h
    exact h0.trans (ih _ m _ h0.1 (hf.next (write_good (E := E) x v w).good.same (fun hb => hb _)))
  | derived d k ih =>
    intro m w h hf
    have h0 := getDerived_once (m := m) hO hL d w h (fun hm => (hf hm).1)
    exact h0.trans (ih _ m _ h0.1 (hf.next (getDerived_good hO d w).same (fun hb => hb.2 _)))
  | ext x k ih => exact fun m w h hf => ih _ m w h (fun hm => hf hm _)
  | assign x v k ih =>
    intro m w h hf
    have h0 : Post D S s m w (w.on fun c => { c with exts := put c.exts x v }) := Post.on _ (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl)
    exact h0.trans (ih m _ h0.1 (hf.next (.of_eq rfl rfl) id))
  | subscribe s' k ih =>
    intro m w h hf
    obtain ⟨h0, h1⟩ := subscribe_once (m := m) ha hL s' w h (fun hm hu => (hf hm).1 hu)
    have h2 := h0.emit (ev := .subscribed w.c s' ((subscribe E (lvl E n) s' w).2.tr.drop w.tr.length) (subscribe E (lvl E n) s' w).1
      (subscribe E (lvl E n) s' w).2.c) h1 (fun _ => rfl)
    exact h2.trans (ih _ m _ h2.1 (hf.next (subscribe_good rfl hO s' w).1.same (fun hb => hb.2 _)))
  | call f k ih =>
    intro m w h hf
    have h0 := callVal_once (s := s) (m := m) f w h
    exact h0.trans (ih _ m _ h0.1 (hf.next (callVal_good (E := E) f w).good.same (fun hb => hb _)))
  | untrack b k ihb ih =>
    intro m w h hf
    have h0 := ihb m (w.on ({ · with untracking := true })) (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl) (fun hm => by
      rcases hm with hm | ⟨d, _, hd⟩
      · exact (hf (.inl hm)).1
      · simp [St.on, Core.active] at hd)
    have hs := (exec_good hO b (w.on ({ · with untracking := true }))).same
    have h1 : Post D S s m w ((exec E (lvl E n) b (w.on ({ · with untracking := true }))).2.on ({ · with untracking := w.c.untracking })) := by
      obtain ⟨a, t, ht, hev⟩ := h0
      exact ⟨a.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl, t, ht, hev⟩
    exact h1.trans (ih _ m _ h1.1 (hf.next (.of_eq rfl (hs.silent rfl)) (fun hb => hb.2 _)))
  | host op k ih =>
    intro m w h hf
    have h0 := browser_once (s := s) (m := m) op w h
    exact h0.trans (ih _ m _ h0.1 (hf.next (browser_good (E := E) op w).good.same (fun hb => hb _)))

theorem lvl_once (ha : Avoids E s D S) : ∀ n, (lvl E n).Once D S s
  | 0 =>
    have h : ∀ (m : Prop) (w : St), Scoped D S w.c → Post D S s m w (w.emit .overflow) := fun _ _ h => (Post.refl h).emit trivial (fun _ => rfl)
    ⟨fun m _ w hw _ => h m w hw, fun m _ w hw _ => h m w hw, fun m _ w hw _ => h m w hw⟩
  | n + 1 => ⟨fun m b w => exec_once ha (lvl_ok n) (lvl_once ha n) b m w,
      fun _ d w => refresh_once ha (lvl_ok n) (lvl_once ha n) d w, fun _ d w => connect_once ha (lvl_once ha n) d w⟩

/-! ### Programs -/

theorem runEff_once (ha : Avoids E s D S) (e : Nat) (b : Code) (w : St) (h : Scoped D S w.c) : Post D S s False w (runEff E e b w) := by
  unfold runEff
  have h0 : Post D S s False w ((w.on (·.dropOwned (.eff e))).push (.eff e) true) :=
    ⟨Scoped.push (h.dropOwned _) _ _, [.began (.eff e)], rfl, by simp [Once]⟩
  have h1 := (lvl_once ha E.depth).call False b _ h0.1 (fun hf => by
    rcases hf with hf | ⟨d, _, hd⟩
    · exact hf.elim
    · simp [Core.active, St.push, St.on, St.emit] at hd)
  have h2 := ((h0.trans h1).trans (Post.on (·.commitEff e w.c.untracking) (h1.1.commitEff e w.c.untracking))).emit (ev := .ended (.eff e)
    ((lvl E E.depth).call b ((w.on (·.dropOwned (.eff e))).push (.eff e) true)).1) trivial (fun _ => rfl)
  exact h2.trans (Post.on _ (h2.1.settle E))

theorem visit_once (ha : Avoids E s D S) (w : St) (e : Nat) (h : Scoped D S w.c) : Post D S s False w (visit E w e) := by
  unfold visit
  split
  · exact .refl h
  · next x _ =>
    split
    · split
      · have h1 := checkDeps_once (m := False) (lvl_once ha E.depth) x.deps w h (fun hm => hm.elim)
        dsimp only
        split
        · exact h1.trans (runEff_once ha e _ _ h1.1)
        · exact h1
      · exact runEff_once ha e _ _ h
    · exact .refl h

theorem foldl_once {α : Type} (g : St → α → St) (h : ∀ a w, Scoped D S w.c → Post D S s m w (g w a)) :
    ∀ (l : List α) (w : St), Scoped D S w.c → Post D S s m w (l.foldl g w)
  | [], _, hw => .refl hw
  | a :: l, w, hw => (h a w hw).trans (foldl_once g h l _ (h a w hw).1)

theorem runTask_once (w : St) (h : Scoped D S w.c) : Post D S s m w (runTask w) := by
  unfold runTask
  split
  · exact .refl h
  · next s' ts _ =>
    have h0 : Post D S s m w (w.on fun c => { c with tasks := ts, count := put c.count s' (c.count s' - 1) }) :=
      Post.on _ (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl)
    dsimp only
    split
    · have hrel : ∀ (w : St) f, Scoped D S w.c → Post D S s m w ((w.on fun c => { c with stop := put c.stop s' none }.bump s').emit (.released s' f)) :=
        fun w f h => (Post.on _ (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl)).emit trivial (fun _ => rfl)
      split
      · next g _ =>
        have h1 := h0.trans (callVal_once g _ h0.1)
        exact h1.trans (hrel _ _ h1.1)
      · exact h0.trans (hrel _ _ h0.1)
    · exact h0

theorem runTasks_once : ∀ n (w : St), Scoped D S w.c → Post D S s m w (runTasks n w)
  | 0, _, h => .refl h
  | n + 1, w, h => (runTask_once w h).trans (runTasks_once n _ (runTask_once (s := s) (m := m) w h).1)

theorem flush_once (ha : Avoids E s D S) : ∀ n (w : St), Scoped D S w.c → Post D S s False w (flush E n w).2
  | 0, _, h => .refl h
  | n + 1, w, h => by
    unfold flush
    have h1 := runTasks_once (s := s) (m := False) w.c.tasks.length w h
    have h2 : Post D S s False w (pass E (runTasks w.c.tasks.length w)) :=
      h1.trans (foldl_once _ (fun e w => visit_once ha w e) _ _ h1.1)
    dsimp only
    split
    · exact h2
    · exact h2.trans (flush_once ha n _ h2.1)

theorem step_once (ha : Avoids E s D S) (w : St) (o : Stmt) (hn : w.c.frames = []) (h : Scoped D S w.c) : Post D S s False w (step E w o) := by
  cases o with
  | act b =>
    refine ((lvl_once ha E.depth).call False b w h (fun hf => ?_)).emit trivial (fun _ => rfl)
    rcases hf with hf | ⟨d, _, hd⟩
    · exact hf.elim
    · simp [Core.active, hn] at hd
  | effect b => exact Post.on _ (h.congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl)
  | destroy e =>
    refine (Post.on (fun c => ({ c.dropOwned (.eff e) with effs := c.effs.modify e fun x => { x with alive := false } } : Core).settle E)
      (Scoped.settle ?_ E)).emit (ev := .destroyed e) trivial (fun _ => rfl)
    exact (h.dropOwned (.eff e)).congr (fun _ h => h) (fun _ h => h) (fun _ => rfl) rfl
  | flush =>
    unfold step
    dsimp only
    split
    · exact flush_once ha _ w h
    · exact .refl h

theorem run_once (ha : Avoids E s D S) (p : List Stmt) : ∀ ev ∈ (run E p).tr, Once s ev := by
  suffices h : ∀ (p : List Stmt) (w : St), w.c.frames = [] → Scoped D S w.c → (∀ ev ∈ w.tr, Once s ev) →
      ∀ ev ∈ (p.foldl (step E) w).tr, Once s ev from
    h p init rfl ⟨by simp [init], by simp [init], by simp [init], by simp [init]⟩ (by simp [init])
  intro p
  induction p with
  | nil => exact fun w _ _ h => h
  | cons o p ih =>
    intro w hn h hw
    obtain ⟨h1, t, ht, hev⟩ := step_once ha w o hn h
    refine ih _ (step_good w o hn).2 h1 (fun ev he => ?_)
    rw [ht] at he
    rcases List.mem_append.mp he with he | he
    · exact hw ev he
    · exact (hev ev he).1

/-- lib.reactivity.subscriber.start, "once", for start functions that may read deriveds (which may subscribe to other records):
    if no derived that `start` reaches calls the same *subscribe* (`Avoids`), a call of *subscribe* in a reaction while no
    subscription is active calls `start` of the record exactly once, with *update* as its only argument: that call is the last
    event, and no event before it is another one. Without the hypothesis it is false, see
    Pkg20StdlibReactivity06Examples.lean. -/
theorem subscribe_starts_exactly_once (E : Env) (p : List Stmt) (hc : E.variant = .client) {pre post : Core} {s : Nat} {inner : List Ev}
    {r : Res} {x : Rx} (h : .subscribed pre s inner r post ∈ (run E p).tr) (hx : pre.active = some x) (hi : pre.idle s)
    {D S : Nat → Prop} (ha : Avoids E s D S) :
    ∃ inner' r', inner = inner' ++ [.started s [.update s] inner' r'] ∧ ∀ ev ∈ inner', ev.startsOf s = false := by
  obtain ⟨inner', r', rfl, _⟩ := subscribe_starts E p hc h hx hi
  exact ⟨inner', r', rfl, fun ev he => run_once ha p _ h rfl ev (by rw [List.dropLast_concat]; exact he)⟩

/-! ### From reads to dependencies -/

/-- lib.reactivity.subscriber.start-untracked: the signals that a reaction depends on after a run are the [[Reads]] of the run
    (sec-commitdependencies). With `start_untracked`, the reads of `start` are not among them. -/
theorem commit_dependencies (c : Core) {f : Frame} {fs : List Frame} (hf : c.frames = f :: fs) (u : Bool) :
    (∀ d r, ((c.commitDer d r u).ders d).deps.map (·.1) = f.reads.map (·.1)) ∧
    (∀ e y, c.effs[e]? = some y → ∃ y', (c.commitEff e u).effs[e]? = some y' ∧ y'.deps.map (·.1) = f.reads.map (·.1)) := by
  constructor
  · intro d r
    simp [Core.commitDer, hf, put, Function.comp_def]
  · intro e y hy
    simp [Core.commitEff, hf, hy, Frame.seen, Function.comp_def]

end Pkg20StdlibReactivity06
end SvelteStdlib
