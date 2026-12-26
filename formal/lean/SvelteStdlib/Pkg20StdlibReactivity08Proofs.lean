/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: the requirements of `fromStore` (sec-store-fromstore), for every
  program that the command `from-store` runs.

  In a trace, `.subscribed pre (bridge i) inner r post` with a reaction as ActiveReaction in `pre` is a read of `current` of the `i`-th object in
  this reaction (`current_tracked`), and `.hosted pre (.fire (.list t))` is the point at which the store `t` delivers a value to its subscribers.
-/
import SvelteStdlib.Pkg20StdlibReactivity08Held
import SvelteStdlib.Pkg20StdlibReactivity06Once

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace From

open Pkg20StdlibReactivity06
open Pkg20StdlibReactivity07 (Host HostOp Target Callback Reg owned shape Alive DependsOn mem_dep Held Reached reached_connected getDerived_stale)

variable {P : Prog}

/-! ### `get` -/

/-- The run of `subscribe` of the store `t` that `get` makes, in Untrack: its result and the state after it. -/
def World.getRun (W : World) (E : Env) (n t : Nat) (w : St) : Res × St :=
  exec E (lvl E n) ((W.stores t).subscribe.code t .watch none fun _ r => match r with | .ok v => .ret v | .error e => .throw e) (w.on ({ · with untracking := true }))

/-- lib.store.get and lib.store.untracked-subscribe, for `get` in programs with signals. For every store and in every state (while a derived is evaluated, in an effect, outside every reaction), `get`
    calls `subscribe` once; `tr` is what the code of the store does during this call. If `subscribe` throws, `get` throws this exception. Otherwise `get` returns the last value
    that the store passed to its callback during the call, or undefined; the callback was registered once, and this registration is removed before
    `get` returns. The runs in progress have the dependencies that they had before (`frames`), and the other subscribers of all stores stay. -/
theorem get_spec (n : Nat) (W : World) (t : Nat) {E : Env} (w : St) (hf : ∀ r ∈ w.c.host.regs, r.id < w.c.host.next) :
    ∃ w' r tr, (∀ k, exec E (lvl E n) (W.get t k) w = exec E (lvl E n) (k r) w') ∧ (W.getRun E n t w).2.tr = w.tr ++ tr ∧ (∀ ev ∈ tr, quietReg ev) ∧
      w'.c.host.regs = w.c.host.regs ∧ w'.c.frames = w.c.frames ∧ w'.c.untracking = w.c.untracking ∧
      match (W.getRun E n t w).1 with
      | .error e => r = .error e ∧ w'.tr = w.tr ++ tr
      | .ok _ => r = .ok ((lastWatch tr).getD .undef) ∧
          ∃ c1 c2 c3, w'.tr = w.tr ++ tr ++ [.hosted c1 (.listen (.list t) .resolution), .hosted c2 .look, .hosted c3 (.remove [c1.host.next])] := by
  obtain ⟨w1, r, tr, h1, h2, h3, h4, h5, h6, h7⟩ := watch_exec (E := E) n t (W.stores t).subscribe none (w.on ({ · with untracking := true })) rfl
  have hrun : W.getRun E n t w = (r, w1) := by
    unfold World.getRun; rw [h1]; cases r <;> rfl
  rw [hrun]
  cases r with
  | error e =>
    exact ⟨w1.on ({ · with untracking := w.c.untracking }), .error e, tr, fun k => by simp only [World.get, exec, h1], h2, h3, h4, h6, rfl, rfl, h2⟩
  | ok v =>
    have hf1 : ∀ r ∈ w1.c.host.regs, r.id < w1.c.host.next := by rw [h4, h5]; exact hf
    refine ⟨((((w1.browser (.listen (.list t) .resolution)).on ({ · with untracking := w.c.untracking })).browser .look).browser
      (.remove [((HostOp.listen (.list t) .resolution).apply w1.c.host).next - 1])), .ok ((lastWatch tr).getD .undef), tr,
      fun k => by simp only [World.get, exec, h1, callVal]; rfl, h2, h3, (listen_remove hf1 _ _).trans h4, h6, rfl, rfl, w1.c, ((w1.browser (.listen (.list t) .resolution)).on ({ · with untracking := w.c.untracking })).c,
      (((w1.browser (.listen (.list t) .resolution)).on ({ · with untracking := w.c.untracking })).browser .look).c, ?_⟩
    simp only [St.browser, St.on, St.emit, h2, List.append_assoc, List.cons_append, List.nil_append]
    rfl

/-! ### `current` where IsTrackingContext() is false, and on the server -/

/-- The server variant, `untrack`, and code outside every reaction. -/
def Untracked (v : Variant) (c : Core) : Prop := v = .server ∨ c.active = none

theorem subscribe_none {E : Env} {L : Lvl} (s : Nat) (w : St) (h : Untracked E.variant w.c) : subscribe E L s w = (.ok .undef, w) := by
  unfold subscribe
  split
  · next h1 h2 => rcases h with h | h
                  · rw [h] at h1; cases h1
                  · rw [h] at h2; cases h2
  · rfl

/-- lib.store.fromstore.untracked and lib.store.fromstore.server. While IsTrackingContext() is false, and always in the server variant, reading `current` is the call `get(store)`
    with the store of the object: the same result, the same subscription and its end (`get_spec`), for every continuation `k`. (The event is that of the test of
    IsTrackingContext() in the model; it changes nothing.) -/
theorem current_is_get (P : Prog) (n i : Nat) (w : St) (h : Untracked P.variant w.c) : ∃ inner, ∀ k,
    exec P.env (lvl P.env n) (P.current i k) w = exec P.env (lvl P.env n) (P.get (P.of i) k) (w.emit (.subscribed w.c 0 inner (.ok .undef) w.c)) := by
  refine ⟨w.tr.drop w.tr.length, fun k => ?_⟩
  unfold World.current tracking
  simp only [exec, subscribe_none (E := P.env) (L := lvl P.env n) 0 w h]

/-- lib.store.fromstore.untracked in a program: after any program `p`, code that reads `current` outside every reaction runs `subscribe` of the store of the object (`getRun`, in a state `w0` that
    has the state of `p`; `tr` is what happens in it). It gets the last value that the store passes to the callback during this call, or undefined, or the exception of `subscribe`, and all
    registrations are then as before: the store has no subscriber more. -/
theorem untracked_read (P : Prog) (p : List UStmt) (i : Nat) (n : Nat) : ∃ w0 w' r tr, w0.c = (runP P p).c ∧
      (∀ k : Res → UCode, exec P.env (lvl P.env n) ((UCode.current i k).code P.toWorld) (runP P p) = exec P.env (lvl P.env n) ((k r).code P.toWorld) w') ∧
      w'.c.host.regs = (runP P p).c.host.regs ∧ (P.getRun P.env n (P.of i) w0).2.tr = w0.tr ++ tr ∧
      r = (match (P.getRun P.env n (P.of i) w0).1 with | .error e => .error e | .ok _ => .ok ((lastWatch tr).getD .undef)) := by
  have hf : (runP P p).c.frames = [] := (run_steps P.env (P.stmts p)).2
  have hu : Untracked P.variant (runP P p).c := .inr (by unfold Core.active; rw [hf]; split <;> rfl)
  obtain ⟨inner, h1⟩ := current_is_get P n i _ hu
  obtain ⟨w', r, tr, h2, h3, _, h4, _, _, h5⟩ := get_spec (E := P.env) n P.toWorld (P.of i) ((runP P p).emit (.subscribed (runP P p).c 0 inner (.ok .undef) (runP P p).c)) (runP_hi P p).regs.fresh
  refine ⟨(runP P p).emit (.subscribed (runP P p).c 0 inner (.ok .undef) (runP P p).c), w', r, tr, rfl, fun k => (h1 _).trans (h2 _), h4, h3, ?_⟩
  split at h5
  · exact h5.1
  · exact h5.1

/-! ### `current` in a reaction -/

/-- In a reaction, reading `current` calls *subscribe* of the record of the object and then returns the variable `value` of the object (`last`), or throws what *subscribe* throws. -/
theorem current_tracked (hv : P.variant = .client) (n i : Nat) {w : St} (hw : HI P none w) {x : Rx} (hx : w.c.active = some x) : ∃ w1 inner,
    w1.c.active = some x ∧ w1.c.host = w.c.host ∧ w1.c.count = w.c.count ∧
    ∀ k, exec P.env (lvl P.env n) (P.current i k) w =
      match subscribe P.env (lvl P.env n) (bridge i) w1 with
      | (.error e, w2) => exec P.env (lvl P.env n) (k (.error e)) (w2.emit (.subscribed w1.c (bridge i) inner (.error e) w2.c))
      | (.ok a, w2) => exec P.env (lvl P.env n) (k (.ok (w2.c.host.last (bridge i)))) ((w2.emit (.subscribed w1.c (bridge i) inner (.ok a) w2.c)).browser .look) := by
  have hv' : P.env.variant = .client := hv
  -- the test of IsTrackingContext()
  have probe : ∃ e w1, subscribe P.env (lvl P.env n) 0 w = (.error e, w1) ∧ w1.c.active = some x ∧ w1.c.host = w.c.host ∧ w1.c.count = w.c.count := by
    obtain ⟨hu, f, fs, hf, hfx⟩ := active_head hx
    have hr : (w.on (·.record (.ver 0))).c.count 0 = 0 := by show (w.c.record (.ver 0)).count 0 = 0; rw [record_count]; exact hw.probe
    have hact : ∀ g : List Ev → List Ev, (St.mk { w.c.record (.ver 0) with untracking := (w.c.record (.ver 0)).untracking } (g w.tr)).c.active = some x := by
      intro g
      have := (Same.record w.c (.ver 0)).active
      exact this.trans hx
    unfold subscribe
    simp only [hv', hx]
    unfold effectFn
    simp only [hr, ite_true]
    cases n with
    | zero => exact ⟨_, _, rfl, hact id, (Pkg20StdlibReactivity07.record_eqs w.c (.ver 0)).1, record_count w.c _⟩
    | succ n => exact ⟨_, _, rfl, hact id, (Pkg20StdlibReactivity07.record_eqs w.c (.ver 0)).1, record_count w.c _⟩
  obtain ⟨e, w1, h1, h2, h3, h4⟩ := probe
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = w1.emit (.subscribed w.c 0 (w1.tr.drop w.tr.length) (.error e) w1.c) := ⟨_, rfl⟩
  refine ⟨w0, (subscribe P.env (lvl P.env n) (bridge i) w0).2.tr.drop w0.tr.length, by rw [hw0]; exact h2, by rw [hw0]; exact h3, by rw [hw0]; exact h4, fun k => ?_⟩
  unfold World.current tracking
  simp only [exec, h1]
  rw [← hw0]
  generalize subscribe P.env (lvl P.env n) (bridge i) w0 = q
  obtain ⟨r, w2⟩ := q
  cases r <;> rfl

/-- The last subscription of `s` that was active at `t0` is still active, or it has ended in between. -/
theorem active_split {s : Nat} {t0 : List Ev} (h : active s t0 = true) : ∀ t : List Ev, active s (t0 ++ t) = true ∨ ∃ a f b, t = a ++ .released s f :: b := by
  intro t
  rw [active_append, h]
  clear h
  induction t with
  | nil => exact .inl rfl
  | cons ev t ih =>
    rw [List.foldl_cons]
    by_cases hr : ∃ f, ev = .released s f
    · obtain ⟨f, rfl⟩ := hr; exact .inr ⟨[], f, t, rfl⟩
    · have : nextActive s true ev = true := by
        cases ev with
        | released s' f => simp only [nextActive]; split
                           · next h => exact absurd ⟨f, by rw [h]⟩ hr
                           · rfl
        | started s' _ _ r => cases r <;> simp [nextActive]
        | _ => rfl
      rw [this]
      exact ih.imp id fun ⟨a, f, b, h⟩ => ⟨ev :: a, f, b, by rw [h]; rfl⟩

/-- A reaction read `current`, and its subscription ended before the reaction ran again: it recorded an old version. -/
theorem released_outdated {w : St} (h : HI P none w) (hs : Steps P.env init w) (hv : P.variant = .client) {t0 a b : List Ev} {pre post : Core} {s : Nat} {inner : List Ev} {r : Res}
    {f : Option Val} {x : Rx} (ht : w.tr = t0 ++ .subscribed pre s inner r post :: (a ++ .released s f :: b)) (hx : pre.active = some x)
    (h1 : .began x ∉ a ++ .released s f :: b) (hr : x.ready (a ++ .released s f :: b)) (hrun : w.c.running x = false) : ∃ v, (.ver s, v) ∈ w.c.depsOf x ∧ v < w.c.sver s := by
  simp only [List.mem_append, List.mem_cons, not_or] at h1
  refine outdated hs (t0 := t0) (post := post) (inner := inner) (r := r) (t1 := a) (t2 := b) (ev := .released s f) hv (by rw [ht]; simp) hx h1.1 h1.2.2 ?_ rfl hrun
  cases x with
  | eff e => trivial
  | der d =>
    obtain ⟨r', hr⟩ := hr
    have e : w.tr = (t0 ++ .subscribed pre s inner r post :: a) ++ .released s f :: b := by rw [ht]; simp
    have ho := h.trace.idle _ s f b e (.der d)
    have := not_ended hs e ho (r := r') (by simp only [List.mem_cons, not_or]; exact h1.2)
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r', hr⟩
    · exact absurd hr this

/-- A reaction read `current` of the object with the record `s`, and before it ran again its store delivered a value (not where a source must not be written): the reaction
    recorded an old version of [[VersionSource]]. -/
theorem delivery_outdated {w : St} (h : HI P none w) (hs : Steps P.env init w) (hv : P.variant = .client) {t0 t1 t2 : List Ev} {pre post pre' : Core} {s : Nat} {inner : List Ev} {a : Val} {x : Rx}
    (ht : w.tr = t0 ++ .subscribed pre s inner (.ok a) post :: t1 ++ .hosted pre' (.fire (.list (P.source s))) :: t2) (hx : pre.active = some x) (hb : pre'.blocked = false)
    (h1 : .began x ∉ t1) (h2 : .began x ∉ t2) (hr : x.ready t1) (hrun : w.c.running x = false) : ∃ v, (.ver s, v) ∈ w.c.depsOf x ∧ v < w.c.sver s := by
  have h0 := h.trace.subs t0 pre s inner a post (t1 ++ .hosted pre' (.fire (.list (P.source s))) :: t2) (by rw [ht]; simp) hv (by rw [hx]; simp)
  rcases active_split h0 (.subscribed pre s inner (.ok a) post :: t1) with h3 | ⟨a1, f, b1, h3⟩
  · obtain ⟨y, p, q, z, e, h4⟩ := h.trace.delivers _ pre' s t2 ht h3 hb
    subst e
    simp only [List.mem_append, List.mem_cons, not_or] at h2
    exact outdated hs (t0 := t0) (post := post) (inner := inner) (r := .ok a) (t1 := t1 ++ .hosted pre' (.fire (.list (P.source s))) :: y) (t2 := z)
      (ev := .updated p s (.ok .undef) q) hv (by rw [ht]; simp) hx (by simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨h1, by simp, h4 x⟩) h2.2.2
      (by cases x with
          | eff e => trivial
          | der d => obtain ⟨r', hr⟩ := hr; exact ⟨r', List.mem_append_left _ hr⟩) rfl hrun
  · cases a1 with
    | nil => cases h3
    | cons ev a1 =>
      cases h3
      refine released_outdated h hs hv (t0 := t0) (a := a1) (b := b1 ++ .hosted pre' (.fire (.list (P.source s))) :: t2) (f := f) (inner := inner) (r := .ok a) (post := post) (pre := pre) (by rw [ht]; simp) hx ?_ ?_ hrun
      · have h1 : .began x ∉ a1 ++ .released s f :: b1 := h1
        simp only [List.mem_append, List.mem_cons, not_or] at h1 ⊢
        exact ⟨h1.1, by simp, h1.2.2, by simp, h2⟩
      · cases x with
        | eff e => trivial
        | der d => obtain ⟨r', hr⟩ := hr
                   have hr : .ended (.der d) r' ∈ a1 ++ .released s f :: b1 := hr
                   exact ⟨r', by simp only [List.mem_append, List.mem_cons] at hr ⊢; rcases hr with hr | hr | hr
                                 · exact .inl hr
                                 · exact .inr (.inl hr)
                                 · exact .inr (.inr (.inl hr))⟩

theorem flushed_hi {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) : HI P none w ∧ Steps P.env init w ∧ w.c.frames = [] ∧ Settled w.c ∧ w.c.tasks = [] := by
  have h1 := flush_settled P.env.limit _ w (run_steps P.env (P.stmts p)).2 h.2
  have e : w = runP P (p ++ [.flush]) := by rw [h.eq]; simp [runP, Prog.stmts, UStmt.stmt]
  have h2 := run_steps P.env (P.stmts (p ++ [.flush]))
  have h3 := runP_hi P (p ++ [.flush])
  rw [← e] at h3
  have h2 : Steps P.env init w ∧ w.c.frames = [] := by rw [e]; exact h2
  exact ⟨h3, h2.1, h2.2, h1⟩

/-- lib.store.fromstore.reactive, "a reaction that read `current` MUST re-run when the store delivers a new value", for effects. A program ends with a flush. An effect read `current` of the
    `i`-th object; then, before any other run of this effect began, the store of the object delivered a value to its subscribers: from code outside every reaction, in another reaction, or in
    the effect itself while it was running. `hb` leaves out one place: directly in the evaluation of a derived in runes mode, where *update* throws `state_unsafe_mutation`
    (sec-checkmutation). If the effect is alive at the end, it began to run again after the delivery. -/
theorem delivery_reruns_effect {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) {t0 t1 t2 : List Ev} {pre post pre' : Core} {i e : Nat} {inner : List Ev} {a : Val} {y : EffR}
    (ht : w.tr = t0 ++ .subscribed pre (bridge i) inner (.ok a) post :: t1 ++ .hosted pre' (.fire (.list (P.of i))) :: t2) (hx : pre.active = some (.eff e)) (hb : pre'.blocked = false)
    (h1 : .began (.eff e) ∉ t1) (hy : w.c.effs[e]? = some y) (ha : y.alive = true) : .began (.eff e) ∈ t2 := by
  obtain ⟨hi, hs, hf, hset, _⟩ := flushed_hi h
  refine Classical.byContradiction fun h2 => ?_
  obtain ⟨u, hu, hlt⟩ := delivery_outdated hi hs h.1 (s := bridge i) ht hx hb h1 h2 trivial (running_nil hf _)
  have := ((hset y (List.mem_of_getElem? hy) ha).2 _ (by simpa [Core.depsOf, hy] using hu)).1
  simp only [Core.verOf] at this; omega

/-- lib.store.fromstore.reactive for deriveds: if a derived read `current`, that evaluation ended, the store delivered a value, and at the end of the flush an effect depends on the derived,
    directly or through deriveds, then the derived began to be evaluated again after the delivery. -/
theorem delivery_reruns_derived {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) {t0 t1 t2 : List Ev} {pre post pre' : Core} {i d : Nat} {inner : List Ev} {a : Val} {r' : Res}
    (ht : w.tr = t0 ++ .subscribed pre (bridge i) inner (.ok a) post :: t1 ++ .hosted pre' (.fire (.list (P.of i))) :: t2) (hx : pre.active = some (.der d)) (hb : pre'.blocked = false)
    (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (hd : Connected w.c d) : .began (.der d) ∈ t2 := by
  obtain ⟨hi, hs, hf, hset, _⟩ := flushed_hi h
  refine Classical.byContradiction fun h2 => ?_
  obtain ⟨u, hu, hlt⟩ := delivery_outdated hi hs h.1 (s := bridge i) ht hx hb h1 h2 ⟨r', he⟩ (running_nil hf _)
  cases hset.connected hd with
  | der _ _ h4 _ =>
    have := h4 _ hu
    simp only [Core.verOf] at this; omega

/-- lib.store.fromstore.reactive for a derived that no effect needs to depend on: after a program in which a derived read `current`, that evaluation ended, the store delivered a value, and the
    derived was not evaluated since, the next read of the derived, by any code, evaluates it before it returns. -/
theorem delivery_reread_derived (hv : P.variant = .client) {p : List UStmt} {t0 t1 t2 : List Ev} {pre post pre' : Core} {i d : Nat} {inner : List Ev} {a : Val} {r' : Res}
    (ht : (runP P p).tr = t0 ++ .subscribed pre (bridge i) inner (.ok a) post :: t1 ++ .hosted pre' (.fire (.list (P.of i))) :: t2) (hx : pre.active = some (.der d)) (hb : pre'.blocked = false)
    (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (h2 : .began (.der d) ∉ t2) (m : Nat) (k : Res → UCode) :
    ∃ a w' t, exec P.env (lvl P.env (m + 1)) ((UCode.derived d k).code P.toWorld) (runP P p) = exec P.env (lvl P.env (m + 1)) ((k a).code P.toWorld) w' ∧
      w'.tr = (runP P p).tr ++ t ∧ .began (.der d) ∈ t := by
  have hs := run_steps P.env (P.stmts p)
  have hrun : (runP P p).c.running (.der d) = false := running_nil hs.2 _
  obtain ⟨u, hu, hlt⟩ := delivery_outdated (runP_hi P p) hs.1 hv (s := bridge i) ht hx hb h1 h2 ⟨r', he⟩ hrun
  obtain ⟨t, h5, h6⟩ := getDerived_stale (E := P.env) m hrun hu hlt
  exact ⟨_, _, t, rfl, h5, h6⟩

/-! ### The subscription -/

/-- The registrations of the object `i` at its store. -/
def subscriptions (h : Host Val) (i : Nat) : List (Target × Callback) := (owned h (bridge i)).map fun r => (r.target, r.cb)

/-- After every program, an object has at most one subscription, and it is a subscription to its store with *update* of its record. -/
theorem at_most_one (P : Prog) (p : List UStmt) (i : Nat) : subscriptions (runP P p).c.host i = [] ∨ subscriptions (runP P p).c.host i = [(.list (P.of i), .update (bridge i))] := by
  have h := (runP_hi P p).regs.regs (bridge i)
  unfold subscriptions
  rw [h]; split
  · exact .inr rfl
  · exact .inl rfl

/-- lib.store.fromstore.reactive, "the store MUST stay subscribed while at least one reaction depends on `current`". A program has ended with a flush. If the last run of a reaction read `current`
    (`h1`), and the reaction is an effect that is alive or a derived that such an effect depends on, directly or through deriveds, then the store has exactly one subscription of the object. -/
theorem subscribed_while_read {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) {t0 t1 : List Ev} {pre post : Core} {i : Nat} {inner : List Ev} {a : Val} {x : Rx}
    (ht : w.tr = t0 ++ .subscribed pre (bridge i) inner (.ok a) post :: t1) (hx : pre.active = some x) (h1 : .began x ∉ t1)
    (hr : match x with
      | .eff e => ∃ y, w.c.effs[e]? = some y ∧ y.alive = true
      | .der d => Connected w.c d ∧ ∃ r', .ended (.der d) r' ∈ t1) :
    subscriptions w.c.host i = [(.list (P.of i), .update (bridge i))] := by
  obtain ⟨hi, hs, hf, hset, _⟩ := flushed_hi h
  have hpos : 0 < w.c.count (bridge i) := by
    rw [← hi.act, ht]
    rcases active_split (hi.trace.subs t0 pre _ inner a post t1 ht h.1 (by rw [hx]; simp)) (.subscribed pre (bridge i) inner (.ok a) post :: t1) with h3 | ⟨a1, f, b1, h3⟩
    · exact h3
    · exfalso
      cases a1 with
      | nil => cases h3
      | cons ev a1 =>
        cases h3
        obtain ⟨u, hu, hlt⟩ := released_outdated hi hs h.1 ht hx h1 (by cases x with
          | eff e => trivial
          | der d => exact hr.2) (running_nil hf _)
        cases x with
        | eff e =>
          obtain ⟨y, hy, ha⟩ := hr
          have := ((hset y (List.mem_of_getElem? hy) ha).2 _ (by simpa [Core.depsOf, hy] using hu)).1
          simp only [Core.verOf] at this; omega
        | der d => cases hset.connected hr.1 with
          | der _ _ h4 _ => have := h4 _ hu
                            simp only [Core.verOf] at this; omega
  have := hi.regs.regs (bridge i)
  simp only [hpos, ite_true] at this
  exact this

/-- The same for every reaction and after every program, also without a flush at its end, and for a derived that was evaluated outside every effect: if the last run of a reaction read `current` (and has ended, for a derived), the store has
    exactly one subscription of the object, or the reaction has recorded an old version of [[VersionSource]] of the object, so that it is not up to date: a subscription ends under a reaction that read `current` only
    with a new version, which makes the reaction run again when it is next needed. -/
theorem subscribed_or_outdated (hv : P.variant = .client) {p : List UStmt} {t0 t1 : List Ev} {pre post : Core} {i : Nat} {inner : List Ev} {a : Val} {x : Rx}
    (ht : (runP P p).tr = t0 ++ .subscribed pre (bridge i) inner (.ok a) post :: t1) (hx : pre.active = some x) (h1 : .began x ∉ t1) (hr : x.ready t1) :
    subscriptions (runP P p).c.host i = [(.list (P.of i), .update (bridge i))] ∨ ∃ v, (.ver (bridge i), v) ∈ (runP P p).c.depsOf x ∧ v < (runP P p).c.sver (bridge i) := by
  have hi := runP_hi P p
  have hs := run_steps P.env (P.stmts p)
  rcases active_split (hi.trace.subs t0 pre _ inner a post t1 ht hv (by rw [hx]; simp)) (.subscribed pre (bridge i) inner (.ok a) post :: t1) with h3 | ⟨a1, f, b1, h3⟩
  · left
    have hpos : 0 < (runP P p).c.count (bridge i) := by rw [← hi.act, ht]; exact h3
    have := hi.regs.regs (bridge i)
    simp only [hpos, ite_true] at this
    exact this
  · right
    cases a1 with
    | nil => cases h3
    | cons ev a1 =>
      cases h3
      exact released_outdated hi hs.1 hv ht hx h1 hr (running_nil hs.2 _)

theorem unsubscribed_of {w : St} (hi : HI P none w) (hs : Steps P.env init w) (ht : w.c.tasks = []) {i : Nat} (hn : ∀ x, (x, bridge i) ∉ w.c.live) : subscriptions w.c.host i = [] := by
  have h0 := (idle_count (inv_steps hs inv_init) (bridge i)).mpr ⟨hn, by simp [ht]⟩
  have := hi.regs.regs (bridge i)
  simp only [h0, Nat.lt_irrefl, ite_false] at this
  exact this

/-- The owner of a render effect of createSubscriber depends on [[VersionSource]] of its record. -/
theorem live_depends {w : St} (hi : HI P none w) (hs : Steps P.env init w) (hf : w.c.frames = []) {x : Rx} {s : Nat} (h : (x, s) ∈ w.c.live) : DependsOn w.c s x := by
  obtain ⟨h1, h2⟩ := hi.live _ h
  have hd := ((ph_steps hs inv_init x s (by exact PhInv.out _ _ _)).has (h1.resolve_right (by simp))).2 (running_nil hf _)
  cases x with
  | der d => exact hd
  | eff e =>
    obtain ⟨b, hb⟩ := h2
    simp only [shape, List.getElem?_map] at hb
    obtain ⟨y, hy, e1⟩ := Option.map_eq_some_iff.mp hb
    simp only [Prod.mk.injEq] at e1
    exact ⟨y, hy, e1.2, by simpa [Core.depsOf, hy] using hd⟩

/-- lib.store.fromstore.reactive, "and MUST be unsubscribed afterwards". A program has ended with a flush. If no reaction depends on `current` of the object (each effect that read it was destroyed or ran
    again without reading it, and each derived was evaluated again without reading it), the store has no subscription of the object. -/
theorem unsubscribed_after {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) {i : Nat} (hn : ∀ x, ¬ DependsOn w.c (bridge i) x) : subscriptions w.c.host i = [] := by
  obtain ⟨hi, hs, hf, _, ht⟩ := flushed_hi h
  exact unsubscribed_of hi hs ht fun x hx => hn x (live_depends hi hs hf hx)

/-- The same through deriveds: it is enough that no effect depends on `current`, directly or through deriveds, although a derived that no effect reads any longer keeps `current` among
    its [[Deps]]. `hs`: the deriveds read `current` only in evaluations for an effect. (A derived that was evaluated for a read outside every effect can keep its subscription: it is a reaction that depends on
    `current`.) -/
theorem unsubscribed_after_derived {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) {i : Nat}
    (he : ∀ e, ¬ DependsOn w.c (bridge i) (.eff e)) (hd : ∀ d, Connected w.c d → ¬ DependsOn w.c (bridge i) (.der d)) (hn : ∀ d, P.nd ≤ d → ¬ DependsOn w.c (bridge i) (.der d))
    (hc : ∀ pre inner r post d, .subscribed pre (bridge i) inner r post ∈ w.tr → pre.active = some (.der d) → (pre.ders d).conn = true) : subscriptions w.c.host i = [] := by
  obtain ⟨hi, hs, hf, _, ht⟩ := flushed_hi h
  have hh : Held P.env.nd (bridge i) w := by rw [h.eq]; exact run_held P _ _
  have hlive := hh.2.resolve_right fun ⟨pre, i, r, post, d, h1, h2, h3⟩ => by rw [hc pre i r post d h1 h2] at h3; cases h3
  refine unsubscribed_of hi hs ht fun x hx => ?_
  have hdep := live_depends hi hs hf hx
  cases x with
  | eff e => exact he e hdep
  | der d =>
    by_cases hlt : d < P.nd
    · exact hd d (reached_connected hf (hh.1 d hlt (hlive d hx))) hdep
    · exact hn d (Nat.le_of_not_lt hlt) hdep

/-! ### The value -/

theorem deliverTo_last {E : Env} (L : Lvl) (v : Val) : ∀ (rs : List Reg) (w : St), w.c.blocked = false → ∃ w1, (∀ k, exec E L (deliverTo v rs k) w = exec E L (k (.ok .undef)) w1) ∧
    ∀ s, w1.c.host.last s = if .update s ∈ rs.map (·.cb) then v else w.c.host.last s
  | [], w, _ => ⟨w, fun _ => rfl, by simp⟩
  | r :: rs, w, hb => by
    unfold deliverTo
    cases hc : r.cb with
    | update s =>
      have e : update s (w.browser (.setLast s v)) = (.ok .undef, ((w.browser (.setLast s v)).on (·.bump s)).emit (.updated (w.browser (.setLast s v)).c s (.ok .undef) ((w.browser (.setLast s v)).c.bump s))) := by
        have hb' : (w.browser (.setLast s v)).c.blocked = false := hb
        simp only [update, hb', Bool.false_eq_true, ite_false]
      obtain ⟨w1, h1, h2⟩ := deliverTo_last (E := E) L v rs (((w.browser (.setLast s v)).on (·.bump s)).emit (.updated (w.browser (.setLast s v)).c s (.ok .undef) ((w.browser (.setLast s v)).c.bump s))) hb
      refine ⟨w1, fun k => by simp only [exec, callVal, e]; exact h1 k, fun s' => ?_⟩
      rw [h2]
      simp only [List.map_cons, hc, List.mem_cons, Callback.update.injEq]
      by_cases h3 : s' = s
      · subst h3; simp [St.browser, St.on, St.emit, Core.bump, HostOp.apply]
      · simp [h3, St.browser, St.on, St.emit, Core.bump, HostOp.apply]
    | check s =>
      obtain ⟨w1, h1, h2⟩ := deliverTo_last (E := E) L v rs w hb
      exact ⟨w1, h1, fun s' => by rw [h2]; simp [hc]⟩
    | resolution =>
      obtain ⟨w1, h1, h2⟩ := deliverTo_last (E := E) L v rs w hb
      exact ⟨w1, h1, fun s' => by rw [h2]; simp [hc]⟩

/-- The new value: when the store of a subscribed object delivers `v`, the variable `value` of the object, which `current` returns in a reaction (`current_tracked`), is `v` afterwards. -/
theorem delivered_value (P : Prog) (p : List UStmt) {i : Nat} (hs : subscriptions (runP P p).c.host i ≠ []) (v : Val) (n : Nat) (f : Res → SCode) : ∃ w1,
    (∀ k, exec P.env (lvl P.env n) (callStore (P.of i) (.deliver v f) k) (runP P p) = exec P.env (lvl P.env n) (callStore (P.of i) (f (.ok .undef)) k) w1) ∧ w1.c.host.last (bridge i) = v := by
  have hf : (runP P p).c.blocked = false := by unfold Core.blocked; rw [show (runP P p).c.frames = [] from (run_steps P.env (P.stmts p)).2]
  obtain ⟨w1, h1, h2⟩ := deliverTo_last (E := P.env) (lvl P.env n) v ((runP P p).c.host.regs.filter (·.target = .list (P.of i))) ((runP P p).browser (.fire (.list (P.of i)))) hf
  refine ⟨w1, fun k => by unfold callStore; exact h1 _, ?_⟩
  rw [h2]
  have h3 := (at_most_one P p i).resolve_left hs
  have hm : (Target.list (P.of i), Callback.update (bridge i)) ∈ subscriptions (runP P p).c.host i := by rw [h3]; exact List.mem_singleton.mpr rfl
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  have : Callback.update (bridge i) ∈ ((runP P p).c.host.regs.filter (·.target = .list (P.of i))).map (·.cb) :=
    List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨(List.mem_filter.mp hr).1, by simpa using he1⟩, he2⟩
  simp only [this, ite_true]

end From
end Pkg20StdlibReactivity08
end SvelteStdlib
