/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-06: the requirements of
  sec-createsubscriber-function, for every program that the command `create-subscriber` runs.

  The theorems speak about the trace of a program. `.subscribed pre s inner r post` is a call of *subscribe* of the
  state record `s` in the state `pre`; `inner` is what happened during the call, `r` its result and `post` the state
  after it. `pre.active` is the reaction that a read in that state is tracked for, or none. `.updated pre s r post` is a
  call of *update*. `.began x` and `.ended x r` are the start and the end of a run of an effect or of an evaluation of a
  derived.
-/
import SvelteStdlib.Pkg20StdlibReactivity06Keep

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity06

variable {E : Env}

theorem run_events (E : Env) (p : List Stmt) : ∀ ev ∈ (run E p).tr, EvOK E ev :=
  evs_steps (run_steps E p).1 inv_init (by simp [init])

/-! ### Calls of *subscribe* -/

/-- IsTrackingContext() is false exactly if ActiveReaction is null or Untracking is true (sec-istrackingcontext). -/
theorem active_none (c : Core) : c.active = none ↔ c.frames = [] ∨ c.untracking = true := by
  unfold Core.active
  cases c.untracking <;> cases c.frames <;> simp

/-- lib.reactivity.subscriber.untracked. In every program, a call of *subscribe* outside every reaction or inside `untrack`
    does not call `start`, and nothing else happens during it; it returns undefined; and it leaves the whole state as it
    was, so no run gets a dependency (`Frame.reads`), no reaction has one more, and no subscription begins. -/
theorem subscribe_untracked (E : Env) (p : List Stmt) {pre post : Core} {s : Nat} {inner : List Ev} {r : Res}
    (h : .subscribed pre s inner r post ∈ (run E p).tr) (hu : pre.frames = [] ∨ pre.untracking = true) :
    inner = [] ∧ r = .ok .undef ∧ post = pre :=
  (run_events E p _ h).2.1 (.inr ((active_none pre).mpr hu))

/-- No subscription of the record `s` is active: no render effect of step 2.c is alive and no task of a destroyed one is
    queued. -/
def Core.idle (c : Core) (s : Nat) : Prop := (∀ x, (x, s) ∉ c.live) ∧ s ∉ c.tasks

theorem idle_count {c : Core} (h : Inv c) (s : Nat) : c.count s = 0 ↔ c.idle s := by
  have := h.bal s
  have h1 : c.liveOf s = 0 ↔ ∀ x, (x, s) ∉ c.live := by
    unfold Core.liveOf
    rw [List.count_eq_zero, List.mem_map]
    exact ⟨fun h x hx => h ⟨_, hx, rfl⟩, fun h ⟨⟨x, _⟩, hx, he⟩ => h x (by cases he; exact hx)⟩
  have h2 : c.tasks.count s = 0 ↔ s ∉ c.tasks := List.count_eq_zero
  unfold Core.idle
  rw [← h1, ← h2]; omega

/-- lib.reactivity.subscriber.start. In every program of the client variant, a call of *subscribe* in a reaction while no
    subscription is active calls `start` during the call (`inner`), and that call is the last thing that happens in it. The
    arguments are the list of one element *update*, and `start` really ran with them (`Ran`). What precedes the call in
    `inner` (`inner'`) happened while `start` ran. -/
theorem subscribe_starts (E : Env) (p : List Stmt) (hc : E.variant = .client) {pre post : Core} {s : Nat} {inner : List Ev} {r : Res}
    {x : Rx} (h : .subscribed pre s inner r post ∈ (run E p).tr) (hx : pre.active = some x) (hi : pre.idle s) :
    ∃ inner' r', inner = inner' ++ [.started s [.update s] inner' r'] ∧ Ran E s [.update s] inner' r' := by
  obtain ⟨hinv, hs⟩ := run_events E p _ h
  exact (hs.2 hc (by rw [hx]; simp)).2.2.1 ((idle_count hinv s).mpr hi)

/-- lib.reactivity.subscriber.shared, for identified reactions: while a subscription is active, a call of *subscribe* calls no
    start function. -/
theorem subscribe_shares (E : Env) (p : List Stmt) {pre post : Core} {s : Nat} {inner : List Ev} {r : Res}
    (h : .subscribed pre s inner r post ∈ (run E p).tr) (hi : ¬ pre.idle s) : inner = [] := by
  obtain ⟨hinv, hs⟩ := run_events E p _ h
  cases hx : pre.active with
  | none => exact (hs.1 (.inr hx)).1
  | some x =>
    cases hv : E.variant with
    | server => exact (hs.1 (.inl hv)).1
    | client => exact ((hs.2 hv (by rw [hx]; simp)).2.2.2 (fun h0 => hi ((idle_count hinv s).mp h0))).1

/-- Code that reads no derived. -/
def Code.noDer : Code → Prop
  | .ret _ | .throw _ => True
  | .state _ k | .ext _ k => ∀ v, (k v).noDer
  | .write _ _ k | .subscribe _ k | .call _ k => ∀ r, (k r).noDer
  | .derived _ _ => False
  | .assign _ _ k => k.noDer
  | .untrack b k => b.noDer ∧ ∀ r, (k r).noDer
  | .host _ k => ∀ h, (k h).noDer

def Ev.isStart : Ev → Bool
  | .started .. => true
  | _ => false

theorem exec_noDer (L : Lvl) : ∀ (b : Code) (w : St), b.noDer → w.c.untracking = true →
    ∃ t, (exec E L b w).2.tr = w.tr ++ t ∧ ∀ ev ∈ t, ev.isStart = false := by
  have app : ∀ {a b : List Ev} {c : List Ev}, (∃ t, b = a ++ t ∧ ∀ ev ∈ t, ev.isStart = false) →
      (∃ t, c = b ++ t ∧ ∀ ev ∈ t, ev.isStart = false) → ∃ t, c = a ++ t ∧ ∀ ev ∈ t, ev.isStart = false := by
    rintro a b c ⟨t, rfl, h1⟩ ⟨t', rfl, h2⟩
    refine ⟨t ++ t', by simp, fun ev he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact h1 ev he
    · exact h2 ev he
  intro b
  induction b with
  | ret v => exact fun w _ _ => ⟨[], by simp [exec]⟩
  | throw e => exact fun w _ _ => ⟨[], by simp [exec]⟩
  | state x k ih =>
    intro w hd hu
    have : w.on (·.record (.st x)) = w := by simp [St.on, Core.record, hu]
    unfold exec; rw [this]; exact ih _ w (hd _) hu
  | write x v k ih =>
    intro w hd hu
    unfold exec
    have hw : (write x v w).2.c.untracking = true ∧ ∃ t, (write x v w).2.tr = w.tr ++ t ∧ ∀ ev ∈ t, ev.isStart = false := by
      unfold write
      split
      · exact ⟨hu, [], by simp⟩
      · split
        · exact ⟨hu, [], by simp⟩
        · exact ⟨hu, [.wrote x], rfl, by simp [Ev.isStart]⟩
    exact app hw.2 (ih _ _ (hd _) hw.1)
  | derived d k ih => exact fun w hd _ => hd.elim
  | ext x k ih => exact fun w hd hu => ih _ w (hd _) hu
  | assign x v k ih => exact fun w hd hu => ih _ hd hu
  | subscribe s k ih =>
    intro w hd hu
    unfold exec
    have hs : subscribe E L s w = (.ok .undef, w) := by
      unfold subscribe
      split
      · next h => simp [Core.active, hu] at h
      · rfl
    rw [hs]
    exact app ⟨[_], rfl, by simp [Ev.isStart]⟩ (ih _ _ (hd _) hu)
  | call f k ih =>
    intro w hd hu
    unfold exec
    have hw : (callVal f w).2.c.untracking = true ∧ ∃ t, (callVal f w).2.tr = w.tr ++ t ∧ ∀ ev ∈ t, ev.isStart = false := by
      unfold callVal
      split
      · unfold update
        split <;> exact ⟨hu, [_], rfl, by simp [Ev.isStart]⟩
      · exact ⟨hu, [_], rfl, by simp [Ev.isStart]⟩
      · exact ⟨hu, [_], rfl, by simp [Ev.isStart]⟩
      · exact ⟨hu, [], by simp⟩
    exact app hw.2 (ih _ _ (hd _) hw.1)
  | untrack b k ihb ih =>
    intro w hd hu
    unfold exec
    exact app (ihb (w.on ({ · with untracking := true })) hd.1 rfl) (ih _ _ (hd.2 _) hu)
  | host op k ih => exact fun w hd hu => app ⟨[_], rfl, by simp [Ev.isStart]⟩ (ih _ _ (hd _) hu)

/-- lib.reactivity.subscriber.start, "once": if the start function reads no derived, the call of `start` with *update* is the only
    call of a start function during the call of *subscribe*. (A start function that reads a derived which calls *subscribe* of
    the same record is called again from that derived: no subscription is active until it returns.) -/
theorem subscribe_starts_once (E : Env) (p : List Stmt) (hc : E.variant = .client) {pre post : Core} {s : Nat} {inner : List Ev}
    {r : Res} {x : Rx} (h : .subscribed pre s inner r post ∈ (run E p).tr) (hx : pre.active = some x) (hi : pre.idle s)
    (hd : (E.start s [.update s]).noDer) : ∃ inner' r', inner.filter Ev.isStart = [.started s [.update s] inner' r'] := by
  obtain ⟨inner', r', rfl, n, w, w', hu, hcall, htr⟩ := subscribe_starts E p hc h hx hi
  refine ⟨inner', r', ?_⟩
  have hno : ∀ ev ∈ inner', ev.isStart = false := by
    cases n with
    | zero =>
      have : w' = w.emit .overflow := by simpa [lvl] using (Prod.mk.inj hcall).2.symm
      have h2 : w.tr ++ inner' = w.tr ++ [.overflow] := by rw [← htr, this]; rfl
      rw [List.append_cancel_left h2]; simp [Ev.isStart]
    | succ n =>
      obtain ⟨t, ht, h3⟩ := exec_noDer (E := E) (lvl E n) (E.start s [.update s]) w hd hu
      have h4 : (exec E (lvl E n) (E.start s [.update s]) w) = (r', w') := hcall
      rw [h4] at ht
      rw [List.append_cancel_left (htr.symm.trans ht)]; exact h3
  rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun ev he => by simp [hno ev he])]
  simp [Ev.isStart]

/-- lib.reactivity.subscriber.start-untracked. In every program, a call of *subscribe* in a reaction, whatever `start` reads
    during it, leaves the runs in progress as they are, except that the run of ActiveReaction has read [[VersionSource]]
    of the record: no signal that `start` reads is among the [[Reads]] of the run, which become the dependencies of the
    reaction (sec-commitdependencies), unless the reaction reads it itself. -/
theorem start_untracked (E : Env) (p : List Stmt) (hc : E.variant = .client) {pre post : Core} {s : Nat} {inner : List Ev} {r : Res}
    {x : Rx} (h : .subscribed pre s inner r post ∈ (run E p).tr) (hx : pre.active = some x) :
    ∃ f fs, pre.frames = f :: fs ∧ f.rx = x ∧ post.untracking = false ∧
      post.frames = { f with reads := if .ver s ∈ f.reads.map (·.1) then f.reads else f.reads ++ [(.ver s, pre.sver s)] } :: fs := by
  obtain ⟨_, hs⟩ := run_events E p _ h
  obtain ⟨h1, h2, _⟩ := hs.2 hc (by rw [hx]; simp)
  unfold Core.active at hx
  cases hu : pre.untracking with
  | true => simp [hu] at hx
  | false =>
    cases hf : pre.frames with
    | nil => simp [hu, hf] at hx
    | cons f fs =>
      refine ⟨f, fs, rfl, by simpa [hu, hf] using hx, h1.trans hu, ?_⟩
      rw [h2]
      simp only [Core.record, hu, hf, onTop, Frame.read, Core.verOf, Bool.false_eq_true, ite_false]
      split <;> rfl

/-- lib.reactivity.subscriber.server. In every program of the server variant, no start function is called, and a call of
    *subscribe* returns undefined and does nothing, also in a derived. -/
theorem server_never_starts (E : Env) (p : List Stmt) (hs : E.variant = .server) :
    (∀ ev ∈ (run E p).tr, ev.isStart = false) ∧
    ∀ pre s inner r post, .subscribed pre s inner r post ∈ (run E p).tr → inner = [] ∧ r = .ok .undef ∧ post = pre := by
  refine ⟨fun ev he => ?_, fun pre s inner r post h => (run_events E p _ h).2.1 (.inl hs)⟩
  have := run_events E p ev he
  cases ev <;> first
    | rfl
    | (have h := this.1; rw [hs] at h; cases h)

/-! ### Calls of *update* -/

/-- lib.reactivity.subscriber.update-unsafe, first part. In every program, a call of *update* while a derived of a runes component
    is evaluated, outside `untrack`, throws `state_unsafe_mutation` and changes nothing. -/
theorem update_unsafe (E : Env) (p : List Stmt) {pre post : Core} {s : Nat} {r : Res} (h : .updated pre s r post ∈ (run E p).tr)
    {f : Frame} {fs : List Frame} {d : Nat} (hf : pre.frames = f :: fs) (hd : f.rx = .der d) (hr : f.runes = true)
    (hu : pre.untracking = false) : r = .error .unsafeMutation ∧ post = pre := by
  refine (run_events E p _ h).1 ?_
  obtain ⟨_, _, _, _⟩ := f
  simp only at hd hr
  subst hd hr
  simp [Core.blocked, hf, hu]

/-- lib.reactivity.subscriber.update-unsafe, second part. In every program, a call of *update* inside `untrack`, or while no derived
    of a runes component is evaluated, does not throw: [[VersionSource]] gets a new version, so it is a call that
    `update_reruns_effect` and `update_reruns_derived` speak about. -/
theorem update_safe (E : Env) (p : List Stmt) {pre post : Core} {s : Nat} {r : Res} (h : .updated pre s r post ∈ (run E p).tr)
    (hf : pre.untracking = true ∨ ∀ f fs d, pre.frames = f :: fs → f.rx = .der d → f.runes = false) :
    r = .ok .undef ∧ post = pre.bump s := by
  refine (run_events E p _ h).2 ?_
  unfold Core.blocked
  split
  · next d rs n st fs hfr =>
    rcases hf with h | h
    · simp [h]
    · exact absurd (h _ _ d hfr rfl) (by simp)
  · rfl

/-- lib.reactivity.subscriber.update-unsafe, second part, for code: `untrack(() => update())` returns undefined in every state, in
    particular while a derived is evaluated. -/
theorem update_in_untrack (L : Lvl) (s : Nat) (w : St) :
    (exec E L (.untrack (.call (.update s) fun r => match r with | .ok v => .ret v | .error e => .throw e)
      fun r => match r with | .ok v => .ret v | .error e => .throw e) w).1 = .ok .undef := by
  have hb : (w.on ({ · with untracking := true })).c.blocked = false := by
    unfold Core.blocked; split <;> simp [St.on]
  simp [exec, callVal, update, hb]

/-! ### Updates are not lost -/

/-- [[VersionSource]] of the record `s` is incremented by *update* or because the subscription ended. -/
def Ev.incr (s : Nat) : Ev → Prop
  | .updated _ s' (.ok _) _ => s' = s
  | .released s' _ => s' = s
  | _ => False

theorem next_keeps {x : Rx} {s : Nat} {p : Ph} {ev : Ev} (h : ev ≠ .began x) :
    (p ≠ .out → next E x s p ev ≠ .out) ∧ (p = .low → next E x s p ev = .low) ∧
    (p = .done ∨ p = .low → next E x s p ev = .done ∨ next E x s p ev = .low) := by
  cases ev with
  | began y => have : y ≠ x := fun e => h (by rw [e])
               cases p <;> simp [next, this]
  | ended y r => cases p <;> simp [next] <;> split <;> simp
  | subscribed pre s' i r post => cases p <;> simp [next]
  | updated pre s' r post =>
    cases r with
    | error e => cases p <;> simp [next]
    | ok v => by_cases hs : s' = s <;> cases p <;> cases x <;> simp [next, Ph.bump, hs]
  | released s' f => by_cases hs : s' = s <;> cases p <;> cases x <;> simp [next, Ph.bump, hs]
  | _ => cases p <;> simp [next]

theorem fold_keeps {x : Rx} {s : Nat} : ∀ (t : List Ev) (p : Ph), .began x ∉ t →
    (p ≠ .out → t.foldl (next E x s) p ≠ .out) ∧ (p = .low → t.foldl (next E x s) p = .low) ∧
    (p = .done ∨ p = .low → t.foldl (next E x s) p = .done ∨ t.foldl (next E x s) p = .low)
  | [], p, _ => ⟨id, id, id⟩
  | ev :: t, p, h => by
    simp only [List.mem_cons, not_or] at h
    obtain ⟨a1, a2, a3⟩ := next_keeps (E := E) (x := x) (s := s) (p := p) (Ne.symm h.1)
    obtain ⟨b1, b2, b3⟩ := fold_keeps t (next E x s p ev) h.2
    exact ⟨fun hp => b1 (a1 hp), fun hp => b2 (a2 hp), fun hp => b3 (a3 hp)⟩

theorem incr_bump {x : Rx} {s : Nat} {p : Ph} {ev : Ev} (h : ev.incr s) : next E x s p ev = p.bump x := by
  cases ev with
  | updated pre s' r post => cases r with
    | error e => exact h.elim
    | ok v => have h : s' = s := h
              simp [next, h]
  | released s' f => have h : s' = s := h
                     simp [next, h]
  | _ => exact h.elim

/-- Whether the reaction can be invalidated by an *update* at this point: an effect always; a derived after its evaluation. -/
def Rx.ready (x : Rx) (t : List Ev) : Prop :=
  match x with
  | .eff _ => True
  | .der d => ∃ r, .ended (.der d) r ∈ t

theorem phase_low {x : Rx} {s : Nat} {t0 t1 t2 : List Ev} {pre post : Core} {inner : List Ev} {r : Res} {ev : Ev}
    (hc : E.variant = .client) (hx : pre.active = some x) (h1 : .began x ∉ t1) (h2 : .began x ∉ t2) (hr : x.ready t1) (hi : ev.incr s) :
    phase E x s (t0 ++ .subscribed pre s inner r post :: t1 ++ ev :: t2) = .low := by
  simp only [phase, List.foldl_append, List.foldl_cons]
  have hp : next E x s (t0.foldl (next E x s) .out) (.subscribed pre s inner r post) ≠ .out := by
    simp only [next, hc, hx, true_and]
    split
    · decide
    · next h => exact h
  generalize next E x s (t0.foldl (next E x s) .out) (.subscribed pre s inner r post) = p at hp
  rw [incr_bump hi]
  have hq : (t1.foldl (next E x s) p).bump x = .low := by
    cases x with
    | eff e => have := (fold_keeps (E := E) (x := .eff e) (s := s) t1 p h1).1 hp
               revert this; cases t1.foldl (next E (.eff e) s) p <;> simp [Ph.bump]
    | der d =>
      obtain ⟨r', hr⟩ := hr
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hr
      simp only [List.mem_append, List.mem_cons, not_or] at h1
      have q1 := (fold_keeps (E := E) (x := .der d) (s := s) a p h1.1).1 hp
      rw [List.foldl_append, List.foldl_cons]
      generalize a.foldl (next E (.der d) s) p = q at q1
      have q2 : next E (.der d) s q (.ended (.der d) r') = .done ∨ next E (.der d) s q (.ended (.der d) r') = .low := by
        cases q <;> simp_all [next]
      have q3 := (fold_keeps (E := E) (x := .der d) (s := s) b _ h1.2.2).2.2 q2
      rcases q3 with q3 | q3 <;> rw [q3] <;> rfl
  rw [hq]
  exact (fold_keeps (E := E) t2 _ h2).2.1 rfl

/-- After a reaction called *subscribe*, [[VersionSource]] was incremented, and the reaction has not run again: it recorded an old version. -/
theorem outdated {w : St} (hw : Steps E init w) {x : Rx} {s : Nat} {t0 t1 t2 : List Ev} {pre post : Core} {inner : List Ev} {r : Res} {ev : Ev}
    (hc : E.variant = .client) (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ ev :: t2) (hx : pre.active = some x)
    (h1 : .began x ∉ t1) (h2 : .began x ∉ t2) (hr : x.ready t1) (hi : ev.incr s) (hrun : w.c.running x = false) :
    ∃ v, (.ver s, v) ∈ w.c.depsOf x ∧ v < w.c.sver s := by
  have hp := ph_steps hw inv_init x s (by exact PhInv.out _ _ _)
  rw [ht, phase_low hc hx h1 h2 hr hi] at hp
  obtain ⟨⟨_, v⟩, hv, rfl⟩ := List.mem_map.mp ((hp.has (by decide)).2 hrun)
  exact ⟨v, hv, (hp.low rfl).2 hrun v hv⟩

/-- The flush that ends the program `p` ends normally (not with `effect_update_depth_exceeded`), in the state `w`. -/
def Flushed (E : Env) (p : List Stmt) (w : St) : Prop := E.variant = .client ∧ flush E E.limit (run E p) = (true, w)

theorem Flushed.eq {p : List Stmt} {w : St} (h : Flushed E p w) : w = run E (p ++ [.flush]) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil, step, h.1]
  exact (congrArg Prod.snd h.2).symm

/-- lib.reactivity.subscriber.update, for effects. A program ends with a flush. If an effect called *subscribe*, and then, before
    any other run of the effect began, *update* was called (by any code: an event handler, another reaction, `start`, or the
    effect itself while it is running), and the effect is still alive at the end, then it began to run again after the call. -/
theorem update_reruns_effect {p : List Stmt} {w : St} (h : Flushed E p w) {t0 t1 t2 : List Ev} {pre post pre' post' : Core} {s e : Nat}
    {inner : List Ev} {r : Res} {v : Val} {y : EffR}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .updated pre' s (.ok v) post' :: t2)
    (hx : pre.active = some (.eff e)) (h1 : .began (.eff e) ∉ t1) (hy : w.c.effs[e]? = some y) (ha : y.alive = true) :
    .began (.eff e) ∈ t2 := by
  apply Classical.byContradiction
  intro h2
  have hr := run_steps E (p ++ [.flush])
  rw [← h.eq] at hr
  obtain ⟨u, hu, hlt⟩ := outdated hr.1 h.1 ht hx h1 h2 trivial rfl (running_nil hr.2 _)
  have hs := (flush_settled E.limit _ w (run_steps E p).2 h.2).1 y (List.mem_of_getElem? hy) ha
  have := (hs.2 _ (by simpa [Core.depsOf, hy] using hu)).1
  simp only [Core.verOf] at this
  omega

theorem fold_hit {e s : Nat} : ∀ (t : List Ev), .began (.eff e) ∉ t → t.foldl (nextHit e s) true = true
  | [], _ => rfl
  | ev :: t, h => by
    simp only [List.mem_cons, not_or] at h
    have : nextHit e s true ev = true := by
      cases ev with
      | began y => have : ¬ y = .eff e := fun h' => h.1 (by rw [h'])
                   simp [nextHit, this]
      | updated p s' r q => cases r <;> simp [nextHit]
      | _ => simp [nextHit]
    rw [List.foldl_cons, this]
    exact fold_hit t h.2

/-- lib.reactivity.subscriber.update, for an effect that calls *update* in a run (or whose run calls it through other code) before it
    calls *subscribe* in the same run (no run of the effect began in between): it runs again as well (reactivity.set.self-invalidation). -/
theorem update_before_subscribe_reruns {p : List Stmt} {w : St} (h : Flushed E p w) {t0 t2 t3 : List Ev} {pre post pre' post' : Core}
    {s e : Nat} {inner : List Ev} {r : Res} {v : Val} {y : EffR}
    (ht : w.tr = t0 ++ .updated pre' s (.ok v) post' :: t2 ++ .subscribed pre s inner r post :: t3)
    (hx : pre.active = some (.eff e)) (h2 : .began (.eff e) ∉ t2)
    (hy : w.c.effs[e]? = some y) (ha : y.alive = true) :
    .began (.eff e) ∈ t3 := by
  apply Classical.byContradiction
  intro h3
  have hr := run_steps E (p ++ [.flush])
  rw [← h.eq] at hr
  have hrun := running_nil hr.2 (.eff e)
  have hh := hit_steps hr.1 inv_init e s (by simp [init, hit]) (by
    rw [ht]
    simp only [hit, List.foldl_append, List.foldl_cons]
    rw [show ∀ q, nextHit e s q (.updated pre' s (.ok v) post') = true by intro q; simp [nextHit], fold_hit t2 h2]
    exact fold_hit t3 h3)
  have hp := ph_steps hr.1 inv_init (.eff e) s (by exact PhInv.out _ _ _)
  have hph : phase E (.eff e) s w.tr ≠ .out := by
    rw [ht]
    simp only [phase, List.foldl_append, List.foldl_cons]
    refine (fold_keeps (E := E) t3 _ h3).1 ?_
    generalize List.foldl _ _ t2 = q
    simp only [next, h.1, hx, true_and]
    by_cases hq : q = .out <;> simp [hq]
  obtain ⟨⟨_, u⟩, hu, rfl⟩ := List.mem_map.mp ((hp.has hph).2 hrun)
  have hlt := hh.2 hrun u hu
  have hs := (flush_settled E.limit _ w (run_steps E p).2 h.2).1 y (List.mem_of_getElem? hy) ha
  have := (hs.2 _ (by simpa [Core.depsOf, hy] using hu)).1
  simp only [Core.verOf] at this
  omega

/-- An evaluation of a derived that is in progress has read the derived `d`, directly or through deriveds. For an *update* in this state,
    lib.reactivity.subscriber.update has an exception: `d` is evaluated again when it is next read (`update_reread_derived`), and an effect that is connected to `d` only
    through the evaluation in progress may not read it before the flush ends. -/
inductive InProgressAbove (c : Core) : Nat → Prop where
  | frame {f a d v} : f ∈ c.frames → f.rx = .der a → (.der d, v) ∈ f.reads → InProgressAbove c d
  | dep {d' d v} : InProgressAbove c d' → (.der d, v) ∈ (c.ders d').deps → InProgressAbove c d

/-- `update_reruns_derived` without its hypothesis on evaluations in progress. This is a fact about the model, which also evaluates the derived again in the excepted case (see the
    simplifications of sec-annex-d-stdlib-pkg-subscriber); the specification does not say so there. -/
theorem updated_evaluated_again {p : List Stmt} {w : St} (h : Flushed E p w) {t0 t1 t2 : List Ev} {pre post pre' post' : Core} {s d : Nat}
    {inner : List Ev} {r r' : Res} {v : Val}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .updated pre' s (.ok v) post' :: t2)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (hd : Connected w.c d) :
    .began (.der d) ∈ t2 := by
  apply Classical.byContradiction
  intro h2
  have hr := run_steps E (p ++ [.flush])
  rw [← h.eq] at hr
  obtain ⟨u, hu, hlt⟩ := outdated hr.1 h.1 ht hx h1 h2 ⟨r', he⟩ rfl (running_nil hr.2 _)
  cases ((flush_settled E.limit _ w (run_steps E p).2 h.2).1).connected hd with
  | der _ _ h3 _ =>
    have := h3 _ hu
    simp only [Core.verOf] at this
    omega

/-- lib.reactivity.subscriber.update, for deriveds. A program ends with a flush. If a derived called *subscribe*, that evaluation ended, and
    then, before another one began, *update* was called while no evaluation in progress had read the derived, directly or through deriveds, and at the end an effect
    depends on the derived, directly or through other deriveds, then the derived began to be evaluated again after the call. -/
theorem update_reruns_derived {p : List Stmt} {w : St} (h : Flushed E p w) {t0 t1 t2 : List Ev} {pre post pre' post' : Core} {s d : Nat}
    {inner : List Ev} {r r' : Res} {v : Val}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .updated pre' s (.ok v) post' :: t2)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (_hn : ¬ InProgressAbove pre' d) (hd : Connected w.c d) :
    .began (.der d) ∈ t2 :=
  updated_evaluated_again h ht hx h1 he hd

/-! ### Evaluations of deriveds -/

theorem keep_true {d : Nat} {x : Sig} {t0 t1 : List Ev} {r : Res} (hx : x ≠ .der d) (h1 : .began (.der d) ∉ t1)
    (h2 : ∀ ev ∈ t1, ev.changes x = false) : keep d x (t0 ++ .ended (.der d) r :: t1) = true := by
  simp only [keep, List.foldl_append, List.foldl_cons]
  have h0 : nextKeep d x (t0.foldl (nextKeep d x) false) (.ended (.der d) r) = true := by simp [nextKeep, hx]
  rw [h0]
  clear h0
  induction t1 with
  | nil => rfl
  | cons ev t ih =>
    simp only [List.mem_cons, not_or, forall_eq_or_imp] at h1 h2
    have : nextKeep d x true ev = true := by
      unfold nextKeep
      split
      · split
        · simp [hx]
        · simp [h2.1]
      · next d' => simp only [Bool.true_and, decide_eq_true_eq]; exact fun h => h1.1 (by rw [h])
      · simp [h2.1]
    rw [List.foldl_cons, this]
    exact ih h1.2 h2.2

theorem lastRes_eq {d : Nat} {t0 t1 : List Ev} {r : Res} (h1 : .began (.der d) ∉ t1) (h2 : ∀ r', .ended (.der d) r' ∉ t1) :
    lastRes d (t0 ++ .ended (.der d) r :: t1) = some r := by
  simp only [lastRes, List.foldl_append, List.foldl_cons]
  have h0 : nextRes d (t0.foldl (nextRes d) none) (.ended (.der d) r) = some r := by simp [nextRes]
  rw [h0]
  clear h0
  induction t1 with
  | nil => rfl
  | cons ev t ih =>
    simp only [List.mem_cons, not_or] at h1 h2
    have : nextRes d (some r) ev = some r := by
      unfold nextRes
      split
      · next d' r' => split
                      · next h => exact absurd (by rw [h]) (h2 r').1
                      · rfl
      · next d' => split
                   · next h => exact absurd (by rw [h]) h1.1
                   · rfl
      · rfl
    rw [List.foldl_cons, this]
    exact ih h1.2 (fun r' => (h2 r').2)

/-- The invariant of `KeepInv` in every state of an execution. -/
theorem kept {w : St} (hw : Steps E init w) (d : Nat) (x : Sig) : KeepInv w.c d x (keep d x w.tr) (lastRes d w.tr) :=
  keep_steps hw inv_init d x ⟨fun h => by simp [init, keep] at h, fun r h => by simp [init, lastRes] at h⟩

theorem checkDeps_false {L : Lvl} : ∀ (l : List (Sig × Nat)) (w : St), (∀ p ∈ l, w.c.verOf p.1 = p.2 ∧ ∀ d, p.1 ≠ .der d) →
    checkDeps L l w = (false, w)
  | [], _, _ => rfl
  | (x, v) :: l, w, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hb : bring L x w = w := by cases x with | der d => exact absurd rfl (h.1.2 d) | _ => rfl
    unfold checkDeps
    rw [hb]
    simp only [h.1.1, ite_true]
    exact checkDeps_false l w h.2

/-- lib.reactivity.subscriber.update, the exception. An evaluation of the derived `d` ended with `r`, whatever happened during it; in
    particular it may have called *subscribe* and then *update* in `untrack`. As long as no source that it read changes
    after its end (`t1`), it is not evaluated again: UpdateDerived, which every read and every check of a dependent
    reaction performs, does nothing, and the value is that of the evaluation. `w` is any state of an execution. -/
theorem update_in_evaluation_kept {w : St} (hw : Steps E init w) {d : Nat} {r : Res} {t0 t1 : List Ev}
    (ht : w.tr = t0 ++ .ended (.der d) r :: t1) (h1 : .began (.der d) ∉ t1) (h2 : ∀ r', .ended (.der d) r' ∉ t1)
    (h3 : ∀ p ∈ (w.c.ders d).deps, (∀ d', p.1 ≠ .der d') ∧ ∀ ev ∈ t1, ev.changes p.1 = false) (n : Nat) :
    (lvl E (n + 1)).refresh d w = w ∧ (w.c.ders d).val = some r := by
  have hv := (kept hw d (.st 0)).res r (by rw [ht]; exact lastRes_eq h1 h2)
  refine ⟨?_, hv.2⟩
  show refresh E (lvl E n) d w = w
  unfold refresh
  rw [hv.1, hv.2]
  rw [checkDeps_false _ w (fun p hp => ⟨?_, (h3 p hp).1⟩)]
  · rfl
  · exact (((kept hw d p.1).keep (by rw [ht]; exact keep_true ((h3 p hp).1 d) h1 (h3 p hp).2)).2 p.2 hp).symm

theorem checkDeps_true {L : Lvl} : ∀ (l : List (Sig × Nat)) (w : St), (checkDeps L l w).1 = true →
    ∃ p ∈ l, (checkDeps L l w).2.c.verOf p.1 ≠ p.2
  | [], _, h => by cases h
  | (x, v) :: l, w, h => by
    unfold checkDeps at h ⊢
    split at h
    · next hv =>
      obtain ⟨p, hp, hne⟩ := checkDeps_true l _ h
      simp only [hv, ite_true]
      exact ⟨p, List.mem_cons_of_mem _ hp, hne⟩
    · next hv => simp only [hv, ite_false]; exact ⟨(x, v), List.mem_cons_self, hv⟩

/-- lib.reactivity.subscriber.update, the exception, for a derived that also reads deriveds. If IsDirty finds it dirty after its last evaluation ended,
    the cause is a change of a signal that it read, after that end: a call of *update* during the evaluation is not a cause.
    (`t2` is what happens while its dependencies are brought up to date.) -/
theorem reevaluation_cause {w : St} (hw : Steps E init w) {d : Nat} {r : Res} {t0 t1 t2 : List Ev}
    (ht : w.tr = t0 ++ .ended (.der d) r :: t1) (n : Nat) (hd : (checkDeps (lvl E n) (w.c.ders d).deps w).1 = true)
    (ht2 : (checkDeps (lvl E n) (w.c.ders d).deps w).2.tr = w.tr ++ t2) (h1 : .began (.der d) ∉ t1 ++ t2)
    (h2 : ∀ p ∈ (w.c.ders d).deps, p.1 ≠ .der d) :
    ∃ p ∈ (w.c.ders d).deps, ∃ ev ∈ t1 ++ t2, ev.changes p.1 = true := by
  obtain ⟨p, hp, hne⟩ := checkDeps_true _ _ hd
  refine ⟨p, hp, ?_⟩
  apply Classical.byContradiction
  intro hno
  have hno : ∀ ev ∈ t1 ++ t2, ev.changes p.1 = false := fun ev he => by
    cases h : ev.changes p.1
    · rfl
    · exact absurd ⟨ev, he, h⟩ hno
  have hw2 := hw.trans (checkDeps_good (E := E) (lvl_ok n) (w.c.ders d).deps w).steps
  have h1' : .began (.der d) ∉ t1 := fun h => h1 (List.mem_append_left _ h)
  have k1 := ((kept hw d p.1).keep (by rw [ht]; exact keep_true (h2 p hp) h1' (fun ev he => hno ev (List.mem_append_left _ he)))).2 p.2 hp
  -- the version is still the recorded one in the later state
  have hver : ∀ {a b : St}, Steps E a b → ∀ t, b.tr = a.tr ++ t → (∀ ev ∈ t, ev.changes p.1 = false) → b.c.verOf p.1 = a.c.verOf p.1 := by
    intro a b hs
    have snoc : ∀ {a' b' : List Ev} {t : List Ev} {ev : Ev}, a' <+: b' → b' ++ [ev] = a' ++ t →
        ∃ t', b' = a' ++ t' ∧ t = t' ++ [ev] := by
      rintro a' b' t ev ⟨t', rfl⟩ h
      exact ⟨t', rfl, by rw [List.append_assoc] at h; exact (List.append_cancel_left h).symm⟩
    induction hs with
    | refl => exact fun _ _ _ => rfl
    | quiet g _ q ih => exact fun t h1 h2 => (q.verOf _).trans (ih t h1 h2)
    | record y _ ih => exact fun t h1 h2 => (record_verOf _ _ _).trans (ih t h1 h2)
    | push y b hs' _ _ ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      exact (by cases p.1 <;> rfl : _ = _).trans (ih t' e (fun ev he => h2 ev (List.mem_append_left _ he)))
    | commitEff e r u hs' h3 h4 ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      exact (by cases p.1 <;> simp [St.on, St.emit, Core.commitEff, h3, Core.verOf] : _ = _).trans (ih t' e (fun ev he => h2 ev (List.mem_append_left _ he)))
    | commitDer d' r u hs' h3 h4 ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      refine ((commitDer_eq d' r u h3).2.1 _ (fun hx => ?_)).trans (ih t' e (fun ev he => h2 ev (List.mem_append_left _ he)))
      have := h2 (.ended (.der d') r) (by simp)
      simp [hx, Ev.changes] at this
    | @wrote w' y v hs' ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      refine Eq.trans ?_ (ih t' e (fun ev he => h2 ev (List.mem_append_left _ he)))
      have := h2 (.wrote y) (by simp)
      cases hx : p.1 with
      | st z => have h : ¬ y = z := by simpa [hx, Ev.changes] using this
                simp [St.on, St.emit, Core.verOf, put, Ne.symm h]
      | _ => rfl
    | @updated w' s hs' _ ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      refine Eq.trans ?_ (ih t' e (fun ev he => h2 ev (List.mem_append_left _ he)))
      have := h2 (.updated w'.c s (.ok .undef) (w'.c.bump s)) (by simp)
      show (w'.c.bump s).verOf p.1 = _
      rw [bump_verOf]
      split
      · next hx => simp [hx, Ev.changes] at this
      · rfl
    | refused s hs' _ ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      exact ih t' e (fun ev he => h2 ev (List.mem_append_left _ he))
    | subscribed s i r _ hs' _ _ _ ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      exact ih t' e (fun ev he => h2 ev (List.mem_append_left _ he))
    | started s i r hs' _ _ ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      exact ih t' e (fun ev he => h2 ev (List.mem_append_left _ he))
    | @released w' s f hs' ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      refine Eq.trans ?_ (ih t' e (fun ev he => h2 ev (List.mem_append_left _ he)))
      have := h2 (.released s f) (by simp)
      show (({ w'.c with stop := put w'.c.stop s none } : Core).bump s).verOf p.1 = _
      rw [bump_verOf]
      split
      · next hx => simp [hx, Ev.changes] at this
      · cases p.1 <;> rfl
    | plain ev hs' _ ih =>
      intro t h1 h2; obtain ⟨t', e, rfl⟩ := snoc hs'.prefix h1
      exact ih t' e (fun ev he => h2 ev (List.mem_append_left _ he))
    | create b _ ih => exact fun t h1 h2 => (by cases p.1 <;> rfl : _ = _).trans (ih t h1 h2)
    | kill e _ ih => exact fun t h1 h2 => (by cases p.1 <;> rfl : _ = _).trans (ih t h1 h2)
  exact hne ((hver (checkDeps_good (E := E) (lvl_ok n) (w.c.ders d).deps w).steps t2 ht2 (fun ev he => hno ev (List.mem_append_right _ he))).trans k1.symm)

/-! ### A new subscription -/

theorem sver_mono {a b : St} (h : Steps E a b) (s : Nat) : a.c.sver s ≤ b.c.sver s := by
  induction h with
  | refl => exact Nat.le_refl _
  | quiet g _ q ih => exact Nat.le_trans ih (Nat.le_of_eq (congrFun q.sver s).symm)
  | record x _ ih => exact Nat.le_trans ih (Nat.le_of_eq (record_verOf _ x (.ver s)).symm)
  | push x b _ _ _ ih => exact ih
  | commitEff e r u _ h1 _ ih => exact Nat.le_trans ih (by simp [St.on, St.emit, Core.commitEff, h1])
  | commitDer d r u _ h1 _ ih => exact Nat.le_trans ih (by simp [St.on, St.emit, Core.commitDer, h1])
  | wrote x v _ ih => exact ih
  | @updated w s' _ _ ih =>
    have : w.c.sver s ≤ (w.c.bump s').sver s := by simp only [Core.bump, put]; split <;> simp_all
    exact Nat.le_trans ih this
  | refused s _ _ ih => exact ih
  | subscribed _ _ _ _ _ _ _ _ ih => exact ih
  | started _ _ _ _ _ _ ih => exact ih
  | @released w s' f _ ih =>
    have : w.c.sver s ≤ (({ w.c with stop := put w.c.stop s' none } : Core).bump s').sver s := by
      simp only [Core.bump, put]; split <;> simp_all
    exact Nat.le_trans ih this
  | plain ev _ _ ih => exact ih
  | create b _ ih => exact ih
  | kill e _ ih => exact ih

theorem checkDeps_outdated {L : Lvl} (hL : L.OK E) {s v : Nat} : ∀ (l : List (Sig × Nat)) (w : St), (.ver s, v) ∈ l → v < w.c.sver s →
    (checkDeps L l w).1 = true
  | (x, u) :: l, w, h, hv => by
    unfold checkDeps
    split
    · next hx =>
      have hm := sver_mono (bring_good (E := E) hL x w).steps s
      rcases List.mem_cons.mp h with h | h
      · cases h; simp only [Core.verOf] at hx; omega
      · exact checkDeps_outdated hL l _ h (by omega)
    · rfl

theorem evaluate_began {L : Lvl} (hL : L.OK E) (d : Nat) (w : St) : ∃ t, (evaluate E L d w).tr = w.tr ++ .began (.der d) :: t := by
  unfold evaluate
  have := (hL.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)).steps.prefix
  obtain ⟨t, ht⟩ := this
  refine ⟨t ++ [.ended (.der d) (L.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)).1], ?_⟩
  simp only [St.on, St.emit, St.push] at ht ⊢
  rw [← ht]; simp

/-- A read of a derived that recorded an old version of a [[VersionSource]] evaluates it. -/
theorem read_outdated {w : St} {d : Nat} (hrun : w.c.running (.der d) = false) {s v : Nat} (hd : (.ver s, v) ∈ (w.c.ders d).deps)
    (hv : v < w.c.sver s) (n : Nat) : ∃ t, (getDerived (lvl E (n + 1)) d w).2.tr = w.tr ++ t ∧ .began (.der d) ∈ t := by
  unfold getDerived
  simp only [hrun, Bool.false_eq_true, ite_false]
  generalize hg : (fun c : Core => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) = g
  have hq : Quiet w.c (g w.c) := by
    rw [← hg]; dsimp only; split
    · exact (Quiet.note _ _).trans (Quiet.setConn _ _ _)
    · exact Quiet.note _ _
  have hrun' : (w.on g).c.running (.der d) = false := (running_of_runs (by simp [St.on, hq.runs]) _).trans hrun
  have h1 : ∃ t, ((lvl E (n + 1)).refresh d (w.on g)).tr = w.tr ++ t ∧ .began (.der d) ∈ t := by
    show ∃ t, (refresh E (lvl E n) d (w.on g)).tr = w.tr ++ t ∧ .began (.der d) ∈ t
    unfold refresh
    simp only [hrun', Bool.false_eq_true, ite_false]
    split
    · obtain ⟨t, ht⟩ := evaluate_began (E := E) (lvl_ok n) d (w.on g)
      exact ⟨_, ht, List.mem_cons_self⟩
    · have hd' : (.ver s, v) ∈ ((w.on g).c.ders d).deps := (hq.ders d).2.2 ▸ hd
      have hv' : v < (w.on g).c.sver s := by simpa [St.on, hq.sver] using hv
      rw [checkDeps_outdated (E := E) (lvl_ok n) _ _ hd' hv']
      simp only [ite_true]
      obtain ⟨t, ht⟩ := evaluate_began (E := E) (lvl_ok n) d (checkDeps (lvl E n) ((w.on g).c.ders d).deps (w.on g)).2
      obtain ⟨t', ht'⟩ := (checkDeps_good (E := E) (lvl_ok n) ((w.on g).c.ders d).deps (w.on g)).steps.prefix
      exact ⟨t' ++ .began (.der d) :: t, by rw [ht, ← ht']; simp [St.on], by simp⟩
  obtain ⟨t, ht, hb⟩ := h1
  generalize (lvl E (n + 1)).refresh d (w.on g) = w1 at ht
  have h2 : ∀ b : Bool, ∃ t', (if b = true then (lvl E (n + 1)).connect d w1 else (.ok .undef, w1)).2.tr = w1.tr ++ t' := by
    intro b; split
    · obtain ⟨t', h⟩ := ((lvl_ok (E := E) (n + 1)).connect d w1).steps.prefix; exact ⟨t', h.symm⟩
    · exact ⟨[], by simp⟩
  obtain ⟨t', ht'⟩ := h2 (w.c.readerConnected && !(w.c.ders d).conn && (w.c.ders d).val.isSome)
  refine ⟨t ++ t', ?_, List.mem_append_left _ hb⟩
  rw [← List.append_assoc, ← ht, ← ht']
  split <;> rfl

/-- lib.reactivity.subscriber.update, for a derived that is read after the call, by any code (in an effect, in another derived, outside every reaction), also if an evaluation in progress
    that had read the derived made the call: in any state `w` of an execution, if the derived called *subscribe*, that evaluation ended, *update* was called, and the derived
    has not been evaluated since, then a read of it evaluates it before it returns. -/
theorem update_reread_derived {w : St} (hw : Steps E init w) (hc : E.variant = .client) {d s : Nat} {t0 t1 t2 : List Ev}
    {pre post pre' post' : Core} {inner : List Ev} {r r' : Res} {v : Val}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .updated pre' s (.ok v) post' :: t2) (hx : pre.active = some (.der d))
    (he : .ended (.der d) r' ∈ t1) (h1 : .began (.der d) ∉ t1) (h2 : .began (.der d) ∉ t2) (n : Nat) :
    ∃ t, (getDerived (lvl E (n + 1)) d w).2.tr = w.tr ++ t ∧ .began (.der d) ∈ t := by
  have hrun : w.c.running (.der d) = false := by
    have hp := ph_steps hw inv_init (.der d) s (PhInv.out _ _ _)
    rw [ht, phase_low hc hx h1 h2 ⟨r', he⟩ (show Ev.incr s (.updated pre' s (.ok v) post') from rfl)] at hp
    exact hp.ended (.inr ⟨rfl, d, rfl⟩)
  obtain ⟨u, hu, hlt⟩ := outdated hw hc ht hx h1 h2 ⟨r', he⟩ rfl hrun
  exact read_outdated hrun hu hlt n

/-- lib.reactivity.subscriber.resubscribe-derived. A derived called *subscribe* and that evaluation ended (it was read while subscribed);
    then the subscription ended (`released`, step 2.c.iii.1.b: the last subscriber was gone, with or without a stop function); the
    derived has not been evaluated since. Then the next read of it, in any reaction or outside, evaluates it. `w` is any
    state of an execution, for example that of the run of an effect of the new subscription. -/
theorem resubscribe_reevaluates {w : St} (hw : Steps E init w) (hc : E.variant = .client) {d s : Nat} {t0 t1 t2 : List Ev}
    {pre post : Core} {inner : List Ev} {r r' : Res} {f : Option Val}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .released s f :: t2) (hx : pre.active = some (.der d))
    (he : .ended (.der d) r' ∈ t1) (h1 : .began (.der d) ∉ t1) (h2 : .began (.der d) ∉ t2) (n : Nat) :
    ∃ t, (getDerived (lvl E (n + 1)) d w).2.tr = w.tr ++ t ∧ .began (.der d) ∈ t := by
  have hrun : w.c.running (.der d) = false := by
    have hp := ph_steps hw inv_init (.der d) s (PhInv.out _ _ _)
    rw [ht, phase_low hc hx h1 h2 ⟨r', he⟩ (show Ev.incr s (.released s f) from rfl)] at hp
    exact hp.ended (.inr ⟨rfl, d, rfl⟩)
  obtain ⟨v, hv, hlt⟩ := outdated hw hc ht hx h1 h2 ⟨r', he⟩ rfl hrun
  exact read_outdated hrun hv hlt n

/-- lib.reactivity.subscriber.resubscribe-derived, for programs: the last statement reads the derived. -/
theorem resubscribe_program (E : Env) (p : List Stmt) (hc : E.variant = .client) {n : Nat} (hn : E.depth = n + 2) {d s : Nat} {t0 t1 t2 : List Ev}
    {pre post : Core} {inner : List Ev} {r r' : Res} {f : Option Val}
    (ht : (run E p).tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .released s f :: t2) (hx : pre.active = some (.der d))
    (he : .ended (.der d) r' ∈ t1) (h1 : .began (.der d) ∉ t1) (h2 : .began (.der d) ∉ t2) (k : Res → Code) :
    ∃ t, (run E (p ++ [.act (.derived d k)])).tr = (run E p).tr ++ t ∧ .began (.der d) ∈ t := by
  obtain ⟨t, h3, h4⟩ := resubscribe_reevaluates (run_steps E p).1 hc ht hx he h1 h2 n
  have h5 := (exec_good (E := E) (lvl_ok (n + 1)) (k (getDerived (lvl E (n + 1)) d (run E p)).1) (getDerived (lvl E (n + 1)) d (run E p)).2).steps.prefix
  obtain ⟨t', h6⟩ := h5
  refine ⟨t ++ (t' ++ [.acted (exec E (lvl E (n + 1)) (.derived d k) (run E p)).1]), ?_, List.mem_append_left _ h4⟩
  have : run E (p ++ [.act (.derived d k)]) = step E (run E p) (.act (.derived d k)) := by simp [run]
  rw [this]
  simp only [step, hn, lvl, St.emit]
  rw [← List.append_assoc, ← h3, ← List.append_assoc, h6]
  rfl

end Pkg20StdlibReactivity06
end SvelteStdlib
