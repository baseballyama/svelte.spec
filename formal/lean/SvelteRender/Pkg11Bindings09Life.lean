/-
  Annex D.6 (SvelteRender), work package 11-bindings-09: when the binding effect does not run, and what a binding does after its
  destruction.

  The theorems of `Pkg11Bindings09Reqs.lean` and `Pkg11Bindings09Media.lean` say that a flush runs the binding effect if the bound value is
  another one than the effect has seen. `runs_only_on_change` is the other half of "and whenever the bound value changes": nothing else
  makes it run, so a flush never undoes a change of the element by the host. `listeners_stay` and `silent_after_destroy` say for each
  binding whether its listeners outlive it.
-/
import SvelteRender.Pkg11Bindings09Media

namespace SvelteRender.Pkg11Bindings09

variable {S V N : Type} [DecidableEq N] {Y : Sys S V N}

/-! ## The binding effect runs only after a change -/

/-- The values that [[Get]] returned to the runs of the binding effect, in order. -/
def runs (l : List (Act V N)) : List V := l.filterMap Act.ran

/-- No step of `xs` from the state `st` changes a signal that [[Get]] read. -/
def Unchanged (Y : Sys S V N) (k : Kind) : St S V N → List (Step S V N) → Prop
  | _, [] => True
  | st, x :: xs => Y.dep st.s (step Y k st x).s = false ∧ Unchanged Y k (step Y k st x) xs

omit [DecidableEq N] in
theorem runs_append (l l' : List (Act V N)) : runs (l ++ l') = runs l ++ runs l' := List.filterMap_append ..

omit [DecidableEq N] in
theorem runs_set (l : List (Act V N)) (o : Out V N) : runs (l ++ [.set o]) = runs l := by simp [runs, Act.ran]

theorem handler_quiet (k : Kind) (st : St S V N) : runs (handler Y k st).log = runs st.log ∧
    (st.due = false → Y.dep st.s (handler Y k st).s = false → (handler Y k st).due = false) := by
  cases k <;> simp only [handler] <;> repeat' split
  all_goals first
    | exact ⟨by trivial, fun h _ => h⟩
    | (refine ⟨by simp [assign, runs_set], fun h h' => ?_⟩; simp_all [assign])

theorem runEffect_done (k : Kind) (hk : k.effect.isSome = true) (st : St S V N) : (runEffect Y k st).due = false := by
  cases h : st.due with
  | false => rw [runEffect_idle k h, h]
  | true => exact (runEffect_due k hk h).2.2.1

/-- After a flush, the binding effect has nothing to do and the effect that runs once has run. -/
theorem flush_done {k : Kind} (hk : k.effect.isSome = true) {st : St S V N} (hc : Ctl k st) (ha : st.alive = true) :
    (step Y k st .flush).due = false ∧ (step Y k st .flush).inserted = true ∧ (step Y k st .flush).once = false := by
  have ho : st.once = true → k.once = true := by rw [hc.once]; simp only [Bool.and_eq_true]; exact fun h => h.1.2
  have p1 := pass_ctl (Y := Y) k st ho
  have p2 := pass_ctl (Y := Y) k (pass Y k st) (by rw [p1.2.2.1]; simp)
  simp only [step, ha, ite_true]
  refine ⟨?_, p2.2.2.2.2.1, p2.2.2.1⟩
  have h1 := p1.2.2.1
  generalize pass Y k st = q at h1
  rw [pass_eq]
  cases he : k.effect with
  | none => rw [he] at hk; cases hk
  | some b =>
    cases b
    · simp only [Option.some.injEq, Bool.false_eq_true, ite_true, ite_false]
      rw [runOnce_idle k (by rw [(runEffect_ctl _ _).1.once, (inserting_eq q).2.2.2.2.1, h1])]
      exact runEffect_done k hk _
    · simp only [Option.some.injEq, Bool.true_eq_false, ite_true, ite_false]
      rw [runOnce_idle k (by rw [(inserting_eq _).2.2.2.2.1, (runEffect_ctl _ _).1.once, h1]), (inserting_eq _).2.2.1]
      exact runEffect_done k hk _

/-- A step from a state in which the effects have nothing to do, if it changes no signal that [[Get]] read. -/
theorem step_idle (k : Kind) {st : St S V N} (h1 : st.due = false) (h2 : st.inserted = true) (h3 : st.once = false)
    (x : Step S V N) (hd : Y.dep st.s (step Y k st x).s = false) :
    (step Y k st x).due = false ∧ (step Y k st x).inserted = true ∧ (step Y k st x).once = false ∧
      runs (step Y k st x).log = runs st.log := by
  have hh := handler_quiet (Y := Y) k st
  have hc := handler_ctl (Y := Y) k st
  have hh' := handler_quiet (Y := Y) k { st with raf := false }
  have hc' := handler_ctl (Y := Y) k { st with raf := false }
  have set1 : ∀ o : Out V N, Y.dep st.s (assign Y o st).s = false → (assign Y o st).due = false := fun o h => by
    simpa [assign, h1] using h
  cases x <;> simp only [step] at hd ⊢
  case prog f => exact ⟨by rw [h1, hd]; rfl, h2, h3, by trivial⟩
  case event t =>
    split at hd <;> rename_i h <;> simp only [h, ite_true, ite_false]
    · exact ⟨hh.2 h1 hd, hc.inserted.trans h2, hc.once.trans h3, hh.1⟩
    · exact ⟨h1, h2, h3, by trivial⟩
  case frame =>
    split at hd <;> rename_i h <;> simp only [h, ite_true]
    · exact ⟨hh'.2 h1 hd, hc'.inserted.trans h2, hc'.once.trans h3, hh'.1⟩
    · exact ⟨h1, h2, h3, by trivial⟩
  case report b e =>
    split at hd <;> rename_i h <;> simp only [h, ite_true]
    · cases k <;> first
        | exact ⟨h1, h2, h3, by trivial⟩
        | exact ⟨set1 _ hd, h2, h3, by simp [assign, runs_set]⟩
    · exact ⟨h1, h2, h3, by trivial⟩
  case reject r =>
    split at hd <;> rename_i h <;> simp only [h, ite_true, ite_false]
    · exact ⟨h1, h2, h3, by trivial⟩
    · exact ⟨by simpa [assign, h1] using hd, h2, h3, by simp [assign, runs, Act.ran]⟩
  case flush =>
    have hp : pass Y k st = st := pass_idle k h2 h3 (fun _ => h1)
    rw [hp, hp, ite_self]
    exact ⟨h1, h2, h3, by trivial⟩
  case destroy => exact ⟨h1, h2, by trivial, by trivial⟩
  all_goals exact ⟨h1, h2, h3, by trivial⟩

/-- **The binding effect runs only when the bound value may have changed** (bind.open, bind.indeterminate, bind.media.current-time,
    bind.media.paused, bind.media.playback-rate; sec-bind-runtime-two-way), for every binding with a binding effect: after a flush,
    whatever the host does to the element, whatever events, frames and settled promises follow and however many flushes, the effect does
    not run again unless a step changes a signal that [[Get]] read. So no flush writes the bound value over a property that the host has
    changed, and none calls `play()` or `pause()` again. -/
theorem runs_only_on_change {name : String} (hk : (kindOf name).effect.isSome = true) {s : S} {el : El V N} {st : St S V N}
    (h : Reached Y name s el st) (ha : st.alive = true) (xs : List (Step S V N))
    (hu : Unchanged Y (kindOf name) (step Y (kindOf name) st .flush) xs) :
    runs (xs.foldl (step Y (kindOf name)) (step Y (kindOf name) st .flush)).log = runs (step Y (kindOf name) st .flush).log := by
  have h0 := flush_done (Y := Y) hk h.ctl ha
  generalize step Y (kindOf name) st .flush = q at h0 hu
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    have hs := step_idle (kindOf name) h0.1 h0.2.1 h0.2.2 x hu.1
    exact (ih _ ⟨hs.1, hs.2.1, hs.2.2.1⟩ hu.2).trans hs.2.2.2

/-- The bindings that `runs_only_on_change` is about. -/
theorem with_effect : ∀ name ∈ ["open", "indeterminate", "currentTime", "paused", "playbackRate"],
    (kindOf name).effect.isSome = true := by
  intro name h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Without a run of the binding effect, a flush writes nothing to the element: each operation on the element that a flush performs
    follows a run of the effect in the same flush. -/
theorem flush_writes {name : String} {s : S} {el : El V N} {st : St S V N} (h : Reached Y name s el st)
    (hq : runs (step Y (kindOf name) st .flush).log = runs st.log) :
    ∃ l, (step Y (kindOf name) st .flush).log = st.log ++ l ∧ ∀ a ∈ l, a = .insert ∨ ∃ o, a = .set o := by
  have hc := h.ctl
  generalize kindOf name = k at hc hq ⊢
  have no : ∃ l, st.log = st.log ++ l ∧ ∀ a ∈ l, a = Act.insert ∨ ∃ o, a = .set o := ⟨[], by simp, by simp⟩
  -- what a state on the way through the flush has added, if the effect has not run so far
  let P : St S V N → Prop := fun st' => ∃ l, st'.log = st.log ++ l ∧ (runs l = [] → ∀ a ∈ l, a = .insert ∨ ∃ o, a = .set o)
  have add : ∀ (st1 st2 : St S V N) (l : List (Act V N)), P st1 → st2.log = st1.log ++ l →
      (runs l = [] → ∀ a ∈ l, a = .insert ∨ ∃ o, a = .set o) → P st2 := by
    rintro st1 st2 l ⟨l1, e1, h1⟩ e2 h2
    refine ⟨l1 ++ l, by rw [e2, e1, List.append_assoc], fun hr a ha => ?_⟩
    rw [runs_append, List.append_eq_nil_iff] at hr
    rcases List.mem_append.1 ha with ha | ha
    · exact h1 hr.1 a ha
    · exact h2 hr.2 a ha
  have pas : ∀ st1, P st1 → P (pass Y k st1) := pass_induct (P := P) k
    (fun hk st1 h1 => by
      cases hd : st1.due with
      | false => rw [runEffect_idle k hd]; exact h1
      | true =>
        refine add _ _ _ h1 (runEffect_due (Y := Y) k hk hd).1 (fun hr => ?_)
        exfalso
        revert hr hk
        cases k <;> simp [effActs, runs, Act.ran, Kind.effect])
    (fun st1 h1 => add _ _ _ h1 (inserting_eq st1).1 (fun _ a ha => by
      split at ha
      · cases ha
      · exact .inl (List.mem_singleton.1 ha)))
    (fun st1 h1 => by
      unfold runOnce
      split
      · exact h1
      · cases k <;> first
          | exact h1
          | exact add _ _ [.set _] h1 rfl (fun _ a ha => .inr ⟨_, List.mem_singleton.1 ha⟩))
  simp only [step] at hq ⊢
  split at hq <;> rename_i ha <;> simp only [ha, ite_true, Bool.false_eq_true, ite_false]
  · obtain ⟨l, e, hl⟩ := pas _ (pas st ⟨[], by simp, by simp⟩)
    refine ⟨l, e, hl ?_⟩
    rw [e, runs_append] at hq
    exact List.append_right_eq_self.1 hq
  · exact no

/-! ## After the destruction -/

/-- **The listeners of BindProperty stay** (bind.natural-size, bind.media.event-table; sec-bindproperty step 2, which nothing undoes):
    also after the destruction of the binding, each of its events assigns the property as it is then. (For `open` and `indeterminate`
    this is `TwoWayOn.event`.) -/
theorem listeners_stay {name e : String} (hn : (name, e) ∈ [("naturalWidth", "load"), ("naturalHeight", "load"),
    ("duration", "durationchange"), ("videoWidth", "resize"), ("videoHeight", "resize")]) {s : S} {el : El V N} {st : St S V N}
    (h : Reached Y name s el st) (t : String) : (step Y (kindOf name) st (.event t)).log =
      st.log ++ (if t = e then [.set (.raw (st.el.raw name))] else []) := by
  have hk : kindOf name = .read name [e] true := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hn
    rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hc := h.ctl
  rw [hk] at hc ⊢
  have hh : st.heard = [e] := by
    cases ha : st.alive with
    | true => rw [hc.heard ha]; simp [Kind.events]
    | false => rw [(hc.gone ha).1]; rfl
  simp only [step, hh, List.mem_singleton]
  split <;> simp [handler, assign]

/-- **The other bindings are silent after their destruction** (bind.media.event-table, bind.media.current-time, bind.media.paused,
    bind.media.playback-rate): no event, animation frame, report or flush makes them assign or touch the element. Only a promise of
    `play()` that is still pending can reject later (`bind_paused`, 4). -/
theorem silent_after_destroy {name : String} (hn : name ∈ ["buffered", "seekable", "played", "seeking", "ended", "readyState",
    "currentTime", "paused", "playbackRate"]) {s : S} {el : El V N} {st : St S V N} (h : Reached Y name s el st)
    (xs : List (Step S V N)) (hx : ∀ r, Step.reject r ∉ xs) :
    (xs.foldl (step Y (kindOf name)) (step Y (kindOf name) st .destroy)).log = st.log := by
  have hk : (kindOf name).keeps = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h0 : (step Y (kindOf name) st .destroy).heard = [] ∧ (step Y (kindOf name) st .destroy).raf = false ∧
      (step Y (kindOf name) st .destroy).alive = false ∧ (step Y (kindOf name) st .destroy).obs = [] ∧
      (step Y (kindOf name) st .destroy).log = st.log := by simp [step, hk]
  generalize step Y (kindOf name) st .destroy = d at h0
  induction xs generalizing d with
  | nil => exact h0.2.2.2.2
  | cons x xs ih =>
    refine ih (fun r hr => hx r (List.mem_cons_of_mem _ hr)) _ ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := h0
    cases x
    case reject r => exact absurd (List.mem_cons_self ..) (hx r)
    all_goals simp_all [step]

end SvelteRender.Pkg11Bindings09
