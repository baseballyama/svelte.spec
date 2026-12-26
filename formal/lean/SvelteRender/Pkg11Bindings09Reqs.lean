/-
  Annex D.6 (SvelteRender), work package 11-bindings-09: the requirements of sec-bind-open, sec-bind-targets-table (`indeterminate`),
  sec-bind-image and sec-bind-media, on every state that a run of the binding of a name reaches.

  The theorems start from the name of the binding and give the actions of every step: which steps assign, with which value, and which
  operations are performed on the element. Hidden variables of the machine do not occur in the conditions: "the last value read or
  written", "the last known value", "the last assigned array" and "the bound value has changed" are read from the recorded actions.
-/
import SvelteRender.Pkg11Bindings09Inv

namespace SvelteRender.Pkg11Bindings09

variable {S V N : Type} [DecidableEq N] {Y : Sys S V N}

/-- `st` is reached by a run of the binding `name` that is set up in the program state `s` on the element `el`. -/
def Reached (Y : Sys S V N) (name : String) (s : S) (el : El V N) (st : St S V N) : Prop :=
  ∃ steps, run Y name s el steps = st

theorem Reached.ctl {name : String} {s : S} {el : El V N} {st : St S V N} (h : Reached Y name s el st) : Ctl (kindOf name) st := by
  obtain ⟨steps, rfl⟩ := h; exact run_ctl _ _ _ _

theorem Reached.hist (hY : Y.Tracks) {name : String} {s : S} {el : El V N} {st : St S V N} (h : Reached Y name s el st) :
    Hist Y (kindOf name) (Y.acc.get s) st := by
  obtain ⟨steps, rfl⟩ := h; exact run_hist hY _ _ _ _

theorem Reached.snoc {name : String} {s : S} {el : El V N} {st : St S V N} (h : Reached Y name s el st) (x : Step S V N) :
    Reached Y name s el (step Y (kindOf name) st x) := by
  obtain ⟨steps, rfl⟩ := h; exact ⟨steps ++ [x], run_snoc _ _ _ _ _⟩

/-- Induction over the steps of a run. -/
theorem Reached.induct (P : St S V N → Prop) {name : String} {s : S} {el : El V N} {st : St S V N} (h : Reached Y name s el st)
    (h0 : P (setup Y (kindOf name) s el)) (hs : ∀ st x, Reached Y name s el st → P st → P (step Y (kindOf name) st x)) : P st := by
  obtain ⟨steps, rfl⟩ := h
  suffices ∀ n, ∀ steps : List (Step S V N), steps.length = n → P (run Y name s el steps) from this _ steps rfl
  intro n
  induction n with
  | zero => intro steps hl; rw [List.length_eq_zero_iff.1 hl]; exact h0
  | succ n ih =>
    intro steps hl
    have hne : steps ≠ [] := by rintro rfl; cases hl
    rw [← List.dropLast_concat_getLast hne, run_snoc]
    exact hs _ _ ⟨_, rfl⟩ (ih steps.dropLast (by simp [hl]))

/-! ## The binding effect in a flush -/

/-- The number of calls of `play()`. -/
def plays (l : List (Act V N)) : Nat := l.countP (fun a => match a with | .play => true | _ => false)

omit [DecidableEq N] in
theorem plays_run (v : V) (l : List (Act V N)) : plays (.run v :: l) = plays l := by simp [plays]

/-- The actions of a run of the binding effect in the state `st`. -/
def effActs (Y : Sys S V N) (k : Kind) (st : St S V N) : List (Act V N) :=
  let v := Y.acc.get st.s
  match k with
  | .twoWay p _ => [.run v, .put p v]
  | .time => .run v :: (match Y.js.toNum v with | some n => if st.last = some n then [] else [.putTime n] | none => [])
  | .paused => .run v :: (if Y.js.toBool v = st.el.paused then [] else if Y.js.toBool v then [.pause] else [.play])
  | .rate => .run v :: (match Y.js.toNum v with | some n => if n = st.el.rate then [] else [.putRate n] | none => [])
  | _ => []

theorem runEffect_idle (k : Kind) {st : St S V N} (h : st.due = false) : runEffect Y k st = st := by simp [runEffect, h]

theorem runEffect_due (k : Kind) {st : St S V N} (hk : k.effect.isSome = true) (h : st.due = true) :
    (runEffect Y k st).log = st.log ++ effActs Y k st ∧ (runEffect Y k st).s = st.s ∧ (runEffect Y k st).due = false ∧
      (runEffect Y k st).el = replayE Y (effActs Y k st) st.el ∧
      (runEffect Y k st).plays = st.plays + plays (effActs Y k st) := by
  unfold plays
  cases k <;> simp only [Kind.effect, Option.isSome_none, Bool.false_eq_true] at hk <;>
    simp only [runEffect, effActs, h, Bool.not_true, Bool.false_eq_true, ite_false]
  case twoWay p e => simp [replayE]
  case time => repeat' split
               all_goals simp_all [replayE]
  case paused => repeat' split
                 all_goals simp_all [replayE]
  case rate => repeat' split
               all_goals simp_all [replayE]

omit [DecidableEq N] in
theorem inserting_eq (st : St S V N) : (inserting Y st).log = st.log ++ (if st.inserted then [] else [.insert]) ∧
    (inserting Y st).s = st.s ∧ (inserting Y st).due = st.due ∧ (inserting Y st).inserted = true ∧
    (inserting Y st).once = st.once ∧ (inserting Y st).last = st.last ∧ (inserting Y st).plays = st.plays ∧
    (inserting Y st).el = (if st.inserted then st.el else Y.host.insert st.el) := by
  unfold inserting
  split
  · rename_i h; simp [h]
  · simp

omit [DecidableEq N] in
theorem inserting_idle {st : St S V N} (h : st.inserted = true) : inserting Y st = st := by simp [inserting, h]

omit [DecidableEq N] in
theorem runOnce_idle (k : Kind) {st : St S V N} (h : st.once = false) : runOnce Y k st = st := by simp [runOnce, h]

/-- A traversal in which nothing is due. -/
theorem pass_idle (k : Kind) {st : St S V N} (h1 : st.inserted = true) (h2 : st.once = false)
    (h3 : k.effect.isSome = true → st.due = false) : pass Y k st = st := by
  have he : ∀ b, k.effect = some b → runEffect Y k st = st := fun b hb => runEffect_idle k (h3 (by rw [hb]; rfl))
  rw [pass_eq]
  cases hk : k.effect with
  | none => simp [inserting_idle h1, runOnce_idle k h2]
  | some b => cases b <;> simp [inserting_idle h1, runOnce_idle k h2, he _ hk]

/-- A flush of a binding whose binding effect is a render effect: the effect runs if it is due, then new content is inserted. -/
theorem flush_render {k : Kind} (hk : k.effect = some true) {st : St S V N} (hc : Ctl k st) (ha : st.alive = true) :
    let st' := step Y k st .flush
    st'.log = st.log ++ (if st.due then effActs Y k st else []) ++ (if st.inserted then [] else [.insert]) ∧ st'.s = st.s ∧
      st'.due = false := by
  have hno : k.once = false := by cases k <;> simp_all [Kind.effect, Kind.once]
  have ho : st.once = false := by rw [hc.once, hno]; simp
  have hp : ∀ st : St S V N, st.once = false → pass Y k st = inserting Y (runEffect Y k st) := by
    intro st h
    rw [pass_eq]
    simp only [hk, Option.some.injEq, Bool.true_eq_false, ite_true, ite_false]
    exact runOnce_idle k (by rw [(inserting_eq _).2.2.2.2.1, (runEffect_ctl k st).1.once, h])
  have hd : (runEffect Y k st).due = false ∧ (runEffect Y k st).s = st.s ∧
      (runEffect Y k st).log = st.log ++ (if st.due then effActs Y k st else []) := by
    cases h : st.due with
    | false => rw [runEffect_idle k h]; simp [h]
    | true => have := runEffect_due (Y := Y) k (by rw [hk]; rfl) h; exact ⟨this.2.2.1, this.2.1, this.1⟩
  have hi := inserting_eq (Y := Y) (runEffect Y k st)
  have h2 : pass Y k (pass Y k st) = inserting Y (runEffect Y k st) := by
    rw [hp st ho]
    exact pass_idle k hi.2.2.2.1 (by rw [hi.2.2.2.2.1, (runEffect_ctl k st).1.once, ho]) (fun _ => by rw [hi.2.2.1, hd.1])
  simp only [step, ha, ite_true, h2]
  exact ⟨by rw [hi.1, hd.2.2, (runEffect_ctl k st).1.inserted], hi.2.1.trans hd.2.1, hi.2.2.1.trans hd.1⟩

/-- A flush of a binding without a binding effect. -/
theorem flush_none {k : Kind} (hk : k.effect = none) {st : St S V N} (ha : st.alive = true) (ho : st.once = false) :
    (step Y k st .flush).log = st.log ++ (if st.inserted then [] else [.insert]) ∧ (step Y k st .flush).s = st.s := by
  have hi := inserting_eq (Y := Y) st
  have h1 : pass Y k st = inserting Y st := by
    rw [pass_eq]; simp only [hk, reduceCtorEq, ite_false]; exact runOnce_idle k (by rw [hi.2.2.2.2.1, ho])
  have h2 : pass Y k (inserting Y st) = inserting Y st :=
    pass_idle k hi.2.2.2.1 (by rw [hi.2.2.2.2.1, ho]) (fun h => by rw [hk] at h; cases h)
  simp only [step, ha, ite_true, h1, h2]
  exact ⟨hi.1, hi.2.1⟩

/-! ## Two-way bindings of one property (bind.open, bind.indeterminate) -/

/-- No promise of `play()` is ever pending for the other bindings. -/
theorem Reached.plays {name : String} {s : S} {el : El V N} {st : St S V N} (h : Reached Y name s el st)
    (hk : kindOf name ≠ .paused) : st.plays = 0 := by
  have hh : ∀ st : St S V N, (handler Y (kindOf name) st).plays = st.plays := by
    intro st
    generalize kindOf name = k
    cases k <;> simp only [handler] <;> repeat' split
    all_goals rfl
  have he : ∀ st : St S V N, st.plays = 0 → (runEffect Y (kindOf name) st).plays = 0 := by
    intro st h
    revert hk
    generalize kindOf name = k
    intro hk
    unfold runEffect
    split
    · exact h
    · cases k <;> dsimp only <;> repeat' split
      all_goals first | exact h | exact absurd rfl hk
  refine h.induct (fun st => st.plays = 0) ?_ ?_
  · revert hh he hk
    generalize kindOf name = k
    intro hk hh he
    unfold setup
    cases k <;> dsimp only
    case twoWay => exact he _ rfl
    case time => exact he _ rfl
    case read => exact hh _
    case ranges => exact hh _
    case paused => exact absurd rfl hk
    all_goals rfl
  · intro st x _ h
    cases x <;> simp only [step]
    case prog f => exact h
    case host f => exact h
    case event t =>
      split
      · exact (hh _).trans h
      · exact h
    case frame =>
      split
      · exact (hh _).trans h
      · exact h
    case report b e =>
      split
      · split <;> exact h
      · exact h
    case resolve => simp [h]
    case reject r => simp [h]
    case flush =>
      split
      · have hp : ∀ st : St S V N, st.plays = 0 → (pass Y (kindOf name) st).plays = 0 :=
          pass_induct (P := fun st => st.plays = 0) _ (fun _ => he) (fun st h => ((inserting_eq st).2.2.2.2.2.2.1).trans h)
            (fun st h => by unfold runOnce; repeat' split
                            all_goals exact h)
        exact hp _ (hp _ h)
      · exact h
    case destroy => exact h

/-- Only `bind:currentTime` requests animation frames. -/
theorem Reached.noFrame {name : String} (hk : kindOf name ≠ .time) {s : S} {el : El V N} {st : St S V N}
    (h : Reached Y name s el st) : st.raf = false := by
  have hh : ∀ st : St S V N, (handler Y (kindOf name) st).raf = st.raf := fun st => by rw [handler_raf]; simp [hk]
  refine h.induct (fun st => st.raf = false) ?_ ?_
  · revert hh hk
    generalize kindOf name = k
    intro hk hh
    unfold setup
    cases k <;> dsimp only
    case twoWay => exact (runEffect_ctl _ _).2.1
    case time => exact absurd rfl hk
    case read => exact hh _
    case ranges => exact hh _
    case paused =>
      split
      · exact hh _
      · rfl
    all_goals rfl
  · intro st x hc h
    cases x <;> simp only [step]
    case flush =>
      split
      · have hp : ∀ st : St S V N, st.raf = false → (pass Y (kindOf name) st).raf = false :=
          pass_induct (P := fun st => st.raf = false) _ (fun _ st h => (runEffect_ctl _ st).2.1.trans h)
            (fun st h => by unfold inserting; split <;> exact h) (fun st h => by unfold runOnce; repeat' split
                                                                                 all_goals exact h)
        exact hp _ (hp _ h)
      · exact h
    all_goals
      repeat' split
      all_goals first | exact h | rfl | exact (hh _).trans h | exact hh _

/-- The value of the last assignment of a property of the element. -/
def Act.putVal : Act V N → Option V
  | .put _ v => some v
  | _ => none

/-- What BindProperty with a binding effect does for the property `p` and the event `e`: the behavior that sec-bindproperty gives a
    two-way binding, for every run. (sec-bindproperty, bind.property.bidirectional)

    - `mount`: at the setup the bound value is written to the property; nothing is assigned.
    - `event`: an event assigns the property as it is then, exactly if its type is `e`.
    - `flush`: if the bound value is another one than the last that the effect has seen, the effect writes it to the property; it
      assigns nothing. After each flush the last value written is the bound value.
    - `quiet`: no other step does anything. -/
structure TwoWayOn (Y : Sys S V N) (name p e : String) : Prop where
  mount : ∀ s el, (run Y name s el []).log = [.run (Y.acc.get s), .put p (Y.acc.get s)] ∧ (run Y name s el []).s = s ∧
    (run Y name s el []).el = Y.host.put p (Y.acc.get s) el
  event : ∀ s el st, Reached Y name s el st → ∀ t,
    (step Y (kindOf name) st (.event t)).log = st.log ++ (if t = e then [.set (.raw (st.el.raw p))] else []) ∧
      (step Y (kindOf name) st (.event t)).s = if t = e then Y.acc.set (Y.js.of (.raw (st.el.raw p))) st.s else st.s
  flush : ∀ s el st, Reached Y name s el st → st.alive = true →
    let v := Y.acc.get st.s
    let st' := step Y (kindOf name) st .flush
    (∃ i, (i = [] ∨ i = [.insert]) ∧ (st'.log = st.log ++ [.run v, .put p v] ++ i ∨
      lastOf Act.ran st.log = some v ∧ st'.log = st.log ++ i)) ∧
      st'.s = st.s ∧ lastOf Act.putVal st'.log = some v
  quiet : ∀ s el st, Reached Y name s el st → ∀ x, (∀ t, x ≠ .event t) → x ≠ .flush →
    (step Y (kindOf name) st x).log = st.log

omit [DecidableEq N] in
theorem insert_list (b : Bool) : (if b then [] else [Act.insert] : List (Act V N)) = [] ∨
    (if b then [] else [Act.insert] : List (Act V N)) = [.insert] := by cases b <;> simp

theorem twoWay_put {name p e : String} (hk : kindOf name = .twoWay p e) {s : S} {el : El V N} {st : St S V N}
    (h : Reached Y name s el st) : lastOf Act.putVal st.log = lastOf Act.ran st.log := by
  refine h.induct (fun st => lastOf Act.putVal st.log = lastOf Act.ran st.log) ?_ ?_
  · simp [hk, setup, base, runEffect, Kind.effect, Act.putVal, Act.ran]
  · intro st x hc h
    have hc := hc.ctl
    rw [hk] at hc ⊢
    cases x <;> simp only [step]
    case flush =>
      split
      · rename_i ha
        have := (flush_render (Y := Y) rfl hc ha).1
        simp only [step, ha, ite_true] at this
        rw [this]
        simp only [lastOf_append, h]
        split <;> split <;> simp [effActs, Act.putVal, Act.ran]
      · exact h
    all_goals
      repeat' split
      all_goals first | exact h | simpa [handler, assign, lastOf_append, Act.putVal, Act.ran] using h

theorem twoWay_on (hY : Y.Tracks) {name p e : String} (hk : kindOf name = .twoWay p e) : TwoWayOn Y name p e where
  mount s el := by simp [run, hk, setup, base, runEffect, Kind.effect]
  event s el st h t := by
    have hc := h.ctl
    rw [hk] at hc ⊢
    have hh : st.heard = [e] := by
      cases ha : st.alive with
      | true => rw [hc.heard ha]; rfl
      | false => rw [(hc.gone ha).1]; rfl
    simp only [step, hh, List.mem_singleton]
    split <;> simp [handler, assign]
  flush s el st h ha := by
    have hc := h.ctl
    have hi := h.hist hY
    have hp := twoWay_put (Y := Y) hk (s := s) (el := el) (st := step Y (kindOf name) st .flush)
      (h.snoc _)
    have hi' := step_hist hY .flush hi
    rw [hk] at hc hi hp hi' ⊢
    have hf := flush_render (Y := Y) (k := .twoWay p e) rfl hc ha
    refine ⟨⟨_, insert_list st.inserted, ?_⟩, hf.2.1, ?_⟩
    · cases hd : st.due with
      | true => left; rw [hf.1]; simp [hd, effActs]
      | false => right; exact ⟨hi.seen rfl hd, by rw [hf.1]; simp [hd]⟩
    · rw [hp, hi'.seen rfl hf.2.2, hf.2.1]
  quiet s el st h x h1 h2 := by
    have hp := h.plays (by rw [hk]; simp)
    have hc := h.ctl
    rw [hk] at hc ⊢
    have ho : st.obs = [] := by rw [hc.obs]; simp [Kind.boxes]
    have hr : st.raf = false := h.noFrame (by rw [hk]; simp)
    cases x <;> simp only [step]
    case event t => exact absurd rfl (h1 t)
    case flush => exact absurd rfl h2
    case frame => simp [hr]
    case report b en => simp [ho]
    case reject r => simp [hp]

/-- **`bind:open`** (bind.open): it is BindProperty with a binding effect for the property `open` and the event `toggle`: the property
    is set to the bound value at the setup and in the flush after each change of it, and each `toggle` event, and nothing else,
    assigns the property. -/
theorem bind_open (hY : Y.Tracks) : TwoWayOn Y "open" "open" "toggle" := twoWay_on hY rfl

/-- **`bind:indeterminate`** (bind.indeterminate): the same for the property `indeterminate` and the event `change`. -/
theorem bind_indeterminate (hY : Y.Tracks) : TwoWayOn Y "indeterminate" "indeterminate" "change" := twoWay_on hY rfl

/-! ## Read-only bindings (bind.natural-size, bind.media.event-table) -/

/-- What a read-only binding does whose clause lists the events `es` and the value `value i el` of the element `el` (`i`: the identity
    of a new Array), for every run. (sec-bind-runtime-read-only, sec-bindproperty)

    - `mount`: at the setup the value is assigned, once.
    - `event`: while the binding is set up, an event assigns the value that the element has then, exactly if its type is listed.
    - `only`: no other step assigns.
    - `reads`: the binding never calls [[Get]] and never writes to the element. -/
structure AssignsAfter (Y : Sys S V N) (name : String) (es : List String) (value : Nat → El V N → Out V N) : Prop where
  mount : ∀ s el, (run Y name s el []).log = [.set (value 0 el)]
  event : ∀ s el st, Reached Y name s el st → st.alive = true → ∀ t,
    (step Y (kindOf name) st (.event t)).log = st.log ++ (if t ∈ es then [.set (value st.fresh st.el)] else [])
  only : ∀ s el st, Reached Y name s el st → ∀ x, (∀ t ∈ es, x ≠ .event t) →
    sets (step Y (kindOf name) st x).log = sets st.log
  reads : ∀ s el st, Reached Y name s el st → ∀ a ∈ st.log, a = .insert ∨ ∃ o, a = .set o

omit [DecidableEq N] in
theorem sets_append (l l' : List (Act V N)) : sets (l ++ l') = sets l ++ sets l' := List.filterMap_append ..

/-- The steps of a binding that has only listeners: they are events, or do nothing but the insertion. -/
theorem passive_step {k : Kind} (hk : k.effect = none) (hb : k.boxes = []) (hon : k.once = false)
    {st : St S V N} (hc : Ctl k st) (hp : st.plays = 0) (hf : st.raf = false) (x : Step S V N) (hx : ∀ t, x ≠ .event t) :
    ∃ i, (i = [] ∨ i = [.insert]) ∧ (step Y k st x).log = st.log ++ i := by
  have ho : st.obs = [] := by rw [hc.obs, hb]; simp
  have no : ∃ i, (i = [] ∨ i = [Act.insert]) ∧ st.log = st.log ++ i := ⟨[], .inl rfl, by simp⟩
  cases x <;> simp only [step]
  case event t => exact absurd rfl (hx t)
  case frame => simp [hf]
  case report b en => simp [ho]
  case reject r => simp [hp]
  case flush =>
    split
    · rename_i ha
      have := (flush_none (Y := Y) hk ha (by rw [hc.once, hon]; simp)).1
      simp only [step, ha, ite_true] at this
      exact ⟨_, insert_list st.inserted, this⟩
    · exact no
  all_goals exact no

/-- The two kinds of read-only bindings that assign after each of their events. -/
theorem assigns_after {name : String} {es : List String} {value : Nat → El V N → Out V N} (he : (kindOf name).events = es)
    (hk : (kindOf name).effect = none ∧ (kindOf name).boxes = [] ∧ (kindOf name).once = false ∧ kindOf name ≠ .time ∧
      kindOf name ≠ .rate ∧ kindOf name ≠ .paused)
    (h0 : ∀ s el, (setup Y (kindOf name) s el).log = [.set (value 0 el)])
    (hh : ∀ st, (handler Y (kindOf name) st).log = st.log ++ [.set (value st.fresh st.el)]) :
    AssignsAfter Y name es value := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hk
  have hev : ∀ st t, (step Y (kindOf name) st (.event t)).log =
      st.log ++ (if t ∈ st.heard then [.set (value st.fresh st.el)] else []) := by
    intro st t
    simp only [step]
    split
    · exact hh st
    · simp
  have heard : ∀ st : St S V N, Ctl (kindOf name) st → st.heard = es ∨ st.heard = [] := by
    intro st hc
    cases ha : st.alive with
    | true => left; rw [hc.heard ha, ← he]; simp [k5]
    | false => rw [(hc.gone ha).1, ← he]; split <;> simp
  have hpass := fun {s el st} (h : Reached Y name s el st) => passive_step (Y := Y) k1 k2 k3 h.ctl (h.plays k6) (h.noFrame k4)
  refine ⟨h0, fun s el st h ha t => ?_, fun s el st h x hx => ?_, fun s el st h => ?_⟩
  · rw [hev, h.ctl.heard ha, ← he]; simp [k5]
  · by_cases hx' : ∃ t, x = .event t
    · obtain ⟨t, rfl⟩ := hx'
      rw [hev]
      have : t ∉ st.heard := by
        rcases heard st h.ctl with h' | h' <;> rw [h']
        · exact fun ht => hx t ht rfl
        · simp
      simp [this]
    · obtain ⟨i, hi, e⟩ := hpass h x (fun t ht => hx' ⟨t, ht⟩)
      rw [e, sets_append]
      rcases hi with rfl | rfl <;> simp [sets, Act.out]
  · refine h.induct (fun st => ∀ a ∈ st.log, a = .insert ∨ ∃ o, a = .set o) ?_ (fun st x h ih => ?_)
    · rw [h0]
      rintro a ha; exact .inr ⟨_, List.mem_singleton.1 ha⟩
    · intro a ha
      by_cases hx' : ∃ t, x = .event t
      · obtain ⟨t, rfl⟩ := hx'
        rw [hev, List.mem_append] at ha
        rcases ha with ha | ha
        · exact ih a ha
        · split at ha
          · exact .inr ⟨_, List.mem_singleton.1 ha⟩
          · cases ha
      · obtain ⟨i, hi, e⟩ := hpass h x (fun t ht => hx' ⟨t, ht⟩)
        rw [e, List.mem_append] at ha
        rcases ha with ha | ha
        · exact ih a ha
        · rcases hi with rfl | rfl
          · cases ha
          · exact .inl (List.mem_singleton.1 ha)

theorem read_after {name p : String} {es : List String} {c : Bool} (hk : kindOf name = .read p es c) :
    AssignsAfter Y name es (fun _ el => .raw (el.raw p)) :=
  assigns_after (by rw [hk]; rfl) (by rw [hk]; simp [Kind.effect, Kind.boxes, Kind.once])
    (fun s el => by rw [hk]; rfl) (fun st => by rw [hk]; rfl)

theorem ranges_after {name p : String} {es : List String} (hk : kindOf name = .ranges p es false) :
    AssignsAfter Y name es (fun i el => .ranges i (toArray (el.ranges p))) :=
  assigns_after (by rw [hk]; rfl) (by rw [hk]; simp [Kind.effect, Kind.boxes, Kind.once])
    (fun s el => by rw [hk]; simp [setup, base, handler, assign]) (fun st => by rw [hk]; simp [handler, assign])

/-- **The natural size of an image** (bind.natural-size): `bind:naturalWidth` and `bind:naturalHeight` assign their property at the
    setup and after each `load` event, and only then. -/
theorem natural_size : AssignsAfter Y "naturalWidth" ["load"] (fun _ el => .raw (el.raw "naturalWidth")) ∧
    AssignsAfter Y "naturalHeight" ["load"] (fun _ el => .raw (el.raw "naturalHeight")) :=
  ⟨read_after rfl, read_after rfl⟩

/-- The rows of the table of sec-bind-media-read-only without a condition: the binding, its events, and the value it assigns. -/
def mediaTable : List (String × List String × (Nat → El V N → Out V N)) :=
  [("duration", ["durationchange"], fun _ el => .raw (el.raw "duration")),
    ("seekable", ["loadedmetadata"], fun i el => .ranges i (toArray (el.ranges "seekable"))),
    ("played", ["timeupdate"], fun i el => .ranges i (toArray (el.ranges "played"))),
    ("seeking", ["seeking", "seeked"], fun _ el => .raw (el.raw "seeking")),
    ("ended", ["timeupdate", "ended"], fun _ el => .raw (el.raw "ended")),
    ("readyState", ["loadedmetadata", "loadeddata", "canplay", "canplaythrough", "playing", "waiting", "emptied"],
      fun _ el => .raw (el.raw "readyState")),
    ("videoWidth", ["resize"], fun _ el => .raw (el.raw "videoWidth")),
    ("videoHeight", ["resize"], fun _ el => .raw (el.raw "videoHeight"))]

/-- **The table of the read-only media bindings** (bind.media.event-table, bind.media.readonly-initial): each binding of a row assigns
    the value of the row at the setup and after each event of the row, and only then. `buffered_after` is the row of `buffered`. -/
theorem media_table : ∀ r ∈ (mediaTable : List (String × List String × (Nat → El V N → Out V N))),
    AssignsAfter Y r.1 r.2.1 r.2.2 := by
  intro r hr
  simp only [mediaTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact read_after rfl
  · exact ranges_after rfl
  · exact ranges_after rfl
  all_goals exact read_after rfl

/-! ## Time range arrays (bind.media.time-ranges) -/

omit [DecidableEq N] in
theorem pushRanges_length (r : TimeRanges N) : ∀ i k, (pushRanges r i k).length = k
  | _, 0 => rfl
  | i, k + 1 => by simp [pushRanges, pushRanges_length r (i + 1) k]

theorem pushRanges_get (r : TimeRanges N) : ∀ (k i j : Nat), j < k → (pushRanges r i k)[j]? = some ⟨r.start (i + j), r.stop (i + j)⟩
  | 0, _, _, h => by omega
  | k + 1, i, 0, _ => rfl
  | k + 1, i, j + 1, h => by
    rw [pushRanges, List.getElem?_cons_succ, pushRanges_get r k (i + 1) j (by omega)]
    rw [show i + 1 + j = i + (j + 1) by omega]

/-- **A time range array** has one object for each range, in order, with its start and its end. (sec-bind-media-read-only,
    bind.media.time-ranges) -/
theorem toArray_spec (r : TimeRanges N) : (toArray r).length = r.length ∧
    ∀ i, i < r.length → (toArray r)[i]? = some ⟨r.start i, r.stop i⟩ :=
  ⟨pushRanges_length r 0 _, fun i h => by rw [toArray, pushRanges_get r _ 0 i h, Nat.zero_add]⟩

/-- An array differs from the ranges of the element by its length, or by the start or the end of a range.
    (sec-bind-media-read-only) -/
def Differs (l : List (Range N)) (r : TimeRanges N) : Prop :=
  l.length ≠ r.length ∨ ∃ (i : Nat) (h : i < l.length), l[i].start ≠ r.start i ∨ l[i].stop ≠ r.stop i

theorem someDiffers_iff (r : TimeRanges N) : ∀ (l : List (Range N)) (j : Nat), someDiffers r j l = true ↔
    ∃ (i : Nat) (h : i < l.length), l[i].start ≠ r.start (j + i) ∨ l[i].stop ≠ r.stop (j + i)
  | [], j => by simp [someDiffers]
  | x :: xs, j => by
    simp only [someDiffers, Bool.or_eq_true, decide_eq_true_eq, someDiffers_iff r xs (j + 1)]
    constructor
    · rintro ((h | h) | ⟨i, h1, h2⟩)
      · exact ⟨0, by simp, .inl (fun e => h (by simpa using e.symm))⟩
      · exact ⟨0, by simp, .inr (fun e => h (by simpa using e.symm))⟩
      · refine ⟨i + 1, by simpa using h1, ?_⟩
        rw [show j + (i + 1) = j + 1 + i by omega]
        simpa using h2
    · rintro ⟨i, h1, h2⟩
      cases i with
      | zero => left; simpa [eq_comm] using h2
      | succ i =>
        refine .inr ⟨i, by simpa using h1, ?_⟩
        rw [show j + 1 + i = j + (i + 1) by omega]
        simpa using h2

theorem differs_iff (l : List (Range N)) (r : TimeRanges N) : differs l r = true ↔ Differs l r := by
  simp only [differs, Differs, Bool.or_eq_true, decide_eq_true_eq, someDiffers_iff, Nat.zero_add]

/-- **`bind:buffered`** (bind.media.event-table, bind.media.time-ranges): at the setup a time range array of the property is assigned.
    While the binding is set up, there is a last assigned array, and an event assigns a new time range array of the property exactly if
    its type is one of the four and the ranges differ from that array; no other step assigns. -/
theorem buffered_after (hY : Y.Tracks) (s : S) (el : El V N) :
    (run Y "buffered" s el []).log = [.set (.ranges 0 (toArray (el.ranges "buffered")))] ∧
      ∀ st, Reached Y "buffered" s el st → ∃ l, lastOf Act.arr st.log = some l ∧
        (st.alive = true → ∀ t,
          (t ∈ ["loadedmetadata", "progress", "timeupdate", "seeking"] ∧ Differs l (st.el.ranges "buffered") →
            (step Y (kindOf "buffered") st (.event t)).log =
              st.log ++ [.set (.ranges st.fresh (toArray (st.el.ranges "buffered")))]) ∧
          (¬ (t ∈ ["loadedmetadata", "progress", "timeupdate", "seeking"] ∧ Differs l (st.el.ranges "buffered")) →
            (step Y (kindOf "buffered") st (.event t)).log = st.log)) ∧
        ∀ x, (∀ t ∈ ["loadedmetadata", "progress", "timeupdate", "seeking"], x ≠ .event t) →
          sets (step Y (kindOf "buffered") st x).log = sets st.log := by
  refine ⟨rfl, fun st h => ?_⟩
  have hc := h.ctl
  have hl : ∃ l, st.arr = some l := by
    refine h.induct (fun st => ∃ l, st.arr = some l) ⟨_, rfl⟩ ?_
    rintro st x hc ⟨l, h⟩
    have hp : ∀ st : St S V N, (pass Y (kindOf "buffered") st).arr = st.arr := by
      intro st
      rw [pass_eq]
      simp only [kindOf, Kind.effect, reduceCtorEq, ite_false, runOnce, inserting]
      repeat' split
      all_goals rfl
    cases x <;> simp only [step]
    case flush =>
      split
      · exact ⟨l, by rw [hp, hp, h]⟩
      · exact ⟨l, h⟩
    all_goals
      repeat' split
      all_goals first | exact ⟨l, h⟩ | (simp only [kindOf, handler]; split; exact ⟨l, h⟩; exact ⟨_, rfl⟩)
  obtain ⟨l, hl⟩ := hl
  have hi := (h.hist hY).arr _ _ _ rfl
  refine ⟨l, hi ▸ hl, fun ha t => ?_, fun x hx => ?_⟩
  · have hh : st.heard = ["loadedmetadata", "progress", "timeupdate", "seeking"] := by rw [hc.heard ha]; rfl
    have hd := differs_iff l (st.el.ranges "buffered")
    constructor
    · rintro ⟨h1, h2⟩
      have h2 := hd.2 h2
      simp only [step, hh, h1, ite_true]
      simp [kindOf, handler, unchanged, hl, h2, assign]
    · intro hn
      simp only [step, hh]
      split
      · rename_i h1
        have h2 : differs l (st.el.ranges "buffered") = false := Bool.eq_false_iff.2 (fun h => hn ⟨h1, hd.1 h⟩)
        simp [kindOf, handler, unchanged, hl, h2]
      · rfl
  · by_cases hx' : ∃ t, x = .event t
    · obtain ⟨t, rfl⟩ := hx'
      have : t ∉ st.heard := by
        cases ha : st.alive with
        | true => rw [hc.heard ha]; exact fun ht => hx t ht rfl
        | false => rw [(hc.gone ha).1]; simp [kindOf, Kind.keeps]
      simp [step, this]
    · obtain ⟨i, hi, e⟩ := passive_step (Y := Y) (k := kindOf "buffered") rfl rfl rfl hc
        (h.plays (by simp [kindOf])) (h.noFrame (by simp [kindOf])) x (fun t ht => hx' ⟨t, ht⟩)
      rw [e, sets_append]
      rcases hi with rfl | rfl <;> simp [sets, Act.out]

/-- **Time range arrays, not TimeRanges objects** (bind.media.time-ranges): in every run of `bind:buffered`, `bind:seekable` and
    `bind:played`, each value assigned is a time range array of ranges (`toArray_spec`), and all these arrays are different objects. -/
theorem time_ranges (hY : Y.Tracks) {name : String} (hn : name ∈ ["buffered", "seekable", "played"]) {s : S} {el : El V N}
    {st : St S V N} (h : Reached Y name s el st) :
    (∀ o ∈ sets st.log, ∃ i r, o = .ranges i (toArray r)) ∧
      (sets st.log).Pairwise (fun a b => ∀ i j l m, a = .ranges i l → b = .ranges j m → i ≠ j) := by
  have hk : ∃ es c, kindOf name = .ranges name es c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  obtain ⟨es, c, hk⟩ := hk
  constructor
  · have hh : ∀ st : St S V N, (∀ o ∈ sets st.log, ∃ i r, o = .ranges i (toArray r)) →
        ∀ o ∈ sets (handler Y (kindOf name) st).log, ∃ i r, o = .ranges i (toArray r) := by
      intro st h
      simp only [hk, handler]
      split
      · exact h
      · intro o ho
        simp only [assign, sets_append, List.mem_append] at ho
        rcases ho with ho | ho
        · exact h o ho
        · simp only [sets, Act.out, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at ho
          exact ⟨_, _, ho⟩
    refine h.induct (fun st => ∀ o ∈ sets st.log, ∃ i r, o = .ranges i (toArray r)) ?_ (fun st x hr ih => ?_)
    · have e : setup Y (kindOf name) s el = handler Y (kindOf name) (base (kindOf name) s el) := by
        simp only [setup, hk]
      rw [e]
      exact hh _ (by simp [sets, base])
    · by_cases hx' : ∃ t, x = .event t
      · obtain ⟨t, rfl⟩ := hx'
        simp only [step]
        split
        · exact hh _ ih
        · exact ih
      · obtain ⟨i, hi, e⟩ := passive_step (Y := Y) (k := kindOf name) (by rw [hk]; rfl) (by rw [hk]; rfl) (by rw [hk]; rfl)
          hr.ctl (hr.plays (by rw [hk]; simp)) (hr.noFrame (by rw [hk]; simp)) x (fun t ht => hx' ⟨t, ht⟩)
        rw [e, sets_append]
        rcases hi with rfl | rfl <;> simpa [sets, Act.out] using ih
  · have hd := ((h.hist hY).ids).1
    generalize st.log = log at hd
    induction log with
    | nil => exact .nil
    | cons a log ih =>
      have tl : arrays (a :: log) = arrays [a] ++ arrays log := by simp only [arrays, ← List.filterMap_append]; rfl
      rw [tl, List.nodup_append] at hd
      have ih := ih hd.2.1
      cases a <;> try exact ih
      rename_i o
      refine List.pairwise_cons.2 ⟨?_, ih⟩
      rintro b hb i j l m rfl rfl
      refine hd.2.2 i (by simp [arrays]) j ?_
      simp only [List.mem_filterMap] at hb
      obtain ⟨a, ha, hb⟩ := hb
      refine List.mem_filterMap.2 ⟨a, ha, ?_⟩
      cases a <;> simp only [Act.out, reduceCtorEq, Option.some.injEq] at hb
      subst hb; rfl

end SvelteRender.Pkg11Bindings09
