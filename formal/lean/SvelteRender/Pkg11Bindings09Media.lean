/-
  Annex D.6 (SvelteRender), work package 11-bindings-09: the two-way media bindings `currentTime`, `paused` and `playbackRate`
  (sec-bind-media-two-way) and the dimension bindings (sec-bind-dimensions), on every state that a run reaches.
-/
import SvelteRender.Pkg11Bindings09Reqs

namespace SvelteRender.Pkg11Bindings09

variable {S V N : Type} [DecidableEq N] {Y : Sys S V N}

/-- The insertion of the element, if a flush performs it. -/
def ins (st : St S V N) : List (Act V N) := if st.inserted then [] else [.insert]

/-- The element of the effects that run after new content is in the document. -/
def after (Y : Sys S V N) (st : St S V N) : El V N := if st.inserted then st.el else Y.host.insert st.el

/-! ## `bind:currentTime` (bind.media.current-time) -/

/-- The write of `bind:currentTime` for the bound value `v` when `last` is the last value read or written: ToNumber of `v` if this is
    not NaN and differs from `last`. (bind.media.current-time) -/
def timeWrite (J : Js V N) (last : Option N) (v : V) : List (Act V N) :=
  match J.toNum v with
  | some n => if last = some n then [] else [.putTime n]
  | none => []

/-- The assignment of `bind:currentTime` when it reads the time `t` and `last` is the last value read or written.
    (bind.media.current-time) -/
def timeRead (last : Option N) (t : N) : List (Act V N) := if last = some t then [] else [.set (.num t)]

theorem timeActs (st : St S V N) : effActs Y .time st =
    .run (Y.acc.get st.s) :: timeWrite Y.js st.last (Y.acc.get st.s) := rfl

theorem time_handler (st : St S V N) : (handler Y .time st).log = st.log ++ timeRead st.last st.el.time ∧
    (handler Y .time st).raf = !st.el.paused := by
  simp only [handler, timeRead]
  split <;> simp_all [assign]

/-- **`bind:currentTime`** (bind.media.current-time), for every run; `last` is the last value that the binding read or wrote, taken
    from its actions:

    1. at the setup, the property is set to ToNumber of the bound value unless it is NaN, and a frame is requested;
    2. after an event, the property is assigned exactly if the event is a `timeupdate` and the property differs from `last`;
    3. the same happens in a requested animation frame, and nothing in a frame that was not requested;
    4. a frame requests the next one exactly if the media is not paused; so does a `timeupdate`, and only the destruction of the
       binding cancels a request otherwise;
    5. a flush runs the binding effect if the bound value is another one than the effect has seen; it sets the property to ToNumber
       of the bound value if that is not NaN and differs from `last`, and assigns nothing;
    6. no other step does anything. -/
theorem current_time (hY : Y.Tracks) (s : S) (el : El V N) :
    (run Y "currentTime" s el []).log = .run (Y.acc.get s) :: timeWrite Y.js none (Y.acc.get s) ∧
    (run Y "currentTime" s el []).raf = true ∧
    ∀ st, Reached Y "currentTime" s el st →
      let k := kindOf "currentTime"
      let last := lastOf Act.time st.log
      (st.alive = true → ∀ t, (step Y k st (.event t)).log =
        st.log ++ (if t = "timeupdate" then timeRead last st.el.time else [])) ∧
      (step Y k st .frame).log = st.log ++ (if st.raf then timeRead last st.el.time else []) ∧
      (∀ x, (step Y k st x).raf = match x with
        | .frame => st.raf && !st.el.paused
        | .event t => if st.alive ∧ t = "timeupdate" then !st.el.paused else st.raf
        | .destroy => false
        | _ => st.raf) ∧
      (st.alive = true →
        ((step Y k st .flush).log = st.log ++ (.run (Y.acc.get st.s) :: timeWrite Y.js last (Y.acc.get st.s)) ++ ins st ∨
          lastOf Act.ran st.log = some (Y.acc.get st.s) ∧ (step Y k st .flush).log = st.log ++ ins st) ∧
        (step Y k st .flush).s = st.s) ∧
      ∀ x, (∀ t, x ≠ .event t) → x ≠ .frame → x ≠ .flush → (step Y k st x).log = st.log := by
  refine ⟨by simp only [run, List.foldl_nil, kindOf, setup, runEffect, base, Kind.effect, timeWrite]
             simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false, List.nil_append]
             repeat' split
             all_goals simp_all,
    by simp [run, kindOf, setup, (runEffect_ctl _ _).2.1], fun st h => ?_⟩
  have hc := h.ctl
  have hi := h.hist hY
  have hp := h.plays (by simp [kindOf])
  dsimp only
  rw [show kindOf "currentTime" = Kind.time from rfl] at *
  have hl := hi.last rfl
  rw [← hl]
  have hh : st.heard = if st.alive then ["timeupdate"] else [] := by
    cases ha : st.alive with
    | true => rw [hc.heard ha]; rfl
    | false => rw [(hc.gone ha).1]; rfl
  have ho : st.obs = [] := by rw [hc.obs]; simp [Kind.boxes]
  refine ⟨fun ha t => ?_, ?_, fun x => ?_, fun ha => ?_, fun x h1 h2 h3 => ?_⟩
  · simp only [step, hh, ha, ite_true, List.mem_singleton]
    split
    · exact (time_handler st).1
    · simp
  · simp only [step]
    split
    · exact (time_handler { st with raf := false }).1
    · simp
  · cases x <;> simp only [step]
    case event t =>
      rw [hh]
      cases ha : st.alive <;> simp
      split
      · exact (time_handler st).2
      · rfl
    case frame =>
      cases hr : st.raf <;> simp [hr]
      exact (time_handler { st with raf := false }).2
    case report b e => simp [ho]
    case reject r => simp [hp]
    case flush =>
      split
      · have hq : ∀ st : St S V N, st.once = false → (pass Y .time st).raf = st.raf := fun st h =>
          (pass_ctl .time st (by simp [h])).2.2.2.2.2
        have ho : st.once = false := by rw [hc.once]; simp [Kind.once]
        rw [hq _ (pass_ctl .time st (by simp [ho])).2.2.1, hq _ ho]
      · rfl
  · have hf := flush_render (Y := Y) (k := .time) rfl hc ha
    refine ⟨?_, hf.2.1⟩
    cases hd : st.due with
    | true => left; rw [hf.1]; simp [hd, timeActs, ins]
    | false => right; exact ⟨hi.seen rfl hd, by rw [hf.1]; simp [hd, ins]⟩
  · cases x <;> simp only [step]
    case event t => exact absurd rfl (h1 t)
    case frame => exact absurd rfl h2
    case flush => exact absurd rfl h3
    case report b e => simp [ho]
    case reject r => simp [hp]

/-- What an assignment binding and JavaScript guarantee: [[Get]] returns the value of the last [[Set]], a Number is ToNumber of
    itself, and a Boolean is ToBoolean of itself. (sec-bindingaccessors) -/
structure Lawful (Y : Sys S V N) : Prop where
  putGet : ∀ v s, Y.acc.get (Y.acc.set v s) = v
  num : ∀ n, Y.js.toNum (Y.js.of (.num n)) = some n
  bool : ∀ b, Y.js.toBool (Y.js.of (.bool b)) = b

/-- When the binding effect is not due, a bound value that is a number is the last value read or written, and ToBoolean of the bound
    value is the last known paused value. -/
def Agree (Y : Sys S V N) (k : Kind) (st : St S V N) : Prop :=
  st.due = false → (k = .time → ∀ n, Y.js.toNum (Y.acc.get st.s) = some n → st.last = some n) ∧
    (k = .paused → st.known = some (Y.js.toBool (Y.acc.get st.s)))

omit [DecidableEq N] in
theorem Agree.same {k : Kind} {st st' : St S V N} (h : Agree Y k st) (h1 : st'.due = st.due) (h2 : st'.s = st.s)
    (h3 : st'.last = st.last) (h4 : st'.known = st.known) : Agree Y k st' := by
  unfold Agree at h ⊢; rw [h1, h2, h3, h4]; exact h

omit [DecidableEq N] in
/-- After [[Set]] of a value that the binding has just read. -/
theorem Agree.assign (hL : Lawful Y) {k : Kind} {o : Out V N} (st : St S V N)
    (h1 : k = .time → ∃ n, o = .num n ∧ st.last = some n) (h2 : k = .paused → ∃ b, o = .bool b ∧ st.known = some b) :
    Agree Y k (assign Y o st) := by
  intro _
  constructor
  · intro hk n hn
    obtain ⟨m, rfl, h⟩ := h1 hk
    simp only [Pkg11Bindings09.assign, hL.putGet, hL.num, Option.some.injEq] at hn ⊢
    rw [h, hn]
  · intro hk
    obtain ⟨b, rfl, h⟩ := h2 hk
    simp only [Pkg11Bindings09.assign, hL.putGet, hL.bool, h]

theorem Reached.agree (hY : Y.Tracks) (hL : Lawful Y) {name : String} (hk : kindOf name = .time ∨ kindOf name = .paused)
    {s : S} {el : El V N} {st : St S V N} (h : Reached Y name s el st) : Agree Y (kindOf name) st := by
  have hh : ∀ st : St S V N, Agree Y (kindOf name) st → Agree Y (kindOf name) (handler Y (kindOf name) st) := by
    intro st h
    rcases hk with hk | hk <;> rw [hk] at h ⊢ <;> simp only [handler] <;> split
    · exact h.same rfl rfl rfl rfl
    · exact Agree.assign hL _ (fun _ => ⟨_, rfl, rfl⟩) (by simp)
    · exact h
    · exact Agree.assign hL _ (by simp) (fun _ => ⟨_, rfl, rfl⟩)
  have he : ∀ st : St S V N, Agree Y (kindOf name) st → Agree Y (kindOf name) (runEffect Y (kindOf name) st) := by
    intro st h
    unfold runEffect
    split
    · exact h
    · intro _
      rcases hk with hk | hk <;> rw [hk]
      · refine ⟨fun _ n hn => ?_, by simp⟩
        dsimp only at hn ⊢
        repeat' split at hn
        all_goals simp_all
      · refine ⟨by simp, fun _ => ?_⟩
        dsimp only
        repeat' split
        all_goals rfl
  have hd0 : ∀ st : St S V N, st.due = true → Agree Y (kindOf name) st := fun st h h' => by rw [h] at h'; cases h'
  refine h.induct (Agree Y (kindOf name)) ?_ (fun st x hr h => ?_)
  · unfold setup
    rcases hk with hk | hk <;> rw [hk] at he hh hd0 ⊢ <;> dsimp only
    · exact he _ (hd0 _ rfl)
    · split
      · exact hh _ (hd0 _ rfl)
      · exact hd0 _ rfl
  · cases x <;> simp only [step]
    case prog f =>
      intro hd
      simp only [Bool.or_eq_false_iff] at hd ⊢
      rw [hY _ _ hd.2]
      exact h hd.1
    case host f => exact h.same rfl rfl rfl rfl
    case event t =>
      split
      · exact hh _ h
      · exact h
    case frame =>
      split
      · exact hh _ (h.same rfl rfl rfl rfl)
      · exact h
    case report b e =>
      rcases hk with hk | hk <;> rw [hk] at h ⊢ <;> simp only [ite_self] <;> exact h
    case resolve => exact h.same rfl rfl rfl rfl
    case reject r =>
      split
      · exact h
      · refine Agree.same (st := Pkg11Bindings09.assign Y (.bool true) { st with plays := st.plays - 1, known := some true, last := st.last }) ?_ rfl rfl rfl rfl
        rcases hk with hk' | hk'
        · rename_i hp
          exact absurd (hr.plays (by rw [hk']; simp)) hp
        · exact Agree.assign hL _ (by simp [hk']) (fun _ => ⟨_, rfl, rfl⟩)
    case flush =>
      have hp : ∀ st : St S V N, Agree Y (kindOf name) st → Agree Y (kindOf name) (pass Y (kindOf name) st) :=
        pass_induct (P := Agree Y (kindOf name)) _ (fun _ => he)
          (fun st h => h.same (inserting_eq st).2.2.1 (inserting_eq st).2.1 (inserting_eq st).2.2.2.2.2.1
            (by unfold inserting; split <;> rfl))
          (fun st h => by unfold runOnce; rcases hk with hk | hk <;> rw [hk] at h ⊢ <;> simp only [ite_self] <;> exact h)
      split
      · exact hp _ (hp _ h)
      · exact h
    case destroy => exact h.same rfl rfl rfl rfl

/-- **After a frame or a `timeupdate`, the bound value is the current time** (bind.media.current-time), for an assignment binding: when
    the binding effect has nothing to do (as after each flush), a requested frame and a `timeupdate` event leave a bound value whose
    ToNumber is the currentTime property, unless the program has assigned a value whose ToNumber is NaN and the time has not changed
    since. -/
theorem current_time_tracks (hY : Y.Tracks) (hL : Lawful Y) {s : S} {el : El V N} {st : St S V N}
    (h : Reached Y "currentTime" s el st) :
    let k := kindOf "currentTime"
    (st.alive = true → (step Y k st .flush).due = false) ∧
    (st.due = false → ∀ x, (x = .frame ∧ st.raf = true) ∨ (x = .event "timeupdate" ∧ st.alive = true) →
      Y.js.toNum (Y.acc.get (step Y k st x).s) = some st.el.time ∨
        (Y.js.toNum (Y.acc.get (step Y k st x).s) = none ∧ lastOf Act.time st.log = some st.el.time)) := by
  have hc := h.ctl
  have ha := h.agree hY hL (.inl rfl)
  have hl := (h.hist hY).last rfl
  dsimp only
  rw [show kindOf "currentTime" = Kind.time from rfl] at *
  refine ⟨fun h1 => (flush_render (Y := Y) rfl hc h1).2.2, fun hd x hx => ?_⟩
  rw [← hl]
  have key : ∀ b, Y.js.toNum (Y.acc.get (handler Y .time { st with raf := b }).s) = some st.el.time ∨
      (Y.js.toNum (Y.acc.get (handler Y .time { st with raf := b }).s) = none ∧ st.last = some st.el.time) := by
    intro b
    simp only [handler]
    split
    · rename_i e
      cases hn : Y.js.toNum (Y.acc.get st.s) with
      | none => exact .inr ⟨rfl, e⟩
      | some n => left; have := (ha hd).1 rfl n hn; rw [e] at this; exact this.symm
    · left; simp only [assign, hL.putGet, hL.num]
  rcases hx with ⟨rfl, hr⟩ | ⟨rfl, h1⟩
  · simp only [step, hr, ite_true]; exact key false
  · have hh : st.heard = ["timeupdate"] := by rw [hc.heard h1]; rfl
    simp only [step, hh, List.mem_singleton, ite_true]; exact key st.raf

/-! ## Effects after the insertion -/

/-- Before the first flush, an `$effect` of a binding that is set up is due. -/
theorem Reached.first {name : String} (hk : (kindOf name).effect = some false) {s : S} {el : El V N} {st : St S V N}
    (h : Reached Y name s el st) : st.inserted = false → st.due = true := by
  have hh : ∀ st : St S V N, (st.inserted = false → st.due = true) →
      (handler Y (kindOf name) st).inserted = false → (handler Y (kindOf name) st).due = true := by
    intro st h
    generalize kindOf name = k
    cases k <;> simp only [handler] <;> repeat' split
    all_goals first | exact h | (intro h1; simp only [assign, h h1, Bool.true_or])
  refine h.induct (fun st => st.inserted = false → st.due = true) ?_ (fun st x _ h => ?_)
  · revert hh hk
    generalize kindOf name = k
    intro hk hh
    cases k <;> simp only [Kind.effect, reduceCtorEq, Option.some.injEq, Bool.true_eq_false] at hk
    case paused =>
      simp only [setup]
      split
      · exact hh _ (fun _ => rfl)
      · exact fun _ => rfl
    case rate => exact fun _ => rfl
  · cases x <;> simp only [step]
    case prog f => intro h1; simp only [h h1, Bool.true_or]
    case event t =>
      split
      · exact hh _ h
      · exact h
    case frame =>
      split
      · exact hh _ h
      · exact h
    case report b e =>
      split
      · split <;> first | exact h | (intro h1; simp only [assign, h h1, Bool.true_or])
      · exact h
    case reject r =>
      split
      · exact h
      · intro h1; simp only [assign, h h1, Bool.true_or]
    case flush =>
      split
      · have hp : (pass Y (kindOf name) (pass Y (kindOf name) st)).inserted = true := by
          have h2 : ∀ st : St S V N, (runOnce Y (kindOf name) st).inserted = st.inserted := by
            intro st; unfold runOnce; repeat' split
            all_goals rfl
          rw [pass_eq, h2, ite_eq_left hk, (runEffect_ctl _ _).1.inserted]
          exact (inserting_eq _).2.2.2.1
        intro h1; rw [hp] at h1; cases h1
      · exact h
    all_goals exact h

/-! ## `bind:paused` (bind.media.paused) -/

/-- The operation of the binding effect of `bind:paused` for ToBoolean `b` of the bound value: none if the paused property is `b`,
    `pause()` if `b` is true, `play()` otherwise. (bind.media.paused) -/
def pausedOp (b paused : Bool) : List (Act V N) := if b = paused then [] else if b then [.pause] else [.play]

theorem flush_paused {st : St S V N} (hc : Ctl .paused st) (ha : st.alive = true) :
    (step Y .paused st .flush).log = st.log ++ ins st ++ (if st.due then .run (Y.acc.get st.s) ::
        pausedOp (Y.js.toBool (Y.acc.get st.s)) (after Y st).paused else []) ∧
      (step Y .paused st .flush).s = st.s ∧ (step Y .paused st .flush).due = false ∧
      (step Y .paused st .flush).plays = st.plays + (if st.due then
        plays (pausedOp (V := V) (N := N) (Y.js.toBool (Y.acc.get st.s)) (after Y st).paused) else 0) := by
  have ho : st.once = false := by rw [hc.once]; simp [Kind.once]
  have hi := inserting_eq (Y := Y) st
  have h1 : pass Y .paused st = runEffect Y .paused (inserting Y st) := by
    rw [pass_eq]
    simp only [Kind.effect, Option.some.injEq, Bool.false_eq_true, ite_true, ite_false]
    exact runOnce_idle _ (by rw [(runEffect_ctl _ _).1.once, hi.2.2.2.2.1, ho])
  have hacts : effActs Y .paused (inserting Y st) =
      .run (Y.acc.get st.s) :: pausedOp (Y.js.toBool (Y.acc.get st.s)) (after Y st).paused := by
    simp only [effActs, pausedOp, hi.2.1, hi.2.2.2.2.2.2.2, after]
    rfl
  have hd : (runEffect Y .paused (inserting Y st)).due = false ∧ (runEffect Y .paused (inserting Y st)).s = st.s ∧
      (runEffect Y .paused (inserting Y st)).log = st.log ++ ins st ++
        (if st.due then .run (Y.acc.get st.s) :: pausedOp (Y.js.toBool (Y.acc.get st.s)) (after Y st).paused else []) ∧
      (runEffect Y .paused (inserting Y st)).plays = st.plays + (if st.due then
        plays (pausedOp (V := V) (N := N) (Y.js.toBool (Y.acc.get st.s)) (after Y st).paused) else 0) := by
    cases h : st.due with
    | false =>
      have h' := hi.2.2.1.trans h
      rw [runEffect_idle _ h']
      exact ⟨h', hi.2.1, by simp [hi.1, ins], by simp [hi.2.2.2.2.2.2.1]⟩
    | true =>
      have := runEffect_due (Y := Y) .paused rfl (hi.2.2.1.trans h)
      rw [hacts] at this
      exact ⟨this.2.2.1, this.2.1.trans hi.2.1, by rw [this.1, hi.1]; simp [ins],
        by rw [this.2.2.2.2, hi.2.2.2.2.2.2.1, plays_run]; simp⟩
  have h2 : pass Y .paused (pass Y .paused st) = runEffect Y .paused (inserting Y st) := by
    rw [h1]
    exact pass_idle _ ((runEffect_ctl _ _).1.inserted.trans hi.2.2.2.1)
      (by rw [(runEffect_ctl _ _).1.once, hi.2.2.2.2.1, ho]) (fun _ => hd.1)
  simp only [step, ha, ite_true, h2]
  exact ⟨hd.2.2.1, hd.2.1, hd.1, hd.2.2.2⟩

/-- **`bind:paused`** (bind.media.paused), for every run; `known` is the last known value, taken from the actions: the value that the
    binding assigned last, or ToBoolean of the bound value that its effect saw last, or at first the bound value itself:

    1. at the setup, the paused property is assigned exactly if the bound value is `undefined` or `null`, and neither `play()` nor
       `pause()` is called;
    2. an event assigns the paused property exactly if it is a `play`, `pause` or `canplay` and the property is not `known`;
    3. the first flush after the setup, and each later one that finds another bound value than the effect has seen, runs the effect;
       it runs after the insertion of the element (`ins` comes first, and it compares with the property of the inserted element,
       `after`), and calls `pause()` or `play()` exactly if ToBoolean of the bound value is not the property; it assigns nothing;
    4. when a promise returned by `play()` rejects, `true` is assigned and the reason is thrown again; `plays` counts the pending
       promises, one for each call of `play()`;
    5. no other step does anything. -/
theorem bind_paused (hY : Y.Tracks) (s : S) (el : El V N) :
    (run Y "paused" s el []).log = (if Y.js.nullish (Y.acc.get s) then [.set (.bool el.paused)] else []) ∧
    ∀ st, Reached Y "paused" s el st →
      let k := kindOf "paused"
      let known := (lastOf (Act.paused Y.js) st.log).or (Y.js.asBool (Y.acc.get s))
      let v := Y.acc.get st.s
      (st.alive = true → ∀ t, (step Y k st (.event t)).log =
        st.log ++ (if t ∈ ["play", "pause", "canplay"] ∧ known ≠ some st.el.paused then [.set (.bool st.el.paused)] else [])) ∧
      (st.alive = true →
        let ops := pausedOp (Y.js.toBool v) (after Y st).paused
        (((step Y k st .flush).log = st.log ++ ins st ++ (.run v :: ops) ∧ (step Y k st .flush).plays = st.plays + plays ops) ∨
          (st.inserted = true ∧ lastOf Act.ran st.log = some v ∧ (step Y k st .flush).log = st.log ∧
            (step Y k st .flush).plays = st.plays)) ∧
        (step Y k st .flush).s = st.s) ∧
      (∀ r, (0 < st.plays → (step Y k st (.reject r)).log = st.log ++ [.set (.bool true), .raise r] ∧
          (step Y k st (.reject r)).s = Y.acc.set (Y.js.of (.bool true)) st.s ∧ (step Y k st (.reject r)).plays = st.plays - 1) ∧
        (st.plays = 0 → step Y k st (.reject r) = st)) ∧
      ∀ x, (∀ t, x ≠ .event t) → (∀ r, x ≠ .reject r) → x ≠ .flush → (step Y k st x).log = st.log := by
  refine ⟨by simp only [run, List.foldl_nil, kindOf, setup]; split <;> simp [handler, assign, base], fun st h => ?_⟩
  have hc := h.ctl
  have hi := h.hist hY
  have hf := h.first rfl
  have hr := h.noFrame (by simp [kindOf])
  dsimp only
  rw [show kindOf "paused" = Kind.paused from rfl] at *
  rw [← hi.known rfl]
  have ho : st.obs = [] := by rw [hc.obs]; simp [Kind.boxes]
  refine ⟨fun ha t => ?_, fun ha => ?_, fun r => ⟨fun h => ?_, fun h => by simp [step, h]⟩, fun x h1 h2 h3 => ?_⟩
  · have hh : st.heard = ["play", "pause", "canplay"] := by rw [hc.heard ha]; rfl
    simp only [step, hh]
    by_cases ht : t ∈ ["play", "pause", "canplay"]
    · by_cases hk : st.known = some st.el.paused
      · simp [ht, hk, handler]
      · simp [ht, hk, handler, assign]
    · simp only [ht, ite_false, false_and, List.append_nil]
  · have hu := flush_paused (Y := Y) hc ha
    refine ⟨?_, hu.2.1⟩
    cases hd : st.due with
    | true => left; exact ⟨by rw [hu.1]; simp [hd], by rw [hu.2.2.2]; simp [hd]⟩
    | false =>
      have hin : st.inserted = true := by
        cases hn : st.inserted with
        | true => rfl
        | false => rw [hf hn] at hd; cases hd
      right; exact ⟨hin, hi.seen rfl hd, by rw [hu.1]; simp [hd, ins, hin], by rw [hu.2.2.2]; simp [hd]⟩
  · simp [step, Nat.pos_iff_ne_zero.1 h, assign]
  · cases x <;> simp only [step]
    case event t => exact absurd rfl (h1 t)
    case frame => simp [hr]
    case report b e => simp [ho]
    case reject r => exact absurd rfl (h2 r)
    case flush => exact absurd rfl h3

/-- **After an event, the bound value agrees with the element** (bind.media.paused), for an assignment binding: when the binding effect
    has nothing to do (as after each flush), a `play`, `pause` or `canplay` event leaves a bound value whose ToBoolean is the paused
    property; and after a rejection of `play()` it is true. -/
theorem paused_tracks (hY : Y.Tracks) (hL : Lawful Y) {s : S} {el : El V N} {st : St S V N} (h : Reached Y "paused" s el st) :
    let k := kindOf "paused"
    (st.alive = true → (step Y k st .flush).due = false) ∧
    (st.due = false → st.alive = true → ∀ t ∈ ["play", "pause", "canplay"],
      Y.js.toBool (Y.acc.get (step Y k st (.event t)).s) = st.el.paused) ∧
    ∀ r, 0 < st.plays → Y.js.toBool (Y.acc.get (step Y k st (.reject r)).s) = true := by
  have hc := h.ctl
  have hg := h.agree hY hL (.inr rfl)
  dsimp only
  rw [show kindOf "paused" = Kind.paused from rfl] at *
  refine ⟨fun ha => (flush_paused (Y := Y) hc ha).2.2.1, fun hd ha t ht => ?_, fun r hr => ?_⟩
  · have hh : st.heard = ["play", "pause", "canplay"] := by rw [hc.heard ha]; rfl
    simp only [step, hh, ht, ite_true, handler]
    split
    · rename_i e; have := (hg hd).2 rfl; rw [e] at this; exact (Option.some.inj this).symm
    · simp only [assign, hL.putGet, hL.bool]
  · simp only [step, Nat.pos_iff_ne_zero.1 hr, ite_false, assign, hL.putGet, hL.bool]

/-! ## `bind:playbackRate` (bind.media.playback-rate) -/

/-- The write of `bind:playbackRate` for the bound value `v` when the property is `rate`. (bind.media.playback-rate) -/
def rateWrite (J : Js V N) (rate : N) (v : V) : List (Act V N) :=
  match J.toNum v with
  | some n => if n = rate then [] else [.putRate n]
  | none => []

theorem rateActs (st : St S V N) : effActs Y .rate st =
    .run (Y.acc.get st.s) :: rateWrite Y.js st.el.rate (Y.acc.get st.s) := rfl

theorem rate_effect (st : St S V N) : (runEffect Y .rate st).log = st.log ++ (if st.due then .run (Y.acc.get st.s) ::
      rateWrite Y.js st.el.rate (Y.acc.get st.s) else []) ∧ (runEffect Y .rate st).s = st.s ∧ (runEffect Y .rate st).due = false ∧
    (st.due = true → (runEffect Y .rate st).el = replayE Y (rateWrite Y.js st.el.rate (Y.acc.get st.s)) st.el) ∧
    (st.due = false → runEffect Y .rate st = st) := by
  cases h : st.due with
  | false => rw [runEffect_idle _ h]; simp [h]
  | true =>
    have := runEffect_due (Y := Y) .rate rfl h
    rw [rateActs] at this
    exact ⟨by simp [this.1], this.2.1, this.2.2.1, fun _ => this.2.2.2.1, by simp⟩

/-- Before the insertion, `bind:playbackRate` does nothing. -/
theorem rate_waits {s : S} {el : El V N} {st : St S V N} (h : Reached Y "playbackRate" s el st) : st.inserted = false →
    st.log = [] := by
  refine h.induct (fun st => st.inserted = false → st.log = []) (fun _ => rfl) (fun st x hr h => ?_)
  have hc := hr.ctl
  have hp := hr.plays (by simp [kindOf])
  have hf := hr.noFrame (by simp [kindOf])
  have ho : st.obs = [] := by rw [hc.obs]; simp [kindOf, Kind.boxes]
  cases x <;> simp only [step]
  case event t =>
    intro h1
    have hh : st.heard = [] ∨ st.inserted = true := by
      cases ha : st.alive with
      | false => left; rw [(hc.gone ha).1]; rfl
      | true =>
        cases hn : st.inserted with
        | true => exact .inr rfl
        | false => left; rw [hc.heard ha, hc.once, ha, hn]; rfl
    rcases hh with hh | hh
    · simp only [hh, List.not_mem_nil, ite_false] at h1 ⊢; exact h h1
    · split at h1
      · rw [(handler_ctl _ _).inserted, hh] at h1; cases h1
      · rw [hh] at h1; cases h1
  case frame => simpa [hf] using h
  case report b e => simpa [ho] using h
  case reject r => simpa [hp] using h
  case flush =>
    split
    · intro h1
      have := step_ctl (Y := Y) _ _ (Step.flush : Step S V N) hc
      rename_i ha
      have hi : (pass Y (kindOf "playbackRate") (pass Y (kindOf "playbackRate") st)).inserted = true :=
        (pass_ctl (Y := Y) _ _ (fun _ => rfl)).2.2.2.2.1
      rw [hi] at h1; cases h1
    · exact h
  all_goals exact h

/-- **`bind:playbackRate`** (bind.media.playback-rate), for every run:

    1. until the element is in the document, the binding does nothing;
    2. the first flush inserts the element (which may change its properties in any way: `H.insert` is an argument), then sets the
       rate to ToNumber `n` of the bound value `v` unless it is NaN or already the rate of the inserted element, then assigns the
       rate that the element has then, and at last runs the first effect again if this assignment changed the bound value;
    3. after that, a `ratechange` event, and no other one, assigns the property;
    4. a later flush writes the rate in the same way if the bound value is another one than the effect has seen, and assigns
       nothing;
    5. no other step does anything. -/
theorem playback_rate (hY : Y.Tracks) (s : S) (el : El V N) (st : St S V N) (h : Reached Y "playbackRate" s el st) :
    let k := kindOf "playbackRate"
    let v := Y.acc.get st.s
    (st.inserted = false → st.log = []) ∧
    (st.alive = true → st.inserted = false →
      let el1 := Y.host.insert st.el
      let el2 := replayE Y (rateWrite Y.js el1.rate v) el1
      let s2 := Y.acc.set (Y.js.of (.num el2.rate)) st.s
      let st' := step Y k st .flush
      st'.s = s2 ∧
      ((st'.log = [.insert, .run v] ++ rateWrite Y.js el1.rate v ++ [.set (.num el2.rate)] ∧ Y.acc.get s2 = v ∧ st'.el = el2) ∨
        (st'.log = [.insert, .run v] ++ rateWrite Y.js el1.rate v ++
            [.set (.num el2.rate), .run (Y.acc.get s2)] ++ rateWrite Y.js el2.rate (Y.acc.get s2) ∧
          st'.el = replayE Y (rateWrite Y.js el2.rate (Y.acc.get s2)) el2))) ∧
    (st.alive = true → st.inserted = true →
      (∀ t, (step Y k st (.event t)).log = st.log ++ (if t = "ratechange" then [.set (.num st.el.rate)] else [])) ∧
      ((step Y k st .flush).log = st.log ++ (.run v :: rateWrite Y.js st.el.rate v) ∨
        lastOf Act.ran st.log = some v ∧ (step Y k st .flush).log = st.log) ∧
      (step Y k st .flush).s = st.s) ∧
    ∀ x, (∀ t, x ≠ .event t) → x ≠ .flush → (step Y k st x).log = st.log := by
  have hw := rate_waits h
  have hc := h.ctl
  have hi := h.hist hY
  have hf := h.first rfl
  have hr := h.noFrame (by simp [kindOf])
  have hp := h.plays (by simp [kindOf])
  dsimp only
  rw [show kindOf "playbackRate" = Kind.rate from rfl] at *
  have ho : st.obs = [] := by rw [hc.obs]; simp [Kind.boxes]
  refine ⟨hw, fun ha hn => ?_, fun ha hn => ?_, fun x h1 h2 => ?_⟩
  · have hon : st.once = true := by rw [hc.once, ha, hn]; rfl
    have hj := inserting_eq (Y := Y) st
    have he := rate_effect (Y := Y) (inserting Y st)
    have hdue : (inserting Y st).due = true := hj.2.2.1.trans (hf hn)
    have hel : (inserting Y st).el = Y.host.insert st.el := by rw [hj.2.2.2.2.2.2.2]; simp [hn]
    have hel2 := he.2.2.2.1 hdue
    rw [hel, hj.2.1] at hel2
    have hlog := he.1
    rw [hdue, hj.1, hw hn, hn, hj.2.1, hel] at hlog
    simp only [Bool.false_eq_true, ite_false, ite_true, List.nil_append, List.singleton_append] at hlog
    have hs := he.2.1.trans hj.2.1
    generalize hE : runEffect Y .rate (inserting Y st) = e at he hel2 hlog hs
    have hone : e.once = true := by rw [← hE, (runEffect_ctl _ _).1.once, hj.2.2.2.2.1, hon]
    have hine : e.inserted = true := by rw [← hE, (runEffect_ctl _ _).1.inserted, hj.2.2.2.1]
    have h1 : pass Y .rate st = { assign Y (.num e.el.rate) e with once := false, heard := Kind.events .rate } := by
      rw [pass_eq]
      simp only [Kind.effect, Option.some.injEq, Bool.false_eq_true, ite_true, ite_false, hE, runOnce, hone, Bool.not_true]
    have h2 : pass Y .rate (pass Y .rate st) = runEffect Y .rate (pass Y .rate st) := by
      rw [pass_eq (st := pass Y .rate st)]
      simp only [Kind.effect, Option.some.injEq, Bool.false_eq_true, ite_true, ite_false]
      rw [inserting_idle (by rw [h1]; exact hine)]
      exact runOnce_idle _ (by rw [(runEffect_ctl _ _).1.once, h1])
    have hg := rate_effect (Y := Y) (pass Y .rate st)
    simp only [step, ha, ite_true, h2]
    have hps : (pass Y .rate st).s = Y.acc.set (Y.js.of (.num e.el.rate)) st.s := by rw [h1, ← hs]; rfl
    have hpe : (pass Y .rate st).el = e.el := by rw [h1]; rfl
    have hpl : (pass Y .rate st).log = e.log ++ [.set (.num e.el.rate)] := by rw [h1]; rfl
    have hpd : (pass Y .rate st).due = (e.due || Y.dep e.s (Y.acc.set (Y.js.of (.num e.el.rate)) e.s)) := by rw [h1]; rfl
    rw [← hel2, ← hps, ← hpe]
    refine ⟨hg.2.1, ?_⟩
    cases hd : (pass Y .rate st).due with
    | false =>
      left
      rw [hg.2.2.2.2 hd]
      refine ⟨by rw [hpl, hlog, hpe]; simp, ?_, rfl⟩
      rw [hpd, Bool.or_eq_false_iff] at hd
      rw [hps, ← hs]
      exact hY _ _ hd.2
    | true =>
      right
      refine ⟨by rw [hg.1, hpl, hlog, hd, hpe]; simp, hg.2.2.2.1 hd⟩
  · have hon : st.once = false := by rw [hc.once, hn]; simp
    refine ⟨fun t => ?_, ?_⟩
    · have hh : st.heard = ["ratechange"] := by rw [hc.heard ha, hon]; rfl
      simp only [step, hh, List.mem_singleton]
      split <;> simp [handler, assign]
    · have he := rate_effect (Y := Y) st
      have h1 : pass Y .rate st = runEffect Y .rate st := by
        rw [pass_eq]
        simp only [Kind.effect, Option.some.injEq, Bool.false_eq_true, ite_true, ite_false, inserting_idle hn]
        exact runOnce_idle _ (by rw [(runEffect_ctl _ _).1.once, hon])
      have h2 : pass Y .rate (pass Y .rate st) = runEffect Y .rate st := by
        rw [h1]
        exact pass_idle _ ((runEffect_ctl _ _).1.inserted.trans hn) ((runEffect_ctl _ _).1.once.trans hon) (fun _ => he.2.2.1)
      simp only [step, ha, ite_true, h2]
      refine ⟨?_, he.2.1⟩
      cases hd : st.due with
      | true => left; rw [he.1]; simp [hd]
      | false => right; exact ⟨hi.seen rfl hd, by rw [he.2.2.2.2 hd]⟩
  · cases x <;> simp only [step]
    case event t => exact absurd rfl (h1 t)
    case frame => simp [hr]
    case report b e => simp [ho]
    case reject r => simp [hp]
    case flush => exact absurd rfl h2

/-- **The rate after the mount** (bind.media.playback-rate), for an assignment binding and an element whose rate setter stores the
    number: whatever the insertion does to the rate, after the first flush the rate is ToNumber of the bound value, or the rate that
    the insertion left if that is NaN, and the bound value is this rate. -/
theorem rate_after_mount (hY : Y.Tracks) (hL : Lawful Y) (hH : ∀ n el, (Y.host.setRate n el).rate = n) (s : S) (el : El V N) :
    let st := run Y "playbackRate" s el [.flush]
    st.el.rate = (Y.js.toNum (Y.acc.get s)).getD (Y.host.insert el).rate ∧ st.s = Y.acc.set (Y.js.of (.num st.el.rate)) s ∧
      Y.js.toNum (Y.acc.get st.s) = some st.el.rate := by
  have h := (playback_rate hY s el (run Y "playbackRate" s el []) ⟨[], rfl⟩).2.1 rfl rfl
  dsimp only at h ⊢
  have e : run Y "playbackRate" s el [.flush] = step Y (kindOf "playbackRate") (run Y "playbackRate" s el []) .flush := rfl
  rw [e]
  generalize step Y (kindOf "playbackRate") (run Y "playbackRate" s el []) .flush = st at h ⊢
  have e1 : (run Y "playbackRate" s el []).s = s := rfl
  have e2 : (run Y "playbackRate" s el []).el = el := rfl
  rw [e1, e2] at h
  have hr : ∀ (v : V) (el : El V N), (replayE Y (rateWrite Y.js el.rate v) el).rate = (Y.js.toNum v).getD el.rate := by
    intro v el
    unfold rateWrite
    split
    · rename_i n hn
      rw [hn]
      split
      · rename_i h; simp [replayE, h]
      · simp [replayE, hH]
    · rename_i hn; simp [replayE, hn]
  obtain ⟨h1, h2⟩ := h
  have h3 : st.el.rate = (replayE Y (rateWrite Y.js (Y.host.insert el).rate (Y.acc.get s)) (Y.host.insert el)).rate := by
    rcases h2 with ⟨_, _, h2⟩ | ⟨_, h2⟩
    · rw [h2]
    · rw [h2, hr, hL.putGet, hL.num]; rfl
  refine ⟨h3.trans (hr _ _), by rw [h1, h3], by rw [h1, h3, hL.putGet, hL.num]⟩

/-! ## Dimension bindings (sec-bind-dimensions) -/

/-- **Element sizes** (bind.dimensions.element-size): `bind:clientWidth`, `bind:clientHeight`, `bind:offsetWidth` and
    `bind:offsetHeight`, for every run:

    1. the setup assigns nothing and starts to observe the element with the `border-box` option only;
    2. the first flush assigns the property of the element as it is after the insertion;
    3. a later flush does nothing, whatever the program has changed: the effect has no dependency;
    4. a report with the `border-box` option assigns the property that the element has then, whatever the entry; a report with another
       option assigns nothing;
    5. no other step does anything. -/
theorem element_size {name : String} (hn : name ∈ ["clientWidth", "clientHeight", "offsetWidth", "offsetHeight"]) (s : S)
    (el : El V N) :
    (run Y name s el []).log = [] ∧
    ∀ st, Reached Y name s el st →
      (st.alive = true → st.obs = ["border-box"]) ∧
      (st.alive = true → st.inserted = false → (step Y (kindOf name) st .flush).log =
        st.log ++ [.insert, .set (.raw ((Y.host.insert st.el).raw name))]) ∧
      (st.inserted = true → (step Y (kindOf name) st .flush).log = st.log) ∧
      (st.alive = true → ∀ box entry, (step Y (kindOf name) st (.report box entry)).log =
        st.log ++ (if box = "border-box" then [.set (.raw (st.el.raw name))] else [])) ∧
      ∀ x, x ≠ .flush → (∀ box entry, x ≠ .report box entry) → (step Y (kindOf name) st x).log = st.log := by
  have hk : kindOf name = .size name := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨by simp [run, hk, setup, base], fun st h => ?_⟩
  have hc := h.ctl
  have hr := h.noFrame (by rw [hk]; simp)
  have hp := h.plays (by rw [hk]; simp)
  rw [hk] at hc ⊢
  have hh : st.heard = [] := by
    cases ha : st.alive with
    | true => rw [hc.heard ha]; simp [Kind.events]
    | false => rw [(hc.gone ha).1]; simp [Kind.keeps]
  have hob : st.alive = true → st.obs = ["border-box"] := fun ha => by rw [hc.obs, ha]; rfl
  refine ⟨hob, fun ha hi => ?_, fun hi => ?_, fun ha box entry => ?_, fun x h1 h2 => ?_⟩
  · have ho : st.once = true := by rw [hc.once, ha, hi]; rfl
    have h1 : pass Y (.size name) st = { assign Y (.raw ((Y.host.insert st.el).raw name)) (inserting Y st) with once := false } := by
      rw [pass_eq]
      simp [Kind.effect, runOnce, inserting, hi, ho]
    have h2 : pass Y (.size name) (pass Y (.size name) st) = pass Y (.size name) st :=
      pass_idle _ (by rw [h1]; exact (inserting_eq st).2.2.2.1) (by rw [h1]) (by simp [Kind.effect])
    have h3 : step Y (.size name) st .flush = pass Y (.size name) (pass Y (.size name) st) := by simp only [step, ha, ite_true]
    rw [h3, h2, h1]
    simp [assign, (inserting_eq st).1, hi]
  · have ho : st.once = false := by rw [hc.once, hi]; simp
    simp only [step]
    split
    · rw [pass_idle _ hi ho (by simp [Kind.effect]), pass_idle _ hi ho (by simp [Kind.effect])]
    · rfl
  · simp only [step, hob ha, List.mem_singleton]
    split <;> simp [assign]
  · cases x <;> simp only [step]
    case event t => simp [hh]
    case frame => simp [hr]
    case report b e => exact absurd rfl (h2 b e)
    case reject r => simp [hp]
    case flush => exact absurd rfl h1

/-- The resize observer bindings with their box options. (bind.dimensions.resize-observer) -/
def entryTable : List (String × String) :=
  [("contentRect", "content-box"), ("contentBoxSize", "content-box"), ("borderBoxSize", "border-box"),
    ("devicePixelContentBoxSize", "device-pixel-content-box")]

/-- **Resize observer entries** (bind.dimensions.resize-observer), for every run of the binding of a row of `entryTable`:

    1. the setup assigns nothing and starts to observe the element with the box option of the row only;
    2. a report with this option assigns the property of the entry that has the name of the binding; a report with another option
       assigns nothing;
    3. no other step assigns, so nothing is assigned before the first report. -/
theorem resize_observer {name box : String} (hn : (name, box) ∈ entryTable) (s : S) (el : El V N) :
    (run Y name s el []).log = [] ∧
    ∀ st, Reached Y name s el st →
      (st.alive = true → st.obs = [box]) ∧
      (st.alive = true → ∀ b entry, (step Y (kindOf name) st (.report b entry)).log =
        st.log ++ (if b = box then [.set (.raw (entry name))] else [])) ∧
      (∀ x, (∀ b entry, x ≠ .report b entry) → sets (step Y (kindOf name) st x).log = sets st.log) := by
  have hk : kindOf name = .entry name box := by
    simp only [entryTable, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hn
    rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  refine ⟨by simp [run, hk, setup, base], fun st h => ?_⟩
  have hc := h.ctl
  have hr := h.noFrame (by rw [hk]; simp)
  have hp := h.plays (by rw [hk]; simp)
  rw [hk] at hc ⊢
  have hh : st.heard = [] := by
    cases ha : st.alive with
    | true => rw [hc.heard ha]; simp [Kind.events]
    | false => rw [(hc.gone ha).1]; simp [Kind.keeps]
  have hob : st.alive = true → st.obs = [box] := fun ha => by rw [hc.obs, ha]; rfl
  refine ⟨hob, fun ha b entry => ?_, fun x h1 => ?_⟩
  · simp only [step, hob ha, List.mem_singleton]
    split <;> simp [assign]
  · cases x
    case event t => simp [step, hh]
    case frame => simp [step, hr]
    case report b e => exact absurd rfl (h1 b e)
    case reject r => simp [step, hp]
    case flush =>
      cases ha : st.alive with
      | false => simp [step, ha]
      | true =>
        rw [(flush_none (Y := Y) (k := .entry name box) rfl ha (by rw [hc.once]; simp [Kind.once])).1, sets_append]
        split <;> simp [sets, Act.out]
    all_goals rfl

/-- **The element is no longer observed** (bind.dimensions.unobserve): when a dimension binding is destroyed, whenever this happens
    (also before the first flush), it observes the element with no box option any more, and whatever happens afterwards, reports
    included, the binding does nothing. -/
theorem unobserve {name : String} (hn : name ∈ ["clientWidth", "clientHeight", "offsetWidth", "offsetHeight", "contentRect",
    "contentBoxSize", "borderBoxSize", "devicePixelContentBoxSize"]) {s : S} {el : El V N} {st : St S V N}
    (h : Reached Y name s el st) (xs : List (Step S V N)) :
    let st' := xs.foldl (step Y (kindOf name)) (step Y (kindOf name) st .destroy)
    st'.obs = [] ∧ st'.log = st.log := by
  have hk : (kindOf name).keeps = false ∧ kindOf name ≠ .paused := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kindOf, Kind.keeps]
  have hp := h.plays hk.2
  have h0 : (step Y (kindOf name) st .destroy).obs = [] ∧ (step Y (kindOf name) st .destroy).log = st.log ∧
      (step Y (kindOf name) st .destroy).heard = [] ∧ (step Y (kindOf name) st .destroy).raf = false ∧
      (step Y (kindOf name) st .destroy).alive = false ∧ (step Y (kindOf name) st .destroy).plays = 0 := by
    simp [step, hk.1, hp]
  dsimp only
  generalize step Y (kindOf name) st .destroy = d at h0
  induction xs generalizing d with
  | nil => exact ⟨h0.1, h0.2.1⟩
  | cons x xs ih =>
    refine ih _ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h0
    cases x <;> simp_all [step]

end SvelteRender.Pkg11Bindings09
