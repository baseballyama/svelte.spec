/-
  Annex D.6 (SvelteRender), work package 11-bindings-09: what every step keeps.

  `step_replay`: the program state and the element are what the recorded actions make of them. `Ctl`: which events, box options, frames
  and effects a binding that is set up, or destroyed, still has. `Hist`: the variables of the binding are what the actions say about its
  history, and an effect that is not due has seen the current bound value.
-/
import SvelteRender.Pkg11Bindings09

namespace SvelteRender.Pkg11Bindings09

variable {S V N : Type}

/-! ## The last action of a kind -/

theorem lastOf_append {A B : Type} (f : A → Option B) (l l' : List A) :
    lastOf f (l ++ l') = (lastOf f l').or (lastOf f l) := by
  have h : ∀ (l : List A) (a : Option B), l.foldl (fun a x => (f x).or a) a = (lastOf f l).or a := by
    intro l
    induction l with
    | nil => intro a; simp [lastOf]
    | cons x l ih =>
      intro a
      simp only [List.foldl_cons, lastOf]
      rw [ih, ih ((f x).or none)]
      cases lastOf f l <;> simp
  simp only [lastOf, List.foldl_append]
  exact h _ _

@[simp] theorem lastOf_nil {A B : Type} (f : A → Option B) : lastOf f [] = none := rfl

@[simp] theorem lastOf_cons {A B : Type} (f : A → Option B) (x : A) (l : List A) :
    lastOf f (x :: l) = (lastOf f l).or (f x) := by
  have := lastOf_append f [x] l
  simpa [lastOf] using this

/-! ## The actions determine the state -/

/-- `st'` comes from `st` by the actions `l`. -/
structure Does (Y : Sys S V N) (st st' : St S V N) (l : List (Act V N)) : Prop where
  log : st'.log = st.log ++ l
  s : st'.s = replayS Y l st.s
  el : st'.el = replayE Y l st.el

theorem Does.trans {Y : Sys S V N} {a b c : St S V N} {l l' : List (Act V N)} (h : Does Y a b l) (h' : Does Y b c l') :
    Does Y a c (l ++ l') :=
  ⟨by rw [h'.log, h.log, List.append_assoc], by rw [h'.s, h.s, replayS, replayS, replayS, List.foldl_append],
    by rw [h'.el, h.el, replayE, replayE, replayE, List.foldl_append]⟩

theorem Does.refl (Y : Sys S V N) (a : St S V N) : Does Y a a [] := ⟨by simp, rfl, rfl⟩

variable [DecidableEq N] {Y : Sys S V N}

theorem handler_does (k : Kind) (st : St S V N) : ∃ l, Does Y st (handler Y k st) l := by
  have no : ∀ st' : St S V N, st'.log = st.log → st'.s = st.s → st'.el = st.el → ∃ l, Does Y st st' l :=
    fun st' h1 h2 h3 => ⟨[], by simp [h1], h2, h3⟩
  have one : ∀ (o : Out V N) (st' : St S V N), st'.log = st.log ++ [.set o] → st'.s = Y.acc.set (Y.js.of o) st.s →
      st'.el = st.el → ∃ l, Does Y st st' l := fun o st' h1 h2 h3 => ⟨[.set o], h1, h2, h3⟩
  cases k <;> simp only [handler]
  case ranges p es c =>
    split
    · exact no _ rfl rfl rfl
    · exact one _ _ rfl rfl rfl
  case time =>
    split
    · exact no _ rfl rfl rfl
    · exact one _ _ rfl rfl rfl
  case paused =>
    split
    · exact no _ rfl rfl rfl
    · exact one _ _ rfl rfl rfl
  all_goals first | exact no _ rfl rfl rfl | exact one _ _ rfl rfl rfl

theorem runEffect_does (k : Kind) (st : St S V N) : ∃ l, Does Y st (runEffect Y k st) l := by
  have no : ∃ l, Does Y st st l := ⟨[], .refl Y st⟩
  unfold runEffect
  split
  · exact no
  · cases k <;> simp only
    case twoWay p e => exact ⟨[.run (Y.acc.get st.s), .put p (Y.acc.get st.s)], by simp, rfl, rfl⟩
    case time =>
      split
      · split
        · exact ⟨[.run _], rfl, rfl, rfl⟩
        · rename_i n _ _; exact ⟨[.run (Y.acc.get st.s), .putTime n], by simp, rfl, rfl⟩
      · exact ⟨[.run _], rfl, rfl, rfl⟩
    case paused =>
      split
      · exact ⟨[.run _], rfl, rfl, rfl⟩
      · split
        · exact ⟨[.run (Y.acc.get st.s), .pause], by simp, rfl, rfl⟩
        · exact ⟨[.run (Y.acc.get st.s), .play], by simp, rfl, rfl⟩
    case rate =>
      split
      · split
        · exact ⟨[.run _], rfl, rfl, rfl⟩
        · rename_i n _ _; exact ⟨[.run (Y.acc.get st.s), .putRate n], by simp, rfl, rfl⟩
      · exact ⟨[.run _], rfl, rfl, rfl⟩
    all_goals exact no

omit [DecidableEq N] in
theorem runOnce_does (k : Kind) (st : St S V N) : ∃ l, Does Y st (runOnce Y k st) l := by
  unfold runOnce
  split
  · exact ⟨[], .refl Y st⟩
  · cases k <;> simp only
    case rate => exact ⟨[.set _], rfl, rfl, rfl⟩
    case size p => exact ⟨[.set _], rfl, rfl, rfl⟩
    all_goals exact ⟨[], .refl Y st⟩

/-- The insertion of the element. -/
def inserting (Y : Sys S V N) (st : St S V N) : St S V N :=
  if st.inserted then st else { st with inserted := true, el := Y.host.insert st.el, log := st.log ++ [.insert] }

omit [DecidableEq N] in
theorem inserting_does (st : St S V N) : ∃ l, Does Y st (inserting Y st) l := by
  unfold inserting
  split
  · exact ⟨[], .refl Y st⟩
  · exact ⟨[.insert], rfl, rfl, rfl⟩

theorem pass_eq (k : Kind) (st : St S V N) : pass Y k st =
    runOnce Y k (if k.effect = some false then runEffect Y k (inserting Y (if k.effect = some true then runEffect Y k st else st))
      else inserting Y (if k.effect = some true then runEffect Y k st else st)) := rfl

/-- A traversal is made of these parts. -/
theorem pass_induct {P : St S V N → Prop} (k : Kind) (he : k.effect.isSome = true → ∀ st, P st → P (runEffect Y k st))
    (hi : ∀ st, P st → P (inserting Y st)) (ho : ∀ st, P st → P (runOnce Y k st)) (st : St S V N) (h : P st) :
    P (pass Y k st) := by
  rw [pass_eq]
  refine ho _ ?_
  cases hk : k.effect with
  | none => exact hi _ h
  | some b =>
    have he := he (by rw [hk]; rfl)
    cases b
    · exact he _ (hi _ h)
    · exact hi _ (he _ h)

theorem pass_does (k : Kind) (st : St S V N) : ∃ l, Does Y st (pass Y k st) l :=
  pass_induct (P := fun st' => ∃ l, Does Y st st' l) k
    (fun _ st' ⟨l, h⟩ => let ⟨l', h'⟩ := runEffect_does k st'; ⟨l ++ l', h.trans h'⟩)
    (fun st' ⟨l, h⟩ => let ⟨l', h'⟩ := inserting_does st'; ⟨l ++ l', h.trans h'⟩)
    (fun st' ⟨l, h⟩ => let ⟨l', h'⟩ := runOnce_does k st'; ⟨l ++ l', h.trans h'⟩) st ⟨[], .refl Y st⟩

/-- What a step does without the binding: the assignments of the program, and the changes of the element by the host. -/
def Step.env (st : St S V N) : Step S V N → S × El V N
  | .prog f => (f st.s, st.el)
  | .host f => (st.s, f st.el)
  | _ => (st.s, st.el)

/-- **The actions are all that a binding does** (sec-bind-runtime-setup, bind.runtime.function): each step appends actions to the
    record; the program state after it is the one that the program made, with one call of the setter for each recorded [[Set]], and
    the element is the one that the host made, with the recorded operations applied. -/
theorem step_replay (Y : Sys S V N) (k : Kind) (st : St S V N) (x : Step S V N) :
    ∃ l, (step Y k st x).log = st.log ++ l ∧ (step Y k st x).s = replayS Y l (x.env st).1 ∧
      (step Y k st x).el = replayE Y l (x.env st).2 := by
  have go : ∀ {st' : St S V N}, (∃ l, Does Y st st' l) → ∃ l, st'.log = st.log ++ l ∧ st'.s = replayS Y l st.s ∧
      st'.el = replayE Y l st.el := fun ⟨l, h⟩ => ⟨l, h.log, h.s, h.el⟩
  have no : ∃ l, Does Y st st l := ⟨[], .refl Y st⟩
  cases x <;> simp only [step, Step.env]
  case prog f => exact ⟨[], by simp, rfl, rfl⟩
  case host f => exact ⟨[], by simp, rfl, rfl⟩
  case event t =>
    split
    · exact go (handler_does k st)
    · exact go no
  case frame =>
    split
    · obtain ⟨l, h⟩ := handler_does (Y := Y) k { st with raf := false }
      exact ⟨l, h.log, h.s, h.el⟩
    · exact go no
  case report b e =>
    split
    · cases k <;> first | exact go no | exact ⟨[.set _], rfl, rfl, rfl⟩
    · exact go no
  case resolve => exact ⟨[], by simp, rfl, rfl⟩
  case reject r =>
    split
    · exact go no
    · exact ⟨[.set (.bool true), .raise r], by simp [assign], rfl, rfl⟩
  case flush =>
    split
    · obtain ⟨l, h⟩ := pass_does (Y := Y) k st
      obtain ⟨l', h'⟩ := pass_does (Y := Y) k (pass Y k st)
      exact go ⟨_, h.trans h'⟩
    · exact go no
  case destroy => exact ⟨[], by simp, rfl, rfl⟩

/-! ## Runs -/

/-- Something that the setup establishes and every step keeps holds after every run. -/
theorem run_induct {P : St S V N → Prop} (name : String) (s : S) (el : El V N) (h0 : P (setup Y (kindOf name) s el))
    (hs : ∀ st x, P st → P (step Y (kindOf name) st x)) (steps : List (Step S V N)) : P (run Y name s el steps) := by
  unfold run
  generalize setup Y (kindOf name) s el = st at h0
  induction steps generalizing st with
  | nil => exact h0
  | cons x xs ih => exact ih _ (hs _ _ h0)

theorem run_snoc (name : String) (s : S) (el : El V N) (steps : List (Step S V N)) (x : Step S V N) :
    run Y name s el (steps ++ [x]) = step Y (kindOf name) (run Y name s el steps) x := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Listeners, observers and frames -/

/-- The parts of the state that are not values: which events and box options the binding has now. -/
structure Ctl (k : Kind) (st : St S V N) : Prop where
  heard : st.alive = true → st.heard = if k = .rate ∧ st.once = true then [] else k.events
  gone : st.alive = false → st.heard = (if k.keeps then k.events else []) ∧ st.raf = false
  obs : st.obs = if st.alive then k.boxes else []
  once : st.once = (st.alive && k.once && !st.inserted)

/-- The same listeners, observers and scheduled effects. -/
structure SameCtl (st st' : St S V N) : Prop where
  heard : st'.heard = st.heard
  obs : st'.obs = st.obs
  once : st'.once = st.once
  alive : st'.alive = st.alive
  inserted : st'.inserted = st.inserted

theorem handler_ctl (k : Kind) (st : St S V N) : SameCtl st (handler Y k st) := by
  cases k <;> simp only [handler] <;> repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem runEffect_ctl (k : Kind) (st : St S V N) :
    SameCtl st (runEffect Y k st) ∧ (runEffect Y k st).raf = st.raf ∧ (runEffect Y k st).fresh = st.fresh := by
  unfold runEffect
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · cases k <;> dsimp only <;> repeat' split
    all_goals exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- What a traversal does to them. -/
theorem pass_ctl (k : Kind) (st : St S V N) (ho : st.once = true → k.once = true) :
    (pass Y k st).heard = (if k = .rate ∧ st.once = true then k.events else st.heard) ∧ (pass Y k st).obs = st.obs ∧
      (pass Y k st).once = false ∧ (pass Y k st).alive = st.alive ∧ (pass Y k st).inserted = true ∧ (pass Y k st).raf = st.raf := by
  have hi : ∀ st : St S V N, (inserting Y st).heard = st.heard ∧ (inserting Y st).obs = st.obs ∧
      (inserting Y st).once = st.once ∧ (inserting Y st).alive = st.alive ∧ (inserting Y st).inserted = true ∧
      (inserting Y st).raf = st.raf := by
    intro st
    unfold inserting
    split
    · rename_i h; exact ⟨rfl, rfl, rfl, rfl, h, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have he := fun st => runEffect_ctl (Y := Y) k st
  have key : ∃ st', pass Y k st = runOnce Y k st' ∧ st'.heard = st.heard ∧ st'.obs = st.obs ∧ st'.once = st.once ∧
      st'.alive = st.alive ∧ st'.inserted = true ∧ st'.raf = st.raf := by
    refine ⟨_, pass_eq k st, ?_⟩
    cases hk : k.effect with
    | none => simpa using hi st
    | some b =>
      cases b
      · have h := he (inserting Y st)
        have h' := hi st
        simp only [Option.some.injEq, Bool.false_eq_true, ite_true, ite_false]
        exact ⟨h.1.heard.trans h'.1, h.1.obs.trans h'.2.1, h.1.once.trans h'.2.2.1, h.1.alive.trans h'.2.2.2.1,
          h.1.inserted.trans h'.2.2.2.2.1, h.2.1.trans h'.2.2.2.2.2⟩
      · have h := he st
        have h' := hi (runEffect Y k st)
        simp only [Option.some.injEq, Bool.true_eq_false, ite_true, ite_false]
        exact ⟨h'.1.trans h.1.heard, h'.2.1.trans h.1.obs, h'.2.2.1.trans h.1.once, h'.2.2.2.1.trans h.1.alive,
          h'.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.1⟩
  obtain ⟨st', h, h1, h2, h3, h4, h5, h6⟩ := key
  rw [h, ← h1, ← h2, ← h3, ← h4, ← h6]
  rw [← h3] at ho
  unfold runOnce
  cases hc : st'.once with
  | false => simp [hc, h5]
  | true =>
    have := ho hc
    cases k <;> simp_all [Kind.once, assign]

theorem setup_ctl (k : Kind) (s : S) (el : El V N) : Ctl k (setup Y k s el) := by
  have key : ∀ st : St S V N, st.heard = (if k = .rate then [] else k.events) → st.obs = k.boxes → st.once = k.once →
      st.alive = true → st.inserted = false → Ctl k st := by
    intro st h1 h2 h3 h4 h5
    refine ⟨fun _ => ?_, fun h => by simp [h4] at h, by simp [h2, h4], by simp [h3, h4, h5]⟩
    rw [h1, h3]
    by_cases hr : k = .rate
    · subst hr; rfl
    · simp [hr]
  have same : ∀ {st st' : St S V N}, SameCtl st st' → Ctl k st → st.alive = true → st'.alive = true → Ctl k st' := by
    intro st st' h c h1 h2
    exact ⟨fun _ => by rw [h.heard, h.once]; exact c.heard h1, fun h3 => by simp [h2] at h3,
      by rw [h.obs, h.alive]; exact c.obs, by rw [h.once, h.alive, h.inserted]; exact c.once⟩
  unfold setup
  cases k <;> simp only
  case twoWay p e => exact same (runEffect_ctl _ _).1 (key _ rfl rfl rfl rfl rfl) rfl (runEffect_ctl _ _).1.alive
  case time => exact same (runEffect_ctl _ _).1 (key _ rfl rfl rfl rfl rfl) rfl (runEffect_ctl _ _).1.alive
  case read p e c => exact same (handler_ctl _ _) (key _ rfl rfl rfl rfl rfl) rfl (handler_ctl _ _).alive
  case ranges p e c => exact same (handler_ctl _ _) (key _ rfl rfl rfl rfl rfl) rfl (handler_ctl _ _).alive
  case paused =>
    split
    · exact same (handler_ctl _ _) (key _ rfl rfl rfl rfl rfl) rfl (handler_ctl _ _).alive
    · exact key _ rfl rfl rfl rfl rfl
  all_goals exact key _ rfl rfl rfl rfl rfl

theorem handler_raf (k : Kind) (st : St S V N) : (handler Y k st).raf = if k = .time then !st.el.paused else st.raf := by
  cases k <;> simp only [handler] <;> repeat' split
  all_goals first | rfl | (rename_i h; cases h) | simp_all

theorem step_ctl (k : Kind) (st : St S V N) (x : Step S V N) (h : Ctl k st) : Ctl k (step Y k st x) := by
  have same : ∀ {st' : St S V N}, SameCtl st st' → (st.alive = false → st'.raf = false) → Ctl k st' := by
    intro st' h' hr
    refine ⟨fun h1 => ?_, fun h1 => ?_, by rw [h'.obs, h'.alive]; exact h.obs, by rw [h'.once, h'.alive, h'.inserted]; exact h.once⟩
    · rw [h'.heard, h'.once]; exact h.heard (h'.alive ▸ h1)
    · rw [h'.heard]; exact ⟨(h.gone (h'.alive ▸ h1)).1, hr (h'.alive ▸ h1)⟩
  have hra : st.alive = false → st.raf = false := fun h1 => (h.gone h1).2
  cases x <;> simp only [step]
  case prog f => exact same ⟨rfl, rfl, rfl, rfl, rfl⟩ hra
  case host f => exact same ⟨rfl, rfl, rfl, rfl, rfl⟩ hra
  case event t =>
    split
    · rename_i ht
      refine same (handler_ctl k st) (fun h1 => ?_)
      rw [handler_raf]
      split
      · rename_i hk
        rw [(h.gone h1).1, hk] at ht
        cases ht
      · exact hra h1
    · exact h
  case frame =>
    split
    · rename_i hr
      have h' := handler_ctl (Y := Y) k { st with raf := false }
      exact same ⟨h'.heard, h'.obs, h'.once, h'.alive, h'.inserted⟩ (fun h1 => by rw [hra h1] at hr; cases hr)
    · exact h
  case report b e =>
    split
    · cases k <;> exact same ⟨rfl, rfl, rfl, rfl, rfl⟩ hra
    · exact h
  case resolve => exact same ⟨rfl, rfl, rfl, rfl, rfl⟩ hra
  case reject r =>
    split
    · exact h
    · exact same ⟨rfl, rfl, rfl, rfl, rfl⟩ hra
  case flush =>
    split
    · rename_i ha
      have ho : st.once = true → k.once = true := by rw [h.once]; simp only [Bool.and_eq_true]; exact fun h => h.1.2
      have p1 := pass_ctl (Y := Y) k st ho
      have p2 := pass_ctl (Y := Y) k (pass Y k st) (by rw [p1.2.2.1]; simp)
      have a2 : (pass Y k (pass Y k st)).alive = true := p2.2.2.2.1.trans (p1.2.2.2.1.trans ha)
      refine ⟨fun _ => ?_, fun h1 => by simp [a2] at h1, ?_, ?_⟩
      · rw [p2.1, p2.2.2.1, p1.2.2.1, p1.1]
        simp only [Bool.false_eq_true, and_false, ite_false]
        split
        · rfl
        · rename_i hn; rw [h.heard ha]; simp [hn]
      · rw [p2.2.1, p1.2.1, a2, h.obs, ha]
      · rw [p2.2.2.1, p2.2.2.2.2.1]; simp
    · exact h
  case destroy => exact ⟨fun h1 => by simp at h1, fun _ => ⟨rfl, rfl⟩, rfl, by simp⟩

theorem run_ctl (name : String) (s : S) (el : El V N) (steps : List (Step S V N)) : Ctl (kindOf name) (run Y name s el steps) :=
  run_induct name s el (setup_ctl _ _ _) (fun _ _ => step_ctl _ _ _) steps

/-! ## The variables of the binding and the history -/

/-- The Number that `bind:currentTime` read (and assigned) or wrote. (bind.media.current-time) -/
def Act.time : Act V N → Option N
  | .set (.num n) => some n
  | .putTime n => some n
  | _ => none

/-- The array of ranges that was assigned. -/
def Act.arr : Act V N → Option (List (Range N))
  | .set (.ranges _ l) => some l
  | _ => none

/-- The paused value that `bind:paused` learned: one that it assigned, or ToBoolean of the bound value when its effect ran.
    (bind.media.paused) -/
def Act.paused (J : Js V N) : Act V N → Option Bool
  | .set (.bool b) => some b
  | .run v => some (J.toBool v)
  | _ => none

/-- The identities of the arrays that were assigned. -/
def arrays (l : List (Act V N)) : List Nat :=
  l.filterMap (fun a => match a with | .set (.ranges i _) => some i | _ => none)

/-- The variables of the binding are those that its actions give, and a binding effect that is not due has seen the bound value. `v0`
    is the bound value at the setup. -/
structure Hist (Y : Sys S V N) (k : Kind) (v0 : V) (st : St S V N) : Prop where
  seen : k.effect.isSome = true → st.due = false → lastOf Act.ran st.log = some (Y.acc.get st.s)
  last : k = .time → st.last = lastOf Act.time st.log
  known : k = .paused → st.known = (lastOf (Act.paused Y.js) st.log).or (Y.js.asBool v0)
  arr : ∀ p es c, k = .ranges p es c → st.arr = lastOf Act.arr st.log
  ids : (arrays st.log).Nodup ∧ ∀ i ∈ arrays st.log, i < st.fresh

omit [DecidableEq N] in
/-- A [[Set]] of a value that the variables already have. -/
theorem assign_hist (hY : Y.Tracks) {k : Kind} {v0 : V} {st st' : St S V N} {o : Out V N} (h : Hist Y k v0 st)
    (e : st' = assign Y o { st with last := st'.last, known := st'.known, arr := st'.arr, fresh := st'.fresh, raf := st'.raf, plays := st'.plays })
    (h1 : k = .time → st'.last = ((Act.set o : Act V N).time).or st.last)
    (h2 : k = .paused → st'.known = ((Act.set o).paused Y.js).or st.known)
    (h3 : ∀ p es c, k = .ranges p es c → st'.arr = ((Act.set o : Act V N).arr).or st.arr)
    (h4 : (∀ i l, o ≠ .ranges i l) ∧ st'.fresh = st.fresh ∨ (∃ l, o = .ranges st.fresh l) ∧ st'.fresh = st.fresh + 1) :
    Hist Y k v0 st' := by
  have hl : st'.log = st.log ++ [.set o] := by rw [e]; rfl
  have hs : st'.s = Y.acc.set (Y.js.of o) st.s := by rw [e]; rfl
  have hd : st'.due = (st.due || Y.dep st.s (Y.acc.set (Y.js.of o) st.s)) := by rw [e]; rfl
  refine ⟨fun hk hd' => ?_, fun hk => ?_, fun hk => ?_, fun p es c hk => ?_, ?_⟩
  · rw [hd, Bool.or_eq_false_iff] at hd'
    rw [hl, lastOf_append, hs, hY _ _ hd'.2]
    simpa [Act.ran] using h.seen hk hd'.1
  · rw [h1 hk, hl, lastOf_append, h.last hk]; simp
  · rw [h2 hk, hl, lastOf_append, h.known hk]; simp [Option.or_assoc]
  · rw [h3 p es c hk, hl, lastOf_append, h.arr p es c hk]; simp
  · rw [hl]
    rcases h4 with ⟨ho, hf⟩ | ⟨⟨l, rfl⟩, hf⟩
    · have : arrays (st.log ++ [.set o]) = arrays st.log := by
        cases o <;> first | (simp [arrays]; done) | exact absurd rfl (ho _ _)
      rw [this, hf]; exact h.ids
    · have : arrays (st.log ++ [.set (.ranges st.fresh l)]) = arrays st.log ++ [st.fresh] := by simp [arrays]
      rw [this, hf]
      refine ⟨List.nodup_append.2 ⟨h.ids.1, by simp, ?_⟩, ?_⟩
      · intro a ha b hb
        have := h.ids.2 a ha
        simp only [List.mem_singleton] at hb
        omega
      · intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · have := h.ids.2 i hi; omega
        · simp only [List.mem_singleton] at hi; omega

theorem handler_hist (hY : Y.Tracks) {k : Kind} {v0 : V} {st : St S V N} (h : Hist Y k v0 st) : Hist Y k v0 (handler Y k st) := by
  have skip : ∀ b, Hist Y k v0 { st with raf := b } := fun b => ⟨h.seen, h.last, h.known, h.arr, h.ids⟩
  cases k <;> simp only [handler]
  case twoWay p e => exact assign_hist hY h rfl (by simp) (by simp) (by simp) (.inl ⟨by simp, rfl⟩)
  case read p e c => exact assign_hist hY h rfl (by simp) (by simp) (by simp) (.inl ⟨by simp, rfl⟩)
  case ranges p e c =>
    split
    · exact h
    · exact assign_hist hY h rfl (by simp) (by simp) (by simp [Act.arr, assign]) (.inr ⟨⟨_, rfl⟩, rfl⟩)
  case time =>
    split
    · exact skip _
    · exact assign_hist hY h rfl (by simp [Act.time, assign]) (by simp) (by simp) (.inl ⟨by simp, rfl⟩)
  case paused =>
    split
    · exact h
    · exact assign_hist hY h rfl (by simp) (by simp [Act.paused, assign]) (by simp) (.inl ⟨by simp, rfl⟩)
  case rate => exact assign_hist hY h rfl (by simp) (by simp) (by simp) (.inl ⟨by simp, rfl⟩)
  all_goals exact h

theorem runEffect_hist {k : Kind} {v0 : V} {st : St S V N} (hk : k.effect.isSome = true) (h : Hist Y k v0 st) :
    Hist Y k v0 (runEffect Y k st) := by
  have ids : ∀ (l : List (Act V N)) (st' : St S V N), st'.log = st.log ++ l → arrays l = [] → st'.fresh = st.fresh →
      (arrays st'.log).Nodup ∧ ∀ i ∈ arrays st'.log, i < st'.fresh := by
    intro l st' h1 h2 h3
    have : arrays st'.log = arrays st.log := by
      rw [h1]; simp only [arrays, List.filterMap_append] at h2 ⊢; rw [h2, List.append_nil]
    rw [this, h3]; exact h.ids
  unfold runEffect
  split
  · exact h
  · cases k <;> simp only [Kind.effect, Option.isSome_none, Bool.false_eq_true] at hk <;> simp only
    case twoWay p e =>
      exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], by simp, by simp, by simp, ids [_, _] _ (by simp; exact ⟨rfl, rfl⟩) rfl rfl⟩
    case time =>
      have hl := h.last rfl
      split
      · split
        · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], fun _ => by simp [lastOf_append, Act.time, hl], by simp, by simp,
            ids [_] _ rfl rfl rfl⟩
        · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], fun _ => by simp [lastOf_append, Act.time], by simp, by simp,
            ids [_, _] _ (by simp; exact ⟨rfl, rfl⟩) rfl rfl⟩
      · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], fun _ => by simp [lastOf_append, Act.time, hl], by simp, by simp,
          ids [_] _ rfl rfl rfl⟩
    case paused =>
      split
      · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], by simp, fun _ => by simp [lastOf_append, Act.paused], by simp,
          ids [_] _ rfl rfl rfl⟩
      · split
        · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], by simp, fun _ => by simp [lastOf_append, Act.paused], by simp,
            ids [_, _] _ (by simp; exact ⟨rfl, rfl⟩) rfl rfl⟩
        · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], by simp, fun _ => by simp [lastOf_append, Act.paused], by simp,
            ids [_, _] _ (by simp; exact ⟨rfl, rfl⟩) rfl rfl⟩
    case rate =>
      split
      · split
        · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], by simp, by simp, by simp, ids [_] _ rfl rfl rfl⟩
        · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], by simp, by simp, by simp,
            ids [_, _] _ (by simp; exact ⟨rfl, rfl⟩) rfl rfl⟩
      · exact ⟨fun _ _ => by simp [lastOf_append, Act.ran], by simp, by simp, by simp, ids [_] _ rfl rfl rfl⟩

omit [DecidableEq N] in
theorem inserting_hist {k : Kind} {v0 : V} {st : St S V N} (h : Hist Y k v0 st) : Hist Y k v0 (inserting Y st) := by
  unfold inserting
  split
  · exact h
  · refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_, fun p es c h1 => ?_, ?_⟩
    · simpa [lastOf_append, Act.ran] using h.seen h1 h2
    · simpa [lastOf_append, Act.time] using h.last h1
    · simpa [lastOf_append, Act.paused] using h.known h1
    · simpa [lastOf_append, Act.arr] using h.arr p es c h1
    · have := h.ids
      simpa [arrays] using this

omit [DecidableEq N] in
theorem runOnce_hist (hY : Y.Tracks) {k : Kind} {v0 : V} {st : St S V N} (h : Hist Y k v0 st) : Hist Y k v0 (runOnce Y k st) := by
  have skip : ∀ {st' : St S V N} (l : List String), Hist Y k v0 st' → Hist Y k v0 { st' with once := false, heard := l } :=
    fun l h => ⟨h.seen, h.last, h.known, h.arr, h.ids⟩
  unfold runOnce
  split
  · exact h
  · cases k <;> simp only
    case rate => exact skip _ (assign_hist hY h rfl (by simp) (by simp) (by simp) (.inl ⟨by simp, rfl⟩))
    case size p => exact skip _ (assign_hist hY h rfl (by simp) (by simp) (by simp) (.inl ⟨by simp, rfl⟩))
    all_goals exact h

theorem pass_hist (hY : Y.Tracks) {k : Kind} {v0 : V} {st : St S V N} (h : Hist Y k v0 st) : Hist Y k v0 (pass Y k st) :=
  pass_induct k (fun hk _ h => runEffect_hist hk h) (fun _ h => inserting_hist h) (fun _ h => runOnce_hist hY h) st h

theorem setup_hist (hY : Y.Tracks) (k : Kind) (s : S) (el : El V N) : Hist Y k (Y.acc.get s) (setup Y k s el) := by
  have h0 : ∀ st : St S V N, st.due = k.effect.isSome → st.last = none → (k = .paused → st.known = Y.js.asBool (Y.acc.get s)) →
      st.arr = none → st.log = [] → Hist Y k (Y.acc.get s) st := by
    intro st h1 h2 h3 h4 h5
    refine ⟨fun h h' => ?_, fun _ => ?_, fun hk => ?_, fun _ _ _ _ => ?_, ?_⟩
    · rw [h1, h] at h'; cases h'
    · rw [h2, h5]; rfl
    · rw [h3 hk, h5]; rfl
    · rw [h4, h5]; rfl
    · rw [h5]; simp [arrays]
  unfold setup
  cases k <;> simp only
  case twoWay p e => exact runEffect_hist rfl (h0 _ rfl rfl (by simp) rfl rfl)
  case time => exact runEffect_hist rfl (h0 _ rfl rfl (by simp) rfl rfl)
  case read p e c => exact handler_hist hY (h0 _ rfl rfl (by simp) rfl rfl)
  case ranges p e c => exact handler_hist hY (h0 _ rfl rfl (by simp) rfl rfl)
  case paused =>
    split
    · simp only [handler, reduceCtorEq, ite_false]
      refine assign_hist hY (h0 { s, el, due := true, heard := Kind.events .paused, known := Y.js.asBool (Y.acc.get s) } rfl rfl (fun _ => rfl) rfl rfl) rfl (by simp) (by simp [Act.paused, assign]) (by simp) (.inl ⟨by simp, rfl⟩)
    · exact h0 _ rfl rfl (fun _ => rfl) rfl rfl
  all_goals exact h0 _ rfl rfl (by simp) rfl rfl

theorem step_hist (hY : Y.Tracks) {k : Kind} {v0 : V} {st : St S V N} (x : Step S V N) (h : Hist Y k v0 st) :
    Hist Y k v0 (step Y k st x) := by
  cases x <;> simp only [step]
  case prog f =>
    refine ⟨fun h1 h2 => ?_, h.last, h.known, h.arr, h.ids⟩
    simp only [Bool.or_eq_false_iff] at h2
    rw [hY _ _ h2.2]; exact h.seen h1 h2.1
  case host f => exact ⟨h.seen, h.last, h.known, h.arr, h.ids⟩
  case event t =>
    split
    · exact handler_hist hY h
    · exact h
  case frame =>
    split
    · exact handler_hist hY (st := { st with raf := false }) ⟨h.seen, h.last, h.known, h.arr, h.ids⟩
    · exact h
  case report b e =>
    split
    · cases k <;> first | exact h | exact assign_hist hY h rfl (by simp) (by simp) (by simp) (.inl ⟨by simp, rfl⟩)
    · exact h
  case resolve => exact ⟨h.seen, h.last, h.known, h.arr, h.ids⟩
  case reject r =>
    split
    · exact h
    · have h1 : Hist Y k v0 (assign Y (.bool true) { st with plays := st.plays - 1, known := some true }) :=
        assign_hist hY h rfl (by simp [Act.time, assign]) (by simp [Act.paused, assign]) (by simp [Act.arr, assign])
          (.inl ⟨by simp, rfl⟩)
      refine ⟨fun h2 h3 => ?_, fun h2 => ?_, fun h2 => ?_, fun p es c h2 => ?_, ?_⟩
      · simpa [lastOf_append, Act.ran] using h1.seen h2 h3
      · simpa [lastOf_append, Act.time] using h1.last h2
      · simpa [lastOf_append, Act.paused] using h1.known h2
      · simpa [lastOf_append, Act.arr] using h1.arr p es c h2
      · have := h1.ids
        simpa [arrays] using this
  case flush =>
    split
    · exact pass_hist hY (pass_hist hY h)
    · exact h
  case destroy => exact ⟨h.seen, h.last, h.known, h.arr, h.ids⟩

theorem run_hist (hY : Y.Tracks) (name : String) (s : S) (el : El V N) (steps : List (Step S V N)) :
    Hist Y (kindOf name) (Y.acc.get s) (run Y name s el steps) :=
  run_induct name s el (setup_hist hY _ _ _) (fun _ x => step_hist hY x) steps

end SvelteRender.Pkg11Bindings09
