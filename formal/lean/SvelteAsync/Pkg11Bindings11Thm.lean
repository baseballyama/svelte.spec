/-
  Annex D.9 (SvelteAsync), work package 11-bindings-11: the theorems on the focus rule: bind.value.focused-deferred and bind.select.focused-deferred.
-/
import SvelteAsync.Pkg11Bindings11

namespace SvelteAsync.Full.Pkg11Bindings11

open SvelteAsync (W Rid latest srcVal dedup)
open SvelteAsync.Full.Pkg08Async05 (latest_app)

set_option linter.unusedSectionVars false

variable {E V : Type} [DecidableEq V] [Inhabited V] (C : Cfg E V)

/-! ## The machine is that of the library -/

theorem effX_st (s : X E V) (st' : St V) : (effX C s st').st = st' := by
  unfold effX
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem stabX_st : ∀ (n : Nat) (s : X E V), (stabX C n s).st = stab C.A n s.st
  | 0, _ => rfl
  | n + 1, s => by
    unfold stabX stab
    cases advance C.A s.st with
    | none => rfl
    | some st' => rw [stabX_st n, effX_st]

theorem feed_st (s : X E V) (e : Event V) : (feed C s e).st = step C.A s.st e := by
  unfold feed; simp only; rw [stabX_st]; rfl

/-- The element observes the machine and does not change it: every state of the component is one that the extended machine reaches. (sec-async-batches) -/
theorem runX_reach (el : E) (is : List (In E V)) : Reach C.A (runX C (startX C el) is).st := by
  suffices ∀ (is : List (In E V)) (s : X E V), Reach C.A s.st → Reach C.A (runX C s is).st from this is _ .init
  intro is
  induction is with
  | nil => intro s h; exact h
  | cons i is ih =>
    intro s h
    refine ih _ ?_
    cases i with
    | task acts =>
      unfold stepX
      simp only
      split
      · exact h
      · rw [feed_st]; exact .step _ h
    | resolve r v => unfold stepX; rw [feed_st]; exact .step _ h
    | tick => exact h
    | focus b => exact h

/-- A step of the settlement commits a batch without pending work and with no earlier batch to merge into, or it changes no committed write. -/
theorem advance_done {A : App V} {st st' : St V} (h : advance A st = some st') :
    (∃ c ∈ st.bs, ready c = true ∧ nearest st.bs c = none ∧ st' = revalAll A (commitB st c)) ∨ st'.done = st.done := by
  unfold advance at h
  split at h
  · cases h; exact .inr rfl
  · split at h
    · rename_i c hc
      cases h
      cases hn : nearest st.bs c with
      | some a => exact .inr rfl
      | none => exact .inl ⟨c, List.mem_of_find?_eq_some hc, List.find?_some hc, hn, rfl⟩
    · split at h
      · cases h; exact .inr rfl
      · cases h

/-! ## The rule -/

/-- The condition of the requirement on a batch with the writes `ws`: the binding assigned the bound value in it, and no other code (and no later assignment) has written the bound
  value after that assignment. `tag t`: the last write of the task `t` to the source was made by the binding (`own_last`). -/
def Assigned (tag : Nat → Bool) (x : Nat) (ws : List (W V)) : Prop :=
  ∃ w ∈ ws, w.src = x ∧ tag w.bid = true ∧ ∀ w' ∈ ws, w'.src = x → w'.bid ≤ w.bid

theorem latest_ne_none {ws : List (W V)} {i : Nat} {w : W V} (hw : w ∈ ws) (hs : w.src = i) : ∃ w', latest ws i = some w' := by
  cases h : latest ws i with
  | none => exact absurd hs (latest_none h w hw)
  | some w' => exact ⟨w', rfl⟩

/-- bind.value.focused-deferred and bind.select.focused-deferred: for every component, element and state, when a batch `c` that has a new write of the bound source is committed, the
  binding effect runs in the state of this commit, and the element is kept as the user left it if it is focused, the binding assigned the bound value in this batch
  and no other code has written it after that; in every other case it is written with the value that the effect observes. -/
theorem focused_deferred (s : X E V) {c : Batch V} {w : W V} (hw : w ∈ c.ws) (hx : w.src = C.x) (hnew : ∀ w' ∈ s.st.done, w'.src = C.x → w'.bid < w.bid) :
    let s' := effX C s (revalAll C.A (commitB s.st c))
    let v := srcVal C.A.init s'.st.done C.x
    ((s.foc = true ∧ Assigned s.tag C.x c.ws) → s'.el = s.el ∧ s'.runs = s.runs ++ [(v, true)]) ∧
      (¬ (s.foc = true ∧ Assigned s.tag C.x c.ws) → s'.el = C.H.write v s.el ∧ s'.runs = s.runs ++ [(v, false)]) := by
  intro s' v
  have hd : (revalAll C.A (commitB s.st c)).done = c.ws ++ s.st.done := rfl
  obtain ⟨w1, h1⟩ := latest_ne_none (i := C.x) (List.mem_append_left s.st.done hw) hx
  obtain ⟨m1, m2, m3⟩ := latest_spec h1
  have hc : w1 ∈ c.ws := by
    rcases List.mem_append.1 m1 with h | h
    · exact h
    · have := hnew w1 h m2; have := m3 w (List.mem_append_left _ hw) hx; omega
  have hne : latest s.st.done C.x ≠ some w1 := by
    intro h
    have := hnew w1 (latest_spec h).1 m2; have := m3 w (List.mem_append_left _ hw) hx; omega
  have hv : v = w1.val := by
    show srcVal C.A.init s'.st.done C.x = _
    rw [show s'.st = revalAll C.A (commitB s.st c) from effX_st _ _ _, hd]
    unfold srcVal; rw [h1]
  have ha : Assigned s.tag C.x c.ws ↔ s.tag w1.bid = true := by
    constructor
    · rintro ⟨w2, h2, h3, h4, h5⟩
      have a1 := h5 w1 hc m2
      have a2 := m3 w2 (List.mem_append_left _ h2) h3
      rw [Nat.le_antisymm a1 a2]; exact h4
    · intro h; exact ⟨w1, hc, m2, h, fun w' hw' hs => m3 w' (List.mem_append_left _ hw') hs⟩
  have hs' : s' = if s.foc && s.tag w1.bid then { s with st := revalAll C.A (commitB s.st c), runs := s.runs ++ [(w1.val, true)] }
      else { s with st := revalAll C.A (commitB s.st c), el := C.H.write w1.val s.el, runs := s.runs ++ [(w1.val, false)] } := by
    show effX C s _ = _
    unfold effX
    rw [hd, h1]
    simp only
    rw [ite_eq_right hne]
  rw [ha, hv, hs']
  constructor
  · rintro ⟨h2, h3⟩; simp [h2, h3]
  · intro h
    have : (s.foc && s.tag w1.bid) = false := by
      cases h2 : s.foc <;> cases h3 : s.tag w1.bid <;> simp_all
    simp [this]

/-- What a step of the settlement adds to the committed writes, if the binding effect runs: writes of the committed batch, and the one that the effect observes is among them. -/
theorem latest_new {ws done : List (W V)} {i : Nat} {w : W V} (h : latest (ws ++ done) i = some w) (hne : latest done i ≠ some w) : w ∈ ws ∧ w.src = i := by
  rcases latest_app ws done i with h1 | h1
  · rw [h1] at h; exact absurd h hne
  · rw [h1] at h; exact ⟨(latest_spec h).1, (latest_spec h).2.1⟩

/-- A step of the settlement that is no commit of a batch with a write of the bound source does not run the binding effect and leaves the element as it is; neither does a commit
  whose writes of the source are all older than a committed one. (bind.value.focused-deferred, bind.value.focused-programmatic) -/
theorem effect_idle (s : X E V) {st' : St V} (h : advance C.A s.st = some st')
    (hold : ∀ c ∈ s.st.bs, st' = revalAll C.A (commitB s.st c) → ∀ w ∈ c.ws, w.src = C.x → ∃ w' ∈ s.st.done, w'.src = C.x ∧ w.bid < w'.bid) :
    (effX C s st').el = s.el ∧ (effX C s st').runs = s.runs := by
  have key : ∀ w, latest st'.done C.x = some w → latest s.st.done C.x = some w := by
    intro w hw
    rcases advance_done h with ⟨c, hc, _, _, rfl⟩ | hd
    · refine Decidable.byContradiction fun hne => ?_
      obtain ⟨h1, h2⟩ := latest_new (ws := c.ws) (done := s.st.done) hw hne
      obtain ⟨w', h3, h4, h5⟩ := hold c hc rfl w h1 h2
      have := (latest_spec hw).2.2 w' (List.mem_append_right _ h3) h4
      omega
    · rw [← hd]; exact hw
  unfold effX
  split
  · exact ⟨rfl, rfl⟩
  · rename_i w hw
    rw [ite_eq_left (key w hw)]; exact ⟨rfl, rfl⟩

/-! ## The writes of a task -/

theorem lastOf_snoc (i : Nat) (p : Nat × V) : ∀ ws : List (Nat × V), lastOf i (ws ++ [p]) = if p.1 = i then some p.2 else lastOf i ws
  | [] => rfl
  | q :: ws => by
    rw [List.cons_append, lastOf, lastOf_snoc i p ws, lastOf]
    by_cases h : p.1 = i
    · simp [h]
    · simp [h]

/-- The act of a task that writes the bound source, and whether the binding made it. -/
def Act.byBinding : Act E V → Bool
  | .prog _ _ => false
  | _ => true

/-- Whether an act writes the bound source: it assigns another value than the current one. -/
def writes (hist : List (W V)) (t : T E V) (a : Act E V) : Prop :=
  match a with
  | .user e => cur C hist t C.x ≠ C.tr (C.H.read e)
  | .own => cur C hist t C.x ≠ C.tr (C.H.read t.el)
  | .prog i v => i = C.x ∧ cur C hist t C.x ≠ v

theorem actStep_own (hist : List (W V)) (t : T E V) (a : Act E V) :
    (writes C hist t a → (actStep C hist t a).own = a.byBinding) ∧ (¬ writes C hist t a → (actStep C hist t a).own = t.own) := by
  have hc : ∀ (t : T E V) (e : E) (rs : List V), cur C hist { t with el := e, rs := rs } C.x = cur C hist t C.x := fun _ _ _ => rfl
  cases a with
  | user e =>
    simp only [writes, actStep, put, hc, Act.byBinding]
    constructor
    · intro h; rw [ite_eq_right h]; simp
    · intro h; rw [ite_eq_left (Decidable.not_not.1 h)]
  | own =>
    simp only [writes, actStep, put, Act.byBinding]
    constructor
    · intro h; rw [ite_eq_right h]; simp
    · intro h; rw [ite_eq_left (Decidable.not_not.1 h)]
  | prog i v =>
    simp only [writes, actStep, put, Act.byBinding]
    constructor
    · rintro ⟨rfl, h⟩; rw [ite_eq_right h]; simp
    · intro h
      split
      · rfl
      · rename_i h1
        have : i ≠ C.x := by rintro rfl; exact h ⟨rfl, h1⟩
        simp [this]

/-- What `tag` records of a task: the binding assigned the bound value in it, and no other code has written it after that assignment (a write of a value that the source
  has already is none). (bind.value.focused-deferred) -/
theorem own_last (hist : List (W V)) (acts : List (Act E V)) (el : E) (rs : List V) :
    let after := fun l : List (Act E V) => l.foldl (actStep C hist) ⟨[], false, el, rs⟩
    (after acts).own = true ↔ ∃ pre a post, acts = pre ++ a :: post ∧ writes C hist (after pre) a ∧ a.byBinding = true ∧
      ∀ p b q, post = p ++ b :: q → ¬ writes C hist (after (pre ++ a :: p)) b := by
  intro after
  suffices ∀ (n : Nat) (acts : List (Act E V)), acts.length = n → ((after acts).own = true ↔ ∃ pre a post, acts = pre ++ a :: post ∧ writes C hist (after pre) a ∧
      a.byBinding = true ∧ ∀ p b q, post = p ++ b :: q → ¬ writes C hist (after (pre ++ a :: p)) b) from this _ acts rfl
  intro n
  induction n with
  | zero =>
    intro acts hl
    rw [List.length_eq_zero_iff.1 hl]
    constructor
    · intro h; exact absurd h (by simp [after])
    · rintro ⟨pre, a, post, h, _⟩; simp at h
  | succ n ih =>
    intro acts hl
    obtain ⟨l, x, rfl⟩ : ∃ l x, acts = l ++ [x] := by
      rcases List.eq_nil_or_concat acts with rfl | ⟨l, x, rfl⟩
      · simp at hl
      · exact ⟨l, x, by simp⟩
    have hs : after (l ++ [x]) = actStep C hist (after l) x := by simp [after]
    obtain ⟨o1, o2⟩ := actStep_own C hist (after l) x
    rw [hs]
    by_cases hw : writes C hist (after l) x
    · rw [o1 hw]
      constructor
      · intro hb; exact ⟨l, x, [], rfl, hw, hb, fun p b q h => by simp at h⟩
      · rintro ⟨pre, a, post, h1, h2, h3, h4⟩
        rcases List.eq_nil_or_concat post with rfl | ⟨p, y, rfl⟩
        · obtain ⟨rfl, h⟩ := List.append_inj' h1 rfl
          simp only [List.cons.injEq, and_true] at h; exact h ▸ h3
        · rw [show pre ++ a :: p.concat y = (pre ++ a :: p) ++ [y] by simp] at h1
          obtain ⟨rfl, h⟩ := List.append_inj' h1 rfl
          simp only [List.cons.injEq, and_true] at h
          exact absurd (h ▸ hw) (h4 p y [] (by simp))
    · rw [o2 hw, ih l (by simpa using hl)]
      constructor
      · rintro ⟨pre, a, post, rfl, h2, h3, h4⟩
        refine ⟨pre, a, post ++ [x], by simp, h2, h3, fun p b q h => ?_⟩
        rcases List.eq_nil_or_concat q with rfl | ⟨q, y, rfl⟩
        · obtain ⟨rfl, h⟩ := List.append_inj' h rfl
          exact (by simpa using h : x = b) ▸ hw
        · rw [show p ++ b :: q.concat y = (p ++ b :: q) ++ [y] by simp] at h
          exact h4 p b q (List.append_inj' h rfl).1
      · rintro ⟨pre, a, post, h1, h2, h3, h4⟩
        rcases List.eq_nil_or_concat post with rfl | ⟨p, y, rfl⟩
        · obtain ⟨rfl, h⟩ := List.append_inj' h1 rfl
          simp only [List.cons.injEq, and_true] at h; exact absurd (h ▸ h2) hw
        · rw [show pre ++ a :: p.concat y = (pre ++ a :: p) ++ [y] by simp] at h1
          obtain ⟨rfl, _⟩ := List.append_inj' h1 rfl
          exact ⟨pre, a, p, rfl, h2, h3, fun p' b q h => h4 p' b (q ++ [y]) (by rw [h]; simp)⟩

/-! ## What the user typed stays -/

theorem mem_dedup : ∀ {ws : List (Nat × V)} {x : Nat × V}, x ∈ dedup ws → x ∈ ws
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [dedup] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedup h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedup h)

theorem lastOf_none {i : Nat} : ∀ {ws : List (Nat × V)}, lastOf i ws = none ↔ ∀ p ∈ ws, p.1 ≠ i
  | [] => by simp [lastOf]
  | q :: ws => by
    unfold lastOf
    cases h : lastOf i ws with
    | some v =>
      simp only [reduceCtorEq, false_iff]
      intro h1
      have := (lastOf_none (i := i) (ws := ws)).2 fun p hp => h1 p (List.mem_cons_of_mem _ hp)
      rw [h] at this; cases this
    | none =>
      have := lastOf_none.1 h
      by_cases hq : q.1 = i
      · simp [hq]
      · simp only [hq, ite_false, true_iff]
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hq
        · exact this p hp

theorem latest_dedup (t i : Nat) : ∀ ws : List (Nat × V),
    latest ((dedup ws).map (fun p => (⟨p.1, p.2, t⟩ : W V))) i = (lastOf i ws).map (fun v => ⟨i, v, t⟩)
  | [] => rfl
  | q :: ws => by
    have ih := latest_dedup t i ws
    unfold dedup lastOf
    split
    · rename_i ha
      rw [ih]
      cases h : lastOf i ws with
      | some v => rfl
      | none =>
        have : q.1 ≠ i := by
          rintro rfl
          obtain ⟨p, hp, he⟩ := List.any_eq_true.1 ha
          exact lastOf_none.1 h p hp (by simpa using he)
        simp [this]
    · rename_i ha
      rw [List.map_cons]
      unfold latest
      rw [ih]
      cases h : lastOf i ws with
      | none => by_cases hq : q.1 = i <;> simp [hq]
      | some v =>
        have : q.1 ≠ i := by
          rintro rfl
          have : lastOf q.1 ws = none := lastOf_none.2 fun p hp he => ha (List.any_eq_true.2 ⟨p, hp, by simpa using he⟩)
          rw [h] at this; cases this
        simp [this]

/-- The latest writes after a task are those of the task over those before. -/
theorem hist_task {hist : List (W V)} {t : Nat} (hh : ∀ w ∈ hist, w.bid < t) (init : Nat → V) (ws : List (Nat × V)) (i : Nat) :
    srcVal init (hist ++ (dedup ws).map (fun p => (⟨p.1, p.2, t⟩ : W V))) i = (lastOf i ws).getD (srcVal init hist i) := by
  have hd := latest_dedup t i ws
  unfold srcVal
  cases hl : lastOf i ws with
  | none =>
    rw [hl] at hd
    rcases latest_app hist ((dedup ws).map (fun p => (⟨p.1, p.2, t⟩ : W V))) i with h | h
    · cases h2 : latest hist i with
      | none => rw [h, hd]; rfl
      | some w =>
        rw [hd] at h
        exact absurd (latest_spec h2).2.1 (latest_none h w (List.mem_append_left _ (latest_spec h2).1))
    · rw [h]; rfl
  | some v =>
    rw [hl] at hd
    rcases latest_app hist ((dedup ws).map (fun p => (⟨p.1, p.2, t⟩ : W V))) i with h | h
    · rw [h, hd]; rfl
    · cases h2 : latest hist i with
      | none =>
        rw [h2] at h
        exact absurd (latest_spec hd).2.1 (latest_none h _ (List.mem_append_right _ (latest_spec hd).1))
      | some w =>
        rw [h2] at h
        have h3 := (latest_spec h).2.2 _ (List.mem_append_right _ (latest_spec hd).1) rfl
        have h4 := hh w (latest_spec h2).1
        simp only at h3; omega

theorem advance_keep {A : App V} {st st' : St V} (h : advance A st = some st') :
    st'.hist = st.hist ∧ st'.clock = st.clock ∧ ∀ b ∈ st'.bs, ∀ w ∈ b.ws, ∃ a ∈ st.bs, w ∈ a.ws := by
  have hre : ∀ st1 : St V, ∀ b ∈ (revalAll A st1).bs, ∃ a ∈ st1.bs, b.ws = a.ws := by
    intro st1 b hb
    rw [revalAll_bs] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact ⟨a, ha, (revalB_skel A st1 a).2.2⟩
  have hm : ∀ a ∈ st.bs, ∀ c ∈ st.bs, ∀ b ∈ (revalAll A (mergeSt A st a c)).bs, ∀ w ∈ b.ws, ∃ a ∈ st.bs, w ∈ a.ws := by
    intro a ha c hc b hb w hw
    obtain ⟨b1, h1, h2⟩ := hre _ b hb
    rw [h2] at hw
    rcases mem_mergeSt h1 with ⟨h3, _⟩ | ⟨rfl, _⟩
    · exact ⟨b1, h3, hw⟩
    · rcases List.mem_append.1 hw with hw | hw
      · exact ⟨c, hc, hw⟩
      · exact ⟨a, ha, hw⟩
  unfold advance at h
  split at h
  · rename_i b a hf
    cases h
    unfold findConflict at hf
    obtain ⟨b', hb', h1⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨a', h2, h3⟩ := Option.map_eq_some_iff.1 h1
    cases h3
    exact ⟨rfl, rfl, hm _ (List.mem_filter.1 (List.mem_of_getLast? h2)).1 _ hb'⟩
  · split at h
    · rename_i c hc
      have hc := List.mem_of_find?_eq_some hc
      cases h
      split
      · rename_i a ha
        exact ⟨rfl, rfl, hm _ (List.mem_filter.1 (List.mem_of_getLast? ha)).1 _ hc⟩
      · refine ⟨rfl, rfl, fun b hb w hw => ?_⟩
        obtain ⟨b1, h1, h2⟩ := hre _ b hb
        exact ⟨b1, (List.mem_filter.1 h1).1, h2 ▸ hw⟩
    · split at h
      · cases h
        refine ⟨rfl, rfl, fun b hb w hw => ?_⟩
        obtain ⟨b1, h1, h2⟩ := hre _ b hb
        exact ⟨b1, h1, h2 ▸ hw⟩
      · cases h

/-- While only the binding writes the bound source and the element has the focus: the writes are older than the clock; those of the open batches to the source are the binding's;
  and as long as step 2.d has to be performed, the source has the value that the element gives. -/
structure Own (s : X E V) : Prop where
  foc : s.foc = true
  hist : ∀ w ∈ s.st.hist, w.bid < s.st.clock
  old : ∀ b ∈ s.st.bs, ∀ w ∈ b.ws, w.bid < s.st.clock
  own : ∀ b ∈ s.st.bs, ∀ w ∈ b.ws, w.src = C.x → s.tag w.bid = true
  rs : s.rs ≠ [] → srcVal C.A.init s.st.hist C.x = C.H.read s.el ∧ C.H.write (C.H.read s.el) s.el = s.el

theorem effX_own {s : X E V} (h : Own C s) {st' : St V} (ha : advance C.A s.st = some st') :
    Own C (effX C s st') ∧ (effX C s st').el = s.el := by
  have hel : (effX C s st').el = s.el := by
    unfold effX
    split
    · rfl
    · rename_i w hw
      split
      · rfl
      · rename_i hne
        have : s.tag w.bid = true := by
          rcases advance_done ha with ⟨c, hc, _, _, rfl⟩ | hd
          · obtain ⟨h1, h2⟩ := latest_new (ws := c.ws) (done := s.st.done) hw hne
            exact h.own c hc w h1 h2
          · rw [hd] at hw; exact absurd hw hne
        rw [ite_eq_left (by simp [h.foc, this])]
  have hr : (effX C s st').foc = s.foc ∧ (effX C s st').tag = s.tag ∧ (effX C s st').rs = s.rs := by
    unfold effX
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3⟩ := advance_keep ha
  refine ⟨⟨by rw [hr.1]; exact h.foc, ?_, ?_, ?_, ?_⟩, hel⟩
  · rw [effX_st, k1, k2]; exact h.hist
  · rw [effX_st, k2]
    intro b hb w hw
    obtain ⟨a, h1, h2⟩ := k3 b hb w hw
    exact h.old a h1 w h2
  · rw [effX_st, hr.2.1]
    intro b hb w hw
    obtain ⟨a, h1, h2⟩ := k3 b hb w hw
    exact h.own a h1 w h2
  · rw [effX_st, hr.2.2, k1, hel]; exact h.rs

theorem stabX_own : ∀ (n : Nat) {s : X E V}, Own C s → Own C (stabX C n s) ∧ (stabX C n s).el = s.el
  | 0, _, h => ⟨h, rfl⟩
  | n + 1, s, h => by
    unfold stabX
    cases ha : advance C.A s.st with
    | none => exact ⟨h, rfl⟩
    | some st' =>
      obtain ⟨h1, h2⟩ := effX_own C h ha
      obtain ⟨h3, h4⟩ := stabX_own n h1
      exact ⟨h3, h4.trans h2⟩

/-- What the user made of the element last. -/
def typed (el : E) : In E V → E
  | .task acts => acts.foldl (fun e a => match a with | .user e' => e' | _ => e) el
  | _ => el

/-- An input in which only the binding writes the bound source, and that does not take the focus; for an element with step 2.d, the user gives it states that are read and
  written back unchanged. -/
def Quiet : In E V → Prop
  | .task acts => ∀ a ∈ acts, (∀ i v, a = .prog i v → i ≠ C.x) ∧ (∀ e, a = .user e → C.H.resync = true → C.H.write (C.H.read e) e = e)
  | .focus b => b = true
  | _ => True

theorem task_quiet (hist : List (W V)) (htr : C.H.resync = true → ∀ v, C.tr v = v) : ∀ (acts : List (Act E V)) (t : T E V), Quiet C (.task acts) →
    (t.rs ≠ [] → cur C hist t C.x = C.H.read t.el ∧ C.H.write (C.H.read t.el) t.el = t.el) → (t.rs ≠ [] → C.H.resync = true) →
    (t.own = true ∨ lastOf C.x t.ws = none) →
    let r := acts.foldl (actStep C hist) t
    (r.rs ≠ [] → cur C hist r C.x = C.H.read r.el ∧ C.H.write (C.H.read r.el) r.el = r.el) ∧ (r.rs ≠ [] → C.H.resync = true) ∧
      (r.own = true ∨ lastOf C.x r.ws = none) ∧ r.el = acts.foldl (fun e a => match a with | .user e' => e' | _ => e) t.el
  | [], t, _, h1, h2, h3 => ⟨h1, h2, h3, rfl⟩
  | a :: acts, t, hq, h1, h2, h3 => by
    have hq' : Quiet C (.task acts) := fun b hb => hq b (List.mem_cons_of_mem _ hb)
    obtain ⟨q1, q2⟩ := hq a List.mem_cons_self
    have hput : ∀ (v : V) (t : T E V), cur C hist (put C hist true C.x v t) C.x = v ∧ (put C hist true C.x v t).el = t.el ∧ (put C hist true C.x v t).rs = t.rs ∧
        ((t.own = true ∨ lastOf C.x t.ws = none) → (put C hist true C.x v t).own = true ∨ lastOf C.x (put C hist true C.x v t).ws = none) := by
      intro v t
      unfold put
      split
      · rename_i h; exact ⟨h, rfl, rfl, id⟩
      · refine ⟨?_, rfl, rfl, fun _ => .inl (by simp)⟩
        unfold cur; simp only [lastOf_snoc]; simp
    rw [List.foldl_cons, List.foldl_cons]
    cases a with
    | user e =>
      obtain ⟨p1, p2, p3, p4⟩ := hput (C.tr (C.H.read e)) { t with el := e, rs := if C.H.resync then t.rs ++ [C.H.read e] else t.rs }
      have hrs : (put C hist true C.x (C.tr (C.H.read e)) { t with el := e, rs := if C.H.resync then t.rs ++ [C.H.read e] else t.rs }).rs ≠ [] → C.H.resync = true := by
        rw [p3]; intro h; cases hr : C.H.resync with
        | true => rfl
        | false => rw [hr] at h; have := h2 (by simpa using h); rw [hr] at this; exact this
      have := task_quiet hist htr acts (actStep C hist t (.user e)) hq' (fun h => by
        have hr := hrs h
        show cur C hist (put C hist true C.x _ _) C.x = _ ∧ _
        rw [show (actStep C hist t (.user e)).el = e from p2, p1, htr hr]
        exact ⟨rfl, q2 e rfl hr⟩) hrs (p4 h3)
      rwa [show (actStep C hist t (.user e)).el = e from p2] at this
    | own =>
      obtain ⟨p1, p2, p3, p4⟩ := hput (C.tr (C.H.read t.el)) t
      have := task_quiet hist htr acts (actStep C hist t .own) hq' (fun h => by
        have h : t.rs ≠ [] := by rw [show (actStep C hist t .own).rs = t.rs from p3] at h; exact h
        show cur C hist (put C hist true C.x _ _) C.x = _ ∧ _
        rw [show (actStep C hist t .own).el = t.el from p2, p1, htr (h2 h)]
        exact ⟨rfl, (h1 h).2⟩) (fun h => h2 (by rw [show (actStep C hist t .own).rs = t.rs from p3] at h; exact h)) (p4 h3)
      rwa [show (actStep C hist t .own).el = t.el from p2] at this
    | prog i v =>
      have hi : i ≠ C.x := q1 i v rfl
      have k : cur C hist (put C hist false i v t) C.x = cur C hist t C.x ∧ (put C hist false i v t).el = t.el ∧ (put C hist false i v t).rs = t.rs ∧
          (put C hist false i v t).own = t.own ∧ lastOf C.x (put C hist false i v t).ws = lastOf C.x t.ws := by
        unfold put
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · refine ⟨?_, rfl, rfl, by simp, by simp only [lastOf_snoc, hi, ite_false]⟩
          unfold cur; simp only [lastOf_snoc, hi, ite_false]
      obtain ⟨k1, k2, k3, k4, k5⟩ := k
      have := task_quiet hist htr acts (actStep C hist t (.prog i v)) hq' (by
        show (put C hist false i v t).rs ≠ [] → cur C hist (put C hist false i v t) C.x = C.H.read (put C hist false i v t).el ∧
          C.H.write (C.H.read (put C hist false i v t).el) (put C hist false i v t).el = (put C hist false i v t).el
        rw [k1, k2, k3]; exact h1) (by
        show (put C hist false i v t).rs ≠ [] → _
        rw [k3]; exact h2) (by
        show (put C hist false i v t).own = true ∨ lastOf C.x (put C hist false i v t).ws = none
        rw [k4, k5]; exact h3)
      rwa [show (actStep C hist t (.prog i v)).el = t.el from k2] at this

theorem stepX_own (htr : C.H.resync = true → ∀ v, C.tr v = v) {s : X E V} (h : Own C s) (hrs : s.rs ≠ [] → C.H.resync = true) {i : In E V} (hq : Quiet C i) :
    Own C (stepX C s i) ∧ (stepX C s i).el = typed s.el i ∧ ((stepX C s i).rs ≠ [] → C.H.resync = true) := by
  have stab_rs : ∀ (n : Nat) (s : X E V), (stabX C n s).rs = s.rs := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      unfold stabX
      split
      · rfl
      · rw [ih]; unfold effX
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
  cases i with
  | tick =>
    refine ⟨?_, ?_, fun h => absurd rfl h⟩
    · have : (stepX C s .tick).el = s.el := by
        show s.rs.foldl _ s.el = s.el
        by_cases hn : s.rs = []
        · rw [hn]; rfl
        · obtain ⟨h1, h2⟩ := h.rs hn
          have : ∀ l : List V, l.foldl (resync C (srcVal C.A.init s.st.hist C.x)) s.el = s.el := by
            intro l
            induction l with
            | nil => rfl
            | cons a l ih =>
              have : resync C (srcVal C.A.init s.st.hist C.x) s.el a = s.el := by unfold resync; split; rfl; rw [h1, h2]
              rw [List.foldl_cons, this, ih]
          exact this _
      exact ⟨h.foc, h.hist, h.old, h.own, fun h => absurd rfl h⟩
    · show s.rs.foldl _ s.el = s.el
      by_cases hn : s.rs = []
      · rw [hn]; rfl
      · obtain ⟨h1, h2⟩ := h.rs hn
        have : ∀ l : List V, l.foldl (resync C (srcVal C.A.init s.st.hist C.x)) s.el = s.el := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih =>
            have : resync C (srcVal C.A.init s.st.hist C.x) s.el a = s.el := by unfold resync; split; rfl; rw [h1, h2]
            rw [List.foldl_cons, this, ih]
        exact this _
  | focus b => cases hq; exact ⟨⟨rfl, h.hist, h.old, h.own, h.rs⟩, rfl, hrs⟩
  | resolve r v =>
    have h1 : Own C { s with st := revalAll C.A (pre s.st (.resolve r v)) } := by
      have key : (pre s.st (.resolve r v)).hist = s.st.hist ∧ (pre s.st (.resolve r v)).clock = s.st.clock ∧
          ∀ b ∈ (pre s.st (.resolve r v)).bs, ∃ a ∈ s.st.bs, b.ws = a.ws := by
        unfold pre
        simp only
        split
        · refine ⟨rfl, rfl, fun b hb => ?_⟩
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
          exact ⟨a, ha, rfl⟩
        · exact ⟨rfl, rfl, fun b hb => ⟨b, hb, rfl⟩⟩
      obtain ⟨k1, k2, k3⟩ := key
      have k4 : ∀ b ∈ (revalAll C.A (pre s.st (.resolve r v))).bs, ∃ a ∈ s.st.bs, b.ws = a.ws := by
        intro b hb
        rw [revalAll_bs] at hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        obtain ⟨a', ha', he⟩ := k3 a ha
        exact ⟨a', ha', ((revalB_skel C.A _ a).2.2).trans he⟩
      refine ⟨h.foc, ?_, ?_, ?_, ?_⟩
      · show ∀ w ∈ (pre s.st (.resolve r v)).hist, w.bid < (pre s.st (.resolve r v)).clock
        rw [k1, k2]; exact h.hist
      · show ∀ b ∈ (revalAll C.A (pre s.st (.resolve r v))).bs, ∀ w ∈ b.ws, w.bid < (pre s.st (.resolve r v)).clock
        rw [k2]
        intro b hb w hw
        obtain ⟨a, ha, he⟩ := k4 b hb
        exact h.old a ha w (he ▸ hw)
      · intro b hb w hw
        obtain ⟨a, ha, he⟩ := k4 b hb
        exact h.own a ha w (he ▸ hw)
      · show s.rs ≠ [] → srcVal C.A.init (pre s.st (.resolve r v)).hist C.x = _ ∧ _
        rw [k1]; exact h.rs
    obtain ⟨h2, h3⟩ := stabX_own C (measure C.A (revalAll C.A (pre s.st (.resolve r v)))) h1
    refine ⟨h2, h3, ?_⟩
    show (stabX C _ _).rs ≠ [] → _
    rw [stab_rs]; exact hrs
  | task acts =>
    obtain ⟨t1, t2, t3, t4⟩ := task_quiet C s.st.hist htr acts ⟨[], false, s.el, s.rs⟩ hq (fun hn => h.rs hn) hrs (.inr rfl)
    change (task C s acts).rs ≠ [] → cur C s.st.hist (task C s acts) C.x = _ ∧ _ at t1
    change (task C s acts).rs ≠ [] → _ at t2
    change (task C s acts).own = true ∨ lastOf C.x (task C s acts).ws = none at t3
    change (task C s acts).el = typed s.el (.task acts) at t4
    have hstep : stepX C s (.task acts) = (if (task C s acts).ws = [] then { s with el := (task C s acts).el, rs := (task C s acts).rs }
        else feed C { s with el := (task C s acts).el, rs := (task C s acts).rs, tag := fun n => if n = s.st.clock then (task C s acts).own else s.tag n }
          (.update s.st.clock (task C s acts).ws)) := rfl
    rw [hstep]
    split
    · rename_i hw
      refine ⟨⟨h.foc, h.hist, h.old, h.own, fun hn => ?_⟩, t4, t2⟩
      have := t1 hn
      unfold cur at this
      rw [hw] at this; exact this
    · have hp : pre s.st (.update s.st.clock (task C s acts).ws) = addBatch s.st s.st.clock (task C s acts).ws := by unfold pre; simp
      have h1 : Own C { s with el := (task C s acts).el, rs := (task C s acts).rs, tag := fun n => if n = s.st.clock then (task C s acts).own else s.tag n, st := revalAll C.A (addBatch s.st s.st.clock (task C s acts).ws) } := by
        have k4 : ∀ b ∈ (revalAll C.A (addBatch s.st s.st.clock (task C s acts).ws)).bs, (∃ a ∈ s.st.bs, b.ws = a.ws) ∨
            b.ws = (dedup (task C s acts).ws).map (fun p => ⟨p.1, p.2, s.st.clock⟩) := by
          intro b hb
          rw [revalAll_bs] at hb
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
          rw [(revalB_skel C.A _ a).2.2]
          rcases List.mem_append.1 ha with ha | ha
          · exact .inl ⟨a, ha, rfl⟩
          · rw [List.mem_singleton.1 ha]; exact .inr rfl
        refine ⟨h.foc, ?_, ?_, ?_, ?_⟩
        · intro w hw
          show w.bid < s.st.clock + 1
          rcases List.mem_append.1 hw with hw | hw
          · have := h.hist w hw; omega
          · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hw; simp
        · intro b hb w hw
          show w.bid < s.st.clock + 1
          rcases k4 b hb with ⟨a, ha, he⟩ | he
          · have := h.old a ha w (he ▸ hw); omega
          · rw [he] at hw; obtain ⟨p, _, rfl⟩ := List.mem_map.1 hw; simp
        · intro b hb w hw hx
          show (if w.bid = s.st.clock then (task C s acts).own else s.tag w.bid) = true
          rcases k4 b hb with ⟨a, ha, he⟩ | he
          · have h5 := h.old a ha w (he ▸ hw)
            rw [ite_eq_right (by omega)]; exact h.own a ha w (he ▸ hw) hx
          · rw [he] at hw; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
            simp only [ite_true]
            rcases t3 with t3 | t3
            · exact t3
            · exact absurd hx (lastOf_none.1 t3 p (mem_dedup hp))
        · intro hn
          show srcVal C.A.init (s.st.hist ++ (dedup (task C s acts).ws).map (fun p => (⟨p.1, p.2, s.st.clock⟩ : W V))) C.x = _ ∧ _
          rw [hist_task h.hist]; exact t1 hn
      obtain ⟨h2, h3⟩ := stabX_own C (measure C.A (revalAll C.A (addBatch s.st s.st.clock (task C s acts).ws))) h1
      unfold feed
      simp only [hp]
      refine ⟨h2, h3.trans t4, ?_⟩
      rw [stab_rs]; exact t2

/-- bind.value.focused-deferred and bind.select.focused-deferred, their purpose: as long as the element keeps the focus and only its binding assigns the bound value, the element
  shows what the user gave it last, whatever the component, whatever else is assigned, however many updates are pending, in whatever order they settle and whatever
  step 2.d does; no commit of an earlier batch replaces it. The start is any page where the writes of the open batches to the bound source are the binding's and no step
  2.d is due. For a function binding on an input, step 2.d may of course write what the setter made of the value, so `tr` is the identity there. -/
theorem typed_stays (htr : C.H.resync = true → ∀ v, C.tr v = v) (is : List (In E V)) (s : X E V) (hf : s.foc = true) (hr : s.rs = [])
    (hc : ∀ w ∈ s.st.hist, w.bid < s.st.clock) (ho : ∀ b ∈ s.st.bs, ∀ w ∈ b.ws, w.bid < s.st.clock ∧ (w.src = C.x → s.tag w.bid = true))
    (hq : ∀ i ∈ is, Quiet C i) : (runX C s is).el = is.foldl typed s.el := by
  suffices ∀ (is : List (In E V)) (s : X E V), Own C s → (s.rs ≠ [] → C.H.resync = true) → (∀ i ∈ is, Quiet C i) → (runX C s is).el = is.foldl typed s.el from
    this is s ⟨hf, hc, fun b hb w hw => (ho b hb w hw).1, fun b hb w hw => (ho b hb w hw).2, fun h => absurd hr h⟩ (fun h => absurd hr h) hq
  intro is
  induction is with
  | nil => intro s _ _ _; rfl
  | cons i is ih =>
    intro s h1 h2 h3
    obtain ⟨g1, g2, g3⟩ := stepX_own C htr h1 h2 (h3 i List.mem_cons_self)
    show (runX C (stepX C s i) is).el = _
    rw [ih _ g1 g3 fun j hj => h3 j (List.mem_cons_of_mem _ hj), g2, List.foldl_cons]

/-! ## The elements -/

/-- A number-like input keeps its text, whatever it is (bind.value.number-same). -/
theorem numberInput_keeps (num : E → V) (str : V → E) (e : E) : (numberInput num str).write ((numberInput num str).read e) e = e := by simp [numberInput]

/-- bind.value.focused-deferred for a text input. -/
theorem text_stays {A : App V} {x : Nat} {val : E → V} {str : V → E} (hs : ∀ e, str (val e) = e) (is : List (In E V)) (s : X E V) (hf : s.foc = true) (hr : s.rs = [])
    (hc : ∀ w ∈ s.st.hist, w.bid < s.st.clock) (ho : ∀ b ∈ s.st.bs, ∀ w ∈ b.ws, w.bid < s.st.clock ∧ (w.src = x → s.tag w.bid = true))
    (hq : ∀ i ∈ is, (∀ acts, i = .task acts → ∀ j v, .prog j v ∈ acts → j ≠ x) ∧ i ≠ .focus false) :
    (runX ⟨A, x, textInput val str, id⟩ s is).el = is.foldl typed s.el := by
  refine typed_stays _ (fun _ _ => rfl) is s hf hr hc ho fun i hi => ?_
  obtain ⟨h1, h2⟩ := hq i hi
  cases i with
  | task acts => exact fun a ha => ⟨fun j v he => h1 acts rfl j v (he ▸ ha), fun e _ _ => hs e⟩
  | focus b => cases b with
    | true => rfl
    | false => exact absurd rfl h2
  | _ => trivial

/-- bind.value.focused-deferred for a number-like input: also a text such as `00` or an empty one, which is not the text that the bound value has. -/
theorem number_stays {A : App V} {x : Nat} {num : E → V} {str : V → E} (is : List (In E V)) (s : X E V) (hf : s.foc = true) (hr : s.rs = [])
    (hc : ∀ w ∈ s.st.hist, w.bid < s.st.clock) (ho : ∀ b ∈ s.st.bs, ∀ w ∈ b.ws, w.bid < s.st.clock ∧ (w.src = x → s.tag w.bid = true))
    (hq : ∀ i ∈ is, (∀ acts, i = .task acts → ∀ j v, .prog j v ∈ acts → j ≠ x) ∧ i ≠ .focus false) :
    (runX ⟨A, x, numberInput num str, id⟩ s is).el = is.foldl typed s.el := by
  refine typed_stays _ (fun _ _ => rfl) is s hf hr hc ho fun i hi => ?_
  obtain ⟨h1, h2⟩ := hq i hi
  cases i with
  | task acts => exact fun a ha => ⟨fun j v he => h1 acts rfl j v (he ▸ ha), fun e _ _ => numberInput_keeps num str e⟩
  | focus b => cases b with
    | true => rfl
    | false => exact absurd rfl h2
  | _ => trivial

/-- bind.select.focused-deferred for a `select`, with any setter. -/
theorem select_stays {A : App V} {x : Nat} {opts : List V} {dflt : V} {tr : V → V} (is : List (In (Option Nat) V)) (s : X (Option Nat) V) (hf : s.foc = true) (hr : s.rs = [])
    (hc : ∀ w ∈ s.st.hist, w.bid < s.st.clock) (ho : ∀ b ∈ s.st.bs, ∀ w ∈ b.ws, w.bid < s.st.clock ∧ (w.src = x → s.tag w.bid = true))
    (hq : ∀ i ∈ is, (∀ acts, i = .task acts → ∀ j v, .prog j v ∈ acts → j ≠ x) ∧ i ≠ .focus false) :
    (runX ⟨A, x, selectOne opts dflt, tr⟩ s is).el = is.foldl typed s.el := by
  refine typed_stays _ (fun h => by cases h) is s hf hr hc ho fun i hi => ?_
  obtain ⟨h1, h2⟩ := hq i hi
  cases i with
  | task acts => exact fun a ha => ⟨fun j v he => h1 acts rfl j v (he ▸ ha), fun _ _ h => by cases h⟩
  | focus b => cases b with
    | true => rfl
    | false => exact absurd rfl h2
  | _ => trivial

/-- The conditions of `typed_stays` on the clock hold on every page, and all of them on a page after its setup. -/
theorem start_quiet (el : E) : (startX C el).rs = [] ∧ (∀ w ∈ (startX C el).st.hist, w.bid < (startX C el).st.clock) ∧
    ∀ b ∈ (startX C el).st.bs, ∀ w ∈ b.ws, w.bid < (startX C el).st.clock ∧ (w.src = C.x → (startX C el).tag w.bid = true) := by
  have key : ∀ (n : Nat) (st : St V), st.hist = [] → (∀ b ∈ st.bs, b.ws = []) → (stab C.A n st).hist = [] ∧ ∀ b ∈ (stab C.A n st).bs, b.ws = [] := by
    intro n
    induction n with
    | zero => intro st h1 h2; exact ⟨h1, h2⟩
    | succ n ih =>
      intro st h1 h2
      unfold stab
      cases ha : advance C.A st with
      | none => exact ⟨h1, h2⟩
      | some st' =>
        obtain ⟨k1, _, k3⟩ := advance_keep ha
        refine ih st' (k1.trans h1) fun b hb => ?_
        cases hw : b.ws with
        | nil => rfl
        | cons w ws =>
          obtain ⟨a, h3, h4⟩ := k3 b hb w (by rw [hw]; exact List.mem_cons_self)
          rw [h2 a h3] at h4; cases h4
  obtain ⟨h1, h2⟩ := key (measure C.A (revalAll C.A St.empty)) (revalAll C.A St.empty) rfl (by intro b hb; rw [revalAll_bs] at hb; cases hb)
  refine ⟨rfl, ?_, ?_⟩
  · intro w hw
    rw [show (startX C el).st.hist = [] from h1] at hw; cases hw
  · intro b hb w hw
    rw [h2 b hb] at hw; cases hw

/-- bind.select.focused-deferred for a `select multiple`, with any setter. -/
theorem select_many_stays {U : Type} [DecidableEq U] {A : App (Option (Nat × List U))} {x : Nat} {opts : List U} {tr : Option (Nat × List U) → Option (Nat × List U)}
    (is : List (In (Nat × List Nat) (Option (Nat × List U)))) (s : X (Nat × List Nat) (Option (Nat × List U))) (hf : s.foc = true) (hr : s.rs = [])
    (hc : ∀ w ∈ s.st.hist, w.bid < s.st.clock) (ho : ∀ b ∈ s.st.bs, ∀ w ∈ b.ws, w.bid < s.st.clock ∧ (w.src = x → s.tag w.bid = true))
    (hq : ∀ i ∈ is, (∀ acts, i = .task acts → ∀ j v, .prog j v ∈ acts → j ≠ x) ∧ i ≠ .focus false) :
    (runX ⟨A, x, selectMany opts, tr⟩ s is).el = is.foldl typed s.el := by
  refine typed_stays _ (fun h => by cases h) is s hf hr hc ho fun i hi => ?_
  obtain ⟨h1, h2⟩ := hq i hi
  cases i with
  | task acts => exact fun a ha => ⟨fun j v he => h1 acts rfl j v (he ▸ ha), fun _ _ h => by cases h⟩
  | focus b => cases b with
    | true => rfl
    | false => exact absurd rfl h2
  | _ => trivial

/-- `typed_stays` from the setup of the binding: once the element of a new page has got the focus, it shows what the user gave it last, without any condition on the state of the page.
  (bind.value.focused-deferred, bind.select.focused-deferred) -/
theorem stays_from_start (htr : C.H.resync = true → ∀ v, C.tr v = v) (el : E) (is : List (In E V)) (hq : ∀ i ∈ is, Quiet C i) :
    (runX C (startX C el) (.focus true :: is)).el = is.foldl typed (startX C el).el := by
  obtain ⟨h1, h2, h3⟩ := start_quiet C el
  exact typed_stays C htr is { startX C el with foc := true } rfl h1 h2 h3 hq

end SvelteAsync.Full.Pkg11Bindings11
