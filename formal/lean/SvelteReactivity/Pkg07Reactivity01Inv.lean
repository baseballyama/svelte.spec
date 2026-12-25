/-
  Annex D.1, package 07-reactivity-01: the invariant of the host (`Inv`) and what every step of it
  preserves (`Fwd`).

  `Inv` says, between two operations of the program: the machine satisfies its invariant; effects are
  scheduled only in a current batch; the microtask that flushes the current batch is in the queue,
  unless a `flushSync` in progress will flush it (req batch.microtask, req batch.flushsync.callback-throws);
  and every promise that `tick()` or `settled()` returned and that is not settled has exactly one
  owner: a microtask of the queue, an animation frame, or the current batch.

  Clause references: sec-ensurebatch, sec-microtask-flush, sec-flush, sec-tick, sec-settled.
-/
import SvelteReactivity.Pkg07Reactivity01Host

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM

variable {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J)

/-! ### Operations of the machine -/

theorem keep_next {g : MG V X R} {a b : MS V X R} (k : Keep g a b) (l : List (MEv R)) (h : b.ev = a.ev ++ l) :
    ∀ e k, MEv.start e k ∉ l := by
  obtain ⟨t, et, _, hs⟩ := k.ev
  rw [et] at h
  rw [← List.append_cancel_left h]; exact hs

/-- Effects are scheduled only in a batch (step 2 of sec-scheduleeffect). -/
def Sch (m : MS V X R) : Prop := m.sched ≠ [] → m.bopen = true

theorem wr_sch (g : MG V X R) (b : Bool) {st : MS V X R} (h : Sch st) (i : Nat) (v : V) : Sch (wr g b st i v) := by
  rcases wr_cases g b st i v with e | ⟨_, e⟩ | ⟨l', stk', b', e, _⟩ <;> rw [e]
  · exact h
  · exact h
  · exact fun _ => rfl

theorem wrList_sch (g : MG V X R) (ws : List (Nat × V)) : ∀ {st : MS V X R}, Sch st → Sch (wrList g ws st) := by
  induction ws with
  | nil => intro st h; exact h
  | cons p ws ih => intro st h; exact ih (st := wr g false st p.1 p.2) (wr_sch g false h p.1 p.2)

theorem drainD_sch (g : MG V X R) {st : MS V X R} (h : Sch st) : Sch (drainD g st) :=
  wrList_sch g _ (st := { st with d := { st.d with lw := [] } }) h

theorem readE_sch (g : MG V X R) (s : Sig) {st : MS V X R} (h : Sch st) : Sch (readE g false s st).1 :=
  drainD_sch g (st := { st with d := (get g.x s st.d).1 }) h

theorem ensureBatch_open (st : MS V X R) : (ensureBatch st).bopen = true := by
  unfold ensureBatch; split
  · rename_i h; exact h
  · rfl

theorem asgE_sch (g : MG V X R) (d : Nat) (w : V) {st : MS V X R} (h : Sch st) : Sch (asgE g d w st) := by
  unfold asgE
  refine drainD_sch g ?_
  dsimp only
  split
  · exact h
  · intro _
    obtain ⟨l, e, _⟩ := markRun_eq (ensureBatch ({ st with d := assignStep g.x (upd g.x d st.d) d w } : MS V X R)) (.der d)
    rw [e]; exact ensureBatch_open _

theorem norm_eq (m : MS V X R) : norm m = m ∨ norm m = ensureBatch m := by
  unfold norm; split
  · exact .inl rfl
  · exact .inr rfl

theorem norm_sch (m : MS V X R) : Sch (norm m) := by
  unfold norm; split
  · rename_i h; exact fun h' => absurd h h'
  · exact fun _ => ensureBatch_open m

theorem ensureBatch_same (m : MS V X R) :
    (ensureBatch m).ev = m.ev ∧ (ensureBatch m).next = m.next ∧ (ensureBatch m).count = m.count ∧
      (ensureBatch m).sched = m.sched ∧ (ensureBatch m).held = m.held ∧ (ensureBatch m).d = m.d ∧
      (ensureBatch m).effs = m.effs := by
  unfold ensureBatch; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem norm_same (m : MS V X R) :
    (norm m).ev = m.ev ∧ (norm m).next = m.next ∧ (norm m).count = m.count := by
  rcases norm_eq m with h | h <;> rw [h]
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨(ensureBatch_same m).1, (ensureBatch_same m).2.1, (ensureBatch_same m).2.2.1⟩

theorem norm_b (m : MS V X R) : SameB m (norm m) := by
  rcases norm_eq m with h | h <;> rw [h]
  · exact .refl m
  · exact ensureBatch_b m

/-- The batch with number `b` is the current batch. -/
def Still (b : Nat) (m : MS V X R) : Prop := m.bopen = true ∧ m.bid = b

theorem still_or_gone {b : Nat} {m : MS V X R} (h : b ≤ m.bid) : Still b m ∨ Gone b m := by
  unfold Still Gone
  by_cases h1 : b < m.bid
  · exact .inr (.inl h1)
  · cases h2 : m.bopen
    · exact .inr (.inr ⟨h, rfl⟩)
    · exact .inl ⟨rfl, by omega⟩

theorem still_not_gone {b : Nat} {m : MS V X R} (h : Still b m) : ¬ Gone b m := by
  rintro (h1 | ⟨_, h1⟩)
  · have := h.2; omega
  · rw [h.1] at h1; cases h1

theorem sameBatch_iff {a b : MS V X R} (ha : a.bopen = true) : sameBatch a b = true ↔ Still a.bid b := by
  unfold sameBatch Still
  simp only [ha, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

theorem sameBatch_closed {a b : MS V X R} (ha : a.bopen = false) : sameBatch a b = false := by
  unfold sameBatch; simp [ha]

/-- What an operation of the program does to the machine (`commit`). -/
structure MOp (a b : MS V X R) : Prop where
  top : TopInv c.g b
  cnt : b.count = 0
  sch : Sch b
  bid : a.bid ≤ b.bid
  gone : ∀ x, Gone x a → Gone x b
  ev : ∃ l, b.ev = a.ev ++ l ∧ (a.bopen = true → Still a.bid b → a.next ≤ b.next ∧ ∀ e k, MEv.start e k ∈ l → a.next ≤ e)

theorem mop_keep {a b : MS V X R} (ht : TopInv c.g a) (h0 : a.count = 0) (k : Keep c.g a b) (hb : SameB a b) (hs : Sch b) :
    MOp c a b :=
  ⟨ht.keep c.g k, by rw [k.count, h0], hs, k.bid, fun _ => hb.gone,
    k.ev.choose, k.ev.choose_spec.1, fun _ _ => ⟨by rw [k.next]; exact Nat.le_refl _, fun e n h => absurd h (k.ev.choose_spec.2.2 e n)⟩⟩

/-- An operation that ends with an exception that is not a flush's (`unwind`) leaves a state between
  operations. -/
theorem unwind_inv {st S : MS V X R} (h : TopInv c.g st) (p : Post c.g st S) : TopInv c.g (unwind S) := by
  obtain ⟨_, _, _, _, _, h6⟩ := h
  refine ⟨⟨p.good.1, p.good.2.1, p.good.2.2.1, p.good.2.2.2⟩, rfl, rfl, rfl, fun _ e _ hl _ hd => ?_, fun a ha => ?_⟩
  · by_cases hm : e ∈ S.sched
    · exact .inl hm
    · refine .inr (.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩)))
      · obtain ⟨r, hr, _⟩ := live_some hl; exact p.good.2.1 e (by rw [show S.effs e = some r from hr]; rfl)
      · have a1 : S.live e = true := hl
        have a2 : S.dirtyB e = true := hd
        simp [a1, a2, hm]
  · obtain ⟨t, et, at', _⟩ := p.ev
    have ha' : MEv.abort a ∈ S.ev := ha
    rw [et] at ha'
    rcases List.mem_append.mp ha' with h | h
    · exact h6 a h
    · exact at' a h

theorem mop_eff (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {a : MS V X R} (ht : TopInv c.g a) (h0 : a.count = 0)
    (t : Task V X) (htk : (∃ k, t = .spawn k) ∨ ∃ e, t = .destroyE e) :
    MOp c a (endOp c a (go c.g c.fuel t a)) := by
  have hpre : GI (preE t []) a := by rcases htk with ⟨k, h⟩ | ⟨k, h⟩ <;> subst h <;> exact ht.2.2.2.2.1
  have hout : outside t = true := by rcases htk with ⟨k, h⟩ | ⟨k, h⟩ <;> subst h <;> rfl
  obtain ⟨p, gi, sh⟩ := go_ok c.g hg c.fuel t a [] ht.1 hpre
  have hsh : (go c.g c.fuel t a).exc = false → (go c.g c.fuel t a).frames = a.frames ∧ (go c.g c.fuel t a).stk.map Fr.e = a.stk.map Fr.e := by
    rcases htk with ⟨k, h⟩ | ⟨k, h⟩ <;> subst h <;> exact sh
  have hq := go_quiet c.g hg c.fuel t a hout ht.1
  have hc := go_closes c.g hg hsv c.fuel t a hout ht.1
  have hG := go_batch c.g c.fuel t a
  have hst := settle_inv c.g ht p gi hsh
  generalize go c.g c.fuel t a = S at p gi hq hc hG hst
  -- the state before `norm`
  have key : ∀ T : MS V X R, TopInv c.g T → T.count = 0 → T.bid = S.bid → T.next = S.next → T.ev = S.ev →
      (∀ x, Gone x S → Gone x T) → (a.bopen = true → S.count ≠ 0 → Gone a.bid T) → MOp c a (norm T) := by
    intro T h1 h2 h3 h4 h5 h6 h7
    have hn := norm_same T
    refine ⟨?_, by rw [hn.2.2, h2], norm_sch T, ?_, fun x hx => (norm_b T).gone (h6 x (hG x hx)), ?_⟩
    · rcases norm_eq T with h | h <;> rw [h]
      · exact h1
      · exact h1.keep c.g (ensureBatch_keep c.g h1.1)
    · have := p.bid
      rcases norm_eq T with h | h <;> rw [h]
      · rw [h3]; exact this
      · obtain ⟨b, hb, hle⟩ := ensureBatch_eq T; rw [hb]; exact Nat.le_trans (by rw [h3]; exact this) hle
    · obtain ⟨l, el, hl⟩ := hq
      refine ⟨l, by rw [hn.1, h5, el], fun ho hstill => ?_⟩
      rw [h0] at hl
      rcases hl with hl | ⟨hl1, hl2⟩
      · exact absurd ((norm_b T).gone (h7 ho (by omega))) (still_not_gone hstill)
      · exact ⟨by rw [hn.2.1, h4]; exact hl1, hl2⟩
  unfold endOp
  by_cases hx : S.exc = true
  · rw [ite_eq_left hx]
    by_cases hd : flushDied c a S = true
    · rw [ite_eq_left hd]
      have h1 : TopInv c.g (drop S) := by have := hst; unfold settle at this; rwa [ite_eq_left hx] at this
      refine key (drop S) h1 rfl rfl rfl rfl ?_ (fun _ _ => .inr ⟨p.bid, rfl⟩)
      rintro x (h | h)
      · exact .inl h
      · exact .inr ⟨h.1, rfl⟩
    · rw [ite_eq_right hd]
      refine key (unwind S) (unwind_inv c ht p) rfl rfl rfl rfl (fun x h => h) (fun ho hcn => ?_)
      have h1 : sameBatch a S = false := by
        cases h : sameBatch a S
        · rfl
        · exact absurd (by unfold flushDied; simp [h, Nat.pos_of_ne_zero hcn]) hd
      rcases still_or_gone p.bid with h | h
      · rw [(sameBatch_iff ho).2 h] at h1; cases h1
      · exact h
  · rw [ite_eq_right hx]
    have h1 : TopInv c.g { S with count := 0 } := by have := hst; unfold settle at this; rwa [ite_eq_right hx] at this
    refine key { S with count := 0 } h1 rfl rfl rfl rfl (fun x h => h) (fun ho hcn => ?_)
    rcases hc (by simpa using hx) with h | h
    · rw [h0] at h; exact absurd h hcn
    · exact h a.bid (Nat.le_refl _)

/-- After FlushBatch there is no current batch and nothing is scheduled, whether it returned normally
  or not (step 4 of sec-flushbatch). -/
theorem settle_flush (hsv : c.g.server = false) (n : Nat) (a : MS V X R) :
    (settle (go c.g n .flush a)).bopen = false ∧ (settle (go c.g n .flush a)).sched = [] := by
  unfold settle
  split
  · exact ⟨rfl, rfl⟩
  · rename_i h
    have := flush_done c.g n a hsv (by simpa using h)
    exact ⟨this.2, this.1⟩

theorem mop_flush (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {a : MS V X R} (ht : TopInv c.g a) :
    MOp c a (settle (go c.g c.fuel .flush a)) := by
  obtain ⟨p, gi, sh⟩ := go_ok c.g hg c.fuel .flush a [] ht.1 ht.2.2.2.2.1
  obtain ⟨h1, h2⟩ := settle_flush c hsv c.fuel a
  have hbid : a.bid ≤ (settle (go c.g c.fuel .flush a)).bid := by unfold settle; split <;> exact p.bid
  obtain ⟨l, el, _⟩ := p.ev
  refine ⟨settle_inv c.g ht p gi sh, by unfold settle; split <;> rfl, fun h => absurd h2 h, hbid, fun x hx => ?_,
    l, by unfold settle; split <;> exact el, fun _ h => absurd h.1 (by rw [h1]; simp)⟩
  exact .inr ⟨by rcases hx with h | h <;> omega, h1⟩

/-! ### The invariant of the host -/

/-- The promise that a microtask of `tick()` resolves. -/
def tickOf : MT V X J → Option Nat
  | .tickGo p => some p
  | _ => none

/-- The owners of the unsettled promises of `tick()` and `settled()`. -/
def owners (w : W V X R J) : List Nat := w.q.filterMap tickOf ++ w.timers ++ w.settled.toList

/-- The events of effects in a log. -/
def evOf : Ev R J → Option (MEv R)
  | .m e => some e
  | _ => none

/-- Promise `p` is pending. -/
def Pend (w : W V X R J) (p : Nat) : Prop := ∃ fs, w.proms[p]? = some (PS.pending fs)

/-- The invariant of the host (see the file header). -/
structure Inv (w : W V X R J) : Prop where
  top : TopInv c.g w.m
  cnt : w.m.count = 0
  sch : Sch w.m
  old : ∀ b, MT.batch b ∈ w.q → b ≤ w.m.bid
  que : w.m.bopen = true → w.sync = false → MT.batch w.m.bid ∈ w.q
  set : ∀ p, w.settled = some p → w.m.bopen = true
  one : ∀ p, (owners w).count p ≤ 1
  own : ∀ p ∈ owners w, Pend w p
  evs : w.log.filterMap evOf = w.m.ev

/-- What becomes of the promise that `settled()` returned for the current batch of `w`
  (req batch.settled): while the batch is current it is its [[Settled]]; after that it is resolved with
  undefined, unless an exception ended the processing of the batch. -/
def Fate (b p : Nat) (w : W V X R J) : Prop :=
  (w.settled = some p ∧ Still b w.m) ∨
  (Gone b w.m ∧ (w.proms[p]? = some (PS.done (.ok c.undef)) ∨ Ev.lost p ∈ w.log))

/-- What every step of the host preserves: batches and promises go forward only, the log grows, and an
  effect that existed runs only if the current batch was flushed (req batch.microtask). -/
structure Fwd (w w' : W V X R J) : Prop where
  bid : w.m.bid ≤ w'.m.bid
  gone : ∀ b, Gone b w.m → Gone b w'.m
  done : ∀ (p : Nat) (r : Except J J), w.proms[p]? = some (PS.done r) → w'.proms[p]? = some (PS.done r)
  len : w.proms.length ≤ w'.proms.length
  fate : ∀ p, w.settled = some p → Fate c w.m.bid p w'
  log : ∃ l, w'.log = w.log ++ l
  ev : ∃ l, w'.m.ev = w.m.ev ++ l ∧
    (w.m.bopen = true → Still w.m.bid w'.m → w.m.next ≤ w'.m.next ∧ ∀ e k, MEv.start e k ∈ l → w.m.next ≤ e)

theorem Fwd.refl {w : W V X R J} (h : Inv c w) : Fwd c w w :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ _ h => h, Nat.le_refl _, fun p hp => .inl ⟨hp, h.set p hp, rfl⟩, ⟨[], by simp⟩,
    ⟨[], by simp, fun _ _ => ⟨Nat.le_refl _, by simp⟩⟩⟩

theorem Fwd.trans {a b d : W V X R J} (_ha : Inv c a) (h1 : Fwd c a b) (h2 : Fwd c b d) : Fwd c a d := by
  refine ⟨Nat.le_trans h1.bid h2.bid, fun x h => h2.gone x (h1.gone x h), fun p r h => h2.done p r (h1.done p r h),
    Nat.le_trans h1.len h2.len, fun p hp => ?_, ?_, ?_⟩
  · rcases h1.fate p hp with ⟨hs, hb⟩ | ⟨hg, h⟩
    · have := h2.fate p hs; rwa [hb.2] at this
    · refine .inr ⟨h2.gone _ hg, ?_⟩
      rcases h with h | h
      · exact .inl (h2.done _ _ h)
      · obtain ⟨l, el⟩ := h2.log; exact .inr (by rw [el]; exact List.mem_append_left _ h)
  · obtain ⟨l1, e1⟩ := h1.log
    obtain ⟨l2, e2⟩ := h2.log
    exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩
  · obtain ⟨l1, e1, s1⟩ := h1.ev
    obtain ⟨l2, e2, s2⟩ := h2.ev
    refine ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun ho hs => ?_⟩
    have hb : Still a.m.bid b.m := by
      rcases still_or_gone h1.bid with h | h
      · exact h
      · exact absurd (h2.gone _ h) (still_not_gone hs)
    obtain ⟨n1, q1⟩ := s1 ho hb
    obtain ⟨n2, q2⟩ := s2 hb.1 (by rw [hb.2]; exact hs)
    refine ⟨Nat.le_trans n1 n2, fun e k h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact q1 e k h
    · exact Nat.le_trans n1 (q2 e k h)

/-- A step of a program: `Fwd`, and microtasks are only appended to the queue
  (req batch.microtask-order). -/
structure Step (w w' : W V X R J) : Prop where
  fwd : Fwd c w w'
  q : ∃ l, w'.q = w.q ++ l

theorem Step.trans {a b d : W V X R J} (ha : Inv c a) (h1 : Step c a b) (h2 : Step c b d) : Step c a d := by
  obtain ⟨l1, e1⟩ := h1.q
  obtain ⟨l2, e2⟩ := h2.q
  exact ⟨h1.fwd.trans c ha h2.fwd, l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

theorem Step.refl {w : W V X R J} (h : Inv c w) : Step c w w := ⟨.refl c h, [], by simp⟩

/-- A step that only touches the queue, the promises and the log. -/
theorem fwd_aux {w w' : W V X R J} (h : Inv c w) (hm : w'.m = w.m) (hs : w'.settled = w.settled)
    (hd : ∀ (p : Nat) (r : Except J J), w.proms[p]? = some (PS.done r) → w'.proms[p]? = some (PS.done r)) (hl : w.proms.length ≤ w'.proms.length)
    (hlog : ∃ l, w'.log = w.log ++ l) : Fwd c w w' :=
  ⟨by rw [hm]; exact Nat.le_refl _, fun b hb => by rw [hm]; exact hb, hd, hl,
    fun p hp => .inl ⟨by rw [hs, hp], by rw [hm]; exact ⟨h.set p hp, rfl⟩⟩, hlog,
    [], by simp [hm], fun _ _ => ⟨by rw [hm]; exact Nat.le_refl _, by simp⟩⟩

theorem mem_owners {w : W V X R J} {p : Nat} :
    p ∈ owners w ↔ MT.tickGo p ∈ w.q ∨ p ∈ w.timers ∨ w.settled = some p := by
  have ht : ∀ x : MT V X J, tickOf x = some p ↔ x = .tickGo p := by
    intro x; cases x <;> simp [tickOf]
  simp only [owners, List.mem_append, List.mem_filterMap, ht, Option.mem_toList, or_assoc]
  constructor
  · rintro (⟨x, hx, rfl⟩ | h)
    · exact .inl hx
    · exact .inr (by simpa using h)
  · rintro (h | h)
    · exact .inl ⟨_, h, rfl⟩
    · exact .inr (by simpa using h)

/-- The microtasks queued by the settlement of a promise are jobs of the program. -/
def Jobs (l : List (MT V X J)) : Prop := ∀ x ∈ l, ∃ h, x = .job h

theorem Jobs.tick {l : List (MT V X J)} (h : Jobs l) : l.filterMap tickOf = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx; obtain ⟨j, rfl⟩ := h x hx; rfl

theorem Jobs.batch {l : List (MT V X J)} (h : Jobs l) (b : Nat) : MT.batch b ∉ l := by
  intro hx; obtain ⟨j, hj⟩ := h _ hx; cases hj

/-- Settling a pending promise. -/
theorem settleP_pend {w : W V X R J} {p : Nat} (h : Pend w p) (r : Except J J) :
    ∃ l, Jobs l ∧ settleP p r w = { w with proms := w.proms.set p (.done r), q := w.q ++ l } ∧
      (settleP p r w).proms[p]? = some (PS.done r) := by
  obtain ⟨fs, hf⟩ := h
  have hlt : p < w.proms.length := by
    rcases Nat.lt_or_ge p w.proms.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hf; cases hf
  have e : settleP p r w = { w with proms := w.proms.set p (.done r), q := w.q ++ fs.map (fun f => .job (f r)) } := by
    unfold settleP; rw [hf]
  refine ⟨fs.map (fun f => .job (f r)), fun x hx => ?_, e, ?_⟩
  · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact ⟨_, rfl⟩
  · rw [e]; simp [hlt]

theorem set_done {l : List (PS V X J)} {p : Nat} (hp : ∃ fs, l[p]? = some (PS.pending fs)) (r : Except J J) (x : Nat) (r' : Except J J)
    (h : l[x]? = some (PS.done r')) : (l.set p (.done r))[x]? = some (PS.done r') := by
  rw [List.getElem?_set]
  split
  · rename_i he; subst he; obtain ⟨fs, hf⟩ := hp; rw [hf] at h; cases h
  · exact h

/-- What `closeSettled` does. -/
theorem closeSettled_ok {w : W V X R J} (h : Inv c w) (ok : Bool) :
    ∃ l, Jobs l ∧ (closeSettled c ok w).m = w.m ∧ (closeSettled c ok w).sync = w.sync ∧
      (closeSettled c ok w).timers = w.timers ∧ (closeSettled c ok w).settled = none ∧
      (closeSettled c ok w).q = w.q ++ l ∧ (∃ t, (closeSettled c ok w).log = w.log ++ t ∧ t.filterMap evOf = []) ∧
      (closeSettled c ok w).proms.length = w.proms.length ∧
      (∀ (p : Nat) (r : Except J J), w.proms[p]? = some (PS.done r) → (closeSettled c ok w).proms[p]? = some (PS.done r)) ∧
      (∀ p, w.settled ≠ some p → Pend w p → Pend (closeSettled c ok w) p) ∧
      (∀ p, w.settled = some p → (ok = true ∧ (closeSettled c ok w).proms[p]? = some (PS.done (.ok c.undef))) ∨
        (ok = false ∧ Ev.lost p ∈ (closeSettled c ok w).log)) := by
  unfold closeSettled
  cases hs : w.settled with
  | none => exact ⟨[], by simp [Jobs], rfl, rfl, rfl, hs, by simp, ⟨[], by simp, rfl⟩, rfl, fun _ _ h => h, fun _ _ h => h, by simp⟩
  | some p =>
    have hp : Pend w p := h.own p (mem_owners.mpr (.inr (.inr hs)))
    cases ok with
    | false =>
      exact ⟨[], by simp [Jobs], rfl, rfl, rfl, rfl, by simp, ⟨[.lost p], rfl, rfl⟩, rfl, fun _ _ h => h, fun _ _ h => h,
        fun q hq => .inr ⟨rfl, by cases hq; simp⟩⟩
    | true =>
      have hp' : Pend ({ w with settled := none } : W V X R J) p := hp
      obtain ⟨l, hj, e, hd⟩ := settleP_pend hp' (.ok c.undef)
      simp only [↓reduceIte]
      refine ⟨l, hj, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], ⟨[], by rw [e]; simp, rfl⟩, by rw [e]; simp, ?_, ?_, ?_⟩
      · intro q r hq; rw [e]; exact set_done hp _ q r hq
      · intro q hq hpq
        rw [e]
        obtain ⟨fs, hf⟩ := hpq
        have : p ≠ q := fun he => hq (by rw [he])
        exact ⟨fs, by show (w.proms.set p _)[q]? = _; rw [List.getElem?_set_ne this]; exact hf⟩
      · intro q hq; cases hq; exact .inl ⟨trivial, hd⟩

/-- **Every operation of the program keeps the invariant** (`commit`). -/
theorem commit_ok {w : W V X R J} (h : Inv c w) {m' : MS V X R} (hm : MOp c w.m m') (ok : Bool) :
    Inv c (commit c ok m' w) ∧ Step c w (commit c ok m' w) ∧ (commit c ok m' w).sync = w.sync ∧
      (∀ p, w.settled = some p → Gone w.m.bid m' → ok = true → (commit c ok m' w).proms[p]? = some (PS.done (.ok c.undef))) := by
  obtain ⟨le, hle, hq⟩ := hm.ev
  have hdrop : (m'.ev.drop w.m.ev.length).map (Ev.m (J := J)) = le.map Ev.m := by rw [hle]; simp
  have hevm : ∀ l : List (MEv R), (l.map (Ev.m (J := J))).filterMap evOf = l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [evOf, ih]
  cases hsame : sameBatch w.m m' with
  | true =>
    -- the current batch is the same
    have ho : w.m.bopen = true := by unfold sameBatch at hsame; simp only [Bool.and_eq_true] at hsame; exact hsame.1.1
    have hst := (sameBatch_iff ho).1 hsame
    have e : commit c ok m' w = { w with m := m', log := w.log ++ le.map Ev.m } := by
      unfold commit; simp [hsame, hdrop]
    rw [e]
    have hf : Fwd c w { w with m := m', log := w.log ++ le.map Ev.m } :=
      ⟨hm.bid, hm.gone, fun _ _ h => h, Nat.le_refl _, fun p hp => .inl ⟨hp, hst⟩, ⟨_, rfl⟩, le, hle, hq⟩
    refine ⟨⟨hm.top, hm.cnt, hm.sch, fun b hb => Nat.le_trans (h.old b hb) hm.bid, fun _ hs => ?_, fun p _ => hst.1, h.one, h.own, ?_⟩,
      ⟨hf, [], by simp⟩, rfl, fun p _ hg => absurd hg (still_not_gone hst)⟩
    · show MT.batch m'.bid ∈ w.q; rw [hst.2]; exact h.que ho hs
    · show (w.log ++ le.map Ev.m).filterMap evOf = m'.ev; rw [List.filterMap_append, h.evs, hevm, hle]
  | false =>
    -- the current batch of `w`, if any, was flushed
    let w1 := if w.m.bopen && !sameBatch w.m m' then closeSettled c ok w else w
    have hw1 : ∃ l, Jobs l ∧ w1.sync = w.sync ∧ w1.timers = w.timers ∧ w1.settled = none ∧
        w1.q = w.q ++ l ∧ (∃ t : List (Ev R J), w1.log = w.log ++ t ∧ t.filterMap evOf = []) ∧ w1.proms.length = w.proms.length ∧
        (∀ (p : Nat) (r : Except J J), w.proms[p]? = some (PS.done r) → w1.proms[p]? = some (PS.done r)) ∧
        (∀ p, w.settled ≠ some p → Pend w p → Pend w1 p) ∧
        (∀ p, w.settled = some p → (ok = true ∧ w1.proms[p]? = some (PS.done (.ok c.undef))) ∨ (ok = false ∧ Ev.lost p ∈ w1.log)) := by
      cases ho : w.m.bopen with
      | true =>
        have e1 : w1 = closeSettled c ok w := by show (if _ then _ else _) = _; simp [ho, hsame]
        rw [e1]
        obtain ⟨l, h1, _, h3⟩ := closeSettled_ok c h ok
        exact ⟨l, h1, h3⟩
      | false =>
        have e1 : w1 = w := by show (if _ then _ else _) = _; simp [ho]
        rw [e1]
        have hn : w.settled = none := by
          cases hs : w.settled with
          | none => rfl
          | some p => rw [h.set p hs] at ho; cases ho
        exact ⟨[], by simp [Jobs], rfl, rfl, hn, by simp, ⟨[], by simp, rfl⟩, rfl, fun _ _ h => h, fun _ _ h => h, by rw [hn]; simp⟩
    obtain ⟨l, hj, h2, h3, h4, h5, ⟨t, h6, h6'⟩, h7, h8, h9, h10⟩ := hw1
    let lb : List (MT V X J) := if m'.bopen && !w1.sync then [.batch m'.bid] else []
    have e : commit c ok m' w = { w1 with m := m', log := w1.log ++ le.map Ev.m, q := w1.q ++ lb } := by
      show ({ w1 with m := m', log := w1.log ++ (m'.ev.drop w.m.ev.length).map .m, q := if m'.bopen && !sameBatch w.m m' && !w1.sync then w1.q ++ [.batch m'.bid] else w1.q } : W V X R J) = _
      rw [hdrop, hsame]
      congr 1
      show _ = w1.q ++ (if _ then _ else _)
      simp only [Bool.not_false, Bool.and_true]
      split <;> simp
    have hlb : lb.filterMap tickOf = [] := by show (if _ then _ else _ : List _).filterMap tickOf = []; split <;> rfl
    have hown : owners (commit c ok m' w) = w.q.filterMap tickOf ++ w.timers := by
      rw [e]
      show (w1.q ++ lb).filterMap tickOf ++ w1.timers ++ w1.settled.toList = _
      rw [h5, h3, h4]; simp [List.filterMap_append, hj.tick, hlb]
    have hsplit : owners w = (w.q.filterMap tickOf ++ w.timers) ++ w.settled.toList := rfl
    have hgone : w.m.bopen = true → Gone w.m.bid m' := fun ho => by
      rcases still_or_gone hm.bid with h' | h'
      · rw [(sameBatch_iff ho).2 h'] at hsame; cases hsame
      · exact h'
    have hP : (commit c ok m' w).proms = w1.proms := by rw [e]
    have hL : (commit c ok m' w).log = w.log ++ (t ++ le.map Ev.m) := by rw [e]; show w1.log ++ _ = _; rw [h6, List.append_assoc]
    have hQ : (commit c ok m' w).q = w.q ++ (l ++ lb) := by rw [e]; show w1.q ++ lb = _; rw [h5, List.append_assoc]
    have hM : (commit c ok m' w).m = m' := by rw [e]
    have hS : (commit c ok m' w).sync = w.sync := by rw [e]; exact h2
    have hset : (commit c ok m' w).settled = none := by rw [e]; exact h4
    refine ⟨⟨by rw [hM]; exact hm.top, by rw [hM]; exact hm.cnt, by rw [hM]; exact hm.sch, fun b hb => ?_, fun ho hs => ?_,
      fun p hp => (by rw [hset] at hp; cases hp), fun p => ?_, fun p hp => ?_, ?_⟩, ⟨⟨by rw [hM]; exact hm.bid, by rw [hM]; exact hm.gone,
      fun p r hp => by rw [hP]; exact h8 p r hp, by rw [hP, h7]; exact Nat.le_refl _, fun p hp => .inr ⟨by rw [hM]; exact hgone (h.set p hp), ?_⟩,
      ⟨_, hL⟩, le, by rw [hM]; exact hle, fun ho hs => absurd (hgone ho) (still_not_gone (by rw [hM] at hs; exact hs))⟩, _, hQ⟩, hS, ?_⟩
    · rw [hQ] at hb; rw [hM]
      rcases List.mem_append.mp hb with hb | hb
      · exact Nat.le_trans (h.old b hb) hm.bid
      · rcases List.mem_append.mp hb with hb | hb
        · exact absurd hb (hj.batch b)
        · have : MT.batch b ∈ (if m'.bopen && !w1.sync then [.batch m'.bid] else [] : List (MT V X J)) := hb
          split at this
          · simp at this; exact Nat.le_of_eq this
          · cases this
    · rw [hM] at ho ⊢; rw [hS] at hs
      rw [hQ]
      refine List.mem_append_right _ (List.mem_append_right _ ?_)
      show _ ∈ (if m'.bopen && !w1.sync then [.batch m'.bid] else [] : List (MT V X J))
      rw [h2, ho, hs]; simp
    · rw [hown]
      have := h.one p; rw [hsplit, List.count_append] at this; omega
    · rw [hown] at hp
      have hp1 : w.settled ≠ some p := by
        intro hs
        have := h.one p
        rw [hsplit, List.count_append, hs] at this
        have h1 : 0 < List.count p (w.q.filterMap tickOf ++ w.timers) := List.count_pos_iff.mpr hp
        have h2 : List.count p (some p).toList = 1 := by simp
        rw [h2] at this; omega
      have := h9 p hp1 (h.own p (by rw [hsplit]; exact List.mem_append_left _ hp))
      unfold Pend at this ⊢; rw [hP]; exact this
    · rw [hL, hM, List.filterMap_append, h.evs, List.filterMap_append, h6', hevm, hle]; rfl
    · rw [hP]
      rcases h10 p hp with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact .inl h'
      · refine .inr ?_; rw [hL, ← List.append_assoc, ← h6]; exact List.mem_append_left _ h'
    · intro p hp _ hok
      rw [hP]
      rcases h10 p hp with ⟨_, h'⟩ | ⟨h', _⟩
      · exact h'
      · rw [hok] at h'; cases h'

/-! ### The steps of a program -/

/-- What every operation keeps: the invariant, `Step`, and IsFlushingSync. -/
def Ok (w w' : W V X R J) : Prop := Inv c w' ∧ Step c w w' ∧ w'.sync = w.sync

theorem Ok.trans {a b d : W V X R J} (ha : Inv c a) (h1 : Ok c a b) (h2 : Ok c b d) : Ok c a d :=
  ⟨h2.1, h1.2.1.trans c ha h2.2.1, h2.2.2.trans h1.2.2⟩

theorem commit_ok' {w : W V X R J} (h : Inv c w) {m' : MS V X R} (hm : MOp c w.m m') (ok : Bool) :
    Ok c w (commit c ok m' w) :=
  ⟨(commit_ok c h hm ok).1, (commit_ok c h hm ok).2.1, (commit_ok c h hm ok).2.2.1⟩

/-- The invariant depends on IsFlushingSync only through the microtask of the current batch. -/
theorem inv_sync {w : W V X R J} (h : Inv c w) (b : Bool) (hb : w.m.bopen = true → b = false → MT.batch w.m.bid ∈ w.q) :
    Inv c { w with sync := b } :=
  ⟨h.top, h.cnt, h.sch, h.old, hb, h.set, h.one, h.own, h.evs⟩

theorem step_sync {w w' : W V X R J} (h : Step c w w') (a b : Bool) :
    Step c { w with sync := a } { w' with sync := b } :=
  ⟨⟨h.fwd.bid, h.fwd.gone, h.fwd.done, h.fwd.len, h.fwd.fate, h.fwd.log, h.fwd.ev⟩, h.q⟩

/-- **A flush leaves no batch** (step 4 of sec-flush), whether it returns normally or not. -/
theorem flushNow_ok (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) :
    Ok c w (flushNow c w).1 ∧ (flushNow c w).1.m.bopen = false ∧ (flushNow c w).1.m.sched = [] := by
  unfold flushNow
  cases ho : w.m.bopen with
  | false =>
    refine ⟨⟨h, .refl c h, rfl⟩, ho, ?_⟩
    have := h.sch
    unfold Sch at this
    cases hs : w.m.sched with
    | nil => exact hs
    | cons a l => rw [this (by rw [hs]; simp)] at ho; cases ho
  | true =>
    simp only [↓reduceIte]
    have hm := mop_flush c hg hsv h.top
    refine ⟨commit_ok' c h hm _, ?_⟩
    have e : ∀ ok (m' : MS V X R), (commit c ok m' w).m = m' := fun _ _ => rfl
    rw [e]; exact settle_flush c hsv c.fuel w.m

/-- After a flush of the host, every batch that existed is gone. -/
theorem flushNow_gone (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) {b : Nat}
    (hb : b ≤ w.m.bid) : Gone b (flushNow c w).1.m :=
  let ⟨h1, h2, _⟩ := flushNow_ok c hg hsv h
  .inr ⟨Nat.le_trans hb h1.2.1.fwd.bid, h2⟩

theorem pend_lt {w : W V X R J} {p : Nat} (h : Pend w p) : p < w.proms.length := by
  obtain ⟨fs, hf⟩ := h
  rcases Nat.lt_or_ge p w.proms.length with h | h
  · exact h
  · rw [List.getElem?_eq_none h] at hf; cases hf

/-- Appending a job, or a settled promise, or an observation. -/
theorem side_ok {w w' : W V X R J} (h : Inv c w) (l : List (MT V X J)) (hj : Jobs l) (hm : w'.m = w.m) (hs : w'.settled = w.settled)
    (hy : w'.sync = w.sync) (ht : w'.timers = w.timers) (hq : w'.q = w.q ++ l)
    (hd : ∀ (p : Nat) (r : Except J J), w.proms[p]? = some (PS.done r) → w'.proms[p]? = some (PS.done r)) (hl : w.proms.length ≤ w'.proms.length)
    (hp : ∀ p, Pend w p → Pend w' p) (hlog : ∃ t, w'.log = w.log ++ t ∧ t.filterMap evOf = []) : Ok c w w' := by
  have ho : owners w' = owners w := by unfold owners; rw [hq, ht, hs, List.filterMap_append, hj.tick]; simp
  obtain ⟨t, e1, e2⟩ := hlog
  refine ⟨⟨by rw [hm]; exact h.top, by rw [hm]; exact h.cnt, by rw [hm]; exact h.sch, fun b hb => ?_, fun ho hy' => ?_,
    fun p hp => (by rw [hm]; exact h.set p (by rw [← hs]; exact hp)), by rw [ho]; exact h.one,
    by rw [ho]; exact fun p hp' => hp p (h.own p hp'), by rw [e1, List.filterMap_append, e2, hm, List.append_nil]; exact h.evs⟩,
    ⟨fwd_aux c h hm hs hd hl ⟨t, e1⟩, l, hq⟩, hy⟩
  · rw [hq] at hb; rw [hm]
    rcases List.mem_append.mp hb with hb | hb
    · exact h.old b hb
    · exact absurd hb (hj.batch b)
  · rw [hm] at ho ⊢; rw [hq]; exact List.mem_append_left _ (h.que ho (by rw [← hy]; exact hy'))

/-- `tick()` keeps the invariant; its promise is pending and is owned by the new microtask, or, in async
  mode, by the frame. -/
theorem tickW_ok {w : W V X R J} (h : Inv c w) : Ok c w (tickW c w) := by
  have hf : Fwd c w (tickW c w) := by
    unfold tickW newP
    split <;>
    · refine fwd_aux c h rfl rfl (fun p r hp => ?_) (by simp) ⟨[], by simp⟩
      have : p < w.proms.length := by
        rcases Nat.lt_or_ge p w.proms.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hp; cases hp
      show (w.proms ++ _)[p]? = _
      rw [List.getElem?_append_left this]; exact hp
  have hpend : ∀ p, Pend w p → Pend (tickW c w) p := by
    intro p hp
    obtain ⟨fs, e⟩ := hp
    have hlt := pend_lt ⟨fs, e⟩
    refine ⟨fs, ?_⟩
    unfold tickW newP
    split <;>
    · show (w.proms ++ _)[p]? = _
      rw [List.getElem?_append_left hlt]; exact e
  have hnew : Pend (tickW c w) w.proms.length := by
    refine ⟨[], ?_⟩
    unfold tickW newP
    split <;> (show (w.proms ++ _)[_]? = _; simp)
  have hcnt : List.count w.proms.length (owners w) = 0 := by
    rw [List.count_eq_zero]
    intro hp; exact Nat.lt_irrefl _ (pend_lt (h.own _ hp))
  have hown : ∀ p, List.count p (owners (tickW c w)) = List.count p (owners w) + List.count p [w.proms.length] := by
    intro p
    unfold tickW newP owners
    split <;> (simp only [List.filterMap_append, List.count_append, List.filterMap_cons, tickOf, List.filterMap_nil]; omega)
  have hm : (tickW c w).m = w.m := by unfold tickW newP; split <;> rfl
  have hs : (tickW c w).settled = w.settled := by unfold tickW newP; split <;> rfl
  have hy : (tickW c w).sync = w.sync := by unfold tickW newP; split <;> rfl
  have hl : (tickW c w).log = w.log := by unfold tickW newP; split <;> rfl
  have hq : (tickW c w).q = w.q ∨ (tickW c w).q = w.q ++ [.tickGo w.proms.length] := by
    unfold tickW newP; split
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨⟨by rw [hm]; exact h.top, by rw [hm]; exact h.cnt, by rw [hm]; exact h.sch, fun b hb => ?_, fun ho hy' => ?_,
    fun p hp => (by rw [hm]; exact h.set p (by rw [← hs]; exact hp)), fun p => ?_, fun p hp => ?_, by rw [hl, hm]; exact h.evs⟩,
    ⟨hf, ?_⟩, hy⟩
  · rw [hm]
    rcases hq with hq | hq <;> rw [hq] at hb
    · exact h.old b hb
    · exact h.old b (by simpa using hb)
  · rw [hm] at ho ⊢; rw [hy] at hy'
    have := h.que ho hy'
    rcases hq with hq | hq <;> rw [hq]
    · exact this
    · exact List.mem_append_left _ this
  · rw [hown]
    have := h.one p
    by_cases hp : p = w.proms.length
    · subst hp; rw [hcnt]; simp
    · have : List.count p [w.proms.length] = 0 := by rw [List.count_eq_zero]; simp [hp]
      omega
  · have h1 : 0 < List.count p (owners (tickW c w)) := List.count_pos_iff.mpr hp
    rw [hown] at h1
    by_cases hp' : p = w.proms.length
    · subst hp'; exact hnew
    · have : List.count p [w.proms.length] = 0 := by rw [List.count_eq_zero]; simp [hp']
      exact hpend p (h.own p (List.count_pos_iff.mp (by omega)))
  · rcases hq with hq | hq
    · exact ⟨[], by rw [hq]; simp⟩
    · exact ⟨_, hq⟩

/-- `settled()` keeps the invariant; there is a current batch, and the promise is its [[Settled]]. -/
theorem settledW_ok {w : W V X R J} (h : Inv c w) :
    Ok c w (settledW c w).1 ∧ (settledW c w).1.settled = some (settledW c w).2 ∧ (settledW c w).1.m = ensureBatch w.m := by
  have hm : MOp c w.m (ensureBatch w.m) :=
    mop_keep c h.top h.cnt (ensureBatch_keep c.g h.top.1) (ensureBatch_b _) (fun _ => ensureBatch_open _)
  have h1 := commit_ok' c h hm true
  have hm1 : (commit c true (ensureBatch w.m) w).m = ensureBatch w.m := rfl
  unfold settledW
  generalize commit c true (ensureBatch w.m) w = w1 at h1 hm1
  dsimp only
  cases hs : w1.settled with
  | some p => exact ⟨h1, hs, hm1⟩
  | none =>
    dsimp only
    refine ⟨h1.trans c h ?_, rfl, hm1⟩
    obtain ⟨hi, _, _⟩ := h1
    have hcnt : List.count w1.proms.length (owners w1) = 0 := by
      rw [List.count_eq_zero]; intro hp; exact Nat.lt_irrefl _ (pend_lt (hi.own _ hp))
    have hown : ∀ p, List.count p (owners ({ newP w1 with settled := some w1.proms.length } : W V X R J)) = List.count p (owners w1) + List.count p [w1.proms.length] := by
      intro p
      unfold owners newP
      rw [hs]; simp [List.count_append, Nat.add_assoc]
    have happ : ∀ {p : Nat} {x : PS V X J}, w1.proms[p]? = some x → (w1.proms ++ [PS.pending []])[p]? = some x := by
      intro p x hp
      rcases Nat.lt_or_ge p w1.proms.length with h | h
      · rw [List.getElem?_append_left h]; exact hp
      · rw [List.getElem?_eq_none h] at hp; cases hp
    refine ⟨⟨hi.top, hi.cnt, hi.sch, hi.old, hi.que, fun p _ => by show w1.m.bopen = true; rw [hm1]; exact ensureBatch_open _, fun p => ?_, fun p hp => ?_, hi.evs⟩,
      ⟨⟨Nat.le_refl _, fun _ h => h, fun p r hp => happ hp, by simp [newP], fun p hp => (by rw [hs] at hp; cases hp), ⟨[], by simp [newP]⟩,
        [], by simp [newP], fun _ _ => ⟨Nat.le_refl _, by simp⟩⟩, [], by simp [newP]⟩, rfl⟩
    · rw [hown]
      have := hi.one p
      by_cases hp : p = w1.proms.length
      · subst hp; rw [hcnt]; simp
      · have : List.count p [w1.proms.length] = 0 := by rw [List.count_eq_zero]; simp [hp]
        omega
    · have h1 : 0 < List.count p (owners ({ newP w1 with settled := some w1.proms.length } : W V X R J)) := List.count_pos_iff.mpr hp
      rw [hown] at h1
      by_cases hp' : p = w1.proms.length
      · subst hp'; exact ⟨[], by simp [newP]⟩
      · have : List.count p [w1.proms.length] = 0 := by rw [List.count_eq_zero]; simp [hp']
        obtain ⟨fs, hf⟩ := hi.own p (List.count_pos_iff.mp (by omega))
        exact ⟨fs, happ hf⟩

theorem thenW_ok {w : W V X R J} (h : Inv c w) (p : Nat) (f : Except J J → HP V X J) : Ok c w (thenW p f w) := by
  unfold thenW
  split
  · exact side_ok c h [.job _] (by simp [Jobs]) rfl rfl rfl rfl rfl (fun _ _ h => h) (Nat.le_refl _) (fun _ h => h) ⟨[], by simp, rfl⟩
  · rename_i fs hf
    refine side_ok c h [] (by simp [Jobs]) rfl rfl rfl rfl (by simp) (fun q r hq => ?_) (by simp) (fun q hq => ?_) ⟨[], by simp, rfl⟩
    · show (w.proms.set p _)[q]? = _
      rw [List.getElem?_set]
      split
      · rename_i he; subst he; rw [hf] at hq; cases hq
      · exact hq
    · obtain ⟨gs, hg⟩ := hq
      by_cases he : p = q
      · subst he; exact ⟨fs ++ [f], by show (w.proms.set p _)[p]? = _; simp [pend_lt ⟨fs, hf⟩]⟩
      · exact ⟨gs, by show (w.proms.set p _)[q]? = _; rw [List.getElem?_set_ne he]; exact hg⟩
  · exact ⟨h, .refl c h, rfl⟩

/-- Step 3.c.ii of Flush gives the batch that the callback left behind its microtask
  (req batch.flushsync.callback-throws). -/
theorem requeue_ok {w : W V X R J} (h : Inv c { w with sync := true }) : Inv c (requeue w) ∧ Step c w (requeue w) ∧
    (requeue w).sync = w.sync ∧ (requeue w).m = w.m := by
  have base : ∀ hq, Inv c { w with sync := w.sync } := fun hq => inv_sync c (w := { w with sync := true }) h w.sync hq
  unfold requeue
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have ho : owners ({ w with q := w.q ++ [.batch w.m.bid] } : W V X R J) = owners w := by
      unfold owners; simp [List.filterMap_append, tickOf]
    refine ⟨⟨h.top, h.cnt, h.sch, fun b hb => ?_, fun _ _ => List.mem_append_right _ (by simp), h.set,
      by rw [ho]; exact h.one, by rw [ho]; exact h.own, h.evs⟩, ⟨?_, _, rfl⟩, rfl, rfl⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact h.old b hb
      · simp at hb; exact Nat.le_of_eq hb
    · exact ⟨Nat.le_refl _, fun _ h => h, fun _ _ h => h, Nat.le_refl _, fun p hp => .inl ⟨hp, h.set p hp, rfl⟩, ⟨[], by simp⟩,
        [], by simp, fun _ _ => ⟨Nat.le_refl _, by simp⟩⟩
  · rename_i hc
    have hq : w.m.bopen = true → w.sync = false → MT.batch w.m.bid ∈ w.q := fun h1 h2 => by simp [h1, h2] at hc
    exact ⟨base hq, .refl c (base hq), rfl, rfl⟩

/-- Flush(fn) keeps the invariant if the call of `fn` does. -/
theorem flushCall_ok (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {call : W V X R J → W V X R J × Except J J}
    (hcall : ∀ w, Inv c w → Ok c w (call w).1) {w : W V X R J} (h : Inv c w) : Ok c w (flushCall c call w).1 := by
  have h0 : Inv c { w with sync := true } := inv_sync c h true (fun _ h => by cases h)
  have s0 : Step c w { w with sync := true } := step_sync c (.refl c h) w.sync true
  obtain ⟨⟨i1, s1, y1⟩, b1, _⟩ := flushNow_ok c hg hsv h0
  have cl : ∀ {w' : W V X R J}, Inv c w' → w'.m.bopen = false → Inv c { w' with sync := w.sync } :=
    fun hi hb => inv_sync c hi _ (fun ho => by rw [hb] at ho; cases ho)
  unfold flushCall
  dsimp only
  split
  · exact ⟨cl i1 b1, s0.trans c h (step_sync c s1 true w.sync), rfl⟩
  · obtain ⟨i2, s2, y2⟩ := hcall _ i1
    have hs : Step c w (call (flushNow c { w with sync := true }).1).1 := (s0.trans c h s1).trans c h s2
    split
    · have hs' := step_sync c hs w.sync w.sync
      have := requeue_ok c (w := { (call (flushNow c { w with sync := true }).1).1 with sync := w.sync }) (by
        have e : (call (flushNow c { w with sync := true }).1).1.sync = true := by rw [y2, y1]
        have := inv_sync c i2 true (fun _ h => by cases h)
        exact this)
      exact ⟨this.1, hs'.trans c h this.2.1, this.2.2.1⟩
    · obtain ⟨⟨i3, s3, _⟩, b3, _⟩ := flushNow_ok c hg hsv i2
      exact ⟨cl i3 b3, step_sync c (hs.trans c h s3) w.sync w.sync, rfl⟩

theorem flushArg_ok (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (a : Option J) {w : W V X R J} (h : Inv c w) :
    Ok c w (flushArg c a w).1 := by
  unfold flushArg
  split
  · exact flushCall_ok c hg hsv (call := fun w1 => (w1, .error c.typeErr)) (fun w hw => ⟨hw, .refl c hw, rfl⟩) h
  · have h0 : Inv c { w with sync := true } := inv_sync c h true (fun _ h => by cases h)
    obtain ⟨⟨i1, s1, _⟩, b1, _⟩ := flushNow_ok c hg hsv h0
    exact ⟨inv_sync c i1 _ (fun ho => by rw [b1] at ho; cases ho), (step_sync c (.refl c h) w.sync true).trans c h (step_sync c s1 true w.sync), rfl⟩

/-- **A program keeps the invariant of the host** (sec-microtask-flush): after every operation of
  every program, also inside the callback of a `flushSync`, `Inv` holds, and what the program did is a
  `Step`: it only appended to the microtask queue. -/
theorem exec_ok (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (h : HP V X J) : ∀ (w : W V X R J), Inv c w →
    Ok c w (exec c h w).1 := by
  have mk : ∀ {w : W V X R J} (_ : Inv c w) (w1 : W V X R J) (h' : HP V X J), Ok c w w1 → (∀ w, Inv c w → Ok c w (exec c h' w).1) →
      Ok c w (exec c h' w1).1 := fun hw w1 h' h1 ih => h1.trans c hw (ih w1 h1.1)
  induction h with
  | ret v => intro w hw; exact ⟨hw, .refl c hw, rfl⟩
  | throw x => intro w hw; exact ⟨hw, .refl c hw, rfl⟩
  | log v next ih =>
    intro w hw
    rw [exec]; exact mk hw _ next (side_ok c hw [] (by simp [Jobs]) rfl rfl rfl rfl (by simp) (fun _ _ h => h) (Nat.le_refl _) (fun _ h => h) ⟨[.out v], rfl, rfl⟩) ih
  | set i v next ih =>
    intro w hw
    rw [exec]; exact mk hw _ next (commit_ok' c hw (mop_keep c hw.top hw.cnt (wr_keep c.g hw.top.1 false i v) (wr_b c.g false _ i v) (wr_sch c.g false hw.sch i v)) _) ih
  | assign d v next ih =>
    intro w hw
    rw [exec]; exact mk hw _ next (commit_ok' c hw (mop_keep c hw.top hw.cnt (asgE_keep c.g hg hw.top.1 d v) (asgE_b c.g d v _) (asgE_sch c.g d v hw.sch)) _) ih
  | get s k ih =>
    intro w hw
    rw [exec]; exact mk hw _ _ (commit_ok' c hw (mop_keep c hw.top hw.cnt (readE_keep c.g hg hw.top.1 false s) (readE_b c.g false s _) (readE_sch c.g s hw.sch)) _) (ih _)
  | mount t k ih => intro w hw; rw [exec]; exact mk hw _ _ (commit_ok' c hw (mop_eff c hg hsv hw.top hw.cnt (.spawn t) (.inl ⟨t, rfl⟩)) _) (ih _)
  | destroy e next ih => intro w hw; rw [exec]; exact mk hw _ next (commit_ok' c hw (mop_eff c hg hsv hw.top hw.cnt (.destroyE e) (.inr ⟨e, rfl⟩)) _) ih
  | flushSync a k ih => intro w hw; rw [exec]; exact mk hw _ _ (flushArg_ok c hg hsv a hw) (ih _)
  | flushSyncFn fn k ihf ih => intro w hw; rw [exec]; exact mk hw _ _ (flushCall_ok c hg hsv ihf hw) (ih _)
  | micro job next _ ih =>
    intro w hw
    rw [exec]; exact mk hw _ next (side_ok c hw [.job job] (by simp [Jobs]) rfl rfl rfl rfl rfl (fun _ _ h => h) (Nat.le_refl _) (fun _ h => h) ⟨[], by simp, rfl⟩) ih
  | resolved v k ih =>
    intro w hw
    have happ : ∀ {p : Nat} {x : PS V X J}, w.proms[p]? = some x → (w.proms ++ [PS.done (.ok v)])[p]? = some x := by
      intro p x hp
      rcases Nat.lt_or_ge p w.proms.length with h | h
      · rw [List.getElem?_append_left h]; exact hp
      · rw [List.getElem?_eq_none h] at hp; cases hp
    rw [exec]; exact mk hw _ _ (side_ok c hw [] (by simp [Jobs]) rfl rfl rfl rfl (by simp) (fun p r hp => happ hp) (by simp)
      (fun p ⟨fs, hp⟩ => ⟨fs, happ hp⟩) ⟨[], by simp, rfl⟩) (ih _)
  | tick k ih => intro w hw; rw [exec]; exact mk hw _ _ (tickW_ok c hw) (ih _)
  | settled k ih => intro w hw; rw [exec]; exact mk hw _ _ (settledW_ok c hw).1 (ih _)
  | then_ p f next _ ih => intro w hw; rw [exec]; exact mk hw _ next (thenW_ok c hw p f) ih

/-! ### Tasks and microtasks -/

theorem report_ok {w : W V X R J} (h : Inv c w) {r : W V X R J × Except J J} (hr : Ok c w r.1) : Ok c w (report r) := by
  unfold report
  split
  · exact hr.trans c h (side_ok c hr.1 [] (by simp [Jobs]) rfl rfl rfl rfl (by simp) (fun _ _ h => h) (Nat.le_refl _) (fun _ h => h) ⟨[.uncaught _], rfl, rfl⟩)
  · exact hr

theorem task_ok (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (h : HP V X J) {w : W V X R J} (hw : Inv c w) : Ok c w (task c h w) :=
  report_ok c hw (exec_ok c hg hsv h w hw)

/-- Settling a promise that its owner has given up. -/
theorem settle_own {w : W V X R J} {p : Nat} (r : Except J J) (h : ∀ q ≠ p, q ∈ owners w → Pend w q) (hp : Pend w p)
    (ho : p ∉ owners w) (hi : Inv c w) :
    ∃ l, Jobs l ∧ (settleP p r w).q = w.q ++ l ∧ (settleP p r w).proms[p]? = some (PS.done r) ∧ Inv c (settleP p r w) ∧ Fwd c w (settleP p r w) ∧
      (settleP p r w).sync = w.sync ∧ (settleP p r w).m = w.m ∧ (settleP p r w).timers = w.timers := by
  obtain ⟨l, hj, e, hd⟩ := settleP_pend hp r
  have hx := side_ok c (w := w) (w' := settleP p r w) hi l hj
  have hown : owners (settleP p r w) = owners w := by rw [e]; unfold owners; simp [List.filterMap_append, hj.tick]
  refine ⟨l, hj, by rw [e], hd, ⟨by rw [e]; exact hi.top, by rw [e]; exact hi.cnt, by rw [e]; exact hi.sch, fun b hb => ?_, fun h1 h2 => ?_,
    by rw [e]; exact hi.set, by rw [hown]; exact hi.one, fun q hq => ?_, by rw [e]; exact hi.evs⟩,
    fwd_aux c hi (by rw [e]) (by rw [e]) (fun q r' hq => by rw [e]; exact set_done hp _ q r' hq) (by rw [e]; simp) ⟨[], by rw [e]; simp⟩,
    by rw [e], by rw [e], by rw [e]⟩
  · rw [e] at hb ⊢
    rcases List.mem_append.mp hb with hb | hb
    · exact hi.old b hb
    · exact absurd hb (hj.batch b)
  · rw [e] at h1 h2 ⊢; exact List.mem_append_left _ (hi.que h1 h2)
  · rw [hown] at hq
    have hne : p ≠ q := fun he => ho (by rw [he]; exact hq)
    obtain ⟨fs, hf⟩ := h q (Ne.symm hne) hq
    exact ⟨fs, by rw [e]; show (w.proms.set p _)[q]? = _; rw [List.getElem?_set_ne hne]; exact hf⟩

/-- A state from whose queue the first microtask was taken. -/
theorem tail_owners {w : W V X R J} {t : MT V X J} {q : List (MT V X J)} (hq : w.q = t :: q) (p : Nat) :
    List.count p (owners w) = List.count p (tickOf t).toList + List.count p (owners { w with q := q }) := by
  unfold owners
  rw [hq]
  cases h : tickOf t with
  | none => simp [h]
  | some x => simp only [List.filterMap_cons, h, List.count_append, List.cons_append, List.count_cons, Option.toList_some, List.count_nil]; omega

/-- The first microtask of the queue is one that flushes the current batch, or its flush is still in the
  queue after it is taken. -/
theorem tail_inv {w : W V X R J} (h : Inv c w) {t : MT V X J} {q : List (MT V X J)} (hq : w.q = t :: q)
    (ht : w.m.bopen = true → w.sync = false → t ≠ .batch w.m.bid) : Inv c { w with q := q } := by
  refine ⟨h.top, h.cnt, h.sch, fun b hb => h.old b (by rw [hq]; exact List.mem_cons_of_mem _ hb), fun h1 h2 => ?_, h.set,
    fun p => ?_, fun p hp => ?_, h.evs⟩
  · have := h.que h1 h2; rw [hq] at this
    rcases List.mem_cons.mp this with h' | h'
    · exact absurd h'.symm (ht h1 h2)
    · exact h'
  · have := h.one p; rw [tail_owners hq] at this; omega
  · refine h.own p (List.count_pos_iff.mp ?_)
    rw [tail_owners hq]
    have : 0 < List.count p (owners { w with q := q }) := List.count_pos_iff.mpr hp
    omega

/-- What a microtask that is the first of the queue does (sec-microtask-flush): the queue becomes its
  rest, with what the microtask queued at the end, the invariant holds and the step is `Fwd`; after the
  microtask that flushes a batch, the batch is gone; after that of `tick()`, no batch is left, nothing is
  scheduled, and the promise is settled with the outcome of the flush. -/
theorem microtask_ok (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) {t : MT V X J}
    {q : List (MT V X J)} (hq : w.q = t :: q) :
    Inv c (microtask c w) ∧ Fwd c w (microtask c w) ∧ (microtask c w).sync = w.sync ∧ (∃ l, (microtask c w).q = q ++ l) ∧
      (∀ b, t = .batch b → Gone b (microtask c w).m) ∧
      (∀ p, t = .tickGo p → (microtask c w).m.bopen = false ∧ (microtask c w).m.sched = [] ∧
        (∀ b, b ≤ w.m.bid → Gone b (microtask c w).m) ∧
        (microtask c w).m = (flushNow c { w with q := q }).1.m ∧
        (microtask c w).proms[p]? = some (PS.done (flushNow c { w with q := q }).2)) := by
  let w0 : W V X R J := { w with q := q }
  have e0 : microtask c w = runMT c t w0 := by unfold microtask; rw [hq]
  have f0 : Fwd c w w0 := ⟨Nat.le_refl _, fun _ h => h, fun _ _ h => h, Nat.le_refl _, fun p hp => .inl ⟨hp, h.set p hp, rfl⟩, ⟨[], by simp [w0]⟩,
    [], by simp [w0], fun _ _ => ⟨Nat.le_refl _, by simp⟩⟩
  rw [e0]
  cases t with
  | job j =>
    have i0 : Inv c w0 := tail_inv c h hq (fun _ _ => by simp)
    obtain ⟨i1, s1, y1⟩ := task_ok c hg hsv j i0
    exact ⟨i1, f0.trans c h s1.fwd, y1, s1.q, fun b hb => (by cases hb), fun p hp => by cases hp⟩
  | batch b =>
    by_cases hc : (w0.m.bopen && decide (w0.m.bid = b)) = true
    · rw [show runMT c (.batch b) w0 = report (flushNow c w0) from ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      -- the flush does not need the microtask that was taken
      have i0 : Inv c { w0 with sync := true } := by
        have := inv_sync c h true (fun _ h => by cases h)
        exact tail_inv c this hq (fun _ h => by cases h)
      have cm : ∀ (b : Bool), flushNow c { w0 with sync := b } = ({ (flushNow c w0).1 with sync := b }, (flushNow c w0).2) := by
        intro b
        have hcl := (settle_flush c hsv c.fuel w.m).1
        unfold flushNow
        simp only [hc.1, ↓reduceIte]
        refine Prod.ext ?_ rfl
        show commit c _ _ _ = _
        unfold commit
        simp only [show (settle (go c.g c.fuel Task.flush w0.m)).bopen = false from hcl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold closeSettled settleP
        cases hs : w0.settled with
        | none => simp only; split <;> simp [hs]
        | some p =>
          simp only
          split
          · split
            · cases hp : w0.proms[p]? with
              | none => simp
              | some x => cases x <;> simp
            · simp
          · simp [hs]
      obtain ⟨⟨i1, s1, _⟩, b1, _⟩ := flushNow_ok c hg hsv i0
      rw [cm true] at i1 s1 b1
      have i2 : Inv c (flushNow c w0).1 := inv_sync c i1 (flushNow c w0).1.sync (fun ho => by rw [show (flushNow c w0).1.m.bopen = false from b1] at ho; cases ho)
      have s2 : Step c w0 (flushNow c w0).1 := step_sync c s1 w0.sync (flushNow c w0).1.sync
      have y2 : (flushNow c w0).1.sync = w0.sync := by
        have := congrArg (fun r => r.1.sync) (cm w0.sync)
        exact this
      have r : Ok c (flushNow c w0).1 (report (flushNow c w0)) := report_ok c i2 ⟨i2, .refl c i2, rfl⟩
      have hF := f0.trans c h (s2.fwd)
      refine ⟨r.1, hF.trans c h r.2.1.fwd, r.2.2.trans y2, ?_, fun b' hb' => ?_, fun p hp => by cases hp⟩
      · obtain ⟨l1, e1⟩ := s2.q
        obtain ⟨l2, e2⟩ := r.2.1.q
        exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩
      · cases hb'
        exact r.2.1.fwd.gone _ (.inr ⟨Nat.le_trans (Nat.le_of_eq hc.2.symm) s2.fwd.bid, b1⟩)
    · rw [show runMT c (.batch b) w0 = w0 from ite_eq_right hc]
      have i0 : Inv c w0 := tail_inv c h hq (fun h1 _ he => by
        cases he; exact hc (by simp [w0, h1]))
      refine ⟨i0, f0, rfl, ⟨[], by simp [w0]⟩, fun b' hb' => ?_, fun p hp => by cases hp⟩
      cases hb'
      have hle : b ≤ w.m.bid := h.old b (by rw [hq]; simp)
      rcases still_or_gone hle with h' | h'
      · exact absurd (by simp [w0, h'.1, h'.2]) hc
      · exact h'
  | tickGo p =>
    have i0 : Inv c w0 := tail_inv c h hq (fun _ _ => by simp)
    obtain ⟨⟨i1, s1, y1⟩, b1, sc1⟩ := flushNow_ok c hg hsv i0
    have hcnt := h.one p
    rw [tail_owners hq] at hcnt
    have hp0 : p ∉ owners w0 := by
      intro hm
      have : 0 < List.count p (owners { w with q := q }) := List.count_pos_iff.mpr hm
      simp [tickOf] at hcnt; omega
    have hpd : Pend w0 p := h.own p (mem_owners.mpr (.inl (by rw [hq]; simp)))
    -- the flush settles only the promise of the batch
    have hkeep : p ∉ owners (flushNow c w0).1 ∧ Pend (flushNow c w0).1 p := by
      unfold flushNow
      cases ho : w0.m.bopen with
      | false => exact ⟨hp0, hpd⟩
      | true =>
        simp only [↓reduceIte]
        have hcl := (settle_flush c hsv c.fuel w.m).1
        have hns : w0.settled ≠ some p := fun he => hp0 (mem_owners.mpr (.inr (.inr he)))
        obtain ⟨l, hj, _, _, h3, h4, h5, _, _, _, h9, _⟩ := closeSettled_ok c i0 (firstRound c w0.m)
        have e : ∀ m' : MS V X R, m'.bopen = false → (commit c (firstRound c w0.m) m' w0).q = (closeSettled c (firstRound c w0.m) w0).q ∧
            (commit c (firstRound c w0.m) m' w0).timers = (closeSettled c (firstRound c w0.m) w0).timers ∧
            (commit c (firstRound c w0.m) m' w0).settled = (closeSettled c (firstRound c w0.m) w0).settled ∧
            (commit c (firstRound c w0.m) m' w0).proms = (closeSettled c (firstRound c w0.m) w0).proms := by
          intro m' hm'
          unfold commit sameBatch
          simp [ho, hm']
        obtain ⟨e1, e2, e3, e4⟩ := e _ hcl
        refine ⟨fun hm => hp0 ?_, ?_⟩
        · rw [mem_owners] at hm ⊢
          rcases hm with hm | hm | hm
          · rw [e1, h5] at hm
            rcases List.mem_append.mp hm with hm | hm
            · exact .inl hm
            · obtain ⟨x, hx⟩ := hj _ hm; cases hx
          · rw [e2, h3] at hm; exact .inr (.inl hm)
          · rw [e3, h4] at hm; cases hm
        · unfold Pend; rw [e4]; exact h9 p hns hpd
    obtain ⟨l, _, q2, d2, i2, f2, y2, m2, _⟩ := settle_own c (flushNow c w0).2 (fun q _ hq => i1.own q hq) hkeep.2 hkeep.1 i1
    show Inv c (settleP p (flushNow c w0).2 (flushNow c w0).1) ∧ _
    have hF := (f0.trans c h s1.fwd)
    refine ⟨i2, hF.trans c h f2, y2.trans y1, ?_, fun b hb => (by cases hb), fun p' hp' => ?_⟩
    · obtain ⟨l1, e1⟩ := s1.q
      exact ⟨l1 ++ l, by show (settleP p _ _).q = _; rw [q2, e1, List.append_assoc]⟩
    · cases hp'
      have e : (runMT c (.tickGo p) w0) = settleP p (flushNow c w0).2 (flushNow c w0).1 := rfl
      rw [e, m2]
      exact ⟨b1, sc1, fun b hb => .inr ⟨Nat.le_trans hb s1.fwd.bid, b1⟩, rfl, d2⟩

theorem microtask_inv (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) :
    Inv c (microtask c w) ∧ Fwd c w (microtask c w) ∧ (microtask c w).sync = w.sync := by
  cases hq : w.q with
  | nil => have : microtask c w = w := by unfold microtask; rw [hq]
           rw [this]; exact ⟨h, .refl c h, rfl⟩
  | cons t q => have := microtask_ok c hg hsv h hq; exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem microtasks_inv (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (n : Nat) : ∀ {w : W V X R J}, Inv c w →
    Inv c (microtasks c n w) ∧ Fwd c w (microtasks c n w) ∧ (microtasks c n w).sync = w.sync := by
  induction n with
  | zero => intro w h; exact ⟨h, .refl c h, rfl⟩
  | succ n ih =>
    intro w h
    obtain ⟨i1, f1, y1⟩ := microtask_inv c hg hsv h
    obtain ⟨i2, f2, y2⟩ := ih i1
    exact ⟨i2, f1.trans c h f2, y2.trans y1⟩

theorem count_eraseIdx (x : Nat) : ∀ (l : List Nat) (i : Nat) (p : Nat), l[i]? = some p →
    List.count x l = List.count x [p] + List.count x (l.eraseIdx i)
  | [], _, _, h => by simp at h
  | a :: l, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.eraseIdx_cons_zero, List.count_cons, List.count_nil]; omega
  | a :: l, i + 1, p, h => by
    have := count_eraseIdx x l i p (by simpa using h)
    simp only [List.eraseIdx_cons_succ, List.count_cons, this, List.count_nil]; omega

/-- The frame or timeout of `tick()` in async mode. -/
theorem frame_ok {w : W V X R J} (h : Inv c w) (i : Nat) : Inv c (frame c i w) ∧ Fwd c w (frame c i w) ∧ (frame c i w).sync = w.sync ∧
    (frame c i w).m = w.m ∧ ∀ p, w.q = [] → w.timers[i]? = some p → (frame c i w).proms[p]? = some (PS.done (.ok c.undef)) := by
  unfold frame
  split
  · rename_i p hq hp
    let w0 : W V X R J := { w with timers := w.timers.eraseIdx i }
    have hc : ∀ x, List.count x w.timers = List.count x [p] + List.count x w0.timers := fun x => count_eraseIdx x _ _ _ hp
    have ho : ∀ x, List.count x (owners w) = List.count x [p] + List.count x (owners w0) := by
      intro x; unfold owners; simp only [List.count_append, hc x]
      show _ = _ + (List.count x (List.filterMap tickOf w.q) + _ + List.count x w.settled.toList); omega
    have i0 : Inv c w0 := by
      refine ⟨h.top, h.cnt, h.sch, h.old, h.que, h.set, fun x => ?_, fun x hx => ?_, h.evs⟩
      · have := h.one x; rw [ho] at this; omega
      · refine h.own x (List.count_pos_iff.mp ?_)
        rw [ho]; have : 0 < List.count x (owners w0) := List.count_pos_iff.mpr hx
        omega
    have hp0 : p ∉ owners w0 := by
      intro hm
      have h1 : 0 < List.count p (owners w0) := List.count_pos_iff.mpr hm
      have h2 := h.one p; rw [ho] at h2; simp at h2; omega
    have hpd : Pend w0 p := h.own p (mem_owners.mpr (.inr (.inl (List.mem_of_getElem? hp))))
    obtain ⟨_, _, _, d2, i2, f2, y2, m2, _⟩ := settle_own c (.ok c.undef) (fun q _ hq => i0.own q hq) hpd hp0 i0
    have f0 : Fwd c w w0 := fwd_aux c h rfl rfl (fun _ _ h => h) (Nat.le_refl _) ⟨[], by simp [w0]⟩
    exact ⟨i2, f0.trans c h f2, y2, m2, fun p' _ hp' => by rw [hp] at hp'; cases hp'; exact d2⟩
  · rename_i hn
    exact ⟨h, .refl c h, rfl, rfl, fun p hq hp => absurd hp (hn p hq)⟩

/-- **The invariant of the host** holds in every reachable state (sec-microtask-flush), and between tasks
  IsFlushingSync is false. -/
theorem reach_inv (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Reach c w) : Inv c w ∧ w.sync = false := by
  induction h with
  | init vals =>
    exact ⟨⟨mreach_inv c.g hg (.init vals), rfl, fun h => absurd rfl h, (fun b hb => by cases hb), (fun h => by cases h),
      (fun p hp => by cases hp), (fun p => by simp [owners, W.init]), (fun p hp => by simp [owners, W.init] at hp), rfl⟩, rfl⟩
  | task h' _ ih => have := task_ok c hg hsv h' ih.1; exact ⟨this.1, this.2.2.trans ih.2⟩
  | microtask _ ih => have := microtask_inv c hg hsv ih.1; exact ⟨this.1, this.2.2.trans ih.2⟩
  | frame i _ ih => have := frame_ok c ih.1 i; exact ⟨this.1, this.2.2.1.trans ih.2⟩

end SvelteReactivity.Pkg07Reactivity01
