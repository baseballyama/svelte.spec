/-
  Annex D.1, package 05-derived-effects-07: when nothing is left to do. `Fresh st p`: the dependency `p` is what it was
  when it was read, and so are, for a derived, the dependencies of its last evaluation. `L` is the relation between
  the states before and after an operation: a change puts a flush into the queue of microtasks, and without a change
  what was up to date stays up to date.
-/
import SvelteReactivity.Pkg05DerivedEffects07Machine

namespace SvelteReactivity.Pkg05DerivedEffects07

/-- `p` is up to date, at a depth of `n` deriveds. A derived that is being updated is not. -/
def FreshN (st : St) : Nat → Dp → Prop
  | 0, _ => False
  | n + 1, p => st.ver p.sig = p.ver ∧ ∀ d, p.sig = .der d →
      d < st.nd ∧ d ∉ st.evals ∧ (st.ders d).val.isSome = true ∧ ∀ q ∈ (st.ders d).deps, FreshN st n q

def Fresh (st : St) (p : Dp) : Prop := ∃ n, FreshN st n p

/-- The current state of a derived, as a dependency. -/
def St.dp (st : St) (d : Nat) : Dp := ⟨.der d, st.ver (.der d)⟩

theorem FreshN.succ {st : St} : ∀ {m : Nat} {p : Dp}, FreshN st m p → FreshN st (m + 1) p
  | 0, _, h => h.elim
  | _ + 1, _, h => ⟨h.1, fun d hd => ⟨(h.2 d hd).1, (h.2 d hd).2.1, (h.2 d hd).2.2.1,
      fun q hq => ((h.2 d hd).2.2.2 q hq).succ⟩⟩

theorem FreshN.le {st : St} {n m : Nat} {p : Dp} (h : FreshN st n p) (hm : n ≤ m) : FreshN st m p := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem fresh_all {st : St} : ∀ {ps : List Dp}, (∀ p ∈ ps, Fresh st p) → ∃ n, ∀ p ∈ ps, FreshN st n p
  | [], _ => ⟨0, nofun⟩
  | p :: ps, h => by
    obtain ⟨n, hn⟩ := h p (.head _)
    obtain ⟨m, hm⟩ := fresh_all (fun q hq => h q (.tail _ hq))
    refine ⟨max n m, fun q hq => ?_⟩
    cases hq with
    | head => exact hn.le (Nat.le_max_left _ _)
    | tail _ hq => exact (hm q hq).le (Nat.le_max_right _ _)

/-- A dependency that is not a derived is up to date if its version is the current one. -/
theorem fresh_ver {st : St} {s : Sig} (h : ∀ d, s ≠ .der d) : Fresh st ⟨s, st.ver s⟩ :=
  ⟨1, rfl, fun d hd => absurd hd (h d)⟩

theorem fresh_der {st : St} {d : Nat} (h1 : d < st.nd) (h2 : d ∉ st.evals) (h3 : (st.ders d).val.isSome = true)
    (h4 : ∀ q ∈ (st.ders d).deps, Fresh st q) : Fresh st (st.dp d) := by
  obtain ⟨n, hn⟩ := fresh_all h4
  refine ⟨n + 1, rfl, fun d' hd' => ?_⟩
  cases hd'
  exact ⟨h1, h2, h3, hn⟩

theorem Fresh.ver {st : St} {p : Dp} (h : Fresh st p) : st.ver p.sig = p.ver := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact hn.elim
  | succ n => exact hn.1

/-- What is up to date depends only on the versions and on the deriveds that are not being updated. -/
theorem freshN_mono {st st' : St} (h1 : ∀ s, (∀ d ∈ st.evals, s ≠ .der d) → st'.ver s = st.ver s)
    (h2 : ∀ d, d < st.nd → d ∉ st.evals → st'.ders d = st.ders d) (h3 : ∀ d, d ∈ st'.evals → d ∈ st.evals)
    (h4 : st.nd ≤ st'.nd) : ∀ {n : Nat} {p : Dp}, FreshN st n p → FreshN st' n p
  | 0, _, h => h.elim
  | n + 1, p, h => by
    refine ⟨?_, fun d hd => ?_⟩
    · rw [h1 p.sig, h.1]
      intro d hd hp
      exact (h.2 d hp).2.1 hd
    · obtain ⟨a, b, c, e⟩ := h.2 d hd
      rw [h2 d a b]
      exact ⟨Nat.lt_of_lt_of_le a h4, fun hh => b (h3 d hh), c, fun q hq => freshN_mono h1 h2 h3 h4 (e q hq)⟩

theorem fresh_mono {st st' : St} (h1 : ∀ s, (∀ d ∈ st.evals, s ≠ .der d) → st'.ver s = st.ver s)
    (h2 : ∀ d, d < st.nd → d ∉ st.evals → st'.ders d = st.ders d) (h3 : ∀ d, d ∈ st'.evals → d ∈ st.evals)
    (h4 : st.nd ≤ st'.nd) {p : Dp} (h : Fresh st p) : Fresh st' p := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, freshN_mono h1 h2 h3 h4 hn⟩

/-- While derived `d`, which is not up to date, is being updated, what is up to date does not depend on it. -/
theorem freshN_push {st : St} {d : Nat} : ∀ {n : Nat} {p : Dp}, ¬ FreshN st n (st.dp d) → FreshN st n p →
    FreshN (push d st) n p
  | 0, _, _, h => h.elim
  | n + 1, p, hd, h => by
    refine ⟨h.1, fun k hk => ?_⟩
    obtain ⟨a, b, c, e⟩ := h.2 k hk
    refine ⟨a, fun hm => ?_, c, fun q hq => freshN_push (fun hh => hd hh.succ) (e q hq)⟩
    cases hm with
    | head =>
      apply hd
      have : st.dp d = p := by
        have h1 := h.1
        cases p with | mk s v => cases hk; simp only at h1; rw [← h1]; rfl
      rw [this]; exact h
    | tail _ hm => exact b hm

theorem fresh_push {st : St} {d : Nat} {p : Dp} (hd : ¬ Fresh st (st.dp d)) (h : Fresh st p) : Fresh (push d st) p := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, freshN_push (fun hh => hd ⟨n, hh⟩) hn⟩

/-- The dependencies of a derived that is up to date do not depend on it. -/
theorem fresh_deps {st : St} {d : Nat} (h : Fresh st (st.dp d)) :
    d < st.nd ∧ d ∉ st.evals ∧ (st.ders d).val.isSome = true ∧ ∀ q ∈ (st.ders d).deps, Fresh (push d st) q := by
  obtain ⟨n, hn⟩ := h
  induction n with
  | zero => exact hn.elim
  | succ n ih =>
    by_cases hh : FreshN st n (st.dp d)
    · exact ih hh
    · obtain ⟨a, b, c, e⟩ := hn.2 d rfl
      exact ⟨a, b, c, fun q hq => ⟨n, freshN_push hh (e q hq)⟩⟩

/-- An effect that has nothing to do: it is destroyed, or it is running, or it has started its first run and its
  dependencies are up to date. -/
def EffOk (st : St) (e : Nat) : Prop :=
  (st.effs e).dead = true ∨ (st.effs e).running = true ∨ ((st.effs e).pending = false ∧ ∀ p ∈ (st.effs e).deps, Fresh st p)

/-- No effect has anything to do. -/
def Settled (st : St) : Prop := ∀ e, e < st.ne → EffOk st e

/-- The parts of an effect record that decide whether it has something to do. -/
def ER.work (r : ER) : Bool × Bool × Bool × List Dp := (r.dead, r.running, r.pending, r.deps)

theorem EffOk.of_work {st st' : St} {e : Nat} (h : (st'.effs e).work = (st.effs e).work)
    (hf : ∀ p, Fresh st p → Fresh st' p) (ho : EffOk st e) : EffOk st' e := by
  simp only [ER.work, Prod.mk.injEq] at h
  obtain ⟨h1, h0, h2, h3⟩ := h
  rcases ho with ho | ho | ⟨ho, hd⟩
  · exact .inl (h1.trans ho)
  · exact .inr (.inl (h0.trans ho))
  · exact .inr <| .inr ⟨h2.trans ho, fun p hp => hf p (hd p (h3 ▸ hp))⟩

/-- `armed` is right: there is a flush in the queue. -/
def Armed (st : St) : Prop := st.armed = true → Job.flush ∈ st.jobs

/-- From before an operation to after it. -/
structure L (st st' : St) : Prop where
  bad : st.bad = true → st'.bad = true
  evals : st'.evals = st.evals
  nd : st.nd ≤ st'.nd
  ne : st.ne ≤ st'.ne
  kind : ∀ e, e < st.ne → (st'.effs e).kind = (st.effs e).kind
  run : ∀ e, (st.effs e).running = false → (st'.effs e).running = false
  jobs : ∃ l, st'.jobs = st.jobs ++ l
  wc : st.wc ≤ st'.wc
  arm : Armed st → Armed st'
  jw : Armed st → st'.wc ≠ st.wc → Job.flush ∈ st'.jobs
  prot : ∀ d ∈ st.evals, d < st.nd → st'.ders d = st.ders d ∧ st'.ver (.der d) = st.ver (.der d)
  fresh : st'.bad = false → st'.wc = st.wc → ∀ p, Fresh st p → Fresh st' p
  eff : st'.bad = false → st'.wc = st.wc → ∀ e, e < st'.ne →
    EffOk st' e ∨ (e < st.ne ∧ (st'.effs e).work = (st.effs e).work)

theorem not_bad {a b : Bool} (h : a = true → b = true) (hb : b = false) : a = false := by
  cases a with
  | false => rfl
  | true => rw [h rfl] at hb; cases hb

theorem L.trans {a b c : St} (h : L a b) (h' : L b c) : L a c := by
  have hw : c.wc = a.wc → b.wc = a.wc ∧ c.wc = b.wc := by
    intro hh; have := h.wc; have := h'.wc; omega
  refine ⟨fun hb => h'.bad (h.bad hb), h'.evals.trans h.evals, Nat.le_trans h.nd h'.nd, Nat.le_trans h.ne h'.ne,
    fun e he => (h'.kind e (Nat.lt_of_lt_of_le he h.ne)).trans (h.kind e he),
    fun e he => h'.run e (h.run e he), ?_, Nat.le_trans h.wc h'.wc,
    fun ha => h'.arm (h.arm ha), fun ha hn => ?_, fun d hd hl => ?_, fun hb hh p hp => ?_, fun hb hh e he => ?_⟩
  · obtain ⟨l, e1⟩ := h.jobs
    obtain ⟨m, e2⟩ := h'.jobs
    exact ⟨l ++ m, by rw [e2, e1, List.append_assoc]⟩
  · by_cases hh : b.wc = a.wc
    · exact h'.jw (h.arm ha) (by rw [hh]; exact hn)
    · obtain ⟨m, e2⟩ := h'.jobs
      rw [e2]; exact List.mem_append_left _ (h.jw ha hh)
  · have h1 := h.prot d hd hl
    have h2 := h'.prot d (by rw [h.evals]; exact hd) (Nat.lt_of_lt_of_le hl h.nd)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · have := hw hh
    exact h'.fresh hb this.2 p (h.fresh (not_bad h'.bad hb) this.1 p hp)
  · have := hw hh
    rcases h'.eff hb this.2 e he with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · rcases h.eff (not_bad h'.bad hb) this.1 e h1 with h3 | ⟨h3, h4⟩
      · exact .inl (h3.of_work h2 (h'.fresh hb this.2))
      · exact .inr ⟨h3, h2.trans h4⟩

/-- Without a change, an effect that has nothing to do still has nothing to do, and a new one has nothing to do. -/
theorem L.ok {st st' : St} (h : L st st') (hb : st'.bad = false) (hw : st'.wc = st.wc) {e : Nat} (he : e < st'.ne)
    (ho : e < st.ne → EffOk st e) : EffOk st' e := by
  rcases h.eff hb hw e he with h1 | ⟨h1, h2⟩
  · exact h1
  · exact (ho h1).of_work h2 (h.fresh hb hw)

/-- A change of the state that is no reason for a flush. -/
theorem L.same {st st' : St} (h1 : st'.bad = st.bad ∨ st'.bad = true) (h2 : st'.evals = st.evals) (h3 : st.nd ≤ st'.nd)
    (h4 : st'.ne = st.ne) (h5 : ∀ e, (st'.effs e).kind = (st.effs e).kind ∧
      (st'.effs e).running = (st.effs e).running ∧ ((st'.effs e).dead = true ∨ (st'.effs e).work = (st.effs e).work)) (h6 : ∃ l, st'.jobs = st.jobs ++ l)
    (h7 : st'.wc = st.wc) (h8 : st'.armed = st.armed) (h9 : st'.ver = st.ver)
    (h10 : ∀ d, d < st.nd → st'.ders d = st.ders d) : L st st' := by
  refine ⟨fun h => by rcases h1 with h1 | h1 <;> simp [h1, h], h2, h3, Nat.le_of_eq h4.symm, fun e _ => (h5 e).1,
    fun e he => (h5 e).2.1.trans he, h6,
    Nat.le_of_eq h7.symm, fun ha hh => ?_, fun _ hn => absurd h7 hn, fun d _ hl => ⟨h10 d hl, by rw [h9]⟩,
    fun _ _ p hp => fresh_mono (fun s _ => by rw [h9]) (fun d hl _ => h10 d hl) (fun d hd => by rw [h2] at hd; exact hd)
      h3 hp, fun _ _ e he => ?_⟩
  · obtain ⟨l, hl⟩ := h6
    rw [hl]; exact List.mem_append_left _ (ha (h8 ▸ hh))
  · rcases (h5 e).2.2 with h | h
    · exact .inl (.inl h)
    · exact .inr ⟨h4 ▸ he, h⟩

theorem L.refl (st : St) : L st st :=
  .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
    (fun _ _ => rfl)

/-- A change that puts a flush into the queue, unless there is one. -/
theorem L.change {st s1 st' : St} (h0 : st' = bump s1) (h1 : s1.bad = st.bad) (h2 : s1.evals = st.evals)
    (h3 : s1.nd = st.nd) (h4 : st.ne ≤ s1.ne) (h5 : ∀ e, e < st.ne → (s1.effs e).kind = (st.effs e).kind)
    (h11 : ∀ e, (st.effs e).running = false → (s1.effs e).running = false)
    (h6 : s1.jobs = st.jobs) (h7 : s1.wc = st.wc) (h8 : s1.armed = st.armed)
    (h9 : ∀ d, s1.ver (.der d) = st.ver (.der d)) (h10 : s1.ders = st.ders) : L st st' := by
  subst h0
  have hj : (bump s1).jobs = if st.armed then st.jobs else st.jobs ++ [.flush] := by simp [bump, h6, h8]
  have hw : (bump s1).wc = st.wc + 1 := by simp [bump, h7]
  have hf : Armed st → Job.flush ∈ (bump s1).jobs := by
    intro ha
    rw [hj]
    cases hh : st.armed with
    | true => simpa using ha hh
    | false => simp
  refine ⟨fun h => h1.trans h, h2, Nat.le_of_eq h3.symm, h4, h5, h11, ?_, by omega, fun ha _ => hf ha, fun ha _ => hf ha,
    fun d _ _ => ⟨by show s1.ders d = _; rw [h10], h9 d⟩, fun _ hh => by omega, fun _ hh => by omega⟩
  rw [hj]; split
  · exact ⟨[], (List.append_nil _).symm⟩
  · exact ⟨_, rfl⟩

theorem l_setE {st : St} (e : Nat) (r : ER) (h1 : r.kind = (st.effs e).kind) (h3 : r.running = (st.effs e).running)
    (h2 : r.dead = true ∨ r.work = (st.effs e).work) : L st (st.setE e r) := by
  refine .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun x => ?_) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl (fun _ _ => rfl)
  show ((upd _ _ _ x : ER)).kind = _ ∧ _
  simp only [St.setE, upd]
  split
  · next hh => subst hh; exact ⟨h1, h3, h2⟩
  · exact ⟨rfl, rfl, .inr rfl⟩

theorem l_emit (st : St) (ev : Ev) : L st (st.emit ev) :=
  .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
    (fun _ _ => rfl)

theorem l_bad (st : St) : L st st.setBad :=
  .same (.inr rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
    (fun _ _ => rfl)

theorem l_note (c : Ctx) (s : Sig) (st : St) : L st (note c s st) :=
  .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
    (fun _ _ => rfl)

theorem l_setSrc (i : Nat) (v : Prim) (st : St) : L st (setSrc i v st) :=
  .change rfl rfl rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ h => h) rfl rfl rfl (fun _ => by simp [St.emit, upd]) rfl

theorem l_newSrc (c : Ctx) (v : Prim) (st : St) : L st (newSrc c v st) :=
  .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
    (fun _ _ => rfl)

theorem l_newDer (c : Ctx) (fn : Val) (st : St) : L st (newDer c fn st) :=
  .same (.inl rfl) rfl (Nat.le_succ _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
    (fun d hd => by show upd _ _ _ d = _; simp [upd, Nat.ne_of_lt hd])

theorem addKid_work (p : Option Nat) (e : Nat) (st : St) :
    L st (addKid p e st) := by
  cases p with
  | none => exact .refl _
  | some p => exact l_setE p _ rfl rfl (.inr rfl)

theorem l_newEff (c : Ctx) (kind : EKind) (fn : Val) (st : St) : L st (newEff c kind fn st) := by
  have hrun : ∀ e, (st.effs e).running = false → ((addEff c kind fn st).effs e).running = false := by
    intro e he
    show (upd st.effs _ _ e).running = _
    simp only [upd]; split
    · rfl
    · exact he
  by_cases hk : kind = .user
  · refine .change (s1 := addKid c.ae st.ne (addEff c kind fn st)) (by simp [newEff, hk]) ?_ ?_ ?_ ?_ (fun e he => ?_)
      (fun e he => ?_) ?_ ?_ ?_ (fun d => ?_) ?_
    all_goals first
      | (cases c.ae <;> rfl)
      | (cases c.ae <;> exact Nat.le_succ _)
      | skip
    · have h := (addKid_work c.ae st.ne (addEff c kind fn st)).kind e (Nat.lt_succ_of_lt he)
      rw [h]
      show (upd st.effs _ _ e).kind = _
      simp [upd, Nat.ne_of_lt he]
    · exact (addKid_work c.ae st.ne (addEff c kind fn st)).run e (hrun e he)
  · have hn : newEff c kind fn st = addKid c.ae st.ne (addEff c kind fn st) := by simp [newEff, hk]
    rw [hn]
    refine L.trans (b := addEff c kind fn st) ?_ (addKid_work _ _ _)
    refine ⟨id, rfl, Nat.le_refl _, Nat.le_succ _, fun e he => ?_, hrun, ⟨[], (List.append_nil _).symm⟩, Nat.le_refl _, id,
      fun _ h => absurd rfl h, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ p hp => ?_, fun _ _ e he => ?_⟩
    · show (upd st.effs _ _ e).kind = _
      simp [upd, Nat.ne_of_lt he]
    · exact fresh_mono (st := st) (st' := addEff c kind fn st) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h)
        (Nat.le_refl st.nd) hp
    · by_cases h : e = st.ne
      · refine .inl (.inr (.inr ?_))
        have : (addEff c kind fn st).effs e = newER c kind fn st := by
          show upd st.effs _ _ e = _
          rw [h]; simp [upd]
        rw [this]
        exact ⟨by simp [newER, hk], by intro p hp; cases hp⟩
      · refine .inr ⟨by have : e < st.ne + 1 := he; omega, ?_⟩
        show (upd st.effs _ _ e).work = _
        simp [upd, h]

theorem l_startWork (c : Ctx) (st : St) : L st (startWork c st) := by
  have h : L st ({ st with nw := st.nw + 1 }.emit (.work st.nw)) :=
    .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
      (fun _ _ => rfl)
  unfold startWork
  split
  · exact .change rfl rfl rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ h => h) rfl rfl rfl (fun d => by simp [St.emit, upd]) rfl
  · exact h

theorem l_endWork (w : Nat) (st : St) : L st (endWork w st) := by
  unfold endWork
  split
  · exact .change rfl rfl rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ h => h) rfl rfl rfl (fun d => by simp [St.emit, upd]) rfl
  · exact .refl _

theorem l_job (j : Job) (st : St) (np : Nat) : L st { st with np := np, jobs := st.jobs ++ [j] } :=
  .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨_, rfl⟩ rfl rfl rfl (fun _ _ => rfl)

theorem l_on (f : Val) (st : St) : L st { st with cbs := st.cbs ++ [f] } :=
  .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
    (fun _ _ => rfl)

theorem l_beginT (e : Nat) (a : Option Nat) (st : St) : L st (beginT e a st) :=
  (l_setE e { st.effs e with td := none } rfl rfl (.inr rfl)).trans (l_emit _ _)

theorem l_kill (e : Nat) (st : St) : L st (kill e st) := l_setE e _ rfl rfl (.inl rfl)
theorem l_clearKids (e : Nat) (st : St) : L st (clearKids e st) := l_setE e _ rfl rfl (.inr rfl)

end SvelteReactivity.Pkg05DerivedEffects07
