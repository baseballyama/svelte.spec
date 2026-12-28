/-
  Annex D.1, package 07-reactivity-13: what an operation of any length does to one effect whose run is not in progress.

  `Fate x P a b`: between the states `a` and `b`, either a run of `x` started (or an exception propagates), which happens
  only to an effect that is neither a branch nor a root effect and that is not `Qt`; or `x` kept its dependencies, and
  it is as it was, or it was destroyed: its teardown was called, if it had one, and then it was destroyed, a root effect only
  because user code asked for it. `go_fate` proves it for every task of the machine and every amount of fuel.

  Clause references: sec-runeffect, sec-updatereaction, sec-createeffect, sec-destroyeffect, sec-destroyeffectchildren,
  sec-flushbatch, sec-processbatch, sec-resolveroots, sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity13Steps

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX)

variable {V X R : Type}

/-- An exception propagates. -/
def Bad (st : TS V X R) : Prop := st.exc = true

/-- The events of `a` are the first events of `b`, and an exception is not forgotten. -/
def Later (a b : TS V X R) : Prop := (∃ l, b.ev = a.ev ++ l) ∧ (Bad a → Bad b)

theorem Later.refl (a : TS V X R) : Later a a := ⟨⟨[], by simp⟩, id⟩

theorem Later.trans {a b c : TS V X R} (h : Later a b) (k : Later b c) : Later a c := by
  obtain ⟨⟨l, h1⟩, h2⟩ := h
  obtain ⟨⟨m, k1⟩, k2⟩ := k
  exact ⟨⟨l ++ m, by rw [k1, h1, List.append_assoc]⟩, k2 ∘ h2⟩

theorem K.later {x : Nat} {a b : TS V X R} (h : K x a b) : Later a b := by
  obtain ⟨l, h1, _⟩ := h.ev
  exact ⟨⟨l, h1⟩, h.exc⟩

theorem Step.later {a b : TS V X R} (h : Step a b) : Later a b := (h.k 0).later

/-- What happened to `x`, which had the record `r`, while the events `l` were added. -/
def Fc (x : Nat) (P : Prop) (a b : TS V X R) (l : List (Ev V)) (r : Ef V X) : Prop :=
  (¬ Qt x a ∧ r.k.br = false ∧ (Ev.start x ∈ l ∨ Bad b)) ∨
  (x ∉ stkE b ∧ ∃ r', b.effs x = some r' ∧ (r'.k = r.k ∧ r'.t = r.t ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ r'.runs = r.runs) ∧
    (Qt x a → Qt x b) ∧
    ((r'.dead = r.dead ∧ r'.td = r.td ∧ l.filter (about x) = []) ∨
     (r.dead = false ∧ r'.dead = true ∧
       l.filter (about x) = (if r.td.isSome then [Ev.teardown x] else []) ++ [Ev.destroy x] ∧ (r.k = .root → Ev.ask x ∈ l ∨ P))))

/-- What happened to `x` between `a` and `b`; `P` allows the destruction of a root effect that nothing asked for. -/
def Fate (x : Nat) (P : Prop) (a b : TS V X R) : Prop :=
  Later a b ∧ ∀ l, b.ev = a.ev ++ l → x ∉ stkE a → ∀ r, a.effs x = some r → Fc x P a b l r

theorem K.fate {x : Nat} {a b : TS V X R} (hl : Later a b) (h : x ∉ stkE a → K x a b) (P : Prop) : Fate x P a b := by
  refine ⟨hl, fun l hl hs r hr => ?_⟩
  have k := h hs
  obtain ⟨r', h1, h2⟩ := k.rec' r hr
  obtain ⟨m, h3, h4⟩ := k.ev
  have : m = l := List.append_cancel_left (h3.symm.trans hl)
  subst this
  exact .inr ⟨k.stk hs, r', h1, ⟨h2.1, h2.2.1.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩, k.qt, .inl ⟨h2.2.2.2.2.2.1, h2.2.2.2.2.2.2, h4⟩⟩

theorem Step.fate {a b : TS V X R} (h : Step a b) (x : Nat) (P : Prop) : Fate x P a b := K.fate h.later (fun _ => h.k x) P

theorem Fate.trans {x : Nat} {P : Prop} {a b c : TS V X R} (h : Fate x P a b) (k : Fate x P b c) : Fate x P a c := by
  obtain ⟨h0, h⟩ := h
  obtain ⟨k0, k⟩ := k
  obtain ⟨⟨l, hl⟩, _⟩ := id h0
  obtain ⟨⟨m, hm⟩, hb⟩ := id k0
  refine ⟨h0.trans k0, fun n hn hs r hr => ?_⟩
  have : n = l ++ m := List.append_cancel_left (hn.symm.trans (by rw [hm, hl, List.append_assoc]))
  subst this
  rcases h l hl hs r hr with ⟨h1, h2, h3⟩ | ⟨hs', r', h1, h2, h3, h4⟩
  · refine .inl ⟨h1, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact .inl (List.mem_append_left _ h3)
    · exact .inr (hb h3)
  · rcases k m hm hs' r' h1 with ⟨k1, k2, k3⟩ | ⟨ks, q, k1, k2, k3, k4⟩
    · refine .inl ⟨fun hq => k1 (h3 hq), h2.1 ▸ k2, ?_⟩
      rcases k3 with k3 | k3
      · exact .inl (List.mem_append_right _ k3)
      · exact .inr k3
    · refine .inr ⟨ks, q, k1, ⟨k2.1.trans h2.1, k2.2.1.trans h2.2.1, k2.2.2.1.trans h2.2.2.1, k2.2.2.2.1.trans h2.2.2.2.1, k2.2.2.2.2.trans h2.2.2.2.2⟩, k3 ∘ h3, ?_⟩
      rw [List.filter_append]
      rcases h4 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ <;> rcases k4 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4⟩
      · exact .inl ⟨b1.trans a1, b2.trans a2, by rw [a3, b3]; rfl⟩
      · refine .inr ⟨a1 ▸ b1, b2, by rw [a3, b3, a2]; rfl, fun hk => ?_⟩
        rcases b4 (h2.1.trans hk) with b4 | b4
        · exact .inl (List.mem_append_right _ b4)
        · exact .inr b4
      · refine .inr ⟨a1, b1.trans a2, by rw [a3, b3]; simp, fun hk => ?_⟩
        rcases a4 hk with a4 | a4
        · exact .inl (List.mem_append_left _ a4)
        · exact .inr a4
      · rw [a2] at b1; cases b1

/-- A run of `x` has started: what follows does not matter. -/
theorem Fate.started {x : Nat} {P : Prop} {a b : TS V X R} (hl : Later a b) (hq : ¬ Qt x a)
    (hk : ∀ r, a.effs x = some r → r.k.br = false) (hs : ∀ l, b.ev = a.ev ++ l → Ev.start x ∈ l ∨ Bad b) : Fate x P a b :=
  ⟨hl, fun l h _ r hr => .inl ⟨hq, hk r hr, hs l h⟩⟩

theorem Fate.weak {x : Nat} {P Q : Prop} {a b : TS V X R} (h : Fate x P a b)
    (hp : ∀ r, a.effs x = some r → r.k = .root → P → Q) : Fate x Q a b := by
  refine ⟨h.1, fun l hl hs r hr => ?_⟩
  rcases h.2 l hl hs r hr with h | ⟨h1, r', h2, h3, h4, h5⟩
  · exact .inl h
  · refine .inr ⟨h1, r', h2, h3, h4, ?_⟩
    rcases h5 with h5 | ⟨a1, a2, a3, a4⟩
    · exact .inl h5
    · exact .inr ⟨a1, a2, a3, fun hk => (a4 hk).imp id (hp r hr hk)⟩

/-- User code asked for the destruction of `e`. -/
theorem Fate.ask {x e : Nat} {a b : TS V X R} (h : Fate x (x = e) (emit (.ask e) a) b) : Fate x False a b := by
  obtain ⟨h0, h⟩ := h
  have s : Later a (emit (.ask e) a) := (emit_step (.ask e) (fun _ => rfl) a).later
  refine ⟨s.trans h0, fun l hl hs r hr => ?_⟩
  obtain ⟨⟨m, hm⟩, _⟩ := id h0
  have : l = Ev.ask e :: m := List.append_cancel_left (hl.symm.trans (by rw [hm]; simp [emit]))
  subst this
  have hq : Qt x (emit (.ask e) a) ↔ Qt x a := Iff.rfl
  rcases h m hm hs r hr with ⟨h1, h2, h3⟩ | ⟨h1, r', h2, h3, h4, h5⟩
  · exact .inl ⟨h1, h2, h3.imp (List.mem_cons_of_mem _) id⟩
  · refine .inr ⟨h1, r', h2, h3, h4, ?_⟩
    have hf : (Ev.ask e :: m).filter (about x) = m.filter (about x) := rfl
    rw [hf]
    rcases h5 with h5 | ⟨a1, a2, a3, a4⟩
    · exact .inl h5
    · refine .inr ⟨a1, a2, a3, fun hk => .inl ?_⟩
      rcases a4 hk with a4 | a4
      · exact List.mem_cons_of_mem _ a4
      · subst a4; exact List.mem_cons_self ..

/-! ### ResolveRoots and ProcessBatch -/

theorem climb_step : ∀ (n a : Nat) (st : TS V X R), Step st (climb n a st)
  | 0, _, st => .refl st
  | n + 1, a, st => by
    unfold climb; split
    · exact upF_step _ st (fun _ => rfl)
    · rename_i p _
      split
      · exact .refl st
      · rename_i r hr
        split
        · rename_i hb
          split
          · exact .refl st
          · have h1 := upE_step p (fun r => { r with st := .dirty }) st (fun r => .refl r)
              (fun q hq _ _ hb' _ => by rw [hr] at hq; cases hq; rw [hb] at hb'; cases hb')
            dsimp only
            split
            · refine Step.trans ?_ (climb_step n p _)
              exact h1.trans (upF_step _ _ (fun _ => rfl))
            · exact h1.trans (climb_step n p _)
        · exact climb_step n p st

theorem sched_step (l : List Nat) (st : TS V X R) : Step st { st with sched := l } := step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)

theorem resolveL_step : ∀ (l : List Nat) (st : TS V X R), Step st (resolveL l st)
  | [], st => .refl st
  | e :: es, st => by
    unfold resolveL; dsimp only
    split
    · exact ((sched_step es st).trans (climb_step _ _ _)).trans (resolveL_step es _)
    · exact (sched_step es st).trans (resolveL_step es _)

theorem openFold_step : ∀ (l : List (Nat × St)) (st : TS V X R), (∀ p ∈ l, p ∈ st.unproc) →
    Step st (l.foldl (fun s p => { upE p.1 (Ef.raiseTo p.2) s with sched := s.sched ++ [p.1] }) st)
  | [], st, _ => .refl st
  | p :: l, st, h => by
    have hu : ({ upE p.1 (Ef.raiseTo p.2) st with sched := st.sched ++ [p.1] } : TS V X R).unproc = st.unproc := by
      show (upE _ _ st).unproc = _; unfold upE; split <;> rfl
    have h1 := upE_step p.1 (Ef.raiseTo p.2) st (raiseTo_same _) (fun r _ _ hs _ hn => raiseTo_nd hs (fun hp =>
      hn (by have := h p (by simp); rw [← hp]; exact this)))
    exact (h1.trans (sched_step _ _)).trans (openFold_step l _ (fun q hq => by rw [hu]; exact h q (by simp [hq])))

theorem openB_step (b : Nat) (st : TS V X R) : Step st (openB b st) := by
  have h := openFold_step st.unproc st (fun _ h => h)
  unfold openB; dsimp only
  refine h.trans (step_of rfl rfl id rfl ⟨[], by simp, fun _ => rfl⟩ (fun x => ?_) (fun x hq => ⟨hq.1, by simp [NP]⟩) (fun f hf e he => .inl ?_))
  · generalize List.foldl _ st st.unproc = s
    show _ ∧ s.effs x = none ∨ ∃ r r', _ ∧ s.effs x = some r' ∧ _
    cases h : s.effs x with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r => exact .inr ⟨r, r, rfl, rfl, .refl r⟩
  · have hfr : ∀ (l : List (Nat × St)) (s : TS V X R),
        (l.foldl (fun s p => { upE p.1 (Ef.raiseTo p.2) s with sched := s.sched ++ [p.1] }) s).frames = s.frames := by
      intro l; induction l with
      | nil => exact fun _ => rfl
      | cons p l ih => intro s; rw [List.foldl_cons, ih]; show (upE _ _ s).frames = _; unfold upE; split <;> rfl
    rcases List.mem_cons.mp hf with hf | hf
    · subst hf; cases he
    · exact ⟨f, by rw [hfr]; exact hf, he⟩

theorem recollect_step (st : TS V X R) : Step st (recollect st) := by
  unfold recollect; split
  · exact .refl st
  · rename_i f fs hf
    split
    · refine step_q rfl rfl rfl id rfl rfl rfl (fun q hq e he => .inl ?_)
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; cases he
      · exact ⟨q, by simp [hf, hq], he⟩
    · exact .refl st

/-- A change of the ProcessBatch in progress that keeps the collected effects or drops some of them. -/
theorem fr_step {st : TS V X R} {f f' : Pf} {fs : List Pf} (hf : st.frames = f :: fs) (h : ∀ e ∈ f'.effs, e ∈ f.effs) :
    Step st { st with frames := f' :: fs } := by
  refine step_q rfl rfl rfl id rfl rfl rfl (fun q hq e he => .inl ?_)
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq; exact ⟨f, by simp [hf], h e he⟩
  · exact ⟨q, by simp [hf, hq], he⟩

theorem commitB_step [Inhabited V] [DecidableEq V] (st : TS V X R) : Step st (commitB st) := by
  unfold commitB; split
  · exact .refl st
  · rename_i f fs hf
    dsimp only
    have h1 : Step st { st with cur := if st.cur = some f.b then none else st.cur, coll := false, frames := { f with ups := [] } :: fs } := by
      refine step_q rfl rfl rfl id rfl rfl rfl (fun q hq e he => .inl ?_)
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact ⟨f, by simp [hf], he⟩
      · exact ⟨q, by simp [hf, hq], he⟩
    split
    · exact h1
    · exact (h1.trans (ensure_step _)).trans (schedM_step _ _)

theorem tail_step (st : TS V X R) : Step st { st with frames := st.frames.tail } :=
  step_q rfl rfl rfl id rfl rfl rfl (fun f hf _ he => .inl ⟨f, List.mem_of_mem_tail hf, he⟩)

/-! ### Operations on one effect, for the others -/

theorem upE_other {x e : Nat} (h : x ≠ e) (f : Ef V X → Ef V X) (st : TS V X R) : K x st (upE e f st) := by
  unfold upE; split
  · refine ⟨⟨[], by simp, rfl⟩, fun r hr => ⟨r, by simp [oset, h, hr], .refl r⟩, fun hq => ?_, id, id, rfl, rfl⟩
    obtain ⟨⟨r, h1, h2⟩, h3⟩ := hq
    exact ⟨⟨r, by simp [oset, h, h1], h2⟩, h3⟩
  · exact .refl x st

theorem upE_fields (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) :
    (upE e f st).next = st.next ∧ (upE e f st).frames = st.frames ∧ (upE e f st).stk = st.stk ∧ (upE e f st).ev = st.ev ∧
      (upE e f st).unproc = st.unproc ∧ (upE e f st).exc = st.exc ∧ (upE e f st).lost = st.lost ∧ (upE e f st).d = st.d ∧ (upE e f st).dry = st.dry := by
  unfold upE; split <;> simp

theorem upE_at {e : Nat} {st : TS V X R} {r : Ef V X} (h : st.effs e = some r) (f : Ef V X → Ef V X) :
    (upE e f st).effs = oset st.effs e (f r) := by
  unfold upE; rw [h]

/-- The well-formed states are closed under a change of one record that keeps [[Kind]] and gives a destroyed effect no teardown. -/
theorem upE_wf {e : Nat} {f : Ef V X → Ef V X} {st : TS V X R} (w : WF st) (hk : ∀ r, (f r).k = r.k)
    (hd : ∀ r, st.effs e = some r → (f r).dead = true → (f r).td = none)
    (hl : ∀ r, r.left = none → (f r).left = none := by intros; assumption) : WF (upE e f st) := by
  unfold upE; split
  · rename_i r hr
    refine ⟨fun x q hq => ?_, fun x q hq hqd => ?_, fun p hp x hx => ?_, fun h0 x q hq => ?_⟩
    · simp only [oset] at hq; split at hq
      · rename_i h; subst h; exact w.lt _ r hr
      · exact w.lt x q hq
    · simp only [oset] at hq; split at hq
      · cases hq; exact hd r hr hqd
      · exact w.td x q hq hqd
    · obtain ⟨q, h1, h2⟩ := w.us p hp x hx
      by_cases h : x = e
      · subst h; rw [hr] at h1; cases h1; exact ⟨f r, by simp [oset], (hk r).trans h2⟩
      · exact ⟨q, by simp [oset, h, h1], h2⟩
    · simp only [oset] at hq; split at hq
      · cases hq; exact hl r (w.lf h0 _ r hr)
      · exact w.lf h0 x q hq
  · exact w

/-- A change that `WF` does not see. -/
theorem wf_q {a b : TS V X R} (w : WF a) (h1 : b.effs = a.effs) (h2 : (b.next, b.lost) = (a.next, a.lost)) (h3 : b.frames = a.frames) : WF b :=
  have h4 : b.next = a.next := congrArg Prod.fst h2
  have h5 : b.lost = a.lost := congrArg Prod.snd h2
  ⟨by rw [h1, h4]; exact w.lt, by rw [h1]; exact w.td, by rw [h1, h3]; exact w.us, by rw [h1, h5]; exact w.lf⟩

theorem K.q {x : Nat} {a b : TS V X R} (h1 : b.effs = a.effs) (h2 : b.unproc = a.unproc) (h3 : x ∉ stkE a → x ∉ stkE b)
    (h4 : ∃ l, b.ev = a.ev ++ l ∧ l.filter (about x) = []) (h5 : a.exc = true → b.exc = true) (h6 : (b.lost, b.dry) = (a.lost, a.dry)) : K x a b :=
  ⟨h4, fun r hr => ⟨r, by rw [h1]; exact hr, .refl r⟩, by unfold Qt NP; rw [h1, h2]; exact id, h3, h5, congrArg Prod.fst h6, congrArg Prod.snd h6⟩

theorem weaken_step (f : Fr V X) (st : TS V X R) : Step st (weaken f st) := by
  unfold weaken; split
  · exact .refl st
  · have h1 := upE_step f.e (fun r => { r with st := if r.st = .dirty then .maybe else r.st }) st (fun r => .refl r)
      (fun r _ _ h _ _ => by unfold Ef.status at *; dsimp only; split <;> simp_all)
    refine h1.trans (step_of rfl rfl id rfl ⟨[], by simp, fun _ => rfl⟩ (fun x => ?_) (fun x hq => ⟨hq.1, ?_⟩) (fr_same rfl))
    · generalize upE _ _ st = s
      show _ ∧ s.effs x = none ∨ ∃ r r', _ ∧ s.effs x = some r' ∧ _
      cases h : s.effs x with
      | none => exact .inl ⟨rfl, rfl⟩
      | some r => exact .inr ⟨r, r, rfl, rfl, .refl r⟩
    · have hn := hq.2
      unfold NP at hn ⊢
      rw [(upE_fields _ _ st).2.2.2.2.1] at hn
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨⟨a, s⟩, h2, h3⟩ := hm
      split at h3
      · cases h3
      · cases h3; exact hn h2

theorem selfInv_step [Inhabited V] [DecidableEq V] (f : Fr V X) (st : TS V X R)
    (h : ∀ r, st.effs f.e = some r → r.deps = [] → f.acc = []) : Step st (selfInv f st) := by
  unfold selfInv; split
  · split
    · rename_i hc
      refine scheduleE_step _ _ st (fun _ hq => ?_)
      obtain ⟨⟨r, h1, h2, _⟩, _⟩ := hq
      rw [h r h1 h2] at hc; simp at hc
    · split
      · exact scheduleE_step _ _ st (fun h => by cases h)
      · exact .refl st
  · exact .refl st

theorem popRun_stk (f : Fr V X) (fs : List (Fr V X)) (p : Bool) (st : TS V X R) : stkE (popRun f fs p st) = fs.map (·.e) := by
  unfold popRun stkE; dsimp only
  cases fs with
  | nil => rfl
  | cons f' fs' => dsimp only; split <;> rfl

theorem popRun_k {x : Nat} {f : Fr V X} {fs : List (Fr V X)} (p : Bool) {st : TS V X R} (hs : stkE st = f.e :: fs.map (·.e)) (h : x ≠ f.e) :
    K x st (popRun f fs p st) :=
  .q rfl rfl (by rw [popRun_stk, hs]; intro h' hm; exact h' (List.mem_cons_of_mem _ hm)) ⟨[.stop f.e (f.acc.map (·.sig))], rfl, by simp [about, Ne.symm h]⟩ id rfl

theorem popRun_later (f : Fr V X) (fs : List (Fr V X)) (p : Bool) (st : TS V X R) : Later st (popRun f fs p st) := ⟨⟨_, rfl⟩, id⟩

/-- What a run that ends does to the other effects, and to the stack of runs. -/
structure Ends (a b : TS V X R) : Prop where
  later : Later a b
  k : ∀ x, x ∉ stkE a → K x a b
  wf : WF a → WF b
  next : b.next = a.next
  stk : stkE b = (stkE a).tail

theorem Ends.then {a b c : TS V X R} (h : Ends a b) (s : Step b c) : Ends a c :=
  ⟨h.later.trans s.later, fun x hx => (h.k x hx).trans (s.k x), s.wf ∘ h.wf, s.next.trans h.next, s.stk.trans h.stk⟩

section
variable [Inhabited V] [DecidableEq V] (g : G V X R)

theorem commit_ends (td : Option (List (Nat × V))) (st : TS V X R) : Ends st (commit g td st) := by
  unfold commit; split
  · rename_i h; exact ⟨.refl _, fun x _ => .refl x _, id, rfl, by simp [stkE, h]⟩
  · rename_i f fs hs
    have hS : stkE st = f.e :: fs.map (·.e) := by simp [stkE, hs]
    have hne : ∀ x, x ∉ stkE st → x ≠ f.e := by rw [hS]; intro x hx h; exact hx (by simp [h])
    have pop : ∀ p, Ends st (popRun f fs p st) := fun p =>
      ⟨popRun_later .., fun x hx => popRun_k p hS (hne x hx), fun w => wf_q w rfl rfl rfl, rfl, by rw [popRun_stk, hS]; rfl⟩
    split
    · exact pop true
    · rename_i r hr
      split
      · split
        · have h1 : ∀ s : TS V X R, ∀ x, x ≠ f.e → K x s (emit (.teardown f.e) s) := fun s x hx =>
            .q rfl rfl id ⟨[_], rfl, by simp [about, Ne.symm hx]⟩ id rfl
          have p := pop true
          have q : Ends st (emit (.teardown f.e) (popRun f fs true st)) := ⟨p.later.trans ⟨⟨_, rfl⟩, id⟩,
            fun x hx => (p.k x hx).trans (h1 _ x (hne x hx)), fun w => wf_q (p.wf w) rfl rfl rfl, p.next, p.stk⟩
          exact q.then (wrL_step g _ _)
        · exact pop true
      · rename_i hdd
        generalize hu : upE f.e _ st = s
        have hs1 : s.effs f.e = some { r with deps := f.acc, ran := true, td := td } := by
          rw [← hu, upE_at hr]; simp [oset]
        have kx : ∀ x, x ≠ f.e → K x st s := fun x hx => by rw [← hu]; exact upE_other hx _ st
        have hf := upE_fields f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st
        rw [hu] at hf
        have w1 : WF st → WF s := fun w => by
          rw [← hu]; exact upE_wf w (fun _ => rfl) (fun q hq h => by rw [hr] at hq; cases hq; exact absurd h hdd)
        have s1 := weaken_step f s
        have s2 : Step s (selfInv f (weaken f s)) := s1.trans (selfInv_step f _ (fun q hq hd => by
          obtain ⟨q', h1, h2⟩ := (s1.k f.e).rec' _ hs1
          rw [hq] at h1; cases h1
          have := h2.2.2.1; rw [hd] at this; exact this.symm))
        have hS2 : stkE (selfInv f (weaken f s)) = f.e :: fs.map (·.e) := by
          rw [s2.stk]; show s.stk.map _ = _; rw [hf.2.2.1]; exact hS
        refine ⟨?_, fun x hx => ((kx x (hne x hx)).trans (s2.k x)).trans (popRun_k true hS2 (hne x hx)),
          fun w => wf_q (s2.wf (w1 w)) rfl rfl rfl, s2.next.trans hf.1, by rw [popRun_stk, hS]; rfl⟩
        refine Later.trans (b := s) ⟨⟨[], by simp [hf.2.2.2.1]⟩, ?_⟩ (s2.later.trans (popRun_later ..))
        unfold Bad; rw [hf.2.2.2.2.2.1]; exact id

theorem raise_step (st : TS V X R) : Step st (raise st) := step_q rfl rfl rfl (fun _ => rfl) rfl rfl rfl (fr_same rfl)

theorem abrupt_ends (st : TS V X R) : Ends st (abrupt st) := by
  unfold abrupt; split
  · rename_i h
    have s := raise_step st
    exact ⟨s.later, fun x _ => s.k x, s.wf, rfl, by simp [stkE, raise, h]⟩
  · rename_i f fs hs
    have hS : stkE st = f.e :: fs.map (·.e) := by simp [stkE, hs]
    have hne : ∀ x, x ∉ stkE st → x ≠ f.e := by rw [hS]; intro x hx h; exact hx (by simp [h])
    refine Ends.then ?_ (raise_step _)
    split
    · rename_i hl
      generalize hu : upE f.e _ st = s
      have kx : ∀ x, x ≠ f.e → K x st s := fun x hx => by rw [← hu]; exact upE_other hx _ st
      have hf := upE_fields f.e (fun r => { r with deps := f.acc, ran := true }) st
      rw [hu] at hf
      have w1 : WF st → WF s := fun w => by
        rw [← hu]; exact upE_wf w (fun _ => rfl) (fun q hq h => w.td _ q hq h)
      have s1 := weaken_step f s
      have hS2 : stkE (weaken f s) = f.e :: fs.map (·.e) := by
        rw [s1.stk]; show s.stk.map _ = _; rw [hf.2.2.1]; exact hS
      refine ⟨?_, fun x hx => ((kx x (hne x hx)).trans (s1.k x)).trans (popRun_k false hS2 (hne x hx)),
        fun w => wf_q (s1.wf (w1 w)) rfl rfl rfl, s1.next.trans hf.1, by rw [popRun_stk, hS]; rfl⟩
      refine Later.trans (b := s) ⟨⟨[], by simp [hf.2.2.2.1]⟩, ?_⟩ (s1.later.trans (popRun_later ..))
      unfold Bad; rw [hf.2.2.2.2.2.1]; exact id
    · exact ⟨popRun_later .., fun x hx => popRun_k false hS (hne x hx), fun w => wf_q w rfl rfl rfl, rfl, by rw [popRun_stk, hS]; rfl⟩

theorem abrupt_bad (st : TS V X R) : Bad (abrupt st) := by
  unfold abrupt; split <;> exact rfl

/-! ### Teardown, destruction, creation, start -/

theorem tear_none {e : Nat} {st : TS V X R} (h : ∀ r, st.effs e = some r → r.td = none) : tear g e st = st := by
  unfold tear; split
  · rename_i r hr; rw [h r hr]
  · rfl

/-- RunTeardown (sec-runteardown): for the other effects, and for the effect itself. -/
theorem tear_ok (e : Nat) (st : TS V X R) :
    (∀ x, x ≠ e → K x st (tear g e st)) ∧ Later st (tear g e st) ∧ (WF st → WF (tear g e st)) ∧ (tear g e st).next = st.next ∧
      stkE (tear g e st) = stkE st ∧
      ∀ r, st.effs e = some r → ∃ r', (tear g e st).effs e = some r' ∧ (r'.k = r.k ∧ r'.t = r.t ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧
          r'.runs = r.runs ∧ r'.dead = r.dead ∧ r'.td = none) ∧ (Qt e st → Qt e (tear g e st)) ∧
        ∀ l, (tear g e st).ev = st.ev ++ l → l.filter (about e) = if r.td.isSome then [Ev.teardown e] else [] := by
  cases hr : st.effs e with
  | none =>
    have h : tear g e st = st := tear_none g (fun r h => by rw [hr] at h; cases h)
    rw [h]; exact ⟨fun x _ => .refl x st, .refl st, id, rfl, rfl, fun r h => by cases h⟩
  | some r =>
    cases ht : r.td with
    | none =>
      have h : tear g e st = st := tear_none g (fun q h => by rw [hr] at h; cases h; exact ht)
      rw [h]
      refine ⟨fun x _ => .refl x st, .refl st, id, rfl, rfl, fun q hq => ?_⟩
      cases hq
      exact ⟨r, hr, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ht⟩, id, fun l h => by
        have : l = [] := by simpa using h
        rw [this, ht]; rfl⟩
    | some ws =>
      have h : tear g e st = wrL g ws (emit (.teardown e) { st with effs := oset st.effs e { r with td := none } }) := by
        unfold tear; rw [hr]; dsimp only; rw [ht]
      rw [h]
      have s := wrL_step g ws (emit (.teardown e) { st with effs := oset st.effs e { r with td := none } })
      have k1 : ∀ x, x ≠ e → K x st (emit (.teardown e) { st with effs := oset st.effs e { r with td := none } }) := by
        intro x hx
        refine ⟨⟨[_], rfl, by simp [about, Ne.symm hx]⟩, fun q hq => ⟨q, by simp [emit, oset, hx, hq], .refl q⟩, fun hq => ?_, id, id, rfl, rfl⟩
        obtain ⟨⟨q, h1, h2⟩, h3⟩ := hq
        exact ⟨⟨q, by simp [emit, oset, hx, h1], h2⟩, h3⟩
      have l1 : Later st (emit (.teardown e) { st with effs := oset st.effs e { r with td := none } }) := ⟨⟨[_], rfl⟩, id⟩
      refine ⟨fun x hx => (k1 x hx).trans (s.k x), l1.trans s.later, fun w => s.wf ⟨?_, ?_, ?_, ?_⟩, s.next, s.stk, ?_⟩
      · intro x q hq; simp only [emit, oset] at hq; split at hq
        · rename_i h; subst h; exact w.lt _ r hr
        · exact w.lt x q hq
      · intro x q hq hd; simp only [emit, oset] at hq; split at hq
        · cases hq; rfl
        · exact w.td x q hq hd
      · intro p hp x hx
        obtain ⟨q, h1, h2⟩ := w.us p hp x hx
        by_cases hxe : x = e
        · subst hxe; rw [hr] at h1; cases h1; exact ⟨{ r with td := none }, by simp [emit, oset], h2⟩
        · exact ⟨q, by simp [emit, oset, hxe, h1], h2⟩
      · intro h0 x q hq; simp only [emit, oset] at hq; split at hq
        · cases hq; exact w.lf h0 _ r hr
        · exact w.lf h0 x q hq
      · intro q hq; cases hq
        obtain ⟨r', h1, h2⟩ := (s.k e).rec' { r with td := none } (by simp [emit, oset])
        refine ⟨r', h1, ⟨h2.1, h2.2.1.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩, fun hq => (s.k e).qt ?_, fun l hl => ?_⟩
        · obtain ⟨⟨q, h1, h2⟩, h3⟩ := hq
          rw [hr] at h1; cases h1
          exact ⟨⟨{ r with td := none }, by simp [emit, oset], h2⟩, h3⟩
        · obtain ⟨m, h3, h4⟩ := (s.k e).ev
          have : l = Ev.teardown e :: m := List.append_cancel_left (hl.symm.trans (by rw [h3]; simp [emit]))
          rw [this, ht]; simp [about, h4]

theorem tear_later (e : Nat) (st : TS V X R) : Later st (tear g e st) := (tear_ok g e st).2.1

/-- What step 6 of DestroyEffect does: `b` is the state after it. -/
def DeadOk (e : Nat) (st b : TS V X R) : Prop :=
  (∀ x, x ≠ e → K x st b) ∧ Later st b ∧ (WF st → (∀ r, st.effs e = some r → r.td = none) → WF b) ∧
    b.next = st.next ∧ stkE b = stkE st ∧
    ∀ r, st.effs e = some r → (r.dead = true → b = st) ∧ (r.dead = false → ∃ r', b.effs e = some r' ∧
      (r'.k = r.k ∧ r'.t = r.t ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ r'.runs = r.runs ∧ r'.dead = true ∧ r'.td = r.td) ∧
      (Qt e st → Qt e b) ∧ b.ev = st.ev ++ [.destroy e])

theorem deadOk_aux {e : Nat} {st s : TS V X R} {r : Ef V X} (hr : st.effs e = some r) (hd : ¬ r.dead = true) (s1 : Step st s)
    (hev : s.ev = st.ev) : DeadOk e st (emit (.destroy e) (upE e (fun r => { r with dead := true }) s)) := by
  obtain ⟨r1, hr1, sm⟩ := (s1.k e).rec' r hr
  have hE : ∀ y : TS V X R, Later y (emit (.destroy e) y) := fun y => ⟨⟨[_], rfl⟩, id⟩
  have hf := upE_fields e (fun r => { r with dead := true }) s
  have l1 : Later s (upE e (fun r => { r with dead := true }) s) :=
    ⟨⟨[], by simp [hf.2.2.2.1]⟩, by unfold Bad; rw [hf.2.2.2.2.2.1]; exact id⟩
  have k1 : ∀ (y : TS V X R) x, x ≠ e → K x y (emit (.destroy e) y) := fun y x hx =>
    .q rfl rfl id ⟨[.destroy e], rfl, by simp [about, Ne.symm hx]⟩ id rfl
  refine ⟨fun x hx => ((s1.k x).trans (upE_other hx _ s)).trans (k1 _ x hx), (s1.later.trans l1).trans (hE _),
    fun w ht => wf_q (a := upE e (fun r => { r with dead := true }) s) (upE_wf (s1.wf w) (fun _ => rfl) (fun q hq _ => ?_)) rfl rfl rfl,
    hf.1.trans s1.next, ?_, fun q hq => ⟨fun h => ?_, fun _ => ?_⟩⟩
  · rw [hr1] at hq; cases hq; exact sm.2.2.2.2.2.2.trans (ht r hr)
  · show (upE e _ s).stk.map _ = _; rw [hf.2.2.1]; exact s1.stk
  · rw [hr] at hq; cases hq; exact absurd h hd
  · rw [hr] at hq; cases hq
    refine ⟨{ r1 with dead := true }, by show (upE e _ s).effs e = _; rw [upE_at hr1]; simp [oset],
      ⟨sm.1, sm.2.1.1, sm.2.2.1, sm.2.2.2.1, sm.2.2.2.2.1, rfl, sm.2.2.2.2.2.2⟩, fun hq => ?_, ?_⟩
    · obtain ⟨⟨q, h1, h2⟩, h3⟩ := (s1.k e).qt hq
      rw [hr1] at h1; cases h1
      exact ⟨⟨{ r1 with dead := true }, by show (upE e _ s).effs e = _; rw [upE_at hr1]; simp [oset], h2⟩, by
        unfold NP at h3 ⊢; show _ ∉ (upE e _ s).unproc; rw [hf.2.2.2.2.1]; exact h3⟩
    · show (upE e _ s).ev ++ _ = _; rw [hf.2.2.2.1, hev]

/-- Step 6 of DestroyEffect (sec-destroyeffect). -/
theorem markDead_ok (e : Nat) (st : TS V X R) : DeadOk e st (markDead e st) := by
  unfold markDead
  split
  · rename_i r hr
    split
    · rename_i hd
      exact ⟨fun x _ => .refl x st, .refl st, fun w _ => w, rfl, rfl, fun q hq => ⟨fun _ => rfl, fun h => by rw [hr] at hq; cases hq; rw [hd] at h; cases h⟩⟩
    · rename_i hd
      refine deadOk_aux hr hd ?_ ?_
      · split
        · exact upE_step' _ _ st (fun r => .refl r) (fun _ => rfl)
        · exact .refl st
      · split
        · exact (upE_fields _ _ st).2.2.2.1
        · rfl
  · rename_i hr
    exact ⟨fun x _ => .refl x st, .refl st, fun w _ => w, rfl, rfl, fun q hq => by rw [hr] at hq; cases hq⟩

theorem startRun_ok (e : Nat) (a0 : Option Nat) (st : TS V X R) :
    (∀ x, x ≠ e → K x st (startRun e a0 st)) ∧ Later st (startRun e a0 st) ∧ (WF st → WF (startRun e a0 st)) ∧
      (startRun e a0 st).next = st.next ∧
      ∀ r, st.effs e = some r → stkE (startRun e a0 st) = e :: stkE st ∧ (startRun e a0 st).ev = st.ev ++ [.start e] := by
  unfold startRun; split
  · rename_i r hr
    refine ⟨fun x hx => ⟨⟨[_], rfl, by simp [about, Ne.symm hx]⟩, fun q hq => ⟨q, by simp [oset, hx, hq], .refl q⟩, fun hq => ?_,
        fun h hm => ?_, id, rfl, rfl⟩, ⟨⟨[_], rfl⟩, id⟩, fun w => ⟨?_, ?_, ?_, ?_⟩, rfl, fun q hq => ⟨rfl, rfl⟩⟩
    · obtain ⟨⟨q, h1, h2⟩, h3⟩ := hq
      exact ⟨⟨q, by simp [oset, hx, h1], h2⟩, h3⟩
    · rcases List.mem_cons.mp hm with hm | hm
      · exact hx hm
      · exact h hm
    · intro x q hq; simp only [oset] at hq; split at hq
      · rename_i h; subst h; exact w.lt _ r hr
      · exact w.lt x q hq
    · intro x q hq hd; simp only [oset] at hq; split at hq
      · cases hq; exact w.td e r hr hd
      · exact w.td x q hq hd
    · intro p hp x hx
      obtain ⟨q, h1, h2⟩ := w.us p hp x hx
      by_cases hxe : x = e
      · subst hxe; rw [hr] at h1; cases h1; exact ⟨{ r with st := .clean, left := none, runs := r.runs + 1 }, by simp [oset], h2⟩
      · exact ⟨q, by simp [oset, hxe, h1], h2⟩
    · intro h0 x q hq; simp only [oset] at hq; split at hq
      · cases hq; rfl
      · exact w.lf h0 x q hq
  · exact ⟨fun x _ => .refl x st, .refl st, id, rfl, fun q hq => by simp_all⟩

theorem create_ok (par : Option Nat) (t : Nat) {st : TS V X R} (w : WF st) :
    (∀ x, x ≠ st.next → K x st (create g par t st)) ∧ Later st (create g par t st) ∧ WF (create g par t st) ∧
      (create g par t st).next = st.next + 1 ∧ stkE (create g par t st) = stkE st ∧
      ∃ r, (create g par t st).effs st.next = some r ∧ r.k = g.kind t ∧ r.dead = false ∧ r.st = .dirty ∧ r.t = t := by
  refine ⟨fun x hx => ⟨⟨[_], rfl, by simp [about, Ne.symm hx]⟩, fun q hq => ⟨q, by simp [create, oset, hx, hq], .refl q⟩, fun hq => ?_, id, id, rfl, rfl⟩,
    ⟨⟨[_], rfl⟩, id⟩, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, ⟨_, by simp only [create, oset, ↓reduceIte]; rfl, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨⟨q, h1, h2⟩, h3⟩ := hq
    exact ⟨⟨q, by simp [create, oset, hx, h1], h2⟩, h3⟩
  · intro x q hq; simp only [create, oset] at hq ⊢; split at hq
    · omega
    · have := w.lt x q hq; omega
  · intro x q hq hd; simp only [create, oset] at hq; split at hq
    · cases hq; rfl
    · exact w.td x q hq hd
  · intro p hp x hx
    obtain ⟨q, h1, h2⟩ := w.us p hp x hx
    have := w.lt x q h1
    exact ⟨q, by simp only [create, oset]; rw [ite_eq_right (by omega)]; exact h1, h2⟩
  · intro h0 x q hq; simp only [create, oset] at hq; split at hq
    · cases hq; rfl
    · exact w.lf h0 x q hq

/-! ### Every task -/

theorem live_of {a b : Bool} (h : a = true → b = true) (hb : b = false) : a = false := by
  cases a with
  | false => rfl
  | true => rw [h rfl] at hb; cases hb

/-- No exception propagates, or the machine did not run out of fuel. -/
def Ok (st : TS V X R) : Prop := st.exc = false ∨ st.dry = false

/-- What a task does to the state: `Fate` for every effect, with the root effects that the task itself destroys; `pop` says
  that it ends the innermost run. -/
structure Good (P : Nat → Prop) (pop : Bool) (a b : TS V X R) : Prop where
  later : Later a b
  exc : a.exc = true → b.exc = true
  lost : b.lost = a.lost
  dry : a.dry = true → b.dry = true
  fuel : b.dry = true → a.dry = true ∨ b.exc = true
  next : a.next ≤ b.next
  wf : WF b
  stk : Ok b → stkE b = if pop then (stkE a).tail else stkE a
  fate : ∀ x, Fate x (P x) a b

theorem Good.trans {P : Nat → Prop} {p : Bool} {a b c : TS V X R} (h : Good P false a b) (k : WF b → Good P p b c) : Good P p a c := by
  have k := k h.wf
  refine ⟨h.later.trans k.later, k.exc ∘ h.exc, k.lost.trans h.lost, k.dry ∘ h.dry, fun hd => (k.fuel hd).elim (fun h1 => (h.fuel h1).imp id k.exc) .inr, Nat.le_trans h.next k.next, k.wf, fun he => ?_, fun x => (h.fate x).trans (k.fate x)⟩
  have hb : Ok b := he.imp (live_of k.exc) (live_of k.dry)
  rw [k.stk he, h.stk hb]; rfl

theorem Good.step {P : Nat → Prop} {a b : TS V X R} (w : WF a) (h : Step a b) : Good P false a b :=
  ⟨h.later, (h.k 0).exc, (h.k 0).lost, (h.k 0).dry.trans, fun hd => .inl ((h.k 0).dry.symm.trans hd), Nat.le_of_eq h.next.symm, h.wf w, fun _ => h.stk, fun x => h.fate x _⟩

theorem Good.weak {P Q : Nat → Prop} {p : Bool} {a b : TS V X R} (h : Good P p a b)
    (hp : ∀ x r, a.effs x = some r → r.k = .root → P x → Q x) : Good Q p a b :=
  ⟨h.later, h.exc, h.lost, h.dry, h.fuel, h.next, h.wf, h.stk, fun x => (h.fate x).weak (hp x)⟩

/-- Exceptions are not forgotten and an operation is not marked as failed by the operations on one effect. -/
theorem K.exc' {x : Nat} {a b : TS V X R} (h : K x a b) : (a.exc = true → b.exc = true) ∧ b.lost = a.lost := ⟨h.exc, h.lost⟩

theorem Good.ends {P : Nat → Prop} {a b : TS V X R} (w : WF a) (h : Ends a b) : Good P true a b := by
  have hb : ∃ x, x ∉ stkE a := by
    refine ⟨(stkE a).sum + 1, fun hm => ?_⟩
    have : ∀ (l : List Nat) y, y ∈ l → y ≤ l.sum := by
      intro l; induction l with
      | nil => simp
      | cons z l ih =>
        intro y hy; rw [List.sum_cons]
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := ih y hy; omega
    have := this _ _ hm; omega
  obtain ⟨x, hx⟩ := hb
  exact ⟨h.later, (h.k x hx).exc, (h.k x hx).lost, (h.k x hx).dry.trans, fun hd => .inl ((h.k x hx).dry.symm.trans hd), Nat.le_of_eq h.next.symm, h.wf w, fun _ => h.stk, fun x => K.fate h.later (h.k x) _⟩

/-- What a task needs: RunEffect is performed only for an effect that is neither a branch nor a root effect, and that has a
  dependency or a mark `dirty`. -/
def Pre : T V X → TS V X R → Prop
  | .runE e, st => ∀ r, st.effs e = some r → ¬ Qt e st ∧ r.k.br = false
  | _, _ => True

/-- The root effect that a task itself destroys. -/
def tp : T V X → Nat → Prop
  | .destroyE e, x => x = e
  | _, _ => False

def pops : T V X → Bool
  | .exec _ => true
  | _ => false

/-- The events of a state that comes later. -/
theorem Later.mem {a b c : TS V X R} {y : Ev V} (_ : Later a b) (k : Later b c) (hy : ∃ l, b.ev = a.ev ++ l ∧ y ∈ l) :
    ∀ l, c.ev = a.ev ++ l → y ∈ l := by
  intro l hl
  obtain ⟨m, h1, h2⟩ := hy
  obtain ⟨⟨n, h3⟩, _⟩ := k
  have : l = m ++ n := List.append_cancel_left (hl.symm.trans (by rw [h3, h1, List.append_assoc]))
  subst this; exact List.mem_append_left _ h2

/-- Steps 4 to 6 of DestroyEffect (sec-destroyeffect). -/
theorem finish_good (e : Nat) {st : TS V X R} (w : WF st) : Good (fun x => x = e) false st (markDead e (tear g e st)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tear_ok g e st
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := markDead_ok e (tear g e st)
  have ne : ∃ x, x ≠ e := ⟨e + 1, by omega⟩
  obtain ⟨y, hy⟩ := ne
  have k := (t1 y hy).trans (m1 y hy)
  refine ⟨t2.trans m2, k.exc, k.lost, k.dry.trans, fun hd => .inl (k.dry.symm.trans hd), Nat.le_of_eq (m4.trans t4).symm, m3 (t3 w) (fun r hr => ?_), fun _ => m5.trans t5, fun x => ?_⟩
  · cases hs : st.effs e with
    | none =>
      have h : tear g e st = st := tear_none g (fun r h => by rw [hs] at h; cases h)
      rw [h, hs] at hr; cases hr
    | some r0 =>
      obtain ⟨r', h1, h2, _⟩ := t6 r0 hs
      rw [h1] at hr; cases hr; exact h2.2.2.2.2.2.2
  · by_cases hx : x = e
    · subst hx
      refine ⟨t2.trans m2, fun l hl hs r hr => ?_⟩
      obtain ⟨r1, h1, ⟨a1, a2, a3, a4, a5, a6, a7⟩, h3, h4⟩ := t6 r hr
      cases hd : r.dead with
      | true =>
        have h : tear g x st = st := tear_none g (fun q hq => by rw [hr] at hq; cases hq; exact w.td x r hr hd)
        have h' := (m6 r1 h1).1 (a6.trans hd)
        rw [h] at h'
        rw [h, h'] at hl ⊢
        have : l = [] := by simpa using hl
        subst this
        exact .inr ⟨hs, r, hr, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, .inl ⟨rfl, rfl, rfl⟩⟩
      | false =>
        obtain ⟨r2, h5, ⟨b1, b2, b3, b4, b5, b6, b7⟩, h7, h8⟩ := (m6 r1 h1).2 (a6.trans hd)
        obtain ⟨⟨m, hm⟩, _⟩ := id t2
        have : l = m ++ [.destroy x] := List.append_cancel_left (hl.symm.trans (by rw [h8, hm, List.append_assoc]))
        subst this
        refine .inr ⟨by rw [m5, t5]; exact hs, r2, h5, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, h7 ∘ h3,
          .inr ⟨hd, b6, by rw [List.filter_append, h4 m hm]; simp [about], fun _ => .inr rfl⟩⟩
    · exact K.fate (t2.trans m2) (fun _ => (t1 x hx).trans (m1 x hx)) _

theorem isDirty_back {e : Nat} {st : TS V X R} (h : (isDirty g e st).1 = true) : ¬ Qt e (isDirty g e st).2 := by
  have h0 : ¬ Qt e st := fun hq => by rw [isDirty_qt g hq] at h; cases h
  intro hq; apply h0
  revert h hq
  unfold isDirty; split
  · exact fun _ h => h
  · split
    · exact fun _ h => h
    · exact fun _ h => h
    · dsimp only; split
      · exact fun _ h => h
      · exact fun h => by cases h

theorem liveB_iff {st : TS V X R} {e : Nat} : st.live e = true ↔ ∃ r, st.effs e = some r ∧ r.dead = false := by
  unfold TS.live; cases st.effs e <;> simp

/-- The state of the machine after a task: what happened to every effect. -/
theorem go_good : ∀ (n : Nat) (t : T V X) (st : TS V X R), WF st → Pre t st → Good (tp t) (pops t) st (go g n t st) := by
  intro n
  induction n with
  | zero =>
    intro t st w _
    have s := raise_step st
    have s2 : ∀ x, K x (raise st) { raise st with dry := true } → Fate x (tp t x) st { raise st with dry := true } := fun x k => (s.fate x _).trans (K.fate k.later (fun _ => k) _)
    unfold go
    refine ⟨s.later, (s.k 0).exc, rfl, fun _ => rfl, fun _ => .inr rfl, Nat.le_refl _, wf_q (s.wf w) rfl rfl rfl, fun h => (h.elim (fun h => nomatch h) (fun h => nomatch h)), fun x => ?_⟩
    have f := s.fate x (tp t x)
    exact ⟨f.1, f.2⟩
  | succ n ih =>
    intro t st w hp
    -- a prefix of elementary steps
    have st' : ∀ {P p} {a b c : TS V X R}, WF a → Step a b → (WF b → Good P p b c) → Good P p a c :=
      fun wa s k => (Good.step wa s).trans k
    cases t with
    | runE e =>
      unfold go; split
      · exact .step w (.refl st)
      · rename_i r hr
        split
        · exact .step w (.refl st)
        · rename_i hdd
          obtain ⟨hq, hb⟩ := hp r hr
          dsimp only
          generalize (if r.k = .block then _ else _ : List Nat) = ks
          have s1 : Step st { upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e } :=
            (upE_step' e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st (fun r => .refl r) (fun _ => rfl)).trans (act_step _ _)
          generalize { upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e } = a1 at s1 ⊢
          have g1 : Good (tp (.runE e : T V X)) false st (go g n (.kill ks) a1) := st' w s1 (fun w => ih (.kill ks) a1 w trivial)
          generalize go g n (.kill ks) a1 = a2 at g1 ⊢
          obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tear_ok g e a2
          have hdead : (tear g e a2).live e = false → tear g e a2 = a2 := by
            intro hl
            refine tear_none g (fun q hq => ?_)
            cases hqd : q.dead with
            | true => exact g1.wf.td e q hq hqd
            | false =>
              obtain ⟨q', h1, h2, _⟩ := t6 q hq
              rw [liveB_iff.mpr ⟨q', h1, h2.2.2.2.2.2.1.trans hqd⟩] at hl; cases hl
          -- the effects other than `e` up to the teardown
          have ky := t1 (e + 1) (by omega)
          have Hl : Later st (tear g e a2) := g1.later.trans t2
          have F2 : ∀ x, x ≠ e → Fate x (tp (.runE e : T V X) x) st (tear g e a2) := fun x hx =>
            (g1.fate x).trans (K.fate t2 (fun _ => t1 x hx) _)
          split
          · rename_i hc
            have sa := act_step st.act (tear g e a2)
            by_cases hl : (tear g e a2).live e = false
            · rw [hdead hl] at sa ⊢
              exact g1.trans (fun w => .step w sa)
            · have hex : (tear g e a2).exc = true := by simpa [hl] using hc
              refine ⟨Hl.trans sa.later, (sa.k 0).exc ∘ ky.exc ∘ g1.exc, ky.lost.trans g1.lost, ky.dry.trans ∘ g1.dry, fun hd => (g1.fuel (ky.dry.symm.trans hd)).imp id ky.exc, Nat.le_trans g1.next (Nat.le_of_eq t4.symm),
                sa.wf (t3 g1.wf), fun h => t5.trans (g1.stk (.inr (live_of ky.dry.trans (h.resolve_left (fun h => by rw [show (tear g e a2).exc = false from h] at hex; cases hex))))), fun x => ?_⟩
              by_cases hx : x = e
              · subst hx
                exact .started (Hl.trans sa.later) hq (fun q h => by rw [hr] at h; cases h; exact hb) (fun _ _ => .inr hex)
              · exact (F2 x hx).trans (sa.fate x _)
          · rename_i hc
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hc
            obtain ⟨hex, hlv⟩ := hc
            obtain ⟨q, hq1, _⟩ := liveB_iff.mp hlv
            obtain ⟨u1, u2, u3, u4, u5⟩ := startRun_ok e st.act (tear g e a2)
            obtain ⟨u5, u6⟩ := u5 q hq1
            have kz := u1 (e + 1) (by omega)
            have ge := ih (.exec (g.prog r.t r.runs)) (startRun e st.act (tear g e a2)) (u3 (t3 g1.wf)) trivial
            generalize startRun e st.act (tear g e a2) = a3 at u1 u2 u3 u4 u5 u6 kz ge ⊢
            generalize go g n (.exec (g.prog r.t r.runs)) a3 = b at ge ⊢
            have HL := (Hl.trans u2).trans ge.later
            refine ⟨HL, ge.exc ∘ kz.exc ∘ ky.exc ∘ g1.exc, ge.lost.trans (kz.lost.trans (ky.lost.trans g1.lost)), ge.dry ∘ kz.dry.trans ∘ ky.dry.trans ∘ g1.dry,
              fun hd => (ge.fuel hd).elim (fun h1 => (g1.fuel (ky.dry.symm.trans (kz.dry.symm.trans h1))).imp id (ge.exc ∘ kz.exc ∘ ky.exc)) .inr,
              Nat.le_trans g1.next (Nat.le_trans (Nat.le_of_eq (u4.trans t4).symm) ge.next), ge.wf, fun h => ?_, fun x => ?_⟩
            · have h2 : Ok a2 := h.imp (live_of (ge.exc ∘ kz.exc ∘ ky.exc)) (live_of (ge.dry ∘ kz.dry.trans ∘ ky.dry.trans))
              rw [ge.stk h, u5, t5, g1.stk h2]; rfl
            · by_cases hx : x = e
              · subst hx
                refine .started HL hq (fun q h => by rw [hr] at h; cases h; exact hb) (fun l hl => .inl ?_)
                refine (Hl.trans u2).mem ge.later ?_ l hl
                obtain ⟨⟨m, hm⟩, _⟩ := id Hl
                exact ⟨m ++ [.start x], by rw [u6, hm, List.append_assoc], by simp⟩
              · exact ((F2 x hx).trans (K.fate u2 (fun _ => u1 x hx) _)).trans (ge.fate x)
    | exec p =>
      have again : ∀ (p : P V X) (a : TS V X R), WF a → Good (fun _ => False) true a (go g n (.exec p) a) := fun p a w => ih (.exec p) a w trivial
      have ab : ∀ a : TS V X R, WF a → Good (fun _ => False) true a (abrupt a) := fun a w => .ends w (abrupt_ends a)
      show Good (fun _ => False) true st _
      unfold go
      cases p with
      | ret td => exact .ends w (commit_ends g td st)
      | throw => exact ab st w
      | read s k => exact st' w (rd_step g _ s st) (again _ _)
      | readU s k => exact st' w (rd_step g _ s st) (again _ _)
      | write i v next => exact st' w (wr_step g i v st) (again _ _)
      | assign j v next => exact st' w (asg_step g j v st) (again _ _)
      | spawn t k =>
        dsimp only
        have g1 : Good (fun _ => False) false st (go g n (.spawn st.act t) st) := ih (.spawn st.act t) st w trivial
        split
        · exact g1.trans (ab _)
        · exact g1.trans (again _ _)
      | spawnAt p t k =>
        dsimp only
        split
        · have g1 : Good (fun _ => False) false st (go g n (.spawn (some p) t) st) := ih (.spawn (some p) t) st w trivial
          split
          · exact g1.trans (ab _)
          · exact g1.trans (again _ _)
        · exact ab st w
      | flush next =>
        dsimp only
        have g1 : Good (fun _ => False) false st (go g n .fsync st) := ih .fsync st w trivial
        split
        · exact g1.trans (ab _)
        · exact g1.trans (again _ _)
      | destroy e next =>
        dsimp only
        have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
        have g0 := ih (.destroyE e) (emit (.ask e) st) (s.wf w) trivial
        have g1 : Good (fun _ => False) false st (go g n (.destroyE e) (emit (.ask e) st)) :=
          ⟨s.later.trans g0.later, g0.exc, g0.lost, g0.dry, g0.fuel, g0.next, g0.wf, g0.stk, fun x => (g0.fate x).ask⟩
        split
        · exact g1.trans (ab _)
        · exact g1.trans (again _ _)
      | pause e next => exact st' w (pauseE_step e st) (again _ _)
      | resume e next => exact st' w (resumeE_step e st) (again _ _)
      | kids k => exact again _ _ w
      | out v next => exact st' w (emit_step (.log v) (fun _ => rfl) st) (again _ _)
    | spawn par t =>
      show Good (fun _ => False) false st _
      unfold go; dsimp only
      split
      · exact .step w (raise_step st)
      · -- creation, then `F`
        have cr : ∀ (a : TS V X R), WF a → Good (fun _ => False) false a (create g par t a) := fun a w => by
          obtain ⟨c1, c2, c3, c4, c5, _⟩ := create_ok g par t w
          have k := c1 (a.next + 1) (by omega)
          refine ⟨c2, k.exc, k.lost, k.dry.trans, fun hd => .inl (k.dry.symm.trans hd), by omega, c3, fun _ => c5, fun x => ⟨c2, fun l hl hs r hr => ?_⟩⟩
          exact (K.fate c2 (fun _ => c1 x (Nat.ne_of_lt (w.lt x r hr))) _).2 l hl hs r hr
        have run : ∀ (a b : TS V X R), Step a b → a.next = st.next → WF a → ∀ s : TS V X R, Step (create g par t a) s → 
            let st2 := go g n (.exec (g.prog t 0)) (startRun st.next st.act s)
            Good (fun _ => False) false a st2 ∧ ∀ fr, Good (fun _ => False) false a (go g n (.destroyE st.next) { st2 with fresh := fr }) := by
          intro a _ _ hn wa s hs
          obtain ⟨c1, c2, c3, c4, c5, r, c6, _⟩ := create_ok g par t wa
          have g1 := (cr a wa).trans (fun w => .step (P := fun _ => False) w hs)
          obtain ⟨r', c7, _⟩ := (hs.k _).rec' r c6
          obtain ⟨u1, u2, u3, u4, u5⟩ := startRun_ok st.next st.act s
          obtain ⟨u5, u6⟩ := u5 r' (hn ▸ c7)
          have ge := ih (.exec (g.prog t 0)) (startRun st.next st.act s) (u3 g1.wf) trivial
          have kz := u1 (st.next + 1) (by omega)
          dsimp only
          have g2 : Good (fun _ => False) false a (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)) := by
            refine ⟨(g1.later.trans u2).trans ge.later, ge.exc ∘ kz.exc ∘ g1.exc, ge.lost.trans (kz.lost.trans g1.lost), ge.dry ∘ kz.dry.trans ∘ g1.dry,
              fun hd => (ge.fuel hd).elim (fun h1 => (g1.fuel (kz.dry.symm.trans h1)).imp id (ge.exc ∘ kz.exc)) .inr,
              Nat.le_trans g1.next (Nat.le_trans (Nat.le_of_eq u4.symm) ge.next), ge.wf, fun h => ?_, fun x => ?_⟩
            · rw [ge.stk h, u5]
              show stkE s = stkE a
              rw [hs.stk, c5]
            · refine ⟨(g1.later.trans u2).trans ge.later, fun l hl hs r hr => ?_⟩
              have hx : x ≠ st.next := hn ▸ Nat.ne_of_lt (wa.lt x r hr)
              exact (((g1.fate x).trans (K.fate u2 (fun _ => u1 x hx) _)).trans (ge.fate x)).2 l hl hs r hr
          refine ⟨g2, fun fr => ?_⟩
          have g2 : Good (fun _ => False) false a { go g n (.exec (g.prog t 0)) (startRun st.next st.act s) with fresh := fr } :=
            g2.trans (fun w => .step (P := fun _ => False) w (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)))
          have gd := ih (.destroyE st.next) _ g2.wf trivial
          have g3 : Later a _ := g2.later.trans gd.later
          refine ⟨g3, gd.exc ∘ g2.exc, gd.lost.trans g2.lost, gd.dry ∘ g2.dry, fun hd => (gd.fuel hd).elim (fun h1 => (g2.fuel h1).imp id gd.exc) .inr, Nat.le_trans g2.next gd.next, gd.wf, fun h => ?_, fun x => ⟨g3, fun l hl hs r hr => ?_⟩⟩
          · have h2 : Ok (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)) := h.imp (live_of gd.exc) (live_of gd.dry)
            exact (gd.stk h).trans (g2.stk h2)
          · have hx : x ≠ st.next := hn ▸ Nat.ne_of_lt (wa.lt x r hr)
            exact ((g2.fate x).trans ((gd.fate x).weak (fun _ _ _ h => hx h))).2 l hl hs r hr
        split
        · rename_i hk
          obtain ⟨c1, c2, c3, c4, c5, r, c6, c7, c8, c9, _⟩ := create_ok g par t w
          refine (cr st w).trans (fun w1 => ?_)
          refine st' w1 ?_ (fun w => .step w (attach_step _ _ _))
          split
          · rename_i f fs _ hf
            refine step_q rfl rfl rfl id rfl rfl rfl (fun q hq e he => ?_)
            rcases List.mem_cons.mp hq with hq | hq
            · subst hq
              rcases List.mem_append.mp he with he | he
              · exact .inl ⟨f, by simp [hf], he⟩
              · exact .inr (by rw [List.mem_singleton.mp he]; exact ⟨r, c6, c7.trans hk⟩)
            · exact .inl ⟨q, by simp [hf, hq], he⟩
          · refine scheduleE_step _ _ _ (fun _ hq => ?_)
            obtain ⟨⟨q, h1, _, h2, _⟩, _⟩ := hq
            rw [c6] at h1; cases h1; exact h2 ((status_nc (by rw [c9]; simp)).trans c9)
        · have se := ensure_step st
          have R := run (ensure st) _ (.refl _) se.next (se.wf w) _ (.refl _)
          split
          · exact st' w se (fun _ => R.2 (go g n _ _).fresh)
          · exact (st' w se (fun _ => R.1)).trans (fun w => .step w (attach_step _ _ _))
        · have R := run st _ (.refl _) rfl w { create g par t st with fresh := (st.next, st.nfl) :: st.fresh } (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl))
          split
          · exact R.2 st.fresh
          · exact R.1.trans (fun w => .step w (attachS_step _ _ _ _))
    | destroyE e =>
      show Good (fun x => x = e) false st _
      unfold go; split
      · exact .step w (.refl st)
      · split
        · exact .step w (.refl st)
        · refine Good.trans ?_ (fun w => finish_good g e w)
          refine st' w ?_ (fun w => (ih (.kill _) _ w trivial).weak (fun _ _ _ _ h => h.elim))
          exact upE_step' e _ st (fun r => .refl r) (fun _ => rfl)
    | kill cs =>
      show Good (fun _ => False) false st _
      cases cs with
      | nil => unfold go; exact .step w (.refl st)
      | cons c cs =>
        unfold go
        refine Good.trans ?_ (fun w => ih (.kill cs) _ w trivial)
        split
        · exact .step w (detach_step c st)
        · rename_i hk
          refine (ih (.destroyE c) st w trivial).weak (fun x r hr hroot hx => ?_)
          have hx : x = c := hx
          subst hx; rw [hr] at hk; simp [hroot] at hk
    | fsync =>
      show Good (fun _ => False) false st _
      unfold go; split
      · exact .step w (.refl st)
      · dsimp only
        have g1 : Good (fun _ => False) false st (go g n .flush { st with nfl := st.nfl + 1 }) :=
          st' w (b := { st with nfl := st.nfl + 1 }) (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)) (fun w => ih .flush _ w trivial)
        split
        · exact g1
        · exact g1.trans (fun w => .step w (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)))
    | flush =>
      show Good (fun _ => False) false st _
      unfold go; split
      · exact .step w (.refl st)
      · rename_i b _
        dsimp only
        have g1 : Good (fun _ => False) false st (go g n .loop (openB b st)) := st' w (openB_step b st) (fun w => ih .loop _ w trivial)
        split
        · exact g1
        · have g2 := g1.trans (fun w => st' (P := fun _ => False) w (commitB_step _) (fun w => ih .users _ w trivial))
          split
          · exact g2
          · exact g2.trans (fun w => st' w (tail_step _) (fun w => ih .flush _ w trivial))
    | loop =>
      show Good (fun _ => False) false st _
      unfold go; split
      · exact .step w (.refl st)
      · split
        · split
          · exact .step w (raise_step st)
          · dsimp only
            have g1 : Good (fun _ => False) false st (go g n .trav (resolveL st.sched { st with count := st.count + 1 })) :=
              st' w (Step.trans (b := { st with count := st.count + 1 }) (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)) (resolveL_step _ _))
                (fun w => ih .trav _ w trivial)
            split
            · exact g1
            · exact g1.trans (fun w => st' w (recollect_step _) (fun w => ih .loop _ w trivial))
        · exact .step w (.refl st)
    | evals l =>
      show Good (fun _ => False) false st _
      cases l with
      | nil => unfold go; exact .step w (.refl st)
      | cons q l =>
        unfold go; split
        · exact ih (.evals l) st w trivial
        · dsimp only
          have g1 : Good (fun _ => False) false st (go g n (.spawn q.1 q.2) st) := ih (.spawn q.1 q.2) st w trivial
          split
          · exact g1
          · exact g1.trans (fun w => ih (.evals l) _ w trivial)
    | trav =>
      show Good (fun _ => False) false st _
      unfold go; dsimp only
      have g1 : Good (fun _ => False) false st (go g n (.evals (g.evals st)) st) := ih (.evals _) st w trivial
      split
      · exact g1
      · exact g1.trans (fun w => ih .trav1 _ w trivial)
    | users =>
      show Good (fun _ => False) false st _
      unfold go; dsimp only
      have g1 : Good (fun _ => False) false st (go g n (.evals (g.evals st)) st) := ih (.evals _) st w trivial
      split
      · exact g1
      · exact g1.trans (fun w => ih .users1 _ w trivial)
    | trav1 =>
      show Good (fun _ => False) false st _
      unfold go; split
      · exact .step w (.refl st)
      · rename_i f fs hf
        split
        · split
          · refine st' w ?_ (fun w => ih .trav _ w trivial)
            exact fr_step hf (fun _ h => h)
          · rename_i c _
            dsimp only
            have g1 := ih (.visit c) st w trivial
            split
            · exact g1
            · exact g1.trans (fun w => ih .trav _ w trivial)
        · split
          · refine st' w (Step.trans (fr_step hf ?_) (clean_step _ _)) (fun w => ih .trav _ w trivial); exact fun _ h => h
          · split
            · refine st' w (Step.trans (fr_step hf ?_) (clean_step _ _)) (fun w => ih .trav _ w trivial); exact fun _ h => h
            · refine st' w ?_ (fun w => ih .trav _ w trivial)
              exact fr_step hf (fun _ h => h)
          · exact .step w (.refl st)
    | visit c =>
      show Good (fun _ => False) false st _
      have push : ∀ a : TS V X R, Step a (enter c a) := fun a => upF_step _ a (fun _ => rfl)
      have skip : Step st (pass c st) := upF_step _ st (fun _ => rfl)
      unfold go; split
      · exact .step w skip
      · rename_i r hr
        obtain ⟨r1, hr1, hs1⟩ := ((push st).k c).rec' r hr
        split
        · exact .step w skip
        · split
          · exact .step w skip
          · split
            · exact .step w ((push st).trans (clean_step c _))
            · rename_i hbr
              split
              · rename_i hk
                refine .step w ((push st).trans ?_)
                unfold upF; split
                · exact .refl _
                · rename_i a fs hf
                  refine step_q rfl rfl rfl id rfl rfl rfl (fun q hq e he => ?_)
                  rcases List.mem_cons.mp hq with hq | hq
                  · subst hq
                    dsimp only at he
                    split at he
                    · exact .inl ⟨a, by simp [hf], he⟩
                    · rcases List.mem_append.mp he with he | he
                      · exact .inl ⟨a, by simp [hf], he⟩
                      · exact .inr (by rw [List.mem_singleton.mp he]; exact ⟨r1, hr1, hs1.1.trans hk⟩)
                  · exact .inl ⟨q, by simp [hf, hq], he⟩
              · have sd := isDirty_step g c (enter c st)
                dsimp only
                split
                · rename_i hd
                  exact st' w ((push st).trans sd) (fun w => ih (.runE c) _ w (fun q hq => by
                    obtain ⟨q', h1, h2⟩ := (sd.k c).rec' r1 hr1
                    rw [h1] at hq; cases hq
                    exact ⟨isDirty_back g hd, by rw [h2.1, hs1.1]; simpa using hbr⟩))
                · exact .step w ((push st).trans sd)
    | users1 =>
      show Good (fun _ => False) false st _
      unfold go; split
      · exact .step w (.refl st)
      · rename_i f fs hf
        split
        · exact .step w (.refl st)
        · rename_i e es he
          dsimp only
          have s1 : Step st { st with frames := { f with effs := es } :: fs } := fr_step hf (fun x hx => by rw [he]; exact List.mem_cons_of_mem _ hx)
          obtain ⟨r, hr, hk⟩ := w.us f (by simp [hf]) e (by simp [he])
          split
          · have sd := isDirty_step g e { st with frames := { f with effs := es } :: fs }
            split
            · rename_i hd
              have g1 : Good (fun _ => False) false st (go g n (.runE e) (isDirty g e { st with frames := { f with effs := es } :: fs }).2) :=
                st' w (s1.trans sd) (fun w => ih (.runE e) _ w (fun q hq => by
                  obtain ⟨q', h1, h2⟩ := (sd.k e).rec' r hr
                  rw [h1] at hq; cases hq
                  exact ⟨isDirty_back g hd, by rw [h2.1, hk]; rfl⟩))
              split
              · exact g1
              · exact g1.trans (fun w => ih .users _ w trivial)
            · exact st' w (s1.trans sd) (fun w => ih .users _ w trivial)
          · exact st' w s1 (fun w => ih .users _ w trivial)

end

end SvelteReactivity.Pkg07Reactivity13
