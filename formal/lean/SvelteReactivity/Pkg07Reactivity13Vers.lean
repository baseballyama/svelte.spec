/-
  Annex D.1, package 07-reactivity-13: versions identify values in every state of the machine (sec-newversion), also after
  exceptions: a dependency that an effect recorded, and that still has the recorded version, still has the recorded value.

  Clause references: sec-newversion, sec-get, sec-adddependency, sec-commitdependencies, sec-internalset, sec-assignderived.
-/
import SvelteReactivity.Pkg07Reactivity13Flush
import SvelteReactivity.Pkg07Reactivity01Values

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps VerStep curVer_le dreach_inv mem_recordX)
open SvelteReactivity.XSim (VR setS_vs get_vs get_val)

variable {V X R : Type}

attribute [local instance] Keep.nil

/-- A step that keeps the sources and deriveds, and whose dependency lists come from lists of the state before. -/
structure Src (a b : TS V X R) : Prop where
  d : b.d = a.d
  effs : ∀ x r', b.effs x = some r' → r'.deps = [] ∨ (∃ y r, a.effs y = some r ∧ r'.deps = r.deps) ∨ ∃ f ∈ a.stk, r'.deps = f.acc
  stk : ∀ f' ∈ b.stk, f'.acc = [] ∨ ∃ f ∈ a.stk, f'.acc = f.acc

theorem Src.refl (a : TS V X R) : Src a a := ⟨rfl, fun x r h => .inr (.inl ⟨x, r, h, rfl⟩), fun f h => .inr ⟨f, h, rfl⟩⟩

theorem Ks.acc {a b : TS V X R} (h : Ks a b) {f' : Fr V X} (hf : f' ∈ b.stk) : ∃ f ∈ a.stk, f'.acc = f.acc := by
  have : (f'.e, f'.acc, f'.sar) ∈ b.stk.map (fun f => (f.e, f.acc, f.sar)) := List.mem_map.mpr ⟨f', hf, rfl⟩
  rw [h.2, List.mem_map] at this
  obtain ⟨f, h1, h2⟩ := this
  exact ⟨f, h1, (congrArg (fun p => p.2.1) h2).symm⟩

theorem Step.src {a b : TS V X R} (h : Step a b) (hd : b.d = a.d) (hk : Ks a b) : Src a b := by
  refine ⟨hd, fun x r' hr => ?_, fun f' hf => .inr (hk.acc hf)⟩
  cases hr0 : a.effs x with
  | none => rw [h.dom x hr0] at hr; cases hr
  | some r =>
    obtain ⟨q, h1, h2⟩ := (h.k x).rec' r hr0
    rw [h1] at hr; cases hr
    exact .inr (.inl ⟨x, r, hr0, h2.2.2.1⟩)

section
variable [Inhabited V] [DecidableEq V] (g : G V X R)

/-- In every effect record and in every run in progress, a dependency that still has the recorded version has the recorded value. -/
def Vi (st : TS V X R) : Prop := DReach g.x st.d ∧ (∀ x r, st.effs x = some r → VR st.d r.deps) ∧ ∀ f ∈ st.stk, VR st.d f.acc

/-- A step that keeps `Vi`, and gives no signal a version that it had before with another value. -/
def Vs (a b : TS V X R) : Prop := Vi g a → Vi g b ∧ VerStep a.d b.d

variable {g}

theorem Vs.trans {a b c : TS V X R} (h : Vs g a b) (k : Vs g b c) : Vs g a c := fun v =>
  let ⟨v1, s1⟩ := h v; let ⟨v2, s2⟩ := k v1; ⟨v2, s1.trans s2⟩

variable (hg : g.x.Acyclic)
include hg

theorem vself {a : DS V X R} (h : DReach g.x a) : VerStep a a := .refl (curVer_le (dreach_inv g.x hg h).1)

theorem Src.vs {a b : TS V X R} (h : Src a b) : Vs g a b := by
  rintro ⟨v1, v2, v3⟩
  refine ⟨⟨by rw [h.d]; exact v1, fun x r' hr => ?_, fun f' hf => ?_⟩, by rw [h.d]; exact vself hg v1⟩
  · rw [h.d]
    rcases h.effs x r' hr with e | ⟨y, r, hy, e⟩ | ⟨f, hf, e⟩ <;> rw [e]
    · intro d hd; cases hd
    · exact v2 y r hy
    · exact v3 f hf
  · rw [h.d]
    rcases h.stk f' hf with e | ⟨f, hf, e⟩ <;> rw [e]
    · intro d hd; cases hd
    · exact v3 f hf

theorem vs_refl (a : TS V X R) : Vs g a a := (Src.refl a).vs hg

theorem vs_d {a : TS V X R} {d : DS V X R} (h : DReach g.x a.d → DReach g.x d ∧ VerStep a.d d) : Vs g a { a with d := d } := by
  rintro ⟨v1, v2, v3⟩
  obtain ⟨h1, h2⟩ := h v1
  exact ⟨⟨h1, fun x r hr => (v2 x r hr).step h2, fun f hf => (v3 f hf).step h2⟩, h2⟩

theorem step_vs {a b : TS V X R} (h : Step a b) (hd : b.d = a.d) (hk : Ks a b) : Vs g a b := (h.src hd hk).vs hg

omit hg in
theorem markAll_dk (x : Sig) (st : TS V X R) : (markAll x st).d = st.d ∧ Ks st (markAll x st) :=
  ⟨foldl_d (fun st (p : Nat × St) => markOne p.1 p.2 st) (fun st p => markOne_d p.1 p.2 st) _ st, foldl_ks (fun st (p : Nat × St) => markOne p.1 p.2 st) (fun st p => markOne_ks p.1 p.2 st) _ st⟩

omit hg in
theorem ensure_dk (st : TS V X R) : (ensure st).d = st.d ∧ Ks st (ensure st) := ⟨(d_eq st).1, by unfold ensure; split <;> exact .refl _⟩

/-- The marks of a change, and the record of the write. -/
theorem change_vs (x : Sig) (st : TS V X R) : Vs g st (addW x (markAll x st)) :=
  (step_vs hg (markAll_step x st) (markAll_dk x st).1 (markAll_dk x st).2).trans (step_vs hg (addW_step x _) (addW_d x _) (addW_ks x _))

theorem ens_vs (st : TS V X R) : Vs g st (ensure st) := step_vs hg (ensure_step st) (ensure_dk st).1 (ensure_dk st).2

theorem wr_vs (i : Nat) (v : V) (st : TS V X R) : Vs g st (wr g i v st) := by
  unfold wr; split
  · exact vs_refl hg st
  · refine ((ens_vs hg st).trans (vs_d hg (d := XM.setS g.x i v st.d) (fun h => ?_))).trans (change_vs hg _ _)
    rw [(ensure_dk st).1] at h ⊢
    exact ⟨.set i v h, setS_vs g.mg (dreach_inv g.x hg h).1 i v⟩

theorem ar_vs (a : Option Nat) (st : TS V X R) : Vs g st { st with ar := a } := Src.vs hg ⟨rfl, (Src.refl st).effs, (Src.refl st).stk⟩

theorem wrF_vs : ∀ (ws : List (Nat × V)) (st : TS V X R), Vs g st (ws.foldl (fun st p => wr g p.1 p.2 st) st)
  | [], st => vs_refl hg st
  | p :: ws, st => (wr_vs hg p.1 p.2 st).trans (wrF_vs ws _)

theorem wrL_vs (ws : List (Nat × V)) (st : TS V X R) : Vs g st (wrL g ws st) :=
  ((ar_vs hg none st).trans (wrF_vs hg ws _)).trans (ar_vs hg _ _)

theorem asg_vs (j : Nat) (v : V) (st : TS V X R) : Vs g st (asg g j v st) := by
  have hu : DReach g.x st.d → DReach g.x (XM.upd g.x j st.d) ∧ VerStep st.d (XM.upd g.x j st.d) := fun h => ⟨.get (.der j) h, get_vs g.mg hg h (.der j)⟩
  have h2 : DReach g.x st.d → DReach g.x (XM.assignStep g.x (XM.upd g.x j st.d) j v) ∧ VerStep st.d (XM.assignStep g.x (XM.upd g.x j st.d) j v) := fun h => by
    refine ⟨.assign j v h, ?_⟩
    rcases XM.assignStep_cases g.mg hg (XM.upd g.x j st.d) j v with e | e
    · rw [show XM.assignStep g.x (XM.upd g.x j st.d) j v = _ from e]; exact (hu h).2
    · rw [show XM.assignStep g.x (XM.upd g.x j st.d) j v = _ from e]
      exact (hu h).2.trans (Pkg07Reactivity01.ovr_vs g.mg hg (dreach_inv g.x hg (hu h).1).1 j v)
  unfold asg; dsimp only; split
  · exact vs_d hg h2
  · refine Vs.trans (b := { ensure { st with d := XM.upd g.x j st.d } with d := XM.assignStep g.x (XM.upd g.x j st.d) j v }) ?_ (change_vs hg _ _)
    intro v0
    obtain ⟨v1, _⟩ := vs_d hg h2 v0
    have he : ∀ d : DS V X R, (ensure { st with d := d }).effs = st.effs ∧ (ensure { st with d := d }).stk = st.stk := fun d => by unfold ensure; split <;> exact ⟨rfl, rfl⟩
    obtain ⟨w1, w2, w3⟩ := v1
    exact ⟨⟨w1, by show ∀ x r, (ensure _).effs x = some r → _; rw [(he _).1]; exact w2, by show ∀ f ∈ (ensure _).stk, _; rw [(he _).2]; exact w3⟩, (h2 v0.1).2⟩

theorem rd_vs (b : Bool) (s : Sig) (st : TS V X R) : Vs g st (rd g b s st).1 := by
  have h1 : Vs g st { st with d := (XM.get g.x s st.d).1 } := vs_d hg (fun h => ⟨.get s h, get_vs g.mg hg h s⟩)
  unfold rd; dsimp only
  split
  · intro v0
    obtain ⟨⟨w1, w2, w3⟩, w4⟩ := h1 v0
    have hd : (record s ((XM.get g.x s st.d).1.curVer s) (XM.get g.x s st.d).2 { st with d := (XM.get g.x s st.d).1 }).d = (XM.get g.x s st.d).1 := by unfold record; split <;> rfl
    refine ⟨⟨by rw [hd]; exact w1, ?_, ?_⟩, by rw [hd]; exact w4⟩
    · rw [hd, show (record s ((XM.get g.x s st.d).1.curVer s) (XM.get g.x s st.d).2 { st with d := (XM.get g.x s st.d).1 }).effs = st.effs by unfold record; split <;> rfl]
      exact w2
    · rw [hd]; unfold record; split
      · exact w3
      · rename_i f fs hs
        have hs : st.stk = f :: fs := hs
        intro f' hf
        rcases List.mem_cons.mp hf with hf | hf
        · subst hf; intro dp hdp
          rcases mem_recordX hdp with h | h
          · exact w3 f (by show f ∈ st.stk; rw [hs]; simp) dp h
          · subst h; exact ⟨curVer_le (dreach_inv g.x hg w1).1 s, fun _ => (get_val g.mg s st.d).symm⟩
        · exact w3 f' (by show f' ∈ st.stk; rw [hs]; exact List.mem_cons_of_mem _ hf)
  · exact h1

omit hg in
theorem upE_ks (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) : Ks st (upE e f st) := by unfold upE; split <;> exact .refl _

omit hg in
theorem upF_dk (f : Pf → Pf) (st : TS V X R) : (upF f st).d = st.d ∧ Ks st (upF f st) := by unfold upF; split <;> exact ⟨rfl, .refl _⟩

theorem isDirty_vs (e : Nat) (st : TS V X R) : Vs g st (isDirty g e st).2 := by
  unfold isDirty; split
  · exact vs_refl hg st
  · split
    · exact vs_refl hg st
    · exact vs_refl hg st
    · rename_i r _ _ _
      have h1 : Vs g st { st with d := (XM.checkDepsE g.mg r.deps st.d).2 } := vs_d hg (fun h => ⟨(XM.checkDepsE_ok g.mg hg r.deps st.d h).1, Pkg07Reactivity01.checkDepsE_vs' g.mg hg r.deps st.d h⟩)
      dsimp only; split
      · exact h1
      · exact h1.trans (step_vs hg (clean_step e _) (upE_rest e _ _).2.2.2.2.2.2.2 (upE_ks e _ _))

omit hg in
theorem emit_src (y : Ev V) (st : TS V X R) : Src st (emit y st) := ⟨rfl, (Src.refl st).effs, (Src.refl st).stk⟩

omit hg in
/-- A change of one record that keeps the dependencies, takes those of a run in progress, or removes them. -/
theorem upE_src (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) (h : ∀ r, st.effs e = some r → (f r).deps = r.deps ∨ ∃ q ∈ st.stk, (f r).deps = q.acc) : Src st (upE e f st) := by
  refine ⟨(upE_rest e f st).2.2.2.2.2.2.2, fun x r' hr => ?_, fun f' hf => .inr ((upE_ks e f st).acc hf)⟩
  rw [upE_eff] at hr; split at hr
  · cases hq : st.effs e with
    | none => rw [hq] at hr; cases hr
    | some r =>
      rw [hq] at hr; cases hr
      rcases h r hq with k | k
      · exact .inr (.inl ⟨e, r, hq, k⟩)
      · exact .inr (.inr k)
  · exact .inr (.inl ⟨x, r', hr, rfl⟩)

theorem upE_vs (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) (h : ∀ r, (f r).deps = r.deps) : Vs g st (upE e f st) :=
  (upE_src e f st (fun r _ => .inl (h r))).vs hg

theorem tear_vs (e : Nat) (st : TS V X R) : Vs g st (tear g e st) := by
  unfold tear; split
  · rename_i r hr
    split
    · rename_i ws _
      refine Vs.trans (Src.vs hg ?_) (wrL_vs hg ws _)
      refine ⟨rfl, fun x r' h => ?_, (Src.refl st).stk⟩
      simp only [emit, oset] at h
      split at h
      · cases h; exact .inr (.inl ⟨e, r, hr, rfl⟩)
      · exact .inr (.inl ⟨x, r', h, rfl⟩)
    · exact vs_refl hg st
  · exact vs_refl hg st

omit hg in
theorem startRun_src (e : Nat) (a0 : Option Nat) (st : TS V X R) : Src st (startRun e a0 st) := by
  unfold startRun; split
  · rename_i r hr
    refine ⟨rfl, fun x r' h => ?_, fun f hf => ?_⟩
    · simp only [oset] at h
      split at h
      · cases h; exact .inr (.inl ⟨e, r, hr, rfl⟩)
      · exact .inr (.inl ⟨x, r', h, rfl⟩)
    · rcases List.mem_cons.mp hf with hf | hf
      · subst hf; exact .inl rfl
      · exact .inr ⟨f, hf, rfl⟩
  · exact .refl st

omit hg in
theorem popRun_src {f : Fr V X} {fs : List (Fr V X)} {st : TS V X R} (h : ∀ q ∈ fs, ∃ q' ∈ st.stk, q.acc = q'.acc) (p : Bool) : Src st (popRun f fs p st) := by
  refine ⟨rfl, (Src.refl st).effs, fun f' hf => .inr ?_⟩
  unfold popRun at hf; dsimp only at hf
  split at hf
  · cases hf
  · split at hf
    · rcases List.mem_cons.mp hf with hf | hf
      · subst hf; obtain ⟨q', h1, h2⟩ := h _ (List.mem_cons_self ..); exact ⟨q', h1, h2⟩
      · exact h _ (List.mem_cons_of_mem _ hf)
    · exact h _ hf

omit hg in
theorem weaken_dk (f : Fr V X) (st : TS V X R) : (weaken f st).d = st.d ∧ Ks st (weaken f st) := by
  unfold weaken; split
  · exact ⟨rfl, .refl _⟩
  · exact ⟨(upE_rest f.e _ st).2.2.2.2.2.2.2, (upE_ks f.e _ st)⟩

omit hg in
theorem scheduleE_src (e : Nat) (s : St) (st : TS V X R) : Src st (scheduleE e s st) := by
  refine ⟨scheduleE_d e s st, fun x r' hr => ?_, fun f' hf => .inr ((scheduleE_ks e s st).acc hf)⟩
  have he : (ensure st).effs = st.effs := (d_eq st).2
  unfold scheduleE at hr; dsimp only at hr
  split at hr
  · exact .inr (.inl ⟨x, r', by rw [← he]; exact hr, rfl⟩)
  · have hr : (upE e _ (ensure st)).effs x = some r' := hr
    rw [upE_eff, he] at hr
    split at hr
    · cases hq : st.effs e with
      | none => rw [hq] at hr; cases hr
      | some r => rw [hq] at hr; cases hr; exact .inr (.inl ⟨e, r, hq, rfl⟩)
    · exact .inr (.inl ⟨x, r', hr, rfl⟩)

omit hg in
theorem selfInv_src (f : Fr V X) (st : TS V X R) : Src st (selfInv f st) := by
  unfold selfInv; split
  · split
    · exact scheduleE_src ..
    · split
      · exact scheduleE_src ..
      · exact .refl st
  · exact .refl st

omit hg in
theorem commit_mem {f : Fr V X} {fs : List (Fr V X)} {a b : TS V X R} (hs : a.stk = f :: fs) (h : Ks a b) : ∀ q ∈ fs, ∃ q' ∈ b.stk, q.acc = q'.acc := by
  intro q hq
  have k : Ks b a := ⟨h.1.symm, h.2.symm⟩
  exact k.acc (by rw [hs]; exact List.mem_cons_of_mem _ hq)

theorem commit_vs (td : Option (List (Nat × V))) (st : TS V X R) : Vs g st (commit g td st) := by
  unfold commit; split
  · exact vs_refl hg st
  · rename_i f fs hs
    have p0 : Src st (popRun f fs true st) := popRun_src (commit_mem hs (.refl st)) true
    split
    · exact p0.vs hg
    · split
      · split
        · exact ((p0.vs hg).trans ((emit_src _ _).vs hg)).trans (wrL_vs hg _ _)
        · exact p0.vs hg
      · have k1 := upE_ks f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st
        have s1 := upE_src f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st (fun _ _ => .inr ⟨f, by rw [hs]; simp, rfl⟩)
        generalize upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st = a at k1 s1 ⊢
        have k2 := (weaken_dk f a).2
        have k3 : Ks (weaken f a) (selfInv f (weaken f a)) := by
          unfold selfInv; split
          · split
            · exact scheduleE_ks ..
            · split
              · exact scheduleE_ks ..
              · exact .refl _
          · exact .refl _
        exact (((s1.vs hg).trans (step_vs hg (weaken_step f a) (weaken_dk f a).1 k2)).trans ((selfInv_src f _).vs hg)).trans
          ((popRun_src (commit_mem hs ((k1.trans k2).trans k3)) true).vs hg)

theorem raise_vs (st : TS V X R) : Vs g st (raise st) := Src.vs hg ⟨rfl, (Src.refl st).effs, (Src.refl st).stk⟩

theorem abrupt_vs (st : TS V X R) : Vs g st (abrupt st) := by
  unfold abrupt; split
  · exact raise_vs hg st
  · rename_i f fs hs
    refine Vs.trans ?_ (raise_vs hg _)
    split
    · have k1 := upE_ks f.e (fun r => { r with deps := f.acc, ran := true }) st
      have s1 := upE_src f.e (fun r => { r with deps := f.acc, ran := true }) st (fun _ _ => .inr ⟨f, by rw [hs]; simp, rfl⟩)
      generalize upE f.e (fun r => { r with deps := f.acc, ran := true }) st = a at k1 s1 ⊢
      exact ((s1.vs hg).trans (step_vs hg (weaken_step f a) (weaken_dk f a).1 (weaken_dk f a).2)).trans
        ((popRun_src (commit_mem hs (k1.trans (weaken_dk f a).2)) false).vs hg)
    · exact (popRun_src (commit_mem hs (.refl st)) false).vs hg

omit hg in
theorem create_src (par : Option Nat) (t : Nat) (st : TS V X R) : Src st (create g par t st) := by
  refine ⟨rfl, fun x r' h => ?_, (Src.refl st).stk⟩
  simp only [create, oset] at h
  split at h
  · cases h; exact .inl rfl
  · exact .inr (.inl ⟨x, r', h, rfl⟩)

theorem attach_vs (par : Option Nat) (c : Nat) (st : TS V X R) : Vs g st (attach par c st) := by
  unfold attach; split
  · exact upE_vs hg _ _ _ (by intro _; rfl)
  · exact vs_refl hg st

/-- A map over the records that keeps the dependencies, and then schedules effects. -/
theorem map_vs (h : Nat → Ef V X → Ef V X) (hd : ∀ x r, (h x r).deps = r.deps) (st : TS V X R) : Vs g st { st with effs := fun x => (st.effs x).map (h x) } := by
  refine Src.vs hg ⟨rfl, fun x r' hr => ?_, (Src.refl st).stk⟩
  cases hq : st.effs x with
  | none => simp only [hq] at hr; cases hr
  | some r => simp only [hq] at hr; cases hr; exact .inr (.inl ⟨x, r, hq, hd x r⟩)

theorem foldl_vs {α : Type} (f : TS V X R → α → TS V X R) (h : ∀ st x, Vs g st (f st x)) : ∀ (l : List α) (st : TS V X R), Vs g st (l.foldl f st)
  | [], st => vs_refl hg st
  | x :: l, st => (h st x).trans (foldl_vs f h l _)

theorem resched_vs (c : Nat) (st : TS V X R) : Vs g st (resched c st) := by
  unfold resched; dsimp only
  refine (map_vs hg (fun x r => if r.k = .branch && region st c x then { r with st := .clean, left := none } else r) (fun x r => by split <;> rfl) st).trans (foldl_vs hg _ (fun s x => ?_) _ _)
  split
  · split
    · exact (scheduleE_src ..).vs hg
    · exact vs_refl hg s
  · exact vs_refl hg s

theorem fresh_vs (l : List (Nat × Nat)) (st : TS V X R) : Vs g st { st with fresh := l } := Src.vs hg ⟨rfl, (Src.refl st).effs, (Src.refl st).stk⟩

theorem attachS_vs (par : Option Nat) (c n0 : Nat) (st : TS V X R) : Vs g st (attachS par c n0 st) := by
  unfold attachS; dsimp only
  have h1 := (fresh_vs hg st.fresh.tail st).trans (attach_vs hg par c _)
  split
  · exact h1.trans (resched_vs hg c _)
  · exact h1

theorem markDead_vs (e : Nat) (st : TS V X R) : Vs g st (markDead e st) := by
  unfold markDead; split
  · split
    · exact vs_refl hg st
    · dsimp only
      refine Vs.trans ?_ ((upE_vs hg e _ _ (by intro _; rfl)).trans ((emit_src _ _).vs hg))
      split
      · exact upE_vs hg _ _ _ (by intro _; rfl)
      · exact vs_refl hg st
  · exact vs_refl hg st

theorem pauseE_vs (e : Nat) (st : TS V X R) : Vs g st (pauseE e st) := by
  unfold pauseE; split
  · exact vs_refl hg st
  · exact (map_vs hg (fun x r => if region st e x then { r with inert := true, own := r.own || decide (x = e) } else r) (fun x r => by split <;> rfl) st).trans ((emit_src (.pause e) _).vs hg)

theorem schedM_vs (l : List Nat) (st : TS V X R) : Vs g st (l.foldl (fun s x => if s.nc x then scheduleE x .maybe s else s) st) :=
  foldl_vs hg _ (fun s x => by split; exact (scheduleE_src ..).vs hg; exact vs_refl hg s) l st

theorem resumeE_vs (e : Nat) (st : TS V X R) : Vs g st (resumeE e st) := by
  unfold resumeE; split
  · exact vs_refl hg st
  · exact (map_vs hg (fun x r => if climbs (fun r => decide (r.k = .root) || r.own) st e x x then { r with inert := false, own := r.own && decide (x ≠ e) } else r) (fun x r => by split <;> rfl) st).trans
      (schedM_vs hg _ _)

omit hg in
theorem climb_dk : ∀ (n a : Nat) (st : TS V X R), (climb n a st).d = st.d ∧ Ks st (climb n a st)
  | 0, _, st => ⟨rfl, .refl st⟩
  | n + 1, a, st => by
    have up : ∀ p, (upE p (fun r => { r with st := St.dirty }) st).d = st.d ∧ Ks st (upE p (fun r => { r with st := St.dirty }) st) := fun p => ⟨(upE_rest p _ st).2.2.2.2.2.2.2, upE_ks p _ st⟩
    unfold climb; split
    · exact upF_dk _ st
    · rename_i p _
      split
      · exact ⟨rfl, .refl st⟩
      · rename_i r _
        split
        · split
          · exact ⟨rfl, .refl st⟩
          · dsimp only
            obtain ⟨h1, h2⟩ := climb_dk n p (if r.k = .root ∧ r.parent.isSome then upF (fun f => { f with nested := f.nested ++ [p] }) (upE p (fun r => { r with st := .dirty }) st) else upE p (fun r => { r with st := .dirty }) st)
            refine ⟨h1.trans ?_, Ks.trans ?_ h2⟩
            · split
              · exact (upF_dk _ _).1.trans (up p).1
              · exact (up p).1
            · split
              · exact (up p).2.trans (upF_dk _ _).2
              · exact (up p).2
        · exact climb_dk n p st

omit hg in
theorem resolveL_dk : ∀ (l : List Nat) (st : TS V X R), (resolveL l st).d = st.d ∧ Ks st (resolveL l st)
  | [], st => ⟨rfl, .refl st⟩
  | e :: es, st => by
    unfold resolveL; dsimp only; split
    · obtain ⟨h1, h2⟩ := climb_dk (e + 1) e { st with sched := es }
      obtain ⟨k1, k2⟩ := resolveL_dk es (climb (e + 1) e { st with sched := es })
      exact ⟨k1.trans h1, Ks.trans (b := climb (e + 1) e { st with sched := es }) h2 k2⟩
    · exact resolveL_dk es { st with sched := es }

theorem openB_vs (b : Nat) (st : TS V X R) : Vs g st (openB b st) := by
  refine step_vs hg (openB_step b st) ?_ ?_
  · exact foldl_d (fun s p => { upE p.1 (Ef.raiseTo p.2) s with sched := s.sched ++ [p.1] }) (fun s p => (upE_rest p.1 _ s).2.2.2.2.2.2.2) st.unproc st
  · exact foldl_ks (fun s p => { upE p.1 (Ef.raiseTo p.2) s with sched := s.sched ++ [p.1] }) (fun s p => upE_ks p.1 _ s) st.unproc st

theorem recollect_vs (st : TS V X R) : Vs g st (recollect st) := by
  refine step_vs hg (recollect_step st) ?_ ?_ <;> unfold recollect <;> split
  · rfl
  · split <;> rfl
  · exact .refl st
  · split <;> exact .refl _

theorem commitB_vs (st : TS V X R) : Vs g st (commitB st) := by
  unfold commitB; split
  · exact vs_refl hg st
  · dsimp only; split
    · exact Src.vs hg ⟨rfl, (Src.refl st).effs, (Src.refl st).stk⟩
    · exact (Vs.trans (b := { st with cur := _, coll := false, frames := _ }) (Src.vs hg ⟨rfl, (Src.refl st).effs, (Src.refl st).stk⟩) (ens_vs hg _)).trans (schedM_vs hg _ _)

/-- Changes that `Vi` does not see. -/
theorem q_vs {a b : TS V X R} (h1 : b.d = a.d) (h2 : b.effs = a.effs) (h3 : b.stk = a.stk) : Vs g a b :=
  Src.vs hg ⟨h1, by rw [h2]; exact (Src.refl a).effs, by rw [h3]; exact (Src.refl a).stk⟩

theorem clean_vs (e : Nat) (st : TS V X R) : Vs g st (upE e (fun r => { r with st := .clean, left := none }) st) := upE_vs hg _ _ _ (by intro _; rfl)

theorem upF_vs (f : Pf → Pf) (st : TS V X R) : Vs g st (upF f st) := by unfold upF; split; exact vs_refl hg st; exact q_vs hg rfl rfl rfl

/-- Every task keeps the relation between versions and values. -/
theorem go_vs : ∀ (n : Nat) (t : T V X) (st : TS V X R), Vs g st (go g n t st) := by
  intro n
  induction n with
  | zero => intro t st; unfold go; exact raise_vs hg st
  | succ n ih =>
    intro t st
    cases t with
    | runE e =>
      unfold go; split
      · exact vs_refl hg st
      · split
        · exact vs_refl hg st
        · dsimp only
          rename_i r _ _
          generalize (if r.k = .block then _ else _ : List Nat) = ks
          have h1 : Vs g st { upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e } :=
            (upE_vs hg e _ st (by intro _; rfl)).trans (q_vs hg rfl rfl rfl)
          have h2 := (h1.trans (ih (.kill ks) _)).trans (tear_vs hg e _)
          split
          · exact h2.trans (q_vs hg rfl rfl rfl)
          · exact (h2.trans ((startRun_src e st.act _).vs hg)).trans (ih _ _)
    | exec p =>
      unfold go
      cases p with
      | ret td => exact commit_vs hg td st
      | throw => exact abrupt_vs hg st
      | read s k => exact (rd_vs hg _ s st).trans (ih _ _)
      | readU s k => exact (rd_vs hg _ s st).trans (ih _ _)
      | write i v nx => exact (wr_vs hg i v st).trans (ih _ _)
      | assign j v nx => exact (asg_vs hg j v st).trans (ih _ _)
      | spawn t k => dsimp only; split; exact (ih _ _).trans (abrupt_vs hg _); exact (ih _ _).trans (ih _ _)
      | spawnAt p t k =>
        dsimp only; split
        · split; exact (ih _ _).trans (abrupt_vs hg _); exact (ih _ _).trans (ih _ _)
        · exact abrupt_vs hg st
      | flush nx => dsimp only; split; exact (ih _ _).trans (abrupt_vs hg _); exact (ih _ _).trans (ih _ _)
      | destroy e nx =>
        dsimp only
        have h1 := ((emit_src (.ask e) st).vs hg).trans (ih (.destroyE e) _)
        split; exact h1.trans (abrupt_vs hg _); exact h1.trans (ih _ _)
      | pause e nx => exact (pauseE_vs hg e st).trans (ih _ _)
      | resume e nx => exact (resumeE_vs hg e st).trans (ih _ _)
      | kids k => exact ih _ _
      | out v nx => exact ((emit_src (.log v) st).vs hg).trans (ih _ _)
    | spawn par t =>
      unfold go; dsimp only
      split
      · exact raise_vs hg st
      · split
        · refine ((create_src (g := g) par t st).vs hg).trans (Vs.trans ?_ (attach_vs hg _ _ _))
          split
          · exact q_vs hg rfl rfl rfl
          · exact (scheduleE_src ..).vs hg
        · have h1 := (((ens_vs hg st).trans ((create_src (g := g) par t _).vs hg)).trans ((startRun_src st.next st.act _).vs hg)).trans (ih (.exec (g.prog t 0)) _)
          split
          · exact h1.trans (ih _ _)
          · exact h1.trans (attach_vs hg _ _ _)
        · have h1 := (((create_src (g := g) par t st).vs hg).trans (fresh_vs hg ((st.next, st.nfl) :: st.fresh) _)).trans (((startRun_src st.next st.act _).vs hg).trans (ih (.exec (g.prog t 0)) _))
          split
          · exact (h1.trans (fresh_vs hg st.fresh _)).trans (ih _ _)
          · exact h1.trans (attachS_vs hg _ _ _ _)
    | destroyE e =>
      unfold go; split
      · exact vs_refl hg st
      · split
        · exact vs_refl hg st
        · exact (((upE_vs hg e _ st (by intro _; rfl)).trans (ih _ _)).trans (tear_vs hg e _)).trans (markDead_vs hg e _)
    | kill cs =>
      cases cs with
      | nil => unfold go; exact vs_refl hg st
      | cons c cs =>
        unfold go; refine Vs.trans ?_ (ih _ _)
        split
        · exact upE_vs hg c _ st (by intro _; rfl)
        · exact ih _ _
    | fsync =>
      unfold go; split
      · exact vs_refl hg st
      · dsimp only
        have h1 : Vs g st (go g n .flush { st with nfl := st.nfl + 1 }) := by refine Vs.trans ?_ (ih _ _); exact q_vs hg rfl rfl rfl
        split
        · exact h1
        · exact h1.trans (q_vs hg rfl rfl rfl)
    | flush =>
      unfold go; split
      · exact vs_refl hg st
      · rename_i b _
        dsimp only
        have h1 := (openB_vs hg b st).trans (ih .loop _)
        split
        · exact h1
        · have h2 := h1.trans ((commitB_vs hg _).trans (ih .users _))
          split
          · exact h2
          · refine h2.trans (Vs.trans ?_ (ih _ _)); exact q_vs hg rfl rfl rfl
    | loop =>
      unfold go; split
      · exact vs_refl hg st
      · split
        · split
          · exact raise_vs hg st
          · dsimp only
            have h0 : Vs g st { st with count := st.count + 1 } := q_vs hg rfl rfl rfl
            obtain ⟨k1, k2⟩ := resolveL_dk st.sched { st with count := st.count + 1 }
            have h1 := (h0.trans (step_vs hg (resolveL_step st.sched _) k1 k2)).trans (ih .trav _)
            split
            · exact h1
            · exact (h1.trans (recollect_vs hg _)).trans (ih _ _)
        · exact vs_refl hg st
    | evals l =>
      cases l with
      | nil => unfold go; exact vs_refl hg st
      | cons q l =>
        unfold go; split
        · exact ih _ _
        · dsimp only; split
          · exact ih _ _
          · exact (ih _ _).trans (ih _ _)
    | trav =>
      unfold go; dsimp only; split
      · exact ih _ _
      · exact (ih _ _).trans (ih _ _)
    | users =>
      unfold go; dsimp only; split
      · exact ih _ _
      · exact (ih _ _).trans (ih _ _)
    | trav1 =>
      unfold go; split
      · exact vs_refl hg st
      · split
        · split
          · refine Vs.trans ?_ (ih _ _); exact q_vs hg rfl rfl rfl
          · dsimp only; split
            · exact ih _ _
            · exact (ih _ _).trans (ih _ _)
        · split
          · refine Vs.trans (Vs.trans ?_ (clean_vs hg _ _)) (ih _ _); exact q_vs hg rfl rfl rfl
          · split
            · refine Vs.trans (Vs.trans ?_ (clean_vs hg _ _)) (ih _ _); exact q_vs hg rfl rfl rfl
            · refine Vs.trans ?_ (ih _ _); exact q_vs hg rfl rfl rfl
          · exact vs_refl hg st
    | visit c =>
      have h1 : Vs g st (pass c st) := upF_vs hg _ st
      have h2 : Vs g st (enter c st) := upF_vs hg _ st
      unfold go; split
      · exact h1
      · split
        · exact h1
        · split
          · exact h1
          · split
            · exact h2.trans (clean_vs hg _ _)
            · split
              · exact h2.trans (upF_vs hg _ _)
              · dsimp only; split
                · exact (h2.trans (isDirty_vs hg _ _)).trans (ih _ _)
                · exact h2.trans (isDirty_vs hg _ _)
    | users1 =>
      unfold go; split
      · exact vs_refl hg st
      · split
        · exact vs_refl hg st
        · rename_i f fs hf _ e es he
          dsimp only
          have h1 : Vs g st { st with frames := { f with effs := es } :: fs } := q_vs hg rfl rfl rfl
          split
          · split
            · have h2 := (h1.trans (isDirty_vs hg e _)).trans (ih (.runE e) _)
              split
              · exact h2
              · exact h2.trans (ih _ _)
            · exact (h1.trans (isDirty_vs hg e _)).trans (ih _ _)
          · exact h1.trans (ih _ _)

omit [Inhabited V] [DecidableEq V] hg in
theorem unmark_some {f : Nat → Option (Ef V X)} {x : Nat} {r' : Ef V X} (h : unmark f x = some r') :
    ∃ r, f x = some r ∧ r' = r.leave := by
  unfold unmark at h
  cases hr : f x with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact ⟨r, rfl, (Option.some.inj h).symm⟩

/-- An operation from outside keeps the relation between versions and values, also if it throws. -/
theorem step_vs' (n : Nat) (o : Op V) (st : TS V X R) : Vs g st (step g n o st) := by
  have h1 : Vs g st (opGo g n o st) := by
    cases o with
    | set i v => exact wr_vs hg i v st
    | assign j v => exact asg_vs hg j v st
    | get s => exact rd_vs hg _ s st
    | flush => exact go_vs hg n _ st
    | mount t => show Vs g st (if g.kind t = .root then _ else _); split; exact go_vs hg n _ _; exact vs_refl hg _
    | mountAt p t => show Vs g st (if st.live p then _ else _); split; exact go_vs hg n _ _; exact vs_refl hg _
    | destroy e => exact ((emit_src (.ask e) st).vs hg).trans (go_vs hg n _ _)
    | pause e => exact pauseE_vs hg e st
    | resume e => exact resumeE_vs hg e st
  refine h1.trans ?_
  show Vs g _ (settle _); unfold settle; split
  · refine Src.vs hg ⟨rfl, fun x r' h => ?_, fun f hf => (by cases hf)⟩
    obtain ⟨r, h1, h2⟩ := unmark_some h
    exact .inr (.inl ⟨x, r, h1, by rw [h2]; rfl⟩)
  · exact q_vs hg rfl rfl rfl

end

end SvelteReactivity.Pkg07Reactivity13
