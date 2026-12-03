/-
  Annex D.1, the effects of the extended machine and of the base machine at the end of each flush
  (sec-annex-d-lean-machine-sim): the side of the extended machine.

  `MachineEffects.lean` proves for the extended machine that a flush that returns normally leaves
  every live effect clean with the versions that its last run saw (`flush_returns_clean`), but says
  nothing about the values the run read or about which signals it read. This file proves it for
  effects whose functions only read signals (outside `untrack`) and return no teardown (`RO`), as
  top-level effects created from outside any reaction (`mount`): in every state reachable by Set,
  Get, `flushSync()` and the creation and destruction of such effects, when every operation returns
  normally, the last run of every effect that has run recorded exactly the signals that its
  function reads when every read is answered by the value the run recorded (`Rep`), and every
  recorded value is the current value of the signal whenever the signal still has the recorded
  version (versions identify values, sec-newversion). So after a flush that returns normally, the
  last run of every live effect read the current values, and a run of it now would read the same
  signals (`flush_values`), which is req reactivity.inv.no-lost-updates for the values read.

  `MachineSim.lean` compares these runs with the runs of the base machine.

  Clause references: sec-runeffect, sec-updatereaction, sec-commitdependencies, sec-get,
  sec-adddependency, sec-newversion, sec-flushbatch, sec-processbatch, sec-isdirty,
  sec-createeffect, sec-destroyeffect, sec-reactivity-invariant-no-lost-updates.
-/
import SvelteReactivity.MachineUnifyOnce

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XSim

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type}

/-! ### Read-only effect functions -/

/-- A function of an effect that only reads signals outside `untrack` and returns no teardown
  (sec-reactivity-effect-records, sec-get): the fragment of this file. Its reads may depend on the
  values it read before (req reactivity.get.dynamic). -/
def RO : EP V X → Prop
  | .done td => td = none
  | .read _ k => ∀ r, RO (k r)
  | _ => False

/-- The signals that a read-only function reads, in order, when every read of `s` is answered by
  `o s` (sec-adddependency). -/
def treadsE (o : Sig → Except X V) : EP V X → List Sig
  | .read s k => s :: treadsE o (k (o s))
  | _ => []

/-- The replay of a run depends only on the answers to the reads it makes. -/
theorem treadsE_congr (o₁ o₂ : Sig → Except X V) : ∀ (p : EP V X),
    (∀ s ∈ treadsE o₁ p, o₁ s = o₂ s) → treadsE o₁ p = treadsE o₂ p
  | .read s k, h => by
    have hs : o₁ s = o₂ s := h s (by simp [treadsE])
    simp only [treadsE, ← hs]
    rw [treadsE_congr o₁ o₂ (k (o₁ s)) (fun s' hs' => h s' (by simp [treadsE, hs']))]
  | .done _, _ => rfl
  | .throw, _ => rfl
  | .readU _ _, _ => rfl
  | .write _ _ _, _ => rfl
  | .assign _ _ _, _ => rfl
  | .spawn _ _, _ => rfl
  | .flush _, _ => rfl
  | .signal _, _ => rfl
  | .tracking _, _ => rfl

/-- The recorded dependencies of a run are those of the function (CommitDependencies,
  sec-commitdependencies): a replay of the function in which every read is answered by the value
  recorded in the list (`oracleR`) reads exactly the signals of the list. -/
def Rep [Inhabited V] (P : EP V X) (deps : List (Dep (Except X V))) : Prop :=
  ∀ s, s ∈ treadsE (oracleR deps) P ↔ (lookup deps s).isSome = true

/-- A run in progress of the function `P`: it has reached the continuation `p` after the reads
  recorded in `acc` (AddDependency records each signal once, at its first read, sec-adddependency).
  A read of a signal that the run read before gives the value of the first read. -/
inductive Path (P : EP V X) : EP V X → List (Dep (Except X V)) → Prop
  | start : Path P P []
  | read {s : Sig} {k : Except X V → EP V X} {acc : List (Dep (Except X V))} {ver : Nat} {x : Except X V} :
      Path P (.read s k) acc → (∀ y, lookup acc s = some y → y = x) → Path P (k x) (recordX acc s ver x)

theorem lookup_recordX_some {acc : List (Dep (Except X V))} {s : Sig} {ver : Nat} {x : Except X V}
    {s' : Sig} {y : Except X V} (h : lookup acc s' = some y) : lookup (recordX acc s ver x) s' = some y := by
  obtain ⟨t, ht⟩ := recordX_prefix acc s ver x
  rw [ht, lookup_prefix (by rw [h]; rfl), h]

theorem lookup_recordX_isSome {acc : List (Dep (Except X V))} {s : Sig} {ver : Nat} {x : Except X V}
    (s' : Sig) : (lookup (recordX acc s ver x) s').isSome = true ↔ ((lookup acc s').isSome = true ∨ s' = s) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨d, hd, hds, _⟩ := lookup_mem hy
    rcases mem_recordX hd with hd | hd
    · left
      cases hl : lookup acc s' with
      | some _ => rfl
      | none =>
        exfalso
        have : ∀ (l : List (Dep (Except X V))) (s : Sig), lookup l s = none → ∀ d ∈ l, d.sig ≠ s := by
          intro l s hl d hd
          induction l with
          | nil => cases hd
          | cons a l ih =>
            unfold lookup at hl
            split at hl
            · cases hl
            · rename_i hne
              rcases List.mem_cons.mp hd with hd | hd
              · subst hd; exact hne
              · exact ih hl hd
        exact this acc s' hl d hd hds
    · right; rw [← hds, hd]
  · rintro (h | h)
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
      rw [lookup_recordX_some hy]; rfl
    · subst h; exact lookup_isSome_recordX acc s' ver x

/-- The answers of an oracle that agrees with the values of a run in progress. (sec-get, sec-updatereaction) -/
def Agrees (o : Sig → Except X V) (acc : List (Dep (Except X V))) : Prop :=
  ∀ s y, lookup acc s = some y → o s = y

/-- **The reads of a run in progress.** For every oracle that agrees with the values that the run
  has read, the signals that the whole function reads are those the run has recorded and those that
  the rest of the function reads (sec-adddependency, sec-commitdependencies). -/
theorem path_reads {P : EP V X} : ∀ {p : EP V X} {acc : List (Dep (Except X V))}, Path P p acc →
    ∀ o, Agrees o acc → ∀ s, s ∈ treadsE o P ↔ ((lookup acc s).isSome = true ∨ s ∈ treadsE o p)
  | _, _, .start, o, _, s => by simp [lookup]
  | _, _, .read (s := s₀) (k := k) (acc := acc) (ver := ver) (x := x) hp hx, o, ho, s => by
    have hoacc : Agrees o acc := fun s' y h => ho s' y (lookup_recordX_some h)
    have hos : o s₀ = x := by
      cases hl : lookup acc s₀ with
      | some y =>
        have := hx y hl; subst this
        exact ho s₀ y (lookup_recordX_some hl)
      | none => exact ho s₀ x (lookup_recordX_self acc s₀ ver x hl)
    rw [path_reads hp o hoacc s, lookup_recordX_isSome]
    simp only [treadsE, hos, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

theorem agrees_oracle [Inhabited V] (acc : List (Dep (Except X V))) : Agrees (oracleR acc) acc := by
  intro s y h; simp [oracleR, h]

/-- At the end of a run of a read-only function, its recorded reads are those of the function. -/
theorem path_done_rep [Inhabited V] {P : EP V X} {acc : List (Dep (Except X V))} (h : Path P (.done none) acc) :
    Rep P acc := by
  intro s
  rw [path_reads h (oracleR acc) (agrees_oracle acc) s]
  simp [treadsE]

/-- A replay of the recorded reads with other answers that agree with the recorded values on the
  recorded signals reads the same signals. -/
theorem rep_congr [Inhabited V] {P : EP V X} {deps : List (Dep (Except X V))} (h : Rep P deps)
    (o : Sig → Except X V) (ho : ∀ s y, lookup deps s = some y → o s = y) :
    treadsE o P = treadsE (oracleR deps) P := by
  refine (treadsE_congr (oracleR deps) o P (fun s hs => ?_)).symm
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((h s).1 hs)
  simp [oracleR, hy, ho s y hy]

/-! ### The fragment -/

section mach
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- The fragment of the extended machine that `MachineSim.lean` compares with the base machine: the
  client build (sec-reactivity-server is excluded), effects whose functions only read signals
  (`RO`), no root effects (their reads are untracked, step 3 of sec-updatereaction), and abort
  listeners that write nothing (req reactivity.abort.listener-writes). -/
structure Frag (g : MG V X R) : Prop where
  server : g.server = false
  ro : ∀ t, RO (g.prog t)
  notRoot : ∀ t, g.kind t ≠ .root
  listenE : ∀ t n, g.listenE t n = []
  listenD : ∀ k n, g.x.listenD k n = []

theorem ro_noWrite : ∀ (p : EP V X), RO p → NoWrite p
  | .done td, h => by intro ws hw; rw [h] at hw; cases hw
  | .read _ k, h => fun r => ro_noWrite (k r) (h r)
  | .throw, h => absurd h id
  | .readU _ _, h => absurd h id
  | .write _ _ _, h => absurd h id
  | .assign _ _ _, h => absurd h id
  | .spawn _ _, h => absurd h id
  | .flush _, h => absurd h id
  | .signal _, h => absurd h id
  | .tracking _, h => absurd h id

theorem Frag.noWrites {g : MG V X R} (h : Frag g) : NoWrites g :=
  ⟨fun t => ro_noWrite _ (h.ro t), h.listenE, h.listenD⟩

/-- Versions identify values for a list of records (sec-newversion): each recorded version is at
  most WriteVersion, and a signal that still has the recorded version still has the recorded
  value. -/
def VR (d : DS V X R) (l : List (Dep (Except X V))) : Prop :=
  ∀ dp ∈ l, dp.ver ≤ d.wv ∧ (d.curVer dp.sig = dp.ver → d.cur dp.sig = dp.val)

theorem VR.step {a b : DS V X R} {l : List (Dep (Except X V))} (h : VR a l) (hv : VerStep a b) : VR b l :=
  fun dp hdp => ⟨Nat.le_trans (h dp hdp).1 hv.wv, hv.record (h dp hdp).1 (h dp hdp).2⟩

/-- The invariant of the fragment: no write of an abort listener is queued, and every effect record
  has no children and no teardown, its recorded versions identify the recorded values, and, if it
  has run, its dependencies are those of its function (`Rep`). No derived is assigned
  (AssignDerived, sec-assignderived, is not an operation of the fragment). -/
def SI (st : MS V X R) : Prop :=
  (st.d.lw = [] ∧ ∀ j, st.d.asg j = false) ∧ ∀ e r, st.effs e = some r → r.kids = [] ∧ r.td = none ∧ VR st.d r.deps ∧
    (r.ran = true → Rep (g.prog r.t) r.deps)

/-- A step that changes the records only in fields the invariant does not read. -/
theorem si_effs {st st' : MS V X R} (h : SI g st) (hd : st'.d = st.d)
    (he : ∀ e r', st'.effs e = some r' → ∃ r, st.effs e = some r ∧ (r.kids = [] → r'.kids = []) ∧
      r'.td = r.td ∧ r'.deps = r.deps ∧ r'.t = r.t ∧ (r'.ran = true → r.ran = true)) : SI g st' := by
  refine ⟨by rw [hd]; exact h.1, fun e r' hr' => ?_⟩
  obtain ⟨r, hr, hk, htd, hdp, ht, hran⟩ := he e r' hr'
  obtain ⟨k1, k2, k3, k4⟩ := h.2 e r hr
  refine ⟨hk k1, by rw [htd, k2], by rw [hdp, hd]; exact k3, fun hr2 => ?_⟩
  rw [hdp, ht]; exact k4 (hran hr2)

/-- A step that changes only the sources and deriveds, keeping versions identifying values. -/
theorem si_d {st : MS V X R} (h : SI g st) {d' : DS V X R} (hv : VerStep st.d d') (hlw : d'.lw = [])
    (hasg : ∀ j, st.d.asg j = false → d'.asg j = false) : SI g { st with d := d' } := by
  refine ⟨⟨hlw, fun j => hasg j (h.1.2 j)⟩, fun e r hr => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := h.2 e r hr
  exact ⟨k1, k2, k3.step hv, k4⟩

theorem si_oset {st : MS V X R} (h : SI g st) {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (hk : r.kids = [] → r'.kids = []) (htd : r'.td = r.td) (hdp : r'.deps = r.deps) (ht : r'.t = r.t)
    (hran : r'.ran = true → r.ran = true) (S : MS V X R) (hS : S.d = st.d) (hSe : S.effs = oset st.effs a r') :
    SI g S := by
  refine si_effs g h hS (fun e q hq => ?_)
  rw [hSe] at hq
  simp only [oset] at hq
  split at hq
  · rename_i hea; subst hea; cases hq; exact ⟨r, ha, hk, htd, hdp, ht, hran⟩
  · exact ⟨q, hq, id, rfl, rfl, rfl, id⟩

theorem verStep_lw {d : DS V X R} (h : ∀ s, d.curVer s ≤ d.wv) : VerStep d { d with lw := [] } :=
  ⟨h, Nat.le_refl _, fun s _ => by cases s <;> rfl, fun s hs => absurd (by cases s <;> rfl) hs⟩

/-! ### Elementary steps -/

theorem setS_vs {d : DS V X R} (hi : Inv g.x d) (i : Nat) (v : V) : VerStep d (setS g.x i v d) := by
  rcases setS_cases g.x i v d with h | ⟨_, h⟩ <;> rw [h]
  · exact VerStep.refl (curVer_le hi)
  · refine ⟨curVer_le hi, Nat.le_succ _, fun s hs => ?_, fun s hs => ?_⟩
    · cases s with
      | src j =>
        simp only [DS.curVer, fset_apply] at hs
        by_cases hj : j = i
        · subst hj; simp at hs; have := hi.sverLe j; omega
        · simp [DS.cur, fset_apply, hj]
      | der m => rfl
    · cases s with
      | src j =>
        simp only [DS.curVer, fset_apply] at hs ⊢
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] at hs
      | der m => exact absurd rfl hs

theorem schedule_effs (st : MS V X R) (e : Nat) : (schedule st e).effs = st.effs ∧ (schedule st e).d = st.d := by
  unfold schedule; split <;> exact ⟨rfl, rfl⟩

theorem foldl_schedule_effs : ∀ (l : List Nat) (st : MS V X R),
    (l.foldl schedule st).effs = st.effs ∧ (l.foldl schedule st).d = st.d
  | [], _ => ⟨rfl, rfl⟩
  | e :: l, st => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_schedule_effs l (schedule st e)
    obtain ⟨h3, h4⟩ := schedule_effs st e
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem si_schedule {st : MS V X R} (h : SI g st) (e : Nat) : SI g (schedule st e) :=
  si_effs g h (schedule_effs st e).2 (fun x r hr => by
    rw [(schedule_effs st e).1] at hr; exact ⟨r, hr, id, rfl, rfl, rfl, id⟩)

theorem si_markAll {st : MS V X R} (h : SI g st) (x : Sig) : SI g (markAll st x) := by
  unfold markAll
  obtain ⟨q1, q2⟩ := foldl_schedule_effs (affected st x) st
  exact si_effs g h q2 (fun e r hr => by rw [q1] at hr; exact ⟨r, hr, id, rfl, rfl, rfl, id⟩)

/-- Set (sec-set) from outside any reaction keeps the invariant. -/
theorem si_wr (hg : g.x.Acyclic) (hF : Frag g) {st : MS V X R} (hs : Good g st) (h : SI g st) (i : Nat) (v : V) :
    SI g (wr g false st i v) := by
  have hi := (dreach_inv g.x hg hs.1).1
  unfold wr
  split
  · exact h
  · rw [hF.server]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : SI g (ensureBatch st) := by
      unfold ensureBatch; split
      · exact h
      · exact si_effs g h rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
    have he : (ensureBatch st).d = st.d := by unfold ensureBatch; split <;> rfl
    have h2 : SI g ({ ensureBatch st with d := setS g.x i v (ensureBatch st).d, bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] } : MS V X R) := by
      have := si_d g h1 (d' := setS g.x i v (ensureBatch st).d) (by rw [he]; exact setS_vs g hi i v)
        (by rw [he]; rcases setS_cases g.x i v st.d with hh | ⟨_, hh⟩ <;> rw [hh] <;> exact h.1.1)
        (fun j hj => by rw [he] at hj ⊢; rcases setS_cases g.x i v st.d with hh | ⟨_, hh⟩ <;> rw [hh] <;> exact hj)
      exact si_effs g this rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
    exact si_markAll g h2 _

theorem get_val (s : Sig) (d : DS V X R) : (get g.x s d).2 = (get g.x s d).1.cur s := by
  cases s <;> rfl

theorem get_vs (hg : g.x.Acyclic) {d : DS V X R} (hd : DReach g.x d) (s : Sig) : VerStep d (get g.x s d).1 := by
  cases s with
  | src i => exact VerStep.refl (curVer_le (dreach_inv g.x hg hd).1)
  | der j => exact (upd_ok g.x hg j d (dreach_inv g.x hg hd).1).mono.vs

theorem get_fresh (hg : g.x.Acyclic) {d : DS V X R} (hd : DReach g.x d) (s : Sig) : fresh (get g.x s d).1 s := by
  cases s with
  | src i => simp [fresh]
  | der j => exact (upd_ok g.x hg j d (dreach_inv g.x hg hd).1).fresh

/-- A tracked Get made by a run of the fragment (sec-get, step 4 and AddDependency): the derived is
  brought up to date and the read is recorded in the run in progress; no listener writes. -/
theorem readE_tracked (hF : Frag g) {st : MS V X R} (hlw : st.d.lw = []) {f : Fr V X} {fs : List (Fr V X)}
    (hstk : st.stk = f :: fs) (s : Sig) :
    readE g true s st = (({ st with d := { (get g.x s st.d).1 with lw := [] }, stk := { f with acc := recordX f.acc s ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 } :: fs } : MS V X R), (get g.x s st.d).2) := by
  have hl : (get g.x s st.d).1.lw = [] := by rw [get_lw g.x hF.listenD, hlw]
  simp only [readE, recordTop, hstk, ↓reduceIte, drainD]
  rw [hl, wrList_nil]

/-- An untracked Get from outside any reaction. -/
theorem readE_untracked (hF : Frag g) {st : MS V X R} (hlw : st.d.lw = []) (s : Sig) :
    (readE g false s st).1 = ({ st with d := { (get g.x s st.d).1 with lw := [] } } : MS V X R) := by
  have hl : (get g.x s st.d).1.lw = [] := by rw [get_lw g.x hF.listenD, hlw]
  simp only [readE, Bool.false_eq_true, ↓reduceIte, drainD]
  rw [hl, wrList_nil]

theorem checkDepsE_vs (hg : g.x.Acyclic) (hF : Frag g) (l : List (Dep (Except X V))) :
    ∀ (d : DS V X R), DReach g.x d → VerStep d (checkDepsE g l d).2 ∧ (checkDepsE g l d).2.lw = d.lw ∧
      ∀ j, (checkDepsE g l d).2.asg j = true → d.asg j = true := by
  induction l with
  | nil => intro d hd; exact ⟨VerStep.refl (curVer_le (dreach_inv g.x hg hd).1), rfl, fun _ h => h⟩
  | cons dp rest ih =>
    intro d hd
    unfold checkDepsE
    split
    · split
      · exact ih d hd
      · exact ⟨VerStep.refl (curVer_le (dreach_inv g.x hg hd).1), rfl, fun _ h => h⟩
    · rename_i j _
      have hu := upd_ok g.x hg j d (dreach_inv g.x hg hd).1
      have hlu : (upd g.x j d).lw = d.lw := upd_lw g.x hF.listenD j d
      have hd' : DReach g.x (upd g.x j d) := DReach.get (.der j) hd
      dsimp only
      split
      · obtain ⟨a, b, c⟩ := ih _ hd'
        exact ⟨hu.mono.vs.trans a, b.trans hlu, fun j hj => hu.mono.asgF j (c j hj)⟩
      · exact ⟨hu.mono.vs, hlu, hu.mono.asgF⟩

/-- IsDirty of an effect (sec-isdirty) keeps the invariant. -/
theorem isDirtyE_si (hg : g.x.Acyclic) (hF : Frag g) {st : MS V X R} (hs : Good g st) (h : SI g st) (e : Nat) :
    SI g (isDirtyE g e st).2 := by
  unfold isDirtyE
  split
  · split
    · exact h
    · rename_i r _ _
      obtain ⟨hv, hlw, hasg⟩ := checkDepsE_vs g hg hF r.deps st.d hs.1
      have hl2 : (checkDepsE g r.deps st.d).2.lw = [] := hlw.trans h.1.1
      simp only [drainD, hl2, wrList_nil]
      exact si_d g h (hv.trans (verStep_lw (curVer_le (dreach_inv g.x hg (checkDepsE_ok g hg r.deps st.d hs.1).1).1))) rfl
        (fun j hj => by cases hc : (checkDepsE g r.deps st.d).2.asg j <;> simp_all)
  · exact h

/-- RunTeardown of an effect with no teardown does nothing. -/
theorem teardownE_id {st : MS V X R} (h : SI g st) (e : Nat) : teardownE g e st = st := by
  unfold teardownE
  split
  · rename_i r hr
    rw [(h.2 e r hr).2.1]
  · rfl

theorem si_clearKids {st : MS V X R} (h : SI g st) (e : Nat) : SI g (clearKids e st) := by
  unfold clearKids
  split
  · rename_i r hr
    exact si_oset g h hr (r' := { r with kids := [] }) (fun _ => rfl) rfl rfl rfl id _ rfl rfl
  · exact h

theorem si_abortE (hF : Frag g) {st : MS V X R} (h : SI g st) (why : Why) (e : Nat) : SI g (abortE g why e st) := by
  unfold abortE
  split
  · rename_i r hr
    split
    · dsimp only
      rw [hF.listenE, wrList_nil]
      exact si_oset g h hr (r' := { r with req := false }) id rfl rfl rfl id _ rfl rfl
    · exact h
  · exact h

theorem si_startRun (hF : Frag g) {st : MS V X R} (h : SI g st) (e : Nat) : SI g (startRun g e st) := by
  have h1 := si_abortE g hF h .rerun e
  unfold startRun
  dsimp only
  split
  · rename_i r hr
    exact si_oset g h1 hr (r' := { r with forced := false, runs := r.runs + 1 }) id rfl rfl rfl id _ rfl rfl
  · exact h1

theorem startRun_shape (hF : Frag g) {st : MS V X R} {e : Nat} {r : ER V X} (hr : st.effs e = some r) :
    ∃ r', (startRun g e st).effs e = some r' ∧ r'.t = r.t ∧ (startRun g e st).stk = ⟨e, [], [], false⟩ :: st.stk ∧
      (startRun g e st).d = st.d := by
  cases hq : r.req
  · refine ⟨{ r with forced := false, runs := r.runs + 1 }, ?_, rfl, ?_, ?_⟩ <;>
      simp [startRun, abortE, hr, hq, oset]
  · refine ⟨{ r with req := false, forced := false, runs := r.runs + 1 }, ?_, rfl, ?_, ?_⟩ <;>
      simp [startRun, abortE, hr, hq, oset, hF.listenE, wrList_nil]

/-- The end of a run of a read-only function (step 7 of sec-updatereaction): its reads are
  committed as its dependencies (CommitDependencies), which are those of its function. -/
theorem commitRun_si (hg : g.x.Acyclic) {st : MS V X R} (hs : Good g st) (h : SI g st) {f : Fr V X} (hstk : st.stk = [f])
    {r : ER V X} (hr : st.effs f.e = some r) (hp : Path (g.prog r.t) (.done none) f.acc) (hrec : RecOK st.d f.acc) :
    SI g (commitRun g none st) ∧ (commitRun g none st).stk = [] := by
  have hi := (dreach_inv g.x hg hs.1).1
  unfold commitRun
  rw [hstk]
  dsimp only
  have hpw : passW g f st [] = [] := rfl
  rw [hpw]
  simp only [hr]
  split
  · refine ⟨si_effs g h rfl (fun x q hq => ⟨q, hq, id, rfl, rfl, rfl, id⟩), rfl⟩
  · have hvr : VR st.d f.acc := fun dp hdp => by
      obtain ⟨_, h2, h3⟩ := hrec dp hdp
      exact ⟨h3 ▸ curVer_le hi dp.sig, fun _ => h2⟩
    have hk := (h.2 f.e r hr).1
    let r' : ER V X := { r with deps := f.acc, ran := true, td := none, req := f.rq, forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) }
    have h1 : SI g ({ st with stk := [], held := st.held.filter (fun x => x ≠ f.e), effs := oset st.effs f.e r', ev := st.ev ++ [MEv.stop f.e false f.rq] } : MS V X R) := by
      refine ⟨h.1, fun x q hq => ?_⟩
      simp only [oset] at hq
      split at hq
      · rename_i hxe; subst hxe; cases hq
        exact ⟨hk, rfl, hvr, fun _ => path_done_rep hp⟩
      · exact h.2 x q hq
    refine ⟨?_, ?_⟩
    · split
      · exact si_schedule g h1 _
      · exact h1
    · split
      · unfold schedule; split <;> rfl
      · rfl

theorem si_create {st : MS V X R} (h : SI g st) (t : Nat) : SI g (create t st) := by
  refine ⟨h.1, fun e r hr => ?_⟩
  simp only [create, oset] at hr
  split at hr
  · cases hr; exact ⟨rfl, rfl, by simp [VR], by simp⟩
  · exact h.2 e r hr

theorem si_markDead {st : MS V X R} (h : SI g st) (e : Nat) : SI g (markDead e st) := by
  have h1 : SI g (unlink e st) := by
    unfold unlink
    split
    · rename_i r hr
      split
      · rename_i p _
        split
        · rename_i rp hrp
          exact si_oset g h hrp (r' := { rp with kids := rp.kids.filter (fun x => x ≠ e) })
            (fun hk => by simp [hk]) rfl rfl rfl id _ rfl rfl
        · exact h
      · exact h
    · exact h
  unfold markDead kill
  split
  · rename_i r hr
    exact si_oset g h1 hr (r' := { r with dead := true }) id rfl rfl rfl id _ rfl rfl
  · exact h1

theorem tracksTop_frag (hF : Frag g) {st : MS V X R} {f : Fr V X} {fs : List (Fr V X)} (hstk : st.stk = f :: fs)
    {r : ER V X} (hr : st.effs f.e = some r) : tracksTop g st = true := by
  unfold tracksTop
  rw [hstk]
  dsimp only
  rw [hr]
  have := hF.notRoot r.t
  cases hk : g.kind r.t <;> simp_all

/-! ### Every task of the fragment -/

/-- The tasks of the fragment, from states where no run is in progress, but for the rest of a run of
  a read-only function, which is the only run in progress and has reached the continuation `p`. (sec-updatereaction, sec-createeffect, sec-destroyeffect, sec-flush) -/
def TaskOK : Task V X → MS V X R → Prop
  | .exec p, st => RO p ∧ ∃ f, st.stk = [f] ∧ ∃ r, st.effs f.e = some r ∧ Path (g.prog r.t) p f.acc ∧ RecOK st.d f.acc
  | .destroyKids cs, st => cs = [] ∧ st.stk = []
  | _, st => st.stk = []

/-- A tracked read of a run of the fragment: the state after it is well formed, keeps the invariant,
  and the run goes on along its function (sec-get, sec-adddependency). -/
theorem read_step (hg : g.x.Acyclic) (hF : Frag g) {st : MS V X R} (hs : Good g st) (h : SI g st)
    {s : Sig} {k : Except X V → EP V X} (hro : RO (EP.read s k)) {f : Fr V X} (hstk : st.stk = [f]) {r : ER V X}
    (hr : st.effs f.e = some r) (hp : Path (g.prog r.t) (.read s k) f.acc) (hrec : RecOK st.d f.acc) :
    Good g ({ st with d := { (get g.x s st.d).1 with lw := [] }, stk := { f with acc := recordX f.acc s ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 } :: [] } : MS V X R) ∧
    SI g ({ st with d := { (get g.x s st.d).1 with lw := [] }, stk := { f with acc := recordX f.acc s ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 } :: [] } : MS V X R) ∧
    TaskOK g (.exec (k (get g.x s st.d).2)) ({ st with d := { (get g.x s st.d).1 with lw := [] }, stk := { f with acc := recordX f.acc s ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 } :: [] } : MS V X R) := by
  have hgd : Good g ({ st with d := { (get g.x s st.d).1 with lw := [] }, stk := { f with acc := recordX f.acc s ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 } :: [] } : MS V X R) := by
    have := (readE_keep g hg hs true s).good
    rw [readE_tracked g hF h.1.1 hstk s] at this
    exact this
  have hvs : VerStep st.d { (get g.x s st.d).1 with lw := [] } :=
    (get_vs g hg hs.1 s).trans (verStep_lw (curVer_le (dreach_inv g.x hg (DReach.get s hs.1)).1))
  have hlw : ({ (get g.x s st.d).1 with lw := [] } : DS V X R).lw = [] := rfl
  have hasg : ∀ j, st.d.asg j = false → ({ (get g.x s st.d).1 with lw := [] } : DS V X R).asg j = false := by
    intro j hj
    cases s with
    | src i => exact hj
    | der m =>
      show (upd g.x m st.d).asg j = false
      cases hc : (upd g.x m st.d).asg j
      · rfl
      · have := (upd_ok g.x hg m st.d (dreach_inv g.x hg hs.1).1).mono.asgF j hc; rw [hj] at this; cases this
  have hsi := si_effs g (si_d g h hvs hlw hasg) (st' := ({ st with d := { (get g.x s st.d).1 with lw := [] }, stk := { f with acc := recordX f.acc s ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 } :: [] } : MS V X R))
    rfl (fun x q hq => ⟨q, hq, id, rfl, rfl, rfl, id⟩)
  have hF0 : Frame st.d { (get g.x s st.d).1 with lw := [] } := (get_frame g hg hs.1 s).trans (frame_lw _)
  have hfr : fresh (get g.x s st.d).1 s := get_fresh g hg hs.1 s
  refine ⟨hgd, hsi, hro _, _, rfl, r, hr, Path.read hp (fun y hy => ?_), fun dp hdp => ?_⟩
  · obtain ⟨d0, hd0, hd0s, hd0v⟩ := lookup_mem hy
    obtain ⟨hf0, hc0, _⟩ := hrec d0 hd0
    rw [hd0s] at hf0 hc0
    rw [← hd0v, ← hc0, get_val g s st.d]
    exact (frame_cur (get_frame g hg hs.1 s) hf0).1.symm
  · rcases mem_recordX hdp with hdp | hdp
    · exact (RecOK.frame hrec hF0) dp hdp
    · subst hdp
      exact ⟨fresh_frame (frame_lw _) _ hfr, (get_val g s st.d).symm, rfl⟩

theorem exc_in {n : Nat} (hg : g.x.Acyclic) {t : Task V X} {st : MS V X R} (hs : Good g st)
    (h : (go g n t st).exc = false) : st.exc = false := by
  cases hx : st.exc
  · rfl
  · have := (go_post g hg n t hs).1.exc hx; rw [this] at h; cases h

/-- **The invariant of the fragment is kept by every task** that returns normally, and no run is
  left in progress. -/
theorem go_si (hg : g.x.Acyclic) (hF : Frag g) (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → SI g st →
    TaskOK g t st → (go g n t st).exc = false → SI g (go g n t st) ∧ (go g n t st).stk = [] := by
  induction n with
  | zero => intro t st _ _ _ hx; rw [go] at hx; cases hx
  | succ n ih =>
    intro t st hs h ht hx
    cases t with
    | runE e =>
      have hstk : st.stk = [] := ht
      rw [go] at hx ⊢
      split
      · exact ⟨h, hstk⟩
      · rename_i r hr
        rw [hr] at hx
        simp only at hx
        split
        · exact ⟨h, hstk⟩
        · rename_i hd
          rw [ite_eq_right hd] at hx
          have hk : r.kids = [] := (h.2 e r hr).1
          rw [hk] at hx ⊢
          have k0 := clearKids_keep g hs e
          have s0 := si_clearKids g h e
          have p1 := (go_post g hg n (.destroyKids []) k0.good).1
          have hstk0 : (clearKids e st).stk = [] := by unfold clearKids; split <;> exact hstk
          have k2 := teardownE_keep g p1.good e
          have hx1 : (go g n (.destroyKids []) (clearKids e st)).exc = false := by
            cases hx1 : (go g n (.destroyKids []) (clearKids e st)).exc
            · rfl
            · exfalso
              have hc : (teardownE g e (go g n (.destroyKids []) (clearKids e st))).exc = true := by rw [k2.exc, hx1]
              rw [ite_eq_left (by simp [hc])] at hx
              rw [hc] at hx; cases hx
          have q1 := ih (.destroyKids []) _ k0.good s0 ⟨rfl, hstk0⟩ hx1
          have htd := teardownE_id g q1.1 e
          rw [htd] at hx
          dsimp only
          rw [htd]
          split
          · exact q1
          · rename_i hc
            rw [ite_eq_right hc] at hx
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
            obtain ⟨r1, hr1, _⟩ := live_some hc.2
            have ht1 : r1.t = r.t := by
              obtain ⟨r2, hr2, ht2, _⟩ := (k0.effs.trans p1.effs) e r hr
              rw [hr1] at hr2; cases hr2; exact ht2
            obtain ⟨r', hr', ht', hstk', _⟩ := startRun_shape g hF hr1
            have hgs : Good g (startRun g e (go g n (.destroyKids []) (clearKids e st))) :=
              (startRun_ok g hg p1.good hc.2 (gi_all g p1.good (E := e :: List.range (go g n (.destroyKids []) (clearKids e st)).next)
                (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))).1.good
            exact ih (.exec (g.prog r.t)) _ hgs (si_startRun g hF q1.1 e) ⟨hF.ro r.t, ⟨e, [], [], false⟩,
              by rw [hstk', q1.2], r', hr', by rw [ht', ht1]; exact Path.start, fun dp hdp => by cases hdp⟩ hx
    | exec p =>
      obtain ⟨hro, f, hstk, r, hr, hp, hrec⟩ := ht
      cases p with
      | done td =>
        have htd : td = none := hro
        subst htd
        rw [go] at hx ⊢
        exact commitRun_si g hg hs h hstk hr hp hrec
      | read s k =>
        rw [go] at hx ⊢
        rw [tracksTop_frag g hF hstk hr] at hx ⊢
        rw [readE_tracked g hF h.1.1 hstk s] at hx ⊢
        dsimp only at hx ⊢
        obtain ⟨hgd, hsi, hok⟩ := read_step g hg hF hs h hro hstk hr hp hrec
        exact ih _ _ hgd hsi hok hx
      | _ => exact absurd hro id
    | spawn t =>
      have hstk : st.stk = [] := ht
      rw [go] at hx ⊢
      rw [hF.server] at hx ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
      have htop : topEff st = none := by simp [topEff, hstk]
      rw [htop] at hx ⊢
      have sc := si_create g h t
      have pc := (create_ok g hs hF.server (gi_all g hs (E := List.range st.next) (fun x hx => List.mem_range.mpr hx)) t).1
      have hstkc : (create t st).stk = [] := hstk
      cases hkd : g.kind t with
      | root => exact absurd hkd (hF.notRoot t)
      | user =>
        simp only [hkd] at hx ⊢
        show SI g (schedule (ensureBatch (create t st)) st.next) ∧ (schedule (ensureBatch (create t st)) st.next).stk = []
        have : SI g (ensureBatch (create t st)) := by
          unfold ensureBatch; split
          · exact sc
          · exact si_effs g sc rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
        refine ⟨si_schedule g this _, ?_⟩
        unfold schedule ensureBatch; split <;> split <;> exact hstkc
      | sync =>
        simp only [hkd] at hx ⊢
        obtain ⟨rc, hrc, hrct, _⟩ := create_new t st
        obtain ⟨r', hr', ht', hstk', _⟩ := startRun_shape g hF hrc
        have hgs : Good g (startRun g st.next (create t st)) :=
          (startRun_ok g hg pc.good (create_ok g hs hF.server (gi_all g hs (E := List.range st.next)
            (fun x hx => List.mem_range.mpr hx)) t).2.2.1 (gi_all g pc.good (E := st.next :: List.range (create t st).next)
            (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))).1.good
        by_cases hx3 : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = true
        · exfalso
          rw [ite_eq_left hx3] at hx
          have := (go_post g hg n (.destroyE st.next) (go_post g hg n (.exec (g.prog t)) hgs).1.good).1.exc hx3
          rw [this] at hx; cases hx
        · rw [ite_eq_right hx3] at hx ⊢
          have hx4 : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = false := by simpa using hx3
          exact ih (.exec (g.prog t)) _ hgs (si_startRun g hF sc _) ⟨hF.ro t, ⟨st.next, [], [], false⟩, by rw [hstk', hstkc], r', hr',
            by rw [ht', hrct]; exact Path.start, fun dp hdp => by cases hdp⟩ hx4
    | destroyE e =>
      have hstk : st.stk = [] := ht
      rw [go] at hx ⊢
      split
      · exact ⟨h, hstk⟩
      · rename_i r hr
        rw [hr] at hx
        simp only at hx
        split
        · exact ⟨h, hstk⟩
        · rename_i hd
          rw [ite_eq_right hd] at hx
          have hk : r.kids = [] := (h.2 e r hr).1
          rw [hk] at hx ⊢
          have k0 := clearKids_keep g hs e
          have s0 := si_clearKids g h e
          have hstk0 : (clearKids e st).stk = [] := by unfold clearKids; split <;> exact hstk
          have p1 := (go_post g hg n (.destroyKids []) k0.good).1
          have hx1 : (go g n (.destroyKids []) (clearKids e st)).exc = false := by
            cases hx1 : (go g n (.destroyKids []) (clearKids e st)).exc
            · rfl
            · exfalso
              have k2 := teardownE_keep g p1.good e
              have k3 := markDead_keep g hg k2.good e
              have : (markDead e (teardownE g e (go g n (.destroyKids []) (clearKids e st)))).exc = true := by
                rw [k3.exc, k2.exc, hx1]
              rw [this] at hx; cases hx
          have q1 := ih (.destroyKids []) _ k0.good s0 ⟨rfl, hstk0⟩ hx1
          dsimp only
          rw [teardownE_id g q1.1 e]
          refine ⟨si_markDead g q1.1 e, ?_⟩
          have := (markDead_keep g hg (p1.good) e).stk
          rw [q1.2] at this; simpa using this
    | destroyKids cs =>
      obtain ⟨hcs, hstk⟩ := ht
      subst hcs
      rw [go]
      exact ⟨h, hstk⟩
    | flush =>
      have hstk : st.stk = [] := ht
      rw [go] at hx ⊢
      rw [hF.server] at hx ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
      split
      · exact ⟨h, hstk⟩
      · split
        · exact ⟨si_effs g h rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩), hstk⟩
        · rename_i hxe hsc
          rw [ite_eq_right hxe, ite_eq_right hsc] at hx
          split
          · rename_i hl; rw [ite_eq_left hl] at hx; cases hx
          · rename_i hl
            rw [ite_eq_right hl] at hx
            have hle : st.count ≤ g.limit := by omega
            have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
            have s0 : SI g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
              si_effs g h rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
            have p1 := (go_post g hg n .round q0.1.good).1
            have hx1 := exc_in g hg p1.good hx
            have q1 := ih .round _ q0.1.good s0 hstk hx1
            exact ih .flush _ p1.good q1.1 q1.2 hx
    | round =>
      have hstk : st.stk = [] := ht
      rw [go] at hx ⊢
      split
      · exact ⟨h, hstk⟩
      · rename_i hxe
        rw [ite_eq_right hxe] at hx
        split
        · exact ⟨h, hstk⟩
        · exact ⟨si_effs g h rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩), hstk⟩
        · rename_i e es fs hf
          rw [hf] at hx
          simp only at hx ⊢
          have hs1 := good_frames g hs (es :: fs)
          have h1 : SI g ({ st with frames := es :: fs } : MS V X R) := si_effs g h rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
          split
          · rename_i hl
            rw [ite_eq_left hl] at hx
            have kd := (isDirtyE_ok g hg hs1 e).1
            have sd := isDirtyE_si g hg hF hs1 h1 e
            have hstkd : (isDirtyE g e { st with frames := es :: fs }).2.stk = [] := by
              have h0 : ({ st with frames := es :: fs } : MS V X R).stk.map Fr.e = [] := by
                show st.stk.map Fr.e = []; rw [hstk]; rfl
              exact List.map_eq_nil_iff.mp (kd.stk.trans h0)
            split
            · rename_i hdirty
              rw [ite_eq_left hdirty] at hx
              have p2 := (go_post g hg n (.runE e) kd.good).1
              have hx2 := exc_in g hg p2.good hx
              have q2 := ih (.runE e) _ kd.good sd hstkd hx2
              exact ih .round _ p2.good q2.1 q2.2 hx
            · rename_i hdirty
              rw [ite_eq_right hdirty] at hx
              exact ih .round _ kd.good sd hstkd hx
          · rename_i hl
            rw [ite_eq_right hl] at hx
            exact ih .round _ hs1 h1 hstk hx

/-! ### Which effects exist -/

/-- The live effects, the next number and the values of the sources are unchanged. (sec-createeffect, sec-destroyeffect, sec-set) -/
def LK (st st' : MS V X R) : Prop := st'.next = st.next ∧ (∀ x, st'.live x = st.live x) ∧ st'.d.sval = st.d.sval

theorem LK.refl (st : MS V X R) : LK st st := ⟨rfl, fun _ => rfl, rfl⟩

theorem LK.trans {a b c : MS V X R} (h1 : LK a b) (h2 : LK b c) : LK a c :=
  ⟨h2.1.trans h1.1, fun x => (h2.2.1 x).trans (h1.2.1 x), h2.2.2.trans h1.2.2⟩

theorem lk_effs {st st' : MS V X R} (hn : st'.next = st.next) (he : ∀ x, (st'.effs x).map ER.dead = (st.effs x).map ER.dead)
    (hd : st'.d.sval = st.d.sval) : LK st st' := by
  refine ⟨hn, fun x => ?_, hd⟩
  have := he x
  unfold MS.live
  cases h1 : st'.effs x <;> cases h2 : st.effs x <;> simp_all

theorem lk_oset {st S : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r) (hd : r'.dead = r.dead)
    (hn : S.next = st.next) (hS : S.effs = oset st.effs a r') (hdd : S.d = st.d) : LK st S := by
  refine lk_effs hn (fun x => ?_) (by rw [hdd])
  rw [hS]; simp only [oset]
  split
  · rename_i h; subst h; rw [ha]; simp [hd]
  · rfl

theorem lk_same {st S : MS V X R} (hn : S.next = st.next) (hS : S.effs = st.effs) (hd : S.d.sval = st.d.sval) : LK st S :=
  lk_effs hn (fun x => by rw [hS]) hd

theorem lk_schedule (st : MS V X R) (e : Nat) : LK st (schedule st e) := by
  unfold schedule; split
  · exact LK.refl st
  · exact lk_same rfl rfl rfl

theorem lk_startRun (hF : Frag g) (st : MS V X R) (e : Nat) : LK st (startRun g e st) := by
  have h1 : LK st (abortE g .rerun e st) := by
    unfold abortE
    split
    · rename_i r hr
      split
      · dsimp only; rw [hF.listenE, wrList_nil]
        exact lk_oset hr (r' := { r with req := false }) rfl rfl rfl rfl
      · exact LK.refl st
    · exact LK.refl st
  refine h1.trans ?_
  unfold startRun
  dsimp only
  split
  · rename_i r hr; exact lk_oset hr (r' := { r with forced := false, runs := r.runs + 1 }) rfl rfl rfl rfl
  · exact LK.refl _

theorem lk_commitRun (st : MS V X R) : LK st (commitRun g none st) := by
  unfold commitRun
  split
  · exact LK.refl st
  · rename_i f fs hstk
    dsimp only
    split
    · exact lk_same rfl rfl rfl
    · rename_i r hr
      split
      · exact lk_same rfl rfl rfl
      · rename_i hd
        have h1 : LK st ({ st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e), effs := oset st.effs f.e { r with deps := f.acc, ran := true, td := none, req := f.rq, forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) }, ev := st.ev ++ [MEv.stop f.e false f.rq] } : MS V X R) :=
          lk_oset hr (r' := { r with deps := f.acc, ran := true, td := none, req := f.rq, forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) }) rfl rfl rfl rfl
        split
        · exact h1.trans (lk_schedule _ _)
        · exact h1

theorem foldl_schedule_next : ∀ (l : List Nat) (st : MS V X R), (l.foldl schedule st).next = st.next
  | [], _ => rfl
  | e :: l, st => by
    simp only [List.foldl_cons]
    rw [foldl_schedule_next l (schedule st e)]
    unfold schedule; split <;> rfl

theorem lk_isDirtyE (hg : g.x.Acyclic) (hF : Frag g) {st : MS V X R} (hs : Good g st) (h : SI g st) (e : Nat) :
    LK st (isDirtyE g e st).2 := by
  unfold isDirtyE
  split
  · split
    · exact LK.refl st
    · rename_i r _ _
      obtain ⟨_, hlw, _⟩ := checkDepsE_vs g hg hF r.deps st.d hs.1
      have hl2 : (checkDepsE g r.deps st.d).2.lw = [] := hlw.trans h.1.1
      simp only [drainD, hl2, wrList_nil]
      exact lk_same rfl rfl (checkDepsE_ok g hg r.deps st.d hs.1).2.1.sval
  · exact LK.refl st

theorem live_create (t : Nat) (st : MS V X R) : (create t st).live st.next = true := by
  simp [MS.live, create, oset]

theorem lk_create_ne (t : Nat) (st : MS V X R) (x : Nat) (hx : x ≠ st.next) : (create t st).live x = st.live x := by
  unfold MS.live; rw [create_effs t st x hx]

theorem markDead_live {st : MS V X R} (e : Nat) : (∀ x, x ≠ e → (markDead e st).live x = st.live x) ∧
    (markDead e st).live e = false ∧ (markDead e st).next = st.next ∧ (markDead e st).d.sval = st.d.sval := by
  have h1 : LK st (unlink e st) := by
    unfold unlink
    split
    · rename_i r hr
      split
      · rename_i p _
        split
        · rename_i rp hrp
          exact lk_oset hrp (r' := { rp with kids := rp.kids.filter (fun x => x ≠ e) }) rfl rfl rfl rfl
        · exact LK.refl st
      · exact LK.refl st
    · exact LK.refl st
  unfold markDead kill
  split
  · rename_i r hr
    refine ⟨fun x hx => ?_, by simp [MS.live, oset], h1.1, h1.2.2⟩
    rw [← h1.2.1 x]; simp [MS.live, oset, hx]
  · rename_i hn
    refine ⟨fun x _ => h1.2.1 x, by simp [MS.live, hn], h1.1, h1.2.2⟩

/-- Which effects a task leaves live: CreateEffect adds one live effect with the next number,
  DestroyEffect destroys its effect, and every other task of the fragment destroys nothing. (sec-createeffect, sec-destroyeffect) -/
def LR : Task V X → MS V X R → MS V X R → Prop
  | .spawn t, st, st' => st'.next = st.next + 1 ∧ (∀ x, x ≠ st.next → st'.live x = st.live x) ∧ st'.live st.next = true ∧
      st'.d.sval = st.d.sval ∧ ∃ r, st'.effs st.next = some r ∧ r.t = t
  | .destroyE e, st, st' => st'.next = st.next ∧ (∀ x, x ≠ e → st'.live x = st.live x) ∧ st'.live e = false ∧
      st'.d.sval = st.d.sval
  | _, st, st' => LK st st'

theorem go_live (hg : g.x.Acyclic) (hF : Frag g) (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → SI g st →
    TaskOK g t st → (go g n t st).exc = false → LR t st (go g n t st) := by
  induction n with
  | zero => intro t st _ _ _ hx; rw [go] at hx; cases hx
  | succ n ih =>
    intro t st hs h ht hx
    cases t with
    | runE e =>
      have hstk : st.stk = [] := ht
      show LK st _
      rw [go] at hx ⊢
      split
      · exact LK.refl st
      · rename_i r hr
        rw [hr] at hx
        simp only at hx
        split
        · exact LK.refl st
        · rename_i hd
          rw [ite_eq_right hd] at hx
          have hk : r.kids = [] := (h.2 e r hr).1
          rw [hk] at hx ⊢
          have k0 := clearKids_keep g hs e
          have s0 := si_clearKids g h e
          have l0 : LK st (clearKids e st) := by
            unfold clearKids; split
            · rename_i r0 hr0; exact lk_oset hr0 (r' := { r0 with kids := [] }) rfl rfl rfl rfl
            · exact LK.refl st
          have p1 := (go_post g hg n (.destroyKids []) k0.good).1
          have hstk0 : (clearKids e st).stk = [] := by unfold clearKids; split <;> exact hstk
          have k2 := teardownE_keep g p1.good e
          have hx1 : (go g n (.destroyKids []) (clearKids e st)).exc = false := by
            cases hx1 : (go g n (.destroyKids []) (clearKids e st)).exc
            · rfl
            · exfalso
              have hc : (teardownE g e (go g n (.destroyKids []) (clearKids e st))).exc = true := by rw [k2.exc, hx1]
              rw [ite_eq_left (by simp [hc])] at hx
              rw [hc] at hx; cases hx
          have q1 := go_si g hg hF n (.destroyKids []) _ k0.good s0 ⟨rfl, hstk0⟩ hx1
          have l1 : LK st (go g n (.destroyKids []) (clearKids e st)) := l0.trans (ih (.destroyKids []) _ k0.good s0 ⟨rfl, hstk0⟩ hx1)
          have htd := teardownE_id g q1.1 e
          rw [htd] at hx
          dsimp only
          rw [htd]
          split
          · exact l1
          · rename_i hc
            rw [ite_eq_right hc] at hx
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
            obtain ⟨r1, hr1, _⟩ := live_some hc.2
            have ht1 : r1.t = r.t := by
              obtain ⟨r2, hr2, ht2, _⟩ := (k0.effs.trans p1.effs) e r hr
              rw [hr1] at hr2; cases hr2; exact ht2
            obtain ⟨r', hr', ht', hstk', _⟩ := startRun_shape g hF hr1
            have hgs : Good g (startRun g e (go g n (.destroyKids []) (clearKids e st))) :=
              (startRun_ok g hg p1.good hc.2 (gi_all g p1.good (E := e :: List.range (go g n (.destroyKids []) (clearKids e st)).next)
                (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))).1.good
            exact (l1.trans (lk_startRun g hF _ e)).trans (ih (.exec (g.prog r.t)) _ hgs (si_startRun g hF q1.1 e) ⟨hF.ro r.t, ⟨e, [], [], false⟩,
              by rw [hstk', q1.2], r', hr', by rw [ht', ht1]; exact Path.start, fun dp hdp => by cases hdp⟩ hx)
    | exec p =>
      show LK st _
      obtain ⟨hro, f, hstk, r, hr, hp, hrec⟩ := ht
      cases p with
      | done td =>
        have htd : td = none := hro
        subst htd
        rw [go]
        exact lk_commitRun g st
      | read s k =>
        rw [go] at hx ⊢
        rw [tracksTop_frag g hF hstk hr] at hx ⊢
        rw [readE_tracked g hF h.1.1 hstk s] at hx ⊢
        dsimp only at hx ⊢
        obtain ⟨hgd, hsi, hok⟩ := read_step g hg hF hs h hro hstk hr hp hrec
        have l2 : LK _ _ := ih _ _ hgd hsi hok hx
        refine LK.trans ?_ l2
        exact ⟨rfl, fun _ => rfl, (get_frame g hg hs.1 s).sval⟩
      | _ => exact absurd hro id
    | spawn t =>
      have hstk : st.stk = [] := ht
      show _ ∧ _ ∧ _ ∧ _ ∧ _
      rw [go] at hx ⊢
      rw [hF.server] at hx ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
      have htop : topEff st = none := by simp [topEff, hstk]
      rw [htop] at hx ⊢
      have sc := si_create g h t
      have pc := (create_ok g hs hF.server (gi_all g hs (E := List.range st.next) (fun x hx => List.mem_range.mpr hx)) t).1
      have hstkc : (create t st).stk = [] := hstk
      have hcn : (create t st).next = st.next + 1 := rfl
      cases hkd : g.kind t with
      | root => exact absurd hkd (hF.notRoot t)
      | user =>
        simp only [hkd] at hx ⊢
        have l1 : LK (create t st) (schedule (ensureBatch (create t st)) st.next) :=
          (show LK (create t st) (ensureBatch (create t st)) by unfold ensureBatch; split <;> exact lk_same rfl rfl rfl).trans
            (lk_schedule _ _)
        show (schedule (ensureBatch (create t st)) st.next).next = _ ∧ _ ∧ _ ∧ _ ∧ _
        obtain ⟨rc, hrc, hrct, _⟩ := create_new t st
        have he1 : (schedule (ensureBatch (create t st)) st.next).effs = (create t st).effs := by
          unfold schedule ensureBatch; split <;> split <;> rfl
        refine ⟨l1.1.trans hcn, fun x hx => (l1.2.1 x).trans (lk_create_ne t st x hx), (l1.2.1 _).trans (live_create t st), l1.2.2,
          rc, by show (schedule (ensureBatch (create t st)) st.next).effs st.next = some rc; rw [he1]; exact hrc, hrct⟩
      | sync =>
        simp only [hkd] at hx ⊢
        obtain ⟨rc, hrc, hrct, _⟩ := create_new t st
        obtain ⟨r', hr', ht', hstk', _⟩ := startRun_shape g hF hrc
        have hgs : Good g (startRun g st.next (create t st)) :=
          (startRun_ok g hg pc.good (create_ok g hs hF.server (gi_all g hs (E := List.range st.next)
            (fun x hx => List.mem_range.mpr hx)) t).2.2.1 (gi_all g pc.good (E := st.next :: List.range (create t st).next)
            (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))).1.good
        by_cases hx3 : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = true
        · exfalso
          rw [ite_eq_left hx3] at hx
          have := (go_post g hg n (.destroyE st.next) (go_post g hg n (.exec (g.prog t)) hgs).1.good).1.exc hx3
          rw [this] at hx; cases hx
        · rw [ite_eq_right hx3] at hx ⊢
          have hx4 : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = false := by simpa using hx3
          have l1 : LK (create t st) (go g n (.exec (g.prog t)) (startRun g st.next (create t st))) :=
            (lk_startRun g hF _ _).trans (ih (.exec (g.prog t)) _ hgs (si_startRun g hF sc _) ⟨hF.ro t, ⟨st.next, [], [], false⟩,
              by rw [hstk', hstkc], r', hr', by rw [ht', hrct]; exact Path.start, fun dp hdp => by cases hdp⟩ hx4)
          show (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).next = _ ∧ _ ∧ _ ∧ _ ∧ _
          obtain ⟨r2, hr2, ht2, _⟩ := (go_post g hg n (.exec (g.prog t)) hgs).1.effs st.next r' hr'
          refine ⟨l1.1.trans hcn, fun x hx => (l1.2.1 x).trans (lk_create_ne t st x hx), (l1.2.1 _).trans (live_create t st), l1.2.2,
            r2, hr2, by rw [ht2, ht', hrct]⟩
    | destroyE e =>
      have hstk : st.stk = [] := ht
      show _ ∧ _ ∧ _ ∧ _
      rw [go] at hx ⊢
      split
      · rename_i hn
        exact ⟨rfl, fun _ _ => rfl, by simp [MS.live, hn], rfl⟩
      · rename_i r hr
        rw [hr] at hx
        simp only at hx
        split
        · rename_i hd
          exact ⟨rfl, fun _ _ => rfl, by simp [MS.live, hr, hd], rfl⟩
        · rename_i hd
          rw [ite_eq_right hd] at hx
          have hk : r.kids = [] := (h.2 e r hr).1
          rw [hk] at hx ⊢
          have k0 := clearKids_keep g hs e
          have s0 := si_clearKids g h e
          have l0 : LK st (clearKids e st) := by
            unfold clearKids; split
            · rename_i r0 hr0; exact lk_oset hr0 (r' := { r0 with kids := [] }) rfl rfl rfl rfl
            · exact LK.refl st
          have hstk0 : (clearKids e st).stk = [] := by unfold clearKids; split <;> exact hstk
          have p1 := (go_post g hg n (.destroyKids []) k0.good).1
          have hx1 : (go g n (.destroyKids []) (clearKids e st)).exc = false := by
            cases hx1 : (go g n (.destroyKids []) (clearKids e st)).exc
            · rfl
            · exfalso
              have k2 := teardownE_keep g p1.good e
              have k3 := markDead_keep g hg k2.good e
              have : (markDead e (teardownE g e (go g n (.destroyKids []) (clearKids e st)))).exc = true := by
                rw [k3.exc, k2.exc, hx1]
              rw [this] at hx; cases hx
          have q1 := go_si g hg hF n (.destroyKids []) _ k0.good s0 ⟨rfl, hstk0⟩ hx1
          have l1 : LK st (go g n (.destroyKids []) (clearKids e st)) := l0.trans (ih (.destroyKids []) _ k0.good s0 ⟨rfl, hstk0⟩ hx1)
          dsimp only
          rw [teardownE_id g q1.1 e]
          obtain ⟨m1, m2, m3, m4⟩ := markDead_live (st := go g n (.destroyKids []) (clearKids e st)) e
          exact ⟨m3.trans l1.1, fun x hx => (m1 x hx).trans (l1.2.1 x), m2, m4.trans l1.2.2⟩
    | destroyKids cs =>
      obtain ⟨hcs, _⟩ := ht
      subst hcs
      show LK st _
      rw [go]
      exact LK.refl st
    | flush =>
      have hstk : st.stk = [] := ht
      show LK st _
      rw [go] at hx ⊢
      rw [hF.server] at hx ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
      split
      · exact LK.refl st
      · split
        · exact lk_same rfl rfl rfl
        · rename_i hxe hsc
          rw [ite_eq_right hxe, ite_eq_right hsc] at hx
          split
          · rename_i hl; rw [ite_eq_left hl] at hx; cases hx
          · rename_i hl
            rw [ite_eq_right hl] at hx
            have hle : st.count ≤ g.limit := by omega
            have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
            have s0 : SI g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
              si_effs g h rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
            have p1 := (go_post g hg n .round q0.1.good).1
            have hx1 := exc_in g hg p1.good hx
            have q1 := go_si g hg hF n .round _ q0.1.good s0 hstk hx1
            have l1 : LK st (go g n .round ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R)) :=
              (lk_same rfl rfl rfl).trans (ih .round _ q0.1.good s0 hstk hx1)
            exact l1.trans (ih .flush _ p1.good q1.1 q1.2 hx)
    | round =>
      have hstk : st.stk = [] := ht
      show LK st _
      rw [go] at hx ⊢
      split
      · exact LK.refl st
      · rename_i hxe
        rw [ite_eq_right hxe] at hx
        split
        · exact LK.refl st
        · exact lk_same rfl rfl rfl
        · rename_i e es fs hf
          rw [hf] at hx
          simp only at hx ⊢
          have hs1 := good_frames g hs (es :: fs)
          have h1 : SI g ({ st with frames := es :: fs } : MS V X R) := si_effs g h rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
          have l1 : LK st ({ st with frames := es :: fs } : MS V X R) := lk_same rfl rfl rfl
          split
          · rename_i hl
            rw [ite_eq_left hl] at hx
            have kd := (isDirtyE_ok g hg hs1 e).1
            have sd := isDirtyE_si g hg hF hs1 h1 e
            have ld := l1.trans (lk_isDirtyE g hg hF hs1 h1 e)
            have hstkd : (isDirtyE g e { st with frames := es :: fs }).2.stk = [] := by
              have h0 : ({ st with frames := es :: fs } : MS V X R).stk.map Fr.e = [] := by
                show st.stk.map Fr.e = []; rw [hstk]; rfl
              exact List.map_eq_nil_iff.mp (kd.stk.trans h0)
            split
            · rename_i hdirty
              rw [ite_eq_left hdirty] at hx
              have p2 := (go_post g hg n (.runE e) kd.good).1
              have hx2 := exc_in g hg p2.good hx
              have q2 := go_si g hg hF n (.runE e) _ kd.good sd hstkd hx2
              exact (ld.trans (ih (.runE e) _ kd.good sd hstkd hx2)).trans (ih .round _ p2.good q2.1 q2.2 hx)
            · rename_i hdirty
              rw [ite_eq_right hdirty] at hx
              exact ld.trans (ih .round _ kd.good sd hstkd hx)
          · rename_i hl
            rw [ite_eq_right hl] at hx
            exact l1.trans (ih .round _ hs1 h1 hstk hx)

/-! ### Reachable states of the fragment -/

/-- The states of the fragment reachable from an initial state by operations from outside any
  reaction that return normally: Set, Get, `flushSync()`, the creation of a top-level effect
  (`mount`) and its destruction (`unmount`). (sec-set, sec-get, sec-flush, sec-createeffect, sec-destroyeffect) -/
inductive FReach (g : MG V X R) : MS V X R → Prop
  | init (vals : Nat → V) : FReach g (MS.init vals)
  | set {st : MS V X R} (i : Nat) (v : V) : FReach g st → FReach g ((TopOp.set i v).run g st)
  | get {st : MS V X R} (s : Sig) : FReach g st → FReach g ((TopOp.get s).run g st)
  | flush {st : MS V X R} (fuel : Nat) : FReach g st → (go g fuel .flush st).exc = false →
      FReach g ((TopOp.flush fuel).run g st)
  | mount {st : MS V X R} (t fuel : Nat) : FReach g st → (go g fuel (.spawn t) st).exc = false →
      FReach g ((TopOp.mount t fuel).run g st)
  | destroy {st : MS V X R} (e fuel : Nat) : FReach g st → (go g fuel (.destroyE e) st).exc = false →
      FReach g ((TopOp.destroy e fuel).run g st)

theorem FReach.mreach {st : MS V X R} (h : FReach g st) : MReach g st := by
  induction h with
  | init vals => exact .init vals
  | set i v _ ih => exact .step _ ih
  | get s _ ih => exact .step _ ih
  | flush fuel _ _ ih => exact .step _ ih
  | mount t fuel _ _ ih => exact .step _ ih
  | destroy e fuel _ _ ih => exact .step _ ih

theorem settle_ok {S : MS V X R} (hx : S.exc = false) : settle S = { S with count := 0 } := by
  simp [settle, hx]

theorem si_init (vals : Nat → V) : SI g (MS.init vals : MS V X R) :=
  ⟨⟨rfl, fun _ => rfl⟩, fun e r hr => by simp [MS.init] at hr⟩

/-- **The invariant of the fragment holds in every reachable state**, and no effect is held. -/
theorem freach_si (hg : g.x.Acyclic) (hF : Frag g) {st : MS V X R} (h : FReach g st) : SI g st ∧ st.held = [] := by
  induction h with
  | init vals => exact ⟨si_init g vals, rfl⟩
  | set i v hr ih =>
    have hs := (mreach_inv g hg hr.mreach).1
    exact ⟨si_wr g hg hF hs ih.1 i v, by show (wr g false _ i v).held = []; rw [(wr_keep g hs false i v).held, ih.2]⟩
  | get s hr ih =>
    rename_i st
    have hs := (mreach_inv g hg hr.mreach).1
    have hl : (TopOp.get s).run g st = { st with d := { (get g.x s st.d).1 with lw := [] } } :=
      readE_untracked g hF ih.1.1.1 s
    refine ⟨?_, by rw [hl]; exact ih.2⟩
    rw [hl]
    refine si_d g ih.1 ((get_vs g hg hs.1 s).trans (verStep_lw (curVer_le (dreach_inv g.x hg (DReach.get s hs.1)).1))) rfl
      (fun j hj => ?_)
    cases s with
    | src i => exact hj
    | der m =>
      show (upd g.x m st.d).asg j = false
      cases hc : (upd g.x m st.d).asg j
      · rfl
      · have := (upd_ok g.x hg m st.d (dreach_inv g.x hg hs.1).1).mono.asgF j hc; rw [hj] at this; cases this
  | flush fuel hr hx ih =>
    rename_i st
    obtain ⟨hs, hstk, _⟩ := mreach_inv g hg hr.mreach
    have q := go_si g hg hF fuel .flush st hs ih.1 hstk hx
    have p := (go_post g hg fuel .flush hs).1
    refine ⟨?_, ?_⟩
    · show SI g (settle (go g fuel .flush st)); rw [settle_ok hx]
      exact si_effs g q.1 rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
    · show (settle (go g fuel .flush st)).held = []; rw [settle_ok hx]
      cases hh : (go g fuel .flush st).held with
      | nil => rfl
      | cons a l => have := p.held a (by rw [hh]; simp); rw [ih.2] at this; cases this
  | mount t fuel hr hx ih =>
    rename_i st
    obtain ⟨hs, hstk, _⟩ := mreach_inv g hg hr.mreach
    have q := go_si g hg hF fuel (.spawn t) st hs ih.1 hstk hx
    have p := (go_post g hg fuel (.spawn t) hs).1
    refine ⟨?_, ?_⟩
    · show SI g (settle (go g fuel (.spawn t) st)); rw [settle_ok hx]
      exact si_effs g q.1 rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
    · show (settle (go g fuel (.spawn t) st)).held = []; rw [settle_ok hx]
      cases hh : (go g fuel (.spawn t) st).held with
      | nil => rfl
      | cons a l => have := p.held a (by rw [hh]; simp); rw [ih.2] at this; cases this
  | destroy e fuel hr hx ih =>
    rename_i st
    obtain ⟨hs, hstk, _⟩ := mreach_inv g hg hr.mreach
    have q := go_si g hg hF fuel (.destroyE e) st hs ih.1 hstk hx
    have p := (go_post g hg fuel (.destroyE e) hs).1
    refine ⟨?_, ?_⟩
    · show SI g (settle (go g fuel (.destroyE e) st)); rw [settle_ok hx]
      exact si_effs g q.1 rfl (fun x r hr => ⟨r, hr, id, rfl, rfl, rfl, id⟩)
    · show (settle (go g fuel (.destroyE e) st)).held = []; rw [settle_ok hx]
      cases hh : (go g fuel (.destroyE e) st).held with
      | nil => rfl
      | cons a l => have := p.held a (by rw [hh]; simp); rw [ih.2] at this; cases this

/-- **No lost updates, with values** (req reactivity.inv.no-lost-updates, req batch.inv.flush-completeness,
  sec-commitdependencies). In every reachable state of the fragment, after `flushSync()` returns
  normally, every live effect has run; every signal its last run read is up to date, has the version
  the run saw, and has the value the run read; and the signals that its function reads when every
  read is answered by the current value are exactly the signals its last run read. So a run of the
  effect now would read the same signals, with the same values, as its last run. -/
theorem flush_values (hg : g.x.Acyclic) (hF : Frag g) {st : MS V X R} (h : FReach g st) (fuel : Nat)
    (hx : (go g fuel .flush st).exc = false) (e : Nat) (hl : ((TopOp.flush fuel).run g st).live e = true) :
    ∃ r, ((TopOp.flush fuel).run g st).effs e = some r ∧ r.ran = true ∧
      (∀ dp ∈ r.deps, ((TopOp.flush fuel).run g st).d.curVer dp.sig = dp.ver ∧
        fresh ((TopOp.flush fuel).run g st).d dp.sig ∧ ((TopOp.flush fuel).run g st).d.cur dp.sig = dp.val) ∧
      ∀ s, s ∈ treadsE ((TopOp.flush fuel).run g st).d.cur (g.prog r.t) ↔ (lookup r.deps s).isSome = true := by
  have hsi := freach_si g hg hF h
  obtain ⟨r, hr, _, hran, hcl⟩ := flush_returns_clean g hg h.mreach fuel hx e hl (by rw [hsi.2]; simp)
  have hsi' := (freach_si g hg hF (FReach.flush fuel h hx)).1
  obtain ⟨_, _, hvr, hrep⟩ := hsi'.2 e r hr
  have hval : ∀ dp ∈ r.deps, ((TopOp.flush fuel).run g st).d.cur dp.sig = dp.val :=
    fun dp hdp => (hvr dp hdp).2 (hcl dp hdp).1
  refine ⟨r, hr, hran, fun dp hdp => ⟨(hcl dp hdp).1, (hcl dp hdp).2, hval dp hdp⟩, fun s => ?_⟩
  rw [rep_congr (hrep hran) _ (fun s y hy => by
    obtain ⟨d0, hd0, hds, hdv⟩ := lookup_mem hy
    rw [← hds, ← hdv]; exact hval d0 hd0)]
  exact hrep hran s

end mach

end SvelteReactivity.XSim
