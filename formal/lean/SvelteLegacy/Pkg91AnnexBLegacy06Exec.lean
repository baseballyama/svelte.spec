/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-06): the bodies of reactive statements.

  `JS` is the execution of a statement as ECMAScript defines it (ECMA-262 §14), as a relation on
  plain variables: no source, no effect, no CheckMutation. The theorems say that the machine, whose
  bindings are sources, executes the body of a reactive statement exactly as written
  (legacy.reactive.statement-kinds), that `break $` ends the run where it is reached
  (legacy.reactive.break), and that no assignment of a reactive statement is an error
  (legacy.reactive.writes), on the client and on the server.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy06

namespace SvelteLegacy.Pkg91AnnexBLegacy06

/-! ## Statements as ECMAScript executes them -/

/-- The variables `σ` with `s` set to `v`. -/
def updS (σ : Src → Val) (s : Src) (v : Val) : Src → Val := fun t => if t = s then v else σ t

/-- PutValue on plain variables. -/
def jput (app : App) (i : Nat) (ρ : List (String × Val)) (t : Tgt) (v : Val) (σ : Src → Val) :
    Src → Val :=
  match t with
  | .id x => updS σ (app.loc i x) v
  | .mem o k =>
    match σ (app.loc i o) with
    | .obj fs => updS σ (app.loc i o) (.obj (setField fs (app.eval i ρ σ k).toSc v.toSc))
    | .sc _ => σ

/-- `JS app i ρ s σ L σ' c`: with the block constants `ρ` and the variables `σ`, the execution of
    the statement `s` of instance `i` logs `L`, leaves the variables `σ'`, and completes with `c`
    (ECMA-262 §14). -/
inductive JS (app : App) (i : Nat) : List (String × Val) → Stmt → (Src → Val) → List (Nat × Val) →
    (Src → Val) → Cpl → Prop where
  | skip {ρ σ} : JS app i ρ .skip σ [] σ .normal
  | seq {ρ a b σ L1 σ1 L2 σ2 c} : JS app i ρ a σ L1 σ1 .normal → JS app i ρ b σ1 L2 σ2 c →
      JS app i ρ (.seq a b) σ (L1 ++ L2) σ2 c
  | seqStop {ρ a b σ L σ1 c} : JS app i ρ a σ L σ1 c → c ≠ .normal → JS app i ρ (.seq a b) σ L σ1 c
  | block {ρ s σ L σ1 c} : JS app i ρ s σ L σ1 c → JS app i ρ (.block s) σ L σ1 c
  | assign {ρ t e σ} : JS app i ρ (.assign t e) σ [] (jput app i ρ t (app.eval i ρ σ e) σ) .normal
  | compound {ρ t e σ} :
      JS app i ρ (.compound t e) σ []
        (jput app i ρ t (addV (app.getT i ρ σ t) (app.eval i ρ σ e)) σ) .normal
  | update {ρ t σ} :
      JS app i ρ (.update t) σ [] (jput app i ρ t (addV (app.getT i ρ σ t) (.sc (.num 1))) σ) .normal
  | destr {ρ ps σ} :
      JS app i ρ (.destr ps) σ []
        ((ps.map fun p => (p.1, app.eval i ρ σ p.2)).foldl (fun σ' p => jput app i ρ p.1 p.2 σ') σ)
        .normal
  | log {ρ k e σ} : JS app i ρ (.log k e) σ [(k, app.eval i ρ σ e)] σ .normal
  | iteT {ρ c a b σ L σ1 r} : app.cond i ρ σ c = true → JS app i ρ a σ L σ1 r →
      JS app i ρ (.ite c a b) σ L σ1 r
  | iteF {ρ c a b σ L σ1 r} : app.cond i ρ σ c = false → JS app i ρ b σ L σ1 r →
      JS app i ρ (.ite c a b) σ L σ1 r
  | constIn {ρ x e b σ L σ1 c} : JS app i ((x, app.eval i ρ σ e) :: ρ) b σ L σ1 c →
      JS app i ρ (.constIn x e b) σ L σ1 c
  | loopEnd {ρ b σ} : JS app i ρ (.loop 0 b) σ [] σ .normal
  | loopNext {ρ n b σ L1 σ1 L2 σ2 c} : JS app i ρ b σ L1 σ1 .normal →
      JS app i ρ (.loop n b) σ1 L2 σ2 c → JS app i ρ (.loop (n + 1) b) σ (L1 ++ L2) σ2 c
  | loopBrk {ρ n b σ L σ1} : JS app i ρ b σ L σ1 .brk → JS app i ρ (.loop (n + 1) b) σ L σ1 .normal
  | loopBrkS {ρ n b σ L σ1} : JS app i ρ b σ L σ1 .brkS → JS app i ρ (.loop (n + 1) b) σ L σ1 .brkS
  | brk {ρ σ} : JS app i ρ .brk σ [] σ .brk
  | brkS {ρ σ} : JS app i ρ .brkS σ [] σ .brkS
  | iife {ρ b σ L σ1 c} : JS app i ρ b σ L σ1 c → JS app i ρ (.iife b) σ L σ1 .normal
  | fn {ρ b σ} : JS app i ρ (.fn b) σ [] σ .normal
  | call {ρ f b σ L σ1 c} : (app.comp i).procs.lookup f = some b → JS app i [] b σ L σ1 c →
      JS app i ρ (.call f) σ L σ1 .normal

/-! ## Writes of the machine -/

theorem same_eq {a b : Val} (h : same a b = true) : a = b := by
  unfold same safeEquals at h
  simp only [O, seq] at h
  by_cases hn : a = .sc .nan
  · subst hn
    simp at h
    exact h.symm
  · simp [hn] at h
    exact h.1

/-- Every object is SafeEquals to nothing: writing it always changes the source
    (sec-safeequals). -/
theorem same_obj (fs : List (Sc × Sc)) (b : Val) : same (.obj fs) b = false := by
  unfold same safeEquals
  simp only [O, seq]
  by_cases h : Val.obj fs = b
  · subst h; simp [valTypeOf]; rfl
  · simp [h]

theorem setSrc_env (app : App) (w : Who) (s : Src) (v : Val) (st : St) :
    (app.setSrc w s v st).env = updS st.env s v := by
  unfold App.setSrc
  split
  · rename_i h
    funext t
    unfold updS
    split
    · rename_i e; rw [e]; exact (same_eq h).symm
    · rfl
  · rfl

/-- CheckMutation never fails in a legacy component (step 3 of sec-checkmutation), whoever
    writes. -/
theorem check_ok (w : Who) (s : Src) : checkMutation (ctxOf w) s = none := by
  cases w <;> rfl

/-- Even if the runes flag were true, the body of a reactive statement could write: it runs with
    Untrack in an effect that is not an eager effect (step 2 of sec-checkmutation,
    legacy.reactive.writes). -/
theorem check_untracked (i : Nat) (r : RStmt) (runes : Bool) (s : Src) :
    checkMutation { ctxOf (.stmt i r) with runes } s = none := by
  cases runes <;> rfl

theorem write_eq (app : App) (w : Who) (s : Src) (v : Val) (st : St) :
    app.write w s v st = (app.setSrc w s v st, .normal) := by
  unfold App.write; rw [check_ok]

/-- The console output of the instance `i` in a list of events, as pairs of the arguments. -/
def logsOf (T : List Ev) : List (Nat × Val) :=
  T.filterMap fun | .log _ k v => some (k, v) | _ => none

theorem setSrc_logs (app : App) (w : Who) (s : Src) (v : Val) (st : St) :
    logsOf (app.setSrc w s v st).trace = logsOf st.trace := by
  unfold App.setSrc
  split
  · rfl
  · simp [logsOf]

theorem put_spec (app : App) (w : Who) (i : Nat) (ρ : List (String × Val)) (t : Tgt) (v : Val) (st : St) :
    (app.put w i ρ t v st).2 = .normal ∧ (app.put w i ρ t v st).1.env = jput app i ρ t v st.env ∧
      logsOf (app.put w i ρ t v st).1.trace = logsOf st.trace := by
  unfold App.put jput
  cases t with
  | id x => simp only [write_eq, setSrc_env, setSrc_logs, and_self]
  | mem o k =>
    simp only
    cases st.env (app.loc i o) with
    | obj fs => simp only [write_eq, setSrc_env, setSrc_logs, and_self]
    | sc s => exact ⟨rfl, rfl, rfl⟩

theorem putAll_spec (app : App) (w : Who) (i : Nat) (ρ : List (String × Val)) :
    ∀ (ps : List (Tgt × Val)) (st : St),
      (app.putAll w i ρ ps st).2 = .normal ∧
      (app.putAll w i ρ ps st).1.env = ps.foldl (fun σ' p => jput app i ρ p.1 p.2 σ') st.env ∧
      logsOf (app.putAll w i ρ ps st).1.trace = logsOf st.trace
  | [], st => ⟨rfl, rfl, rfl⟩
  | (t, v) :: ps, st => by
    obtain ⟨h1, h2, h3⟩ := put_spec app w i ρ t v st
    unfold App.putAll
    cases hp : app.put w i ρ t v st with
    | mk st1 c =>
      rw [hp] at h1 h2 h3
      simp only at h1 h2 h3
      subst h1
      obtain ⟨a, b, c⟩ := putAll_spec app w i ρ ps st1
      refine ⟨a, ?_, ?_⟩
      · simp only [b, h2, List.foldl_cons]
      · simp only [c, h3]

/-! ## Invariants of an execution -/

section
variable {app : App} {w : Who} {i : Nat} {Q : St → Prop}

theorem put_pres (hs : ∀ s v st, Q st → Q (app.setSrc w s v st)) (ρ : List (String × Val)) (t : Tgt)
    (v : Val) (st : St) (h : Q st) : Q (app.put w i ρ t v st).1 := by
  unfold App.put
  cases t with
  | id x => simp only [write_eq]; exact hs _ _ _ h
  | mem o k =>
    simp only
    cases st.env (app.loc i o) with
    | obj fs => simp only [write_eq]; exact hs _ _ _ h
    | sc s => exact h

theorem putAll_pres (hs : ∀ s v st, Q st → Q (app.setSrc w s v st)) (ρ : List (String × Val)) :
    ∀ (ps : List (Tgt × Val)) (st : St), Q st → Q (app.putAll w i ρ ps st).1
  | [], _, h => h
  | (t, v) :: ps, st, h => by
    have h1 := put_pres (i := i) hs ρ t v st h
    unfold App.putAll
    split
    · rename_i st1 hp; rw [hp] at h1; exact putAll_pres hs ρ ps st1 h1
    · rename_i r hp; exact h1

theorem iter_pres {f : St → St × Cpl} (hf : ∀ st, Q st → Q (f st).1) :
    ∀ (n : Nat) (st : St), Q st → Q (iter f n st).1
  | 0, _, h => h
  | n + 1, st, h => by
    have h1 := hf st h
    unfold iter
    split
    · rename_i st1 hp; rw [hp] at h1; exact iter_pres hf n st1 h1
    · rename_i st1 hp; rw [hp] at h1; exact h1
    · exact h1

/-- What every write and every `console.log` preserves, the execution of a statement preserves. -/
theorem exec_pres {P : String → St → St × Cpl} (hs : ∀ s v st, Q st → Q (app.setSrc w s v st))
    (hl : ∀ k v st, Q st → Q (emit (.log i k v) st)) (hP : ∀ f st, Q st → Q (P f st).1) :
    ∀ (s : Stmt) (ρ : List (String × Val)) (st : St), Q st → Q (app.exec w i P ρ s st).1
  | .skip, _, _, h => h
  | .brk, _, _, h => h
  | .brkS, _, _, h => h
  | .fn _, _, _, h => h
  | .call f, _, st, h => hP f st h
  | .seq a b, ρ, st, h => by
    have h1 := exec_pres hs hl hP a ρ st h
    simp only [App.exec]
    split
    · rename_i st1 hp; rw [hp] at h1; exact exec_pres hs hl hP b ρ st1 h1
    · exact h1
  | .block s, ρ, st, h => exec_pres hs hl hP s ρ st h
  | .assign t e, ρ, st, h => put_pres hs ρ t _ st h
  | .compound t e, ρ, st, h => put_pres hs ρ t _ st h
  | .update t, ρ, st, h => put_pres hs ρ t _ st h
  | .destr ps, ρ, st, h => putAll_pres hs ρ _ st h
  | .log k e, ρ, st, h => hl _ _ _ h
  | .ite c a b, ρ, st, h => by
    simp only [App.exec]
    split
    · exact exec_pres hs hl hP a ρ st h
    · exact exec_pres hs hl hP b ρ st h
  | .constIn x e b, ρ, st, h => exec_pres hs hl hP b _ st h
  | .loop n b, ρ, st, h => iter_pres (fun st h => exec_pres hs hl hP b ρ st h) n st h
  | .iife b, ρ, st, h => exec_pres hs hl hP b ρ st h

theorem callProc_pres (hs : ∀ s v st, Q st → Q (app.setSrc w s v st))
    (hl : ∀ k v st, Q st → Q (emit (.log i k v) st)) (f : String) (st : St) (h : Q st) :
    Q (app.callProc w i f st).1 := by
  unfold App.callProc
  split
  · exact exec_pres hs hl (fun _ _ h => h) _ _ st h
  · exact h

end

/-! ## No error -/

/-- A completion that is not an exception. -/
def Cpl.quiet : Cpl → Prop
  | .thrown _ => False
  | _ => True

theorem ofCall_quiet {c : Cpl} (h : c.quiet) : c.ofCall = .normal := by cases c <;> first | rfl | exact h.elim

theorem iter_quiet {f : St → St × Cpl} (hf : ∀ st, (f st).2.quiet) :
    ∀ (n : Nat) (st : St), (iter f n st).2.quiet
  | 0, _ => trivial
  | n + 1, st => by
    have h := hf st
    unfold iter
    split
    · exact iter_quiet hf n _
    · trivial
    · exact h

/-- No statement throws, whoever executes it. -/
theorem exec_quiet {app : App} {w : Who} {i : Nat} {P : String → St → St × Cpl}
    (hP : ∀ f st, (P f st).2.quiet) :
    ∀ (s : Stmt) (ρ : List (String × Val)) (st : St), (app.exec w i P ρ s st).2.quiet
  | .skip, _, _ => trivial
  | .brk, _, _ => trivial
  | .brkS, _, _ => trivial
  | .fn _, _, _ => trivial
  | .log _ _, _, _ => trivial
  | .call f, _, st => hP f st
  | .seq a b, ρ, st => by
    have h := exec_quiet (app := app) (w := w) (i := i) hP a ρ st
    simp only [App.exec]
    split
    · exact exec_quiet hP b ρ _
    · exact h
  | .block s, ρ, st => exec_quiet hP s ρ st
  | .assign t e, ρ, st => by simp only [App.exec, (put_spec app w i ρ t _ st).1]; trivial
  | .compound t e, ρ, st => by simp only [App.exec, (put_spec app w i ρ t _ st).1]; trivial
  | .update t, ρ, st => by simp only [App.exec, (put_spec app w i ρ t _ st).1]; trivial
  | .destr ps, ρ, st => by simp only [App.exec, (putAll_spec app w i ρ _ st).1]; trivial
  | .ite c a b, ρ, st => by
    simp only [App.exec]
    split
    · exact exec_quiet hP a ρ st
    · exact exec_quiet hP b ρ st
  | .constIn x e b, ρ, st => exec_quiet hP b _ st
  | .loop n b, ρ, st => iter_quiet (fun st => exec_quiet hP b ρ st) n st
  | .iife b, ρ, st => by
    have := exec_quiet (app := app) (w := w) (i := i) hP b ρ st
    simp only [App.exec, ofCall_quiet this]; trivial

theorem noop_quiet (f : String) (st : St) :
    ((fun (_ : String) (st : St) => (st, Cpl.normal)) f st).2.quiet := trivial

theorem callProc_quiet (app : App) (w : Who) (i : Nat) (f : String) (st : St) :
    (app.callProc w i f st).2.quiet := by
  unfold App.callProc
  split
  · simp only [ofCall_quiet (exec_quiet noop_quiet _ _ _)]; trivial
  · trivial

/-- The execution at the top level is that of the statement: no exception is recorded. -/
theorem execTop_eq (app : App) (w : Who) (i : Nat) (s : Stmt) (st : St) :
    app.execTop w i s st = (app.exec w i (app.callProc w i) [] s st).1 := by
  have h := exec_quiet (app := app) (w := w) (i := i) (callProc_quiet app w i) s [] st
  unfold App.execTop
  split
  · rename_i st1 c hp; rw [hp] at h; exact h.elim
  · rename_i st1 c _ hp; rw [hp]

theorem execTop_pres {app : App} {w : Who} {i : Nat} {Q : St → Prop}
    (hs : ∀ s v st, Q st → Q (app.setSrc w s v st))
    (hl : ∀ k v st, Q st → Q (emit (.log i k v) st)) (s : Stmt) (st : St) (h : Q st) :
    Q (app.execTop w i s st) := by
  rw [execTop_eq]
  exact exec_pres hs hl (callProc_pres hs hl) s [] st h

/-! ## The machine executes the statement as written -/

theorem iter_congr {f g : St → St × Cpl} (h : ∀ st, f st = g st) : ∀ n st, iter f n st = iter g n st
  | 0, _ => rfl
  | n + 1, st => by
    unfold iter; rw [h st]
    split
    · exact iter_congr h n _
    · rfl
    · rfl

/-- The execution depends on the functions of the script only through those that the statement
    calls. -/
theorem exec_congr {app : App} {w : Who} {i : Nat} {P P' : String → St → St × Cpl} :
    ∀ (s : Stmt), (∀ f ∈ s.calls, ∀ st, P f st = P' f st) → ∀ (ρ : List (String × Val)) (st : St),
      app.exec w i P ρ s st = app.exec w i P' ρ s st
  | .skip, _, _, _ => rfl
  | .brk, _, _, _ => rfl
  | .brkS, _, _, _ => rfl
  | .fn _, _, _, _ => rfl
  | .log _ _, _, _, _ => rfl
  | .assign _ _, _, _, _ => rfl
  | .compound _ _, _, _, _ => rfl
  | .update _, _, _, _ => rfl
  | .destr _, _, _, _ => rfl
  | .call f, h, _, st => h f (by simp [Stmt.calls]) st
  | .seq a b, h, ρ, st => by
    have ha := exec_congr (app := app) (w := w) (i := i) a (fun f hf => h f (by simp [Stmt.calls, hf]))
    have hb := exec_congr (app := app) (w := w) (i := i) b (fun f hf => h f (by simp [Stmt.calls, hf]))
    simp only [App.exec, ha ρ st]
    split
    · exact hb ρ _
    · rfl
  | .block s, h, ρ, st => exec_congr s h ρ st
  | .ite c a b, h, ρ, st => by
    have ha := exec_congr (app := app) (w := w) (i := i) a (fun f hf => h f (by simp [Stmt.calls, hf]))
    have hb := exec_congr (app := app) (w := w) (i := i) b (fun f hf => h f (by simp [Stmt.calls, hf]))
    simp only [App.exec, ha ρ st, hb ρ st]
  | .constIn x e b, h, ρ, st => exec_congr b h _ st
  | .loop n b, h, ρ, st => iter_congr (fun st => exec_congr b h ρ st) n st
  | .iife b, h, ρ, st => by simp only [App.exec, exec_congr b h ρ st]

/-- The functions of the script call no other function (`Comp.ok`). -/
def FlatProcs (c : Comp) : Prop := ∀ f b, c.procs.lookup f = some b → b.calls = []

/-- The execution `r` of the machine from `st` is the execution `JS` of the statement. -/
def Runs (app : App) (i : Nat) (ρ : List (String × Val)) (s : Stmt) (st : St) (r : St × Cpl) : Prop :=
  ∃ L, JS app i ρ s st.env L r.1.env r.2 ∧ logsOf r.1.trace = logsOf st.trace ++ L

theorem iter_runs {app : App} {i : Nat} {ρ : List (String × Val)} {b : Stmt} {f : St → St × Cpl}
    (hf : ∀ st, Runs app i ρ b st (f st)) (hq : ∀ st, (f st).2.quiet) :
    ∀ (n : Nat) (st : St), Runs app i ρ (.loop n b) st (iter f n st)
  | 0, st => ⟨[], .loopEnd, by simp [iter]⟩
  | n + 1, st => by
    obtain ⟨L, hL, hl⟩ := hf st
    have hq' := hq st
    unfold iter
    split
    · rename_i st1 hp
      rw [hp] at hL hl
      obtain ⟨L2, hL2, hl2⟩ := iter_runs hf hq n st1
      exact ⟨L ++ L2, .loopNext hL hL2, by rw [hl2, hl, List.append_assoc]⟩
    · rename_i st1 hp
      rw [hp] at hL hl
      exact ⟨L, .loopBrk hL, hl⟩
    · rename_i r h1 h2
      cases hc : f st with
      | mk st1 c =>
        rw [hc] at hL hl hq'
        cases c with
        | normal => exact absurd hc (h1 st1)
        | brk => exact absurd hc (h2 st1)
        | brkS => exact ⟨L, .loopBrkS hL, hl⟩
        | thrown e => exact hq'.elim

/-- Every execution of the machine is an execution of `JS`. -/
theorem exec_runs {app : App} {w : Who} {i : Nat} {P : String → St → St × Cpl}
    (hq : ∀ f st, (P f st).2.quiet) :
    ∀ (s : Stmt), (∀ f ∈ s.calls, ∀ ρ st, Runs app i ρ (.call f) st (P f st)) →
      ∀ (ρ : List (String × Val)) (st : St), Runs app i ρ s st (app.exec w i P ρ s st)
  | .skip, _, _, st => ⟨[], .skip, by simp [App.exec]⟩
  | .brk, _, _, st => ⟨[], .brk, by simp [App.exec]⟩
  | .brkS, _, _, st => ⟨[], .brkS, by simp [App.exec]⟩
  | .fn _, _, _, st => ⟨[], .fn, by simp [App.exec]⟩
  | .log k e, _, ρ, st => ⟨_, .log, by simp [App.exec, emit, logsOf]⟩
  | .call f, h, ρ, st => h f (by simp [Stmt.calls]) ρ st
  | .assign t e, _, ρ, st => by
    obtain ⟨h1, h2, h3⟩ := put_spec app w i ρ t (app.eval i ρ st.env e) st
    refine ⟨[], ?_, by simp only [App.exec, h3, List.append_nil]⟩
    simp only [App.exec, h1, h2]; exact .assign
  | .compound t e, _, ρ, st => by
    obtain ⟨h1, h2, h3⟩ := put_spec app w i ρ t (addV (app.getT i ρ st.env t) (app.eval i ρ st.env e)) st
    refine ⟨[], ?_, by simp only [App.exec, h3, List.append_nil]⟩
    simp only [App.exec, h1, h2]; exact .compound
  | .update t, _, ρ, st => by
    obtain ⟨h1, h2, h3⟩ := put_spec app w i ρ t (addV (app.getT i ρ st.env t) (.sc (.num 1))) st
    refine ⟨[], ?_, by simp only [App.exec, h3, List.append_nil]⟩
    simp only [App.exec, h1, h2]; exact .update
  | .destr ps, _, ρ, st => by
    obtain ⟨h1, h2, h3⟩ := putAll_spec app w i ρ (ps.map fun p => (p.1, app.eval i ρ st.env p.2)) st
    refine ⟨[], ?_, by simp only [App.exec, h3, List.append_nil]⟩
    simp only [App.exec, h1, h2]; exact .destr
  | .seq a b, h, ρ, st => by
    obtain ⟨L, hL, hl⟩ := exec_runs hq a (fun f hf => h f (by simp [Stmt.calls, hf])) ρ st (w := w)
    simp only [App.exec]
    split
    · rename_i st1 hp
      rw [hp] at hL hl
      obtain ⟨L2, hL2, hl2⟩ := exec_runs hq b (fun f hf => h f (by simp [Stmt.calls, hf])) ρ st1 (w := w)
      exact ⟨L ++ L2, .seq hL hL2, by rw [hl2, hl, List.append_assoc]⟩
    · rename_i r h1
      refine ⟨L, .seqStop hL ?_, hl⟩
      intro e
      exact h1 (app.exec w i P ρ a st).1 (by rw [← e])
  | .block s, h, ρ, st => by
    obtain ⟨L, hL, hl⟩ := exec_runs hq s h ρ st (w := w)
    exact ⟨L, .block hL, hl⟩
  | .ite c a b, h, ρ, st => by
    simp only [App.exec]
    split
    · rename_i hc
      obtain ⟨L, hL, hl⟩ := exec_runs hq a (fun f hf => h f (by simp [Stmt.calls, hf])) ρ st (w := w)
      exact ⟨L, .iteT hc hL, hl⟩
    · rename_i hc
      obtain ⟨L, hL, hl⟩ := exec_runs hq b (fun f hf => h f (by simp [Stmt.calls, hf])) ρ st (w := w)
      exact ⟨L, .iteF (by simpa using hc) hL, hl⟩
  | .constIn x e b, h, ρ, st => by
    obtain ⟨L, hL, hl⟩ := exec_runs hq b h ((x, app.eval i ρ st.env e) :: ρ) st (w := w)
    exact ⟨L, .constIn hL, hl⟩
  | .loop n b, h, ρ, st =>
    iter_runs (fun st => exec_runs hq b h ρ st (w := w)) (fun st => exec_quiet hq b ρ st) n st
  | .iife b, h, ρ, st => by
    obtain ⟨L, hL, hl⟩ := exec_runs hq b h ρ st (w := w)
    refine ⟨L, ?_, hl⟩
    simp only [App.exec, ofCall_quiet (exec_quiet hq b ρ st)]
    exact .iife hL

theorem callProc_runs {app : App} {w : Who} {i : Nat} (hflat : FlatProcs (app.comp i)) (f : String)
    (hf : ((app.comp i).procs.lookup f).isSome) (ρ : List (String × Val)) (st : St) :
    Runs app i ρ (.call f) st (app.callProc w i f st) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hf
  have hq : ∀ (f : String) (st : St), ((fun _ st => (st, Cpl.normal)) f st : St × Cpl).2.quiet :=
    fun _ _ => trivial
  obtain ⟨L, hL, hl⟩ := exec_runs (w := w) hq b
    (fun f hf => by rw [hflat _ b hb] at hf; exact absurd hf List.not_mem_nil) [] st
  unfold App.callProc
  rw [hb]
  simp only [ofCall_quiet (exec_quiet hq b [] st)]
  exact ⟨L, .call hb hL, hl⟩

/-- Every execution of `JS` is the execution of the machine. -/
theorem js_exec {app : App} {w : Who} {i : Nat} (hflat : FlatProcs (app.comp i))
    {ρ : List (String × Val)} {s : Stmt} {σ σ' : Src → Val} {L : List (Nat × Val)} {c : Cpl}
    (h : JS app i ρ s σ L σ' c) : ∀ st : St, st.env = σ →
      (app.exec w i (app.callProc w i) ρ s st).1.env = σ' ∧
      (app.exec w i (app.callProc w i) ρ s st).2 = c ∧
      logsOf (app.exec w i (app.callProc w i) ρ s st).1.trace = logsOf st.trace ++ L := by
  induction h with
  | skip => intro st h; exact ⟨h, rfl, by simp [App.exec]⟩
  | brk => intro st h; exact ⟨h, rfl, by simp [App.exec]⟩
  | brkS => intro st h; exact ⟨h, rfl, by simp [App.exec]⟩
  | fn => intro st h; exact ⟨h, rfl, by simp [App.exec]⟩
  | loopEnd => intro st h; exact ⟨h, rfl, by simp [App.exec, iter]⟩
  | log => intro st h; subst h; exact ⟨rfl, rfl, by simp [App.exec, emit, logsOf]⟩
  | assign =>
    intro st h; subst h
    obtain ⟨h1, h2, h3⟩ := put_spec app w i _ _ _ st
    exact ⟨h2, h1, by simp only [App.exec, h3, List.append_nil]⟩
  | compound =>
    intro st h; subst h
    obtain ⟨h1, h2, h3⟩ := put_spec app w i _ _ _ st
    exact ⟨h2, h1, by simp only [App.exec, h3, List.append_nil]⟩
  | update =>
    intro st h; subst h
    obtain ⟨h1, h2, h3⟩ := put_spec app w i _ _ _ st
    exact ⟨h2, h1, by simp only [App.exec, h3, List.append_nil]⟩
  | destr =>
    intro st h; subst h
    obtain ⟨h1, h2, h3⟩ := putAll_spec app w i _ _ st
    exact ⟨h2, h1, by simp only [App.exec, h3, List.append_nil]⟩
  | @seq ρ a b σ L1 σ1 L2 σ2 c _ _ iha ihb =>
    intro st h
    obtain ⟨h1, h2, h3⟩ := iha st h
    cases hp : app.exec w i (app.callProc w i) ρ a st with
    | mk st1 c1 =>
      rw [hp] at h1 h2 h3
      simp only at h1 h2 h3
      subst h2
      obtain ⟨g1, g2, g3⟩ := ihb st1 h1
      simp only [App.exec, hp]
      exact ⟨g1, g2, by rw [g3, h3, List.append_assoc]⟩
  | @seqStop ρ a b σ L σ1 c _ hc iha =>
    intro st h
    obtain ⟨h1, h2, h3⟩ := iha st h
    cases hp : app.exec w i (app.callProc w i) ρ a st with
    | mk st1 c1 =>
      rw [hp] at h1 h2 h3
      simp only at h1 h2 h3
      subst h2
      cases c1 with
      | normal => exact absurd rfl hc
      | brk => simp only [App.exec, hp]; exact ⟨h1, trivial, h3⟩
      | brkS => simp only [App.exec, hp]; exact ⟨h1, trivial, h3⟩
      | thrown e => simp only [App.exec, hp]; exact ⟨h1, trivial, h3⟩
  | block _ ih => intro st h; exact ih st h
  | iteT hc _ ih => intro st h; subst h; simp only [App.exec, hc, ite_true]; exact ih st rfl
  | iteF hc _ ih =>
    intro st h; subst h; simp only [App.exec, hc, Bool.false_eq_true, ite_false]; exact ih st rfl
  | constIn _ ih => intro st h; subst h; exact ih st rfl
  | @loopNext ρ n b σ L1 σ1 L2 σ2 c _ _ iha ihb =>
    intro st h
    obtain ⟨h1, h2, h3⟩ := iha st h
    cases hp : app.exec w i (app.callProc w i) ρ b st with
    | mk st1 c1 =>
      rw [hp] at h1 h2 h3
      simp only at h1 h2 h3
      subst h2
      obtain ⟨g1, g2, g3⟩ := ihb st1 h1
      simp only [App.exec] at g1 g2 g3
      simp only [App.exec, iter, hp]
      exact ⟨g1, g2, by rw [g3, h3, List.append_assoc]⟩
  | @loopBrk ρ n b σ L σ1 _ iha =>
    intro st h
    obtain ⟨h1, h2, h3⟩ := iha st h
    cases hp : app.exec w i (app.callProc w i) ρ b st with
    | mk st1 c1 =>
      rw [hp] at h1 h2 h3
      simp only at h1 h2 h3
      subst h2
      simp only [App.exec, iter, hp]
      exact ⟨h1, trivial, h3⟩
  | @loopBrkS ρ n b σ L σ1 _ iha =>
    intro st h
    obtain ⟨h1, h2, h3⟩ := iha st h
    cases hp : app.exec w i (app.callProc w i) ρ b st with
    | mk st1 c1 =>
      rw [hp] at h1 h2 h3
      simp only at h1 h2 h3
      subst h2
      simp only [App.exec, iter, hp]
      exact ⟨h1, trivial, h3⟩
  | @iife ρ b σ L σ1 c _ ih =>
    intro st h
    obtain ⟨h1, _, h3⟩ := ih st h
    refine ⟨h1, ?_, h3⟩
    simp only [App.exec, ofCall_quiet (exec_quiet (callProc_quiet app w i) b ρ st)]
  | @call ρ f b σ L σ1 c hb _ ih =>
    intro st h
    obtain ⟨h1, _, h3⟩ := ih st h
    have hc := exec_congr (app := app) (w := w) (i := i) (P := app.callProc w i)
      (P' := fun _ st => (st, .normal)) b
      (fun f hf => by rw [hflat _ b hb] at hf; exact absurd hf List.not_mem_nil) [] st
    rw [hc] at h1 h3
    simp only [App.exec, App.callProc, hb]
    refine ⟨h1, ?_, h3⟩
    rw [ofCall_quiet (exec_quiet noop_quiet b [] st)]

/-- What `Comp.ok` says: the functions of the script are flat, and those that a statement of the
    script calls are declared. -/
theorem ok_spec {c : Comp} (h : c.ok = true) :
    FlatProcs c ∧ ∀ p ∈ c.script, ∀ f ∈ p.2.calls, (c.procs.lookup f).isSome := by
  unfold Comp.ok at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  refine ⟨fun f b hb => ?_, h.1⟩
  have : ∀ (l : List (String × Stmt)), l.lookup f = some b → (f, b) ∈ l := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a t ih =>
      intro h
      obtain ⟨a1, a2⟩ := a
      simp only [List.lookup_cons] at h
      split at h
      · rename_i he
        cases h
        have : f = a1 := by simpa using he
        subst this; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
  exact h.2 _ (this _ hb)

theorem body_calls {app : App} {i : Nat} (h : (app.comp i).ok = true) (r : RStmt) :
    ∀ f ∈ (app.body i r).calls, ((app.comp i).procs.lookup f).isSome := by
  intro f hf
  unfold App.body at hf
  cases hb : (app.comp i).bodies[r.id]? with
  | none => rw [hb] at hf; simp [Stmt.calls] at hf
  | some b =>
    rw [hb] at hf
    have hm : b ∈ (app.comp i).bodies := List.mem_of_getElem? hb
    simp only [Comp.bodies, List.mem_filterMap] at hm
    obtain ⟨p, hp, he⟩ := hm
    split at he
    · cases he; exact (ok_spec h).2 p hp f hf
    · cases he

/-- **The execution of a body** (legacy.reactive.statement-kinds). In an application inside the
    model, for every statement, whoever executes it: the machine, whose bindings are sources, ends
    with the variables `σ'`, the completion `c` and the console output `L` exactly when ECMAScript
    executes the statement so (`JS`). -/
theorem body_as_written {app : App} {i : Nat} (hok : (app.comp i).ok = true) (w : Who) (r : RStmt)
    (st : St) (L : List (Nat × Val)) (σ' : Src → Val) (c : Cpl) :
    JS app i [] (app.body i r) st.env L σ' c ↔
      (app.exec w i (app.callProc w i) [] (app.body i r) st).1.env = σ' ∧
      (app.exec w i (app.callProc w i) [] (app.body i r) st).2 = c ∧
      logsOf (app.exec w i (app.callProc w i) [] (app.body i r) st).1.trace = logsOf st.trace ++ L := by
  constructor
  · intro h; exact js_exec (ok_spec hok).1 h st rfl
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨L', hL, hl⟩ := exec_runs (app := app) (w := w) (i := i) (callProc_quiet app w i) (app.body i r)
      (fun f hf ρ st => callProc_runs (ok_spec hok).1 f (body_calls hok r f hf) ρ st) [] st
    rw [hl] at h3
    rw [h1, h2, List.append_cancel_left h3] at hL
    exact hL

/-- **A run of a reactive statement on the client executes its body as written**
    (legacy.reactive.statement-kinds). When the effect of `r` is dirty and `r` has not run in this
    run of the effects, there is an execution of its body from the current values, and its result
    is that of the run: the values, the console output, and no error. -/
theorem client_statement {app : App} {i : Nat} (hok : (app.comp i).ok = true) (r : RStmt) (st : St)
    (hd : st.dirty i r = true) (hr : st.ran r = false) :
    (∃ L σ' c, JS app i [] (app.body i r) st.env L σ' c) ∧
    ∀ L σ' c, JS app i [] (app.body i r) st.env L σ' c →
      (app.stepR i st r).env = σ' ∧ logsOf (app.stepR i st r).trace = logsOf st.trace ++ L := by
  constructor
  · obtain ⟨L', hL, _⟩ := exec_runs (app := app) (w := .stmt i r) (i := i) (callProc_quiet app (.stmt i r) i) (app.body i r)
      (fun f hf ρ st => callProc_runs (ok_spec hok).1 f (body_calls hok r f hf) ρ st) [] st
    exact ⟨L', _, _, hL⟩
  · intro L σ' c h
    unfold App.stepR App.runEffect
    simp only [hd, hr, ite_true, Bool.false_eq_true, ite_false, execTop_eq]
    obtain ⟨h1, _, h3⟩ := js_exec (w := .stmt i r) (ok_spec hok).1 h
      { st with
        dirty := fun j s => if j = i ∧ s = r then false else st.dirty j s
        ran := fun s => if s = r then true else st.ran s
        trace := st.trace ++ [.run i r] } rfl
    refine ⟨h1, ?_⟩
    rw [h3]; simp [logsOf]

/-- **A reactive statement on the server executes its body as written**
    (legacy.reactive.statement-kinds, legacy.reactive.server). -/
theorem server_statement {app : App} {i : Nat} (hok : (app.comp i).ok = true) (r : RStmt) (st : St)
    {L : List (Nat × Val)} {σ' : Src → Val} {c : Cpl}
    (h : JS app i [] (app.body i r) st.env L σ' c) :
    (app.runServer i st r).env = σ' ∧ logsOf (app.runServer i st r).trace = logsOf st.trace ++ L := by
  unfold App.runServer
  rw [execTop_eq]
  obtain ⟨h1, _, h3⟩ := js_exec (w := .script i) (ok_spec hok).1 h (emit (.run i r) st) rfl
  exact ⟨h1, by rw [h3]; simp [emit, logsOf]⟩

/-! ## break $ -/

/-- `BreakAt app i ρ s σ L σ'`: the execution of `s` from the variables `σ` reaches a `break $;`
    that is outside nested functions and loops, after having logged `L` and with the variables
    `σ'`. -/
inductive BreakAt (app : App) (i : Nat) : List (String × Val) → Stmt → (Src → Val) → List (Nat × Val) →
    (Src → Val) → Prop where
  | here {ρ σ} : BreakAt app i ρ .brkS σ [] σ
  | seqL {ρ a b σ L σ1} : BreakAt app i ρ a σ L σ1 → BreakAt app i ρ (.seq a b) σ L σ1
  | seqR {ρ a b σ L1 σ1 L2 σ2} : JS app i ρ a σ L1 σ1 .normal → BreakAt app i ρ b σ1 L2 σ2 →
      BreakAt app i ρ (.seq a b) σ (L1 ++ L2) σ2
  | block {ρ s σ L σ1} : BreakAt app i ρ s σ L σ1 → BreakAt app i ρ (.block s) σ L σ1
  | iteT {ρ c a b σ L σ1} : app.cond i ρ σ c = true → BreakAt app i ρ a σ L σ1 →
      BreakAt app i ρ (.ite c a b) σ L σ1
  | iteF {ρ c a b σ L σ1} : app.cond i ρ σ c = false → BreakAt app i ρ b σ L σ1 →
      BreakAt app i ρ (.ite c a b) σ L σ1
  | constIn {ρ x e b σ L σ1} : BreakAt app i ((x, app.eval i ρ σ e) :: ρ) b σ L σ1 →
      BreakAt app i ρ (.constIn x e b) σ L σ1

/-- Reaching `break $;` completes the whole statement at that point. -/
theorem breakAt_js {app : App} {i : Nat} {ρ : List (String × Val)} {s : Stmt} {σ σ' : Src → Val}
    {L : List (Nat × Val)} (h : BreakAt app i ρ s σ L σ') : JS app i ρ s σ L σ' .brkS := by
  induction h with
  | here => exact .brkS
  | seqL _ ih => exact .seqStop ih (by simp)
  | seqR ha _ ih => exact .seq ha ih
  | block _ ih => exact .block ih
  | iteT hc _ ih => exact .iteT hc ih
  | iteF hc _ ih => exact .iteF hc ih
  | constIn _ ih => exact .constIn ih

/-- **`break $` ends the run** (legacy.reactive.break). If the execution of the body of a reactive
    statement reaches a `break $;` outside nested functions and loops, with the output `L` and the
    values `σ'`, then the run of the statement ends there, on the client and on the server: its
    output is `L` and the values after it are `σ'`, whatever follows the `break $;`. (The statements
    after it in the order run as usual: `turn_runs`, `server_events`.) -/
theorem break_ends_run {app : App} {i : Nat} (hok : (app.comp i).ok = true) (r : RStmt) (st : St)
    {L : List (Nat × Val)} {σ' : Src → Val} (h : BreakAt app i [] (app.body i r) st.env L σ') :
    (st.dirty i r = true → st.ran r = false →
      (app.stepR i st r).env = σ' ∧ logsOf (app.stepR i st r).trace = logsOf st.trace ++ L) ∧
    ((app.runServer i st r).env = σ' ∧ logsOf (app.runServer i st r).trace = logsOf st.trace ++ L) :=
  ⟨fun hd hr => (client_statement hok r st hd hr).2 L σ' .brkS (breakAt_js h),
    server_statement hok r st (breakAt_js h)⟩

/-! ## Assignments of a reactive statement -/

/-- **A reactive statement may assign any binding** (legacy.reactive.writes). For every binding `x`
    of the component, declared or implicit, a prop with or without `bind:`, or a store: the run of a
    statement `$: x = e;` stores the value, which the template then reads (`{x}`), and records no
    error. -/
theorem reactive_assign {app : App} {i : Nat} (r : RStmt) (st : St) (x : String) (e : Expr)
    (hb : app.body i r = .assign (.id x) e) (hd : st.dirty i r = true) (hr : st.ran r = false) :
    (app.stepR i st r).env (app.loc i x) = app.eval i [] st.env e ∧
      app.eval i [] (app.stepR i st r).env (.var x) = app.eval i [] st.env e ∧
      (app.stepR i st r).err = st.err := by
  unfold App.stepR App.runEffect
  simp only [hd, hr, ite_true, Bool.false_eq_true, ite_false, execTop_eq, hb, App.exec, App.put, write_eq]
  have he : ∀ (st' : St) (v : Val), (app.setSrc (.stmt i r) (app.loc i x) v st').err = st'.err := by
    intro st' v; unfold App.setSrc; split <;> rfl
  refine ⟨?_, ?_, he _ _⟩
  · rw [setSrc_env]; simp [updS]
  · simp only [App.eval, App.evalP, App.look, List.lookup_nil, Option.getD_none, setSrc_env, updS, ite_true]

/-- A compound assignment to an implicitly declared binding that is still undefined gives NaN
    (legacy.reactive.implicit-declaration: `$: x += 1;`). -/
theorem compound_undefined (app : App) (w : Who) (i : Nat) (P : String → St → St × Cpl) (x : String) (e : Expr)
    (st : St) (h : st.env (app.loc i x) = .sc .undef) :
    (app.exec w i P [] (.compound (.id x) e) st).1.env (app.loc i x) = .sc .nan := by
  have : app.getT i [] st.env (.id x) = .sc .undef := by
    simp [App.getT, App.eval, App.evalP, App.look, h]
  simp only [App.exec, App.put, write_eq, setSrc_env, updS, ite_true, this, addV]

end SvelteLegacy.Pkg91AnnexBLegacy06
