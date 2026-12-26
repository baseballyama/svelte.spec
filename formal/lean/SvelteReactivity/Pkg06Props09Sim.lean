/-
  Annex D.1, package 06-props-09: a program and the program with other expressions in the place of `$inspect` or of
  the calls of traced functions do the same (inspect.production, inspect.value, inspect.trace.transparent,
  inspect.trace.production).

  `mapPg ti tt p` is `p` with `ti` in the place of every `$inspect` and `tt` in the place of every call of a traced
  function, at every depth. `history_sim` compares the histories of the two programs, step by step: if each
  replacement does the same as the expression (`Same`), the memory, the sources, the effects, the effect tree and the
  microtasks are the same, and the trace of events is the same except for what `A` describes, which the first
  program adds (`Woven`).

  Nothing in the system reads the trace, so each step gives the same result with another trace (`Par`).

  Clause references: sec-inspect-rune-client, sec-inspect-trace-runtime.
-/
import SvelteReactivity.Pkg06Props09

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08

variable {P : Type} [DecidableEq P]

/-! ### The trace is only written -/

/-- The system with another trace. -/
def tr (w : W P) (t : List (Ev P)) : W P := { w with trace := t }

/-- A step that gives the same result with any trace, adds to the trace, and creates no derived. -/
def Par {α : Type} (F : W P → α × W P) : Prop :=
  ∀ w, (F w).2.ders = w.ders ∧ ∃ l, (F w).2.trace = w.trace ++ l ∧ ∀ t, F (tr w t) = ((F w).1, tr (F w).2 (t ++ l))

theorem par_runInsp (C : Ctx P) (i : Nat) (x : Insp P) : Par (runInsp C i x) := fun _ => ⟨rfl, _, rfl, fun _ => rfl⟩

theorem par_evalInspect (C : Ctx P) (I : Inspect P) : Par (evalInspect C I) := fun w => by
  obtain ⟨hd, l, h1, h2⟩ := par_runInsp C w.insps.length ⟨I, true, ⟨[], w.cur, true⟩⟩ { w with insps := w.insps ++ [⟨I, true, ⟨[], w.cur, true⟩⟩] }
  have ht : ∀ t, evalInspect C I (tr w t) = match runInsp C w.insps.length ⟨I, true, ⟨[], w.cur, true⟩⟩ (tr { w with insps := w.insps ++ [⟨I, true, ⟨[], w.cur, true⟩⟩] } t) with
      | (none, w') => (.ok .undef, w')
      | (some e, w') => (.error e, w') := fun t => rfl
  simp only [ht, h2]
  unfold evalInspect
  dsimp only
  revert h1 h2 hd
  generalize runInsp C w.insps.length ⟨I, true, ⟨[], w.cur, true⟩⟩ { w with insps := w.insps ++ [⟨I, true, ⟨[], w.cur, true⟩⟩] } = q
  obtain ⟨o, w1⟩ := q
  intro hd h1 h2
  cases o <;> exact ⟨hd, l, h1, fun _ => rfl⟩

theorem par_srvInspect (C : Ctx P) (I : Inspect P) : Par (srvInspect C I) := fun _ => ⟨rfl, _, rfl, fun _ => rfl⟩

/-! ### Two states -/

/-- The trace `t` is the trace `t'` with additional events, which come in lists that satisfy `A`. -/
inductive Woven (A : List (Ev P) → Prop) : List (Ev P) → List (Ev P) → Prop
  | nil : Woven A [] []
  | both (e : Ev P) {t t' : List (Ev P)} : Woven A t t' → Woven A (t ++ [e]) (t' ++ [e])
  | more {l t t' : List (Ev P)} : A l → Woven A t t' → Woven A (t ++ l) t'

theorem Woven.append {A : List (Ev P) → Prop} (l : List (Ev P)) : ∀ {t t' : List (Ev P)}, Woven A t t' → Woven A (t ++ l) (t' ++ l) := by
  induction l with
  | nil => intro t t' h; simpa using h
  | cons e l ih => intro t t' h; simpa using ih (h.both e)

theorem Woven.refl (A : List (Ev P) → Prop) (t : List (Ev P)) : Woven A t t := by simpa using Woven.append t (Woven.nil (A := A))

/-- Without additional events the traces are equal. -/
theorem Woven.eq {A : List (Ev P) → Prop} (hA : ∀ l, ¬ A l) {t t' : List (Ev P)} (h : Woven A t t') : t = t' := by
  induction h with
  | nil => rfl
  | both e _ ih => rw [ih]
  | more hl _ _ => exact absurd hl (hA _)

section sim

variable (A : List (Ev P) → Prop) (T : Pg P → Pg P) (G : Pg P → Prop)

/-- The two states agree: everything is the same except the trace (`Woven`), the microtasks, which `T` changes, and
  the instrumentation of the calls of traced functions. `G` holds for the microtasks. There are no deriveds in the
  system. -/
def R (s s' : S P) : Prop :=
  ∃ t' n tl, s' = ⟨tr s.w t', s.nodes, s.micro.map T, n, tl⟩ ∧ Woven A s.w.trace t' ∧ (∀ q ∈ s.micro, G q) ∧ s.w.ders = []

/-- Two steps have the same result, and the states agree afterwards. -/
def Same {α : Type} (x y : α × S P) : Prop := x.1 = y.1 ∧ R A T G x.2 y.2

/-- The programs do the same from every two states that agree. -/
def Sim (E E' : U P) (L L' : Low P) (p p' : Pg P) : Prop :=
  ∀ c s s', R A T G s s' → Same A T G (runPg E L p c s) (runPg E' L' p' c s')

/-- `flushSync()` and DestroyEffect do the same. -/
structure LowSim (L L' : Low P) : Prop where
  flush : ∀ s s', R A T G s s' → Same A T G (L.flush s) (L'.flush s')
  destroy : ∀ n c s s', R A T G s s' → Same A T G (L.destroy n c s) (L'.destroy n c s')

variable {A T G}

/-- A step that changes the system only, without a new event. -/
theorem R.world {s s' : S P} (h : R A T G s s') (f : W P → W P) (h1 : ∀ w t, f (tr w t) = tr (f w) t) (h2 : ∀ w, (f w).trace = w.trace)
    (h3 : ∀ w, (f w).ders = w.ders) : R A T G { s with w := f s.w } { s' with w := f s'.w } := by
  obtain ⟨t', n, tl, rfl, hw, hG, hd⟩ := h
  exact ⟨t', n, tl, by dsimp only; rw [h1], by dsimp only; rw [h2]; exact hw, hG, by dsimp only; rw [h3]; exact hd⟩

/-- A step of the system that adds events. -/
theorem R.par {α : Type} {F : W P → α × W P} (hF : Par F) {s s' : S P} (h : R A T G s s') :
    (F s.w).1 = (F s'.w).1 ∧ R A T G { s with w := (F s.w).2 } { s' with w := (F s'.w).2 } := by
  obtain ⟨t', n, tl, rfl, hw, hG, hd⟩ := h
  obtain ⟨kd, l, k1, k2⟩ := hF s.w
  dsimp only
  rw [k2]
  exact ⟨rfl, t' ++ l, n, tl, rfl, by dsimp only; rw [k1]; exact hw.append l, hG, kd.trans hd⟩

theorem R.event {s s' : S P} (h : R A T G s s') (e : W P → Ev P) (he : ∀ w t, e (tr w t) = e w) :
    R A T G { s with w := { s.w with trace := s.w.trace ++ [e s.w] } } { s' with w := { s'.w with trace := s'.w.trace ++ [e s'.w] } } := by
  obtain ⟨t', n, tl, rfl, hw, hG, hd⟩ := h
  exact ⟨t' ++ [e s.w], n, tl, by dsimp only; rw [he]; rfl, hw.both _, hG, hd⟩

theorem R.upd {s s' : S P} (h : R A T G s s') (n : Nat) (f : Node → Node) : R A T G (s.upd n f) (s'.upd n f) := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h
  unfold S.upd
  dsimp only
  split
  · exact ⟨t', m, tl, rfl, hw, hG, hd⟩
  · exact ⟨t', m, tl, rfl, hw, hG, hd⟩

theorem R.push {s s' : S P} (h : R A T G s s') (nd : Node) : R A T G (s.push nd) (s'.push nd) := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h; exact ⟨t', m, tl, rfl, hw, hG, hd⟩

theorem R.untr {s s' : S P} (h : R A T G s s') (b : Bool) : R A T G (s.untr b) (s'.untr b) := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h; exact ⟨t', m, tl, rfl, hw, hG, hd⟩

theorem R.free {s s' : S P} (h : R A T G s s') : R A T G s.free s'.free := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h; exact ⟨t', m, tl, rfl, hw, hG, hd⟩

theorem R.enterDer {s s' : S P} (h : R A T G s s') : R A T G s.enterDer s'.enterDer := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h; exact ⟨t', m, tl, rfl, hw, hG, hd⟩

/-- The instrumentation of the calls does not count. -/
theorem R.calls {s s' : S P} (h : R A T G s s') (n m : Nat) (tl tl' : List TEv) :
    R A T G { s with calls := n, tl := tl } { s' with calls := m, tl := tl' } := by
  obtain ⟨t', _, _, rfl, hw, hG, hd⟩ := h; exact ⟨t', _, _, rfl, hw, hG, hd⟩

theorem R.leave {s0 s0' s s' : S P} (h0 : R A T G s0 s0') (h : R A T G s s') : R A T G (leave s0 s) (leave s0' s') := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h
  obtain ⟨t0, m0, tl0, rfl, _, _, _⟩ := h0
  exact ⟨t', m, tl, rfl, hw, hG, hd⟩

theorem R.newEffect {s s' : S P} (h : R A T G s s') (c : Cur) (b : Nat) : R A T G (newEffect c b s) (newEffect c b s') := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h; exact ⟨t', m, tl, rfl, hw, hG, hd⟩

theorem R.unlink {s s' : S P} (h : R A T G s s') (k : NK) : R A T G { s with w := Pkg06Props09.unlink k s.w } { s' with w := Pkg06Props09.unlink k s'.w } := by
  refine h.world (Pkg06Props09.unlink k) (fun w t => ?_) (fun w => ?_) (fun w => ?_) <;> cases k <;> simp only [Pkg06Props09.unlink, tr] <;> (try split) <;> rfl

theorem R.enterEff {s s' : S P} (h : R A T G s s') (e : Nat) (x : Pkg06Props08.Eff P) : R A T G (s.enterEff e x) (s'.enterEff e x) := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h; exact ⟨t' ++ [(.effect e : Ev P)], m, tl, rfl, hw.both (.effect e), hG, hd⟩

theorem R.commitEff {s0 s0' s s' : S P} (h0 : R A T G s0 s0') (h : R A T G s s') (e : Nat) (x : Pkg06Props08.Eff P) (d : Bool) :
    R A T G (commitEff s0 e x d s) (commitEff s0' e x d s') := by
  obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h
  obtain ⟨t0, m0, tl0, rfl, _, _, _⟩ := h0
  exact ⟨t', m, tl, rfl, hw, hG, hd⟩

theorem R.keep {s s' : S P} (h : R A T G s s') (w w' : W P) (hw : R A T G { s with w := w } { s' with w := w' }) :
    R A T G { s with w := { w with h := keep s.w.h w.h } } { s' with w := { w' with h := Pkg06Props09.keep s'.w.h w'.h } } := by
  obtain ⟨t', m, tl, rfl, _, hG, hd⟩ := h
  obtain ⟨t2, m2, tl2, he, k1, k2, k3⟩ := hw
  simp only [S.mk.injEq] at he
  obtain ⟨rfl, _, _, _, _⟩ := he
  exact ⟨t2, m, tl, rfl, k1, hG, k3⟩

theorem R.nodes {s s' : S P} (h : R A T G s s') : s'.nodes = s.nodes := by obtain ⟨t', m, tl, rfl, _⟩ := h; rfl
theorem R.mem {s s' : S P} (h : R A T G s s') : s'.w.h = s.w.h := by obtain ⟨t', m, tl, rfl, _⟩ := h; rfl
theorem R.insps {s s' : S P} (h : R A T G s s') : s'.w.insps = s.w.insps := by obtain ⟨t', m, tl, rfl, _⟩ := h; rfl
theorem R.due {s s' : S P} (h : R A T G s s') (C : Ctx P) : s'.due C = s.due C := by obtain ⟨t', m, tl, rfl, _⟩ := h; rfl
theorem R.kids {s s' : S P} (h : R A T G s s') : s'.kids = s.kids := by obtain ⟨t', m, tl, rfl, _⟩ := h; rfl
theorem R.isRoot {s s' : S P} (h : R A T G s s') : s'.isRoot = s.isRoot := by obtain ⟨t', m, tl, rfl, _⟩ := h; rfl
theorem R.isDead {s s' : S P} (h : R A T G s s') : s'.isDead = s.isDead := by obtain ⟨t', m, tl, rfl, _⟩ := h; rfl
theorem R.userAt {s s' : S P} (h : R A T G s s') : s'.userAt = s.userAt := by obtain ⟨t', m, tl, rfl, _⟩ := h; rfl
theorem R.needs {s s' : S P} (h : R A T G s s') (E : Env P) (r : Pkg06Props08.Rec P) : Pkg06Props08.needs E s'.w r = Pkg06Props08.needs E s.w r := by
  obtain ⟨t', m, tl, rfl, _⟩ := h; rfl

/-! ### The replacement -/

/-- `$inspect` in a program does the same from two states that agree, if the mode is the same. -/
theorem evalI_sim {E E' : U P} (hC : E'.C = E.C) (hM : E'.mode = E.mode) (c : Cur) (I : Inspect P) {s s' : S P} (h : R A T G s s') :
    Same A T G (evalI E c I s) (evalI E' c I s') := by
  unfold evalI
  rw [hM, hC]
  split
  · exact ⟨rfl, h⟩
  · split
    · have h1 := h.par (par_srvInspect E.C I)
      exact ⟨h1.1, h.keep _ _ h1.2⟩
    · rw [h.mem]
      split
      · exact ⟨rfl, h⟩
      · have h1 := h.par (par_evalInspect E.C I)
        dsimp only
        rw [h.insps, ← h1.1]
        split
        · exact ⟨rfl, h1.2.push _⟩
        · exact ⟨rfl, h1.2.unlink _⟩

/-- `p` with `ti` in the place of `$inspect` and `tt` in the place of the calls of traced functions: see the
  header. -/
def mapPg (ti : Inspect P → (Except Err (XJ P) → Pg P) → Pg P) (tt : Pg P → Pg P → (Except Err (XJ P) → Pg P) → Pg P) : Pg P → Pg P
  | .done r => .done r
  | .op m k => .op m (fun r => mapPg ti tt (k r))
  | .say vs k => .say vs (mapPg ti tt k)
  | .inspect I k => ti I (fun r => mapPg ti tt (k r))
  | .call b k => .call (mapPg ti tt b) (fun r => mapPg ti tt (k r))
  | .traced b l k => tt (mapPg ti tt b) (mapPg ti tt l) (fun r => mapPg ti tt (k r))
  | .untracked b k => .untracked (mapPg ti tt b) (fun r => mapPg ti tt (k r))
  | .scope root b k => .scope root (mapPg ti tt b) (fun r => mapPg ti tt (k r))
  | .unowned b k => .unowned (mapPg ti tt b) (fun r => mapPg ti tt (k r))
  | .effect b k => .effect b (fun r => mapPg ti tt (k r))
  | .destroy n k => .destroy n (fun r => mapPg ti tt (k r))
  | .flush k => .flush (fun r => mapPg ti tt (k r))
  | .later q k => .later (mapPg ti tt q) (mapPg ti tt k)

/-- `N` holds for every label in a program, at every depth. -/
def Labels (N : Pg P → Prop) : Pg P → Prop
  | .done _ => True
  | .op _ k => ∀ r, Labels N (k r)
  | .say _ k => Labels N k
  | .inspect _ k => ∀ r, Labels N (k r)
  | .call b k => Labels N b ∧ ∀ r, Labels N (k r)
  | .traced b l k => N l ∧ Labels N b ∧ Labels N l ∧ ∀ r, Labels N (k r)
  | .untracked b k => Labels N b ∧ ∀ r, Labels N (k r)
  | .scope _ b k => Labels N b ∧ ∀ r, Labels N (k r)
  | .unowned b k => Labels N b ∧ ∀ r, Labels N (k r)
  | .effect _ k => ∀ r, Labels N (k r)
  | .destroy _ k => ∀ r, Labels N (k r)
  | .flush k => ∀ r, Labels N (k r)
  | .later q k => Labels N q ∧ Labels N k

theorem Labels.trivial : ∀ p : Pg P, Labels (fun _ => True) p := by
  intro p
  induction p <;> simp_all [Labels]

variable {N : Pg P → Prop} {ti : Inspect P → (Except Err (XJ P) → Pg P) → Pg P} {tt : Pg P → Pg P → (Except Err (XJ P) → Pg P) → Pg P}

/-- The replacements do the same as the expressions, with `n` free resources of the host. -/
structure Good (A : List (Ev P) → Prop) (N : Pg P → Prop) (ti : Inspect P → (Except Err (XJ P) → Pg P) → Pg P)
    (tt : Pg P → Pg P → (Except Err (XJ P) → Pg P) → Pg P) (E E' : U P) (n : Nat) : Prop where
  inspect : ∀ (I : Inspect P) (k k' : Except Err (XJ P) → Pg P),
    (∀ r, Sim A (mapPg ti tt) (Labels N) E E' (lowN E n) (lowN E' n) (k r) (k' r)) →
    Sim A (mapPg ti tt) (Labels N) E E' (lowN E n) (lowN E' n) (.inspect I k) (ti I k')
  traced : ∀ (b l b' l' : Pg P) (k k' : Except Err (XJ P) → Pg P), N l →
    Sim A (mapPg ti tt) (Labels N) E E' (lowN E n) (lowN E' n) b b' → Sim A (mapPg ti tt) (Labels N) E E' (lowN E n) (lowN E' n) l l' →
    (∀ r, Sim A (mapPg ti tt) (Labels N) E E' (lowN E n) (lowN E' n) (k r) (k' r)) →
    Sim A (mapPg ti tt) (Labels N) E E' (lowN E n) (lowN E' n) (.traced b l k) (tt b' l' k')

/-- The environment of the changed program: the same, with the changed functions of effects. -/
def U.map (E : U P) (T : Pg P → Pg P) : U P := { E with B := fun b => T (E.B b) }

theorem U.map_mode (E : U P) (T : Pg P → Pg P) : (E.map T).mode = E.mode := rfl
theorem U.map_C (E : U P) (T : Pg P → Pg P) : (E.map T).C = E.C := rfl
theorem U.map_T (E : U P) (T : Pg P → Pg P) : (E.map T).T = E.T := rfl
theorem U.map_B (E : U P) (T : Pg P → Pg P) (b : Nat) : (E.map T).B b = T (E.B b) := rfl

theorem stopAll_sim {L L' : Low P} {T : Pg P → Pg P} {G : Pg P → Prop} (hL : LowSim A T G L L') : ∀ (as : List Nat) (c : Cur) (s s' : S P),
    R A T G s s' → Same A T G (stopAll L.destroy as c s) (stopAll L'.destroy as c s')
  | [], _, _, _, h => ⟨rfl, h⟩
  | a :: as, c, s, s', h => by
    unfold stopAll
    have h1 := hL.destroy a c s s' h
    revert h1
    generalize L.destroy a c s = x
    generalize L'.destroy a c s' = y
    obtain ⟨o, s1⟩ := x
    obtain ⟨o', s1'⟩ := y
    rintro ⟨h1, h2⟩
    dsimp only at h1 h2; subst h1
    cases o with
    | some e => exact ⟨rfl, h.leave h2⟩
    | none => exact stopAll_sim hL as c _ _ (h.leave h2)

theorem R.stops {T : Pg P → Pg P} {G : Pg P → Prop} {s s' : S P} (h : R A T G s s') (E : U P) (i : Nat) (x : Insp P) (m : H P) :
    Pkg06Props09.stops E i x s'.w m = Pkg06Props09.stops E i x s.w m := by
  obtain ⟨t', _, _, rfl, _⟩ := h; rfl

theorem notify_sim {E E' : U P} {L L' : Low P} {T : Pg P → Pg P} {G : Pg P → Prop} (hC : E'.C = E.C) (hK : E'.K = E.K) (hL : LowSim A T G L L') (td : Bool) :
    ∀ (is : List Nat) (s s' : S P), R A T G s s' → Same A T G (notify E L td is s) (notify E' L' td is s')
  | [], _, _, h => ⟨rfl, h⟩
  | i :: is, s, s', h => by
    unfold notify
    rw [h.insps, hC]
    split
    · exact notify_sim hC hK hL td is s s' h
    · rename_i x _
      rw [h.needs]
      split
      · have h1 := h.par (par_runInsp E.C i x)
        have hst : stops E' i x s'.w (runInsp E.C i x s'.w).2.h = stops E i x s.w (runInsp E.C i x s.w).2.h := by
          rw [show (runInsp E.C i x s'.w).2.h = (runInsp E.C i x s.w).2.h from h1.2.mem, h.stops]
          unfold Pkg06Props09.stops
          rw [hC, hK]
        rw [← h1.1]
        split
        · exact ⟨rfl, h1.2⟩
        · dsimp only
          rw [hst, show s'.nodes.findIdx (fun nd => nd.kind = .insp i) = s.nodes.findIdx (fun nd => nd.kind = .insp i) from by rw [h.nodes]]
          have h2 := stopAll_sim hL (stops E i x s.w (runInsp E.C i x s.w).2.h) ⟨some (s.nodes.findIdx (fun nd => nd.kind = .insp i)), td⟩ _ _ h1.2
          rw [← h2.1]
          split
          · exact ⟨rfl, h2.2⟩
          · exact notify_sim hC hK hL td is _ _ h2.2
      · exact notify_sim hC hK hL td is s s' h

/-- An operation does the same from two states that agree. -/
theorem opS_sim {α : Type} {E E' : U P} {L L' : Low P} {T : Pg P → Pg P} {G : Pg P → Prop} (hC : E'.C = E.C) (hK : E'.K = E.K) (hL : LowSim A T G L L')
    (m : M P α) (c : Cur) {s s' : S P} (h : R A T G s s') : Same A T G (opS E L m c s) (opS E' L' m c s') := by
  have h1 : R A T G { s with w := after E.C.E m s.w } { s' with w := after E.C.E m s'.w } := by
    obtain ⟨t', n, tl, rfl, hw, hG, hd⟩ := h
    exact ⟨t', n, tl, rfl, hw, hG, hd⟩
  have hσ : s'.w.σ = s.w.σ ∧ s'.w.deferred = s.w.deferred := by obtain ⟨t', _, _, rfl, _⟩ := h; exact ⟨rfl, rfl⟩
  unfold opS
  dsimp only
  rw [hC, h.mem, hσ.1, hσ.2, h.insps]
  split
  · refine ⟨rfl, ?_⟩
    have h2 := h.keep _ _ h1
    rw [h.mem] at h2
    exact h2
  · have h2 := notify_sim hC hK hL c.td (List.range s.w.insps.length) _ _ h1
    refine ⟨by dsimp only; rw [h2.1], ?_⟩
    obtain ⟨t2, m2, tl2, he, k⟩ := h2.2
    dsimp only
    rw [he]
    exact ⟨t2, m2, tl2, rfl, k⟩

theorem runPg_sim {E : U P} {n : Nat} (hL : LowSim A (mapPg ti tt) (Labels N) (lowN E n) (lowN (E.map (mapPg ti tt)) n))
    (hg : Good A N ti tt E (E.map (mapPg ti tt)) n) : ∀ p : Pg P, Labels N p →
    Sim A (mapPg ti tt) (Labels N) E (E.map (mapPg ti tt)) (lowN E n) (lowN (E.map (mapPg ti tt)) n) p (mapPg ti tt p) := by
  intro p
  induction p with
  | done r => exact fun _ c s s' h => ⟨rfl, h⟩
  | op m k ih =>
    intro hp c s s' h
    have h1 := opS_sim (E := E) (E' := E.map (mapPg ti tt)) rfl rfl hL m c h
    unfold mapPg runPg
    dsimp only
    rw [← h1.1]
    exact ih _ (hp _) c _ _ h1.2
  | say vs k ih =>
    intro hp c s s' h
    exact ih hp c _ _ (h.event (fun w => .say vs w.h) (fun _ _ => rfl))
  | inspect I k ih => exact fun hp => hg.inspect I k _ (fun r => ih r (hp r))
  | call b k ihb ihk =>
    intro hp c s s' h
    have h1 := ihb hp.1 c s s' h
    unfold mapPg runPg
    dsimp only
    rw [← h1.1]
    exact ihk _ (hp.2 _) c _ _ h1.2
  | traced b l k ihb ihl ihk => exact fun hp => hg.traced b l _ _ k _ hp.1 (ihb hp.2.1) (ihl hp.2.2.1) (fun r => ihk r (hp.2.2.2 r))
  | untracked b k ihb ihk =>
    intro hp c s s' h
    have h1 := ihb hp.1 c _ _ (h.untr true)
    unfold mapPg runPg
    dsimp only
    rw [← h1.1, h.mem]
    exact ihk _ (hp.2 _) c _ _ (h1.2.untr _)
  | scope root b k ihb ihk =>
    intro hp c s s' h
    unfold mapPg runPg
    by_cases hr : (E.mode.server && root) = true
    · rw [ite_eq_left hr, ite_eq_left (show ((E.map (mapPg ti tt)).mode.server && root) = true from hr)]
      exact ihk _ (hp.2 _) c _ _ h
    · rw [ite_eq_right hr, ite_eq_right (show ¬ ((E.map (mapPg ti tt)).mode.server && root) = true from hr), h.nodes]
      have h1 := ihb hp.1 ⟨some s.nodes.length, c.td⟩ _ _ (h.push ⟨if root then .root else .comp, none, false, none⟩).free
      dsimp only
      rw [← h1.1]
      split
      · exact ihk _ (hp.2 _) c _ _ ((h.leave h1.2).upd _ _)
      · have h2 := hL.destroy s.nodes.length c _ _ (h.leave h1.2)
        rw [← h2.1]
        exact ihk _ (hp.2 _) c _ _ (h.leave h2.2)
  | unowned b k ihb ihk =>
    intro hp c s s' h
    have h1 := ihb hp.1 ⟨none, c.td⟩ _ _ h.enterDer
    unfold mapPg runPg
    dsimp only
    rw [← h1.1]
    exact ihk _ (hp.2 _) c _ _ (h.leave h1.2)
  | effect b k ih =>
    intro hp c s s' h
    unfold mapPg runPg
    by_cases hr : E.mode.server = true
    · rw [ite_eq_left hr, ite_eq_left (show (E.map (mapPg ti tt)).mode.server = true from hr)]
      exact ih _ (hp _) c _ _ h
    · rw [ite_eq_right hr, ite_eq_right (show ¬ (E.map (mapPg ti tt)).mode.server = true from hr), h.mem]
      split
      · exact ih _ (hp _) c _ _ h
      · exact ih _ (hp _) c _ _ (h.newEffect c b)
  | destroy a k ih =>
    intro hp c s s' h
    have h1 := hL.destroy a c _ _ h
    unfold mapPg runPg
    by_cases hr : E.mode.server = true
    · rw [ite_eq_left hr, ite_eq_left (show (E.map (mapPg ti tt)).mode.server = true from hr)]
      exact ih _ (hp _) c _ _ h
    · rw [ite_eq_right hr, ite_eq_right (show ¬ (E.map (mapPg ti tt)).mode.server = true from hr)]
      dsimp only
      rw [← h1.1]
      exact ih _ (hp _) c _ _ (h.leave h1.2)
  | flush k ih =>
    intro hp c s s' h
    have h1 := hL.flush _ _ h
    unfold mapPg runPg
    by_cases hr : E.mode.server = true
    · rw [ite_eq_left hr, ite_eq_left (show (E.map (mapPg ti tt)).mode.server = true from hr)]
      exact ih _ (hp _) c _ _ h
    · rw [ite_eq_right hr, ite_eq_right (show ¬ (E.map (mapPg ti tt)).mode.server = true from hr)]
      dsimp only
      rw [← h1.1]
      exact ih _ (hp _) c _ _ (h.leave h1.2)
  | later q k _ ihk =>
    intro hp c s s' h
    unfold mapPg runPg
    refine ihk hp.2 c _ _ ?_
    obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h
    refine ⟨t', m, tl, by simp, hw, fun x hx => ?_, hd⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hG x hx
    · rw [List.mem_singleton.mp hx]; exact hp.1

/-! ### Destruction and flushes -/

section low
variable {E : U P} {n : Nat} (hB : ∀ b, Labels N (E.B b)) (hL : LowSim A (mapPg ti tt) (Labels N) (lowN E n) (lowN (E.map (mapPg ti tt)) n))
  (hg : Good A N ti tt E (E.map (mapPg ti tt)) n)
include hL

theorem killAll_sim : ∀ (as : List Nat) (c : Cur) (s s' : S P), R A (mapPg ti tt) (Labels N) s s' →
    Same A (mapPg ti tt) (Labels N) (killAll (lowN E n).destroy as c s) (killAll (lowN (E.map (mapPg ti tt)) n).destroy as c s')
  | [], _, _, _, h => ⟨rfl, h⟩
  | a :: as, c, s, s', h => by
    unfold killAll
    rw [h.isRoot]
    split
    · exact killAll_sim as c _ _ (h.upd _ _)
    · have h1 := hL.destroy a c s s' h
      revert h1
      generalize (lowN E n).destroy a c s = x
      generalize (lowN (E.map (mapPg ti tt)) n).destroy a c s' = y
      obtain ⟨o, s1⟩ := x
      obtain ⟨o', s1'⟩ := y
      rintro ⟨h1, h2⟩
      dsimp only at h1 h2; subst h1
      cases o with
      | some e => exact ⟨rfl, h2⟩
      | none => exact killAll_sim as c _ _ h2

include hB hg

theorem tear_sim (a : Nat) (c : Cur) {s s' : S P} (h : R A (mapPg ti tt) (Labels N) s s') :
    Same A (mapPg ti tt) (Labels N) (tear E (lowN E n) a c s) (tear (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) a c s') := by
  unfold tear
  rw [h.nodes]
  split
  · exact ⟨rfl, h⟩
  · rename_i t _
    have h1 := runPg_sim hL hg (E.B t) (hB t) ⟨c.ae, true⟩ _ _ (h.upd a (fun nd => { nd with td := none })).free
    exact ⟨congrArg errOf h1.1, h.leave h1.2⟩

theorem destroyS_sim (a : Nat) (c : Cur) {s s' : S P} (h : R A (mapPg ti tt) (Labels N) s s') :
    Same A (mapPg ti tt) (Labels N) (destroyS E (lowN E n) a c s) (destroyS (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) a c s') := by
  unfold destroyS
  rw [h.nodes, h.kids]
  split
  · exact ⟨rfl, h⟩
  · rename_i nd _
    split
    · exact ⟨rfl, h⟩
    · have h1 := killAll_sim hL (s.kids a) c s s' h
      revert h1
      generalize killAll (lowN E n).destroy (s.kids a) c s = x
      generalize killAll (lowN (E.map (mapPg ti tt)) n).destroy (s.kids a) c s' = y
      obtain ⟨o, s1⟩ := x
      obtain ⟨o', s1'⟩ := y
      rintro ⟨h1, h2⟩
      dsimp only at h1 h2; subst h1
      cases o with
      | some e => exact ⟨rfl, h2⟩
      | none =>
        dsimp only
        have h3 := tear_sim hB hL hg a c (h2.unlink nd.kind)
        revert h3
        generalize tear E (lowN E n) a c { s1 with w := unlink nd.kind s1.w } = x
        generalize tear (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) a c { s1' with w := unlink nd.kind s1'.w } = y
        obtain ⟨o, s2⟩ := x
        obtain ⟨o', s2'⟩ := y
        rintro ⟨h3, h4⟩
        dsimp only at h3 h4; subst h3
        cases o with
        | some e => exact ⟨rfl, h4⟩
        | none => exact ⟨rfl, h4.upd _ _⟩

theorem runE_sim (a e : Nat) (x : Pkg06Props08.Eff P) {s s' : S P} (h : R A (mapPg ti tt) (Labels N) s s') :
    Same A (mapPg ti tt) (Labels N) (runE E (lowN E n) a e x s) (runE (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) a e x s') := by
  unfold runE
  rw [h.kids]
  have h1 := killAll_sim hL (s.kids a) ⟨some a, false⟩ s s' h
  revert h1
  generalize killAll (lowN E n).destroy (s.kids a) ⟨some a, false⟩ s = p
  generalize killAll (lowN (E.map (mapPg ti tt)) n).destroy (s.kids a) ⟨some a, false⟩ s' = y
  obtain ⟨o, s1⟩ := p
  obtain ⟨o', s1'⟩ := y
  rintro ⟨h1, h2⟩
  dsimp only at h1 h2; subst h1
  cases o with
  | some e => exact ⟨rfl, h2⟩
  | none =>
    dsimp only
    have h3 := tear_sim hB hL hg a ⟨some a, false⟩ h2
    revert h3
    generalize tear E (lowN E n) a ⟨some a, false⟩ s1 = p
    generalize tear (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) a ⟨some a, false⟩ s1' = y
    obtain ⟨o, s2⟩ := p
    obtain ⟨o', s2'⟩ := y
    rintro ⟨h3, h4⟩
    dsimp only at h3 h4; subst h3
    cases o with
    | some e => exact ⟨rfl, h4⟩
    | none =>
      dsimp only
      rw [h4.isDead]
      split
      · exact ⟨rfl, h4⟩
      · have h5 := runPg_sim hL hg (E.B x.body) (hB x.body) ⟨some a, false⟩ _ _ (h4.enterEff e x)
        rw [show (E.map (mapPg ti tt)).B x.body = mapPg ti tt (E.B x.body) from rfl, show (E.map (mapPg ti tt)).T = E.T from rfl, ← h5.1, h5.2.isDead]
        have h6 := fun (d : Bool) (t : Option Nat) => (h4.commitEff h5.2 e x d).upd a (fun nd => { nd with td := t })
        split
        · exact tear_sim hB hL hg a _ (h6 _ _)
        · exact ⟨rfl, h6 _ _⟩

theorem pass_sim : ∀ (ns : List Nat) (s s' : S P), R A (mapPg ti tt) (Labels N) s s' →
    Same A (mapPg ti tt) (Labels N) (pass E (lowN E n) ns s) (pass (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) ns s')
  | [], _, _, h => ⟨rfl, h⟩
  | a :: ns, s, s', h => by
    unfold pass
    rw [h.userAt]
    split
    · rename_i e x _
      rw [show (E.map (mapPg ti tt)).C = E.C from rfl, h.needs]
      split
      · have h1 := runE_sim hB hL hg a e x h
        revert h1
        generalize runE E (lowN E n) a e x s = p
        generalize runE (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) a e x s' = y
        obtain ⟨o, s1⟩ := p
        obtain ⟨o', s1'⟩ := y
        rintro ⟨h1, h2⟩
        dsimp only at h1 h2; subst h1
        cases o with
        | some e => exact ⟨rfl, h2⟩
        | none => exact pass_sim ns _ _ h2
      · exact pass_sim ns _ _ h
    · exact pass_sim ns _ _ h

theorem flushS_sim {s s' : S P} (h : R A (mapPg ti tt) (Labels N) s s') :
    Same A (mapPg ti tt) (Labels N) (flushS E (lowN E n) s) (flushS (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) s') := by
  unfold flushS
  rw [show (E.map (mapPg ti tt)).C = E.C from rfl, h.due, h.nodes]
  split
  · have h1 := pass_sim hB hL hg (List.range s.nodes.length) s s' h
    revert h1
    generalize pass E (lowN E n) (List.range s.nodes.length) s = p
    generalize pass (E.map (mapPg ti tt)) (lowN (E.map (mapPg ti tt)) n) (List.range s.nodes.length) s' = y
    obtain ⟨o, s1⟩ := p
    obtain ⟨o', s1'⟩ := y
    rintro ⟨h1, h2⟩
    dsimp only at h1 h2; subst h1
    cases o with
    | some e => exact ⟨rfl, h2⟩
    | none => exact hL.flush _ _ h2
  · exact ⟨rfl, h⟩

end low

theorem lowN_sim {E : U P} (hB : ∀ b, Labels N (E.B b))
    (hg : ∀ n, LowSim A (mapPg ti tt) (Labels N) (lowN E n) (lowN (E.map (mapPg ti tt)) n) → Good A N ti tt E (E.map (mapPg ti tt)) n) :
    ∀ n, LowSim A (mapPg ti tt) (Labels N) (lowN E n) (lowN (E.map (mapPg ti tt)) n)
  | 0 => ⟨fun _ _ h => ⟨rfl, h⟩, fun _ _ _ _ h => ⟨rfl, h⟩⟩
  | n + 1 => ⟨fun _ _ h => flushS_sim hB (lowN_sim hB hg n) (hg n (lowN_sim hB hg n)) h,
      fun a c _ _ h => destroyS_sim hB (lowN_sim hB hg n) (hg n (lowN_sim hB hg n)) a c h⟩

/-- A task with the changed program. -/
def Task.map (T : Pg P → Pg P) : Task P → Task P
  | .code p => .code (T p)
  | .micro => .micro
  | .flush => .flush

/-- `N` holds for every label in the code of a task. -/
def Task.Labels (N : Pg P → Prop) : Task P → Prop
  | .code p => Pkg06Props09.Labels N p
  | _ => True

/-- **The two programs do the same in every history**: see the header. -/
theorem history_sim {E : U P} (hB : ∀ b, Labels N (E.B b))
    (hg : ∀ n, LowSim A (mapPg ti tt) (Labels N) (lowN E n) (lowN (E.map (mapPg ti tt)) n) → Good A N ti tt E (E.map (mapPg ti tt)) n) (n : Nat) :
    ∀ (ts : List (Task P)), (∀ t ∈ ts, t.Labels N) → ∀ s s' : S P, R A (mapPg ti tt) (Labels N) s s' →
      R A (mapPg ti tt) (Labels N) (history E n ts s) (history (E.map (mapPg ti tt)) n (ts.map (Task.map (mapPg ti tt))) s')
  | [], _, _, _, h => h
  | t :: ts, hts, s, s', h => by
    have hL := lowN_sim hB hg n
    refine history_sim hB hg n ts (fun t ht => hts t (List.mem_cons_of_mem _ ht)) _ _ ?_
    have ht := hts t (List.mem_cons_self ..)
    cases t with
    | code p => exact (runPg_sim hL (hg n hL) p ht .top _ _ h.free).2
    | micro =>
      obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h
      unfold task Task.map
      dsimp only
      cases hm : s.micro with
      | nil => exact ⟨t', m, tl, by rw [hm]; rfl, hw, hG, hd⟩
      | cons q qs =>
        rw [hm] at hG
        exact (runPg_sim hL (hg n hL) q (hG q (List.mem_cons_self ..)) .top _ _
          (R.free (s := { s with micro := qs }) (s' := ⟨tr s.w t', s.nodes, qs.map (mapPg ti tt), m, tl⟩)
            ⟨t', m, tl, rfl, hw, fun x hx => hG x (List.mem_cons_of_mem _ hx), hd⟩)).2
    | flush =>
      unfold task Task.map
      dsimp only
      by_cases hr : E.mode.server = true
      · rw [ite_eq_left hr, ite_eq_left (show (E.map (mapPg ti tt)).mode.server = true from hr)]; exact h
      · rw [ite_eq_right hr, ite_eq_right (show ¬ (E.map (mapPg ti tt)).mode.server = true from hr)]; exact (hL.flush _ _ h.free).2

end sim

end SvelteReactivity.Pkg06Props09
