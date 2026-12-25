/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-02: the theorems about
  `prefersReducedMotion` (lib.motion.reduced.instance, lib.motion.reduced.current,
  lib.motion.reduced.reactive, lib.motion.reduced.server). They hold for every program (`reach`), every
  answer of the host to `matchMedia`, and both orders of the queued tasks (`World.fifo`).
-/
import SvelteStdlib.Pkg21StdlibMotion02Frame

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg21StdlibMotion02

open Subscriber

/-! ### Effects in a flush -/

/-- The effect `e` has been destroyed. -/
def Dead (w : World) (e : Nat) : Prop := ∃ E, w.effs[e]? = some E ∧ E.alive = false

/-- What holds of an effect that exists: its dependencies fit its reads, and it has none before its first run. -/
def EffOk (is : List Inst) (E : Efx) : Prop := E.alive = true → Fit is E.deps E.reads ∧ (E.ran = false → E.reads = [])

def FitEffs (w : World) : Prop := ∀ (e : Nat) (E : Efx), w.effs[e]? = some E → EffOk w.insts E

/-- `Ext`, for steps that may run effects: an effect is unchanged or has run. -/
structure FExt (w w' : World) : Prop where
  ext : Ext w w'
  fitE : FitEffs w → FitEffs w'
  alive : ∀ e : Nat, (w'.effs[e]?).map (·.alive) = (w.effs[e]?).map (·.alive)
  eff : ∀ e : Nat, w'.effs[e]? = w.effs[e]? ∨ runs w e < runs w' e

theorem Same.fext {w w' : World} (h : Same w w') : FExt w w' :=
  ⟨h.ext, fun hf e E he ha => by rw [h.effs] at he; exact ⟨h.ext.i.fit (hf e E he ha).1, (hf e E he ha).2⟩,
   fun e => by rw [h.effs], fun e => .inl (by rw [h.effs])⟩

theorem FExt.refl (w : World) : FExt w w := (Same.refl w).fext

theorem FExt.trans {a b c : World} (h : FExt a b) (k : FExt b c) : FExt a c :=
  ⟨h.ext.trans k.ext, fun x => k.fitE (h.fitE x), fun e => (k.alive e).trans (h.alive e), fun e => by
    rcases k.eff e with k' | k'
    · rcases h.eff e with h' | h'
      · exact .inl (k'.trans h')
      · exact .inr (Nat.lt_of_lt_of_le h' (k.ext.runs e))
    · exact .inr (Nat.lt_of_le_of_lt (h.ext.runs e) k')⟩

theorem runEff_fext (w : World) (e : Nat) (E : Efx) (he : w.effs[e]? = some E) :
    FExt w (runEff w e E) ∧ runs w e < runs (runEff w e E) e := by
  unfold runEff
  dsimp only
  have h0 := tearAll_same w E.subs
  obtain ⟨h1, h2⟩ := exec_ok readDer readDer_same readDer_some E.body _ (accOk_start (tearAll w E.subs))
  have h3 := h0.trans h1
  revert h2 h3
  generalize exec readDer E.body { w := tearAll w E.subs } = r
  rintro ⟨h2, hg⟩ h3
  have hlt := (List.getElem?_eq_some_iff.mp he).1
  have hm : FExt r.1.w { r.1.w with
      effs := r.1.w.effs.set e { E with ran := true, deps := r.1.deps, subs := r.1.subs, reads := r.1.reads },
      log := r.1.w.log ++ [.run e r.1.reads r.2] } ∧ runs r.1.w e < runs { r.1.w with
      effs := r.1.w.effs.set e { E with ran := true, deps := r.1.deps, subs := r.1.subs, reads := r.1.reads },
      log := r.1.w.log ++ [.run e r.1.reads r.2] } e := by
    have hc : runs r.1.w e < runs { r.1.w with
      effs := r.1.w.effs.set e { E with ran := true, deps := r.1.deps, subs := r.1.subs, reads := r.1.reads },
      log := r.1.w.log ++ [.run e r.1.reads r.2] } e := by simp [runs, List.countP_append, isRun]
    refine ⟨⟨Ext.mk (ExtI.refl _) rfl rfl rfl rfl (fun e' => ?_) (fun d => ?_) ⟨_, rfl, fun en hm => ?_⟩ id (fun d h => .inl h),
      ?_, ?_, ?_⟩, hc⟩
    · simp [runs, List.countP_append]
    · simp [evals, List.countP_append]
    · simp only [List.mem_singleton] at hm; subst hm; exact hg
    · intro hf e' E' he' ha
      simp only [List.getElem?_set] at he'
      split at he'
      · split at he'
        · cases he'; exact ⟨h2, by simp⟩
        · cases he'
      · exact hf e' E' he' ha
    · intro e'
      simp only [List.getElem?_set]
      split
      · rename_i h; subst h
        rw [h3.effs, he]; simp [hlt]
      · rfl
    · intro e'
      by_cases h : e = e'
      · subst h; exact .inr hc
      · exact .inl (by simp only [List.getElem?_set, ite_eq_right h])
  have hd := disconnectAll_same { r.1.w with
      effs := r.1.w.effs.set e { E with ran := true, deps := r.1.deps, subs := r.1.subs, reads := r.1.reads },
      log := r.1.w.log ++ [.run e r.1.reads r.2] }
  exact ⟨(h3.fext.trans hm.1).trans hd.fext,
    Nat.lt_of_le_of_lt (h3.ext.runs e) (Nat.lt_of_lt_of_le hm.2 (hd.ext.runs e))⟩

theorem visit_fext (w : World) (e : Nat) : FExt w (visit w e) := by
  unfold visit
  split
  · exact FExt.refl w
  · rename_i E he
    split
    · split
      · have hs := checkDeps_same E.deps w
        dsimp only
        split
        · exact hs.fext.trans (runEff_fext _ e E (by rw [hs.effs]; exact he)).1
        · exact hs.fext
      · exact (runEff_fext w e E he).1
    · exact FExt.refl w

/-- An effect with a stale recorded version is dirty. -/
theorem checkDeps_stale : ∀ (ps : List (Dep × Nat)) (w : World), StaleDeps w.insts ps → (checkDeps w ps).2 = true
  | [], _, ⟨_, _, hm, _⟩ => by simp at hm
  | (p, v) :: ps, w, ⟨i, n, hm, hs⟩ => by
    rcases List.mem_cons.mp hm with hm' | hm'
    · cases hm'
      obtain ⟨o, ho, hlt⟩ := hs
      have : ¬ curVer w (.ver i) = some v := by simp only [curVer, ho, Option.map_some, Option.some.injEq]; omega
      simp only [checkDeps, ite_eq_right this]
    · cases p with
      | der d =>
        simp only [checkDeps]
        split
        · exact checkDeps_stale ps _ ((refresh_same w d).ext.i.staleDeps ⟨i, n, hm', hs⟩)
        · rfl
      | ver j => simp only [checkDeps]; split; exact checkDeps_stale ps w ⟨i, n, hm', hs⟩; rfl
      | st x => simp only [checkDeps]; split; exact checkDeps_stale ps w ⟨i, n, hm', hs⟩; rfl

/-- An effect that depends on a stale derived is dirty, or the derived is evaluated in the check. -/
theorem checkDeps_der (d n : Nat) : ∀ (ps : List (Dep × Nat)) (w : World), (Dep.der d, n) ∈ ps → StaleDer w d →
    (checkDeps w ps).2 = true ∨ evals w d < evals (checkDeps w ps).1 d
  | [], _, hm, _ => by simp at hm
  | (p, v) :: ps, w, hm, hs => by
    rcases List.mem_cons.mp hm with hm' | hm'
    · cases hm'
      have h1 := refresh_evals w d hs
      simp only [checkDeps]
      split
      · exact .inr (Nat.lt_of_lt_of_le h1 ((checkDeps_same ps _).ext.evals d))
      · exact .inl rfl
    · cases p with
      | der d' =>
        have h0 := (refresh_same w d').ext
        simp only [checkDeps]
        split
        · rcases h0.der d hs with h | h
          · rcases checkDeps_der d n ps _ hm' h with h | h
            · exact .inl h
            · exact .inr (Nat.lt_of_le_of_lt (h0.evals d) h)
          · exact .inr (Nat.lt_of_lt_of_le h ((checkDeps_same ps _).ext.evals d))
        · exact .inl rfl
      | ver j => simp only [checkDeps]; split; exact checkDeps_der d n ps w hm' hs; exact .inl rfl
      | st x => simp only [checkDeps]; split; exact checkDeps_der d n ps w hm' hs; exact .inl rfl

/-- The effect `e` exists, has run, and is `E`. -/
def Ran (w : World) (e : Nat) (E : Efx) : Prop := w.effs[e]? = some E ∧ E.alive = true ∧ E.ran = true

theorem visit_stale (w : World) (e : Nat) (E : Efx) (h : Ran w e E) (hs : StaleDeps w.insts E.deps) :
    runs w e < runs (visit w e) e := by
  obtain ⟨he, ha, hr⟩ := h
  unfold visit
  simp only [he, ha, hr, ite_true, checkDeps_stale E.deps w hs]
  have hs := checkDeps_same E.deps w
  exact Nat.lt_of_le_of_lt (hs.ext.runs e) (runEff_fext _ e E (by rw [hs.effs]; exact he)).2

theorem visit_der (w : World) (e : Nat) (E : Efx) (h : Ran w e E) (d n : Nat) (hm : (Dep.der d, n) ∈ E.deps)
    (hs : StaleDer w d) : runs w e < runs (visit w e) e ∨ evals w d < evals (visit w e) d := by
  obtain ⟨he, ha, hr⟩ := h
  have hc := checkDeps_same E.deps w
  unfold visit
  simp only [he, ha, hr, ite_true]
  split
  · exact .inl (Nat.lt_of_le_of_lt (hc.ext.runs e) (runEff_fext _ e E (by rw [hc.effs]; exact he)).2)
  · rename_i h
    exact .inr ((checkDeps_der d n E.deps w hm hs).resolve_left h)

theorem visits_fext (l : List Nat) (w : World) : FExt w (l.foldl visit w) :=
  foldl_rel FExt FExt.refl FExt.trans visit visit_fext l w

/-- In the pass over the effects, an effect with a stale recorded version runs. -/
theorem visits_stale (e : Nat) (E : Efx) : ∀ (l : List Nat) (w : World), e ∈ l → Ran w e E → StaleDeps w.insts E.deps →
    runs w e < runs (l.foldl visit w) e
  | [], _, h, _, _ => by simp at h
  | a :: l, w, hm, hr, hs => by
    have hv := visit_fext w a
    have hl := (visits_fext l (visit w a)).ext.runs e
    by_cases h : e = a
    · subst h; exact Nat.lt_of_lt_of_le (visit_stale w e E hr hs) hl
    · have hm := (List.mem_cons.mp hm).resolve_left h
      rcases hv.eff e with h' | h'
      · exact Nat.lt_of_le_of_lt (hv.ext.runs e)
          (visits_stale e E l _ hm ⟨h'.trans hr.1, hr.2⟩ (hv.ext.i.staleDeps hs))
      · exact Nat.lt_of_lt_of_le h' hl

/-- In the pass over the effects, a stale derived that an effect depends on is evaluated, or the effect runs. -/
theorem visits_der (e : Nat) (E : Efx) (d n : Nat) (hd : (Dep.der d, n) ∈ E.deps) : ∀ (l : List Nat) (w : World),
    e ∈ l → Ran w e E → StaleDer w d → runs w e < runs (l.foldl visit w) e ∨ evals w d < evals (l.foldl visit w) d
  | [], _, h, _, _ => by simp at h
  | a :: l, w, hm, hr, hs => by
    have hv := visit_fext w a
    have hl := (visits_fext l (visit w a)).ext
    have lift : runs w e < runs (visit w a) e ∨ evals w d < evals (visit w a) d →
        runs w e < runs (l.foldl visit (visit w a)) e ∨ evals w d < evals (l.foldl visit (visit w a)) d :=
      Or.imp (Nat.lt_of_lt_of_le · (hl.runs e)) (Nat.lt_of_lt_of_le · (hl.evals d))
    by_cases h : e = a
    · subst h; exact lift (visit_der w e E hr d n hd hs)
    · have hm := (List.mem_cons.mp hm).resolve_left h
      rcases hv.eff e with h' | h'
      · rcases hv.ext.der d hs with h1 | h1
        · exact (visits_der e E d n hd l _ hm ⟨h'.trans hr.1, hr.2⟩ h1).imp
            (Nat.lt_of_le_of_lt (hv.ext.runs e)) (Nat.lt_of_le_of_lt (hv.ext.evals d))
        · exact lift (.inr h1)
      · exact lift (.inl h')

theorem FExt.congr {w a b : World} (h : FExt w a) (hi : b.insts = a.insts) (hv : b.v = a.v) (he : b.env = a.env)
    (hc : b.calls = a.calls) (hd : b.ders = a.ders) (hl : b.log = a.log) (hf : b.effs = a.effs) : FExt w b where
  ext := h.ext.congr hi hv he hc hd hl
  fitE := by unfold FitEffs; rw [hi, hf]; exact h.fitE
  alive := by rw [hf]; exact h.alive
  eff e := by unfold runs; rw [hf, hl]; exact h.eff e

theorem flush_fext (w : World) : FExt w (flush w) := by
  unfold flush
  split
  · exact FExt.congr (((runTasks_same w w.late).fext.trans (visits_fext _ _)).trans (runTasks_same _ []).fext)
      rfl rfl rfl rfl rfl rfl rfl
  · exact FExt.refl w

theorem flush_runs {w : World} (hv : w.v = .client) (x : Nat) :
    runs (flush w) x = runs (runTasks ((List.range w.effs.length).foldl visit (runTasks w w.late)) []) x ∧
    evals (flush w) x = evals (runTasks ((List.range w.effs.length).foldl visit (runTasks w w.late)) []) x := by
  simp only [flush, hv]; exact ⟨rfl, rfl⟩

/-- A flush runs every effect that has a stale recorded version. -/
theorem flush_stale (w : World) (hv : w.v = .client) (e : Nat) (E : Efx) (h : Ran w e E) (hs : StaleDeps w.insts E.deps) :
    runs w e < runs (flush w) e := by
  have h0 := runTasks_same w w.late
  have hlt := (List.getElem?_eq_some_iff.mp h.1).1
  rw [(flush_runs hv e).1]
  exact Nat.lt_of_le_of_lt (h0.ext.runs e) (Nat.lt_of_lt_of_le
    (visits_stale e E _ _ (List.mem_range.mpr hlt) ⟨by rw [h0.effs]; exact h.1, h.2⟩ (h0.ext.i.staleDeps hs))
    ((runTasks_same _ []).ext.runs e))

/-- A flush evaluates a stale derived that an effect depends on, or runs the effect. -/
theorem flush_der (w : World) (hv : w.v = .client) (e : Nat) (E : Efx) (h : Ran w e E) (d n : Nat)
    (hd : (Dep.der d, n) ∈ E.deps) (hs : StaleDer w d) : runs w e < runs (flush w) e ∨ evals w d < evals (flush w) d := by
  have h0 := runTasks_same w w.late
  have h1 := (runTasks_same ((List.range w.effs.length).foldl visit (runTasks w w.late)) []).ext
  have hlt := (List.getElem?_eq_some_iff.mp h.1).1
  rw [(flush_runs hv e).1, (flush_runs hv d).2]
  rcases h0.ext.der d hs with hs | hs
  · exact (visits_der e E d n hd _ _ (List.mem_range.mpr hlt) ⟨by rw [h0.effs]; exact h.1, h.2⟩ hs).imp
      (fun x => Nat.lt_of_le_of_lt (h0.ext.runs e) (Nat.lt_of_lt_of_le x (h1.runs e)))
      (fun x => Nat.lt_of_le_of_lt (h0.ext.evals d) (Nat.lt_of_lt_of_le x (h1.evals d)))
  · exact .inr (Nat.lt_of_lt_of_le hs (Nat.le_trans ((visits_fext _ _).ext.evals d) (h1.evals d)))

/-! ### Operations -/

/-- The invariant of every reachable state. -/
structure Inv (w : World) : Prop where
  lis : Lis w.insts
  ders : FitDers w
  effs : FitEffs w

/-- The relation between the state before and after any operations. -/
structure Fwd (w w' : World) : Prop where
  v : w'.v = w.v
  inv : Inv w → Inv w'
  stale : ∀ i n, Stale w.insts i n → Stale w'.insts i n
  runs : ∀ e, runs w e ≤ runs w' e
  evals : ∀ d, evals w d ≤ evals w' d
  der : ∀ d, StaleDer w d → StaleDer w' d ∨ Pkg21StdlibMotion02.evals w d < Pkg21StdlibMotion02.evals w' d
  dead : ∀ e, Dead w e → Dead w' e
  eff : ∀ e E, w.effs[e]? = some E → w'.effs[e]? = some E ∨ Pkg21StdlibMotion02.runs w e < Pkg21StdlibMotion02.runs w' e ∨ Dead w' e

theorem FExt.fwd {w w' : World} (h : FExt w w') : Fwd w w' where
  v := h.ext.v
  inv hi := ⟨h.ext.i.lis hi.lis, h.ext.fit hi.ders, h.fitE hi.effs⟩
  stale := h.ext.i.stale
  runs := h.ext.runs
  evals := h.ext.evals
  der := h.ext.der
  dead := by
    rintro e ⟨E, he, ha⟩
    have := h.alive e
    rw [he] at this
    cases hx : w'.effs[e]? with
    | none => simp [hx] at this
    | some E' => exact ⟨E', hx, by simpa [hx, ha] using this⟩
  eff e E he := (h.eff e).imp (·.trans he) .inl

theorem Fwd.refl (w : World) : Fwd w w := (FExt.refl w).fwd

theorem Fwd.trans {a b c : World} (h : Fwd a b) (k : Fwd b c) : Fwd a c where
  v := k.v.trans h.v
  inv x := k.inv (h.inv x)
  stale i n x := k.stale i n (h.stale i n x)
  runs e := Nat.le_trans (h.runs e) (k.runs e)
  evals d := Nat.le_trans (h.evals d) (k.evals d)
  der d hs := by
    rcases h.der d hs with hs | hl
    · rcases k.der d hs with hs | hl
      · exact .inl hs
      · exact .inr (Nat.lt_of_le_of_lt (h.evals d) hl)
    · exact .inr (Nat.lt_of_lt_of_le hl (k.evals d))
  dead e x := k.dead e (h.dead e x)
  eff e E he := by
    rcases h.eff e E he with h1 | h1 | h1
    · rcases k.eff e E h1 with k1 | k1 | k1
      · exact .inl k1
      · exact .inr (.inl (Nat.lt_of_le_of_lt (h.runs e) k1))
      · exact .inr (.inr k1)
    · exact .inr (.inl (Nat.lt_of_lt_of_le h1 (k.runs e)))
    · exact .inr (.inr (k.dead e h1))

/-- A change of the objects that keeps recorded versions. -/
theorem Fwd.ofInsts {w w' : World} (hv : w'.v = w.v) (hd : w'.ders = w.ders) (he : w'.effs = w.effs) (hl : w'.log = w.log)
    (h1 : ∀ i n, Rec w.insts i n → Rec w'.insts i n) (h2 : ∀ i n, Stale w.insts i n → Stale w'.insts i n)
    (h3 : ∀ i, NoList w.insts i → NoList w'.insts i) (h4 : Lis w.insts → Lis w'.insts) : Fwd w w' where
  v := hv
  inv hi := ⟨h4 hi.lis, fun d D x => fit_mono h1 h3 (hi.ders d D (by rw [← hd]; exact x)),
    fun e E x ha => let y := hi.effs e E (by rw [← he]; exact x) ha; ⟨fit_mono h1 h3 y.1, y.2⟩⟩
  stale := h2
  runs e := by unfold Pkg21StdlibMotion02.runs; rw [hl]; exact Nat.le_refl _
  evals e := by unfold Pkg21StdlibMotion02.evals; rw [hl]; exact Nat.le_refl _
  der := by
    rintro d ⟨D, x, i, n, hm, hs⟩
    exact .inl ⟨D, by rw [hd]; exact x, i, n, hm, h2 i n hs⟩
  dead := by rintro e ⟨E, x, ha⟩; exact ⟨E, by rw [he]; exact x, ha⟩
  eff e E x := .inl (by rw [he]; exact x)

theorem append_get {α : Type} {l : List α} {i : Nat} {a x : α} (h : l[i]? = some a) : (l ++ [x])[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem append_cases {α : Type} {l : List α} {i : Nat} {a x : α} (h : (l ++ [x])[i]? = some a) : l[i]? = some a ∨ a = x := by
  rw [List.getElem?_append] at h
  split at h
  · exact .inl h
  · right
    cases hk : i - l.length with
    | zero => simp [hk] at h; exact h.symm
    | succ n => simp [hk] at h

/-- A new object. -/
theorem Fwd.new {w w' : World} (o : Inst) (hi : w'.insts = w.insts ++ [o]) (ho : ∀ l, o.list = some l → l.listeners = 0)
    (hc : o.sub.count = 0) (hv : w'.v = w.v) (hd : w'.ders = w.ders) (he : w'.effs = w.effs) (hl : w'.log = w.log) :
    Fwd w w' := by
  refine Fwd.ofInsts hv hd he hl ?_ ?_ ?_ ?_ <;> rw [hi]
  · rintro i n ⟨x, h, r⟩; exact ⟨x, append_get h, r⟩
  · rintro i n ⟨x, h, r⟩; exact ⟨x, append_get h, r⟩
  · rintro i ⟨x, h, r⟩; exact ⟨x, append_get h, r⟩
  · intro h i x l hx hl
    rcases append_cases hx with hx | rfl
    · exact h i x l hx hl
    · simp [ho l hl, hc]

theorem construct_fwd (w : World) (c : String × String) (q : String) (fb : Option Bool) (m : String → Bool) :
    Fwd w (construct w c q fb m) := by
  unfold construct
  split
  · exact Fwd.new _ rfl (by intro l h; cases h; rfl) rfl rfl rfl rfl rfl
  · split
    · exact Fwd.new _ rfl (by intro l h; cases h) rfl rfl rfl rfl rfl
    · exact Fwd.new _ rfl (by intro l h; cases h) rfl rfl rfl rfl rfl

theorem host_get (w : World) (i : Nat) (b : Bool) (j : Nat) :
    (w.insts.modify i (·.host b))[j]? = if i = j then (w.insts[j]?).map (·.host b) else w.insts[j]? := by
  rw [List.getElem?_modify]; split <;> simp

theorem host_fwd (w : World) (i : Nat) (b : Bool) : Fwd w { w with insts := w.insts.modify i (·.host b) } := by
  have hg := host_get w i b
  refine Fwd.ofInsts rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · rintro j n ⟨x, h, r⟩
    by_cases e : i = j
    · exact ⟨x.host b, by simp only [hg, ite_eq_left e, h]; rfl, by simpa [Inst.host] using r⟩
    · exact ⟨x, by simp only [hg, ite_eq_right e, h], r⟩
  · rintro j n ⟨x, h, r⟩
    by_cases e : i = j
    · exact ⟨x.host b, by simp only [hg, ite_eq_left e, h]; rfl, r⟩
    · exact ⟨x, by simp only [hg, ite_eq_right e, h], r⟩
  · rintro j ⟨x, h, r⟩
    by_cases e : i = j
    · exact ⟨x.host b, by simp only [hg, ite_eq_left e, h]; rfl, by simp [Inst.host, r]⟩
    · exact ⟨x, by simp only [hg, ite_eq_right e, h], r⟩
  · intro h j x l hx hl
    simp only [hg] at hx
    split at hx
    · cases hy : w.insts[j]? with
      | none => simp [hy] at hx
      | some y =>
        simp only [hy, Option.map_some, Option.some.injEq] at hx
        subst hx
        cases hz : y.list with
        | none => simp [Inst.host, hz] at hl
        | some z =>
          simp only [Inst.host, hz, Option.map_some, Option.some.injEq] at hl
          subst hl
          exact h j y z hy hz
    · exact h j x l hx hl

theorem effect_fwd (w : World) (b : Body) : Fwd w (ensureBatch { w with effs := w.effs ++ [{ body := b }] }) where
  v := rfl
  inv hi := ⟨hi.lis, hi.ders, fun e E he ha => by
    rcases append_cases he with he | rfl
    · exact hi.effs e E he ha
    · exact ⟨⟨by simp, by simp, by simp⟩, fun _ => rfl⟩⟩
  stale _ _ h := h
  runs _ := Nat.le_refl _
  evals _ := Nat.le_refl _
  der _ h := .inl h
  dead := by rintro e ⟨E, he, ha⟩; exact ⟨E, append_get he, ha⟩
  eff e E he := .inl (append_get he)

theorem derived_fwd (w : World) (b : Body) : Fwd w { w with ders := w.ders ++ [{ body := b }] } where
  v := rfl
  inv hi := ⟨hi.lis, fun d D hd => by
    rcases append_cases hd with hd | rfl
    · exact hi.ders d D hd
    · exact ⟨by simp, by simp, by simp⟩, hi.effs⟩
  stale _ _ h := h
  runs _ := Nat.le_refl _
  evals _ := Nat.le_refl _
  der := by rintro d ⟨D, hd, hs⟩; exact .inl ⟨D, append_get hd, hs⟩
  dead _ h := h
  eff _ _ he := .inl he

theorem destroy_fwd (w : World) (e : Nat) (E : Efx) (he : w.effs[e]? = some E) :
    Fwd w (disconnectAll { tearAll w E.subs with effs := w.effs.set e { E with alive := false, subs := [], deps := [] } }) := by
  have h0 := tearAll_same w E.subs
  have hlt := (List.getElem?_eq_some_iff.mp he).1
  have h1 : Fwd (tearAll w E.subs) { tearAll w E.subs with effs := w.effs.set e { E with alive := false, subs := [], deps := [] } } := {
    v := rfl
    inv := fun hi => ⟨hi.lis, hi.ders, fun e' E' he' ha => by
      simp only [List.getElem?_set] at he'
      split at he'
      · simp only [hlt, ite_true, Option.some.injEq] at he'
        subst he'; simp at ha
      · exact hi.effs e' E' (by rw [h0.effs]; exact he') ha⟩
    stale := fun _ _ h => h
    runs := fun _ => Nat.le_refl _
    evals := fun _ => Nat.le_refl _
    der := fun _ h => .inl h
    dead := by
      rintro e' ⟨E', he', ha⟩
      rw [h0.effs] at he'
      by_cases h : e = e'
      · subst h; exact ⟨{ E with alive := false, subs := [], deps := [] }, by simp [hlt], rfl⟩
      · exact ⟨E', by simp only [List.getElem?_set, ite_eq_right h]; exact he', ha⟩
    eff := by
      intro e' E' he'
      rw [h0.effs] at he'
      by_cases h : e = e'
      · subst h; exact .inr (.inr ⟨{ E with alive := false, subs := [], deps := [] }, by simp [hlt], rfl⟩)
      · exact .inl (by simp only [List.getElem?_set, ite_eq_right h]; exact he') }
  exact (h0.fext.fwd.trans h1).trans (disconnectAll_same _).fext.fwd

theorem Fwd.congr {w a b : World} (h : Fwd w a) (hv : b.v = a.v) (hi : b.insts = a.insts) (hd : b.ders = a.ders)
    (he : b.effs = a.effs) (hl : b.log = a.log) : Fwd w b := by
  refine h.trans (Fwd.ofInsts hv hd he hl ?_ ?_ ?_ ?_) <;> rw [hi]
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  · exact fun _ h => h
  · exact id

theorem step_fwd (w : World) (o : Op) : Fwd w (step w o).1 := by
  cases o with
  | new q fb m =>
    simp only [step]; split
    · exact construct_fwd _ _ _ _ _
    · exact Fwd.refl w
  | host i b => exact host_fwd w i b
  | change i =>
    simp only [step]; split
    · exact (dispatch_same w i).fext.fwd
    · exact (dispatch_same w i).fext.fwd.congr rfl rfl rfl rfl rfl
  | effect b => exact effect_fwd w b
  | destroy e =>
    simp only [step]; split
    · rename_i E he; exact (destroy_fwd w e E he).congr rfl rfl rfl rfl rfl
    · exact Fwd.refl w
  | derived b => exact derived_fwd w b
  | readDer d => exact (refresh_same w d).fext.fwd.congr rfl rfl rfl rfl rfl
  | state b => exact (Fwd.refl w).congr rfl rfl rfl rfl rfl
  | set x b =>
    simp only [step]; split
    · split
      · exact Fwd.refl w
      · exact (Fwd.refl w).congr rfl rfl rfl rfl rfl
    · exact Fwd.refl w
  | flush => exact (flush_fext w).fwd
  | cur i => exact Fwd.refl w
  | isMediaQuery i => exact Fwd.refl w
  | listeners i => exact Fwd.refl w
  | calls => exact Fwd.refl w
  | names s => exact Fwd.refl w
  | typeof s n => exact Fwd.refl w

theorem after_nil (w : World) : after w [] = w := rfl
theorem after_cons (w : World) (o : Op) (os : List Op) : after w (o :: os) = after (step w o).1 os := rfl
theorem after_append : ∀ (a : List Op) (w : World) (b : List Op), after w (a ++ b) = after (after w a) b
  | [], _, _ => rfl
  | o :: a, w, b => by rw [List.cons_append, after_cons, after_append a, after_cons]

theorem after_fwd : ∀ (ops : List Op) (w : World), Fwd w (after w ops)
  | [], w => Fwd.refl w
  | o :: ops, w => (step_fwd w o).trans (after_fwd ops _)

/-! ### The objects under any program -/

/-- The part of an object that no operation changes. -/
def Inst.fixed (o : Inst) : (String × String) × Option String × Option Bool := (o.cls, o.list.map (·.media), o.own)

theorem fixed_shape (o : Inst) : o.fixed = (o.shape.1, o.shape.2.1.map (·.1), o.shape.2.2) := by
  rcases o with ⟨c, l, b, s⟩; cases l <;> rfl

/-- The value of `current` of the object `i` after an operation, given the one before it: only the host changes it. -/
def hostVal (i : Nat) (v : Val) : Op → Val
  | .host j b => if j = i then some b else v
  | _ => v

/-- The `matches` value that a list has after a program that starts with the value `b`: the last one that
    the host gave it. -/
def lastHost (i : Nat) (b : Bool) : List Op → Bool
  | [] => b
  | .host j b' :: os => lastHost i (if j = i then b' else b) os
  | _ :: os => lastHost i b os

/-- What one operation does to an existing object, to the module bindings, to the calls of
    `matchMedia`, and which entries it adds to the log: every read of `current` in a run of an effect
    or an evaluation of a derived gave the value that the object has. -/
theorem step_obj (w : World) (o : Op) :
    (step w o).1.env = w.env ∧
    (∀ i x, w.insts[i]? = some x → ∃ x', (step w o).1.insts[i]? = some x' ∧ x'.fixed = x.fixed ∧
      (x.list.isSome → x'.value = hostVal i x.value o)) ∧
    (∃ l, (step w o).1.calls = w.calls ++ l ∧ (w.v = .server → l = [])) ∧
    ∃ l, (step w o).1.log = w.log ++ l ∧ ∀ en ∈ l, GoodReads (step w o).1.insts en.reads := by
  have ofExt : ∀ w', Ext w w' → (∀ v i, hostVal i v o = v) → w'.env = w.env ∧
      (∀ i x, w.insts[i]? = some x → ∃ x', w'.insts[i]? = some x' ∧ x'.fixed = x.fixed ∧
        (x.list.isSome → x'.value = hostVal i x.value o)) ∧ (∃ l, w'.calls = w.calls ++ l ∧ (w.v = .server → l = [])) ∧
      ∃ l, w'.log = w.log ++ l ∧ ∀ en ∈ l, GoodReads w'.insts en.reads := by
    intro w' h hh
    refine ⟨h.env, fun i x hx => ?_, ⟨[], by simp [h.calls], fun _ => rfl⟩, ?_⟩
    · have hs := h.i.shape i
      rw [hx] at hs
      cases hy : w'.insts[i]? with
      | none => simp [hy] at hs
      | some y =>
        simp only [hy, Option.map_some, Option.some.injEq] at hs
        exact ⟨y, rfl, by rw [fixed_shape, fixed_shape, hs], fun _ => by rw [value_shape, value_shape, hs, hh]⟩
    · obtain ⟨l, h1, h2⟩ := h.log
      exact ⟨l, h1, fun en hm => h.i.good.mpr (h2 en hm)⟩
  have appendCase : ∀ (w' : World) (x : Inst), w'.env = w.env → w'.insts = w.insts ++ [x] → w'.log = w.log →
      (∃ l, w'.calls = w.calls ++ l ∧ (w.v = .server → l = [])) → (∀ v i, hostVal i v o = v) → w'.env = w.env ∧
      (∀ i x, w.insts[i]? = some x → ∃ x', w'.insts[i]? = some x' ∧ x'.fixed = x.fixed ∧
        (x.list.isSome → x'.value = hostVal i x.value o)) ∧ (∃ l, w'.calls = w.calls ++ l ∧ (w.v = .server → l = [])) ∧
      ∃ l, w'.log = w.log ++ l ∧ ∀ en ∈ l, GoodReads w'.insts en.reads := by
    intro w' x h1 h2 h3 h4 h5
    exact ⟨h1, fun i y hy => ⟨y, by rw [h2]; exact append_get hy, rfl, fun _ => (h5 _ _).symm⟩, h4, [], by simp [h3], by simp⟩
  cases o with
  | new q fb m =>
    simp only [step]
    split
    · rename_i c hc
      unfold construct
      split
      · rename_i h
        refine appendCase _ _ rfl rfl rfl ⟨_, rfl, fun hv => ?_⟩ (fun _ _ => rfl)
        rw [hv] at hc
        have : importedCls .server "svelte/reactivity" "MediaQuery" = some ("reactivity/index-server.js", "MediaQuery") := by decide
        rw [this] at hc; cases hc; exact absurd h (by decide)
      · split
        · exact appendCase _ _ rfl rfl rfl ⟨[], by simp, fun _ => rfl⟩ (fun _ _ => rfl)
        · exact appendCase _ _ rfl rfl rfl ⟨[], by simp, fun _ => rfl⟩ (fun _ _ => rfl)
    · exact ofExt w (Ext.refl w) (fun _ _ => rfl)
  | host j b =>
    refine ⟨rfl, fun i x hx => ?_, ⟨[], by simp [step], fun _ => rfl⟩, [], by simp [step], by simp⟩
    simp only [step, host_get, hostVal]
    split
    · refine ⟨x.host b, by simp [hx], ?_, fun h => ?_⟩
      · rcases x with ⟨c, l, o, s⟩; cases l <;> rfl
      · rcases x with ⟨c, l, o, s⟩
        cases l with
        | none => simp at h
        | some l => rfl
    · exact ⟨x, hx, rfl, fun _ => rfl⟩
  | change i =>
    refine ofExt _ ?_ (fun _ _ => rfl)
    simp only [step]; split
    · exact (dispatch_same w i).ext
    · exact (dispatch_same w i).ext.congr rfl rfl rfl rfl rfl rfl
  | effect b => exact ofExt _ ((Ext.refl w).congr rfl rfl rfl rfl rfl rfl) (fun _ _ => rfl)
  | destroy e =>
    refine ofExt _ ?_ (fun _ _ => rfl)
    simp only [step]; split
    · rename_i E he
      have h0 := (tearAll_same w E.subs).ext.congr (b := { tearAll w E.subs with effs := w.effs.set e { E with alive := false, subs := [], deps := [] } })
        rfl rfl rfl rfl rfl rfl
      exact (h0.trans (disconnectAll_same _).ext).congr rfl rfl rfl rfl rfl rfl
    · exact Ext.refl w
  | derived b => exact ⟨rfl, fun i x hx => ⟨x, hx, rfl, fun _ => rfl⟩, ⟨[], by simp [step], fun _ => rfl⟩, [], by simp [step], by simp⟩
  | readDer d => exact ofExt _ ((refresh_same w d).ext.congr rfl rfl rfl rfl rfl rfl) (fun _ _ => rfl)
  | state b => exact ofExt _ ((Ext.refl w).congr rfl rfl rfl rfl rfl rfl) (fun _ _ => rfl)
  | set x b =>
    refine ofExt _ ?_ (fun _ _ => rfl)
    simp only [step]; split
    · split
      · exact Ext.refl w
      · exact (Ext.refl w).congr rfl rfl rfl rfl rfl rfl
    · exact Ext.refl w
  | flush => exact ofExt _ (flush_fext w).ext (fun _ _ => rfl)
  | cur i => exact ofExt _ (Ext.refl w) (fun _ _ => rfl)
  | isMediaQuery i => exact ofExt _ (Ext.refl w) (fun _ _ => rfl)
  | listeners i => exact ofExt _ (Ext.refl w) (fun _ _ => rfl)
  | calls => exact ofExt _ (Ext.refl w) (fun _ _ => rfl)
  | names s => exact ofExt _ (Ext.refl w) (fun _ _ => rfl)
  | typeof s n => exact ofExt _ (Ext.refl w) (fun _ _ => rfl)

/-- An existing object after a program: the same object, whose value is the last one that the host gave to its list. -/
theorem after_obj : ∀ (ops : List Op) (w : World) (i : Nat) (x : Inst), w.insts[i]? = some x →
    (after w ops).env = w.env ∧ (after w ops).v = w.v ∧ (∃ l, (after w ops).calls = w.calls ++ l ∧ (w.v = .server → l = [])) ∧
    ∃ x', (after w ops).insts[i]? = some x' ∧ x'.fixed = x.fixed ∧
      ∀ l, x.list = some l → x'.value = some (lastHost i l.matches_ ops)
  | [], w, i, x, hx => ⟨rfl, rfl, ⟨[], by simp [after_nil], fun _ => rfl⟩, x, hx, rfl, fun l hl => by simp [Inst.value, hl, lastHost]⟩
  | o :: ops, w, i, x, hx => by
    obtain ⟨h1, h2, ⟨l, h3, h3'⟩, _⟩ := step_obj w o
    obtain ⟨y, hy, hf, hv⟩ := h2 i x hx
    have hve := (step_fwd w o).v
    obtain ⟨k1, k2, ⟨l', k3, k3'⟩, z, hz, kf, kv⟩ := after_obj ops (step w o).1 i y hy
    refine ⟨k1.trans h1, k2.trans hve, ⟨l ++ l', by rw [after_cons, k3, h3, List.append_assoc], fun hs => by
      rw [h3' hs, k3' (hve.trans hs)]; rfl⟩, z, hz, kf.trans hf, fun l hl => ?_⟩
    have hy1 : y.list.map (·.media) = x.list.map (·.media) := congrArg (fun p => p.2.1) hf
    have hv := hv (by simp [hl])
    cases hyl : y.list with
    | none => simp [hyl, hl] at hy1
    | some m =>
      rw [kv m hyl]
      simp only [Inst.value, hyl, hl] at hv
      cases o with
      | host j b =>
        simp only [hostVal] at hv
        split at hv <;> rename_i e <;> simp only [Option.some.injEq] at hv <;> simp [lastHost, e, hv]
      | _ => simp only [hostVal, Option.some.injEq] at hv; simp only [lastHost, hv]

/-! ### prefersReducedMotion -/

/-- The media query of sec-prefers-reduced-motion. -/
def reduceQuery : String := "(prefers-reduced-motion: reduce)"

/-- NormalizeMediaQuery leaves the query unchanged: it has a parenthesized part. -/
theorem normalize_reduce : normalize reduceQuery = reduceQuery := by decide

/-- The state after the evaluation of `svelte/motion`: one object, bound to `prefersReducedMotion`; in
    the client variant `matchMedia` was called once, with the query. -/
theorem init_client (m : String → Bool) (fifo : Bool) : World.init .client m fifo =
    { v := .client, fifo, insts := [⟨("reactivity/media-query.js", "MediaQuery"), some ⟨reduceQuery, m reduceQuery, 0⟩, none, CS.init⟩],
      calls := [reduceQuery], env := [("prefersReducedMotion", 0)] } := by
  have hn : normalize "(prefers-reduced-motion: reduce)" = reduceQuery := normalize_reduce
  have hd : declsOf (entry .client "svelte/motion") = [.star "motion/spring.js", .star "motion/tweened.js",
    .new_ "prefersReducedMotion" "svelte/reactivity" "MediaQuery" ["(prefers-reduced-motion: reduce)"]] := by decide
  have hc : importedCls .client "svelte/reactivity" "MediaQuery" = some ("reactivity/media-query.js", "MediaQuery") := by decide
  simp only [World.init, hd, List.foldl, evalDecl, hc, construct, hn, ite_true, List.nil_append, List.length_nil]

theorem init_server (m : String → Bool) (fifo : Bool) : World.init .server m fifo =
    { v := .server, fifo, insts := [⟨("reactivity/index-server.js", "MediaQuery"), none, some false, CS.init⟩],
      env := [("prefersReducedMotion", 0)] } := by
  have hd : declsOf (entry .server "svelte/motion") = [.star "motion/spring.js", .star "motion/tweened.js",
    .new_ "prefersReducedMotion" "svelte/reactivity" "MediaQuery" ["(prefers-reduced-motion: reduce)"]] := by decide
  have hc : importedCls .server "svelte/reactivity" "MediaQuery" = some ("reactivity/index-server.js", "MediaQuery") := by decide
  have hx : ¬ (("reactivity/index-server.js", "MediaQuery") = ("reactivity/media-query.js", "MediaQuery")) := by decide
  simp only [World.init, hd, List.foldl, evalDecl, hc, construct, ite_eq_right hx, ite_true, List.nil_append, List.length_nil,
    Option.getD_none]

theorem reduced_lookup (w : World) (he : w.env = [("prefersReducedMotion", 0)]) : reducedMotion w = some 0 := by
  have hr : ∀ v, resolve depth (entry v "svelte/motion") "prefersReducedMotion" =
      .found ⟨"motion/index.js", "prefersReducedMotion", .inst "svelte/reactivity" "MediaQuery" ["(prefers-reduced-motion: reduce)"]⟩ := by
    intro v; cases v <;> decide
  simp only [reducedMotion, hr, he]
  cases w.v <;> decide

/-- After any program, `prefersReducedMotion` is the object that the module created. In the client variant
    its [[List]] is the list that the call of `matchMedia` with the query returned, whose `matches` value
    is the last one the host gave it; in the server variant it has the own property `current` false. -/
theorem reduced_object (v : Variant) (m : String → Bool) (fifo : Bool) (ops : List Op) :
    let w := reach v m fifo ops
    reducedMotion w = some 0 ∧ w.v = v ∧ ∃ o, w.insts[0]? = some o ∧ importedCls v "svelte/reactivity" "MediaQuery" = some o.cls ∧
      match v with
      | .client => (∃ l, o.list = some l ∧ l.media = reduceQuery ∧ l.matches_ = lastHost 0 (m reduceQuery) ops) ∧
          ∃ later, w.calls = reduceQuery :: later
      | .server => o.list = none ∧ o.own = some false ∧ w.calls = [] := by
  intro w
  cases v with
  | client =>
    obtain ⟨h1, h2, ⟨l, h3, _⟩, o, ho, hf, hv⟩ := after_obj ops (World.init .client m fifo) 0 _ (by rw [init_client]; rfl)
    rw [init_client] at h1 h2 h3
    rw [← init_client] at h3
    refine ⟨reduced_lookup w h1, h2, o, ho, ?_, ?_, l, h3⟩
    · rw [show o.cls = ("reactivity/media-query.js", "MediaQuery") from congrArg (·.1) hf]; decide
    · have hm : o.list.map (·.media) = some reduceQuery := congrArg (·.2.1) hf
      have hv := hv _ rfl
      cases hl : o.list with
      | none => simp [hl] at hm
      | some x => exact ⟨x, rfl, by simpa [hl] using hm, by simpa [Inst.value, hl] using hv⟩
  | server =>
    obtain ⟨h1, h2, ⟨l, h3, h3'⟩, o, ho, hf, _⟩ := after_obj ops (World.init .server m fifo) 0 _ (by rw [init_server]; rfl)
    rw [init_server] at h1 h2 h3 h3'
    rw [← init_server, h3' rfl] at h3
    refine ⟨reduced_lookup w h1, h2, o, ho, ?_, ?_, congrArg (·.2.2) hf, h3⟩
    · rw [show o.cls = ("reactivity/index-server.js", "MediaQuery") from congrArg (·.1) hf]; decide
    · have hm : o.list.map (·.media) = none := congrArg (·.2.1) hf
      simpa using hm

/-- **lib.motion.reduced.instance**: in both variants and at any moment of any program,
    `prefersReducedMotion instanceof MediaQuery` is true for the class `MediaQuery` that
    `svelte/reactivity` exports in that variant, and `prefersReducedMotion` is always the same object. -/
theorem reduced_instance (v : Variant) (m : String → Bool) (fifo : Bool) (ops : List Op) :
    ∃ i, reducedMotion (reach v m fifo ops) = some i ∧ reducedMotion (World.init v m fifo) = some i ∧
      (step (reach v m fifo ops) (.isMediaQuery i)).2 = .bool true := by
  obtain ⟨h1, h2, o, ho, hc, _⟩ := reduced_object v m fifo ops
  refine ⟨0, h1, (reduced_object v m fifo []).1, ?_⟩
  have hk : ∀ c, importedCls v "svelte/reactivity" "MediaQuery" = some c → (chain 4 c).contains c = true := by
    cases v <;> (intro c h; rw [show importedCls _ "svelte/reactivity" "MediaQuery" = _ from rfl] at h) <;> cases h <;> decide
  simp only [step, h2, hc, instanceOf, ho, hk _ hc]

/-- **lib.motion.reduced.current**: on the client, after any program, the list of
    `prefersReducedMotion` is the one that `window.matchMedia("(prefers-reduced-motion: reduce)")`
    returned to the module (its first call), and a read of `current` outside a reaction gives the
    `matches` value that this list has at that moment: the last one that the host gave it, whether or not
    an event announced it. For any further operation, every read of `current` that a run of an
    effect or an evaluation of a derived makes in it, tracked or in `untrack`, gives the `matches`
    value of the list too. -/
theorem reduced_current (m : String → Bool) (fifo : Bool) (ops : List Op) :
    let w := reach .client m fifo ops
    ∃ i o l, reducedMotion w = some i ∧ w.insts[i]? = some o ∧ o.list = some l ∧ l.media = reduceQuery ∧
      w.calls[0]? = some reduceQuery ∧ l.matches_ = lastHost i (m reduceQuery) ops ∧
      (step w (.cur i)).2 = .val (some l.matches_) ∧
      ∀ op, ∀ en ∈ (step w op).1.log.drop w.log.length, ∀ t v, (Rd.cur i t, v) ∈ en.reads →
        v = some (lastHost i (m reduceQuery) (ops ++ [op])) := by
  intro w
  obtain ⟨h1, _, o, ho, _, ⟨l, hl, hq, hm⟩, later, hc⟩ := reduced_object .client m fifo ops
  refine ⟨0, o, l, h1, ho, hl, hq, by rw [hc]; rfl, hm, ?_, fun op en hen t v hr => ?_⟩
  · simp [step, value, show w.insts[0]? = some o from ho, Inst.value, hl]
  · obtain ⟨_, _, _, s, h3, h4⟩ := step_obj w op
    rw [h3, List.drop_left] at hen
    have hg := h4 en hen 0 t v hr
    obtain ⟨_, _, o', ho', _, ⟨l', hl', _, hm'⟩, _⟩ := reduced_object .client m fifo (ops ++ [op])
    have hw : reach .client m fifo (ops ++ [op]) = (step w op).1 := by
      show after _ _ = _
      rw [after_append]; rfl
    rw [hw] at ho'
    rw [hg, ho']
    simp [Inst.value, hl', hm']

/-- The invariant holds after every program. -/
theorem reach_inv (v : Variant) (m : String → Bool) (fifo : Bool) (ops : List Op) : Inv (reach v m fifo ops) := by
  refine (after_fwd ops _).inv ⟨?_, ?_, ?_⟩
  · cases v
    · rw [init_client]
      intro i o l ho hl
      cases i with
      | zero => cases ho; cases hl; rfl
      | succ n => simp at ho
    · rw [init_server]
      intro i o l ho hl
      cases i with
      | zero => cases ho; cases hl
      | succ n => simp at ho
  · intro d D hd; cases v
    · rw [init_client] at hd; simp at hd
    · rw [init_server] at hd; simp at hd
  · intro e E he; cases v
    · rw [init_client] at he; simp at he
    · rw [init_server] at he; simp at he

/-- A `change` event makes every version that a reaction recorded stale: the listener is there, because
    a recorded version that is still the current one means that the subscription is active. -/
theorem change_stale (w : World) (hl : Lis w.insts) (i n : Nat) (hr : Rec w.insts i n) : Stale (step w (.change i)).1.insts i n := by
  have hd : Stale (dispatch w i).insts i n := by
    obtain ⟨o, ho, hs, hle, hc⟩ := hr
    by_cases h : n = o.sub.ver
    · obtain ⟨l, hol⟩ := Option.isSome_iff_exists.mp hs
      have hn := hl i o l ho hol
      rw [ite_eq_left (hc h)] at hn
      refine ⟨o.step .update, ?_, ?_⟩
      · simp [dispatch, ho, hol, hn, subStep, List.getElem?_modify]
      · simp only [Inst.step, hol, Subscriber.step]; omega
    · exact (dispatch_same w i).ext.i.stale i n ⟨o, ho, by omega⟩
  simp only [step]; split
  · exact hd
  · exact hd

/-- Every object of the client variant: an effect whose last run read `current` of the object `i` outside
    `untrack` runs again in the next flush after a `change` event of its list. -/
theorem change_reruns (v : Variant) (m : String → Bool) (fifo : Bool) (ops : List Op) (i e : Nat) (E : Efx) (b : Bool)
    (he : (reach v m fifo ops).effs[e]? = some E) (ha : E.alive = true) (hr : (Rd.cur i true, some b) ∈ E.reads)
    (hc : ¬ NoList (reach v m fifo ops).insts i) (hv : v = .client) (ops' : List Op) :
    let w' := reach v m fifo (ops ++ .change i :: (ops' ++ [.flush]))
    runs (reach v m fifo ops) e < runs w' e ∨ Dead w' e := by
  subst hv
  intro w'
  have hinv := reach_inv .client m fifo ops
  obtain ⟨hf, hran⟩ := hinv.effs e E he ha
  have hrn : E.ran = true := by
    cases h : E.ran with
    | true => rfl
    | false => rw [hran h] at hr; simp at hr
  obtain ⟨n, hn⟩ := (hf.2.1 i b hr).resolve_right hc
  have h1 := step_fwd (reach .client m fifo ops) (.change i)
  have hs := change_stale _ hinv.lis i n (hf.1 i n hn)
  have h2 := after_fwd ops' (step (reach .client m fifo ops) (.change i)).1
  have h12 := h1.trans h2
  have hw : w' = (step (after (step (reach .client m fifo ops) (.change i)).1 ops') .flush).1 := by
    show after _ _ = _
    rw [after_append, after_cons, after_append]; rfl
  have h3 := step_fwd (after (step (reach .client m fifo ops) (.change i)).1 ops') .flush
  rw [hw]
  rcases h12.eff e E he with h | h | h
  · refine .inl (Nat.lt_of_le_of_lt (h12.runs e) (flush_stale _ ?_ e E ⟨h, ha, hrn⟩ ⟨i, n, hn, h2.stale i n hs⟩))
    exact h12.v.trans (reduced_object .client m fifo ops).2.1
  · exact .inl (Nat.lt_of_lt_of_le h (h3.runs e))
  · exact .inr (h3.dead e h)

/-- **lib.motion.reduced.reactive**, for effects: on the client, in the state after any program `ops`, an
    effect that exists and whose last run read `prefersReducedMotion.current` outside `untrack` runs
    again after the list of `prefersReducedMotion` dispatched a `change` event: for any operations
    `ops'` after the event, the effect has run again at the end of the next flush, unless it was
    destroyed. -/
theorem reduced_reactive (m : String → Bool) (fifo : Bool) (ops ops' : List Op) (i e : Nat) (E : Efx) (b : Bool)
    (hi : reducedMotion (reach .client m fifo ops) = some i)
    (he : (reach .client m fifo ops).effs[e]? = some E) (ha : E.alive = true) (hr : (Rd.cur i true, some b) ∈ E.reads) :
    let w' := reach .client m fifo (ops ++ .change i :: (ops' ++ [.flush]))
    runs (reach .client m fifo ops) e < runs w' e ∨ Dead w' e := by
  obtain ⟨h1, _, o, ho, _, ⟨l, hl, _⟩, _⟩ := reduced_object .client m fifo ops
  rw [h1] at hi; cases hi
  refine change_reruns .client m fifo ops 0 e E b he ha hr ?_ rfl ops'
  rintro ⟨o', ho', hn⟩
  rw [ho] at ho'; cases ho'
  rw [hl] at hn; cases hn

/-- **lib.motion.reduced.reactive** with **lib.motion.reduced.current**: a `change` event followed by a
    flush. The flush logs a run of the effect, and every read of `prefersReducedMotion.current` in that
    run gave the `matches` value that the list had when the event was dispatched. -/
theorem reduced_reactive_now (m : String → Bool) (fifo : Bool) (ops : List Op) (i e : Nat) (E : Efx) (b : Bool)
    (hi : reducedMotion (reach .client m fifo ops) = some i)
    (he : (reach .client m fifo ops).effs[e]? = some E) (ha : E.alive = true) (hr : (Rd.cur i true, some b) ∈ E.reads) :
    let w := reach .client m fifo (ops ++ [.change i])
    ∃ reads ret, Entry.run e reads ret ∈ (step w .flush).1.log.drop w.log.length ∧
      ∀ t v, (Rd.cur i t, v) ∈ reads → v = some (lastHost i (m reduceQuery) ops) := by
  intro w
  have h1 := reduced_reactive m fifo ops [] i e E b hi he ha hr
  have hw : w = (step (reach .client m fifo ops) (.change i)).1 := by
    show after _ _ = _
    rw [after_append]; rfl
  have hw' : reach .client m fifo (ops ++ .change i :: ([] ++ [.flush])) = (step w .flush).1 := by
    rw [hw]; show after _ _ = _
    rw [after_append]; rfl
  simp only [hw'] at h1
  have hd : FExt (reach .client m fifo ops) w := by
    rw [hw]; simp only [step]; split
    · exact (dispatch_same _ i).fext
    · exact (dispatch_same _ i).fext.congr rfl rfl rfl rfl rfl rfl rfl
  have hlogw : runs w e = runs (reach .client m fifo ops) e := by
    have : ∀ (l : List Nat) (w : World), (l.foldl (subStep · .update) w).log = w.log := by
      intro l; induction l with
      | nil => intro w; rfl
      | cons a l ih => intro w; exact ih _
    have hl : w.log = (reach .client m fifo ops).log := by
      rw [hw]; simp only [step]
      split <;> (simp only [ensureBatch, dispatch]; split <;> first | exact this _ _ | rfl)
    simp only [runs, hl]
  have hnd : ¬ Dead (step w .flush).1 e := by
    rintro ⟨E', he', ha'⟩
    have := (hd.trans (flush_fext w)).alive e
    rw [he, show (flush w).effs[e]? = some E' from he'] at this
    simp [ha, ha'] at this
  have hrun := h1.resolve_right hnd
  obtain ⟨_, _, _, s, h3, _⟩ := step_obj w .flush
  have hex : 0 < s.countP (isRun e) := by
    rw [← hlogw] at hrun
    simp only [runs, h3, List.countP_append] at hrun
    omega
  obtain ⟨en, hen, hr'⟩ := List.countP_pos_iff.mp hex
  cases en with
  | eval d r x => simp [isRun] at hr'
  | run e' reads ret =>
    simp only [isRun, decide_eq_true_eq] at hr'
    subst hr'
    refine ⟨reads, ret, by rw [h3, List.drop_left]; exact hen, fun t v hv => ?_⟩
    obtain ⟨j, o, l, k1, _, _, _, _, _, _, k⟩ := reduced_current m fifo (ops ++ [.change i])
    have hj : j = i := by
      rw [(reduced_object .client m fifo ops).1] at hi
      have k2 : reducedMotion (reach .client m fifo (ops ++ [.change i])) = some 0 := (reduced_object .client m fifo _).1
      exact Option.some.inj (k1.symm.trans (k2.trans hi))
    subst hj
    have := k .flush (.run e' reads ret) (by rw [show step (reach .client m fifo (ops ++ [.change j])) .flush = step w .flush from rfl, h3]; rw [List.drop_left]; exact hen) t v hv
    rw [this]
    have hh : ∀ (ops : List Op) (b : Bool), lastHost j b (ops ++ [.change j, .flush]) = lastHost j b ops := by
      intro ops; induction ops with
      | nil => intro b; rfl
      | cons o ops ih => intro b; cases o <;> simp only [List.cons_append, lastHost, ih]
    rw [List.append_assoc]
    exact congrArg some (hh ops _)

/-- **lib.motion.reduced.reactive**, for deriveds: a derived whose last evaluation read
    `prefersReducedMotion.current` outside `untrack` is evaluated again after a `change` event of the
    list: for any operations `ops'` after the event, it has been evaluated again when it has been read
    the next time (also outside a reaction). -/
theorem reduced_reactive_derived (m : String → Bool) (fifo : Bool) (ops ops' : List Op) (i d : Nat) (D : Der) (b : Bool)
    (hi : reducedMotion (reach .client m fifo ops) = some i)
    (hd : (reach .client m fifo ops).ders[d]? = some D) (hr : (Rd.cur i true, some b) ∈ D.reads) :
    evals (reach .client m fifo ops) d < evals (reach .client m fifo (ops ++ .change i :: (ops' ++ [.readDer d]))) d := by
  obtain ⟨h1, _, o, ho, _, ⟨l, hl, _⟩, _⟩ := reduced_object .client m fifo ops
  rw [h1] at hi; cases hi
  have hinv := reach_inv .client m fifo ops
  have hf := hinv.ders d D hd
  have hno : ¬ NoList (reach .client m fifo ops).insts 0 := by
    rintro ⟨o', ho', hn⟩
    rw [ho] at ho'; cases ho'
    rw [hl] at hn; cases hn
  obtain ⟨n, hn⟩ := (hf.2.1 0 b hr).resolve_right hno
  have hs := change_stale _ hinv.lis 0 n (hf.1 0 n hn)
  have h1 := step_fwd (reach .client m fifo ops) (.change 0)
  have hs1 : StaleDer (step (reach .client m fifo ops) (.change 0)).1 d := by
    refine ⟨D, ?_, 0, n, hn, hs⟩
    have : ∀ (l : List Nat) (w : World), (l.foldl (subStep · .update) w).ders = w.ders := by
      intro l; induction l with
      | nil => intro w; rfl
      | cons a l ih => intro w; exact ih _
    rw [← hd]
    simp only [step]
    split <;> (simp only [ensureBatch, dispatch]; split <;> first | rw [this] | rfl)
  have h2 := after_fwd ops' (step (reach .client m fifo ops) (.change 0)).1
  have hw : reach .client m fifo (ops ++ .change 0 :: (ops' ++ [.readDer d])) =
      (step (after (step (reach .client m fifo ops) (.change 0)).1 ops') (.readDer d)).1 := by
    show after _ _ = _
    rw [after_append, after_cons, after_append]; rfl
  rw [hw]
  have h3 := step_fwd (after (step (reach .client m fifo ops) (.change 0)).1 ops') (.readDer d)
  rcases h2.der d hs1 with h | h
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (h1.evals d) (h2.evals d)) (refresh_evals _ d h)
  · exact Nat.lt_of_le_of_lt (h1.evals d) (Nat.lt_of_lt_of_le h (h3.evals d))

/-- **lib.motion.reduced.reactive**, for a derived that an effect reads: when the last run of an effect read
    a derived whose last evaluation read `prefersReducedMotion.current`, a `change` event followed
    by a flush evaluates the derived again or runs the effect again (without having to read the derived:
    an earlier dependency changed), so no program has to read the derived itself. -/
theorem reduced_reactive_through (m : String → Bool) (fifo : Bool) (ops : List Op) (i e d : Nat) (E : Efx) (D : Der) (b b' : Bool)
    (hi : reducedMotion (reach .client m fifo ops) = some i)
    (he : (reach .client m fifo ops).effs[e]? = some E) (ha : E.alive = true) (hrd : (Rd.der d, some b') ∈ E.reads)
    (hd : (reach .client m fifo ops).ders[d]? = some D) (hr : (Rd.cur i true, some b) ∈ D.reads) :
    let w' := reach .client m fifo (ops ++ [.change i, .flush])
    evals (reach .client m fifo ops) d < evals w' d ∨ runs (reach .client m fifo ops) e < runs w' e := by
  intro w'
  obtain ⟨h1, hv, o, ho, _, ⟨l, hl, _⟩, _⟩ := reduced_object .client m fifo ops
  rw [h1] at hi; cases hi
  have hinv := reach_inv .client m fifo ops
  have hf := hinv.ders d D hd
  obtain ⟨hfe, hran⟩ := hinv.effs e E he ha
  have hrn : E.ran = true := by
    cases h : E.ran with
    | true => rfl
    | false => rw [hran h] at hrd; simp at hrd
  obtain ⟨k, hk⟩ := hfe.2.2 d b' hrd
  have hno : ¬ NoList (reach .client m fifo ops).insts 0 := by
    rintro ⟨o', ho', hn⟩
    rw [ho] at ho'; cases ho'
    rw [hl] at hn; cases hn
  obtain ⟨n, hn⟩ := (hf.2.1 0 b hr).resolve_right hno
  have hs := change_stale _ hinv.lis 0 n (hf.1 0 n hn)
  have hkeep : (step (reach .client m fifo ops) (.change 0)).1.ders = (reach .client m fifo ops).ders ∧
      (step (reach .client m fifo ops) (.change 0)).1.effs = (reach .client m fifo ops).effs := by
    have : ∀ (l : List Nat) (w : World), (l.foldl (subStep · .update) w).ders = w.ders ∧ (l.foldl (subStep · .update) w).effs = w.effs := by
      intro l; induction l with
      | nil => intro w; exact ⟨rfl, rfl⟩
      | cons a l ih => intro w; exact ih _
    simp only [step]
    split <;> (simp only [ensureBatch, dispatch]; split <;> first | exact this _ _ | exact ⟨rfl, rfl⟩)
  have h1 := step_fwd (reach .client m fifo ops) (.change 0)
  have hw : w' = flush (step (reach .client m fifo ops) (.change 0)).1 := by
    show after _ _ = _
    rw [after_append]; rfl
  rw [hw]
  exact (flush_der _ (h1.v.trans hv) e E ⟨by rw [hkeep.2]; exact he, ha, hrn⟩ d k hk ⟨D, by rw [hkeep.1]; exact hd, 0, n, hn, hs⟩).symm.imp
    (Nat.lt_of_le_of_lt (h1.evals d)) (Nat.lt_of_le_of_lt (h1.runs e))

/-- **lib.motion.reduced.server**: in the server variant, whatever the host would answer to `matchMedia`
    and whatever it does to media query lists, after any program `prefersReducedMotion.current` is
    false, in every function that reads it too, and `matchMedia` has not been called. -/
theorem reduced_server (m : String → Bool) (fifo : Bool) (ops : List Op) :
    let w := reach .server m fifo ops
    ∃ i, reducedMotion w = some i ∧ (step w (.cur i)).2 = .val (some false) ∧ (step w .calls).2 = .strs [] ∧
      ∀ op, ∀ en ∈ (step w op).1.log.drop w.log.length, ∀ t v, (Rd.cur i t, v) ∈ en.reads → v = some false := by
  intro w
  obtain ⟨h1, _, o, ho, _, hl, hown, hc⟩ := reduced_object .server m fifo ops
  refine ⟨0, h1, ?_, ?_, fun op en hen t v hr => ?_⟩
  · simp [step, value, show w.insts[0]? = some o from ho, Inst.value, hl, hown]
  · simp only [step]; exact congrArg Out.strs hc
  · obtain ⟨_, _, _, s, h3, h4⟩ := step_obj w op
    rw [h3, List.drop_left] at hen
    have hg := h4 en hen 0 t v hr
    obtain ⟨_, _, o', ho', _, hl', hown', _⟩ := reduced_object .server m fifo (ops ++ [op])
    have hw : reach .server m fifo (ops ++ [op]) = (step w op).1 := by
      show after _ _ = _
      rw [after_append]; rfl
    rw [hw] at ho'
    rw [hg, ho']
    simp [Inst.value, hl', hown']

end Pkg21StdlibMotion02
end SvelteStdlib
