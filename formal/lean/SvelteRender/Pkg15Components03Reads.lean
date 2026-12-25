/-
  Annex D.6 (SvelteRender), package 15-components-03: block effects that read signals and plain
  variables (sec-instantiatecomponentelement, sec-isdynamiccomponentelement).

  The component name expression of a dynamic component element is evaluated by a block effect. It
  can read signals (Get, sec-get, which records a dependency) and variables that are not signals (a
  plain `let` of a script, whose assignment is no Set for the effect). A plain variable is a source
  of the machine that the effect reads without recording it.

  * `RP V α`: a program that makes such reads and gives a result; `toEff` is the function of the
    block effect that runs it.
  * `flush_runs`: what one completed flush of the machine of Annex D.1 does to such block effects,
    for every graph of them: it changes no source; an effect that did not run keeps its
    dependencies; an effect that ran has recorded every signal that its program read.
  * `rerun`: an effect with a recorded dependency whose current value is not the value read runs in
    the next flush. `output_current`: after a completed flush the result of the last run of each
    effect is the result for the current values of the signals (and the values that the plain
    variables had at that run).
-/
import SvelteReactivity.Theorems
import SvelteReactivity.RoundProofs

namespace SvelteRender.Pkg15Components03

open SvelteReactivity

set_option linter.unusedSectionVars false

/-- A program that reads signals (`read`, a Get that records a dependency, sec-get) and plain
    variables (`plain`, no signal, sec-isdynamiccomponentelement) and ends with a result. -/
inductive RP (V α : Type) where
  | pure (a : α)
  | read (s : Sig) (k : V → RP V α)
  | plain (i : Nat) (k : V → RP V α)

namespace RP

variable {V α β : Type}

/-- The result when the signal `s` has the value `o s` and the plain variable `i` the value `u i`
    (sec-get). -/
def run (o : Sig → V) (u : Nat → V) : RP V α → α
  | .pure a => a
  | .read s k => run o u (k (o s))
  | .plain i k => run o u (k (u i))

/-- The signals that the program reads with these values, in order (sec-get). -/
def reads (o : Sig → V) (u : Nat → V) : RP V α → List Sig
  | .pure _ => []
  | .read s k => s :: reads o u (k (o s))
  | .plain i k => reads o u (k (u i))

/-- Sequencing (sec-get). -/
def bind : RP V α → (α → RP V β) → RP V β
  | .pure a, f => f a
  | .read s k, f => .read s (fun v => bind (k v) f)
  | .plain i k, f => .plain i (fun v => bind (k v) f)

theorem run_bind (o : Sig → V) (u : Nat → V) (f : α → RP V β) : ∀ p : RP V α,
    run o u (bind p f) = run o u (f (run o u p))
  | .pure _ => rfl
  | .read s k => run_bind o u f (k (o s))
  | .plain i k => run_bind o u f (k (u i))

/-- The function of the block effect that runs the program (sec-updatereaction step 6); `ok` tells
    whether the result is a normal completion. A read of a plain variable records nothing. -/
def toEff (ok : α → Bool) : RP V α → Eff V
  | .pure a => if ok a then .done else .throw
  | .read s k => .read s (fun v => toEff ok (k v))
  | .plain i k => .readU (.src i) (fun v => toEff ok (k v))

/-- The result depends only on the values of the signals read and of the plain variables. -/
theorem run_congr (o₁ o₂ : Sig → V) (u : Nat → V) : ∀ p : RP V α,
    (∀ s ∈ p.reads o₁ u, o₁ s = o₂ s) →
      p.run o₁ u = p.run o₂ u ∧ p.reads o₁ u = p.reads o₂ u
  | .pure _, _ => ⟨rfl, rfl⟩
  | .read s k, h => by
    have hs : o₁ s = o₂ s := h s List.mem_cons_self
    obtain ⟨a, b⟩ := run_congr o₁ o₂ u (k (o₁ s)) (fun s' h' => h s' (List.mem_cons_of_mem _ h'))
    simp only [run, reads]
    rw [← hs]; exact ⟨a, by rw [b]⟩
  | .plain i k, h => run_congr o₁ o₂ u (k (u i)) h

end RP

variable {V α : Type} [Inhabited V] [DecidableEq V]

/-! ## One run of the effect -/

section
variable (g : Graph V)

/-- The run of the effect changes the deriveds only (and may throw): it writes no source
    (sec-reactivity-effect-kinds). -/
theorem exec_frame (ok : α → Bool) (e : Nat) : ∀ (p : RP V α) (acc : List (Dep V)) (ws : List Nat)
    (st : St V), ∃ ds, (execEff g e (p.toEff ok) acc ws st).1 = { st with ds := ds } ∨
      (execEff g e (p.toEff ok) acc ws st).1 = { st with ds := ds, exc := true }
  | .pure a, acc, ws, st => by
    unfold RP.toEff
    split
    · exact ⟨st.ds, .inl rfl⟩
    · exact ⟨st.ds, .inr rfl⟩
  | .read s k, acc, ws, st => by
    simp only [RP.toEff, execEff]
    exact exec_frame ok e _ _ ws { st with ds := (getEff g st.src [sigs acc ++ [s]] s st.ds).1 }
  | .plain i k, acc, ws, st => by
    simp only [RP.toEff, execEff, getU]
    exact exec_frame ok e _ _ ws st

/-- **The run records every signal that the program reads** (reactivity.get.dynamic, sec-get), also
    those read after a plain variable: with the values it recorded for the signals and the values
    of the plain variables, the program reads recorded signals only. -/
theorem exec_records (hgr : g.Acyclic) (hrm : g.Std) (ok : α → Bool) (e : Nat) (R : List Nat) :
    ∀ (p : RP V α) (acc : List (Dep V)) (ws : List Nat) (st : St V), RunInv g e R [] st acc ws →
    ∀ s ∈ p.reads (oracle (execEff g e (p.toEff ok) acc ws st).2.1) st.src.val,
      (lookup (execEff g e (p.toEff ok) acc ws st).2.1 s).isSome
  | .pure _, _, _, _, _ => fun s hs => by cases hs
  | .plain i k, acc, ws, st, h => by
    simp only [RP.toEff, execEff, getU, RP.reads]
    exact exec_records hgr hrm ok e R (k (st.src.val i)) acc ws st h
  | .read s k, acc, ws, st, h => by
    simp only [RP.toEff, execEff, RP.reads]
    obtain ⟨g1, p1, ⟨b, f1, c1⟩, v1, o1⟩ :=
      getEff_ok g hgr hrm st.src [sigs acc ++ [s]] s st.ds h.good h.conn
    generalize getEff g st.src [sigs acc ++ [s]] s st.ds = r at g1 p1 f1 c1 v1 o1
    have hin : ∀ d ∈ acc, inRuns .spec [sigs acc ++ [s]] d.sig = true :=
      fun d hd => inRuns_head _ _ _ (List.mem_append_left _ (mem_sigs hd))
    have hacc0 := h.acc.dop h.good g1 f1 c1 hin
    have hacc := hacc0.addDep s r.2 v1
      (by cases s <;> simp [curVer, g1.srcVer, g1.derVer]) (fun j hj => ⟨(o1 j hj).2, (o1 j hj).1⟩)
    have h' : RunInv g e R [] { st with ds := r.1 } (record acc s (curVer st.src r.1 s) r.2) ws :=
      ⟨g1, p1, h.sched, h.eff.dop (TopFrame.of_frame f1 c1), hacc, h.ws⟩
    have ih := exec_records hgr hrm ok e R (k r.2) _ ws _ h'
    obtain ⟨rest, hrest⟩ := execEff_prefix g e ((k r.2).toEff ok)
      (record acc s (curVer st.src r.1 s) r.2) ws { st with ds := r.1 }
    generalize execEff g e ((k r.2).toEff ok) (record acc s (curVer st.src r.1 s) r.2) ws
      { st with ds := r.1 } = res at ih hrest ⊢
    have hlk : lookup res.2.1 s = some r.2 := by
      rw [hrest]
      unfold SvelteReactivity.record
      by_cases hl : (lookup acc s).isSome
      · simp only [hl, ite_true]
        rw [lookup_append_of_isSome rest hl]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
        obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hw
        obtain ⟨_, hg', hc', _⟩ := hacc0 d hd
        have hcur : curVer st.src r.1 d.sig = d.ver := hc'.resolve_right (fun ht => Tainted.nil ht)
        rw [hw, ← hdv, ← hg' hcur, hds, ← v1]
      · have hnone : lookup acc s = none := by simpa using hl
        simp only [hl, Bool.false_eq_true, ite_false]
        rw [List.append_assoc, lookup_append_of_none _ hnone]
        simp [lookup]
    have ho : oracle res.2.1 s = r.2 := by simp [oracle, hlk]
    intro s' hs'
    rw [ho] at hs'
    rcases List.mem_cons.mp hs' with hs' | hs'
    · subst hs'; simp [hlk]
    · exact ih s' hs'

/-! ## Graphs of block effects -/

/-- The graph `g` holds the block effects of the programs `prog`: top-level block effects with no
    teardown and no error boundary around them (step 3 of sec-instantiatecomponentelement). -/
structure Blocks (g : Graph V) (ok : α → Bool) (prog : Nat → RP V α) : Prop where
  acyclic : g.Acyclic
  std : g.Std
  flat : g.Flat
  eff : ∀ e, g.eff e = (prog e).toEff ok
  teardown : ∀ e l, g.teardown e l = none
  boundary : ∀ e, g.boundary e = false

variable {g} {ok : α → Bool} {prog : Nat → RP V α}

/-- The last run of effect `e` recorded every signal that its program reads (sec-get), the plain
    variables having their current values. -/
def Recorded (prog : Nat → RP V α) (st : St V) (e : Nat) : Prop :=
  ∀ s ∈ (prog e).reads (oracle (st.effDeps e)) st.src.val, (lookup (st.effDeps e) s).isSome

/-- What the steps of a flush keep, from its start `a`: the sources, the effects, and, for the
    events `L` of these steps, the dependencies of the effects that did not run; an effect that ran
    has recorded its reads (sec-flush). -/
structure Kept (prog : Nat → RP V α) (a b : St V) : Prop where
  exc : b.exc = false
  src : b.src = a.src
  dead : b.dead = a.dead
  inert : b.inert = a.inert
  susp : b.susp = a.susp
  td : ∀ e, b.td e = none
  failed : b.failed = []
  held : a.held = [] → b.held = []
  ev : ∃ L, b.ev = a.ev ++ L ∧ ∀ e,
    ((∀ t, Event.run e t ∉ L) → b.effDeps e = a.effDeps e ∧ b.effRan e = a.effRan e) ∧
    ((∃ t, Event.run e t ∈ L) → Recorded prog b e)

/-- An operation that changes none of the fields of `Kept`. -/
theorem Kept.same {a b c : St V} (h : Kept prog a b) (h0 : c.exc = b.exc) (h1 : c.src = b.src)
    (h2 : c.dead = b.dead) (h3 : c.inert = b.inert) (h4 : c.susp = b.susp) (h5 : c.td = b.td)
    (h6 : c.failed = b.failed) (h7 : c.ev = b.ev) (h8 : c.effDeps = b.effDeps)
    (h9 : c.effRan = b.effRan) (hh : b.held = [] → c.held = []) : Kept prog a c := by
  obtain ⟨L, hL, hk⟩ := h.ev
  exact ⟨h0.trans h.exc, h1.trans h.src, h2.trans h.dead, h3.trans h.inert, h4.trans h.susp,
    fun e => by rw [h5]; exact h.td e, h6.trans h.failed,
    fun x => hh (h.held x), L, h7.trans hL, fun e => by
      unfold Recorded; rw [h8, h9, h1]; exact hk e⟩

/-- Steps 7.c and 7.d of sec-updatereaction change the schedule and the statuses only. -/
theorem sched_only (e : Nat) (acc : List (Dep V)) (ws : List Nat) (c : St V) :
    ∃ s q a, recheck e (selfInvalIf e acc ws c) =
      { c with effStatus := s, sched := q, again := a } := by
  have H : ∀ (l : List Nat) (c : St V), ∃ s q a, selfInval e l c =
      { c with effStatus := s, sched := q, again := a } := by
    intro l
    induction l with
    | nil => intro c; exact ⟨c.effStatus, c.sched, c.again, rfl⟩
    | cons i l ih =>
      intro c
      have h1 : ∃ s q a, siStep e c i = { c with effStatus := s, sched := q, again := a } := by
        unfold siStep
        split
        · exact ⟨_, _, _, rfl⟩
        · split
          · exact ⟨_, _, _, rfl⟩
          · exact ⟨c.effStatus, c.sched, c.again, rfl⟩
      obtain ⟨s, q, a, h1⟩ := h1
      obtain ⟨s', q', a', h2⟩ := ih (siStep e c i)
      refine ⟨s', q', a', ?_⟩
      show selfInval e l (siStep e c i) = _
      rw [h2, h1]
  have h1 : ∃ s q a, selfInvalIf e acc ws c = { c with effStatus := s, sched := q, again := a } := by
    unfold selfInvalIf
    split
    · exact H ws c
    · exact ⟨c.effStatus, c.sched, c.again, rfl⟩
  obtain ⟨s, q, a, h1⟩ := h1
  unfold recheck
  split
  · rw [h1]; exact ⟨_, _, _, rfl⟩
  · exact ⟨s, q, a, h1⟩

/-- One run of an effect (sec-runeffect): it either throws, and the exception propagates, or keeps
    `Kept`, with one more event. -/
theorem runEffect_kept (hB : Blocks g ok prog) {a b : St V} (h : Kept prog a b) {e : Nat}
    (he : e < g.nEff) {R : List Nat} (hi : InvR g b (e :: R)) (hd : b.dead e = false) :
    (runEffect g e b).exc = true ∨ Kept prog a (runEffect g e b) := by
  have hrun : RunInv g e R [] (runStart e b) [] [] := by
    obtain ⟨hg, hc, hs, hef, -⟩ := hi
    refine ⟨hg, hc, ?_, ⟨hef.ver, hef.ghost, hef.conn, ?_, hef.trace, hef.exact, ?_⟩,
      fun d hd => by simp at hd, fun _ i hi => by simp at hi⟩
    · intro x hx hl
      by_cases hxe : x = e
      · subst hxe; simp [runStart] at hx
      · simp only [runStart, fset_ne _ _ hxe] at hx
        have := hs x hx hl
        refine ⟨this.1, this.2.imp id (fun m => ?_)⟩
        simp only [List.mem_cons] at m
        exact m.resolve_left hxe
    · intro x hx hdx hcl hX
      have hxe : x ≠ e := fun h => hX (Or.inl h)
      exact hef.clean x hx hdx (by simpa [runStart, fset_ne _ _ hxe] using hcl) (fun h => hX (Or.inr h))
    · intro x hx hdx hst hX
      have hxe : x ≠ e := fun h => hX (Or.inl h)
      exact hef.ran x hx hdx (by simpa [runStart, fset_ne _ _ hxe] using hst) (fun h => hX (Or.inr h))
  have hrec := exec_records g hB.acyclic hB.std ok e R (prog e) [] [] _ hrun
  obtain ⟨ds, hfr⟩ := exec_frame g ok e (prog e) [] [] (runStart e b)
  rw [← hB.eff e] at hrec hfr
  have hE : ((runEff g e b).exc = true ∧ (runEff g e b).dead e = false) ∨
      ∃ s q ag l ds, runEff g e b = { b with
        effStatus := s, sched := q, again := ag, log := l, ds := ds, failed := [],
        effDeps := fset b.effDeps e (execEff g e (g.eff e) [] [] (runStart e b)).2.1,
        effRan := fset b.effRan e true } := by
    unfold runEff
    dsimp only
    generalize execEff g e (g.eff e) [] [] (runStart e b) = r at hrec hfr
    obtain ⟨b1, acc, ws⟩ := r
    dsimp only at hrec hfr ⊢
    rcases hfr with hfr | hfr
    · right
      have hx : b1.exc = false := by rw [hfr]; exact h.exc
      have hcv : commitVers g acc b1 = acc := by unfold commitVers; rw [hB.std.1]
      rw [ite_eq_right (by rw [hx]; simp)]
      obtain ⟨s, q, ag, hq⟩ := sched_only e acc ws (commitEff g e acc b1)
      rw [hq]
      refine ⟨s, q, ag, b1.log ++ [e], linkEff g e (sigs (b1.effDeps e)) (sigs acc) b1.ds, ?_⟩
      unfold commitEff
      rw [hcv, hfr]
      simp [runStart, h.failed]
    · left
      have hx : b1.exc = true := by rw [hfr]
      rw [ite_eq_left hx]
      exact ⟨hx, by show b1.dead e = false; rw [hfr]; exact hd⟩
  have htd : runTeardown g false e b = b := by unfold runTeardown; rw [h.td e]
  have hRB : runBody g e b = { runEff g e b with
      td := fset (runEff g e b).td e none, ev := (runEff g e b).ev ++ [.run e false],
      kidsGen := fset (runEff g e b).kidsGen e ((runEff g e b).kidsGen e + 1) } := by
    unfold runBody
    rw [destroyKids_flat g hB.flat]
    simp only [htd, hB.teardown, ite_self, Option.isSome_none]
  rw [runEffect_flat g hB.flat, hd, hRB]
  simp only [Bool.false_eq_true, ite_false]
  generalize execEff g e (g.eff e) [] [] (runStart e b) = r at hrec hE
  rcases hE with ⟨hx, hd1⟩ | ⟨s, q, ag, l, ds', hE⟩
  · left
    rw [ite_eq_left hx]
    unfold handleError
    split
    · simp only [hB.flat e]
    · unfold invokeBoundary
      rw [ite_eq_right (by simp [hd1])]
      unfold boundaryUp
      simp only [hB.boundary, hB.flat e, Bool.false_eq_true, false_and, ite_false]
      exact hx
  · right
    have hx : (runEff g e b).exc = false := by rw [hE]; exact h.exc
    rw [ite_eq_right (by rw [hx]; simp), hE]
    obtain ⟨L, hL, hk⟩ := h.ev
    refine ⟨h.exc, h.src, h.dead, h.inert, h.susp, fun x => ?_, rfl, h.held, L ++ [.run e false], ?_,
      fun x => ⟨fun hn => ?_, fun hy => ?_⟩⟩
    · show fset b.td e none x = none
      rw [fset_apply]; split
      · rfl
      · exact h.td x
    · show b.ev ++ _ = _
      rw [hL, List.append_assoc]
    · have hxe : x ≠ e := fun hxe => hn false (by simp [hxe])
      have := (hk x).1 (fun t ht => hn t (List.mem_append_left _ ht))
      show fset _ _ _ x = _ ∧ fset _ _ _ x = _
      rw [fset_ne _ _ hxe, fset_ne _ _ hxe]; exact this
    · show ∀ s ∈ (prog x).reads (oracle (fset b.effDeps e r.2.1 x)) b.src.val,
        (lookup (fset b.effDeps e r.2.1 x) s).isSome
      by_cases hxe : x = e
      · subst hxe; rw [fset_same]; exact hrec
      · rw [fset_ne _ _ hxe]
        obtain ⟨t, ht⟩ := hy
        refine (hk x).2 ⟨t, ?_⟩
        rcases List.mem_append.mp ht with ht | ht
        · exact ht
        · simp at ht; exact absurd ht.1 hxe

/-- What the steps of a flush keep, while no exception propagates (sec-flush). -/
def KeptX (prog : Nat → RP V α) (a b : St V) : Prop := b.exc = true ∨ Kept prog a b

theorem visit_kept (hB : Blocks g ok prog) {a b : St V} (h : KeptX prog a b) {e : Nat}
    (he : e < g.nEff) {R : List Nat} (hi : InvR g b (excR g b (e :: R))) :
    KeptX prog a (visit g b e) := by
  unfold visit
  split
  · rename_i hx; exact .inl hx
  · rename_i hx
    have h := h.resolve_left hx
    unfold excR at hi; rw [ite_eq_right hx] at hi
    split
    · rename_i hl
      obtain ⟨hg, hc, hs, hef, hout⟩ := hi
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := isDirtyEff_ok g hB.acyclic hB.std b e hg hc hef
      have hlf := isDirtyEff_life g b e
      have hk : Kept prog a (isDirtyEff g b e).2 := by
        unfold isDirtyEff
        split
        · exact h
        · exact h
        · dsimp only
          split <;> exact h.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
      dsimp only
      split
      · rename_i hb
        refine runEffect_kept hB hk he (R := R) ⟨by rw [p1]; exact p2, p3, ?_, p4,
          fun x hx => by rw [St.life_dead hlf]; exact hout x hx⟩ ?_
        · intro x hx hlx
          have hlx' : b.live x = true := by rw [← St.life_live hlf]; exact hlx
          by_cases hxe : x = e
          · subst hxe
            have := hs x (p9 hb).2 hlx'
            exact ⟨this.1, by rw [p5]; exact this.2⟩
          · rw [p7 x hxe] at hx
            have := hs x hx hlx'
            exact ⟨this.1, by rw [p5]; exact this.2⟩
        · rw [St.life_dead hlf]; simp [St.live] at hl; exact hl.1
      · exact .inr hk
    · exact .inr h

theorem foldl_visit_kept (hB : Blocks g ok prog) {a : St V} (R : List Nat) :
    ∀ (l : List Nat) (b : St V), (∀ e ∈ l, e < g.nEff) → KeptX prog a b →
      InvR g b (excR g b (l ++ R)) → KeptX prog a (l.foldl (visit g) b)
  | [], _, _, h, _ => h
  | e :: l, b, hl, h, hi => by
    simp only [List.foldl_cons]
    exact foldl_visit_kept hB R l _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (visit_kept hB h (hl e List.mem_cons_self) hi)
      (visit_ok g hB.acyclic hB.std e (hl e List.mem_cons_self) _ b hi)

theorem KeptX.same {a b c : St V} (h : KeptX prog a b) (h0 : c.exc = b.exc) (h1 : c.src = b.src)
    (h2 : c.dead = b.dead) (h3 : c.inert = b.inert) (h4 : c.susp = b.susp) (h5 : c.td = b.td)
    (h6 : c.failed = b.failed) (h7 : c.ev = b.ev) (h8 : c.effDeps = b.effDeps)
    (h9 : c.effRan = b.effRan) (hh : b.held = [] → c.held = []) : KeptX prog a c :=
  h.imp (fun h => h0.trans h) (fun h => h.same h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hh)

/-- One step of a flush (sec-processbatch). -/
theorem step_kept (hB : Blocks g ok prog) {a b : St V} (h : KeptX prog a b) (hi : InvF g b) :
    KeptX prog a (step g b) := by
  have h0 : InvR g { b with sched := [], again := false }
      (excR g { b with sched := [], again := false } (travList g ++ userList g)) := by
    obtain ⟨a, b, c, d, e⟩ := hi
    refine InvR.toExc g ⟨a, b, fun x hx hl => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, e⟩
    have := c x hx hl
    exact ⟨this.1, Or.inr (mem_trav_user g this.1)⟩
  have hp : KeptX prog a (pass g b) := foldl_visit_kept hB (userList g) (travList g) _
    (fun e he => by simp [travList, List.mem_filter] at he; exact he.1)
    (h.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id) h0
  have h1 := pass_ok g hB.acyclic hB.std b hi
  unfold step
  dsimp only
  split
  · exact hp
  · rename_i hx
    unfold excR at h1; rw [ite_eq_right hx] at h1
    split
    · exact hp.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
    · have h1' : InvR g { pass g b with prev := fun _ => none }
          (excR g { pass g b with prev := fun _ => none } (userRun g (pass g b) ++ [])) := by
        rw [List.append_nil]
        exact InvR.toExc g (h1.userRun.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have h2 := foldl_visit_kept hB (a := a) [] (userRun g (pass g b))
        { pass g b with prev := fun _ => none } (fun e he => mem_userRun g he)
        (hp.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id) h1'
      exact h2.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

/-- The states between flushes in which no effect has thrown or been destroyed: those that the
    writes and the completed flushes of a component without errors reach (sec-flush). -/
structure Calm (g : Graph V) (st : St V) : Prop where
  reach : Reachable g st
  exc : st.exc = false
  dead : ∀ e < g.nEff, st.dead e = false
  inert : ∀ e, st.inert e = false
  susp : ∀ e, st.susp e = false
  td : ∀ e, st.td e = none
  failed : st.failed = []
  held : st.held = []

theorem Calm.init (hB : Blocks g ok prog) (vals : Nat → V) : Calm g (init g vals) :=
  ⟨.init vals, rfl, fun e he => by simp [SvelteReactivity.init, he, hB.flat e], fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem Calm.set {st : St V} (h : Calm g st) (i : Nat) (v : V) :
    Calm g (SvelteReactivity.set g st i v) := by
  have hr := Reachable.set (g := g) i v h.reach
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv]; exact h
  · rw [set_ne g st i v hv] at hr ⊢
    exact ⟨hr, h.exc, h.dead, h.inert, h.susp, h.td, h.failed, h.held⟩

/-- **A completed flush of block effects** (sec-flush, sec-instantiatecomponentelement): it changes
    no source, an effect that did not run keeps its dependencies, an effect that ran has recorded
    the signals that it read, and no effect is destroyed or dropped. -/
theorem flush_runs (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : flush g n st = .ok st') : Calm g st' ∧ Kept prog st st' := by
  have hinv := reachable_inv g hB.acyclic hB.std h.reach
  have h0 : Kept prog st st := ⟨h.exc, rfl, rfl, rfl, rfl, h.td, h.failed, id, [], by simp,
    fun e => ⟨fun _ => ⟨rfl, rfl⟩, fun ⟨t, ht⟩ => by cases ht⟩⟩
  obtain ⟨⟨hk, _⟩, -, -, hx⟩ := flush_ok_props g (fun b => KeptX prog st b ∧ InvF g b)
    (fun b hb => ⟨step_kept hB hb.1 hb.2, step_ok g hB.acyclic hB.std b hb.2⟩)
    (fun b x t p hb => ⟨hb.1.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id, InvF.view g hb.2 x t p⟩)
    n st st' ⟨.inr (h0.same h.exc.symm rfl rfl rfl rfl rfl rfl rfl rfl rfl id), InvF.start g hinv⟩ hf
  have hk := hk.resolve_left (by rw [hx]; simp)
  refine ⟨⟨.flushOk n h.reach hf, hx, fun e he => by rw [hk.dead]; exact h.dead e he,
    fun e => by rw [hk.inert]; exact h.inert e, fun e => by rw [hk.susp]; exact h.susp e,
    hk.td, hk.failed, hk.held h.held⟩, hk⟩

/-- After a completed flush each dependency that an effect recorded has the current value
    (reactivity.inv.no-lost-updates), and the effect has run. -/
theorem deps_current (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : flush g n st = .ok st') {e : Nat} (he : e < g.nEff) :
    st'.effRan e = true ∧ ∀ d ∈ st'.effDeps e, d.val = trueVal g st'.src d.sig := by
  have hc := (flush_runs hB h n hf).1
  obtain ⟨-, h2, h3, -⟩ := no_lost_updates hB.acyclic hB.std h.reach n hf e he
    (by simp [St.live, hc.dead e he, hc.inert e]) (by rw [hc.held]; simp) (.inl (hc.susp e))
    (by rw [hc.failed]; simp)
  exact ⟨h2, fun d hd => (h3 d hd).2.1⟩

/-- **A changed signal makes the effect run again** (component.dynamic.reactive,
    batch.inv.flush-completeness): when the current value of a signal that the last run of the
    effect read is not the value that it read, the effect runs in the next flush. -/
theorem rerun (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : flush g n st = .ok st') {e : Nat} (he : e < g.nEff) {d : Dep V}
    (hd : d ∈ st.effDeps e) (hv : trueVal g st.src d.sig ≠ d.val) :
    ∃ L t, st'.ev = st.ev ++ L ∧ Event.run e t ∈ L := by
  obtain ⟨-, hk⟩ := flush_runs hB h n hf
  obtain ⟨L, hL, hp⟩ := hk.ev
  by_cases hr : ∃ t, Event.run e t ∈ L
  · obtain ⟨t, ht⟩ := hr; exact ⟨L, t, hL, ht⟩
  · have hs := ((hp e).1 (fun t ht => hr ⟨t, ht⟩)).1
    have := (deps_current hB h n hf he).2 d (by rw [hs]; exact hd)
    rw [hk.src] at this
    exact absurd this.symm hv

/-! ## The result of the last run of an effect -/

/-- What is known of the last completed run of an effect: `σ` is the store of sources at that run,
    and the run recorded every signal that the program read, with the value that it had then
    (sec-get step 4). -/
def Ran (g : Graph V) (p : RP V α) (deps : List (Dep V)) (σ : Src V) : Prop :=
  ∀ s ∈ p.reads (trueVal g σ) σ.val, ∃ d ∈ deps, d.sig = s ∧ d.val = trueVal g σ s

/-- An effect that ran in a completed flush. The sources are those of the end of the flush, since no
    block effect writes. -/
theorem ran_now (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : flush g n st = .ok st') {e : Nat} (he : e < g.nEff) (hr : Recorded prog st' e) :
    Ran g (prog e) (st'.effDeps e) st'.src := by
  have hd := (deps_current hB h n hf he).2
  have hs : ∀ s ∈ (prog e).reads (oracle (st'.effDeps e)) st'.src.val,
      ∃ d ∈ st'.effDeps e, d.sig = s ∧ d.val = oracle (st'.effDeps e) s := by
    intro s hs
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hr s hs)
    obtain ⟨d, hd, h1, h2⟩ := lookup_mem hw
    exact ⟨d, hd, h1, by rw [h2, oracle, hw]; rfl⟩
  have hc := RP.run_congr (oracle (st'.effDeps e)) (trueVal g st'.src) st'.src.val (prog e) (fun s h => by
    obtain ⟨d, hm, h1, h2⟩ := hs s h
    rw [← h2, hd d hm, h1])
  intro s h
  rw [← hc.2] at h
  obtain ⟨d, hm, h1, -⟩ := hs s h
  exact ⟨d, hm, h1, by rw [hd d hm, h1]⟩

/-- **The result of the last run is current** (component.dynamic.reactive,
    reactivity.inv.no-lost-updates): after a completed flush, the result that the program had at the
    last run of the effect, at the sources `σ`, is the result for the current values of the signals,
    with the values that the plain variables had at that run. -/
theorem output_current (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : flush g n st = .ok st') {e : Nat} (he : e < g.nEff) {σ : Src V}
    (hr : Ran g (prog e) (st'.effDeps e) σ) :
    (prog e).run (trueVal g σ) σ.val = (prog e).run (trueVal g st'.src) σ.val :=
  (RP.run_congr _ _ _ _ (fun s hs => by
    obtain ⟨d, hm, h1, h2⟩ := hr s hs
    rw [← h2, (deps_current hB h n hf he).2 d hm, h1])).1

end

end SvelteRender.Pkg15Components03
