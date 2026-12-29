/-
  Annex D.7 (SvelteSSR), work package 00-front-29: what the machine does to its promises and to its list of commit actions (conformance.runtime.client).

  `Moves c w w'` says how `w'` can differ from `w` in the part of the machine that is neither the signals, the tree nor the tasks: runs of `{#await}` blocks start (sec-createawaitblock),
  and, only if `c`, blocks record commit actions (sec-updatebranchslot) and a batch takes them away. `absorb_mv`, `visits_mv`, `eager_mv`, `batch_mv`, `flush_mv`, `task_mv`: every function
  of the machine is a sequence of such moves. `Pkg00Front29.lean` has the invariants that follow.
-/
import SvelteSSR.Pkg00Front27Batch

namespace SvelteSSR.Pkg00Front29

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front26 SvelteSSR.Pkg00Front27

set_option autoImplicit false

/-- The microtask is the callback of a promise. -/
def isCb : Mt → Bool
  | .cb .. => true
  | .drain _ | .tick => false

/-- The commit actions, the promises, the callbacks that wait for them or that are queued, and the runs of the `{#await}` blocks. -/
structure Side where
  cq : List BName
  proms : List (Nat × Bool × Val)
  regs : List (Nat × Path × Nat)
  cbs : List Mt
  runs : List (Path × Run)
  next : Nat

/-- That part of a machine. -/
def side (w : W) : Side := ⟨w.cq, w.proms, w.regs, w.queue.filter isCb, w.runs, w.next⟩

/-- How the part `side` of a machine changes in a function of the runtime. -/
inductive Moves : Bool → W → W → Prop
  | keep {c : Bool} {w w' : W} (h : side w' = side w) : Moves c w w'
  | listen {c : Bool} (w : W) (hy : Bool) (L : Path) (n : Nat) : Moves c w (w.listen hy L n)
  | plain {c : Bool} (w : W) (L : Path) (v : Val) (h : ∀ n, v ≠ .prom n) :
      Moves c w { w with next := w.next + 1, runs := (L, ⟨w.next, v, true⟩) :: w.runs.filter (·.1 != L) }
  | commit (w : W) (k : BName) : Moves true w (w.commits k)
  | clear (w : W) : Moves true w { w with cq := [] }
  | trans {c : Bool} {a b d : W} : Moves c a b → Moves c b d → Moves c a d

variable {c : Bool}

theorem Moves.refl (w : W) : Moves c w w := .keep rfl

theorem Moves.weak {w w' : W} (h : Moves false w w') : Moves true w w' := by
  generalize hc : false = b at h
  induction h with
  | keep h => exact .keep h
  | listen => exact .listen ..
  | plain _ _ _ h => exact .plain _ _ _ h
  | commit => cases hc
  | clear => cases hc
  | trans _ _ a b => exact .trans (a hc) (b hc)

theorem Moves.back {a b d : W} (h : Moves c b d) (h0 : Moves c a b) : Moves c a d := .trans h0 h

theorem Moves.same {a b d : W} (h : Moves c a b) (e : side d = side b) : Moves c a d := .trans h (.keep e)

/-- What `f` does to any machine are such moves. -/
def Quiet (c : Bool) (f : Nd → List Ev → W → W) : Prop := ∀ o evs w, Moves c w (f o evs w)

theorem push_mv (w : W) (t : Task) : Moves c w (w.push t) := .keep (by
  unfold W.push side; dsimp only; split <;> simp [isCb])

theorem tick_mv (w : W) : Moves c w w.tick := .keep (by unfold W.tick side; simp [isCb])

theorem ensure_mv (w : W) : Moves c w w.ensure := by
  unfold W.ensure; split
  · exact .refl _
  · dsimp only; split
    · exact .keep rfl
    · exact .trans (b := { w with batch := true, prev := w.S }) (.keep rfl) (push_mv _ _)

theorem fold_mv {α : Type} {f : W → α → W} (hf : ∀ w x, Moves c w (f w x)) : ∀ (xs : List α) (w : W), Moves c w (xs.foldl f w)
  | [], _ => .refl _
  | x :: xs, w => Moves.back (fold_mv hf xs (f w x)) (hf w x)

theorem takes_mv (p : Phase) (b : Bnd) (v : Val) (w : W) : Moves c w (takes p b v w) :=
  .trans (b := w.at (switch p [(b.mode, gone)] b.mode w.m).1) (.keep rfl) (push_mv _ _)

theorem hear_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (hy : Bool) (p : Phase) (w : W) (x : Path × Val) : Moves c w (hear f hy p w x) := by
  unfold hear
  split
  · split
    · exact .listen ..
    · rename_i hv
      have h1 : Moves c w { w with next := w.next + 1, runs := (x.1, ⟨w.next, x.2, true⟩) :: w.runs.filter (·.1 != x.1) } := .plain _ _ _ hv
      dsimp only; split
      · exact h1
      · split
        · exact Moves.same h1 rfl
        · exact Moves.back (hf _ _ _) (Moves.same h1 rfl)
  · exact .refl _

theorem catches_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (o : Nd) (ex : List Tag) (P : Option Path) (b : Bnd) (v : Val) (w : W) : Moves c w (catches f p o ex P b v w) := by
  unfold catches
  split
  · exact push_mv _ _
  split
  · exact .refl _
  have h1 : Moves c w (f o (w.contentStops o b P ex) { w with dying := b.L :: w.dying }) := Moves.back (hf _ _ _) (.keep rfl)
  dsimp only
  split
  · exact Moves.same h1 rfl
  · exact Moves.back (takes_mv _ _ _ _) (Moves.same h1 rfl)

theorem raise_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) (w : W) :
    Moves c w (raise f p o no ex P v w) := by
  unfold raise; split
  · exact catches_mv hf _ _ _ _ _ _ _
  · exact catches_mv hf _ _ _ _ _ _ _
  · exact .keep rfl

theorem refuse_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (P : Path) (y : Path × Val) (w : W) : Moves c w (refuse f p P y w) := by
  unfold refuse; split
  · exact catches_mv hf _ _ _ _ _ _ _
  · exact .keep rfl

theorem show1_mv {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, Moves c w (f o no evs w)) (p : Phase) (no : Option Path) (b : Bnd) (i : Nat) (w : W) :
    Moves c w (show1 f p no b i w) := Moves.back (hf _ _ _ _) (Moves.same (ensure_mv w) rfl)

theorem reset1_mv {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, Moves c w (f o no evs w)) (p : Phase) (b : Bnd) (w : W) : Moves c w (reset1 f p b w) := by
  unfold reset1; split
  · have h1 : Moves c w (f w.t none (switch p [(b.mode, gone)] b.mode w.m).2 (w.at (switch p [(b.mode, gone)] b.mode w.m).1)) := Moves.back (hf _ _ _ _) (.keep rfl)
    dsimp only
    split
    · exact Moves.back (ensure_mv _) h1
    · exact Moves.back (show1_mv hf _ _ _ _ _) h1
  · exact .keep rfl

theorem saw_side (S : Sto) : ∀ (ws : List CE) (w : W), side (w.saw S ws) = side w
  | [], _ => rfl
  | c :: ws, w => saw_side S ws { w with prev := if w.prev.ver c = 0 then copy c S w.prev else w.prev, seen := w.seen.map (copy c (if w.prev.ver c = 0 then copy c S w.prev else w.prev)) }

theorem look_side (w : W) (td : Bool) (e : CE) : side (w.look td e).1 = side w := by unfold W.look; split <;> rfl

theorem assign_mv (p : Phase) (td : Bool) (s : Src) (x : V) (w : W) : Moves c w (w.assign p td s x) := by
  have he : Moves c w (if p = .out then w.ensure else w) := by
    split
    · exact ensure_mv w
    · exact .refl _
  refine Moves.back (.keep ?_) he
  unfold W.assign
  dsimp only
  split
  · rfl
  · show side (W.saw _ _ _) = _
    rw [saw_side]; rfl

theorem caught_mv (a : PS) : Moves c a.w a.caught.w := .keep (by unfold PS.caught; split <;> rfl)

theorem execP_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (td : Bool) (P : Prg) : ∀ (as : List CAct) (k i : Nat) (a : PS),
    Moves c a.w (execP f p td P k i as a).w
  | [], _, _, _ => by simp only [execP]; exact .refl _
  | _ :: as, k + 1, i, a => by simp only [execP]; exact execP_mv hf p td P as _ _ a
  | .skip :: as, 0, i, a => by simp only [execP]; exact execP_mv hf p td P as _ _ a
  | .set s e :: as, 0, i, a => by
    simp only [execP]
    split
    · exact .refl _
    split
    · refine Moves.back (execP_mv hf p td P as _ _ _) ?_
      refine Moves.back (caught_mv _) ?_
      exact Moves.back (hf _ _ _) (.keep rfl)
    split
    · refine Moves.back (execP_mv hf p td P as _ _ _) ?_
      exact Moves.back (caught_mv _) (reset1_mv (fun o _ evs w => hf o evs w) p _ a.w)
    · refine Moves.back (execP_mv hf p td P as _ _ _) ?_
      exact Moves.back (assign_mv _ _ _ _ _) (.keep (look_side _ _ _))
  | .log l e :: as, 0, i, a => by
    have h0 : Moves c a.w (a.w.look td e).1 := .keep (look_side _ _ _)
    simp only [execP]
    split
    · exact .refl _
    split
    · split
      · exact Moves.back (execP_mv hf p td P as _ _ _) h0
      · split
        · refine Moves.back (execP_mv hf p td P as _ _ _) ?_
          exact Moves.back (catches_mv hf _ _ _ _ _ _ _) h0
        · split
          · exact Moves.back (execP_mv hf p td P as _ _ _) h0
          · exact h0
    · split
      · refine Moves.back (execP_mv hf p td P as _ _ _) ?_
        exact Moves.same h0 rfl
      · exact h0
      · exact Moves.back (execP_mv hf p td P as _ _ _) h0
      · exact Moves.back (execP_mv hf p td P as _ _ _) h0
      · exact Moves.back (execP_mv hf p td P as _ _ _) h0

theorem runTd_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (w : W) (P : Prg) : Moves c w (runTd f p w P) := by
  unfold runTd; split
  · have h1 := Moves.back (execP_mv hf p true P P.td 0 0 { w := w.put (wr p (P.cell 1) .undef w.m) }) (Moves.keep (c := c) (w := w) (w' := w.put (wr p (P.cell 1) .undef w.m)) rfl)
    dsimp only; split
    · exact h1
    · exact Moves.back (raise_mv hf _ _ _ _ _ _ _) h1
  · exact .refl _

theorem track_mv (p : Phase) (s : Spec) (nx own : Option Stat) (w : W) : Moves c w (w.track p s nx own) := .keep (by unfold W.track; split <;> rfl)

theorem cells_mv (p : Phase) (v : Val) (ss : List Src) (w : W) : Moves c w (w.cells p ss v) := fold_mv (f := fun w s => w.put (wr p s v w.m)) (fun _ _ => .keep rfl) ss w

theorem settle_mv (P : Prg) (w : W) : Moves c w (w.settle P) := .keep (by unfold W.settle; split <;> rfl)

theorem finish_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (P : Prg) (s : Spec) (on : Bool) (err : Option Val) (w : W) : Moves c w (finish f p P s on err w) := by
  unfold finish
  split
  · split
    · exact .refl _
    · exact raise_mv hf _ _ _ _ _ _ _
  · split
    · exact .refl _
    · split
      · exact Moves.back (settle_mv _ _) (.keep rfl)
      · exact Moves.back (runTd_mv hf _ _ _) (.keep rfl)

theorem create_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (P : Prg) (w : W) : Moves c w (w.create f p P) := by
  unfold W.create; split
  · exact .refl _
  · dsimp only
    split
    · exact Moves.back (hf _ _ _) (.keep rfl)
    · exact Moves.back (hf _ _ _) (.keep rfl)

theorem runPrg_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (P : Prg) (s : Spec) (w : W) : Moves c w (runPrg f p P s w).1 := by
  have hb : ∀ nx, Moves c w (before f p P s nx w) := fun nx => by
    refine Moves.back (runTd_mv hf p _ P) (Moves.back (fold_mv (fun w i => ?_) _ _) (Moves.back (track_mv _ _ _ _ _) (cells_mv _ _ _ _)))
    split
    · exact Moves.back (hf _ _ _) (.keep rfl)
    · exact .refl _
  unfold runPrg
  dsimp only
  split
  · exact hb _
  · have hc : ∀ nx on (a : PS), Moves c a.w (commitP p P s nx on a) := fun nx on a => by
      unfold commitP; split
      · exact Moves.back (track_mv _ _ _ _ _) (cells_mv _ _ _ _)
      · exact .refl _
    have he := fun nx => Moves.back (execP_mv hf p false P P.code 0 0 { w := Pkg00Front26.before f p P s nx w }) (hb nx)
    have h1 := fun nx on on' err => Moves.back (finish_mv hf p P s on' err _) (Moves.back (hc nx on _) (he nx))
    split
    · exact Moves.back (create_mv hf p P _) (h1 _ _ _ _)
    · exact h1 _ _ _ _

theorem latch_mv (p : Phase) (w : W) (t : Tag) (v : Val) : Moves c w (latch p w t v) := .keep (by unfold latch; split <;> (try split) <;> rfl)

theorem asks_mv (w : W) (t : Tag) (v : Val) : Moves c w (w.asks t v) := by
  unfold W.asks; split
  · exact push_mv _ _
  · exact .refl _

theorem deed_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (hy : Bool) (p : Phase) (o : Nd) (news : List Bnd) (w : W) (e : Ev) : Moves c w (deed f hy p o news w e) := by
  have ha : ∀ e, Moves c w (w.add e) := fun _ => .keep rfl
  unfold deed
  split
  · dsimp only
    split
    · split
      · exact Moves.back (runPrg_mv hf _ _ _ _) (.keep rfl)
      · exact .keep rfl
    · exact .keep rfl
  · split
    · split
      · exact runTd_mv hf _ _ _
      · exact .refl _
    · exact ha _
  · split
    · split
      · exact Moves.back (catches_mv hf _ _ _ _ _ _ _) (.keep rfl)
      · exact ha _
    split
    · exact Moves.back (hear_mv hf hy p _ _) (ha _)
    split
    · exact latch_mv _ _ _ _
    split
    · exact asks_mv _ _ _
    split
    · split
      · exact catches_mv hf _ _ _ _ _ _ _
      · exact .refl _
    · exact ha _
  · exact ha _

theorem deeds_mv {g : W → Ev → W} (hg : ∀ w e, Moves c w (g w e)) (o : Nd) : ∀ (es : List Ev) (t : Option Tag) (w : W), Moves c w (deeds g o t es w)
  | [], t, w => by
    simp only [deeds]; split
    · exact .refl _
    · exact .keep rfl
  | e :: es, t, w => by
    have h3 : Moves c w (w.add (lastStop o t)) := .keep rfl
    simp only [deeds]; split
    · exact .refl _
    split
    · exact Moves.back (deeds_mv hg o es t _) (hg _ _)
    split
    · exact Moves.back (deeds_mv hg o es none _) h3
    · exact Moves.back (deeds_mv hg o es _ _) (Moves.back (hg _ _) h3)

theorem fall_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (w0 : W) (x : Tag × Val) (w : W) :
    Moves c w (fall f p o no ex w0 x w) := by
  have h2 : Moves c w (f w.t (W.newStops { w with ahead := x.1 :: w.ahead } o x.1.1) { w with ahead := x.1 :: w.ahead }) := Moves.back (hf _ _ _) (.keep rfl)
  have h1 := Moves.same (d := w0.back _) h2 rfl
  unfold fall; dsimp only
  split
  · exact Moves.back (raise_mv hf _ _ _ _ _ _ _) (.keep rfl)
  · split
    · exact h1
    · exact Moves.back (raise_mv hf _ _ _ _ _ _ _) h1

theorem close_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (o : Nd) (w0 w : W) : Moves c w (close f o w0 w) := by
  unfold close; split
  · exact .refl _
  · split
    · exact Moves.same (Moves.back (hf _ _ { w with halt := none }) (.keep rfl)) rfl
    · exact .keep rfl

/-- **What follows from side effects** starts runs of `{#await}` blocks and changes nothing else of `side`: no promise is settled, no callback runs, no commit action is recorded. -/
theorem absorb_mv (hy : Bool) (p : Phase) : ∀ (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) (w : W), Moves c w (absorb hy p k o no evs w)
  | 0, _, _, _, _ => .keep rfl
  | k + 1, o, no, evs, w => by
    have hf : Quiet c (fun o evs w => absorb hy p k o none evs w) := fun o evs w => absorb_mv hy p k o none evs w
    simp only [absorb]
    generalize (if hy = true then w.early evs else evs) = evs
    have h1 : ∀ (news : List Bnd) (xs : List Ev), Moves c w (deeds (deed (fun o evs w => absorb hy p k o none evs w) hy p o news) w.t none xs (w.start o evs)) :=
      fun news xs => Moves.back (deeds_mv (fun w e => deed_mv hf hy p o news w e) _ xs none _) (.keep rfl)
    split
    · exact .keep rfl
    · refine Moves.back (close_mv hf o w _) ?_
      split
      · exact Moves.back (fall_mv hf _ _ _ _ _ _ _) (h1 _ _)
      · exact h1 _ _

theorem after_mv (hy : Bool) (p : Phase) : Quiet c (after hy p) := fun o evs w => absorb_mv hy p _ o none evs w

theorem visits_mv : ∀ (n : Nat) (w : W) (l : List Spec) (a : Bool), Moves c w (visitsE n w l a).1
  | 0, _, _, _ => .refl _
  | n + 1, w, l, a => by
    simp only [visitsE]; split
    · exact .refl _
    · split
      · have h1 : ∀ (y : Path × Path × Val) (m : M), Moves c w (refuse (fun o evs w => absorb false .trav deepest o none evs w) .trav y.1 y.2 (w.at m)) :=
          fun y m => Moves.back (refuse_mv (fun o evs w => absorb_mv _ _ _ _ _ _ _) _ _ _ _) (.keep rfl)
        split
        · exact h1 _ _
        · exact Moves.back (visits_mv n _ _ _) (h1 _ _)
      · split
        · split
          · exact Moves.back (absorb_mv _ _ _ _ _ _ _) (.keep rfl)
          · exact Moves.back (visits_mv n _ _ _) (Moves.back (absorb_mv _ _ _ _ _ _ _) (.keep rfl))
        · exact Moves.back (visits_mv n _ _ _) (.keep rfl)

theorem rounds_mv : ∀ (n : Nat) (w : W), Moves c w (roundsE n w).1
  | 0, _ => .keep rfl
  | n + 1, w => by
    have h : Moves c w (visitsE w.t.size { w with t := enter w.t, more := false, wrote := false } [] false).1 := Moves.back (visits_mv _ _ _ _) (.keep rfl)
    simp only [roundsE]; split
    · exact h
    · split
      · exact Moves.back (rounds_mv n _) h
      · exact h

theorem renew_mv (k : BName) (w : W) : Moves c w (renew k w) := .keep (by unfold renew; split <;> (try split) <;> rfl)

theorem eager_mv : ∀ (n : Nat) (o : List BName) (w : W), Moves true w (eagerE n o w)
  | 0, _, _ => .refl _
  | n + 1, o, w => by
    simp only [eagerE]
    split
    · exact .refl _
    split
    · exact Moves.back (eager_mv n _ _) (raise_mv (after_mv _ _) _ _ _ _ _ _ _)
    split
    · exact Moves.back (eager_mv n _ _) (Moves.back (absorb_mv _ _ _ _ _ _ _) (.keep rfl))
    split
    · exact .refl _
    · split
      · exact renew_mv _ _
      · refine Moves.back (eager_mv n _ _) ?_
        exact Moves.back (absorb_mv _ _ _ _ _ _ _) (Moves.same (Moves.back (.commit _ _) (renew_mv _ w)) rfl)

theorem tell_mv {f : Nd → List Ev → W → W} (hf : Quiet c f) (p : Phase) (s : Spec) : ∀ (evs : List Ev) (i : Nat) (rs : List (Nat × Bnd)) (w : W), Moves c w (tell f p s i rs evs w) := by
  have h0 : ∀ (i : Nat) (rs : List (Nat × Bnd)) (w : W), Moves c w ((rs.filter fun x => x.1 = i).foldl (fun w x => if w.halt.isSome then w else
      reset1 (fun o _ evs w => f o (evs.filter fun e => match e with | .stop t _ => t != s.t | _ => true) w) p x.2 w) w) := fun i rs w => fold_mv (fun w x => by
    split
    · exact .refl _
    · exact reset1_mv (fun _ _ _ _ => hf _ _ _) _ _ _) _ _
  intro evs
  induction evs with
  | nil =>
    intro i rs w
    unfold tell
    dsimp only
    split
    · exact Moves.same (h0 i rs w) rfl
    · exact h0 i rs w
  | cons e es ih =>
    intro i rs w
    unfold tell
    dsimp only
    split
    · exact h0 i rs w
    · refine Moves.back (Moves.back (ih _ _ _) ?_) (h0 i rs w)
      split
      · exact .keep rfl
      · split
        · exact catches_mv hf _ _ _ _ _ _ _
        · exact .refl _

theorem told_side (w : W) (S : Sto) (ws : List CE) (evs : List Ev) (m : M) : side (((w.saw S ws).add evs).at m) = side w := saw_side S ws w

theorem turn_mv (w : W) (s : Spec) : Moves true w (turnE w s) := by
  have key : ∀ n o w', Moves true w w' → Moves true w { eagerE n o w' with t := (eagerE n o w').t.map calmM } := fun n o w' h => .same (.back (eager_mv n o w') h) rfl
  unfold turnE
  split
  · exact .refl _
  split
  · exact .refl _
  rename_i x _
  split
  · exact .refl _
  dsimp only
  split
  · exact .keep rfl
  have h0 : Moves true w { w with S := (dec x.e x.x w.S).1.sync w.t } := .keep rfl
  split
  · exact .back (refuse_mv (after_mv _ _) _ _ _ _) h0
  split
  · rename_i P _
    have h2 := Moves.back (runPrg_mv (c := true) (after_mv false .user) .user P s (({ w with S := (dec x.e x.x w.S).1.sync w.t } : W).add [.run s.t s.l w.t.dom])) (.same h0 rfl)
    split
    · exact .same h2 rfl
    · exact key _ _ _ h2
  refine key _ _ _ ?_
  split
  · exact .back (tell_mv (after_mv false .user) _ _ _ _ _ _) (.keep (told_side _ _ _ _ _))
  · have h1 := fun rs evs (m : M) (evs' : List Ev) S1 ws => Moves.back (tell_mv (c := true) (after_mv false .user) .user { s with td := false } evs 0 rs (((w.saw S1 ws).add evs').at m))
      (.keep (told_side w S1 ws evs' m))
    split
    · exact h1 _ _ _ _ _ _
    · exact .back (raise_mv (after_mv _ _) _ _ _ _ _ _ _) (h1 _ _ _ _ _ _)

theorem batch_mv (k : Nat) (w : W) : Moves true w (batchE k w) := by
  have h : Moves true w (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1 := Moves.back (rounds_mv _ _) (.keep rfl)
  unfold batchE
  dsimp only
  generalize roundsE k { w with t := w.t.map openM, seen := some w.prev } = o at h ⊢
  split
  · exact h
  · have h1 : Moves true w ({ o.1 with cq := [] }.at ⟨o.1.S, (comN o.1.t).2⟩) := .same (h.trans (.clear _)) rfl
    have h2 := Moves.back (after_mv (c := true) false .out o.1.t (comEvs o.1.cq o.1.t) _) h1
    exact .back (fold_mv turn_mv _ _) (.same h2 rfl)

theorem flush_mv (r : Nat) : ∀ (k : Nat) (w : W), Moves true w (flushE r k w)
  | 0, w => by simp only [flushE]; split <;> exact .keep rfl
  | k + 1, w => by
    simp only [flushE]
    split
    · exact .refl _
    · split
      · exact Moves.back (flush_mv r k _) (batch_mv r w)
      · exact .keep rfl

theorem callE_mv (fn : List CAct) (w : W) : Moves c w (callE fn w).1 := by
  unfold callE; dsimp only; split
  · exact .keep rfl
  · exact Moves.same (ensure_mv w) rfl

theorem give_mv (w : W) (k : Pkg00Front25.Key) : Moves c w (w.give k) := by
  unfold W.give; dsimp only; split
  · exact .refl _
  · exact .keep rfl

theorem task_mv {f : W → W} (hf : ∀ w, Moves true w (f w)) (k : Nat) (w : W) (t : Task) : Moves true w (task f k w t) := by
  unfold task
  split
  · exact .refl _
  split
  · split
    · exact flush_mv _ _ _
    · exact .refl _
  · split
    · split
      · exact Moves.back (hf _) (Moves.back (absorb_mv _ _ _ _ _ _ _) (Moves.same (ensure_mv w) rfl))
      · exact .refl _
    · exact .refl _
  · exact give_mv _ _
  · split
    · exact show1_mv (absorb_mv _ _ _) _ _ _ _ _
    · exact .refl _
  · split
    · exact .refl _
    · have h1 : ∀ m : M, Moves true w (w.ensure.at m) := fun m => Moves.same (ensure_mv w) rfl
      have h2 : ∀ (o : Option (List CAct)) (g : List CAct → List CAct) (e : List CAct → W × Option Val → Option Val) (m : M), Moves true w (match o with
          | some fn => ((callE (g fn) (w.ensure.at m)).1, e fn (callE (g fn) (w.ensure.at m)))
          | none => (w.ensure.at m, none) : W × Option Val).1 := by
        intro o g e m
        cases o with
        | none => exact h1 m
        | some fn => exact Moves.back (callE_mv _ _) (h1 m)
      dsimp only
      split
      · exact Moves.back (raise_mv (after_mv _ _) _ _ _ _ _ _ _) (h2 _ _ (fun fn r => r.2.or (if fn.any fun a => match a with | .set s _ => decide (s = _) | _ => false then some resetErr else none)) _)
      · split
        · exact Moves.back (show1_mv (absorb_mv _ _ _) _ _ _ _ _) (h2 _ _ (fun fn r => r.2.or (if fn.any fun a => match a with | .set s _ => decide (s = _) | _ => false then some resetErr else none)) _)
        · exact h2 _ _ (fun fn r => r.2.or (if fn.any fun a => match a with | .set s _ => decide (s = _) | _ => false then some resetErr else none)) _

theorem drain_mv {f : W → W} (hf : ∀ w, Moves true w (f w)) (k : Nat) (w : W) : Moves true w (drain f k w) :=
  Moves.back (fold_mv (task_mv hf k) _ _) (.keep rfl)

theorem sync_mv (k : Nat) : ∀ (n : Nat) (w : W), Moves true w (syncE k n w)
  | 0, w => by simp only [syncE]; split <;> exact .keep rfl
  | n + 1, w => by
    simp only [syncE]
    split
    · exact .refl _
    split
    · exact Moves.back (sync_mv k n _) (drain_mv (fun w => .refl w) k w)
    split
    · exact Moves.back (sync_mv k n _) (flush_mv _ _ _)
    · exact .refl _

theorem flushSync_mv (k : Nat) (w : W) : Moves true w (flushSync k w) :=
  Moves.same (Moves.back (sync_mv k k { w with sync := true }) (.keep rfl)) rfl

theorem shows_mv (w : W) (b : Bnd) : Moves c w (w.shows b) := Moves.same (push_mv w (.show b.L (w.born b))) rfl

theorem begin_mv (hy : Bool) (h : Src) (S : Sto) (n : Nd) (evs : List Ev) : Moves true { S := S, t := n } (begin hy h S n evs) := by
  have h1 : Moves true { S := S, t := n } (absorb hy .out deepest bare none evs ({ S := S, t := n : W }).ensure) := Moves.back (absorb_mv _ _ _ _ _ _ _) (ensure_mv _)
  unfold begin
  dsimp only
  split
  · refine Moves.back (fold_mv (fun w b => ?_) _ _) (Moves.same h1 rfl)
    split
    · exact shows_mv _ _
    · exact .refl _
  · exact h1

end SvelteSSR.Pkg00Front29
