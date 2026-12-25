/-
  Annex D.1, package 07-reactivity-03: a new effect is the last child of its parent, and the effects of a
  root effect that outlived its creator still re-run.

  Clause references: sec-createeffect, sec-markreactions, sec-scheduleeffect, sec-effect-root.
-/
import SvelteReactivity.Pkg07Reactivity03Once

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : OG V X R}

/-- An exception propagates until the operation ends: no task of the machine catches it. -/
theorem goO_exc (n : Nat) (t : OT V X) (st : OS V X R) (hw : WF st.m) (hx : st.m.exc = true) (hb : TB g t st) :
    (goO g n t st).m.exc = true := by
  have ab : ∀ (w : Why) (c : Nat) (a : MS V X R), (abortE g.mg w c a).exc = a.exc := by
    intro w c a
    rcases abortE_form g.mg w c a with ⟨h, _⟩ | ⟨_, _, _, h⟩
    · rw [h]
    · exact h.exc
  have te : ∀ (e : Nat) (b : OS V X R), b.m.exc = true → (tearO g e b).m.exc = true := by
    intro e b h
    unfold tearO; split
    · rfl
    · rcases teardownE_form g.mg e b.m with ⟨h', _⟩ | ⟨_, _, _, h'⟩
      · show (teardownE g.mg e b.m).exc = true; rw [h']; exact h
      · exact h'.exc.trans h
  have sr : ∀ (e : Nat) (a : MS V X R), (startRun g.mg e a).exc = a.exc := by
    intro e a
    unfold startRun; dsimp only; split <;> exact ab _ _ _
  have cm : ∀ (td : Option (List (Nat × V))) (a : MS V X R), (commitR g.mg td a).exc = a.exc := by
    intro td a
    suffices h : (commitRun g.mg td a).exc = a.exc by
      unfold commitR; split
      · exact h
      · rw [(setReq_same _ _ _).2.2.2]; exact h
    unfold commitRun; split
    · rfl
    · dsimp only; split
      · rfl
      · split
        · split
          · exact (wrList_q g.mg _ _).exc
          · rfl
        · split
          · exact (schedule_q _ _).exc
          · rfl
  have hS : Stable g (fun b => b.m.exc = true) (fun _ => True) (fun _ => True) := by
    constructor
    case q => intro b m' hq h; exact hq.exc.trans h
    case exc => intro b _; rfl
    case clear => intro b e h; show (clearKids e b.m).exc = true; unfold clearKids; split <;> exact h
    case attach => intro b p c h; show (attach p c b.m).exc = true; unfold attach; (repeat' split) <;> exact h
    case detach => intro b c h; show (detach c b.m).exc = true; unfold detach; split <;> exact h
    case abort => intro b c h; exact (ab _ _ _).trans h
    case tear => intro b e _ h; exact te _ _ h
    case start => intro b e _ h _ _; exact (sr _ _).trans (te _ _ h)
    case kill =>
      intro b e _ h _
      show (markDead e (tearO g e b).m).exc = true
      unfold markDead kill unlink
      (repeat' split) <;> exact te _ _ h
    case commit =>
      intro b v h
      unfold commitO; split
      · exact h
      · dsimp only; split
        · split
          · rfl
          · exact (cm _ _).trans h
        · exact (cm _ _).trans h
    case sig =>
      intro b h; show (markReq b.m).exc = true
      unfold markReq; split
      · exact h
      · rw [(setReq_same _ _ _).2.2.2]; exact h
    case abrupt =>
      intro b h
      have ha : (abruptRun b.m).exc = true := by unfold abruptRun; dsimp only; (repeat' split) <;> rfl
      show (abruptR b.m).exc = true
      unfold abruptR; split
      · exact ha
      · rw [(setReq_same _ _ _).2.2.2]; exact ha
    case user => intro b p t _ _ h; exact h
    case sync => intro b p t _ _ h; exact (sr _ _).trans h
    all_goals intros
    all_goals first | trivial | assumption
  exact (goO_inv hS n t st hw hx (by cases t <;> simp [TP]) hb).1.2.2

/-- **[[Children]] is in the order of creation** (step 6.a of sec-createeffect, the order of
  req reactivity.effect.teardown-on-destroy): when CreateEffect with parent `p` completes, the new effect
  is the last child of `p`. -/
theorem spawn_last {st : OS V X R} (h : Ok st) (hs : g.server = false) (n t : Nat) {p : Nat} {rp : ER V X}
    (hp : st.m.effs p = some rp) (hx : (goO g (n + 1) (.spawn (some p) t) st).m.exc = false) :
    ∃ rp', (goO g (n + 1) (.spawn (some p) t) st).m.effs p = some rp' ∧ rp'.kids.getLast? = some st.m.next := by
  have hat : ∀ (S : MS V X R) q, S.effs p = some q →
      ∃ rp', (attach (some p) st.m.next S).effs p = some rp' ∧ rp'.kids.getLast? = some st.m.next := by
    intro S q hq
    exact ⟨{ q with kids := q.kids ++ [st.m.next] }, by simp [attach, hq, oset], by simp⟩
  have c1 := createP_mk h.wf (some p) t p
  have hw : WF (createP (some p) t st.m) := (createP_mono h.wf (some p) t).2
  rw [goO] at hx ⊢
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx ⊢
  split
  · obtain ⟨r, h1, _⟩ := ((c1.1.trans (ensureBatch_q _).e1.mono).trans (schedule_q _ st.m.next).e1.mono).2 p rp hp
    exact hat _ r h1
  · rename_i hk
    have m2 := startRun_mono g.mg hw st.m.next
    have m3 := goO_mono (g := g) n (.exec (g.prog t)) (st.up (fun m => startRun g.mg st.m.next (createP (some p) t m))) m2.2 trivial
    split
    · rename_i hexc
      -- the new effect is destroyed, and the exception propagates
      exfalso
      revert hx
      split
      · rename_i hk'; exact absurd hk' hk
      · rw [ite_eq_left hexc]
        intro hx
        rw [goO_exc n (.destroyE st.m.next) _ m3.1 hexc trivial] at hx; cases hx
    · obtain ⟨r, h1, _⟩ := ((c1.1.trans m2.1).trans m3.2.1).2 p rp hp
      exact hat _ r h1

/-- **The effects of a surviving root effect keep running** (req reactivity.effect.root-independent): whatever happened to the
  creator of a root effect, an effect `x` below it that is not destroyed, with the dependencies of its last run
  (`root_subtree_untouched`), is scheduled and dirty after a write that changes one of its dependencies;
  the next flush visits it. (`d.ver ≤ wv`: the versions that a run records come from the counter of
  sec-newversion.) -/
theorem write_schedules {st : OS V X R} (h : Ok st) (hs : g.server = false) {x i : Nat} {rx : ER V X}
    (hr : st.m.effs x = some rx) (hd : rx.dead = false) {d : Dep (Except X V)} (hm : d ∈ rx.deps) (hi : d.sig = .src i)
    (hv : d.ver ≤ st.m.d.wv) {v : V} (hne : g.x.srcEquals i v (st.m.d.sval i) = false) (fuel : Nat) :
    x ∈ (runOp g fuel (.set i v) st).m.sched ∧ (runOp g fuel (.set i v) st).m.dirtyB x = true ∧
    (runOp g fuel (.set i v) st).m.effs x = some rx := by
  show x ∈ (wr g.mg false st.m i v).sched ∧ (wr g.mg false st.m i v).dirtyB x = true ∧ (wr g.mg false st.m i v).effs x = some rx
  have hE : (wr g.mg false st.m i v).effs x = some rx := by rw [(wr_q g.mg false st.m i v).effs]; exact hr
  obtain ⟨S, hS, e1, e2, e3⟩ : ∃ S, wr g.mg false st.m i v = markAll S (.src i) ∧ S.effs = st.m.effs ∧ S.next = st.m.next ∧
      S.d = setS g.x i v st.m.d := by
    unfold wr
    rw [show g.mg.x.srcEquals i v (st.m.d.sval i) = false from hne, show g.mg.server = false from hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, (ensureBatch_q st.m).effs, (ensureBatch_q st.m).next, ?_⟩
    show setS g.x i v (ensureBatch st.m).d = _
    unfold ensureBatch; split <;> rfl
  rw [hS] at hE ⊢
  obtain ⟨l, h1, h2⟩ := markAll_eq S (.src i)
  have hv' : S.d.curVer d.sig ≠ d.ver := by
    rw [e3, hi]; unfold setS; rw [hne]
    show fset st.m.d.sver i (st.m.d.wv + 1) i ≠ _
    simp [fset]; omega
  refine ⟨?_, ?_, hE⟩
  · rw [h1]
    refine h2 x (mem_affected (r := rx) (by rw [e1]; exact hr) (by rw [e2]; exact h.wf.lt hr) hd hm ?_)
    rw [hi]; simp [reachB]
  · unfold MS.dirtyB
    rw [hE]
    have : (markAll S (.src i)).d = S.d := by rw [h1]
    rw [this]
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false]
    exact .inr ⟨d, hm, by simp [hv']⟩

end SvelteReactivity.Pkg07Reactivity03
