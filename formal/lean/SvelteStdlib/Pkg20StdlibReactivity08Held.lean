/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: which deriveds are connected (`Held` of
  Pkg20StdlibReactivity07Held.lean) in the programs of `from-store`: a derived whose [[Connected]] is true is reached from an effect or from a
  run in progress, and one whose [[Connected]] is false owns no render effect of createSubscriber, unless it called *subscribe* while it was not
  connected. The proof is that of Pkg20StdlibReactivity07Held.lean; it differs in the start functions, which run the code of stores.
-/
import SvelteStdlib.Pkg20StdlibReactivity08Rel

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace From

open Pkg20StdlibReactivity06
open Pkg20StdlibReactivity07 (Host HostOp Target Callback Reg shape Alive Held LiveOK ConnOK Loose Reached Graph settle_held record_held write_held callVal_held push_held
  setConn_held setConn_conn roots_congr mem_roots mem_derDeps)

variable {P : Prog} {n s : Nat}

/-- A run of effectFn changes no derived, no effect and no run in progress; it adds at most one render effect. -/
theorem effectFn_frame (m : Nat) (x : Rx) (s' : Nat) (w : St) :
    (effectFn P.env (lvl P.env m) x s' w).2.c.ders = w.c.ders ∧ (effectFn P.env (lvl P.env m) x s' w).2.c.effs = w.c.effs ∧
    (effectFn P.env (lvl P.env m) x s' w).2.c.frames = w.c.frames ∧ (∀ ev ∈ w.tr, ev ∈ (effectFn P.env (lvl P.env m) x s' w).2.tr) ∧
    ∀ p ∈ (effectFn P.env (lvl P.env m) x s' w).2.c.live, p ∈ w.c.live ∨ p = (x, s') := by
  unfold effectFn
  split
  · cases m with
    | zero => exact ⟨rfl, rfl, rfl, fun _ h => List.mem_append_left _ (List.mem_append_left _ h), fun _ h => .inl h⟩
    | succ m =>
      have hg := (lvl_ok (E := P.env) (m + 1)).call (P.env.start s' [.update s']) (w.on ({ · with untracking := true }))
      have hf := hg.same.silent rfl
      have ht := hg.steps.prefix
      have hk : (∀ (r : Res × St), r = (lvl P.env (m + 1)).call (P.env.start s' [.update s']) (w.on ({ · with untracking := true })) →
          r.2.c.ders = w.c.ders ∧ r.2.c.effs = w.c.effs ∧ r.2.c.live = w.c.live) := by
        rintro _ rfl
        obtain ⟨w1, q, hw⟩ := start_exec (E := P.env) (lvl P.env m) P.toWorld s' (w.on ({ · with untracking := true }))
        rcases hw with ⟨e, hw⟩ | ⟨_, hw⟩
        · have hw : (lvl P.env (m + 1)).call (P.env.start s' [.update s']) (w.on ({ · with untracking := true })) = _ := hw
          rw [hw]; exact ⟨q.ders, q.effs, q.live⟩
        · have hw : (lvl P.env (m + 1)).call (P.env.start s' [.update s']) (w.on ({ · with untracking := true })) = _ := hw
          rw [hw]; exact ⟨q.ders, q.effs, q.live⟩
      obtain ⟨k1, k2, k3⟩ := hk _ rfl
      generalize (lvl P.env (m + 1)).call (P.env.start s' [.update s']) (w.on ({ · with untracking := true })) = r at hf ht k1 k2 k3
      dsimp only
      cases r.1 with
      | error e => exact ⟨k1, k2, hf, fun _ h => List.mem_append_left _ (ht.subset h), fun p hp => .inl (k3 ▸ hp)⟩
      | ok v => exact ⟨k1, k2, hf, fun _ h => List.mem_append_left _ (ht.subset h), fun p hp => (List.mem_append.mp hp).imp (fun h => k3 ▸ h) List.mem_singleton.mp⟩
  · exact ⟨rfl, rfl, rfl, fun _ h => h, fun p hp => (List.mem_append.mp hp).imp id List.mem_singleton.mp⟩

/-- *subscribe* with its event. The event is what `Loose` is about. -/
theorem subscribe_held (m s' : Nat) {w : St} (h : Held n s w) (inner : List Ev) (r : Res) (post : Core) :
    Held n s ((subscribe P.env (lvl P.env m) s' w).2.emit (.subscribed w.c s' inner r post)) := by
  unfold subscribe
  split
  · next x _ hx =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := effectFn_frame (P := P) m x s' (w.on (·.record (.ver s')))
    have hr := record_held h (.ver s')
    have hd : (w.c.record (.ver s')).ders = w.c.ders := by unfold Core.record; split <;> rfl
    refine ⟨fun d hd hc => ?_, ?_⟩
    · have := hr.1 d hd (by rw [← h1]; exact hc)
      exact this.mono (fun d hd => by rw [show ((effectFn P.env (lvl P.env m) x s' (w.on (·.record (.ver s')))).2.emit _).c.roots = _ from roots_congr h2 h3]; exact hd)
        (fun d => by rw [show ((effectFn P.env (lvl P.env m) x s' (w.on (·.record (.ver s')))).2.emit _).c.ders = _ from h1])
    · rcases hr.2 with hl | hl
      · by_cases hc : ∃ d, x = .der d ∧ s' = s ∧ (w.c.ders d).conn = false
        · obtain ⟨d, rfl, rfl, hc⟩ := hc
          exact .inr ⟨_, _, _, _, d, List.mem_append_right _ List.mem_cons_self, hx, hc⟩
        · left
          intro d hp
          show ((effectFn P.env (lvl P.env m) x s' (w.on (·.record (.ver s')))).2.c.ders d).conn = true
          rw [h1]
          rcases h5 _ hp with hp | hp
          · exact hl d hp
          · cases hp
            show ((w.c.record (.ver s)).ders d).conn = true
            rw [hd]
            cases hq : (w.c.ders d).conn with
            | true => rfl
            | false => exact absurd ⟨d, rfl, rfl, hq⟩ hc
      · exact .inr (hl.mono fun ev he => List.mem_append_left _ (h4 _ he))
  · exact h.emit _

/-- What holds for the operations at a depth of the call stack. -/
structure LvlH (n s : Nat) (L : Lvl) : Prop where
  call : ∀ b w, Held n s w → Held n s (L.call b w).2
  refresh : ∀ d w, Held n s w → Held n s (L.refresh d w)
  connect : ∀ d w, Held n s w → Reached w.c d → Held n s (L.connect d w).2 ∧ Graph w.c (L.connect d w).2.c

theorem evaluate_held {L : Lvl} (hL : LvlH P.env.nd s L) (d : Nat) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (evaluate P.env L d w) := by
  unfold evaluate
  have h1 := hL.call (P.env.der d).2 _ (push_held h (.der d) (P.env.der d).1)
  generalize L.call (P.env.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (P.env.der d).1) = r at h1 ⊢
  refine settle_held P.env _ (h1.2.congr (fun p hp => ?_) (fun d' hd' => ?_) (fun _ h => List.mem_append_left _ h))
  · revert hp; simp only [St.on, St.emit, Core.commitDer]; split <;> exact id
  · simp only [St.on, St.emit, Core.commitDer]
    split
    · exact hd'
    · by_cases e : d' = d
      · subst e; simpa [put] using hd'
      · simpa [put, e] using hd'

theorem bring_held {L : Lvl} (hL : LvlH n s L) (x : Sig) (w : St) (h : Held n s w) : Held n s (bring L x w) := by
  unfold bring; split
  · exact hL.refresh _ w h
  · exact h

theorem checkDeps_held {L : Lvl} (hL : LvlH n s L) : ∀ l w, Held n s w → Held n s (checkDeps L l w).2
  | [], _, h => h
  | (x, u) :: l, w, h => by
    unfold checkDeps; split
    · exact checkDeps_held hL l _ (bring_held hL x w h)
    · exact bring_held hL x w h

theorem refresh_held {L : Lvl} (hL : LvlH P.env.nd s L) (d : Nat) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (refresh P.env L d w) := by
  unfold refresh
  split
  · exact h
  · split
    · exact evaluate_held hL d w h
    · have hd := checkDeps_held hL (w.c.ders d).deps w h
      dsimp only
      split
      · exact evaluate_held hL d _ hd
      · exact hd

/-- ResumeOwnedEffects of a connected derived. -/
theorem resume_held (m d : Nat) : ∀ (l : List Nat) (w : St), Held n s w → (w.c.ders d).conn = true →
    Held n s (each (effectFn P.env (lvl P.env m) (.der d)) l w).2 ∧ Graph w.c (each (effectFn P.env (lvl P.env m) (.der d)) l w).2.c
  | [], w, h, _ => ⟨h, .refl _⟩
  | s' :: l, w, h, hc => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := effectFn_frame (P := P) m (.der d) s' w
    have g : Graph w.c (effectFn P.env (lvl P.env m) (.der d) s' w).2.c := ⟨h2, h3, fun d' => by rw [h1]⟩
    have h' : Held n s (effectFn P.env (lvl P.env m) (.der d) s' w).2 := by
      refine ⟨fun d' hd' hc' => g.reached (h.1 d' hd' (by rw [← h1]; exact hc')), h.2.imp (fun hl d' hp => ?_) (Loose.mono h4)⟩
      rw [h1]
      rcases h5 _ hp with hp | hp
      · exact hl d' hp
      · cases hp; exact hc
    unfold each
    split
    · next a w1 heq =>
      rw [heq] at h1 g h'
      obtain ⟨a1, a2⟩ := resume_held m d l w1 h' (by rw [show w1.c.ders = w.c.ders from h1]; exact hc)
      exact ⟨a1, g.trans a2⟩
    · next heq => rw [heq] at g h'; exact ⟨h', g⟩

theorem connect_held {m : Nat} (hL : LvlH n s (lvl P.env m)) (d : Nat) (w : St) (h : Held n s w) (hr : Reached w.c d) :
    Held n s (connect P.env (lvl P.env m) d w).2 ∧ Graph w.c (connect P.env (lvl P.env m) d w).2.c := by
  unfold connect
  split
  · exact ⟨h, .refl _⟩
  · dsimp only
    let w0 : St := w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }
    let ss : List Nat := (w.c.susp.filter (·.1 = d)).map (·.2)
    have g0 : Graph w.c w0.c := ⟨rfl, rfl, fun d' => (setConn_ders w.c d true d').2.2⟩
    have h0 : Held n s w0 := setConn_held h (g0.reached hr) rfl (fun _ h => h) (fun d' => ⟨g0.deps d', setConn_conn w.c d d' true⟩) rfl
    obtain ⟨h1, g1⟩ := resume_held (P := P) m d ss w0 h0 (by
      show ((w.c.setConn d true).ders d).conn = true; rw [setConn_conn]; simp)
    change Held n s (match each (effectFn P.env (lvl P.env m) (.der d)) ss w0 with
      | (.error e, w) => ((.error e, w) : Res × St)
      | (.ok _, w) => each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env m).connect d w) (derDeps (w.c.ders d).deps) w).2 ∧ Graph w.c (match each (effectFn P.env (lvl P.env m) (.der d)) ss w0 with
      | (.error e, w) => ((.error e, w) : Res × St)
      | (.ok _, w) => each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env m).connect d w) (derDeps (w.c.ders d).deps) w).2.c
    generalize each (effectFn P.env (lvl P.env m) (.der d)) ss w0 = r at h1 g1 ⊢
    obtain ⟨r, w1⟩ := r
    have g1 := g0.trans g1
    cases r with
    | error e => exact ⟨h1, g1⟩
    | ok a =>
      have loop : ∀ (l : List Nat) (w1 : St), Held n s w1 → (∀ d ∈ l, Reached w1.c d) →
          Held n s (each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env m).connect d w) l w1).2 ∧
          Graph w1.c (each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env m).connect d w) l w1).2.c := by
        intro l
        induction l with
        | nil => exact fun w1 h _ => ⟨h, .refl _⟩
        | cons d' l ih =>
          intro w1 h hl
          have hs : Held n s (if (w1.c.ders d').conn then ((.ok .undef, w1) : Res × St) else (lvl P.env m).connect d' w1).2 ∧
              Graph w1.c (if (w1.c.ders d').conn then ((.ok .undef, w1) : Res × St) else (lvl P.env m).connect d' w1).2.c := by
            split
            · exact ⟨h, .refl _⟩
            · exact hL.connect d' w1 h (hl d' List.mem_cons_self)
          unfold each
          split
          · next heq =>
            rw [heq] at hs
            obtain ⟨a1, a2⟩ := ih _ hs.1 fun d hd => hs.2.reached (hl d (List.mem_cons_of_mem _ hd))
            exact ⟨a1, hs.2.trans a2⟩
          · next heq => rw [heq] at hs; exact hs
      obtain ⟨a1, a2⟩ := loop (derDeps (w1.c.ders d).deps) w1 h1 (fun d' hd' => .dep (g1.reached hr) hd')
      exact ⟨a1, g1.trans a2⟩

theorem getDerived_held {m : Nat} (hL : LvlH n s (lvl P.env m)) (d : Nat) (w : St) (h : Held n s w) : Held n s (getDerived (lvl P.env m) d w).2 := by
  unfold getDerived
  split
  · exact record_held h _
  · dsimp only
    have hnote : ∀ d' ∈ w.c.roots, d' ∈ (w.c.note d).roots := fun d' hd => by
      unfold Core.note
      split
      · exact hd
      · rw [mem_roots] at hd ⊢
        refine hd.imp id ?_
        rintro ⟨f, hf, h1⟩
        cases hw : w.c.frames with
        | nil => rw [hw] at hf; cases hf
        | cons g gs =>
          rw [hw] at hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨{ f with noted := d :: f.noted }, by simp only [hw, onTop]; exact List.mem_cons_self, h1.imp id (List.mem_cons_of_mem _)⟩
          · exact ⟨f, by simp only [hw, onTop]; exact List.mem_cons_of_mem _ hf, h1⟩
    have nders : (w.c.note d).ders = w.c.ders ∧ (w.c.note d).live = w.c.live := by unfold Core.note; split <;> exact ⟨rfl, rfl⟩
    -- the run of the reader has noted the derived
    have hroot : w.c.readerConnected = true → d ∈ (w.c.note d).roots := fun hc => by
      unfold Core.readerConnected Core.active at hc
      cases hu : w.c.untracking with
      | true => simp [hu] at hc
      | false =>
        cases hw : w.c.frames with
        | nil => simp [hu, hw] at hc
        | cons f fs =>
          rw [mem_roots]
          exact .inr ⟨_, by simp only [Core.note, hu, hw, onTop, Bool.false_eq_true, ite_false]; exact List.mem_cons_self, .inr List.mem_cons_self⟩
    let should := w.c.readerConnected && !(w.c.ders d).conn
    let w1 : St := w.on fun c => if should = true then (c.note d).setConn d true else c.note d
    have h1 : Held n s w1 ∧ (should = true → d ∈ w1.c.roots) := by
      cases hs : should with
      | true =>
        have e : w1.c = (w.c.note d).setConn d true := by simp only [w1, St.on, hs, ite_true]
        have hr : d ∈ w1.c.roots := by rw [e]; exact hroot (by simp only [should, Bool.and_eq_true] at hs; exact hs.1)
        refine ⟨setConn_held h (.root hr) (by rw [e]; exact nders.2) (fun d' hd' => by rw [e]; exact hnote d' hd') (fun d' => ?_) rfl, fun _ => hr⟩
        rw [e, setConn_conn, (setConn_ders _ d true d').2.2, nders.1]
        exact ⟨rfl, rfl⟩
      | false =>
        have e : w1.c = w.c.note d := by simp [w1, St.on, hs]
        exact ⟨h.congr (fun p hp => by rw [e, nders.2] at hp; exact hp) (fun d' hd' => by rw [e]; exact hnote d' hd') (fun d' => by rw [e, nders.1]; exact ⟨rfl, rfl⟩)
          (fun _ h => h), fun h => by cases h⟩
    have h2 := hL.refresh d w1 h1.1
    have hg := (lvl_ok (E := P.env) m).refresh d w1
    have hrel : should = true → Reached ((lvl P.env m).refresh d w1).c d := fun hs => by
      have hu : w.c.readerConnected = true := by simp only [should, Bool.and_eq_true] at hs; exact hs.1
      refine .root (mem_roots.mpr (.inr ?_))
      rw [hg.frames]
      unfold Core.readerConnected Core.active at hu
      cases hut : w.c.untracking with
      | true => simp [hut] at hu
      | false =>
        cases hw : w.c.frames with
        | nil => simp [hut, hw] at hu
        | cons f fs =>
          refine ⟨{ f with noted := d :: f.noted }, ?_, .inr List.mem_cons_self⟩
          simp only [w1, St.on, hs, ite_true, Core.setConn, Core.note, hut, hw, onTop, Bool.false_eq_true, ite_false]
          exact List.mem_cons_self
    have h3 : Held n s (if should && (w.c.ders d).val.isSome then (lvl P.env m).connect d ((lvl P.env m).refresh d w1) else (.ok .undef, (lvl P.env m).refresh d w1)).2 := by
      split
      · next hs => exact (hL.connect d _ h2 (hrel (by simp only [Bool.and_eq_true] at hs; exact hs.1))).1
      · exact h2
    have h4 := record_held h3 (.der d)
    split <;> exact h4

theorem exec_held {m : Nat} (hL : LvlH n s (lvl P.env m)) : ∀ (b : Code) (w : St), Held n s w → Held n s (exec P.env (lvl P.env m) b w).2 := by
  intro b
  induction b with
  | ret v => exact fun w h => h
  | throw e => exact fun w h => h
  | state x k ih => exact fun w h => ih _ _ (record_held h _)
  | write x v k ih => exact fun w h => ih _ _ (write_held x v h)
  | derived d k ih => exact fun w h => ih _ _ (getDerived_held hL d w h)
  | ext x k ih => exact fun w h => ih _ w h
  | assign x v k ih => exact fun w h => ih _ (h.same rfl rfl rfl rfl fun _ h => h)
  | subscribe s' k ih => exact fun w h => ih _ _ (subscribe_held m s' h _ _ _)
  | call f k ih => exact fun w h => ih _ _ (callVal_held f h)
  | untrack b k ihb ih => exact fun w h => ih _ _ ((ihb _ (h.same (w' := w.on ({ · with untracking := true })) rfl rfl rfl rfl fun _ h => h)).same rfl rfl rfl rfl fun _ h => h)
  | host op k ih => exact fun w h => ih _ _ (h.same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h)

theorem lvl_held : ∀ m, LvlH P.env.nd s (lvl P.env m)
  | 0 => ⟨fun _ _ h => h.emit _, fun _ _ h => h.emit _, fun _ _ h _ => ⟨h.emit _, .refl _⟩⟩
  | m + 1 => ⟨exec_held (lvl_held m), refresh_held (lvl_held m), connect_held (lvl_held m)⟩

/-! ### Programs -/

theorem runEff_held (e : Nat) (b : Code) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (runEff P.env e b w) := by
  unfold runEff
  have h1 := (lvl_held (P := P) (s := s) P.env.depth).call b _ (push_held h (.eff e) true)
  refine settle_held P.env _ (h1.2.congr (fun p hp => ?_) (fun d hd => ?_) (fun _ h => List.mem_append_left _ h))
  · revert hp; simp only [St.on, St.emit, Core.commitEff]; split <;> exact id
  · simp only [St.on, St.emit, Core.commitEff]; split <;> exact hd

theorem visit_held (e : Nat) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (visit P.env w e) := by
  unfold visit
  split
  · exact h
  · next x _ =>
    split
    · split
      · have hd := checkDeps_held (lvl_held (P := P) (s := s) P.env.depth) x.deps w h
        dsimp only
        split
        · exact runEff_held e _ _ hd
        · exact hd
      · exact runEff_held e _ _ h
    · exact h

theorem pass_held (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (pass P.env w) := by
  unfold pass
  generalize List.range w.c.effs.length = l
  induction l generalizing w with
  | nil => exact h
  | cons e l ih => exact ih _ (visit_held e w h)

theorem runTask_held (w : St) (h : Held n s w) : Held n s (runTask w) := by
  unfold runTask
  split
  · exact h
  · next s' ts _ =>
    have h0 : Held n s (w.on fun c => { c with tasks := ts, count := put c.count s' (c.count s' - 1) }) := h.same rfl rfl rfl rfl fun _ h => h
    dsimp only
    split
    · split
      · exact (callVal_held _ h0).same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h
      · exact h0.same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h
    · exact h0

theorem runTasks_held : ∀ m (w : St), Held n s w → Held n s (runTasks m w)
  | 0, _, h => h
  | m + 1, w, h => runTasks_held m _ (runTask_held w h)

theorem flush_held : ∀ m (w : St), Held P.env.nd s w → Held P.env.nd s (flush P.env m w).2
  | 0, _, h => h
  | m + 1, w, h => by
    unfold flush
    have h2 := pass_held _ (runTasks_held w.c.tasks.length w h)
    dsimp only
    split
    · exact h2
    · exact flush_held m _ h2

theorem step_held (o : Stmt) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (step P.env w o) := by
  cases o with
  | act b => exact ((lvl_held (P := P) (s := s) P.env.depth).call b w h).emit _
  | effect b =>
    refine h.congr (fun _ h => h) (fun d hd => ?_) (fun _ => ⟨rfl, rfl⟩) (fun _ h => h)
    rw [mem_roots] at hd ⊢
    exact hd.imp (fun ⟨y, hy, h⟩ => ⟨y, List.mem_append_left _ hy, h⟩) id
  | destroy e =>
    refine Held.emit ?_ _
    exact settle_held P.env (w.on fun c => { c.dropOwned (.eff e) with effs := c.effs.modify e fun x => { x with alive := false } })
      (h.2.congr (fun p hp => (List.mem_filter.mp hp).1) (fun _ h => h) (fun _ h => h))
  | flush =>
    unfold step
    dsimp only
    split
    · exact flush_held _ w h
    · exact h

theorem run_held (P : Prog) (s : Nat) (p : List Stmt) : Held P.env.nd s (run P.env p) := by
  unfold run
  have : Held P.env.nd s init := ⟨fun d _ h => (by cases h), .inl fun d h => (by cases h)⟩
  revert this
  generalize init = w
  induction p generalizing w with
  | nil => exact id
  | cons o p ih => exact fun h => ih _ (step_held o w h)

end From
end Pkg20StdlibReactivity08
end SvelteStdlib
