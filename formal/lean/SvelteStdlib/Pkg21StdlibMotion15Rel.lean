/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-15: every program of Pkg21StdlibMotion15.lean is a sequence of the small steps of
  Pkg20StdlibReactivity06Steps.lean and keeps the invariant of Pkg20StdlibReactivity07Inv.lean (`runN_run`), also while effects create and
  destroy effects; and at the end of a flush no effect is dirty (`flushSyncN_settled`).
-/
import SvelteStdlib.Pkg21StdlibMotion15

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg21StdlibMotion15

open Pkg20StdlibReactivity06 hiding run step
open Pkg20StdlibReactivity07 hiding exec_rel

variable {P : Prog}

/-- The invariant of a state. -/
abbrev Ok (P : Prog) (w : NSt) : Prop := WI P.variant (ovf w.st) none w.st.c

/-- What code of an effect does, from a state of the invariant. -/
def RN (P : Prog) (a b : NSt) : Prop := Ok P a → Rel P a.st b.st ∧ Same a.st.c b.st.c

theorem RN.refl (a : NSt) : RN P a a := fun h => ⟨R.refl a.st h, .refl _⟩
theorem RN.trans {a b d : NSt} (h1 : RN P a b) (h2 : RN P b d) : RN P a d := fun h =>
  have g1 := h1 h
  have g2 := h2 g1.1.wi
  ⟨g1.1.trans g2.1, g1.2.trans g2.2⟩

theorem create_rn (w : NSt) (sync : Bool) (b : NCode) (parent : Option Nat) : RN P w (w.create sync b parent) := fun h => by
  have hs : Steps P.env w.st (w.create sync b parent).st := .create _ .refl
  refine ⟨⟨hs, h.create (.ret .undef) (inv_steps hs h.inv), fun e b' hb => ?_, dull_seg (t := []) (by simp [NSt.create, St.on]) (by simp) (.refl _)⟩, .of_eq rfl rfl⟩
  have : shape (w.create sync b parent).st.c = shape w.st.c ++ [(.ret .undef, true)] := by simp [NSt.create, St.on, shape]
  rw [this, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]; exact hb

/-- A run of an effect. -/
theorem runWith_rn (e : Nat) (run : NSt → Res × NSt) (hrun : ∀ w, RN P w (run w).2) (w : NSt) (hr : w.st.c.running (.eff e) = false)
    (ha : Alive w.st.c (.eff e)) : RN P w (runWith P.env e run w) := fun h => by
  have he : ∀ i, Rx.eff e = .eff i → i < w.st.c.effs.length := by
    rintro i rfl'
    cases rfl'
    obtain ⟨_, hb⟩ := ha
    simpa [shape] using (List.getElem?_eq_some_iff.mp hb).1
  have hs := push_steps (E := P.env) (.eff e) true hr he
  have h1 : Rel P w.st ((w.st.on (·.dropOwned (.eff e))).push (.eff e) true) :=
    .dull hs ((h.push (.eff e) true ha (inv_steps hs h.inv)).mono (ovf_mono hs)) rfl (t := [.began (.eff e)]) rfl
      (by simp [Ev.dull, Ev.mark, Ev.ctor, EvW]) (.refl _)
  unfold runWith
  obtain ⟨h2, h3⟩ := hrun { w with st := (w.st.on (·.dropOwned (.eff e))).push (.eff e) true } h1.wi
  generalize run { w with st := (w.st.on (·.dropOwned (.eff e))).push (.eff e) true } = r at h2 h3 ⊢
  obtain ⟨f, hf, h4, _⟩ := h3.cons _ _ rfl
  have h5 := (h1.trans h2).trans (commitEff_rel (P := P) e r.1 w.st.c.untracking r.2.st f _ hf h4 h2.wi)
  refine ⟨h5.trans (settle_rel _ h5.wi), ?_⟩
  have hc : (r.2.st.c.commitEff e w.st.c.untracking).frames = w.st.c.frames ∧ (r.2.st.c.commitEff e w.st.c.untracking).untracking = w.st.c.untracking := by
    unfold Core.commitEff; rw [hf]; exact ⟨rfl, rfl⟩
  exact .of_eq ((settle_frames P.env _).2.trans hc.2) ((settle_frames P.env _).1.trans hc.1)

/-- The number of a new effect is that of no run in progress. -/
theorem new_running {c : Core} (h : Inv c) : c.running (.eff c.effs.length) = false := by
  rw [running_false]
  intro b hb he
  exact Nat.lt_irrefl _ (h.valid b hb _ he)

theorem execN_rn (n : Nat) : ∀ (b : NCode) (e : Nat) (w : NSt), RN P w (execN P.env (lvl P.env n) b e w).2 := by
  intro b
  induction b with
  | ret r => exact fun _ w => .refl w
  | seq c k ih =>
    intro e w
    refine RN.trans (b := { w with st := (exec P.env (lvl P.env n) (c.code P.variant) w.st).2 }) (fun h => ?_) (ih _ _ _)
    exact ⟨Pkg20StdlibReactivity07.exec_rel n (lvl_rel n) c w.st h, (exec_good (lvl_ok n) (c.code P.variant) w.st).same⟩
  | untrack b k ihb ih =>
    intro e w
    refine RN.trans (fun h => ?_) (ih _ _ _)
    have g1 := R.calm (P := P) (a := w.st) ({ · with untracking := true }) (Quiet.untracking _ _) (Calm.untracking _ _) h
    obtain ⟨g2, s2⟩ := ihb e { w with st := w.st.on ({ · with untracking := true }) } g1.wi
    have g3 := R.calm (P := P) (a := (execN P.env (lvl P.env n) b e { w with st := w.st.on ({ · with untracking := true }) }).2.st)
      ({ · with untracking := w.st.c.untracking }) (Quiet.untracking _ _) (Calm.untracking _ _) g2.wi
    exact ⟨(g1.trans g2).trans g3, .of_eq rfl (s2.silent rfl)⟩
  | effect sync b k ihb ih =>
    intro e w
    refine RN.trans (b := if sync then runWith P.env w.st.c.effs.length (execN P.env (lvl P.env n) b w.st.c.effs.length) (w.create sync b (some e))
      else w.create sync b (some e)) ?_ (ih _ _)
    split
    · intro h
      have h1 := create_rn (P := P) w sync b (some e) h
      have hr : (w.create sync b (some e)).st.c.running (.eff w.st.c.effs.length) = false := new_running h.inv
      have h2 := runWith_rn (P := P) w.st.c.effs.length _ (ihb w.st.c.effs.length) (w.create sync b (some e)) hr
        ⟨.ret .undef, by simp [NSt.create, St.on, shape]⟩ h1.1.wi
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · exact create_rn w sync b (some e)

theorem callN_rn (b : NCode) (e : Nat) (w : NSt) : RN P w (callN P.env b e w).2 := by
  unfold callN
  split
  · exact fun h => ⟨overflow_rel w.st h, .refl _⟩
  · exact execN_rn _ b e w

/-! ### Between runs -/

/-- What holds between two states in which no function runs. -/
def Q (P : Prog) (a b : NSt) : Prop := a.st.c.frames = [] → Ok P a → Run P a.st b.st ∧ b.st.c.frames = []

theorem Q.refl (a : NSt) : Q P a a := fun hf h => ⟨(R.refl a.st h).run, hf⟩
theorem Q.trans {a b d : NSt} (h1 : Q P a b) (h2 : Q P b d) : Q P a d := fun hf h =>
  have g1 := h1 hf h
  have g2 := h2 g1.2 g1.1.wi
  ⟨g1.1.trans g2.1, g2.2⟩

theorem RN.q {a b : NSt} (h : RN P a b) : Q P a b := fun hf hw => ⟨(h hw).1.run, (h hw).2.nil hf⟩

theorem foldl_q {α : Type} (g : NSt → α → NSt) (h : ∀ w a, Q P w (g w a)) : ∀ (l : List α) (w : NSt), Q P w (l.foldl g w)
  | [], w => .refl w
  | a :: l, w => (h w a).trans (foldl_q g h l _)

theorem destroy_effs (E : Env) (s : St) (i : Nat) :
    (Pkg20StdlibReactivity06.step E s (.destroy i)).c.effs = s.c.effs.modify i fun x => { x with alive := false } :=
  (Quiet.settle E _).effs

theorem destroyAll_nil (w : NSt) : w.destroyAll P.env [] = w := rfl
theorem destroyAll_cons (w : NSt) (i : Nat) (l : List Nat) :
    w.destroyAll P.env (i :: l) = NSt.destroyAll P.env { w with st := Pkg20StdlibReactivity06.step P.env w.st (.destroy i) } l := rfl

theorem destroyAll_q : ∀ (l : List Nat) (w : NSt), Q P w (w.destroyAll P.env l)
  | [], w => .refl w
  | i :: l, w => by
    rw [destroyAll_cons]
    refine Q.trans (b := { w with st := Pkg20StdlibReactivity06.step P.env w.st (.destroy i) }) (fun hf h => ?_) (destroyAll_q l _)
    exact ⟨destroy_run i w.st hf h, (step_good (E := P.env) w.st (.destroy i) hf).2⟩

/-- The destruction of other effects leaves an effect as it is. -/
theorem destroyAll_other {e : Nat} : ∀ (l : List Nat) (w : NSt), e ∉ l → (w.destroyAll P.env l).st.c.effs[e]? = w.st.c.effs[e]?
  | [], _, _ => rfl
  | i :: l, w, h => by
    simp only [List.mem_cons, not_or] at h
    rw [destroyAll_cons, destroyAll_other l _ h.2]
    show (Pkg20StdlibReactivity06.step P.env w.st (.destroy i)).c.effs[e]? = _
    rw [destroy_effs, List.getElem?_modify]
    cases w.st.c.effs[e]? <;> simp [Ne.symm h.1]

theorem below_gt (w : NSt) (e : Nat) : ∀ i ∈ w.below e, e < i := by
  have fold : ∀ (f : List Nat → Nat → Bool) (l acc : List Nat), (∀ i ∈ l, e < i) → (∀ i ∈ acc, e < i) →
      ∀ i ∈ l.foldl (fun a i => if f a i then a ++ [i] else a) acc, e < i := by
    intro f l
    induction l with
    | nil => exact fun acc _ h => h
    | cons j l ih =>
      intro acc h1 h2
      refine ih _ (fun i hi => h1 i (List.mem_cons_of_mem _ hi)) ?_
      dsimp only
      split
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact h2 i hi
        · exact h1 i (by simp at hi; simp [hi])
      · exact h2
  refine fold (fun l i => (w.nodes i).parent.any (fun p => p = e || l.contains p) && (w.st.c.effs[i]?).any (·.alive)) _ [] ?_ (by simp)
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
  simp; omega

theorem runEffN_q (e : Nat) (w : NSt) {x : EffR} (hx : w.st.c.effs[e]? = some x) (ha : x.alive = true) : Q P w (runEffN P.env e w) := by
  have hn : e ∉ (w.below e).reverse := fun h => Nat.lt_irrefl _ (below_gt w e e (List.mem_reverse.mp h))
  refine (destroyAll_q (w.below e).reverse w).trans fun hf => ?_
  refine (runWith_rn e _ (callN_rn _ e) _ (running_nil hf _) ⟨x.body, ?_⟩).q hf
  simp [shape, destroyAll_other _ w hn, hx, ha]

theorem Rel.q {w : NSt} {s : St} (h : Ok P w → Rel P w.st s) (hf : s.c.frames = w.st.c.frames) : Q P w { w with st := s } :=
  fun h1 h2 => ⟨(h h2).run, hf.trans h1⟩

theorem check_q (l : List (Sig × Nat)) (w : NSt) : Q P w { w with st := (checkDeps (lvl P.env P.env.depth) l w.st).2 } :=
  Rel.q (checkDeps_rel (lvl_rel (P := P) P.env.depth) l w.st) (checkDeps_good (lvl_ok (E := P.env) P.env.depth) l w.st).frames

theorem visitN_q (w : NSt) (e : Nat) : Q P w (visitN P.env w e) := by
  unfold visitN
  split
  · exact .refl w
  · next x hx =>
    split
    · next ha =>
      split
      · dsimp only
        split
        · intro hf h
          have hc := checkDeps_rel (lvl_rel (P := P) P.env.depth) x.deps w.st h
          have h1 := hc.alive e x.body (by simp [shape, hx, ha])
          simp only [shape, List.getElem?_map] at h1
          obtain ⟨y, hy, e1⟩ := Option.map_eq_some_iff.mp h1
          exact ((check_q x.deps w).trans (runEffN_q e _ hy (congrArg Prod.snd e1))) hf h
        · exact check_q x.deps w
      · exact runEffN_q e w hx ha
    · exact .refl w

theorem visitT_q : ∀ (n : Nat) (w : NSt) (e : Nat), Q P w (visitT P.env n w e)
  | 0, w, e => visitN_q w e
  | n + 1, w, e => (visitN_q w e).trans (foldl_q _ (visitT_q n) _ _)

theorem passN_q (w : NSt) : Q P w (passN P.env w) := (foldl_q _ (visitT_q _) _ w).trans (foldl_q _ visitN_q _ _)

theorem tasks_q (n : Nat) (w : NSt) : Q P w { w with st := runTasks n w.st } := fun hf h =>
  ⟨(runTasks_rel (P := P) n w.st hf h).run, (runTasks_good (E := P.env) n w.st).frames.trans hf⟩

theorem flushN_q : ∀ (n : Nat) (w : NSt), Q P w (flushN P.env n w).2
  | 0, w => .refl w
  | n + 1, w => by
    unfold flushN
    dsimp only
    split
    · split
      · exact passN_q w
      · exact ((passN_q w).trans (tasks_q _ _)).trans (flushN_q n _)
    · exact (passN_q w).trans (flushN_q n _)

theorem flushSyncN_q (w : NSt) : Q P w (flushSyncN P.env w).2 := (tasks_q _ w).trans (flushN_q _ _)

theorem stepN_q (w : NSt) (o : NStmt) : Q P w (stepN P w o) := by
  cases o with
  | act b => exact fun hf h => ⟨step_run (.act b) w.st hf h, (step_good (E := P.env) w.st (.act (b.code P.variant)) hf).2⟩
  | effect sync b =>
    unfold stepN
    dsimp only
    split
    · split
      · intro hf h
        have h1 := create_rn (P := P) w sync b none h
        have h2 := runWith_rn (P := P) w.st.c.effs.length _ (callN_rn b w.st.c.effs.length) (w.create sync b none) (running_nil hf _)
          ⟨.ret .undef, by simp [NSt.create, St.on, shape]⟩ h1.1.wi
        exact ⟨(h1.1.trans h2.1).run, (h1.2.trans h2.2).nil hf⟩
      · exact (create_rn w sync b none).q
    · exact (create_rn w sync b none).q
  | destroy e => exact destroyAll_q _ w
  | flush =>
    unfold stepN
    dsimp only
    split
    · exact flushSyncN_q w
    · exact .refl w

theorem start_run (P : Prog) : Run P init (start P).st ∧ (start P).st.c.frames = [] :=
  ⟨runP_run P _, (run_steps P.env _).2⟩

/-- Every program that the command runs is an execution in the sense of the packages 20-stdlib-reactivity-06 and 20-stdlib-reactivity-07. -/
theorem runN_run (P : Prog) (p : List NStmt) : Run P init (runN P p).st ∧ (runN P p).st.c.frames = [] := by
  obtain ⟨h1, h2⟩ := start_run P
  obtain ⟨h3, h4⟩ := foldl_q (P := P) (stepN P) stepN_q p (start P) h2 h1.wi
  exact ⟨h1.trans h3, h4⟩

/-! ### The end of a flush -/

theorem Q.len {a b : NSt} (h : Q P a b) (hf : a.st.c.frames = []) (hw : Ok P a) : a.st.tr.length ≤ b.st.tr.length := len_le (h hf hw).1.steps

theorem runEffN_grows (e : Nat) (w : NSt) {x : EffR} (hx : w.st.c.effs[e]? = some x) (ha : x.alive = true) (hf : w.st.c.frames = []) (h : Ok P w) :
    w.st.tr.length < (runEffN P.env e w).st.tr.length := by
  have hn : e ∉ (w.below e).reverse := fun h => Nat.lt_irrefl _ (below_gt w e e (List.mem_reverse.mp h))
  have h1 := destroyAll_q (P := P) (w.below e).reverse w hf h
  have h2 := len_le h1.1.steps
  refine Nat.lt_of_le_of_lt h2 ?_
  have ha' : Alive (w.destroyAll P.env (w.below e).reverse).st.c (.eff e) := ⟨x.body, by simp [shape, destroyAll_other _ w hn, hx, ha]⟩
  unfold runEffN
  generalize w.destroyAll P.env (w.below e).reverse = w1 at h1 h2 ha' ⊢
  have he : ∀ i, Rx.eff e = .eff i → i < w1.st.c.effs.length := by
    intro i hi
    cases hi
    obtain ⟨_, hb⟩ := ha'
    simpa [shape] using (List.getElem?_eq_some_iff.mp hb).1
  have hs := push_steps (E := P.env) (.eff e) true (running_nil h1.2 _) he
  have h3 : Ok P { w1 with st := (w1.st.on (·.dropOwned (.eff e))).push (.eff e) true } :=
    (h1.1.wi.push (.eff e) true ha' (inv_steps hs h1.1.wi.inv)).mono (ovf_mono hs)
  have h4 := len_le (callN_rn (P := P) (w.nodes e).body e _ h3).1.steps
  unfold runWith
  simp only [St.on, St.emit, St.push, List.length_append, List.length_cons, List.length_nil] at h4 ⊢
  omega

/-- An effect is up to date. -/
def Clean (c : Core) (e : Nat) : Prop := ∀ x, c.effs[e]? = some x → x.alive = true → x.ran = true ∧ ∀ p ∈ x.deps, c.verOf p.1 = p.2 ∧ Fresh c p.1

theorem visitN_still (e : Nat) (w : NSt) (hf : w.st.c.frames = []) (h : Ok P w) (hl : (visitN P.env w e).st.tr.length = w.st.tr.length) :
    visitN P.env w e = w ∧ Clean w.st.c e := by
  unfold visitN at hl ⊢
  split at hl
  · next h => exact ⟨rfl, fun x hx => by rw [h] at hx; cases hx⟩
  · next x hx =>
    split at hl
    · next ha =>
      split at hl
      · next hr =>
        have h1 := checkDeps_good (E := P.env) (lvl_ok P.env.depth) x.deps w.st
        have h1l := len_le h1.steps
        have hc := checkDeps_rel (lvl_rel (P := P) P.env.depth) x.deps w.st h
        dsimp only at hl ⊢
        split at hl
        · have h2 := hc.alive e x.body (by simp [shape, hx, ha])
          simp only [shape, List.getElem?_map] at h2
          obtain ⟨y, hy, e1⟩ := Option.map_eq_some_iff.mp h2
          have := runEffN_grows (P := P) e { w with st := (checkDeps (lvl P.env P.env.depth) x.deps w.st).2 } hy (congrArg Prod.snd e1)
            (h1.frames.trans hf) hc.wi
          dsimp only at this
          omega
        · next hb =>
          obtain ⟨e', h2⟩ := checkDeps_still (lvl_ok P.env.depth) (lvl_still P.env.depth) _ w.st hf hl
          simp only [hx, ha, hr, ite_true]
          refine ⟨by simp [hb, e'], fun y hy _ => ?_⟩
          rw [hx] at hy; cases hy
          exact ⟨hr, h2 (by simpa using hb)⟩
      · have := runEffN_grows (P := P) e w hx ha hf h; omega
    · next ha =>
      simp only [hx, ha, ite_false]
      exact ⟨rfl, fun y hy hy' => by rw [hx] at hy; cases hy; exact absurd hy' ha⟩

/-- A visit of an effect in which nothing happens shows that the effect is up to date. -/
def Still' (P : Prog) (g : NSt → Nat → NSt) : Prop :=
  ∀ e w, w.st.c.frames = [] → Ok P w → (g w e).st.tr.length = w.st.tr.length → g w e = w ∧ Clean w.st.c e

theorem foldlN_still (g : NSt → Nat → NSt) (hq : ∀ w e, Q P w (g w e)) (hg : Still' P g) : ∀ (l : List Nat) (w : NSt), w.st.c.frames = [] → Ok P w →
    (l.foldl g w).st.tr.length = w.st.tr.length → l.foldl g w = w ∧ ∀ e ∈ l, Clean w.st.c e
  | [], w, _, _, _ => ⟨rfl, fun e he => by cases he⟩
  | e :: l, w, hf, h, hl => by
    simp only [List.foldl_cons] at hl ⊢
    have h1 := hq w e hf h
    have l1 := len_le h1.1.steps
    have l2 := (foldl_q (P := P) g hq l (g w e)).len h1.2 h1.1.wi
    obtain ⟨e1, h3⟩ := hg e w hf h (by omega)
    rw [e1] at hl ⊢
    obtain ⟨e2, h4⟩ := foldlN_still g hq hg l w hf h hl
    refine ⟨e2, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h3
    · exact h4 e' he'

theorem visitT_still : ∀ n, Still' P (visitT P.env n)
  | 0 => visitN_still
  | n + 1 => fun e w hf h hl => by
    unfold visitT at hl ⊢
    dsimp only at hl ⊢
    have h1 := visitN_q (P := P) w e hf h
    have l1 := len_le h1.1.steps
    have l2 := (foldl_q (P := P) _ (visitT_q n) ((visitN P.env w e).tree.filter fun i => w.st.c.effs.length ≤ i && ((visitN P.env w e).nodes i).sync) _).len h1.2 h1.1.wi
    obtain ⟨e1, h3⟩ := visitN_still e w hf h (by omega)
    rw [e1] at hl ⊢
    exact ⟨(foldlN_still _ (visitT_q n) (visitT_still n) _ w hf h hl).1, h3⟩

theorem place_mem (u : Nat → Bool) (p i : Nat) : ∀ (l : List Nat) (j : Nat), (j = i ∨ j ∈ l) → j ∈ place u p i l
  | [], j, h => by simpa [place] using h
  | k :: l, j, h => by
    unfold place
    split
    · have e : j ∈ l → j ∈ l.takeWhile u ∨ j ∈ l.dropWhile u := fun h => List.mem_append.mp (by rw [List.takeWhile_append_dropWhile]; exact h)
      simp only [List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr ((e h).imp id .inr)
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact .inr (place_mem u p i l j (.inl h))
      · exact .inl h
      · exact .inr (place_mem u p i l j (.inr h))

/-- Every effect that has not been destroyed is in the tree. -/
theorem tree_mem (w : NSt) {e : Nat} {x : EffR} (hx : w.st.c.effs[e]? = some x) (ha : x.alive = true) : e ∈ w.tree := by
  have fold : ∀ (l acc : List Nat), (e ∈ l ∨ e ∈ acc) → e ∈ l.foldl (fun l i => match (w.nodes i).parent with
      | none => l ++ [i]
      | some p => place (w.under p w.st.c.effs.length) p i l) acc := by
    intro l
    induction l with
    | nil => exact fun acc h => h.resolve_left (by simp)
    | cons i l ih =>
      intro acc h
      refine ih _ ?_
      simp only [List.mem_cons] at h
      rcases h with (h | h) | h
      · right; dsimp only; split
        · simp [h]
        · exact place_mem _ _ _ _ _ (.inl h)
      · exact .inl h
      · right; dsimp only; split
        · simp [h]
        · exact place_mem _ _ _ _ _ (.inr h)
  exact fold _ _ (.inl (List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hx).1, by simp [hx, ha]⟩))

theorem stale_fresh (c : Core) : ∀ (n : Nat) (x : Sig), stale c n x = false → Fresh c x
  | _, .ver s, _ => .ver s
  | _, .st x, _ => .st x
  | 0, .der d, h => by simp [stale] at h
  | n + 1, .der d, h => by
    simp only [stale, Bool.or_eq_false_iff, List.any_eq_false, Bool.or_eq_true, not_or, decide_eq_true_eq, Classical.not_not, Bool.not_eq_true] at h
    exact .der d (by cases hv : (c.ders d).val <;> simp_all) (fun p hp => (h.2 p hp).1) (fun p hp => stale_fresh c n p.1 (h.2 p hp).2)

theorem unmarked_clean {E : Env} {c : Core} {e : Nat} (h : marked E c e = false) : Clean c e := by
  intro x hx _
  simp only [marked, hx, Option.any_some, Bool.or_eq_false_iff, Bool.not_eq_false', List.any_eq_false, Bool.or_eq_true, not_or, decide_eq_true_eq,
    Classical.not_not, Bool.not_eq_true] at h
  exact ⟨h.1, fun p hp => ⟨(h.2 p hp).1, stale_fresh c _ _ (h.2 p hp).2⟩⟩

/-- A batch in which nothing happens finds every effect up to date, whatever kind it is of. -/
theorem passN_still (w : NSt) (hf : w.st.c.frames = []) (h : Ok P w) (hl : (passN P.env w).st.tr.length = w.st.tr.length) :
    passN P.env w = w ∧ Settled w.st.c := by
  unfold passN at hl ⊢
  dsimp only at hl ⊢
  generalize hs : (w.tree.filter fun i => (w.nodes i).sync && (w.roots P.env).contains (w.root w.st.c.effs.length i)) = l1 at hl ⊢
  have h1 := foldl_q (P := P) _ (visitT_q P.env.limit) l1 w hf h
  have l1' := len_le h1.1.steps
  generalize hw1 : l1.foldl (visitT P.env P.env.limit) w = w1 at hl h1 l1' ⊢
  have l2 := (foldl_q (P := P) (visitN P.env) visitN_q (w1.tree.filter fun i =>
    !(w1.nodes i).sync && (w.roots P.env).contains (w1.root w1.st.c.effs.length i) && marked P.env w1.st.c i) _).len h1.2 h1.1.wi
  obtain ⟨e1, c1⟩ := foldlN_still _ (visitT_q _) (visitT_still P.env.limit) l1 w hf h (by rw [hw1]; omega)
  obtain rfl : w1 = w := hw1.symm.trans e1
  obtain ⟨e2, c2⟩ := foldlN_still _ visitN_q visitN_still _ w1 hf h hl
  refine ⟨e2, fun x hx ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have ht := tree_mem w1 (List.getElem?_eq_getElem hi) ha
  have : Clean w1.st.c i := by
    cases hm : marked P.env w1.st.c i with
    | false => exact unmarked_clean hm
    | true =>
      have hr : w1.root w1.st.c.effs.length i ∈ w1.roots P.env := List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨ht, hm⟩, rfl⟩
      cases hk : (w1.nodes i).sync with
      | true => exact c1 i (by rw [← hs]; exact List.mem_filter.mpr ⟨ht, by simp [hk, hr]⟩)
      | false => exact c2 i (List.mem_filter.mpr ⟨ht, by simp [hk, hm, hr]⟩)
  exact this _ (List.getElem?_eq_getElem hi) ha

/-- When a flush ends, no effect is dirty and no task is queued. -/
theorem flushN_settled : ∀ (n : Nat) (w w' : NSt), w.st.c.frames = [] → Ok P w → flushN P.env n w = (true, w') → Settled w'.st.c ∧ w'.st.c.tasks = []
  | 0, w, w', _, _, h => by simp [flushN] at h
  | n + 1, w, w', hf, hw, h => by
    unfold flushN at h
    dsimp only at h
    split at h
    · next hl =>
      obtain ⟨e, h2⟩ := passN_still w hf hw hl
      rw [e] at h
      split at h
      · next ht => cases h; exact ⟨h2, ht⟩
      · obtain ⟨h3, h4⟩ := tasks_q (P := P) w.st.c.tasks.length w hf hw
        exact flushN_settled n { w with st := runTasks w.st.c.tasks.length w.st } w' h4 h3.wi h
    · obtain ⟨h3, h4⟩ := passN_q (P := P) w hf hw
      exact flushN_settled n _ w' h4 h3.wi h

theorem flushSyncN_settled {w w' : NSt} (hf : w.st.c.frames = []) (hw : Ok P w) (h : flushSyncN P.env w = (true, w')) :
    Settled w'.st.c ∧ w'.st.c.tasks = [] := by
  obtain ⟨h3, h4⟩ := tasks_q (P := P) w.st.c.tasks.length w hf hw
  exact flushN_settled _ _ w' h4 h3.wi h

end Pkg21StdlibMotion15
end SvelteStdlib
