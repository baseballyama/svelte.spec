/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: the operations of a flush keep the invariant `D` of
  `Pkg13Transitions07Runs.lean` (sec-runtransition, sec-transitionin, sec-transitionout, sec-applyanimation,
  sec-stoptransitions).

  `Bad u m` says that a run already replaces the [[IntroRun]] of manager `m`: TransitionOut of `m` would give that
  intro a second outro. TransitionOut makes a manager bad and TransitionIn makes it good again.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Runs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions07

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions06

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-- The [[IntroRun]] of the manager has been replaced (see the head of the file). -/
def Bad (u : UState F) (m : Nat) : Prop := ∃ (y : UMgr) (i r : Nat) (x : URun F),
  u.mgrs[m]? = some y ∧ y.introRun = some i ∧ u.runs[r]? = some x ∧ x.cp = some i

theorem Bad.back {u u' : UState F} (s : Sp u u') {m : Nat} (h : Bad u' m) : Bad u m := by
  obtain ⟨y', i, r, x', h1, h2, h3, h4⟩ := h
  obtain ⟨x, hx, hid, -⟩ := s.back h3
  rcases s.mb m y' h1 with ⟨y, hy, -, -, a, -⟩ | ⟨-, a, -⟩
  · rcases a with a | a
    · exact ⟨y, i, r, x, hy, a ▸ h2, hx, hid.2.2.2.2.1 ▸ h4⟩
    · rw [a] at h2; cases h2
  · rw [a] at h2; cases h2

/-- Outro `o` was aborted and reset (sec-abortrun, sec-resetrun). -/
def Reset (C : Ctx F) (S : St F) (o : Nat) : Prop := ∃ w, S.u.runs[o]? = some w ∧ w.aborted = true ∧
  ((C.cfg w.cfg).tick = true → ∃ e ∈ S.log, e.run = o ∧ e.act = .tick .reset 1 0)

/-- What TransitionIn of manager `m` ends (sec-transitionin). `R` are the managers whose units were being removed before
    the flush, with their directives, and `b` is the number of runs then. Either a run already replaces its [[IntroRun]]; or it has no direction in
    and its [[OutroRun]] was not aborted and reset; or it has the direction in and no intro replaces its [[OutroRun]]; or it
    has only the direction in, is in `R` and the flush has not requested an intro; or it is in `R` and the flush has requested
    an outro. -/
def Bd (C : Ctx F) (R : Nat → UDir → Prop) (b : Nat) (S : St F) (m : Nat) : Prop := ∃ y : UMgr, S.u.mgrs[m]? = some y ∧
  (Bad S.u m ∨
   (y.dir.isIn = false ∧ ∃ o, y.outroRun = some o ∧ ¬ Reset C S o) ∨
   (y.dir.isIn = true ∧ ∃ o, y.outroRun = some o ∧ ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → x.cp ≠ some o) ∨
   (y.dir.isIn = true ∧ y.dir.isOut = false ∧ R m y.dir ∧ ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → b ≤ r → x.mgr = some m → x.intro = false) ∨
   (R m y.dir ∧ ∃ o, y.outroRun = some o ∧ b ≤ o))

/-- A manager with the directive `d` exists. -/
def Has (u : UState F) (m : Nat) (d : UDir) : Prop := ∃ y : UMgr, u.mgrs[m]? = some y ∧ y.dir = d

theorem Has.sp {u u' : UState F} (s : Sp u u') {m : Nat} {d : UDir} (h : Has u m d) : Has u' m d := by
  obtain ⟨y, a, b⟩ := h
  obtain ⟨y', a', b'⟩ := s.mf m y a
  exact ⟨y', a', b'.trans b⟩

/-- A run replaces the [[IntroRun]] of a manager with the direction out. -/
def Cv (u : UState F) (m : Nat) : Prop := ∀ (y : UMgr) (i : Nat), u.mgrs[m]? = some y → y.dir.isOut = true → y.introRun = some i →
  ∃ (r : Nat) (x : URun F), u.runs[r]? = some x ∧ x.cp = some i

/-! ## Small steps -/

theorem D.toZ {u : UState F} {X : Option Nat} (h : D C u X none) (Z : Option Nat) : D C u X Z :=
  ⟨h.a, h.b, h.c, h.d, h.o, fun r x m y a b c d e f g i _ => h.g r x m y a b c d e f g i (by simp), h.h, h.k, h.l, h.p, h.q⟩

theorem D.fail {u : UState F} {Z : Option Nat} (h : D C u none Z) : D C { u with failed := true } none none :=
  ⟨h.a, h.b, h.c, h.d, h.o, (fun _ _ _ _ _ _ _ _ _ _ g => by cases g), h.h, h.k, h.l, h.p, h.q⟩

/-- The exempt run is an intro. -/
theorem D.dropX {u : UState F} {r : Nat} (h : D C u (some r) none) (hr : ∀ x, u.runs[r]? = some x → x.intro = true ∧ x.mgr = none) : D C u none none := by
  refine ⟨h.a, h.b, fun m y i q x h1 h2 h3 h4 h5 _ => h.c m y i q x h1 h2 h3 h4 h5 (fun e => ?_), h.d, h.o, h.g, h.h, h.k,
    fun i x m y h1 h2 h3 h4 _ => h.l i x m y h1 h2 h3 h4 (fun e => ?_),
    fun i x m y h1 h2 h3 h4 _ => h.p i x m y h1 h2 h3 h4 (fun e => ?_),
    fun i x m y o h1 h2 h3 h4 h5 h6 _ => h.q i x m y o h1 h2 h3 h4 h5 h6 (fun e => ?_)⟩
  · cases e; rw [(hr x h3).1] at h4; cases h4
  · cases e; rw [(hr x h1).2] at h3; cases h3
  · cases e; rw [(hr x h1).2] at h3; cases h3
  · cases e; rw [(hr x h1).2] at h3; cases h3

/-- A step whose runs are those of before, up to `active` and `styled`. -/
theorem New.none_of {u u' : UState F} (h : ∀ (i : Nat) (w w' : URun F), u.runs[i]? = some w → u'.runs[i]? = some w' → w'.aborted = w.aborted) (c : Nat) :
    ¬ New u u' c := by
  rintro ⟨w, w', h1, h2, h3, h4⟩
  rw [h c w w' h1 h2, h3] at h4; cases h4

theorem D.setRun {u : UState F} {X Z : Option Nat} (h : D C u X Z) (cps : Cps u) (r : Nat) (f : URun F → URun F) (hf : ∀ x, Idn x (f x))
    (hp : ∀ x, (f x).phase = x.phase) (ha : ∀ x, (f x).aborted = x.aborted) : D C (u.setRun r f) X Z := by
  refine h.same (.setRun u r f hf (fun x _ => .inl (hp x))) cps (New.none_of (fun i w w' h1 h2 => ?_)) (fun m y y' h1 h2 h3 => ?_)
    (fun m y y' h1 h2 => by have h2 : u.mgrs[m]? = some y' := h2; rw [h1] at h2; cases h2; rfl)
  · rw [run_set, h1] at h2
    split at h2 <;> (simp at h2; subst h2)
    · exact ha w
    · rfl
  · have h2 : u.mgrs[m]? = some y' := h2
    rw [h1] at h2; cases h2; exact h3

theorem D.deact {u : UState F} {X Z : Option Nat} (h : D C u X Z) (cps : Cps u) (o : Option Nat) : D C (deactCp u o) X Z := by
  cases o with
  | none => exact h
  | some r => exact h.setRun cps r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), id⟩) (fun _ => rfl) (fun _ => rfl)

theorem D.config {u : UState F} {X Z : Option Nat} (h : D C u X Z) (cps : Cps u) (m : Nat) : D C (MotionU.getConfig C.u u m).1 X Z := by
  refine h.same (.getConfig C u m) cps (New.of_runs (MotionU.Rows091321.getConfig_runs (C := C.u) u m)) (fun k y y' h1 h2 h3 => ?_) (fun k y y' h1 h2 => by
      obtain ⟨y1, a, b, -⟩ := (Qu.getConfig C u m).mg k y h1
      rw [h2] at a; cases a; exact b)
  obtain ⟨y1, a, -, -, b, -⟩ := (Rs.config C u m (fun _ => True) (fun _ => True)).mg k y h1
  rw [h2] at a; cases a; rw [b]; exact h3

/-! ## RunTransition -/

/-- The new run (sec-runtransition steps 1 to 4). -/
theorem D.push {S : St F} {Z : Option Nat} (h : D C S.u none Z) (cps : Cps S.u) (mi : Mi S.u) (mo : Mo S.u)
    (an : ∀ d ∈ S.u.anims, ∃ w, S.u.runs[d.2]? = some w ∧ w.intro = true) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat)
    (ho : ∀ k, m = some k → ∃ y, S.u.mgrs[k]? = some y ∧ (intro = false → y.dir.isOut = true))
    (hb : intro = false → ∀ q, cp = some q → (∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → x.cp ≠ some q) ∧
      ∀ w, S.u.runs[q]? = some w → w.aborted = false ∨ Done C w)
    (hq : ∀ q, cp = some q → q < S.u.runs.length)
    (hZ : ∀ k, Z = some k → m = some k) : D C (pushRun C S el m c d intro cp pend).u (some S.u.runs.length) none := by
  have hm : (pushRun C S el m c d intro cp pend).u.mgrs = S.u.mgrs := by
    unfold pushRun; dsimp only
    split
    · rfl
    · cases cp <;> rfl
  have hf : (pushRun C S el m c d intro cp pend).u.failed = S.u.failed := by
    unfold pushRun; dsimp only
    split
    · rfl
    · cases cp <;> rfl
  have ha : (pushRun C S el m c d intro cp pend).u.anims = S.u.anims := by
    unfold pushRun; dsimp only
    split
    · rfl
    · cases cp <;> rfl
  have hr : ∀ (i : Nat) (x' : URun F), (pushRun C S el m c d intro cp pend).u.runs[i]? = some x' →
      (∃ x, S.u.runs[i]? = some x ∧ x'.mgr = x.mgr ∧ x'.intro = x.intro ∧ x'.cfg = x.cfg ∧ x'.cp = x.cp ∧ x'.aborted = x.aborted ∧ x'.phase = x.phase) ∨
      (i = S.u.runs.length ∧ x'.mgr = m ∧ x'.intro = intro ∧ x'.cp = cp ∧ x'.aborted = false) := by
    intro i x' hx
    unfold pushRun at hx; dsimp only at hx
    have key : ∀ x0 : URun F, (S.u.runs ++ [(⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F)])[i]? = some x0 →
        (x'.mgr = x0.mgr ∧ x'.intro = x0.intro ∧ x'.cfg = x0.cfg ∧ x'.cp = x0.cp ∧ x'.aborted = x0.aborted ∧ x'.phase = x0.phase) →
        (∃ x, S.u.runs[i]? = some x ∧ x'.mgr = x.mgr ∧ x'.intro = x.intro ∧ x'.cfg = x.cfg ∧ x'.cp = x.cp ∧ x'.aborted = x.aborted ∧ x'.phase = x.phase) ∨
        (i = S.u.runs.length ∧ x'.mgr = m ∧ x'.intro = intro ∧ x'.cp = cp ∧ x'.aborted = false) := by
      intro x0 h0 he
      by_cases hl : i < S.u.runs.length
      · rw [List.getElem?_append_left hl] at h0; exact .inl ⟨x0, h0, he⟩
      · have hl' := (List.getElem?_eq_some_iff.mp h0).1
        simp at hl'
        have : i = S.u.runs.length := by omega
        subst this
        simp at h0; subst h0
        exact .inr ⟨rfl, he.1, he.2.1, he.2.2.2.1, he.2.2.2.2.1⟩
    split at hx
    · exact key x' hx ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases cp with
      | none => exact key x' hx ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some q =>
        simp only [deactCp] at hx
        rw [run_set] at hx
        split at hx
        · cases h0 : (S.u.runs ++ [(⟨el, m, intro, c, some q, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F)])[i]? with
          | none => rw [h0] at hx; cases hx
          | some x0 => rw [h0] at hx; simp at hx; subst hx; exact key x0 h0 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact key x' hx ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfw : ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → ∃ x', (pushRun C S el m c d intro cp pend).u.runs[i]? = some x' ∧ x'.mgr = x.mgr ∧ x'.cp = x.cp := by
    intro i x hx
    have hl := (List.getElem?_eq_some_iff.mp hx).1
    have hl' : i < (pushRun C S el m c d intro cp pend).u.runs.length := by
      unfold pushRun; dsimp only
      split
      · simp; omega
      · cases cp <;> simp [deactCp, UState.setRun] <;> omega
    rcases hr i _ (List.getElem?_eq_getElem hl') with ⟨x0, h0, a, -, -, b, -⟩ | ⟨e, -⟩
    · rw [hx] at h0; cases h0; exact ⟨_, List.getElem?_eq_getElem hl', a, b⟩
    · omega
  have hnew : ∃ x', (pushRun C S el m c d intro cp pend).u.runs[S.u.runs.length]? = some x' ∧ x'.mgr = m := by
    have hl' : S.u.runs.length < (pushRun C S el m c d intro cp pend).u.runs.length := by
      unfold pushRun; dsimp only
      split
      · simp
      · cases cp <;> simp [deactCp, UState.setRun]
    rcases hr _ _ (List.getElem?_eq_getElem hl') with ⟨x0, h0, -⟩ | ⟨-, a, -⟩
    · have := (List.getElem?_eq_some_iff.mp h0).1; omega
    · exact ⟨_, List.getElem?_eq_getElem hl', a⟩
  generalize pushRun C S el m c d intro cp pend = S' at hm hf ha hr hfw hnew
  have dn : ∀ {w w' : URun F}, w'.cfg = w.cfg → w'.phase = w.phase → Done C w → Done C w' := by
    intro w w' a b h; exact ⟨b.trans h.1, by rw [a]; exact h.2⟩
  have hcl : ∀ (r : Nat) (x' : URun F) (q : Nat), S'.u.runs[r]? = some x' → x'.cp = some q → q < S.u.runs.length := by
    intro r x' q hx' hc
    rcases hr r x' hx' with ⟨x, hx, -, -, -, a4, -⟩ | ⟨-, -, -, a3, -⟩
    · obtain ⟨-, w, hw, -⟩ := cps r x q hx (a4 ▸ hc)
      exact (List.getElem?_eq_some_iff.mp hw).1
    · exact hq q (a3 ▸ hc)
  have hold : ∀ (r : Nat) (x' : URun F), S'.u.runs[r]? = some x' → r < S.u.runs.length → ∃ x, S.u.runs[r]? = some x ∧ x'.mgr = x.mgr ∧ x'.intro = x.intro ∧
      x'.cfg = x.cfg ∧ x'.cp = x.cp ∧ x'.aborted = x.aborted ∧ x'.phase = x.phase := by
    intro r x' hx' hl
    rcases hr r x' hx' with h | ⟨e, -⟩
    · exact h
    · omega
  constructor
  · intro r x' a q w' hx' hp hab hi hc hw'
    obtain ⟨w, hw, b1, b2, b3, b4, b5, b6⟩ := hold q w' hw' (hcl r x' q hx' hc)
    have h0 : w.aborted = false ∨ Done C w := by
      rcases hr r x' hx' with ⟨x, hx, a1, a2, a3, a4, a5, a6⟩ | ⟨e, a1, a2, a3, a4⟩
      · exact h.a r x a q w hx (a6 ▸ hp) (a5 ▸ hab) (a2 ▸ hi) (a4 ▸ hc) hw
      · exact (hb (a2 ▸ hi) q (a3 ▸ hc)).2 w hw
    exact h0.imp (fun h => b5.trans h) (dn b3 b6)
  · intro r r' x x' q hx hx' hi hi' hc hc'
    rcases hr r x hx with ⟨z, hz, a1, a2, a3, a4, a5, a6⟩ | ⟨e, a1, a2, a3, a4⟩ <;>
      rcases hr r' x' hx' with ⟨z', hz', b1, b2, b3, b4, b5, b6⟩ | ⟨e', b1, b2, b3, b4⟩
    · exact h.b r r' z z' q hz hz' (a2 ▸ hi) (b2 ▸ hi') (a4 ▸ hc) (b4 ▸ hc')
    · exact absurd (a4 ▸ hc) ((hb (b2 ▸ hi') q (b3 ▸ hc')).1 r z hz)
    · exact absurd (b4 ▸ hc') ((hb (a2 ▸ hi) q (a3 ▸ hc)).1 r' z' hz')
    · rw [e, e']
  · intro k y i r x hy hi hx hin hc hX
    rw [hm] at hy
    rcases hr r x hx with ⟨z, hz, a1, a2, a3, a4, a5, a6⟩ | ⟨e, -⟩
    · exact h.c k y i r z hy hi hz (a2 ▸ hin) (a4 ▸ hc) (by simp)
    · exact absurd (by rw [e]) hX
  · intro d hd w' hw'
    rw [ha] at hd
    obtain ⟨w, hw, -⟩ := an d hd
    obtain ⟨w2, hw2, a1, -⟩ := hold d.2 w' hw' (List.getElem?_eq_some_iff.mp hw).1
    exact a1.trans (h.d d hd w2 hw2)
  · intro r x' k hx' hk
    rw [hm]
    rcases hr r x' hx' with ⟨x, hx, a1, a2, -⟩ | ⟨e, a1, a2, -⟩
    · obtain ⟨y, hy, b⟩ := h.o r x k hx (a1 ▸ hk)
      exact ⟨y, hy, fun hi => b (a2 ▸ hi)⟩
    · obtain ⟨y, hy, b⟩ := ho k (a1 ▸ hk)
      exact ⟨y, hy, fun hi => b (a2 ▸ hi)⟩
  · intro r x' k y hx' hi hk hy hout hal hfl hab _
    rw [hm] at hy
    rcases hr r x' hx' with ⟨x, hx, a1, a2, a3, a4, a5, a6⟩ | ⟨e, a1, a2, a3, a4⟩
    · by_cases e : Z = some k
      · obtain ⟨z, hz, b⟩ := hnew
        exact .inr ⟨_, z, (List.getElem?_eq_some_iff.mp hx).1, hz, b.trans (hZ k e)⟩
      · rcases h.g r x k y hx (a2 ▸ hi) (a1 ▸ hk) hy hout hal (hf ▸ hfl) (a5 ▸ hab) e with h1 | ⟨r', z, h1, h2, h3⟩
        · exact .inl (a6.trans h1)
        · obtain ⟨z', hz', b, -⟩ := hfw r' z h2
          exact .inr ⟨r', z', h1, hz', b.trans h3⟩
    · rw [a4] at hab; cases hab
  · intro k y i w' hy hal hi hw'
    rw [hm] at hy
    have hl : i < S.u.runs.length := by
      rcases hi with hi | hi
      · obtain ⟨w, hw, -⟩ := mi k y i hy hi; exact (List.getElem?_eq_some_iff.mp hw).1
      · obtain ⟨w, hw, -⟩ := mo k y i hy hi; exact (List.getElem?_eq_some_iff.mp hw).1
    obtain ⟨w, hw, -, -, -, -, a, -⟩ := hold i w' hw' hl
    exact a.trans (h.h k y i w hy hal hi hw)
  · intro k y i w' hy hal hout hi hw'
    rw [hm] at hy
    obtain ⟨w0, hw0, -⟩ := mi k y i hy hi
    obtain ⟨w, hw, -, -, a3, -, a, a6⟩ := hold i w' hw' (List.getElem?_eq_some_iff.mp hw0).1
    rcases h.k k y i w hy hal hout hi hw with h1 | h1 | ⟨q, x, h1, h2⟩
    · exact .inl (a.trans h1)
    · exact .inr (.inl (dn a3 a6 h1))
    · obtain ⟨x', hx', -, b⟩ := hfw q x h1
      exact .inr (.inr ⟨q, x', hx', b.trans h2⟩)
  · intro i x' k y hx' hi hk hy hX
    rw [hm] at hy
    rcases hr i x' hx' with ⟨x, hx, a1, a2, a3, a4, a5, a6⟩ | ⟨e, -⟩
    · rcases h.l i x k y hx (a2 ▸ hi) (a1 ▸ hk) hy (by simp) with h1 | h1 | ⟨j, z, h1, h2, h3, h4⟩
      · exact .inl h1
      · exact .inr (.inl (a6.trans h1))
      · obtain ⟨z', hz', b, -⟩ := hfw j z h2
        obtain ⟨z1, hz1, -, c, -⟩ := hold j z' hz' (List.getElem?_eq_some_iff.mp h2).1
        rw [h2] at hz1; cases hz1
        exact .inr (.inr ⟨j, z', h1, hz', c.trans h3, b.trans h4⟩)
    · exact absurd (by rw [e]) hX
  · intro i x' k y hx' hi hk hy hX
    rw [hm] at hy
    rcases hr i x' hx' with ⟨x, hx, a1, a2, -⟩ | ⟨e, -⟩
    · exact h.p i x k y hx (a2 ▸ hi) (a1 ▸ hk) hy (by simp)
    · exact absurd (by rw [e]) hX
  · intro i x' k y o hx' hi hk hy ho' hl hX
    rw [hm] at hy
    rcases hr i x' hx' with ⟨x, hx, a1, a2, -, a4, -⟩ | ⟨e, -⟩
    · exact a4.trans (h.q i x k y o hx (a2 ▸ hi) (a1 ▸ hk) hy ho' hl (by simp))
    · exact absurd (by rw [e]) hX

/-- StartRun does not abort its own run (sec-startrun). -/
theorem start_self {u : UState F} (cps : Cps u) {r : Nat} {x : URun F} (hx : u.runs[r]? = some x) (hp : x.phase ≠ .fin) (hab : x.aborted = false)
    (hm : ∀ m y, x.mgr = some m → u.mgrs[m]? = some y → y.introRun ≠ some r) (hn : x.mgr ≠ none) :
    ∀ w, (MotionU.startRun C.u u r).runs[r]? = some w → w.aborted = false := by
  have hcr : x.cp ≠ some r := fun e => absurd (cps r x r hx e).1 (Nat.lt_irrefl r)
  obtain ⟨u3, u4, e4, s3, n3, m3, x3, -, h4⟩ := start_eq (C := C) hx hcr
  rw [← e4]
  intro w hw
  rcases h4 with ⟨tm, h4⟩ | h4
  · rw [h4, run_set, x3] at hw; simp at hw; subst hw; exact hab
  · rw [h4] at hw
    have x5 : (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })).runs[r]? = some { x with styled := (C.cfg x.cfg).css && !x.intro } := by
      rw [run_set, x3]; simp
    obtain ⟨-, n, -⟩ := finish_sp (C := C) x5 hp hab
    cases ha : w.aborted with
    | false => rfl
    | true =>
      rcases n r ⟨_, w, x5, hw, hab, ha⟩ with ⟨h, -⟩ | ⟨-, -, m, y, h1, h2, h3, -⟩
      · exact absurd h hn
      · have h2 : u3.mgrs[m]? = some y := h2
        rw [m3] at h2
        exact absurd h3 (hm m y h1 h2)

/-- Steps 5 and 6 of RunTransition. -/
theorem D.launch {S : St F} {X : Option Nat} (h : D C S.u X none) (cps : Cps S.u) (mi : Mi S.u) {r : Nat} {x : URun F}
    (hx : S.u.runs[r]? = some x) (hp : ∃ a, x.phase = .wait a) (hab : x.aborted = false)
    (hi : x.active = true → x.intro = true → ∀ m y i, x.mgr = some m → S.u.mgrs[m]? = some y → y.introRun = some i → i = r ∨
      (i < r ∧ ∀ (q : Nat) (z : URun F) (a : F), S.u.runs[q]? = some z → z.intro = false → z.cp = some i → z.phase = .wait a →
        z.aborted = true ∨ x.cp = some q)) : D C (launch C S r).u X none := by
  unfold Pkg13Transitions05.launch
  simp only [UState.run?, hx]
  split
  · rename_i himm
    have hu : (startRun C S r).u = MotionU.startRun C.u S.u r := by simp only [startRun, UState.run?, hx]
    rw [hu]
    exact h.start cps mi hx hp hab (fun a b m y i c d e => (hi a b m y i c d e).imp (fun h => ⟨h, .inl himm⟩) id)
  · exact h

theorem launch_self {S : St F} (cps : Cps S.u) {r : Nat} {x : URun F} (hx : S.u.runs[r]? = some x) (hp : x.phase ≠ .fin) (hab : x.aborted = false)
    (hm : ∀ m y, x.mgr = some m → S.u.mgrs[m]? = some y → y.introRun ≠ some r) (hn : x.mgr ≠ none) :
    ∀ w, (launch C S r).u.runs[r]? = some w → w.aborted = false := by
  unfold Pkg13Transitions05.launch
  simp only [UState.run?, hx]
  split
  · have hu : (startRun C S r).u = MotionU.startRun C.u S.u r := by simp only [startRun, UState.run?, hx]
    rw [hu]; exact start_self cps hx hp hab hm hn
  · intro w hw; have hw : S.u.runs[r]? = some w := hw
    rw [hx] at hw; cases hw; exact hab

/-- **RunTransition keeps the invariant** (sec-runtransition), and its run is not aborted. -/
theorem D.runTransition {S : St F} {Z : Option Nat} (hI : I C S S.tasks none) (h : D C S.u none Z)
    (an : ∀ d ∈ S.u.anims, ∃ w, S.u.runs[d.2]? = some w ∧ w.intro = true) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat)
    (hcp : ∀ q, cp = some q → ∃ w, S.u.runs[q]? = some w ∧ w.el = el ∧ w.mgr = m ∧ m.isSome = true ∧ w.intro = !intro)
    (ho : ∀ k, m = some k → ∃ y, S.u.mgrs[k]? = some y ∧ (intro = false → y.dir.isOut = true) ∧ (intro = true → cp = y.outroRun))
    (hb : intro = false → ∀ q, cp = some q → (∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → x.cp ≠ some q) ∧
      ∀ w, S.u.runs[q]? = some w → w.aborted = false ∨ Done C w)
    (hZ : ∀ k, Z = some k → m = some k) : D C (runTransition C S el m c d intro cp pend).u (some S.u.runs.length) none ∧
      (m ≠ none → ∀ w, (runTransition C S el m c d intro cp pend).u.runs[S.u.runs.length]? = some w → w.aborted = false) := by
  have h1 := h.push (I.cps hI) (I.Mi hI) (I.Mo hI) an el m c d intro cp pend (fun k hk => by obtain ⟨y, a, b, -⟩ := ho k hk; exact ⟨y, a, b⟩) hb
    (fun q hq => by obtain ⟨w, hw, -⟩ := hcp q hq; exact (List.getElem?_eq_some_iff.mp hw).1) hZ
  obtain ⟨i1, -, hx, -⟩ := pushRun_ok hI el m c d intro cp pend hcp
  have hm : (pushRun C S el m c d intro cp pend).u.mgrs = S.u.mgrs := by
    unfold pushRun; dsimp only
    split
    · rfl
    · cases cp <;> rfl
  unfold Pkg13Transitions05.runTransition
  dsimp only
  generalize pushRun C S el m c d intro cp pend = S1 at h1 i1 hx hm
  have lt : ∀ (k : Nat) (y : UMgr) (i : Nat), S1.u.mgrs[k]? = some y → y.introRun = some i → i < S.u.runs.length := by
    intro k y i hy hi
    rw [hm] at hy
    obtain ⟨w, hw, -⟩ := I.Mi hI k y i hy hi
    exact (List.getElem?_eq_some_iff.mp hw).1
  split
  · exact ⟨h1, fun _ w hw => by have hw : S1.u.runs[_]? = some w := hw; rw [hx] at hw; cases hw; rfl⟩
  · refine ⟨h1.launch (I.cps i1) (I.Mi i1) hx ⟨_, rfl⟩ rfl (fun _ hin k y i hk hy hi => .inr ⟨lt k y i hy hi, fun q z a hz hzi hzc hzp => .inr ?_⟩),
      fun hn => launch_self (I.cps i1) hx (by simp) rfl (fun k y _ hy e => absurd (lt k y _ hy e) (Nat.lt_irrefl _)) hn⟩
    have hin : intro = true := hin
    obtain ⟨y', hy', -, a⟩ := ho k hk
    rw [hm, hy'] at hy; cases hy
    refine (a hin).trans (h1.c k y i q z (by rw [hm]; assumption) hi hz hzi hzc (fun e => ?_))
    cases e; rw [hx] at hz; cases hz
    have hzi : intro = false := hzi
    rw [hin] at hzi; cases hzi

/-! ## [[IntroRun]] and [[OutroRun]] -/

/-- The new intro becomes [[IntroRun]] (sec-transitionin step 6). -/
theorem D.setIn {u : UState F} {r m : Nat} (h : D C u (some r) none) (hn : ∀ (i : Nat) (x : URun F), u.runs[i]? = some x → x.cp ≠ some r)
    (hr : ∀ w, u.runs[r]? = some w → w.intro = true ∧ w.aborted = false ∧ w.mgr = some m) (hlast : ∃ w, u.runs[r]? = some w ∧ u.runs.length = r + 1) (hal : ∀ y, u.mgrs[m]? = some y → y.alive = true)
    (hcp : ∀ w y, u.runs[r]? = some w → u.mgrs[m]? = some y → w.cp = y.outroRun) :
    D C (u.setMgr m (fun y => { y with introRun := some r })) none none := by
  have mgs : ∀ {k : Nat} {y' : UMgr}, (u.setMgr m (fun y => { y with introRun := some r })).mgrs[k]? = some y' →
      ∃ y, u.mgrs[k]? = some y ∧ y'.outroRun = y.outroRun ∧ y'.dir = y.dir ∧ y'.alive = y.alive ∧ ((m = k ∧ y'.introRun = some r) ∨ y'.introRun = y.introRun) := by
    intro k y' h
    rw [mgr_set] at h
    split at h
    · rename_i e
      cases hy : u.mgrs[k]? with
      | none => rw [hy] at h; cases h
      | some y => rw [hy] at h; simp at h; subst h; exact ⟨y, rfl, rfl, rfl, rfl, .inl ⟨e, rfl⟩⟩
    · exact ⟨y', h, rfl, rfl, rfl, .inr rfl⟩
  refine ⟨h.a, h.b, fun k y' i q x hy' hi hx hin hc _ => ?_, h.d, fun q x k hx hk => ?_, fun q x k y' hx hi hk hy' ho hal' hf hab _ => ?_, fun k y' i w hy' hal' hi hw => ?_,
    fun k y' i w hy' hal' ho hi hw => ?_,
    fun i x k y' hx hin hk hy' _ => ?_, fun i x k y' hx hin hk hy' _ => ?_, fun i x k y' o hx hin hk hy' ho hl _ => ?_⟩
  · obtain ⟨y, hy, a, -, -, b⟩ := mgs hy'
    rcases b with ⟨-, b⟩ | b
    · rw [b] at hi; cases hi; exact absurd hc (hn q x hx)
    · rw [a]
      refine h.c k y i q x hy (b ▸ hi) hx hin hc (fun e => ?_)
      cases e; rw [(hr x hx).1] at hin; cases hin
  · obtain ⟨y, hy, a⟩ := h.o q x k hx hk
    rw [mgr_set, hy]
    split
    · exact ⟨_, rfl, a⟩
    · exact ⟨_, rfl, a⟩
  · obtain ⟨y, hy, a, b, c, -⟩ := mgs hy'
    exact h.g q x k y hx hi hk hy (b ▸ ho) (c ▸ hal') hf hab (by simp)
  · obtain ⟨y, hy, a, b, c, d⟩ := mgs hy'
    rcases d with ⟨e, -⟩ | d
    · subst e; rw [c, hal y hy] at hal'; cases hal'
    · exact h.h k y i w hy (c ▸ hal') (by rw [← d, ← a]; exact hi) hw
  · obtain ⟨y, hy, a, b, c, d⟩ := mgs hy'
    rcases d with ⟨-, d⟩ | d
    · rw [d] at hi; cases hi; exact .inl (hr w hw).2.1
    · exact h.k k y i w hy (c ▸ hal') (b ▸ ho) (d ▸ hi) hw
  · obtain ⟨y, hy, a, b, c, d⟩ := mgs hy'
    obtain ⟨wr, hwr, hlen⟩ := hlast
    by_cases e : i = r
    · subst e
      rw [(hr x hx).2.2] at hk; cases hk
      rcases d with ⟨-, d⟩ | d
      · exact .inl d
      · rw [mgr_set, hy] at hy'; simp at hy'; subst hy'; exact .inl rfl
    · rcases d with ⟨e', d⟩ | d
      · subst e'
        have := (List.getElem?_eq_some_iff.mp hx).1
        exact .inr (.inr ⟨r, wr, by have h : i < u.runs.length := this; omega, hwr, (hr wr hwr).1, (hr wr hwr).2.2⟩)
      · rw [d]; exact h.l i x k y hx hin hk hy (fun h => e (by cases h; rfl))
  · obtain ⟨y, hy, a, -⟩ := mgs hy'
    rw [a]
    exact h.p i x k y hx hin hk hy (fun e => by cases e; rw [(hr x hx).1] at hin; cases hin)
  · obtain ⟨y, hy, a, -⟩ := mgs hy'
    by_cases e : i = r
    · subst e
      rw [(hr x hx).2.2] at hk; cases hk
      exact (hcp x y hx hy).trans (a.symm.trans ho)
    · exact h.q i x k y o hx hin hk hy (a ▸ ho) hl (fun e' => e (by cases e'; rfl))

/-- The new outro becomes [[OutroRun]] (sec-transitionout step 4). -/
theorem D.setOut {u : UState F} {r m : Nat} {x : URun F} (h : D C u (some r) none) (hx : u.runs[r]? = some x) (hin : x.intro = false)
    (hc : ∀ y, u.mgrs[m]? = some y → y.alive = true ∧ ∀ i, y.introRun = some i → x.cp = some i) (hm : x.mgr = some m) (cps : Cps u) (mi : Mi u) (hlast : u.runs.length = r + 1) :
    D C (u.setMgr m (fun y => { y with outroRun := some r })) none none := by
  have mgs : ∀ {k : Nat} {y' : UMgr}, (u.setMgr m (fun y => { y with outroRun := some r })).mgrs[k]? = some y' →
      ∃ y, u.mgrs[k]? = some y ∧ y'.introRun = y.introRun ∧ y'.dir = y.dir ∧ y'.alive = y.alive ∧ ((m = k ∧ y'.outroRun = some r) ∨ (m ≠ k ∧ y'.outroRun = y.outroRun)) := by
    intro k y' h
    rw [mgr_set] at h
    split at h
    · rename_i e
      cases hy : u.mgrs[k]? with
      | none => rw [hy] at h; cases h
      | some y => rw [hy] at h; simp at h; subst h; exact ⟨y, rfl, rfl, rfl, rfl, .inl ⟨e, rfl⟩⟩
    · rename_i e; exact ⟨y', h, rfl, rfl, rfl, .inr ⟨e, rfl⟩⟩
  refine ⟨h.a, h.b, fun k y' i q z hy' hi hz hzi hzc _ => ?_, h.d, fun q x k hx hk => ?_, fun q x k y' hx hi hk hy' ho hal' hf hab _ => ?_, fun k y' i w hy' hal' hi hw => ?_,
    fun k y' i w hy' hal' ho hi hw => ?_,
    fun i x' k y' hx' hin' hk hy' _ => ?_, fun i x' k y' hx' hin' hk hy' _ => ?_, fun i x' k y' o hx' hin' hk hy' ho hl _ => ?_⟩
  · obtain ⟨y, hy, a, -, -, b⟩ := mgs hy'
    rcases b with ⟨e, b⟩ | ⟨e, b⟩
    · subst e; rw [b, h.b q r z x i hz hx hzi hin hzc ((hc y hy).2 i (a ▸ hi))]
    · rw [b]
      refine h.c k y i q z hy (a ▸ hi) hz hzi hzc (fun e' => ?_)
      cases e'
      have hz : u.runs[r]? = some z := hz
      rw [hx] at hz; cases hz
      obtain ⟨-, w, hw, b1, -⟩ := cps r x i hx hzc
      obtain ⟨w', hw', b2, -⟩ := mi k y i hy (a ▸ hi)
      rw [hw] at hw'; cases hw'
      rw [b2, hm] at b1; cases b1; exact e rfl
  · obtain ⟨y, hy, a⟩ := h.o q x k hx hk
    rw [mgr_set, hy]
    split
    · exact ⟨_, rfl, a⟩
    · exact ⟨_, rfl, a⟩
  · obtain ⟨y, hy, a, b, c, -⟩ := mgs hy'
    exact h.g q x k y hx hi hk hy (b ▸ ho) (c ▸ hal') hf hab (by simp)
  · obtain ⟨y, hy, a, b, c, d⟩ := mgs hy'
    rcases d with ⟨e, -⟩ | ⟨-, d⟩
    · subst e; rw [c, (hc y hy).1] at hal'; cases hal'
    · exact h.h k y i w hy (c ▸ hal') (by rw [← d, ← a]; exact hi) hw
  · obtain ⟨y, hy, a, b, c, d⟩ := mgs hy'
    exact h.k k y i w hy (c ▸ hal') (b ▸ ho) (a ▸ hi) hw
  · obtain ⟨y, hy, a, b, c, d⟩ := mgs hy'
    rw [a]
    refine h.l i x' k y hx' hin' hk hy (fun e => ?_)
    cases e
    have hx' : u.runs[r]? = some x' := hx'
    rw [hx] at hx'; cases hx'; rw [hin] at hin'; cases hin'
  · obtain ⟨y, hy, -, -, -, d⟩ := mgs hy'
    rcases d with ⟨-, d⟩ | ⟨e, d⟩
    · have : i < u.runs.length := (List.getElem?_eq_some_iff.mp hx').1
      exact ⟨r, d, by omega⟩
    · rw [d]
      refine h.p i x' k y hx' hin' hk hy (fun e' => ?_)
      cases e'
      have hx' : u.runs[r]? = some x' := hx'
      rw [hx] at hx'; cases hx'; rw [hm] at hk; cases hk; exact e rfl
  · obtain ⟨y, hy, -, -, -, d⟩ := mgs hy'
    rcases d with ⟨-, d⟩ | ⟨e, d⟩
    · rw [d] at ho; cases ho
      have : i < u.runs.length := (List.getElem?_eq_some_iff.mp hx').1
      omega
    · refine h.q i x' k y o hx' hin' hk hy (d ▸ ho) hl (fun e' => ?_)
      cases e'
      have hx' : u.runs[r]? = some x' := hx'
      rw [hx] at hx'; cases hx'; rw [hin] at hin'; cases hin'

/-- What RunTransition does to runs and managers, without the invariant `V` of package 06. -/
theorem rt_of {S : St F} (hI : I C S S.tasks none) (nn : ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → x.mgr = none → x.intro = true)
    (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat) (hn : m = none → intro = true)
    (hcp : ∀ q, cp = some q → ∃ w, S.u.runs[q]? = some w ∧ w.el = el ∧ w.mgr = m ∧ m.isSome = true ∧ w.intro = !intro) :
    Rt S (runTransition C S el m c d intro cp pend) el m intro d cp := by
  obtain ⟨i1, e1, hx, -, hina⟩ := pushRun_ok hI el m c d intro cp pend hcp
  have ht : (pushRun C S el m c d intro cp pend).tasks = S.tasks := rfl
  have he : (pushRun C S el m c d intro cp pend).effs = S.effs := rfl
  have p1 : Rs { S.u with runs := S.u.runs ++ [⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩] }
      (pushRun C S el m c d intro cp pend).u (fun _ => False) (fun _ => False) := by
    show Rs _ (if d then _ else deactCp _ cp) _ _
    split
    · exact .refl _ _ _
    · exact .deact _ _ _ _
  have nn1 : ∀ (r : Nat) (x : URun F), (pushRun C S el m c d intro cp pend).u.runs[r]? = some x → x.mgr = none → x.intro = true := by
    intro r x hx' hm
    obtain ⟨x0, h0, hid, -⟩ := p1.back hx'
    rw [hid.2.1] at hm; rw [hid.2.2.1]
    by_cases hl : r < S.u.runs.length
    · simp only [List.getElem?_append_left hl] at h0; exact nn r x0 h0 hm
    · have hl' := (List.getElem?_eq_some_iff.mp h0).1
      simp at hl'
      have : r = S.u.runs.length := by omega
      subst this; simp at h0; subst h0; exact hn hm
  have rt : ∀ S2 : St F, S2.effs = S.effs → (∀ t ∈ S.tasks, t ∈ S2.tasks) → (d = true → .deferred S.u.runs.length ∈ S2.tasks) →
      Rs (pushRun C S el m c d intro cp pend).u S2.u (fun k => m = some k) (fun q => cp = some q) →
      Rt S S2 el m intro d cp := by
    intro S2 a1 a2 a3 r2
    have r12 := (p1.mono (M' := fun k => m = some k) (A' := fun q => cp = some q) (fun _ h => h.elim) (fun _ h => h.elim)).trans r2
    refine ⟨r12.info, r12.failed, a1, r12.mlen, by rw [r12.rlen]; simp, fun k y hy => r12.mg k y hy, fun i x hx => ?_, ?_, a2, a3, fun hd q hq w hw => ?_⟩
    · exact r12.rg i x (by show (S.u.runs ++ _)[i]? = _; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
    · obtain ⟨x', a, b, c'⟩ := r2.rg _ _ hx
      refine ⟨x', a, b.2.1, b.2.2.1, b.2.2.2.2.1, fun hi => ?_⟩
      cases hxa : x'.aborted with
      | false => rfl
      | true =>
        rcases c' rfl hxa with h | h
        · have h : intro = true := h
          rw [hi] at h; cases h
        · obtain ⟨w, hw, -⟩ := hcp _ h
          have := (List.getElem?_eq_some_iff.mp hw).1; omega
    · obtain ⟨w1, a, b, -⟩ := r2.back hw
      have := hina hd q hq w1 a
      cases hwa : w.active with
      | false => rfl
      | true => rw [b.2.2.2.2.2.1 hwa] at this; cases this
  unfold Pkg13Transitions05.runTransition
  dsimp only
  generalize pushRun C S el m c d intro cp pend = S1 at i1 hx hina ht he nn1 rt
  split
  · rename_i hd
    exact rt _ he (fun t h => List.mem_append_left _ (by rw [ht]; exact h)) (fun _ => by simp) (.refl _ _ _)
  · rename_i hd
    unfold Pkg13Transitions05.launch
    simp only [UState.run?, hx]
    split
    · refine rt _ ?_ ?_ (fun h => absurd h hd) ?_
      · rw [← he]; unfold startRun; split <;> rfl
      · rw [startRun_tasks, ht]; exact fun _ h => h
      · have hu : (startRun C S1 S.u.runs.length).u = MotionU.startRun C.u S1.u S.u.runs.length := by simp only [startRun, UState.run?, hx]
        rw [hu]
        refine (Rs.start S1.u _ nn1 (I.Mi i1)).mono (fun k => ?_) (fun k => ?_)
        · rintro ⟨w, hw, hm⟩; rw [hx] at hw; cases hw; exact hm
        · rintro ⟨w, hw, hm⟩; rw [hx] at hw; cases hw; exact hm
    · exact rt _ he (fun t h => List.mem_append_left _ (by rw [ht]; exact h)) (fun h => absurd h hd) (.refl _ _ _)

theorem nn_of {u u' : UState F} (q : Qu u u') (nn : ∀ (r : Nat) (x : URun F), u.runs[r]? = some x → x.mgr = none → x.intro = true) :
    ∀ (r : Nat) (x : URun F), u'.runs[r]? = some x → x.mgr = none → x.intro = true := by
  intro r x' hx' hm
  obtain ⟨x, hx, hid, -⟩ := q.q.rg r x' hx'
  rw [hid.2.2.1]; exact nn r x hx (hid.2.1 ▸ hm)

/-! ## TransitionIn, TransitionOut and ApplyAnimation -/

/-- What the operations need about the state: the invariants of the packages 05 and 06. -/
structure Ok7 (C : Ctx F) (S : St F) : Prop where
  i : I C S S.tasks none
  v : V C S.u S.log S.tasks none none
  d : D C S.u none none

theorem Ok7.quiet {S : St F} (h : Ok7 C S) {u' : UState F} (q : Qu S.u u') : I C { S with u := u' } S.tasks none :=
  (h.i.quiet (S' := { S with u := u' }) q.q rfl rfl).1

/-- **TransitionIn keeps the invariant** (sec-transitionin), and does what `Bd` says. -/
theorem D.transitionIn {S : St F} (h : Ok7 C S) {m : Nat} (hal : ∀ y, S.u.mgrs[m]? = some y → y.alive = true) (R : Nat → UDir → Prop) {b : Nat}
    (hb : b ≤ S.u.runs.length) (hrd : Rdy b S m) :
    D C (transitionIn C S m).u none none ∧ ((transitionIn C S m).u.failed = false → ¬ Bd C R b (transitionIn C S m) m) := by
  have cps := I.cps h.i
  have mi := I.Mi h.i
  have mo := I.Mo h.i
  unfold Pkg13Transitions05.transitionIn
  split
  · rename_i hf; exact ⟨h.d, fun h => by rw [hf] at h; cases h⟩
  rename_i hfl
  have hfl : S.u.failed = false := by simpa using hfl
  simp only [UState.mgr?]
  cases hx : S.u.mgrs[m]? with
  | none => exact ⟨h.d, fun _ ⟨y, a, _⟩ => by rw [hx] at a; cases a⟩
  | some x =>
    dsimp only
    generalize hu0 : ({ S.u with inert := S.u.inert.filter (· != x.el) } : UState F) = u0
    have r0 : u0.runs = S.u.runs := by rw [← hu0]
    have m0 : u0.mgrs = S.u.mgrs := by rw [← hu0]
    have a0 : u0.anims = S.u.anims := by rw [← hu0]
    have n0 : u0.now = S.u.now := by rw [← hu0]
    have d0 : D C u0 none none := h.d.of_eq r0 m0 a0 (by rw [← hu0]; exact id) cps
    have q0 : Qu S.u u0 := .of_eq n0 r0 m0 a0
    have c0 := q0.cps cps
    have i0 := q0.mi mi
    have o0 := q0.mo mo
    have hx0 : u0.mgrs[m]? = some x := by rw [m0]; exact hx
    have nob : ∀ o, x.outroRun = some o → ¬ b ≤ o := by
      intro o ho hbo
      rcases hrd hfl x hx with ⟨-, a⟩ | ⟨-, a⟩
      · rw [a] at ho; cases ho
      · exact absurd (a o ho) (by omega)
    split
    · rename_i hin
      have hin : x.dir.isIn = false := by simpa using hin
      have good : ∀ u' : UState F, u'.mgrs = u0.mgrs → ¬ Bad u' m := by
        rintro u' e ⟨y, i, r, z, a, b, -, -⟩
        rw [e, hx0] at a; cases a
        obtain ⟨w, hw, b1, b2⟩ := i0 m x i hx0 b
        rw [r0] at hw
        obtain ⟨y', hy', b3⟩ := h.v.di i w m hw b2 b1
        rw [hx] at hy'; cases hy'; rw [hin] at b3; cases b3
      have goodS : ∀ S' : St F, S'.u.mgrs = u0.mgrs → (∀ o, x.outroRun = some o → Reset C S' o) → ¬ Bd C R b S' m := by
        rintro S' e hr ⟨y, a, h1 | ⟨-, o, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, o, h1, h2⟩⟩
        · exact good S'.u e h1
        · rw [e, hx0] at a; cases a; exact h2 (hr o h1)
        · rw [e, hx0] at a; cases a; rw [hin] at h1; cases h1
        · rw [e, hx0] at a; cases a; rw [hin] at h1; cases h1
        · rw [e, hx0] at a; cases a; exact nob o h1 h2
      split
      · rename_i o ho
        obtain ⟨wo, hwo, -, hoi⟩ := o0 m x o hx0 ho
        have d1 : D C (MotionU.abortRun u0 o) none none := by
          have intro_no : ∀ c w', New u0 (MotionU.abortRun u0 o) c → (MotionU.abortRun u0 o).runs[c]? = some w' → w'.intro = true → False := by
            intro c w' hc hw' hi
            rw [new_abort hc] at hw'
            obtain ⟨v, hv, -, b⟩ := run_abort u0 o o hw'
            rw [hwo] at hv; cases hv
            rw [b rfl] at hi; rw [show wo.intro = true from hi] at hoi; cases hoi
          refine d0.step (.abort u0 o) (fun c w' hc hw' hi => (intro_no c w' hc hw' hi).elim) (fun c w' hc hw' hi => (intro_no c w' hc hw' hi).elim)
            (fun c hc k y' hy' hi _ _ => ?_) (fun k y y' h1 h2 h3 h4 => ?_) (fun k y y' i z h1 h2 h3 h4 _ => ?_) c0
          · exfalso
            obtain ⟨w, hw, -, b⟩ := i0 k y' c hy' hi
            rw [new_abort hc, hwo] at hw; cases hw; rw [hoi] at b; cases b
          · have h2 : u0.mgrs[k]? = some y' := h2
            rw [h1] at h2; cases h2; rw [h3] at h4; cases h4
          · have h2 : u0.mgrs[k]? = some y' := h2
            rw [h1] at h2; cases h2; rw [h3] at h4; cases h4
        have hwo' : (MotionU.abortRun u0 o).runs[o]? = some { wo with aborted := true, styled := false } := by
          unfold MotionU.abortRun; rw [run_set, hwo]; simp
        unfold resetRun
        simp only [UState.run?, hwo']
        split
        · refine ⟨d1, fun _ => goodS _ rfl (fun o' ho' => ?_)⟩
          rw [ho] at ho'; cases ho'
          exact ⟨_, hwo', rfl, fun _ => ⟨⟨o, _, S.step, .tick .reset 1 0⟩, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩⟩
        · rename_i ht
          refine ⟨d1, fun _ => goodS _ rfl (fun o' ho' => ?_)⟩
          rw [ho] at ho'; cases ho'
          refine ⟨_, hwo', rfl, fun ht' => ?_⟩
          have hoi : wo.intro = false := hoi
          have ht' : (C.cfg wo.cfg).tick = true := ht'
          simp [hoi, ht'] at ht
      · rename_i ho
        exact ⟨d0, fun _ => goodS _ rfl (fun o h => by rw [ho] at h; cases h)⟩
    · rename_i hin
      have hin : x.dir.isIn = true := by simpa using hin
      have h1 : ∃ u1, (if (!x.dir.isOut) = true then MotionU.abortOpt u0 x.introRun else u0) = u1 ∧ Qu S.u u1 ∧ D C u1 none (some m) ∧ u1.mgrs = S.u.mgrs ∧
          u1.anims = S.u.anims := by
        refine ⟨_, rfl, ?_⟩
        split
        · rename_i ho
          have ho : x.dir.isOut = false := by simpa using ho
          refine ⟨q0.trans (.abortOpt u0 _), ?_, by rw [← m0]; cases x.introRun <;> rfl, by rw [← a0]; cases x.introRun <;> rfl⟩
          have me : ∀ c, New u0 (MotionU.abortOpt u0 x.introRun) c → ∃ w, u0.runs[c]? = some w ∧ w.mgr = some m := by
            intro c hc
            obtain ⟨w, hw, a, -⟩ := i0 m x c hx0 (new_abortOpt hc); exact ⟨w, hw, a⟩
          have mm : (MotionU.abortOpt u0 x.introRun).mgrs = u0.mgrs := by cases x.introRun <;> rfl
          refine (d0.toZ (some m)).step (.abortOpt u0 _) (fun c w' hc hw' hi r z' a hz' hzi hzc _ _ => ?_) (fun c w' hc hw' hi k y' hk hy' _ _ _ hZ => ?_)
            (fun c hc k y' hy' hi _ hout => ?_) (fun k y y' h1 h2 h3 h4 => ?_) (fun k y y' i z h1 h2 h3 h4 _ => ?_) c0
          · exfalso
            obtain ⟨w, hw, a1⟩ := me c hc
            obtain ⟨z, hz, hid, -⟩ := (Sp.abortOpt u0 x.introRun).back hz'
            obtain ⟨-, w2, hw2, a2, -⟩ := c0 r z c hz (hid.2.2.2.2.1 ▸ hzc)
            rw [hw] at hw2; cases hw2
            obtain ⟨y, hy, a3⟩ := d0.o r z m hz (a2.symm.trans a1)
            rw [hx0] at hy; cases hy
            rw [a3 (hid.2.2.1 ▸ hzi)] at ho; cases ho
          · exfalso
            obtain ⟨w, hw, a1⟩ := me c hc
            obtain ⟨w2, hw2, hid, -⟩ := (Sp.abortOpt u0 x.introRun).back hw'
            rw [hw] at hw2; cases hw2
            rw [hid.2.1, a1] at hk; exact hZ hk
          · exfalso
            rw [mm] at hy'
            obtain ⟨w, hw, a1⟩ := me c hc
            obtain ⟨w2, hw2, a2, -⟩ := i0 k y' c hy' hi
            rw [hw] at hw2; cases hw2
            rw [a1] at a2; cases a2
            rw [hx0] at hy'; cases hy'; rw [ho] at hout; cases hout
          · rw [mm, h1] at h2; cases h2; rw [h3] at h4; cases h4
          · rw [mm, h1] at h2; cases h2; rw [h3] at h4; cases h4
        · exact ⟨q0, d0.toZ _, m0, a0⟩
      obtain ⟨u1, e1, q1, d1, m1, a1⟩ := h1
      rw [e1]
      have q2 := q1.trans (.getConfig C u1 m)
      have d2 := d1.config (q1.cps cps) m
      have an2 : ∀ d ∈ (MotionU.getConfig C.u u1 m).1.anims, ∃ w, (MotionU.getConfig C.u u1 m).1.runs[d.2]? = some w ∧ w.intro = true := by
        intro d hd
        obtain ⟨w, hw, a⟩ := h.v.an d (q2.an d hd)
        obtain ⟨w', hw', hid, -⟩ := q2.q.fwd hw
        exact ⟨w', hw', hid.2.2.1.trans a⟩
      obtain ⟨x2, hx2, b1, b2, b3, -⟩ := q2.mg m x hx
      have r2 : Rs u1 (MotionU.getConfig C.u u1 m).1 (fun _ => False) (fun _ => False) := .config C u1 m _ _
      split
      · exact ⟨d2.fail, (fun h => by cases h)⟩
      · rename_i cd _
        have I1 := h.quiet q2
        have el2 : x2.el = x.el := by obtain ⟨y, a, b, -⟩ := r2.mg m x (by rw [m1]; exact hx); rw [hx2] at a; cases a; exact b
        have al2 : x2.alive = x.alive := by obtain ⟨y, a, -, -, b, -⟩ := r2.mg m x (by rw [m1]; exact hx); rw [hx2] at a; cases a; exact b
        have hcp : ∀ q, x.outroRun = some q → ∃ w, (MotionU.getConfig C.u u1 m).1.runs[q]? = some w ∧ w.el = x.el ∧ w.mgr = some m ∧ (some m).isSome = true ∧ w.intro = !true := by
          intro o ho
          obtain ⟨w, hw, c1, c2, c3⟩ := I1.mo m x2 o hx2 (b2.trans ho)
          exact ⟨w, hw, c1.trans el2, c2, rfl, c3⟩
        have hl : u1.runs.length = (MotionU.getConfig C.u u1 m).1.runs.length := by rw [MotionU.Rows091321.getConfig_runs (C := C.u) u1 m]
        obtain ⟨d3, na⟩ := D.runTransition (S := { S with u := (MotionU.getConfig C.u u1 m).1 }) I1 d2 an2 x.el (some m) cd.1 cd.2 true x.outroRun none hcp
          (fun k hk => by cases hk; exact ⟨x2, hx2, (fun h => by cases h), fun _ => b2.symm⟩) (fun h => by cases h) (fun k hk => hk)
        have rt := rt_of (S := { S with u := (MotionU.getConfig C.u u1 m).1 }) I1 (nn_of q2 h.v.nn) x.el (some m) cd.1 cd.2 true x.outroRun none (fun h => by cases h) hcp
        have I2 := (runTransition_ok (S := { S with u := (MotionU.getConfig C.u u1 m).1 }) I1 x.el (some m) cd.1 cd.2 true x.outroRun none hcp).1
        dsimp only
        rw [hl]
        have hl2 : ({ S with u := (MotionU.getConfig C.u u1 m).1 } : St F).u.runs.length = (MotionU.getConfig C.u u1 m).1.runs.length := rfl
        rw [hl2] at d3 na
        have rl := rt.rlen
        obtain ⟨w, hw, hwm, hwi, hwc, -⟩ := rt.nr
        obtain ⟨y3, hy3, -, c0', c3, c4, -⟩ := rt.mg m x2 hx2
        rw [hl2] at hw rl
        have hb' : b ≤ (MotionU.getConfig C.u u1 m).1.runs.length := by rw [q2.q.len]; exact hb
        generalize Pkg13Transitions05.runTransition C { S with u := (MotionU.getConfig C.u u1 m).1 } x.el (some m) cd.1 cd.2 true x.outroRun none = S2 at d3 na I2 rl hw hy3
        generalize (MotionU.getConfig C.u u1 m).1.runs.length = r at d3 na rl hw hb'
        have nocp : ∀ (i : Nat) (x' : URun F), S2.u.runs[i]? = some x' → x'.cp ≠ some r := by
          intro i x' hx' hc
          have h1 := (I.cps I2 i x' _ hx' hc).1
          have h2 := (List.getElem?_eq_some_iff.mp hx').1
          omega
        refine ⟨d3.setIn nocp (fun w' hw' => ⟨by rw [hw] at hw'; cases hw'; exact hwi, na (by simp) w' hw', by rw [hw] at hw'; cases hw'; exact hwm⟩) ⟨w, hw, rl⟩ (fun y hy => ?_)
          (fun w' y hw' hy => by rw [hw] at hw'; cases hw'; rw [hy3] at hy; cases hy; rw [hwc, c4, b2]), fun _ => ?_⟩
        · rw [hy3] at hy; cases hy; rw [c3, al2]; exact hal x hx
        · have hy4 : ∀ y, (S2.u.setMgr m (fun y => { y with introRun := some r })).mgrs[m]? = some y → y = { y3 with introRun := some r } := by
            intro y a; rw [mgr_set, hy3] at a; simp at a; exact a.symm
          rintro ⟨y0, a0, ⟨y, i, q, z, a, b, c, d⟩ | ⟨h1, -⟩ | ⟨-, o, h1, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, o, h1, h2⟩⟩
          · have := hy4 y a; subst this
            simp at b; subst b
            exact nocp q z c d
          · have := hy4 y0 a0; subst this
            have h1 : y3.dir.isIn = false := h1
            rw [c0', b3, hin] at h1; cases h1
          · have := hy4 y0 a0; subst this
            exact h2 r w hw (hwc.trans (b2.symm.trans (c4.symm.trans h1)))
          · have := h2 r w hw hb' hwm
            rw [hwi] at this; cases this
          · have := hy4 y0 a0; subst this
            exact nob o (b2.symm.trans (c4.symm.trans h1)) h2

/-- **TransitionOut keeps the invariant** (sec-transitionout), and its outro replaces [[IntroRun]]. -/
theorem D.transitionOut {S : St F} (h : Ok7 C S) {m : Nat} (p : Nat) (hal : ∀ y, S.u.mgrs[m]? = some y → y.alive = true)
    (hb : S.u.failed = false → ¬ Bad S.u m) : D C (transitionOut C p S m).u none none ∧ ((transitionOut C p S m).u.failed = false → Cv (transitionOut C p S m).u m) := by
  have cps := I.cps h.i
  have mi := I.Mi h.i
  have mo := I.Mo h.i
  unfold Pkg13Transitions05.transitionOut
  split
  · rename_i hf; exact ⟨h.d, fun h => by rw [hf] at h; cases h⟩
  rename_i hf
  have hb := hb (by simpa using hf)
  simp only [UState.mgr?]
  cases hx : S.u.mgrs[m]? with
  | none => exact ⟨h.d, fun _ y i a => by rw [hx] at a; cases a⟩
  | some x =>
    dsimp only
    split
    · rename_i ho
      have d1 : D C (MotionU.decr S.u p) none none := h.d.same (.decr S.u p) cps (New.of_runs (MotionU.Live.decr_runs S.u p)) (fun k y y' h1 h2 h3 => by
        rw [MotionU.Rows091321.decr_mgrs, h1] at h2; cases h2; exact h3) (fun k y y' h1 h2 => by
        rw [MotionU.Rows091321.decr_mgrs, h1] at h2; cases h2; rfl)
      refine ⟨d1.same (.setMgr _ m _ (fun _ => ⟨rfl, rfl, .inl rfl, id⟩)) ((Sp.decr S.u p).cps cps) (New.of_runs rfl) (fun k y y' h1 h2 h3 => ?_) (fun k y y' h1 h2 => ?_), fun _ y i hy hout _ => ?_⟩
      · rw [mgr_set, h1] at h2
        split at h2 <;> (simp at h2; subst h2; exact h3)
      · rw [mgr_set, h1] at h2
        split at h2 <;> (simp at h2; subst h2; rfl)
      · have hy : ((MotionU.decr S.u p).setMgr m (fun y => { y with cfg := none })).mgrs[m]? = some y := hy
        rw [mgr_set, MotionU.Rows091321.decr_mgrs, hx] at hy; simp at hy; subst hy
        simp at ho; have hout : x.dir.isOut = true := hout; rw [ho] at hout; cases hout
    · rename_i ho
      have ho : x.dir.isOut = true := by simpa using ho
      generalize hu0 : ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F) = u0
      have q0 : Qu S.u u0 := by rw [← hu0]; exact .of_eq rfl rfl rfl rfl
      have r0 : u0.runs = S.u.runs := by rw [← hu0]
      have m0 : u0.mgrs = S.u.mgrs := by rw [← hu0]
      have d0 : D C u0 none none := h.d.of_eq r0 m0 (by rw [← hu0]) (by rw [← hu0]; exact id) cps
      have q2 := q0.trans (.getConfig C u0 m)
      have d2 := d0.config (q0.cps cps) m
      have r1 := (MotionU.Rows091321.getConfig_runs (C := C.u) u0 m).trans r0
      have r2 : Rs u0 (MotionU.getConfig C.u u0 m).1 (fun _ => False) (fun _ => False) := .config C u0 m _ _
      have an2 : ∀ d ∈ (MotionU.getConfig C.u u0 m).1.anims, ∃ w, (MotionU.getConfig C.u u0 m).1.runs[d.2]? = some w ∧ w.intro = true := by
        intro d hd
        obtain ⟨w, hw, a⟩ := h.v.an d (q2.an d hd)
        exact ⟨w, by rw [r1]; exact hw, a⟩
      obtain ⟨x2, hx2, b1, b2, b3, -⟩ := q2.mg m x hx
      have el2 : x2.el = x.el := by obtain ⟨y, a, b, -⟩ := r2.mg m x (by rw [m0]; exact hx); rw [hx2] at a; cases a; exact b
      have al2 : x2.alive = x.alive := by obtain ⟨y, a, -, -, b, -⟩ := r2.mg m x (by rw [m0]; exact hx); rw [hx2] at a; cases a; exact b
      split
      · exact ⟨d2.fail, (fun h => by cases h)⟩
      · rename_i cd _
        have I1 := h.quiet q2
        have hcp : ∀ q, x.introRun = some q → ∃ w, (MotionU.getConfig C.u u0 m).1.runs[q]? = some w ∧ w.el = x.el ∧ w.mgr = some m ∧ (some m).isSome = true ∧ w.intro = !false := by
          intro o ho
          obtain ⟨w, hw, c1, c2, c3⟩ := I1.mi m x2 o hx2 (b1.trans ho)
          exact ⟨w, hw, c1.trans el2, c2, rfl, c3⟩
        have hl : S.u.runs.length = (MotionU.getConfig C.u u0 m).1.runs.length := by rw [r1]
        have hb2 : ∀ q, x.introRun = some q → (∀ (r : Nat) (z : URun F), (MotionU.getConfig C.u u0 m).1.runs[r]? = some z → z.cp ≠ some q) ∧
            ∀ w, (MotionU.getConfig C.u u0 m).1.runs[q]? = some w → w.aborted = false ∨ Done C w := by
          intro q hq
          rw [r1]
          have nb : ∀ (r : Nat) (z : URun F), S.u.runs[r]? = some z → z.cp ≠ some q := fun r z hz hc => hb ⟨x, q, r, z, hx, hq, hz, hc⟩
          refine ⟨nb, fun w hw => ?_⟩
          rcases h.d.k m x q w hx (hal x hx) ho hq hw with h1 | h1 | ⟨r, z, h1, h2⟩
          · exact .inl h1
          · exact .inr h1
          · exact absurd h2 (nb r z h1)
        obtain ⟨d3, -⟩ := D.runTransition (S := { S with u := (MotionU.getConfig C.u u0 m).1 }) I1 d2 an2 x.el (some m) cd.1 cd.2 false x.introRun (some p) hcp
          (fun k hk => by cases hk; exact ⟨x2, hx2, fun _ => by rw [b3]; exact ho, (fun h => by cases h)⟩) (fun _ => hb2) (fun k hk => by cases hk)
        have rt := rt_of (S := { S with u := (MotionU.getConfig C.u u0 m).1 }) I1 (nn_of q2 h.v.nn) x.el (some m) cd.1 cd.2 false x.introRun (some p) (fun h => by cases h) hcp
        have I2 := (runTransition_ok (S := { S with u := (MotionU.getConfig C.u u0 m).1 }) I1 x.el (some m) cd.1 cd.2 false x.introRun (some p) hcp).1
        rw [hl]
        have hl2 : ({ S with u := (MotionU.getConfig C.u u0 m).1 } : St F).u.runs.length = (MotionU.getConfig C.u u0 m).1.runs.length := rfl
        rw [hl2] at d3
        obtain ⟨w, hw, hwm, hwi, hwc, -⟩ := rt.nr
        obtain ⟨y3, hy3, -, -, c3, -, c4⟩ := rt.mg m x2 hx2
        rw [hl2] at hw
        have c5 : ∀ i, y3.introRun = some i → w.cp = some i := by
          intro i hi
          rcases c4 with e | ⟨-, e⟩
          · rw [hwc, ← b1, ← e]; exact hi
          · rw [e] at hi; cases hi
        refine ⟨d3.setOut hw hwi (fun y hy => ?_) hwm (I.cps I2) (I.Mi I2) rt.rlen, fun _ y i hy _ hi => ?_⟩
        · rw [hy3] at hy; cases hy
          exact ⟨by rw [c3, al2]; exact hal x hx, c5⟩
        · have hy : (UState.setMgr _ m _).mgrs[m]? = some y := hy
          rw [mgr_set, hy3] at hy; simp at hy; subst hy
          exact ⟨_, w, hw, c5 i hi⟩

theorem D.stopAnim {u : UState F} {X Z : Option Nat} (h : D C u X Z) (cps : Cps u) (mi : Mi u) (iid : Nat) : D C (stopAnim u iid) X Z ∧ Sp u (stopAnim u iid) := by
  unfold Pkg13Transitions05.stopAnim
  split
  · rename_i r hr
    have s : Sp u { MotionU.abortRun u r with anims := u.anims.filter (·.1 != iid) } := by
      have s := Sp.abort u r
      exact ⟨s.len, s.rf, s.mb, s.mf, fun d hd => (List.mem_filter.mp hd).1, s.fl⟩
    have nm : ∀ c, New u { MotionU.abortRun u r with anims := u.anims.filter (·.1 != iid) } c → ∃ w, u.runs[c]? = some w ∧ w.mgr = none := by
      intro c hc
      have e : c = r := new_abort (u := u) (r := r) (c := c) hc
      subst e
      obtain ⟨w, w', hw, -⟩ := hc
      exact ⟨w, hw, h.d _ (lookup_mem hr) w hw⟩
    refine ⟨h.step s (fun c w' hc hw' _ q z' a hz' _ hzc _ _ => ?_) (fun c w' hc hw' _ k y' hk _ _ _ _ _ => ?_) (fun c hc k y' hy' hi _ _ => ?_)
      (fun k y y' h1 h2 h3 h4 => ?_) (fun k y y' i z h1 h2 h3 h4 _ => ?_) cps, s⟩
    · exfalso
      obtain ⟨w, hw, a1⟩ := nm c hc
      obtain ⟨z, hz, hid, -⟩ := s.back hz'
      obtain ⟨-, w2, hw2, a2, a3, -⟩ := cps q z c hz (hid.2.2.2.2.1 ▸ hzc)
      rw [hw] at hw2; cases hw2
      rw [← a2, a1] at a3; cases a3
    · exfalso
      obtain ⟨w, hw, a1⟩ := nm c hc
      obtain ⟨w2, hw2, hid, -⟩ := s.back hw'
      rw [hw] at hw2; cases hw2
      rw [hid.2.1, a1] at hk; cases hk
    · exfalso
      obtain ⟨w, hw, a1⟩ := nm c hc
      have hy' : u.mgrs[k]? = some y' := hy'
      obtain ⟨w2, hw2, a2, -⟩ := mi k y' c hy' hi
      rw [hw] at hw2; cases hw2; rw [a1] at a2; cases a2
    · have h2 : u.mgrs[k]? = some y' := h2
      rw [h1] at h2; cases h2; rw [h3] at h4; cases h4
    · have h2 : u.mgrs[k]? = some y' := h2
      rw [h1] at h2; cases h2; rw [h3] at h4; cases h4
  · exact ⟨h, .refl u⟩

/-- **ApplyAnimation keeps the invariant** (sec-applyanimation). -/
theorem D.animate {S : St F} (h : Ok7 C S) (iid a f t : Nat) : D C (applyAnimation C S iid a f t).u none none := by
  unfold applyAnimation
  dsimp only
  obtain ⟨d1, s1⟩ := h.d.stopAnim (I.cps h.i) (I.Mi h.i) iid
  have q1 := (dz_anim (C := C) S.u iid (fun _ => False) S.log S.tasks none ⟨h.v, I.cps h.i, I.Mi h.i, I.Mo h.i⟩).2.1
  split
  · exact d1
  · have I1 := h.quiet q1
    have an1 : ∀ d ∈ (Pkg13Transitions05.stopAnim S.u iid).anims, ∃ w, (Pkg13Transitions05.stopAnim S.u iid).runs[d.2]? = some w ∧ w.intro = true := by
      intro d hd
      obtain ⟨w, hw, a⟩ := h.v.an d (s1.an d hd)
      obtain ⟨w', hw', hid, -⟩ := s1.rf _ w hw
      exact ⟨w', hw', hid.2.2.1.trans a⟩
    obtain ⟨d2, -⟩ := D.runTransition (S := { S with u := Pkg13Transitions05.stopAnim S.u iid }) I1 d1 an1 iid none a false true none none (fun _ h => by cases h)
      (fun _ h => by cases h) (fun h => by cases h) (fun k hk => by cases hk)
    have rt := rt_of (S := { S with u := Pkg13Transitions05.stopAnim S.u iid }) I1 (nn_of q1 h.v.nn) iid none a false true none none (fun _ => rfl) (fun _ h => by cases h)
    obtain ⟨w, hw, hwm, hwi, -⟩ := rt.nr
    have d3 := d2.dropX (fun x hx => by rw [hw] at hx; cases hx; exact ⟨hwi, hwm⟩)
    refine ⟨d3.a, d3.b, d3.c, fun d hd x hx => ?_, d3.o, d3.g, d3.h, d3.k, d3.l, d3.p, d3.q⟩
    rcases List.mem_append.mp hd with hd | hd
    · exact d3.d d (List.mem_filter.mp hd).1 x hx
    · rw [List.mem_singleton.mp hd] at hx
      rw [hw] at hx; cases hx; exact hwm

/-! ## The microtasks -/

theorem D.doTask {S : St F} {t : Task} {l : List Task} (hI : I C S (t :: (l ++ S.tasks)) none) (v : V C S.u S.log (t :: (l ++ S.tasks)) none none)
    (h : D C S.u none none) : D C (doTask C S t).u none none := by
  obtain ⟨x, hx, hd, -, -⟩ := hI.ts t (by simp)
  unfold Pkg13Transitions05.doTask
  simp only [UState.run?, hx]
  split
  · exact h
  · rename_i hab
    have hab : x.aborted = false := by simpa using hab
    have hp : ∃ a, x.phase = .wait a := by
      rcases hd with h | h
      · rw [hab] at h; cases h
      · exact h.1
    split
    · rename_i r
      have q := Qu.deact S.u x.cp
      have d1 := h.deact (I.cps hI) x.cp
      have hcr : x.cp ≠ some r := fun e => absurd (I.cps hI r x r hx e).1 (Nat.lt_irrefl r)
      have hx1 : (deactCp S.u x.cp).runs[r]? = some x := by
        cases hc : x.cp with
        | none => exact hx
        | some c =>
          rw [hc] at hcr
          show (UState.setRun _ _ _).runs[r]? = _
          rw [run_set]
          split
          · rename_i e; exact absurd (by rw [e]) hcr
          · exact hx
      have hm : (deactCp S.u x.cp).mgrs = S.u.mgrs := by cases x.cp <;> rfl
      refine d1.launch (S := { S with u := deactCp S.u x.cp }) (q.cps (I.cps hI)) (q.mi (I.Mi hI)) hx1 hp hab (fun hac hin m y i hm' hy hi => .inl ?_)
      obtain ⟨a, hp⟩ := hp
      obtain ⟨y', hy', e⟩ := v.n r x m hx hin hm' hab hac (by rw [hp]; simp) (by simp)
      have hy : (deactCp S.u x.cp).mgrs[m]? = some y := hy
      rw [hm, hy'] at hy; cases hy
      rw [hi] at e; cases e; rfl
    · split
      · exact h.setRun (I.cps hI) _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun _ => rfl) (fun _ => rfl)
      · exact h

/-! ## Destruction -/

/-- A destruction keeps the invariant. -/
def DD (C : Ctx F) (u u' : UState F) : Prop := Sp u u' ∧ (D C u none none → Cps u → Mi u → Mo u → D C u' none none)

theorem DD.trans {u1 u2 u3 : UState F} (h1 : DD C u1 u2) (h2 : DD C u2 u3) : DD C u1 u3 :=
  ⟨h1.1.trans h2.1, fun d c m o => h2.2 (h1.2 d c m o) (h1.1.cps c) (h1.1.mi m) (h1.1.mo o)⟩

theorem DD.of_eq {u u' : UState F} (h1 : u'.runs = u.runs) (h2 : u'.mgrs = u.mgrs) (h3 : u'.anims = u.anims)
    (h4 : u'.failed = false → u.failed = false) : DD C u u' := ⟨.of_eq h1 h2 h3 h4, fun d c _ _ => d.of_eq h1 h2 h3 h4 c⟩

theorem DD.refl (u : UState F) : DD C u u := .of_eq rfl rfl rfl id

/-- **StopTransitions keeps the invariant** (sec-stoptransitions). -/
theorem dd_stop (u : UState F) (m : Nat) : DD C u ((match u.mgr? m with
    | some x => MotionU.abortOpt (MotionU.abortOpt u x.introRun) x.outroRun
    | none => u).setMgr m (fun x => { x with alive := false })) := by
  cases hy : u.mgr? m with
  | none =>
    have hy : u.mgrs[m]? = none := hy
    refine .of_eq rfl ?_ rfl id
    apply List.ext_getElem?
    intro k
    dsimp only
    rw [mgr_set]
    split
    · rename_i e; subst e; rw [hy]; rfl
    · rfl
  | some y =>
    have hy : u.mgrs[m]? = some y := hy
    dsimp only
    have s1 := (Sp.abortOpt u y.introRun).trans (.abortOpt _ y.outroRun)
    have m1 : (MotionU.abortOpt (MotionU.abortOpt u y.introRun) y.outroRun).mgrs = u.mgrs := by cases y.introRun <;> cases y.outroRun <;> rfl
    have n1 : ∀ c, New u (MotionU.abortOpt (MotionU.abortOpt u y.introRun) y.outroRun) c → y.introRun = some c ∨ y.outroRun = some c := by
      intro c hc
      exact (hc.split (.abortOpt u y.introRun)).imp new_abortOpt new_abortOpt
    have ab : ∀ c, (y.introRun = some c ∨ y.outroRun = some c) → ∀ w, (MotionU.abortOpt (MotionU.abortOpt u y.introRun) y.outroRun).runs[c]? = some w → w.aborted = true := by
      intro c hc w hw
      obtain ⟨v, hv, -, b⟩ := run_abortOpt _ y.outroRun c hw
      rcases hc with hc | hc
      · obtain ⟨v2, -, -, b2⟩ := run_abortOpt u y.introRun c hv
        obtain ⟨v3, hv3, hid, -⟩ := (Sp.abortOpt (MotionU.abortOpt u y.introRun) y.outroRun).back hw
        rw [hv] at hv3; cases hv3
        exact hid.2.2.2.2.2.2 (b2 hc)
      · exact b hc
    generalize MotionU.abortOpt (MotionU.abortOpt u y.introRun) y.outroRun = u1 at s1 m1 n1 ab
    have s := s1.trans (.setMgr u1 m (fun x => { x with alive := false }) (fun _ => ⟨rfl, rfl, .inl rfl, (fun h => by cases h)⟩))
    have mg : ∀ k y', (u1.setMgr m (fun x => { x with alive := false })).mgrs[k]? = some y' → (m = k ∧ y' = { y with alive := false }) ∨ (m ≠ k ∧ u.mgrs[k]? = some y') := by
      intro k y' h
      rw [mgr_set, m1] at h
      split at h
      · rename_i e; subst e; rw [hy] at h; simp at h; exact .inl ⟨rfl, h.symm⟩
      · rename_i e; exact .inr ⟨e, h⟩
    refine ⟨s, fun d cps mi mo => ?_⟩
    have mo' : ∀ c w' , y.outroRun = some c → u1.runs[c]? = some w' → Mo u → w'.intro = false := by
      intro c w' hc hw' mo
      obtain ⟨w, hw, -, a⟩ := mo m y c hy hc
      obtain ⟨w2, hw2, hid, -⟩ := s1.rf c w hw
      rw [hw'] at hw2; cases hw2; exact hid.2.2.1.trans a
    refine d.step s (fun c w' hc hw' hin q z' a hz' hzi hzc _ hza => ?_) (fun c w' hc hw' hin k y' hk hy' _ hal _ _ => ?_)
      (fun c hc k y' hy' hi hal _ => ?_) (fun k y0 y' h1 h2 h3 h4 i w hi hw => ?_) (fun k y0 y' i z h1 h2 h3 h4 _ => ?_) cps
    · exfalso
      have hw' : u1.runs[c]? = some w' := hw'
      have hz' : u1.runs[q]? = some z' := hz'
      obtain ⟨z, hz, hid, -⟩ := s1.back hz'
      have ho : y.outroRun = some q := by
        rcases n1 c hc with e | e
        · exact d.c m y c q z hy e hz (hid.2.2.1 ▸ hzi) (hid.2.2.2.2.1 ▸ hzc) (by simp)
        · rw [mo' c w' e hw' mo] at hin; cases hin
      rw [ab q (.inr ho) z' hz'] at hza; cases hza
    · exfalso
      have hw' : u1.runs[c]? = some w' := hw'
      have hm : ∃ w, u.runs[c]? = some w ∧ w.mgr = some m := by
        rcases n1 c hc with e | e
        · obtain ⟨w, hw, a, -⟩ := mi m y c hy e; exact ⟨w, hw, a⟩
        · obtain ⟨w, hw, a, -⟩ := mo m y c hy e; exact ⟨w, hw, a⟩
      obtain ⟨w, hw, a⟩ := hm
      obtain ⟨w2, hw2, hid, -⟩ := s1.rf c w hw
      rw [hw'] at hw2; cases hw2
      rw [hid.2.1, a] at hk; cases hk
      rcases mg m y' hy' with ⟨-, e⟩ | ⟨e, -⟩
      · rw [e] at hal; cases hal
      · exact e rfl
    · exfalso
      rcases mg k y' hy' with ⟨-, e⟩ | ⟨e, hy0⟩
      · rw [e] at hal; cases hal
      · obtain ⟨w0, hw0, a0, b0⟩ := mi k y' c hy0 hi
        rcases n1 c hc with e' | e'
        · obtain ⟨w, hw, a, -⟩ := mi m y c hy e'
          rw [hw0] at hw; cases hw; rw [a0] at a; cases a; exact e rfl
        · obtain ⟨w, hw, a, b⟩ := mo m y c hy e'
          rw [hw0] at hw; cases hw; rw [b0] at b; cases b
    · rcases mg k y' h2 with ⟨-, e⟩ | ⟨-, hy0⟩
      · subst e; exact ab i hi w hw
      · rw [h1] at hy0; cases hy0; rw [h3] at h4; cases h4
    · rcases mg k y' h2 with ⟨e', e⟩ | ⟨-, hy0⟩
      · subst e e'; rw [hy] at h1; cases h1
        have h4 : y.introRun = none := h4
        rw [h3] at h4; cases h4
      · rw [h1] at hy0; cases hy0; rw [h3] at h4; cases h4

theorem dd_anim (u : UState F) (iid : Nat) : DD C u (stopAnim u iid) := by
  refine ⟨?_, fun d c m _ => (d.stopAnim c m iid).1⟩
  unfold stopAnim
  split
  · have s := Sp.abort u (by assumption)
    exact ⟨s.len, s.rf, s.mb, s.mf, fun d hd => (List.mem_filter.mp hd).1, s.fl⟩
  · exact .refl u

theorem dd_el (u : UState F) (view : List (Nat × Val)) (iid : Nat) (ms : List Nat) : DD C u (MotionU.destroyEl u view iid ms) := by
  rw [MotionU.Live.destroyEl_eq]
  have loop : ∀ (l : List Nat) (u : UState F), DD C u (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) u) := by
    intro l
    induction l with
    | nil => intro u; exact .refl u
    | cons m l ih => intro u; rw [List.foldl_cons]; exact (dd_stop u m).trans (ih _)
  refine (loop ms u).trans ?_
  generalize ms.foldl _ u = u1
  refine (dd_anim u1 iid).trans ?_
  show DD C (MotionU.Live.dAnim u1 iid) _
  generalize MotionU.Live.dAnim u1 iid = u2
  refine DD.trans (u2 := MotionU.Live.dTd u2 view iid) ?_ (.of_eq rfl rfl rfl id)
  unfold MotionU.Live.dTd; split
  · exact .of_eq rfl rfl rfl id
  · exact .refl _

mutual
theorem dd_L (view : List (Nat × Val)) : ∀ (l : List INode) (u : UState F), DD C u (MotionU.destroyL u view l)
  | [], u => by rw [MotionU.destroyL]; exact .refl u
  | .el iid ms kids :: rest, u => by
    rw [MotionU.destroyL]
    exact ((dd_el u view iid ms).trans (dd_L view kids _)).trans (dd_L view rest _)
  | .slot sc us :: rest, u => by
    rw [MotionU.destroyL]
    exact (dd_U view us u).trans (dd_L view rest _)
theorem dd_U (view : List (Nat × Val)) : ∀ (l : List IUnit) (u : UState F), DD C u (MotionU.destroyU u view l)
  | [], u => by rw [MotionU.destroyU]; exact .refl u
  | .mk k st g kids :: rest, u => by
    have e : MotionU.destroyU u view (.mk k st g kids :: rest) =
        MotionU.destroyU (MotionU.destroyL (Pkg13Transitions03.unlive u st) view kids) view rest := by
      cases st <;> simp [MotionU.destroyU, Pkg13Transitions03.unlive]
    rw [e]
    have h0 : DD C u (Pkg13Transitions03.unlive u st) := by
      cases st with
      | on => exact .refl u
      | leaving p => exact .of_eq rfl rfl rfl id
    exact (h0.trans (dd_L view kids _)).trans (dd_U view rest _)
end

mutual
theorem dd_sweepL : ∀ (l : List INode) (u : UState F), DD C u (MotionU.sweepL u l).1
  | [], u => by rw [MotionU.sweepL]; exact .refl u
  | .el iid ms kids :: rest, u => by
    rw [MotionU.sweepL]; exact (dd_sweepL kids u).trans (dd_sweepL rest _)
  | .slot sc us :: rest, u => by
    rw [MotionU.sweepL]; exact (dd_sweepU us us u).trans (dd_sweepL rest _)
theorem dd_sweepU : ∀ (l all : List IUnit) (u : UState F), DD C u (MotionU.sweepU u all l).1
  | [], all, u => by rw [MotionU.sweepU]; exact .refl u
  | .mk k st g kids :: rest, all, u => by
    rw [MotionU.sweepU]
    split
    · exact (dd_L _ kids u).trans (dd_sweepU rest all _)
    · exact (dd_sweepL kids u).trans (dd_sweepU rest all _)
end

/-- **The destruction of the finished units keeps the invariant** (sec-outros). -/
theorem dd_sweep (u : UState F) : DD C u (MotionU.sweep u) := by
  refine (dd_sweepL u.tree u).trans ?_
  exact .of_eq rfl rfl rfl id

theorem dd_failCheck (u : UState F) : DD C u (MotionU.failCheck u) := by
  unfold MotionU.failCheck
  split
  · exact (dd_L _ _ _).trans (.of_eq rfl rfl rfl id)
  · exact .refl u

end SvelteRender.Pkg13Transitions07
