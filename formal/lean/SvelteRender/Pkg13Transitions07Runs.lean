/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: which intro an outro replaces, and what aborts it
  (sec-runtransition, sec-startrun, sec-finishrun, sec-stoptransitions).

  `D C u X Z` adds to the invariants of `Pkg13Transitions05Inv.lean` and `Pkg13Transitions06Runs.lean`: the intro
  that an outro waits to replace is not aborted; an intro has one outro at most that replaces it, and while it is
  [[IntroRun]] that outro is [[OutroRun]]; an outro belongs to a directive with the direction out; an intro of an
  `in:` directive is aborted only when it has finished, was started again, or its content was destroyed; the runs that a
  destroyed manager holds are aborted. `X` is a run that is not yet [[OutroRun]] of its manager and `Z` a manager
  whose intro is being started again. `Sp u u'` is a step that adds no run.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Replace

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

/-! ## The invariant -/

/-- A run without delay and duration that has finished: an intro with a deferred configuration that finished in the
    flush that requested it and its outro (sec-runtransition step 2.b). -/
def Done (C : Ctx F) (w : URun F) : Prop := w.phase = .fin ∧ (C.cfg w.cfg).immediate = true

/-- The invariant (see the head of the file). -/
structure D (C : Ctx F) (u : UState F) (X Z : Option Nat) : Prop where
  /-- The intro that an outro waits to replace is not aborted. -/
  a : ∀ (r : Nat) (x : URun F) (a : F) (c : Nat) (w : URun F), u.runs[r]? = some x → x.phase = .wait a → x.aborted = false →
    x.intro = false → x.cp = some c → u.runs[c]? = some w → w.aborted = false ∨ Done C w
  /-- One outro at most replaces an intro. -/
  b : ∀ (r r' : Nat) (x x' : URun F) (c : Nat), u.runs[r]? = some x → u.runs[r']? = some x' → x.intro = false → x'.intro = false →
    x.cp = some c → x'.cp = some c → r = r'
  /-- The outro that replaces [[IntroRun]] is [[OutroRun]]. -/
  c : ∀ (m : Nat) (y : UMgr) (i r : Nat) (x : URun F), u.mgrs[m]? = some y → y.introRun = some i → u.runs[r]? = some x →
    x.intro = false → x.cp = some i → X ≠ some r → y.outroRun = some r
  /-- The run of an animation has no manager. -/
  d : ∀ d ∈ u.anims, ∀ w, u.runs[d.2]? = some w → w.mgr = none
  /-- The manager of a run exists, and the one of an outro has the direction out. -/
  o : ∀ (r : Nat) (x : URun F) (m : Nat), u.runs[r]? = some x → x.mgr = some m →
    ∃ y, u.mgrs[m]? = some y ∧ (x.intro = false → y.dir.isOut = true)
  /-- Why an intro of an `in:` directive is aborted. -/
  g : ∀ (r : Nat) (x : URun F) (m : Nat) (y : UMgr), u.runs[r]? = some x → x.intro = true → x.mgr = some m → u.mgrs[m]? = some y →
    y.dir.isOut = false → y.alive = true → u.failed = false → x.aborted = true → Z ≠ some m →
    x.phase = .fin ∨ ∃ r' x', r < r' ∧ u.runs[r']? = some x' ∧ x'.mgr = some m
  /-- The runs that a destroyed manager holds are aborted. -/
  h : ∀ (m : Nat) (y : UMgr) (i : Nat) (w : URun F), u.mgrs[m]? = some y → y.alive = false → (y.introRun = some i ∨ y.outroRun = some i) →
    u.runs[i]? = some w → w.aborted = true
  /-- [[IntroRun]] is not aborted while no outro replaces it. -/
  k : ∀ (m : Nat) (y : UMgr) (i : Nat) (w : URun F), u.mgrs[m]? = some y → y.alive = true → y.dir.isOut = true → y.introRun = some i →
    u.runs[i]? = some w → w.aborted = false ∨ Done C w ∨ ∃ (q : Nat) (x : URun F), u.runs[q]? = some x ∧ x.cp = some i
  /-- The last intro of a manager is [[IntroRun]] until it has finished. -/
  l : ∀ (i : Nat) (x : URun F) (m : Nat) (y : UMgr), u.runs[i]? = some x → x.intro = true → x.mgr = some m → u.mgrs[m]? = some y → X ≠ some i →
    y.introRun = some i ∨ x.phase = .fin ∨ ∃ (j : Nat) (x' : URun F), i < j ∧ u.runs[j]? = some x' ∧ x'.intro = true ∧ x'.mgr = some m
  /-- [[OutroRun]] is the last outro of a manager. -/
  p : ∀ (i : Nat) (x : URun F) (m : Nat) (y : UMgr), u.runs[i]? = some x → x.intro = false → x.mgr = some m → u.mgrs[m]? = some y → X ≠ some i →
    ∃ o, y.outroRun = some o ∧ i ≤ o
  /-- An intro that is requested after [[OutroRun]] replaces it. -/
  q : ∀ (i : Nat) (x : URun F) (m : Nat) (y : UMgr) (o : Nat), u.runs[i]? = some x → x.intro = true → x.mgr = some m → u.mgrs[m]? = some y →
    y.outroRun = some o → o < i → X ≠ some i → x.cp = some o

/-! ## Steps that add no run -/

/-- A step that adds no run and gives no manager a run (see the head of the file). -/
structure Sp (u u' : UState F) : Prop where
  len : u'.runs.length = u.runs.length
  rf : ∀ (i : Nat) (x : URun F), u.runs[i]? = some x → ∃ x', u'.runs[i]? = some x' ∧ Idn x x' ∧
    (x'.phase = x.phase ∨ ((∀ a, x'.phase ≠ .wait a) ∧ x.phase ≠ .fin ∧ x.aborted = false))
  mb : ∀ (m : Nat) (y' : UMgr), u'.mgrs[m]? = some y' → (∃ y, u.mgrs[m]? = some y ∧ y'.dir = y.dir ∧ y'.outroRun = y.outroRun ∧
    (y'.introRun = y.introRun ∨ y'.introRun = none) ∧ (y'.alive = true → y.alive = true)) ∨
    (u.mgrs[m]? = none ∧ y'.introRun = none ∧ y'.outroRun = none)
  mf : ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → ∃ y', u'.mgrs[m]? = some y' ∧ y'.dir = y.dir
  an : ∀ d ∈ u'.anims, d ∈ u.anims
  fl : u'.failed = false → u.failed = false

theorem Sp.back {u u' : UState F} (s : Sp u u') {i : Nat} {x' : URun F} (hx : u'.runs[i]? = some x') :
    ∃ x, u.runs[i]? = some x ∧ Idn x x' ∧
      (x'.phase = x.phase ∨ ((∀ a, x'.phase ≠ .wait a) ∧ x.phase ≠ .fin ∧ x.aborted = false)) := by
  have hi : i < u.runs.length := by rw [← s.len]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨x0, a, b, c⟩ := s.rf i _ (List.getElem?_eq_getElem hi)
  rw [hx] at a; cases a
  exact ⟨_, List.getElem?_eq_getElem hi, b, c⟩

theorem Sp.of_eq {u u' : UState F} (h1 : u'.runs = u.runs) (h2 : u'.mgrs = u.mgrs) (h3 : u'.anims = u.anims)
    (h4 : u'.failed = false → u.failed = false) : Sp u u' :=
  ⟨by rw [h1], fun i x h => ⟨x, by rw [h1]; exact h, .refl x, .inl rfl⟩,
    fun m y h => .inl ⟨y, by rw [← h2]; exact h, rfl, rfl, .inl rfl, id⟩, fun m y h => ⟨y, by rw [h2]; exact h, rfl⟩,
    fun d h => by rw [← h3]; exact h, h4⟩

theorem Sp.refl (u : UState F) : Sp u u := .of_eq rfl rfl rfl id

theorem Idn.unab {x x' : URun F} (h : Idn x x') (ha : x'.aborted = false) : x.aborted = false := by
  cases hx : x.aborted with
  | false => rfl
  | true => rw [h.2.2.2.2.2.2 hx] at ha; cases ha

theorem Sp.trans {u1 u2 u3 : UState F} (h1 : Sp u1 u2) (h2 : Sp u2 u3) : Sp u1 u3 := by
  refine ⟨h2.len.trans h1.len, fun i x h => ?_, fun m y3 h => ?_, fun m y h => ?_, fun d h => h1.an d (h2.an d h), fun h => h1.fl (h2.fl h)⟩
  · obtain ⟨x2, e2, a, p⟩ := h1.rf i x h
    obtain ⟨x3, e3, a', p'⟩ := h2.rf i x2 e2
    refine ⟨x3, e3, a.trans a', ?_⟩
    rcases p with p | ⟨p1, p2, p3⟩ <;> rcases p' with q | ⟨q1, q2, q3⟩
    · exact .inl (q.trans p)
    · exact .inr ⟨q1, by rw [← p]; exact q2, Idn.unab a q3⟩
    · exact .inr ⟨by rw [q]; exact p1, p2, p3⟩
    · exact .inr ⟨q1, p2, p3⟩
  · rcases h2.mb m y3 h with ⟨y2, e2, a, b, c, d⟩ | ⟨e2, b, c⟩
    · rcases h1.mb m y2 e2 with ⟨y1, e1, a', b', c', d'⟩ | ⟨e1, b', c'⟩
      · refine .inl ⟨y1, e1, a.trans a', b.trans b', ?_, fun h => d' (d h)⟩
        rcases c with c | c
        · rw [c]; exact c'
        · exact .inr c
      · refine .inr ⟨e1, ?_, b.trans c'⟩
        rcases c with c | c
        · exact c.trans b'
        · exact c
    · refine .inr ⟨?_, b, c⟩
      cases h1' : u1.mgrs[m]? with
      | none => rfl
      | some y => obtain ⟨y', e, -⟩ := h1.mf m y h1'; rw [e2] at e; cases e
  · obtain ⟨y2, e2, a⟩ := h1.mf m y h
    obtain ⟨y3, e3, b⟩ := h2.mf m y2 e2
    exact ⟨y3, e3, b.trans a⟩

theorem Sp.setRun (u : UState F) (r : Nat) (f : URun F → URun F) (hf : ∀ x, Idn x (f x))
    (hp : ∀ x, u.runs[r]? = some x → (f x).phase = x.phase ∨ ((∀ a, (f x).phase ≠ .wait a) ∧ x.phase ≠ .fin ∧ x.aborted = false)) :
    Sp u (u.setRun r f) := by
  refine ⟨by simp [UState.setRun], fun i x h => ?_, fun m y h => .inl ⟨y, h, rfl, rfl, .inl rfl, id⟩, fun m y h => ⟨y, h, rfl⟩, fun _ h => h, id⟩
  rw [run_set, h]
  split
  · rename_i e; subst e; exact ⟨_, rfl, hf x, hp x h⟩
  · exact ⟨_, rfl, .refl x, .inl rfl⟩

theorem Sp.abort (u : UState F) (r : Nat) : Sp u (MotionU.abortRun u r) :=
  .setRun u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl⟩) (fun _ _ => .inl rfl)

theorem Sp.abortOpt (u : UState F) (o : Option Nat) : Sp u (MotionU.abortOpt u o) := by
  cases o with
  | none => exact .refl u
  | some r => exact .abort u r

theorem Sp.deact (u : UState F) (o : Option Nat) : Sp u (deactCp u o) := by
  cases o with
  | none => exact .refl u
  | some r => exact .setRun u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), id⟩) (fun _ _ => .inl rfl)

theorem Sp.setMgr (u : UState F) (m : Nat) (f : UMgr → UMgr) (hf : ∀ y, (f y).dir = y.dir ∧ (f y).outroRun = y.outroRun ∧
    ((f y).introRun = y.introRun ∨ (f y).introRun = none) ∧ ((f y).alive = true → y.alive = true)) : Sp u (u.setMgr m f) := by
  refine ⟨rfl, fun i x h => ⟨x, h, .refl x, .inl rfl⟩, fun k y' h => ?_, fun k y h => ?_, fun _ h => h, id⟩
  · rw [mgr_set] at h
    left
    split at h
    · cases hy : u.mgrs[k]? with
      | none => rw [hy] at h; cases h
      | some y => rw [hy] at h; simp at h; subst h; exact ⟨y, rfl, hf y⟩
    · exact ⟨y', h, rfl, rfl, .inl rfl, id⟩
  · rw [mgr_set, h]
    split
    · exact ⟨_, rfl, (hf y).1⟩
    · exact ⟨_, rfl, rfl⟩

theorem Sp.decr (u : UState F) (p : Nat) : Sp u (MotionU.decr u p) := by
  refine .of_eq (MotionU.Live.decr_runs u p) (MotionU.Rows091321.decr_mgrs u p) ?_ ?_
  all_goals unfold MotionU.decr; repeat' split
  all_goals first | rfl | exact id

theorem Sp.getConfig (C : Ctx F) (u : UState F) (m : Nat) : Sp u (MotionU.getConfig C.u u m).1 := by
  unfold MotionU.getConfig
  split
  · exact .refl _
  · split
    · exact .refl _
    · dsimp only
      split
      · exact .of_eq rfl rfl rfl id
      · show Sp u (UState.setMgr _ _ _)
        refine Sp.trans (u2 := u.addLog _ _) (.of_eq rfl rfl rfl id) (Sp.setMgr _ _ _ (fun _ => ⟨rfl, rfl, .inl rfl, id⟩))

theorem Sp.cps {u u' : UState F} (s : Sp u u') (h : Cps u) : Cps u' := by
  intro r x' c hx' hc
  obtain ⟨x, hx, hi, -⟩ := s.back hx'
  obtain ⟨a, w, hw, b, d, e⟩ := h r x c hx (hi.2.2.2.2.1 ▸ hc)
  obtain ⟨w', hw', hi', -⟩ := s.rf c w hw
  exact ⟨a, w', hw', by rw [hi'.2.1, b, hi.2.1], by rw [hi.2.1]; exact d, by rw [hi'.2.2.1, e, hi.2.2.1]⟩

theorem Sp.mi {u u' : UState F} (s : Sp u u') (h : Mi u) : Mi u' := by
  intro m y' i hy' hi
  rcases s.mb m y' hy' with ⟨y, hy, -, -, a, -⟩ | ⟨-, a, -⟩
  · rcases a with a | a
    · obtain ⟨w, hw, b, c⟩ := h m y i hy (a ▸ hi)
      obtain ⟨w', hw', hid, -⟩ := s.rf i w hw
      exact ⟨w', hw', hid.2.1.trans b, hid.2.2.1.trans c⟩
    · rw [a] at hi; cases hi
  · rw [a] at hi; cases hi

theorem Sp.mo {u u' : UState F} (s : Sp u u') (h : Mo u) : Mo u' := by
  intro m y' i hy' hi
  rcases s.mb m y' hy' with ⟨y, hy, -, a, -⟩ | ⟨-, -, a⟩
  · obtain ⟨w, hw, b, c⟩ := h m y i hy (a ▸ hi)
    obtain ⟨w', hw', hid, -⟩ := s.rf i w hw
    exact ⟨w', hw', hid.2.1.trans b, hid.2.2.1.trans c⟩
  · rw [a] at hi; cases hi

/-! ## The invariant after a step -/

variable {C : Ctx F}

/-- The runs that a step aborts. -/
def New (u u' : UState F) (c : Nat) : Prop := ∃ w w', u.runs[c]? = some w ∧ u'.runs[c]? = some w' ∧ w.aborted = false ∧ w'.aborted = true

/-- **A step that adds no run keeps the invariant** under conditions on the intros that it aborts (`ha`: no outro waits to
    replace them; `hg`: for an `in:` directive; `hk`: they are not [[IntroRun]] of a manager that exists, unless an outro replaces
    them) and on the managers that it destroys (`hh`). -/
theorem D.step {u u' : UState F} {X Z : Option Nat} (h : D C u X Z) (s : Sp u u')
    (ha : ∀ c w', New u u' c → u'.runs[c]? = some w' → w'.intro = true → ∀ (r : Nat) (x' : URun F) (a : F), u'.runs[r]? = some x' →
      x'.intro = false → x'.cp = some c → x'.phase = .wait a → x'.aborted = false → Done C w')
    (hg : ∀ c w', New u u' c → u'.runs[c]? = some w' → w'.intro = true → ∀ (m : Nat) (y' : UMgr), w'.mgr = some m → u'.mgrs[m]? = some y' →
      y'.dir.isOut = false → y'.alive = true → u'.failed = false → Z ≠ some m →
      w'.phase = .fin ∨ ∃ r' x', c < r' ∧ u'.runs[r']? = some x' ∧ x'.mgr = some m)
    (hk : ∀ c, New u u' c → ∀ (m : Nat) (y' : UMgr), u'.mgrs[m]? = some y' → y'.introRun = some c → y'.alive = true → y'.dir.isOut = true →
      ∃ (q : Nat) (x : URun F), u'.runs[q]? = some x ∧ x.cp = some c)
    (hh : ∀ (m : Nat) (y y' : UMgr), u.mgrs[m]? = some y → u'.mgrs[m]? = some y' → y.alive = true → y'.alive = false →
      ∀ i w, (y'.introRun = some i ∨ y'.outroRun = some i) → u'.runs[i]? = some w → w.aborted = true)
    (hl : ∀ (m : Nat) (y y' : UMgr) (i : Nat) (x' : URun F), u.mgrs[m]? = some y → u'.mgrs[m]? = some y' → y.introRun = some i → y'.introRun = none →
      u'.runs[i]? = some x' → x'.phase = .fin ∨ ∃ (j : Nat) (z : URun F), i < j ∧ u'.runs[j]? = some z ∧ z.intro = true ∧ z.mgr = some m) (cps : Cps u) : D C u' X Z := by
  have new : ∀ {c : Nat} {w w' : URun F}, u.runs[c]? = some w → u'.runs[c]? = some w' → w'.aborted = true → w.aborted = true ∨ New u u' c := by
    intro c w w' h1 h2 h3
    cases hw : w.aborted with
    | true => exact .inl rfl
    | false => exact .inr ⟨w, w', h1, h2, hw, h3⟩
  have done : ∀ {w w' : URun F}, Idn w w' → (w'.phase = w.phase ∨ ((∀ a, w'.phase ≠ .wait a) ∧ w.phase ≠ .fin ∧ w.aborted = false)) → Done C w → Done C w' := by
    intro w w' hi hp hd
    refine ⟨?_, by rw [hi.2.2.2.1]; exact hd.2⟩
    rcases hp with hp | ⟨-, hp, -⟩
    · exact hp.trans hd.1
    · exact absurd hd.1 hp
  constructor
  · intro r x' a c w' hx' hp hab hi hc hw'
    obtain ⟨x, hx, hid, hph⟩ := s.back hx'
    obtain ⟨w, hw, hiw, hpw⟩ := s.back hw'
    have hp0 : x.phase = .wait a := by
      rcases hph with e | ⟨e, -⟩
      · rw [← e]; exact hp
      · exact absurd hp (e a)
    have hi0 : x.intro = false := hid.2.2.1 ▸ hi
    have hc0 : x.cp = some c := hid.2.2.2.2.1 ▸ hc
    have h0 := h.a r x a c w hx hp0 (Idn.unab hid hab) hi0 hc0 hw
    cases hwa : w'.aborted with
    | false => exact .inl rfl
    | true =>
      right
      rcases h0 with h0 | h0
      · refine ha c w' ⟨w, w', hw, hw', h0, hwa⟩ hw' ?_ r x' a hx' hi hc hp hab
        obtain ⟨-, w0, e, -, -, e1⟩ := cps r x c hx hc0
        rw [hw] at e; cases e
        rw [hiw.2.2.1, e1, hi0]; rfl
      · exact done hiw hpw h0
  · intro r r' x x' c hx hx' hi hi' hc hc'
    obtain ⟨x0, hx0, hid, -⟩ := s.back hx
    obtain ⟨x0', hx0', hid', -⟩ := s.back hx'
    exact h.b r r' x0 x0' c hx0 hx0' (hid.2.2.1 ▸ hi) (hid'.2.2.1 ▸ hi') (hid.2.2.2.2.1 ▸ hc) (hid'.2.2.2.2.1 ▸ hc')
  · intro m y' i r x hy' hi hx hin hc hX
    obtain ⟨x0, hx0, hid, -⟩ := s.back hx
    rcases s.mb m y' hy' with ⟨y, hy, -, a, b, -⟩ | ⟨-, b, -⟩
    · rcases b with b | b
      · rw [a]; exact h.c m y i r x0 hy (b ▸ hi) hx0 (hid.2.2.1 ▸ hin) (hid.2.2.2.2.1 ▸ hc) hX
      · rw [b] at hi; cases hi
    · rw [b] at hi; cases hi
  · intro d hd w' hw'
    obtain ⟨w, hw, hid, -⟩ := s.back hw'
    rw [hid.2.1]; exact h.d d (s.an d hd) w hw
  · intro r x' m hx' hm
    obtain ⟨x, hx, hid, -⟩ := s.back hx'
    obtain ⟨y, hy, b⟩ := h.o r x m hx (hid.2.1 ▸ hm)
    obtain ⟨y', hy', e⟩ := s.mf m y hy
    exact ⟨y', hy', fun hi => by rw [e]; exact b (hid.2.2.1 ▸ hi)⟩
  · intro r x' m y' hx' hi hm hy' ho hal hf hab hZ
    obtain ⟨x, hx, hid, hph⟩ := s.back hx'
    rcases new hx hx' hab with h1 | h1
    · obtain ⟨y, hy, -⟩ := h.o r x m hx (hid.2.1 ▸ hm)
      rcases s.mb m y' hy' with ⟨y1, hy1, b1, -, -, b2⟩ | ⟨e, -⟩
      · rcases h.g r x m y1 hx (hid.2.2.1 ▸ hi) (hid.2.1 ▸ hm) hy1 (b1 ▸ ho) (b2 hal) (s.fl hf) h1 hZ with h2 | ⟨r', w, h2, h3, h4⟩
        · rcases hph with e | ⟨-, e, -⟩
          · exact .inl (e.trans h2)
          · exact absurd h2 e
        · obtain ⟨w', hw', hiw, -⟩ := s.rf r' w h3
          exact .inr ⟨r', w', h2, hw', hiw.2.1.trans h4⟩
      · rw [hy] at e; cases e
    · exact hg r x' h1 hx' hi m y' hm hy' ho hal hf hZ
  · intro m y' i w' hy' hal hi hw'
    obtain ⟨w, hw, hiw, -⟩ := s.back hw'
    rcases s.mb m y' hy' with ⟨y, hy, -, b1, b2, b3⟩ | ⟨-, b1, b2⟩
    · cases ha' : y.alive with
      | true => exact hh m y y' hy hy' ha' hal i w' hi hw'
      | false =>
        refine hiw.2.2.2.2.2.2 (h.h m y i w hy ha' ?_ hw)
        rcases hi with hi | hi
        · rcases b2 with b2 | b2
          · exact .inl (b2 ▸ hi)
          · rw [b2] at hi; cases hi
        · exact .inr (b1 ▸ hi)
    · rcases hi with hi | hi
      · rw [b1] at hi; cases hi
      · rw [b2] at hi; cases hi
  · intro m y' i w' hy' hal ho hi hw'
    obtain ⟨w, hw, hiw, hpw⟩ := s.back hw'
    rcases s.mb m y' hy' with ⟨y, hy, b0, b1, b2, b3⟩ | ⟨-, b1, b2⟩
    · rcases b2 with b2 | b2
      · cases hwa : w'.aborted with
        | false => exact .inl rfl
        | true =>
          right
          rcases h.k m y i w hy (b3 hal) (b0 ▸ ho) (b2 ▸ hi) hw with h1 | h1 | ⟨q, x, h1, h2⟩
          · exact .inr (hk i ⟨w, w', hw, hw', h1, hwa⟩ m y' hy' hi hal ho)
          · exact .inl (done hiw hpw h1)
          · obtain ⟨x', hx', hid, -⟩ := s.rf q x h1
            exact .inr ⟨q, x', hx', hid.2.2.2.2.1.trans h2⟩
      · rw [b2] at hi; cases hi
    · rw [b1] at hi; cases hi
  · intro i x' m y' hx' hi hm hy' hX
    obtain ⟨x, hx, hid, hph⟩ := s.back hx'
    obtain ⟨y, hy, -⟩ := h.o i x m hx (hid.2.1 ▸ hm)
    rcases h.l i x m y hx (hid.2.2.1 ▸ hi) (hid.2.1 ▸ hm) hy hX with h1 | h1 | ⟨j, z, h1, h2, h3, h4⟩
    · rcases s.mb m y' hy' with ⟨y1, hy1, -, -, c, -⟩ | ⟨e, -⟩
      · rw [hy] at hy1; cases hy1
        rcases c with c | c
        · exact .inl (c.trans h1)
        · exact .inr (hl m y y' i x' hy hy' h1 c hx')
      · rw [hy] at e; cases e
    · right; left
      rcases hph with e | ⟨-, e, -⟩
      · exact e.trans h1
      · exact absurd h1 e
    · obtain ⟨z', hz', hiz, -⟩ := s.rf j z h2
      exact .inr (.inr ⟨j, z', h1, hz', hiz.2.2.1.trans h3, hiz.2.1.trans h4⟩)
  · intro i x' m y' hx' hi hm hy' hX
    obtain ⟨x, hx, hid, -⟩ := s.back hx'
    obtain ⟨y, hy, -⟩ := h.o i x m hx (hid.2.1 ▸ hm)
    obtain ⟨o, h1, h2⟩ := h.p i x m y hx (hid.2.2.1 ▸ hi) (hid.2.1 ▸ hm) hy hX
    rcases s.mb m y' hy' with ⟨y1, hy1, -, c, -⟩ | ⟨e, -⟩
    · rw [hy] at hy1; cases hy1; exact ⟨o, c.trans h1, h2⟩
    · rw [hy] at e; cases e
  · intro i x' m y' o hx' hi hm hy' ho hl hX
    obtain ⟨x, hx, hid, -⟩ := s.back hx'
    rcases s.mb m y' hy' with ⟨y1, hy1, -, c, -⟩ | ⟨-, -, e⟩
    · exact hid.2.2.2.2.1.trans (h.q i x m y1 o hx (hid.2.2.1 ▸ hi) (hid.2.1 ▸ hm) hy1 (c ▸ ho) hl hX)
    · rw [e] at ho; cases ho

/-- A step that aborts nothing and destroys no manager. -/
theorem D.same {u u' : UState F} {X Z : Option Nat} (h : D C u X Z) (s : Sp u u') (cps : Cps u) (hn : ∀ c, ¬ New u u' c)
    (hal : ∀ (m : Nat) (y y' : UMgr), u.mgrs[m]? = some y → u'.mgrs[m]? = some y' → y.alive = true → y'.alive = true)
    (hin : ∀ (m : Nat) (y y' : UMgr), u.mgrs[m]? = some y → u'.mgrs[m]? = some y' → y'.introRun = y.introRun) : D C u' X Z :=
  h.step s (fun c _ h => absurd h (hn c)) (fun c _ h => absurd h (hn c)) (fun c h => absurd h (hn c))
    (fun m y y' h1 h2 h3 h4 => by rw [hal m y y' h1 h2 h3] at h4; cases h4)
    (fun m y y' i _ h1 h2 h3 h4 _ => by rw [hin m y y' h1 h2, h3] at h4; cases h4) cps

theorem New.of_runs {u u' : UState F} (h : u'.runs = u.runs) (c : Nat) : ¬ New u u' c := by
  rintro ⟨w, w', h1, h2, h3, h4⟩
  rw [h, h1] at h2; cases h2; rw [h3] at h4; cases h4

theorem D.of_eq {u u' : UState F} {X Z : Option Nat} (h : D C u X Z) (h1 : u'.runs = u.runs) (h2 : u'.mgrs = u.mgrs) (h3 : u'.anims = u.anims)
    (h4 : u'.failed = false → u.failed = false) (cps : Cps u) : D C u' X Z :=
  h.same (.of_eq h1 h2 h3 h4) cps (New.of_runs h1) (fun m y y' a b c => by rw [h2, a] at b; cases b; exact c)
    (fun m y y' a b => by rw [h2, a] at b; cases b; rfl)

/-! ## FinishRun and StartRun -/

theorem new_abort {u : UState F} {r c : Nat} (h : New u (MotionU.abortRun u r) c) : c = r := by
  obtain ⟨w, w', h1, h2, h3, h4⟩ := h
  obtain ⟨v, hv, a, -⟩ := run_abort u r c h2
  rw [h1] at hv; cases hv
  by_cases e : r = c
  · exact e.symm
  · rw [a e, h3] at h4; cases h4

theorem new_abortOpt {u : UState F} {o : Option Nat} {c : Nat} (h : New u (MotionU.abortOpt u o) c) : o = some c := by
  cases o with
  | none => exact absurd h (New.of_runs rfl c)
  | some r => rw [new_abort h]

/-- A run that a sequence of two steps aborts is aborted by one of them. -/
theorem New.split {u1 u2 u3 : UState F} (s : Sp u1 u2) {c : Nat} (h : New u1 u3 c) : New u1 u2 c ∨ New u2 u3 c := by
  obtain ⟨w, w3, h1, h2, h3, h4⟩ := h
  obtain ⟨w2, e, -⟩ := s.rf c w h1
  cases ha : w2.aborted with
  | true => exact .inl ⟨w, w2, h1, e, h3, ha⟩
  | false => exact .inr ⟨w2, w3, e, h2, ha, h4⟩

/-- What FinishRun of a run in progress does (sec-finishrun). -/
theorem finish_sp {u : UState F} {r : Nat} {x : URun F} (hx : u.runs[r]? = some x) (hp : x.phase ≠ .fin) (hab : x.aborted = false) :
    Sp u (MotionU.finishRun C.u u r) ∧
    (∀ c, New u (MotionU.finishRun C.u u r) c → (x.mgr = none ∧ c = r) ∨
      (x.active = true ∧ x.intro = true ∧ ∃ m y, x.mgr = some m ∧ u.mgrs[m]? = some y ∧ y.introRun = some c ∧
        ∀ y', (MotionU.finishRun C.u u r).mgrs[m]? = some y' → y'.introRun = none)) ∧
    (∀ (m : Nat) (y y' : UMgr), u.mgrs[m]? = some y → (MotionU.finishRun C.u u r).mgrs[m]? = some y' → y'.alive = y.alive ∧
      (y'.introRun = y.introRun ∨ (x.active = true ∧ x.intro = true ∧ x.mgr = some m))) := by
  unfold MotionU.finishRun
  simp only [UState.run?, hx]
  have s1 : Sp u (u.setRun r (fun x => { x with phase := .fin })) := .setRun u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩)
    (fun y hy => by rw [hx] at hy; cases hy; exact .inr ⟨fun a h => (by cases h), hp, hab⟩)
  have n1 : ∀ c, ¬ New u (u.setRun r (fun x => { x with phase := .fin })) c := by
    rintro c ⟨w, w', h1, h2, h3, h4⟩
    rw [run_set, h1] at h2
    split at h2 <;> (simp at h2; subst h2; rw [show w.aborted = false from h3] at h4; cases h4)
  have m1 : (u.setRun r (fun x => { x with phase := .fin })).mgrs = u.mgrs := rfl
  generalize u.setRun r (fun x => { x with phase := .fin }) = u1 at s1 n1 m1
  have h2 : Sp u (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) ∧
      (∀ c, ¬ New u (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) c) ∧
      (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1).mgrs = u.mgrs := by
    split
    · exact ⟨s1.trans (.of_eq rfl rfl rfl id), n1, m1⟩
    · exact ⟨s1, n1, m1⟩
  generalize (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) = u2 at h2
  obtain ⟨s2, n2, m2⟩ := h2
  have eqm : ∀ (m : Nat) (y y' : UMgr), u.mgrs[m]? = some y → u.mgrs[m]? = some y' → y'.alive = y.alive ∧
      (y'.introRun = y.introRun ∨ (x.active = true ∧ x.intro = true ∧ x.mgr = some m)) := by
    intro m y y' h h'; rw [h] at h'; cases h'; exact ⟨rfl, .inl rfl⟩
  split
  · exact ⟨s2, fun c h => absurd h (n2 c), by rw [m2]; exact eqm⟩
  · rename_i hact
    have hact : x.active = true := by simpa using hact
    split
    · rename_i hm
      have s3 : Sp u2 { MotionU.abortRun u2 r with anims := u2.anims.filter (·.1 != x.el) } := by
        have h := Sp.abort u2 r
        exact ⟨h.len, h.rf, h.mb, h.mf, fun d hd => (List.mem_filter.mp hd).1, h.fl⟩
      refine ⟨s2.trans s3, fun c h => .inl ⟨hm, ?_⟩, by show ∀ (m : Nat) (y y' : UMgr), _ → u2.mgrs[m]? = some y' → _; rw [m2]; exact eqm⟩
      rcases h.split s2 with h | h
      · exact absurd h (n2 c)
      · exact new_abort (u := u2) (r := r) (c := c) h
    · rename_i m hm
      split
      · rename_i hi
        have s3 : Sp u2 (u2.addLog x.el (.event "introend")) := .of_eq rfl rfl rfl id
        have m3 : (u2.addLog x.el (.event "introend")).mgrs = u.mgrs := m2
        have n3 : ∀ c, ¬ New u (u2.addLog x.el (.event "introend")) c := n2
        have s3 := s2.trans s3
        generalize u2.addLog x.el (.event "introend") = u3 at s3 m3 n3
        dsimp only [UState.mgr?]
        rw [m3]
        cases hy : u.mgrs[m]? with
        | none =>
          refine ⟨s3.trans (.setMgr u3 m _ (fun _ => ⟨rfl, rfl, .inr rfl, id⟩)), fun c h => absurd h (n3 c), fun k y y' h h' => ?_⟩
          rw [mgr_set, m3, h] at h'
          split at h'
          · rename_i e; subst e; rw [hy] at h; cases h
          · simp at h'; subst h'; exact ⟨rfl, .inl rfl⟩
        | some y =>
          dsimp only
          have s4 := Sp.abortOpt u3 y.introRun
          have m4 : (MotionU.abortOpt u3 y.introRun).mgrs = u.mgrs := by rw [← m3]; cases y.introRun <;> rfl
          refine ⟨(s3.trans s4).trans (.setMgr _ m _ (fun _ => ⟨rfl, rfl, .inr rfl, id⟩)), fun c h => .inr ⟨hact, hi, m, y, hm, hy, ?_, ?_⟩, fun k z y' h h' => ?_⟩
          · have h : New u (MotionU.abortOpt u3 y.introRun) c := h
            rcases h.split s3 with h | h
            · exact absurd h (n3 c)
            · exact new_abortOpt h
          · intro y' h'
            rw [mgr_set, m4, hy] at h'; simp at h'; subst h'; rfl
          · rw [mgr_set, m4, h] at h'
            split at h'
            · rename_i e; subst e; simp at h'; subst h'; exact ⟨rfl, .inr ⟨hact, hi, hm⟩⟩
            · simp at h'; subst h'; exact ⟨rfl, .inl rfl⟩
      · have s3 : Sp u (u2.addLog x.el (.event "outroend")) := s2.trans (.of_eq rfl rfl rfl id)
        have m3 : (u2.addLog x.el (.event "outroend")).mgrs = u.mgrs := m2
        have n3 : ∀ c, ¬ New u (u2.addLog x.el (.event "outroend")) c := n2
        generalize u2.addLog x.el (.event "outroend") = u3 at s3 m3 n3
        split
        · refine ⟨s3.trans (.decr _ _), fun c h => ?_, by rw [MotionU.Rows091321.decr_mgrs, m3]; exact eqm⟩
          rcases h.split s3 with h | h
          · exact absurd h (n3 c)
          · exact absurd h (New.of_runs (MotionU.Live.decr_runs _ _) c)
        · exact ⟨s3, fun c h => absurd h (n3 c), by rw [m3]; exact eqm⟩

/-- **FinishRun keeps the invariant** (sec-finishrun). `hq`: no outro waits to replace a run that calls [[OnFinish]], unless it has
    neither delay nor duration; `hi`: the run is [[IntroRun]] of its manager. -/
theorem D.finish {u : UState F} {X Z : Option Nat} (h : D C u X Z) (cps : Cps u) (mi : Mi u) {r : Nat} {x : URun F}
    (hx : u.runs[r]? = some x) (hp : x.phase ≠ .fin) (hab : x.aborted = false)
    (hi : x.active = true → x.intro = true → ∀ m y i, x.mgr = some m → u.mgrs[m]? = some y → y.introRun = some i →
      (i = r ∧ ((C.cfg x.cfg).immediate = true ∨ ∀ (q : Nat) (z : URun F) (a : F), u.runs[q]? = some z → z.intro = false → z.cp = some r →
        z.phase = .wait a → z.aborted = true)) ∨
      (i < r ∧ ∀ (q : Nat) (z : URun F) (a : F), u.runs[q]? = some z → z.intro = false → z.cp = some i → z.phase = .wait a → z.aborted = true)) :
    D C (MotionU.finishRun C.u u r) X Z := by
  obtain ⟨s, n, al⟩ := finish_sp (C := C) hx hp hab
  have hf := (q_finishRun C u r).2
  obtain ⟨x', hx', hid, hph⟩ := s.rf r x hx
  have hfin := hf x' hx'
  refine h.step s (fun c w' hc hw' hin q z a hz hzi hzc hzp hza => ?_) (fun c w' hc hw' hin m y' hm hy' ho hal hfl hZ => ?_)
    (fun c hc m y' hy' hi' hal ho => ?_) (fun m y y' h1 h2 h3 h4 => by rw [(al m y y' h1 h2).1, h3] at h4; cases h4)
    (fun m y y' i z h1 h2 h3 h4 h5 => ?_) cps
  rotate_right
  · rcases (al m y y' h1 h2).2 with e | ⟨e1, e2, e3⟩
    · rw [e, h3] at h4; cases h4
    · rcases hi e1 e2 m y i e3 h1 h3 with ⟨e, -⟩ | ⟨e, -⟩
      · subst e; exact .inl (hf z h5)
      · exact .inr ⟨r, x', e, hx', hid.2.2.1.trans e2, hid.2.1.trans e3⟩
  · obtain ⟨z0, hz0, hidz, hzph⟩ := s.back hz
    have hz1 : z0.phase = .wait a := by
      rcases hzph with e | ⟨e, -⟩
      · rw [← e]; exact hzp
      · exact absurd hzp (e a)
    obtain ⟨-, w0, hw0, a1, a2, -⟩ := cps q z0 c hz0 (hidz.2.2.2.2.1 ▸ hzc)
    rcases n c hc with ⟨h1, h2⟩ | ⟨h1, h2, m, y, h3, h4, h5, -⟩
    · subst h2; rw [hx] at hw0; cases hw0; rw [← a1, h1] at a2; cases a2
    · have noz : z0.aborted = true → False := fun h => by
        have := Idn.unab hidz hza
        rw [h] at this; cases this
      rcases hi h1 h2 m y c h3 h4 h5 with ⟨e, h6 | h6⟩ | ⟨e, h6⟩
      · subst e; rw [hx'] at hw'; cases hw'
        exact ⟨hfin, by rw [hid.2.2.2.1]; exact h6⟩
      · subst e; exact (noz (h6 q z0 a hz0 (hidz.2.2.1 ▸ hzi) (hidz.2.2.2.2.1 ▸ hzc) hz1)).elim
      · exact (noz (h6 q z0 a hz0 (hidz.2.2.1 ▸ hzi) (hidz.2.2.2.2.1 ▸ hzc) hz1)).elim
  · rcases n c hc with ⟨h1, h2⟩ | ⟨h1, h2, m', y, h3, h4, h5, -⟩
    · subst h2; rw [hx'] at hw'; cases hw'; rw [hid.2.1, h1] at hm; cases hm
    · rcases hi h1 h2 m' y c h3 h4 h5 with ⟨e, -⟩ | ⟨e, -⟩
      · subst e; rw [hx'] at hw'; cases hw'; exact .inl hfin
      · obtain ⟨w0, hw0, a1, -⟩ := mi m' y c h4 h5
        obtain ⟨w1, hw1, hiw, -⟩ := s.rf c w0 hw0
        rw [hw'] at hw1; cases hw1
        rw [hiw.2.1, a1] at hm; cases hm
        exact .inr ⟨r, x', e, hx', hid.2.1.trans h3⟩
  · exfalso
    rcases s.mb m y' hy' with ⟨y0, hy0, -, -, b, -⟩ | ⟨-, b, -⟩
    · rcases b with b | b
      · obtain ⟨w0, hw0, a1, -⟩ := mi m y0 c hy0 (b ▸ hi')
        rcases n c hc with ⟨h1, h2⟩ | ⟨h1, h2, m', y, h3, h4, h5, h6⟩
        · subst h2; rw [hx] at hw0; cases hw0; rw [h1] at a1; cases a1
        · obtain ⟨w1, hw1, a2, -⟩ := mi m' y c h4 h5
          rw [hw0] at hw1; cases hw1
          rw [a1] at a2; cases a2
          rw [h6 y' hy'] at hi'; cases hi'
      · rw [b] at hi'; cases hi'
    · rw [b] at hi'; cases hi'

/-- What StartRun of a run that waits does to runs and managers (sec-startrun), up to the counterpart: `u3` is the state after the start
    event and AbortRun of the counterpart. -/
theorem start_eq {u : UState F} {r : Nat} {x : URun F} (hx : u.runs[r]? = some x) (hcr : x.cp ≠ some r) :
    ∃ u3 u4 : UState F, u4 = MotionU.startRun C.u u r ∧ Sp u u3 ∧ (∀ c, New u u3 c → x.cp = some c) ∧ u3.mgrs = u.mgrs ∧
      u3.runs[r]? = some x ∧ (∀ c, x.cp = some c → ∀ w, u3.runs[c]? = some w → w.aborted = true) ∧
      ((∃ tm : Timing F, u4 = u3.setRun r (fun y => { y with phase := .play tm, styled := (C.cfg x.cfg).css })) ∨
       u4 = MotionU.finishRun C.u (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) r) := by
  unfold MotionU.startRun
  simp only [UState.run?, hx]
  have h2 : ∃ u2 : UState F, (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
      (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }) = u2 ∧
      Sp u u2 ∧ u2.runs = u.runs ∧ u2.mgrs = u.mgrs := by
    refine ⟨_, rfl, ?_⟩
    split <;> exact ⟨.of_eq rfl rfl rfl id, rfl, rfl⟩
  obtain ⟨u2, e2, s2, r2, m2⟩ := h2
  rw [e2]
  have s3 := Sp.abortOpt u2 x.cp
  refine ⟨MotionU.abortOpt u2 x.cp, _, rfl, s2.trans s3, fun c h => ?_, ?_, ?_, fun c hc w hw => ?_, ?_⟩
  · rcases h.split s2 with h | h
    · exact absurd h (New.of_runs r2 c)
    · exact new_abortOpt h
  · rw [← m2]; cases x.cp <;> rfl
  · obtain ⟨w, hw, -⟩ := s3.rf r x (by rw [r2]; exact hx)
    obtain ⟨v, hv, b1, -⟩ := run_abortOpt u2 _ r hw
    rw [r2, hx] at hv; cases hv
    rw [hw, b1 hcr]
  · obtain ⟨v, hv, -, b1⟩ := run_abortOpt u2 _ c hw
    exact b1 hc
  · generalize SvelteRender.Motion.startTiming (C.u.cfg _) _ _ _ = tm
    split
    all_goals first | exact .inr rfl | exact .inl ⟨_, rfl⟩

/-- **StartRun keeps the invariant** (sec-startrun): run `r` waits and is not aborted. The hypothesis is that of `D.finish` in the state in
    which the counterpart is aborted. -/
theorem D.start {u : UState F} {X Z : Option Nat} (h : D C u X Z) (cps : Cps u) (mi : Mi u) {r : Nat} {x : URun F}
    (hx : u.runs[r]? = some x) (hp : ∃ a, x.phase = .wait a) (hab : x.aborted = false)
    (hi : x.active = true → x.intro = true → ∀ m y i, x.mgr = some m → u.mgrs[m]? = some y → y.introRun = some i →
      (i = r ∧ ((C.cfg x.cfg).immediate = true ∨ ∀ (q : Nat) (z : URun F) (a : F), u.runs[q]? = some z → z.intro = false → z.cp = some r →
        z.phase = .wait a → z.aborted = true)) ∨
      (i < r ∧ ∀ (q : Nat) (z : URun F) (a : F), u.runs[q]? = some z → z.intro = false → z.cp = some i → z.phase = .wait a →
        z.aborted = true ∨ x.cp = some q)) :
    D C (MotionU.startRun C.u u r) X Z := by
  have hcr : x.cp ≠ some r := fun e => absurd (cps r x r hx e).1 (Nat.lt_irrefl r)
  obtain ⟨u3, u4, e4, s3, n3, m3, x3, ab3, h4⟩ := start_eq (C := C) hx hcr
  rw [← e4]
  have hp' : x.phase ≠ .fin := by obtain ⟨a, hp⟩ := hp; rw [hp]; simp
  -- the counterpart that is aborted, when the run is an outro
  have outro : ∀ c w' (u' : UState F), Sp u u' → New u u3 c → u'.runs[c]? = some w' → w'.intro = true → x.intro = false ∧ x.cp = some c := by
    intro c w' u' s hc hw' hin
    have h1 := n3 c hc
    obtain ⟨-, w0, hw0, -, -, a3⟩ := cps r x c hx h1
    obtain ⟨w1, hw1, hiw, -⟩ := s.rf c w0 hw0
    rw [hw'] at hw1; cases hw1
    rw [← hiw.2.2.1, hin] at a3
    refine ⟨?_, h1⟩
    cases hxi : x.intro with
    | false => rfl
    | true => rw [hxi] at a3; cases a3
  rcases h4 with ⟨tm, h4⟩ | h4
  · -- the run plays
    have s4 : Sp u3 u4 := by
      rw [h4]
      refine .setRun u3 r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun y hy => ?_)
      rw [x3] at hy; cases hy; exact .inr ⟨fun a h => (by cases h), hp', hab⟩
    have n4 : ∀ c, ¬ New u3 u4 c := by
      rintro c ⟨w, w', h1, h2, h3, h5⟩
      rw [h4, run_set, h1] at h2
      split at h2 <;> (simp at h2; subst h2; rw [show w.aborted = false from h3] at h5; cases h5)
    have m4 : u4.mgrs = u.mgrs := by rw [h4]; exact m3
    have s := s3.trans s4
    have x4 : ∀ z, u4.runs[r]? = some z → ∀ a, z.phase ≠ .wait a := by
      intro z hz a; rw [h4, run_set, x3] at hz; simp at hz; subst hz; simp
    have nn : ∀ c, New u u4 c → New u u3 c := fun c hc => (hc.split s3).resolve_right (n4 c)
    refine h.step s (fun c w' hc hw' hin q z a hz hzi hzc hzp _ => ?_) (fun c w' hc hw' hin m y' hm hy' ho _ _ _ => ?_)
      (fun c hc m y' _ _ _ _ => ?_) (fun m y y' h1 h2 h3 h4 => by rw [m4, h1] at h2; cases h2; rw [h3] at h4; cases h4)
      (fun m y y' i _ h1 h2 h3 h4 _ => by rw [m4, h1] at h2; cases h2; rw [h3] at h4; cases h4) cps
    · obtain ⟨a1, a2⟩ := outro c w' u4 s (nn c hc) hw' hin
      obtain ⟨z0, hz0, hidz, -⟩ := s.back hz
      have := h.b q r z0 x c hz0 hx (hidz.2.2.1 ▸ hzi) a1 (hidz.2.2.2.2.1 ▸ hzc) a2
      subst this; exact absurd hzp (x4 z hz a)
    · exfalso
      obtain ⟨a1, a2⟩ := outro c w' u4 s (nn c hc) hw' hin
      obtain ⟨-, w0, hw0, a3, a4, -⟩ := cps r x c hx a2
      obtain ⟨w1, hw1, hiw, -⟩ := s.rf c w0 hw0
      rw [hw'] at hw1; cases hw1
      obtain ⟨y, hy, hd⟩ := h.o r x m hx (by rw [← a3, ← hiw.2.1]; exact hm)
      rw [m4, hy] at hy'; cases hy'
      rw [hd a1] at ho; cases ho
    · obtain ⟨x', hx', hid, -⟩ := s.rf r x hx
      exact ⟨r, x', hx', hid.2.2.2.2.1.trans (n3 c (nn c hc))⟩
  · -- the run has duration 0 and finishes
    have s5 : Sp u3 (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) :=
      .setRun u3 r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun _ _ => .inl rfl)
    have n5 : ∀ c, ¬ New u3 (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) c := by
      rintro c ⟨w, w', h1, h2, h3, h5⟩
      rw [run_set, h1] at h2
      split at h2 <;> (simp at h2; subst h2; rw [show w.aborted = false from h3] at h5; cases h5)
    have m5 : (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })).mgrs = u.mgrs := m3
    have x5 : ∃ x0 : URun F, (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })).runs[r]? = some x0 ∧ Idn x x0 ∧
        x0.phase = x.phase ∧ x0.aborted = x.aborted ∧ x0.active = x.active := by
      rw [run_set, x3, ite_eq_left rfl]; exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩, rfl, rfl, rfl⟩
    have s := s3.trans s5
    have nn : ∀ c, New u (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) c → New u u3 c :=
      fun c hc => (hc.split s3).resolve_right (n5 c)
    have ab5 : ∀ c, x.cp = some c → ∀ w, (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })).runs[c]? = some w → w.aborted = true := by
      intro c hc w hw
      obtain ⟨w0, hw0, hid, -⟩ := s5.back hw
      exact hid.2.2.2.2.2.2 (ab3 c hc w0 hw0)
    generalize u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro }) = u5 at h4 s5 m5 x5 s nn ab5
    obtain ⟨x0, x5, hid0, p0, a0, ac0⟩ := x5
    rw [h4]
    obtain ⟨sf, nf, alf⟩ := finish_sp (C := C) x5 (by rw [p0]; exact hp') (by rw [a0]; exact hab)
    have hfin := (q_finishRun C u5 r).2
    generalize MotionU.finishRun C.u u5 r = u6 at sf nf alf hfin
    have st := s.trans sf
    obtain ⟨x', hx', hid, -⟩ := st.rf r x hx
    have cps5 := s.cps cps
    have mi5 := s.mi mi
    refine h.step st (fun c w' hc hw' hin q z a hz hzi hzc hzp hza => ?_) (fun c w' hc hw' hin m y' hm hy' ho hal hfl hZ => ?_)
      (fun c hc m y' hy' hi' hal ho => ?_) (fun m y y' h1 h2 h3 h4 => by rw [(alf m y y' (by rw [m5]; exact h1) h2).1, h3] at h4; cases h4)
      (fun m y y' i z h1 h2 h3 h4 h5 => ?_) cps
    rotate_right
    · rcases (alf m y y' (by rw [m5]; exact h1) h2).2 with e | ⟨e1, e2, e3⟩
      · rw [e, h3] at h4; cases h4
      · rcases hi (ac0 ▸ e1) (hid0.2.2.1 ▸ e2) m y i (hid0.2.1 ▸ e3) h1 h3 with ⟨e, -⟩ | ⟨e, -⟩
        · subst e; exact .inl (hfin z h5)
        · exact .inr ⟨r, x', e, hx', hid.2.2.1.trans (hid0.2.2.1 ▸ e2), hid.2.1.trans (hid0.2.1 ▸ e3)⟩
    · obtain ⟨z0, hz0, hidz, hzph⟩ := st.back hz
      have hz1 : z0.phase = .wait a := by
        rcases hzph with e | ⟨e, -⟩
        · rw [← e]; exact hzp
        · exact absurd hzp (e a)
      rcases hc.split s with hc | hc
      · obtain ⟨a1, a2⟩ := outro c w' u6 st (nn c hc) hw' hin
        have := h.b q r z0 x c hz0 hx (hidz.2.2.1 ▸ hzi) a1 (hidz.2.2.2.2.1 ▸ hzc) a2
        subst this; rw [hfin z hz] at hzp; cases hzp
      · obtain ⟨-, w0, hw0, a1, a2, -⟩ := cps q z0 c hz0 (hidz.2.2.2.2.1 ▸ hzc)
        rcases nf c hc with ⟨h1, h2⟩ | ⟨h1, h2, m, y, h3, h4, h5, -⟩
        · subst h2; rw [hx] at hw0; cases hw0; rw [← a1, ← hid0.2.1, h1] at a2; cases a2
        · rw [m5] at h4
          have noz : z0.aborted = true → False := fun h => by have := Idn.unab hidz hza; rw [h] at this; cases this
          rcases hi (ac0 ▸ h1) (hid0.2.2.1 ▸ h2) m y c (hid0.2.1 ▸ h3) h4 h5 with ⟨e, h6 | h6⟩ | ⟨e, h6⟩
          · subst e; rw [hx'] at hw'; cases hw'
            exact ⟨hfin _ hx', by rw [hid.2.2.2.1]; exact h6⟩
          · subst e; exact (noz (h6 q z0 a hz0 (hidz.2.2.1 ▸ hzi) (hidz.2.2.2.2.1 ▸ hzc) hz1)).elim
          · rcases h6 q z0 a hz0 (hidz.2.2.1 ▸ hzi) (hidz.2.2.2.2.1 ▸ hzc) hz1 with h6 | h6
            · exact (noz h6).elim
            · obtain ⟨z5, hz5, hi5, -⟩ := sf.back hz
              have := hi5.2.2.2.2.2.2 (ab5 q h6 z5 hz5)
              rw [this] at hza; cases hza
    · rcases hc.split s with hc | hc
      · exfalso
        obtain ⟨a1, a2⟩ := outro c w' u6 st (nn c hc) hw' hin
        obtain ⟨-, w0, hw0, a3, a4, -⟩ := cps r x c hx a2
        obtain ⟨w1, hw1, hiw, -⟩ := st.rf c w0 hw0
        rw [hw'] at hw1; cases hw1
        obtain ⟨y, hy, hd⟩ := h.o r x m hx (by rw [← a3, ← hiw.2.1]; exact hm)
        obtain ⟨y2, hy2, e⟩ := st.mf m y hy
        rw [hy'] at hy2; cases hy2
        rw [e, hd a1] at ho; cases ho
      · rcases nf c hc with ⟨h1, h2⟩ | ⟨h1, h2, m', y, h3, h4, h5, -⟩
        · subst h2; rw [hx'] at hw'; cases hw'; rw [hid.2.1, ← hid0.2.1, h1] at hm; cases hm
        · rw [m5] at h4
          rcases hi (ac0 ▸ h1) (hid0.2.2.1 ▸ h2) m' y c (hid0.2.1 ▸ h3) h4 h5 with ⟨e, -⟩ | ⟨e, -⟩
          · subst e; rw [hx'] at hw'; cases hw'; exact .inl (hfin _ hx')
          · obtain ⟨w0, hw0, a1, -⟩ := mi m' y c h4 h5
            obtain ⟨w1, hw1, hiw, -⟩ := st.rf c w0 hw0
            rw [hw'] at hw1; cases hw1
            rw [hiw.2.1, a1] at hm; cases hm
            exact .inr ⟨r, x', e, hx', by rw [hid.2.1, ← hid0.2.1]; exact h3⟩
    · rcases hc.split s with hc | hc
      · exact ⟨r, x', hx', hid.2.2.2.2.1.trans (n3 c (nn c hc))⟩
      · exfalso
        rcases sf.mb m y' hy' with ⟨y0, hy0, -, -, b, -⟩ | ⟨-, b, -⟩
        · rcases b with b | b
          · obtain ⟨w0, hw0, a1, -⟩ := mi5 m y0 c hy0 (b ▸ hi')
            rcases nf c hc with ⟨h1, h2⟩ | ⟨h1, h2, m', y, h3, h4, h5, h6⟩
            · subst h2; rw [x5] at hw0; cases hw0; rw [h1] at a1; cases a1
            · obtain ⟨w1, hw1, a2, -⟩ := mi5 m' y c h4 h5
              rw [hw0] at hw1; cases hw1
              rw [a1] at a2; cases a2
              rw [h6 y' hy'] at hi'; cases hi'
          · rw [b] at hi'; cases hi'
        · rw [b] at hi'; cases hi'

end SvelteRender.Pkg13Transitions07
