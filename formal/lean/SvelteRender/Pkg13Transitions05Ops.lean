/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: the operations on runs keep the invariant
  (sec-runtransition, sec-startrun, sec-finishrun, sec-transitionin, sec-transitionout, sec-applyanimation).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions05Inv

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions05

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming keyframeProgress)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend UFn truthy Phase)
open SvelteRender.MotionU.Rows091321 (tgt progR)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## Facts about the shape -/

/-- A run that waits and is not aborted has at most done the beginning of its delay. -/
theorem Shape.waiting {runs : List (URun F)} {r : Nat} {x : URun F} {l : List (Ent F)} (h : Shape C runs r x l)
    {a : F} (hp : x.phase = .wait a) (hab : x.aborted = false) :
    ∃ t0 k0 d ini, l = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ∧ a = t0 + (C.cfg x.cfg).delay ∧
      (ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ x.intro = true ∧ x.cp = none ∧
        (C.cfg x.cfg).immediate = false)) := by
  obtain ⟨t0, k0, d, ini, body, rs, h1, h2, h3, h4, h5⟩ := h
  rw [hp] at h3
  cases h3
  have : rs = [] := by
    cases rs with
    | nil => rfl
    | cons e l => have := (h4 (by simp)).1; rw [hab] at this; cases this
  subst this
  exact ⟨t0, k0, d, ini, by simpa using h1, rfl, h2⟩

/-- A log that is only a request gives the time and the step of the request. -/
theorem ents_one {r : Nat} {t0 t : F} {k0 k : Nat} {a b : Act F} {ini : List (Ent F)}
    (h : ents r t0 k0 [a] ++ ini = ents r t k [b]) : t0 = t ∧ k0 = k ∧ a = b ∧ ini = [] := by
  simp only [ents, List.map_cons, List.map_nil, List.singleton_append, List.cons.injEq, Ent.mk.injEq, true_and] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

theorem finActs_fin {x : URun F} {b : Bool} {a : Act F} (h : a ∈ finActs C x b) (hf : a.isFin = true) : b = true := by
  unfold finActs at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · simp at h; subst h; cases hf
    · cases h
  · cases b
    · cases h
    · rfl
theorem finActs_frame {x : URun F} {b : Bool} {a : Act F} (h : a ∈ finActs C x b) : a.isFrame = false := by
  unfold finActs at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · simp at h; subst h; rfl
    · cases h
  · split at h
    · simp at h; subst h; rfl
    · cases h
theorem keyActs_plain {x : URun F} {tm : Timing F} {a : Act F} (h : a ∈ keyActs C x tm) : a.isFrame = false ∧ a.isFin = false := by
  unfold keyActs at h
  split at h
  · simp only [List.mem_map] at h
    obtain ⟨t, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · cases h
theorem stillActs_plain {x : URun F} {a : Act F} (h : a ∈ stillActs C x) : a.isFrame = false ∧ a.isFin = false := by
  unfold stillActs at h
  split at h
  · simp at h; subst h; exact ⟨rfl, rfl⟩
  · cases h
theorem initActs_plain {x : URun F} {a : Act F} (h : a ∈ initActs C x) : a.isFrame = false ∧ a.isFin = false := by
  unfold initActs at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · simp at h; subst h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · simp at h; subst h; exact ⟨rfl, rfl⟩
    · cases h

/-- A run without duration and delay has duration 0 (transition.run.zero). -/
theorem immediate_dur {c : Config F} (h : c.immediate = true) (t t1 s : F) : (startTiming c t t1 s).dur = 0 := by
  unfold Config.immediate at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [startTiming, h.1]; grind

/-! ## StartRun and FinishRun -/

/-- **StartRun keeps the invariant** (sec-startrun): run `r` waits, its delay has elapsed, and it is not aborted. -/
theorem startRun_ok {S : St F} {P P' : List Task} {ex ex' : Option Nat} (h : I C S P ex) {r : Nat} {x : URun F} {a : F}
    (hx : S.u.runs[r]? = some x) (hw : x.phase = .wait a) (ha : a ≤ S.u.now) (hab : x.aborted = false)
    (himm : (C.cfg x.cfg).immediate = true →
      ∃ d, subL S.log r = ents r S.u.now S.step [.request x.el x.intro x.cfg d] ∧ (d = false → x.active = true))
    (hnd : (P'.map Task.run).Nodup) (hP : ∀ t ∈ P', t ∈ P ∧ t.run ≠ r) (hP' : ∀ t ∈ P, t ∈ P' ∨ t.run = r)
    (hex : ex' = ex ∨ ex = some r)
    (hina : ∀ c, x.cp = some c → ∀ w, S.u.runs[c]? = some w → w.active = false) :
    I C (startRun C S r) P' ex' ∧ Ext S (startRun C S r) := by
  have hcr : x.cp ≠ some r := fun e => absurd (h.cp r x r hx e).1 (Nat.lt_irrefl r)
  obtain ⟨hq, hph, hcp⟩ := q_startRun C S.u r hx hcr
  have hu : (startRun C S r).u = MotionU.startRun C.u S.u r := by simp only [startRun, UState.run?, hx]
  have hl : (startRun C S r).log = S.log ++ ents r S.u.now S.step (.begin (startEv x) ::
      (if (timing C S.u x).dur = 0 then stillActs C x ++ finActs C x x.active else keyActs C x (timing C S.u x))) := by
    simp only [startRun, UState.run?, hx]; rfl
  have hs : (startRun C S r).step = S.step := by simp only [startRun, UState.run?, hx]; rfl
  rw [← hu] at hq hph hcp
  have hnf : ∀ x', (startRun C S r).u.runs[r]? = some x' → ∀ b, x'.phase ≠ .wait b := by
    intro x' hx' b; rw [hph x' hx']; split <;> (intro e; cases e)
  have hne : ∀ b ∈ (Act.begin (startEv x) ::
      (if (timing C S.u x).dur = 0 then stillActs C x ++ finActs C x x.active else keyActs C x (timing C S.u x))),
      b.isFrame = false ∧ (b.isFin = true → x.active = true) := by
    intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · subst hb; exact ⟨rfl, fun h => by cases h⟩
    · split at hb
      · rcases List.mem_append.mp hb with hb | hb
        · have := stillActs_plain hb; exact ⟨this.1, fun h => by rw [this.2] at h; cases h⟩
        · exact ⟨finActs_frame hb, finActs_fin hb⟩
      · have := keyActs_plain hb; exact ⟨this.1, fun h => by rw [this.2] at h; cases h⟩
  constructor
  · refine h.step hq hl hs (.inl (List.getElem?_eq_some_iff.mp hx).1) (fun y _ hy _ hya => ?_) (fun y x' hy hx' => ?_)
      (fun b hb hf y hy => ?_) hnd (fun t ht => ⟨(hP t ht).1, fun e => absurd e (hP t ht).2⟩) hP' hex
      (fun x' b _ hx' _ hb => absurd hb (hnf x' hx' b))
      (fun y x' c w hy _ hc hw' => .inl (by rw [hx] at hy; cases hy; exact hina c hc w hw'))
    · rw [hx] at hy; cases hy; rw [hab] at hya; cases hya
    · rw [hx] at hy; cases hy
      obtain ⟨t0, k0, d, ini, e1, e2, e3⟩ := (h.sh r x hx).waiting hw hab
      obtain ⟨x0, hx0, hid, -⟩ := hq.rg r x' hx'
      rw [hx] at hx0; cases hx0
      have himm' : (C.cfg x.cfg).immediate = true → (S.u.now = t0 ∧ S.step = k0) ∧ (d = false → x.active = true) := by
        intro hi
        obtain ⟨d', hd', ha'⟩ := himm hi
        rw [e1] at hd'
        obtain ⟨a1, a2, a3, -⟩ := ents_one hd'
        cases a3
        exact ⟨⟨a1.symm, a2.symm⟩, ha'⟩
      have hst : (timing C S.u x).start = S.u.now := rfl
      have hbg : Begun C (startRun C S r).u.runs x t0 k0 (timing C S.u x) S.step := by
        refine ⟨rfl, by rw [hst, ← e2]; exact ha, ⟨fun e => ?_, fun c e => ?_⟩, fun hi => ?_⟩
        · simp only [timing, startTiming, e]
        · obtain ⟨hlt, w, hw1, -⟩ := h.cp r x c hx e
          obtain ⟨w', hw', hwi, hwp⟩ := hq.fwd hw1
          refine ⟨w', hw', hcp c e w' hw', ?_⟩
          have hp1 := hwp (fun e => by cases e; exact Nat.lt_irrefl _ hlt)
          simp only [timing, startTiming, e, MotionU.Rows091321.progressOf_eq, hw1]
          unfold progR; rw [hp1, hwi.2.2.1]
        · rw [hst]; exact (himm' hi).1
      refine ⟨t0, k0, d, ini, ents r S.u.now S.step (.begin (startEv x) ::
        (if (timing C S.u x).dur = 0 then stillActs C x ++ finActs C x x.active else keyActs C x (timing C S.u x))), [],
        ?_, ?_, ?_, (fun h => absurd rfl h), (fun _ h => by cases h)⟩
      · rw [hid.1, hid.2.2.1, hid.2.2.2.1, e1, List.append_nil]
      · have : initActs C x' = initActs C x := by unfold initActs; rw [hid.2.2.2.1]
        rw [this, hid.2.2.1, hid.2.2.2.2.1, hid.2.2.2.1]; exact e3
      · refine Body.mono ?_ (.refl _) hid
        rw [hph x' hx']
        by_cases hd : (timing C S.u x).dur = 0
        · rw [ite_eq_left hd, ite_eq_left hd, ← hst]; exact .zero hbg hd id (fun hi => (himm' hi).2)
        · rw [ite_eq_right hd, ite_eq_right hd, ← hst]
          have := Body.play (r := r) (d := d) (fr := []) hbg hd ⟨fun _ => rfl, by simp⟩
          rw [List.append_nil] at this; exact this
    · rw [hx] at hy; cases hy; exact (hne b hb).2 hf
  · refine .of_q hq hl hs (fun b hb => (hne b hb).1) (fun y x' hy hx' => ?_) (fun b hb hf y hy => ?_)
    · rw [hx] at hy; cases hy
      exact ⟨fun e => (by rw [hab] at e; cases e), fun e => absurd hw (e a)⟩
    · rw [hx] at hy; cases hy; exact ⟨(hne b hb).2 hf, hab⟩

/-- **FinishRun keeps the invariant** (sec-finishrun): run `r` plays, its animation has ended, and it is not
    aborted. -/
theorem finishRun_ok {S : St F} {P : List Task} {ex : Option Nat} (h : I C S P ex) {r : Nat} {x : URun F} {tm : Timing F}
    (hx : S.u.runs[r]? = some x) (hw : x.phase = .play tm) (ha : tm.endsAt ≤ S.u.now) (hab : x.aborted = false) :
    I C (finishRun C S r) P ex ∧ Ext S (finishRun C S r) := by
  obtain ⟨hq, hph⟩ := q_finishRun C S.u r
  have hu : (finishRun C S r).u = MotionU.finishRun C.u S.u r := by simp only [finishRun, UState.run?, hx]
  have hl : (finishRun C S r).log = S.log ++ ents r S.u.now S.step (finActs C x x.active) := by
    simp only [finishRun, UState.run?, hx]; rfl
  have hs : (finishRun C S r).step = S.step := by simp only [finishRun, UState.run?, hx]; rfl
  rw [← hu] at hq hph
  constructor
  · refine h.step hq hl hs (.inl (List.getElem?_eq_some_iff.mp hx).1) (fun y _ hy _ hya => ?_) (fun y x' hy hx' => ?_)
      (fun b hb hf y hy => ?_) h.nd (fun t ht => ⟨ht, fun e => ?_⟩) (fun t ht => .inl ht) (.inl rfl)
      (fun x' b _ hx' _ hb => by rw [hph x' hx'] at hb; cases hb)
      (fun y x' c w hy _ hc hw' => .inl (by
        rw [hx] at hy; cases hy
        obtain ⟨-, w0, hw0, -, -, -, -, f⟩ := h.cp r x c hx hc
        rw [hw'] at hw0; cases hw0
        rcases f with f | ⟨⟨a, f⟩, -⟩
        · exact f
        · rw [hw] at f; cases f))
    · rw [hx] at hy; cases hy; rw [hab] at hya; cases hya
    · rw [hx] at hy; cases hy
      obtain ⟨t0, k0, d, ini, body, rs, h1, h2, h3, h4, h5⟩ := h.sh r x hx
      obtain ⟨x0, hx0, hid, -⟩ := hq.rg r x' hx'
      rw [hx] at hx0; cases hx0
      have : rs = [] := by
        cases rs with
        | nil => rfl
        | cons e l => have := (h4 (by simp)).1; rw [hab] at this; cases this
      subst this
      have fz : Froz S.u.runs (finishRun C S r).u.runs :=
        hq.froz (fun r' e y y' => by cases e; intro hy _ hya; rw [hx] at hy; cases hy; rw [hab] at hya; cases hya)
      rw [hw] at h3
      have h6 : Body C S.u.runs r x t0 k0 d .fin (body ++ ents r S.u.now S.step (finActs C x x.active)) := by
        cases h3 with
        | play hb hd hf => exact .fin hb hd hf ha id
      refine ⟨t0, k0, d, ini, body ++ ents r S.u.now S.step (finActs C x x.active), [], ?_, ?_, ?_,
        (fun h => absurd rfl h), (fun _ h => by cases h)⟩
      · rw [hid.1, hid.2.2.1, hid.2.2.2.1, h1, List.append_nil, List.append_nil, List.append_assoc]
      · have : initActs C x' = initActs C x := by unfold initActs; rw [hid.2.2.2.1]
        rw [this, hid.2.2.1, hid.2.2.2.2.1, hid.2.2.2.1]; exact h2
      · rw [hph x' hx']; exact h6.mono fz hid
    · rw [hx] at hy; cases hy; exact finActs_fin hb hf
    · obtain ⟨y, hy, hd, -⟩ := h.ts t ht
      rw [e, hx] at hy; cases hy
      rcases hd with hd | ⟨⟨b, hd⟩, -⟩
      · rw [hab] at hd; cases hd
      · rw [hw] at hd; cases hd
  · refine .of_q hq hl hs (fun b hb => finActs_frame hb) (fun y x' hy hx' => ?_) (fun b hb hf y hy => ?_)
    · rw [hx] at hy; cases hy
      exact ⟨fun e => (by rw [hab] at e; cases e), fun _ => .inr (hph x' hx')⟩
    · rw [hx] at hy; cases hy; exact ⟨finActs_fin hb hf, hab⟩

/-! ## RunTransition -/

/-- The runs after DeactivateRun of the counterpart (sec-deactivaterun). -/
def deact (l : List (URun F)) : Option Nat → List (URun F)
  | some q => l.modify q (fun x => { x with active := false })
  | none => l

/-- The new run of RunTransition, before it starts or gets a task. -/
theorem pushRun_ok {S : St F} {P : List Task} (h : I C S P none) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool)
    (cp pend : Option Nat)
    (hcp : ∀ q, cp = some q → ∃ w, S.u.runs[q]? = some w ∧ w.el = el ∧ w.mgr = m ∧ m.isSome = true ∧ w.intro = !intro) :
    I C (pushRun C S el m c d intro cp pend) P (some S.u.runs.length) ∧ Ext S (pushRun C S el m c d intro cp pend) ∧
    (pushRun C S el m c d intro cp pend).u.runs[S.u.runs.length]? =
      some ⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩ ∧
    subL (pushRun C S el m c d intro cp pend).log S.u.runs.length =
      ents S.u.runs.length S.u.now S.step [.request el intro c d] ∧
    (d = false → ∀ q, cp = some q → ∀ w, (pushRun C S el m c d intro cp pend).u.runs[q]? = some w → w.active = false) := by
  generalize hS : pushRun C S el m c d intro cp pend = S'
  generalize hr : S.u.runs.length = r
  generalize hnr : (⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F) = nr
  have hl : S'.log = S.log ++ ents r S.u.now S.step [.request el intro c d] := by rw [← hS, ← hr]; rfl
  have hs : S'.step = S.step := by rw [← hS]; rfl
  have hn : S'.u.now = S.u.now := by rw [← hS]; unfold pushRun; cases d <;> cases cp <;> rfl
  have hm : S'.u.mgrs = S.u.mgrs := by rw [← hS]; unfold pushRun; cases d <;> cases cp <;> rfl
  have hruns : S'.u.runs = deact (S.u.runs ++ [nr]) (if d then none else cp) := by
    rw [← hS, ← hnr]; unfold pushRun; cases d <;> cases cp <;> rfl
  have hlen : S'.u.runs.length = r + 1 := by
    rw [hruns]; cases d <;> cases cp <;> simp [deact, hr]
  have hcl : ∀ q, cp = some q → q < r := by
    intro q e; obtain ⟨w, hw, -⟩ := hcp q e; rw [← hr]; exact (List.getElem?_eq_some_iff.mp hw).1
  have new : S'.u.runs[r]? = some nr := by
    rw [hruns]
    cases hc : (if d then none else cp) with
    | none => simp [deact, ← hr]
    | some q =>
      have hne : q ≠ S.u.runs.length := by have := hcl q (by cases d <;> simp_all); omega
      simp only [deact, ← hr, List.getElem?_modify]
      simp [hne]
  -- the old runs
  have old : ∀ i x, S.u.runs[i]? = some x → ∃ x', S'.u.runs[i]? = some x' ∧ Idn x x' ∧ x'.phase = x.phase ∧
      x'.aborted = x.aborted ∧ (d = false → cp = some i → x'.active = false) := by
    intro i x hx
    have hi : i < S.u.runs.length := (List.getElem?_eq_some_iff.mp hx).1
    have hd : d = false → (if d then none else cp) = cp := by intro h; simp [h]
    rw [hruns]
    generalize (if d then none else cp) = cp' at hd
    cases hc : cp' with
    | none => exact ⟨x, by simp [deact, List.getElem?_append_left hi, hx], .refl x, rfl, rfl,
        fun h1 h2 => by rw [← hd h1, hc] at h2; cases h2⟩
    | some q =>
      by_cases e : q = i
      · subst e
        exact ⟨{ x with active := false }, by simp [deact, List.getElem?_modify, List.getElem?_append_left hi, hx],
          ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), id⟩, rfl, rfl, fun _ _ => rfl⟩
      · exact ⟨x, by simp [deact, List.getElem?_modify, List.getElem?_append_left hi, hx, e], .refl x, rfl, rfl,
          fun h1 h => absurd (Option.some.inj ((hc.symm.trans (hd h1)).trans h)) e⟩
  have back : ∀ i x', S'.u.runs[i]? = some x' → (i = r ∧ x' = nr) ∨ ∃ x, S.u.runs[i]? = some x ∧ Idn x x' ∧
      x'.phase = x.phase ∧ x'.aborted = x.aborted ∧ i ≠ r := by
    intro i x' hx'
    have hi : i < r + 1 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hx').1
    by_cases e : i = r
    · subst e; rw [new] at hx'; cases hx'; exact .inl ⟨rfl, rfl⟩
    · right
      have hi' : i < S.u.runs.length := by omega
      obtain ⟨y, hy, a, b, c, -⟩ := old i _ (List.getElem?_eq_getElem hi')
      rw [hx'] at hy; cases hy
      exact ⟨_, List.getElem?_eq_getElem hi', a, b, c, e⟩
  have fz : Froz S.u.runs S'.u.runs := by
    intro c w hw ha
    obtain ⟨w', hw', a, b, c', -⟩ := old c w hw
    exact ⟨w', hw', by rw [c', ha], b, a.2.2.1⟩
  have s0 : subL S.log r = [] := by
    simp only [subL, List.filter_eq_nil_iff]
    intro e he; have := h.out e he; simp; omega
  have sr : subL S'.log r = ents r S.u.now S.step [.request el intro c d] := by
    rw [hl, subL_append, s0, subL_ents]; rfl
  have si : ∀ i, i ≠ r → subL S'.log i = subL S.log i := by
    intro i hi; rw [hl, subL_append, subL_other hi, List.append_nil]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.nd, ?_, ?_⟩, ⟨hn, hs, ⟨_, hl, ?_, ?_⟩, ?_,
    fun m y h => ⟨y, by rw [hm]; exact h, rfl⟩⟩, new, sr, fun hd q hq w hw => ?_⟩
  · intro i x' hx'
    rcases back i x' hx' with ⟨e1, e2⟩ | ⟨x, hx, a, b, -, e⟩
    · subst e1; subst e2; rw [sr, ← hnr]
      exact ⟨S.u.now, S.step, d, [], [], [], by simp, .inl rfl, .wait, (fun h => absurd rfl h), (fun _ h => by cases h)⟩
    · rw [si i e]; exact (h.sh i x hx).mono fz a b
  · intro e he
    rw [hl] at he; rw [hlen]
    rcases List.mem_append.mp he with he | he
    · have := h.out e he; omega
    · rw [(mem_ents he).1]; omega
  · intro e he
    rw [hl] at he; rw [hn, hs]
    rcases List.mem_append.mp he with he | he
    · exact h.tm e he
    · obtain ⟨-, a, b, -⟩ := mem_ents he
      rw [a, b]; exact ⟨Std.le_refl _, Nat.le_refl _⟩
  · intro m' y i hy hi
    rw [hm] at hy
    obtain ⟨w, hw, a, b, c⟩ := h.mi m' y i hy hi
    obtain ⟨w', hw', hid, -⟩ := old i w hw
    exact ⟨w', hw', by rw [hid.1, a], by rw [hid.2.1, b], by rw [hid.2.2.1, c]⟩
  · intro m' y i hy hi
    rw [hm] at hy
    obtain ⟨w, hw, a, b, c⟩ := h.mo m' y i hy hi
    obtain ⟨w', hw', hid, -⟩ := old i w hw
    exact ⟨w', hw', by rw [hid.1, a], by rw [hid.2.1, b], by rw [hid.2.2.1, c]⟩
  · intro i x' q hx' hc
    rcases back i x' hx' with ⟨e1, e2⟩ | ⟨x, hx, hi, hph', -, e⟩
    · subst e1; subst e2
      rw [← hnr] at hc ⊢
      obtain ⟨w, hw, a1, a2, a3, a4⟩ := hcp q hc
      obtain ⟨w', hw', hid, -, -, ha⟩ := old q w hw
      refine ⟨hcl q hc, w', hw', by rw [hid.1, a1], by rw [hid.2.1, a2], a3, by rw [hid.2.2.1, a4], ?_⟩
      cases d
      · exact .inl (ha rfl hc)
      · exact .inr ⟨⟨_, rfl⟩, ⟨_, by rw [hl]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, _, _, _, rfl⟩,
          .inr ⟨⟨true, by rw [sr, hn, hs]⟩, .inl rfl⟩⟩
    · obtain ⟨hlt, w, hw, a, b, d, e', f⟩ := h.cp i x q hx (by rw [← hi.2.2.2.2.1]; exact hc)
      obtain ⟨w', hw', hid, -⟩ := old q w hw
      refine ⟨hlt, w', hw', by rw [hid.1, a, hi.1], by rw [hid.2.1, b, hi.2.1], by rw [hi.2.1]; exact d,
        by rw [hid.2.2.1, e', hi.2.2.1], ?_⟩
      rcases f with f | ⟨⟨a0, g1⟩, g2, g3⟩
      · left
        cases ha : w'.active
        · rfl
        · rw [hid.2.2.2.2.2.1 ha] at f; cases f
      · refine .inr ⟨⟨a0, hph'.trans g1⟩, by rw [hl]; exact g2.app _, ?_⟩
        rcases g3 with g3 | ⟨⟨d0, g3⟩, g4 | g4⟩
        · exact .inl (hi.2.2.2.2.2.2 g3)
        · cases g4
        · exact .inr ⟨⟨d0, by rw [si i e, g3, hn, hs, hi.1, hi.2.2.1, hi.2.2.2.1]⟩, .inr g4⟩
  · intro i x' q hx' hc
    rcases back i x' hx' with ⟨e1, e2⟩ | ⟨x, hx, hi, hph', hab', e⟩
    · subst e1
      exact ⟨S.log, _, [], by rw [hl]; rfl, rfl, rfl, by simp⟩
    · obtain ⟨l1, e0, l2, e1, e2, e3, e4⟩ := h.nf i x q hx (by rw [← hi.2.2.2.2.1]; exact hc)
      refine ⟨l1, e0, l2 ++ ents r S.u.now S.step [.request el intro c d], by rw [hl, e1]; simp, e2, e3, fun e' he' hr' hh => ?_⟩
      rcases List.mem_append.mp he' with he' | he'
      · obtain ⟨g1, g2⟩ := e4 e' he' hr' hh
        exact ⟨g1, g2.imp id (fun g => ⟨hab'.trans g.1, g.2.imp (fun _ g => hph'.trans g)⟩)⟩
      · obtain ⟨-, -, -, a4⟩ := mem_ents he'
        simp at a4; rw [a4] at hh; cases hh
  · intro t ht
    obtain ⟨x, hx, hd, hr1, hr2⟩ := h.ts t ht
    obtain ⟨x', hx', hi, hp, ha, -⟩ := old _ x hx
    have hne : t.run ≠ r := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
    refine ⟨x', hx', ?_, fun r' e => by rw [hl]; exact (hr1 r' e).app _, fun r' e => by rw [hi.2.2.2.1]; exact hr2 r' e⟩
    rw [ha, hp, si _ hne, hn, hs, hi.1, hi.2.2.1, hi.2.2.2.1]; exact hd
  · intro i x' a he hx' himm hp
    rcases back i x' hx' with ⟨e1, e2⟩ | ⟨x, hx, hi, hp', ha, e⟩
    · subst e1; exact absurd rfl he
    · rcases h.im i x a (by simp) hx (by rw [← hi.2.2.2.1]; exact himm) (by rw [← hp']; exact hp) with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨by rw [ha, h1], by rw [hl]; exact h2.app _⟩
  · intro e he
    obtain ⟨-, a, b, c⟩ := mem_ents he
    simp at c; exact ⟨a, b, by rw [c]; rfl⟩
  · intro i x _ _ e he _
    obtain ⟨-, -, -, c⟩ := mem_ents he
    simp at c; rw [c]; rfl
  · intro i x hx
    obtain ⟨x', hx', a, b, -⟩ := old i x hx
    exact ⟨x', hx', a, fun _ => b, fun _ => .inl b⟩
  · obtain ⟨w0, hw0, -⟩ := hcp q hq
    obtain ⟨w', hw', -, -, -, ha⟩ := old q w0 hw0
    rw [hw] at hw'; cases hw'; exact ha hd hq

/-- Steps 5 and 6 of RunTransition for a run that has only been requested, in this step. `l` are the tasks that
    the current drain has still to run. -/
theorem launch_ok {S : St F} {l : List Task} {r : Nat} {x : URun F} (h : I C S (l ++ S.tasks) (some r))
    (hx : S.u.runs[r]? = some x) (hw : ∃ a, x.phase = .wait a) (hab : x.aborted = false)
    (hsub : ∃ d, subL S.log r = ents r S.u.now S.step [.request x.el x.intro x.cfg d] ∧ (d = false → x.active = true))
    (hr : ∀ t ∈ l ++ S.tasks, t.run ≠ r)
    (hina : ∀ c, x.cp = some c → ∀ w, S.u.runs[c]? = some w → w.active = false) :
    I C (launch C S r) (l ++ (launch C S r).tasks) none ∧ Ext S (launch C S r) := by
  obtain ⟨a, hw⟩ := hw
  unfold launch
  simp only [UState.run?, hx]
  split
  · rename_i himm
    have ht : (startRun C S r).tasks = S.tasks := by simp only [startRun, UState.run?, hx]; rfl
    rw [ht]
    refine startRun_ok h hx hw ?_ hab (fun _ => hsub) h.nd (fun t ht => ⟨ht, hr t ht⟩) (fun t ht => .inl ht) (.inr rfl) hina
    obtain ⟨t0, k0, d, ini, e1, e2, -⟩ := (h.sh r x hx).waiting hw hab
    obtain ⟨d', hd', -⟩ := hsub
    rw [e1] at hd'
    obtain ⟨a1, -, -, -⟩ := ents_one hd'
    unfold Config.immediate at himm
    simp only [Bool.and_eq_true, beq_iff_eq] at himm
    have := himm.2
    rw [e2, a1, this]; grind
  · rename_i himm
    refine ⟨h.tasks rfl rfl rfl ?_ (fun t ht => ?_) (fun i y b _ hy hi hb => ?_) (fun i y hy hd => ?_), .same rfl rfl rfl⟩
    rotate_right
    · rcases hd with hd | hd
      · cases hd; rw [hx] at hy; cases hy; exact .inr (.inr hina)
      · exact .inl (.inr (by rw [← List.append_assoc]; exact List.mem_append_left _ hd))
    · rw [← List.append_assoc, List.map_append, List.nodup_append]
      refine ⟨h.nd, by simp, fun i hi j hj => ?_⟩
      simp [Task.run] at hj; subst hj
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
      exact hr t ht
    · rw [← List.append_assoc] at ht
      rcases List.mem_append.mp ht with ht | ht
      · exact .inl ht
      · right
        simp at ht; subst ht
        exact ⟨x, hx, .inr ⟨⟨a, hw⟩, hsub.imp (fun _ h => h.1)⟩, (fun r' e => by cases e), (fun _ _ => by simpa using himm)⟩
    · by_cases e : i = r
      · subst e; rw [hx] at hy; cases hy; exact absurd hi himm
      · rcases h.im i y b (fun h => e (by cases h; rfl)) hy hi hb with ⟨t, ht, e2⟩ | h1
        · refine .inl ⟨t, ?_, e2⟩
          rw [← List.append_assoc]; exact List.mem_append_left _ ht
        · exact .inr h1

/-- **RunTransition keeps the invariant** (sec-runtransition), and the new run belongs to the element, the
    manager and the direction of the request. -/
theorem runTransition_ok {S : St F} (h : I C S S.tasks none) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool)
    (cp pend : Option Nat)
    (hcp : ∀ q, cp = some q → ∃ w, S.u.runs[q]? = some w ∧ w.el = el ∧ w.mgr = m ∧ m.isSome = true ∧ w.intro = !intro) :
    I C (runTransition C S el m c d intro cp pend) (runTransition C S el m c d intro cp pend).tasks none ∧
    Ext S (runTransition C S el m c d intro cp pend) ∧
    ∃ w, (runTransition C S el m c d intro cp pend).u.runs[S.u.runs.length]? = some w ∧ w.el = el ∧ w.mgr = m ∧
      w.intro = intro := by
  obtain ⟨h1, e1, hx, hsub, hina⟩ := pushRun_ok h el m c d intro cp pend hcp
  have ht : (pushRun C S el m c d intro cp pend).tasks = S.tasks := rfl
  have hr : ∀ t ∈ S.tasks, t.run ≠ S.u.runs.length := by
    intro t ht
    obtain ⟨x, hx, -⟩ := h.ts t ht
    have := (List.getElem?_eq_some_iff.mp hx).1; omega
  have hn : (pushRun C S el m c d intro cp pend).u.now = S.u.now := e1.now
  have hs : (pushRun C S el m c d intro cp pend).step = S.step := e1.step
  unfold runTransition
  dsimp only
  generalize pushRun C S el m c d intro cp pend = S1 at h1 e1 hx hsub hina ht hn hs
  have fin : ∀ S2 : St F, I C S2 S2.tasks none ∧ Ext S1 S2 → I C S2 S2.tasks none ∧ Ext S S2 ∧
      ∃ w, S2.u.runs[S.u.runs.length]? = some w ∧ w.el = el ∧ w.mgr = m ∧ w.intro = intro := by
    intro S2 ⟨h2, e2⟩
    obtain ⟨w, hw, hi, -⟩ := e2.rg _ _ hx
    exact ⟨h2, e1.trans e2, w, hw, hi.1, hi.2.1, hi.2.2.1⟩
  split
  · rename_i hd
    apply fin
    refine ⟨h1.tasks rfl rfl rfl ?_ (fun t ht' => ?_) (fun i y b _ hy hi hb => ?_) (fun i y hy hd => ?_), .same rfl rfl rfl⟩
    rotate_right
    · rcases hd with hd | hd
      · cases hd; exact .inl (.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
      · exact .inl (.inr (List.mem_append_left _ (by rw [ht]; exact hd)))
    · rw [ht, List.map_append, List.nodup_append]
      refine ⟨h.nd, by simp, fun i hi j hj => ?_⟩
      simp [Task.run] at hj; subst hj
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
      exact hr t ht
    · rw [ht] at ht'
      rcases List.mem_append.mp ht' with ht' | ht'
      · exact .inl ht'
      · right
        simp at ht'; subst ht'
        refine ⟨_, hx, .inr ⟨⟨_, rfl⟩, d, by rw [hn, hs]; exact hsub⟩, (fun r' e => ?_), (fun _ e => by cases e)⟩
        cases e
        have : (⟨S.u.runs.length, S.u.now, S.step, .request el intro c d⟩ : Ent F) ∈ subL S1.log S.u.runs.length := by
          rw [hsub]; simp [ents]
        exact ⟨_, (List.mem_filter.mp this).1, rfl, el, intro, c, by rw [hd]⟩
    · by_cases e : i = S.u.runs.length
      · subst e; exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
      · rcases h1.im i y b (fun h => e (by cases h; rfl)) hy hi hb with ⟨t, ht', e2⟩ | h1
        · exact .inl ⟨t, List.mem_append_left _ (by rw [ht]; exact ht'), e2⟩
        · exact .inr h1
  · rename_i hd
    apply fin
    refine launch_ok (l := []) (by rw [ht]; exact h1) hx ⟨_, rfl⟩ rfl ⟨d, by rw [hn, hs]; exact hsub, fun _ => rfl⟩ (by rw [ht]; exact hr) (hina (by simpa using hd))

/-! ## The microtask queue -/

/-- **A task keeps the invariant** (sec-runtransition steps 2.b and 6.a). -/
theorem doTask_ok {S : St F} {t : Task} {l : List Task} (h : I C S (t :: (l ++ S.tasks)) none) :
    I C (doTask C S t) (l ++ (doTask C S t).tasks) none ∧ Ext S (doTask C S t) := by
  obtain ⟨x, hx, hd, hr1, hr2⟩ := h.ts t (by simp)
  have hnd := h.nd
  simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
  have hr : ∀ t' ∈ l ++ S.tasks, t'.run ≠ t.run := fun t' ht' e => hnd.1 ⟨t', ht', e⟩
  unfold doTask
  simp only [UState.run?, hx]
  split
  · rename_i hab
    refine ⟨h.tasks rfl rfl rfl hnd.2 (fun t' ht' => .inl (List.mem_cons_of_mem _ ht')) (fun i y a _ hy hi ha => ?_)
      (fun i y hy hd => ?_), .refl _⟩
    rotate_right
    · rcases hd with hd | hd
      · cases hd
      · rcases List.mem_cons.mp hd with hd | hd
        · subst hd; simp only [Task.run] at hx; rw [hx] at hy; cases hy; exact .inr (.inl hab)
        · exact .inl (.inr hd)
    rcases h.im i y a (by simp) hy hi ha with ⟨t', ht', e⟩ | h1
    · rcases List.mem_cons.mp ht' with ht' | ht'
      · subst ht'; subst e
        rw [hx] at hy; cases hy
        right
        refine ⟨hab, ?_⟩
        cases t' with
        | deferred r => exact hr1 r rfl
        | delay r => rw [hr2 r rfl] at hi; cases hi
      · exact .inl ⟨t', ht', e⟩
    · exact .inr h1
  · rename_i hab
    have hab : x.aborted = false := by simpa using hab
    rcases hd with hd | ⟨hw, d, hsub⟩
    · rw [hab] at hd; cases hd
    · cases t with
      | deferred r =>
        have hdt : d = true := by
          obtain ⟨e, he, hr', a, b, c, hact⟩ := hr1 r rfl
          have : e ∈ subL S.log r := List.mem_filter.mpr ⟨he, by simp [hr']⟩
          simp only [Task.run] at hsub
          rw [hsub] at this
          have := (mem_ents this).2.2.2
          rw [hact] at this; simp at this; exact this.2.2.2
        simp only [Task.run] at hx hsub hr
        have h2 : I C S (l ++ S.tasks) (some r) := by
          refine h.tasks rfl rfl rfl hnd.2 (fun t' ht' => .inl (List.mem_cons_of_mem _ ht')) (fun i y a he hy hi ha => ?_)
            (fun i y hy hd => ?_)
          rotate_right
          · rcases hd with hd | hd
            · cases hd
            · rcases List.mem_cons.mp hd with hd | hd
              · cases hd; exact .inl (.inl rfl)
              · exact .inl (.inr hd)
          rcases h.im i y a (by simp) hy hi ha with ⟨t', ht', e⟩ | h1
          · rcases List.mem_cons.mp ht' with ht' | ht'
            · subst ht'; exact absurd (congrArg some e) he
            · exact .inl ⟨t', ht', e⟩
          · exact .inr h1
        have hcr : x.cp ≠ some r := fun e => absurd (h.cp r x r hx e).1 (Nat.lt_irrefl r)
        obtain ⟨g1, g2⟩ := deactCp_get S.u x.cp
        obtain ⟨h3, e3⟩ := h2.quiet (S' := { S with u := deactCp S.u x.cp }) (q_deactCp S.u x.cp) rfl rfl
        have hn : (deactCp S.u x.cp).now = S.u.now := e3.now
        obtain ⟨h4, e4⟩ := launch_ok (S := { S with u := deactCp S.u x.cp }) (l := l) h3 ((g1 r hcr).trans hx) hw hab
          ⟨d, by simp only [hn]; exact hsub, fun h => by rw [hdt] at h; cases h⟩ hr g2
        exact ⟨h4, e3.trans e4⟩
      | delay r =>
        have himm := hr2 r rfl
        dsimp only
        simp only [Task.run] at hx hsub hr
        have drop : I C S (l ++ S.tasks) none := by
          refine h.tasks rfl rfl rfl hnd.2 (fun t' ht' => .inl (List.mem_cons_of_mem _ ht')) (fun i y a _ hy hi ha => ?_)
            (fun i y hy hd => ?_)
          rotate_right
          · rcases hd with hd | hd
            · cases hd
            · rcases List.mem_cons.mp hd with hd | hd
              · cases hd
              · exact .inl (.inr hd)
          rcases h.im i y a (by simp) hy hi ha with ⟨t', ht', e⟩ | h1
          · rcases List.mem_cons.mp ht' with ht' | ht'
            · subst ht'; simp only [Task.run] at e; subst e; rw [hx] at hy; cases hy; rw [himm] at hi; cases hi
            · exact .inl ⟨t', ht', e⟩
          · exact .inr h1
        split
        · rename_i hc
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          have hq : Q none S.u (S.u.setRun r (fun y => { y with styled := (C.cfg x.cfg).css })) :=
            q_setRun S.u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun _ _ => rfl)
          have hsame : ∀ y y', S.u.runs[r]? = some y →
              (S.u.setRun r (fun y => { y with styled := (C.cfg x.cfg).css })).runs[r]? = some y' → y'.phase = y.phase := by
            intro y y' hy hy'
            obtain ⟨y0, hy0, -, hp⟩ := hq.rg r y' hy'
            rw [hy] at hy0; cases hy0; exact hp (by simp)
          constructor
          · refine drop.step (r := r) (as := initActs C x) hq.weak rfl rfl (.inl (List.getElem?_eq_some_iff.mp hx).1)
              (fun y y' hy hy' _ => hsame y y' hy hy') (fun y y' hy hy' => ?_)
              (fun b hb hf => by rw [(initActs_plain hb).2] at hf; cases hf) drop.nd
              (fun t' ht' => ⟨ht', fun e => absurd e (hr t' ht')⟩) (fun t' ht' => .inl ht') (.inl rfl)
              (fun y' a _ hy' hi ha => ?_) (fun y _ c _ hy _ hc' _ => by rw [hx] at hy; cases hy; rw [hc.2] at hc'; cases hc')
            · rw [hx] at hy; cases hy
              obtain ⟨y0, hy0, hid, hp⟩ := hq.rg r y' hy'
              rw [hx] at hy0; cases hy0
              refine Shape.mono (x := x) ?_ (hq.froz (fun _ e => by cases e)) hid (hp (by simp))
              obtain ⟨t0, k0, d0, ini, e1, e2, -⟩ := (h.sh r x hx).waiting hw.choose_spec hab
              rw [hsub]
              have hwt : x.phase = .wait (S.u.now + (C.cfg x.cfg).delay) := by
                rw [hsub] at e1
                rw [hw.choose_spec, e2, (ents_one e1.symm).1]
              refine ⟨S.u.now, S.step, d, _, [], [], by simp, .inr ⟨rfl, hc.1, hc.2, himm⟩, by rw [hwt]; exact .wait,
                (fun h => absurd rfl h), (fun _ h => by cases h)⟩
            · obtain ⟨y0, hy0, hid, -⟩ := hq.rg r y' hy'
              rw [hx] at hy0; cases hy0
              rw [hid.2.2.2.1, himm] at hi; cases hi
          · exact .of_q (r := r) (as := initActs C x) hq.weak rfl rfl (fun b hb => (initActs_plain hb).1)
              (fun y y' hy hy' => ⟨fun _ => hsame y y' hy hy', fun _ => .inl (hsame y y' hy hy')⟩)
              (fun b hb hf => by rw [(initActs_plain hb).2] at hf; cases hf)
        · exact ⟨drop, .refl _⟩

theorem doTasks_ok : ∀ (l : List Task) {S : St F}, I C S (l ++ S.tasks) none →
    I C (l.foldl (doTask C) S) (l.foldl (doTask C) S).tasks none ∧ Ext S (l.foldl (doTask C) S)
  | [], S, h => ⟨h, .refl _⟩
  | t :: l, S, h => by
    obtain ⟨h1, e1⟩ := doTask_ok (l := l) h
    obtain ⟨h2, e2⟩ := doTasks_ok l h1
    exact ⟨h2, e1.trans e2⟩

theorem drain1_ok {S : St F} (h : I C S S.tasks none) : I C (drain1 C S) (drain1 C S).tasks none ∧ Ext S (drain1 C S) := by
  unfold drain1
  have h0 : I C { S with tasks := [] } (S.tasks ++ ({ S with tasks := [] } : St F).tasks) none := by
    rw [List.append_nil]; exact h.same rfl rfl rfl
  obtain ⟨h1, e1⟩ := doTasks_ok S.tasks h0
  exact ⟨h1, (Ext.same (S := S) (S' := { S with tasks := [] }) rfl rfl rfl).trans e1⟩

theorem startRun_tasks (S : St F) (r : Nat) : (startRun C S r).tasks = S.tasks := by
  unfold startRun; split <;> rfl

/-- After a drain only delays are left, and a second one empties the queue. -/
theorem drain_tasks (S : St F) : (drain C S).tasks = [] := by
  have one : ∀ (S : St F) (t : Task), (∀ t' ∈ S.tasks, ∃ r, t' = .delay r) →
      (∀ t' ∈ (doTask C S t).tasks, ∃ r, t' = .delay r) ∧ ((∃ r, t = .delay r) → (doTask C S t).tasks = S.tasks) := by
    intro S t h
    have hl : ∀ (S : St F), (∀ t' ∈ S.tasks, ∃ r, t' = .delay r) → ∀ r, ∀ t' ∈ (launch C S r).tasks, ∃ r, t' = .delay r := by
      intro S h r
      unfold launch
      split
      · exact h
      · split
        · rw [startRun_tasks]; exact h
        · intro t' ht'
          rcases List.mem_append.mp ht' with ht' | ht'
          · exact h t' ht'
          · exact ⟨r, by simpa using ht'⟩
    unfold doTask
    split
    · exact ⟨h, fun _ => rfl⟩
    · split
      · exact ⟨h, fun _ => rfl⟩
      · cases t with
        | deferred r => rename_i x _ _; exact ⟨hl { S with u := deactCp S.u x.cp } h r, fun ⟨_, e⟩ => by cases e⟩
        | delay r =>
          dsimp only
          split <;> exact ⟨h, fun _ => rfl⟩
  have many : ∀ (l : List Task) (S : St F), (∀ t' ∈ S.tasks, ∃ r, t' = .delay r) →
      (∀ t' ∈ (l.foldl (doTask C) S).tasks, ∃ r, t' = .delay r) ∧
      ((∀ t ∈ l, ∃ r, t = .delay r) → (l.foldl (doTask C) S).tasks = S.tasks) := by
    intro l
    induction l with
    | nil => intro S h; exact ⟨h, fun _ => rfl⟩
    | cons t l ih =>
      intro S h
      obtain ⟨a, b⟩ := one S t h
      obtain ⟨c, d⟩ := ih (doTask C S t) a
      exact ⟨c, fun hl => (d (fun t' ht' => hl t' (by simp [ht']))).trans (b (hl t (by simp)))⟩
  unfold drain
  have h1 : ∀ t' ∈ (drain1 C S).tasks, ∃ r, t' = .delay r := (many S.tasks _ (by simp)).1
  generalize drain1 C S = S1 at h1
  exact (many S1.tasks _ (by simp)).2 h1

/-- **Draining the queue keeps the invariant** (sec-flush), and no task is left. -/
theorem drain_ok {S : St F} (h : I C S S.tasks none) : I C (drain C S) [] none ∧ Ext S (drain C S) := by
  have ht := drain_tasks (C := C) S
  unfold drain at ht ⊢
  obtain ⟨h1, e1⟩ := drain1_ok h
  obtain ⟨h2, e2⟩ := drain1_ok h1
  rw [ht] at h2
  exact ⟨h2, e1.trans e2⟩

/-! ## TransitionIn, TransitionOut and ApplyAnimation -/

/-- The two properties that every operation of a flush keeps. -/
abbrev Ok (C : Ctx F) (S S' : St F) : Prop := I C S S.tasks none → I C S' S'.tasks none ∧ Ext S S'

theorem Ok.refl (S : St F) : Ok C S S := fun h => ⟨h, .refl S⟩
theorem Ok.trans {S1 S2 S3 : St F} (h1 : Ok C S1 S2) (h2 : Ok C S2 S3) : Ok C S1 S3 := fun h => by
  obtain ⟨a, b⟩ := h1 h
  obtain ⟨c, d⟩ := h2 a
  exact ⟨c, b.trans d⟩

/-- An operation that only aborts and deactivates runs, and empties fields of managers. -/
theorem Ok.u {S S' : St F} (hq : Q none S.u S'.u) (hl : S'.log = S.log) (hs : S'.step = S.step)
    (ht : S'.tasks = S.tasks) : Ok C S S' := fun h => by rw [ht]; exact h.quiet hq hl hs

/-- ResetRun of an aborted run (sec-resetrun). -/
theorem resetRun_ok (S : St F) (r : Nat) (ha : ∀ x, S.u.runs[r]? = some x → x.aborted = true) :
    Ok C S (resetRun C S r) := fun h => by
  unfold resetRun
  simp only [UState.run?]
  cases hx : S.u.runs[r]? with
  | none => exact ⟨h, .refl _⟩
  | some x =>
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hab := ha x hx
      constructor
      · refine h.step (r := r) (as := [.tick .reset 1 0]) (.refl _ _) rfl rfl (.inl (List.getElem?_eq_some_iff.mp hx).1)
          (fun y y' hy hy' _ => by change S.u.runs[r]? = some y' at hy'; rw [hy] at hy'; cases hy'; rfl)
          (fun y y' hy hy' => ?_) (fun b hb hf => by simp at hb; subst hb; cases hf) h.nd
          (fun t ht => ⟨ht, fun _ y' hy' => .inl (ha y' hy')⟩) (fun t ht => .inl ht) (.inl rfl)
          (fun y' a _ hy' hi hp => ?_)
          (fun y y' c w hy hy' hc' hw => by
            change S.u.runs[r]? = some y' at hy'
            rw [hy] at hy'; cases hy'
            obtain ⟨-, w0, hw0, -, -, -, -, f⟩ := h.cp r y c hy hc'
            rw [hw] at hw0; cases hw0
            exact f.imp id (fun ⟨g1, g2, _⟩ => ⟨g1, by rw [add_log]; exact g2.app _, .inl (ha y hy)⟩))
        · change S.u.runs[r]? = some y' at hy'
          rw [hx] at hy hy'; cases hy; cases hy'
          obtain ⟨t0, k0, d, ini, body, rs, h1, h2, h3, h4, h5⟩ := h.sh r x hx
          refine ⟨t0, k0, d, ini, body, rs ++ ents r S.u.now S.step [.tick .reset 1 0], by rw [h1]; simp [St.add], h2, h3,
            fun _ => ⟨hab, hc.1⟩, fun e he => ?_⟩
          rcases List.mem_append.mp he with he | he
          · exact h5 e he
          · have := (mem_ents he).2.2.2; simpa using this
        · change S.u.runs[r]? = some y' at hy'
          rcases h.im r y' a (by simp) hy' hi hp with h1 | ⟨h1, h2⟩
          · exact .inl h1
          · exact .inr ⟨h1, by rw [add_log]; exact h2.app _⟩
      · exact .of_q (r := r) (as := [.tick .reset 1 0]) (.refl _ _) rfl rfl
          (fun b hb => by simp at hb; subst hb; rfl)
          (fun y y' hy hy' => by change S.u.runs[r]? = some y' at hy'; rw [hy] at hy'; cases hy'; exact ⟨fun _ => rfl, fun _ => .inl rfl⟩)
          (fun b hb hf => by simp at hb; subst hb; cases hf)
    · exact ⟨h, .refl _⟩

/-- A manager gets a new run of its own (sec-transitionin step 6, sec-transitionout step 4). -/
theorem I.setMgr {S : St F} {P : List Task} (h : I C S P none) (m r : Nat) (b : Bool) (el : Nat)
    (hr : ∃ w, S.u.runs[r]? = some w ∧ w.el = el ∧ w.mgr = some m ∧ w.intro = b)
    (hel : ∀ y, S.u.mgrs[m]? = some y → y.el = el) :
    I C { S with u := S.u.setMgr m (fun y => if b then { y with introRun := some r } else { y with outroRun := some r }) } P none := by
  obtain ⟨w0, hw0, e1, e2, e3⟩ := hr
  refine ⟨h.sh, h.out, h.tm, fun i y' q hy' hq => ?_, fun i y' q hy' hq => ?_, h.cp, h.nf, h.nd, h.ts, h.im⟩
  · obtain ⟨y, hy, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ := MotionU.Rows091321.setMgr_get S.u m _ i y' hy'
    · subst a1; subst a2
      cases b
      · exact h.mi m y q hy hq
      · simp at hq; subst hq; exact ⟨w0, hw0, by rw [e1, ← hel y hy]; rfl, e2, e3⟩
    · subst a2; exact h.mi i _ q hy hq
  · obtain ⟨y, hy, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ := MotionU.Rows091321.setMgr_get S.u m _ i y' hy'
    · subst a1; subst a2
      cases b
      · simp at hq; subst hq; exact ⟨w0, hw0, by rw [e1, ← hel y hy]; rfl, e2, e3⟩
      · exact h.mo m y q hy hq
    · subst a2; exact h.mo i _ q hy hq

end SvelteRender.Pkg13Transitions05
