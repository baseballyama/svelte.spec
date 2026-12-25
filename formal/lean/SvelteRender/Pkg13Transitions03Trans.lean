/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: TransitionIn, TransitionOut and the tasks of deferred
  configurations keep the invariant (sec-transitionin, sec-transitionout, sec-transition-deferred).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Start

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## What an operation leaves alone -/

/-- The frame of an operation: managers and elements are only added, with the elements of new managers new; a manager
    not in `M` whose last run is no intro still has none; only the managers in `D` stop existing. -/
structure Fr (S S' : St F) (M D : Nat → Prop) : Prop where
  mlen : S.u.mgrs.length ≤ S'.u.mgrs.length
  ilen : S.u.info.length ≤ S'.u.info.length
  old : ∀ (m : Nat) (y' : UMgr), S'.u.mgrs[m]? = some y' → m < S.u.mgrs.length → ∃ y : UMgr, S.u.mgrs[m]? = some y ∧
    y'.el = y.el ∧ y'.dir = y.dir ∧ (y'.alive = y.alive ∨ D m ∧ y'.alive = false)
  new : ∀ (m : Nat) (y' : UMgr), S'.u.mgrs[m]? = some y' → S.u.mgrs.length ≤ m → S.u.info.length ≤ y'.el
  failed : S'.u.failed = false → S.u.failed = false
  ni : S'.u.failed = false → ∀ m, ¬ M m → m < S.u.mgrs.length → NI S.hist m → NI S'.hist m
  hist : ∃ p, S'.hist = p ++ S.hist ∧ .flushStart ∉ p
  effs : ∀ m ∈ S'.effs, m ∈ S.effs ∨ S.u.mgrs.length ≤ m

theorem Fr.refl (S : St F) (M D : Nat → Prop) : Fr S S M D :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ y' h _ => ⟨y', h, rfl, rfl, .inl rfl⟩,
    fun _ _ h hl => absurd (List.getElem?_eq_some_iff.mp h).1 (Nat.not_lt.mpr hl), id, fun _ _ _ _ h => h,
    ⟨[], rfl, by simp⟩, fun _ h => .inl h⟩

theorem Fr.mono {S S' : St F} {M M' D D' : Nat → Prop} (h : Fr S S' M D) (h1 : ∀ m, M m → M' m)
    (h2 : ∀ m, D m → D' m) : Fr S S' M' D' :=
  ⟨h.mlen, h.ilen, fun m y' h3 h4 => by
      obtain ⟨y, a, b, c, d⟩ := h.old m y' h3 h4
      exact ⟨y, a, b, c, d.imp id (fun e => ⟨h2 m e.1, e.2⟩)⟩,
    h.new, h.failed, fun hf m hm => h.ni hf m (fun e => hm (h1 m e)), h.hist, h.effs⟩

theorem Fr.trans' {S1 S2 S3 : St F} {M M' D : Nat → Prop} (h1 : Fr S1 S2 M D) (h2 : Fr S2 S3 M' D)
    (hM : ∀ m, m < S1.u.mgrs.length → M' m → M m) : Fr S1 S3 M D := by
  refine ⟨Nat.le_trans h1.mlen h2.mlen, Nat.le_trans h1.ilen h2.ilen, fun m y3 h hl => ?_, fun m y3 h hl => ?_,
    fun h => h1.failed (h2.failed h), fun hf m hm hl hn => ?_, ?_, fun m hm => ?_⟩
  · obtain ⟨y2, e2, a, b, c⟩ := h2.old m y3 h (Nat.lt_of_lt_of_le hl h1.mlen)
    obtain ⟨y1, e1, a', b', c'⟩ := h1.old m y2 e2 hl
    refine ⟨y1, e1, a.trans a', b.trans b', ?_⟩
    rcases c with c | c
    · rw [c]; exact c'
    · exact .inr c
  · by_cases hl2 : m < S2.u.mgrs.length
    · obtain ⟨y2, e2, a, b, c⟩ := h2.old m y3 h hl2
      rw [a]; exact h1.new m y2 e2 hl
    · exact Nat.le_trans h1.ilen (h2.new m y3 h (Nat.not_lt.mp hl2))
  · exact h2.ni hf m (fun h => hm (hM m hl h)) (Nat.lt_of_lt_of_le hl h1.mlen) (h1.ni (h2.failed hf) m hm hl hn)
  · obtain ⟨p1, e1, q1⟩ := h1.hist
    obtain ⟨p2, e2, q2⟩ := h2.hist
    exact ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc], fun h => (List.mem_append.mp h).elim q2 q1⟩
  · rcases h2.effs m hm with h | h
    · exact h1.effs m h
    · exact .inr (Nat.le_trans h1.mlen h)

theorem Fr.trans {S1 S2 S3 : St F} {M D : Nat → Prop} (h1 : Fr S1 S2 M D) (h2 : Fr S2 S3 M D) : Fr S1 S3 M D :=
  h1.trans' h2 (fun _ _ => id)

theorem lastRun_append {p h : List Ev} {m : Nat} (hp : ∀ r i c, .run r m i c ∉ p) : lastRun (p ++ h) m = lastRun h m := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have ih := ih (fun r i c hm => hp r i c (List.mem_cons_of_mem _ hm))
    cases e with
    | run r m' i c =>
      simp only [List.cons_append, lastRun]
      split
      · rename_i e; subst e; exact absurd (List.mem_cons_self ..) (hp r i c)
      · exact ih
    | _ => exact ih

/-- An operation that keeps the managers and the elements. -/
theorem Fr.of {S S' : St F} {M D : Nat → Prop} (h : Same S S') (h1 : S'.u.info = S.u.info)
    (h2 : S'.u.failed = false → S.u.failed = false) (h3 : S'.effs = S.effs) {p : List Ev} (hp : S'.hist = p ++ S.hist)
    (hs : .flushStart ∉ p) (hr : S'.u.failed = false → ∀ m, ¬ M m → NI S.hist m → NI S'.hist m) : Fr S S' M D :=
  ⟨Nat.le_of_eq h.1.symm, by rw [h1]; exact Nat.le_refl _, fun m y' hy _ => by
      obtain ⟨y, a, b, c, d⟩ := h.2 m y' hy; exact ⟨y, a, b, c, .inl d⟩,
    fun m y' hy hl => absurd (List.getElem?_eq_some_iff.mp hy).1 (Nat.not_lt.mpr (by rw [h.1]; exact hl)), h2,
    fun hf m hm _ => hr hf m hm, ⟨p, hp, hs⟩, fun m hm => .inl (by rw [← h3]; exact hm)⟩

theorem Qt.fr {S S' : St F} (h : Qt S S') (M D : Nat → Prop) : Fr S S' M D := by
  obtain ⟨p, e, q⟩ := h.hist
  refine .of h.same h.info (by rw [h.failed]; exact id) h.effs e (fun hm => ?_) (fun _ m _ hn => ?_)
  · obtain ⟨_, _, e⟩ := q _ hm; cases e
  · unfold NI; rw [e, lastRun_append (fun r i c hm => by obtain ⟨_, _, e⟩ := q _ hm; cases e)]; exact hn

/-! ## Changes of the managers -/

/-- [[IntroRun]] and [[OutroRun]] are set (steps 6 and 4 of sec-transitionin and sec-transitionout). -/
theorem Inv.setRuns {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X : Option Nat}
    (I : Inv C S E K P X none) {m : Nat} {f : UMgr → UMgr}
    (hf : ∀ y, (f y).el = y.el ∧ (f y).dir = y.dir ∧ (f y).alive = y.alive ∧ (f y).cfg = y.cfg)
    (hr : ∀ (y : UMgr) (r : Nat), S.u.mgrs[m]? = some y → (f y).introRun = some r ∨ (f y).outroRun = some r →
      r < S.u.runs.length)
    (hp : ∀ (y : UMgr) (r : Nat), S.u.mgrs[m]? = some y → lastRun S.hist m = some (r, true) →
      y.introRun = some r ∨ X = some r → (f y).introRun = some r)
    (hX : ∀ (r : Nat) (x : URun F) (m' : Nat), X = some r → S.u.runs[r]? = some x → x.mgr = some m' → m' = m) :
    Inv C { S with u := S.u.setMgr m f } E K P none none := by
  have old : ∀ {m' : Nat} {y' : UMgr}, (S.u.setMgr m f).mgrs[m']? = some y' →
      ∃ y : UMgr, S.u.mgrs[m']? = some y ∧ y' = if m' = m then f y else y := by
    intro m' y' h
    simp only [UState.setMgr, List.getElem?_modify] at h
    cases hx : S.u.mgrs[m']? with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      refine ⟨x, rfl, ?_⟩
      rw [← h]
      by_cases e : m' = m
      · subst e; simp
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  have new : ∀ {m' : Nat} {y : UMgr}, S.u.mgrs[m']? = some y →
      (S.u.setMgr m f).mgrs[m']? = some (if m' = m then f y else y) := by
    intro m' y h
    simp only [UState.setMgr, List.getElem?_modify, h, Option.map_eq_map, Option.map_some]
    by_cases e : m' = m
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  have keep : ∀ (m' : Nat) (y : UMgr), (if m' = m then f y else y).el = y.el ∧ (if m' = m then f y else y).dir = y.dir ∧
      (if m' = m then f y else y).alive = y.alive ∧ (if m' = m then f y else y).cfg = y.cfg := by
    intro m' y; split
    · exact hf y
    · exact ⟨rfl, rfl, rfl, rfl⟩
  have len : (S.u.setMgr m f).mgrs.length = S.u.mgrs.length := by simp [UState.setMgr]
  constructor
  · exact I.valid
  · exact I.env
  · exact I.src
  · exact I.dinv
  · exact I.dasg
  · exact I.loc
  · intro m' y' hy'
    obtain ⟨y, hy, rfl⟩ := old hy'
    rw [(keep m' y).2.2.2]; exact I.cfg m' y hy
  · exact I.nconfs
  · exact I.confs
  · exact I.objs
  · intro m' el d i hm
    obtain ⟨y, hy, e1, e2⟩ := I.reqs m' el d i hm
    exact ⟨_, new hy, (keep m' y).1.trans e1, (keep m' y).2.1.trans e2⟩
  · intro r m' i cid hm; simp only [len]; exact I.runs r m' i cid hm
  · exact I.defs
  · intro r x hx
    obtain ⟨m', cid, y, h1, h2, h3, h4, h5, h6⟩ := I.info r x hx
    exact ⟨m', cid, _, h1, h2, new h3, by rw [(keep m' y).2.1]; exact h4, h5, h6⟩
  · intro r x m' hx hm hi ha hb hfin
    obtain ⟨h1, y, h2, h3⟩ := I.prog r x m' hx hm hi ha hb hfin
    refine ⟨h1, _, new h2, .inl ?_⟩
    by_cases e : m' = m
    · subst e; rw [ite_eq_left rfl]; exact hp y r h2 h1 h3
    · rw [ite_eq_right e]
      exact h3.elim id (fun h => absurd (hX r x m' h hx hm) e)
  · intro m' y' r hy' h
    obtain ⟨y, hy, rfl⟩ := old hy'
    by_cases e : m' = m
    · subst e; rw [ite_eq_left rfl] at h; exact hr y r hy h
    · rw [ite_eq_right e] at h; exact I.rr m' y r hy h
  · exact I.nothrow
  · intro m' y' hy' ha
    obtain ⟨y, hy, rfl⟩ := old hy'
    rw [(keep m' y).2.2.1] at ha
    rw [(keep m' y).1]; exact I.doc m' y hy ha
  · intro m' hm
    obtain ⟨y, hy, h1, h2, h3⟩ := I.effs m' hm
    exact ⟨_, new hy, (keep m' y).2.2.1.trans h1, by rw [(keep m' y).2.1]; exact h2, by rw [(keep m' y).1]; exact h3⟩
  · exact I.live
  · exact I.tasks
  · exact I.tnd

/-- A request of a transition (sec-transitionin, sec-transitionout). -/
theorem Inv.request {C : Ctx F} {S : St F} {E E' : List Nat} {K : List Task} {P P' : List Nat}
    (I : Inv C S E K P none none) (hR : Ready S.hist) {m : Nat} {x : UMgr} {i : Bool} (hm : S.u.mgrs[m]? = some x)
    (hf : S.u.failed = false) (hmk : Marker S.hist x.el i) {u : UState F}
    (h1 : u.env = S.u.env) (h2 : u.els = S.u.els) (h3 : u.runs = S.u.runs) (h3' : u.failed = S.u.failed)
    (h4 : u.mgrs.length = S.u.mgrs.length)
    (h5 : ∀ (m' : Nat) (y' : UMgr), u.mgrs[m']? = some y' → ∃ y : UMgr, S.u.mgrs[m']? = some y ∧ y'.el = y.el ∧
      y'.dir = y.dir ∧ y'.alive = y.alive ∧ y'.introRun = y.introRun ∧ y'.outroRun = y.outroRun ∧
      y'.cfg = if m = m' ∧ i = false ∧ x.dir.isOut = false then none else y.cfg)
    (hE : ∀ m' ∈ E, m' ∈ E' ∨ (m' = m ∧ i = true)) (hE' : ∀ m' ∈ E', m' ∈ E)
    (hP : ∀ m' ∈ P, m' ∈ P' ∨ (m' = m ∧ i = false)) :
    Inv C { S with u, hist := .request m x.el x.dir i :: S.hist } E' K P' none none := by
  have back : ∀ (m' : Nat) (y : UMgr), S.u.mgrs[m']? = some y → ∃ y' : UMgr, u.mgrs[m']? = some y' ∧
      y'.el = y.el ∧ y'.dir = y.dir ∧ y'.alive = y.alive ∧ y'.introRun = y.introRun := by
    intro m' y hy
    have hlt := (List.getElem?_eq_some_iff.mp hy).1
    rw [← h4] at hlt
    obtain ⟨y0, e0, a1, a2, a3, a4, _, _⟩ := h5 m' _ (List.getElem?_eq_getElem hlt)
    rw [hy] at e0; cases e0
    exact ⟨_, List.getElem?_eq_getElem hlt, a1, a2, a3, a4⟩
  constructor
  · exact ⟨⟨hmk, I.nothrow.mp hf⟩, hR _, I.valid⟩
  · intro v; have := I.env v; simp only [UState.var, h1, valOf] at this ⊢; exact this
  · exact I.src
  · exact I.dinv
  · exact I.dasg
  · exact I.loc
  · intro m' y' hy'
    obtain ⟨y, hy, _, _, _, _, _, h⟩ := h5 m' y' hy'
    rw [h]; simp only [cfgOf]
    by_cases e : m = m' ∧ i = false ∧ x.dir.isOut = false
    · rw [ite_eq_left e, ite_eq_left e]; rfl
    · rw [ite_eq_right e, ite_eq_right e]; exact I.cfg m' y hy
  · exact I.nconfs
  · intro m' c' hc'; exact I.confs m' c' (by simpa using hc')
  · intro m' c' id hc' e; exact I.objs m' c' id (by simpa using hc') e
  · intro m' el d i' hm'
    simp only [List.mem_cons, Ev.request.injEq] at hm'
    rcases hm' with ⟨rfl, rfl, rfl, _⟩ | hm'
    · obtain ⟨y', hy', k1, k2, _⟩ := back _ x hm
      exact ⟨y', hy', k1, k2⟩
    · obtain ⟨y, hy, e1, e2⟩ := I.reqs m' el d i' hm'
      obtain ⟨y', hy', k1, k2, _⟩ := back m' y hy
      exact ⟨y', hy', k1.trans e1, k2.trans e2⟩
  · intro r m' i cid hm; have := I.runs r m' i cid (by simpa using hm); simp only [h3, h4]; exact this
  · intro r i c' hm; have := I.defs r i c' (by simpa using hm); simp only [h3]; exact this
  · intro r z hz
    simp only [h3] at hz
    obtain ⟨m', cid, y, e1, e2, e3, e4, e5, e6⟩ := I.info r z hz
    obtain ⟨y', hy', _, k2, _⟩ := back m' y e3
    exact ⟨m', cid, y', e1, List.mem_cons_of_mem _ e2, hy', by rw [k2]; exact e4, e5, e6⟩
  · intro r z m' hz hm hi ha hb hf
    simp only [h3] at hz
    obtain ⟨e1, y, e2, e3⟩ := I.prog r z m' hz hm hi ha hb hf
    obtain ⟨y', hy', _, _, _, k4⟩ := back m' y e2
    exact ⟨e1, y', hy', by rw [k4]; exact e3⟩
  · intro m' y' r hy' hr
    obtain ⟨y, hy, _, _, _, k4, k5, _⟩ := h5 m' y' hy'
    simp only [h3]; exact I.rr m' y r hy (by rw [← k4, ← k5]; exact hr)
  · refine Iff.trans (by rw [h3']) (I.nothrow.trans ⟨fun g m' c hc => g m' c (by simpa using hc),
      fun g m' c hc => g m' c (List.mem_cons_of_mem _ hc)⟩)
  · intro m' y' hy' ha
    obtain ⟨y, hy, k1, _, k3, _⟩ := h5 m' y' hy'
    have := I.doc m' y hy (by rw [← k3]; exact ha)
    simp only [St.inDoc, h2, k1] at this ⊢; exact this
  · intro m' hm
    obtain ⟨y, hy, e1, e2, es, ms, e3, e4⟩ := I.effs m' (hE' m' hm)
    obtain ⟨y', hy', k1, k2, k3, _⟩ := back m' y hy
    exact ⟨y', hy', k3.trans e1, by rw [k2]; exact e2, es, ms, by rw [k1]; exact e3, by simpa [seg] using e4⟩
  · intro _
    obtain ⟨l1, l2⟩ := I.live hf
    refine ⟨fun es ms h m' hm' => ?_, fun es ms h m' hm' => ?_⟩
    · rcases l1 es ms (by simpa [seg] using h) m' hm' with h | ⟨el, d, h⟩
      · rcases hE m' h with h | ⟨rfl, rfl⟩
        · exact .inl h
        · exact .inr ⟨_, _, by simp [seg]; exact .inl ⟨rfl, rfl⟩⟩
      · exact .inr ⟨el, d, by simp [seg, h]⟩
    · rcases l2 es ms (by simpa [seg] using h) m' hm' with h | ⟨el, d, h⟩
      · rcases hP m' h with h | ⟨rfl, rfl⟩
        · exact .inl h
        · exact .inr ⟨_, _, by simp [seg]; exact .inl ⟨rfl, rfl⟩⟩
      · exact .inr ⟨el, d, by simp [seg, h]⟩
  · intro t hm
    obtain ⟨x, m', cid, e1, e2, e3, e4, e5⟩ := I.tasks t hm
    exact ⟨x, m', cid, by simp only [h3]; exact e1, e2, by simpa [seg] using e3, e4, e5⟩
  · exact I.tnd

/-- Once a transition function has thrown, nothing has to be requested any more. -/
theorem Inv.failE {C : Ctx F} {S : St F} {E E' : List Nat} {K : List Task} {P P' : List Nat} {X Y : Option Nat}
    (I : Inv C S E K P X Y) (hf : S.u.failed = true) (hE' : ∀ m' ∈ E', m' ∈ E) : Inv C S E' K P' X Y :=
  ⟨I.valid, I.env, I.src, I.dinv, I.dasg, I.loc, I.cfg, I.nconfs, I.confs, I.objs, I.reqs, I.runs, I.defs, I.info,
    I.prog, I.rr, I.nothrow, I.doc, fun m hm => I.effs m (hE' m hm), fun h => (by rw [hf] at h; cases h), I.tasks, I.tnd⟩

/-! ## RunTransition -/

theorem pushRun_get {S : St F} {el m : Nat} {i : Bool} {cp pend : Option Nat} (hcp : ∀ c, cp = some c → c < S.u.runs.length)
    {r : Nat} {x' : URun F} (h : (pushRun S el m i cp pend).u.runs[r]? = some x') :
    (r = S.u.runs.length ∧ x' = ⟨el, some m, i, 0, cp, .wait S.u.now, true, false, false, pend⟩) ∨
    ∃ x : URun F, S.u.runs[r]? = some x ∧ x' = if cp = some r then { x with active := false } else x := by
  have key : ∀ {x : URun F}, (S.u.runs ++ [⟨el, some m, i, 0, cp, .wait S.u.now, true, false, false, pend⟩])[r]? = some x →
      (r = S.u.runs.length ∧ x = ⟨el, some m, i, 0, cp, .wait S.u.now, true, false, false, pend⟩) ∨
      S.u.runs[r]? = some x := by
    intro x hx
    rcases Nat.lt_or_ge r S.u.runs.length with hl | hl
    · rw [List.getElem?_append_left hl] at hx; exact .inr hx
    · rw [List.getElem?_append_right hl] at hx
      cases hk : r - S.u.runs.length with
      | zero => rw [hk] at hx; simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
                exact .inl ⟨by omega, hx.symm⟩
      | succ k => rw [hk] at hx; simp at hx
  unfold pushRun at h
  cases cp with
  | none =>
    rcases key h with ⟨h1, h2⟩ | h1
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨x', h1, by simp⟩
  | some q =>
    obtain ⟨x, hx, rfl⟩ := setRun_get h
    rcases key hx with ⟨h1, h2⟩ | h1
    · left
      rw [ite_eq_right (by have := hcp q rfl; omega)]; exact ⟨h1, h2⟩
    · right
      refine ⟨x, h1, ?_⟩
      by_cases e : r = q
      · subst e; simp
      · rw [ite_eq_right e, ite_eq_right (fun h => e (Option.some.inj h).symm)]

theorem pushRun_new {S : St F} {el m : Nat} {i : Bool} {cp pend : Option Nat} (hcp : ∀ c, cp = some c → c < S.u.runs.length) :
    (pushRun S el m i cp pend).u.runs[S.u.runs.length]? =
      some ⟨el, some m, i, 0, cp, .wait S.u.now, true, false, false, pend⟩ := by
  unfold pushRun
  cases cp with
  | none => simp
  | some q =>
    have := hcp q rfl
    simp only [UState.setRun, List.getElem?_modify, ite_eq_right (show ¬ q = S.u.runs.length by omega)]
    simp

theorem pushRun_len {S : St F} {el m : Nat} {i : Bool} {cp pend : Option Nat} :
    (pushRun S el m i cp pend).u.runs.length = S.u.runs.length + 1 := by
  unfold pushRun; cases cp <;> simp [UState.setRun]

theorem pushRun_keep {S : St F} {el m : Nat} {i : Bool} {cp pend : Option Nat} (hcp : ∀ c, cp = some c → c < S.u.runs.length)
    {r : Nat} {x : URun F} (h : S.u.runs[r]? = some x) :
    (pushRun S el m i cp pend).u.runs[r]? = some (if cp = some r then { x with active := false } else x) := by
  have hl := (List.getElem?_eq_some_iff.mp h).1
  have hl' : r < (pushRun S el m i cp pend).u.runs.length := by rw [pushRun_len]; omega
  rcases pushRun_get hcp (List.getElem?_eq_getElem hl') with ⟨e, _⟩ | ⟨x0, e0, e1⟩
  · omega
  · rw [h] at e0; cases e0; rw [← e1]; exact List.getElem?_eq_getElem hl'

theorem pushRun_u {S : St F} {el m : Nat} {i : Bool} {cp pend : Option Nat} :
    (pushRun S el m i cp pend).u = { S.u with runs := (pushRun S el m i cp pend).u.runs } := by
  cases cp <;> rfl

/-- The new run of RunTransition (sec-runtransition steps 1 to 3). -/
theorem Inv.push {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} (I : Inv C S E K P none none)
    {el m cid : Nat} {i : Bool} {cp pend : Option Nat} {y : UMgr} (hy : S.u.mgrs[m]? = some y)
    (hdir : i = true → y.dir.isIn = true) (hcp : ∀ c, cp = some c → c < S.u.runs.length)
    (hold : ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → x.mgr = some m → x.intro = true → x.active = true →
      x.aborted = false → x.phase.isFin = false → cp = some r)
    (heff : i = true → y.dir.isOut = true → m ∉ E)
    (hok : Ok C S.hist (.run S.u.runs.length m i cid)) (hnx : Next S.hist (.run S.u.runs.length m i cid)) :
    Inv C ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)) E K P (if i then some S.u.runs.length else none)
      (some S.u.runs.length) := by
  have us : ∀ {A : Type} (g : UState F → A), (∀ u : UState F, ∀ l, g { u with runs := l } = g u) →
      g (pushRun S el m i cp pend).u = g S.u := by
    intro A g hg
    first
      | rw [pushRun_u]; exact hg _ _
      | rw [show ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).u = _ from pushRun_u]; exact hg _ _
  have hmg := us (·.mgrs) (fun _ _ => rfl)
  have henv := us (·.env) (fun _ _ => rfl)
  have hels := us (·.els) (fun _ _ => rfl)
  have hfail := us (·.failed) (fun _ _ => rfl)
  have hev : ∀ {e : Ev}, ((pushRun S el m i cp pend).ev e).u = (pushRun S el m i cp pend).u := rfl
  have hhist : ∀ {e : Ev}, ((pushRun S el m i cp pend).ev e).hist = e :: S.hist := rfl
  have hle : ∀ {r : Nat}, r < S.u.runs.length → r < S.u.runs.length + 1 := Nat.lt_succ_of_lt
  constructor
  · exact ⟨hok, hnx, I.valid⟩
  · intro v; have := I.env v; simp only [UState.var, hev, henv, hhist, valOf] at this ⊢; exact this
  · exact I.src
  · exact I.dinv
  · exact I.dasg
  · exact I.loc
  · intro m' y' hy'; rw [hev, hmg] at hy'; exact I.cfg m' y' hy'
  · exact I.nconfs
  · intro m' c' hc'; rw [hhist] at hc'; exact I.confs m' c' (by simpa using hc')
  · intro m' c' id hc' e; rw [hhist] at hc'; exact I.objs m' c' id (by simpa using hc') e
  · intro m' el d i' hm'
    rw [hhist] at hm'; rw [hev, hmg]
    exact I.reqs m' el d i' (by simpa using hm')
  · intro r m' i' cid' hm'
    rw [hhist] at hm'; rw [hev, hmg, pushRun_len]
    simp only [List.mem_cons, Ev.run.injEq] at hm'
    rcases hm' with ⟨rfl, rfl, _⟩ | hm'
    · exact ⟨Nat.lt_succ_self _, (List.getElem?_eq_some_iff.mp hy).1⟩
    · exact ⟨hle (I.runs r m' i' cid' hm').1, (I.runs r m' i' cid' hm').2⟩
  · intro r i' c' hm'
    rw [hhist] at hm'; rw [hev, pushRun_len]
    exact hle (I.defs r i' c' (by simpa using hm'))
  · intro r x' hx'
    rw [hev] at hx'; rw [hev, hmg, hhist]
    rcases pushRun_get hcp hx' with ⟨rfl, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨m, cid, y, rfl, List.mem_cons_self .., hy, hdir, hcp, fun h => absurd rfl h⟩
    · obtain ⟨m', cid', y', e1, e2, e3, e4, e5, e6⟩ := I.info r x hx
      have e6 := e6 (fun h => nomatch h)
      split
      · exact ⟨m', cid', y', e1, List.mem_cons_of_mem _ e2, e3, e4, e5, fun _ => e6⟩
      · exact ⟨m', cid', y', e1, List.mem_cons_of_mem _ e2, e3, e4, e5, fun _ => e6⟩
  · intro r x' m' hx' hm hi ha hb hfin
    rw [hev] at hx'; rw [hev, hmg, hhist]
    rcases pushRun_get hcp hx' with ⟨rfl, rfl⟩ | ⟨x, hx, rfl⟩
    · simp only [Option.some.injEq] at hm hi; subst hm; subst hi
      exact ⟨by simp only [lastRun, ↓reduceIte], y, hy, .inr rfl⟩
    · by_cases e : cp = some r
      · rw [ite_eq_left e] at ha; cases ha
      · rw [ite_eq_right e] at hm hi ha hb hfin
        obtain ⟨h1, y', h2, h3⟩ := I.prog r x m' hx hm hi ha hb hfin
        have hne : ¬ m = m' := fun h => e (hold r x hx (by rw [h]; exact hm) hi ha hb hfin)
        exact ⟨by simp only [lastRun, ite_eq_right hne]; exact h1, y', h2, .inl (h3.elim id (fun h => nomatch h))⟩
  · intro m' y' r hy' hr
    rw [hev, hmg] at hy'; rw [hev, pushRun_len]; exact hle (I.rr m' y' r hy' hr)
  · rw [hev, hfail, hhist]
    exact I.nothrow.trans ⟨fun g m' c hc => g m' c (by simpa using hc),
      fun g m' c hc => g m' c (List.mem_cons_of_mem _ hc)⟩
  · intro m' y' hy' ha
    rw [hev, hmg] at hy'
    have := I.doc m' y' hy' ha
    simp only [St.inDoc, hev, hels] at this ⊢; exact this
  · intro m' hm'
    obtain ⟨y', hy', e1, e2, es, ms, e3, e4⟩ := I.effs m' hm'
    refine ⟨y', by rw [hev, hmg]; exact hy', e1, fun ho => ?_, es, ms, e3, by rw [hhist]; simpa [seg] using e4⟩
    intro r hr
    rw [hhist] at hr
    simp only [lastRun] at hr
    split at hr
    · rename_i e; subst e
      rw [hy] at hy'; cases hy'
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      exact heff hr.2 ho hm'
    · exact e2 ho r hr
  · intro hf; rw [hev, hfail] at hf; have := I.live hf; rw [hhist]; simpa [seg] using this
  · intro t ht
    obtain ⟨x, m', cid', e1, e2, e3, e4, e5⟩ := I.tasks t ht
    refine ⟨_, m', cid', by rw [hev]; exact pushRun_keep hcp e1, by split <;> exact e2,
      by rw [hhist]; split <;> simpa [seg] using Or.inr e3, e4, e5⟩
  · exact I.tnd

/-- The run of a deferred configuration waits for its task (sec-runtransition step 2). -/
theorem Inv.defer {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X : Option Nat} {r m cid a b : Nat}
    {x : URun F} (I : Inv C S E K P X (some r)) (hx : S.u.runs[r]? = some x) (hf : x.phase.isFin = false)
    (hr : .run r m x.intro cid ∈ seg S.hist) (hc : S.confs[cid]? = some (.deferred a b)) (hn : ndef S.hist r = 0)
    (hu : ∀ m' i' cid', .run r m' i' cid' ∈ S.hist → cid' = cid)
    (hK : ∀ t ∈ K, t.r ≠ r) {ts : List Task} : Inv C { S with tasks := ts } E (K ++ [⟨r, a, b⟩]) P X none := by
  refine ⟨I.valid, I.env, I.src, I.dinv, I.dasg, I.loc, I.cfg, I.nconfs, I.confs, I.objs, I.reqs, I.runs, I.defs,
    fun r' x' hx' => ?_, I.prog, I.rr, I.nothrow, I.doc, I.effs, I.live, fun t ht => ?_, ?_⟩
  · obtain ⟨m', cid', y, h1, h2, h3, h4, h5, h6⟩ := I.info r' x' hx'
    refine ⟨m', cid', y, h1, h2, h3, h4, h5, fun _ => ?_⟩
    by_cases e : r = r'
    · subst e
      cases hu m' _ cid' h2
      exact .inr ⟨a, b, hc, .inl ⟨by simp, hn⟩⟩
    · rcases h6 (fun h => e (Option.some.inj h)) with h | ⟨a', b', g1, g2 | g2 | g2⟩
      · exact .inl h
      · exact .inr ⟨a', b', g1, .inl ⟨List.mem_append_left _ g2.1, g2.2⟩⟩
      · exact .inr ⟨a', b', g1, .inr (.inl g2)⟩
      · exact .inr ⟨a', b', g1, .inr (.inr g2)⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact I.tasks t ht
    · simp only [List.mem_singleton] at ht; subst ht
      exact ⟨x, m, cid, hx, hf, hr, hc, hn⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨I.tnd, by simp, fun a' ha b' hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    rw [hb]; exact hK t ht

/-- RunTransition (sec-runtransition). -/
theorem runTransition_ok {C : Ctx F} {S : St F} {E : List Nat} {P : List Nat} (I : Inv C S E S.tasks P none none)
    {el m cid : Nat} {i : Bool} {cp pend : Option Nat} {y : UMgr} (hy : S.u.mgrs[m]? = some y)
    (hdir : i = true → y.dir.isIn = true) (hcp : ∀ c, cp = some c → c < S.u.runs.length)
    (hold : ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → x.mgr = some m → x.intro = true → x.active = true →
      x.aborted = false → x.phase.isFin = false → cp = some r)
    (heff : i = true → y.dir.isOut = true → m ∉ E) (hcfg : cfgOf S.hist m = some cid)
    (hrun : ∃ el d h', app d i = true ∧ (S.hist = .request m el d i :: h' ∨
      ∃ c, S.hist = .call m c :: .request m el d i :: h'))
    (hnx : Next S.hist (.run S.u.runs.length m i cid)) :
    let S' := runTransition C S el m i cid cp pend
    Inv C S' E S'.tasks P (if i then some S.u.runs.length else none) none ∧ Ready S'.hist ∧ Same S S' ∧
      S'.u.failed = S.u.failed ∧ S'.u.info = S.u.info ∧ S'.u.tree = S.u.tree ∧ S'.effs = S.effs ∧
      (∃ x, S'.u.runs[S.u.runs.length]? = some x ∧ x.mgr = some m) ∧
      ∃ p, S'.hist = p ++ .run S.u.runs.length m i cid :: S.hist ∧ ∀ e ∈ p, ∃ m r, e = .introEnd m r := by
  have hlt : ∀ r' m' i' c', .run r' m' i' c' ∈ S.hist → r' < S.u.runs.length := fun r' m' i' c' h => (I.runs r' m' i' c' h).1
  have hok : Ok C S.hist (.run S.u.runs.length m i cid) := ⟨hcfg, hlt, hrun⟩
  have I1 := I.push (el := el) (pend := pend) hy hdir hcp hold heff hok hnx
  have hx1 : ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).u.runs[S.u.runs.length]? = _ := pushRun_new hcp
  have hK : ∀ t ∈ S.tasks, t.r ≠ S.u.runs.length := by
    intro t ht e
    obtain ⟨x, _, _, h, _⟩ := I.tasks t ht
    have := (List.getElem?_eq_some_iff.mp h).1; omega
  have hR1 : Ready ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).hist := fun _ => trivial
  have hnd : ndef S.hist S.u.runs.length = 0 := ndef_zero (fun i c h => Nat.lt_irrefl _ (I.defs _ i c h))
  have huniq : ∀ m' i' cid', .run S.u.runs.length m' i' cid' ∈
      ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).hist → cid' = cid := by
    intro m' i' cid' h
    simp only [St.ev, List.mem_cons, Ev.run.injEq] at h
    rcases h with ⟨_, _, _, h⟩ | h
    · exact h
    · exact absurd (hlt _ _ _ _ h) (Nat.lt_irrefl _)
  have us : ∀ {A : Type} (g : UState F → A), (∀ u : UState F, ∀ l, g { u with runs := l } = g u) →
      g ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).u = g S.u := by
    intro A g hg
    first
      | rw [pushRun_u]; exact hg _ _
      | rw [show ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).u = _ from pushRun_u]; exact hg _ _
  have hmg := us (·.mgrs) (fun _ _ => rfl)
  have hinfo := us (·.info) (fun _ _ => rfl)
  have htree := us (·.tree) (fun _ _ => rfl)
  have hfail := us (·.failed) (fun _ _ => rfl)
  have hsame : Same S ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)) :=
    ⟨congrArg List.length hmg, fun m' y' h => ⟨y', by rw [← hmg]; exact h, rfl, rfl, rfl⟩⟩
  obtain ⟨c, hc1, hc2, hc3⟩ := cfgOf_call hcfg
  have hconf := I.confs m c hc1
  rw [hc2] at hconf
  have hgd : ∀ d, ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).confs.getD cid d = c.ret := by
    intro d; show S.confs.getD cid d = _; rw [List.getD_eq_getElem?_getD, hconf]; rfl
  unfold runTransition
  dsimp only
  rw [hgd]
  cases hret : c.ret with
  | throws => exact absurd hret hc3
  | plain k =>
    dsimp only
    rw [hret] at hconf
    obtain ⟨I2, hR2, q⟩ := begin_ok (c := k) I1 hx1 rfl rfl hR1 hK (fun m' cid' h x' h1 h2 => by
      cases huniq _ _ _ h
      exact .inl ⟨k, hconf, h2, hnd⟩)
    obtain ⟨p, hp, hp'⟩ := q.hist
    have hl : S.u.runs.length < (begin C ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)) S.u.runs.length k).u.runs.length := by
      rw [q.rlen]; exact (List.getElem?_eq_some_iff.mp hx1).1
    have ht := q.tasks
    refine ⟨by rw [ht]; exact I2, hR2, hsame.trans q.same, q.failed.trans hfail, q.info.trans hinfo, q.tree.trans htree,
      q.effs, ⟨_, List.getElem?_eq_getElem hl, ?_⟩, p, hp, hp'⟩
    obtain ⟨m', cid', y', h1, h2, _⟩ := I2.info _ _ (List.getElem?_eq_getElem hl)
    rw [hp] at h2
    rcases List.mem_append.mp h2 with h2 | h2
    · obtain ⟨_, _, e⟩ := hp' _ h2; cases e
    · simp only [St.ev, List.mem_cons, Ev.run.injEq] at h2
      rcases h2 with ⟨_, h2, _⟩ | h2
      · rw [h1, h2]
      · exact absurd (hlt _ _ _ _ h2) (Nat.lt_irrefl _)
  | deferred a b =>
    dsimp only
    rw [hret] at hconf
    exact ⟨I1.defer (m := m) hx1 rfl (List.mem_cons_self ..) hconf hnd huniq hK, hR1, hsame, hfail, hinfo, htree, rfl,
      ⟨_, hx1, rfl⟩, [], rfl, by simp⟩

/-! ## TransitionIn and TransitionOut -/

theorem abort_ok {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X Y : Option Nat}
    (I : Inv C S E K P X Y) (o : Option Nat) : Inv C { S with u := MotionU.abortOpt S.u o } E K P X Y := by
  refine I.ps (ps_abortOpt _ _) (fun t _ z z' hz hz' hzf => ?_)
  cases o with
  | none => rw [show (MotionU.abortOpt S.u none).runs = S.u.runs from rfl, hz] at hz'; cases hz'; exact hzf
  | some r =>
    obtain ⟨w, hw, e⟩ := setRun_get hz'
    rw [hz] at hw; cases hw; rw [e]; split <;> exact hzf

theorem mapsRefl {m : Nat} {x : UMgr} {S : St F} {i : Bool} (h : ¬ (i = false ∧ x.dir.isOut = false)) :
    ∀ (m' : Nat) (y' : UMgr), S.u.mgrs[m']? = some y' → ∃ y : UMgr, S.u.mgrs[m']? = some y ∧ y'.el = y.el ∧
      y'.dir = y.dir ∧ y'.alive = y.alive ∧ y'.introRun = y.introRun ∧ y'.outroRun = y.outroRun ∧
      y'.cfg = if m = m' ∧ i = false ∧ x.dir.isOut = false then none else y.cfg :=
  fun _ y' h' => ⟨y', h', rfl, rfl, rfl, rfl, rfl, by rw [ite_eq_right (fun e => h e.2)]⟩

theorem Ready.request {h : List Ev} {m el : Nat} {d : UDir} {i : Bool} (h' : app d i = false) :
    Ready (.request m el d i :: h) := fun _ g => by rw [h'] at g; cases g

theorem ni_request {h : List Ev} {m m' el : Nat} {d : UDir} {i : Bool} (h' : NI h m) : NI (.request m' el d i :: h) m := h'

/-- What TransitionIn and TransitionOut keep, with the managers `M` that may get an intro. -/
structure TOk (C : Ctx F) (S S' : St F) (E P : List Nat) (M : Nat → Prop) : Prop where
  inv : Inv C S' E S'.tasks P none none
  ready : Ready S'.hist
  fr : Fr S S' M (fun _ => False)
  effs : S'.effs = S.effs
  info : S'.u.info = S.u.info
  same : Same S S'
  tree : S'.u.tree = S.u.tree

/-- RunTransition and the new run of the manager, after GetTransitionConfiguration. -/
theorem trans_tail {C : Ctx F} {S S3 : St F} {E P : List Nat} (I3 : Inv C S3 E S3.tasks P none none) (hs3 : Same S S3)
    (hi : S3.u.info = S.u.info) (htr : S3.u.tree = S.u.tree) (hfl : S3.u.failed = S.u.failed) (he : S3.effs = S.effs) {p3 : List Ev}
    (hp3 : S3.hist = p3 ++ S.hist) (hq3 : .flushStart ∉ p3 ∧ ∀ r m i c, .run r m i c ∉ p3)
    {el m cid : Nat} {i : Bool} {cp pend : Option Nat} {y : UMgr} (hy : S3.u.mgrs[m]? = some y)
    (hdir : i = true → y.dir.isIn = true) (hcp : ∀ c, cp = some c → c < S3.u.runs.length)
    (hold : ∀ (r : Nat) (x : URun F), S3.u.runs[r]? = some x → x.mgr = some m → x.intro = true → x.active = true →
      x.aborted = false → x.phase.isFin = false → cp = some r)
    (heff : i = true → y.dir.isOut = true → m ∉ E) (hcfg : cfgOf S3.hist m = some cid)
    (hrun : ∃ el d h', app d i = true ∧ (S3.hist = .request m el d i :: h' ∨
      ∃ c, S3.hist = .call m c :: .request m el d i :: h'))
    (hnx : Next S3.hist (.run S3.u.runs.length m i cid)) {f : UMgr → UMgr}
    (hf : ∀ y, (f y).el = y.el ∧ (f y).dir = y.dir ∧ (f y).alive = y.alive ∧ (f y).cfg = y.cfg)
    (hfi : i = true → ∀ y, (f y).introRun = some S3.u.runs.length)
    (hfr : ∀ y r, (f y).introRun = some r ∨ (f y).outroRun = some r →
      r = S3.u.runs.length ∨ y.introRun = some r ∨ y.outroRun = some r) :
    TOk C S { runTransition C S3 el m i cid cp pend with u := (runTransition C S3 el m i cid cp pend).u.setMgr m f }
      E P (fun m' => m' = m ∧ i = true) ∧
    lastRun (runTransition C S3 el m i cid cp pend).hist m = some (S3.u.runs.length, i) := by
  obtain ⟨I4, hR4, hs4, f4, i4, t4, e4, ⟨z, hz, hzm⟩, p, hp, hp'⟩ :=
    runTransition_ok (el := el) (pend := pend) I3 hy hdir hcp hold heff hcfg hrun hnx
  have hlr : ∀ m', lastRun (runTransition C S3 el m i cid cp pend).hist m' =
      if m = m' then some (S3.u.runs.length, i) else lastRun S.hist m' := by
    intro m'
    rw [hp, lastRun_append (fun r i c hm => by obtain ⟨_, _, e⟩ := hp' _ hm; cases e)]
    simp only [lastRun]
    rw [hp3, lastRun_append (fun r i c => hq3.2 r m' i c)]
  have hsame : Same S { runTransition C S3 el m i cid cp pend with u := (runTransition C S3 el m i cid cp pend).u.setMgr m f } := by
    refine hs3.trans (hs4.trans ⟨by simp [UState.setMgr], fun m' y' h => ?_⟩)
    simp only [UState.setMgr, List.getElem?_modify] at h
    cases hx : (runTransition C S3 el m i cid cp pend).u.mgrs[m']? with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      refine ⟨x, rfl, ?_⟩
      rw [← h]
      split
      · exact ⟨(hf x).1, (hf x).2.1, (hf x).2.2.1⟩
      · exact ⟨rfl, rfl, rfl⟩
  have I5 := I4.setRuns (m := m) (f := f) hf (fun y' r hy' h => by
      rcases hfr y' r h with e | e
      · rw [e]; exact (List.getElem?_eq_some_iff.mp hz).1
      · exact I4.rr m y' r hy' e)
    (fun y' r _ hl _ => by
      rw [hlr m, ite_eq_left rfl] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      rw [← hl.1]; exact hfi hl.2 y')
    (fun r x m' hX hx hxm => by
      split at hX
      · cases hX; rw [hz] at hx; cases hx; rw [hzm] at hxm; exact (Option.some.inj hxm).symm
      · cases hX)
  refine ⟨⟨I5, hR4, .of hsame (i4.trans hi) (fun h => (f4.trans hfl).symm.trans h) (e4.trans he)
    (p := p ++ .run S3.u.runs.length m i cid :: p3) (by rw [List.append_assoc]; exact hp.trans (by rw [hp3]; rfl)) ?_ ?_, e4.trans he, i4.trans hi, hsame, t4.trans htr⟩, by rw [hlr m, ite_eq_left rfl]⟩
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, e⟩ := hp' _ h; cases e
    · exact hq3.1 (by simpa using h)
  · intro _ m' hm' hn r hr
    have hr : lastRun (runTransition C S3 el m i cid cp pend).hist m' = some (r, true) := hr
    rw [hlr m'] at hr
    split at hr
    · rename_i e
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      exact hm' ⟨e.symm, hr.2⟩
    · exact hn r hr

theorem TOk.mono {C : Ctx F} {S S' : St F} {E P : List Nat} {M M' : Nat → Prop} (h : TOk C S S' E P M)
    (hm : ∀ m, M m → M' m) : TOk C S S' E P M' := ⟨h.inv, h.ready, h.fr.mono hm (fun _ => id), h.effs, h.info, h.same, h.tree⟩

/-- TransitionIn (sec-transitionin). -/
theorem transitionIn_ok {C : Ctx F} {S : St F} {E E' : List Nat} (I : Inv C S E S.tasks [] none none)
    (hR : Ready S.hist) {m : Nat} {x : UMgr} (hm : S.u.mgrs[m]? = some x) (hal : x.alive = true)
    (hmk : S.u.failed = false → Marker S.hist x.el true)
    (hni : S.u.failed = false → x.dir.isIn = true → x.dir.isOut = true → NI S.hist m)
    (hE : ∀ m' ∈ E, m' = m ∨ m' ∈ E') (hE' : ∀ m' ∈ E', m' ∈ E ∧ m' ≠ m) :
    TOk C S (transitionIn C S m) E' [] (· = m) := by
  unfold transitionIn
  cases hf : S.u.failed with
  | true =>
    simp only [↓reduceIte]
    exact ⟨I.failE hf (fun m' h => (hE' m' h).1), hR, .refl _ _ _, rfl, rfl, .refl _, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, UState.mgr?, hm]
    have I1 : Inv C { S with u := { S.u with inert := S.u.inert.filter (· != x.el) }, hist := .request m x.el x.dir true :: S.hist }
        E' S.tasks [] none none :=
      I.request hR hm hf (hmk hf) (u := { S.u with inert := S.u.inert.filter (· != x.el) }) rfl rfl rfl rfl rfl
        (mapsRefl (S := S) (fun h => by cases h.1)) (fun m' h => (hE m' h).elim (fun e => .inr ⟨e, rfl⟩) .inl)
        (fun m' h => (hE' m' h).1) (fun _ h => by cases h)
    cases hin : x.dir.isIn with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hR1 : Ready (.request m x.el x.dir true :: S.hist) := .request hin
      have fr : ∀ S' : St F, S'.u.mgrs = S.u.mgrs → S'.u.info = S.u.info → S'.u.failed = S.u.failed → S'.effs = S.effs →
          S'.hist = .request m x.el x.dir true :: S.hist → Same S S' ∧ Fr S S' (· = m) (fun _ => False) := by
        intro S' h1 h2 h3 h4 h5
        have hs : Same S S' := ⟨congrArg _ h1, fun m' y' h => ⟨y', by rw [← h1]; exact h, rfl, rfl, rfl⟩⟩
        exact ⟨hs, .of hs h2 (by rw [h3]; exact id) h4 (p := [.request m x.el x.dir true]) h5 (by simp)
          (fun _ m _ h => by unfold NI; rw [h5]; exact h)⟩
      cases ho : x.outroRun with
      | none =>
        obtain ⟨hs, hfr⟩ := fr { S with u := { S.u with inert := S.u.inert.filter (· != x.el) }, hist := .request m x.el x.dir true :: S.hist }
          rfl rfl rfl rfl rfl
        exact ⟨I1, hR1, hfr, rfl, rfl, hs, rfl⟩
      | some r =>
        have I2 := abort_ok I1 (some r)
        dsimp only [MotionU.abortOpt] at I2 ⊢
        split
        · split
          · obtain ⟨hs, hfr⟩ := fr { S with u := (MotionU.abortRun { S.u with inert := S.u.inert.filter (· != x.el) } r).addLog x.el (.tick 1), hist := .request m x.el x.dir true :: S.hist }
              rfl rfl rfl rfl rfl
            exact ⟨I2.ps (ps_addLog _ _ _) (fun t _ z z' h1 h2 h3 => by
              have e := h1.symm.trans h2; cases e; exact h3), hR1, hfr, rfl, rfl, hs, rfl⟩
          · obtain ⟨hs, hfr⟩ := fr { S with u := MotionU.abortRun { S.u with inert := S.u.inert.filter (· != x.el) } r, hist := .request m x.el x.dir true :: S.hist }
              rfl rfl rfl rfl rfl
            exact ⟨I2, hR1, hfr, rfl, rfl, hs, rfl⟩
        · obtain ⟨hs, hfr⟩ := fr { S with u := MotionU.abortRun { S.u with inert := S.u.inert.filter (· != x.el) } r, hist := .request m x.el x.dir true :: S.hist }
              rfl rfl rfl rfl rfl
          exact ⟨I2, hR1, hfr, rfl, rfl, hs, rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have I2 : Inv C { S with
          u := if (!x.dir.isOut) = true then MotionU.abortOpt { S.u with inert := S.u.inert.filter (· != x.el) } x.introRun
            else { S.u with inert := S.u.inert.filter (· != x.el) }
          hist := .request m x.el x.dir true :: S.hist } E' S.tasks [] none none := by
        split
        · exact abort_ok I1 x.introRun
        · exact I1
      have hS2 : ∃ S2 : St F, S2 = { S with
          u := if (!x.dir.isOut) = true then MotionU.abortOpt { S.u with inert := S.u.inert.filter (· != x.el) } x.introRun
            else { S.u with inert := S.u.inert.filter (· != x.el) }
          hist := .request m x.el x.dir true :: S.hist } := ⟨_, rfl⟩
      obtain ⟨S2, hS2⟩ := hS2
      have us : ∀ {A : Type} (g : UState F → A), (∀ u : UState F, ∀ l i, g { u with runs := l, inert := i } = g u) →
          g S2.u = g S.u := by
        intro A g hg; rw [hS2]; dsimp only
        split
        · cases x.introRun with
          | none => exact hg _ _ _
          | some r => exact hg S.u _ _
        · exact hg _ _ _
      have hmg := us (·.mgrs) (fun _ _ _ => rfl)
      have hinfo := us (·.info) (fun _ _ _ => rfl)
      have hfail := us (·.failed) (fun _ _ _ => rfl)
      have htree := us (·.tree) (fun _ _ _ => rfl)
      have hh : S2.hist = .request m x.el x.dir true :: S.hist := by rw [hS2]
      have he : S2.effs = S.effs := by rw [hS2]
      have ht : S2.tasks = S.tasks := by rw [hS2]
      have hs2 : Same S S2 := ⟨congrArg _ hmg, fun m' y' h => ⟨y', by rw [← hmg]; exact h, rfl, rfl, rfl⟩⟩
      have habort : x.dir.isOut = false → ∀ (r : Nat) (z : URun F), S2.u.runs[r]? = some z → x.introRun = some r → z.aborted = true := by
        intro ho r z hz hr
        rw [hS2] at hz; simp only [ho, Bool.not_false, ↓reduceIte, hr, MotionU.abortOpt, MotionU.abortRun] at hz
        obtain ⟨w, hw, rfl⟩ := setRun_get hz
        rw [ite_eq_left rfl]
      have hni2 : x.dir.isOut = true → NI S2.hist m := by rw [hh]; exact fun ho => hni hf hin ho
      rw [← hS2, ← ht] at I2
      have hm2 : S2.u.mgrs[m]? = some x := by rw [hmg]; exact hm
      have heE : m ∉ E' := fun h => (hE' m h).2 rfl
      have hL : (if (!x.dir.isOut) = true then MotionU.abortOpt { S.u with inert := S.u.inert.filter (· != x.el) } x.introRun
            else { S.u with inert := S.u.inert.filter (· != x.el) }).runs.length = S2.u.runs.length := by rw [hS2]
      rw [← hS2, hL]
      clear hS2 I1 us hL
      have hob := obtain_ok I2 hm2 hal rfl hh hin
      rcases hob with ⟨cid, hc, ho⟩ | ⟨S3, ho, I3, hR3, h1, h2, h3, c, h4⟩ | ⟨S3, cid, c, ho, I3, h1, h2, h3, h4, h5, h6, h7, ⟨y, hy, hy1, hy2⟩, h8, h9⟩
      · rw [ho]; dsimp only
        have hcfg : cfgOf S2.hist m = some cid := by rw [← hc]; exact (I2.cfg m x hm2).symm
        have hc0 : cfgOf S.hist m = some cid := by rw [← hcfg, hh]; simp [cfgOf]
        exact (trans_tail I2 hs2 hinfo htree hfail he (p3 := [.request m x.el x.dir true]) hh (by simp) (i := true) (cp := x.outroRun)
          (pend := none) hm2 (fun _ => hin) (fun c hc => I2.rr m x c hm2 (.inr hc)) (fun r z hz h1 h2 h3 h4 h5 => by
            obtain ⟨g1, y, g2, g3⟩ := I2.prog r z m hz h1 h2 h3 h4 h5
            rw [hm2] at g2; cases g2
            cases ho : x.dir.isOut with
            | true => exact absurd g1 (hni2 ho r)
            | false => rw [habort ho r z hz (g3.elim id (fun h => nomatch h))] at h4; cases h4)
          (fun _ _ => heE) hcfg ⟨x.el, x.dir, S.hist, hin, .inl hh⟩ (by
            rw [hh]; intro _
            exact ⟨fun h => (by rw [hc0] at h; cases h), fun cid' h => (by rw [hc0] at h; cases h; exact ⟨_, rfl⟩)⟩)
          (f := fun y => { y with introRun := some S2.u.runs.length })
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun y r h => h.elim (fun h => .inl (Option.some.inj h).symm)
            (fun h => .inr (.inr h)))).1.mono (fun _ h => h.1)
      · rw [ho]; dsimp only
        have hs3 : Same S { S3 with u := { S3.u with failed := true } } := by
          rw [h1]; exact hs2
        refine ⟨by have h := I3; rw [← h3] at h; exact h, hR3, .of hs3 (by rw [h1]; exact hinfo) (fun h => by cases h) (h2.trans he)
          (p := [.call m c, .request m x.el x.dir true]) (by rw [h4, hh]; rfl) (by simp) (fun h => by cases h),
          h2.trans he, by rw [h1]; exact hinfo, hs3, by rw [h1]; exact htree⟩
      · rw [ho]; dsimp only
        obtain ⟨y0, hy0, e1, e2, e3⟩ := h3.2 m y hy
        rw [hm2] at hy0; cases hy0
        rw [show S2.u.runs.length = S3.u.runs.length by rw [h4]]
        have hh3 : S3.hist = .call m c :: .request m x.el x.dir true :: S.hist := by rw [h1, hh]
        have hct : c.ret ≠ .throws := by
          intro e; rw [h1] at h2; simp only [cfgOf, ↓reduceIte, e] at h2; cases h2
        have hcid : c.cid = cid := by
          rw [h1] at h2; simp only [cfgOf, ↓reduceIte, ite_eq_right hct, Option.some.injEq] at h2; exact h2
        exact (trans_tail (by rw [h9]; exact I3) (hs2.trans h3) (h5.trans hinfo) (h6.trans htree) (h7.trans hfail) (h8.trans he)
          (p3 := [.call m c, .request m x.el x.dir true]) hh3 (by simp) (i := true) (cp := x.outroRun)
          (pend := none) hy (fun _ => by rw [e2]; exact hin) (fun c hc => I3.rr m y c hy (.inr (hy2.trans hc))) (fun r z hz h1 h2 h3 h4' h5 => by
            obtain ⟨g1, y', g2, g3⟩ := I3.prog r z m hz h1 h2 h3 h4' h5
            rw [hy] at g2; cases g2
            rw [hh3] at g1
            cases ho : x.dir.isOut with
            | true => exact absurd g1 (hni hf hin ho r)
            | false => rw [habort ho r z (by rw [← h4]; exact hz) (hy1.symm.trans (g3.elim id (fun h => nomatch h)))] at h4'; cases h4')
          (fun _ _ => heE) h2 ⟨x.el, x.dir, S.hist, hin, .inr ⟨c, hh3⟩⟩ (by
            rw [hh3]; exact fun _ => ⟨_, _, _, _, _, rfl, by rw [hcid]⟩)
          (f := fun y => { y with introRun := some S3.u.runs.length })
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun y r h => h.elim (fun h => .inl (Option.some.inj h).symm)
            (fun h => .inr (.inr h)))).1.mono (fun _ h => h.1)

/-- TransitionOut (sec-transitionout). Its manager has no intro as last run afterwards. -/
theorem transitionOut_ok {C : Ctx F} {S : St F} {E P : List Nat} {m : Nat} (I : Inv C S E S.tasks (m :: P) none none)
    (hR : Ready S.hist) {x : UMgr} (hm : S.u.mgrs[m]? = some x) (hal : x.alive = true)
    (hmk : S.u.failed = false → Marker S.hist x.el false) (p : Nat) :
    TOk C S (transitionOut C p S m) E P (fun _ => False) ∧
      ((transitionOut C p S m).u.failed = false → x.dir.isOut = true → NI (transitionOut C p S m).hist m) := by
  unfold transitionOut
  cases hf : S.u.failed with
  | true =>
    simp only [↓reduceIte]
    exact ⟨⟨I.failE hf (fun _ => id), hR, .refl _ _ _, rfl, rfl, .refl _, rfl⟩, fun h => by rw [hf] at h; cases h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, UState.mgr?, hm]
    have hP : ∀ m' ∈ m :: P, m' ∈ P ∨ (m' = m ∧ false = false) := fun m' h =>
      (List.mem_cons.mp h).elim (fun e => .inr ⟨e, rfl⟩) .inl
    cases hout : x.dir.isOut with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hR1 : Ready (.request m x.el x.dir false :: S.hist) := .request hout
      have ps := ps_decr S.u p
      have hruns : (MotionU.decr S.u p).runs = S.u.runs := by
        unfold MotionU.decr; repeat' split
        all_goals rfl
      have hmgrs : (MotionU.decr S.u p).mgrs = S.u.mgrs := by
        unfold MotionU.decr; repeat' split
        all_goals rfl
      have old : ∀ (m' : Nat) (y' : UMgr), ((MotionU.decr S.u p).setMgr m (fun y => { y with cfg := none })).mgrs[m']? = some y' →
          ∃ y : UMgr, S.u.mgrs[m']? = some y ∧ y'.el = y.el ∧
          y'.dir = y.dir ∧ y'.alive = y.alive ∧ y'.introRun = y.introRun ∧ y'.outroRun = y.outroRun ∧
          y'.cfg = if m = m' ∧ false = false ∧ x.dir.isOut = false then none else y.cfg := by
        intro m' y' h
        simp only [UState.setMgr, List.getElem?_modify, hmgrs] at h
        cases hx : S.u.mgrs[m']? with
        | none => rw [hx] at h; cases h
        | some z =>
          rw [hx] at h
          simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
          refine ⟨z, rfl, ?_⟩
          rw [← h]
          by_cases e : m = m'
          · subst e; simp [hout]
          · simp [e]
      have I1 := I.request (E' := E) (P' := P) (i := false) hR hm hf (hmk hf)
        (u := (MotionU.decr S.u p).setMgr m (fun y => { y with cfg := none })) ps.env ps.els hruns ps.failed
        (by simp [UState.setMgr, hmgrs]) old (fun _ => .inl) (fun _ => id) hP
      have hs : Same S { S with u := (MotionU.decr S.u p).setMgr m (fun y => { y with cfg := none }), hist := .request m x.el x.dir false :: S.hist } :=
        ⟨by simp [UState.setMgr, hmgrs], fun m' y' h => by
          obtain ⟨y, a, b, c, d, _⟩ := old m' y' h; exact ⟨y, a, b, c, d⟩⟩
      exact ⟨⟨I1, hR1, .of hs ps.info (fun h => ps.failed.symm.trans h) rfl (p := [.request m x.el x.dir false]) rfl (by simp)
        (fun _ m _ h => h), rfl, ps.info, hs, ps.tree⟩, fun _ h => by cases h⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have I2 : Inv C { S with
          u := { S.u with inert := x.el :: S.u.inert.filter (· != x.el) }
          hist := .request m x.el x.dir false :: S.hist } E S.tasks P none none :=
        I.request (i := false) hR hm hf (hmk hf) (u := { S.u with inert := x.el :: S.u.inert.filter (· != x.el) }) rfl rfl rfl rfl rfl
          (mapsRefl (S := S) (fun h => by rw [hout] at h; cases h.2)) (fun _ => .inl) (fun _ => id) hP
      have hS2 : ∃ S2 : St F, S2 = { S with
          u := { S.u with inert := x.el :: S.u.inert.filter (· != x.el) }
          hist := .request m x.el x.dir false :: S.hist } := ⟨_, rfl⟩
      obtain ⟨S2, hS2⟩ := hS2
      have hmg : S2.u.mgrs = S.u.mgrs := by rw [hS2]
      have hinfo : S2.u.info = S.u.info := by rw [hS2]
      have hfail : S2.u.failed = S.u.failed := by rw [hS2]
      have htree : S2.u.tree = S.u.tree := by rw [hS2]
      have hh : S2.hist = .request m x.el x.dir false :: S.hist := by rw [hS2]
      have he : S2.effs = S.effs := by rw [hS2]
      have ht : S2.tasks = S.tasks := by rw [hS2]
      have hs2 : Same S S2 := ⟨congrArg _ hmg, fun m' y' h => ⟨y', by rw [← hmg]; exact h, rfl, rfl, rfl⟩⟩
      rw [← hS2, ← ht] at I2
      have hm2 : S2.u.mgrs[m]? = some x := by rw [hmg]; exact hm
      have hL : S.u.runs.length = S2.u.runs.length := by rw [hS2]
      rw [← hS2, hL]
      clear hS2 hL
      have hout' : app x.dir false = true := hout
      have hno : ∀ {h : List Ev} {r}, lastRun h m = some (r, false) → NI h m := fun h r' h' => by rw [h] at h'; cases h'
      rcases obtain_ok I2 hm2 hal rfl hh hout' with ⟨cid, hc, ho⟩ | ⟨S3, ho, I3, hR3, h1, h2, h3, c, h4⟩ |
        ⟨S3, cid, c, ho, I3, h1, h2, h3, h4, h5, h6, h7, ⟨y, hy, hy1, hy2⟩, h8, h9⟩
      · rw [ho]; dsimp only
        have hcfg : cfgOf S2.hist m = some cid := by rw [← hc]; exact (I2.cfg m x hm2).symm
        have hc0 : cfgOf S.hist m = some cid := by rw [← hcfg, hh]; simp [cfgOf, hout]
        obtain ⟨t, hl⟩ := trans_tail I2 hs2 hinfo htree hfail he (p3 := [.request m x.el x.dir false]) hh (by simp) (el := x.el) (i := false) (cp := x.introRun)
          (pend := some p) hm2 (fun h => by cases h) (fun c hc => I2.rr m x c hm2 (.inl hc)) (fun r z hz h1 h2 h3 h4 h5 => by
            obtain ⟨g1, y, g2, g3⟩ := I2.prog r z m hz h1 h2 h3 h4 h5
            rw [hm2] at g2; cases g2
            exact g3.elim id (fun h => nomatch h))
          (fun h => by cases h) hcfg ⟨x.el, x.dir, S.hist, hout', .inl hh⟩ (by
            rw [hh]; intro _
            exact ⟨fun h => (by rw [hc0] at h; cases h), fun cid' h => (by rw [hc0] at h; cases h; exact ⟨_, rfl⟩)⟩)
          (f := fun y => { y with outroRun := some S2.u.runs.length })
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun h => by cases h) (fun y r h => h.elim (fun h => .inr (.inl h))
            (fun h => .inl (Option.some.inj h).symm))
        exact ⟨t.mono (fun _ h => by cases h.2), fun _ _ => hno hl⟩
      · rw [ho]; dsimp only
        have hs3 : Same S { S3 with u := { S3.u with failed := true } } := by
          rw [h1]; exact hs2
        exact ⟨⟨by have h := I3; rw [← h3] at h; exact h, hR3, .of hs3 (by rw [h1]; exact hinfo) (fun h => by cases h) (h2.trans he)
          (p := [.call m c, .request m x.el x.dir false]) (by rw [h4, hh]; rfl) (by simp) (fun h => by cases h),
          h2.trans he, by rw [h1]; exact hinfo, hs3, by rw [h1]; exact htree⟩, fun h => by cases h⟩
      · rw [ho]; dsimp only
        obtain ⟨y0, hy0, e1, e2, e3⟩ := h3.2 m y hy
        rw [hm2] at hy0; cases hy0
        rw [show S2.u.runs.length = S3.u.runs.length by rw [h4]]
        have hh3 : S3.hist = .call m c :: .request m x.el x.dir false :: S.hist := by rw [h1, hh]
        have hct : c.ret ≠ .throws := by
          intro e; rw [h1] at h2; simp only [cfgOf, ↓reduceIte, e] at h2; cases h2
        have hcid : c.cid = cid := by
          rw [h1] at h2; simp only [cfgOf, ↓reduceIte, ite_eq_right hct, Option.some.injEq] at h2; exact h2
        obtain ⟨t, hl⟩ := trans_tail (E := E) (P := P) (by rw [h9]; exact I3) (hs2.trans h3) (h5.trans hinfo) (h6.trans htree) (h7.trans hfail) (h8.trans he)
          (p3 := [.call m c, .request m x.el x.dir false]) hh3 (by simp) (el := x.el) (i := false) (cp := x.introRun)
          (pend := some p) hy (fun h => by cases h) (fun c hc => I3.rr m y c hy (.inl (hy1.trans hc))) (fun r z hz h1 h2 h3 h4' h5 => by
            obtain ⟨g1, y', g2, g3⟩ := I3.prog r z m hz h1 h2 h3 h4' h5
            rw [hy] at g2; cases g2
            exact hy1.symm.trans (g3.elim id (fun h => nomatch h)))
          (fun h => by cases h) h2 ⟨x.el, x.dir, S.hist, hout', .inr ⟨c, hh3⟩⟩ (by
            rw [hh3]; exact fun _ => ⟨_, _, _, _, _, rfl, by rw [hcid]⟩)
          (f := fun y => { y with outroRun := some S3.u.runs.length })
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun h => by cases h) (fun y r h => h.elim (fun h => .inr (.inl h))
            (fun h => .inl (Option.some.inj h).symm))
        exact ⟨t.mono (fun _ h => by cases h.2), fun _ _ => hno hl⟩

/-! ## The tasks of deferred configurations -/

/-- The flush is draining its microtask queue: no transition was requested since, and it has not ended. -/
def Drn (h : List Ev) : Prop :=
  .drain ∈ seg h ∧ ∀ e ∈ sinceDrain h, (∀ m el d i, e ≠ .request m el d i) ∧ (∀ r m i c, e ≠ .run r m i c) ∧ e ≠ .flushEnd

theorem Drn.append {p h : List Ev} (hp : ∀ e ∈ p, (∃ m r, e = .introEnd m r) ∨ ∃ r i c, e = .deferred r i c) (h' : Drn h) :
    Drn (p ++ h) := by
  induction p with
  | nil => exact h'
  | cons e p ih =>
    obtain ⟨i1, i2⟩ := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
    rcases hp e (List.mem_cons_self ..) with ⟨m, r, rfl⟩ | ⟨r, i, c, rfl⟩
    · refine ⟨List.mem_cons_of_mem _ i1, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
      · exact i2 e he
    · refine ⟨List.mem_cons_of_mem _ i1, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
      · exact i2 e he

/-- The task of an aborted run does nothing. -/
theorem Inv.skip {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {t : Task} (I : Inv C S E (t :: K) [] none none)
    {x : URun F} (hx : S.u.runs[t.r]? = some x) (ha : x.aborted = true) : Inv C S E K [] none none := by
  obtain ⟨z, m, cid, e1, e2, e3, e4, e5⟩ := I.tasks t (List.mem_cons_self ..)
  rw [hx] at e1; cases e1
  refine ⟨I.valid, I.env, I.src, I.dinv, I.dasg, I.loc, I.cfg, I.nconfs, I.confs, I.objs, I.reqs, I.runs, I.defs,
    fun r' x' hx' => ?_, I.prog, I.rr, I.nothrow, I.doc, I.effs, I.live, fun t' ht => I.tasks t' (List.mem_cons_of_mem _ ht),
    (List.nodup_cons.mp I.tnd).2⟩
  obtain ⟨m', cid', y, h1, h2, h3, h4, h5, h6⟩ := I.info r' x' hx'
  refine ⟨m', cid', y, h1, h2, h3, h4, h5, fun _ => ?_⟩
  rcases h6 (fun h => nomatch h) with h | ⟨a', b', g1, ⟨g2, g3⟩ | g2 | g2⟩
  · exact .inl h
  · rcases List.mem_cons.mp g2 with g2 | g2
    · have : r' = t.r := by rw [← g2]
      subst this; rw [hx] at hx'; cases hx'
      exact .inr ⟨a', b', g1, .inr (.inr ⟨ha, g3⟩)⟩
    · exact .inr ⟨a', b', g1, .inl ⟨g2, g3⟩⟩
  · exact .inr ⟨a', b', g1, .inr (.inl g2)⟩
  · exact .inr ⟨a', b', g1, .inr (.inr g2)⟩

end SvelteRender.Pkg13Transitions03
