/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: the invariant of the machine and the requests of
  transitions (sec-transitionin, sec-transitionout, sec-gettransitionconfiguration, sec-runtransition).

  `Inv C S E K P X Y` relates the state `S` to its history: the values of the variables, [[Config]] of every manager, the
  configurations obtained, the configuration that each run plays, the intros in progress, the elements in the
  document, the scheduled intros and the microtask queue. `E` are the managers whose scheduled intros are still to be requested, `K` the tasks
  that have not run yet, `P` are managers of a unit that is being removed whose
  outros are still to be requested, `X` is a run that is not yet [[IntroRun]] of its manager, and `Y` one that has no
  configuration yet; all of them are empty between two operations.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Runs
import SvelteRender.Pkg13Transitions03Hist

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The configuration that run `r` plays, given the result of the call that its configuration was obtained from
    (sec-runtransition steps 2 and 4): the configuration that the function returned; for a deferred one, what the
    deferred configuration returned for the direction of the run, once it has been called, and it is called
    once; it is not called for a run that was aborted before its task ran. -/
def Res (K : List Task) (S : St F) (r : Nat) (x : URun F) (cid : Nat) : Prop :=
  (∃ c, S.confs[cid]? = some (.plain c) ∧ x.cfg = c ∧ ndef S.hist r = 0) ∨
  (∃ a b, S.confs[cid]? = some (.deferred a b) ∧
    ((⟨r, a, b⟩ ∈ K ∧ ndef S.hist r = 0) ∨ (x.cfg = (if x.intro then a else b) ∧ ndef S.hist r = 1) ∨
      (x.aborted = true ∧ ndef S.hist r = 0)))

/-- No intro is the last run of the manager. -/
def NI (h : List Ev) (m : Nat) : Prop := ∀ r, lastRun h m ≠ some (r, true)

/-- The invariant (see the head of the file). -/
structure Inv (C : Ctx F) (S : St F) (E : List Nat) (K : List Task) (P : List Nat) (X Y : Option Nat) : Prop where
  valid : Valid C S.hist
  env : ∀ v, S.u.var v = valOf S.hist v
  src : ∀ v, S.ds.sval v = valOf S.hist v
  dinv : SvelteReactivity.XM.Inv (xg C.globs) S.ds
  dasg : ∀ j, S.ds.asg j = false
  loc : ∀ iid d, S.loc.lookup (iid, d) = lastLoc C S.hist iid d
  cfg : ∀ (m : Nat) (y : UMgr), S.u.mgrs[m]? = some y → y.cfg.map (·.1) = cfgOf S.hist m
  nconfs : S.confs.length = ncalls S.hist
  confs : ∀ m c, .call m c ∈ S.hist → S.confs[c.cid]? = some c.ret
  objs : ∀ m c id, .call m c ∈ S.hist → c.arg = .obj id → id < S.objs.length
  reqs : ∀ m el d i, .request m el d i ∈ S.hist → ∃ y, S.u.mgrs[m]? = some y ∧ y.el = el ∧ y.dir = d
  runs : ∀ r m i cid, .run r m i cid ∈ S.hist → r < S.u.runs.length ∧ m < S.u.mgrs.length
  defs : ∀ r i c, .deferred r i c ∈ S.hist → r < S.u.runs.length
  info : ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → ∃ m cid y, x.mgr = some m ∧
    .run r m x.intro cid ∈ S.hist ∧ S.u.mgrs[m]? = some y ∧ (x.intro = true → y.dir.isIn = true) ∧
    (∀ c, x.cp = some c → c < r) ∧ (Y ≠ some r → Res K S r x cid)
  prog : ∀ (r : Nat) (x : URun F) (m : Nat), S.u.runs[r]? = some x → x.mgr = some m → x.intro = true →
    x.active = true → x.aborted = false → x.phase.isFin = false →
    lastRun S.hist m = some (r, true) ∧ ∃ y, S.u.mgrs[m]? = some y ∧ (y.introRun = some r ∨ X = some r)
  rr : ∀ (m : Nat) (y : UMgr) (r : Nat), S.u.mgrs[m]? = some y → y.introRun = some r ∨ y.outroRun = some r →
    r < S.u.runs.length
  nothrow : S.u.failed = false ↔ NoThrow S.hist
  doc : ∀ (m : Nat) (y : UMgr), S.u.mgrs[m]? = some y → y.alive = true → S.inDoc y.el = true
  effs : ∀ m ∈ E, ∃ y, S.u.mgrs[m]? = some y ∧ y.alive = true ∧ (y.dir.isOut = true → NI S.hist m) ∧
    Marker S.hist y.el true
  live : S.u.failed = false → (∀ es ms, .insert es ms ∈ seg S.hist → ∀ m ∈ ms,
      m ∈ E ∨ ∃ el d, .request m el d true ∈ seg S.hist) ∧
    (∀ es ms, .pause es ms ∈ seg S.hist → ∀ m ∈ ms, m ∈ P ∨ ∃ el d, .request m el d false ∈ seg S.hist)
  tasks : ∀ t ∈ K, ∃ x m cid, S.u.runs[t.r]? = some x ∧ x.phase.isFin = false ∧
    .run t.r m x.intro cid ∈ seg S.hist ∧ S.confs[cid]? = some (.deferred t.cIn t.cOut) ∧ ndef S.hist t.r = 0
  tnd : (K.map (·.r)).Nodup

theorem PS.mgr_of {u u' : UState F} {q : Option Nat} (h : PS u u' q) {m : Nat} {y : UMgr} (hy : u.mgrs[m]? = some y) :
    ∃ y' : UMgr, u'.mgrs[m]? = some y' ∧ MKeep (q = some m) y y' := by
  have hl := (List.getElem?_eq_some_iff.mp hy).1
  rw [← h.mlen] at hl
  obtain ⟨y0, e0, k⟩ := h.mg m _ (List.getElem?_eq_getElem hl)
  rw [hy] at e0; cases e0
  exact ⟨_, List.getElem?_eq_getElem hl, k⟩

theorem PS.run_of {u u' : UState F} {q : Option Nat} (h : PS u u' q) {r : Nat} {x : URun F} (hx : u.runs[r]? = some x) :
    ∃ x' : URun F, u'.runs[r]? = some x' ∧ RKeep x x' := by
  have hl := (List.getElem?_eq_some_iff.mp hx).1
  rw [← h.rlen] at hl
  obtain ⟨y0, e0, k⟩ := h.rg r _ (List.getElem?_eq_getElem hl)
  rw [hx] at e0; cases e0
  exact ⟨_, List.getElem?_eq_getElem hl, k⟩

theorem Res.keep {K : List Task} {S S' : St F} {r cid : Nat} {x x' : URun F} (h : Res K S r x cid) (k : RKeep x x')
    (h1 : S'.confs = S.confs) (h3 : ndef S'.hist r = ndef S.hist r) : Res K S' r x' cid := by
  obtain ⟨_, k2, k3, _, _, k6, _⟩ := k
  unfold Res at *
  rw [h1, h3, k2, k3]
  rcases h with h | ⟨a, b, h, h' | h' | ⟨h', h''⟩⟩
  · exact .inl h
  · exact .inr ⟨a, b, h, .inl h'⟩
  · exact .inr ⟨a, b, h, .inr (.inl h')⟩
  · refine .inr ⟨a, b, h, .inr (.inr ⟨?_, h''⟩)⟩
    cases hh : x'.aborted
    · rw [k6 hh] at h'; cases h'
    · rfl

/-- A step of the runs that ends no intro keeps the invariant. A task may belong to a run that the step
    finishes only if it is not in the queue (`ht`). -/
theorem Inv.ps {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X Y : Option Nat} (I : Inv C S E K P X Y) {u : UState F}
    (h : PS S.u u none)
    (ht : ∀ t ∈ K, ∀ x x', S.u.runs[t.r]? = some x → u.runs[t.r]? = some x' → x.phase.isFin = false →
      x'.phase.isFin = false) : Inv C { S with u } E K P X Y := by
  constructor
  · exact I.valid
  · intro v; have := I.env v; simp only [UState.var, h.env] at this ⊢; exact this
  · exact I.src
  · exact I.dinv
  · exact I.dasg
  · exact I.loc
  · intro m y' hy'
    obtain ⟨y, hy, k⟩ := h.mg m y' hy'
    rw [(k.2.2.2.2.1 (by simp)).1]; exact I.cfg m y hy
  · exact I.nconfs
  · exact I.confs
  · exact I.objs
  · intro m el d i hm
    obtain ⟨y, hy, h1, h2⟩ := I.reqs m el d i hm
    obtain ⟨y', hy', k⟩ := h.mgr_of hy
    exact ⟨y', hy', k.1.trans h1, k.2.1.trans h2⟩
  · intro r m i cid hm; have := I.runs r m i cid hm; simp only [h.rlen, h.mlen]; exact this
  · intro r i c hm; have := I.defs r i c hm; simp only [h.rlen]; exact this
  · intro r x' hx'
    obtain ⟨x, hx, k⟩ := h.rg r x' hx'
    obtain ⟨m, cid, y, h1, h2, h3, h4, h5, h6⟩ := I.info r x hx
    obtain ⟨y', hy', ky⟩ := h.mgr_of h3
    refine ⟨m, cid, y', k.1.trans h1, by rw [k.2.1]; exact h2, hy', ?_, ?_, fun hY => (h6 hY).keep k rfl rfl⟩
    · rw [k.2.1, ky.2.1]; exact h4
    · rw [k.2.2.2.1]; exact h5
  · intro r x' m hx' hm hi ha hb hf
    obtain ⟨x, hx, k⟩ := h.rg r x' hx'
    obtain ⟨h1, y, h2, h3⟩ := I.prog r x m hx (by rw [← k.1]; exact hm) (by rw [← k.2.1]; exact hi)
      (k.2.2.2.2.1 ha) (k.2.2.2.2.2.1 hb) (k.2.2.2.2.2.2 hf)
    obtain ⟨y', hy', ky⟩ := h.mgr_of h2
    exact ⟨h1, y', hy', by rw [(ky.2.2.2.2.1 (by simp)).2]; exact h3⟩
  · intro m' y' r' hy' hr'
    obtain ⟨y, hy, k⟩ := h.mg m' y' hy'
    simp only [h.rlen]
    exact I.rr m' y r' hy (by rw [← (k.2.2.2.2.1 (by simp)).2, ← k.2.2.2.2.2]; exact hr')
  · rw [← I.nothrow, ← h.failed]
  · intro m y' hy' ha
    obtain ⟨y, hy, k⟩ := h.mg m y' hy'
    have := I.doc m y hy (by rw [← k.2.2.1]; exact ha)
    simp only [St.inDoc, h.els, k.1] at this ⊢; exact this
  · intro m hm
    obtain ⟨y, hy, h1, h2, h3⟩ := I.effs m hm
    obtain ⟨y', hy', k⟩ := h.mgr_of hy
    exact ⟨y', hy', k.2.2.1.trans h1, by rw [k.2.1]; exact h2, by rw [k.1]; exact h3⟩
  · intro hf; exact I.live (by rw [← h.failed]; exact hf)
  · intro t hm
    obtain ⟨x, m, cid, h1, h2, h3, h4, h5⟩ := I.tasks t hm
    obtain ⟨x', hx', k⟩ := h.run_of h1
    exact ⟨x', m, cid, hx', ht t hm x x' h1 hx' h2, by rw [k.2.1]; exact h3, h4, h5⟩
  · exact I.tnd

/-- FinishRun of an intro of manager `m` (sec-transitionin step 6.b). -/
theorem Inv.endIntro {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X Y : Option Nat} (I : Inv C S E K P X Y) {u : UState F}
    {m r : Nat} (h : PS S.u u (some m)) (hr : lastRun S.hist m = some (r, true)) (hR : Ready S.hist)
    (hf : ∀ x, u.runs[r]? = some x → x.phase.isFin = true)
    (ht : ∀ t ∈ K, ∀ x x', S.u.runs[t.r]? = some x → u.runs[t.r]? = some x' → x.phase.isFin = false →
      x'.phase.isFin = false) : Inv C { S with u, hist := .introEnd m r :: S.hist } E K P X Y := by
  constructor
  · exact ⟨hr, hR _, I.valid⟩
  · intro v; have := I.env v; simp only [UState.var, h.env, valOf] at this ⊢; exact this
  · exact I.src
  · exact I.dinv
  · exact I.dasg
  · exact I.loc
  · intro m' y' hy'
    obtain ⟨y, hy, k⟩ := h.mg m' y' hy'
    simp only [cfgOf]
    split
    · rename_i e; rw [(k.2.2.2.1 (by rw [e])).1]; rfl
    · rename_i e
      rw [(k.2.2.2.2.1 (fun hh => e (Option.some.inj hh))).1]; exact I.cfg m' y hy
  · exact I.nconfs
  · intro m' c hc; exact I.confs m' c (by simpa using hc)
  · intro m' c id hc; exact I.objs m' c id (by simpa using hc)
  · intro m' el d i hm
    obtain ⟨y, hy, h1, h2⟩ := I.reqs m' el d i (by simpa using hm)
    obtain ⟨y', hy', k⟩ := h.mgr_of hy
    exact ⟨y', hy', k.1.trans h1, k.2.1.trans h2⟩
  · intro r' m' i cid hm; have := I.runs r' m' i cid (by simpa using hm); simp only [h.rlen, h.mlen]; exact this
  · intro r' i c hm; have := I.defs r' i c (by simpa using hm); simp only [h.rlen]; exact this
  · intro r' x' hx'
    obtain ⟨x, hx, k⟩ := h.rg r' x' hx'
    obtain ⟨m', cid, y, h1, h2, h3, h4, h5, h6⟩ := I.info r' x hx
    obtain ⟨y', hy', ky⟩ := h.mgr_of h3
    refine ⟨m', cid, y', k.1.trans h1, by rw [k.2.1]; exact List.mem_cons_of_mem _ h2, hy', ?_, ?_,
      fun hY => (h6 hY).keep k rfl rfl⟩
    · rw [k.2.1, ky.2.1]; exact h4
    · rw [k.2.2.2.1]; exact h5
  · intro r' x' m' hx' hm hi ha hb hfin
    obtain ⟨x, hx, k⟩ := h.rg r' x' hx'
    obtain ⟨h1, y, h2, h3⟩ := I.prog r' x m' hx (by rw [← k.1]; exact hm) (by rw [← k.2.1]; exact hi)
      (k.2.2.2.2.1 ha) (k.2.2.2.2.2.1 hb) (k.2.2.2.2.2.2 hfin)
    obtain ⟨y', hy', ky⟩ := h.mgr_of h2
    by_cases e : m = m'
    · subst e
      rw [hr] at h1; cases h1
      rw [hf x' hx'] at hfin; cases hfin
    · exact ⟨h1, y', hy', by rw [(ky.2.2.2.2.1 (fun hh => e (Option.some.inj hh))).2]; exact h3⟩
  · intro m' y' r' hy' hr'
    obtain ⟨y, hy, k⟩ := h.mg m' y' hy'
    simp only [h.rlen]
    by_cases e : m = m'
    · rw [(k.2.2.2.1 (by rw [e])).2, k.2.2.2.2.2] at hr'
      exact I.rr m' y r' hy (.inr (hr'.elim (fun h => nomatch h) id))
    · exact I.rr m' y r' hy (by
        rw [← (k.2.2.2.2.1 (fun hh => e (Option.some.inj hh))).2, ← k.2.2.2.2.2]; exact hr')
  · refine Iff.trans (by rw [← h.failed]) (I.nothrow.trans ⟨fun g m' c hc => g m' c (by simpa using hc),
      fun g m' c hc => g m' c (List.mem_cons_of_mem _ hc)⟩)
  · intro m' y' hy' ha
    obtain ⟨y, hy, k⟩ := h.mg m' y' hy'
    have := I.doc m' y hy (by rw [← k.2.2.1]; exact ha)
    simp only [St.inDoc, h.els, k.1] at this ⊢; exact this
  · intro m' hm
    obtain ⟨y, hy, h1, h2, h3⟩ := I.effs m' hm
    obtain ⟨y', hy', k⟩ := h.mgr_of hy
    refine ⟨y', hy', k.2.2.1.trans h1, by rw [k.2.1]; exact h2, ?_⟩
    rw [k.1]
    obtain ⟨es, ms, h4, h5⟩ := h3
    exact ⟨es, ms, h4, by simpa [seg] using h5⟩
  · intro hf; have := I.live (by rw [← h.failed]; exact hf); simpa [seg] using this
  · intro t hm
    obtain ⟨x, m', cid, h1, h2, h3, h4, h5⟩ := I.tasks t hm
    obtain ⟨x', hx', k⟩ := h.run_of h1
    exact ⟨x', m', cid, hx', ht t hm x x' h1 hx' h2, by rw [k.2.1]; simpa [seg] using h3, h4, h5⟩
  · exact I.tnd

end SvelteRender.Pkg13Transitions03
