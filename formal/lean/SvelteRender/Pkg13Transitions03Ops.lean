/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: GetTransitionConfiguration and RunTransition keep the
  invariant (sec-gettransitionconfiguration, sec-runtransition, sec-transition-deferred).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Inv
import SvelteRender.Pkg13Transitions03Eval

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The managers of `S'` are those of `S`, up to [[Config]] and the runs. -/
def Same (S S' : St F) : Prop :=
  S'.u.mgrs.length = S.u.mgrs.length ∧
  ∀ (m : Nat) (y' : UMgr), S'.u.mgrs[m]? = some y' → ∃ y : UMgr, S.u.mgrs[m]? = some y ∧
    y'.el = y.el ∧ y'.dir = y.dir ∧ y'.alive = y.alive

theorem Same.refl (S : St F) : Same S S := ⟨rfl, fun _ y' h => ⟨y', h, rfl, rfl, rfl⟩⟩
theorem Same.trans {S1 S2 S3 : St F} (h1 : Same S1 S2) (h2 : Same S2 S3) : Same S1 S3 := by
  refine ⟨h2.1.trans h1.1, fun m y3 h => ?_⟩
  obtain ⟨y2, e2, a, b, c⟩ := h2.2 m y3 h
  obtain ⟨y1, e1, a', b', c'⟩ := h1.2 m y2 e2
  exact ⟨y1, e1, a.trans a', b.trans b', c.trans c'⟩
theorem PS.same {S S' : St F} {q : Option Nat} (h : PS S.u S'.u q) : Same S S' :=
  ⟨h.mlen, fun m y' hy => by obtain ⟨y, e, k⟩ := h.mg m y' hy; exact ⟨y, e, k.1, k.2.1, k.2.2.1⟩⟩

theorem cfgOf_call {h : List Ev} {m cid : Nat} (hc : cfgOf h m = some cid) :
    ∃ c, .call m c ∈ h ∧ c.cid = cid ∧ c.ret ≠ .throws := by
  induction h with
  | nil => cases hc
  | cons e h ih =>
    cases e with
    | call m' c =>
      simp only [cfgOf] at hc
      split at hc
      · rename_i e; subst e
        split at hc
        · cases hc
        · rename_i ht; cases hc; exact ⟨c, by simp, rfl, ht⟩
      · obtain ⟨c', h1, h2⟩ := ih hc; exact ⟨c', by simp [h1], h2⟩
    | introEnd m' r =>
      simp only [cfgOf] at hc
      split at hc
      · cases hc
      · obtain ⟨c', h1, h2⟩ := ih hc; exact ⟨c', by simp [h1], h2⟩
    | request m' el d i =>
      simp only [cfgOf] at hc
      split at hc
      · cases hc
      · obtain ⟨c', h1, h2⟩ := ih hc; exact ⟨c', by simp [h1], h2⟩
    | _ =>
      simp only [cfgOf] at hc
      obtain ⟨c', h1, h2⟩ := ih hc; exact ⟨c', by simp [h1], h2⟩

theorem ndef_zero {h : List Ev} {r : Nat} (hn : ∀ i c, .deferred r i c ∉ h) : ndef h r = 0 := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have := ih (fun i c hm => hn i c (List.mem_cons_of_mem _ hm))
    cases e with
    | deferred r' i c =>
      simp only [ndef]
      split
      · rename_i e; subst e; exact absurd (List.mem_cons_self ..) (hn i c)
      · exact this
    | _ => exact this

theorem ndef_call (h : List Ev) (m : Nat) (c : Call) (r : Nat) : ndef (.call m c :: h) r = ndef h r := rfl

/-- The step of a call of a transition function. -/
theorem Inv.call {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} (I : Inv C S E K P none none) {m : Nat} {c : Call}
    (hok : Ok C S.hist (.call m c)) (hnx : Next S.hist (.call m c)) {u : UState F} {ds : DS} {loc : Locs}
    (h1 : u.env = S.u.env) (h2 : u.els = S.u.els) (h3 : u.runs = S.u.runs)
    (h4 : u.mgrs.length = S.u.mgrs.length)
    (h5 : ∀ (m' : Nat) (y' : UMgr), u.mgrs[m']? = some y' → ∃ y : UMgr, S.u.mgrs[m']? = some y ∧ y'.el = y.el ∧
      y'.dir = y.dir ∧ y'.alive = y.alive ∧ y'.introRun = y.introRun ∧ y'.outroRun = y.outroRun ∧
      y'.cfg.map (·.1) = cfgOf (.call m c :: S.hist) m')
    (h6 : u.failed = false ↔ S.u.failed = false ∧ c.ret ≠ .throws)
    (hd : DOk C.globs (valOf S.hist) ds)
    (hl : ∀ i d, loc.lookup (i, d) = lastLoc C (.call m c :: S.hist) i d)
    (hc : c.cid = S.confs.length) {objs : List (List (String × Val))} (ho : ∀ id, c.arg = .obj id → id < objs.length)
    (hob : S.objs.length ≤ objs.length) :
    Inv C { S with u, ds, loc, confs := S.confs ++ [c.ret], objs, hist := .call m c :: S.hist }
      E K P none none := by
  have back : ∀ (m' : Nat) (y : UMgr), S.u.mgrs[m']? = some y → ∃ y' : UMgr, u.mgrs[m']? = some y' ∧
      y'.el = y.el ∧ y'.dir = y.dir ∧ y'.alive = y.alive ∧ y'.introRun = y.introRun := by
    intro m' y hy
    have hlt := (List.getElem?_eq_some_iff.mp hy).1
    rw [← h4] at hlt
    obtain ⟨y0, e0, a1, a2, a3, a4, _, _⟩ := h5 m' _ (List.getElem?_eq_getElem hlt)
    rw [hy] at e0; cases e0
    exact ⟨_, List.getElem?_eq_getElem hlt, a1, a2, a3, a4⟩
  have ext : ∀ (k : Nat) (v : Ret), S.confs[k]? = some v → (S.confs ++ [c.ret])[k]? = some v := by
    intro k v hv
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv
  constructor
  · exact ⟨hok, hnx, I.valid⟩
  · intro v; have := I.env v; simp only [UState.var, h1, valOf] at this ⊢; exact this
  · exact hd.src
  · exact hd.inv
  · exact hd.asg
  · exact hl
  · intro m' y' hy'
    obtain ⟨_, _, _, _, _, _, _, h⟩ := h5 m' y' hy'
    exact h
  · simp only [List.length_append, List.length_singleton, ncalls, I.nconfs]
  · intro m' c' hc'
    simp only [List.mem_cons, Ev.call.injEq] at hc'
    rcases hc' with ⟨_, rfl⟩ | hc'
    · simp only [hc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · exact ext _ _ (I.confs m' c' hc')
  · intro m' c' id hc' e
    simp only [List.mem_cons, Ev.call.injEq] at hc'
    rcases hc' with ⟨_, rfl⟩ | hc'
    · exact ho id e
    · exact Nat.lt_of_lt_of_le (I.objs m' c' id hc' e) hob
  · intro m' el d i hm
    obtain ⟨y, hy, e1, e2⟩ := I.reqs m' el d i (by simpa using hm)
    obtain ⟨y', hy', k1, k2, _⟩ := back m' y hy
    exact ⟨y', hy', k1.trans e1, k2.trans e2⟩
  · intro r m' i cid hm; have := I.runs r m' i cid (by simpa using hm); simp only [h3, h4]; exact this
  · intro r i c' hm; have := I.defs r i c' (by simpa using hm); simp only [h3]; exact this
  · intro r x hx
    simp only [h3] at hx
    obtain ⟨m', cid, y, e1, e2, e3, e4, e5, e6⟩ := I.info r x hx
    obtain ⟨y', hy', _, k2, _⟩ := back m' y e3
    refine ⟨m', cid, y', e1, List.mem_cons_of_mem _ e2, hy', by rw [k2]; exact e4, e5, fun hY => ?_⟩
    rcases e6 hY with ⟨c', f1, f2, f3⟩ | ⟨a, b, f1, f2⟩
    · exact .inl ⟨c', ext _ _ f1, f2, f3⟩
    · exact .inr ⟨a, b, ext _ _ f1, f2⟩
  · intro r x m' hx hm hi ha hb hf
    simp only [h3] at hx
    obtain ⟨e1, y, e2, e3⟩ := I.prog r x m' hx hm hi ha hb hf
    obtain ⟨y', hy', _, _, _, k4⟩ := back m' y e2
    exact ⟨e1, y', hy', by rw [k4]; exact e3⟩
  · intro m' y' r hy' hr
    obtain ⟨y, hy, _, _, _, k4, k5, _⟩ := h5 m' y' hy'
    simp only [h3]; exact I.rr m' y r hy (by rw [← k4, ← k5]; exact hr)
  · rw [h6, I.nothrow]
    constructor
    · rintro ⟨g1, g2⟩ m' c' hc'
      simp only [List.mem_cons, Ev.call.injEq] at hc'
      rcases hc' with ⟨_, rfl⟩ | hc'
      · exact g2
      · exact g1 m' c' hc'
    · intro g
      exact ⟨fun m' c' hc' => g m' c' (List.mem_cons_of_mem _ hc'), g m c (List.mem_cons_self ..)⟩
  · intro m' y' hy' ha
    obtain ⟨y, hy, k1, _, k3, _⟩ := h5 m' y' hy'
    have := I.doc m' y hy (by rw [← k3]; exact ha)
    simp only [St.inDoc, h2, k1] at this ⊢; exact this
  · intro m' hm
    obtain ⟨y, hy, e1, e2, es, ms, e3, e4⟩ := I.effs m' hm
    obtain ⟨y', hy', k1, k2, k3, _⟩ := back m' y hy
    exact ⟨y', hy', k3.trans e1, by rw [k2]; exact e2, es, ms, by rw [k1]; exact e3, by simpa [seg] using e4⟩
  · intro hf; have := I.live (h6.mp hf).1; simpa [seg] using this
  · intro t hm
    obtain ⟨x, m', cid, e1, e2, e3, e4, e5⟩ := I.tasks t hm
    exact ⟨x, m', cid, by simp only [h3]; exact e1, e2, by simpa [seg] using e3, ext _ _ e4, e5⟩
  · exact I.tnd

/-- GetTransitionConfiguration (sec-gettransitionconfiguration), after the request of a transition: either the
    manager has a configuration already and nothing changes, or the transition function is called, as `CallOk`
    says; if it throws, the boundary fails. -/
theorem obtain_ok {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {m el : Nat} {x : UMgr} {i : Bool} {h0 : List Ev}
    (I : Inv C S E K P none none) (hm : S.u.mgrs[m]? = some x) (hal : x.alive = true) (hel : x.el = el)
    (hh : S.hist = .request m el x.dir i :: h0) (happ : app x.dir i = true) :
    (∃ cid, x.cfg.map (·.1) = some cid ∧ obtain C S m x i = (S, some cid)) ∨
    (∃ S', obtain C S m x i = (S', none) ∧
      Inv C { S' with u := { S'.u with failed := true } } E K P none none ∧ Ready S'.hist ∧
      S'.u = S.u ∧ S'.effs = S.effs ∧ S'.tasks = S.tasks ∧ ∃ c, S'.hist = .call m c :: S.hist) ∨
    (∃ S' cid c, obtain C S m x i = (S', some cid) ∧ Inv C S' E K P none none ∧
      S'.hist = .call m c :: S.hist ∧ cfgOf S'.hist m = some cid ∧ Same S S' ∧ S'.u.runs = S.u.runs ∧
      S'.u.info = S.u.info ∧ S'.u.tree = S.u.tree ∧ S'.u.failed = S.u.failed ∧
      (∃ y, S'.u.mgrs[m]? = some y ∧ y.introRun = x.introRun ∧ y.outroRun = x.outroRun) ∧
      S'.effs = S.effs ∧ S'.tasks = S.tasks) := by
  subst hel
  have hcfg := I.cfg m x hm
  unfold Pkg13Transitions03.obtain
  cases hc : x.cfg with
  | some c => exact .inl ⟨c.1, rfl, rfl⟩
  | none =>
    right
    rw [hc] at hcfg
    have hcfg0 : cfgOf h0 m = none := by
      rw [hh] at hcfg
      simp only [cfgOf, Option.map_none] at hcfg
      split at hcfg
      · rename_i e
        obtain ⟨_, e1, e2⟩ := e
        subst e1; simp only [app, Bool.false_eq_true, ↓reduceIte, e2] at happ
      · exact hcfg.symm
    dsimp only
    generalize hr : evalP C.globs C.locs x.el (!i) S.loc (C.par x.dir) (S.ds, S.loc) = r
    obtain ⟨hd, hl, hval⟩ := evalP_ok (globs := C.globs) (locs := C.locs) (env := valOf S.hist) x.el (!i) S.loc rfl
      (C.par x.dir) [] (ds := S.ds) (l := S.loc) ⟨I.src, I.dinv, I.dasg⟩ (by intro i d; simp)
    rw [hr] at hd hl hval
    generalize hheap : (if nullish r.2 = true then S.objs ++ [[]] else S.objs) = heap
    generalize harg : (if nullish r.2 = true then Arg.obj S.objs.length else .val r.2) = arg
    generalize hret : C.ret ((S.u.var x.dir.fnVar).headD 0) arg = ret
    generalize hcall : (⟨x.el, (S.u.var x.dir.fnVar).headD 0, r.2, arg, arg.props heap, dirOf x.dir, S.inDoc x.el, S.confs.length,
      ret⟩ : Call) = c
    have c1 : c.ret = ret := by rw [← hcall]
    have c2 : c.cid = S.confs.length := by rw [← hcall]
    have c3 : c.arg = arg := by rw [← hcall]
    have hvals : ∀ v, valOf S.hist v = valOf h0 v := by intro v; rw [hh]; rfl
    have hcalls : ∀ m' c', .call m' c' ∈ h0 ↔ .call m' c' ∈ S.hist := by intro m' c'; rw [hh]; simp
    have hvs : valOf S.hist = valOf h0 := funext hvals
    have hσ : (fun d => (if (!i) = true then S.loc.lookup (x.el, d) else none).getD
        (denD C.globs (valOf S.hist) (C.locs.getD d (.lit [])))) = locVal C h0 x.el i := by
      funext d
      unfold locVal
      rw [I.loc x.el d, hvs, hh]
      cases i <;> rfl
    have hncalls : ncalls h0 = ncalls S.hist := by rw [hh]; rfl
    have hok : Ok C S.hist (.call m c) := by
      refine ⟨x.el, x.dir, i, h0, hh, happ, hcfg0, ?_⟩
      rw [← hcall]
      refine ⟨rfl, by rw [← hvals, ← I.env], rfl, I.doc m x hm hal, ?_, ⟨fun hn => ?_, fun hn => ?_⟩,
        by rw [hncalls]; exact I.nconfs, hret.symm⟩
      · show r.2 = _
        rw [hval, hσ, show valOf S.hist = valOf h0 from funext hvals]
      · show arg = _; rw [← harg]; simp only at hn; rw [hn]; rfl
      · simp only at hn
        have ha : arg = .obj S.objs.length := by rw [← harg, hn]; rfl
        refine ⟨S.objs.length, ha, ?_, fun m' c' hc' e => ?_⟩
        · show arg.props heap = []; rw [ha, ← hheap, hn]; simp [Arg.props]
        · exact absurd (I.objs m' c' _ ((hcalls m' c').mp hc') e) (Nat.lt_irrefl _)
    have hnx : Next S.hist (.call m c) := by
      rw [hh]
      exact fun _ => ⟨fun _ => ⟨c, rfl⟩, fun cid e => by rw [hcfg0] at e; cases e⟩
    have hDOk : DOk C.globs (valOf S.hist) r.1.1 := hd
    have hLoc : ∀ i' d, r.1.2.lookup (i', d) = lastLoc C (.call m c :: S.hist) i' d := by
      intro i' d
      rw [hl i' d, I.loc i' d]
      conv => rhs; unfold lastLoc
      rw [hh, List.head?_cons]
      simp only [List.nil_append, eq_comm (a := i'), true_and]
      split
      · rename_i e
        obtain ⟨rfl, _⟩ := e
        rw [I.loc x.el d, hh]
        cases i <;> rfl
      · rfl
    have hmut : ∀ f, (C.mutate f arg heap).length = heap.length := by
      intro f; unfold Ctx.mutate; split
      · simp
      · rfl
    have hob : ∀ f, S.objs.length ≤ (C.mutate f arg heap).length := by
      intro f; rw [hmut, ← hheap]; split
      · simp
      · exact Nat.le_refl _
    have hobj : ∀ f id, c.arg = .obj id → id < (C.mutate f arg heap).length := by
      intro f id e
      rw [hmut, ← hheap]
      rw [c3, ← harg] at e
      split at e
      · rename_i hn; cases e; rw [ite_eq_left hn]; simp
      · cases e
    have hcfgs : ∀ (m' : Nat) (y : UMgr), S.u.mgrs[m']? = some y → m' ≠ m →
        y.cfg.map (·.1) = cfgOf (.call m c :: S.hist) m' := by
      intro m' y hy hne
      simp only [cfgOf]
      rw [ite_eq_right (fun e => hne e.symm)]; exact I.cfg m' y hy
    by_cases ht : ret = .throws
    · left
      refine ⟨_, ite_eq_left ht, ?_, ?_, rfl, rfl, rfl, c, rfl⟩
      · rw [← c1]
        refine I.call hok hnx (u := { S.u with failed := true }) rfl rfl rfl rfl (fun m' y' hy' => ?_)
          ⟨fun h => (by cases h), fun h => absurd (c1.trans ht) h.2⟩ hDOk hLoc c2 (hobj _) (hob _)
        refine ⟨y', hy', rfl, rfl, rfl, rfl, rfl, ?_⟩
        by_cases e : m' = m
        · subst e
          have : y' = x := by have := hy'.symm.trans hm; cases this; rfl
          subst this
          simp only [cfgOf, ↓reduceIte, c1, ht, hc]; rfl
        · exact hcfgs m' y' hy' e
      · intro e; exact fun h => absurd (c1.trans ht) h
    · right
      refine ⟨_, S.confs.length, c, ite_eq_right ht, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
      · rw [← c1]
        refine I.call hok hnx (u := S.u.setMgr m _) rfl rfl rfl (by simp [UState.setMgr]) (fun m' y' hy' => ?_)
          ⟨fun h => ⟨h, by rw [c1]; exact ht⟩, fun h => h.1⟩ hDOk hLoc c2 (hobj _) (hob _)
        simp only [UState.setMgr, List.getElem?_modify] at hy'
        cases hy : S.u.mgrs[m']? with
        | none => rw [hy] at hy'; cases hy'
        | some y =>
          rw [hy] at hy'
          simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hy'
          refine ⟨y, rfl, ?_⟩
          split at hy'
          · rename_i e; subst e; rw [← hy']
            refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
            simp only [cfgOf, ↓reduceIte, c1, ite_eq_right ht, c2, Option.map_some]
          · rename_i e; rw [← hy']
            exact ⟨rfl, rfl, rfl, rfl, rfl, hcfgs m' y hy (fun h => e h.symm)⟩
      · simp only [cfgOf, ↓reduceIte, c1, ite_eq_right ht, c2]
      · refine ⟨by simp [UState.setMgr], fun m' y' hy' => ?_⟩
        simp only [UState.setMgr, List.getElem?_modify] at hy'
        cases hy : S.u.mgrs[m']? with
        | none => rw [hy] at hy'; cases hy'
        | some y =>
          rw [hy] at hy'
          simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hy'
          refine ⟨y, rfl, ?_⟩
          split at hy' <;> rw [← hy'] <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨{ x with cfg := some (S.confs.length, false) }, by simp [UState.setMgr, hm], rfl, rfl⟩

end SvelteRender.Pkg13Transitions03
