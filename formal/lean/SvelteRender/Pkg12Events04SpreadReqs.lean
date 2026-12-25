/-
  Annex D.6 (SvelteRender), work package 12-events-04: the requirements of elements with spread attributes
  (sec-event-spread) and of `svelte:element` (sec-event-svelte-element).

  `MadeM P n d y a c`: from a state `a` that a program reaches, the creation of the element `y`, whose attributes are
  applied together as one merged object, leads to `c`. The theorems hold in every state after any moves
  (`Moves P c s`).

  * event.spread.not-callable: `spread_not_callable` (with `spread_calls`, `spread_nullish`)
  * event.spread.evaluation: `spread_evaluated_at_creation`, `spread_evaluated_after_flush`,
    `spread_not_by_dispatch`
  * event.svelte-element: `svelte_element_merges`, `svelte_element_handlers`, `svelte_element_on`,
    `svelte_element_evaluation`, `svelte_element_arrow`
-/
import SvelteRender.Pkg12Events04Merged

namespace SvelteRender.Pkg12Events04

open SvelteRender.Pkg12Events02 (eventAttributeTarget isDelegatedEventType)
open SvelteRender.Unify.Spread
open SvelteRender.BindEventsExt.Markup (Obj oget oset ohas merge withRemoved oget_oset)

variable {P : Pr}

/-! ## The handlers of an element with a merged object -/

/-- In the state `s`, the element `y` has a merged object, whose value for the key `k` is `v`. -/
def KeyVal (s : St) (y : Nat) (k : String) (v : Val) : Prop :=
  ∃ el, s.els y = some el ∧ el.merges = true ∧ valOf el.prev k = v

/-- The function of the listener for the key `k` with the value `v`. -/
def keyFn (k : String) (v : Val) : HFn := if delegates k then .value v else .current k

/-- **A value that is neither undefined nor null has one listener**, delegated or managed (event.spread.handler), and
    every dispatch whose event path has the element runs it, once: the listener does not evaluate the attribute
    expression, it uses the value `v` of the merged object. -/
theorem spread_called {s : St} (w : WF P s) (h : MInv P s) {y : Nat} {k : String} {v : Val} (hk : evKey k = true)
    (hv : KeyVal s y k v) (hn : v.nullish = false) {x : Nat} (hy : y ∈ path s.els s.ne x) {r : R}
    (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget k).type)) s r) :
    ∃ s0 r0, CalledAt P s x (eventAttributeTarget k).type y (lisOf k (keyFn k v)) s0 r0 r ∧
      ∃ n, r0 = restore s0 (callVal (go P n) y v (s0.start y k)) ∧ r0.1.oof = false := by
  obtain ⟨el, h1, h2, h3⟩ := hv
  have hl := (h.mel y el h1 h2).lis k hk
  rw [h3] at hl
  simp only [lisFor, hn, Bool.false_eq_true, ↓reduceIte] at hl
  obtain ⟨s0, r0, hc⟩ := called_once (P := P) (l := lisOf k (keyFn k v)) (fun x el he => (w.els x el he).par) hy h1
    rfl hl hr
  have hbef := hc.before.2.1
  refine ⟨s0, r0, hc, ?_⟩
  obtain ⟨_, _, _, _, _, ⟨n, h5, h6⟩, _⟩ := hc
  cases n with
  | zero => rw [← h5] at h6; simp [go] at h6
  | succ n =>
    refine ⟨n, ?_, h6⟩
    rw [← h5]
    have hcur : curOf s0 y (lisOf k (keyFn k v)) = v := by
      unfold curOf; rw [hbef.els, h1]; exact h3
    show restore s0 (runH P (go P n) y (lisOf k (keyFn k v)) (curOf s0 y (lisOf k (keyFn k v))) (s0.start y k)) = _
    rw [hcur]
    unfold keyFn
    split <;> rfl

/-- A key whose value is undefined or null has no listener (event.spread.handler). -/
theorem spread_nullish {s : St} (h : MInv P s) {y : Nat} {k : String} {v : Val} (hk : evKey k = true)
    (hv : KeyVal s y k v) (hn : v.nullish = true) (x : Nat) (t : String) :
    ∀ p ∈ handlersAt s x t, ¬ (p.1 = y ∧ p.2.key = k) := by
  obtain ⟨el, h1, h2, h3⟩ := hv
  have hl := (h.mel y el h1 h2).lis k hk
  rw [h3] at hl
  simp only [lisFor, hn, ↓reduceIte] at hl
  rintro ⟨z, l⟩ hp ⟨rfl, rfl⟩
  obtain ⟨el', h4, h5⟩ := mem_handlersAt hp
  rw [h1] at h4; cases h4
  exact absurd (List.filter_eq_nil_iff.mp hl l h5) (by simp)

/-- A value that is a function is called with the element as the this value. -/
theorem spread_calls {s : St} (w : WF P s) (h : MInv P s) {y : Nat} {k : String} {f : Nat} (hk : evKey k = true)
    (hv : KeyVal s y k (.fn f)) {x : Nat} (hy : y ∈ path s.els s.ne x) {r : R}
    (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget k).type)) s r) :
    ∃ s0 r0 r1, CalledAt P s x (eventAttributeTarget k).type y (lisOf k (keyFn k (.fn f))) s0 r0 r ∧
      Runs P (.call f (.el y)) (s0.start y k) r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨s0, r0, h1, n, h2, h3⟩ := spread_called w h hk hv rfl hy hr
  subst h2
  exact ⟨s0, _, _, h1, ⟨n, rfl, h3⟩, rfl⟩

/-- **A spread event handler that is not callable is a TypeError** (event.spread.not-callable): in every state of
    a run, also in the middle of an operation (`Moves`), when the value of an event key in the merged object of an element is neither undefined, null
    nor callable, and is not an object with a `call` or `apply` property (`.obj true`, implementation-defined), every
    dispatch of its event type on the element or on a descendant calls the listener of the key, delegated or
    managed (`keyFn`), and it throws a TypeError, which the host reports; nothing else happens in it. -/
theorem spread_not_callable {a s : St} (h : Reach P a) (ms : Moves P a s) {y : Nat} {k : String} {v : Val} (hk : evKey k = true)
    (hv : KeyVal s y k v) (hn : v ≠ .undef ∧ v ≠ .null) (hc : ∀ f, v ≠ .fn f) (ho : v ≠ .obj true) {x : Nat}
    (hy : y ∈ path s.els s.ne x) {r : R}
    (hr : Runs P (.disp (handlersAt s x (eventAttributeTarget k).type)) s r) :
    ∃ s0 r0, CalledAt P s x (eventAttributeTarget k).type y (lisOf k (keyFn k v)) s0 r0 r ∧
      r0 = (s0.obs [.run y k], .error typeError) ∧ (report r0).errs = s0.errs ++ [typeError] := by
  have hn' : v.nullish = false := by cases v <;> simp_all [Val.nullish]
  obtain ⟨s0, r0, h1, n, h2, _⟩ := spread_called (wf_moves ms (wf_reach h)) (minv_moves ms (wf_reach h) (minv_reach h)) hk hv hn' hy hr
  have e : callVal (go P n) y v (s0.start y k) = (s0.start y k, .error typeError) := by
    unfold callVal
    split
    · exact absurd rfl (hc _)
    · exact absurd rfl ho
    · rfl
  rw [e] at h2
  have e2 : r0 = (s0.obs [.run y k], .error typeError) := by rw [h2]; rfl
  exact ⟨s0, r0, h1, e2, by rw [e2]; rfl⟩

/-! ## The evaluation of the attributes -/

/-- From the state `a`, which the program reaches, the element `y` is created, whose attributes are applied together
    as one merged object; `c` is the state afterwards. -/
structure MadeM (P : Pr) (n : Nat) (d : Decl) (y : Nat) (a c : St) : Prop where
  reach : Reach P a
  merges : d.merges = true
  el : y = a.ne
  eq : c = step P n a (.create d)
  oof : c.oof = false

/-- The state in which the attributes of a new element are evaluated for the first time: the element exists, without
    listeners, and its effect is the active reaction. -/
def St.firstRun (P : Pr) (a : St) (d : Decl) : St :=
  (((mkEnts P d.entries a).1.addEl ⟨d.par a, true, (mkEnts P d.entries a).2, [], [], ElS.init⟩).addEff
    (.attrs a.ne)).enterE a.nf

theorem MadeM.later {n : Nat} {d : Decl} {y : Nat} {a c : St} (m : MadeM P n d y a c) {s : St} (ms : Moves P c s) :
    WF P s ∧ MInv P s := by
  have hm := step_moves (P := P) n a (.create d) (by rw [← m.eq]; exact m.oof)
  rw [← m.eq] at hm
  have hc := hm.trans ms
  exact ⟨wf_moves hc (wf_reach m.reach), minv_moves hc (wf_reach m.reach) (minv_reach m.reach)⟩

theorem MadeM.moves {n : Nat} {d : Decl} {y : Nat} {a c : St} (m : MadeM P n d y a c) :
    Moves P a c := by
  have hm := step_moves (P := P) n a (.create d) (by rw [← m.eq]; exact m.oof)
  rw [← m.eq] at hm; exact hm

/-- The creation of an element with a merged object: the first run of its effect. -/
theorem MadeM.first {n : Nat} {d : Decl} {y : Nat} {a c : St} (m : MadeM P n d y a c) :
    ∃ s2 el, Le P (a.firstRun P d) s2 ∧ s2.oof = false ∧ c.els y = some el ∧ el.merges = true ∧
      el.ents = (mkEnts P d.entries a).2 ∧ (c.effs a.nf).job = .attrs y ∧ (c.effs a.nf).ran = true ∧ (c.log = s2.log ∧ c.nc = s2.nc ∧ c.clos = s2.clos) ∧
      Keep (mkEnts P d.entries a).1 c ∧
      (((c.effs a.nf).ok = false ∧ ∃ x, evalEnts P n el.ents (a.firstRun P d) = (s2, .error x) ∧
          c.errs = s2.errs ++ [x]) ∨
        ((c.effs a.nf).ok = true ∧ ∃ vs, evalEnts P n el.ents (a.firstRun P d) = (s2, .ok vs) ∧
          el.prev = nextObj [] vs)) := by
  have al := (mkEnts_ok (P := P) d.entries a).1
  have hnE : (mkEnts P d.entries a).1.ne = a.ne := by rw [al.eq]
  have hnf : (mkEnts P d.entries a).1.nf = a.nf := by rw [al.eq]
  let el0 : El := ⟨d.par a, true, (mkEnts P d.entries a).2, [], [], ElS.init⟩
  let s1 : St := ((mkEnts P d.entries a).1.addEl el0).addEff (.attrs a.ne)
  have hc : c = reportU (runEff P n a.nf s1) := by rw [m.eq]; simp [step, create, m.merges, s1, el0]
  have hel : s1.els a.ne = some el0 := by simp [s1, St.addEl, St.addEff, hnE, upd]
  have heff : s1.effs a.nf = { job := .attrs a.ne } := by simp [s1, St.addEl, St.addEff, hnf, upd]
  have hE : ({ s1 with act := some ⟨.eff a.nf, []⟩, aeff := true } : St) = a.firstRun P d := rfl
  have hfe : (a.firstRun P d).els a.ne = some el0 := hel
  have hres : runEff P n a.nf s1 = (match evalEnts P n el0.ents (a.firstRun P d) with
      | (s2, .error x) => (s1.leaveE s2 a.nf s1.els false, .error x)
      | (s2, .ok vs) => (s1.leaveE s2 a.nf (upd s1.els a.ne (some (el0.applySpread vs))) true, .ok ())) := by
    have l := evalEnts_le (P := P) n el0.ents (a.firstRun P d)
    have h1 : (evalEnts P n el0.ents (a.firstRun P d)).1.effs = s1.effs := l.effs
    have h2 : (evalEnts P n el0.ents (a.firstRun P d)).1.els = s1.els := l.els
    unfold runEff
    dsimp only
    rw [hE, heff]
    simp only [runJob, hfe]
    generalize evalEnts P n el0.ents (a.firstRun P d) = q at h1 h2 ⊢
    obtain ⟨s2, res⟩ := q
    dsimp only at h1 h2
    cases res with
    | error x => simp only [h1, h2, St.leaveE, heff, isOk]
    | ok vs => simp only [h1, h2, St.leaveE, heff, isOk]; rfl
  have l := evalEnts_le (P := P) n el0.ents (a.firstRun P d)
  have hkeep : ∀ s2, Le P (a.firstRun P d) s2 → Keep (mkEnts P d.entries a).1 s2 := fun s2 l => by
    have k := l.toCore.keep; exact ⟨k.nc, k.clos, k.nm, k.memo⟩
  generalize hq : evalEnts P n el0.ents (a.firstRun P d) = q at hres l
  obtain ⟨s2, res⟩ := q
  have k := hkeep s2 l
  cases res with
  | error x =>
    rw [hres] at hc
    refine ⟨s2, el0, l, by rw [← m.oof, hc]; rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, .inl ⟨?_, x, hq, ?_⟩⟩ <;>
      first
      | (rw [hc, m.el]; exact hel)
      | (rw [hc, m.el]; simp [reportU, St.leaveE, upd, heff])
      | (rw [hc]; exact ⟨k.nc, k.clos, k.nm, k.memo⟩)
      | (rw [hc]; simp [reportU, St.leaveE, upd])
      | (rw [hc]; exact ⟨rfl, rfl, rfl⟩)
      | (rw [hc]; rfl)
  | ok vs =>
    rw [hres] at hc
    refine ⟨s2, el0.applySpread vs, l, by rw [← m.oof, hc]; rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, .inr ⟨?_, vs, hq, applySpread_prev _ _⟩⟩ <;>
      first
      | (rw [hc, m.el]; simp [reportU, St.leaveE, upd, heff]; done)
      | (rw [hc]; exact ⟨k.nc, k.clos, k.nm, k.memo⟩)
      | (rw [hc]; simp [reportU, St.leaveE, upd]; done)
      | (rw [hc]; exact ⟨rfl, rfl, rfl⟩)
      | (rw [hc]; rfl)

/-- The first Get of a derived evaluates its expression. -/
theorem get_first {n : Nat} {k : DId} {s s' : St} {v : Val} (hn : (s.ders k).val = none)
    (h : go P n (.get (.d k)) s = (s', .ok v)) (ho : s'.oof = false) :
    ∃ s1, Runs P (.ex .undef (s.ders k).e) (s.enterD k) (s1, .ok v) ∧ Past s1 s' := by
  match n, h with
  | 0, h => cases h
  | 1, h => rw [go_get_d] at h; split at h <;> cases h
  | n + 2, h =>
    rw [go_get_d] at h
    split at h
    · cases h
    · rename_i hb
      rw [go_upd, ite_eq_right hb, hn] at h
      cases n with
      | zero => cases h
      | succ n =>
        have e : go P (n + 1) (.exec k) s =
          (leaveD s k (go P n (.ex .undef (s.ders k).e) (s.enterD k)), .ok .undef) := rfl
        simp only [e] at h
        generalize hr : go P n (.ex .undef (s.ders k).e) (s.enterD k) = r at h
        have hs := (commitD_self { r.1 with act := s.act, aeff := s.aeff, busy := s.busy } k r.2 r.1.acc).1
        have hs : ((leaveD s k r).ders k).val = some r.2 := hs
        unfold R.andThen at h
        simp only [hs, Option.getD_some] at h
        have h1 := (Prod.mk.inj h).1
        have h2 := (Prod.mk.inj h).2
        have c : Core P r.1 s' := by
          rw [← h1]
          exact ((core_ctx r.1 _ _ _).trans (core_commitD _ k r.2 r.1.acc)).trans (le_record _ _).toCore
        exact ⟨r.1, ⟨n, by rw [hr, ← h2], c.oof ho⟩, c.past⟩

/-- **The handler expression is evaluated together with the other attributes, when the element is created**
    (event.spread.evaluation), before any event: for an event attribute, or a property of a spread attribute, `k={e}`
    that is the last with its name, the creation evaluates all attributes in source order, from the state
    `a.firstRun P d`, in which the values of the signals are those before the creation. If that completes normally, the
    value of the key in the merged object is the result `v` of the evaluation of `e` among them (`EntOK`). Also when it
    contains a call and the implementation memoizes it, that evaluation is performed by the creation: it starts in a
    state `s5` after `a.firstRun P d`, and its end `s6` is before `c`. -/
theorem spread_evaluated_at_creation {n : Nat} {d : Decl} {y : Nat} {a c : St} (m : MadeM P n d y a c)
    {as bs : List (String × AttrV)} {k : String} {e : Ex} (hd : d.entries = as ++ (k, .ex e) :: bs)
    (hk : evKey k = true) (hb : k ∉ bs.map (·.1)) :
    (a.firstRun P d).src = a.src ∧ (a.firstRun P d).cells = a.cells ∧ (a.firstRun P d).log = a.log ∧
    ∃ s2 res, evalEnts P n (mkEnts P d.entries a).2 (a.firstRun P d) = (s2, res) ∧
      c.log = s2.log ∧ (∀ x, res = .error x → c.errs = s2.errs ++ [x]) ∧
      (∀ vs, res = .ok vs → ∃ ent v s3 s4, EntOK P c (.ex e) ent ∧ Le P (a.firstRun P d) s3 ∧
        evalEnt P n ent s3 = (s4, .ok v) ∧ Le P s4 s2 ∧ KeyVal c y k v ∧
        (e.isFunc = false → ∃ s5 s6, Core P (a.firstRun P d) s5 ∧ Runs P (.ex .undef e) s5 (s6, .ok v) ∧ Past s6 c)) := by
  have al := (mkEnts_ok (P := P) d.entries a).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (mkEnts P d.entries a).1.src = a.src; rw [al.eq]
  · show (mkEnts P d.entries a).1.cells = a.cells; rw [al.eq]
  · show (mkEnts P d.entries a).1.log = a.log; rw [al.eq]
  obtain ⟨s2, el, l, ho2, h1, h2, h3, _, _, h6, h7, h8⟩ := m.first
  have hw := wf_reach m.reach
  have wa : WF P (((mkEnts P d.entries a).1.addEl
      ⟨d.par a, true, (mkEnts P d.entries a).2, [], [], ElS.init⟩).addEff (.attrs a.ne)) :=
    wf_move (.merged d m.merges (moves_oof m.moves m.oof)) hw
  have hents := (mkEnts_ok (P := P) d.entries a).2
  have hsinv : SInv P (a.firstRun P d) := by
    exact wa.inv.congr rfl rfl rfl rfl rfl (by simp [St.acc, St.enterE, St.firstRun])
  rcases h8 with ⟨_, x, h9, h10⟩ | ⟨_, vs, h9, h10⟩
  · rw [h3] at h9
    refine ⟨s2, _, h9, h6.1, fun x' e => (by cases e; exact h10),
      fun vs e => (by cases e)⟩
  · rw [h3] at h9
    refine ⟨s2, _, h9, h6.1, fun x e => (by cases e), fun vs' e => ?_⟩
    cases e
    obtain ⟨as', ent, bs', g1, g2, g3, g4⟩ := mkEnts_split (P := P) as k (.ex e) bs a
    rw [← hd] at g1 g3
    rw [g1] at h9
    obtain ⟨va, v, vb, s3, s4, f1, f2, f3, _, f5, f6, _, f8⟩ := evalEnts_split n as' k ent bs' _ _ vs hsinv h9 ho2
    have hp2 : Past s2 c := ⟨Nat.le_of_eq h6.2.1.symm, fun _ _ => by rw [h6.2.2], [], by rw [h6.1]; simp⟩
    refine ⟨ent, v, s3, s4, g3.keep h7, f5, f3, f6, ⟨el, h1, h2, ?_⟩, fun hf => ?_⟩
    · have hm := merge_last va vb k v (by rw [f2, g2]; exact hb)
      rw [h10]
      rcases next_value [] vs hk with h | ⟨h, _⟩
      · rw [h, f1]; exact hm.2
      · rw [f1, hm.1] at h; cases h
    · cases g3 with
      | func _ _ => cases hf
      | ex _ _ => exact ⟨s3, s4, f5.toCore, ⟨n, f3, f6.oof ho2⟩, f6.toCore.past.trans hp2⟩
      | @memo _ i _ hc hp hi he =>
        -- the memo is new, and no attribute before it reads it
        have hi1 := g4 i rfl
        have hown : ((mkEnts P d.entries a).1.ders (.memo i)).owner = none :=
          (hents k i (by rw [g1]; simp)).2
        have hl : LOK (· = i) (fun _ _ => False) (a.firstRun P d) := fun x el' hx l hl' m' e' he' hm' => by
          have := ((wa.els x el' hx).lis l hl' m' e' he').2
          rw [hm'] at this
          have h' : ((mkEnts P d.entries a).1.ders (.memo i)).owner = some (x, l.key) := this
          rw [hown] at h'; cases h'
        have hu : Un (· = i) (a.firstRun P d) := by
          have hb' := hw.bound
          have h0 : Un (· = i) a := ⟨fun m hm => hb'.val m (hm ▸ hi1.1), fun m hm => hb'.ver m (hm ▸ hi1.1),
            fun k d hd m hm => hb'.deps k d hd m (hm ▸ hi1.1), fun d hd m hm => hb'.acc d hd m (hm ▸ hi1.1),
            fun f d hd m hm => hb'.eff f d hd m (hm ▸ hi1.1)⟩
          have h1 := al.un h0
          refine ⟨h1.val, h1.ver, h1.deps, by simp [St.acc, St.enterE, St.firstRun], fun f d' hd' => ?_⟩
          have hd' : d' ∈ (upd (mkEnts P d.entries a).1.effs (mkEnts P d.entries a).1.nf { job := .attrs a.ne } f).deps := hd'
          by_cases ef : f = (mkEnts P d.entries a).1.nf
          · subst ef; rw [upd_same] at hd'; cases hd'
          · rw [upd_other _ _ ef] at hd'; exact h1.eff f d' hd'
        have hu3 := kept_none (f8 _ _ hl (fun j m' hm he' => by
          have h1 := hi1.2 j m' hm
          have h2 : m' = i := he'
          omega) hu)
        have h11 : go P n (.get (.d (.memo i))) s3 = (s4, .ok v) := f3
        obtain ⟨s6, h12, h13⟩ := get_first (hu3.val i rfl) h11 (f6.oof ho2)
        have hexp : (s3.ders (.memo i)).e = e := (f5.expr _).1.trans he
        rw [hexp] at h12
        exact ⟨s3.enterD (.memo i), s6, f5.toCore.trans (core_ctx _ _ _ _), h12, h13.trans (f6.toCore.past.trans hp2)⟩

/-- **It is evaluated again whenever a signal that it read changes** (event.spread.evaluation): in every later state,
    after a flush that completed, the effect of the element has run, and if its last run completed normally, the value
    of the key in the merged object, which the listener uses, is the value of the expression for the current values of
    the signals: the result of an evaluation whose recorded reads are all up to date (`Evaluates`). The condition `hsr`
    says that no derived was read while it was evaluated (`derived_references_self`) during the flush. -/
theorem spread_evaluated_after_flush {n : Nat} {d : Decl} {y : Nat} {a c : St} (m : MadeM P n d y a c)
    {as bs : List (String × AttrV)} {k : String} {e : Ex} (hd : d.entries = as ++ (k, .ex e) :: bs)
    (hk : evKey k = true) (hb : k ∉ bs.map (·.1)) {s : St} (ms : Moves P c s) {n1 n2 : Nat}
    (hf : (flush P n1 n2 s).2 = true) (ho : (flush P n1 n2 s).1.oof = false)
    (hsr : (flush P n1 n2 s).1.sr = s.sr) :
    ∃ f, ((flush P n1 n2 s).1.effs f).job = .attrs y ∧ ((flush P n1 n2 s).1.effs f).ran = true ∧
      (((flush P n1 n2 s).1.effs f).ok = true →
        ∃ v, KeyVal (flush P n1 n2 s).1 y k v ∧ Evaluates P (flush P n1 n2 s).1 e v) := by
  have mf := ms.trans (flush_moves n1 n2 s ho)
  obtain ⟨w, h⟩ := m.later mf
  have hcur := flush_current n1 n2 s (m.later ms).1 hf ho hsr
  generalize hs : (flush P n1 n2 s).1 = s' at *
  obtain ⟨_, el, _, _, h1, h2, h3, _, _, _, hkeep, _⟩ := m.first
  have wc := (m.later .refl).1
  obtain ⟨el', h4, h5⟩ := moves_el mf wc h1
  obtain ⟨f, hj⟩ := h.has y el' h4 (h5.2.1.trans h2)
  obtain ⟨h6, h7⟩ := hcur f (w.job f y hj).1
  refine ⟨f, hj, h6, fun hok => ⟨_, ⟨el', h4, h5.2.1.trans h2, rfl⟩, ?_⟩⟩
  obtain ⟨as', ent, bs', g1, g2, g3, _⟩ := mkEnts_split (P := P) as k (.ex e) bs a
  rw [← hd] at g1 g3
  exact applied_value w (h.app f y el' hj h4 hok) h7 (by rw [h5.2.2.1, h3, g1]) hk (by rw [g2]; exact hb)
    ((g3.keep hkeep).keep (moves_keep mf).1)

/-- **A dispatch does not evaluate the attributes** (event.spread.evaluation): no evaluation, in particular no
    dispatch, changes the merged object of an element; and the listener of a key uses the value in it
    (`spread_called`). -/
theorem spread_not_by_dispatch {t : Task} {s : St} {r : R} (h : Runs P t s r) {y : Nat} {k : String} {v : Val}
    (hv : KeyVal s y k v) : KeyVal r.1 y k v := by
  obtain ⟨el, h1, h2⟩ := hv
  exact ⟨el, by rw [h.le.els]; exact h1, h2⟩

/-! ## svelte:element -/

/-- The attributes of a `svelte:element` are applied together as one merged object, with or without a spread
    attribute (event.svelte-element): all theorems about `MadeM` apply to it. -/
theorem svelte_element_merges {d : Decl} (h : d.dynamic = true) : d.merges = true := by simp [Decl.merges, h]

/-- A handler is delegated exactly when its event type is a delegated type and its name has no `capture` suffix
    (sec-applyspreadeventhandler step 2). -/
theorem delegates_iff (k : String) : delegates k = true ↔
    (eventAttributeTarget k).capture = false ∧ isDelegatedEventType (eventAttributeTarget k).type = true := by
  simp [delegates]

/-- **The event attributes of a `svelte:element` are spread event handlers** (event.svelte-element): in every state
    after its creation, for every event key `k`, with the value `v` in the merged object: when `v` is undefined or
    null, the element has no listener for the key; otherwise it has exactly one, of the type and the phase of the
    name, which is delegated (`managed = false`) for a delegated event type without the `capture` suffix and a managed
    listener on the element otherwise. No event key was ever set as an attribute: each operation for it was the event
    handler, and the element has no content attribute of that name. -/
theorem svelte_element_handlers {n : Nat} {d : Decl} {y : Nat} {a c : St} (hr : Reach P a) (hd : d.dynamic = true)
    (hy : y = a.ne) (hc : c = step P n a (.create d)) (ho : c.oof = false) {s : St} (ms : Moves P c s) :
    ∃ el, s.els y = some el ∧ ∀ k, evKey k = true →
      (el.lis.filter (·.key == k) = if (valOf el.prev k).nullish then [] else
        [⟨k, (eventAttributeTarget k).type, (eventAttributeTarget k).capture, !delegates k,
          keyFn k (valOf el.prev k)⟩]) ∧
      el.dom.attrs k = none ∧ ∀ o ∈ el.dom.trace, o.key = k → ∃ v, o.act = .event v := by
  have m : MadeM P n d y a c := ⟨hr, svelte_element_merges hd, hy, hc, ho⟩
  obtain ⟨_, h⟩ := m.later ms
  obtain ⟨_, el, _, _, h1, h2, _⟩ := m.first
  obtain ⟨el', h4, h5⟩ := moves_el ms (m.later .refl).1 h1
  have hm := h.mel y el' h4 (h5.2.1.trans h2)
  exact ⟨el', h4, fun k hk => ⟨hm.lis k hk, hm.attrs k hk, fun o ho e => hm.trace o ho (e ▸ hk)⟩⟩

/-- **The attribute named exactly `on`** of a `svelte:element` (event.svelte-element) is an event key, whose event type
    is the empty String, handled by a managed listener: by `svelte_element_handlers` it gets a listener of that type
    and is not set as an attribute. -/
theorem svelte_element_on (h : HFn) : evKey "on" = true ∧ delegates "on" = false ∧
    lisOf "on" h = ⟨"on", "", false, true, h⟩ := by
  have e : eventAttributeTarget "on" = ⟨"", false⟩ := by decide
  have hd : delegates "on" = false := by unfold delegates; rw [e]; decide
  exact ⟨evKey_on, hd, by unfold lisOf; rw [hd, e]; rfl⟩

/-- **The handler expressions of a `svelte:element` are evaluated with the other attributes** (event.svelte-element,
    event.spread.evaluation), at its creation (`spread_evaluated_at_creation`) and when a signal changed: after a flush
    that completed, the value that the listener uses is the current value of the expression. -/
theorem svelte_element_evaluation {n : Nat} {d : Decl} {y : Nat} {a c : St} (hr : Reach P a) (hdy : d.dynamic = true)
    (hy : y = a.ne) (hc : c = step P n a (.create d)) (hof : c.oof = false) {as bs : List (String × AttrV)}
    {k : String} {e : Ex} (hd : d.entries = as ++ (k, .ex e) :: bs) (hk : evKey k = true) (hb : k ∉ bs.map (·.1)) :
    (∀ vs s2, evalEnts P n (mkEnts P d.entries a).2 (a.firstRun P d) = (s2, .ok vs) →
      ∃ ent v s3 s4, EntOK P c (.ex e) ent ∧ Le P (a.firstRun P d) s3 ∧ evalEnt P n ent s3 = (s4, .ok v) ∧
        KeyVal c y k v ∧
        (e.isFunc = false → ∃ s5 s6, Core P (a.firstRun P d) s5 ∧ Runs P (.ex .undef e) s5 (s6, .ok v) ∧ Past s6 c)) ∧
    ∀ s, Moves P c s → ∀ n1 n2, (flush P n1 n2 s).2 = true → (flush P n1 n2 s).1.oof = false →
      (flush P n1 n2 s).1.sr = s.sr →
      ∃ f, ((flush P n1 n2 s).1.effs f).job = .attrs y ∧ ((flush P n1 n2 s).1.effs f).ran = true ∧
        (((flush P n1 n2 s).1.effs f).ok = true →
          ∃ v, KeyVal (flush P n1 n2 s).1 y k v ∧ Evaluates P (flush P n1 n2 s).1 e v) := by
  have m : MadeM P n d y a c := ⟨hr, svelte_element_merges hdy, hy, hc, hof⟩
  refine ⟨fun vs s2 h => ?_, fun s ms n1 n2 hf ho hsr => spread_evaluated_after_flush m hd hk hb ms hf ho hsr⟩
  obtain ⟨_, _, _, s2', res, h1, _, _, h2⟩ := spread_evaluated_at_creation m hd hk hb
  rw [h] at h1
  obtain ⟨ent, v, s3, s4, g1, g2, g3, _, g4, g5⟩ := h2 vs (Prod.mk.inj h1).2.symm
  exact ⟨ent, v, s3, s4, g1, g2, g3, g4, g5⟩

/-- **An arrow function keeps its lexical this value on such an element too** (event.handler.arrow-lexical,
    event.svelte-element): when the last run of the effect of the element completed normally, the value of an event
    attribute whose expression is a function expression or an arrow function is the function object that was created with
    the element, and the body of an arrow function runs with the this value undefined. -/
theorem svelte_element_arrow {n : Nat} {d : Decl} {y : Nat} {a c : St} (m : MadeM P n d y a c)
    {as bs : List (String × AttrV)} {k : String} {arrow : Bool} {b : Nat}
    (hd : d.entries = as ++ (k, .ex (.func arrow b)) :: bs) (hk : evKey k = true) (hb : k ∉ bs.map (·.1)) :
    ∃ g, g < c.nc ∧ ∀ s, Moves P c s → ∀ f, (s.effs f).job = .attrs y → (s.effs f).ok = true →
      s.clos g = ⟨arrow, b, .undef⟩ ∧ KeyVal s y k (.fn g) ∧
      ∀ x r, y ∈ path s.els s.ne x → Runs P (.disp (handlersAt s x (eventAttributeTarget k).type)) s r →
        ∃ s0 r0 r1, CalledAt P s x (eventAttributeTarget k).type y (lisOf k (keyFn k (.fn g))) s0 r0 r ∧
          Runs P (.ex (if arrow then .undef else .el y) (P.bodies b))
            ((s0.start y k).obs [.enter g (if arrow then .undef else .el y)]) r1 ∧ r0 = restore s0 r1 := by
  obtain ⟨_, el, _, _, h1, h2, h3, _, _, _, hkeep, _⟩ := m.first
  obtain ⟨as', ent, bs', g1, g2, g3, _⟩ := mkEnts_split (P := P) as k (.ex (.func arrow b)) bs a
  rw [← hd] at g1 g3
  have g3 := g3.keep hkeep
  cases g3 with
  | ex hf _ => cases hf
  | memo hf _ _ _ _ => cases hf
  | @func _ _ g hc hcl =>
    refine ⟨g, hc, fun s ms f hj hok => ?_⟩
    obtain ⟨w, h⟩ := m.later ms
    have hcl' : s.clos g = ⟨arrow, b, .undef⟩ := ((moves_keep ms).1.clos g hc).trans hcl
    obtain ⟨el', h4, h5⟩ := moves_el ms (m.later .refl).1 h1
    have hkv : KeyVal s y k (.fn g) := by
      refine ⟨el', h4, h5.2.1.trans h2, ?_⟩
      obtain ⟨n', s1, s2, vs, q1, q2, q3, q4, _, _, q7⟩ := h.app f y el' hj h4 hok
      rw [h5.2.2.1, h3, g1] at q3
      obtain ⟨va, v, vb, s3, s4, p1, p2, p3, _⟩ := evalEnts_split n' as' k _ bs' s1 s2 vs q1 q3 q4
      cases p3
      have hm := merge_last va vb k (.fn g) (by rw [p2, g2]; exact hb)
      rcases q7 k hk with h | ⟨h, _⟩
      · rw [h, p1]; exact hm.2
      · rw [p1, hm.1] at h; cases h
    refine ⟨hcl', hkv, fun x r hy hr => ?_⟩
    obtain ⟨s0, r0, r1, h6, ⟨n', h7, h8⟩, h9⟩ := spread_calls w h hk hkv hy hr
    have hcl0 : (s0.start y k).clos g = ⟨arrow, b, .undef⟩ :=
      (moves_keep (Moves.ev h6.before.1 h6.before.2.2)).1.clos g
        (Nat.lt_of_lt_of_le hc (moves_keep ms).1.nc) |>.trans hcl'
    cases n' with
    | zero => rw [← h7] at h8; simp [go] at h8
    | succ n' =>
      refine ⟨s0, r0, r1, h6, ⟨n', ?_, h8⟩, h9⟩
      rw [← h7]
      simp [go, hcl0]

end SvelteRender.Pkg12Events04
