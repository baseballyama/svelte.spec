/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: every reachable state has the invariant, so its history is
  valid (sec-flush, sec-transition-functions).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Sweep

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend tOfL tOfU truthy)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- Destroying content keeps the invariant when no intro is scheduled. -/
theorem Inv.destroy {C : Ctx F} {S : St F} {K : List Task} (I : Inv C S [] K [] none none) {u : UState F} {D : Nat → Prop}
    (h : Dk S.u u D) : Inv C { S with u } [] K [] none none := by
  have back : ∀ (m : Nat) (y : UMgr), S.u.mgrs[m]? = some y → ∃ y' : UMgr, u.mgrs[m]? = some y' ∧
      y'.el = y.el ∧ y'.dir = y.dir ∧ y'.introRun = y.introRun := by
    intro m y hy
    have hlt := (List.getElem?_eq_some_iff.mp hy).1
    rw [← h.mlen] at hlt
    obtain ⟨y0, e0, a1, a2, _, a4, _⟩ := h.mg m _ (List.getElem?_eq_getElem hlt)
    rw [hy] at e0; cases e0
    exact ⟨_, List.getElem?_eq_getElem hlt, a1, a2, a4⟩
  constructor
  · exact I.valid
  · intro v; have := I.env v; simp only [UState.var, h.env] at this ⊢; exact this
  · exact I.src
  · exact I.dinv
  · exact I.dasg
  · exact I.loc
  · intro m y' hy'
    obtain ⟨y, hy, _, _, e, _⟩ := h.mg m y' hy'
    rw [e]; exact I.cfg m y hy
  · exact I.nconfs
  · exact I.confs
  · exact I.objs
  · intro m el d i hm
    obtain ⟨y, hy, e1, e2⟩ := I.reqs m el d i hm
    obtain ⟨y', hy', k1, k2, _⟩ := back m y hy
    exact ⟨y', hy', k1.trans e1, k2.trans e2⟩
  · intro r m i cid hm; have := I.runs r m i cid hm; simp only [h.rlen, h.mlen]; exact this
  · intro r i c hm; have := I.defs r i c hm; simp only [h.rlen]; exact this
  · intro r x' hx'
    obtain ⟨x, hx, k, _⟩ := h.rg r x' hx'
    obtain ⟨m, cid, y, h1, h2, h3, h4, h5, h6⟩ := I.info r x hx
    obtain ⟨y', hy', _, k2, _⟩ := back m y h3
    refine ⟨m, cid, y', k.1.trans h1, by rw [k.2.1]; exact h2, hy', ?_, ?_, fun hY => (h6 hY).keep k rfl rfl⟩
    · rw [k.2.1, k2]; exact h4
    · rw [k.2.2.2.1]; exact h5
  · intro r x' m hx' hm hi ha hb hf
    obtain ⟨x, hx, k, _⟩ := h.rg r x' hx'
    obtain ⟨h1, y, h2, h3⟩ := I.prog r x m hx (by rw [← k.1]; exact hm) (by rw [← k.2.1]; exact hi)
      (k.2.2.2.2.1 ha) (k.2.2.2.2.2.1 hb) (k.2.2.2.2.2.2 hf)
    obtain ⟨y', hy', _, _, k3⟩ := back m y h2
    exact ⟨h1, y', hy', by rw [k3]; exact h3⟩
  · intro m y' r hy' hr
    obtain ⟨y, hy, _, _, _, e1, e2, _⟩ := h.mg m y' hy'
    simp only [h.rlen]; exact I.rr m y r hy (by rw [← e1, ← e2]; exact hr)
  · rw [← I.nothrow, ← h.failed]
  · intro m y' hy' ha
    obtain ⟨y, hy, e1, _, _, _, _, f⟩ := h.mg m y' hy'
    have hal : y.alive = true := by
      rcases f with f | f
      · rw [← f]; exact ha
      · rw [f.2] at ha; cases ha
    have := I.doc m y hy hal
    simp only [St.inDoc, Bool.and_eq_true, List.contains_iff_mem] at this ⊢
    rw [e1]
    refine ⟨(h.els _ this.1).elim id (fun hd => ?_), this.2⟩
    rw [hd m y' hy' e1] at ha; cases ha
  · intro _ hm; cases hm
  · intro hf; exact I.live (by rw [← h.failed]; exact hf)
  · intro t hm
    obtain ⟨x, m, cid, h1, h2, h3, h4, h5⟩ := I.tasks t hm
    have hl := (List.getElem?_eq_some_iff.mp h1).1
    rw [← h.rlen] at hl
    obtain ⟨x0, e0, k, p⟩ := h.rg t.r _ (List.getElem?_eq_getElem hl)
    rw [h1] at e0; cases e0
    exact ⟨_, m, cid, List.getElem?_eq_getElem hl, by rw [p]; exact h2, by rw [k.2.1]; exact h3, h4, h5⟩
  · exact I.tnd

/-- The invariant only depends on the environment, the elements, the managers, the runs and `failed` of the state. -/
theorem Inv.upd {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X Y : Option Nat} (I : Inv C S E K P X Y)
    {u : UState F} (h1 : u.env = S.u.env) (h2 : u.els = S.u.els) (h3 : u.failed = S.u.failed) (h4 : u.mgrs = S.u.mgrs)
    (h5 : u.runs = S.u.runs) : Inv C { S with u } E K P X Y := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21⟩, ds, loc, ins, hist, effs, tasks, confs, objs⟩ := S
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21⟩ := u
  simp only at h1 h2 h3 h4 h5
  subst h1; subst h2; subst h3; subst h4; subst h5
  exact ⟨I.valid, I.env, I.src, I.dinv, I.dasg, I.loc, I.cfg, I.nconfs, I.confs, I.objs, I.reqs, I.runs, I.defs, I.info,
    I.prog, I.rr, I.nothrow, I.doc, I.effs, I.live, I.tasks, I.tnd⟩

/-- A state between two operations after the intros of a flush have been requested, with the tasks `K`. -/
structure Core (C : Ctx F) (S : St F) (K : List Task) : Prop where
  inv : Inv C S [] K [] none none
  ready : Ready S.hist
  bnd : Bnd S.u
  ti : TI S (itsL S.u.tree)
  effs : S.effs = []
  tasks : S.tasks = K

theorem TI.same {S S' : St F} {l : List It} (h : TI S l) (hc : Cl l) (h1 : S'.u.mgrs = S.u.mgrs) (h2 : S'.u.info = S.u.info)
    (h3 : S'.u.failed = S.u.failed) (h4 : ∀ m, lastRun S'.hist m = lastRun S.hist m) : TI S' l := by
  refine h.keep hc (M := fun _ => False) (D := fun _ => False) (S' := { S' with hist := S.hist, effs := S.effs }) (.of ⟨congrArg _ h1, fun _ y h => ⟨y, by rw [← h1]; exact h, rfl, rfl, rfl⟩⟩
    h2 (by rw [h3]; exact id) rfl (p := []) rfl (by simp) (fun _ _ _ h => h)) (fun _ _ => ⟨id, id⟩) |> fun k => ⟨k.1, fun it hi => ?_⟩
  have := k.2 it hi
  cases it with
  | node iid ms => exact this
  | lv k => intro m hm y hy ho hf r; rw [h4]; exact this m hm y hy ho hf r

theorem TI.sweep {S : St F} {u : UState F} {a a' : List It} (h : TI S a) (s : Sw S.u u a a') : TI { S with u } a' := by
  obtain ⟨D, k, d⟩ := s.dk
  refine ⟨s.sub.nodup h.1, fun it hi => ?_⟩
  cases it with
  | node iid ms =>
    obtain ⟨g1, g2, g3⟩ := h.2 _ (s.node iid ms hi)
    refine ⟨by rw [k.info]; exact g1, fun m hm => ?_, Own.next k g3⟩
    obtain ⟨y, a, b, c⟩ := g2 m hm
    have hl := (List.getElem?_eq_some_iff.mp a).1
    rw [← k.mlen] at hl
    obtain ⟨y0, e0, a1, _, _, _, _, f⟩ := k.mg m _ (List.getElem?_eq_getElem hl)
    rw [a] at e0; cases e0
    refine ⟨_, List.getElem?_eq_getElem hl, a1.trans b, ?_⟩
    rcases f with f | f
    · rw [f]; exact c
    · exact absurd (mem_mansI.mpr ⟨iid, ms, hi, hm⟩) (d m f.1).2
  | lv k' =>
    obtain ⟨k0, h0, h1⟩ := s.lv k' hi
    intro m hm
    have hc : tOfL u true k0 = tOfL S.u true k0 := by
      apply tOfL_congr
      intro m _
      cases hy' : u.mgrs[m]? with
      | none =>
        have : S.u.mgrs[m]? = none := by rw [List.getElem?_eq_none_iff] at hy' ⊢; rw [← k.mlen]; exact hy'
        rw [this]
      | some y' => obtain ⟨y, a, _, b, _⟩ := k.mg m y' hy'; rw [a]; simp [b]
    rw [show tOfL _ true k' = tOfL u true k0 from h1 _ _, hc] at hm
    intro y' hy' ho hf
    obtain ⟨y, a, _, b, _⟩ := k.mg m y' hy'
    exact h.2 _ h0 m hm y a (by rw [← b]; exact ho) (by rw [← k.failed]; exact hf)

theorem TI.owns {S : St F} {a : List It} (h : TI S a) : Owns S.u a := fun _ _ hi => (h.2 _ hi).2.2

theorem Dk.bnd {u u' : UState F} {D : Nat → Prop} (h : Dk u u' D) (b : Bnd u) : Bnd u' := by
  intro m y' hy
  obtain ⟨y, a, e, _⟩ := h.mg m y' hy
  rw [h.info, e]; exact b m y a

theorem sweep_core {C : Ctx F} {S : St F} {K : List Task} (h : Core C S K) : Core C { S with u := MotionU.sweep S.u } K := by
  obtain ⟨s, _⟩ := sweepL_ok S.u.tree S.u h.ti.1 h.ti.owns
  obtain ⟨D, k, _⟩ := s.dk
  have I1 := (h.inv.destroy k).upd (u := MotionU.sweep S.u) rfl rfl rfl rfl rfl
  exact ⟨I1, h.ready, k.bnd h.bnd, (h.ti.sweep s).same (cl_itsL _) (S' := { S with u := MotionU.sweep S.u }) rfl rfl rfl (fun _ => rfl), h.effs, h.tasks⟩

theorem failCheck_core {C : Ctx F} {S : St F} {K : List Task} (h : Core C S K) : Core C { S with u := MotionU.failCheck S.u } K := by
  unfold MotionU.failCheck
  split
  · have k := dk_L S.u.view S.u.tree S.u h.ti.owns
    have I1 := (h.inv.destroy k).upd (u := { MotionU.destroyL S.u S.u.view S.u.tree with tree := [], pends := (MotionU.destroyL S.u S.u.view S.u.tree).pends.map (fun x => { x with live := false }) }) rfl rfl rfl rfl rfl
    exact ⟨I1, h.ready, k.bnd h.bnd, by simp [TI, itsL, mansI], h.effs, h.tasks⟩
  · exact h

/-! ## The clock -/

theorem nextDue_ok {u : UState F} {T : F} {r : Nat} {d : F} (h : MotionU.nextDue u T = some (r, d)) :
    ∃ x : URun F, u.runs[r]? = some x ∧ x.aborted = false ∧ x.phase.isFin = false := by
  have key : ∀ (l : List Nat) (acc : Option (Nat × F)),
      (∀ r d, acc = some (r, d) → ∃ x : URun F, u.runs[r]? = some x ∧ x.aborted = false ∧ x.phase.isFin = false) →
      ∀ r d, l.foldl (fun acc r =>
    match u.run? r with
    | some x =>
      if x.aborted then acc else
      let due : Option F := match x.phase with
        | .wait a => some a
        | .play tm => some tm.endsAt
        | .fin => none
      match due with
      | some d =>
        if T < d then acc else
        match acc with
        | some (_, d') => if d < d' then some (r, d) else acc
        | none => some (r, d)
      | none => acc
    | none => acc) acc = some (r, d) → ∃ x : URun F, u.runs[r]? = some x ∧ x.aborted = false ∧ x.phase.isFin = false := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      intro r d
      split
      · rename_i x hx
        have hx : u.runs[a]? = some x := hx
        split
        · exact h r d
        · rename_i hab
          have hab : x.aborted = false := by simpa using hab
          have fin : ∀ {d'}, (some (a, d') = some (r, d)) → x.phase.isFin = false →
              ∃ x : URun F, u.runs[r]? = some x ∧ x.aborted = false ∧ x.phase.isFin = false := by
            intro d' e hf; cases e; exact ⟨x, hx, hab, hf⟩
          cases hp : x.phase with
          | fin => dsimp only; exact h r d
          | wait a' =>
            have hf : x.phase.isFin = false := by rw [hp]; rfl
            dsimp only
            repeat' split
            all_goals first | exact h r d | exact fun e => fin e hf
          | play tm =>
            have hf : x.phase.isFin = false := by rw [hp]; rfl
            dsimp only
            repeat' split
            all_goals first | exact h r d | exact fun e => fin e hf
      · exact h r d
  exact key _ none (fun _ _ h => by cases h) r d h

theorem Qt.core {C : Ctx F} {S S' : St F} {K : List Task} (h : Core C S K) (I : Inv C S' [] K [] none none) (hR : Ready S'.hist)
    (q : Qt S S') : Core C S' K :=
  ⟨I, hR, q.same.bnd q.info h.bnd, by rw [q.tree]; exact h.ti.keep (cl_itsL _) (q.fr (fun _ => False) (fun _ => False)) (fun _ _ => ⟨id, id⟩),
    q.effs.trans h.effs, q.tasks.trans h.tasks⟩

theorem settle_core {C : Ctx F} (T : F) : ∀ (n : Nat) {S : St F}, Core C S [] → Core C (settle C S T n) []
  | 0, S, h => by unfold settle; exact h
  | n + 1, S, h => by
    unfold settle
    split
    · exact h
    · rename_i r d hd
      obtain ⟨x, hx, ha, hf⟩ := nextDue_ok hd
      have h1 : Core C { S with u := { S.u with now := d } } [] :=
        ⟨h.inv.upd rfl rfl rfl rfl rfl, h.ready, h.bnd, h.ti.same (cl_itsL _) rfl rfl rfl (fun _ => rfl), h.effs, h.tasks⟩
      dsimp only
      simp only [UState.run?, hx]
      apply settle_core T n
      apply sweep_core (S := (match x.phase with
          | .wait _ => startRun C { S with u := { S.u with now := d } } r
          | _ => finishRun C { S with u := { S.u with now := d } } r))
      split
      · obtain ⟨I, hR, q⟩ := startRun_ok h1.inv (r := r) (x := x) hx hf ha h1.ready (fun _ h => by cases h)
        exact q.core h1 I hR
      · obtain ⟨I, hR, q⟩ := finishRun_ok h1.inv (r := r) (x := x) hx hf ha h1.ready (fun _ h => by cases h)
        exact q.core h1 I hR

/-! ## Flushes -/

/-- The state after the blocks of a flush have been updated. -/
structure Built (C : Ctx F) (S : St F) : Prop where
  good : Good C S
  ti : TI S (itsL S.u.tree)
  effs : ∀ m ∈ S.effs, m ∈ mansI (itsL S.u.tree)
  lvo : ∀ k, .lv k ∈ itsL S.u.tree → ∀ m ∈ mansI (itsL k), m ∉ S.effs

theorem runEffs_core {C : Ctx F} {S : St F} (h : Built C S) : Core C (runEffs C S) (runEffs C S).tasks := by
  obtain ⟨⟨I, hR, hb⟩, ti, he, hl⟩ := h
  have I0 : Inv C { S with effs := [] } S.effs S.tasks [] none none := I.cast rfl rfl rfl rfl rfl rfl rfl
  have ti0 : TI { S with effs := [] } (itsL S.u.tree) := ti.same (cl_itsL _) rfl rfl rfl (fun _ => rfl)
  have hmem : ∀ m, m ∈ (mansOf S.u.tree).filter S.effs.contains ↔ m ∈ S.effs := by
    intro m
    rw [List.mem_filter, mansOf_eq, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨he m h, h⟩⟩
  have t := transIn_fold (C := C) ((mansOf S.u.tree).filter S.effs.contains) (E' := []) I0 hR
    (List.Pairwise.filter _ (by rw [mansOf_eq]; exact ti.1)) (fun m hm => by
      obtain ⟨y, a, b, c, d⟩ := I.effs m ((hmem m).mp hm)
      exact ⟨y, a, b, fun _ => d, fun _ _ ho => c ho⟩) (fun m hm => .inl ((hmem m).mpr hm)) (fun _ h => by cases h)
  exact ⟨t.inv, t.ready, t.same.bnd t.info hb, by
      rw [show (runEffs C S).u.tree = S.u.tree from t.tree]
      exact ti0.keep' (cl_itsL _) t.fr (fun _ _ => id) (fun k hk m hm h => hl k hk m hm ((hmem m).mp h)), t.effs, rfl⟩

/-- A state after a flush or an animation frame. -/
def Rest (C : Ctx F) (S : St F) : Prop := Core C S []

theorem finish_rest {C : Ctx F} {S : St F} (h : Built C S) : Rest C (finish C S) := by
  have h1 := sweep_core (failCheck_core (runEffs_core h))
  generalize hS1 : ({ runEffs C S with u := MotionU.sweep (MotionU.failCheck (runEffs C S).u) } : St F) = S1 at h1
  have hK : S1.tasks = (runEffs C S).tasks := by rw [← hS1]
  rw [← hK] at h1
  obtain ⟨I2, hR2, f2, t2, e2, k2, s2, i2⟩ := drain_ok h1.inv h1.ready
  have h2 : Core C (drain C S1) [] := ⟨I2, hR2, s2.bnd i2 h1.bnd, by
    rw [t2]; exact h1.ti.keep (cl_itsL _) f2 (fun _ _ => ⟨id, id⟩), e2.trans h1.effs, k2⟩
  have h3 := sweep_core h2
  have h4 := settle_core (S := { drain C S1 with u := MotionU.sweep (drain C S1).u }) (MotionU.sweep (drain C S1).u).now (MotionU.fuelOf (MotionU.sweep (drain C S1).u)) h3
  have hfin : finish C S = (settle C { drain C S1 with u := MotionU.sweep (drain C S1).u } (MotionU.sweep (drain C S1).u).now
      (MotionU.fuelOf (MotionU.sweep (drain C S1).u))).ev .flushEnd := by rw [← hS1]; rfl
  rw [hfin]
  generalize settle C _ _ _ = S4 at h4
  obtain ⟨I5, hR5⟩ := h4.inv.silent (P' := []) h4.ready (e := .flushEnd) trivial (fun hn => by
    obtain ⟨l1, l2⟩ := h4.inv.live (h4.inv.nothrow.mpr hn)
    exact ⟨fun es ms h m hm => (l1 es ms h m hm).elim (fun h => by cases h) id,
      fun es ms h m hm => (l2 es ms h m hm).elim (fun h => by cases h) id⟩) (fun h => by cases h) (fun _ => id) (fun _ _ h => by cases h)
  exact ⟨I5, hR5, h4.bnd, h4.ti.same (cl_itsL _) rfl rfl rfl (fun _ => rfl), h4.effs, h4.tasks⟩

/-- A write of a variable. -/
theorem Inv.write {C : Ctx F} {S : St F} {K : List Task} {E : List Nat} (I : Inv C S E K [] none none) (hR : Ready S.hist) (w : Nat × Val) :
    Inv C { S with u := { S.u with env := w :: S.u.env }, ds := SvelteReactivity.XM.setS (xg C.globs) w.1 w.2 S.ds,
                   hist := .write w.1 w.2 :: S.hist } E K [] none none ∧ Ready (.write w.1 w.2 :: S.hist) := by
  have hm : ∀ {e' : Ev}, (∀ v x, e' ≠ .write v x) → e' ∈ Ev.write w.1 w.2 :: S.hist → e' ∈ S.hist := by
    intro e' h h'
    rcases List.mem_cons.mp h' with h' | h'
    · exact absurd h' (h _ _)
    · exact h'
  have hs : ∀ v, (SvelteReactivity.XM.setS (xg C.globs) w.1 w.2 S.ds).sval v = if w.1 = v then w.2 else S.ds.sval v := by
    intro v
    unfold SvelteReactivity.XM.setS
    split
    · rename_i h
      have h : (w.2 == S.ds.sval w.1) = true := by simpa [SvelteReactivity.XM.XGraph.srcEquals, xg, SvelteReactivity.XM.ofBase, graphOf] using h
      split
      · rename_i e; rw [← e]; exact (eq_of_beq h).symm
      · rfl
    · simp only [SvelteReactivity.fset]
      by_cases e : v = w.1
      · subst e; simp
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  refine ⟨?_, fun _ => trivial⟩
  constructor
  · exact ⟨trivial, hR _, I.valid⟩
  · intro v
    have := I.env v
    simp only [UState.var, valOf] at this ⊢
    rw [List.lookup_cons]
    by_cases e : w.1 = v
    · subst e; simp
    · rw [ite_eq_right e, show (v == w.1) = false by simpa using Ne.symm e]; exact this
  · intro v; rw [hs]; simp only [valOf]; split
    · rfl
    · exact I.src v
  · exact SvelteReactivity.XM.setS_inv _ I.dinv _ _
  · intro j
    show (SvelteReactivity.XM.setS (xg C.globs) w.1 w.2 S.ds).asg j = false
    unfold SvelteReactivity.XM.setS; split <;> exact I.dasg j
  · exact I.loc
  · exact I.cfg
  · exact I.nconfs
  · intro m c h; exact I.confs m c (hm (fun _ _ h => by cases h) h)
  · intro m c id' h; exact I.objs m c id' (hm (fun _ _ h => by cases h) h)
  · intro m el d i h; exact I.reqs m el d i (hm (fun _ _ h => by cases h) h)
  · intro r m i cid h; exact I.runs r m i cid (hm (fun _ _ h => by cases h) h)
  · intro r i c h; exact I.defs r i c (hm (fun _ _ h => by cases h) h)
  · intro r x hx
    obtain ⟨m, cid, y, h1, h2, h3, h4, h5, h6⟩ := I.info r x hx
    exact ⟨m, cid, y, h1, List.mem_cons_of_mem _ h2, h3, h4, h5, h6⟩
  · exact I.prog
  · exact I.rr
  · exact I.nothrow.trans ⟨fun g m c h => g m c (hm (fun _ _ h => by cases h) h), fun g m c h => g m c (List.mem_cons_of_mem _ h)⟩
  · exact I.doc
  · intro m h
    obtain ⟨y, hy, h1, h2, es, ms, h3, h4⟩ := I.effs m h
    exact ⟨y, hy, h1, h2, es, ms, h3, h4.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
  · intro hf; have := I.live hf; simpa [seg] using this
  · intro t ht
    obtain ⟨x, m, cid, h1, h2, h3, h4, h5⟩ := I.tasks t ht
    exact ⟨x, m, cid, h1, h2, List.mem_cons_of_mem _ h3, h4, h5⟩
  · exact I.tnd

theorem writeAll_core {C : Ctx F} : ∀ (ws : List (Nat × Val)) {S : St F}, Core C S [] → Core C (writeAll C S ws) [] ∧ (writeAll C S ws).u.tree = S.u.tree
  | [], S, h => ⟨h, rfl⟩
  | w :: ws, S, h => by
    obtain ⟨I, hR⟩ := h.inv.write h.ready w
    have h1 : Core C (St.mk { S.u with env := w :: S.u.env } (SvelteReactivity.XM.setS (xg C.globs) w.1 w.2 S.ds) S.loc S.inserted
        (.write w.1 w.2 :: S.hist) S.effs S.tasks S.confs S.objs) [] := ⟨I, hR, h.bnd, h.ti.same (cl_itsL _) rfl rfl rfl (fun _ => rfl), h.effs, h.tasks⟩
    obtain ⟨h2, t2⟩ := writeAll_core ws h1
    exact ⟨h2, t2⟩

theorem Core.silent {C : Ctx F} {S : St F} (h : Core C S []) {e : Ev} (he : Silent e) (hok : Ok C S.hist e) (hp : ∀ es ms, e ≠ .pause es ms) :
    Core C (S.ev e) [] := by
  obtain ⟨I, hR⟩ := h.inv.silent (P' := []) h.ready he hok (fun _ => ⟨rfl, rfl⟩) (fun _ => id) (fun es ms h => absurd h (hp es ms))
  refine ⟨I, hR, h.bnd, h.ti.same (cl_itsL _) rfl rfl rfl (fun m => ?_), h.effs, h.tasks⟩
  show lastRun (e :: S.hist) m = _
  cases e <;> first | rfl | exact he.elim

theorem Core.upd {C : Ctx F} {S : St F} (h : Core C S []) {u : UState F} (h1 : u.env = S.u.env) (h2 : u.els = S.u.els)
    (h3 : u.failed = S.u.failed) (h4 : u.mgrs = S.u.mgrs) (h5 : u.runs = S.u.runs) (h6 : u.info = S.u.info) (h7 : u.tree = S.u.tree) :
    Core C { S with u } [] :=
  ⟨h.inv.upd h1 h2 h3 h4 h5, h.ready, fun m y hy => (by rw [h6]; exact h.bnd m y (by rw [← h4]; exact hy)),
    by rw [show ({ S with u } : St F).u.tree = _ from h7]; exact h.ti.same (cl_itsL _) h4 h6 h3 (fun _ => rfl), h.effs, h.tasks⟩

theorem Core.good {C : Ctx F} {S : St F} (h : Core C S []) : Good C S :=
  ⟨by rw [h.effs, h.tasks]; exact h.inv, h.ready, h.bnd⟩

/-- The content of an update replaces the tree. -/
theorem Built.of {C : Ctx F} {S S1 : St F} {l : List It} {t : List INode} (hl : ∀ m ∈ mansI l, m < S.u.mgrs.length) (he : S.effs = [])
    (g : Good C S1) (u : Up S S1 l (itsL t)) (ie : Bool) :
    Built C { S1 with u := { S1.u with tree := t, ie } } := by
  refine ⟨⟨g.1.upd rfl rfl rfl rfl rfl, g.2.1, g.2.2⟩, u.ti.same (cl_itsL _) rfl rfl rfl (fun _ => rfl), fun m hm => ?_, fun k hk m hm hm' => ?_⟩
  · rcases u.effs m hm with h | h
    · rw [he] at h; cases h
    · exact h.1
  · have h1 := hl m (u.lvo k hk m hm)
    rcases u.effs m hm' with h | h
    · rw [he] at h; cases h
    · omega

theorem flush_rest {C : Ctx F} {S : St F} (h : Rest C S) (ws : List (Nat × Val)) : Rest C (flush C S ws) := by
  unfold flush
  have h1 := Core.silent (e := .flushStart) h trivial trivial (fun _ _ h => by cases h)
  obtain ⟨h2, t2⟩ := writeAll_core ws h1
  dsimp only
  have h3 := h2.upd (u := { (writeAll C (S.ev .flushStart) ws).u with
    view := ws.foldl (fun (acc : List (Nat × Val)) w => if acc.any (·.1 == w.1) then acc else acc ++ [(w.1, S.u.var w.1)]) []
    ie := true }) rfl rfl rfl rfl rfl rfl rfl
  generalize writeAll C (S.ev .flushStart) ws = S2 at h3
  split
  · rename_i hf
    refine Core.silent (e := .flushEnd) h3 trivial (fun hn => ?_) (fun _ _ h => by cases h)
    have hf' := h3.inv.nothrow.mpr hn
    rw [hf] at hf'; cases hf'
  · have g := h3.good
    obtain ⟨g4, u4⟩ := updL_ok C.prog _ [] _ g ⟨h3.ti, fun m hm => by rw [h3.effs] at hm; cases hm⟩
    refine finish_rest ?_
    exact Built.of (fun m hm => h3.ti.lt hm) h3.effs g4 u4 _

theorem frame_rest {C : Ctx F} {S : St F} (h : Rest C S) (T : F) : Rest C (frame C S T) := by
  unfold frame
  have h1 := settle_core T (MotionU.fuelOf S.u) h
  dsimp only
  generalize settle C S T (MotionU.fuelOf S.u) = S1 at h1
  have key : ∀ (f : UState F → Nat → UState F), (∀ u r, ∃ lg, f u r = { u with log := lg }) → ∀ (l : List Nat) (u : UState F),
      ∃ lg, l.foldl f u = { u with log := lg } := by
    intro f hf l
    induction l with
    | nil => intro u; exact ⟨u.log, rfl⟩
    | cons a l ih =>
      intro u
      obtain ⟨lg, e⟩ := hf u a
      obtain ⟨lg', e'⟩ := ih (f u a)
      exact ⟨lg', by rw [List.foldl_cons, e', e]⟩
  have h2 : ∀ u' : UState F, (∃ lg, u' = { ({ S1.u with now := T } : UState F) with log := lg }) → Rest C { S1 with u := u' } := by
    rintro u' ⟨lg, rfl⟩
    exact h1.upd rfl rfl rfl rfl rfl rfl rfl
  refine h2 _ (key _ (fun u r => ?_) _ _)
  repeat' split
  all_goals first | exact ⟨u.log, rfl⟩ | exact ⟨_, rfl⟩

theorem init_core (C : Ctx F) (intro : Bool) : Core C (init intro : St F) [] := by
  refine ⟨?_, fun _ => trivial, fun m y h => by simp [init] at h, by simp [TI, init, itsL, mansI], rfl, rfl⟩
  constructor
  · exact ⟨trivial, trivial, trivial⟩
  · intro v; rfl
  · intro v; rfl
  · exact SvelteReactivity.XM.init_inv _ _
  · intro j; rfl
  · intro iid d; rfl
  · intro m y h; simp [init] at h
  · rfl
  · intro m c h; simp [init] at h
  · intro m c id h; simp [init] at h
  · intro m el d i h; simp [init] at h
  · intro r m i cid h; simp [init] at h
  · intro r i c h; simp [init] at h
  · intro r x h; simp [init] at h
  · intro r x m h; simp [init] at h
  · intro m y r h; simp [init] at h
  · exact ⟨fun _ m c h => by simp [init] at h, fun _ => rfl⟩
  · intro m y h; simp [init] at h
  · intro m h; cases h
  · intro _; exact ⟨fun es ms h => by simp [init, seg] at h, fun es ms h => by simp [init, seg] at h⟩
  · intro t h; cases h
  · exact List.nodup_nil

theorem mount_rest (C : Ctx F) (env0 : List (Nat × Val)) (intro : Bool) : Rest C (mount C env0 intro) := by
  unfold mount
  obtain ⟨h1, t1⟩ := writeAll_core env0 (init_core C intro)
  dsimp only
  generalize writeAll C (init intro) env0 = S1 at h1
  have g := h1.good
  obtain ⟨g2, u2, _⟩ := create_ok g none [] C.prog
  exact finish_rest (Built.of (fun m hm => by simp [mansI] at hm) h1.effs g2 u2 true)

/-- Every reachable state has the invariant. -/
theorem reach_rest {C : Ctx F} {S : St F} (h : Reach C S) : Rest C S := by
  induction h with
  | mount env0 intro => exact mount_rest C env0 intro
  | flush _ ws ih => exact flush_rest ih ws
  | frame _ T ih => exact frame_rest ih T

/-- **The history of a reachable state is valid** (sec-transition-functions): every event happened when `Ok` says
    that it may, and what `Next` says that must follow a request or a call did follow. -/
theorem reach_valid {C : Ctx F} {S : St F} (h : Reach C S) : Valid C S.hist := (reach_rest h).inv.valid

end SvelteRender.Pkg13Transitions03
