/-
  Annex D.6 (SvelteRender), work package 15-components-10: the requirement on the intro option of `mount` (component.mount.intro).

  * `mount_intro`: by default, `mount` requests exactly the intros of TransitionsOf the content, and none of them is aborted or replaced before it has
    finished;
  * `mount_no_intro`: with `intro: false` there is no transition run and no transition function was called.
-/
import SvelteRender.Pkg15Components10Root

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

/-! ## The intros that the instantiation schedules -/

mutual
theorem inst_rems : ∀ (t : List CNode) (S : UState F) (inn : Option Bool) (ps : List Nat), remsL (instC S inn ps t).2.1 = []
  | [], S, inn, ps => by simp only [instC, remsL]
  | .node id dirs x args kT :: rT, S, inn, ps => by simp only [instC, remsL, inst_rems kT, inst_rems rT, List.append_nil]
  | .ifb c kT :: rT, S, inn, ps => by
    simp only [instC, remsL, inst_rems rT, List.append_nil]
    split <;> simp [remsU, stOwner, inst_rems kT]
  | .dyn n v args cands :: rT, S, inn, ps => by
    simp only [instC, remsL, inst_rems rT, List.append_nil]
    split <;> simp [remsU, remsL, stOwner, instA_rems cands]
theorem instA_rems : ∀ (cs : List (List CNode)) (i : Nat) (S : UState F) (inn : Option Bool) (ps : List Nat), remsL (instA S inn ps cs i).2.1 = []
  | [], _, S, inn, ps => by simp only [instA, remsL]
  | c :: _, 0, S, inn, ps => by simp only [instA]; exact inst_rems c S inn ps
  | _ :: cs, i + 1, S, inn, ps => by simp only [instA]; exact instA_rems cs i S inn ps
end

mutual
/-- Content without a unit that is being removed has nothing to destroy. -/
theorem sweep_idL : ∀ (ns : List INode) (S : UState F), remsL ns = [] → sweepL S ns = (S, ns)
  | [], S, _ => by simp only [sweepL]
  | .el iid ms kids :: rest, S, h => by
    simp only [remsL, List.append_eq_nil_iff] at h
    simp only [sweepL, sweep_idL kids S h.1, sweep_idL rest S h.2]
  | .slot sc us :: rest, S, h => by
    simp only [remsL, List.append_eq_nil_iff] at h
    simp only [sweepL, sweep_idU us us S h.1, sweep_idL rest S h.2]
theorem sweep_idU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), remsU us = [] → sweepU S all us = (S, us)
  | [], S, _ => by simp only [sweepU]
  | .mk k st g kids :: rest, S, h => by
    simp only [remsU, List.append_eq_nil_iff] at h
    cases st with
    | leaving p => simp [stOwner] at h
    | on =>
      simp only [sweepU]
      rw [ite_eq_right (by simp [removable, unitDone, IUnit.st])]
      simp only [sweep_idL kids S h.1.2, sweep_idU all rest S h.2]
end

theorem sweep_id {S : UState F} (h : remsL S.tree = []) : sweep S = S := by
  unfold MotionU.sweep; rw [sweep_idL S.tree S h]

/-- Whether the directive of a manager has an intro. -/
def hasIn (S : UState F) (m : Nat) : Bool := match S.mgr? m with
  | some x => x.dir.isIn
  | none => false

theorem mine_eq (S : UState F) (iid : Nat) (dirs : List UDir) (inn : Option Bool) (S'' : UState F) (h : tags (newMgrs S iid dirs inn).1 <+: tags S'') :
    (newMgrs S iid dirs inn).2.2 = if S.ie then (((newMgrs S iid dirs inn).2.1).filter (fun m => match S''.mgr? m with
      | some x => x.dir.global || inn.getD true
      | none => false)).filter (hasIn S'') else [] := by
  have hd : ∀ i d, dirs[i]? = some d → (S''.mgr? (i + S.mgrs.length)).map UMgr.dir = some d := by
    intro i d e
    have h1 : (tags (newMgrs S iid dirs inn).1)[i + S.mgrs.length]? = some (iid, d) := by
      simp [newMgrs, tags, List.getElem?_append_right, e]
    have h2 := congrArg (Option.map Prod.snd) (pre_get h h1)
    simpa [tags, UState.mgr?, List.getElem?_map, Option.map_map, Function.comp_def] using h2
  simp only [newMgrs]
  rw [List.filter_map, List.filter_map, List.filter_filter]
  by_cases hi : S.ie = true
  · rw [ite_eq_left hi]
    congr 1
    apply List.filter_congr
    intro i hm
    rw [List.mem_range] at hm
    have e := hd i _ (List.getElem?_eq_getElem hm)
    simp only [Function.comp_apply, List.getElem?_eq_getElem hm, schedulesIntro, hi, Bool.true_and, hasIn]
    cases hx : S''.mgr? (i + S.mgrs.length) with
    | none => rw [hx] at e; cases e
    | some x => rw [hx] at e; simp only [Option.map_some, Option.some.injEq] at e; simp only [e]
  · rw [ite_eq_right hi]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro i _
    have hi : S.ie = false := by simpa using hi
    cases dirs[i]? <;> simp [schedulesIntro, hi]

theorem ite_app {b : Bool} {A B : List Nat} : (if b then A else []) ++ (if b then B else []) = if b then A ++ B else [] := by
  cases b <;> rfl

mutual
/-- MaybeScheduleIntro, over the instantiation: the scheduled intros are those of TransitionsOf the content, if IntrosEnabled is true. -/
theorem inst_mine (hC : NoThrow C) : ∀ (t : List CNode) (S : UState F) (inn : Option Bool) (ps : List Nat) (S'' : UState F), S.failed = false →
    tags (instC S inn ps t).1 <+: tags S'' →
    (instC S inn ps t).2.2 = if S.ie then (tOfL S'' (inn.getD true) (instC S inn ps t).2.1).filter (hasIn S'') else []
  | [], S, inn, ps, S'', _, _ => by simp [instC, tOfL]
  | .node id dirs x args kT :: rT, S, inn, ps, S'', hf, h => by
    simp only [instC] at h ⊢
    have k0 := (Keeps.newEl S id [] (some (x.at ps))).trans (.newMgrs _ (newEl S id [] (some (x.at ps))).2 dirs inn)
    have m0 := mine_eq (newEl S id [] (some (x.at ps))).1 (newEl S id [] (some (x.at ps))).2 dirs inn S''
    generalize newMgrs (newEl S id [] (some (x.at ps))).1 (newEl S id [] (some (x.at ps))).2 dirs inn = N at h k0 m0 ⊢
    have v1 := Via.inst hC (T := fun _ => True) (k0.fl hf) inn (propsOf ps args) (idsIn_true kT)
    have v2 := Via.inst hC (T := fun _ => True) v1.f1 inn ps (idsIn_true rT)
    have p2 := v2.keeps.mgrs.trans h
    rw [m0 (v1.keeps.mgrs.trans p2), inst_mine hC kT N.1 inn _ S'' (k0.fl hf) p2, inst_mine hC rT _ inn ps S'' v1.f1 h,
      v1.keeps.ie, k0.ie, show (newEl S id [] (some (x.at ps))).1.ie = S.ie from rfl, ite_app, ite_app]
    simp only [tOfL, List.filter_append]
    rfl
  | .ifb c kT :: rT, S, inn, ps, S'', hf, h => by
    simp only [instC] at h ⊢
    by_cases ht : truthy (S.var (c.at ps)) = true
    · simp only [ht, ↓reduceIte] at h ⊢
      have v1 := Via.inst hC (T := fun _ => True) hf (some false) ps (idsIn_true kT)
      have v2 := Via.inst hC (T := fun _ => True) v1.f1 inn ps (idsIn_true rT)
      rw [inst_mine hC kT S (some false) ps S'' hf (v2.keeps.mgrs.trans h), inst_mine hC rT _ inn ps S'' v1.f1 h, v1.keeps.ie, ite_app]
      simp only [tOfL, tOfU, ↓reduceIte, List.append_nil, List.filter_append, Bool.not_true, Bool.and_false, Option.getD_some]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [inst_mine hC rT S inn ps S'' hf h]
      simp only [tOfL, tOfU, List.nil_append]
  | .dyn n v args cands :: rT, S, inn, ps, S'', hf, h => by
    simp only [instC] at h ⊢
    by_cases ht : truthy (S.var (v.at ps)) = true
    · simp only [ht, ↓reduceIte] at h ⊢
      have k0 := Keeps.newEl S (mark n) (S.var (v.at ps)) (some 0)
      have v1 := Via.instA hC (T := fun _ => True) (k0.fl hf) inn (argsAt ps args) ((S.var (v.at ps)).headD 0) (idsA_true cands)
      have v2 := Via.inst hC (T := fun _ => True) v1.f1 inn ps (idsIn_true rT)
      rw [instA_mine hC cands _ _ inn _ S'' (k0.fl hf) (v2.keeps.mgrs.trans h), inst_mine hC rT _ inn ps S'' v1.f1 h, v1.keeps.ie, k0.ie, ite_app]
      simp only [tOfL, tOfU, ↓reduceIte, List.append_nil, List.filter_append, Bool.not_false, Bool.and_true, List.filter_nil, List.nil_append]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [inst_mine hC rT S inn ps S'' hf h]
      simp only [tOfL, tOfU, List.nil_append]
theorem instA_mine (hC : NoThrow C) : ∀ (cs : List (List CNode)) (i : Nat) (S : UState F) (inn : Option Bool) (ps : List Nat) (S'' : UState F), S.failed = false →
    tags (instA S inn ps cs i).1 <+: tags S'' →
    (instA S inn ps cs i).2.2 = if S.ie then (tOfL S'' (inn.getD true) (instA S inn ps cs i).2.1).filter (hasIn S'') else []
  | [], _, S, inn, ps, S'', _, _ => by simp [instA, tOfL]
  | c :: _, 0, S, inn, ps, S'', hf, h => by simp only [instA] at h ⊢; exact inst_mine hC c S inn ps S'' hf h
  | _ :: cs, i + 1, S, inn, ps, S'', hf, h => by simp only [instA] at h ⊢; exact instA_mine hC cs i S inn ps S'' hf h
end

/-! ## The first flush -/

theorem fin_calm (S : UState F) (hf : S.failed = false) (h : remsL S.tree = []) : Calm S (finish C S) :=
  finish_ind (C := C) (P := fun S' => Calm S S') (fun _ _ c h => h.trans c)
    (fun S' c => by rw [sweep_id (by rw [c.tree]; exact h)]; exact c) S hf (.refl S)

/-- The runs that TransitionIn requests for the content `ns`: one intro for each manager of TransitionsOf the content whose directive has an
    intro, as element, manager, direction (`true`: intro) and removal (none). -/
def introsOf (S : UState F) (ns : List INode) : List Sig := (tOfL S true ns).flatMap (inSig (tags S))

/-- Which intros these are (see `mem_outrosOf`): those of the elements that are shown, with a directive that has an intro and is global
    or directly in the content. -/
theorem mem_introsOf (S : UState F) (ns : List INode) (x : Sig) : x ∈ introsOf S ns ↔
    ∃ m b y, Pkg13Transitions02.Holds ns b m ∧ S.mgr? m = some y ∧ (y.dir.global = true ∨ b = false) ∧ y.dir.isIn = true ∧
      x = (y.el, some m, true, none) := by
  unfold introsOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hx⟩
    obtain ⟨b, y, h, hy, hd⟩ := (Pkg13Transitions02.mem_tOfL S ns true m).mp hm
    unfold inSig at hx
    rw [tag_of hy] at hx
    simp only [Option.map_some] at hx
    split at hx
    · rename_i ho; exact ⟨m, b, y, h, hy, hd.imp (fun h => h) (fun h => h.2), ho, List.mem_singleton.mp hx⟩
    · cases hx
  · rintro ⟨m, b, y, h, hy, hd, ho, rfl⟩
    refine ⟨m, (Pkg13Transitions02.mem_tOfL S ns true m).mpr ⟨b, y, h, hy, hd.imp (fun h => h) (fun h => ⟨rfl, h⟩)⟩, ?_⟩
    unfold inSig
    rw [tag_of hy]
    simp [ho]

theorem flat_filter (S : UState F) : ∀ l : List Nat, (l.filter (hasIn S)).flatMap (inSig (tags S)) = l.flatMap (inSig (tags S))
  | [] => rfl
  | m :: l => by
    rw [List.filter_cons]
    split
    · rw [List.flatMap_cons, List.flatMap_cons, flat_filter S l]
    · rename_i h
      rw [List.flatMap_cons, flat_filter S l]
      have : inSig (tags S) m = [] := by
        unfold inSig
        cases hx : S.mgr? m with
        | none => rw [tag_of hx]; rfl
        | some x =>
          unfold hasIn at h; rw [hx] at h
          rw [tag_of hx]; simp only [Option.map_some]
          rw [ite_eq_right h]
      rw [this]; rfl

/-! ## The intros of `mount` play -/

/-- Every run is an intro that no other run replaces, and it is not aborted before it has finished. `ms` are the managers whose
    intros have not been requested yet. -/
structure Pl (S : UState F) (ms : List Nat) : Prop where
  run : ∀ (r : Nat) (x : URun F), S.runs[r]? = some x → x.intro = true ∧ x.cp = none ∧ x.active = true ∧ (x.aborted = true → x.phase.isFin = true) ∧
    ∃ m, x.mgr = some m ∧ m ∉ ms ∧ ∀ y, S.mgrs[m]? = some y → y.introRun = none ∨ y.introRun = some r
  mgr : ∀ (m : Nat) (y : UMgr), S.mgrs[m]? = some y → y.outroRun = none ∧ (m ∈ ms → y.introRun = none)

theorem Pl.of_eq {S S' : UState F} {ms : List Nat} (h : Pl S ms) (e1 : S'.runs = S.runs) (e2 : S'.mgrs = S.mgrs) : Pl S' ms :=
  ⟨by rw [e1, e2]; exact h.run, by rw [e2]; exact h.mgr⟩

theorem Pl.setRun {S : UState F} {ms : List Nat} (h : Pl S ms) (r : Nat) (f : URun F → URun F)
    (hf : ∀ x, S.runs[r]? = some x → (f x).intro = x.intro ∧ (f x).cp = x.cp ∧ (f x).active = x.active ∧ (f x).mgr = x.mgr ∧
      ((f x).aborted = true → (f x).phase.isFin = true)) : Pl (S.setRun r f) ms := by
  refine ⟨fun i x hx => ?_, h.mgr⟩
  simp only [UState.setRun, List.getElem?_modify] at hx
  cases hy : S.runs[i]? with
  | none => rw [hy] at hx; simp at hx
  | some y =>
    rw [hy] at hx
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hx
    by_cases e : r = i
    · subst e
      rw [ite_eq_left rfl] at hx
      subst hx
      obtain ⟨a, b, c, d, g⟩ := h.run r y hy
      obtain ⟨a', b', c', d', g'⟩ := hf y hy
      rw [a', b', c', d']
      exact ⟨a, b, c, g', g⟩
    · rw [ite_eq_right e] at hx
      subst hx; exact h.run i y hy

theorem Pl.setMgr {S : UState F} {ms : List Nat} (h : Pl S ms) (m : Nat) (f : UMgr → UMgr)
    (hf : ∀ y, S.mgrs[m]? = some y → (f y).outroRun = none ∧ ((f y).introRun = none ∨ (f y).introRun = y.introRun)) : Pl (S.setMgr m f) ms := by
  have key : ∀ (i : Nat) (z : UMgr), (S.setMgr m f).mgrs[i]? = some z → ∃ y, S.mgrs[i]? = some y ∧ z.outroRun = none ∧
      (z.introRun = none ∨ z.introRun = y.introRun) := by
    intro i z hz
    simp only [UState.setMgr, List.getElem?_modify] at hz
    cases hy : S.mgrs[i]? with
    | none => rw [hy] at hz; simp at hz
    | some y =>
      rw [hy] at hz
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hz
      by_cases e : m = i
      · subst e; rw [ite_eq_left rfl] at hz; subst hz; exact ⟨y, rfl, hf y hy⟩
      · rw [ite_eq_right e] at hz; subst hz; exact ⟨y, rfl, (h.mgr i y hy).1, Or.inr rfl⟩
  refine ⟨fun r x hx => ?_, fun i z hz => ?_⟩
  · obtain ⟨a, b, c, d, i, e, g, k⟩ := h.run r x hx
    refine ⟨a, b, c, d, i, e, g, fun z hz => ?_⟩
    obtain ⟨y, hy, -, hi⟩ := key i z hz
    rcases hi with hi | hi
    · exact Or.inl hi
    · rw [hi]; exact k y hy
  · obtain ⟨y, hy, ho, hi⟩ := key i z hz
    refine ⟨ho, fun hm => ?_⟩
    rcases hi with hi | hi
    · exact hi
    · rw [hi]; exact (h.mgr i y hy).2 hm

theorem Pl.setRunOf {S S1 : UState F} {ms : List Nat} (h : Pl S ms) (r : Nat) (f : URun F → URun F) (e1 : S1.runs = S.runs) (e2 : S1.mgrs = S.mgrs)
    (hf : ∀ x, S.runs[r]? = some x → (f x).intro = x.intro ∧ (f x).cp = x.cp ∧ (f x).active = x.active ∧ (f x).mgr = x.mgr ∧
      ((f x).aborted = true → (f x).phase.isFin = true)) : Pl (S1.setRun r f) ms :=
  (h.of_eq e1 e2).setRun r f (by rw [e1]; exact hf)

theorem Pl.setMgrOf {S S1 : UState F} {ms : List Nat} (h : Pl S ms) (m : Nat) (f : UMgr → UMgr) (e1 : S1.runs = S.runs) (e2 : S1.mgrs = S.mgrs)
    (hf : ∀ y, S.mgrs[m]? = some y → (f y).outroRun = none ∧ ((f y).introRun = none ∨ (f y).introRun = y.introRun)) : Pl (S1.setMgr m f) ms :=
  (h.of_eq e1 e2).setMgr m f (by rw [e2]; exact hf)

theorem Pl.finishRun {S : UState F} {ms : List Nat} (h : Pl S ms) (r : Nat) : Pl (finishRun C S r) ms := by
  unfold MotionU.finishRun
  cases hx : S.run? r with
  | none => exact h
  | some x =>
    have hx : S.runs[r]? = some x := hx
    obtain ⟨a, b, c, d, m, e, g, k⟩ := h.run r x hx
    have h1 : Pl (S.setRun r (fun x => { x with phase := .fin })) ms :=
      h.setRun r _ (fun y hy => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩)
    have h2 : Pl (if (C.cfg x.cfg).tick then (S.setRun r (fun x => { x with phase := .fin })).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r (fun x => { x with phase := .fin })) ms := by split <;> exact h1.of_eq rfl rfl
    have em : (if (C.cfg x.cfg).tick then (S.setRun r (fun x => { x with phase := .fin })).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r (fun x => { x with phase := .fin })).mgrs = S.mgrs := by split <;> rfl
    have er : (if (C.cfg x.cfg).tick then (S.setRun r (fun x => { x with phase := .fin })).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r (fun x => { x with phase := .fin })).runs = S.runs.modify r (fun x => { x with phase := .fin }) := by split <;> rfl
    simp only [c, e, a, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2 em er ⊢
    generalize (if (C.cfg x.cfg).tick then (S.setRun r (fun x => { x with phase := .fin })).addLog x.el (.tick 1)
        else S.setRun r (fun x => { x with phase := .fin })) = S2 at h2 em er ⊢
    refine Pl.setMgr ?_ m _ (fun y hy => ⟨?_, Or.inl rfl⟩)
    · cases hm : (S2.addLog x.el (.event "introend")).mgr? m with
      | none => exact h2.of_eq rfl rfl
      | some y =>
        have hy : S.mgrs[m]? = some y := by rw [← em]; exact hm
        simp only
        rcases k y hy with hi | hi <;> rw [hi]
        · exact h2.of_eq rfl rfl
        · simp only [MotionU.abortOpt, MotionU.abortRun]
          refine Pl.setRunOf h2 r _ rfl rfl ?_
          refine fun z hz => ⟨rfl, rfl, rfl, rfl, fun _ => ?_⟩
          have hz : S2.runs[r]? = some z := hz
          rw [er, List.getElem?_modify, hx] at hz
          simp at hz; subst hz; rfl
    · have hy' : S2.mgrs[m]? = some y := by
        revert hy
        cases hm : (S2.addLog x.el (.event "introend")).mgr? m with
        | none => intro hy; exact hy
        | some z => cases hz : z.introRun <;> (simp only [hz, MotionU.abortOpt]; intro hy; exact hy)
      rw [em] at hy'
      exact (h.mgr m y hy').1

theorem Pl.startRun {S : UState F} {ms : List Nat} (h : Pl S ms) (r : Nat) (ha : ∀ x, S.runs[r]? = some x → x.aborted = false) :
    Pl (startRun C S r) ms := by
  unfold MotionU.startRun
  cases hx : S.run? r with
  | none => exact h
  | some x =>
    have hx : S.runs[r]? = some x := hx
    obtain ⟨a, b, c, d, m, e, g, k⟩ := h.run r x hx
    simp only [a, b, e, MotionU.abortOpt, Option.isSome_some, ↓reduceIte]
    split
    · refine Pl.finishRun ?_ r
      refine Pl.setRunOf h r _ rfl rfl ?_
      refine fun y hy => ⟨rfl, rfl, rfl, rfl, fun he => ?_⟩
      have := ha y hy; rw [this] at he; cases he
    · refine Pl.setRunOf h r _ rfl rfl ?_
      refine fun y hy => ⟨rfl, rfl, rfl, rfl, fun he => ?_⟩
      have := ha y hy; rw [this] at he; cases he

theorem Pl.transitionIn (hC : NoThrow C) {S : UState F} {m : Nat} {ms : List Nat} (h : Pl S (m :: ms)) (hm : m ∉ ms)
    (hi : ∀ y, S.mgrs[m]? = some y → y.dir.isIn = true) : Pl (transitionIn C S m) ms := by
  have weak : ∀ {S : UState F}, Pl S (m :: ms) → Pl S ms := fun h =>
    ⟨fun r x hx => by
      obtain ⟨a, b, c, d, i, e, g, k⟩ := h.run r x hx
      exact ⟨a, b, c, d, i, e, fun hh => g (List.mem_cons_of_mem _ hh), k⟩,
     fun i y hy => ⟨(h.mgr i y hy).1, fun hh => (h.mgr i y hy).2 (List.mem_cons_of_mem _ hh)⟩⟩
  unfold MotionU.transitionIn
  split
  · exact weak h
  · cases hy : S.mgr? m with
    | none => exact weak h
    | some y =>
      have hy : S.mgrs[m]? = some y := hy
      have h0 := (h.mgr m y hy).2 (List.mem_cons_self ..)
      simp only [hi y hy, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MotionU.abortOpt, ite_self]
      -- the configuration
      have cf : ∀ S1 : UState F, Pl S1 (m :: ms) → ∃ S2 cd, getConfig C S1 m = (S2, some cd) ∧ Pl S2 (m :: ms) := by
        intro S1 h1
        obtain ⟨cd, hcd⟩ := getConfig_some hC S1 m
        refine ⟨(getConfig C S1 m).1, cd, by rw [← hcd], ?_⟩
        unfold MotionU.getConfig
        split
        · exact h1
        · rename_i z hz
          split
          · exact h1
          · simp only
            split
            · exact h1.of_eq rfl rfl
            · exact Pl.setMgrOf h1 m _ rfl rfl (fun w hw => ⟨(h1.mgr m w hw).1, Or.inr rfl⟩)
      obtain ⟨S2, cd, e2, h2⟩ := cf { S with inert := S.inert.filter (· != y.el) } (h.of_eq rfl rfl)
      rw [e2]
      obtain ⟨c, dd⟩ := cd
      simp only
      -- the run
      have run : ∀ (S3 : UState F), Pl S3 (m :: ms) → ∀ (nr : URun F), nr.intro = true → nr.cp = none → nr.active = true → nr.aborted = false → nr.mgr = some m →
          Pl { S3 with runs := S3.runs ++ [nr] } ms := by
        intro S3 h3 nr n1 n2 n3 n4 n5
        have h3' := weak h3
        refine ⟨fun r x hx => ?_, h3'.mgr⟩
        simp only at hx
        rcases Nat.lt_or_ge r S3.runs.length with hr | hr
        · rw [List.getElem?_append_left hr] at hx; exact h3'.run r x hx
        · rw [List.getElem?_append_right hr] at hx
          have : x = nr := by
            cases hj : r - S3.runs.length with
            | zero => rw [hj] at hx; simpa using hx.symm
            | succ j => rw [hj] at hx; simp at hx
          subst this
          exact ⟨n1, n2, n3, fun e => (by rw [n4] at e; cases e), m, n5, hm, fun y hy => Or.inl ((h3.mgr m y hy).2 (List.mem_cons_self ..))⟩
      -- the manager then holds the run, which is the only one of the manager
      have last : ∀ (S3 S4 : UState F) (el : Nat), Pl S3 (m :: ms) → Pl S4 ms → Adds S3 S4 [(el, some m, true, none)] →
          Pl (S4.setMgr m (fun y => { y with introRun := some S3.runs.length })) ms := by
        intro S3 S4 el h3 h4 ad
        have key : ∀ (i : Nat) (z : UMgr), (S4.setMgr m (fun y => { y with introRun := some S3.runs.length })).mgrs[i]? = some z →
            ∃ y, S4.mgrs[i]? = some y ∧ z.outroRun = none ∧ (i = m → z.introRun = some S3.runs.length) ∧ (i ≠ m → z.introRun = y.introRun) := by
          intro i z hz
          simp only [UState.setMgr, List.getElem?_modify] at hz
          cases hy : S4.mgrs[i]? with
          | none => rw [hy] at hz; simp at hz
          | some y =>
            rw [hy] at hz
            simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hz
            by_cases e : m = i
            · subst e; rw [ite_eq_left rfl] at hz; subst hz
              exact ⟨y, rfl, (h4.mgr m y hy).1, fun _ => rfl, fun h => absurd rfl h⟩
            · rw [ite_eq_right e] at hz; subst hz
              exact ⟨y, rfl, (h4.mgr i y hy).1, fun h => absurd h.symm e, fun _ => rfl⟩
        refine ⟨fun r x hx => ?_, fun i z hz => ?_⟩
        · obtain ⟨a, b, c, d, i, e, g, k⟩ := h4.run r x hx
          refine ⟨a, b, c, d, i, e, g, fun z hz => ?_⟩
          obtain ⟨y, hy, -, k1, k2⟩ := key i z hz
          by_cases ei : i = m
          · right
            rw [k1 ei]
            subst ei
            have hs : (sigs S4)[r]? = some (sig x) := by
              have hx : S4.runs[r]? = some x := hx
              simp [sigs, hx]
            rw [ad.runs] at hs
            rcases Nat.lt_trichotomy r S3.runs.length with hr | hr | hr
            · exfalso
              rw [List.getElem?_append_left (by simpa [sigs] using hr)] at hs
              simp only [sigs, List.getElem?_map, Option.map_eq_some_iff] at hs
              obtain ⟨w, hw, ew⟩ := hs
              obtain ⟨-, -, -, -, j, ej, gj, -⟩ := h3.run r w hw
              have : w.mgr = x.mgr := congrArg (fun s => s.2.1) ew
              rw [ej, e] at this; cases this
              exact gj (List.mem_cons_self ..)
            · rw [hr]
            · rw [List.getElem?_eq_none (by simp [sigs]; omega)] at hs; cases hs
          · rw [k2 ei]; exact k y hy
        · obtain ⟨y, hy, ho, -, k2⟩ := key i z hz
          refine ⟨ho, fun hi => ?_⟩
          rw [k2 (fun e => hm (e ▸ hi))]; exact (h4.mgr i y hy).2 hi
      have fin : Pl ((runTransition C S2 y.el (some m) c dd true none none).1.setMgr m
          (fun y' => { y' with introRun := some (runTransition C S2 y.el (some m) c dd true none none).2 })) ms := by
        have er : (runTransition C S2 y.el (some m) c dd true none none).2 = S2.runs.length := by
          unfold MotionU.runTransition; simp only; split <;> (try split) <;> (try split) <;> (try split) <;> first | rfl | (simp only [UState.addLog]; done)
        rw [er]
        refine last S2 _ y.el h2 ?_ (Adds.runTransition C S2 y.el (some m) c dd true none none)
        unfold MotionU.runTransition
        simp only
        generalize hS3 : (if dd = true then S2.addLog y.el (.deferred true) else S2) = S3
        have h3 : Pl S3 (m :: ms) := by rw [← hS3]; split <;> exact h2.of_eq rfl rfl
        have h4 := run S3 h3 ⟨y.el, some m, true, c, none, .wait (S3.now + (C.cfg c).delay), true, false, false, none⟩ rfl rfl rfl rfl rfl
        have hg : ∀ x, (S3.runs ++ [(⟨y.el, some m, true, c, none, .wait (S3.now + (C.cfg c).delay), true, false, false, none⟩ : URun F)])[S3.runs.length]? = some x →
            x.aborted = false := by
          intro x hx; rw [List.getElem?_append_right (Nat.le_refl _)] at hx; simp at hx; subst hx; rfl
        split
        · exact h4.startRun _ hg
        · simp only [Option.isNone_none, Bool.and_self, ↓reduceIte]
          refine Pl.setRunOf h4 _ _ (by split <;> rfl) (by split <;> rfl) ?_
          refine fun z hz => ⟨rfl, rfl, rfl, rfl, fun he => ?_⟩
          have := hg z hz; rw [this] at he; cases he
      cases hz : S2.mgr? m with
      | none => exact fin
      | some z =>
        have := (h2.mgr m z hz).1
        simp only [this]; exact fin

theorem Pl.intros (hC : NoThrow C) : ∀ (ms : List Nat) (S : UState F), Pl S ms → ms.Nodup →
    (∀ m ∈ ms, ∀ y, S.mgrs[m]? = some y → y.dir.isIn = true) → S.failed = false → Pl (intros C S ms) []
  | [], S, h, _, _, _ => h
  | m :: ms, S, h, nd, hi, hf => by
    rw [List.nodup_cons] at nd
    have a := Adds.transitionIn hC S hf m
    refine Pl.intros hC ms _ (h.transitionIn hC nd.1 (hi m (List.mem_cons_self ..))) nd.2 (fun i hm y hy => ?_) (a.fl.trans hf)
    have h1 : (tags S)[i]? = some (y.el, y.dir) := by rw [← a.mgrs]; exact tag_of hy
    unfold tags at h1
    rw [List.getElem?_map] at h1
    cases hz : S.mgrs[i]? with
    | none => rw [hz] at h1; cases h1
    | some z =>
      rw [hz] at h1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rw [← h1.2]; exact hi i (List.mem_cons_of_mem _ hm) z hz

theorem Pl.settle (T : F) : ∀ (fuel : Nat) (S : UState F), Pl S [] → remsL S.tree = [] → Pl (settle C S T fuel) []
  | 0, S, h, _ => by simp only [MotionU.settle]; exact h
  | fuel + 1, S, h, ht => by
    simp only [MotionU.settle]
    split
    · exact h
    · rename_i r d hn
      obtain ⟨x, hx, ha, -⟩ := nextDue_spec S T hn
      generalize hS1 : ({ S with now := d, dues := S.dues ++ [(r, d, _)] } : UState F) = S1
      have h1 : Pl S1 [] := by rw [← hS1]; exact h.of_eq rfl rfl
      have t1 : S1.tree = S.tree := by rw [← hS1]
      have hx1 : S1.runs[r]? = some x := by rw [← hS1]; exact hx
      have key : ∀ X : UState F, Pl X [] → X.tree = S1.tree → Pl (MotionU.settle C (sweep X) T fuel) [] := by
        intro X hX tX
        have : remsL X.tree = [] := by rw [tX, t1]; exact ht
        rw [sweep_id this]; exact Pl.settle T fuel X hX this
      refine key _ ?_ ?_
      · simp only [UState.run?, hx1]
        split
        · exact h1.startRun r (fun y hy => by rw [hx1] at hy; cases hy; exact ha)
        · exact h1.finishRun r
      · simp only [UState.run?, hx1]
        split
        · exact startRun_tree _ _
        · exact finishRun_tree _ _

/-! ## The requirement -/

/-- Nothing has run yet. -/
def Still (S : UState F) : Prop := S.runs = [] ∧ S.log = [] ∧ ∀ (m : Nat) (y : UMgr), S.mgrs[m]? = some y → y.introRun = none ∧ y.outroRun = none

theorem still_newMgrs {S : UState F} (h : Still S) (iid : Nat) (dirs : List UDir) (inn : Option Bool) : Still (newMgrs S iid dirs inn).1 := by
  refine ⟨h.1, h.2.1, fun m y hy => ?_⟩
  have hy := List.mem_of_getElem? hy
  simp only [newMgrs, List.mem_append, List.mem_map] at hy
  rcases hy with hy | ⟨d, _, rfl⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
    exact h.2.2 i y hi
  · exact ⟨rfl, rfl⟩

mutual
theorem still_inst : ∀ (t : List CNode) (S : UState F) (inn : Option Bool) (ps : List Nat), Still S → Still (instC S inn ps t).1
  | [], S, inn, ps, h => by simp only [instC]; exact h
  | .node id dirs x args kT :: rT, S, inn, ps, h => by
    simp only [instC]
    exact still_inst rT _ _ _ (still_inst kT _ _ _ (still_newMgrs (S := (newEl S id [] (some (x.at ps))).1) h _ _ _))
  | .ifb c kT :: rT, S, inn, ps, h => by
    simp only [instC]
    refine still_inst rT _ _ _ ?_
    split
    · exact still_inst kT _ _ _ h
    · exact h
  | .dyn n v args cands :: rT, S, inn, ps, h => by
    simp only [instC]
    refine still_inst rT _ _ _ ?_
    split
    · exact still_instA cands _ (newEl S (mark n) (S.var (v.at ps)) (some 0)).1 _ _ h
    · exact h
theorem still_instA : ∀ (cs : List (List CNode)) (i : Nat) (S : UState F) (inn : Option Bool) (ps : List Nat), Still S → Still (instA S inn ps cs i).1
  | [], _, S, inn, ps, h => by simp only [instA]; exact h
  | c :: _, 0, S, inn, ps, h => by simp only [instA]; exact still_inst c S inn ps h
  | _ :: cs, i + 1, S, inn, ps, h => by simp only [instA]; exact still_instA cs i S inn ps h
end

mutual
theorem tOfL_sub (S : UState F) : ∀ (ns : List INode) (b : Bool), (tOfL S b ns).Sublist ((ownL ns).map (·.1))
  | [], b => by simp [tOfL]
  | .el iid ms kids :: rest, b => by
    simp only [tOfL, ownL, List.map_append, List.map_map, Function.comp_def, List.map_id']
    exact (List.filter_sublist.append (tOfL_sub S kids b)).append (tOfL_sub S rest b)
  | .slot sc us :: rest, b => by
    simp only [tOfL, ownL, List.map_append]
    exact (tOfU_sub S us _).append (tOfL_sub S rest b)
theorem tOfU_sub (S : UState F) : ∀ (us : List IUnit) (b : Bool), (tOfU S b us).Sublist ((ownU us).map (·.1))
  | [], b => by simp [tOfU]
  | .mk k st g kids :: rest, b => by
    simp only [tOfU, ownU, List.map_append]
    refine List.Sublist.append ?_ (tOfU_sub S rest b)
    simp only [liftC, List.map_map, Function.comp_def]
    split
    · exact tOfL_sub S kids b
    · exact List.nil_sublist _
end


/-- The first flush of a page, from the state after the instantiation. -/
theorem mount_first (P : Prog F) (init : List (Nat × Val)) (intro : Bool) : ∃ (S1 : UState F) (ms : List Nat),
    (mounted P init intro).S = finish P.ctx (intros P.ctx S1 ms) ∧ S1.runs = [] ∧ S1.log = [] ∧ S1.failed = false ∧ remsL S1.tree = [] ∧
      (∀ (m : Nat) (y : UMgr), S1.mgrs[m]? = some y → y.introRun = none ∧ y.outroRun = none) ∧ ms.Nodup ∧ (∀ m ∈ ms, hasIn S1 m = true) ∧
      ms = if intro then (tOfL S1 true S1.tree).filter (hasIn S1) else [] := by
  have hC := ctx_noThrow P
  let S0 : UState F := start0 ((0, [0]) :: shift init) intro
  have hf : S0.failed = false := rfl
  let r := instC S0 none [] P.tmpl
  let S1 : UState F := { r.1 with tree := r.2.1, ie := true }
  have hv := Via.inst hC (T := fun _ => True) hf none [] (idsIn_true P.tmpl)
  have e := inst_mine hC P.tmpl S0 none [] S1 hf (List.prefix_refl _)
  have new : Still S1 := still_inst P.tmpl S0 none [] ⟨rfl, rfl, fun m y hy => by simp [S0, start0] at hy⟩
  have I : Inv r.1 (ownL r.2.1) := by
    have := ((threadInv (C := P.ctx)).inst P.tmpl S0 none [] [] (idsIn_true _) (Inv.empty rfl rfl rfl rfl)).1
    simpa using this
  have hm : r.2.2 = if intro then (tOfL S1 true S1.tree).filter (hasIn S1) else [] := e
  refine ⟨S1, r.2.2, rfl, new.1, new.2.1, hv.f1, inst_rems _ _ _ _, new.2.2, ?_, ?_, hm⟩
  · rw [hm]
    cases intro with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      exact ((I.acc hv.f1).nd.sublist (tOfL_sub S1 r.2.1 true)).filter _
  · intro m h
    rw [hm] at h
    cases intro with
    | false => simp at h
    | true => simp only [↓reduceIte] at h; exact (List.mem_filter.mp h).2

/-- **component.mount.intro**, with the intro option true, the default. When `mount` returns, the transition runs of the page are exactly
    the intros of TransitionsOf the content (`introsOf`, `mem_introsOf`): one for each `transition:` and `in:` directive that is global, or whose element no
    block encloses, in document order. Each of them has finished, or it still plays: nothing has aborted or replaced it. -/
theorem mount_intro (P : Prog F) (init : List (Nat × Val)) :
    let p := mounted P init true
    sigs p.S = introsOf p.S p.S.tree ∧ ∀ x ∈ p.S.runs, x.phase.isFin = true ∨ (x.active = true ∧ x.aborted = false) := by
  obtain ⟨S1, ms, e, hr, -, hf, ht, hm, nd, hi, em⟩ := mount_first P init true
  have hC := ctx_noThrow P
  have a := Adds.intros hC ms S1 hf
  have t1 := intros_tree P.ctx ms S1
  have c := fin_calm (C := P.ctx) (intros P.ctx S1 ms) (a.fl.trans hf) (by rw [t1]; exact ht)
  dsimp only
  rw [e]
  have eg : tags (finish P.ctx (intros P.ctx S1 ms)) = tags S1 := c.adds.mgrs.trans a.mgrs
  constructor
  · rw [c.adds.runs, a.runs, List.append_nil, show sigs S1 = [] by simp [sigs, hr], List.nil_append]
    unfold introsOf
    rw [eg, c.tree, t1]
    rw [tOfL_congr (S := S1) S1.tree true (fun m _ => by
      have := congrArg (fun l => (l[m]?).map Prod.snd) eg
      simpa [tags, UState.mgr?, List.getElem?_map, Option.map_map, Function.comp_def] using this)]
    rw [em]; exact flat_filter S1 _
  · have p0 : Pl S1 ms := ⟨fun r x hx => by rw [hr] at hx; simp at hx, fun m y hy => ⟨(hm m y hy).2, fun _ => (hm m y hy).1⟩⟩
    have p1 := p0.intros hC ms S1 nd (fun m h y hy => by
      have := hi m h
      unfold hasIn at this
      rw [show S1.mgr? m = some y from hy] at this; exact this) hf
    have p2 : Pl (finish P.ctx (intros P.ctx S1 ms)) [] := by
      unfold MotionU.finish MotionU.failCheck
      rw [a.fl.trans hf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : remsL (intros P.ctx S1 ms).tree = [] := by rw [t1]; exact ht
      rw [sweep_id h0]
      exact p1.settle _ _ _ h0
    intro x hx
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨-, -, c, d, -⟩ := p2.run r x hr
    cases ha : x.aborted with
    | true => exact Or.inl (d ha)
    | false => exact Or.inr ⟨c, rfl⟩

/-- **component.mount.intro**, with `intro: false`: when `mount` returns there is no transition run, and the log is empty, so no transition function
    was called and no transition event was dispatched. -/
theorem mount_no_intro (P : Prog F) (init : List (Nat × Val)) :
    (mounted P init false).S.runs = [] ∧ (mounted P init false).S.log = [] := by
  obtain ⟨S1, ms, e, hr, hl, hf, ht, -, -, -, em⟩ := mount_first P init false
  simp only [Bool.false_eq_true, ↓reduceIte] at em
  subst em
  rw [e]
  have e1 : finish P.ctx (intros P.ctx S1 []) = S1 := by
    show finish P.ctx S1 = S1
    unfold MotionU.finish MotionU.failCheck
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sweep_id ht]
    unfold MotionU.fuelOf
    simp only [hr, List.length_nil, Nat.mul_zero, MotionU.settle]
    have : nextDue S1 S1.now = none := by unfold MotionU.nextDue; rw [hr]; rfl
    rw [this]
  rw [e1]; exact ⟨hr, hl⟩

end SvelteRender.Pkg15Components10
