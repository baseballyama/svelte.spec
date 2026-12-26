/-
  Annex D.6 (SvelteRender), work package 15-components-10: content conforms to its template.

  `Cf R e ps t ns` says that the content `ns` is an instance of the template `t` with the props `ps`: each element of the template
  has its element instance, in order, and each block has units whose content conforms to the template of the branch. For the
  content that is shown, `e` holds the values of the variables, and exactly the branch that the value selects is shown.
  `R` relates an element instance to the element of the template; with `Rec` it has the template id, the variable of its text and
  the transition directives of that element. An update brings the shown content to the new values (`updC_cf`), whatever was
  shown before.
-/
import SvelteRender.Pkg15Components10Steps

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

/-- The record of an element instance: template id, label and the variable of its text. -/
abbrev InfoRec := Nat × List Nat × Option Nat

/-- The values of the variables for the content of a unit: only shown content follows them. -/
def inner (e : Option (Nat → Val)) (st : USt) : Option (Nat → Val) := if st = .on then e else none

/-- The units of a slot: they have different keys, and in shown content the unit with the selected key, and no other, is
    shown. -/
structure Units (e : Option (Nat → Val)) (want : (Nat → Val) → Option Val) (us : List IUnit) : Prop where
  nd : (us.map IUnit.key).Nodup
  grp : ∀ u ∈ us, u.grp = none
  only : ∀ E, e = some E → ∀ u ∈ us, u.st = .on → some u.key = want E
  sel : ∀ E, e = some E → ∀ k, want E = some k → ∃ u ∈ us, u.key = k ∧ u.st = .on

mutual
def Cf (R : Bool → Nat → List Nat → InfoRec → List UDir → Prop) (e : Option (Nat → Val)) (ps : List Nat) :
    List CNode → List INode → Prop
  | [], [] => True
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest =>
    R e.isSome iid ms (id, [], some (x.at ps)) dirs ∧ Cf R e (propsOf ps args) kT kids ∧ Cf R e ps rT rest
  | .ifb c kT :: rT, .slot sc us :: rest =>
    sc = true ∧ Units e (fun E => if truthy (E (c.at ps)) then some [1] else none) us ∧
      (∀ u ∈ us, u.key = [1] ∧ Cf R (inner e u.st) ps kT u.kids) ∧ Cf R e ps rT rest
  | .dyn n v args cands :: rT, .slot sc us :: rest =>
    sc = false ∧ Units e (fun E => keyOf (E (v.at ps))) us ∧
      (∀ u ∈ us, truthy u.key = true ∧ ∃ iid kids, u.kids = [.el iid [] kids] ∧
        R (inner e u.st).isSome iid [] (mark n, u.key, some 0) [] ∧
        CfA R (inner e u.st) (argsAt ps args) cands (u.key.headD 0) kids) ∧ Cf R e ps rT rest
  | _, _ => False
/-- The content of an instance of the component with the given index. -/
def CfA (R : Bool → Nat → List Nat → InfoRec → List UDir → Prop) (e : Option (Nat → Val)) (ps : List Nat) :
    List (List CNode) → Nat → List INode → Prop
  | [], _, ns => ns = []
  | c :: _, 0, ns => Cf R e ps c ns
  | _ :: cs, i + 1, ns => CfA R e ps cs i ns
end

variable {R R' : Bool → Nat → List Nat → InfoRec → List UDir → Prop}

theorem Units.none {e : Option (Nat → Val)} {want : (Nat → Val) → Option Val} {us : List IUnit} (h : Units e want us) :
    Units none want us := ⟨h.nd, h.grp, (fun _ e => by cases e), (fun _ e => by cases e)⟩

theorem inner_none (st : USt) : inner none st = none := by unfold inner; split <;> rfl

mutual
theorem cf_none (hR : ∀ b i ms r d, R b i ms r d → R false i ms r d) : ∀ (t : List CNode) (ns : List INode) (e : Option (Nat → Val))
    (ps : List Nat), Cf R e ps t ns → Cf R none ps t ns
  | [], [], _, _, _ => by simp only [Cf]
  | [], _ :: _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, .slot _ _ :: _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, .el _ _ _ :: _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, .el _ _ _ :: _, _, _, h => by simp only [Cf] at h
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, e, ps, h => by
    simp only [Cf] at h ⊢
    exact ⟨hR _ _ _ _ _ h.1, cf_none hR kT kids e _ h.2.1, cf_none hR rT rest e ps h.2.2⟩
  | .ifb c kT :: rT, .slot sc us :: rest, e, ps, h => by
    simp only [Cf] at h ⊢
    refine ⟨h.1, h.2.1.none, fun u hu => ⟨(h.2.2.1 u hu).1, ?_⟩, cf_none hR rT rest e ps h.2.2.2⟩
    rw [inner_none]; exact cf_none hR kT u.kids _ ps (h.2.2.1 u hu).2
  | .dyn n v args cands :: rT, .slot sc us :: rest, e, ps, h => by
    simp only [Cf] at h ⊢
    refine ⟨h.1, h.2.1.none, fun u hu => ?_, cf_none hR rT rest e ps h.2.2.2⟩
    obtain ⟨a, iid, kids, b, c, d⟩ := h.2.2.1 u hu
    rw [inner_none]
    exact ⟨a, iid, kids, b, hR _ _ _ _ _ c, cfA_none hR cands _ kids _ _ d⟩
theorem cfA_none (hR : ∀ b i ms r d, R b i ms r d → R false i ms r d) : ∀ (cs : List (List CNode)) (i : Nat) (ns : List INode)
    (e : Option (Nat → Val)) (ps : List Nat), CfA R e ps cs i ns → CfA R none ps cs i ns
  | [], _, _, _, _, h => by simp only [CfA] at h ⊢; exact h
  | c :: _, 0, ns, e, ps, h => by simp only [CfA] at h ⊢; exact cf_none hR c ns e ps h
  | _ :: cs, i + 1, ns, e, ps, h => by simp only [CfA] at h ⊢; exact cfA_none hR cs i ns e ps h
end

theorem liveU_mem {i : Nat} {u : IUnit} : ∀ {us : List IUnit}, u ∈ us → u.st = .on → i ∈ liveL u.kids → i ∈ liveU us
  | .mk k st g kids :: us, h, hs, hi => by
    simp only [liveU, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · have hs : st = .on := hs
      left; rw [ite_eq_left hs]; exact hi
    · exact Or.inr (liveU_mem h hs hi)

mutual
/-- The relation of the elements can change to one that holds for the elements of the content; those of shown content are in `liveL`. -/
theorem cf_map : ∀ (t : List CNode) (ns : List INode) (e : Option (Nat → Val)) (ps : List Nat),
    (∀ b i ms r d, (b = true → i ∈ liveL ns) → R b i ms r d → R' b i ms r d) → Cf R e ps t ns → Cf R' e ps t ns
  | [], [], _, _, _, _ => by simp only [Cf]
  | [], _ :: _, _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, .slot _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, .el _ _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, .el _ _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, e, ps, hR, h => by
    simp only [Cf] at h ⊢
    simp only [liveL, List.mem_cons, List.mem_append] at hR
    exact ⟨hR _ _ _ _ _ (fun _ => Or.inl (Or.inl rfl)) h.1,
      cf_map kT kids e _ (fun b i ms r d hb => hR b i ms r d (fun e => Or.inl (Or.inr (hb e)))) h.2.1,
      cf_map rT rest e ps (fun b i ms r d hb => hR b i ms r d (fun e => Or.inr (hb e))) h.2.2⟩
  | .ifb c kT :: rT, .slot sc us :: rest, e, ps, hR, h => by
    simp only [Cf] at h ⊢
    simp only [liveL, List.mem_append] at hR
    refine ⟨h.1, h.2.1, fun u hu => ⟨(h.2.2.1 u hu).1, ?_⟩,
      cf_map rT rest e ps (fun b i ms r d hb => hR b i ms r d (fun e => Or.inr (hb e))) h.2.2.2⟩
    have h1 := (h.2.2.1 u hu).2
    by_cases hs : u.st = .on
    · exact cf_map kT u.kids _ ps (fun b i ms r d hb => hR b i ms r d (fun e => Or.inl (liveU_mem hu hs (hb e)))) h1
    · unfold inner at h1 ⊢
      rw [ite_eq_right hs] at h1 ⊢
      exact cf_mapN kT u.kids ps (fun i ms r d => hR false i ms r d (fun e => by cases e)) h1
  | .dyn n v args cands :: rT, .slot sc us :: rest, e, ps, hR, h => by
    simp only [Cf] at h ⊢
    simp only [liveL, List.mem_append] at hR
    refine ⟨h.1, h.2.1, fun u hu => ?_,
      cf_map rT rest e ps (fun b i ms r d hb => hR b i ms r d (fun e => Or.inr (hb e))) h.2.2.2⟩
    obtain ⟨a, iid, kids, ek, c, d⟩ := h.2.2.1 u hu
    refine ⟨a, iid, kids, ek, ?_⟩
    by_cases hs : u.st = .on
    · have key : ∀ i, i = iid ∨ i ∈ liveL kids → i ∈ liveU us := fun i hi => liveU_mem hu hs (by
        rw [ek]; simp only [liveL, List.append_nil, List.mem_cons]; exact hi)
      exact ⟨hR _ _ _ _ _ (fun _ => Or.inl (key _ (Or.inl rfl))) c,
        cfA_map cands _ kids _ _ (fun b i ms r d hb => hR b i ms r d (fun e => Or.inl (key _ (Or.inr (hb e))))) d⟩
    · unfold inner at c d ⊢
      rw [ite_eq_right hs] at c d ⊢
      exact ⟨hR _ _ _ _ _ (fun e => by cases e) c, cfA_mapN cands _ kids _ (fun i ms r d => hR false i ms r d (fun e => by cases e)) d⟩
theorem cfA_map : ∀ (cs : List (List CNode)) (i : Nat) (ns : List INode) (e : Option (Nat → Val)) (ps : List Nat),
    (∀ b i ms r d, (b = true → i ∈ liveL ns) → R b i ms r d → R' b i ms r d) → CfA R e ps cs i ns → CfA R' e ps cs i ns
  | [], _, _, _, _, _, h => by simp only [CfA] at h ⊢; exact h
  | c :: _, 0, ns, e, ps, hR, h => by simp only [CfA] at h ⊢; exact cf_map c ns e ps hR h
  | _ :: cs, i + 1, ns, e, ps, hR, h => by simp only [CfA] at h ⊢; exact cfA_map cs i ns e ps hR h
/-- The same for content that is not shown. -/
theorem cf_mapN : ∀ (t : List CNode) (ns : List INode) (ps : List Nat),
    (∀ i ms r d, R false i ms r d → R' false i ms r d) → Cf R none ps t ns → Cf R' none ps t ns
  | [], [], _, _, _ => by simp only [Cf]
  | [], _ :: _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, .slot _ _ :: _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, .el _ _ _ :: _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, .el _ _ _ :: _, _, _, h => by simp only [Cf] at h
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, ps, hR, h => by
    simp only [Cf] at h ⊢
    exact ⟨hR _ _ _ _ h.1, cf_mapN kT kids _ hR h.2.1, cf_mapN rT rest ps hR h.2.2⟩
  | .ifb c kT :: rT, .slot sc us :: rest, ps, hR, h => by
    simp only [Cf, inner_none] at h ⊢
    exact ⟨h.1, h.2.1, fun u hu => ⟨(h.2.2.1 u hu).1, cf_mapN kT u.kids ps hR (h.2.2.1 u hu).2⟩, cf_mapN rT rest ps hR h.2.2.2⟩
  | .dyn n v args cands :: rT, .slot sc us :: rest, ps, hR, h => by
    simp only [Cf, inner_none] at h ⊢
    refine ⟨h.1, h.2.1, fun u hu => ?_, cf_mapN rT rest ps hR h.2.2.2⟩
    obtain ⟨a, iid, kids, ek, c, d⟩ := h.2.2.1 u hu
    exact ⟨a, iid, kids, ek, hR _ _ _ _ c, cfA_mapN cands _ kids _ hR d⟩
theorem cfA_mapN : ∀ (cs : List (List CNode)) (i : Nat) (ns : List INode) (ps : List Nat),
    (∀ i ms r d, R false i ms r d → R' false i ms r d) → CfA R none ps cs i ns → CfA R' none ps cs i ns
  | [], _, _, _, _, h => by simp only [CfA] at h ⊢; exact h
  | c :: _, 0, ns, ps, hR, h => by simp only [CfA] at h ⊢; exact cf_mapN c ns ps hR h
  | _ :: cs, i + 1, ns, ps, hR, h => by simp only [CfA] at h ⊢; exact cfA_mapN cs i ns ps hR h
end

/-! ## The records of the machine -/

/-- The instance `iid` was created for an element with the given template id, text and directives. -/
def Rec (S : UState F) (_ : Bool) (iid : Nat) (ms : List Nat) (r : InfoRec) (dirs : List UDir) : Prop :=
  S.info[iid]? = some r ∧ ms.map (fun m => (tags S)[m]?) = dirs.map (fun d => some (iid, d))

theorem pre_get {A : Type} {l l' : List A} (h : l <+: l') {i : Nat} {x : A} (hx : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨a, rfl⟩ := h
  rw [List.getElem?_append_left (by
    rcases Nat.lt_or_ge i l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx)]
  exact hx

theorem Rec.mono {S S' : UState F} (h1 : S.info <+: S'.info) (h2 : tags S <+: tags S') {b : Bool} {iid : Nat} {ms : List Nat} {r : InfoRec}
    {dirs : List UDir} (h : Rec S b iid ms r dirs) : Rec S' b iid ms r dirs := by
  refine ⟨pre_get h1 h.1, ?_⟩
  have h3 := h.2
  revert dirs
  induction ms with
  | nil => intro dirs _ h; exact h
  | cons m ms ih =>
    intro dirs h h3
    cases dirs with
    | nil => simp at h3
    | cons d dirs =>
      simp only [List.map_cons, List.cons.injEq] at h3 ⊢
      exact ⟨pre_get h2 h3.1, ih ⟨h.1, h3.2⟩ h3.2⟩

theorem cf_keep {S S' : UState F} (h1 : S.info <+: S'.info) (h2 : tags S <+: tags S') {e : Option (Nat → Val)} {ps : List Nat}
    {t : List CNode} {ns : List INode} (h : Cf (Rec S) e ps t ns) : Cf (Rec S') e ps t ns :=
  cf_map t ns e ps (fun _ _ _ _ _ _ h => h.mono h1 h2) h

theorem cfA_keep {S S' : UState F} (h1 : S.info <+: S'.info) (h2 : tags S <+: tags S') {e : Option (Nat → Val)} {ps : List Nat}
    {cs : List (List CNode)} {i : Nat} {ns : List INode} (h : CfA (Rec S) e ps cs i ns) : CfA (Rec S') e ps cs i ns :=
  cfA_map cs i ns e ps (fun _ _ _ _ _ _ h => h.mono h1 h2) h

theorem var_env {S S' : UState F} (h : S'.env = S.env) : S'.var = S.var := by funext v; unfold UState.var; rw [h]

/-! ## Instantiation -/

theorem rec_new (S : UState F) (id : Nat) (path : List Nat) (td : Nat) (dirs : List UDir) (inn : Option Bool) :
    Rec (newMgrs (newEl S id path (some td)).1 S.info.length dirs inn).1 true S.info.length
      (newMgrs (newEl S id path (some td)).1 S.info.length dirs inn).2.1 (id, path, some td) dirs := by
  refine ⟨by simp [newMgrs, newEl], ?_⟩
  apply List.ext_getElem?
  intro i
  simp only [newMgrs, newEl, tags, List.map_map, List.getElem?_map, List.map_append]
  by_cases h : i < dirs.length
  · rw [List.getElem?_range h]
    simp only [Option.map_some, Function.comp_apply, List.getElem?_append_right, List.length_map, Nat.le_add_left,
      Nat.add_sub_cancel, List.getElem?_map]
    rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h), List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]; rfl

theorem units_one {k : Val} {kids : List INode} {E : Nat → Val} {want : (Nat → Val) → Option Val} (h : want E = some k) :
    Units (some E) want [.mk k .on none kids] := by
  refine ⟨by simp, by simp [IUnit.grp], fun E' e u hu _ => ?_, fun E' e k' hk => ?_⟩
  · cases e; simp only [List.mem_singleton] at hu; subst hu; exact h.symm
  · cases e; rw [h] at hk; cases hk; exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl⟩

theorem units_nil {E : Nat → Val} {want : (Nat → Val) → Option Val} (h : want E = none) : Units (some E) want [] :=
  ⟨by simp, by simp, by simp, fun E' e k hk => by cases e; rw [h] at hk; cases hk⟩

mutual
theorem instC_cf (hC : NoThrow C) : ∀ (t : List CNode) (S : UState F) (inn : Option Bool) (ps : List Nat), S.failed = false →
    Cf (Rec (instC S inn ps t).1) (some S.var) ps t (instC S inn ps t).2.1
  | [], S, inn, ps, _ => by simp only [instC, Cf]
  | .node id dirs x args kT :: rT, S, inn, ps, hf => by
    simp only [instC, Cf]
    have r0 := rec_new S id [] (x.at ps) dirs inn
    have k0 : Keeps S (newMgrs (newEl S id [] (some (x.at ps))).1 S.info.length dirs inn).1 :=
      (Keeps.newEl _ _ _ _).trans (.newMgrs _ _ _ _)
    have e2 : (newEl S id [] (some (x.at ps))).2 = S.info.length := rfl
    rw [e2]
    generalize newMgrs (newEl S id [] (some (x.at ps))).1 S.info.length dirs inn = N at r0 k0 ⊢
    have v1 := Via.inst hC (T := fun _ => True) (k0.fl hf) inn (propsOf ps args) (idsIn_true kT)
    have c1 := instC_cf hC kT N.1 inn (propsOf ps args) (k0.fl hf)
    have v2 := Via.inst hC (T := fun _ => True) v1.f1 inn ps (idsIn_true rT)
    have c2 := instC_cf hC rT (instC N.1 inn (propsOf ps args) kT).1 inn ps v1.f1
    rw [var_env k0.env] at c1
    rw [var_env (v1.keeps.env.trans k0.env)] at c2
    exact ⟨(r0.mono v1.keeps.info v1.keeps.mgrs).mono v2.keeps.info v2.keeps.mgrs, cf_keep v2.keeps.info v2.keeps.mgrs c1, c2⟩
  | .ifb c kT :: rT, S, inn, ps, hf => by
    simp only [instC, Cf]
    by_cases ht : truthy (S.var (c.at ps)) = true
    · simp only [ht, ↓reduceIte]
      have v1 := Via.inst hC (T := fun _ => True) hf (some false) ps (idsIn_true kT)
      have c1 := instC_cf hC kT S (some false) ps hf
      have v2 := Via.inst hC (T := fun _ => True) v1.f1 inn ps (idsIn_true rT)
      have c2 := instC_cf hC rT _ inn ps v1.f1
      rw [var_env v1.keeps.env] at c2
      refine ⟨trivial, units_one (by simp only [ht, ↓reduceIte]), fun u hu => ?_, c2⟩
      rw [List.mem_singleton] at hu; subst hu
      exact ⟨rfl, cf_keep v2.keeps.info v2.keeps.mgrs c1⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, units_nil (by simp only [ht, Bool.false_eq_true, ↓reduceIte]), by simp, instC_cf hC rT S inn ps hf⟩
  | .dyn n v args cands :: rT, S, inn, ps, hf => by
    simp only [instC, Cf]
    by_cases ht : truthy (S.var (v.at ps)) = true
    · simp only [ht, ↓reduceIte]
      have k0 := Keeps.newEl S (mark n) (S.var (v.at ps)) (some 0)
      have r0 : Rec (newEl S (mark n) (S.var (v.at ps)) (some 0)).1 true S.info.length [] (mark n, S.var (v.at ps), some 0) [] :=
        ⟨by simp [newEl], rfl⟩
      have v1 := Via.instA hC (T := fun _ => True) (k0.fl hf) inn (argsAt ps args) ((S.var (v.at ps)).headD 0) (idsA_true cands)
      have c1 := instA_cf hC cands ((S.var (v.at ps)).headD 0) _ inn (argsAt ps args) (k0.fl hf)
      have v2 := Via.inst hC (T := fun _ => True) v1.f1 inn ps (idsIn_true rT)
      have c2 := instC_cf hC rT _ inn ps v1.f1
      rw [var_env k0.env] at c1
      rw [var_env (v1.keeps.env.trans k0.env)] at c2
      refine ⟨trivial, units_one (by simp only [keyOf, ht, ↓reduceIte]), fun u hu => ?_, c2⟩
      rw [List.mem_singleton] at hu; subst hu
      exact ⟨ht, _, _, rfl, (r0.mono v1.keeps.info v1.keeps.mgrs).mono v2.keeps.info v2.keeps.mgrs,
        cfA_keep v2.keeps.info v2.keeps.mgrs c1⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, units_nil (by simp only [keyOf, ht, Bool.false_eq_true, ↓reduceIte]), by simp, instC_cf hC rT S inn ps hf⟩
theorem instA_cf (hC : NoThrow C) : ∀ (cs : List (List CNode)) (i : Nat) (S : UState F) (inn : Option Bool) (ps : List Nat), S.failed = false →
    CfA (Rec (instA S inn ps cs i).1) (some S.var) ps cs i (instA S inn ps cs i).2.1
  | [], _, S, _, _, _ => by simp only [instA, CfA]
  | c :: _, 0, S, inn, ps, hf => by simp only [instA, CfA]; exact instC_cf hC c S inn ps hf
  | _ :: cs, i + 1, S, inn, ps, hf => by simp only [instA, CfA]; exact instA_cf hC cs i S inn ps hf
end

/-! ## Updates -/

theorem rec_none {S : UState F} : ∀ b i ms r d, Rec S b i ms r d → Rec S false i ms r d := fun _ _ _ _ _ h => h

/-- The units of a slot after its update for shown content: the selected one is shown, and no other. -/
theorem units_upd {T : Nat → Prop} {S S' : UState F} {want : Option Val} {create : UState F → Val → UState F × List INode}
    {upd : UState F → List INode → UState F × List INode} {us us' : List IUnit} (h : SlotSpec C T S want create upd us S' us')
    {w : (Nat → Val) → Option Val} (u0 : Units none w us) {E : Nat → Val} (hw : w E = want) : Units (some E) w us' := by
  refine ⟨?_, fun u hu => ?_, fun E' e u hu hs => ?_, fun E' e k hk => ?_⟩
  · rw [h.keys, List.nodup_append]
    refine ⟨u0.nd, ?_, ?_⟩
    · unfold newKeys; split
      · simp
      · split <;> simp
    · intro a ha b hb e
      subst e
      unfold newKeys at hb
      split at hb
      · simp at hb
      · split at hb
        · simp at hb
        · rename_i hn; simp only [List.mem_singleton] at hb; subst hb; exact hn ha
  · cases h.back u hu with
    | old h1 _ _ => exact u0.grp u h1
    | paused k g kids S1 _ _ _ _ e => rw [e]; rfl
    | kept k st g kids S1 g' h1 _ _ _ hg e => rw [e]; exact hg (u0.grp _ h1)
    | new k S1 _ _ _ _ e => rw [e]; rfl
  · cases e
    rw [hw]
    cases h.back u hu with
    | old _ h1 _ => exact absurd hs h1
    | paused k g kids S1 _ _ _ _ e => rw [e] at hs; cases hs
    | kept k st g kids S1 g' _ h1 _ _ _ e => rw [e]; exact h1
    | new k S1 h1 _ _ _ e => rw [e]; exact h1.symm
  · cases e
    rw [hw] at hk
    by_cases hm : k ∈ us.map IUnit.key
    · obtain ⟨⟨k', st, g, kids⟩, hu, e⟩ := List.mem_map.mp hm
      have e : k' = k := e
      subst e
      obtain ⟨S1, g', _, _, h1, _⟩ := h.kept k' st g kids hu hk.symm
      exact ⟨_, h1, rfl, rfl⟩
    · obtain ⟨S1, _, h1, _⟩ := h.new k hk hm
      exact ⟨_, h1, rfl, rfl⟩

theorem inInst_one (upd : UState F → List INode → UState F × List INode) (S : UState F) (iid : Nat) (ms : List Nat) (kids : List INode) :
    inInst upd S [.el iid ms kids] = ((upd S kids).1, [.el iid ms (upd S kids).2]) := rfl

theorem via_inInst {T : Nat → Prop} (upd : UState F → List INode → UState F × List INode)
    (hu : ∀ S ks, S.failed = false → Via T S (upd S ks).1) (S : UState F) (ks : List INode) (h : S.failed = false) :
    Via T S (inInst upd S ks).1 := by
  match ks with
  | [] => exact .refl h
  | .slot _ _ :: _ => exact .refl h
  | .el _ _ _ :: _ => exact hu _ _ h

/-- SlotSpec for an `#if` block. -/
theorem if_spec (hC : NoThrow C) {T : Nat → Prop} (S : UState F) (hf : S.failed = false) (ps : List Nat) (w : Option Val) (kT : List CNode)
    (ht : idsIn T kT) (us : List IUnit) :
    SlotSpec C T S w (newIf C ps kT) (fun S ks => updC C S ps kT ks) us
      (slotUpd C S w (newIf C ps kT) (fun S ks => updC C S ps kT ks) us).1
      (slotUpd C S w (newIf C ps kT) (fun S ks => updC C S ps kT ks) us).2 :=
  slotUpd_spec hC S hf w _ _ (fun k _ => (Via.newIf hC hf ps k ht).true) (fun _ _ h => Via.upd hC h ps _ ht) us

/-- SlotSpec for a dynamic component element. -/
theorem dyn_spec (hC : NoThrow C) {T : Nat → Prop} (S : UState F) (hf : S.failed = false) (qs : List Nat) (n i : Nat) (w : Option Val)
    (cands : List (List CNode)) (ht : idsA T cands) (us : List IUnit) :
    SlotSpec C T S w (newDyn C qs n cands) (inInst (fun S ks => updA C S qs cands i ks)) us
      (slotUpd C S w (newDyn C qs n cands) (inInst (fun S ks => updA C S qs cands i ks)) us).1
      (slotUpd C S w (newDyn C qs n cands) (inInst (fun S ks => updA C S qs cands i ks)) us).2 :=
  slotUpd_spec hC S hf w _ _ (fun k _ => Via.newDyn hC hf qs n k trivial (idsA_true cands))
    (via_inInst _ (fun _ _ h => Via.updA hC h qs i _ ht)) us

theorem newDyn_cf (hC : NoThrow C) (S : UState F) (hf : S.failed = false) (qs : List Nat) (n : Nat) (cands : List (List CNode)) (k : Val) :
    ∃ kids, (newDyn C qs n cands S k).2 = [.el S.info.length [] kids] ∧
      Rec (newDyn C qs n cands S k).1 true S.info.length [] (mark n, k, some 0) [] ∧
      CfA (Rec (newDyn C qs n cands S k).1) (some S.var) qs cands (k.headD 0) kids := by
  have k0 := Keeps.newEl S (mark n) k (some 0)
  have r0 : Rec (newEl S (mark n) k (some 0)).1 true S.info.length [] (mark n, k, some 0) [] := ⟨by simp [newEl], rfl⟩
  have v1 := Via.instA hC (T := fun _ => True) (k0.fl hf) (some true) qs (k.headD 0) (idsA_true cands)
  have c1 := instA_cf hC cands (k.headD 0) _ (some true) qs (k0.fl hf)
  have k2 := Keeps.intros hC _ v1.f1 (instA (newEl S (mark n) k (some 0)).1 (some true) qs cands (k.headD 0)).2.2
  rw [var_env k0.env] at c1
  exact ⟨_, rfl, (r0.mono v1.keeps.info v1.keeps.mgrs).mono k2.info k2.mgrs, cfA_keep k2.info k2.mgrs c1⟩

theorem truthy_keyOf {v k : Val} (h : some k = keyOf v) : truthy k = true ∧ v = k := by
  unfold keyOf at h
  split at h
  · cases h; rename_i h; exact ⟨h, rfl⟩
  · cases h

mutual
/-- After an update the shown content conforms to the template with the new values, whatever was shown before. -/
theorem updC_cf (hC : NoThrow C) : ∀ (t : List CNode) (ns : List INode) (S : UState F) (ps : List Nat), S.failed = false →
    Cf (Rec S) none ps t ns → Cf (Rec (updC C S ps t ns).1) (some S.var) ps t (updC C S ps t ns).2
  | [], [], _, _, _, _ => by simp only [updC, Cf]
  | [], _ :: _, _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, .slot _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, .el _ _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, [], _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, .el _ _ _ :: _, _, _, _, h => by simp only [Cf] at h
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, S, ps, hf, h => by
    simp only [Cf] at h
    simp only [updC, Cf]
    have v1 := Via.upd hC (T := fun _ => True) hf (propsOf ps args) kids (idsIn_true kT)
    have c1 := updC_cf hC kT kids S _ hf h.2.1
    have v2 := Via.upd hC (T := fun _ => True) v1.f1 ps rest (idsIn_true rT)
    have c2 := updC_cf hC rT rest _ ps v1.f1 (cf_keep v1.keeps.info v1.keeps.mgrs h.2.2)
    rw [var_env v1.keeps.env] at c2
    exact ⟨(h.1.mono v1.keeps.info v1.keeps.mgrs).mono v2.keeps.info v2.keeps.mgrs, cf_keep v2.keeps.info v2.keeps.mgrs c1, c2⟩
  | .ifb c kT :: rT, .slot sc us :: rest, S, ps, hf, h => by
    simp only [Cf, inner_none] at h
    simp only [updC, Cf]
    have sp := if_spec hC S hf ps (if truthy (S.var (c.at ps)) then some [1] else none) kT (idsIn_true kT) us
    generalize slotUpd C S (if truthy (S.var (c.at ps)) then some [1] else none) (newIf C ps kT) (fun S ks => updC C S ps kT ks) us = r at sp ⊢
    have v1 := sp.via
    have v2 := Via.upd hC (T := fun _ => True) v1.f1 ps rest (idsIn_true rT)
    have c2 := updC_cf hC rT rest _ ps v1.f1 (cf_keep v1.keeps.info v1.keeps.mgrs h.2.2.2)
    rw [var_env v1.keeps.env] at c2
    refine ⟨h.1, units_upd sp h.2.1 rfl, fun u hu => ?_, c2⟩
    have fin : ∀ {S1 : UState F} {e : Option (Nat → Val)} {ks : List INode}, Keeps S1 r.1 → Cf (Rec S1) e ps kT ks →
        Cf (Rec (updC C r.1 ps rT rest).1) e ps kT ks :=
      fun a b => cf_keep v2.keeps.info v2.keeps.mgrs (cf_keep a.info a.mgrs b)
    have wk : ∀ k, some k = (if truthy (S.var (c.at ps)) then some [1] else none : Option Val) → k = [1] := by
      intro k hk; split at hk <;> cases hk; rfl
    cases sp.back u hu with
    | old h1 hs hk =>
      refine ⟨(h.2.2.1 u h1).1, ?_⟩
      unfold inner; rw [ite_eq_right hs]
      exact fin v1.keeps (h.2.2.1 u h1).2
    | paused k g kids S1 h1 hk w1 w2 e =>
      subst e
      exact ⟨(h.2.2.1 _ h1).1, fin v1.keeps (h.2.2.1 _ h1).2⟩
    | kept k st g kids S1 g' h1 hk w1 w2 hg e =>
      subst e
      refine ⟨(h.2.2.1 _ h1).1, ?_⟩
      have c1 := updC_cf hC kT kids S1 ps w1.f1 (cf_keep w1.keeps.info w1.keeps.mgrs (h.2.2.1 _ h1).2)
      rw [var_env w1.keeps.env] at c1
      exact fin w2.keeps c1
    | new k S1 hk hn w1 w2 e =>
      subst e
      refine ⟨wk k hk.symm, ?_⟩
      have v0 := Via.inst hC (T := fun _ => True) hf (some true) ps (idsIn_true kT)
      have k0 := Keeps.intros hC _ v0.f1 (instC S (some true) ps kT).2.2
      have c0 := cf_keep k0.info k0.mgrs (instC_cf hC kT S (some true) ps hf)
      have c1 := updC_cf hC kT _ S1 ps w1.f1 (cf_none rec_none kT _ _ ps (cf_keep w1.keeps.info w1.keeps.mgrs c0))
      rw [var_env (w1.keeps.env.trans (k0.env.trans v0.keeps.env))] at c1
      exact fin w2.keeps c1
  | .dyn n v args cands :: rT, .slot sc us :: rest, S, ps, hf, h => by
    simp only [Cf, inner_none] at h
    simp only [updC, Cf]
    have sp := dyn_spec hC S hf (argsAt ps args) n ((S.var (v.at ps)).headD 0) (keyOf (S.var (v.at ps))) cands (idsA_true cands) us
    obtain ⟨r, hr⟩ : ∃ r, slotUpd C S (keyOf (S.var (v.at ps))) (newDyn C (argsAt ps args) n cands)
      (inInst (fun S1 ks => updA C S1 (argsAt ps args) cands ((S.var (v.at ps)).headD 0) ks)) us = r := ⟨_, rfl⟩
    rw [hr] at sp ⊢
    have v1 := sp.via
    have v2 := Via.upd hC (T := fun _ => True) v1.f1 ps rest (idsIn_true rT)
    have c2 := updC_cf hC rT rest _ ps v1.f1 (cf_keep v1.keeps.info v1.keeps.mgrs h.2.2.2)
    rw [var_env v1.keeps.env] at c2
    refine ⟨h.1, units_upd sp h.2.1 rfl, fun u hu => ?_, c2⟩
    have fin : ∀ {S1 : UState F} {e : Option (Nat → Val)} {ks : List INode} {i : Nat}, Keeps S1 r.1 → CfA (Rec S1) e (argsAt ps args) cands i ks →
        CfA (Rec (updC C r.1 ps rT rest).1) e (argsAt ps args) cands i ks :=
      fun a b => cfA_keep v2.keeps.info v2.keeps.mgrs (cfA_keep a.info a.mgrs b)
    have finR : ∀ {S1 : UState F} {b b' : Bool} {iid : Nat} {rr : InfoRec}, Keeps S1 r.1 → Rec S1 b iid [] rr [] →
        Rec (updC C r.1 ps rT rest).1 b' iid [] rr [] :=
      fun a b => (b.mono a.info a.mgrs).mono v2.keeps.info v2.keeps.mgrs
    cases sp.back u hu with
    | old h1 hs hk =>
      obtain ⟨a, iid, kids, ek, b, d⟩ := h.2.2.1 u h1
      refine ⟨a, iid, kids, ek, finR v1.keeps b, ?_⟩
      unfold inner; rw [ite_eq_right hs]
      exact fin v1.keeps d
    | paused k g kids S1 h1 hk w1 w2 e =>
      subst e
      obtain ⟨a, iid, kids', ek, b, d⟩ := h.2.2.1 _ h1
      exact ⟨a, iid, kids', ek, finR v1.keeps b, fin v1.keeps d⟩
    | kept k st g kids S1 g' h1 hk w1 w2 hg e =>
      subst e
      obtain ⟨a, iid, kids', ek, b, d⟩ := h.2.2.1 _ h1
      have ek : kids = [.el iid [] kids'] := ek
      subst ek
      rw [inInst_one] at w2 ⊢
      refine ⟨a, iid, _, rfl, finR v1.keeps b, ?_⟩
      have ev : S.var (v.at ps) = k := (truthy_keyOf hk).2
      have c1 := updA_cf hC cands (k.headD 0) kids' S1 (argsAt ps args) w1.f1 (cfA_keep w1.keeps.info w1.keeps.mgrs d)
      rw [var_env w1.keeps.env] at c1
      subst ev
      exact fin w2.keeps c1
    | new k S1 hk hn w1 w2 e =>
      subst e
      obtain ⟨kids, ek, b, d⟩ := newDyn_cf hC S hf (argsAt ps args) n cands k
      have w0 := Via.newDyn hC (T := fun _ => True) hf (argsAt ps args) n k trivial (idsA_true cands)
      rw [ek] at w2 ⊢
      rw [inInst_one] at w2 ⊢
      obtain ⟨tk, ev⟩ := truthy_keyOf hk.symm
      refine ⟨tk, _, _, rfl, finR w2.keeps ((b.mono w1.keeps.info w1.keeps.mgrs).mono (Via.updA hC (T := fun _ => True) w1.f1 _ _ _ (idsA_true cands)).keeps.info
        (Via.updA hC (T := fun _ => True) w1.f1 _ _ _ (idsA_true cands)).keeps.mgrs), ?_⟩
      have c1 := updA_cf hC cands (k.headD 0) kids S1 (argsAt ps args) w1.f1
        (cfA_none rec_none _ _ _ _ _ (cfA_keep w1.keeps.info w1.keeps.mgrs d))
      rw [var_env (w1.keeps.env.trans w0.keeps.env)] at c1
      subst ev
      exact fin w2.keeps c1
theorem updA_cf (hC : NoThrow C) : ∀ (cs : List (List CNode)) (i : Nat) (ns : List INode) (S : UState F) (ps : List Nat), S.failed = false →
    CfA (Rec S) none ps cs i ns → CfA (Rec (updA C S ps cs i ns).1) (some S.var) ps cs i (updA C S ps cs i ns).2
  | [], _, _, _, _, _, h => by simp only [CfA] at h; simp only [updA, CfA]; exact h
  | c :: _, 0, ns, S, ps, hf, h => by simp only [CfA] at h; simp only [updA, CfA]; exact updC_cf hC c ns S ps hf h
  | _ :: cs, i + 1, ns, S, ps, hf, h => by simp only [CfA] at h; simp only [updA, CfA]; exact updA_cf hC cs i ns S ps hf h
end

end SvelteRender.Pkg15Components10
