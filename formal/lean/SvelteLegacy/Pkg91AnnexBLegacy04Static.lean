/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-04): the static semantics of legacy state
  (sec-legacy-state-classification): IsLegacyState and the bindings that a mutation also invalidates
  in the words of the clauses, which bindings are reactive, and the assignments that a handler
  performs are assignments of the source.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy04Exec
import SvelteLegacy.Pkg91AnnexBLegacy05Closure

namespace SvelteLegacy.Pkg91AnnexBLegacy04

open SvelteCore
open Pkg91AnnexBLegacy05 (Val Heap O DKind Bind VV veq isObj addB bump setProp Follows mem_addAll_iff)

/-! ## IsLegacyState -/

theorem inst_iff (c : Comp) (n : String) (p : Decl → Bool) :
    c.inst n p = true ↔ ∃ d, c.decl? n = some d ∧ d.modScript = false ∧ p d = true := by
  unfold Comp.inst
  cases c.decl? n <;> simp

/-- A binding is **updated** (sec-legacy-terminology) when an assignment or a `bind:` of the template
    or of a function, whose target is the binding or a member of it, or a reactive statement
    assigns it. -/
theorem updated_iff (c : Comp) (n : String) : c.updated n = true ↔
    (∃ s ∈ c.tplSites ++ c.fnSites, ∃ r m, s.target = some (r, m) ∧ resolve s.scope r = .inst n) ∨
      ∃ s ∈ c.stmts, n ∈ s.reactiveRefs.targets := by
  simp only [Comp.updated, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    unfold Site.assigns at h
    split at h
    · rename_i r m ht; exact ⟨r, m, ht, by simpa using h⟩
    · cases h
  · rintro ⟨s, hs, r, m, ht, h⟩
    exact ⟨s, hs, by simp [Site.assigns, ht, h]⟩

/-- A binding is **mutated** when the target is a member expression rooted at it. -/
theorem mutated_iff (c : Comp) (n : String) : c.mutated n = true ↔
    ∃ s ∈ c.tplSites ++ c.fnSites, ∃ r, s.target = some (r, true) ∧ resolve s.scope r = .inst n := by
  simp only [Comp.mutated, List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    unfold Site.assigns at h
    split at h
    · rename_i r m ht
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨r, by rw [ht, h.1], h.2⟩
    · cases h
  · rintro ⟨s, hs, r, ht, h⟩
    exact ⟨s, hs, by simp [Site.assigns, ht, h]⟩

theorem mutated_updated {c : Comp} {n : String} (h : c.mutated n = true) : c.updated n = true := by
  obtain ⟨s, hs, r, ht, hr⟩ := (mutated_iff c n).mp h
  exact (updated_iff c n).mpr (Or.inl ⟨s, hs, r, true, ht, hr⟩)

/-- A reference anywhere in the template: in an expression, a handler, or the expression of a
    `bind:`. -/
theorem inTemplate_iff (c : Comp) (n : String) : c.inTemplate n = true ↔
    ∃ s ∈ c.tplSites, ∃ r ∈ s.refs, resolve s.scope r = .inst n := by
  simp [Comp.inTemplate, Site.references]

theorem ctxUpdated_iff (c : Comp) (member : Bool) (f : SFrame) : c.ctxUpdated member f = true ↔
    ∃ s ∈ c.tplSites, ∃ r m, s.target = some (r, m) ∧ (member = true → m = true) ∧
      resolve s.scope r = .ctx f.pos f.ctx := by
  simp only [Comp.ctxUpdated, List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    unfold Site.assigns at h
    split at h
    · rename_i r m ht
      refine ⟨r, m, ht, ?_, ?_⟩ <;> cases member <;> simp_all
    · cases h
  · rintro ⟨s, hs, r, m, ht, hm, h⟩
    refine ⟨s, hs, ?_⟩
    cases member <;> simp_all [Site.assigns]

/-- **IsLegacyState, in the words of the clause** (sec-islegacystate, legacy.state.classification):
    a binding of the instance script that is neither a prop nor an import (step 2) is legacy state exactly when (step 3) it is
    updated and referenced in the template or in a reactive statement, or (step 4) it is declared
    with let, const or var and belongs to the collection of an each block whose context is updated
    (directly) or mutated (through EachCollectionBindings). A binding that is implicitly declared is
    not declared, so it is none (`isLegacyState_not_implicit`). -/
theorem isLegacyState_iff (c : Comp) (n : String) : isLegacyState c n = true ↔
    ∃ d, c.decl? n = some d ∧ d.modScript = false ∧ d.prop = false ∧ d.kind ≠ .import_ ∧
      ((c.updated n = true ∧ (c.inTemplate n = true ∨ c.inStatement n = true)) ∨
        ((d.kind = .let_ ∨ d.kind = .const_ ∨ d.kind = .var_) ∧
          ∃ f outer, (f, outer) ∈ blocks c.tpl [0] [] ∧
            ((c.ctxUpdated false f = true ∧ ∃ r ∈ f.coll.refs, resolve outer r = .inst n) ∨
              (c.ctxUpdated true f = true ∧ Bind.inst n ∈ c.eachCollectionBindings f outer)))) := by
  unfold isLegacyState
  rw [inst_iff]
  simp only [Comp.eachState, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, beq_iff_eq, List.any_eq_true, Prod.exists, List.contains_iff_mem, or_assoc, bne_iff_ne, and_assoc]

theorem implicit_undeclared {c : Comp} {n : String} (h : c.implicit n = true) :
    c.decl? n = none := by
  simp only [Comp.implicit, implicitDeclarations, List.contains_iff_mem,
    Pkg91AnnexBLegacy05.mem_dedup, List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, Comp.declared] at h
  cases hd : c.decl? n
  · rfl
  · rw [hd] at h; simp at h

/-- Step 2 of IsLegacyState for implicitly declared bindings (sec-islegacystate). -/
theorem isLegacyState_not_implicit {c : Comp} {n : String} (h : isLegacyState c n = true) :
    c.implicit n = false := by
  obtain ⟨d, hd, _⟩ := (isLegacyState_iff c n).mp h
  cases hi : c.implicit n
  · rfl
  · rw [implicit_undeclared hi] at hd; cases hd

/-- **EachCollectionBindings is the transitive closure** (sec-eachcollectionbindings): the bindings
    of the collection expression, except function declarations, and those reached from them through
    the dependencies of the last statement that assigns each implicitly declared binding. -/
theorem mem_eachCollectionBindings_iff (c : Comp) (f : SFrame) (outer : List SFrame) (b : Bind) :
    b ∈ c.eachCollectionBindings f outer ↔ ∃ a ∈ c.direct f outer, Follows c.follow a b := by
  have hlast : ∀ x, c.implicit x = true → x ∈ c.lhs := by
    intro x h
    simp only [Comp.implicit, implicitDeclarations, List.contains_iff_mem,
      Pkg91AnnexBLegacy05.mem_dedup, List.mem_filter] at h
    exact h.1
  unfold Comp.eachCollectionBindings
  apply mem_addAll_iff c.follow
    (U := c.direct f outer ++ c.lhs.flatMap fun x => (c.lastDeps x).map Bind.inst)
  · intro x _ y hy
    cases x with
    | ctx p n => simp [Comp.follow] at hy
    | inst n =>
      simp only [Comp.follow] at hy
      split at hy
      · rename_i hi
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, hlast n hi, hy⟩)
      · simp at hy
  · intro l hl; exact List.mem_append_left _ hl
  · exact Nat.lt_succ_self _

/-- **Mutated constants** (legacy.state.const-mutation): a `const` binding of the instance script
    that is mutated in the component and referenced in the template is legacy state. -/
theorem const_isLegacyState (c : Comp) (n : String) (d : Decl) (hd : c.decl? n = some d)
    (hk : d.kind = .const_) (hi : d.modScript = false) (hp : d.prop = false)
    (hm : c.mutated n = true) (ht : c.inTemplate n = true) : isLegacyState c n = true :=
  (isLegacyState_iff c n).mpr ⟨d, hd, hi, hp, by simp [hk], Or.inl ⟨mutated_updated hm, Or.inl ht⟩⟩

/-! ## Reactive bindings -/

/-- **Bindings of the module script** (legacy.state.module-script) are never legacy state, and not
    reactive in any other way. -/
theorem module_not_reactive (c : Comp) (n : String) (d : Decl) (hd : c.decl? n = some d)
    (hm : d.modScript = true) : isLegacyState c n = false ∧ c.reactive n = false := by
  have h : ∀ p, c.inst n p = false := by
    intro p
    cases hp : c.inst n p
    · rfl
    · obtain ⟨d', hd', hm', _⟩ := (inst_iff c n p).mp hp
      rw [hd] at hd'; cases hd'; rw [hm] at hm'; cases hm'
  have hi : c.implicit n = false := by
    cases hi : c.implicit n
    · rfl
    · rw [implicit_undeclared hi] at hd; cases hd
  exact ⟨h _, by simp [Comp.reactive, isLegacyState, Comp.isProp, Comp.mutatedImport, Comp.isStore, hd,
    h, hi]⟩

/-- A binding that is not legacy state is reactive only as a prop, an implicitly declared binding, a
    store subscription or a mutated import (step 2 of sec-islegacystate,
    legacy.state.import-mutation). -/
theorem not_reactive_of {c : Comp} {n : String} (h : isLegacyState c n = false)
    (hp : c.isProp n = false) (hi : c.implicit n = false) (hs : c.isStore n = false)
    (him : c.isImport n = false) : c.reactive n = false := by
  have : c.mutatedImport n = false := by
    cases hm : c.mutatedImport n
    · rfl
    · simp only [Comp.mutatedImport, Bool.and_eq_true, inst_iff] at hm
      obtain ⟨⟨d, hd, _, hk⟩, _⟩ := hm
      simp [Comp.isImport, hd, hk] at him
  simp [Comp.reactive, h, hp, hi, hs, this]

/-- A reactive binding is a static dependency of the expressions that reference it. -/
theorem reactive_isDependency {c : Comp} {n : String} (h : c.reactive n = true) :
    c.isDependency (.inst n) = true := by
  simp only [Comp.reactive, Bool.or_eq_true] at h
  simp only [Comp.isDependency, Bool.or_eq_true]
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    simp only [Comp.mutatedImport, Bool.and_eq_true, inst_iff] at h
    obtain ⟨⟨d, hd, _, hk⟩, _⟩ := h
    simp [Comp.isImport, hd, hk]

/-- **LegacyTemplateDependencies, in the words of the clause** (sec-legacytemplatedependencies). -/
theorem mem_legacyTemplateDeps_iff (c : Comp) (sc : List SFrame) (e : Expr) (b : Bind) :
    b ∈ c.legacyTemplateDeps sc e ↔ (∃ r ∈ e.refs, resolve sc r = b) ∧
      ((∃ p x, b = .ctx p x) ∨ ∃ n, b = .inst n ∧
        (isLegacyState c n = true ∨ c.isProp n = true ∨ c.implicit n = true ∨ c.isStore n = true ∨
          c.isImport n = true)) := by
  simp only [Comp.legacyTemplateDeps, List.mem_filter, List.mem_map]
  cases b <;> simp [Comp.isDependency, or_assoc]

/-- **The bindings that a mutation also invalidates, in the words of the clause**
    (legacy.state.select-indirect): the legacy state bindings other than `b` that are referenced in
    the content of a `select` whose `bind:value` is rooted at `b`, nested scopes included. -/
theorem mem_indirect_iff (c : Comp) (b : Bind) (n : String) : n ∈ c.indirect b ↔
    isLegacyState c n = true ∧ Bind.inst n ≠ b ∧
      ∃ sc root content, (sc, root, content) ∈ selects c.tpl [0] [] ∧ resolve sc root = b ∧
        ∃ s ∈ content, ∃ r ∈ s.refs, resolve s.scope r = .inst n := by
  simp only [Comp.indirect, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_filterMap,
    Prod.exists]
  constructor
  · rintro ⟨sc, root, content, ⟨hs, hr⟩, s, hsc, r, hrr, h⟩
    split at h
    · rename_i n' hn'
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        exact ⟨hc.1, hc.2, sc, root, content, hs, hr, s, hsc, r, hrr, hn'⟩
      · cases h
    · cases h
  · rintro ⟨hl, hne, sc, root, content, hs, hr, s, hsc, r, hrr, hn⟩
    exact ⟨sc, root, content, ⟨hs, hr⟩, s, hsc, r, hrr, by simp [hn, hl, hne]⟩

/-- Without a `select` with `bind:value` on `b`, a mutation of `b` invalidates no other binding
    (legacy.state.select-indirect). -/
theorem indirect_none (c : Comp) (b : Bind)
    (h : ∀ x ∈ selects c.tpl [0] [], resolve x.1 x.2.1 ≠ b) : c.indirect b = [] := by
  have : (selects c.tpl [0] []).filter (fun x => resolve x.1 x.2.1 == b) = [] := by
    simp only [List.filter_eq_nil_iff, beq_iff_eq]; exact h
  simp [Comp.indirect, this]

/-! ## The assignments that a handler performs -/

section
variable {g : Cfg}

/-- What is known about a mutation that a handler performed: it is a mutation of the source text,
    and the binding held an object. -/
def GoodTarget (g : Cfg) (t : Target) : Prop :=
  t.member = true → (∃ s ∈ g.c.tplSites ++ g.c.fnSites, s.assigns true t.bind = true) ∧
    ∀ n, t.bind = .inst n → isObj (t.env n).1 = true

theorem findFrame_none {fs : List RFrame} {n : String} (h : findFrame fs n = none) :
    resolve (scopeOf fs) n = .inst n ∧ ∀ s, g.rd s fs n = g.top s n := by
  induction fs with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons f fs ih =>
    unfold findFrame at h
    split at h
    · cases h
    · rename_i hn
      have := ih h
      exact ⟨by simpa [scopeOf, resolve, hn] using this.1, fun s => by simp [Cfg.rd, hn, this.2 s]⟩

theorem findFrame_some {fs : List RFrame} {n : String} {f : RFrame} {outer : List RFrame}
    (h : findFrame fs n = some (f, outer)) : resolve (scopeOf fs) n = .ctx f.sf.pos n := by
  induction fs with
  | nil => cases h
  | cons a fs ih =>
    unfold findFrame at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [scopeOf, resolve, hn]
    · rename_i hn
      simpa [scopeOf, resolve, hn] using ih h

theorem placeOf_obj {h : Heap} {v : Val} {ks : List String} {x : Nat × String}
    (hp : placeOf h v ks = some x) : isObj v = true := by
  unfold placeOf Pkg91AnnexBLegacy05.placeOf at hp
  cases v <;> simp_all [isObj]

theorem top_obj {s : Snap} {n : String} (h : isObj (g.top s n).1 = true) :
    isObj (s.env n).1 = true := by
  unfold Cfg.top at h
  split at h
  · simp [isObj] at h
  · exact h

theorem afterMutation_targets (fs : List RFrame) (st : HState) (b : Bind) (sc : List SFrame) :
    (g.afterMutation fs st b sc).targets = st.targets := by
  unfold Cfg.afterMutation
  rw [invalidate_fold_eq fs]
  rw [(invalidates_fold (g := g) fs _ _).targets]
  cases b with
  | inst n => exact (invalidateB_spec (g := g) fs st (.inst n)).targets
  | ctx p x => exact (invalidates_fold (g := g) fs _ _).targets

/-- The site of a statement of a function with the parameter `p`. -/
def Op.siteIn (p : String) (o : Op) : Site :=
  let s := o.site []
  { s with refs := s.refs.filter (· != p), target := s.target.filter (·.1 != p) }

/-- One statement that is a statement of the source performs mutations of the source. -/
theorem good_execOp (callee : Nat → Val → HState → HState)
    (hc : ∀ i v st, ∀ t ∈ (callee i v st).targets, t ∈ st.targets ∨ GoodTarget g t)
    (fs : List RFrame) (st : HState) (o : Op)
    (ho : (∀ r ks e, o = .assign r ks e → (∃ v, st.loc = some (r, v)) ∨
      ∃ s ∈ g.c.tplSites ++ g.c.fnSites, s.scope = scopeOf fs ∧ s.target = some (r, !ks.isEmpty))) :
    ∀ t ∈ (g.execOp callee fs st o).targets, t ∈ st.targets ∨ GoodTarget g t := by
  intro t ht
  unfold Cfg.execOp at ht
  split at ht
  · exact Or.inl ht
  cases o with
  | assign r ks e =>
    dsimp only at ht
    split at ht
    · exact Or.inl ht
    · split at ht
      · exact Or.inl ht
      · split at ht
        · exact Or.inl ht
        · split at ht
          · exact Or.inl ht
          · rw [(invalidates_fold (g := g) fs _ _).targets] at ht
            rcases List.mem_append.mp ht with h | h
            · exact Or.inl h
            · simp only [List.mem_singleton] at h
              subst h; exact Or.inr fun h => by cases h
      · split at ht
        · exact Or.inl ht
        · rw [(store_frame (g := g) _ _ _).1] at ht
          rcases List.mem_append.mp ht with h | h
          · exact Or.inl h
          · simp only [List.mem_singleton] at h
            subst h; exact Or.inr fun h => by cases h
      · split at ht
        · exact Or.inl ht
        · rename_i k0 ks' _ _ q k hq
          split at ht
          · exact Or.inl ht
          · split at ht
            · exact Or.inl ht
            · rename_i f outer hf
              have hloc : (st.loc.map fun p => p.1 == r).getD false = false := by assumption
              rw [afterMutation_targets] at ht
              rcases List.mem_append.mp ht with h | h
              · exact Or.inl h
              · simp only [List.mem_singleton] at h
                subst h
                refine Or.inr fun _ => ⟨?_, fun n hn => by cases hn⟩
                rcases ho _ _ _ rfl with ⟨v, hv⟩ | ⟨s, hs, hsc, hst⟩
                · simp [hv] at hloc
                · refine ⟨s, hs, ?_⟩
                  simp [Site.assigns, hst, hsc, findFrame_some hf]
            · rename_i hf
              have hloc : (st.loc.map fun p => p.1 == r).getD false = false := by assumption
              rw [afterMutation_targets] at ht
              rcases List.mem_append.mp ht with h | h
              · exact Or.inl h
              · simp only [List.mem_singleton] at h
                subst h
                have hres := findFrame_none (g := g) hf
                refine Or.inr fun _ => ⟨?_, fun n hn => ?_⟩
                · rcases ho _ _ _ rfl with ⟨v, hv⟩ | ⟨s, hs, hsc, hst⟩
                  · simp [hv] at hloc
                  · refine ⟨s, hs, ?_⟩
                    simp [Site.assigns, hst, hsc, hres.1]
                · simp only [Bind.inst.injEq] at hn
                  subst hn
                  have hrd : g.hrd fs st r = g.top ⟨st.rs.env, st.heap⟩ r := by
                    unfold Cfg.hrd
                    cases hl : st.loc with
                    | some x =>
                      have : r ≠ x.1 := by rintro rfl; simp [hl] at hloc
                      simp [withParam, this, hres.2]
                    | none => exact hres.2 _
                  have := placeOf_obj hq
                  rw [hrd] at this
                  exact top_obj this
  | method r ks m =>
    dsimp only at ht
    split at ht
    · split at ht <;> exact Or.inl ht
    · exact Or.inl ht
  | call f a =>
    dsimp only at ht
    split at ht
    · exact hc _ _ _ _ ht
    · exact Or.inl ht

/-- The parameter of the function that runs stays the same. -/
def LocIs (p : String) (st : HState) : Prop := ∃ v, st.loc = some (p, v)

theorem invalidates_loc (fs : List RFrame) : ∀ (L : List Bind) (st : HState),
    (L.foldl (g.invalidateB fs) st).loc = st.loc
  | [], _ => rfl
  | b :: L, st => by
    rw [List.foldl_cons, invalidates_loc fs L]
    cases b with
    | inst n =>
      simp only [Cfg.invalidateB, Cfg.invalidate]
      split
      · exact (store_frame (g := g) _ _ _).2.2.1
      · rfl
    | ctx p x => rfl

theorem afterMutation_loc (fs : List RFrame) (st : HState) (b : Bind) (sc : List SFrame) :
    (g.afterMutation fs st b sc).loc = st.loc := by
  have hB := invalidates_loc (g := g) fs
  unfold Cfg.afterMutation
  rw [invalidate_fold_eq fs, hB]
  cases b with
  | inst n => exact hB [.inst n] st
  | ctx p x => exact hB _ st

theorem execOp_loc (callee : Nat → Val → HState → HState) (fs : List RFrame) (st : HState) (o : Op)
    (p : String) (h : LocIs p st) : LocIs p (g.execOp callee fs st o) := by
  obtain ⟨w, hw⟩ := h
  have hB := invalidates_loc (g := g) fs
  unfold Cfg.execOp
  split
  · exact ⟨w, hw⟩
  cases o with
  | assign r ks e =>
    dsimp only
    split
    · exact ⟨w, hw⟩
    · split
      · have hl : (st.loc.map fun p => p.1 == r).getD false = true := by assumption
        have : p = r := by simpa [hw] using hl
        subst this; exact ⟨_, rfl⟩
      · split
        · exact ⟨w, hw⟩
        · split
          · exact ⟨w, hw⟩
          · exact ⟨w, by rw [hB]; exact hw⟩
      · split
        · exact ⟨w, hw⟩
        · exact ⟨w, by rw [(store_frame (g := g) _ _ _).2.2.1]; exact hw⟩
      · split
        · exact ⟨w, hw⟩
        · split
          · exact ⟨w, hw⟩
          · split
            · exact ⟨w, hw⟩
            · exact ⟨w, by rw [afterMutation_loc]; exact hw⟩
            · exact ⟨w, by rw [afterMutation_loc]; exact hw⟩
  | method r ks m =>
    dsimp only
    split
    · split <;> exact ⟨w, hw⟩
    · exact ⟨w, hw⟩
  | call f a =>
    dsimp only
    split
    · exact ⟨w, hw⟩
    · exact ⟨w, hw⟩

theorem good_callProc : ∀ (k i : Nat) (v : Val) (st : HState),
    ∀ t ∈ (g.callProc k i v st).targets, t ∈ st.targets ∨ GoodTarget g t
  | 0, _, _, _ => fun _ h => Or.inl h
  | k + 1, i, v, st => by
    simp only [Cfg.callProc]
    split
    · rename_i p ops hi
      have hmem : ∀ o ∈ ops, o.siteIn p ∈ g.c.fnSites := by
        intro o ho
        refine List.mem_flatMap.mpr ⟨⟨p, .proc ops⟩, List.mem_of_getElem? hi, ?_⟩
        exact List.mem_map.mpr ⟨o, ho, rfl⟩
      have key : ∀ (L : List Op) (s : HState), (∀ o ∈ L, o ∈ ops) → LocIs p s →
          ∀ t ∈ (L.foldl (g.execOp (g.callProc k) []) s).targets, t ∈ s.targets ∨ GoodTarget g t := by
        intro L
        induction L with
        | nil => intro s _ _ t ht; exact Or.inl ht
        | cons o L ih =>
          intro s hL hs t ht
          rcases ih _ (fun o h => hL o (List.mem_cons_of_mem _ h)) (execOp_loc _ _ _ _ _ hs) t ht
            with h | h
          · refine good_execOp _ (good_callProc k) [] s o ?_ t h
            intro r ks e he
            subst he
            by_cases hr : r = p
            · subst hr; exact Or.inl hs
            · refine Or.inr ⟨(Op.assign r ks e).siteIn p,
                List.mem_append_right _ (hmem _ (hL _ (List.mem_cons_self ..))), rfl, ?_⟩
              simp [Op.siteIn, Op.site, Option.filter, hr]
          · exact Or.inr h
      exact key ops _ (fun _ h => h) ⟨v, rfl⟩
    · exact fun _ h => Or.inl h
    · exact fun _ h => Or.inl h

/-- The buttons of an instantiated template are buttons of the source, in the same scope. -/
theorem controls_sites : ∀ (t : Tpl) (pos : List Nat) (fs : List RFrame) (d : Dom)
    (x : List RFrame × List Op), x ∈ controls t pos fs d →
    ∀ o ∈ x.2, o.site (scopeOf x.1) ∈ sites t pos (scopeOf fs) := by
  intro t
  induction t with
  | nil => intro pos fs d x h; cases d <;> simp [controls] at h
  | text e nx ih =>
    intro pos fs d x h o ho
    cases d <;> simp only [controls, List.not_mem_nil] at h
    exact List.mem_cons_of_mem _ (ih _ _ _ _ h o ho)
  | elem e nx ih =>
    intro pos fs d x h o ho
    cases d <;> simp only [controls, List.not_mem_nil] at h
    exact List.mem_cons_of_mem _ (ih _ _ _ _ h o ho)
  | button ops nx ih =>
    intro pos fs d x h o ho
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_cons] at h
    simp only [sites, List.mem_append]
    rcases h with rfl | h
    · exact Or.inl (List.mem_map.mpr ⟨o, ho, rfl⟩)
    · exact Or.inr (ih _ _ _ _ h o ho)
  | select r ks b nx ihb ih =>
    intro pos fs d x h o ho
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_append] at h
    simp only [sites, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inr (Or.inl (ihb _ _ _ _ h o ho))
    · exact Or.inr (Or.inr (ih _ _ _ _ h o ho))
  | each c y b nx ihb ih =>
    intro pos fs d x h o ho
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_append, List.mem_flatMap] at h
    simp only [sites, List.mem_cons, List.mem_append]
    rcases h with ⟨⟨⟨it, d⟩, i⟩, _, h⟩ | h
    · exact Or.inr (Or.inl (ihb _ _ _ _ h o ho))
    · exact Or.inr (Or.inr (ih _ _ _ _ h o ho))

theorem foldOps_loc_none (callee : Nat → Val → HState → HState) (fs : List RFrame) (o : Op)
    (st : HState) (h : st.loc = none) : (g.execOp callee fs st o).loc = none := by
  have hB := invalidates_loc (g := g) fs
  unfold Cfg.execOp
  split
  · exact h
  cases o with
  | assign r ks e =>
    dsimp only
    split
    · exact h
    · split
      · rename_i hl; simp [h] at hl
      · split
        · exact h
        · split
          · exact h
          · rw [hB]; exact h
      · split
        · exact h
        · rw [(store_frame (g := g) _ _ _).2.2.1]; exact h
      · split
        · exact h
        · split
          · exact h
          · split
            · exact h
            · rw [afterMutation_loc]; exact h
            · rw [afterMutation_loc]; exact h
  | method r ks m =>
    dsimp only
    split
    · split <;> exact h
    · exact h
  | call f a =>
    dsimp only
    split <;> exact h

/-- **Every mutation that an event performs is a mutation of the source**, rooted at a binding that
    held an object. -/
theorem good_fire (m : MState) (ev : Event) : ∀ t ∈ (g.fire m ev).targets, GoodTarget g t := by
  have key : ∀ (fs : List RFrame) (L : List Op) (s : HState),
      (∀ o ∈ L, o.site (scopeOf fs) ∈ g.c.tplSites) → s.loc = none →
      ∀ t ∈ (L.foldl (g.execOp (g.callProc depth) fs) s).targets, t ∈ s.targets ∨ GoodTarget g t := by
    intro fs L
    induction L with
    | nil => intro s _ _ t ht; exact Or.inl ht
    | cons o L ih =>
      intro s hL hs t ht
      rcases ih _ (fun o h => hL o (List.mem_cons_of_mem _ h)) (foldOps_loc_none _ _ _ _ hs) t ht
        with h | h
      · refine good_execOp _ (good_callProc depth) fs s o ?_ t h
        intro r ks e he
        subst he
        exact Or.inr ⟨(Op.assign r ks e).site (scopeOf fs),
          List.mem_append_left _ (hL _ (List.mem_cons_self ..)), rfl, rfl⟩
      · exact Or.inr h
  intro t ht
  unfold Cfg.fire at ht
  cases ev with
  | click k =>
    dsimp only at ht
    split at ht
    · rename_i fs ops hc
      have h1 := controls_sites g.c.tpl [0] [] m.dom (fs, ops) (List.mem_of_getElem? hc)
      rcases key fs ops m.start h1 rfl t ht with h | h
      · simp [MState.start] at h
      · exact h
    · simp [MState.start] at ht
  | prop n v =>
    dsimp only at ht
    split at ht
    · rw [(store_frame (g := g) _ _ _).1] at ht
      simp only [HState.note, MState.start, List.nil_append, List.mem_singleton] at ht
      subst ht; intro h; cases h
    · simp [MState.start] at ht

/-- A binding of the instance script that an event mutates is mutated in the source. -/
theorem fired_mutated {m : MState} {ev : Event} {t : Target} (ht : t ∈ (g.fire m ev).targets)
    (hm : t.member = true) {n : String} (hn : t.bind = .inst n) : g.c.mutated n = true := by
  obtain ⟨⟨s, hs, h⟩, _⟩ := good_fire m ev t ht hm
  rw [hn] at h
  exact List.any_eq_true.mpr ⟨s, hs, h⟩

end

end SvelteLegacy.Pkg91AnnexBLegacy04
