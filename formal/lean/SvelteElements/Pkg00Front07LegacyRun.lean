/-
  Annex D.12 (SvelteElements), package "00-front-07": the behaviour of the programs that `program`
  gives in legacy mode and in runes mode (conformance.profile.legacy).

  * `legacy_current`: in legacy mode the DOM of every reachable state shows the current values of its
    expressions, whatever events and reactive statements assign the bindings.
  * `legacy_click`: a click runs the handler as ECMAScript does, and the DOM shows its result.
  * `runes_fixed`: with the same source text in runes mode the DOM never changes.

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg00Front07Legacy

namespace SvelteElements.Pkg00Front07

open SvelteLegacy (RState RStmt upd write stepR runEffect flush pass initial writes_env LegacyFull.jsSet)
open SvelteLegacy.Pkg91AnnexBLegacy04
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val Heap O DKind Bind VV veq bump)

variable {g : Cfg}

/-! ## Expressions -/

theorem eval_js {pr : List Nat} {h : Heap} {callee : Nat → Val → Ev} {rd : SvelteLegacy.Pkg91AnnexBLegacy04.Rd} :
    ∀ {e : Expr}, plain e = true →
      evalE pr h callee rd e = (js (fun n => (rd n).1) e, e.refs.flatMap fun n => (rd n).2) := by
  intro e
  induction e with
  | lit v => intro _; simp [evalE, js, Expr.refs]
  | path r ks =>
    intro hp
    cases ks with
    | nil => simp [evalE, js, Expr.refs, walk]
    | cons k ks => simp [plain] at hp
  | call f a => intro hp; simp [plain] at hp
  | add a b iha ihb =>
    intro hp
    simp only [plain, Bool.and_eq_true] at hp
    simp only [evalE, iha hp.1, ihb hp.2, js, Expr.refs, List.flatMap_append]
    cases js (fun n => (rd n).1) a <;> cases js (fun n => (rd n).1) b <;> rfl
  | cond c a b => intro hp; simp [plain] at hp

theorem js_congr {ρ ρ' : String → Val} : ∀ {e : Expr}, (∀ n ∈ e.refs, ρ' n = ρ n) →
    js ρ' e = js ρ e := by
  intro e
  induction e with
  | lit v => intro _; rfl
  | path r ks =>
    intro h
    cases ks with
    | nil => simp [js, h r (by simp [Expr.refs])]
    | cons k ks => rfl
  | call f a => intro _; rfl
  | add a b iha ihb =>
    intro h
    simp only [js, iha fun n hn => h n (by simp [Expr.refs, hn]),
      ihb fun n hn => h n (by simp [Expr.refs, hn])]
  | cond c a b => intro _; rfl

theorem not_coarse : ∀ {e : Expr}, plain e = true → e.coarse = false := by
  intro e
  induction e with
  | lit v => intro _; rfl
  | path r ks => intro h; cases ks <;> simp_all [plain, Expr.coarse]
  | call f a => intro h; simp [plain] at h
  | add a b iha ihb =>
    intro h
    simp only [plain, Bool.and_eq_true] at h
    simp [Expr.coarse, iha h.1, ihb h.2]
  | cond c a b => intro h; simp [plain] at h

/-- No component of the fragment names the undefined source of a class. -/
def Fine (g : Cfg) : Prop := g.classSource = true

theorem top_val (hc : Fine g) (s : Snap) (n : String) : (g.top s n).1 = (s.env n).1 := by
  have hc' : g.classSource = true := hc
  simp [Cfg.top, Cfg.noSource, hc']

theorem evalT_plain (hc : Fine g) (s : Snap) {e : Expr} (hp : plain e = true) :
    g.evalT s [] .text e = (js (fun n => (s.env n).1) e, e.refs.flatMap fun n => (g.top s n).2) := by
  have h : g.eval s [] e = (js (fun n => (s.env n).1) e, e.refs.flatMap fun n => (g.top s n).2) := by
    unfold Cfg.eval
    rw [eval_js hp]
    have : (fun n => (g.rd s [] n).1) = fun n => (s.env n).1 := funext (top_val hc s)
    rw [this]; rfl
  unfold Cfg.evalT Cfg.exprDeps
  simp [not_coarse hp, collReads, h]

/-! ## The template -/

theorem leaf_plain : ∀ {t : Tpl} {pos : List Nat} {d : Dom} {p : List Dir} {fs : List RFrame}
    {k : SvelteLegacy.Pkg91AnnexBLegacy04.Kind} {e : Expr} {l : Leaf}, plainTpl t = true → leafAt t pos [] d p = some (fs, k, e, l) →
    fs = [] ∧ k = .text ∧ plain e = true ∧ ∃ s ∈ sites t pos [], s.refs = e.refs ∧ s.scope = [] := by
  intro t
  induction t with
  | nil => intro pos d p fs k e l _ h; simp [leafAt] at h
  | text e0 nx ih =>
    intro pos d p fs k e l hp h
    simp only [plainTpl, Bool.and_eq_true] at hp
    cases d <;> simp only [leafAt, reduceCtorEq] at h
    split at h
    · cases h; exact ⟨rfl, rfl, hp.1, _, List.mem_cons_self .., rfl, rfl⟩
    · obtain ⟨h1, h2, h3, s, hs, h4⟩ := ih hp.2 h
      exact ⟨h1, h2, h3, s, List.mem_cons_of_mem _ hs, h4⟩
    · cases h
  | button ops nx ih =>
    intro pos d p fs k e l hp h
    simp only [plainTpl, Bool.and_eq_true] at hp
    cases d <;> simp only [leafAt, reduceCtorEq] at h
    split at h
    · obtain ⟨h1, h2, h3, s, hs, h4⟩ := ih hp.2 h
      exact ⟨h1, h2, h3, s, List.mem_append_right _ hs, h4⟩
    · cases h
  | elem e nx ih => intro pos d p fs k e' l hp h; simp [plainTpl] at hp
  | select r ks b nx _ _ => intro pos d p fs k e' l hp h; simp [plainTpl] at hp
  | each c x b nx _ _ => intro pos d p fs k e' l hp h; simp [plainTpl] at hp

theorem controls_plain : ∀ {t : Tpl} {pos : List Nat} {d : Dom} {x : List RFrame × List Op},
    plainTpl t = true → x ∈ controls t pos [] d → x.1 = [] ∧ ∀ o ∈ x.2, plainOp o = true := by
  intro t
  induction t with
  | nil => intro pos d x _ h; cases d <;> simp [controls] at h
  | text e0 nx ih =>
    intro pos d x hp h
    simp only [plainTpl, Bool.and_eq_true] at hp
    cases d <;> simp only [controls, List.not_mem_nil] at h
    exact ih hp.2 h
  | button ops nx ih =>
    intro pos d x hp h
    simp only [plainTpl, Bool.and_eq_true, List.all_eq_true] at hp
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, hp.1⟩
    · exact ih hp.2 h
  | elem e nx ih => intro pos d x hp h; simp [plainTpl] at hp
  | select r ks b nx _ _ => intro pos d x hp h; simp [plainTpl] at hp
  | each c x b nx _ _ => intro pos d x hp h; simp [plainTpl] at hp

/-! ## Handlers -/

theorem jsSet_val (cur : VV) (v : Val) : (LegacyFull.jsSet O false cur v).1 = v := by
  unfold LegacyFull.jsSet
  split
  · rename_i h
    by_cases hv : v = cur.1
    · exact hv.symm
    · simp [SvelteLegacy.legacyEquals, SvelteLegacy.safeEquals, O, hv] at h
  · rfl

theorem heval_js (hc : Fine g) {st : HState} (hl : st.loc = none) {e : Expr} (hp : plain e = true) :
    g.heval [] st e = js (fun n => (st.rs.env n).1) e := by
  unfold Cfg.heval
  rw [eval_js hp]
  have : (fun n => (g.hrd [] st n).1) = fun n => (st.rs.env n).1 := by
    funext n; unfold Cfg.hrd; rw [hl]; exact top_val hc _ n
  exact congrArg (js · e) this

/-- One assignment of a handler: nothing changes but the binding, and no signal other than a source;
    when it does not throw, the binding has the value that ECMAScript gives it. -/
theorem exec_assign (hc : Fine g) (callee : Nat → Val → HState → HState) {st : HState}
    (hl : st.loc = none) (x : String) {e : Expr} (hp : plain e = true) :
    let st' := g.execOp callee [] st (.assign x [] e)
    st'.loc = none ∧ st'.log = st.log ∧ (∀ n, n ≠ x → st'.rs.env n = st.rs.env n) ∧
      (st'.ok = true → st.ok = true ∧ (st'.rs.env x).1 = (js (fun n => (st.rs.env n).1) e).getD .undef) := by
  dsimp only
  unfold Cfg.execOp
  split
  · rename_i h; exact ⟨hl, rfl, fun _ _ => rfl, fun h' => by simp [h'] at h⟩
  · rename_i hok
    have hok' : st.ok = true := by simpa using hok
    dsimp only
    rw [heval_js hc hl hp]
    cases hv : js (fun n => (st.rs.env n).1) e with
    | none => exact ⟨hl, rfl, fun _ _ => rfl, fun h => by cases h⟩
    | some v =>
      simp only [hl, Option.map_none, Option.getD_none, findFrame]
      split
      · exact ⟨rfl, rfl, fun _ _ => rfl, fun h => by cases h⟩
      · refine ⟨?_, ?_, ?_, fun _ => ⟨hok', ?_⟩⟩
        · unfold Cfg.store; split <;> exact hl
        · unfold Cfg.store; split <;> rfl
        · intro n hn; rw [store_env, ite_eq_right hn]; rfl
        · rw [store_env, ite_eq_left rfl]
          split
          · exact jsSet_val _ _
          · rfl

theorem exec_ops (hc : Fine g) (callee : Nat → Val → HState → HState) : ∀ (ops : List Op)
    (st : HState), (∀ o ∈ ops, plainOp o = true) → st.loc = none →
    let st' := ops.foldl (g.execOp callee []) st
    st'.log = st.log ∧
      (∀ n, (∀ o ∈ ops, ∀ m, (o.site []).target ≠ some (n, m)) → st'.rs.env n = st.rs.env n) ∧
      (st'.ok = true → st.ok = true ∧
        (fun n => (st'.rs.env n).1) = jsRun (fun n => (st.rs.env n).1) ops)
  | [], st, _, _ => ⟨rfl, fun _ _ => rfl, fun h => ⟨h, rfl⟩⟩
  | o :: ops, st, hp, hl => by
    have ho := hp o (List.mem_cons_self ..)
    unfold plainOp at ho
    split at ho
    · rename_i x e
      obtain ⟨h1, h2, h3, h4⟩ := exec_assign hc callee hl x ho
      obtain ⟨i1, i2, i3⟩ := exec_ops hc callee ops _ (fun o h => hp o (List.mem_cons_of_mem _ h)) h1
      refine ⟨i1.trans h2, fun n hn => ?_, fun h => ?_⟩
      · refine (i2 n fun o h => hn o (List.mem_cons_of_mem _ h)).trans (h3 n fun hx => ?_)
        exact hn _ (List.mem_cons_self ..) false (by simp [Op.site, hx])
      · obtain ⟨j1, j2⟩ := i3 h
        obtain ⟨j3, j4⟩ := h4 j1
        refine ⟨j3, ?_⟩
        rw [List.foldl_cons, j2, jsRun]
        congr 1
        funext n
        by_cases hn : n = x
        · subst hn; simp only [↓reduceIte]; exact j4
        · simp only [hn, ↓reduceIte]; rw [h3 n hn]
    · cases ho

/-! ## The flush of the reactive statements -/

theorem flush_env (h : Heap) (st : RState VV) (n : String)
    (hn : ∀ s ∈ g.c.stmts, n ∉ s.reactiveRefs.targets) :
    (flush veq g.c.order (g.body h) st).env n = st.env n := by
  have hstep : ∀ (st : RState VV) (r : RStmt),
      (stepR veq g.c.order (g.body h) st r).env n = st.env n := by
    intro st r
    unfold stepR
    split
    · simp only [runEffect]
      split
      · rfl
      · rw [writes_env]
        intro w hw
        unfold Cfg.body at hw
        split at hw
        · rename_i x e hs
          simp only [List.mem_singleton] at hw
          have := hn _ (List.mem_of_getElem? hs)
          simp only [Stmt.reactiveRefs, List.mem_singleton] at this
          subst hw; exact fun hx => this hx.symm
        · rename_i x e hs
          simp only [List.mem_singleton] at hw
          have := hn _ (List.mem_of_getElem? hs)
          simp only [Stmt.reactiveRefs, List.mem_singleton] at this
          subst hw; exact fun hx => this hx.symm
        · simp at hw
    · rfl
  have hfold : ∀ (L : List RStmt) (st : RState VV),
      (L.foldl (stepR veq g.c.order (g.body h)) st).env n = st.env n := by
    intro L
    induction L with
    | nil => intro st; rfl
    | cons r L ih => intro st; rw [List.foldl_cons, ih, hstep]
  simp only [flush, pass]
  rw [hfold, hfold]

/-! ## Legacy mode -/

/-- The components on which the theorems speak: `flat`, as propositions. -/
structure Flat (k : Comp) : Prop where
  tpl : plainTpl k.tpl = true
  refs : ∀ s ∈ k.tplSites, ∀ n ∈ s.refs, known k n = true
  inst : ∀ n d, k.decl? n = some d → d.modScript = false ∧ d.kind ≠ .import_

theorem Flat.of {k : Comp} (h : flat k = true) : Flat k := by
  simp only [flat, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_, hd⟩, _⟩, ht⟩, hs⟩ := h
  refine ⟨ht, hs, fun n d hn => ?_⟩
  have := hd d (List.mem_of_find?_eq_some hn)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  refine ⟨this.1, fun hk => ?_⟩
  rcases this.2 with (h | h) | h <;> rw [hk] at h <;> cases h

/-- A binding of the template or of a reactive statement that is not reactive is never assigned. -/
theorem not_updated {k : Comp} (hf : Flat k) {n : String}
    (ht : k.inTemplate n = true ∨ k.inStatement n = true)
    (hk : known k n = true) (hr : k.reactive n = false) : k.updated n = false := by
  simp only [Comp.reactive, Bool.or_eq_false_iff] at hr
  obtain ⟨⟨⟨⟨hl, hp⟩, hi⟩, _⟩, _⟩ := hr
  cases hu : k.updated n
  · rfl
  · refine absurd ((isLegacyState_iff k n).mpr ?_) (by simp [hl])
    simp only [known, hi, Bool.or_false, Comp.declared, Option.isSome_iff_exists] at hk
    obtain ⟨d, hd⟩ := hk
    obtain ⟨h1, h2⟩ := hf.inst n d hd
    refine ⟨d, hd, h1, ?_, h2, .inl ⟨hu, ht⟩⟩
    simpa [Comp.isProp, Comp.inst, hd, h1] using hp

/-- Such a binding keeps its variable in the handler of every event. -/
theorem fire_env (hc : Fine g) (hf : Flat g.c) (m : MState) (ev : Event) {n : String}
    (ht : g.c.inTemplate n = true ∨ g.c.inStatement n = true) (hk : known g.c n = true)
    (hr : g.c.reactive n = false) : (g.fire m ev).rs.env n = m.rs.env n := by
  have hu := not_updated hf ht hk hr
  have hno := fun h => Bool.false_ne_true (hu.symm.trans ((updated_iff g.c n).mpr h))
  unfold Cfg.fire
  split
  · split
    · rename_i i _ fs ops hx
      have hmem := List.mem_of_getElem? hx
      obtain ⟨hfs, hops⟩ := controls_plain hf.tpl hmem
      dsimp only at hfs hops
      subst hfs
      refine (exec_ops hc _ ops m.start hops rfl).2.1 n fun o ho mb hs => ?_
      refine hno (.inl ⟨_, List.mem_append_left _ (controls_sites _ _ _ _ _ hmem o ho), n, mb, hs, ?_⟩)
      cases o <;> rfl
    · rfl
  · rename_i x v
    split
    · rename_i hx
      have : n ≠ x := by
        rintro rfl
        simp [Comp.reactive, hx] at hr
      rw [store_env, ite_eq_right this]; rfl
    · rfl

/-- Such a binding keeps its variable in every event. -/
theorem step_env (hc : Fine g) (hf : Flat g.c) (m : MState) (ev : Event) {n : String}
    (ht : g.c.inTemplate n = true) (hk : known g.c n = true) (hr : g.c.reactive n = false) :
    (g.step m ev).rs.env n = m.rs.env n := by
  have hu := not_updated hf (.inl ht) hk hr
  have hno := fun h => Bool.false_ne_true (hu.symm.trans ((updated_iff g.c n).mpr h))
  exact (flush_env _ _ _ fun s hs hx => hno (.inr ⟨s, hs, hx⟩)).trans
    (fire_env hc hf m ev (.inl ht) hk hr)

theorem mem_inTemplate {k : Comp} {s : Site} (hs : s ∈ k.tplSites) (hsc : s.scope = []) {n : String}
    (hn : n ∈ s.refs) : k.inTemplate n = true :=
  (inTemplate_iff k n).mpr ⟨s, hs, n, hn, by rw [hsc]; rfl⟩

theorem always_plain : ∀ {e : Expr}, plain e = true → e.always = e.refs := by
  intro e
  induction e with
  | lit v => intro _; rfl
  | path r ks => intro _; rfl
  | call f a => intro h; simp [plain] at h
  | add a b iha ihb =>
    intro h
    simp only [plain, Bool.and_eq_true] at h
    simp [Expr.always, Expr.refs, iha h.1, ihb h.2]
  | cond c a b => intro h; simp [plain] at h

/-- **Legacy mode: the DOM shows the current values** (conformance.profile.legacy,
    sec-legacy-template-expressions, sec-legacy-state). In every state that the program reaches by
    clicks and by new values of its props, every expression of the template shows the value that
    ECMAScript gives it for the current values of the bindings. -/
theorem legacy_current (hc : Fine g) (hf : Flat g.c) {m : MState} (hm : Reach g m) :
    ∀ (p : List Dir) (fs : List RFrame) (k : SvelteLegacy.Pkg91AnnexBLegacy04.Kind) (e : Expr) (l : Leaf),
      g.at m p = some (fs, k, e, l) → l.v = js (values m) e := by
  have key : ∀ (p : List Dir) (fs : List RFrame) (k : SvelteLegacy.Pkg91AnnexBLegacy04.Kind) (e : Expr) (l : Leaf),
      g.at m p = some (fs, k, e, l) → (l.v, l.deps) = g.evalT m.snap fs k e := by
    induction hm with
    | mount =>
      intro p fs k e l h
      rw [leafAt_mount g g.mount.snap g.c.tpl [0] [] p fs k e l h]; rfl
    | @step m ev hm ih =>
      intro p fs k e l h
      obtain ⟨hfs, hk, hp, s, hs, href, hsc⟩ := leaf_plain hf.tpl h
      subst hfs hk
      rcases step_at m ev p [] .text e l h with ⟨os, l0, h0, _, _, hl⟩ | ⟨_, hl⟩
      · split at hl
        · rw [hl]; rfl
        · rename_i hn
          subst hl
          obtain ⟨hos, _⟩ := leaf_plain hf.tpl h0
          subst hos
          have h1 := ih p [] .text e l h0
          rw [h1]
          have henv : ∀ n ∈ e.refs, (g.step m ev).rs.env n = m.rs.env n := by
            intro n hne
            have hns : n ∈ s.refs := href ▸ hne
            cases hr : g.c.reactive n
            · exact step_env hc hf m ev (mem_inTemplate hs hsc hns) (hf.refs s hs n hns) hr
            · have hd : Dep.src n ∈ l.deps := by
                have : l.deps = (g.evalT m.snap [] .text e).2 := congrArg Prod.snd h1
                rw [this]
                refine reads_dep _ [] _ _ _ hr ⟨n, ?_, rfl⟩
                rw [not_coarse hp, Bool.and_false, always_plain hp]
                exact hne
              have hv : ¬(m.rs.env n).2 ≠ ((g.step m ev).rs.env n).2 := fun hv =>
                hn (List.any_eq_true.mpr ⟨_, hd, by simp [Cfg.Changed, changedSig, veq, hv]⟩)
              exact ((((steps_fire (g := g) m ev).core.later n hr).trans
                (flush_later _ _ n)).eq_of_version (Decidable.not_not.mp hv)).symm
          rw [evalT_plain hc _ hp, evalT_plain hc _ hp]
          have ha : js (fun n => ((g.step m ev).snap.env n).1) e = js (fun n => (m.snap.env n).1) e :=
            js_congr fun n hn => congrArg Prod.fst (henv n hn)
          rw [ha]; rfl
      · rw [hl]; rfl
  intro p fs k e l h
  obtain ⟨hfs, hk, hp, _⟩ := leaf_plain hf.tpl h
  subst hfs hk
  have := key p [] .text e l h
  rw [evalT_plain hc _ hp] at this
  exact congrArg Prod.fst this

/-! ## The DOM as a list -/

/-- The DOM has the nodes of the template. -/
def Shape : Tpl → Dom → Prop
  | .nil, .nil => True
  | .text _ nx, .leaf _ nd => Shape nx nd
  | .button _ nx, .btn nd => Shape nx nd
  | _, _ => False

theorem shape_mount (s : Snap) : ∀ {t : Tpl} {pos : List Nat}, plainTpl t = true →
    Shape t (g.mountT s t pos []) := by
  intro t
  induction t with
  | nil => intro _ _; trivial
  | text e nx ih => intro pos h; simp only [plainTpl, Bool.and_eq_true] at h; exact ih h.2
  | button ops nx ih => intro pos h; simp only [plainTpl, Bool.and_eq_true] at h; exact ih h.2
  | elem e nx ih => intro pos h; simp [plainTpl] at h
  | select r ks b nx _ _ => intro pos h; simp [plainTpl] at h
  | each c x b nx _ _ => intro pos h; simp [plainTpl] at h

theorem shape_update (s : Snap) (chg : Dep → Bool) : ∀ {t : Tpl} {pos : List Nat} {d : Dom},
    Shape t d → Shape t (g.updateT s chg t pos [] [] d) := by
  intro t
  induction t with
  | nil => intro pos d h; cases d <;> simp_all [Shape, Cfg.updateT]
  | text e nx ih => intro pos d h; cases d <;> simp only [Shape] at h; exact ih h
  | button ops nx ih => intro pos d h; cases d <;> simp only [Shape] at h; exact ih h
  | elem e nx ih => intro pos d h; cases d <;> simp [Shape] at h
  | select r ks b nx _ _ => intro pos d h; cases d <;> simp [Shape] at h
  | each c x b nx _ _ => intro pos d h; cases d <;> simp [Shape] at h

theorem shape_reach (ht : plainTpl g.c.tpl = true) {m : MState} (hm : Reach g m) :
    Shape g.c.tpl m.dom := by
  induction hm with
  | mount => exact shape_mount _ ht
  | step ev _ ih => exact shape_update _ _ ih

theorem shown_eq (ρ : String → Val) : ∀ {t : Tpl} {pos : List Nat} {d : Dom}, Shape t d →
    (∀ p fs k e l, leafAt t pos [] d p = some (fs, k, e, l) → l.v = js ρ e) →
    shown d = (tags t).map (js ρ) := by
  intro t
  induction t with
  | nil => intro pos d h _; cases d <;> simp_all [Shape, shown, tags]
  | text e nx ih =>
    intro pos d h hl
    cases d <;> simp only [Shape] at h
    simp only [shown, tags, List.map_cons]
    rw [ih (pos := bump pos) h fun p fs k e' l h' => hl (.next :: p) fs k e' l h']
    exact congrArg (· :: _) (hl [] [] .text e _ rfl)
  | button ops nx ih =>
    intro pos d h hl
    cases d <;> simp only [Shape] at h
    simp only [shown, tags]
    exact ih (pos := bump pos) h fun p fs k e' l h' => hl (.next :: p) fs k e' l h'
  | elem e nx ih => intro pos d h; cases d <;> simp [Shape] at h
  | select r ks b nx _ _ => intro pos d h; cases d <;> simp [Shape] at h
  | each c x b nx _ _ => intro pos d h; cases d <;> simp [Shape] at h

/-- `legacy_current` for the whole DOM. -/
theorem legacy_shown (hc : Fine g) (hf : Flat g.c) {m : MState} (hm : Reach g m) :
    shown m.dom = (tags g.c.tpl).map (js (values m)) :=
  shown_eq (values m) (shape_reach hf.tpl hm) (legacy_current hc hf hm)

/-- **Legacy mode: the handler of a click** (sec-legacyassign): when it does not throw, it gives every
    binding the value that it has in ECMAScript, where the binding is a plain variable. This is the
    state before the flush of the reactive statements. -/
theorem click_fire (hc : Fine g) (hf : Flat g.c) (m : MState) {i : Nat}
    {fs : List RFrame} {ops : List Op} (hx : (controls g.c.tpl [0] [] m.dom)[i]? = some (fs, ops))
    (hok : (g.fire m (.click i)).ok = true) (n : String) :
    ((g.fire m (.click i)).rs.env n).1 = jsRun (values m) ops n := by
  obtain ⟨hfs, hops⟩ := controls_plain hf.tpl (List.mem_of_getElem? hx)
  dsimp only at hfs hops
  subst hfs
  have h2 : g.fire m (.click i) = ops.foldl (g.execOp (g.callProc depth) []) m.start := by
    simp only [Cfg.fire, hx, Cfg.handler]
  rw [h2] at hok ⊢
  exact congrFun ((exec_ops hc _ ops m.start hops rfl).2.2 hok).2 n

/-- **Legacy mode: a click runs the handler and updates the DOM** (conformance.profile.legacy,
    sec-legacyassign, sec-legacy-template-expressions). After a click on a button whose handler does
    not throw, every binding that no reactive statement assigns has the value that the handler
    gives it in ECMAScript, where it is a plain variable, and the DOM shows the values of the
    expressions for the bindings after the click. -/
theorem legacy_click (hc : Fine g) (hf : Flat g.c) {m : MState} (hm : Reach g m) {i : Nat}
    {fs : List RFrame} {ops : List Op} (hx : (controls g.c.tpl [0] [] m.dom)[i]? = some (fs, ops))
    (hok : (g.fire m (.click i)).ok = true) :
    (∀ n, (∀ s ∈ g.c.stmts, n ∉ s.reactiveRefs.targets) →
      values (g.step m (.click i)) n = jsRun (values m) ops n) ∧
    shown (g.step m (.click i)).dom = (tags g.c.tpl).map (js (values (g.step m (.click i)))) := by
  refine ⟨fun n hn => ?_, legacy_shown hc hf (.step _ hm)⟩
  have h1 : (g.step m (.click i)).rs.env n = (g.fire m (.click i)).rs.env n := flush_env _ _ _ hn
  exact (congrArg Prod.fst h1).trans (click_fire hc hf m hx hok n)

/-! ## Runes mode -/

/-- The program of runes mode: no reactive statement, no prop, and every binding a plain variable. -/
structure Variables (k : Comp) : Prop where
  tpl : plainTpl k.tpl = true
  stmts : k.stmts = []
  stores : k.stores = []
  vars : ∀ n d, k.decl? n = some d → d.modScript = true

theorem variables_not_reactive {k : Comp} (h : Variables k) (n : String) : k.reactive n = false := by
  have hi : ∀ p, k.inst n p = false := by
    intro p
    unfold Comp.inst
    cases hd : k.decl? n with
    | none => rfl
    | some d => simp [h.vars n d hd]
  have h1 : k.implicit n = false := by
    simp [Comp.implicit, SvelteLegacy.implicitDeclarations, Comp.lhs, h.stmts, SvelteLegacy.dedup]
  simp [Comp.reactive, isLegacyState, Comp.isProp, Comp.mutatedImport, hi, h1, Comp.isStore, h.stores]

/-- **Runes mode: assignments to plain variables update nothing** (conformance.profile.legacy, in
    contrast to `legacy_current`): the same declarations and handlers, compiled in runes mode, leave
    the DOM as it was after `mount`. -/
theorem runes_fixed (hc : Fine g) (hv : Variables g.c) {m : MState} (hm : Reach g m) :
    m.dom = g.mount.dom := by
  induction hm with
  | mount => rfl
  | @step m ev hm ih =>
    refine Eq.trans (no_update (reach_settled ?_ hm) ev (fun _ _ n _ => variables_not_reactive hv n) ?_).dom ih
    · intro x hx
      simp [Comp.rstmts, hv.stmts] at hx
    · unfold Cfg.fire
      split
      · split
        · rename_i i _ fs ops hx
          obtain ⟨hfs, hops⟩ := controls_plain hv.tpl (List.mem_of_getElem? hx)
          dsimp only at hfs hops
          subst hfs
          exact (exec_ops hc _ ops m.start hops rfl).1
        · rfl
      · rename_i x v
        split
        · unfold Cfg.store; split <;> rfl
        · rfl

end SvelteElements.Pkg00Front07
