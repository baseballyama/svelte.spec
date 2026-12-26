/-
  Annex D.12 (SvelteElements), package "00-front-07": what the reactive statements of a component of
  the fragment do in legacy mode (conformance.profile.legacy, sec-legacy-reactive-client).

  `legacy_shown` says that the DOM shows the current values of the bindings, and `legacy_click` what a
  handler gives the bindings that no reactive statement assigns. Both would hold for an implementation
  that never runs a reactive statement. Here:

  * `statements_mount`: after `mount`, the target of every `$: x = e` has the value of `e` in ECMAScript
    for the values of the bindings after `mount`;
  * `statements_step`: after an event the same holds for every statement with a dependency that the
    event (the handler, a new value of a prop, or an earlier statement of the flush) invalidated, and
    the target of every other statement keeps the value that the event gave it before the flush.

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg00Front07LegacyRun

namespace SvelteElements.Pkg00Front07

open SvelteLegacy (RState RStmt upd write stepR runEffect flush pass initial stmtOf LegacyFull.jsSet
  orderReactiveStatements Prereq order_good order_perm)
open SvelteLegacy.Pkg91AnnexBLegacy04
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val Heap O DKind Bind VV veq bump mem_dedup)

/-- The hypotheses about the reactive statements of a component of the fragment: OrderReactiveStatements
    succeeds (otherwise the component is rejected, legacy.reactive.cycle), no two statements assign the
    same binding, and no statement reads the binding that it assigns. -/
structure Ordered (k : Comp) : Prop where
  order : ∃ o, orderReactiveStatements k.rstmts = .ok o
  unique : ∀ (i j : Nat) (x : String) (e e' : Expr), k.stmts[i]? = some (.assign x e) →
    k.stmts[j]? = some (.assign x e') → i = j
  self : ∀ x e, Stmt.assign x e ∈ k.stmts → x ∉ e.refs

/-- The statement `$: x = e` at position `i`, as OrderReactiveStatements sees it. -/
abbrev rs (k : Comp) (i : Nat) (x : String) (e : Expr) : RStmt :=
  stmtOf i k.reactive (Stmt.assign x e).reactiveRefs

theorem flat_stmt {k : Comp} (h : flat k = true) {s : Stmt} (hs : s ∈ k.stmts) :
    ∃ x e, s = .assign x e ∧ plain e = true ∧ known k x = true ∧ ∀ n ∈ e.refs, known k n = true := by
  simp only [flat, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.2 s hs
  unfold plainStmt at this
  split at this
  · rename_i x e
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact ⟨x, e, rfl, this.1.1, this.1.2, this.2⟩
  · cases this

theorem inStatement_of {k : Comp} {x : String} {e : Expr} (hs : Stmt.assign x e ∈ k.stmts) {n : String}
    (hn : n = x ∨ n ∈ e.refs) : k.inStatement n = true := by
  simp only [Comp.inStatement, List.any_eq_true]
  refine ⟨_, hs, ?_⟩
  rcases hn with rfl | hn
  · exact ⟨(n, true), by simp [Stmt.reactiveRefs], by simp⟩
  · exact ⟨(n, false), by simp [Stmt.reactiveRefs, hn], by simp⟩

/-- The target of a reactive statement is reactive. -/
theorem target_reactive {k : Comp} (h : flat k = true) {x : String} {e : Expr}
    (hs : Stmt.assign x e ∈ k.stmts) : k.reactive x = true := by
  obtain ⟨x', e', he, _, hk, _⟩ := flat_stmt h hs
  cases he
  cases hr : k.reactive x
  · have := not_updated (Flat.of h) (.inr (inStatement_of hs (.inl rfl))) hk hr
    rw [(updated_iff k x).mpr (.inr ⟨_, hs, by simp [Stmt.reactiveRefs]⟩)] at this
    cases this
  · rfl

theorem mem_deps {k : Comp} {i : Nat} {x : String} {e : Expr} {n : String} :
    n ∈ (rs k i x e).deps ↔ n ∈ e.refs ∧ k.reactive n = true := by
  simp only [rs, stmtOf, Stmt.reactiveRefs, List.mem_filter, mem_dedup, List.mem_map, List.any_eq_true,
    List.mem_cons]
  constructor
  · rintro ⟨⟨⟨m, b⟩, ⟨_, hr⟩, rfl⟩, ⟨m', b'⟩, h | ⟨a, ha, h⟩, h'⟩
    · cases h; simp at h'
    · cases h
      simp only [Bool.not_false, Bool.and_true, beq_iff_eq] at h'
      subst h'
      exact ⟨ha, hr⟩
  · rintro ⟨hn, hr⟩
    exact ⟨⟨(n, false), ⟨.inr ⟨n, hn, rfl⟩, hr⟩, rfl⟩, (n, false), .inr ⟨n, hn, rfl⟩, by simp⟩

theorem mem_assigns {k : Comp} {i : Nat} {x : String} {e : Expr} {n : String} :
    n ∈ (rs k i x e).assigns ↔ n = x := by
  simp [rs, stmtOf, Stmt.reactiveRefs, mem_dedup]

theorem mem_rstmts {k : Comp} {i : Nat} {x : String} {e : Expr} (h : k.stmts[i]? = some (.assign x e)) :
    rs k i x e ∈ k.rstmts :=
  List.mem_map.mpr ⟨(.assign x e, i), List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩

theorem of_rstmts {k : Comp} (hf : flat k = true) {r : RStmt} (h : r ∈ k.rstmts) :
    ∃ i x e, k.stmts[i]? = some (.assign x e) ∧ r = rs k i x e := by
  obtain ⟨⟨s, i⟩, hm, rfl⟩ := List.mem_map.mp h
  have hm := List.mem_zipIdx_iff_getElem?.mp hm
  obtain ⟨x, e, rfl, _⟩ := flat_stmt hf (List.mem_of_getElem? hm)
  exact ⟨i, x, e, hm, rfl⟩

section
variable {g : Cfg}

theorem Ordered.uniqueAssigns (hf : flat g.c = true) (hS : Ordered g.c) : g.c.UniqueAssigns := by
  intro s1 h1 s2 _ n hd ha _
  obtain ⟨i, x, e, hi, rfl⟩ := of_rstmts hf h1
  have hx := hS.self x e (List.mem_of_getElem? hi)
  rw [mem_assigns] at ha
  subst ha
  exact absurd (mem_deps.mp hd).1 hx

theorem jsSet_same {cur : VV} {v : Val} (h : veq (LegacyFull.jsSet O false cur v) cur = true) :
    LegacyFull.jsSet O false cur v = cur := by
  have h : (LegacyFull.jsSet O false cur v).2 = cur.2 := by simpa [veq] using h
  exact ((later_jsSet cur v).eq_of_version h.symm).symm

/-- The run of `$: x = e`: `x` gets the value of `e`, and the statements that depend on `x` become dirty
    when the version of `x` changed. -/
theorem run_assign (hc : Fine g) (h : Heap) {i : Nat} {x : String} {e : Expr}
    (hi : g.c.stmts[i]? = some (.assign x e)) (hp : plain e = true) (hx : x ∉ e.refs) (st : RState VV)
    (hran : st.ran (rs g.c i x e) = false) :
    let r := rs g.c i x e
    let st' := runEffect veq g.c.order (g.body h) r st
    (st'.env x).1 = (js (fun n => (st'.env n).1) e).getD .undef ∧
    (∀ n, n ≠ x → st'.env n = st.env n) ∧
    (∀ s, st'.ran s = true → s = r ∨ st.ran s = true) ∧
    ((st'.env x = st.env x ∧ ∀ s, s ≠ r → st'.dirty s = st.dirty s) ∨
      ((st.env x).2 < (st'.env x).2 ∧ ∀ s, s ≠ r → s ∈ g.c.order →
        st'.dirty s = (st.dirty s || s.deps.contains x))) := by
  intro r st'
  have hev : (g.eval ⟨st.env, h⟩ [] e).1 = js (fun n => (st.env n).1) e := by
    have := congrArg Prod.fst (evalT_plain hc ⟨st.env, h⟩ hp)
    exact this
  have hb : g.body h r st.env =
      [(x, LegacyFull.jsSet O false (st.env x) ((js (fun n => (st.env n).1) e).getD .undef))] := by
    have hi' : g.c.stmts[r.id]? = some (.assign x e) := hi
    unfold Cfg.body
    rw [hi']
    dsimp only
    rw [hev]
  have hst : st' = write veq g.c.order { st with
      dirty := fun s => if s = r then false else st.dirty s,
      ran := fun s => if s = r then true else st.ran s,
      trace := st.trace ++ [(r, st.env)] }
      (x, LegacyFull.jsSet O false (st.env x) ((js (fun n => (st.env n).1) e).getD .undef)) := by
    show runEffect veq g.c.order (g.body h) r st = _
    unfold runEffect
    dsimp only
    rw [hran, hb]
    rfl
  generalize hv : (js (fun n => (st.env n).1) e).getD .undef = v at hst
  have henv : ∀ n, st'.env n = if n = x then LegacyFull.jsSet O false (st.env x) v else st.env n := by
    intro n
    rw [hst]
    unfold write
    dsimp only
    split
    · rename_i hq
      split
      · rename_i hn; subst hn; exact (jsSet_same hq).symm
      · rfl
    · rfl
  have hne : ∀ n, n ≠ x → st'.env n = st.env n := fun n hn => by rw [henv, ite_eq_right hn]
  refine ⟨?_, hne, ?_, ?_⟩
  · rw [js_congr (ρ := fun n => (st.env n).1) (ρ' := fun n => (st'.env n).1)
      fun n hn => congrArg Prod.fst (hne n fun h => hx (h ▸ hn)), hv, henv, ite_eq_left rfl]
    exact jsSet_val _ _
  · intro s hs
    rw [hst, SvelteLegacy.write_ran] at hs
    dsimp only at hs
    split at hs
    · rename_i h; exact .inl h
    · exact .inr hs
  · cases hq : veq (LegacyFull.jsSet O false (st.env x) v) (st.env x) with
    | true =>
      refine .inl ⟨by rw [henv, ite_eq_left rfl]; exact jsSet_same hq, fun s hs => ?_⟩
      rw [hst]; unfold write; dsimp only
      rw [hq]; exact ite_eq_right hs
    | false =>
      refine .inr ⟨?_, fun s hs ho => ?_⟩
      · rw [henv, ite_eq_left rfl]
        rcases later_jsSet (st.env x) v with h | h
        · exact h
        · rw [← h] at hq; simp [veq] at hq
      · rw [hst]; unfold write; dsimp only
        rw [hq]
        simp [hs, ho]

/-- The state of `$: x = e` when the flush has visited it: it ran, because one of its dependencies was
    invalidated since `ρ` (or `M`: the first flush), or it did not and nothing that it reads changed. -/
def Done (M : Prop) (ρ : String → VV) (st0 : RState VV) (E : String → VV) (r : RStmt) (x : String)
    (e : Expr) : Prop :=
  ((E x).1 = (js (fun n => (E n).1) e).getD .undef ∧ (M ∨ ∃ n ∈ e.refs, (ρ n).2 < (E n).2)) ∨
    (E x = st0.env x ∧ st0.dirty r = false ∧ ∀ n ∈ e.refs, E n = ρ n)

/-- The state of `$: x = e` before the flush visits it. -/
def Pend (M : Prop) (ρ : String → VV) (st0 st : RState VV) (r : RStmt) (e : Expr) : Prop :=
  (st.dirty r = true ∧ (M ∨ ∃ n ∈ e.refs, (ρ n).2 < (st.env n).2)) ∨
    (st.dirty r = false ∧ st0.dirty r = false ∧ ∀ n ∈ e.refs, st.env n = ρ n)

theorem pass_done (hc : Fine g) (hf : flat g.c = true) (hS : Ordered g.c) (h : Heap) (M : Prop)
    (ρ : String → VV) (st0 : RState VV) : ∀ (q p : List RStmt) (st : RState VV), g.c.order = p ++ q →
    (∀ r, st.ran r = true → r ∈ p) →
    (∀ i x e, g.c.stmts[i]? = some (.assign x e) → rs g.c i x e ∈ p →
      Done M ρ st0 st.env (rs g.c i x e) x e) →
    (∀ i x e, g.c.stmts[i]? = some (.assign x e) → rs g.c i x e ∈ q →
      st.env x = st0.env x ∧ Pend M ρ st0 st (rs g.c i x e) e) →
    ∀ i x e, g.c.stmts[i]? = some (.assign x e) → rs g.c i x e ∈ g.c.order →
      Done M ρ st0 (q.foldl (stepR veq g.c.order (g.body h)) st).env (rs g.c i x e) x e := by
  obtain ⟨o, ho⟩ := hS.order
  have heo : g.c.order = o := by unfold Comp.order; rw [ho]
  have hg := (order_good ho).1
  have hnd := hg.nodup
  have hmem := (order_perm ho).2
  intro q
  induction q with
  | nil =>
    intro p st he _ hd _ i x e hi hr
    rw [he, List.append_nil] at hr
    exact hd i x e hi hr
  | cons r q ih =>
    intro p st he hran hd hq
    have hoe : o = p ++ r :: q := heo.symm.trans he
    have hro : r ∈ o := by rw [hoe]; simp
    obtain ⟨i, x, e, hi, rfl⟩ := of_rstmts hf ((hmem r).mp hro)
    have hie := List.mem_of_getElem? hi
    have hself := hS.self x e hie
    obtain ⟨_, _, hxe, hpl, _⟩ := flat_stmt hf hie
    cases hxe
    have hnd' := List.nodup_append.1 (hoe ▸ hnd)
    have hrp : rs g.c i x e ∉ p := fun hp => hnd'.2.2 _ hp _ (by simp) rfl
    have hrq : rs g.c i x e ∉ q := (List.nodup_cons.1 hnd'.2.1).1
    have hranr : st.ran (rs g.c i x e) = false := by
      cases h : st.ran (rs g.c i x e)
      · rfl
      · exact absurd (hran _ h) hrp
    -- another statement has another target
    have hother : ∀ {j y e'}, g.c.stmts[j]? = some (.assign y e') → rs g.c j y e' ≠ rs g.c i x e →
        y ≠ x := by
      intro j y e' hj hne hyx
      subst hyx
      have := hS.unique j i y e' e hj hi
      subst this
      rw [hi] at hj; cases hj
      exact hne rfl
    -- no statement that was visited reads `x`
    have hread : ∀ {j y e'}, g.c.stmts[j]? = some (.assign y e') → rs g.c j y e' ∈ p → x ∉ e'.refs := by
      intro j y e' hj hjp hxe
      have hself' := hS.self y e' (List.mem_of_getElem? hj)
      refine hrp (hg.prefix_closed hoe _ hjp _ ⟨x, mem_deps.mpr ⟨hxe, target_reactive hf hie⟩,
        ?_, (hmem _).mp hro, mem_assigns.mpr rfl⟩)
      rw [mem_assigns]
      rintro rfl
      exact hself' hxe
    obtain ⟨hx0, hP⟩ := hq i x e hi (by simp)
    rw [List.foldl_cons]
    refine ih (p ++ [rs g.c i x e]) _ (by rw [he]; simp) ?_ ?_ ?_
    · intro s hs
      unfold stepR at hs
      split at hs
      · rcases (run_assign hc h hi hpl hself st hranr).2.2.1 s hs with rfl | hs
        · simp
        · exact List.mem_append_left _ (hran s hs)
      · exact List.mem_append_left _ (hran s hs)
    · intro j y e' hj hjp
      rcases hP with ⟨hdr, hM⟩ | ⟨hdr, hd0, href⟩
      · obtain ⟨h1, h2, _, _⟩ := run_assign hc h hi hpl hself st hranr
        unfold stepR
        rw [ite_eq_left hdr]
        rcases List.mem_append.mp hjp with hjp | hjp
        · have hyx := hother hj fun h => hrp (h ▸ hjp)
          have hxe := hread hj hjp
          have hsame : ∀ n ∈ e'.refs, (runEffect veq g.c.order (g.body h) (rs g.c i x e) st).env n =
              st.env n := fun n hn => h2 n fun hnx => hxe (hnx ▸ hn)
          rcases hd j y e' hj hjp with ⟨hv, hM'⟩ | ⟨hv, h0, href⟩
          · refine .inl ⟨?_, hM'.imp_right ?_⟩
            · rw [h2 y hyx, hv, js_congr fun n hn => congrArg Prod.fst (hsame n hn)]
            · rintro ⟨n, hn, hl⟩; exact ⟨n, hn, by rw [hsame n hn]; exact hl⟩
          · exact .inr ⟨(h2 y hyx).trans hv, h0, fun n hn => (hsame n hn).trans (href n hn)⟩
        · have hjr := List.mem_singleton.mp hjp
          have hij : j = i := congrArg RStmt.id hjr
          subst hij
          rw [hi] at hj; cases hj
          refine .inl ⟨h1, hM.imp_right ?_⟩
          rintro ⟨n, hn, hl⟩
          exact ⟨n, hn, by rw [h2 n fun hnx => hself (hnx ▸ hn)]; exact hl⟩
      · unfold stepR
        rw [ite_eq_right (by rw [hdr]; exact Bool.false_ne_true)]
        rcases List.mem_append.mp hjp with hjp | hjp
        · exact hd j y e' hj hjp
        · have hjr := List.mem_singleton.mp hjp
          have hij : j = i := congrArg RStmt.id hjr
          subst hij
          rw [hi] at hj; cases hj
          exact .inr ⟨hx0, hd0, href⟩
    · intro j y e' hj hjq
      obtain ⟨hy0, hPj⟩ := hq j y e' hj (List.mem_cons_of_mem _ hjq)
      rcases hP with ⟨hdr, _⟩ | ⟨hdr, _⟩
      · obtain ⟨_, h2, _, h4⟩ := run_assign hc h hi hpl hself st hranr
        unfold stepR
        rw [ite_eq_left hdr]
        have hne : rs g.c j y e' ≠ rs g.c i x e := fun h => hrq (h ▸ hjq)
        refine ⟨(h2 y (hother hj hne)).trans hy0, ?_⟩
        rcases h4 with ⟨hsx, hds⟩ | ⟨hlt, hds⟩
        · have henv : ∀ n, (runEffect veq g.c.order (g.body h) (rs g.c i x e) st).env n = st.env n := by
            intro n
            by_cases hn : n = x
            · rw [hn]; exact hsx
            · exact h2 n hn
          unfold Pend
          rw [hds _ hne]
          simp only [henv]
          exact hPj
        · have hself' := hS.self y e' (List.mem_of_getElem? hj)
          have hds := hds _ hne (by rw [he]; simp [hjq])
          have hle : ∀ n, (st.env n).2 ≤
              ((runEffect veq g.c.order (g.body h) (rs g.c i x e) st).env n).2 := by
            intro n
            by_cases hn : n = x
            · rw [hn]; exact Nat.le_of_lt hlt
            · rw [h2 n hn]; exact Nat.le_refl _
          rcases hPj with ⟨hdj, hM⟩ | ⟨hdj, h0, href⟩
          · refine .inl ⟨by rw [hds, hdj]; rfl, hM.imp_right ?_⟩
            rintro ⟨n, hn, hl⟩; exact ⟨n, hn, Nat.lt_of_lt_of_le hl (hle n)⟩
          · by_cases hxe : x ∈ e'.refs
            · refine .inl ⟨?_, .inr ⟨x, hxe, by rw [← href x hxe]; exact hlt⟩⟩
              rw [hds, List.contains_iff_mem.mpr (mem_deps.mpr ⟨hxe, target_reactive hf hie⟩)]
              exact Bool.or_true _
            · refine .inr ⟨?_, h0, fun n hn => (h2 n fun hnx => hxe (hnx ▸ hn)).trans (href n hn)⟩
              rw [hds, hdj]
              cases hct : (rs g.c j y e').deps.contains x
              · rfl
              · exact absurd (mem_deps.mp (List.contains_iff_mem.mp hct)).1 hxe
      · unfold stepR
        rw [ite_eq_right (by rw [hdr]; exact Bool.false_ne_true)]
        exact ⟨hy0, hPj⟩

/-- A flush: `pass_done` for the first pass, and the second pass changes nothing. -/
theorem flush_done (hc : Fine g) (hf : flat g.c = true) (hS : Ordered g.c) (h : Heap) (M : Prop)
    (ρ : String → VV) (st0 : RState VV) (hran : ∀ r, st0.ran r = false)
    (hd : ∀ r, st0.dirty r = true → r ∈ g.c.order)
    (hP : ∀ i x e, g.c.stmts[i]? = some (.assign x e) → Pend M ρ st0 st0 (rs g.c i x e) e)
    {i : Nat} {x : String} {e : Expr} (hi : g.c.stmts[i]? = some (.assign x e)) :
    Done M ρ st0 (flush veq g.c.order (g.body h) st0).env (rs g.c i x e) x e := by
  obtain ⟨o, ho⟩ := hS.order
  have heo : g.c.order = o := by unfold Comp.order; rw [ho]
  have hw : ∀ r ∈ g.c.rstmts, ∀ env w, w ∈ g.body h r env → w.1 ∈ r.assigns := by
    intro r hr env w hw
    obtain ⟨i, x, e, hi, rfl⟩ := of_rstmts hf hr
    unfold Cfg.body at hw
    have hi' : g.c.stmts[(rs g.c i x e).id]? = some (.assign x e) := hi
    rw [hi'] at hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact mem_assigns.mpr rfl
  have h1 := pass1_ran (by rw [heo, ho]) hw (Ordered.uniqueAssigns hf hS) g.c.order [] st0 (by simp)
    (fun r hr => by rw [hran r] at hr; cases hr) (fun r hr => ⟨hd r hr, Or.inl (hd r hr)⟩)
  have h2 := (SvelteLegacy.pass2_spec veq g.c.order (g.body h) g.c.order _ h1).2.1
  have hE : (flush veq g.c.order (g.body h) st0).env =
      (g.c.order.foldl (stepR veq g.c.order (g.body h)) st0).env := h2
  rw [hE]
  exact pass_done hc hf hS h M ρ st0 g.c.order [] st0 (by simp)
    (fun r hr => by rw [hran r] at hr; cases hr) (fun _ _ _ _ hr => by cases hr)
    (fun i x e hi _ => ⟨rfl, hP i x e hi⟩) i x e hi (by
      rw [heo]; exact ((order_perm ho).2 _).mpr (mem_rstmts hi))

/-- **The initial run of the reactive statements** (conformance.profile.legacy,
    legacy.reactive.initial-run): after `mount`, the target of `$: x = e` has the value of `e` in
    ECMAScript for the values of the bindings after `mount`, whatever the source order of the statements
    is. -/
theorem statements_mount (hc : Fine g) (hf : flat g.c = true) (hS : Ordered g.c) {x : String} {e : Expr}
    (hs : Stmt.assign x e ∈ g.c.stmts) :
    values g.mount x = (js (values g.mount) e).getD .undef := by
  obtain ⟨o, ho⟩ := hS.order
  have heo : g.c.order = o := by unfold Comp.order; rw [ho]
  have hin : ∀ {i x e}, g.c.stmts[i]? = some (.assign x e) →
      (initial g.c.order g.c.env0).dirty (rs g.c i x e) = true := fun hi =>
    decide_eq_true (by rw [heo]; exact ((order_perm ho).2 _).mpr (mem_rstmts hi))
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
  rcases flush_done hc hf hS g.c.heap True g.c.env0 (initial g.c.order g.c.env0) (fun _ => rfl)
    (fun r h => of_decide_eq_true h) (fun i x e hi => .inl ⟨hin hi, .inl trivial⟩) hi with
    ⟨h, _⟩ | ⟨_, h, _⟩
  · exact h
  · rw [hin hi] at h; cases h

/-! ## Events -/

/-- Every statement with a dependency that differs from its value in `ρ` is dirty. -/
def Marked (g : Cfg) (ρ : String → VV) (st : HState) : Prop :=
  ∀ r ∈ g.c.order, ∀ n ∈ r.deps, g.c.reactive n = true → st.rs.env n ≠ ρ n → st.rs.dirty r = true

theorem store_marked {ρ : String → VV} {st : HState} (h : Marked g ρ st) (x : String) (v : Val) :
    Marked g ρ (g.store st x v) := by
  intro r hr n hn hre hne
  unfold Cfg.store at hne ⊢
  split at hne
  · rename_i hx
    rw [ite_eq_left hx]
    dsimp only at hne ⊢
    unfold write at hne ⊢
    dsimp only at hne ⊢
    split at hne
    · rename_i hq; rw [ite_eq_left hq]; exact h r hr n hn hre hne
    · rename_i hq
      rw [ite_eq_right hq]
      dsimp only at hne ⊢
      by_cases hnx : n = x
      · subst hnx; simp [hr, hn]
      · rw [show upd st.rs.env x _ n = st.rs.env n from ite_eq_right hnx] at hne
        rw [h r hr n hn hre hne]; rfl
  · rename_i hx
    rw [ite_eq_right hx]
    dsimp only at hne ⊢
    have hnx : n ≠ x := by rintro rfl; exact hx hre
    rw [show upd st.rs.env x _ n = st.rs.env n from ite_eq_right hnx] at hne
    exact h r hr n hn hre hne

theorem exec_marked (hc : Fine g) (callee : Nat → Val → HState → HState) {ρ : String → VV} :
    ∀ (ops : List Op) (st : HState), (∀ o ∈ ops, plainOp o = true) → st.loc = none →
      Marked g ρ st → Marked g ρ (ops.foldl (g.execOp callee []) st)
  | [], _, _, _, h => h
  | o :: ops, st, hp, hl, h => by
    have ho := hp o (List.mem_cons_self ..)
    unfold plainOp at ho
    split at ho
    · rename_i x e
      refine exec_marked hc callee ops _ (fun o h => hp o (List.mem_cons_of_mem _ h))
        (exec_assign hc callee hl x ho).1 ?_
      unfold Cfg.execOp
      split
      · exact h
      · dsimp only
        split
        · exact h
        · simp only [hl, Option.map_none, Option.getD_none, findFrame]
          split
          · exact h
          · exact store_marked (st := st.note _ _ _) h x _
    · cases ho

theorem fire_marked (hc : Fine g) (hf : Flat g.c) (m : MState) (ev : Event) :
    Marked g m.rs.env (g.fire m ev) := by
  have h0 : Marked g m.rs.env m.start := fun _ _ n _ _ h => absurd rfl h
  unfold Cfg.fire
  split
  · split
    · rename_i i _ fs ops hx
      obtain ⟨hfs, hops⟩ := controls_plain hf.tpl (List.mem_of_getElem? hx)
      dsimp only at hfs hops
      subst hfs
      exact exec_marked hc _ ops _ hops rfl h0
    · exact h0
  · split
    · exact store_marked (st := m.start.note _ _ _) h0 _ _
    · exact h0

/-- **The reactive statements after an event** (conformance.profile.legacy, legacy.reactive.rerun,
    legacy.reactive.dependencies). Let `$: x = e` be a statement and let an event happen in a reachable
    state.

    * When a binding that `e` reads was invalidated, by the event itself or by another statement of the
      same flush, then `x` has the value of `e` in ECMAScript for the values of the bindings after the
      flush.
    * Otherwise the statement did not run: `x` has the value that the event gave it before the flush. -/
theorem statements_step (hc : Fine g) (hf : flat g.c = true) (hS : Ordered g.c) {m : MState}
    (hm : Reach g m) (ev : Event) {x : String} {e : Expr} (hs : Stmt.assign x e ∈ g.c.stmts) :
    ((∃ n ∈ e.refs, g.Invalidated m ev n) →
      values (g.step m ev) x = (js (values (g.step m ev)) e).getD .undef) ∧
    ((∀ n ∈ e.refs, ¬g.Invalidated m ev n) →
      (g.step m ev).rs.env x = (g.fire m ev).rs.env x) := by
  have hF := Flat.of hf
  have hcl := reach_clean (Ordered.uniqueAssigns hf hS) hm
  have hcore := (steps_fire (g := g) m ev).core
  have hran : ∀ r, (g.fire m ev).rs.ran r = false := by
    intro r; rw [hcore.ran]; exact (hcl r).1
  have hdirty : ∀ r, (g.fire m ev).rs.dirty r = true → r ∈ g.c.order ∧
      ∃ n ∈ r.deps, (m.rs.env n).2 < ((g.fire m ev).rs.env n).2 := by
    intro r hr
    rcases hcore.dirty r hr with h | h
    · have := (hcl r).2; simp only [MState.start] at h; rw [this] at h; cases h
    · exact h
  obtain ⟨o, ho⟩ := hS.order
  have heo : g.c.order = o := by unfold Comp.order; rw [ho]
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
  have key := flush_done hc hf hS (g.fire m ev).heap False m.rs.env (g.fire m ev).rs hran
    (fun r hr => (hdirty r hr).1) (fun j y e' hj => by
      have hj' := List.mem_of_getElem? hj
      have hself := hS.self y e' hj'
      cases hd : (g.fire m ev).rs.dirty (rs g.c j y e') with
      | true =>
        obtain ⟨n, hn, hl⟩ := (hdirty _ hd).2
        exact .inl ⟨hd, .inr ⟨n, (mem_deps.mp hn).1, hl⟩⟩
      | false =>
        refine .inr ⟨hd, hd, fun n hn => ?_⟩
        cases hr : g.c.reactive n with
        | false =>
          obtain ⟨_, _, he, _, _, hk⟩ := flat_stmt hf hj'
          cases he
          exact fire_env hc hF m ev (.inr (inStatement_of hj' (.inr hn))) (hk n hn) hr
        | true =>
          apply Classical.byContradiction
          intro hne
          have := fire_marked hc hF m ev _ (by
            rw [heo]; exact ((order_perm ho).2 _).mpr (mem_rstmts hj)) n
            (mem_deps.mpr ⟨hn, hr⟩) hr hne
          rw [hd] at this; cases this) hi
  have hE : (flush veq g.c.order (g.body (g.fire m ev).heap) (g.fire m ev).rs).env =
      (g.step m ev).rs.env := rfl
  rw [hE] at key
  rcases key with ⟨hv, h | ⟨n, hn, hl⟩⟩ | ⟨hv, _, href⟩
  · exact h.elim
  · exact ⟨fun _ => hv, fun h => absurd hl (h n hn)⟩
  · refine ⟨fun ⟨n, hn, hl⟩ => ?_, fun _ => hv⟩
    unfold Cfg.Invalidated at hl
    rw [href n hn] at hl
    exact absurd hl (Nat.lt_irrefl _)

/-- A binding that has another value after an event was invalidated: so the first case of
    `statements_step` holds whenever the value of a binding that the statement reads changed. -/
theorem invalidated_of_changed (hc : Fine g) (hf : flat g.c = true) (m : MState) (ev : Event)
    {x : String} {e : Expr} (hs : Stmt.assign x e ∈ g.c.stmts) {n : String} (hn : n ∈ e.refs)
    (h : values (g.step m ev) n ≠ values m n) : g.Invalidated m ev n := by
  obtain ⟨_, _, he, _, _, hk⟩ := flat_stmt hf hs
  cases he
  have hin := inStatement_of hs (.inr hn)
  cases hr : g.c.reactive n with
  | false =>
    have hu := not_updated (Flat.of hf) (.inr hin) (hk n hn) hr
    have hno := fun h => Bool.false_ne_true (hu.symm.trans ((updated_iff g.c n).mpr h))
    have h1 : (g.step m ev).rs.env n = (g.fire m ev).rs.env n :=
      flush_env _ _ _ fun s hs hx => hno (.inr ⟨s, hs, hx⟩)
    exact absurd (congrArg Prod.fst (h1.trans (fire_env hc (Flat.of hf) m ev (.inr hin) (hk n hn) hr))) h
  | true =>
    rcases ((steps_fire (g := g) m ev).core.later n hr).trans (flush_later _ _ n) with hl | he
    · exact hl
    · exact absurd (congrArg Prod.fst he.symm) h

end

end SvelteElements.Pkg00Front07
