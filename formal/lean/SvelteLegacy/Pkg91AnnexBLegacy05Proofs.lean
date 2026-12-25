/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-05): the theorems that state the requirements of
  sec-legacy-each-item-assignment and legacy.props.each-item on the functions that
  `svelte-model legacy-each-item` runs (`Cfg.mount`, `Cfg.step` with `specCfg`).
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy05Run

namespace SvelteLegacy.Pkg91AnnexBLegacy05

open SvelteCore

/-! ## The iterations of a control and the static scopes -/

theorem scopeOf_cons (f : RFrame) (fs : List RFrame) : scopeOf (f :: fs) = f.sf :: scopeOf fs := rfl

/-- Every assignment that an event on a control can make is a site of the template, in the scope of
    the iterations around the control (sec-islegacystate: the analysis sees every assignment). -/
theorem controls_site (v : Val) : ∀ (t : Tpl) (pos : List Nat) (fs : List RFrame) (d : Dom) (x),
    x ∈ controls t pos fs d → ∀ o ∈ x.2.ops v, opSite (scopeOf x.1) o ∈ sites t pos (scopeOf fs)
  | .nil, _, _, _, x, hx => by simp [controls] at hx
  | .text e nx, pos, fs, d, x, hx => by
    cases d <;> simp only [controls, List.not_mem_nil] at hx
    intro o ho
    simp only [sites, List.mem_cons]
    exact Or.inr (controls_site v nx _ _ _ x hx o ho)
  | .button ops nx, pos, fs, d, x, hx => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_cons] at hx
    intro o ho
    simp only [sites, List.mem_append, List.mem_map]
    rcases hx with rfl | hx
    · exact Or.inl ⟨o, ho, rfl⟩
    · exact Or.inr (controls_site v nx _ _ _ x hx o ho)
  | .input r ks nx, pos, fs, d, x, hx => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_cons] at hx
    intro o ho
    simp only [sites, List.mem_cons]
    rcases hx with rfl | hx
    · simp only [Ctl.ops, List.mem_singleton] at ho
      subst ho
      exact Or.inl rfl
    · exact Or.inr (controls_site v nx _ _ _ x hx o ho)
  | .each e p q b nx, pos, fs, d, x, hx => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_append, List.mem_flatMap] at hx
    intro o ho
    simp only [sites, List.mem_cons, List.mem_append]
    rcases hx with ⟨y, _, hx⟩ | hx
    · exact Or.inr (Or.inl (controls_site v b _ _ _ x hx o ho))
    · exact Or.inr (Or.inr (controls_site v nx _ _ _ x hx o ho))

/-- Every iteration around a control is one of an each block of the template, with the static scope
    of that block. -/
theorem controls_block : ∀ (t : Tpl) (pos : List Nat) (fs : List RFrame) (d : Dom) (x),
    x ∈ controls t pos fs d → ∀ f outer, (f :: outer) <:+ x.1 →
      (f :: outer) <:+ fs ∨ (f.sf, scopeOf outer) ∈ blocks t pos (scopeOf fs)
  | .nil, _, _, _, x, hx => by simp [controls] at hx
  | .text e nx, pos, fs, d, x, hx => by
    cases d <;> simp only [controls, List.not_mem_nil] at hx
    exact controls_block nx _ _ _ x hx
  | .button ops nx, pos, fs, d, x, hx => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_cons] at hx
    rcases hx with rfl | hx
    · intro f outer h; exact Or.inl h
    · exact controls_block nx _ _ _ x hx
  | .input r ks nx, pos, fs, d, x, hx => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_cons] at hx
    rcases hx with rfl | hx
    · intro f outer h; exact Or.inl h
    · exact controls_block nx _ _ _ x hx
  | .each e p q b nx, pos, fs, d, x, hx => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_append, List.mem_flatMap] at hx
    intro f outer hs
    simp only [blocks, List.mem_cons, List.mem_append]
    rcases hx with ⟨y, _, hx⟩ | hx
    · rcases controls_block b _ _ _ x hx f outer hs with h | h
      · rcases List.suffix_cons_iff.mp h with h' | h'
        · simp only [List.cons.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact Or.inr (Or.inl rfl)
        · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases controls_block nx _ _ _ x hx f outer hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))

/-- The iteration that an assignment writes through is the one of the innermost block whose
    pattern declares the root of the target (sec-resolvebinding). -/
theorem findFrame_spec : ∀ (fs : List RFrame) (n : String) {f : RFrame} {outer : List RFrame}
    {p : Acc}, findFrame fs n = some (f, outer, p) →
      (f :: outer) <:+ fs ∧ resolve (scopeOf fs) n = .ctx f.sf.pos n ∧
        f.sf.pat.lookup n = some p
  | [], _, _, _, _, h => by simp [findFrame] at h
  | g :: fs, n, f, outer, p, h => by
    simp only [findFrame] at h
    split at h
    · rename_i q hq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨List.suffix_refl _, ?_, hq⟩
      simp [scopeOf, resolve, SFrame.declares, hq]
    · rename_i hq
      obtain ⟨h1, h2, h3⟩ := findFrame_spec fs n h
      refine ⟨h1.trans (List.suffix_cons _ _), ?_, h3⟩
      simpa [scopeOf, resolve, SFrame.declares, hq] using h2

/-! ## The bindings of the collection are held in sources -/

/-- Whether the instance binding `n` is a variable of the component: declared with `let`, `const`
    or `var` (a prop included), or implicitly declared by a reactive statement; not a function, a
    class or an import (sec-islegacystate step 4). -/
def Comp.variable (c : Comp) (n : String) : Bool :=
  c.kindOf n == some .let_ || c.kindOf n == some .const_ || c.kindOf n == some .var_ ||
    c.implicit n || c.isProp n

theorem reactive_of_eachState (c : Comp) (n : String) (hv : c.variable n = true)
    (hs : c.eachState n = true) : (specCfg c).reactive n = true := by
  unfold Cfg.reactive specCfg isLegacyState
  simp only [Comp.variable] at hv
  cases hp : c.isProp n
  · cases hi : c.implicit n
    · simp only [hp, hi, Bool.or_false] at hv
      have hd : c.declared n = true := by
        unfold Comp.declared
        unfold Comp.kindOf at hv
        cases h : c.decl? n
        · simp [h] at hv
        · rfl
      have hni : (c.kindOf n != some .import_) = true := by
        cases hk : c.kindOf n with
        | none => rfl
        | some k => cases k <;> simp_all
      simp [hd, hv, hs, hp, hi, hni]
    · simp
  · simp

/-- A binding held in a source is a binding of the component. -/
theorem reactive_known (c : Comp) (n : String) (h : (specCfg c).reactive n = true) :
    c.known n = true := by
  unfold Comp.known
  simp only [Cfg.reactive, specCfg, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · simp only [isLegacyState, Bool.and_eq_true] at h
    simp [h.1.1.1.1]
  · simp [h]
  · unfold Comp.isProp at h
    unfold Comp.declared
    cases hd : c.decl? n
    · simp [hd] at h
    · simp

/-- **The collection of a changed item is legacy state** (sec-islegacystate step 4,
    legacy.state.each-item). When the template has a control whose handler or `bind:value` assigns
    a context binding of a block (or a member of one), every variable that the collection
    expression of the block references is held in a source; when it assigns a member, so is every
    variable of EachCollectionBindings of the block. -/
theorem item_target_reactive (c : Comp) (d : Dom) {fs : List RFrame} {ctl : Ctl}
    (hc : (fs, ctl) ∈ controls c.tpl [0] [] d) (v : Val) (o : Op) (ho : o ∈ ctl.ops v)
    {f : RFrame} {outer : List RFrame} {p : Acc}
    (hf : findFrame fs o.root = some (f, outer, p)) (n : String) (hv : c.variable n = true)
    (hn : (n ∈ f.sf.coll.refs ∧ resolve (scopeOf outer) n = .inst n) ∨
      (o.keys ≠ [] ∧ .inst n ∈ c.eachCollectionBindings f.sf (scopeOf outer))) :
    (specCfg c).reactive n = true := by
  apply reactive_of_eachState c n hv
  obtain ⟨hs, hr, _⟩ := findFrame_spec fs o.root hf
  have hsite : opSite (scopeOf fs) o ∈ c.sites := controls_site v c.tpl [0] [] d _ hc o ho
  have hblock : (f.sf, scopeOf outer) ∈ c.blocks := by
    rcases controls_block c.tpl [0] [] d _ hc f outer hs with h | h
    · simp at h
    · exact h
  unfold Comp.eachState
  refine List.any_eq_true.mpr ⟨_, hblock, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨List.any_eq_true.mpr ⟨_, hsite, by simp [opSite, hr]⟩, ?_⟩
    exact List.any_eq_true.mpr ⟨n, h1, by simp [h2]⟩
  · refine Or.inr ⟨List.any_eq_true.mpr ⟨_, hsite, ?_⟩, by simpa using h2⟩
    simp [opSite, hr, h1]

/-! ## Statements -/

/-- A statement depends on every binding that its expression references
    (sec-legacy-reactive-dependencies). -/
theorem rstmt_dep (c : Comp) (s : Stmt) (i : Nat) (n : String) (hk : c.known n = true)
    (hn : n ∈ s.expr.refs) : n ∈ (c.rstmt s i).deps := by
  have h : (n, false) ∈ s.reactiveRefs.refs := by
    cases s <;> simp only [Stmt.expr] at hn <;> simp [Stmt.reactiveRefs, hn]
  unfold Comp.rstmt stmtOf
  simp only [List.mem_filter, mem_dedup, List.mem_map]
  exact ⟨⟨(n, false), ⟨h, hk⟩, rfl⟩, List.any_eq_true.mpr ⟨(n, false), h, by simp⟩⟩

theorem rstmt_mem (c : Comp) (s : Stmt) (i : Nat) (h : c.stmts[i]? = some s) :
    c.rstmt s i ∈ c.rstmts := by
  unfold Comp.rstmts
  refine List.mem_map.mpr ⟨(s, i), ?_, rfl⟩
  exact List.mk_mem_zipIdx_iff_getElem?.mpr h

/-! ## Reachable states -/

/-- The states of an instance: after the mount, and after each event. -/
inductive Reach (g : Cfg) : MState → Prop where
  | mount : Reach g g.mount
  | step {m : MState} (k : Nat) (v : Val) : Reach g m → Reach g (g.step m k v)

theorem reach_ran (g : Cfg) {m : MState} (h : Reach g m) : ∀ r, m.rs.ran r = false := by
  induction h with
  | mount => intro r; rfl
  | step k v _ ih =>
    unfold Cfg.step
    split
    · exact ih
    · intro r; rfl

/-! ## What an event updates -/

/-- **Everything that depends on the binding `n` is updated** between the states `m` and `m'`
    (legacy.state.each-item): its source is invalidated; every reactive statement whose expression
    references `n` runs; and every text and input of the template whose expression references `n`,
    or a context binding of an each block over a collection that depends on `n`, shows the current
    value of its expression. -/
structure Updated (g : Cfg) (m m' : MState) (n : String) : Prop where
  source : changed m.rs.env m'.rs.env n = true
  statements : ∀ i s, g.c.stmts[i]? = some s → n ∈ s.expr.refs →
    ∃ T, m'.rs.trace = m.rs.trace ++ T ∧ ∃ x ∈ T, x.1.id = i
  texts : ∀ gs e v, (gs, e, v) ∈ leaves g.c.tpl [0] [] m'.dom →
    (∃ x ∈ e.refs, DependsOn n gs x) → v = evalT (g.rho m'.rs.env) m'.heap gs e

/-- An event on a control during which nothing throws, seen at one of the assignments of its
    handler (or at the assignment of its `bind:value`), which goes through the context binding of a
    block: `st` is the state just before the assignment `o`, `f` the iteration of the block that
    declares the root of its target, and `outer` the iterations around that block. -/
structure ItemEvent (c : Comp) (m : MState) (k : Nat) (v : Val) (o : Op) (st : HState)
    (f : RFrame) (outer : List RFrame) : Prop where
  /-- The compiler accepts the statements (sec-orderreactivestatements). -/
  compiles : ∃ ord, orderReactiveStatements c.rstmts = .ok ord
  reach : Reach (specCfg c) m
  noThrow : ((specCfg c).step m k v).ok = true
  event : ∃ fs ctl pre post p, (controls c.tpl [0] [] m.dom)[k]? = some (fs, ctl) ∧
    ctl.ops v = pre ++ o :: post ∧ st = (specCfg c).handler m fs pre ∧
    findFrame fs o.root = some (f, outer, p)

section
variable {c : Comp} {m : MState} {k : Nat} {v : Val} {o : Op} {st : HState} {f : RFrame}
  {outer : List RFrame}

/-- **The general theorem** (sec-legacyeachitemassign step 3): every binding of `itemBindings` that
    is held in a source and holds an object is updated by the event. -/
theorem item_event_updates (H : ItemEvent c m k v o st f outer) (n : String)
    (hn : .inst n ∈ c.itemBindings (scopeOf (f :: outer)))
    (hr : (specCfg c).reactive n = true) (ho : isObj (st.rs.env n).1 = true) :
    Updated (specCfg c) m ((specCfg c).step m k v) n := by
  obtain ⟨⟨ord, hord⟩, hreach, hnt, fs, ctl, pre, post, p, hk, hops, hst, hf⟩ := H
  have horder : c.order = ord := by simp [Comp.order, hord]
  let g := specCfg c
  let a := g.handler m fs (ctl.ops v)
  have hstep : g.step m k v = g.settle m a := by
    simp only [Cfg.step]
    show (match (controls c.tpl [0] [] m.dom)[k]? with
      | none => m | some (fs, ctl) => g.settle m (g.handler m fs (ctl.ops v))) = _
    rw [hk]
  change Updated g m (g.step m k v) n
  change (g.step m k v).ok = true at hnt
  rw [hstep] at hnt ⊢
  have haok : a.ok = true := by
    simp only [Cfg.settle, Bool.and_eq_true] at hnt
    exact hnt.1.1
  let s0 : HState := { rs := m.rs, heap := m.heap, cinv := [], ok := true }
  have ha : a = post.foldl (g.execOp fs) (g.execOp fs st o) := by
    show (ctl.ops v).foldl (g.execOp fs) s0 = _
    rw [hops, List.foldl_append, List.foldl_cons, hst]
    rfl
  obtain ⟨p1, p2, p3, p4, _⟩ := ops_mono g fs pre s0
  obtain ⟨q1, q2, q3, q4, q5⟩ := ops_mono g fs post (g.execOp fs st o)
  rw [← ha] at q1 q2 q3 q4 q5
  obtain ⟨e1, e2, e3, e4, e5⟩ := execOp_mono g fs st o
  have hst' : st = pre.foldl (g.execOp fs) s0 := hst
  rw [← hst'] at p1 p2 p3 p4
  have hok' := q5 haok
  obtain ⟨_, _, i3, i4⟩ := execOp_item g fs st o (e5 hok') hf hok'
  have hlive : g.live st.rs.env n = true := by
    show (g.reactive n && isObj (st.rs.env n).1) = true
    rw [show g.reactive n = true from hr, ho]; rfl
  have hch : ((g.execOp fs st o).rs.env n).2 ≠ (st.rs.env n).2 := by
    have := (i3 n).mpr ⟨hn, hlive⟩
    simp only [changed, veq, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq] at this
    exact fun e => this e.symm
  let rs := flush veq g.c.order (g.body a.heap) a.rs
  have hsrc : changed m.rs.env rs.env n = true := by
    have h1 : (m.rs.env n).2 ≤ (st.rs.env n).2 := p1 n
    have h2 := e1 n
    have h3 := q1 n
    have h4 : (a.rs.env n).2 ≤ (rs.env n).2 := flush_mono g a.heap a.rs n
    simp only [changed, veq, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    omega
  refine ⟨hsrc, ?_, ?_⟩
  · intro i s hs hsn
    have hmem : c.rstmt s i ∈ g.c.order := by
      show c.rstmt s i ∈ c.order
      rw [horder]
      exact ((order_perm hord).2 _).mpr (rstmt_mem c s i hs)
    have hdep := rstmt_dep c s i n (reactive_known c n hr) hsn
    have hd : a.rs.dirty (c.rstmt s i) = true :=
      q2 _ ((i4 _).mpr (Or.inr ⟨hmem, n, hdep, hn, hlive⟩))
    have hran : a.rs.ran (c.rstmt s i) = false := by
      rw [q3, e3, p3]; exact reach_ran g hreach _
    obtain ⟨T, h1, h2⟩ := flush_runs veq g.c.order (g.body a.heap) _ a.rs hmem hd hran
    refine ⟨T, ?_, ?_⟩
    · show rs.trace = _
      rw [show rs.trace = a.rs.trace ++ T from h1, q4, e4, p4]
    · obtain ⟨x, hx, he⟩ := List.mem_map.mp h2
      exact ⟨x, hx, by rw [he]; rfl⟩
  · intro gs e w hx hd
    exact update_fresh (g.rho rs.env) a.heap (changed m.rs.env rs.env) a.cinv g.c.tpl [0] m.dom n
      hsrc gs e w hx hd

/-- **An invalidated item is updated** between two states (legacy.state.each-item-assign for the
    context bindings of enclosing blocks): every text and input inside the iteration that had the
    identity `π`, whose expression references a context binding of that iteration, or one of a
    block inside it over a collection that depends on it, shows the current value. -/
def ItemUpdated (g : Cfg) (m' : MState) (π : List (List Nat × Nat)) : Prop :=
  ∀ gs e v, (gs, e, v) ∈ leaves g.c.tpl [0] [] m'.dom →
    (∃ x ∈ e.refs, DependsOnItem π gs x) → v = evalT (g.rho m'.rs.env) m'.heap gs e

theorem resolve_ctx : ∀ (fs : List RFrame) (x n : String) (pos : List Nat),
    resolve (scopeOf fs) x = .ctx pos n →
      ∃ f outer, (f :: outer) <:+ fs ∧ f.sf.pos = pos ∧ f.sf.declares n = true ∧ x = n
  | [], x, n, pos, h => by simp [scopeOf, resolve] at h
  | f :: fs, x, n, pos, h => by
    simp only [scopeOf, List.map_cons, resolve] at h
    split at h
    · rename_i hd
      simp only [Bind.ctx.injEq] at h
      exact ⟨f, fs, List.suffix_refl _, h.1, h.2 ▸ hd, h.2⟩
    · obtain ⟨a, b, h1, h2⟩ := resolve_ctx fs x n pos h
      exact ⟨a, b, h1.trans (List.suffix_cons _ _), h2⟩

/-- A context binding of EachCollectionBindings is one of a block around the block, referenced by
    the collection expression itself: only implicitly declared bindings are followed. -/
theorem ctx_direct (c : Comp) (a : Bind) (pos : List Nat) (n : String)
    (h : Follows c.follow a (.ctx pos n)) : a = .ctx pos n := by
  cases h with
  | refl => rfl
  | tail _ hc =>
    rename_i b _
    cases b <;> simp only [Comp.follow] at hc
    · split at hc
      · simp at hc
      · simp at hc
    · simp at hc

/-- **Step 3 for context bindings** (sec-legacyeachitemassign). When a binding declared by a block
    is an element of `itemBindings`, that block is one around the item, and the item of its current
    iteration is updated. -/
theorem item_event_context (H : ItemEvent c m k v o st f outer) (pos : List Nat) (n : String)
    (hn : .ctx pos n ∈ c.itemBindings (scopeOf (f :: outer))) :
    ∃ f' outer', (f' :: outer') <:+ outer ∧ f'.sf.pos = pos ∧ f'.sf.declares n = true ∧
      ItemUpdated (specCfg c) ((specCfg c).step m k v) (ipath (f' :: outer')) := by
  obtain ⟨f', outer', hs, hpos, hdec⟩ : ∃ f' outer', (f' :: outer') <:+ outer ∧
      f'.sf.pos = pos ∧ f'.sf.declares n = true := by
    obtain ⟨sf, sc, hsuf, hmem⟩ := (mem_itemBindings_iff c _ _).mp hn
    obtain ⟨a, ha, hfol⟩ := (mem_eachCollectionBindings_iff c _ _ _).mp hmem
    rw [ctx_direct c a pos n hfol] at ha
    simp only [Comp.direct, List.mem_filter, List.mem_map] at ha
    obtain ⟨⟨x, _, hx⟩, _⟩ := ha
    have hsc : sc <:+ scopeOf outer := by
      rcases List.suffix_cons_iff.mp hsuf with h | h
      · simp only [List.cons.injEq] at h
        rw [h.2]; exact List.suffix_refl _
      · exact (List.suffix_cons _ _).trans h
    obtain ⟨pre, hpre⟩ := hsc
    obtain ⟨l1, l2, hl, _, h2⟩ := List.map_eq_append_iff.mp hpre.symm
    rw [← h2] at hx
    obtain ⟨f', outer', h1, h3, h4, _⟩ := resolve_ctx l2 x n pos hx
    exact ⟨f', outer', h1.trans ⟨l1, hl.symm⟩, h3, h4⟩
  refine ⟨f', outer', hs, hpos, hdec, ?_⟩
  obtain ⟨_, _, hnt, fs, ctl, pre, post, p, hk, hops, hst, hf⟩ := H
  let g := specCfg c
  let a := g.handler m fs (ctl.ops v)
  have hstep : g.step m k v = g.settle m a := by
    simp only [Cfg.step]
    show (match (controls c.tpl [0] [] m.dom)[k]? with
      | none => m | some (fs, ctl) => g.settle m (g.handler m fs (ctl.ops v))) = _
    rw [hk]
  change (g.step m k v).ok = true at hnt
  change ItemUpdated g (g.step m k v) _
  rw [hstep] at hnt ⊢
  have haok : a.ok = true := by
    simp only [Cfg.settle, Bool.and_eq_true] at hnt
    exact hnt.1.1
  have ha : a = post.foldl (g.execOp fs) (g.execOp fs st o) := by
    show (ctl.ops v).foldl (g.execOp fs) _ = _
    rw [hops, List.foldl_append, List.foldl_cons, hst]
    rfl
  rw [ha] at haok
  have hok' := (ops_mono g fs post _).2.2.2.2 haok
  have hok := (execOp_mono g fs st o).2.2.2.2 hok'
  have hin := execOp_item_cinv g fs st o hok hf hok' pos n hn
  have hpok : PosOk fs :=
    controls_pos c.tpl [0] [] m.dom _ (List.mem_of_getElem? hk) (by simp) List.Pairwise.nil
  have hsfs : (f' :: outer') <:+ fs :=
    hs.trans ((List.suffix_cons _ _).trans (findFrame_spec fs o.root hf).1)
  rw [← hpos, ipathAt_suffix fs hpok hsfs] at hin
  have hin' : ipath (f' :: outer') ∈ a.cinv := by
    rw [ha]; exact ops_cinv g fs _ post _ hin
  intro gs e w hx hd
  exact update_fresh_item _ a.heap _ a.cinv g.c.tpl [0] m.dom _ hin' gs e w hx hd

/-- Whether a reactive statement of the component assigns `n`. -/
def Comp.assigned (c : Comp) (n : String) : Prop :=
  ∃ s ∈ c.stmts, ∃ e, s = .assign n e ∨ s = .block n e

theorem body_assigned (g : Cfg) (h : Heap) (r : RStmt) (env : String → VV) :
    ∀ w ∈ g.body h r env, g.c.assigned w.1 := by
  intro w hw
  unfold Cfg.body at hw
  split at hw
  · rename_i x e hs
    simp only [List.mem_singleton] at hw; subst hw
    exact ⟨_, List.mem_of_getElem? hs, e, Or.inl rfl⟩
  · rename_i x e hs
    simp only [List.mem_singleton] at hw; subst hw
    exact ⟨_, List.mem_of_getElem? hs, e, Or.inr rfl⟩
  · simp at hw

/-- Between events, a statement is dirty only if a statement assigns one of its dependencies. -/
theorem reach_dirty (g : Cfg) {m : MState} (h : Reach g m) :
    ∀ r, m.rs.dirty r = true → ∃ d ∈ r.deps, g.c.assigned d := by
  induction h with
  | mount =>
    refine (flush_only veq g.c.order _ g.c.assigned (body_assigned g _) _ ?_).2.2
    intro r hr
    exact Or.inl (by simpa [initial] using hr)
  | step k v _ ih =>
    unfold Cfg.step
    split
    · exact ih
    · refine (flush_only veq g.c.order _ g.c.assigned (body_assigned g _) _ ?_).2.2
      intro r hr
      rcases ops_dirty g _ r _ _ hr with h | h
      · exact Or.inr (ih r h)
      · exact Or.inl h

/-- **Nothing else is updated** (sec-legacyeachitemassign step 3, the converse of
    `item_event_updates`). When the event makes one assignment, through an item, then after the
    flush every binding that is neither one of `itemBindings` nor assigned by a reactive statement
    has its old value and is not invalidated, and only the statements ran that depend on a binding
    of `itemBindings` or on one that a statement assigns. -/
theorem item_event_only (H : ItemEvent c m k v o st f outer)
    (hone : ∀ x, (controls c.tpl [0] [] m.dom)[k]? = some x → x.2.ops v = [o]) :
    (∀ n, ¬ c.assigned n → .inst n ∉ c.itemBindings (scopeOf (f :: outer)) →
      ((specCfg c).step m k v).rs.env n = m.rs.env n) ∧
    ∃ T, ((specCfg c).step m k v).rs.trace = m.rs.trace ++ T ∧
      ∀ x ∈ T, ∃ d ∈ x.1.deps,
        c.assigned d ∨ .inst d ∈ c.itemBindings (scopeOf (f :: outer)) := by
  obtain ⟨_, hreach, hnt, fs, ctl, pre, post, p, hk, hops, hst, hf⟩ := H
  let g := specCfg c
  let s0 : HState := { rs := m.rs, heap := m.heap, cinv := [], ok := true }
  let a := g.execOp fs s0 o
  have hstep : g.step m k v = g.settle m a := by
    simp only [Cfg.step]
    show (match (controls c.tpl [0] [] m.dom)[k]? with
      | none => m | some (fs, ctl) => g.settle m (g.handler m fs (ctl.ops v))) = _
    rw [hk]
    show g.settle m (g.handler m fs (ctl.ops v)) = _
    rw [hone _ hk]
    rfl
  change (g.step m k v).ok = true at hnt
  change (∀ n, _ → _ → (g.step m k v).rs.env n = _) ∧ ∃ T, (g.step m k v).rs.trace = _ ∧ _
  rw [hstep] at hnt ⊢
  have haok : a.ok = true := by
    simp only [Cfg.settle, Bool.and_eq_true] at hnt
    exact hnt.1.1
  obtain ⟨_, i2, i3, i4⟩ := execOp_item g fs s0 o rfl hf haok
  obtain ⟨_, _, _, e4, _⟩ := execOp_mono g fs s0 o
  obtain ⟨j1, ⟨T, j2, j3⟩, _⟩ := flush_only veq g.c.order (g.body a.heap) c.assigned
    (body_assigned g _) a.rs (fun r hr => by
      rcases (i4 r).mp hr with h | h
      · exact Or.inr (reach_dirty g hreach r h)
      · exact Or.inl h.1)
  refine ⟨fun n hna hni => ?_, T, ?_, fun x hx => ?_⟩
  · refine (j1 n hna).trans ?_
    have : ¬ changed m.rs.env a.rs.env n = true := by
      intro h; exact hni ((i3 n).mp h).1
    simp only [changed, veq, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      Decidable.not_not] at this
    exact Prod.ext (i2 n) this.symm
  · show (flush veq g.c.order (g.body a.heap) a.rs).trace = _
    rw [j2]; exact congrArg (· ++ T) e4
  · rcases j3 x hx with h | ⟨d, hd, h⟩
    · rcases (i4 _).mp h with h | ⟨_, d, hd, h, _⟩
      · obtain ⟨d, hd, h⟩ := reach_dirty g hreach _ h
        exact ⟨d, hd, Or.inl h⟩
      · exact ⟨d, hd, Or.inr h⟩
    · exact ⟨d, hd, Or.inl h⟩

/-! ## The requirements -/

/-- The object and the key that an assignment to an item writes: the member expression
    `collection[i]`, then the path `p` of the context pattern, then the member expression of the
    target, split into the object and its last key (sec-legacyeachitemassign step 2). -/
def WritesTo (st : HState) (f : RFrame) (p : Acc) (keys : List String) (r : Nat) (key : String) : Prop :=
  ∃ ini, toString f.it.idx :: (p.keys ++ keys) = ini ++ [key] ∧
    walk st.heap f.it.coll ini = some (.ref r)

/-- **Assigning an item writes the element** (legacy.state.each-item-assign, first half). An
    assignment (or a `bind:value`) through a context binding, during which nothing throws, writes
    the assigned value to the element of the collection, or to the property of the element, that
    the binding stands for, and to no other property of any object. The value of a
    compound assignment is computed from the value of the binding, with its default value
    (`Op.old`). -/
theorem each_item_writes (g : Cfg) (fs : List RFrame) (st : HState) (o : Op) (hok : st.ok = true)
    {p : Acc} (hf : findFrame fs o.root = some (f, outer, p))
    (hok' : (g.execOp fs st o).ok = true) :
    ∃ r key, WritesTo st f p o.keys r key ∧
      (g.execOp fs st o).heap.get r key = o.rhs.eval (o.old p (st.heap.get r key)) ∧
      ∀ r' k', ¬ (r' = r ∧ k' = key) → (g.execOp fs st o).heap.get r' k' = st.heap.get r' k' := by
  obtain ⟨⟨r, key, ini, h1, h2, h3, h4⟩, _⟩ := execOp_item g fs st o hok hf hok'
  exact ⟨r, key, ⟨ini, h1, h2⟩, h3, h4⟩

/-- **Assigning an identifier context writes the element itself** (legacy.state.each-item-assign,
    step 1 of sec-legacyeachitemassign: Set(collection, ToString(i), value, true)). For
    `{#each collection as x}`, assigning `x` in iteration `i` sets the property `i` of the array. -/
theorem each_item_writes_element (g : Cfg) (fs : List RFrame) (st : HState) (o : Op)
    (hok : st.ok = true) (hkeys : o.keys = []) (hf : findFrame fs o.root = some (f, outer, ⟨[], none⟩))
    (hok' : (g.execOp fs st o).ok = true) :
    ∃ r, f.it.coll = .ref r ∧ (g.execOp fs st o).heap.get r (toString f.it.idx) =
      o.rhs.eval (st.heap.get r (toString f.it.idx)) := by
  obtain ⟨r, key, ⟨ini, h1, h2⟩, h3, _⟩ := each_item_writes g fs st o hok hf hok'
  have hold : ∀ v, o.old ⟨[], none⟩ v = v := by
    intro v; cases v <;> simp [Op.old, Acc.fill]
  rw [hold] at h3
  rw [hkeys] at h1
  cases ini with
  | nil =>
    simp only [List.append_nil, List.nil_append, List.cons.injEq, and_true] at h1
    subst h1
    simp only [walk, Option.some.injEq] at h2
    exact ⟨r, h2, h3⟩
  | cons a t => simp at h1

/-- **Assigning an item invalidates EachCollectionBindings** (legacy.state.each-item-assign, second
    half). Every element of EachCollectionBindings of the block that is held in a source and holds
    an object is updated, for an assignment, a mutation or a `bind:value`. (`execOp_item` is the
    converse: the assignment invalidates no other source than those of the block and of its
    enclosing blocks.) -/
theorem each_item_assign (H : ItemEvent c m k v o st f outer) (n : String)
    (hn : .inst n ∈ c.eachCollectionBindings f.sf (scopeOf outer))
    (hr : (specCfg c).reactive n = true) (ho : isObj (st.rs.env n).1 = true) :
    Updated (specCfg c) m ((specCfg c).step m k v) n :=
  item_event_updates H n (List.mem_append_left _ hn) hr ho

/-- **The context bindings of EachCollectionBindings** (legacy.state.each-item-assign). When the
    collection expression of the block references a context binding `n` of a block around it (as
    `g.items` does), the item of the current iteration of that block is updated: every text that
    references it, inside or outside the inner block, shows the current value. -/
theorem each_item_assign_context (H : ItemEvent c m k v o st f outer) (pos : List Nat) (n : String)
    (hn : .ctx pos n ∈ c.eachCollectionBindings f.sf (scopeOf outer)) :
    ∃ f' outer', (f' :: outer') <:+ outer ∧ f'.sf.pos = pos ∧ f'.sf.declares n = true ∧
      ItemUpdated (specCfg c) ((specCfg c).step m k v) (ipath (f' :: outer')) :=
  item_event_context H pos n (List.mem_append_left _ hn)

/-- The control of an event is one of the DOM, and its assignment one of the control. -/
theorem ItemEvent.reactive (H : ItemEvent c m k v o st f outer) (n : String)
    (hv : c.variable n = true)
    (hn : (n ∈ f.sf.coll.refs ∧ resolve (scopeOf outer) n = .inst n) ∨
      (o.keys ≠ [] ∧ .inst n ∈ c.eachCollectionBindings f.sf (scopeOf outer))) :
    (specCfg c).reactive n = true := by
  obtain ⟨_, _, _, fs, ctl, pre, post, p, hk, hops, _, hf⟩ := H
  exact item_target_reactive c m.dom (List.mem_of_getElem? hk) v o (by rw [hops]; simp) hf n hv hn

/-- A variable is not a function declaration, unless it is a prop, which is not one either. -/
theorem variable_direct (c : Comp) (f : SFrame) (sc : List SFrame) (n : String)
    (hv : c.kindOf n ≠ some .func) (hn : n ∈ f.coll.refs) (hr : resolve sc n = .inst n) :
    .inst n ∈ c.eachCollectionBindings f sc := by
  refine (mem_eachCollectionBindings_iff c f sc _).mpr ⟨.inst n, ?_, .refl _⟩
  simp only [Comp.direct, List.mem_filter, List.mem_map]
  exact ⟨⟨n, hn, hr⟩, by simpa [Comp.isFunc] using hv⟩

/-- **Mutating an item updates what depends on the collection** (legacy.state.each-item). For
    every variable of the component that the collection expression references (and that no block
    around shadows), an assignment through the item updates everything that depends on the
    variable. That the variable is held in a source is not assumed: it follows from the
    classification of IsLegacyState (`item_target_reactive`). -/
theorem each_item_mutate (H : ItemEvent c m k v o st f outer) (n : String)
    (hv : c.variable n = true) (hfn : c.kindOf n ≠ some .func)
    (hn : n ∈ f.sf.coll.refs) (hres : resolve (scopeOf outer) n = .inst n)
    (ho : isObj (st.rs.env n).1 = true) :
    Updated (specCfg c) m ((specCfg c).step m k v) n :=
  each_item_assign H n (variable_direct c f.sf _ n hfn hn hres)
    (H.reactive n hv (Or.inl ⟨hn, hres⟩)) ho

/-- **Implicitly declared collections are followed** (legacy.state.each-item-transitive). When the
    collection expression references `x`, and `n` is reached from `x` through dependencies of the
    statements that assign implicitly declared bindings (`Follows`), mutating a member of an item
    updates everything that depends on `n`. -/
theorem each_item_transitive (H : ItemEvent c m k v o st f outer) (hmut : o.keys ≠ [])
    (x n : String) (hfn : c.kindOf x ≠ some .func) (hx : x ∈ f.sf.coll.refs)
    (hres : resolve (scopeOf outer) x = .inst x) (hfol : Follows c.follow (.inst x) (.inst n))
    (hv : c.variable n = true) (ho : isObj (st.rs.env n).1 = true) :
    Updated (specCfg c) m ((specCfg c).step m k v) n := by
  have hn : .inst n ∈ c.eachCollectionBindings f.sf (scopeOf outer) := by
    refine (mem_eachCollectionBindings_iff c _ _ _).mpr ⟨.inst x, ?_, hfol⟩
    simp only [Comp.direct, List.mem_filter, List.mem_map]
    exact ⟨⟨x, hx, hres⟩, by simpa [Comp.isFunc] using hfn⟩
  exact each_item_assign H n hn (H.reactive n hv (Or.inr ⟨hmut, hn⟩)) ho

/-- One step of `Follows`: the dependencies of the last statement `$: x = e` that assigns an
    implicitly declared `x` (step 2.c of sec-eachcollectionbindings). -/
theorem follows_dep (c : Comp) (x n : String) (hi : c.implicit x = true) (hd : n ∈ c.lastDeps x) :
    Follows c.follow (.inst x) (.inst n) := by
  refine .tail (.refl _) ?_
  simp only [Comp.follow, hi, ↓reduceIte, List.mem_map]
  exact ⟨n, hd, rfl⟩

/-- **A collection declared with `let` is not followed** (legacy.state.each-item-transitive, second
    sentence). When the collection is `x.k1...` with `x` declared by the instance script, and the
    block is not inside another, an assignment through an item changes no other binding than `x`,
    whatever the reactive statements that assign `x` depend on, and makes dirty only statements
    that depend on `x`. -/
theorem each_item_let_not_followed (g : Cfg) (fs : List RFrame) (st : HState) (o : Op)
    (hok : st.ok = true) {p : Acc} (hf : findFrame fs o.root = some (f, [], p))
    (hok' : (g.execOp fs st o).ok = true) (x : String) (ks : List String)
    (hcoll : f.sf.coll = .path x ks) (hd : g.c.declared x = true) :
    (∀ n, n ≠ x → (g.execOp fs st o).rs.env n = st.rs.env n) ∧
    (∀ r, x ∉ r.deps → (g.execOp fs st o).rs.dirty r = st.rs.dirty r) := by
  obtain ⟨_, h2, h3, h4⟩ := execOp_item g fs st o hok hf hok'
  have hset : ∀ n, .inst n ∈ g.c.itemBindings (scopeOf [f]) → n = x := by
    intro n hn
    simp only [scopeOf, List.map_cons, List.map_nil, Comp.itemBindings, List.append_nil] at hn
    obtain ⟨a, ha, hfol⟩ := (mem_eachCollectionBindings_iff _ _ _ _).mp hn
    simp only [Comp.direct, hcoll, Expr.refs, List.map_cons, List.map_nil, resolve,
      List.mem_filter, List.mem_singleton] at ha
    rw [ha.1] at hfol
    simpa using follows_declared g.c x hd _ hfol
  constructor
  · intro n hn
    have : ¬ changed st.rs.env (g.execOp fs st o).rs.env n = true := by
      rw [h3]; exact fun h => hn (hset n h.1)
    simp only [changed, veq, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      Decidable.not_not] at this
    exact Prod.ext (h2 n) this.symm
  · intro r hr
    apply Bool.eq_iff_iff.mpr
    rw [h4]
    constructor
    · rintro (h | ⟨_, n, h1, h2, _⟩)
      · exact h
      · exact absurd (hset n h2 ▸ h1) hr
    · exact Or.inl

/-- **The enclosing blocks** (legacy.state.each-item-enclosing). For every each block `f'` that
    encloses the block of the item, every element of EachCollectionBindings of `f'` that is held in
    a source and holds an object is updated. -/
theorem each_item_enclosing (H : ItemEvent c m k v o st f outer) (f' : RFrame)
    (outer' : List RFrame) (hs : (f' :: outer') <:+ outer) (n : String)
    (hn : .inst n ∈ c.eachCollectionBindings f'.sf (scopeOf outer'))
    (hr : (specCfg c).reactive n = true) (ho : isObj (st.rs.env n).1 = true) :
    Updated (specCfg c) m ((specCfg c).step m k v) n := by
  refine item_event_updates H n ?_ hr ho
  refine (mem_itemBindings_iff c _ _).mpr ⟨f'.sf, scopeOf outer', ?_, hn⟩
  have h1 : (f' :: outer') <:+ (f :: outer) := hs.trans (List.suffix_cons _ _)
  exact h1.map _

/-- **The context bindings of the enclosing blocks** (legacy.state.each-item-enclosing): the same
    for the elements of EachCollectionBindings of an enclosing block that are context bindings of
    a block around that one. -/
theorem each_item_enclosing_context (H : ItemEvent c m k v o st f outer) (f' : RFrame)
    (outer' : List RFrame) (hs : (f' :: outer') <:+ outer) (pos : List Nat) (n : String)
    (hn : .ctx pos n ∈ c.eachCollectionBindings f'.sf (scopeOf outer')) :
    ∃ f'' outer'', (f'' :: outer'') <:+ outer ∧ f''.sf.pos = pos ∧ f''.sf.declares n = true ∧
      ItemUpdated (specCfg c) ((specCfg c).step m k v) (ipath (f'' :: outer'')) := by
  refine item_event_context H pos n ?_
  refine (mem_itemBindings_iff c _ _).mpr ⟨f'.sf, scopeOf outer', ?_, hn⟩
  have h1 : (f' :: outer') <:+ (f :: outer) := hs.trans (List.suffix_cons _ _)
  exact h1.map _

/-- **A collection declared with `let` is not followed, after the flush**
    (legacy.state.each-item-transitive, second sentence). For `{#each x.k1... as ...}` outside
    other blocks, with `x` declared by the instance script, an event that makes one assignment
    through an item leaves every binding other than `x` that no statement assigns as it was; in
    particular the dependencies of the statements that assign `x`. The statements that ran depend
    on `x` or on a binding that a statement assigns. -/
theorem each_item_let_event (H : ItemEvent c m k v o st f [])
    (hone : ∀ x, (controls c.tpl [0] [] m.dom)[k]? = some x → x.2.ops v = [o])
    (x : String) (ks : List String) (hcoll : f.sf.coll = .path x ks) (hd : c.declared x = true) :
    (∀ n, n ≠ x → ¬ c.assigned n → ((specCfg c).step m k v).rs.env n = m.rs.env n) ∧
    ∃ T, ((specCfg c).step m k v).rs.trace = m.rs.trace ++ T ∧
      ∀ y ∈ T, x ∈ y.1.deps ∨ ∃ d ∈ y.1.deps, c.assigned d := by
  have hset : ∀ n, .inst n ∈ c.itemBindings (scopeOf [f]) → n = x := by
    intro n hn
    simp only [scopeOf, List.map_cons, List.map_nil, Comp.itemBindings, List.append_nil] at hn
    obtain ⟨a, ha, hfol⟩ := (mem_eachCollectionBindings_iff _ _ _ _).mp hn
    simp only [Comp.direct, hcoll, Expr.refs, List.map_cons, List.map_nil, resolve,
      List.mem_filter, List.mem_singleton] at ha
    rw [ha.1] at hfol
    simpa using follows_declared c x hd _ hfol
  obtain ⟨h1, T, h2, h3⟩ := item_event_only H hone
  refine ⟨fun n hn hna => h1 n hna fun h => hn (hset n h), T, h2, fun y hy => ?_⟩
  obtain ⟨d, hd', h | h⟩ := h3 y hy
  · exact Or.inr ⟨d, hd', h⟩
  · exact Or.inl (hset d h ▸ hd')

/-- **Props** (legacy.props.each-item). When the collection expression references a prop,
    assigning or mutating an item updates everything in the component that depends on the prop, as
    a mutation of the prop does. -/
theorem each_item_prop (H : ItemEvent c m k v o st f outer) (n : String)
    (hp : c.isProp n = true) (hfn : c.kindOf n ≠ some .func)
    (hn : n ∈ f.sf.coll.refs) (hres : resolve (scopeOf outer) n = .inst n)
    (ho : isObj (st.rs.env n).1 = true) :
    Updated (specCfg c) m ((specCfg c).step m k v) n :=
  each_item_mutate H n (by simp [Comp.variable, hp]) hfn hn hres ho

end

/-! ## Class declarations -/

/-- The component as JavaScript reads it: every binding is read as the value of its declaration. -/
def plainCfg (c : Comp) : Cfg := { c, state := isLegacyState c, viaSource := false }

/-- An implementation with the classification of IsLegacyState in which the declaration of a class
    creates no source, as in the reference implementation. -/
def excludedCfg (c : Comp) : Cfg := { c, state := isLegacyState c, classSource := false }

/-- **A class of a collection expression is not legacy state** (sec-islegacystate step 4,
    legacy.state.each-item-class): a class declaration is legacy state only if it is itself
    updated (step 3, legacy.state.mutated-class). -/
theorem class_state (c : Comp) (n : String) (hk : c.kindOf n = some .class_)
    (hs : isLegacyState c n = true) : c.updated n = true := by
  simp only [isLegacyState, hk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.some.injEq,
    reduceCtorEq, or_self, false_and, or_false] at hs
  exact hs.2.1

/-- Two configurations of a component that read every binding alike are the same instance: they
    mount and react to events alike. -/
theorem same_reads (g g' : Cfg) (hc : g.c = g'.c) (hs : ∀ n, g.reactive n = g'.reactive n)
    (hr : ∀ n v, g.readAs n v = g'.readAs n v) :
    g.mount = g'.mount ∧ ∀ m k v, g.step m k v = g'.step m k v := by
  have hrho : g.rho = g'.rho := by funext env n; exact hr n _
  have hbody : g.body = g'.body := by
    funext h r env; unfold Cfg.body; rw [hrho, hc]
  have hruns : g.runsOk = g'.runsOk := by
    funext h seg; unfold Cfg.runsOk; rw [hrho, hc]
  have hinv : g.invalidate = g'.invalidate := by
    funext st n; unfold Cfg.invalidate; rw [hs, hc]
  have hinvB : g.invalidateB = g'.invalidateB := by
    funext fs st b; cases b <;> simp only [Cfg.invalidateB, hinv]
  have hexec : g.execOp = g'.execOp := by
    funext fs st o; unfold Cfg.execOp; rw [hinvB, hinv, hc]
  constructor
  · unfold Cfg.mount; rw [hrho, hbody, hruns, hc]
  · intro m k v
    unfold Cfg.step Cfg.settle Cfg.handler; rw [hrho, hbody, hruns, hexec, hc]

/-- **A class in a collection expression does not disturb the component**
    (legacy.state.each-item-class): with the classification and the sources of the specification,
    every component is instantiated, and reacts to events, exactly as when every binding is read
    as the value of its declaration. So the instantiation throws only if the JavaScript of the
    component does. -/
theorem class_instantiates (c : Comp) :
    (specCfg c).mount = (plainCfg c).mount ∧
      ∀ m k v, (specCfg c).step m k v = (plainCfg c).step m k v :=
  same_reads _ _ rfl (fun _ => rfl) fun n v => by simp [Cfg.readAs, specCfg, plainCfg]

/-- **Excluding classes in step 4 of IsLegacyState is enough** (legacy.state.each-item-class): also
    when the declaration of a class creates no source, a component in which no class is itself
    updated is instantiated normally, whether or not a class is referenced in the collection
    expression of an each block whose item is updated. (The other case is
    legacy.state.mutated-class.) -/
theorem class_excluded_instantiates (c : Comp)
    (hu : ∀ n, c.kindOf n = some .class_ → c.updated n = false) :
    (excludedCfg c).mount = (plainCfg c).mount ∧
      ∀ m k v, (excludedCfg c).step m k v = (plainCfg c).step m k v := by
  refine same_reads _ _ rfl (fun _ => rfl) fun n v => ?_
  have hno : (isLegacyState c n && c.kindOf n == some .class_) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have := class_state c n h.2 h.1
    rw [hu n h.2] at this; exact absurd this (by decide)
  simp [Cfg.readAs, excludedCfg, plainCfg, hno]

/-- **A class is read as that class** (legacy.state.each-item-class): after the mount, a class that
    no reactive statement assigns has the value of its declaration, and every text and input,
    inside and outside each blocks, shows the value that its expression has with the values of the
    declarations. -/
theorem class_mount_shows (c : Comp) :
    (∀ n d, c.decl? n = some d → ¬ c.assigned n →
      (specCfg c).rho (specCfg c).mount.rs.env n = d.val) ∧
    ∀ gs e v, (gs, e, v) ∈ leaves c.tpl [0] [] (specCfg c).mount.dom →
      v = evalT (fun n => ((specCfg c).mount.rs.env n).1) c.heap gs e := by
  have hrho : ∀ env : String → VV, (specCfg c).rho env = fun n => (env n).1 := by
    intro env; funext n; simp [Cfg.rho, Cfg.readAs, specCfg]
  constructor
  · intro n d hd hna
    rw [hrho]
    have h := (flush_only veq c.order ((specCfg c).body c.heap) c.assigned
      (body_assigned (specCfg c) _) (initial c.order c.env0)
      (fun r hr => Or.inl (by simpa [initial] using hr))).1 n hna
    show ((flush veq c.order ((specCfg c).body c.heap) (initial c.order c.env0)).env n).1 = _
    rw [h]
    simp [initial, Comp.env0, hd]
  · intro gs e v hx
    have := mount_leaves ((specCfg c).rho (specCfg c).mount.rs.env) c.heap c.tpl [0] [] _ hx
    rw [hrho] at this
    exact this

/-- **The defect of the reference** (the NOTE of sec-islegacystate): with a classification that
    makes a class legacy state although its declaration creates no source, every component whose
    template starts with an each block over a member of the class throws when it is instantiated.
    So `class_excluded_instantiates` depends on the exclusion of classes in step 4 of
    IsLegacyState. -/
theorem class_as_state_throws (c : Comp) (state : String → Bool) (n key : String)
    (ks : List String) (pat : List (String × Acc)) (q : Option (List String)) (body next : Tpl)
    (ht : c.tpl = .each (.path n (key :: ks)) pat q body next)
    (hk : c.kindOf n = some .class_) (hs : state n = true) :
    (Cfg.mount { c, state, classSource := false }).ok = false := by
  have : ∀ env h, evalT (Cfg.rho { c, state, classSource := false } env) h []
      (.path n (key :: ks)) = none := by
    intro env h
    simp [evalT, evalE, lookupR, Cfg.rho, Cfg.readAs, hs, hk, walk]
  unfold Cfg.mount
  simp only [ht, mountT, this, okT, Bool.false_and, Bool.and_false]

end SvelteLegacy.Pkg91AnnexBLegacy05
