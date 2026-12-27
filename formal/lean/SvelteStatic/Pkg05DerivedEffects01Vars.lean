/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: the early errors and the warning about
  derived variables, on the syntax trees of every program that `check` accepts as input:
  derived.override.const, derived.override.const-binding, derived.export,
  derived.export.instance-specifier (its static half) and derived.referenced-locally.
-/
import SvelteStatic.Pkg05DerivedEffects01Decls

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- The identifier at the span `s` is a reference that ResolveBinding resolves to the binding
    declared at the span `b` (sec-resolvebinding). -/
def Denotes (p : Prog) (s b : Span) : Prop :=
  ∃ r ∈ p.sites, r.sp = s ∧ ∃ d, p.resolve r = some d ∧ d.sp = b

theorem resolveIn_mem {ds : List Decl} {n : String} {d : Decl} : ∀ {ch : List ScopeId},
    resolveIn ds ch n = some d → d ∈ ds
  | [], h => by cases h
  | s :: ch, h => by
    simp only [resolveIn] at h
    split at h
    · rename_i d' hd
      cases h
      have := List.mem_of_find?_eq_some hd
      simp only [frameOf, List.mem_filter] at this
      exact this.1
    · exact resolveIn_mem h

variable {p : Prog} {f g : Frag} {n m : String} {s b : Span} {k : VarKind} {i anc anc' : List Es}
  {ds : List UDiag}

/-- The declaration that a reference to a declared variable denotes. -/
theorem Denotes.decl (hw : p.ok = true) (hd : Denotes p s b)
    (hv : DeclaredVar p g m b k i anc') : ∃ r d, r ∈ p.sites ∧ r.sp = s ∧ p.resolve r = some d ∧
      p.lookup s = some d ∧ d ∈ p.decls ∧ d.sp = b ∧ d.form = Es.varForm k ∧ d.init = i ∧
      d.ctx.encl.map (·.sp) = funcSpans anc' ++ g.ctx.encl.map (·.sp) := by
  obtain ⟨r, hr, rfl, d, hd, rfl⟩ := hd
  obtain ⟨d', hd', _, h2, h3, h4, h5⟩ := hv.decl hw
  have hm := resolveIn_mem hd
  obtain rfl := decl_unique hw hd' hm h2
  exact ⟨r, d', hr, rfl, hd, by rw [lookup_site hw hr, hd], hm, rfl, h3, h4, h5⟩

theorem isConst_var {d : Decl} (h : d.form = Es.varForm k) : isConst d = true ↔ k = .const_ := by
  unfold isConst; rw [h]; cases k <;> decide

/-! ## Assignments to constants -/

/-- The identifier `n` at the span `s` is a target of an assignment expression of the program or
    the operand of an update expression, directly or inside the pattern
    (sec-assignments, scope.assign.patterns). -/
def Assigned (p : Prog) (n : String) (s : Span) : Prop :=
  ∃ f x anc t, Occ p f x anc ∧ (n, s) ∈ assignedIds t ∧
    ((∃ op v sp, x = .assign op t v sp) ∨ ∃ sp, x = .update t sp)

theorem mem_assigned : (n, s) ∈ p.assigned ↔ Assigned p n s := by
  simp only [Prog.assigned, List.mem_flatMap, mem_nodes_iff]
  constructor
  · rintro ⟨x, ⟨f, anc, h⟩, hx⟩
    split at hx
    · exact ⟨f, _, anc, _, h, hx, .inl ⟨_, _, _, rfl⟩⟩
    · exact ⟨f, _, anc, _, h, hx, .inr ⟨_, rfl⟩⟩
    · cases hx
  · rintro ⟨f, x, anc, t, h, hx, ⟨op, v, sp, rfl⟩ | ⟨sp, rfl⟩⟩
    · exact ⟨_, ⟨f, anc, h⟩, hx⟩
    · exact ⟨_, ⟨f, anc, h⟩, hx⟩

theorem not_mem_runeDiags_of_code {c : UCode} (h : ∀ k, c ≠ .base k) : ⟨c, s⟩ ∉ p.runeDiags := by
  intro hm
  obtain ⟨r, _, h1⟩ := List.mem_flatMap.mp hm
  split at h1
  · obtain ⟨k, _, h2⟩ := List.mem_map.mp h1
    simp only [UDiag.mk.injEq] at h2
    exact h k h2.1.symm
  · cases h1

/-- A reference that denotes a variable is not a rune reference: no early error of a rune is
    reported at it. (sec-rune-references) -/
theorem not_rune_of_denotes (hw : p.ok = true) (hd : Denotes p s b) (c : UCode) :
    ⟨c, s⟩ ∉ p.runeDiags := by
  obtain ⟨r, hr, rfl, d, hd, _⟩ := hd
  intro hm
  obtain ⟨r', hr', h1⟩ := List.mem_flatMap.mp hm
  split at h1
  · rename_i hc
    obtain ⟨k, _, h2⟩ := List.mem_map.mp h1
    simp only [UDiag.mk.injEq] at h2
    obtain rfl := site_unique hw hr' hr h2.2
    simp [Prog.isRune, hd] at hc
  · cases h1

theorem mem_constDiags {c : UCode} : ⟨c, s⟩ ∈ p.constDiags ↔
    c = .base .constant_assignment ∧ (∃ n, Assigned p n s) ∧ (p.lookup s).any isConst = true := by
  simp only [Prog.constDiags, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, s'⟩, h1, h2⟩
    dsimp only at h2
    split at h2
    · rename_i h3; cases h2; exact ⟨rfl, ⟨n, mem_assigned.mp h1⟩, h3⟩
    · cases h2
  · rintro ⟨rfl, ⟨n, h1⟩, h3⟩
    refine ⟨(n, s), mem_assigned.mpr h1, ?_⟩
    dsimp only; rw [ite_eq_left h3]

theorem mem_bindDiags {c : UCode} : ⟨c, s⟩ ∈ p.bindDiags ↔
    c = .base .constant_binding ∧ (∃ f ∈ p.frags, ∃ n, f.role = .bind ∧ f.root = .ident n s) ∧
      (p.lookup s).any isConst = true := by
  simp only [Prog.bindDiags, List.mem_filterMap]
  constructor
  · rintro ⟨f, h1, h2⟩
    split at h2
    · rename_i n s' hr he
      split at h2
      · rename_i h3; cases h2; exact ⟨rfl, ⟨f, h1, n, hr, he⟩, h3⟩
      · cases h2
    · cases h2
  · rintro ⟨rfl, ⟨f, h1, n, hr, he⟩, h3⟩
    refine ⟨f, h1, ?_⟩
    simp only [hr, he]; rw [ite_eq_left h3]

theorem mem_exportDiags {c : UCode} : ⟨c, s⟩ ∈ p.exportDiags ↔
    (c = .base .derived_invalid_export ∧ ∃ d, (s, some d) ∈ p.exports ∧
      p.isDerivedInit d.init = true) ∨
    (c = .base .module_illegal_default_export ∧ s ∈ p.illegalDefaults) := by
  simp only [Prog.exportDiags, List.mem_append, List.mem_filterMap, List.mem_map]
  constructor
  · rintro (⟨⟨s', d⟩, h1, h2⟩ | ⟨s', h1, h2⟩)
    · dsimp only at h2
      split at h2
      · rename_i h3
        cases h2
        cases d with
        | none => cases h3
        | some d => exact .inl ⟨rfl, d, h1, h3⟩
      · cases h2
    · cases h2; exact .inr ⟨rfl, h1⟩
  · rintro (⟨rfl, d, h1, h2⟩ | ⟨rfl, h⟩)
    · refine .inl ⟨_, h1, ?_⟩
      simp [h2]
    · exact .inr ⟨s, h, rfl⟩

theorem mem_warnDiags {c : UCode} : ⟨c, s⟩ ∈ p.warnDiags ↔
    c = .es .state_referenced_locally ∧ ∃ f ∈ p.frags, ∃ r ∈ f.sites, r.sp = s ∧
      p.warns f r = true := by
  simp only [Prog.warnDiags, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, r, hr, h⟩
    split at h
    · rename_i h1
      simp only [Option.some.injEq, UDiag.mk.injEq] at h
      exact ⟨h.1.symm, f, hf, r, hr, h.2, h1⟩
    · cases h
  · rintro ⟨rfl, f, hf, r, hr, rfl, h⟩
    exact ⟨f, hf, r, hr, by rw [ite_eq_left h]⟩

theorem mem_diags {c : UCode} : ⟨c, s⟩ ∈ p.diags ↔ ⟨c, s⟩ ∈ p.runeDiags ∨ ⟨c, s⟩ ∈ p.constDiags ∨
    ⟨c, s⟩ ∈ p.bindDiags ∨ ⟨c, s⟩ ∈ p.exportDiags ∨ ⟨c, s⟩ ∈ p.warnDiags := by
  simp only [Prog.diags, List.mem_append, or_assoc]

/-- **[derived.override.const].** For every reference, anywhere in a Svelte module or a component,
    that denotes a derived variable of a declaration of kind `k` (destructured or not, at the top
    level or in a function): `constant_assignment` is reported at the reference if and only if the
    declaration is a `const` declaration and the reference is the target of an assignment (directly
    or inside a destructuring pattern) or the operand of an update expression. -/
theorem override_const_iff (hok : check p = .ok ds) (hv : DerivedVar p g m b k anc')
    (hd : Denotes p s b) :
    ⟨.base .constant_assignment, s⟩ ∈ ds ↔ k = .const_ ∧ ∃ n, Assigned p n s := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  obtain ⟨i, hv, _⟩ := hv
  obtain ⟨r, d, _, _, _, hl, _, _, hf, _⟩ := hd.decl hw hv
  simp only [mem_diags, mem_constDiags, mem_bindDiags, mem_exportDiags, mem_warnDiags, hl,
    Option.any_some, isConst_var hf]
  constructor
  · rintro (h | ⟨_, h1, h2⟩ | h | h | h)
    · exact absurd h (not_rune_of_denotes hw hd _)
    · exact ⟨h2, h1⟩
    · cases h.1
    · rcases h with h | h <;> cases h.1
    · cases h.1
  · exact fun h => .inr (.inl ⟨trivial, h.2, h.1⟩)

/-! ## Bindings -/

/-- **[derived.override.const-binding].** For every `bind:` directive whose expression is an
    identifier that denotes a derived variable of a declaration of kind `k`: `constant_binding` is
    reported at the expression if and only if the declaration is a `const` declaration. -/
theorem const_binding_iff (hok : check p = .ok ds) (hf : f ∈ p.frags) (hr : f.role = .bind)
    (he : f.root = .ident n s) (hv : DerivedVar p g m b k anc') (hd : Denotes p s b) :
    ⟨.base .constant_binding, s⟩ ∈ ds ↔ k = .const_ := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  obtain ⟨i, hv, _⟩ := hv
  obtain ⟨r, d, _, _, _, hl, _, _, hc, _⟩ := hd.decl hw hv
  simp only [mem_diags, mem_constDiags, mem_bindDiags, mem_exportDiags, mem_warnDiags, hl,
    Option.any_some, isConst_var hc]
  constructor
  · rintro (h | h | h | h | h)
    · exact absurd h (not_rune_of_denotes hw hd _)
    · cases h.1
    · exact h.2.2
    · rcases h with h | h <;> cases h.1
    · cases h.1
  · exact fun h => .inr (.inr (.inl ⟨trivial, ⟨f, hf, n, hr, he⟩, h⟩))

/-! ## Exports -/

/-- The exported names of the program have different spans, so an exported name has one entry. -/
theorem export_unique (hw : p.ok = true) {d d' : Option Decl} (h : (s, d) ∈ p.exports)
    (h' : (s, d') ∈ p.exports) : d = d' := by
  simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  have := eq_of_nodup_map hw.1.2 h h' rfl
  cases this; rfl

/-- `derived_invalid_export` at an exported name, from the declaration that it exports. -/
theorem export_iff (hok : check p = .ok ds) {d : Decl} (h : (s, some d) ∈ p.exports) :
    ⟨.base .derived_invalid_export, s⟩ ∈ ds ↔ IsDerivedCall p d.init := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  have hx : s ∈ p.exports.map (·.1) ++ p.illegalDefaults :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  rw [mem_diags, mem_constDiags, mem_bindDiags, mem_exportDiags, mem_warnDiags,
    ← isDerivedInit_iff]
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1)
    · exfalso
      obtain ⟨r, hr, h1⟩ := List.mem_flatMap.mp h1
      split at h1
      · rename_i hc
        obtain ⟨_, _, h2⟩ := List.mem_map.mp h1
        simp only [UDiag.mk.injEq] at h2
        simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hw
        have := hw.2 r hr
        simp only [Prog.isRune, Bool.and_eq_true] at hc
        rw [hc.2.1.1, h2.2, spanIn_iff.mpr hx] at this
        cases this
      · cases h1
    · cases h1.1
    · cases h1.1
    · rcases h1 with ⟨_, d', h1, h2⟩ | h1
      · cases export_unique hw h h1; exact h2
      · cases h1.1
    · cases h1.1
  · exact fun h1 => .inr (.inr (.inr (.inl (.inl ⟨rfl, d, h, h1⟩))))

/-- **[derived.export]**, exported declarations: for every variable declaration that an `export`
    declaration of a Svelte module, of the module script or of the instance script exports
    (`export const`, `export let`, `export var`), and every name that the pattern of one of its
    declarators binds: `derived_invalid_export` is reported at the name if and only if the
    declarator is a derived one. -/
theorem export_declaration_iff (hok : check p = .ok ds) (hf : f ∈ p.frags) (hr : f.role = .stmt)
    {dcls : List Es} {vsp esp dsp : Span} {t : Es}
    (he : f.root = .node "ExportNamedDeclaration" [.varDecl k dcls vsp] esp)
    (hd : .declarator t i dsp ∈ dcls) (hb : (n, b) ∈ boundIds t) :
    ⟨.base .derived_invalid_export, b⟩ ∈ ds ↔ IsDerivedCall p i := by
  obtain ⟨hw, _⟩ := ok_of_check hok
  have hv : DeclaredVar p f n b k i [.varDecl k dcls vsp, f.root] :=
    ⟨t, dsp, dcls, vsp, _, rfl, ⟨hf, .kid (y := .varDecl k dcls vsp) (by rw [he]; simp [Es.children])
      (.kid hd (.refl _ _))⟩, hb⟩
  obtain ⟨d, hm, _, hs, _, hi, _⟩ := hv.decl hw
  have hat : p.declAt b = some d := by
    unfold Prog.declAt
    cases h : p.decls.find? (fun x => decide (x.sp = b)) with
    | none =>
      simp only [List.find?_eq_none, decide_eq_true_eq] at h
      exact absurd hs (h d hm)
    | some x =>
      have h1 := List.mem_of_find?_eq_some h
      have h2 := List.find?_some h
      simp only [decide_eq_true_eq] at h2
      rw [decl_unique hw h1 hm (by rw [h2, hs])]
  have hx : (b, some d) ∈ p.exports := by
    refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
    simp only [Prog.exportsOf, hr, he]
    refine List.mem_flatMap.mpr ⟨_, hd, List.mem_map.mpr ⟨(n, b), hb, ?_⟩⟩
    simp [hat]
  rw [export_iff hok hx, hi]

/-- An export specifier or an `export default` whose name `n` resolves to a declared variable. -/
theorem export_reference_iff (hok : check p = .ok ds) {d : Decl}
    (hx : (s, resolveIn p.decls f.ctx.chain n) ∈ p.exports)
    (hres : resolveIn p.decls f.ctx.chain n = some d) (hs : d.sp = b)
    (hv : DeclaredVar p g m b k i anc') :
    ⟨.base .derived_invalid_export, s⟩ ∈ ds ↔ IsDerivedCall p i := by
  obtain ⟨hw, _⟩ := ok_of_check hok
  obtain ⟨d', hm, _, h1, _, hi, _⟩ := hv.decl hw
  obtain rfl := decl_unique hw hm (resolveIn_mem hres) (by rw [h1, hs])
  rw [hres] at hx
  rw [export_iff hok hx, hi]

/-- **[derived.export]**, export specifiers: for every `export { n }` or `export { n as e }` of a
    Svelte module or of the module script of a component, whose local name denotes a variable of a
    declarator with the initializer `i`: `derived_invalid_export` is reported at the local name if
    and only if the declarator is a derived one. -/
theorem export_specifier_iff (hok : check p = .ok ds) (hf : f ∈ p.frags) (hr : f.role = .stmt)
    (hpl : f.place = .svelteModule ∨ f.place = .moduleScript) {ls : List Es} {esp : Span}
    (he : f.root = .exportNamed ls esp) (hl : .ident n s ∈ ls) {d : Decl}
    (hres : resolveIn p.decls f.ctx.chain n = some d) (hs : d.sp = b)
    (hv : DeclaredVar p g m b k i anc') :
    ⟨.base .derived_invalid_export, s⟩ ∈ ds ↔ IsDerivedCall p i := by
  refine export_reference_iff hok (List.mem_flatMap.mpr ⟨f, hf, ?_⟩) hres hs hv
  have : (f.place == .svelteModule || f.place == .moduleScript) = true := by
    rcases hpl with h | h <;> rw [h] <;> decide
  simp only [Prog.exportsOf, hr, he, this, ite_true]
  exact List.mem_filterMap.mpr ⟨_, hl, rfl⟩

/-- **[derived.export]**, default exports: for every `export default n` of a Svelte module whose
    name denotes a variable of a declarator with the initializer `i`: `derived_invalid_export` is
    reported at the name if and only if the declarator is a derived one. -/
theorem export_default_iff (hok : check p = .ok ds) (hf : f ∈ p.frags) (hr : f.role = .stmt)
    (hpl : f.place = .svelteModule) {esp : Span}
    (he : f.root = .node "ExportDefaultDeclaration" [.ident n s] esp) {d : Decl}
    (hres : resolveIn p.decls f.ctx.chain n = some d) (hs : d.sp = b)
    (hv : DeclaredVar p g m b k i anc') :
    ⟨.base .derived_invalid_export, s⟩ ∈ ds ↔ IsDerivedCall p i := by
  refine export_reference_iff hok (List.mem_flatMap.mpr ⟨f, hf, ?_⟩) hres hs hv
  have : (f.place == .svelteModule) = true := by rw [hpl]; decide
  simp [Prog.exportsOf, hr, he, this]

/-- **[derived.export]**, the last sentence: the default exports that the front end lists for the
    scripts of a component (`Prog.illegalDefaults`, computed by `componentProg` from the parsed
    scripts) are rejected with `module_illegal_default_export`, whatever they export. -/
theorem illegal_default (hok : check p = .ok ds) (h : s ∈ p.illegalDefaults) :
    ⟨.base .module_illegal_default_export, s⟩ ∈ ds := by
  obtain ⟨_, rfl⟩ := ok_of_check hok
  exact mem_diags.mpr (.inr (.inr (.inr (.inl (mem_exportDiags.mpr (.inr ⟨rfl, h⟩))))))

/-- The program with other fragments. (derived.export.instance-specifier) -/
def Prog.with (p : Prog) (fs : List Frag) : Prog := { p with frags := fs }

/-- **[derived.export.instance-specifier]**, the static half: an export specifier
    `export { n }` or `export { n as e }` of the instance script, whatever it exports, is accepted:
    the diagnostics of the component with it are those of the component without it (where a
    specifier with the exported name `default` is an entry of `illegalDefaults`, which stays). -/
theorem instance_specifier_accepted {fs gs : List Frag} {ls : List Es} {esp : Span}
    (hfr : p.frags = fs ++ f :: gs) (hr : f.role = .stmt) (hpl : f.place = .instanceScript)
    (he : f.root = .exportNamed ls esp) (hok : check p = .ok ds) :
    check (p.with (fs ++ gs)) = .ok ds := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  have hsites : f.sites = [] := by simp [Frag.sites, hr, he, sw, Role.smode]
  have hitems : Es.decls f.items = [] := by
    simp only [Es.decls, Frag.items, hr, he, walk, Role.wmode]
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
    split at hy
    · simp only [List.mem_singleton] at hy; subst hy; rfl
    · cases hy
  have hls : ∀ x ∈ Unified.nodes f.root, (∃ n s, x = .ident n s) ∨ x = f.root := by
    intro x hx
    have hwf : wf f.role.isPattern f.root = true := by
      simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hw
      exact hw.1.1.1.1.1 f (by rw [hfr]; simp)
    rw [he] at hx hwf ⊢
    simp only [wf, Bool.and_eq_true, List.all_eq_true] at hwf
    rcases (Unified.mem_nodes_iff _ _).mp hx with _ | ⟨hc, hs⟩
    · exact .inr rfl
    · have := hwf.2 _ hc
      split at this
      · cases hs with
        | refl => exact .inl ⟨_, _, rfl⟩
        | child hz _ => simp [Unified.children] at hz
      · cases this
  let q := p.with (fs ++ gs)
  have h1 : q.sites = p.sites := by simp [q, Prog.sites, Prog.with, hfr, hsites]
  have h2 : q.decls = p.decls := by
    simp only [Es.decls] at hitems
    simp [q, Prog.decls, Prog.with, hfr, Es.decls, hitems]
  have hnodes : p.nodes = Unified.nodesL (fs.map (·.root)) ++ Unified.nodes f.root ++
      Unified.nodesL (gs.map (·.root)) := by
    simp [Prog.nodes, hfr, nodesL_append, Unified.nodesL]
  have hnodes' : q.nodes = Unified.nodesL (fs.map (·.root)) ++ Unified.nodesL (gs.map (·.root)) := by
    simp [q, Prog.with, Prog.nodes, nodesL_append]
  have hflat : ∀ {β : Type} (F : Es → List β), (∀ n s, F (.ident n s) = []) → F f.root = [] →
      p.nodes.flatMap F = q.nodes.flatMap F := by
    intro β F hF1 hF2
    rw [hnodes, hnodes', List.flatMap_append, List.flatMap_append, List.flatMap_append]
    have : (Unified.nodes f.root).flatMap F = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro x hx
      rcases hls x hx with ⟨n, s, rfl⟩ | rfl
      · exact hF1 _ _
      · exact hF2
    rw [this, List.append_nil]
  have hany : ∀ (F : Es → Bool), (∀ n s, F (.ident n s) = false) → F f.root = false →
      p.nodes.any F = q.nodes.any F := by
    intro F hF1 hF2
    rw [hnodes, hnodes', List.any_append, List.any_append, List.any_append]
    have : (Unified.nodes f.root).any F = false := by
      rw [List.any_eq_false]
      intro x hx
      rcases hls x hx with ⟨n, s, rfl⟩ | rfl
      · simp [hF1]
      · simp [hF2]
    rw [this, Bool.or_false]
  have hq : q.runesOff = p.runesOff ∧ q.storeChain = p.storeChain ∧
      q.storeImports = p.storeImports ∧ q.illegalDefaults = p.illegalDefaults ∧
      q.rootScope = p.rootScope ∧ q.frags = fs ++ gs := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
  have hresolve : q.resolve = p.resolve := by funext r; simp only [Prog.resolve, h2]
  have hlookup : q.lookup = p.lookup := by funext s; simp only [Prog.lookup, h1, hresolve]
  have hsub : q.isSub = p.isSub := by funext n; simp only [Prog.isSub, h2, q1, q2, q3]
  have hfree : q.isFreeRune = p.isFreeRune := by
    funext r; simp only [Prog.isFreeRune, hresolve, hsub]
  have hmode : q.runes = p.runes := by
    simp only [Prog.runes, q1, q2, h1, hfree, show q.runesOn = p.runesOn from rfl]
  have hrune : q.isRune = p.isRune := by
    funext r; simp only [Prog.isRune, Prog.outsideInstance, hresolve, hsub, hmode, q2]
  have hruneAt : q.runeAt = p.runeAt := by funext s; simp only [Prog.runeAt, h1, hrune]
  have hder : q.isDerivedInit = p.isDerivedInit := by
    funext i; unfold Prog.isDerivedInit; rw [hruneAt]
  have hexps : q.exports = p.exports := by
    have hE : q.exportsOf = p.exportsOf := by
      funext f; unfold Prog.exportsOf Prog.declAt; rw [h2]
    have hf0 : p.exportsOf f = [] := by
      have : (f.place == .svelteModule || f.place == .moduleScript) = false := by
        rw [hpl]; decide
      simp [Prog.exportsOf, hr, he, this]
    simp only [Prog.exports, hE, q6, hfr, List.flatMap_append, List.flatMap_cons, hf0,
      List.nil_append]
  have hfn : q.fnSpans = p.fnSpans := by
    have : (Unified.nodes f.root).filter isFunc = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases hls x hx with ⟨n, s, rfl⟩ | rfl
      · simp [isFunc]
      · simp [he, isFunc]
    simp only [Prog.fnSpans, hnodes, hnodes', List.filter_append, this, List.append_nil]
  have hok' : q.ok = true := by
    simp only [Prog.ok, Prog.okSpans, Bool.and_eq_true, List.all_eq_true, h1, h2, hexps, hfn, q4,
      q6] at hw ⊢
    have hin : ∀ x ∈ fs ++ gs, x ∈ p.frags := by
      intro x hx; rw [hfr]; simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h | h
      · exact .inl h
      · exact .inr (.inr h)
    exact ⟨⟨⟨⟨⟨fun x hx => hw.1.1.1.1.1 x (hin x hx), hw.1.1.1.1.2.1,
      fun x hx => hw.1.1.1.1.2.2 x (hin x hx)⟩, hw.1.1.1.2⟩, hw.1.1.2⟩, hw.1.2⟩, hw.2⟩
  have hassigned : q.assigned = p.assigned :=
    (hflat _ (fun _ _ => rfl) (by rw [he])).symm
  have hwritten : q.written = p.written := by
    funext s; exact (hany _ (fun _ _ => rfl) (by rw [he])).symm
  have htracked : q.inTrackedArg = p.inTrackedArg := by
    funext s; unfold Prog.inTrackedArg; rw [hruneAt]
    exact (hany _ (fun _ _ => rfl) (by rw [he])).symm
  have hprops : q.inPropsFallback = p.inPropsFallback := by
    funext s; unfold Prog.inPropsFallback; rw [hruneAt]
    exact (hany _ (fun _ _ => rfl) (by rw [he])).symm
  have hwarns : q.warns = p.warns := by
    funext f r
    unfold Prog.warns Prog.tagReads
    rw [hresolve, hder, hwritten, htracked, hprops, q5]
  have hdiags : q.diags = p.diags := by
    have hb : q.bindDiags = p.bindDiags := by
      simp only [Prog.bindDiags, hlookup, q6, hfr, List.filterMap_append]
      rw [List.filterMap_cons_none (by simp [hr])]
    have hww : q.warnDiags = p.warnDiags := by
      simp only [Prog.warnDiags, hwarns, q6, hfr, List.flatMap_append, List.flatMap_cons, hsites,
        List.filterMap_nil, List.nil_append]
    simp only [Prog.diags, hb, hww]
    simp only [Prog.runeDiags, Prog.constDiags, Prog.exportDiags, h1, hrune, hassigned, hlookup,
      hexps, hder, q4]
  show check q = _
  simp only [check, hok', ite_true, hdiags]

/-! ## The warning -/

/-- The reference at the span `s` is the left operand of an assignment expression or the operand of
    an update expression (derived.referenced-locally: not a read). -/
def Written (p : Prog) (s : Span) : Prop :=
  ∃ f x anc n, Occ p f x anc ∧
    ((∃ op v sp, x = .assign op (.ident n s) v sp) ∨ ∃ sp, x = .update (.ident n s) sp)

/-- The reference at the span `s` is inside an argument of a rune call `$derived(...)` or
    `$inspect(...)` (derived.referenced-locally). -/
def InTrackedArgument (p : Prog) (s : Span) : Prop :=
  ∃ f n s' args o cs anc a m, (n = "$derived" ∨ n = "$inspect") ∧ p.runeAt s' = true ∧
    Occ p f (.call (.ident n s') args o cs) anc ∧ a ∈ args ∧ Sub (.ident m s) a

/-- The reference at the span `s` is inside a fallback value of the destructuring pattern of a
    `$props()` declaration (derived.referenced-locally). -/
def InPropsFallback (p : Prog) (s : Span) : Prop :=
  ∃ f t s' args o cs dsp anc v m, p.runeAt s' = true ∧
    Occ p f (.declarator t [.call (.ident "$props" s') args o cs] dsp) anc ∧ v ∈ fallbacks t ∧
    Sub (.ident m s) v

/-- The closest enclosing function of two occurrences is the same (derived.referenced-locally): the
    innermost function among their ancestors, or, for two occurrences outside every function, the
    top level of the same script or of the template. -/
def SameFunction (f : Frag) (anc : List Es) (g : Frag) (anc' : List Es) : Prop :=
  match (anc.filter isFunc).head?, (anc'.filter isFunc).head? with
  | some F, some G => F = G
  | none, none => (f.ctx.encl.map (·.sp)).head? = (g.ctx.encl.map (·.sp)).head?
  | _, _ => False

/-- The reads of the template outside every function that decl.warn.referenced-locally reports: in
    a declaration tag of the fragment that declares the binding, and in a const tag when the root
    fragment declares it. -/
def TagRead (p : Prog) (f : Frag) (b : Span) : Prop :=
  ∃ d ∈ p.decls, d.sp = b ∧ ((f.role = .declTag ∧ d.scope = headScope f.ctx.chain) ∨
    (f.role = .constInit ∧ d.scope = p.rootScope))

theorem mem_identSpans {es : List Es} : s ∈ identSpans es ↔ ∃ e ∈ es, ∃ n, Sub (.ident n s) e := by
  simp only [identSpans, List.mem_filterMap]
  constructor
  · rintro ⟨x, h1, h2⟩
    obtain ⟨e, he, h⟩ := (Unified.mem_nodesL_iff _ _).mp h1
    split at h2
    · cases h2; exact ⟨e, he, _, h⟩
    · cases h2
  · rintro ⟨e, he, n, h⟩
    exact ⟨_, (Unified.mem_nodesL_iff _ _).mpr ⟨e, he, h⟩, rfl⟩

theorem written_iff : p.written s = true ↔ Written p s := by
  simp only [Prog.written, List.any_eq_true, mem_nodes_iff]
  constructor
  · rintro ⟨x, ⟨f, anc, h⟩, hx⟩
    split at hx
    · simp only [decide_eq_true_eq] at hx; subst hx
      exact ⟨f, _, anc, _, h, .inl ⟨_, _, _, rfl⟩⟩
    · simp only [decide_eq_true_eq] at hx; subst hx
      exact ⟨f, _, anc, _, h, .inr ⟨_, rfl⟩⟩
    · cases hx
  · rintro ⟨f, x, anc, n, h, ⟨op, v, sp, rfl⟩ | ⟨sp, rfl⟩⟩
    · exact ⟨_, ⟨f, anc, h⟩, by simp⟩
    · exact ⟨_, ⟨f, anc, h⟩, by simp⟩

theorem inTrackedArg_iff : p.inTrackedArg s = true ↔ InTrackedArgument p s := by
  simp only [Prog.inTrackedArg, List.any_eq_true, mem_nodes_iff]
  constructor
  · rintro ⟨x, ⟨f, anc, h⟩, hx⟩
    split at hx
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, spanIn_iff] at hx
      obtain ⟨a, ha, m, hs⟩ := mem_identSpans.mp hx.2
      exact ⟨f, _, _, _, _, _, anc, a, m, hx.1.1, hx.1.2, h, ha, hs⟩
    · cases hx
  · rintro ⟨f, n, s', args, o, cs, anc, a, m, hn, hr, h, ha, hs⟩
    refine ⟨_, ⟨f, anc, h⟩, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, spanIn_iff]
    exact ⟨⟨hn, hr⟩, mem_identSpans.mpr ⟨a, ha, m, hs⟩⟩

theorem inPropsFallback_iff : p.inPropsFallback s = true ↔ InPropsFallback p s := by
  simp only [Prog.inPropsFallback, List.any_eq_true, mem_nodes_iff]
  constructor
  · rintro ⟨x, ⟨f, anc, h⟩, hx⟩
    split at hx
    · simp only [Bool.and_eq_true, spanIn_iff] at hx
      obtain ⟨a, ha, m, hs⟩ := mem_identSpans.mp hx.2
      exact ⟨f, _, _, _, _, _, _, anc, a, m, hx.1, h, ha, hs⟩
    · cases hx
  · rintro ⟨f, t, s', args, o, cs, dsp, anc, v, m, hr, h, ha, hs⟩
    refine ⟨_, ⟨f, anc, h⟩, ?_⟩
    simp only [Bool.and_eq_true, spanIn_iff]
    exact ⟨hr, mem_identSpans.mpr ⟨v, ha, m, hs⟩⟩

theorem Under.anc_sub {e x : Es} {l m : List Es} (h : Under e l x m) :
    ∀ a ∈ m, a ∈ l ∨ Sub a e := by
  induction h with
  | refl => exact fun a h => .inl h
  | @kid e y x l m hy _ ih =>
    intro a ha
    rcases ih a ha with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.refl _)
      · exact .inl h
    · exact .inr (.child (by rw [children_eq]; exact hy) h)

/-- The functions among the ancestors of an occurrence are functions of the program. -/
theorem Occ.func_mem {x a : Es} (h : Occ p f x anc) (ha : a ∈ anc.filter isFunc) :
    a ∈ p.nodes.filter isFunc := by
  rw [List.mem_filter] at ha ⊢
  refine ⟨?_, ha.2⟩
  rcases h.2.anc_sub a ha.1 with h1 | h1
  · cases h1
  · exact (Unified.mem_nodesL_iff _ _).mpr ⟨_, List.mem_map.mpr ⟨f, h.1, rfl⟩, h1⟩

/-- The comparison of the closest functions by their spans, as `check` does it, is exact
    (derived.referenced-locally). -/
theorem same_iff (hw : p.ok = true) {x y : Es} (h : Occ p f x anc) (h' : Occ p g y anc') :
    (funcSpans anc ++ f.ctx.encl.map (·.sp)).head? = (funcSpans anc' ++ g.ctx.encl.map (·.sp)).head?
      ↔ SameFunction f anc g anc' := by
  simp only [Prog.ok, Prog.okSpans, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  have hnd := hw.1.1.1.1.2.1
  have hbase : ∀ f ∈ p.frags, ∀ F ∈ p.nodes.filter isFunc, ∀ l : List Span,
      l.head? = some F.span → l = f.ctx.encl.map (·.sp) → False := by
    intro f hf F hF l h1 h2
    subst h2
    have := (hw.1.1.1.1.2.2 f hf).1 F.span (List.mem_of_head? h1)
    rw [spanIn_iff.mpr (show F.span ∈ p.fnSpans from List.mem_map.mpr ⟨F, hF, rfl⟩)] at this
    cases this
  have hF := fun a => h.func_mem (a := a)
  have hG := fun a => h'.func_mem (a := a)
  unfold SameFunction funcSpans
  cases h1 : anc.filter isFunc with
  | nil =>
    cases h2 : anc'.filter isFunc with
    | nil => simp
    | cons G gs =>
      rw [h2] at hG
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.head?_cons,
        List.head?_nil, iff_false]
      exact fun he => hbase f h.1 G (hG G (by simp)) _ he rfl
  | cons F fs =>
    rw [h1] at hF
    cases h2 : anc'.filter isFunc with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.head?_cons,
        List.head?_nil, iff_false]
      exact fun he => hbase g h'.1 F (hF F (by simp)) _ he.symm rfl
    | cons G gs =>
      rw [h2] at hG
      simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq]
      constructor
      · exact fun he => eq_of_nodup_map hnd (hF F (by simp)) (hG G (by simp)) he
      · rintro rfl; rfl

theorem flatMap_unique {α β γ : Type} {g : α → List β} {h : β → γ} : ∀ {l : List α},
    ((l.flatMap g).map h).Nodup → ∀ {a b : α} {x : β}, a ∈ l → b ∈ l → x ∈ g a → x ∈ g b → a = b
  | [], _, _, _, _, ha, _, _, _ => by cases ha
  | c :: l, hn, a, b, x, ha, hb, hxa, hxb => by
    simp only [List.flatMap_cons, List.map_append, List.nodup_append] at hn
    have key : ∀ d ∈ l, x ∈ g c → x ∈ g d → False := fun d hd h1 h2 =>
      hn.2.2 _ (List.mem_map.mpr ⟨x, h1, rfl⟩) _
        (List.mem_map.mpr ⟨x, List.mem_flatMap.mpr ⟨d, hd, h2⟩, rfl⟩) rfl
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (key b hb' hxa hxb).elim
    · exact (key a ha' hxb hxa).elim
    · exact flatMap_unique hn.2.1 ha' hb' hxa hxb

/-- A reference is in one fragment of the program (sec-source-positions). -/
theorem frag_unique (hw : p.ok = true) {r : SiteRef} (hf : f ∈ p.frags) (hg : g ∈ p.frags)
    (h : r ∈ f.sites) (h' : r ∈ g.sites) : f = g := by
  simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact flatMap_unique hw.1.1.1.2 hf hg h h'

/-- **[derived.referenced-locally].** For every reference in a Svelte module or a component that
    denotes a derived variable (destructured or not): the warning `state_referenced_locally` is
    emitted at the reference if and only if
    * it is not the left operand of an assignment nor the operand of an update expression,
    * it is not inside an argument of a rune call `$derived(...)` or `$inspect(...)`, nor inside a
      fallback value of the pattern of a `$props()` declaration,
    * its closest enclosing function is that of the declaration of the variable, where the top level
      counts as one function, and a class field or a static block does not count, and
    * it is not in the template outside every function, except in the tags of
      decl.warn.referenced-locally. -/
theorem referenced_locally_iff (hok : check p = .ok ds) (h : Occ p f (.ident n s) anc)
    (hn : NotSpec anc) (hb : ¬ BindPos (f.role.isPattern = true) (.ident n s) anc)
    (hv : DerivedVar p g m b k anc') (hd : Denotes p s b) :
    ⟨.es .state_referenced_locally, s⟩ ∈ ds ↔
      ¬ Written p s ∧ ¬ InTrackedArgument p s ∧ ¬ InPropsFallback p s ∧
      SameFunction f anc g anc' ∧
      (f.place = .template → (∃ F ∈ anc, isFunc F = true) ∨ TagRead p f b) := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  obtain ⟨i, hv, hi⟩ := hv
  obtain ⟨r, d, hr, hrs, hres, _, hdm, hds, _, hdi, hde⟩ := hd.decl hw hv
  -- the site of the occurrence
  obtain ⟨Q, hQ, hs, hinv⟩ := reach hw h (.inl hn)
  have hsite : ∃ r' ∈ f.sites, r'.sp = s ∧
      r'.ctx.encl.map (·.sp) = funcSpans anc ++ f.ctx.encl.map (·.sp) := by
    cases Q with
    | decl k c e => obtain ⟨_, _, _, h1⟩ := hinv.2.2.2; simp_all [PPos.e]
    | node m st par c e =>
      simp only [PPos.e] at hQ
      subst hQ
      have hm : m ≠ .decl := fun h => hb (hinv.2.2.1 h)
      exact ⟨⟨n, s, c, st, par⟩, hs (by
        cases m <;> first | exact absurd rfl hm | simp [PPos.sites, sw]), rfl, hinv.2.1⟩
  obtain ⟨r', hr', hrs', henc⟩ := hsite
  obtain rfl := site_unique hw (mem_sites.mpr ⟨f, h.1, hr'⟩) hr (by rw [hrs, hrs'])
  obtain ⟨t, dsp, dcls, vsp, rest, hanc', hocc', hbt⟩ := hv
  have hsame := same_iff hw h hocc'
  -- the span is in one fragment only
  have hplace : (f.place = .template → (∃ F ∈ anc, isFunc F = true) ∨ TagRead p f b) ↔
      (!decide (f.place = .template) || decide (r'.ctx.encl.length > f.ctx.encl.length) ||
        p.tagReads f d) = true := by
    have hlen : r'.ctx.encl.length = (anc.filter isFunc).length + f.ctx.encl.length := by
      have := congrArg List.length henc
      simpa [funcSpans] using this
    have hfun : (∃ F ∈ anc, isFunc F = true) ↔ r'.ctx.encl.length > f.ctx.encl.length := by
      rw [hlen]
      constructor
      · rintro ⟨F, h1, h2⟩
        have := List.length_pos_of_mem (List.mem_filter.mpr ⟨h1, h2⟩)
        omega
      · intro h1
        obtain ⟨F, hF⟩ := List.exists_mem_of_length_pos (show 0 < (anc.filter isFunc).length by omega)
        exact ⟨F, (List.mem_filter.mp hF).1, (List.mem_filter.mp hF).2⟩
    have htag : TagRead p f b ↔ p.tagReads f d = true := by
      simp only [Prog.tagReads, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨d', hd', h1, h2⟩
        obtain rfl := decl_unique hw hd' hdm (by rw [h1, hds])
        exact h2
      · exact fun h2 => ⟨d, hdm, hds, h2⟩
    rw [hfun, htag]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hp : f.place = .template <;> simp [hp]
  rw [← written_iff, ← inTrackedArg_iff, ← inPropsFallback_iff, ← hsame, hplace, mem_diags,
    mem_constDiags, mem_bindDiags, mem_exportDiags, mem_warnDiags]
  have hwarn : p.warns f r' = true ↔ (¬ p.written s = true ∧ ¬ p.inTrackedArg s = true ∧
      ¬ p.inPropsFallback s = true ∧ (funcSpans anc ++ f.ctx.encl.map (·.sp)).head? =
        (funcSpans anc' ++ g.ctx.encl.map (·.sp)).head? ∧
      (!decide (f.place = .template) || decide (r'.ctx.encl.length > f.ctx.encl.length) ||
        p.tagReads f d) = true) := by
    have h1 : p.isDerivedInit d.init = true := by rw [hdi]; exact isDerivedInit_iff.mpr hi
    simp only [Prog.warns, hres, h1, henc, hde, hrs', Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', Bool.not_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1)
    · exact absurd h1 (not_rune_of_denotes hw hd _)
    · cases h1.1
    · cases h1.1
    · rcases h1 with h1 | h1 <;> cases h1.1
    · obtain ⟨_, f', hf', r, hr1, hr2, h1⟩ := h1
      obtain rfl := site_unique hw (mem_sites.mpr ⟨f', hf', hr1⟩) hr (by rw [hr2, hrs])
      obtain rfl := frag_unique hw hf' h.1 hr1 hr'
      exact hwarn.mp h1
  · exact fun h1 => .inr (.inr (.inr (.inr ⟨rfl, f, h.1, r', hr', hrs', hwarn.mpr h1⟩)))

/-- **[derived.override.const-binding]**, the last sentence: a `bind:` directive whose expression is
    a derived variable of a declaration that is not a `const` declaration, destructured or not, is
    accepted: no rule reports anything at the expression. -/
theorem let_binding_accepted (hok : check p = .ok ds) (hf : f ∈ p.frags) (hr : f.role = .bind)
    (hpl : f.place = .template) (he : f.root = .ident n s) (hv : DerivedVar p g m b k anc')
    (hd : Denotes p s b) (hk : k ≠ .const_) (c : UCode) : ⟨c, s⟩ ∉ ds := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  obtain ⟨i, hv, _⟩ := hv
  obtain ⟨r, d, hrs, hsp, _, hl, _, _, hc, _⟩ := hd.decl hw hv
  have hx : s ∉ p.exports.map (·.1) ++ p.illegalDefaults := by
    simp only [Prog.ok, Prog.okSpans, Bool.and_eq_true, List.all_eq_true] at hw
    have := (hw.1.1.1.1.2.2 f hf).2
    rw [hr, he] at this
    intro h
    simp [spanIn_iff.mpr h] at this
  simp only [mem_diags, mem_constDiags, mem_bindDiags, mem_exportDiags, mem_warnDiags, hl,
    Option.any_some, isConst_var hc]
  rintro (h | h | h | (h | h) | ⟨_, f', hf', r', hr', hs', hwn⟩)
  · exact not_rune_of_denotes hw hd _ h
  · exact hk h.2.2
  · exact hk h.2.2
  · obtain ⟨_, d, h, _⟩ := h
    exact hx (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))
  · exact hx (List.mem_append_right _ h.2)
  · have hsite : (⟨n, s, f.ctx, [], .other⟩ : SiteRef) ∈ f.sites := by
      simp [Frag.sites, hr, he, sw, Role.smode]
    obtain rfl := site_unique hw (mem_sites.mpr ⟨f', hf', hr'⟩) (mem_sites.mpr ⟨f, hf, hsite⟩) hs'
    obtain rfl := frag_unique hw hf' hf hr' hsite
    unfold Prog.warns at hwn
    split at hwn
    · cases hwn
    · simp [Prog.tagReads, hpl, hr] at hwn

end SvelteStatic.Pkg05DerivedEffects01
