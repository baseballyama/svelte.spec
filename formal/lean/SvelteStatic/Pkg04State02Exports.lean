/-
  Annex D.5 (SvelteStatic), package 04-state-02: the exports of state variables
  (sec-state-exports): `state_invalid_export` is reported at an exported name if and only if it
  denotes a state variable that is reassigned, for each form of export, in Svelte modules and in both
  scripts of a component (state.export.reassigned, state.export.reassigned-specifier,
  state.export.module-script, state.export.instance-script, state.export.not-reassigned).
-/
import SvelteStatic.Pkg04State02Placement

namespace SvelteStatic.Pkg04State02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-- The initializer `i` is a rune call of `$state` or `$state.raw` (sec-state-variables). -/
def IsStateCall (p : Prog) (i : List Es) : Prop :=
  ∃ r s callee args o cs, (r = .state ∨ r = .stateRaw) ∧ i = [.call callee args o cs] ∧
    StateRuneCallee r s callee ∧ p.runeAt s = true

/-- The test of `check` for the declarator of a state variable is exact (sec-state-variables). -/
theorem isStateInit_iff {p : Prog} {i : List Es} : isStateInit p i = true ↔ IsStateCall p i := by
  constructor
  · intro h
    unfold isStateInit at h
    split at h
    · rename_i f args o cs
      unfold stateCallee at h
      split at h
      · exact ⟨.state, _, _, _, _, _, .inl rfl, rfl, rfl, by simpa using h⟩
      · exact ⟨.stateRaw, _, _, _, _, _, .inr rfl, rfl, ⟨_, rfl⟩, by simpa using h⟩
      · simp at h
    · cases h
  · rintro ⟨r, s, callee, args, o, cs, hr, rfl, hc, hs⟩
    rcases hr with rfl | rfl
    · simp only [StateRuneCallee] at hc; subst hc
      simpa [isStateInit, stateCallee] using hs
    · obtain ⟨ms, rfl⟩ := hc
      simpa [isStateInit, stateCallee] using hs

/-- The identifier `n` at the span `s` is the target of an assignment expression or of an update
    expression anywhere in the program, or an element of a destructuring assignment pattern (with or
    without a default, or a rest element), or the expression of a `bind:` directive
    (sec-state-variables). The object of a member expression is not such a target
    (`boundIds` of a member expression is empty). -/
def Target (p : Prog) (n : String) (s : Span) : Prop :=
  (∃ f x anc t, Occ p f x anc ∧ (n, s) ∈ boundIds t ∧
    ((∃ op v sp, x = .assign op t v sp) ∨ ∃ sp, x = .update t sp)) ∨
  ∃ f ∈ p.frags, f.role = .bind ∧ f.root = .ident n s

/-- **The binding declared at the span `b` is reassigned** (sec-state-variables): a target of an
    assignment, an update or a `bind:` directive, anywhere in the module or component, denotes it
    (ResolveBinding, `Denotes`). -/
def Reassigned (p : Prog) (b : Span) : Prop := ∃ n s, Target p n s ∧ Denotes p s b

theorem mem_reassigns {p : Prog} {n : String} {s : Span} :
    (n, s) ∈ reassigns p ↔ Target p n s := by
  simp only [reassigns, Target, List.mem_append, List.mem_flatMap,
    Pkg05DerivedEffects01.mem_nodes_iff]
  constructor
  · rintro (⟨x, ⟨f, anc, h⟩, hx⟩ | ⟨f, hf, hx⟩)
    · split at hx
      · exact .inl ⟨f, _, anc, _, h, hx, .inl ⟨_, _, _, rfl⟩⟩
      · exact .inl ⟨f, _, anc, _, h, hx, .inr ⟨_, rfl⟩⟩
      · cases hx
    · split at hx
      · rename_i hr he
        simp only [List.mem_singleton, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact .inr ⟨f, hf, hr, he⟩
      · cases hx
  · rintro (⟨f, x, anc, t, h, hx, ⟨op, v, sp, rfl⟩ | ⟨sp, rfl⟩⟩ | ⟨f, hf, hr, he⟩)
    · exact .inl ⟨_, ⟨f, anc, h⟩, hx⟩
    · exact .inl ⟨_, ⟨f, anc, h⟩, hx⟩
    · exact .inr ⟨f, hf, by simp [hr, he]⟩

variable {p : Prog} {f g : Frag} {n m : String} {s b : Span} {k : VarKind} {i anc anc' : List Es}
  {ds : List UDiag}

theorem denotes_iff (hw : p.ok = true) :
    Denotes p s b ↔ ∃ d, p.lookup s = some d ∧ d.sp = b := by
  constructor
  · rintro ⟨r, hr, rfl, d, hd, h⟩
    exact ⟨d, by rw [lookup_site hw hr, hd], h⟩
  · rintro ⟨d, hd, h⟩
    unfold Prog.lookup at hd
    cases hf : p.sites.find? (fun r => decide (r.sp = s)) with
    | none => rw [hf] at hd; cases hd
    | some r =>
      rw [hf] at hd
      exact ⟨r, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, d, hd, h⟩

/-- The test of `check` for a reassigned variable is exact (sec-state-variables). -/
theorem isReassigned_iff (hw : p.ok = true) {d : Decl} :
    isReassigned p d = true ↔ Reassigned p d.sp := by
  simp only [isReassigned, List.any_eq_true, Prod.exists, mem_reassigns, Reassigned,
    denotes_iff hw]
  constructor
  · rintro ⟨n, s, h, h1⟩
    cases hl : p.lookup s with
    | none => rw [hl] at h1; cases h1
    | some d' => rw [hl] at h1; exact ⟨n, s, h, d', hl, by simpa using h1⟩
  · rintro ⟨n, s, h, d', hl, h1⟩
    exact ⟨n, s, h, by rw [hl]; simpa using h1⟩

/-- An exported name is not a rune reference: no early error of a rune is reported at it. -/
theorem stateDiags_not_exported (hw : p.ok = true) (h : s ∈ p.exports.map (·.1)) (c : UCode) :
    ⟨c, s⟩ ∉ stateDiags p ∧ ⟨c, s⟩ ∉ p.runeDiags := by
  constructor <;> intro hm <;> obtain ⟨r, hr, h1⟩ := List.mem_flatMap.mp hm <;> split at h1
  · rename_i hc
    obtain ⟨_, _, h2⟩ := List.mem_map.mp h1
    simp only [UDiag.mk.injEq] at h2
    simp only [Bool.and_eq_true] at hc
    exact rune_not_exported hw hr hc.2 (by rw [h2.2]; exact h)
  · cases h1
  · rename_i hc
    obtain ⟨_, _, h2⟩ := List.mem_map.mp h1
    simp only [UDiag.mk.injEq] at h2
    simp only [Bool.and_eq_true] at hc
    exact rune_not_exported hw hr hc.2 (by rw [h2.2]; exact h)
  · cases h1

/-- `state_invalid_export` at an exported name, from the declaration `d` that it exports
    (sec-state-exports). -/
theorem export_iff (hok : check p = .ok ds) {d : Decl} (h : (s, some d) ∈ p.exports) :
    ⟨.base .state_invalid_export, s⟩ ∈ ds ↔ IsStateCall p d.init ∧ Reassigned p d.sp := by
  obtain ⟨hw, _, rfl⟩ := ok_of_check hok
  have hx : s ∈ p.exports.map (·.1) := List.mem_map.mpr ⟨_, h, rfl⟩
  have hs := stateDiags_not_exported hw hx (.base .state_invalid_export)
  rw [mem_diags, Pkg05DerivedEffects01.mem_diags, mem_constDiags, mem_bindDiags,
    Pkg05DerivedEffects01.mem_exportDiags, mem_warnDiags, mem_exportDiags, ← isStateInit_iff,
    ← isReassigned_iff hw]
  simp only [hs, false_or]
  constructor
  · rintro ((h1 | h1 | (h1 | h1) | h1) | ⟨_, d', h1, h2⟩)
    · cases h1.1
    · cases h1.1
    · cases h1.1
    · cases h1.1
    · cases h1.1
    · cases export_unique hw h h1; exact h2
  · exact fun h1 => .inr ⟨trivial, d, h, h1⟩

/-- What can be reported at an exported name (sec-state-exports, sec-script-exports-early-errors): the
    two rules about the exported variable, the warning about reads, and the rule about default
    exports of component scripts. -/
theorem export_codes (hok : check p = .ok ds) (h : s ∈ p.exports.map (·.1)) {c : UCode}
    (hc : ⟨c, s⟩ ∈ ds) : c = .base .state_invalid_export ∨ c = .base .derived_invalid_export ∨
      c = .es .state_referenced_locally ∨
      (c = .base .module_illegal_default_export ∧ s ∈ p.illegalDefaults) := by
  obtain ⟨hw, hch, rfl⟩ := ok_of_check hok
  have hs := stateDiags_not_exported hw h c
  rw [mem_diags, Pkg05DerivedEffects01.mem_diags, mem_constDiags, mem_bindDiags,
    Pkg05DerivedEffects01.mem_exportDiags, mem_warnDiags, mem_exportDiags] at hc
  simp only [hs, false_or] at hc
  rcases hc with (h1 | h1 | (h1 | h1) | h1) | h1
  · exfalso
    obtain ⟨_, ⟨n, h1⟩, _⟩ := h1
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    simp only [okChains, Bool.and_eq_true, List.all_eq_true] at hch
    have := hch.2 x hx
    have h2 : spanIn x.1 (p.assigned.map (·.2)) = true :=
      spanIn_iff.mpr (List.mem_map.mpr ⟨(n, x.1), mem_assigned.mpr h1, rfl⟩)
    rw [h2] at this
    cases this
  · exfalso
    obtain ⟨_, ⟨f, hf, n, hr, he⟩, _⟩ := h1
    simp only [Prog.ok, Prog.okSpans, Bool.and_eq_true, List.all_eq_true] at hw
    have := (hw.1.1.1.1.2.2 f hf).2
    simp only [hr, he] at this
    rw [spanIn_iff.mpr (List.mem_append_left _ h)] at this
    cases this
  · exact .inr (.inl h1.1)
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inr (.inl h1.1))
  · exact .inl h1.1

/-- An initializer is not both a call of `$state` and a call of `$derived`. (sec-getrunename) -/
theorem not_derived_of_state (h : IsStateCall p i) : ¬ IsDerivedCall p i := by
  rintro ⟨r', s', callee', args', o', cs', hr', rfl, hc', _⟩
  obtain ⟨r, s, callee, args, o, cs, hr, he, hc, _⟩ := h
  cases he
  rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;>
    simp only [StateRuneCallee, RuneCallee] at hc hc'
  · rw [hc] at hc'; simp at hc'
  · obtain ⟨_, h1⟩ := hc'; rw [hc] at h1; cases h1
  · obtain ⟨_, h1⟩ := hc; rw [h1] at hc'; cases hc'
  · obtain ⟨_, h1⟩ := hc; obtain ⟨_, h2⟩ := hc'; rw [h1] at h2; simp at h2

/-! ## The forms of exports -/

/-- **An export that sec-state-exports constrains**: the name at the span `s` exports the variable
    declared at the span `b` by a declarator with the initializer `i`.
    * `declaration`: `export let`, `export const` or `export var` of any script or module, whose
      pattern binds the name (`s = b`);
    * `specifier`: `export { n }` or `export { n as e }` of a Svelte module or of the module script,
      whose local name `n` resolves to the variable;
    * `default_`: `export default n` of a Svelte module. -/
inductive Exports (p : Prog) : Span → Span → List Es → Prop
  | declaration {f : Frag} {k : VarKind} {dcls : List Es} {vsp esp dsp b : Span} {t : Es}
      {i : List Es} {n : String} : f ∈ p.frags → f.role = .stmt →
      f.root = .node "ExportNamedDeclaration" [.varDecl k dcls vsp] esp →
      .declarator t i dsp ∈ dcls → (n, b) ∈ boundIds t → Exports p b b i
  | specifier {f g : Frag} {ls : List Es} {esp s b : Span} {n m : String} {d : Decl} {k : VarKind}
      {i anc : List Es} : f ∈ p.frags → f.role = .stmt →
      (f.place = .svelteModule ∨ f.place = .moduleScript) → f.root = .exportNamed ls esp →
      .ident n s ∈ ls → resolveIn p.decls f.ctx.chain n = some d → d.sp = b →
      DeclaredVar p g m b k i anc → Exports p s b i
  | default_ {f g : Frag} {esp s b : Span} {n m : String} {d : Decl} {k : VarKind}
      {i anc : List Es} : f ∈ p.frags → f.role = .stmt → f.place = .svelteModule →
      f.root = .node "ExportDefaultDeclaration" [.ident n s] esp →
      resolveIn p.decls f.ctx.chain n = some d → d.sp = b →
      DeclaredVar p g m b k i anc → Exports p s b i

/-- Every form of export is in the list of exports of the program, with the declaration that it
    exports. (sec-state-exports) -/
theorem Exports.mem (hw : p.ok = true) (h : Exports p s b i) :
    ∃ d, (s, some d) ∈ p.exports ∧ d.sp = b ∧ d.init = i := by
  cases h with
  | @declaration f k dcls vsp esp dsp _ t _ n hf hr he hd hb =>
    have hv : DeclaredVar p f n s k i [.varDecl k dcls vsp, f.root] :=
      ⟨t, dsp, dcls, vsp, _, rfl, ⟨hf, .kid (y := .varDecl k dcls vsp)
        (by rw [he]; simp [Es.children]) (.kid hd (.refl _ _))⟩, hb⟩
    obtain ⟨d, hm, _, hs, _, hi, _⟩ := hv.decl hw
    have hat : p.declAt s = some d := by
      unfold Prog.declAt
      cases h : p.decls.find? (fun x => decide (x.sp = s)) with
      | none =>
        simp only [List.find?_eq_none, decide_eq_true_eq] at h
        exact absurd hs (h d hm)
      | some x =>
        have h1 := List.mem_of_find?_eq_some h
        have h2 := List.find?_some h
        simp only [decide_eq_true_eq] at h2
        rw [decl_unique hw h1 hm (by rw [h2, hs])]
    refine ⟨d, List.mem_flatMap.mpr ⟨f, hf, ?_⟩, hs, hi⟩
    simp only [Prog.exportsOf, hr, he]
    refine List.mem_flatMap.mpr ⟨_, hd, List.mem_map.mpr ⟨(n, s), hb, ?_⟩⟩
    simp [hat]
  | @specifier f g ls esp _ _ n m d k _ anc hf hr hpl he hl hres hs hv =>
    obtain ⟨d', hm, _, h1, _, hi, _⟩ := hv.decl hw
    obtain rfl := decl_unique hw hm (resolveIn_mem hres) (by rw [h1, hs])
    refine ⟨d', List.mem_flatMap.mpr ⟨f, hf, ?_⟩, hs, hi⟩
    have : (f.place == .svelteModule || f.place == .moduleScript) = true := by
      rcases hpl with h | h <;> rw [h] <;> decide
    simp only [Prog.exportsOf, hr, he, this, ite_true]
    exact List.mem_filterMap.mpr ⟨_, hl, by simp [hres]⟩
  | @default_ f g esp _ _ n m d k _ anc hf hr hpl he hres hs hv =>
    obtain ⟨d', hm, _, h1, _, hi, _⟩ := hv.decl hw
    obtain rfl := decl_unique hw hm (resolveIn_mem hres) (by rw [h1, hs])
    refine ⟨d', List.mem_flatMap.mpr ⟨f, hf, ?_⟩, hs, hi⟩
    have : (f.place == .svelteModule) = true := by rw [hpl]; decide
    simp [Prog.exportsOf, hr, he, this, hres]

/-- **[state.export.reassigned], [state.export.reassigned-specifier], [state.export.module-script],
    [state.export.instance-script], [state.export.not-reassigned].** For every export (`Exports`) of
    a Svelte module or of a component: `state_invalid_export` is reported at the exported name if and
    only if the exported variable is a state variable (declared with `$state` or `$state.raw`,
    destructured or not) that is reassigned anywhere in the module or component, in a script, in a
    function or in the template. -/
theorem invalid_export_iff (hok : check p = .ok ds) (h : Exports p s b i) :
    ⟨.base .state_invalid_export, s⟩ ∈ ds ↔ IsStateCall p i ∧ Reassigned p b := by
  obtain ⟨d, h1, rfl, rfl⟩ := h.mem (ok_of_check hok).1
  exact export_iff hok h1

/-- **[state.export.not-reassigned]**, the accepting side: the export of a state variable that is
    never reassigned, whatever its initial value is (the arguments of the call are arbitrary) and
    whatever is done to its properties, causes no error at the exported name. (The warning
    `state_referenced_locally` is no error; `module_illegal_default_export` applies to the names
    that the scripts of a component export as `default`, whatever they are,
    source.export.default-specifier.) -/
theorem not_reassigned_accepted (hok : check p = .ok ds) (h : Exports p s b i)
    (hs : IsStateCall p i) (hn : ¬ Reassigned p b) {c : UCode} (hc : ⟨c, s⟩ ∈ ds) :
    c = .es .state_referenced_locally ∨
      (c = .base .module_illegal_default_export ∧ s ∈ p.illegalDefaults) := by
  obtain ⟨d, h1, rfl, rfl⟩ := h.mem (ok_of_check hok).1
  rcases export_codes hok (List.mem_map.mpr ⟨_, h1, rfl⟩) hc with rfl | rfl | h2
  · exact absurd ((export_iff hok h1).mp hc).2 hn
  · exfalso
    obtain ⟨hw, hch, rfl⟩ := ok_of_check hok
    have h05 : Pkg05DerivedEffects01.check p = .ok p.diags := by
      simp [Pkg05DerivedEffects01.check, hw]
    refine not_derived_of_state hs ((Pkg05DerivedEffects01.export_iff h05 h1).mp ?_)
    rcases mem_diags.mp hc with h2 | h2 | h2
    · exact h2
    · exact absurd h2 (stateDiags_not_exported hw (List.mem_map.mpr ⟨_, h1, rfl⟩) _).1
    · cases (mem_exportDiags.mp h2).1
  · exact h2

/-- An assignment to a property of a variable is not a reassignment of it (sec-state-variables: "not a
    member of it"): every target of the program that is reported in `Target` comes from an identifier
    of a target pattern, and a member expression has none. (state.export.not-reassigned) -/
theorem member_no_target {ob : Es} {pr : List Es} {ky : Key} {sp : Span} :
    (n, s) ∉ boundIds (.member ob pr ky sp) := by simp [boundIds]

/-! ## Export specifiers of the instance script -/

/-- **[state.export.instance-script]**, the last sentence: an export specifier `export { n }` or
    `export { n as e }` of the instance script, whatever it exports, does not cause
    `state_invalid_export` nor any other diagnostic, also not for a variable that is exported by its
    declaration: the diagnostics of the component with it are those of the component without it. -/
theorem instance_specifier_accepted {fs gs : List Frag} {ls : List Es} {esp : Span}
    (hfr : p.frags = fs ++ f :: gs) (hr : f.role = .stmt) (hpl : f.place = .instanceScript)
    (he : f.root = .exportNamed ls esp) (hok : check p = .ok ds) :
    check (p.with (fs ++ gs)) = .ok ds := by
  obtain ⟨hw, hch, rfl⟩ := ok_of_check hok
  have h05 : Pkg05DerivedEffects01.check p = .ok p.diags := by
    simp [Pkg05DerivedEffects01.check, hw]
  obtain ⟨hw', hd⟩ := Pkg05DerivedEffects01.ok_of_check
    (Pkg05DerivedEffects01.instance_specifier_accepted hfr hr hpl he h05)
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
  have q6 : q.frags = fs ++ gs := rfl
  have hresolve : q.resolve = p.resolve := by funext r; simp only [Prog.resolve, h2]
  have hlookup : q.lookup = p.lookup := by funext s; simp only [Prog.lookup, h1, hresolve]
  have hsub : q.isSub = p.isSub := by
    funext n
    simp only [Prog.isSub, h2]; rfl
  have hfree : q.isFreeRune = p.isFreeRune := by
    funext r; simp only [Prog.isFreeRune, hresolve, hsub]
  have q2 : q.storeChain = p.storeChain := rfl
  have hmode : q.runes = p.runes := by
    simp only [Prog.runes, show q.runesOff = p.runesOff from rfl, q2, h1, hfree,
      show q.runesOn = p.runesOn from rfl]
  have hrune : q.isRune = p.isRune := by
    funext r; simp only [Prog.isRune, Prog.outsideInstance, hresolve, hsub, hmode, q2]
  have hruneAt : q.runeAt = p.runeAt := by funext s; simp only [Prog.runeAt, h1, hrune]
  have hinit : isStateInit q = isStateInit p := by
    funext i; unfold isStateInit; rw [hruneAt]
  have hexps : q.exports = p.exports := by
    have hE : q.exportsOf = p.exportsOf := by
      funext f; unfold Prog.exportsOf Prog.declAt; rw [h2]
    have hf0 : p.exportsOf f = [] := by
      have : (f.place == .svelteModule || f.place == .moduleScript) = false := by
        rw [hpl]; decide
      simp [Prog.exportsOf, hr, he, this]
    simp only [Prog.exports, hE, q6, hfr, List.flatMap_append, List.flatMap_cons, hf0,
      List.nil_append]
  have hassigned : q.assigned = p.assigned :=
    (hflat _ (fun _ _ => rfl) (by rw [he])).symm
  have hre : reassigns q = reassigns p := by
    unfold reassigns
    congr 1
    · exact (hflat _ (fun _ _ => rfl) (by rw [he])).symm
    · simp [q6, hfr, hr]
  have hisre : isReassigned q = isReassigned p := by
    funext d; unfold isReassigned; rw [hre, hlookup]
  have hch' : okChains q = true := by
    simp only [okChains, Bool.and_eq_true, List.all_eq_true, hexps, hassigned] at hch ⊢
    refine ⟨⟨fun x hx => hch.1.1 x ?_, fun x hx => hch.1.2 x ?_⟩, hch.2⟩
    · rw [hnodes'] at hx; rw [hnodes]
      simp only [List.mem_append] at hx ⊢
      rcases hx with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rw [q6] at hx; rw [hfr]
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h | h
      · exact .inl h
      · exact .inr (.inr h)
  have hdiags : diags q = diags p := by
    have h3 : q.diags = p.diags := hd.symm
    simp only [diags, h3, stateDiags, exportDiags, h1, hrune, hexps, hinit, hisre]
  show check q = _
  have hw'' : q.ok = true := hw'
  simp only [check, hw'', hch', Bool.and_self, ite_true, hdiags]

/-! ## Svelte modules and components -/

variable {tree : Js → List Es} {opt : Option Bool} {c : Component}

/-- The program of the script `sc` of a component has the erased tree of each of its statements, at
    the place of the script. (sec-script-content, ts.erase.static) -/
theorem script_frag_erase {sc : Script} {e : Es} (he : e ∈ tree sc.content) :
    (moduleScript c = some sc → ∃ f ∈ (componentProg tree opt c).erase.frags,
      f.role = .stmt ∧ f.place = .moduleScript ∧ f.root = Pkg05DerivedEffects01.erase e) ∧
    (instanceScript c = some sc → ∃ f ∈ (componentProg tree opt c).erase.frags,
      f.role = .stmt ∧ f.place = .instanceScript ∧ f.root = Pkg05DerivedEffects01.erase e) := by
  obtain ⟨h1, h2⟩ := script_frag (tree := tree) (opt := opt) (c := c) he
  exact ⟨fun h => ⟨_, erase_frag (h1 h), rfl, rfl, rfl⟩,
    fun h => ⟨_, erase_frag (h2 h), rfl, rfl, rfl⟩⟩

/-- **[state.export.reassigned]** for the exported declarations of a Svelte module: for every
    statement `export let/const/var ...` of the module and every name bound by a declarator of it,
    `state_invalid_export` is reported at the name if and only if the declarator is a rune call of
    `$state` or `$state.raw` and the name is reassigned anywhere in the module. -/
theorem module_declaration_iff {roots : List Es} {e t : Es} {dcls : List Es} {vsp esp dsp : Span}
    (hok : checkTs (moduleProg roots) = .ok ds) (hm : e ∈ roots)
    (he : Pkg05DerivedEffects01.erase e = .node "ExportNamedDeclaration" [.varDecl k dcls vsp] esp)
    (hd : .declarator t i dsp ∈ dcls) (hb : (n, b) ∈ boundIds t) :
    ⟨.base .state_invalid_export, b⟩ ∈ ds ↔
      IsStateCall (moduleProg roots).erase i ∧ Reassigned (moduleProg roots).erase b :=
  invalid_export_iff hok (.declaration (erase_frag (List.mem_map.mpr ⟨e, hm, rfl⟩)) rfl he hd hb)

/-- **[state.export.module-script]** and **[state.export.instance-script]** for the exported
    declarations of either script of a component: `state_invalid_export` is reported at an exported
    name if and only if its declarator is a rune call of `$state` or `$state.raw` and the name is
    reassigned anywhere in the component: in either script, in a function or in the template, by an
    assignment, an update or a `bind:` directive. -/
theorem component_declaration_iff {sc : Script} {e t : Es} {dcls : List Es} {vsp esp dsp : Span}
    (hok : checkTs (componentProg tree opt c) = .ok ds)
    (hsc : moduleScript c = some sc ∨ instanceScript c = some sc) (hm : e ∈ tree sc.content)
    (he : Pkg05DerivedEffects01.erase e = .node "ExportNamedDeclaration" [.varDecl k dcls vsp] esp)
    (hd : .declarator t i dsp ∈ dcls) (hb : (n, b) ∈ boundIds t) :
    ⟨.base .state_invalid_export, b⟩ ∈ ds ↔
      IsStateCall (componentProg tree opt c).erase i ∧
        Reassigned (componentProg tree opt c).erase b := by
  obtain ⟨h1, h2⟩ := script_frag_erase (tree := tree) (opt := opt) (c := c) hm
  obtain ⟨f, hf, hr, _, hroot⟩ : ∃ f ∈ (componentProg tree opt c).erase.frags,
      f.role = .stmt ∧ True ∧ f.root = Pkg05DerivedEffects01.erase e := by
    rcases hsc with h | h
    · obtain ⟨f, hf, hr, _, hroot⟩ := h1 h; exact ⟨f, hf, hr, trivial, hroot⟩
    · obtain ⟨f, hf, hr, _, hroot⟩ := h2 h; exact ⟨f, hf, hr, trivial, hroot⟩
  exact invalid_export_iff hok (.declaration hf hr (by rw [hroot, he]) hd hb)

/-- **[state.export.reassigned-specifier]** in the module script of a component: for every
    `export { n }` or `export { n as e }` whose local name resolves, in the module scope, to a
    variable declared by a declarator with the initializer `i`: `state_invalid_export` is reported at
    the local name if and only if the variable is a reassigned state variable. -/
theorem component_specifier_iff {sc : Script} {e : Es} {ls : List Es} {esp : Span} {d : Decl}
    (hok : checkTs (componentProg tree opt c) = .ok ds) (hsc : moduleScript c = some sc)
    (hm : e ∈ tree sc.content) (he : Pkg05DerivedEffects01.erase e = .exportNamed ls esp)
    (hl : .ident n s ∈ ls)
    (hres : resolveIn (componentProg tree opt c).erase.decls [moduleScope] n = some d)
    (hv : DeclaredVar (componentProg tree opt c).erase g m d.sp k i anc) :
    ⟨.base .state_invalid_export, s⟩ ∈ ds ↔
      IsStateCall (componentProg tree opt c).erase i ∧
        Reassigned (componentProg tree opt c).erase d.sp :=
  invalid_export_iff hok (.specifier
    (erase_frag ((script_frag (tree := tree) (opt := opt) (c := c) hm).1 hsc)) rfl (.inr rfl) he hl
    hres rfl hv)

/-- **[state.export.reassigned-specifier]** in a Svelte module: the same for every export specifier
    and for `export default n`. -/
theorem module_reference_iff {roots : List Es} {e : Es} {esp : Span} {d : Decl}
    (hok : checkTs (moduleProg roots) = .ok ds) (hm : e ∈ roots)
    (he : (∃ ls, Pkg05DerivedEffects01.erase e = .exportNamed ls esp ∧ .ident n s ∈ ls) ∨
      Pkg05DerivedEffects01.erase e = .node "ExportDefaultDeclaration" [.ident n s] esp)
    (hres : resolveIn (moduleProg roots).erase.decls [outerScope] n = some d)
    (hv : DeclaredVar (moduleProg roots).erase g m d.sp k i anc) :
    ⟨.base .state_invalid_export, s⟩ ∈ ds ↔
      IsStateCall (moduleProg roots).erase i ∧ Reassigned (moduleProg roots).erase d.sp := by
  have hf := erase_frag (p := moduleProg roots) (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rcases he with ⟨ls, he, hl⟩ | he
  · exact invalid_export_iff hok (.specifier hf rfl (.inl rfl) he hl hres rfl hv)
  · exact invalid_export_iff hok (.default_ hf rfl rfl he hres rfl hv)

/-- **[state.export.instance-script]**, the last sentence, for the executable's check of a component:
    when the statement `e` of the instance script is an export specifier list, the component without
    that statement has the same diagnostics. (`fs` and `gs` are the other fragments.) -/
theorem component_instance_specifier {sc : Script} {e : Es} {ls : List Es} {esp : Span}
    (hok : checkTs (componentProg tree opt c) = .ok ds) (hsc : instanceScript c = some sc)
    (hm : e ∈ tree sc.content) (he : Pkg05DerivedEffects01.erase e = .exportNamed ls esp) :
    ∃ fs f gs, (componentProg tree opt c).erase.frags = fs ++ f :: gs ∧
      f.root = .exportNamed ls esp ∧ f.place = .instanceScript ∧
      check ((componentProg tree opt c).erase.with (fs ++ gs)) = .ok ds := by
  obtain ⟨f, hf, hr, hpl, hroot⟩ :=
    (script_frag_erase (tree := tree) (opt := opt) (c := c) hm).2 hsc
  obtain ⟨fs, gs, hfr⟩ := List.append_of_mem hf
  exact ⟨fs, f, gs, hfr, by rw [hroot, he], hpl,
    instance_specifier_accepted hfr hr hpl (by rw [hroot, he]) hok⟩

end SvelteStatic.Pkg04State02
