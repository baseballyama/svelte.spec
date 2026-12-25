/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: `$$props` and `$$restProps` as bindings of
  the instance scope of a legacy component (legacy.props.dollar-props-scope).

  `SvelteStatic.Analysis` leaves references to the two names unresolved and lets
  `isExportableSnippet` treat them as instance bindings by their names. This module states the
  requirement as it is written: `withProps` adds the two bindings to the instance scope of a scope
  chain, `legacyRefs` resolves every reference of the component in these chains, and
  `exportableIn` is IsExportableSnippet (sec-isexportablesnippet) over such references, without a
  special case.

  * `dollar_props_resolves`: a reference to `$$props` or `$$restProps` in the instance script or
    the template that no other binding shadows resolves to the binding of the instance scope;
    `dollar_props_shadowed` and `dollar_props_module` are the other two cases, and
    `other_names_kept` says that nothing else changes;
  * `exportable_agrees`: `exportableIn` gives the answer that the check uses, for every snippet;
  * `dollar_props_snippet_rejected`: an export specifier of a snippet that references one of the
    two names, directly or through another snippet, is `snippet_invalid_export`.

  The subcommand `check-legacy-script` runs `legacyRefs`, `exportableIn` and the check.
-/
import SvelteStatic.Pkg91AnnexBLegacy03
import SvelteStatic.Pkg01SourceText03Snippet
import SvelteStatic.Pkg03Scoping02Shadow

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteStatic.Pkg01SourceText03 (ReportedAt SnippetOk ModuleSpecifier TemplateSnippet InSnippet
  Reaches Allowed Exportable snippet_iff isExportable_iff)

/-- The two names (sec-legacy-props-objects). -/
def propsNames : List String := ["$$props", "$$restProps"]

/-- A position after every snippet block at the top level of the template. -/
def outside (c : Component) : Nat := ((rootSnippets c).map (fun s => s.span.stop)).sum + 1

/-- The binding of the instance scope for `$$props` or `$$restProps` (legacy.props.dollar-props-scope).
    No declaration of the source introduces it: its position is after every snippet. -/
def propsBinding (c : Component) (n : String) : Binding :=
  { name := n, span := ⟨outside c, outside c⟩, form := .let_, scope := .instance }

/-- The part of the instance scope that holds the two bindings. As for the snippets that the
    instance script sees (`topSnippetFrame`), the model writes the instance scope as several
    frames. -/
def propsFrame (c : Component) : Frame :=
  { kind := .instance, bindings := propsNames.map (propsBinding c) }

/-- A scope chain in which the instance scope also has the bindings `$$props` and `$$restProps`: the
    frame `propsFrame` stands before the module scope, the last frame of a chain. A chain without
    an instance scope (that of the module script) does not change. -/
def withProps (c : Component) (env : Env) : Env :=
  if env.any (fun fr => decide (fr.kind = .instance)) then
    env.dropLast ++ propsFrame c :: env.getLast?.toList
  else env

/-- The reference in a scope chain with the two bindings. -/
def propsRef (c : Component) (r : RefOcc) : RefOcc :=
  { r with occ := { r.occ with env := withProps c r.occ.env } }

/-- The references of a component, resolved as in a legacy component
    (legacy.props.dollar-props-scope); in runes mode the two bindings do not exist
    (sec-mode-early-errors). -/
def legacyRefs (x : Ctx) : List RefOcc := if x.runes then x.refs else x.refs.map (propsRef x.c)

/-- IsExportableSnippet (sec-isexportablesnippet) over references whose bindings are those of the
    scope chains: step 3.c lets only bindings of the module scope pass, and `$$props` has no case
    of its own (compare `isExportableSnippet`). -/
def exportableIn (refs : List RefOcc) (roots : List SnippetBlock) :
    Nat → List String → SnippetBlock → Bool
  | 0, _, _ => false
  | fuel + 1, visited, s =>
    (refs.filter (fun r => s.span.contains r.ref.span)).all (fun r =>
      match r.binding with
      | none => !(r.name.startsWith "$" && r.name != "$" && !r.name.startsWith "$$")
      | some b =>
        b.scope == .module || s.span.contains b.span ||
        (b.form == .snippet && b.scope == .template &&
          (visited.contains b.name ||
            match roots.find? (·.name.name == b.name) with
            | some s' => exportableIn refs roots fuel (b.name :: visited) s'
            | none => false)))

/-! ## Resolution -/

theorem propsFrame_lookup (c : Component) (n : String) :
    (propsFrame c).lookup n = if n ∈ propsNames then some (propsBinding c n) else none := by
  unfold Frame.lookup propsFrame
  by_cases h1 : n = "$$props"
  · subst h1; simp [propsNames, propsBinding]
  · by_cases h2 : n = "$$restProps"
    · subst h2; simp [propsNames, propsBinding]
    · have e1 : ("$$props" == n) = false := by simpa using Ne.symm h1
      have e2 : ("$$restProps" == n) = false := by simpa using Ne.symm h2
      simp [propsNames, propsBinding, h1, h2, e1, e2]

theorem resolve_append (n : String) (b : Env) : ∀ a : Env,
    resolve (a ++ b) n = (resolve a n).or (resolve b n)
  | [] => by simp [resolve]
  | fr :: a => by
    have ih := resolve_append n b a
    rw [List.cons_append]
    unfold resolve
    cases h : fr.lookup n with
    | some _ => rfl
    | none =>
      simp only
      rw [ih]
      cases b <;> rfl

/-- Resolution in a chain of a component: the frames up to the instance scope, then the two
    bindings, then the module scope. -/
theorem resolve_withProps (st : JsStatic) (c : Component) (pre : Env) (n : String) :
    resolve (withProps c (pre ++ instanceScopeEnv st c)) n =
      ((resolve (pre ++ [instanceFrame st c]) n).or ((propsFrame c).lookup n)).or
        ((moduleFrame c).lookup n) := by
  have h1 : (pre ++ instanceScopeEnv st c).any (fun fr => decide (fr.kind = .instance)) = true := by
    rw [List.any_append]
    unfold instanceScopeEnv instanceFrame
    simp
  have h2 : pre ++ instanceScopeEnv st c = (pre ++ [instanceFrame st c]) ++ [moduleFrame c] := by
    simp [instanceScopeEnv]
  unfold withProps
  rw [h1, h2]
  simp only [↓reduceIte, List.dropLast_concat, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, Option.toList]
  rw [resolve_append, Option.or_assoc]
  congr 1
  unfold resolve
  cases (propsFrame c).lookup n with
  | some _ => rfl
  | none =>
    unfold resolve
    cases (moduleFrame c).lookup n <;> rfl

theorem resolve_chain (st : JsStatic) (c : Component) (pre : Env) (n : String) :
    resolve (pre ++ instanceScopeEnv st c) n =
      (resolve (pre ++ [instanceFrame st c]) n).or ((moduleFrame c).lookup n) := by
  have h2 : pre ++ instanceScopeEnv st c = (pre ++ [instanceFrame st c]) ++ [moduleFrame c] := by
    simp [instanceScopeEnv]
  rw [h2, resolve_append]
  congr 1
  unfold resolve
  cases (moduleFrame c).lookup n <;> rfl

variable {syn : JsSyntax} {st : JsStatic} {c : Component}

/-- The scope chain of a reference: the module scope for the module script, and a chain through
    the instance scope for the instance script and the template (sec-scope-tree). -/
theorem ref_chain {r : RefOcc} (hr : r ∈ refOccs syn st c) :
    (r.occ.place = .moduleScript ∧ r.occ.env = moduleEnv c ++ [moduleSnippetFrame syn st c]) ∨
    (r.occ.place ≠ .moduleScript ∧ ∃ pre, r.occ.env = pre ++ instanceScopeEnv st c) := by
  rcases Pkg01SourceText01.mem_refOccs.mp hr with ⟨f, hf, _, ho⟩ | ⟨v, hv, h⟩
  · rw [ho]
    unfold Pkg01SourceText01.refEnv
    rcases fragOccs_env st c f hf with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, pre, _, he⟩
    · left; refine ⟨h, ?_⟩; dsimp only; rw [h, he]; rfl
    · right; dsimp only; rw [h, he]; exact ⟨by decide, [topSnippetFrame c], rfl⟩
    · right; dsimp only; rw [h, he]; exact ⟨by decide, pre, rfl⟩
  · right
    rw [nameRefs_place h, Pkg01SourceText01.nameRefs_env h]
    obtain ⟨pre, he⟩ := fragVisits_env st c v hv
    exact ⟨by decide, pre ++ [rootFrame st c], by rw [he]; simp [rootEnv, instanceScopeEnv]⟩

/-- `Shadowed st c r`: a scope between the reference and the instance scope, or the instance script
    itself, declares the name of the reference (legacy.props.dollar-props-scope: "that no other
    binding shadows"). -/
def Shadowed (st : JsStatic) (c : Component) (r : RefOcc) : Prop :=
  ∃ pre, r.occ.env = pre ++ instanceScopeEnv st c ∧
    ∃ fr ∈ pre ++ [instanceFrame st c], (fr.lookup r.name).isSome = true

theorem resolve_none {n : String} : ∀ {env : Env}, (∀ fr ∈ env, (fr.lookup n).isSome = false) →
    resolve env n = none
  | [], _ => rfl
  | fr :: env, h => by
    unfold resolve
    have := h fr List.mem_cons_self
    cases hl : fr.lookup n with
    | some _ => rw [hl] at this; cases this
    | none => exact resolve_none (fun f hf => h f (List.mem_cons_of_mem _ hf))

theorem resolve_some {n : String} : ∀ {env : Env}, (∃ fr ∈ env, (fr.lookup n).isSome = true) →
    ∃ b, resolve env n = some b
  | [], ⟨_, h, _⟩ => by cases h
  | fr :: env, ⟨f, hf, h⟩ => by
    unfold resolve
    cases hl : fr.lookup n with
    | some b => exact ⟨b, rfl⟩
    | none =>
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [hl] at h; cases h
      · exact resolve_some ⟨f, hf, h⟩

/-- **`$$props` and `$$restProps` are bindings of the instance scope** (legacy.props.dollar-props-scope):
    in a legacy component, every reference to one of the two names in the instance script or the
    template that no other binding shadows resolves (ResolveBinding, `Resolves`) to the binding of
    that name of the instance scope. -/
theorem dollar_props_resolves {r : RefOcc} (hr : r ∈ refOccs syn st c)
    (hp : r.occ.place ≠ .moduleScript) (hn : r.name ∈ propsNames) (hs : ¬Shadowed st c r) :
    Resolves (propsRef c r).occ.env r.name (propsBinding c r.name) ∧
      (propsBinding c r.name).scope = .instance ∧ (propsBinding c r.name).name = r.name := by
  refine ⟨?_, rfl, rfl⟩
  rcases ref_chain hr with ⟨h, _⟩ | ⟨_, pre, he⟩
  · exact absurd h hp
  · rw [← resolve_iff]
    unfold propsRef
    dsimp only
    rw [he, resolve_withProps, resolve_none, propsFrame_lookup, ite_eq_left hn]
    · rfl
    · intro fr hf
      cases hl : (fr.lookup r.name).isSome with
      | false => rfl
      | true => exact absurd ⟨pre, he, fr, hf, hl⟩ hs

/-- A shadowed reference keeps the binding that shadows (scope.shadowing). -/
theorem dollar_props_shadowed {r : RefOcc} (hs : Shadowed st c r) :
    (propsRef c r).binding = r.binding ∧ r.binding.isSome = true := by
  obtain ⟨pre, he, hf⟩ := hs
  obtain ⟨b, hb⟩ := resolve_some hf
  unfold RefOcc.binding propsRef
  dsimp only
  rw [he, resolve_withProps, resolve_chain]
  unfold RefOcc.name at hb
  rw [hb]
  exact ⟨rfl, rfl⟩

/-- In the module script the two names are no bindings of the component: a reference resolves there as
    without them. -/
theorem dollar_props_module {r : RefOcc} (hr : r ∈ refOccs syn st c)
    (hp : r.occ.place = .moduleScript) : propsRef c r = r := by
  rcases ref_chain hr with ⟨_, he⟩ | ⟨h, _⟩
  · have h1 : withProps c r.occ.env = r.occ.env := by
      unfold withProps
      rw [he]
      simp [moduleEnv, moduleFrame, moduleSnippetFrame]
    unfold propsRef
    rw [h1]
  · exact absurd hp h

/-- Every other name resolves as before. -/
theorem other_names_kept {r : RefOcc} (hr : r ∈ refOccs syn st c) (hn : r.name ∉ propsNames) :
    (propsRef c r).binding = r.binding := by
  rcases ref_chain hr with ⟨h, _⟩ | ⟨_, pre, he⟩
  · rw [dollar_props_module hr h]
  · unfold RefOcc.binding propsRef
    dsimp only
    unfold RefOcc.name at hn
    rw [he, resolve_withProps, resolve_chain, propsFrame_lookup, ite_eq_right hn, Option.or_none]

/-! ## Exportable snippets -/

/-- No statement of the module scope declares one of the two names: every such declaration is an
    early error (scope.dollar.prefix). -/
def NoDollarProps (c : Component) : Prop := ∀ n ∈ propsNames, (moduleFrame c).lookup n = none

/-- The binding of a reference of the template in a legacy component: the old one, or for an
    unresolved `$$props` or `$$restProps` the one of the instance scope. -/
theorem propsRef_binding (hd : NoDollarProps c) {r : RefOcc}
    (hr : ∃ pre, r.occ.env = pre ++ instanceScopeEnv st c) : (propsRef c r).binding =
      r.binding.or (if r.name ∈ propsNames then some (propsBinding c r.name) else none) := by
  obtain ⟨pre, he⟩ := hr
  · unfold RefOcc.binding propsRef
    dsimp only
    rw [he, resolve_withProps, resolve_chain, propsFrame_lookup]
    unfold RefOcc.name
    split
    · rename_i hn
      rw [hd _ hn]
      simp
    · simp

/-- The scope chain of a reference of the template. -/
theorem template_chain {r : RefOcc} (hr : r ∈ templateRefOccs syn st c) :
    r.occ.place = .template ∧ ∃ pre, r.occ.env = pre ++ instanceScopeEnv st c := by
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨hf, hp⟩ := List.mem_filter.mp hf
    have hp : f.place = .template := by simpa using hp
    obtain ⟨pre, _, he, _⟩ := template_resolve st c f hf hp
    exact ⟨hp, pre, he⟩
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨pre, he⟩ := fragVisits_env st c v hv
    refine ⟨nameRefs_place h, pre ++ [rootFrame st c], ?_⟩
    rw [Pkg01SourceText01.nameRefs_env h, he]
    simp [rootEnv, instanceScopeEnv]

theorem le_sum {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ l.sum
  | a :: l, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum h; omega

theorem outside_snippet {s : SnippetBlock} (hs : s ∈ rootSnippets c) (n : String) :
    s.span.contains (propsBinding c n).span = false := by
  have h : s.span.stop ≤ ((rootSnippets c).map (fun s => s.span.stop)).sum :=
    le_sum (List.mem_map.mpr ⟨s, hs, rfl⟩)
  unfold Span.contains propsBinding outside
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right; omega

/-- **The scope chains give the answer of the check** (legacy.props.dollar-props-scope,
    sec-isexportablesnippet step 3.f): IsExportableSnippet over the bindings of a legacy component is
    the function that decides `snippet_invalid_export`, for every snippet at the top level of the
    template. -/
theorem exportable_agrees (hd : NoDollarProps c) : ∀ (fuel : Nat) (visited : List String)
    (s : SnippetBlock), s ∈ rootSnippets c →
    exportableIn ((templateRefOccs syn st c).map (propsRef c)) (rootSnippets c) fuel visited s =
      isExportableSnippet (templateRefOccs syn st c) (rootSnippets c) fuel visited s
  | 0, _, _, _ => rfl
  | fuel + 1, visited, s, hs => by
    have ih := exportable_agrees hd fuel
    unfold exportableIn isExportableSnippet
    rw [List.filter_map, List.all_map]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun r => ?_
    refine imp_congr_ctx (by simp only [List.mem_filter]; exact Iff.rfl) fun hr => ?_
    have hc := (template_chain (List.mem_filter.mp hr).1).2
    have hb := propsRef_binding hd hc
    have hname : (propsRef c r).name = r.name := rfl
    simp only [Function.comp]
    rw [hb, hname]
    cases hrb : r.binding with
    | some b =>
      simp only [Option.some_or]
      cases hf : (rootSnippets c).find? (fun t => t.name.name == b.name) with
      | none => exact Iff.rfl
      | some t => simp only; rw [ih _ t (List.mem_of_find?_eq_some hf)]
    | none =>
      simp only [Option.none_or]
      by_cases hn : r.name ∈ propsNames
      · rw [ite_eq_left hn]
        simp only [outside_snippet hs]
        rcases (by simpa [propsNames] using hn : r.name = "$$props" ∨ r.name = "$$restProps") with
          h | h <;> rw [h] <;> simp [propsBinding]
      · rw [ite_eq_right hn]
        have h : r.name ≠ "$$props" ∧ r.name ≠ "$$restProps" := by
          simpa [propsNames] using hn
        simp [h.1, h.2]

/-- **A snippet that references `$$props` or `$$restProps` is not exportable**
    (legacy.props.dollar-props-scope, second sentence; sec-isexportablesnippet step 3.f): `t` is `s`
    or a snippet that `s` uses, directly or through other snippets, and holds a reference to one of
    the names that no binding shadows. -/
theorem dollar_props_not_exportable {s t : SnippetBlock} {r : RefOcc}
    (ht : Reaches (templateRefOccs syn st c) (rootSnippets c) s t)
    (hr : r ∈ templateRefOccs syn st c) (hi : t.span.contains r.ref.span = true)
    (hn : r.name ∈ propsNames) (hb : r.binding = none) : ¬SnippetOk syn st c s := by
  intro h
  rcases h t ht r ⟨hr, hi⟩ with ⟨_, _, h1, h2⟩ | ⟨b, h, _⟩
  · rcases (by simpa [propsNames] using hn : r.name = "$$props" ∨ r.name = "$$restProps") with h | h
    · exact h1 h
    · exact h2 h
  · rw [hb] at h; cases h

/-- **The example of legacy.props.dollar-props-scope for every component**: when the module script
    exports a name that no declaration of the module scope has, and each snippet block with that
    name at the top level of the template (there is one, scope.duplicate) holds an unshadowed
    reference to `$$props` or `$$restProps`, directly or through the snippets that it uses, the
    specifier is reported as `snippet_invalid_export`. -/
theorem dollar_props_snippet_rejected (u : UInput) {c : Component} {e : ExportSpecifier}
    (he : ModuleSpecifier c e) (hl : (moduleFrame c).lookup e.localName = none)
    {s : SnippetBlock} (hs : s ∈ rootSnippets c) (hn : s.name.name = e.localName)
    (ha : ∀ s ∈ rootSnippets c, s.name.name = e.localName → ∃ t r,
      Reaches (templateRefOccs (u.ctx c).syn (u.ctx c).st c) (rootSnippets c) s t ∧
      r ∈ templateRefOccs (u.ctx c).syn (u.ctx c).st c ∧ t.span.contains r.ref.span = true ∧
      r.name ∈ propsNames ∧ r.binding = none) :
    ReportedAt u c .snippet_invalid_export e.span := by
  rw [snippet_iff]
  refine ⟨e, he, rfl, hl, ?_, .inr fun t ht htn hok => ?_⟩
  · exact ⟨_, List.mem_cons_self, s, (Pkg01SourceText03.mem_rootSnippets c s).mp hs, hn⟩
  · obtain ⟨t', r, h1, h2, h3, h4, h5⟩ :=
      ha t ((Pkg01SourceText03.mem_rootSnippets c t).mpr ht) htn
    exact dollar_props_not_exportable h1 h2 h3 h4 h5 hok

end SvelteStatic.Pkg91AnnexBLegacy03
