/-
  Annex D.3 (SvelteStatic), package 01-source-text-03: exports that no rule may reject
  (source.export.reexport-not-local, source.export.instance-reexport, source.export.instance-var).

  `strip v c` is the component `c` in which every re-export (an export declaration with a `from`
  clause) that does not export the name `default` is an ordinary statement with the same text, and,
  when `v` is true, every `export var` declaration is a `var` declaration. This file proves that
  every group of rules of `check` other than the export rules sees the same component. The
  bindings of the two components differ only in `Binding.exported` (`unexport`).

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-imports-exports).
-/
import SvelteStatic.Pkg01SourceText02Plain

namespace SvelteStatic.Pkg01SourceText03

open SvelteCore SvelteStatic SvelteStatic.Pkg01SourceText01 SvelteStatic.Pkg01SourceText02

/-- Whether a list of export specifiers has the exported name `default`, type-only specifiers left
    out (source.export.default-specifier, ts.erase.imports). -/
def exportsDefault (specs : List ExportSpecifier) : Bool :=
  specs.any (fun s => s.exported == "default" && !s.typeOnly)

/-- A top-level statement without the exports that no rule may reject: a re-export that does not
    export the name `default` is an ordinary statement (source.export.instance-reexport,
    source.export.reexport-not-local), and with `v` a `var` declaration is not exported
    (source.export.instance-var). -/
def stripItem (v : Bool) : TopLevelItem → TopLevelItem
  | .variableDecl k ds e code => .variableDecl k ds (e && !(v && varForm k == .var_)) code
  | .exportNamed specs (some src) code =>
    if exportsDefault specs then .exportNamed specs (some src) code else .statement code
  | .exportAll src e code => if e = some "default" then .exportAll src e code else .statement code
  | it => it

/-- `stripItem` for the statements of a script (sec-script-content). -/
def stripScript (v : Bool) (s : Script) : Script := { s with body := s.body.map (stripItem v) }

/-- `stripItem` for both scripts of a component (source.export.instance-reexport,
    source.export.instance-var). -/
def strip (v : Bool) (c : Component) : Component :=
  { c with scripts := c.scripts.map (stripScript v) }

/-- A binding of `strip v c`: that of `c`, not exported if `v` holds and it is a `var` binding
    (source.export.instance-var). -/
def unexport (v : Bool) (b : Binding) : Binding :=
  { b with exported := b.exported && !(v && b.form == .var_) }

/-- `unexport` for the bindings of a frame. -/
def mapFrame (v : Bool) (fr : Frame) : Frame := { fr with bindings := fr.bindings.map (unexport v) }
/-- `unexport` for the bindings of a scope chain. -/
def mapEnv (v : Bool) (env : Env) : Env := env.map (mapFrame v)
/-- `unexport` for the scope chain of a fragment of the template. -/
def mapVisit (v : Bool) (w : FragVisit) : FragVisit := { w with env := mapEnv v w.env }
/-- `unexport` for the scope chain of a JavaScript fragment. -/
def mapFrag (v : Bool) (f : FragOcc) : FragOcc := { f with env := mapEnv v f.env }
/-- `unexport` for the scope chain of a reference. -/
def mapRef (v : Bool) (r : RefOcc) : RefOcc := { r with occ := mapFrag v r.occ }

variable (v : Bool)

theorem unexport_id {b : Binding} (h : b.exported = false) : unexport v b = b := by
  cases b; simp only at h; subst h; rfl

theorem mapFrame_id {fr : Frame} (h : ∀ b ∈ fr.bindings, b.exported = false) :
    mapFrame v fr = fr := by
  cases fr with
  | mk k bs =>
    unfold mapFrame
    simp only [Frame.mk.injEq, true_and]
    conv => rhs; rw [← List.map_id bs]
    exact List.map_congr_left (fun b hb => unexport_id v (h b hb))

theorem app2 {α : Type} {a a' b b' : List α} (h : a = a') (h' : b = b') : a ++ b = a' ++ b' := by
  rw [h, h']

/-! ## The scopes -/

theorem lookup_map (fr : Frame) (n : String) :
    (mapFrame v fr).lookup n = (fr.lookup n).map (unexport v) := by
  unfold Frame.lookup mapFrame
  simp only [List.find?_map]
  rfl

theorem resolve_map (n : String) : ∀ env : Env,
    resolve (mapEnv v env) n = (resolve env n).map (unexport v)
  | [] => rfl
  | fr :: env => by
    have ih := resolve_map n env
    unfold mapEnv at ih ⊢
    simp only [List.map_cons, resolve, lookup_map]
    cases fr.lookup n with
    | none => simpa using ih
    | some b => rfl

theorem strip_bindings (s : ScopeKind) (it : TopLevelItem) :
    itemBindings s (stripItem v it) = (itemBindings s it).map (unexport v) := by
  cases it with
  | variableDecl k ds e code =>
    simp only [stripItem, itemBindings, List.map_flatMap, List.map_map]
    rfl
  | functionDecl n a g e code => simp [stripItem, itemBindings, unexport, show (BindingForm.function_ == .var_) = false from rfl]
  | classDecl n e code => simp [stripItem, itemBindings, unexport, show (BindingForm.class_ == .var_) = false from rfl]
  | importDecl src specs ty code =>
    simp only [stripItem, itemBindings, List.map_map]
    rfl
  | exportNamed specs src code =>
    cases src with
    | none => rfl
    | some src => simp only [stripItem]; split <;> rfl
  | exportAll src e code => simp only [stripItem]; split <;> rfl
  | _ => rfl

theorem strip_bind (s : ScopeKind) (l : List TopLevelItem) :
    (l.map (stripItem v)).flatMap (itemBindings s) =
      (l.flatMap (itemBindings s)).map (unexport v) := by
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext it
  exact strip_bindings v s it

theorem strip_code (it : TopLevelItem) :
    fragOccs.itemCode (stripItem v it) = fragOccs.itemCode it := by
  cases it with
  | exportNamed specs src code =>
    cases src with
    | none => rfl
    | some src => simp only [stripItem]; split <;> rfl
  | exportAll src e code => simp only [stripItem]; split <;> rfl
  | _ => rfl

theorem find?_strip (p : Script → Bool) (hp : ∀ s, p (stripScript v s) = p s) (l : List Script) :
    (l.map (stripScript v)).find? p = (l.find? p).map (stripScript v) := by
  rw [List.find?_map]
  congr 2
  funext s
  exact hp s

variable (c : Component)

theorem strip_instance : instanceScript (strip v c) = (instanceScript c).map (stripScript v) :=
  find?_strip v (fun s => !scriptIsModule s) (fun _ => rfl) c.scripts

theorem strip_module : moduleScript (strip v c) = (moduleScript c).map (stripScript v) :=
  find?_strip v (fun s => scriptIsModule s) (fun _ => rfl) c.scripts

theorem strip_itemsOf (o : Option Script) :
    itemsOf (o.map (stripScript v)) = (itemsOf o).map (stripItem v) := by
  cases o <;> rfl

theorem strip_moduleFrame : moduleFrame (strip v c) = mapFrame v (moduleFrame c) := by
  unfold moduleFrame mapFrame
  rw [strip_module, strip_instance, strip_itemsOf, strip_itemsOf, strip_bind, strip_bind]
  simp only [List.map_append, List.filter_map]
  rfl

theorem strip_declared :
    declaredInstanceBindings (strip v c) = (declaredInstanceBindings c).map (unexport v) := by
  unfold declaredInstanceBindings
  rw [strip_instance, strip_itemsOf, strip_bind, List.filter_map]
  rfl

variable (st : JsStatic)

theorem implicit_go (d d' : List Binding) (h : ∀ n, d.any (·.name == n) = d'.any (·.name == n)) :
    ∀ (is : List Ident) (seen : List String),
      implicitBindings.go d is seen = implicitBindings.go d' is seen
  | [], _ => rfl
  | i :: is, seen => by
    unfold implicitBindings.go
    rw [h i.name, implicit_go d d' h is, implicit_go d d' h is]

theorem implicit_go_exported (d : List Binding) :
    ∀ (is : List Ident) (seen : List String), ∀ b ∈ implicitBindings.go d is seen, b.exported = false
  | [], _ => by simp [implicitBindings.go]
  | i :: is, seen => by
    unfold implicitBindings.go
    split
    · exact implicit_go_exported d is _
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact implicit_go_exported d is _ b hb

theorem flatMap_strip {α : Type} (f : TopLevelItem → List α)
    (h : ∀ it, f (stripItem v it) = f it) (l : List TopLevelItem) :
    (l.map (stripItem v)).flatMap f = l.flatMap f := by
  rw [List.flatMap_map]; congr 1; funext it; exact h it

theorem filterMap_strip {α : Type} (f : TopLevelItem → Option α)
    (h : ∀ it, f (stripItem v it) = f it) (l : List TopLevelItem) :
    (l.map (stripItem v)).filterMap f = l.filterMap f := by
  rw [List.filterMap_map]; congr 1; funext it; exact h it

theorem any_strip (f : TopLevelItem → Bool) (h : ∀ it, f (stripItem v it) = f it)
    (l : List TopLevelItem) : (l.map (stripItem v)).any f = l.any f := by
  rw [List.any_map]; congr 1; funext it; exact h it

theorem strip_named (specs : List ExportSpecifier) (src : String) (code : Js) :
    stripItem v (.exportNamed specs (some src) code) = .exportNamed specs (some src) code ∨
      stripItem v (.exportNamed specs (some src) code) = .statement code := by
  simp only [stripItem]; split
  · exact .inl rfl
  · exact .inr rfl

theorem strip_all (src : String) (e : Option String) (code : Js) :
    stripItem v (.exportAll src e code) = .exportAll src e code ∨
      stripItem v (.exportAll src e code) = .statement code := by
  simp only [stripItem]; split
  · exact .inl rfl
  · exact .inr rfl

/-- Proves that a function that reads only statements other than exports, or `itemCode`, gives the
    same for a statement and for `stripItem` of it. -/
syntax "strips" : tactic
macro_rules
  | `(tactic| strips) => `(tactic| (intro it; cases it with
      | exportNamed specs src code =>
        cases src with
        | none => rfl
        | some src => rcases strip_named _ specs src code with h | h <;> rw [h]
      | exportAll src e code => rcases strip_all _ src e code with h | h <;> rw [h]
      | _ => rfl))

theorem strip_implicit : implicitBindings st (strip v c) = implicitBindings st c := by
  unfold implicitBindings
  rw [strip_instance, strip_itemsOf, flatMap_strip v _ (by strips), strip_declared,
    strip_moduleFrame]
  refine implicit_go _ _ (fun n => ?_) _ _
  simp only [mapFrame, List.any_append, List.any_map]
  rfl

theorem strip_instanceFrame : instanceFrame st (strip v c) = mapFrame v (instanceFrame st c) := by
  unfold instanceFrame mapFrame
  rw [strip_declared, strip_implicit]
  simp only [List.map_append, Frame.mk.injEq, true_and, List.append_cancel_left_eq]
  conv => lhs; rw [← List.map_id (implicitBindings st c)]
  exact List.map_congr_left (fun b hb => (unexport_id v (implicit_go_exported _ _ _ b hb)).symm)

/-! ## The scopes of the template do not hold exported bindings -/

theorem ident_exported (f : BindingForm) (s : ScopeKind) (is : List Ident) :
    ∀ b ∈ identBindings f s is, b.exported = false := by
  intro b hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; rfl

theorem nodeDecls_exported (s : ScopeKind) (n : Node) :
    ∀ b ∈ nodeDecls st s n, b.exported = false := by
  intro b hb
  cases n <;> simp only [nodeDecls, List.mem_singleton, List.not_mem_nil] at hb
  · subst hb; rfl
  · exact ident_exported _ _ _ b hb
  · exact ident_exported _ _ _ b hb

theorem fragDecls_exported (s : ScopeKind) (ns : List Node) :
    ∀ b ∈ fragDecls st s ns, b.exported = false := by
  intro b hb
  obtain ⟨n, _, hb⟩ := List.mem_flatMap.mp hb
  exact nodeDecls_exported st s n b hb

theorem letBindings_exported (s : ScopeKind) (is : List AttrItem) :
    ∀ b ∈ letBindings st s is, b.exported = false := by
  intro b hb
  obtain ⟨i, _, hb⟩ := List.mem_flatMap.mp hb
  split at hb
  · split at hb
    · split at hb
      · exact ident_exported _ _ _ b hb
      · rw [List.mem_singleton] at hb; subst hb; rfl
    · cases hb
  · cases hb

theorem elim_exported {α : Type} {o : Option α} {f : α → List Binding}
    (h : ∀ a, ∀ b ∈ f a, b.exported = false) : ∀ b ∈ o.elim [] f, b.exported = false := by
  intro b hb; cases o with
  | none => cases hb
  | some a => exact h a b hb

theorem append_exported {l l' : List Binding} (h : ∀ b ∈ l, b.exported = false)
    (h' : ∀ b ∈ l', b.exported = false) : ∀ b ∈ l ++ l', b.exported = false := by
  intro b hb; rcases List.mem_append.mp hb with hb | hb
  · exact h b hb
  · exact h' b hb

theorem content_id (f : ElementForm) (as : List AttrItem) (ns : List Node) :
    mapFrame v (contentFrame st f as ns) = contentFrame st f as ns := by
  refine mapFrame_id v ?_
  unfold contentFrame plainFrame
  split <;> exact append_exported (by first | exact letBindings_exported st _ _ | exact fragDecls_exported st _ _)
    (by first | exact letBindings_exported st _ _ | exact fragDecls_exported st _ _)

theorem plain_id (k : ScopeKind) (ns : List Node) :
    mapFrame v (plainFrame st k [] ns) = plainFrame st k [] ns :=
  mapFrame_id v (append_exported (by simp) (fragDecls_exported st _ _))

theorem each_id (b : EachBlock) : mapFrame v (eachFrame st b) = eachFrame st b :=
  mapFrame_id v (append_exported (append_exported (elim_exported (fun _ => ident_exported _ _ _))
    (elim_exported (fun _ => ident_exported _ _ _))) (fragDecls_exported st _ _))

theorem snippet_id (b : SnippetBlock) : mapFrame v (snippetFrame st b) = snippetFrame st b :=
  mapFrame_id v (append_exported (ident_exported _ _ _) (fragDecls_exported st _ _))

theorem snippetHead_id (b : SnippetBlock) : mapFrame v (snippetHead st b) = snippetHead st b :=
  mapFrame_id v (ident_exported _ _ _)

theorem awaitHead_id (f : BindingForm) (b : AwaitClause) :
    mapFrame v (awaitHead st f b) = awaitHead st f b :=
  mapFrame_id v (elim_exported (fun _ => ident_exported _ _ _))

theorem await_id (f : BindingForm) (b : AwaitClause) :
    mapFrame v (awaitFrame st f b) = awaitFrame st f b :=
  mapFrame_id v (append_exported (elim_exported (fun _ => ident_exported _ _ _))
    (fragDecls_exported st _ _))

theorem topSnippet_id : mapFrame v (topSnippetFrame c) = topSnippetFrame c := by
  refine mapFrame_id v ?_
  intro b hb
  obtain ⟨n, _, hb⟩ := List.mem_filterMap.mp hb
  split at hb
  · split at hb <;> cases hb; rfl
  · cases hb

theorem mapEnv_cons {fr : Frame} (h : mapFrame v fr = fr) (env : Env) :
    fr :: mapEnv v env = mapEnv v (fr :: env) := by
  unfold mapEnv; rw [List.map_cons, h]

/-! ## The walk over the template -/

mutual

theorem visitNode_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ n, visitNode st (mapEnv v env) anc ign n = (visitNode st env anc ign n).map (mapVisit v)
  | .element e => by simp only [visitNode]; exact visitElement_env env anc ign e
  | .ifBlock b => by simp only [visitNode]; exact visitIf_env env anc ign b
  | .eachBlock b => by simp only [visitNode]; exact visitEach_env env anc ign b
  | .awaitBlock b => by simp only [visitNode]; exact visitAwait_env env anc ign b
  | .keyBlock b => by simp only [visitNode]; exact visitKey_env env anc ign b
  | .snippetBlock b => by simp only [visitNode]; exact visitSnippet_env env anc ign b
  | .text _ | .comment _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _
  | .debugTag _ | .declarationTag _ => by simp only [visitNode, List.map_nil]

theorem visitNodes_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ (ns : List Node) (pend : List String),
      visitNodes st (mapEnv v env) anc ign pend ns = (visitNodes st env anc ign pend ns).map (mapVisit v)
  | [], _ => by simp only [visitNodes, List.map_nil]
  | n :: ns, pend => by
    have h1 := visitNode_env env anc (ign ++ pend) n
    have h2 := fun p => visitNodes_env env anc ign ns p
    cases n <;> simp only [visitNodes, h1, h2, List.map_append]

theorem visitElement_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ e, visitElement st (mapEnv v env) anc ign e = (visitElement st env anc ign e).map (mapVisit v)
  | ⟨form, name, _, attrs, children, _, _⟩ => by
    simp only [visitElement, List.map_cons]
    rw [mapEnv_cons v (content_id v st _ _ _), visitNodes_env _ _ _ children]
    rfl

theorem visitIf_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitIf st (mapEnv v env) anc ign b = (visitIf st env anc ign b).map (mapVisit v)
  | ⟨bs, alt, _⟩ => by
    simp only [visitIf, List.map_append]
    rw [visitBranches_env _ _ _ bs, visitElse_env _ _ _ alt]

theorem visitBranches_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ bs, visitBranches st (mapEnv v env) anc ign bs = (visitBranches st env anc ign bs).map (mapVisit v)
  | [] => by simp only [visitBranches, List.map_nil]
  | b :: bs => by
    simp only [visitBranches, List.map_append]
    rw [visitBranch_env _ _ _ b, visitBranches_env _ _ _ bs]

theorem visitBranch_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitBranch st (mapEnv v env) anc ign b = (visitBranch st env anc ign b).map (mapVisit v)
  | ⟨_, body, _⟩ => by
    simp only [visitBranch, List.map_cons]
    rw [mapEnv_cons v (plain_id v st _ _), visitNodes_env _ _ _ body]
    rfl

theorem visitElse_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ o, visitElse st (mapEnv v env) anc ign o = (visitElse st env anc ign o).map (mapVisit v)
  | none => by simp only [visitElse, List.map_nil]
  | some body => by
    simp only [visitElse, List.map_cons]
    rw [mapEnv_cons v (plain_id v st _ _), visitNodes_env _ _ _ body]
    rfl

theorem visitEach_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitEach st (mapEnv v env) anc ign b = (visitEach st env anc ign b).map (mapVisit v)
  | ⟨_, _, _, _, body, fb, _⟩ => by
    simp only [visitEach, List.map_cons, List.map_append]
    rw [mapEnv_cons v (each_id v st _), visitNodes_env _ _ _ body, visitEachElse_env _ _ _ _ _ fb]
    rfl

theorem visitEachElse_env (env : Env) (anc : List Anc) (ign : List String) (k : Bool) (n : Nat) :
    ∀ o, visitEachElse st (mapEnv v env) anc ign k n o =
      (visitEachElse st env anc ign k n o).map (mapVisit v)
  | none => by simp only [visitEachElse, List.map_nil]
  | some body => by
    simp only [visitEachElse, List.map_cons]
    rw [mapEnv_cons v (plain_id v st _ _), visitNodes_env _ _ _ body]
    rfl

theorem visitAwait_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitAwait st (mapEnv v env) anc ign b = (visitAwait st env anc ign b).map (mapVisit v)
  | ⟨_, p, t, c, _⟩ => by
    simp only [visitAwait, List.map_append]
    rw [visitPending_env _ _ _ p, visitClause_env _ _ _ _ _ t, visitClause_env _ _ _ _ _ c]

theorem visitPending_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ o, visitPending st (mapEnv v env) anc ign o = (visitPending st env anc ign o).map (mapVisit v)
  | none => by simp only [visitPending, List.map_nil]
  | some body => by
    simp only [visitPending, List.map_cons]
    rw [mapEnv_cons v (plain_id v st _ _), visitNodes_env _ _ _ body]
    rfl

theorem visitClause_env (env : Env) (anc : List Anc) (ign : List String) (f : BindingForm)
    (k : FragKind) : ∀ o, visitClause st (mapEnv v env) anc ign f k o =
      (visitClause st env anc ign f k o).map (mapVisit v)
  | none => by simp only [visitClause, List.map_nil]
  | some ⟨_, body, _, _⟩ => by
    simp only [visitClause, List.map_cons]
    rw [mapEnv_cons v (await_id v st _ _), visitNodes_env _ _ _ body]
    rfl

theorem visitKey_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitKey st (mapEnv v env) anc ign b = (visitKey st env anc ign b).map (mapVisit v)
  | ⟨_, body, _⟩ => by
    simp only [visitKey, List.map_cons]
    rw [mapEnv_cons v (plain_id v st _ _), visitNodes_env _ _ _ body]
    rfl

theorem visitSnippet_env (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitSnippet st (mapEnv v env) anc ign b = (visitSnippet st env anc ign b).map (mapVisit v)
  | ⟨_, _, _, body, _⟩ => by
    simp only [visitSnippet, List.map_cons]
    rw [mapEnv_cons v (snippet_id v st _), visitNodes_env _ _ _ body]
    rfl

end

theorem strip_rootEnv : rootEnv st (strip v c) = mapEnv v (rootEnv st c) := by
  unfold rootEnv
  rw [strip_instanceFrame, strip_moduleFrame]
  unfold mapEnv
  simp only [List.map_cons, List.map_nil]
  rw [show rootFrame st c = plainFrame st .template [] c.fragment from rfl, plain_id]
  rfl

theorem strip_visits : fragVisits st (strip v c) = (fragVisits st c).map (mapVisit v) := by
  unfold fragVisits
  simp only [List.map_cons, strip_rootEnv]
  rw [show (strip v c).fragment = c.fragment from rfl, visitNodes_env]
  rfl

theorem strip_moduleEnv : moduleEnv (strip v c) = mapEnv v (moduleEnv c) := by
  unfold moduleEnv; rw [strip_moduleFrame]; rfl

theorem strip_scopeEnv : instanceScopeEnv st (strip v c) = mapEnv v (instanceScopeEnv st c) := by
  unfold instanceScopeEnv; rw [strip_instanceFrame, strip_moduleFrame]; rfl

theorem strip_instanceEnv : instanceEnv st (strip v c) = mapEnv v (instanceEnv st c) := by
  unfold instanceEnv
  rw [strip_instanceFrame, strip_moduleFrame]
  unfold mapEnv
  simp only [List.map_cons, List.map_nil, topSnippet_id]
  rfl

theorem attrFrags_env (env : Env) (anc : List Anc) (a : AttrItem) :
    attrFrags (mapEnv v env) anc a = (attrFrags env anc a).map (mapFrag v) := by
  cases a with
  | «attribute» a => simp only [attrFrags, List.map_map]; rfl
  | spread e s => rfl
  | attach e s => rfl
  | directive d =>
    simp only [attrFrags]
    split
    · rfl
    · simp only [List.map_map]; rfl

theorem elim_map {α β γ : Type} (o : Option α) (f : α → List β) (g : β → γ) :
    (o.elim [] f).map g = o.elim [] (fun a => (f a).map g) := by cases o <;> rfl

theorem nodeFrags_env (env : Env) (anc : List Anc) (n : Node) :
    nodeFrags st (mapEnv v env) anc n = (nodeFrags st env anc n).map (mapFrag v) := by
  cases n with
  | element e =>
    simp only [nodeFrags, List.map_flatMap]
    exact congrArg (List.flatMap · _) (funext (attrFrags_env v env anc))
  | ifBlock b => simp only [nodeFrags, List.map_map]; rfl
  | eachBlock b =>
    simp only [nodeFrags, List.map_append, List.map_map]
    rw [mapEnv_cons v (each_id v st b)]
    rfl
  | awaitBlock b =>
    simp only [nodeFrags, List.map_append, elim_map, List.map_map]
    simp only [mapEnv_cons v (awaitHead_id v st _ _)]
    rfl
  | snippetBlock b =>
    simp only [nodeFrags]
    rw [mapEnv_cons v (snippetHead_id v st b)]
    rfl
  | debugTag t => simp only [nodeFrags, List.map_map]; rfl
  | _ => rfl

theorem strip_frags : fragOccs st (strip v c) = (fragOccs st c).map (mapFrag v) := by
  unfold fragOccs
  rw [strip_module, strip_instance, strip_itemsOf, strip_itemsOf, strip_moduleEnv,
    strip_instanceEnv, strip_visits]
  simp only [List.map_append, List.map_map, List.flatMap_map, List.map_flatMap]
  congr 1
  · congr 1 <;>
    · refine List.map_congr_left (fun it _ => ?_)
      simp only [Function.comp, strip_code]
      rfl
  · simp only [← nodeFrags_env]
    rfl

variable (syn : JsSyntax)

theorem nameRefs_env' (w : FragVisit) : nameRefs (mapVisit v w) = (nameRefs w).map (mapRef v) := by
  unfold nameRefs
  rw [List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun n => ?_)
  cases n with
  | element e =>
    simp only [List.map_append, List.map_flatMap]
    congr 1
    · split <;> rfl
    · refine congrArg (List.flatMap · _) (funext fun a => ?_)
      cases a with
      | directive d => simp only; split <;> first | rfl | (split <;> rfl)
      | _ => rfl
  | _ => rfl

theorem refsOf_env (l : List FragOcc) :
    (l.map (mapFrag v)).flatMap (fun f => (syn.references f.js).map (fun r => (⟨r, f⟩ : RefOcc))) =
      (l.flatMap (fun f => (syn.references f.js).map (fun r => (⟨r, f⟩ : RefOcc)))).map (mapRef v) := by
  simp only [List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

theorem strip_templateRefs :
    templateRefOccs syn st (strip v c) = (templateRefOccs syn st c).map (mapRef v) := by
  unfold templateRefOccs
  rw [strip_frags, strip_visits, List.map_append]
  congr 1
  · rw [List.filter_map, refsOf_env]; rfl
  · simp only [List.flatMap_map, List.map_flatMap, nameRefs_env']

theorem ref_binding (r : RefOcc) : (mapRef v r).binding = r.binding.map (unexport v) :=
  resolve_map v _ _

theorem exportable_env (refs : List RefOcc) (roots : List SnippetBlock) :
    ∀ (n : Nat) (vis : List String) (s : SnippetBlock),
      isExportableSnippet (refs.map (mapRef v)) roots n vis s = isExportableSnippet refs roots n vis s
  | 0, _, _ => rfl
  | n + 1, vis, s => by
    simp only [isExportableSnippet, exportable_env refs roots n, List.filter_map, List.all_map]
    refine congrArg (List.all _ ·) (funext fun r => ?_)
    simp only [Function.comp, ref_binding]
    cases r.binding <;> rfl

theorem strip_exportable (s : SnippetBlock) :
    snippetExportable syn st (strip v c) s = snippetExportable syn st c s := by
  unfold snippetExportable
  rw [strip_templateRefs, exportable_env]
  rfl

theorem strip_snippets : moduleSnippetFrame syn st (strip v c) = moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame
  simp only [strip_exportable, strip_moduleFrame, lookup_map, Option.isSome_map]
  rfl

theorem snippets_id : mapFrame v (moduleSnippetFrame syn st c) = moduleSnippetFrame syn st c := by
  refine mapFrame_id v ?_
  intro b hb
  obtain ⟨n, _, hb⟩ := List.mem_filterMap.mp hb
  split at hb
  · cases hb
  · split at hb <;> cases hb; rfl

theorem frag_module (f : FragOcc) :
    (if (mapFrag v f).place == .moduleScript then
        { mapFrag v f with env := (mapFrag v f).env ++ [moduleSnippetFrame syn st c] }
      else mapFrag v f) =
    mapFrag v (if f.place == .moduleScript then
        { f with env := f.env ++ [moduleSnippetFrame syn st c] } else f) := by
  rw [show (mapFrag v f).place = f.place from rfl]
  split
  · unfold mapFrag mapEnv
    simp only [List.map_append, List.map_cons, List.map_nil, snippets_id]
  · rfl

theorem strip_refs : refOccs syn st (strip v c) = (refOccs syn st c).map (mapRef v) := by
  unfold refOccs
  rw [strip_frags, strip_visits, strip_snippets, List.map_append]
  refine app2 ?_ ?_
  · simp only [List.flatMap_map, List.map_flatMap, List.map_map]
    refine congrArg (List.flatMap · _) (funext fun f => ?_)
    rw [frag_module]
    rfl
  · simp only [List.flatMap_map, List.map_flatMap, nameRefs_env']

theorem strip_classRefs : classRefOccs syn st (strip v c) = (classRefOccs syn st c).map (mapRef v) := by
  unfold classRefOccs
  rw [strip_frags, strip_snippets]
  simp only [List.flatMap_map, List.map_flatMap, List.map_map]
  refine congrArg (List.flatMap · _) (funext fun f => ?_)
  rw [frag_module]
  simp only [mapFrag, resolve_map, Option.isNone_map]
  rfl

/-! ## The classification of references, and the mode -/

theorem rune_env (env : Env) (e : Js) : getRuneName syn (mapEnv v env) e = getRuneName syn env e := by
  unfold getRuneName
  simp only [resolve_map, Option.isSome_map]

theorem strip_rune (b : Binding) :
    bindingRune syn (strip v c) (unexport v b) = bindingRune syn c b := by
  unfold bindingRune
  have h : declaredScopeEnv (strip v c) = mapEnv v (declaredScopeEnv c) := by
    unfold declaredScopeEnv; rw [strip_declared, strip_moduleFrame]; rfl
  have h2 : ∀ p : Bool, (if p = true then mapEnv v (moduleEnv c) else mapEnv v (declaredScopeEnv c)) =
      mapEnv v (if p = true then moduleEnv c else declaredScopeEnv c) := by
    intro p; cases p <;> rfl
  rw [strip_moduleEnv, h, h2]
  exact congrArg (b.init.bind ·) (funext (rune_env v syn _))

theorem strip_candidate (n : String) :
    isStoreCandidate syn st (strip v c) n = isStoreCandidate syn st c n := by
  unfold isStoreCandidate
  have h : ∀ a b : Option Binding, (a.map (unexport v) <|> b.map (unexport v)) =
      (a <|> b).map (unexport v) := by intro a b; cases a <;> rfl
  simp only [strip_instanceFrame, strip_moduleFrame, lookup_map, h]
  cases (instanceFrame st c).lookup (dropChars n 1) <|> (moduleFrame c).lookup (dropChars n 1) with
  | none => rfl
  | some b => simp only [Option.map_some, strip_rune]; rfl

theorem strip_free (r : RefOcc) :
    (mapRef v r).isFreeRune syn st (strip v c) = r.isFreeRune syn st c := by
  unfold RefOcc.isFreeRune
  rw [strip_candidate, ref_binding, Option.isNone_map]; rfl

theorem strip_await : hasTopLevelAwait syn st (strip v c) = hasTopLevelAwait syn st c := by
  unfold hasTopLevelAwait
  rw [strip_frags, strip_instance, List.any_map]
  cases instanceScript c <;> rfl

variable (o : CheckOptions)

theorem strip_mode : determineMode syn st o (strip v c) = determineMode syn st o c := by
  unfold determineMode
  rw [strip_await, strip_refs, List.any_map]
  simp only [show (fun r => RefOcc.isFreeRune syn st (strip v c) r) ∘ mapRef v =
    fun r => RefOcc.isFreeRune syn st c r from funext (strip_free v c st syn)]
  rfl

theorem strip_storeSubscription (n : String) :
    isStoreSubscription syn st o (strip v c) n = isStoreSubscription syn st o c n := by
  unfold isStoreSubscription
  simp only [strip_scopeEnv, resolve_map]
  cases resolve (instanceScopeEnv st c) (dropChars n 1) with
  | none => rfl
  | some b => simp only [Option.map_some, strip_rune]; rfl

theorem strip_dollar (r : RefOcc) : (mapRef v r).isDollar = r.isDollar := by
  unfold RefOcc.isDollar; rw [ref_binding, Option.isNone_map]; rfl

theorem strip_storeSub (r : RefOcc) :
    (mapRef v r).isStoreSub syn st o (strip v c) = r.isStoreSub syn st o c := by
  unfold RefOcc.isStoreSub; rw [strip_storeSubscription, strip_dollar]; rfl

theorem strip_isRune (r : RefOcc) :
    (mapRef v r).isRune syn st o (strip v c) = r.isRune syn st o c := by
  unfold RefOcc.isRune; rw [strip_storeSub, ref_binding, Option.isNone_map]; rfl

/-! ## The groups of rules -/

section Groups
variable (x : Ctx)

/-- The context of `strip v c` (source.export.instance-reexport, source.export.instance-var). -/
def stripCtx (x : Ctx) : Ctx :=
  { x with c := strip v x.c, frags := x.frags.map (mapFrag v), refs := x.refs.map (mapRef v),
           visits := x.visits.map (mapVisit v), classRefs := x.classRefs.map (mapRef v) }

theorem strip_inst : (stripCtx v x).instItems = x.instItems.map (stripItem v) := by
  unfold Ctx.instItems stripCtx; rw [strip_instance, strip_itemsOf]
theorem strip_mod : (stripCtx v x).modItems = x.modItems.map (stripItem v) := by
  unfold Ctx.modItems stripCtx; rw [strip_module, strip_itemsOf]

theorem any_unexport (b : Option Binding) (p : Binding → Bool) (h : ∀ b, p (unexport v b) = p b) :
    (b.map (unexport v)).any p = b.any p := by
  cases b <;> simp [h]

theorem any_unexportL (l : List Binding) (p : Binding → Bool) (h : ∀ b, p (unexport v b) = p b) :
    (l.map (unexport v)).any p = l.any p := by
  rw [List.any_map]; congr 1; funext b; exact h b

theorem same_right (a b : Binding) : sameBinding a (unexport v b) = sameBinding a b := rfl
theorem same_left (a b : Binding) : sameBinding (unexport v a) b = sameBinding a b := rfl

theorem binds_env : (stripCtx v x).binds = x.binds.map (fun b => { b with env := mapEnv v b.env }) := by
  unfold Ctx.binds stripCtx
  simp only [List.flatMap_map, List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun w => ?_)
  refine congrArg (List.flatMap · _) (funext fun n => ?_)
  cases n with
  | element e =>
    simp only [List.map_filterMap]
    refine congrArg (List.filterMap · _) (funext fun a => ?_)
    cases a with
    | directive d => simp only; split <;> rfl
    | _ => rfl
  | _ => rfl

theorem strip_memberRoot (e : Js) : (stripCtx v x).memberRoot e = x.memberRoot e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [Ctx.memberRoot, Ctx.memberRoot]
    rw [show (stripCtx v x).syn = x.syn from rfl]
    split
    · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem strip_bindTarget (b : Directive) : (stripCtx v x).bindTarget b = x.bindTarget b := by
  unfold Ctx.bindTarget
  simp only [strip_memberRoot]
  rfl

theorem strip_reassigned (b : Binding) : (stripCtx v x).reassigned (unexport v b) = x.reassigned b := by
  unfold Ctx.reassigned
  rw [binds_env, show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.any_map, List.any_map]
  refine congr (congrArg (· || ·) ?_) ?_
  · refine congrArg (List.any _ ·) (funext fun r => ?_)
    simp only [Function.comp, ref_binding]
    rw [any_unexport v _ _ (fun _ => rfl)]
    rfl
  · refine congrArg (List.any _ ·) (funext fun r => ?_)
    simp only [Function.comp, strip_bindTarget]
    split
    · rw [resolve_map, any_unexport v _ _ (fun _ => rfl)]; rfl
    · rfl

theorem strip_assignCode (b : Bool) (bd : Binding) :
    (stripCtx v x).assignCode b (unexport v bd) = x.assignCode b bd := by
  unfold Ctx.assignCode Ctx.isLetPropsId
  simp only [stripCtx, strip_rune]
  rfl

theorem frameDuplicates_env (fr : Frame) :
    (Ctx.frameDuplicates (mapFrame v fr)).map (·.span) = (Ctx.frameDuplicates fr).map (·.span) := by
  unfold Ctx.frameDuplicates mapFrame
  have h : ∀ (bs seen : List Binding), Ctx.frameDuplicates.go (seen.map (unexport v)) (bs.map (unexport v)) =
      (Ctx.frameDuplicates.go seen bs).map (unexport v) := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro seen
      simp only [List.map_cons, Ctx.frameDuplicates.go, List.map_append]
      rw [← ih, List.any_map, List.map_append]
      refine app2 ?_ rfl
      show (if _ = true then _ else _) = _
      split <;> rename_i h1 <;> split <;> rename_i h2
      · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
  simp only
  rw [← List.map_nil (f := unexport v), h, List.map_map]
  rfl

theorem s1 : (stripCtx v x).checkDuplicates = x.checkDuplicates := by
  unfold Ctx.checkDuplicates
  rw [strip_mod, strip_inst]
  simp only [strip_bind]
  simp only [stripCtx, strip_instanceFrame, List.filter_map, List.filterMap_map, List.flatMap_map]
  refine app2 (app2 (app2 (app2 ?_ ?_) ?_) ?_) rfl
  · refine congrArg (List.flatMap · _) (funext fun w => ?_)
    cases hw : w.env with
    | nil => simp only [mapVisit, mapEnv, hw]; rfl
    | cons fr env =>
      have := congrArg (List.map (diag .declaration_duplicate)) (frameDuplicates_env v fr)
      simp only [List.map_map] at this
      simp only [mapVisit, mapEnv, hw]
      exact this
  · simp only [List.any_map, Function.comp_def]; rfl
  · simp only [mapFrame, List.any_map, Function.comp_def]; rfl
  · refine congrArg (List.flatMap · _) (funext fun it => ?_)
    simp only [List.any_map, Function.comp_def]
    revert it
    strips
theorem s2 : (stripCtx v x).checkDollarNames = x.checkDollarNames := by
  have hr : ∀ js, (stripCtx v x).isReactiveStatement js = x.isReactiveStatement js := by
    intro js
    unfold Ctx.isReactiveStatement
    rw [strip_inst, any_strip v _ (by strips)]
  have hb : ∀ f, (stripCtx v x).baseDepth (mapFrag v f) = x.baseDepth f := by
    intro f
    unfold Ctx.baseDepth
    simp only [hr]
    rfl
  unfold Ctx.checkDollarNames
  rw [show (stripCtx v x).frags = x.frags.map (mapFrag v) from rfl, List.flatMap_map]
  simp only [hb]
  rfl
theorem s3 : (stripCtx v x).checkGlobalRefs = x.checkGlobalRefs := by
  unfold Ctx.checkGlobalRefs
  rw [show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.filterMap_map]
  refine congrArg (List.filterMap · _) (funext fun r => ?_)
  simp only [Function.comp, ref_binding, Option.isNone_map]
  rfl
theorem s4 : (stripCtx v x).checkArguments = x.checkArguments := by
  unfold Ctx.checkArguments
  rw [show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.filterMap_map]
  rfl

theorem strip_effective : effectiveRunes syn o (strip v c) = effectiveRunes syn o c := rfl

theorem strip_storeDiags (n : String) : (stripCtx v x).storeDiags n = x.storeDiags n := by
  have hs : ((stripCtx v x).refs.filter (·.isStoreSub (stripCtx v x).syn (stripCtx v x).st
      (stripCtx v x).opts (stripCtx v x).c)) =
      (x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).map (mapRef v) := by
    unfold stripCtx
    simp only [List.filter_map, Function.comp_def, strip_storeSub]
  unfold Ctx.storeDiags
  simp only [hs, List.filter_map, List.filterMap_map, ← List.map_take, List.map_map]
  simp only [stripCtx, strip_scopeEnv, resolve_map, Option.isNone_map, Option.isSome_map]
  simp only [Function.comp_def, strip_effective]
  refine congrArg (fun G => if (!(List.filterMap G _).isEmpty) = true then List.filterMap G _ else _)
    (funext fun r => ?_)
  simp only [show (mapRef v r).occ.env = mapEnv v r.occ.env from rfl, resolve_map]
  cases resolve r.occ.env (dropChars n 1) <;> rfl

theorem strip_storeNames : (stripCtx v x).storeNames = x.storeNames := by
  unfold Ctx.storeNames stripCtx
  simp only [List.filter_map, List.map_map, Function.comp_def, strip_storeSub]
  rfl

theorem s5 : (stripCtx v x).checkStores = x.checkStores := by
  unfold Ctx.checkStores
  rw [strip_storeNames]
  exact congrArg (List.flatMap · _) (funext (strip_storeDiags v x))
theorem s6 : (stripCtx v x).checkDollarSnippets = x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets
  simp only [strip_storeDiags, strip_storeNames]
  simp only [stripCtx, List.any_map, Function.comp_def, strip_storeSub]
  rfl
theorem filter_strip {α : Type} (g g' : Binding → Option α) : ∀ (l : List Binding)
    (_ : ∀ b ∈ l, b.exported = true → if (v && b.form == .var_) = true then g' b = none
      else g (unexport v b) = g' b),
    ((l.map (unexport v)).filter (·.exported)).filterMap g = (l.filter (·.exported)).filterMap g'
  | [], _ => rfl
  | b :: l, h => by
    have ih := filter_strip g g' l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hb := h b List.mem_cons_self
    have he : (unexport v b).exported = (b.exported && !(v && b.form == .var_)) := rfl
    simp only [List.map_cons, List.filter_cons, he]
    cases h1 : b.exported with
    | false => simpa using ih
    | true =>
      cases h2 : (v && b.form == .var_) with
      | false =>
        have hb := hb h1
        rw [h2] at hb
        simp only [Bool.false_eq_true, ite_false] at hb
        simp only [Bool.not_false, Bool.and_self, ite_true, List.filterMap_cons, hb, ih]
      | true =>
        have hb := hb h1
        rw [h2] at hb
        simp only [ite_true] at hb
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true,
          List.filterMap_cons, hb, ih]

/-- The exported bindings that the variable declarations of the scripts declare, those of the module
    script first (source.export.derived, source.export.state-reassigned). -/
def exportedDecls (x : Ctx) : List Binding :=
  ((x.modItems.flatMap (itemBindings .module)) ++
    (x.instItems.flatMap (itemBindings .instance))).filter (·.exported)

/-- Whether a binding is a derived (`$derived` or `$derived.by`, sec-derived), in runes mode. -/
def IsDerived (x : Ctx) (b : Binding) : Bool :=
  x.runes && (bindingRune x.syn x.c b == some .derived || bindingRune x.syn x.c b == some .derivedBy)

/-- Whether a binding is a state variable (`$state` or `$state.raw`, sec-state), in runes mode. -/
def IsState (x : Ctx) (b : Binding) : Bool :=
  x.runes && (bindingRune x.syn x.c b == some .state || bindingRune x.syn x.c b == some .stateRaw)

/-- The bindings that no export may name: the deriveds (source.export.derived) and the state
    variables that are reassigned (source.export.state-reassigned). -/
def Barred (x : Ctx) (b : Binding) : Bool := IsDerived x b || (IsState x b && x.reassigned b)

/-- The condition under which `export var` is an ordinary `var` (source.export.instance-var): no
    exported `var` binding is a derived or a reassigned state variable. -/
def VarOk (v : Bool) (x : Ctx) : Prop :=
  v = true → ∀ b ∈ exportedDecls x, b.form = .var_ → Barred x b = false

theorem s7 (hv : VarOk v x) : (stripCtx v x).checkImportsExports = x.checkImportsExports := by
  unfold Ctx.checkImportsExports
  dsimp only
  rw [strip_mod, strip_inst, strip_bind, strip_bind, ← List.map_append, ← List.map_append]
  refine app2 (app2 (app2 ?_ ?_) ?_) ?_
  · refine filter_strip v _ _ _ (fun b hb he => ?_)
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      have hf : b.form = .var_ := by simpa using h.2
      have := hv h.1 b (List.mem_filter.mpr ⟨hb, he⟩) hf
      unfold Barred IsDerived IsState at this
      rw [Bool.or_eq_false_iff] at this
      simp only [this.1, this.2]
      rfl
    · simp only [strip_reassigned, show (stripCtx v x).syn = x.syn from rfl,
        show (stripCtx v x).c = strip v x.c from rfl, strip_rune]
      rfl
  · rw [show (stripCtx v x).c = strip v x.c from rfl, show (stripCtx v x).syn = x.syn from rfl,
      show (stripCtx v x).st = x.st from rfl, strip_moduleFrame, strip_snippets,
      show (stripCtx v x).visits = x.visits.map (mapVisit v) from rfl, List.flatMap_map]
    rw [List.flatMap_map]
    refine congrArg (List.flatMap · _) (funext fun it => ?_)
    cases it with
    | exportAll src e code => rcases strip_all v src e code with h | h <;> rw [h]
    | exportNamed specs src code =>
      cases src with
      | some src => rcases strip_named v specs src code with h | h <;> rw [h]
      | none =>
        refine congrArg (List.filterMap · _) (funext fun sp => ?_)
        simp only [mapFrame, List.find?_map]
        rw [show ((fun b : Binding => b.name == sp.localName) ∘ unexport v) =
          (fun b => b.name == sp.localName) from rfl]
        cases (moduleFrame x.c).bindings.find? (fun b => b.name == sp.localName) with
        | none => rfl
        | some b => simp only [Option.map_some, strip_reassigned, strip_rune]; rfl
    | _ => rfl
  · refine filterMap_strip v _ ?_ _
    intro it
    cases it with
    | exportNamed specs src code =>
      cases src with
      | none => rfl
      | some src =>
        simp only [stripItem]
        cases h : exportsDefault specs with
        | true => rfl
        | false =>
          unfold exportsDefault at h
          simp only [h, Bool.false_eq_true, ite_false]
    | exportAll src e code =>
      simp only [stripItem]
      by_cases h : e = some "default"
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        split
        all_goals simp_all
    | _ => rfl
  · rw [show (stripCtx v x).runes = x.runes from rfl]
    split
    · exact flatMap_strip v _ (by strips) _
    · rfl
theorem strip_unmarked : isUnmarked x.syn x.st x.opts (strip v x.c) =
    isUnmarked x.syn x.st x.opts x.c := by
  have hn : ∀ n, ((declaredInstanceBindings (strip v x.c) ++ (moduleFrame (strip v x.c)).bindings).filter
      (·.form == .let_)).any (·.name == n) =
      ((declaredInstanceBindings x.c ++ (moduleFrame x.c).bindings).filter (·.form == .let_)).any
        (·.name == n) := by
    intro n
    rw [strip_declared, strip_moduleFrame]
    simp only [mapFrame, ← List.map_append, List.filter_map, List.any_map]
    rfl
  unfold isUnmarked
  simp only [hn]
  rw [strip_instance, strip_itemsOf, strip_refs, List.any_map, any_strip v _ (by strips),
    any_strip v]
  · simp only [Function.comp_def, ref_binding, Option.isNone_map]
    rfl
  · intro it
    cases it with
    | variableDecl k ds e code =>
      cases k <;> simp only [stripItem, varForm] <;> cases e <;> cases v <;> rfl
    | exportNamed specs src code =>
      cases src with
      | none => rfl
      | some src => rcases strip_named v specs src code with h | h <;> rw [h]
    | exportAll src e code => rcases strip_all v src e code with h | h <;> rw [h]
    | _ => rfl
theorem s8 : (stripCtx v x).checkMode = x.checkMode := by
  unfold Ctx.checkMode
  rw [strip_inst, show (stripCtx v x).runes = x.runes from rfl]
  split
  · refine app2 ?_ ?_
    · rw [show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.filterMap_map]
      refine congrArg (List.filterMap · _) (funext fun r => ?_)
      simp only [Function.comp, ref_binding, Option.isNone_map]
      rfl
    · refine filterMap_strip v _ ?_ _
      intro it
      cases it with
      | variableDecl k ds e code =>
        cases k <;> simp only [stripItem, varForm] <;> cases e <;> cases v <;> rfl
      | exportNamed specs src code =>
        cases src with
        | none => rfl
        | some src => rcases strip_named v specs src code with h | h <;> rw [h]
      | exportAll src e code => rcases strip_all v src e code with h | h <;> rw [h]
      | _ => rfl
  · rw [show isUnmarked (stripCtx v x).syn (stripCtx v x).st (stripCtx v x).opts (stripCtx v x).c =
      isUnmarked x.syn x.st x.opts x.c from strip_unmarked v x,
      show (stripCtx v x).frags = x.frags.map (mapFrag v) from rfl, List.filterMap_map]
    rfl
theorem s9 : (stripCtx v x).checkBinds = x.checkBinds := by
  unfold Ctx.checkBinds
  rw [binds_env, List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun b => ?_)
  simp only [strip_bindTarget, resolve_map]
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [any_unexport v _ _ (fun _ => rfl)]
  · rename_i n isp _
    cases resolve b.env n with
    | some bd => simp only [Option.map_some, strip_assignCode]
    | none => simp only [Option.map_none, stripCtx, strip_storeSubscription]
theorem s10 : (stripCtx v x).checkAwait = x.checkAwait := by
  unfold Ctx.checkAwait
  rw [strip_inst, binds_env, List.filterMap_map, List.filterMap_map,
    show (stripCtx v x).frags = x.frags.map (mapFrag v) from rfl, List.filter_map]
  simp only [Function.comp_def, strip_code, List.map_map, List.filterMap_map]
  rfl
theorem strip_placement (f : FragOcc) (r : Rune) (p : RefParent) :
    (stripCtx v x).placementCode (mapFrag v f) r p = x.placementCode f r p := by
  unfold Ctx.placementCode
  simp only [show (mapFrag v f).env = mapEnv v f.env from rfl, rune_env]
  rfl
theorem strip_callDiags (r : RefOcc) (site : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) :
    (stripCtx v x).callDiags (mapRef v r) site n sp aw rest = x.callDiags r site n sp aw rest := by
  unfold Ctx.callDiags
  simp only [show (mapRef v r).occ = mapFrag v r.occ from rfl, strip_placement]
  rfl
theorem strip_runeWalk (r : RefOcc) (site : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String),
      Ctx.runeDiags.walk (stripCtx v x) (mapRef v r) site sp n steps =
        Ctx.runeDiags.walk x r site sp n steps
  | [], n => by simp only [Ctx.runeDiags.walk]
  | .computed :: _, n => by simp only [Ctx.runeDiags.walk]
  | .member p :: rest, n => by simp only [Ctx.runeDiags.walk, strip_runeWalk r site sp rest]
  | .callee .. :: _, n => by simp only [Ctx.runeDiags.walk, strip_callDiags]
theorem strip_runeDiags (r : RefOcc) : (stripCtx v x).runeDiags (mapRef v r) = x.runeDiags r := by
  unfold Ctx.runeDiags
  exact strip_runeWalk v x r _ _ _ _
theorem s11 : (stripCtx v x).checkRunes = x.checkRunes := by
  have hr : (stripCtx v x).runeRefs = x.runeRefs.map (mapRef v) := by
    unfold Ctx.runeRefs
    rw [show (stripCtx v x).runes = x.runes from rfl]
    split
    · simp only [stripCtx, List.filter_map, Function.comp_def, strip_isRune]
    · rfl
  have hl : ∀ ru, (stripCtx v x).laterCalls (x.runeRefs.map (mapRef v)) ru =
      (x.laterCalls x.runeRefs ru).map (mapRef v) := by
    intro ru
    unfold Ctx.laterCalls
    simp only [List.filter_map, List.any_map]
    rfl
  unfold Ctx.checkRunes
  simp only [hr, hl, List.flatMap_map, List.map_map, strip_runeDiags]
  rw [show (stripCtx v x).visits = x.visits.map (mapVisit v) from rfl, List.flatMap_map]
  rfl
theorem s12 : (stripCtx v x).checkProps = x.checkProps := by
  unfold Ctx.checkProps
  rw [strip_inst, flatMap_strip v _ (by strips),
    show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl]
  have hb : ∀ r, ((mapRef v r).binding.any (·.scope == .instance)) =
      r.binding.any (·.scope == .instance) := by
    intro r; rw [ref_binding, any_unexport v _ _ (fun _ => rfl)]
  simp only [List.filterMap_map, Function.comp_def, hb]
  simp only [stripCtx, strip_scopeEnv, rune_env]
  rfl
theorem s13 : (stripCtx v x).checkAssignments = x.checkAssignments := by
  unfold Ctx.checkAssignments
  rw [show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.filterMap_map]
  refine congrArg (List.filterMap · _) (funext fun r => ?_)
  simp only [Function.comp, ref_binding]
  cases r.binding with
  | none => rfl
  | some b => simp only [Option.map_some, Option.bind_some, strip_assignCode]; rfl
theorem s14 : (stripCtx v x).checkTemplate = x.checkTemplate := by
  have he : ∀ w ign e, (stripCtx v x).elementDiags (mapVisit v w) ign e = x.elementDiags w ign e := by
    intro w ign e
    unfold Ctx.elementDiags
    simp only [show (mapVisit v w).env = mapEnv v w.env from rfl, resolve_map, Option.isNone_map]
    rfl
  have hf : ∀ w, (stripCtx v x).fragmentDiags (mapVisit v w) = x.fragmentDiags w := by
    intro w
    unfold Ctx.fragmentDiags
    simp only [he]
    rfl
  unfold Ctx.checkTemplate Ctx.checkComponentWide
  rw [show (stripCtx v x).visits = x.visits.map (mapVisit v) from rfl]
  simp only [List.flatMap_map, hf]
  rfl
theorem scripts_flat {α : Type} (f : List StaticAttribute → List α) :
    (strip v c).scripts.flatMap (fun s => f s.attributes) = c.scripts.flatMap (fun s => f s.attributes) := by
  unfold strip; simp only [List.flatMap_map]; rfl
theorem s15 : (stripCtx v x).checkScriptWarnings = x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings
  simp only [stripCtx, strip_module]
  rw [scripts_flat v x.c (fun as => as.filterMap _)]
  cases moduleScript x.c <;> rfl
theorem s16 : (stripCtx v x).checkNonReactive = x.checkNonReactive := by
  unfold Ctx.checkNonReactive
  rw [strip_mod, strip_inst, strip_bind, show (stripCtx v x).runes = x.runes from rfl]
  split
  · rfl
  dsimp only
  rw [flatMap_strip v _ (by strips)]
  simp only [show (stripCtx v x).c = strip v x.c from rfl, show (stripCtx v x).st = x.st from rfl,
    strip_instanceFrame, mapFrame, ← List.map_append, List.filter_map, List.filterMap_map]
  simp only [Function.comp_def, strip_reassigned, show (stripCtx v x).syn = x.syn from rfl, strip_rune,
    show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.any_map, ref_binding]
  have hb : ∀ (r : RefOcc) (b : Binding), ((r.binding.map (unexport v)).any (sameBinding (unexport v b))) =
      r.binding.any (sameBinding b) := by
    intro r b; rw [any_unexport v _ _ (fun _ => rfl)]; rfl
  simp only [hb]
  rfl
theorem s17 (hv : v = false ∨ x.runes = true) : (stripCtx v x).checkLegacy = x.checkLegacy := by
  have hd : ((stripCtx v x).refs.any (fun r => r.name == "$$slots" && r.binding.isNone)) =
      x.refs.any (fun r => r.name == "$$slots" && r.binding.isNone) := by
    rw [show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.any_map]
    simp only [Function.comp_def, ref_binding, Option.isNone_map]
    rfl
  rcases hv with rfl | hr
  · have hu : ∀ b, unexport false b = b := by intro b; cases b; simp [unexport]
    have hu' : unexport false = id := funext hu
    have hfr : ∀ fr, mapFrame false fr = fr := by
      intro fr; cases fr; simp [mapFrame, hu']
    have hf' : mapFrame false = id := funext hfr
    have hen : ∀ e, mapEnv false e = e := by intro e; simp [mapEnv, hf']
    have h : stripCtx false x = { x with c := strip false x.c } := by
      unfold stripCtx
      have h1 : mapRef false = id := by funext r; simp [mapRef, mapFrag, hen]
      have h2 : mapFrag false = id := by funext r; simp [mapFrag, hen]
      have h3 : mapVisit false = id := by funext r; simp [mapVisit, hen]
      simp only [h1, h2, h3, List.map_id]
    have hrs : (stripCtx false x).reactiveStatements = x.reactiveStatements := by
      unfold Ctx.reactiveStatements
      rw [strip_inst]
      refine filterMap_strip false _ ?_ _
      strips
    have hre : ∀ b, (stripCtx false x).reassigned b = x.reassigned b := by
      intro b
      have := strip_reassigned false x b
      rwa [hu] at this
    have hed : (stripCtx false x).reactiveEdges = x.reactiveEdges := by
      unfold Ctx.reactiveEdges
      rw [hrs, h]
      rfl
    unfold Ctx.checkLegacy
    dsimp only
    rw [hrs, hed, strip_mod, strip_inst, hd]
    simp only [hre]
    rw [show declaredInstanceBindings (stripCtx false x).c = declaredInstanceBindings x.c from by
      rw [show (stripCtx false x).c = strip false x.c from rfl, strip_declared, hu', List.map_id]]
    rw [show (stripCtx false x).runes = x.runes from rfl]
    split
    · rw [h]; rfl
    refine app2 (app2 (app2 (app2 ?_ ?_) ?_) ?_) ?_
    · rw [h]; rfl
    · rfl
    · refine congrArg (List.map _) (app2 (by rw [h]) ?_)
      refine filterMap_strip false _ ?_ _
      strips
    · rw [h]; rfl
    · have hsp : ∀ (g : List Span → List Binding → List Diagnostic) a a' b b', a = a' → b = b' →
          g a b = g a' b' := by intro g a a' b b' h h'; rw [h, h']
      have hrf : (stripCtx false x).refs = x.refs := by rw [h]
      rw [hrf]
      refine hsp (fun es ps => ps.filterMap (fun b =>
        if x.refs.any (fun r => (r.binding.any (sameBinding b) &&
          !es.any (·.contains r.ref.span)) || r.name == "$" ++ b.name) then none
        else some (diag .export_let_unused b.span))) _ _ _ _ ?_ ?_
      · refine filterMap_strip false _ ?_ _
        strips
      · refine flatMap_strip false _ ?_ _
        intro it
        cases it with
        | variableDecl k ds e code => cases e <;> cases k <;> rfl
        | exportNamed specs src code =>
          cases src with
          | none => rfl
          | some src => rcases strip_named false specs src code with h | h <;> rw [h]
        | exportAll src e code => rcases strip_all false src e code with h | h <;> rw [h]
        | _ => rfl
  · unfold Ctx.checkLegacy
    dsimp only
    rw [hd, ite_eq_left hr, ite_eq_left (show (stripCtx v x).runes = true from hr)]
    rw [show (stripCtx v x).visits = x.visits.map (mapVisit v) from rfl]
    simp only [List.flatMap_map, List.any_map]
    rfl
theorem s18 : (stripCtx v x).checkAttributeDuplicates = x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates
  have h : (strip v x.c).scripts.map (·.attributes) = x.c.scripts.map (·.attributes) := by
    unfold strip; simp only [List.map_map]; rfl
  simp only [stripCtx, h, List.flatMap_map]
  rfl
theorem s19 : (stripCtx v x).checkOptionsElement = x.checkOptionsElement := by
  rfl

theorem strip_base (h7 : VarOk v x) (hv : v = false ∨ x.runes = true) :
    (stripCtx v x).base = x.base := by
  unfold Ctx.base
  rw [s1, s2, s3, s4, s5, s6, s7 _ _ h7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17 _ _ hv, s18, s19]

theorem strip_ignores (sp : Span) :
    (stripCtx v x).scriptIgnoreCodes sp = x.scriptIgnoreCodes sp := by
  unfold Ctx.scriptIgnoreCodes
  have h : (stripCtx v x).c.scripts.filter (fun s => s.content.span.contains sp) =
      (x.c.scripts.filter (fun s => s.content.span.contains sp)).map (stripScript v) := by
    unfold stripCtx strip
    simp only [List.filter_map]
    rfl
  rw [h]
  simp only [List.flatMap_map]
  rfl

theorem strip_modeWith (r : RefOcc) : (stripCtx v x).modeWith (mapRef v r) = x.modeWith r := by
  unfold Ctx.modeWith stripCtx
  simp only [strip_effective, strip_free]

theorem strip_withRef (r : RefOcc) :
    (stripCtx v x).withRef (mapRef v r) = stripCtx v (x.withRef r) := by
  unfold Ctx.withRef
  rw [strip_modeWith]
  unfold stripCtx
  simp only [List.map_append, List.map_cons, List.map_nil]

end Groups

theorem strip_mkCtx : mkCtx syn st o (strip v c) = stripCtx v (mkCtx syn st o c) := by
  unfold mkCtx stripCtx
  rw [strip_mode, strip_frags, strip_refs, strip_visits, strip_classRefs]

end SvelteStatic.Pkg01SourceText03
