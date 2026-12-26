/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: the erasure of import and export declarations
  (ts.erase.imports): the modules that the erased program requests, in order, and the bindings that
  its import declarations declare and its export declarations refer to.
-/
import SvelteStatic.Pkg03Scoping09Eval

namespace SvelteStatic.Pkg03Scoping09

open SvelteCore SvelteStatic.Es

/-- The String of a literal node. -/
def strOf : Es → Option String
  | .lit (.string s) _ => some s
  | _ => none

/-- The module specifier that a statement requests (ECMA-262 ModuleRequests): an import declaration,
    `export ... from` and `export * from`. -/
def requestOf : Es → Option String
  | .importDecl src _ _ _ => some src
  | .node t ks _ =>
    if t = "ExportFromDeclaration" ∨ t = "ExportAllDeclaration" then ks.getLast?.bind strOf else none
  | _ => none

/-- The module specifiers that a program requests, in order (ECMA-262 ModuleRequests). -/
def requests (prog : List Es) : List String := prog.filterMap requestOf

/-- A specifier remains (ts.erase.imports). An empty list of specifiers is kept as it is written: it
    has no specifier that is marked `type`. -/
def remains (marks : List Bool) : Bool := marks.isEmpty || marks.any (!·)

/-- The module that a statement of a TypeScript program loads. -/
def loadOf : Ts → Option String
  | .importDecl t src specs _ => if !t && remains (specs.map (·.typeOnly)) then some src else none
  | .exportSpecs t src specs _ => if !t && remains (specs.map (·.typeOnly)) then src else none
  | .exportAll t _ src _ => if !t then some src else none
  | _ => none

/-- **Which statements load a module** (ts.erase.imports): an import declaration, an `export ... from`
    and an `export * from` that are not type-only, and that have, if they have specifiers, one that
    is not marked `type`. -/
inductive Loads : Ts → String → Prop
  | import_ (src : String) {specs : List ImportSpec} (s : Span) :
      (specs ≠ [] → ∃ x ∈ specs, x.typeOnly = false) → Loads (.importDecl false src specs s) src
  | export_ (src : String) {specs : List ExportSpec} (s : Span) :
      (specs ≠ [] → ∃ x ∈ specs, x.typeOnly = false) → Loads (.exportSpecs false (some src) specs s) src
  | all (a : Option String) (src : String) (s : Span) : Loads (.exportAll false a src s) src

theorem remains_iff {α : Type} {l : List α} {f : α → Bool} :
    remains (l.map f) = true ↔ (l ≠ [] → ∃ x ∈ l, f x = false) := by
  cases l <;> simp [remains]

theorem loadOf_iff (t : Ts) (src : String) : loadOf t = some src ↔ Loads t src := by
  constructor
  · intro h
    cases t <;> simp only [loadOf, reduceCtorEq] at h
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true', remains_iff] at hc
        obtain ⟨rfl, hc⟩ := hc
        exact .import_ _ _ hc
      · cases h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', remains_iff] at hc
        obtain ⟨rfl, hc⟩ := hc
        subst h
        exact .export_ _ _ hc
      · cases h
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.not_eq_true'] at hc; subst hc
        exact .all ..
      · cases h
  · intro h
    cases h with
    | import_ _ _ h => simp [loadOf, remains_iff.mpr h]
    | export_ _ _ h => simp [loadOf, remains_iff.mpr h]
    | all => simp [loadOf]

/-- A statement of a program (ts.erase.imports): an `export` declaration with a module specifier is
    written as such, and only a class declaration (also one with `declare`) can have decorators. The converter of the
    generated tests writes statements so, and the command evaluates it. -/
def isStatement : Ts → Bool
  | .node t _ _ _ => !(t == "ExportFromDeclaration" || t == "ExportAllDeclaration")
  | .typed _ _ _ _ | .wrap _ _ _ _ | .paramProp _ _ _ => false
  | .decorated _ (.cls _ _ _ _ _ _ _) _ | .decorated _ (.declared _ _) _ => true
  | .decorated _ _ _ => false
  | _ => true

theorem dropsAll_remains (t : Bool) (l : List Bool) : dropsAll t l = !(!t && remains l) := by
  cases t with
  | true => rfl
  | false =>
    cases l with
    | nil => rfl
    | cons b l => simp [dropsAll, remains, List.all_eq_not_any_not]

theorem requestOf_erase {t : Ts} (h : isStatement t = true) :
    (if removed t then none else requestOf (erase t)) = loadOf t := by
  cases t with
  | importDecl t src specs s =>
    simp only [removed, dropsAll_remains, erase, requestOf, loadOf]
    cases (!t && remains (specs.map (·.typeOnly))) <;> rfl
  | exportSpecs t src specs s =>
    simp only [removed, dropsAll_remains, erase, loadOf]
    cases (!t && remains (specs.map (·.typeOnly))) <;> cases src <;>
      simp [requestOf, strOf]
  | exportAll t a src s =>
    simp only [removed, erase, loadOf]
    cases t <;> simp [requestOf, strOf]
  | node t ks tys s =>
    simp only [isStatement, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp [removed, erase, requestOf, loadOf, h.1, h.2]
  | exportDecl d s => simp [erase, requestOf, loadOf]
  | decorated ds t s =>
    cases t <;> simp [isStatement] at h
    · simp [erase, requestOf, loadOf]
    · simp [removed, loadOf]
  | typed | wrap | paramProp => simp [isStatement] at h
  | _ => simp [erase, requestOf, loadOf]

/-- **The modules that the erased program loads** (ts.erase.imports: "the whole declaration MUST be
    removed, so that the imported module is not loaded by it"): those of the statements that load a
    module, in their order. -/
theorem requests_erase {prog : List Ts} (h : ∀ t ∈ prog, isStatement t = true) :
    requests (eraseL prog) = prog.filterMap loadOf := by
  unfold requests
  induction prog with
  | nil => rfl
  | cons t ts ih =>
    have h1 := requestOf_erase (h t List.mem_cons_self)
    have h2 := ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    simp only [eraseL, List.filterMap_cons]
    cases hr : removed t with
    | true =>
      rw [hr] at h1
      simp only [↓reduceIte] at h1 ⊢
      rw [h2, ← h1]
    | false =>
      rw [hr] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [List.filterMap_cons, h1, h2]

/-- `requests_erase`, by module specifier: the erased program loads `src` exactly when a statement of
    the TypeScript program loads it (ts.erase.imports). -/
theorem requests_iff {prog : List Ts} (h : ∀ t ∈ prog, isStatement t = true) (src : String) :
    src ∈ requests (eraseL prog) ↔ ∃ t ∈ prog, Loads t src := by
  rw [requests_erase h, List.mem_filterMap]
  exact exists_congr fun t => and_congr_right fun _ => loadOf_iff t src

/-- **The bindings of an erased import declaration** (ts.erase.imports: "the specifiers marked `type`
    MUST be removed"): the local names of the specifiers that are not marked `type`, in order, as
    bindings of an import. The names of a type-only import and of specifiers marked `type` are not
    declared. -/
theorem import_bindings (t : Bool) (src : String) (specs : List ImportSpec) (s : Span) (c : Es.Ctx) :
    (decls (walkList .expr c (eraseL [.importDecl t src specs s]))).map (fun d => (d.name, d.sp, d.form)) =
      if t then [] else (specs.filter (fun x => !x.typeOnly)).map
        (fun x => (x.local.name, x.local.span, .import_)) := by
  have key : ∀ l : List ImportSpec, (decls (walk .expr c (.importDecl src (l.map (fun x => (x.local, false)))
      (l.filterMap (·.imported)) s))).map (fun d => (d.name, d.sp, d.form)) =
      l.map (fun x => (x.local.name, x.local.span, .import_)) := by
    intro l
    simp only [walk]
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, decls, List.filterMap_cons] at ih ⊢
      simp only [ih]
      rfl
  simp only [eraseL, removed]
  cases t with
  | true => simp [dropsAll, walkList, decls]
  | false =>
    by_cases hd : dropsAll false (specs.map (·.typeOnly)) = true
    case neg =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, walkList, List.append_nil, erase]
      exact key _
    case pos =>
      have : specs.filter (fun x => !x.typeOnly) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases dropsAll_iff.mp hd with h | h
        · cases h
        · simp [h.2 x hx]
      simp [hd, this, walkList, decls]

/-- **The references of an erased export declaration** without a module specifier (ts.erase.imports):
    the local names of the specifiers that are not marked `type`, in order. -/
theorem export_references (t : Bool) (specs : List ExportSpec) (s : Span) (c : Es.Ctx) :
    (refs (walkList .expr c (eraseL [.exportSpecs t none specs s]))).map (fun r => (r.name, r.sp)) =
      if t then [] else (specs.filter (fun x => !x.typeOnly)).map (fun x => (x.local.name, x.local.span)) := by
  have key : ∀ l : List ExportSpec,
      (refs (walk .expr c (.exportNamed (l.map (fun x => .ident x.local.name x.local.span)) s))).map
        (fun r => (r.name, r.sp)) = l.map (fun x => (x.local.name, x.local.span)) := by
    intro l
    simp only [walk]
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, refs, List.flatMap_cons, List.filterMap_append] at ih ⊢
      simp [ih]
  simp only [eraseL, removed]
  cases t with
  | true => simp [dropsAll, walkList, refs]
  | false =>
    by_cases hd : dropsAll false (specs.map (·.typeOnly)) = true
    case neg =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, walkList, List.append_nil, erase]
      exact key _
    case pos =>
      have : specs.filter (fun x => !x.typeOnly) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases dropsAll_iff.mp hd with h | h
        · cases h
        · simp [h.2 x hx]
      simp [hd, this, walkList, refs]

end SvelteStatic.Pkg03Scoping09
