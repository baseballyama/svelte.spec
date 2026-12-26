/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: what the erasure does to a tree
  (ts.erase.annotations, ts.erase.declarations).

  * `removed_iff` lists the removed nodes as the requirements do;
  * `frame_erase` and `children_erase` say what the erasure of a node is: a node of the same kind
    with the same names, flags and position, whose children are the erased children that are not
    removed, in their order; `nodes_erase` says it for the whole tree. The trees `Es` have no place
    for types and modifiers, so nothing of TypeScript is left;
  * `erase_edit`: any change of the types and of the erasable modifiers of a component, at any
    depth, leaves its erasure as it is.
-/
import SvelteStatic.Pkg03Scoping09Invalid

namespace SvelteStatic.Pkg03Scoping09

open SvelteCore SvelteStatic.Es

/-! ## The removed nodes -/

/-- **The declarations, members and imports that are removed** (ts.erase.declarations: interface
    declarations, type alias declarations and index signatures (`typeDecl`), `declare` declarations
    of variables, functions, classes, modules, namespaces and `declare global`, namespaces that
    contain only type declarations, overload signatures of functions, methods and constructors,
    abstract methods and abstract property declarations, fields with `declare`; ts.erase.imports: a
    type-only import or export declaration, and one with named specifiers that are all marked `type`),
    exported or not, with decorators or not. -/
inductive Removed : Ts → Prop
  | type (k : TypeDeclKind) (n : String) (tys : List Ty) (s : Span) : Removed (.typeDecl k n tys s)
  | declared (d : Ts) (s : Span) : Removed (.declared d s)
  | ambient (body : List Ts) (s : Span) : Removed (.ns true body s)
  | typesOnly {body : List Ts} (s : Span) : (∀ t ∈ body, TypesOnly t) → Removed (.ns false body s)
  | overload (ps : List Ts) (tys : List Ty) (s : Span) : Removed (.signature ps tys s)
  | memberOverload (mk : MethodKind) (st : Bool) (k : Key) (ke ps : List Ts) (tys : List Ty) (fs : Span)
      (m : Mods) (s : Span) : Removed (.method mk st k ke (.signature ps tys fs) m s)
  | abstractMethod (mk : MethodKind) (st : Bool) (k : Key) (ke : List Ts) (f : Ts) {m : Mods} (s : Span) :
      m.abstract_ = true → Removed (.method mk st k ke f m s)
  | field (st : Bool) (k : Key) (ke v : List Ts) {m : Mods} (acc : Bool) (tys : List Ty) (s : Span) :
      m.declare_ = true ∨ m.abstract_ = true → Removed (.field st k ke v m acc tys s)
  | importType (src : String) (specs : List ImportSpec) (s : Span) : Removed (.importDecl true src specs s)
  | importTypes (src : String) {specs : List ImportSpec} (s : Span) : specs ≠ [] →
      (∀ x ∈ specs, x.typeOnly = true) → Removed (.importDecl false src specs s)
  | exportType (src : Option String) (specs : List ExportSpec) (s : Span) :
      Removed (.exportSpecs true src specs s)
  | exportTypes (src : Option String) {specs : List ExportSpec} (s : Span) : specs ≠ [] →
      (∀ x ∈ specs, x.typeOnly = true) → Removed (.exportSpecs false src specs s)
  | exportAllType (a : Option String) (src : String) (s : Span) : Removed (.exportAll true a src s)
  | exported {d : Ts} (s : Span) : Removed d → Removed (.exportDecl d s)
  | decorated {t : Ts} (ds : List Ts) (s : Span) : Removed t → Removed (.decorated ds t s)

theorem dropsAll_iff {α : Type} {t : Bool} {l : List α} {f : α → Bool} :
    dropsAll t (l.map f) = true ↔ t = true ∨ (l ≠ [] ∧ ∀ x ∈ l, f x = true) := by
  cases l <;> simp [dropsAll]

/-- **The model removes exactly the nodes that the requirements name.** -/
theorem removed_iff (t : Ts) : removed t = true ↔ Removed t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | typeDecl => exact ⟨fun _ => .type .., fun _ => rfl⟩
    | declared => exact ⟨fun _ => .declared .., fun _ => rfl⟩
    | signature => exact ⟨fun _ => .overload .., fun _ => rfl⟩
    | ns d body s =>
      cases d with
      | true => exact ⟨fun _ => .ambient .., fun _ => rfl⟩
      | false =>
        simp only [removed, Bool.false_or, typesOnlyL_iff]
        exact ⟨fun h => .typesOnly s (fun t ht => (typesOnly_iff t).mp (h t ht)),
          fun h => by cases h with | typesOnly _ h => exact fun t ht => (typesOnly_iff t).mpr (h t ht)⟩
    | field st k ke v m acc tys s =>
      simp only [removed, Bool.or_eq_true]
      exact ⟨fun h => .field _ _ _ _ _ _ _ h, fun h => by cases h; assumption⟩
    | method mk st k ke f m s =>
      simp only [removed, Bool.or_eq_true]
      constructor
      · rintro (h | h)
        · exact .abstractMethod _ _ _ _ _ _ h
        · cases f <;> simp [isSignature] at h
          exact .memberOverload ..
      · intro h; cases h with
        | memberOverload => exact .inr rfl
        | abstractMethod _ _ _ _ _ _ h => exact .inl h
    | importDecl t src specs s =>
      simp only [removed, dropsAll_iff]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact .importType ..
        · cases t
          · exact .importTypes _ _ h1 h2
          · exact .importType ..
      · intro h; cases h with
        | importType => exact .inl rfl
        | importTypes _ _ h1 h2 => exact .inr ⟨h1, h2⟩
    | exportSpecs t src specs s =>
      simp only [removed, dropsAll_iff]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact .exportType ..
        · cases t
          · exact .exportTypes _ _ h1 h2
          · exact .exportType ..
      · intro h; cases h with
        | exportType => exact .inl rfl
        | exportTypes _ _ h1 h2 => exact .inr ⟨h1, h2⟩
    | exportAll t a src s =>
      simp only [removed]
      exact ⟨fun h => by subst h; exact .exportAllType .., fun h => by cases h; rfl⟩
    | exportDecl d s =>
      simp only [removed, ih d (by simp [Ts.kids])]
      exact ⟨fun h => .exported s h, fun h => by cases h; assumption⟩
    | decorated ds t s =>
      simp only [removed, ih t (by simp [Ts.kids])]
      exact ⟨fun h => .decorated ds s h, fun h => by cases h; assumption⟩
    | _ => exact ⟨fun h => by simp [removed] at h, fun h => by cases h⟩

/-! ## The nodes of the erased tree -/

/-- The nodes of a list that are not removed (ts.erase.declarations, ts.erase.imports). -/
def kept (l : List Ts) : List Ts := l.filter (fun t => !removed t)

/-- The parameters that are not removed: without a `this` parameter (ts.erase.annotations). -/
def keptParams (l : List Ts) : List Ts := kept (dropThis l)

/-- The place of a child in a frame. -/
def hole : Es := .leaf "" ⟨0, 0⟩

/-- A hole for every node of a list. -/
def holes {α : Type} (l : List α) : List Es := l.map (fun _ => hole)

/-- A node of a tree without its children: its kind, names, flags, keys and position, and how many
    children it has in each place. -/
def frame : Es → Es
  | .ident n s => .ident n s
  | .leaf t s => .leaf t s
  | .lit l s => .lit l s
  | .node t ks s => .node t (holes ks) s
  | .call _ args o s => .call hole (holes args) o s
  | .new _ args s => .new hole (holes args) s
  | .member _ p k s => .member hole (holes p) k s
  | .assign op _ _ s => .assign op hole hole s
  | .update _ s => .update hole s
  | .await _ s => .await hole s
  | .func k n ps b eb s => .func k n (holes ps) (holes b) eb s
  | .cls d n sup ms s => .cls d n (holes sup) (holes ms) s
  | .field st k ke v s => .field st k (holes ke) (holes v) s
  | .method mk st k ke _ s => .method mk st k (holes ke) hole s
  | .staticBlock b s => .staticBlock (holes b) s
  | .objectPat ps s => .objectPat (holes ps) s
  | .arrayPat es s => .arrayPat (holes es) s
  | .property ke _ s => .property (holes ke) hole s
  | .defaultVal _ _ s => .defaultVal hole hole s
  | .rest _ s => .rest hole s
  | .varDecl k ds s => .varDecl k (holes ds) s
  | .declarator _ i s => .declarator hole (holes i) s
  | .block b s => .block (holes b) s
  | .forStmt h _ s => .forStmt (holes h) hole s
  | .forInOf a _ _ _ s => .forInOf a hole hole hole s
  | .catchClause ps b s => .catchClause (holes ps) (holes b) s
  | .switchStmt _ cs s => .switchStmt hole (holes cs) s
  | .labeled d _ s => .labeled d hole s
  | .importDecl src specs imported s => .importDecl src specs imported s
  | .exportNamed ls s => .exportNamed (holes ls) s

/-- What a TypeScript wrapper, an annotated binding, a decorated node or a parameter property
    consists of when TypeScript is taken away (ts.erase.annotations, ts.erase.expressions). -/
def inner? : Ts → Option Ts
  | .typed t _ _ _ | .wrap _ t _ _ | .decorated _ t _ | .paramProp _ t _ => some t
  | _ => none

/-- Import and export declarations with specifiers, whose erasure is described in
    Pkg03Scoping09Imports.lean (ts.erase.imports). -/
def isModuleDecl : Ts → Bool
  | .importDecl _ _ _ _ | .exportSpecs _ _ _ _ | .exportAll _ _ _ _ => true
  | _ => false

/-- The frame of a node of a TypeScript tree (sec-typescript-erasure: "Nothing else changes"): that
    of the same ECMAScript node, without its types and modifiers, and with places only for the
    children that are not removed. A TypeScript declaration is an empty statement. -/
def tframe : Ts → Es
  | .ident n s => .ident n s
  | .leaf t s => .leaf t s
  | .lit l s => .lit l s
  | .node t ks _ s => .node t (holes (kept ks)) s
  | .call _ args o _ s => .call hole (holes (kept args)) o s
  | .new _ args _ s => .new hole (holes (kept args)) s
  | .member _ p k s => .member hole (holes (kept p)) k s
  | .assign op _ _ s => .assign op hole hole s
  | .update _ s => .update hole s
  | .await _ s => .await hole s
  | .func k n ps b eb _ s => .func k n (holes (keptParams ps)) (holes (kept b)) eb s
  | .cls d _ n sup ms _ s => .cls d n (holes (kept sup)) (holes (kept ms)) s
  | .field st k ke v _ _ _ s => .field st k (holes (kept ke)) (holes (kept v)) s
  | .method mk st k ke _ _ s => .method mk st k (holes (kept ke)) hole s
  | .staticBlock b s => .staticBlock (holes (kept b)) s
  | .objectPat ps s => .objectPat (holes (kept ps)) s
  | .arrayPat es s => .arrayPat (holes (kept es)) s
  | .property ke _ s => .property (holes (kept ke)) hole s
  | .defaultVal _ _ s => .defaultVal hole hole s
  | .rest _ s => .rest hole s
  | .varDecl k ds s => .varDecl k (holes (kept ds)) s
  | .declarator _ i s => .declarator hole (holes (kept i)) s
  | .block b s => .block (holes (kept b)) s
  | .forStmt h _ s => .forStmt (holes (kept h)) hole s
  | .forInOf a _ _ _ s => .forInOf a hole hole hole s
  | .catchClause ps b s => .catchClause (holes (kept ps)) (holes (kept b)) s
  | .switchStmt _ cs s => .switchStmt hole (holes (kept cs)) s
  | .labeled d _ s => .labeled d hole s
  | .exportDecl _ s => .node "ExportNamedDeclaration" [hole] s
  | t => .leaf "EmptyStatement" t.span

/-- The children of a node of a TypeScript tree that remain: those that are not removed, in their
    order, without decorators and without a `this` parameter. -/
def valueKids : Ts → List Ts
  | .node _ ks _ _ => kept ks
  | .call f args _ _ _ | .new f args _ _ => f :: kept args
  | .member o p _ _ => o :: kept p
  | .assign _ t v _ | .defaultVal t v _ => [t, v]
  | .update t _ | .await t _ | .rest t _ | .labeled _ t _ | .exportDecl t _ => [t]
  | .func _ _ ps b _ _ _ => keptParams ps ++ kept b
  | .cls _ _ _ sup ms _ _ => kept sup ++ kept ms
  | .field _ _ ke v _ _ _ _ => kept ke ++ kept v
  | .method _ _ _ ke f _ _ => kept ke ++ [f]
  | .staticBlock b _ | .objectPat b _ | .arrayPat b _ | .varDecl _ b _ | .block b _ => kept b
  | .property ke v _ => kept ke ++ [v]
  | .declarator t i _ => t :: kept i
  | .forStmt h b _ => kept h ++ [b]
  | .forInOf _ l r b _ => [l, r, b]
  | .catchClause ps b _ => kept ps ++ kept b
  | .switchStmt d cs _ => d :: kept cs
  | _ => []

theorem mem_kept {c : Ts} {l : List Ts} (h : c ∈ kept l) : c ∈ l := (List.mem_filter.mp h).1

theorem mem_dropThis {c : Ts} {l : List Ts} (h : c ∈ dropThis l) : c ∈ l := by
  cases l with
  | nil => cases h
  | cons p ps =>
    simp only [dropThis] at h; split at h
    · exact List.mem_cons_of_mem _ h
    · exact h

theorem mem_keptParams {c : Ts} {l : List Ts} (h : c ∈ keptParams l) : c ∈ l :=
  mem_dropThis (mem_kept h)

/-- A child that remains is a child. -/
theorem valueKids_kids {c t : Ts} (h : c ∈ valueKids t) : c ∈ t.kids := by
  cases t <;> simp only [valueKids, Ts.kids, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at h ⊢ <;>
    first
    | exact h
    | exact mem_kept h
    | exact h.imp_right mem_kept
    | exact h.imp_left mem_kept
    | exact h.imp mem_kept mem_kept
    | exact h.imp mem_keptParams mem_kept

theorem inner_kids {t t' : Ts} (h : inner? t = some t') : t' ∈ t.kids := by
  cases t <;> simp only [inner?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp [Ts.kids]

theorem sizeOf_valueKid {c t : Ts} (h : c ∈ valueKids t) : sizeOf c < sizeOf t :=
  sizeOf_kid (valueKids_kids h)

theorem sizeOf_inner {t t' : Ts} (h : inner? t = some t') : sizeOf t' < sizeOf t :=
  sizeOf_kid (inner_kids h)

theorem eraseL_kept (l : List Ts) : eraseL l = (kept l).map erase := eraseL_eq l

theorem eraseParams_kept (l : List Ts) : eraseParams l = (keptParams l).map erase := by
  rw [eraseParams_eq, eraseL_kept]; rfl

/-- **The kind, names, flags and position of an erased node are those of the node**
    (sec-typescript-erasure: "Nothing else changes"; a field with `public`, `private`, `protected`,
    `readonly` or `override` is a field with the same key). -/
theorem frame_erase {t : Ts} (h : inner? t = none) (hm : isModuleDecl t = false) :
    frame (erase t) = tframe t := by
  cases t <;> first
    | (cases h; done)
    | (cases hm; done)
    | simp [erase, frame, tframe, eraseL_kept, eraseParams_kept, holes, Ts.span]

/-- **The children of an erased node are the erased children that remain, in their order.** -/
theorem children_erase {t : Ts} (h : inner? t = none) (hm : isModuleDecl t = false) :
    Unified.children (erase t) = (valueKids t).map erase := by
  cases t <;> first
    | (cases h; done)
    | (cases hm; done)
    | simp [erase, Unified.children, valueKids, eraseL_kept, eraseParams_kept]

/-- A node of a tree is determined by its frame and its children. -/
theorem frame_ext {a b : Es} (hf : frame a = frame b) (hc : Unified.children a = Unified.children b) :
    a = b := by
  have len : ∀ {l l' : List Es}, holes l = holes l' → l.length = l'.length := by
    intro l l' h; simpa [holes] using congrArg List.length h
  cases a <;> cases b <;> simp only [frame, reduceCtorEq, Es.node.injEq, Es.ident.injEq, Es.leaf.injEq,
    Es.lit.injEq, Es.call.injEq, Es.new.injEq, Es.member.injEq, Es.assign.injEq, Es.update.injEq,
    Es.await.injEq, Es.func.injEq, Es.cls.injEq, Es.field.injEq, Es.method.injEq, Es.staticBlock.injEq,
    Es.objectPat.injEq, Es.arrayPat.injEq, Es.property.injEq, Es.defaultVal.injEq, Es.rest.injEq,
    Es.varDecl.injEq, Es.declarator.injEq, Es.block.injEq, Es.forStmt.injEq, Es.forInOf.injEq,
    Es.catchClause.injEq, Es.switchStmt.injEq, Es.labeled.injEq, Es.importDecl.injEq,
    Es.exportNamed.injEq] at hf <;>
    simp only [Unified.children] at hc
  case func.func =>
    obtain ⟨rfl, rfl, h1, h2, rfl, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := List.append_inj hc (len h1); rfl
  case cls.cls =>
    obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := List.append_inj hc (len h1); rfl
  case field.field =>
    obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := List.append_inj hc (len h1); rfl
  case catchClause.catchClause =>
    obtain ⟨h1, h2, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := List.append_inj hc (len h1); rfl
  all_goals simp_all

/-- The nodes of a tree that remain, in the order of the source text (sec-typescript-erasure). -/
def valueNodes (t : Ts) : List Ts :=
  match _h : inner? t with
  | some t' => valueNodes t'
  | none => t :: (valueKids t).attach.flatMap (fun ⟨c, _⟩ => valueNodes c)
termination_by sizeOf t
decreasing_by
  · exact sizeOf_inner _h
  · rename_i hc
    exact sizeOf_valueKid hc

/-- The nodes that the erasure of one remaining node gives: one, and the literals of the specifiers
    of an `export` declaration (ts.erase.imports). -/
def ownNodes (t : Ts) : List Es := if isModuleDecl t then Unified.nodes (erase t) else [erase t]

/-- **The erased tree** (ts.erase.annotations, ts.erase.declarations): its nodes, in order, are the
    erasures of the nodes that remain. -/
theorem nodes_erase (t : Ts) : Unified.nodes (erase t) = (valueNodes t).flatMap ownNodes := by
  induction t using (measure (fun t : Ts => sizeOf t)).wf.induction with
  | h t ih =>
    unfold valueNodes
    split
    · rename_i t' h
      have he : erase t = erase t' := by
        cases t <;> simp only [inner?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
      rw [he]
      exact ih t' (sizeOf_inner h)
    · rename_i h
      cases hm : isModuleDecl t with
      | true =>
        have hk : valueKids t = [] := by cases t <;> first | rfl | (cases hm; done)
        simp [ownNodes, hm, hk]
      | false =>
        rw [Unified.nodes_eq, children_erase h hm]
        simp only [List.flatMap_cons, ownNodes, hm, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.cons.injEq, true_and]
        have key : ∀ l : List Ts, (∀ c ∈ l, sizeOf c < sizeOf t) →
            Unified.nodesL (l.map erase) = (l.flatMap valueNodes).flatMap ownNodes := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons c cs ihl =>
            intro hl
            simp only [List.map_cons, Unified.nodesL, List.flatMap_cons, List.flatMap_append]
            rw [ihl (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')),
              ih c (hl c List.mem_cons_self)]
        rw [key _ (fun c hc => sizeOf_valueKid hc)]
        have : (valueKids t).attach.flatMap (fun ⟨c, _⟩ => valueNodes c) =
            (valueKids t).flatMap valueNodes := by
          simp [List.flatMap_subtype]
        rw [this]

/-! ## Types and modifiers never matter -/

/-- A change of the types and of the erasable modifiers of a component (ts.erase.annotations): the
    types of every node are replaced by others, or by none; the modifiers of every binding,
    parameter and class member by others with the same `declare` and `abstract`; and a class is
    `abstract` or not. -/
structure Edit where
  types : List Ty → List Ty
  mods : Mods → Mods
  abstractClass : Bool → Bool
  declare_eq : ∀ m, (mods m).declare_ = m.declare_
  abstract_eq : ∀ m, (mods m).abstract_ = m.abstract_

/-- The edit that takes every type and every erasable modifier away (ts.erase.annotations). -/
def Edit.plain : Edit where
  types _ := []
  mods m := { declare_ := m.declare_, abstract_ := m.abstract_ }
  abstractClass _ := false
  declare_eq _ := rfl
  abstract_eq _ := rfl

mutual

/-- The edited tree, at every depth (ts.erase.annotations). -/
def edit (E : Edit) : Ts → Ts
  | .ident n s => .ident n s
  | .leaf t s => .leaf t s
  | .lit l s => .lit l s
  | .node t ks tys s => .node t (editL E ks) (E.types tys) s
  | .call f args o tys s => .call (edit E f) (editL E args) o (E.types tys) s
  | .new f args tys s => .new (edit E f) (editL E args) (E.types tys) s
  | .member o p k s => .member (edit E o) (editL E p) k s
  | .assign op t v s => .assign op (edit E t) (edit E v) s
  | .update t s => .update (edit E t) s
  | .await a s => .await (edit E a) s
  | .func k n ps b eb tys s => .func k n (editL E ps) (editL E b) eb (E.types tys) s
  | .cls d a n sup ms tys s => .cls d (E.abstractClass a) n (editL E sup) (editL E ms) (E.types tys) s
  | .field st k ke v m acc tys s => .field st k (editL E ke) (editL E v) (E.mods m) acc (E.types tys) s
  | .method mk st k ke f m s => .method mk st k (editL E ke) (edit E f) (E.mods m) s
  | .staticBlock b s => .staticBlock (editL E b) s
  | .objectPat ps s => .objectPat (editL E ps) s
  | .arrayPat es s => .arrayPat (editL E es) s
  | .property ke v s => .property (editL E ke) (edit E v) s
  | .defaultVal t v s => .defaultVal (edit E t) (edit E v) s
  | .rest a s => .rest (edit E a) s
  | .varDecl k ds s => .varDecl k (editL E ds) s
  | .declarator t i s => .declarator (edit E t) (editL E i) s
  | .block b s => .block (editL E b) s
  | .forStmt h b s => .forStmt (editL E h) (edit E b) s
  | .forInOf a l r b s => .forInOf a (edit E l) (edit E r) (edit E b) s
  | .catchClause ps b s => .catchClause (editL E ps) (editL E b) s
  | .switchStmt d cs s => .switchStmt (edit E d) (editL E cs) s
  | .labeled d b s => .labeled d (edit E b) s
  | .importDecl t src specs s => .importDecl t src specs s
  | .exportSpecs t src specs s => .exportSpecs t src specs s
  | .exportAll t a src s => .exportAll t a src s
  | .exportDecl d s => .exportDecl (edit E d) s
  | .typed t m tys s => .typed (edit E t) (E.mods m) (E.types tys) s
  | .wrap k e tys s => .wrap k (edit E e) (E.types tys) s
  | .decorated ds t s => .decorated (editL E ds) (edit E t) s
  | .paramProp m p s => .paramProp m (edit E p) s
  | .typeDecl k n tys s => .typeDecl k n (E.types tys) s
  | .declared d s => .declared (edit E d) s
  | .signature ps tys s => .signature (editL E ps) (E.types tys) s
  | .enum n is s => .enum n (editL E is) s
  | .ns d b s => .ns d (editL E b) s

/-- `edit` of the nodes of a list. -/
def editL (E : Edit) : List Ts → List Ts
  | [] => []
  | t :: ts => edit E t :: editL E ts

end

variable (E : Edit)

theorem editL_eq (l : List Ts) : editL E l = l.map (edit E) := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [editL, ih]

theorem kids_edit (t : Ts) : (edit E t).kids = t.kids.map (edit E) := by
  cases t <;> simp [edit, Ts.kids, editL_eq]

theorem typesOnly_edit (t : Ts) : typesOnly (edit E t) = typesOnly t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | ns d body s =>
      have : typesOnlyL (body.map (edit E)) = typesOnlyL body := by
        rw [Bool.eq_iff_iff, typesOnlyL_iff, typesOnlyL_iff]
        simp only [List.forall_mem_map]
        exact forall_congr' fun t => forall_congr' fun ht => by rw [ih t ht]
      simp [edit, typesOnly, editL_eq, this]
    | exportDecl d s => simpa [edit, typesOnly] using ih d (by simp [Ts.kids])
    | _ => simp [edit, typesOnly]

theorem typesOnlyL_edit (l : List Ts) : typesOnlyL (l.map (edit E)) = typesOnlyL l := by
  rw [Bool.eq_iff_iff, typesOnlyL_iff, typesOnlyL_iff]
  simp [typesOnly_edit]

theorem isSignature_edit (t : Ts) : isSignature (edit E t) = isSignature t := by
  cases t <;> simp [edit, isSignature]

theorem removed_edit (t : Ts) : removed (edit E t) = removed t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | exportDecl d s => simpa [edit, removed] using ih d (by simp [Ts.kids])
    | decorated ds t s => simpa [edit, removed] using ih t (by simp [Ts.kids])
    | _ => simp [edit, removed, editL_eq, typesOnlyL_edit, isSignature_edit, E.declare_eq, E.abstract_eq]

theorem isThis_edit (t : Ts) : isThis (edit E t) = isThis t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | typed t m tys s => simpa [edit, isThis] using ih t (by simp [Ts.kids])
    | _ => simp [edit, isThis]

theorem dropThis_edit (l : List Ts) : dropThis (l.map (edit E)) = (dropThis l).map (edit E) := by
  cases l with
  | nil => rfl
  | cons t ts => cases h : isThis t <;> simp [dropThis, isThis_edit, h]

/-- **Types and modifiers never affect the program** (ts.erase.annotations, ts.erase.static: "an
    identifier in a type position is not a reference"): whatever the types and the erasable modifiers
    of a component are, at every depth, the ECMAScript component is the same. With `Edit.plain`: it is
    that of the component without any type and any such modifier. -/
theorem erase_edit (t : Ts) : erase (edit E t) = erase t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    have hL : ∀ l : List Ts, (∀ c ∈ l, c ∈ t.kids) → eraseL (editL E l) = eraseL l := by
      intro l hl
      rw [editL_eq, eraseL_eq, eraseL_eq, List.filter_map, List.map_map]
      have h1 : l.filter ((fun t => !removed t) ∘ edit E) = l.filter (fun t => !removed t) := by
        congr 1; funext x; simp [removed_edit]
      rw [h1]
      exact List.map_congr_left (fun c hc => ih c (hl c (List.mem_filter.mp hc).1))
    have hP : ∀ l : List Ts, (∀ c ∈ l, c ∈ t.kids) → eraseParams (editL E l) = eraseParams l := by
      intro l hl
      rw [eraseParams_eq, eraseParams_eq, editL_eq, dropThis_edit, ← editL_eq]
      refine hL _ (fun c hc => hl c ?_)
      cases l with
      | nil => cases hc
      | cons p ps =>
        simp only [dropThis] at hc; split at hc
        · exact List.mem_cons_of_mem _ hc
        · exact hc
    cases t <;> simp only [edit, erase] <;> simp only [Ts.kids, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ih hL hP <;>
      first
      | rfl
      | (congr 1 <;> first
          | exact ih | exact ih.1 | exact ih.2 | exact ih.2.1 | exact ih.2.2 | exact ih _ (.inr rfl)
          | exact hP _ (fun _ h => h) | exact hP _ (fun _ h => .inl h)
          | exact hL _ (fun _ h => h) | exact hL _ (fun _ h => .inl h) | exact hL _ (fun _ h => .inr h))
      | exact ih
      | exact ih _ (.inr rfl)
      | rw [ih]

theorem propSpan_edit (t : Ts) : propSpan (edit E t) = propSpan t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | decorated ds t s => simpa [edit, propSpan] using ih t (by simp [Ts.kids])
    | _ => simp [edit, propSpan]

theorem paramsOf_edit (t : Ts) : paramsOf (edit E t) = (paramsOf t).map (edit E) := by
  cases t <;> simp [edit, paramsOf, editL_eq]

theorem span_edit (t : Ts) : (edit E t).span = t.span := by cases t <;> rfl

theorem ambientBody_edit (t : Ts) : ambientBody (edit E t) = ambientBody t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | decorated ds t s => exact ih t (by simp [Ts.kids])
    | declared d s => cases d <;> rfl
    | _ => rfl

theorem own_edit (amb : Bool) (t : Ts) : ownConstructs amb (edit E t) = ownConstructs amb t := by
  cases t with
  | method mk st k ke f m s =>
    cases mk <;> simp [edit, ownConstructs, paramsOf_edit, List.flatMap_map, propSpan_edit]
  | _ => simp [edit, ownConstructs, editL_eq, span_edit, memberOf, typesOnly_edit, ambientBody_edit, Function.comp_def]

/-- The constructs of sec-typescript-early-errors do not depend on types and erasable modifiers. -/
theorem constructs_edit (t : Ts) : ∀ amb, constructs amb (edit E t) = constructs amb t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    intro amb
    have ha := ambientBody_edit (E := E) t
    rw [constructs_eq, constructs_eq, own_edit, kids_edit, ha]
    congr 1
    generalize (amb || ambientBody t) = a
    have : ∀ l : List Ts, (∀ c ∈ l, c ∈ t.kids) →
        constructsL a (l.map (edit E)) = constructsL a l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c cs ihl =>
        intro hl
        simp only [List.map_cons, constructsL]
        rw [ih c (hl c List.mem_cons_self), ihl (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))]
    exact this _ (fun _ h => h)

end SvelteStatic.Pkg03Scoping09
