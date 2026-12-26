/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: three statements about a whole component with
  TypeScript syntax.

  * `ts_invalid_tree_iff`: when every tree of the input is in a fragment that the check visits
    (`Placed`, which the command evaluates), `typescript_invalid_feature` is reported at every
    construct of sec-typescript-early-errors in any tree of the input, and nowhere else: no script
    and no position of the template is left out ("wherever it occurs");
  * `check_es`: every other diagnostic is a diagnostic of `check-unified` for the ECMAScript component
    `TInput.es`, whose input has nothing of TypeScript (ts.erase.static);
  * `check_targets`: taking the wrappers of every assignment target away, at every depth, changes no
    diagnostic of the component (ts.erase.static, AssignedNames step 2).
-/
import SvelteStatic.Pkg03Scoping09Static

namespace SvelteStatic.Pkg03Scoping09

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-! ## Early errors at every position -/

/-- Every tree of the input is in a fragment of the component: a statement of a script, or a template
    expression, pattern, parameter list or declaration. A property of the input, which the command
    evaluates. -/
def Placed (u : TInput) (c : Component) : Prop :=
  ∀ g ∈ u.trees, ∀ t ∈ g.roots, ∃ f ∈ u.frags c, within f.js.span t.span = true

instance (u : TInput) (c : Component) : Decidable (Placed u c) := by unfold Placed; infer_instance

/-- **sec-typescript-early-errors, "wherever it occurs (either script, or a template expression)"**:
    `typescript_invalid_feature` is reported at `s` exactly when a tree of the component, of a script or
    of any position of the template, has a non-erasable construct at `s`, at any depth and not in an
    ambient body. -/
theorem ts_invalid_tree_iff {u : TInput} {c : Component} (h : Placed u c) (s : Span) :
    (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∈ checkTs u c ↔
      ∃ g ∈ u.trees, ∃ t ∈ g.roots, ∃ x, At x t ∧ Invalid x s := by
  rw [ts_invalid_iff]
  constructor
  · rintro ⟨f, _, t, ht, hx⟩
    obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp (List.mem_filter.mp ht).1
    exact ⟨g, hg, t, ht, hx⟩
  · rintro ⟨g, hg, t, ht, hx⟩
    obtain ⟨f, hf, hw⟩ := h g hg t ht
    exact ⟨f, hf, t, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨g, hg, ht⟩, hw⟩, hx⟩

/-! ## Every other diagnostic is that of the ECMAScript component -/

/-- **The ECMAScript component** of a component with TypeScript syntax (sec-typescript-erasure): the
    erased trees, and no construct of sec-typescript-early-errors. -/
def TInput.es (u : TInput) : UInput :=
  { u.base with
    groups := u.trees.map (fun g => ⟨eraseL g.roots, g.span, g.place⟩)
    codes := { u.base.codes with tsConstructs := fun _ => [] } }

theorem codes_stripParens {x : Ctx} {jc : JsCodes} {co : OptValue} (f : Js → List TsConstruct) (e : Js) :
    (XCtx.mk x { jc with tsConstructs := f } co).stripParens e = (XCtx.mk x jc co).stripParens e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [XCtx.stripParens, XCtx.stripParens]
    dsimp only
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem codes_checkTags {x : Ctx} {jc : JsCodes} {co : OptValue} (f : Js → List TsConstruct) :
    (XCtx.mk x { jc with tsConstructs := f } co).checkTags = (XCtx.mk x jc co).checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags
  simp only [codes_stripParens]
  rfl

/-- The rules other than `XCtx.checkTypeScript` do not read the TypeScript constructs. -/
theorem mem_rules_codes {x : Ctx} {jc : JsCodes} {co : OptValue} (f : Js → List TsConstruct)
    {d : XDiagnostic} (hd : d.code ≠ .ext .typescript_invalid_feature) :
    d ∈ (XCtx.mk x { jc with tsConstructs := f } co).rules ↔ d ∈ (XCtx.mk x jc co).rules := by
  have no : ∀ jc' : JsCodes, d ∉ (XCtx.mk x jc' co).checkTypeScript := by
    intro jc' h
    unfold XCtx.checkTypeScript at h
    simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact hd rfl
  unfold XCtx.rules
  simp only [List.mem_append, no, or_false, codes_checkTags]
  exact Iff.rfl

theorem mem_checkAll_codes {syn : JsSyntax} {st : JsStatic} {jc : JsCodes} {co : OptValue}
    {filtered : List String} {c : Component} (f : Js → List TsConstruct) {d : XDiagnostic}
    (hd : d.code ≠ .ext .typescript_invalid_feature) :
    d ∈ checkAll syn st { jc with tsConstructs := f } co filtered c ↔
      d ∈ checkAll syn st jc co filtered c := by
  have hr : ∀ x : Ctx, (XCtx.mk x { jc with tsConstructs := f } co).isCustomRenderer =
      (XCtx.mk x jc co).isCustomRenderer := fun _ => rfl
  unfold checkAll
  dsimp only
  rw [hr]
  split <;> simp only [List.mem_filter, List.mem_append, mem_rules_codes f hd]

theorem ofX_ts {d : XDiagnostic} (h : (UDiag.ofX d).code ≠ .ext .typescript_invalid_feature) :
    d.code ≠ .ext .typescript_invalid_feature := by
  intro hc; obtain ⟨dc, ds⟩ := d; subst hc; exact h rfl

theorem mem_unifiedLate_codes {v : UInput} {c : Component} (f : Js → List TsConstruct) {D : UDiag}
    (hd : D.code ≠ .ext .typescript_invalid_feature) :
    D ∈ unifiedLate { v with codes := { v.codes with tsConstructs := f } } c ↔ D ∈ unifiedLate v c := by
  have hx : ∀ {syn : JsSyntax} {st : JsStatic},
      (D ∈ (checkAll syn st { v.codes with tsConstructs := f } v.compileOptions v.filtered c).map UDiag.ofX ↔
        D ∈ (checkAll syn st v.codes v.compileOptions v.filtered c).map UDiag.ofX) := by
    intro syn st
    simp only [List.mem_map]
    constructor
    · rintro ⟨d, h, rfl⟩; exact ⟨d, (mem_checkAll_codes f (ofX_ts hd)).mp h, rfl⟩
    · rintro ⟨d, h, rfl⟩; exact ⟨d, (mem_checkAll_codes f (ofX_ts hd)).mpr h, rfl⟩
  have hf : D ∈ checkUnifiedFull { v with codes := { v.codes with tsConstructs := f } } c ↔
      D ∈ checkUnifiedFull v c := by
    unfold checkUnifiedFull checkUnified
    dsimp only
    refine List.mem_append.trans (Iff.trans (or_congr ?_ Iff.rfl) List.mem_append.symm)
    refine List.mem_append.trans (Iff.trans (or_congr ?_ Iff.rfl) List.mem_append.symm)
    refine List.mem_append.trans (Iff.trans (or_congr ?_ Iff.rfl) List.mem_append.symm)
    exact List.mem_append.trans (Iff.trans (or_congr hx Iff.rfl) List.mem_append.symm)
  unfold unifiedLate
  dsimp only
  rw [List.mem_append, List.mem_append, List.mem_filter, List.mem_filter, hf]

/-- **The static semantics are applied to the program after the removals** (ts.erase.static): every
    diagnostic other than `typescript_invalid_feature`, with its position, is reported for the component
    with TypeScript syntax exactly when it is reported for the ECMAScript component. -/
theorem check_es (u : TInput) (c : Component) {D : UDiag}
    (hd : D.code ≠ .ext .typescript_invalid_feature) : D ∈ checkTs u c ↔ D ∈ unifiedLate u.es c :=
  mem_unifiedLate_codes (v := u.es) (fun j => constructsL false (u.rootsIn j)) hd

/-- The ECMAScript component has no `typescript_invalid_feature` error. -/
theorem es_no_ts (u : TInput) (c : Component) (s : Span) :
    (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∉ unifiedLate u.es c := by
  rw [unifiedLate_other rfl, unified_ts_iff]
  simp [XCtx.checkTypeScript, xctx, TInput.es]

/-! ## Assignment targets without their wrappers -/

/-- A target without the wrappers around it (ts.erase.static). A wrapper never contains a declaration;
    the test keeps the definition total. -/
def target (t : Ts) : Ts := if removed (operand t) then t else operand t

mutual

/-- The program in which every assignment target, at every depth, is written without its wrappers: the
    target of an assignment, an update and the head of a `for` statement, and the elements, values,
    rest elements and targets of defaults of a pattern (sec-assignednames). -/
def bareTargets : Ts → Ts
  | .ident n s => .ident n s
  | .leaf t s => .leaf t s
  | .lit l s => .lit l s
  | .node t ks tys s => .node t (bareTargetsL ks) tys s
  | .call f args o tys s => .call (bareTargets f) (bareTargetsL args) o tys s
  | .new f args tys s => .new (bareTargets f) (bareTargetsL args) tys s
  | .member o p k s => .member (bareTargets o) (bareTargetsL p) k s
  | .assign op t v s => .assign op (target (bareTargets t)) (bareTargets v) s
  | .update t s => .update (target (bareTargets t)) s
  | .await a s => .await (bareTargets a) s
  | .func k n ps b eb tys s => .func k n (bareTargetsL ps) (bareTargetsL b) eb tys s
  | .cls d a n sup ms tys s => .cls d a n (bareTargetsL sup) (bareTargetsL ms) tys s
  | .field st k ke v m acc tys s => .field st k (bareTargetsL ke) (bareTargetsL v) m acc tys s
  | .method mk st k ke f m s => .method mk st k (bareTargetsL ke) (bareTargets f) m s
  | .staticBlock b s => .staticBlock (bareTargetsL b) s
  | .objectPat ps s => .objectPat (bareTargetsL ps) s
  | .arrayPat es s => .arrayPat ((bareTargetsL es).map target) s
  | .property ke v s => .property (bareTargetsL ke) (target (bareTargets v)) s
  | .defaultVal t v s => .defaultVal (target (bareTargets t)) (bareTargets v) s
  | .rest a s => .rest (target (bareTargets a)) s
  | .varDecl k ds s => .varDecl k (bareTargetsL ds) s
  | .declarator t i s => .declarator (bareTargets t) (bareTargetsL i) s
  | .block b s => .block (bareTargetsL b) s
  | .forStmt h b s => .forStmt (bareTargetsL h) (bareTargets b) s
  | .forInOf a l r b s => .forInOf a (target (bareTargets l)) (bareTargets r) (bareTargets b) s
  | .catchClause ps b s => .catchClause (bareTargetsL ps) (bareTargetsL b) s
  | .switchStmt d cs s => .switchStmt (bareTargets d) (bareTargetsL cs) s
  | .labeled d b s => .labeled d (bareTargets b) s
  | .importDecl t src specs s => .importDecl t src specs s
  | .exportSpecs t src specs s => .exportSpecs t src specs s
  | .exportAll t a src s => .exportAll t a src s
  | .exportDecl d s => .exportDecl (bareTargets d) s
  | .typed t m tys s => .typed (bareTargets t) m tys s
  | .wrap k e tys s => .wrap k (bareTargets e) tys s
  | .decorated ds t s => .decorated (bareTargetsL ds) (bareTargets t) s
  | .paramProp m p s => .paramProp m (bareTargets p) s
  | .typeDecl k n tys s => .typeDecl k n tys s
  | .declared d s => .declared (bareTargets d) s
  | .signature ps tys s => .signature (bareTargetsL ps) tys s
  | .enum n is s => .enum n (bareTargetsL is) s
  | .ns d b s => .ns d (bareTargetsL b) s

/-- `bareTargets` of the nodes of a list. -/
def bareTargetsL : List Ts → List Ts
  | [] => []
  | t :: ts => bareTargets t :: bareTargetsL ts

end

theorem bareTargetsL_eq (l : List Ts) : bareTargetsL l = l.map bareTargets := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [bareTargetsL, ih]

theorem operand_eq (t : Ts) : operand t = t ∨ (∃ k e tys s, t = .wrap k e tys s) := by
  cases t <;> simp [operand]

theorem removed_target (t : Ts) : removed (target t) = removed t := by
  unfold target
  split
  · rfl
  · rename_i h
    rcases operand_eq t with he | ⟨k, e, tys, s, rfl⟩
    · rw [he]
    · simpa [removed] using h

theorem erase_target (t : Ts) : erase (target t) = erase t := by
  unfold target; split
  · rfl
  · exact erase_operand t

theorem constructs_operand (amb : Bool) (t : Ts) : constructs amb (operand t) = constructs amb t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | wrap k e tys s => simpa [operand, constructs, ownConstructs] using ih e (by simp [Ts.kids])
    | _ => rfl

theorem constructs_target (amb : Bool) (t : Ts) : constructs amb (target t) = constructs amb t := by
  unfold target; split
  · rfl
  · exact constructs_operand amb t

theorem span_bareTargets (t : Ts) : (bareTargets t).span = t.span := by cases t <;> rfl

theorem typesOnly_bareTargets (t : Ts) : typesOnly (bareTargets t) = typesOnly t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | ns d body s =>
      have : typesOnlyL (body.map bareTargets) = typesOnlyL body := by
        rw [Bool.eq_iff_iff, typesOnlyL_iff, typesOnlyL_iff]
        simp only [List.forall_mem_map]
        exact forall_congr' fun t => forall_congr' fun ht => by rw [ih t ht]
      simp [bareTargets, typesOnly, bareTargetsL_eq, this]
    | exportDecl d s => simpa [bareTargets, typesOnly] using ih d (by simp [Ts.kids])
    | _ => simp [bareTargets, typesOnly]

theorem removed_bareTargets (t : Ts) : removed (bareTargets t) = removed t := by
  have hs : ∀ f : Ts, isSignature (bareTargets f) = isSignature f := by
    intro f; cases f <;> simp [bareTargets, isSignature]
  have hn : ∀ l : List Ts, typesOnlyL (l.map bareTargets) = typesOnlyL l := by
    intro l
    rw [Bool.eq_iff_iff, typesOnlyL_iff, typesOnlyL_iff]
    simp [typesOnly_bareTargets]
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | exportDecl d s => simpa [bareTargets, removed] using ih d (by simp [Ts.kids])
    | decorated ds t s => simpa [bareTargets, removed] using ih t (by simp [Ts.kids])
    | _ => simp [bareTargets, removed, bareTargetsL_eq, hn, hs]

theorem isThis_bareTargets (t : Ts) : isThis (bareTargets t) = isThis t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | typed t m tys s => simpa [bareTargets, isThis] using ih t (by simp [Ts.kids])
    | _ => simp [bareTargets, isThis]

theorem propSpan_bareTargets (t : Ts) : propSpan (bareTargets t) = propSpan t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | decorated ds t s => simpa [bareTargets, propSpan] using ih t (by simp [Ts.kids])
    | _ => simp [bareTargets, propSpan]

/-- The erasure of the program without the wrappers of its targets is that of the program. -/
theorem erase_bareTargets (t : Ts) : erase (bareTargets t) = erase t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    have hG : ∀ (g : Ts → Ts), (∀ x, removed (g x) = removed x) → (∀ x, erase (g x) = erase x) →
        ∀ l : List Ts, (∀ c ∈ l, c ∈ t.kids) → eraseL ((bareTargetsL l).map g) = eraseL l := by
      intro g h1 h2 l
      induction l with
      | nil => intro _; rfl
      | cons c cs ihl =>
        intro hl
        simp only [bareTargetsL, List.map_cons, eraseL, h1, h2, removed_bareTargets,
          ih c (hl c List.mem_cons_self), ihl (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))]
    have hL : ∀ l : List Ts, (∀ c ∈ l, c ∈ t.kids) → eraseL (bareTargetsL l) = eraseL l := by
      intro l hl; simpa using hG id (fun _ => rfl) (fun _ => rfl) l hl
    have hT := hG target removed_target erase_target
    have hP : ∀ l : List Ts, (∀ c ∈ l, c ∈ t.kids) → eraseParams (bareTargetsL l) = eraseParams l := by
      intro l hl
      cases l with
      | nil => rfl
      | cons p ps =>
        simp only [bareTargetsL, eraseParams, isThis_bareTargets, removed_bareTargets,
          ih p (hl p List.mem_cons_self), hL ps (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    clear hG
    cases t <;> simp only [bareTargets, erase, erase_target] <;>
      simp only [Ts.kids, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ih hL hP hT <;>
      first
      | rfl
      | (congr 1 <;> first
          | exact ih | exact ih.1 | exact ih.2 | exact ih.2.1 | exact ih.2.2 | exact ih _ (.inr rfl)
          | exact hP _ (fun _ h => h) | exact hP _ (fun _ h => .inl h)
          | exact hT _ (fun _ h => h)
          | exact hL _ (fun _ h => h) | exact hL _ (fun _ h => .inl h) | exact hL _ (fun _ h => .inr h))
      | exact ih
      | exact ih _ (.inr rfl)
      | rw [ih]

theorem ambientBody_bareTargets (t : Ts) : ambientBody (bareTargets t) = ambientBody t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | decorated ds t s => exact ih t (by simp [Ts.kids])
    | declared d s => cases d <;> rfl
    | _ => rfl

/-- The constructs of sec-typescript-early-errors are those of the program. -/
theorem constructs_bareTargets (t : Ts) : ∀ amb, constructs amb (bareTargets t) = constructs amb t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    intro amb
    have ho : ownConstructs amb (bareTargets t) = ownConstructs amb t := by
      have hp : ∀ f : Ts, paramsOf (bareTargets f) = (paramsOf f).map bareTargets := by
        intro f; cases f <;> simp [bareTargets, paramsOf, bareTargetsL_eq]
      cases t with
      | method mk st k ke f m s =>
        cases mk <;> simp [bareTargets, ownConstructs, hp, List.flatMap_map, propSpan_bareTargets]
      | _ => simp [bareTargets, ownConstructs, bareTargetsL_eq, span_bareTargets, memberOf,
          typesOnly_bareTargets, ambientBody_bareTargets, Function.comp_def]
    have ha := ambientBody_bareTargets t
    rw [constructs_eq, constructs_eq, ho, ha]
    congr 1
    generalize (amb || ambientBody t) = a
    have hL : ∀ l : List Ts, (∀ c ∈ l, c ∈ t.kids) → constructsL a (bareTargetsL l) = constructsL a l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c cs ihl =>
        intro hl
        simp only [bareTargetsL, constructsL]
        rw [ih c (hl c List.mem_cons_self), ihl (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))]
    have hT : ∀ l : List Ts, constructsL a (l.map target) = constructsL a l := by
      intro l
      induction l with
      | nil => rfl
      | cons c cs ihl => simp only [List.map_cons, constructsL, constructs_target, ihl]
    have hK : constructsL a (bareTargets t).kids = constructsL a (bareTargetsL t.kids) := by
      cases t <;> simp only [bareTargets, Ts.kids, bareTargetsL_eq, List.map_append, List.map_cons,
        List.map_nil, constructsL, constructs_target, constructsL_append, hT]
    rw [hK, hL _ (fun _ h => h)]

/-- The component without the wrappers of its assignment targets. -/
def TInput.bareTargets (u : TInput) : TInput :=
  { u with trees := u.trees.map (fun g => { g with roots := g.roots.map Pkg03Scoping09.bareTargets }) }

/-- **"An assignment target wrapped in an `as` expression, a `satisfies` expression, a non-null
    assertion or a type assertion is checked as its operand"** (ts.erase.static), for a component: with
    the operand in the place of every wrapped target, in the scripts and in the template and at any depth
    of a pattern, the component has the same diagnostics, with the same codes and positions. -/
theorem check_targets (u : TInput) (c : Component) : checkTs u.bareTargets c = checkTs u c := by
  have h1 : ∀ l : List Ts, eraseL (l.map bareTargets) = eraseL l := by
    intro l
    induction l with
    | nil => rfl
    | cons t ts ih => simp [eraseL, removed_bareTargets, erase_bareTargets, ih]
  have h2 : ∀ l : List Ts, constructsL false (l.map bareTargets) = constructsL false l := by
    intro l
    induction l with
    | nil => rfl
    | cons t ts ih => simp [constructsL, constructs_bareTargets, ih]
  have h3 : ∀ j, constructsL false (u.bareTargets.rootsIn j) = constructsL false (u.rootsIn j) := by
    intro j
    have : u.bareTargets.rootsIn j = (u.rootsIn j).map Pkg03Scoping09.bareTargets := by
      have h : u.bareTargets.trees.flatMap (·.roots) =
          (u.trees.flatMap (·.roots)).map Pkg03Scoping09.bareTargets := by
        simp only [TInput.bareTargets, List.flatMap_map, List.map_flatMap]
      unfold TInput.rootsIn
      rw [h, List.filter_map]
      congr 2
      funext t; simp [span_bareTargets]
    rw [this, h2]
  have : u.bareTargets.erased = u.erased := by
    unfold TInput.erased
    simp only [h3]
    simp only [TInput.bareTargets, List.map_map, Function.comp_def, h1]
  unfold checkTs; rw [this]

end SvelteStatic.Pkg03Scoping09
