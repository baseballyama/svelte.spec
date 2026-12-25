/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: the context of `check` for a component
  whose motion directives are rewritten.

  `KeepsCheck f` says that `f` keeps, of a motion directive, what the early errors and warnings read:
  its name, its positions, whether it has a value, the expressions of the value, the single
  expression of the value and whether the value is invalid. It does not speak about the modifiers
  or about the quotes. `mkCtx_map` shows that `check` then reads the same component apart from the
  directives themselves.
-/
import SvelteStatic.Pkg13Transitions02Map

namespace SvelteStatic.Pkg13Transitions02

open SvelteCore
open Pkg13Transitions01 (IsMotion IsTransition)

/-- A rewriting that keeps the name and the positions of a motion directive and whether its value is
    invalid (`directive_invalid_value`): what the rules of the elements read. -/
structure KeepsElement (ρ : DirectiveKind → DirectiveKind) (f : Directive → Directive) : Prop
    extends KeepsName ρ f where
  invalid : ∀ d, IsMotion d.kind →
    Ctx.invalidDirectiveValue (f d) = Ctx.invalidDirectiveValue d

/-- A rewriting of motion directives that keeps what the checks read of a directive
    (sec-transition-directive-early-errors): the name, the positions, the presence of a value, the
    expressions of the value, the single expression, and the two tests on the text and the
    quotes of a value. -/
structure KeepsCheck (ρ : DirectiveKind → DirectiveKind) (f : Directive → Directive) : Prop
    extends KeepsElement ρ f where
  isNone : ∀ d, IsMotion d.kind → (f d).value.isNone = d.value.isNone
  single : ∀ d, IsMotion d.kind →
    (f d).value.bind (·.singleExpression?) = d.value.bind (·.singleExpression?)
  exprs : ∀ d, IsMotion d.kind → (f d).value.elim [] valueExprs = d.value.elim [] valueExprs
  text : ∀ d, IsMotion d.kind →
    (f d).value.elim false Ctx.valueHasText = d.value.elim false Ctx.valueHasText

section
variable {ρ : DirectiveKind → DirectiveKind} {f : Directive → Directive}

theorem flatMap_visits {β : Type} {g g' : FragVisit → List β} (h : ∀ v, g (mapVisit f v) = g' v)
    (vs : List FragVisit) : (vs.map (mapVisit f)).flatMap g = vs.flatMap g' := by
  rw [List.flatMap_map]; congr 1; funext v; exact h v

theorem flatMap_nodes {β : Type} {g g' : Node → List β} (h : ∀ n, g (mapNode f n) = g' n)
    (ns : List Node) : (mapNodes f ns).flatMap g = ns.flatMap g' := by
  rw [mapNodes_eq, List.flatMap_map]; congr 1; funext v; exact h v

theorem filterMap_nodes {β : Type} {g g' : Node → Option β} (h : ∀ n, g (mapNode f n) = g' n)
    (ns : List Node) : (mapNodes f ns).filterMap g = ns.filterMap g' := by
  rw [mapNodes_eq, List.filterMap_map]; congr 1; funext v; exact h v

theorem any_nodes {g g' : Node → Bool} (h : ∀ n, g (mapNode f n) = g' n)
    (ns : List Node) : (mapNodes f ns).any g = ns.any g' := by
  rw [mapNodes_eq, List.any_map]; congr 1; funext v; exact h v

theorem all_nodes {g g' : Node → Bool} (h : ∀ n, g (mapNode f n) = g' n)
    (ns : List Node) : (mapNodes f ns).all g = ns.all g' := by
  rw [mapNodes_eq, List.all_map]; congr 1; funext v; exact h v

theorem isEmpty_nodes (ns : List Node) : (mapNodes f ns).isEmpty = ns.isEmpty := by
  cases ns <;> rfl

/-! ## The role of a fragment

`check` keeps, for each JavaScript fragment, the kind of the directive that it belongs to. -/

/-- The role of a fragment after the rewriting (sec-transition-directive). -/
def mapRole (ρ : DirectiveKind → DirectiveKind) : Role → Role
  | .directive k n => .directive (ρ k) n
  | r => r

/-- A fragment with its role after the rewriting (sec-identifier-resolution). -/
def mapFrag (ρ : DirectiveKind → DirectiveKind) (o : FragOcc) : FragOcc :=
  { o with role := mapRole ρ o.role }

/-- A reference with the role of its fragment after the rewriting (sec-identifier-resolution). -/
def mapRef (ρ : DirectiveKind → DirectiveKind) (r : RefOcc) : RefOcc :=
  { r with occ := mapFrag ρ r.occ }

theorem nodeFrags_map (hk : KeepsCheck ρ f) (st : JsStatic) (env : Env) (anc : List Anc) (n : Node) :
    nodeFrags st env anc (mapNode f n) = (nodeFrags st env anc n).map (mapFrag ρ) := by
  cases n with
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    show (attrs.map (mapItem f)).flatMap (attrFrags env anc) =
      (attrs.flatMap (attrFrags env anc)).map (mapFrag ρ)
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext a
    cases a with
    | directive d =>
      by_cases hd : IsMotion d.kind
      · have h : (ρ d.kind == .let_) = false := by
          rw [← hk.kind d hd]
          exact motionOrUse_ne (hk.motionOrUse d hd) (by decide) (by decide)
        simp only [mapItem, hd, attrFrags, h, motion_ne hd (k' := .let_) (by decide),
          Bool.false_eq_true, ↓reduceIte, hk.name d hd, hk.exprs d hd, hk.kind d hd, List.map_map]
        rfl
      · simp only [mapItem, hd, ite_false, attrFrags]
        split
        · rfl
        · rw [List.map_map]
          congr 1
          funext x
          simp only [Function.comp, mapFrag, mapRole, hk.other _ hd]
    | «attribute» a => simp only [mapItem, attrFrags, List.map_map]; rfl
    | _ => rfl
  | ifBlock b =>
    obtain ⟨bs, alt, sp⟩ := b
    simp only [mapNode, mapIf, nodeFrags, mapBranches_eq, List.map_map]
    congr 1
    funext br
    cases br; rfl
  | eachBlock b =>
    have he := eachFrame_map (f := f) st b
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only [mapNode, nodeFrags, he]
    cases ctx <;> cases key <;> rfl
  | awaitBlock b =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    rcases th with _ | ⟨_ | p1, b1, i1, s1⟩ <;> rcases ca with _ | ⟨_ | p2, b2, i2, s2⟩ <;>
      simp only [mapNode, mapAwait, mapClause, nodeFrags, Option.elim_some,
        Option.elim_none] <;> rfl
  | snippetBlock b => cases b; rfl
  | keyBlock b => cases b; rfl
  | debugTag t => obtain ⟨_ | _, _⟩ := t <;> rfl
  | _ => rfl

theorem fragOccs_map (hk : KeepsCheck ρ f) (st : JsStatic) (c : Component) :
    fragOccs st (mapMotion f c) = (fragOccs st c).map (mapFrag ρ) := by
  have h1 : instanceEnv st (mapMotion f c) = instanceEnv st c := by
    unfold instanceEnv; rw [topSnippetFrame_map, instanceFrame_map]; rfl
  unfold fragOccs
  rw [fragVisits_map hk.toKeepsName, h1,
    flatMap_visits (g' := fun v => (v.nodes.flatMap (nodeFrags st v.env v.ancestors)).map (mapFrag ρ))
      (fun v => by
        rw [List.map_flatMap]; exact flatMap_nodes (nodeFrags_map hk st v.env v.ancestors) v.nodes)]
  simp only [List.map_append, List.map_map, List.map_flatMap]
  rfl

theorem nameRefs_role (v : FragVisit) : (nameRefs v).map (mapRef ρ) = nameRefs v := by
  refine (List.map_congr_left (g := id) fun r hr => ?_).trans (List.map_id _)
  obtain ⟨n, _, hr⟩ := List.mem_flatMap.mp hr
  cases n with
  | element e =>
    rcases List.mem_append.mp hr with hr | hr
    · split at hr
      · cases List.mem_singleton.mp hr; rfl
      · cases hr
    · obtain ⟨i, _, hr⟩ := List.mem_flatMap.mp hr
      cases i with
      | directive d =>
        dsimp only at hr
        split at hr
        · cases List.mem_singleton.mp hr; rfl
        · cases List.mem_singleton.mp hr; rfl
        · cases List.mem_singleton.mp hr; rfl
        · cases List.mem_singleton.mp hr; rfl
        · cases List.mem_singleton.mp hr; rfl
        · split at hr
          · cases List.mem_singleton.mp hr; rfl
          · cases hr
        · split at hr
          · cases List.mem_singleton.mp hr; rfl
          · cases hr
        · split at hr
          · cases List.mem_singleton.mp hr; rfl
          · cases hr
        · cases hr
      | _ => cases hr
  | _ => cases hr

theorem nameRefs_map (hk : KeepsCheck ρ f) (v : FragVisit) :
    nameRefs (mapVisit f v) = nameRefs v := by
  unfold nameRefs
  refine flatMap_nodes (fun n => ?_) v.nodes
  cases n with
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    simp only [mapNode, mapElement]
    congr 1
    refine flatMap_inv (item_inv (fun d hd => ?_)) attrs
    have h' := hk.name d hd
    have h'' := hk.nameSpan d hd
    rcases hk.motionOrUse d hd with ((h | h | h) | h) | h <;>
      rcases hd with (hd | hd | hd) | hd <;> simp only [h, h', h'', hd]
  | _ => rfl

theorem rootSnippets_map (c : Component) :
    rootSnippets (mapMotion f c) = (rootSnippets c).map (mapSnippet f) := by
  unfold rootSnippets
  simp only [mapMotion, mapNodes_eq, List.filterMap_map, List.map_filterMap]
  congr 1
  funext n
  cases n <;> rfl

theorem mapSnippet_name (s : SnippetBlock) : (mapSnippet f s).name = s.name := by cases s; rfl

theorem mapSnippet_span (s : SnippetBlock) : (mapSnippet f s).span = s.span := by cases s; rfl

theorem isExportableSnippet_map (refs : List RefOcc) (roots : List SnippetBlock) :
    ∀ (n : Nat) (vis : List String) (s : SnippetBlock),
      isExportableSnippet (refs.map (mapRef ρ)) (roots.map (mapSnippet f)) n vis (mapSnippet f s) =
        isExportableSnippet refs roots n vis s := by
  intro n
  induction n with
  | zero => intros; simp only [isExportableSnippet]
  | succ n ih =>
    intro vis s
    have hf : ∀ nm : String, (roots.map (mapSnippet f)).find? (fun t => t.name.name == nm) =
        (roots.find? (fun t => t.name.name == nm)).map (mapSnippet f) := by
      intro nm
      rw [List.find?_map]
      congr 2
      funext t; simp only [Function.comp, mapSnippet_name]
    simp only [isExportableSnippet, mapSnippet_span, hf, List.filter_map, List.all_map]
    congr 1
    funext r
    show (match r.binding with | none => _ | some b => _) = _
    cases r.binding with
    | none => rfl
    | some b =>
      simp only
      cases roots.find? (fun t => t.name.name == b.name) with
      | none => rfl
      | some s' => simp only [Option.map_some, ih]

theorem templateRefOccs_map (hk : KeepsCheck ρ f) (syn : JsSyntax) (st : JsStatic) (c : Component) :
    templateRefOccs syn st (mapMotion f c) = (templateRefOccs syn st c).map (mapRef ρ) := by
  unfold templateRefOccs
  rw [fragOccs_map hk, fragVisits_map hk.toKeepsName, flatMap_visits (nameRefs_map hk),
    List.map_append, List.map_flatMap, List.map_flatMap, List.filter_map, List.flatMap_map]
  simp only [nameRefs_role, List.map_map]
  rfl

theorem moduleSnippetFrame_map (hk : KeepsCheck ρ f) (syn : JsSyntax) (st : JsStatic)
    (c : Component) : moduleSnippetFrame syn st (mapMotion f c) = moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame
  rw [rootSnippets_map, List.filterMap_map]
  congr 2
  funext s
  have h : snippetExportable syn st (mapMotion f c) (mapSnippet f s) =
      snippetExportable syn st c s := by
    simp only [snippetExportable, templateRefOccs_map hk, rootSnippets_map, List.length_map,
      isExportableSnippet_map]
  simp only [Function.comp, mapSnippet_name, h]
  rfl

/-- The scope of a fragment of the module script does not depend on its role. -/
theorem place_map (o : FragOcc) (msf : Frame) :
    (if (mapFrag ρ o).place == .moduleScript then
      { mapFrag ρ o with env := (mapFrag ρ o).env ++ [msf] } else mapFrag ρ o) =
      mapFrag ρ (if o.place == .moduleScript then { o with env := o.env ++ [msf] } else o) := by
  show (if o.place == .moduleScript then _ else _) = _
  split <;> rfl

theorem refOccs_map (hk : KeepsCheck ρ f) (syn : JsSyntax) (st : JsStatic) (c : Component) :
    refOccs syn st (mapMotion f c) = (refOccs syn st c).map (mapRef ρ) := by
  unfold refOccs
  rw [fragOccs_map hk, fragVisits_map hk.toKeepsName, flatMap_visits (nameRefs_map hk),
    moduleSnippetFrame_map hk]
  dsimp only
  rw [List.map_append, List.map_flatMap, List.map_flatMap, List.flatMap_map]
  simp only [nameRefs_role, List.map_map]
  congr 2
  funext o
  rw [place_map]
  rfl

theorem classRefOccs_map (hk : KeepsCheck ρ f) (syn : JsSyntax) (st : JsStatic) (c : Component) :
    classRefOccs syn st (mapMotion f c) = (classRefOccs syn st c).map (mapRef ρ) := by
  unfold classRefOccs
  rw [fragOccs_map hk, moduleSnippetFrame_map hk]
  dsimp only
  rw [List.map_flatMap, List.flatMap_map]
  congr 1
  funext o
  rw [place_map, List.map_map]
  rfl

theorem effectiveRunes_map (syn : JsSyntax) (o : CheckOptions) (c : Component) :
    effectiveRunes syn o (mapMotion f c) = effectiveRunes syn o c := by
  simp only [effectiveRunes, mapMotion, List.head?_map]
  cases c.options.head? with
  | none => rfl
  | some e =>
    cases e
    simp only [Option.map_some, Option.bind_some, mapElement]
    rw [findSome_inv (f := f) (item_inv (fun _ _ => rfl))]

theorem isStoreSubscription_map (syn : JsSyntax) (st : JsStatic)
    (o : CheckOptions) (c : Component) (n : String) :
    isStoreSubscription syn st o (mapMotion f c) n = isStoreSubscription syn st o c n := by
  unfold isStoreSubscription instanceScopeEnv
  rw [effectiveRunes_map, instanceFrame_map]
  rfl

theorem isStoreCandidate_map (syn : JsSyntax) (st : JsStatic) (c : Component) (n : String) :
    isStoreCandidate syn st (mapMotion f c) n = isStoreCandidate syn st c n := by
  unfold isStoreCandidate
  rw [instanceFrame_map]
  rfl

theorem isFreeRune_map (syn : JsSyntax) (st : JsStatic) (c : Component) (r : RefOcc) :
    r.isFreeRune syn st (mapMotion f c) = r.isFreeRune syn st c := by
  simp only [RefOcc.isFreeRune, isStoreCandidate_map]

theorem determineMode_map (hk : KeepsCheck ρ f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : determineMode syn st o (mapMotion f c) = determineMode syn st o c := by
  unfold determineMode hasTopLevelAwait
  simp only [effectiveRunes_map, fragOccs_map hk, refOccs_map hk, isFreeRune_map, List.any_map]
  rfl

theorem isUnmarked_map (hk : KeepsCheck ρ f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : isUnmarked syn st o (mapMotion f c) = isUnmarked syn st o c := by
  unfold isUnmarked
  simp only [effectiveRunes_map, refOccs_map hk, List.any_map]
  rfl

/-- The context of `check` with the motion directives of the component and of the walk rewritten. -/
def mapCtx (f : Directive → Directive) (x : Ctx) : Ctx :=
  { x with c := mapMotion f x.c, visits := x.visits.map (mapVisit f) }

/-- The context of `check` with the roles of the fragments after the rewriting. -/
def roleCtx (ρ : DirectiveKind → DirectiveKind) (x : Ctx) : Ctx :=
  { x with frags := x.frags.map (mapFrag ρ), refs := x.refs.map (mapRef ρ),
           classRefs := x.classRefs.map (mapRef ρ) }

/-- **What `check` computes once is the same** (sec-mode-determination,
    sec-identifier-resolution): the mode, the JavaScript fragments, the references and the names of
    class expressions do not change, apart from the kind of the directive that a fragment belongs
    to; the walk visits the rewritten nodes. -/
theorem mkCtx_map (hk : KeepsCheck ρ f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) :
    mkCtx syn st o (mapMotion f c) = roleCtx ρ (mapCtx f (mkCtx syn st o c)) := by
  simp only [mkCtx, mapCtx, roleCtx, determineMode_map hk, fragOccs_map hk, refOccs_map hk,
    fragVisits_map hk.toKeepsName, classRefOccs_map hk]

end

end SvelteStatic.Pkg13Transitions02
