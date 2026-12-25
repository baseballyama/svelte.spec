/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: the rules of `check` and the kind of the
  directive that an expression belongs to.

  `base_role`: the rules give the same diagnostics when the transition and animate directives of the
  roles of the JavaScript fragments (`Role.directive`) become `use:` directives. The one rule that
  reads the kind of these directives is `illegal_await_expression` (transition.await,
  animate.await), which is the same for `use:` (use.await).
-/
import SvelteStatic.Pkg13Transitions02Check

namespace SvelteStatic.Pkg13Transitions02

open SvelteCore Ctx
open Pkg13Transitions01 (IsMotion IsTransition)

/-- What the rewriting `ρ` of the kinds of directives may do: a transition or animate directive stays
    one or becomes `use:`, and no other kind changes. -/
def KindMap (ρ : DirectiveKind → DirectiveKind) : Prop :=
  (∀ k, IsMotion k → IsMotion (ρ k) ∨ ρ k = .use) ∧ ∀ k, ¬ IsMotion k → ρ k = k

theorem KeepsName.kindMap {ρ : DirectiveKind → DirectiveKind} {f : Directive → Directive}
    (hk : KeepsName ρ f) : KindMap ρ := ⟨hk.motion, hk.other⟩

section
variable {ρ : DirectiveKind → DirectiveKind}

theorem role_ne (r : Role) (r' : Role) (h : ∀ k n, r' ≠ .directive k n) :
    (mapRole ρ r == r') = (r == r') := by
  cases r <;> first | rfl | (cases r' <;> first | rfl | exact absurd rfl (h _ _))

theorem frag_pattern (o : FragOcc) : ((mapFrag ρ o).role != .pattern) = (o.role != .pattern) :=
  congrArg (!·) (role_ne o.role .pattern (fun _ _ h => by cases h))

theorem checkDuplicates_role (x : Ctx) : (roleCtx ρ x).checkDuplicates = x.checkDuplicates := by
  unfold checkDuplicates
  simp only [roleCtx, List.flatMap_map]
  rfl

theorem checkDollarNames_role (x : Ctx) : (roleCtx ρ x).checkDollarNames = x.checkDollarNames := by
  unfold checkDollarNames
  simp only [roleCtx, List.flatMap_map, frag_pattern]
  rfl

theorem checkGlobalRefs_role (x : Ctx) : (roleCtx ρ x).checkGlobalRefs = x.checkGlobalRefs := by
  unfold checkGlobalRefs
  simp only [roleCtx, List.filterMap_map]
  rfl

theorem checkArguments_role (x : Ctx) : (roleCtx ρ x).checkArguments = x.checkArguments := by
  unfold checkArguments
  simp only [roleCtx, List.filterMap_map]
  rfl

/-- A filter that does not read the roles. -/
theorem filter_role {p : RefOcc → Bool} (h : ∀ r, p (mapRef ρ r) = p r) (l : List RefOcc) :
    (l.map (mapRef ρ)).filter p = (l.filter p).map (mapRef ρ) := by
  rw [List.filter_map]; congr 2; funext r; exact h r

theorem filterMap_role {β : Type} {p : RefOcc → Option β} (h : ∀ r, p (mapRef ρ r) = p r)
    (l : List RefOcc) : (l.map (mapRef ρ)).filterMap p = l.filterMap p := by
  rw [List.filterMap_map]; congr 1; funext r; exact h r

theorem storeDiags_role (x : Ctx) (n : String) :
    (roleCtx ρ x).storeDiags n = x.storeDiags n := by
  unfold storeDiags
  simp only [roleCtx, List.filter_map, List.filterMap_map, ← List.map_take, List.map_map,
    Function.comp_def]
  rfl

theorem storeNames_role (x : Ctx) : (roleCtx ρ x).storeNames = x.storeNames := by
  unfold storeNames
  simp only [roleCtx]
  rw [filter_role (fun _ => rfl), List.map_map]
  rfl

theorem checkStores_role (x : Ctx) : (roleCtx ρ x).checkStores = x.checkStores := by
  unfold checkStores
  rw [storeNames_role]
  congr 1; funext n; exact storeDiags_role x n

theorem checkDollarSnippets_role (x : Ctx) :
    (roleCtx ρ x).checkDollarSnippets = x.checkDollarSnippets := by
  unfold checkDollarSnippets
  simp only [storeNames_role, storeDiags_role]
  simp only [roleCtx, List.any_map]
  rfl

theorem reassigned_role (x : Ctx) (b : Binding) :
    (roleCtx ρ x).reassigned b = x.reassigned b := by
  have h : ∀ d, (roleCtx ρ x).bindTarget d = x.bindTarget d := by
    intro d
    unfold bindTarget
    simp only [fun e => memberRoot_syn (roleCtx ρ x) x rfl _ e (Nat.le_refl _)]
    rfl
  unfold reassigned
  simp only [h]
  simp only [roleCtx, List.any_map]
  rfl

theorem checkImportsExports_role (x : Ctx) :
    (roleCtx ρ x).checkImportsExports = x.checkImportsExports := by
  unfold checkImportsExports
  simp only [reassigned_role]
  rfl

theorem checkMode_role (x : Ctx) : (roleCtx ρ x).checkMode = x.checkMode := by
  have h : ∀ o : FragOcc, ((mapFrag ρ o).role == .declaration) = (o.role == .declaration) :=
    fun o => role_ne o.role .declaration (fun _ _ h => by cases h)
  unfold checkMode
  simp only [roleCtx, List.filterMap_map, Function.comp_def, h]
  rfl

theorem checkBinds_role (x : Ctx) : (roleCtx ρ x).checkBinds = x.checkBinds := by
  have h : ∀ d, (roleCtx ρ x).bindTarget d = x.bindTarget d := by
    intro d
    unfold bindTarget
    simp only [fun e => memberRoot_syn (roleCtx ρ x) x rfl _ e (Nat.le_refl _)]
    rfl
  unfold checkBinds
  simp only [h]
  rfl

/-- Whether an `await` in a fragment with the role is `illegal_await_expression` (transition.await,
    animate.await, use.await, attach.await, bind.early.await). -/
def awaitRole : Role → Bool
  | .directive .use _ | .directive .transition _ | .directive .in_ _ | .directive .out _
  | .directive .animate _ | .directive .bind _ | .attach => true
  | _ => false

theorem awaitRole_map (h : KindMap ρ) (r : Role) : awaitRole (mapRole ρ r) = awaitRole r := by
  cases r with
  | directive k n =>
    by_cases hk : IsMotion k
    · have h1 : awaitRole (.directive k n) = true := by rcases hk with (rfl | rfl | rfl) | rfl <;> rfl
      rw [h1]
      show awaitRole (.directive (ρ k) n) = true
      rcases h.1 k hk with ((h | h | h) | h) | h <;> rw [h] <;> rfl
    · show awaitRole (.directive (ρ k) n) = _
      rw [h.2 k hk]
  | _ => rfl

theorem checkAwait_role (h : KindMap ρ) (x : Ctx) : (roleCtx ρ x).checkAwait = x.checkAwait := by
  have hr : ∀ (o : FragOcc), (match (mapFrag ρ o).role with
      | .directive .use _ | .directive .transition _ | .directive .in_ _ | .directive .out _
      | .directive .animate _ | .directive .bind _ | .attach =>
        some (diag .illegal_await_expression o.js.span)
      | _ => none) = (match o.role with
      | .directive .use _ | .directive .transition _ | .directive .in_ _ | .directive .out _
      | .directive .animate _ | .directive .bind _ | .attach =>
        some (diag .illegal_await_expression o.js.span)
      | _ => none) := by
    have key : ∀ (r : Role) (y : Diagnostic), (match r with
      | .directive .use _ | .directive .transition _ | .directive .in_ _ | .directive .out _
      | .directive .animate _ | .directive .bind _ | .attach => some y
      | _ => none) = if awaitRole r then some y else none := by
      intro r y
      cases r with
      | directive k n => cases k <;> rfl
      | _ => rfl
    intro o
    exact (key _ _).trans ((congrArg (fun b => if b = true then _ else _)
      (awaitRole_map h o.role)).trans (key _ _).symm)
  unfold checkAwait
  simp only [roleCtx, List.filter_map, List.map_map, List.filterMap_map, Function.comp_def,
    frag_pattern]
  have hq := congrArg (List.filterMap · (x.frags.filter (fun f =>
    f.place == .template && f.role != .pattern && x.syn.topLevelAwait f.js))) (funext hr)
  exact congrArg (fun l => if (!x.opts.experimentalAsync) = true then _ else _ ++ l ++ _) hq

theorem runeDiags_role (x : Ctx) (r : RefOcc) :
    (roleCtx ρ x).runeDiags (mapRef ρ r) = x.runeDiags r := by
  have hp : ∀ ru p, (roleCtx ρ x).placementCode (mapRef ρ r).occ ru p = x.placementCode r.occ ru p := by
    intro ru p
    have he : effectiveParent (mapRef ρ r).occ p = effectiveParent r.occ p := by
      unfold effectiveParent
      rw [show ((mapRef ρ r).occ.role == .constInit) = (r.occ.role == .constInit) from
        role_ne r.occ.role .constInit (fun _ _ h => by cases h)]
    cases ru <;> first | rfl | (unfold placementCode; simp only [he])
  have hc : ∀ site n sp aw rest,
      (roleCtx ρ x).callDiags (mapRef ρ r) site n sp aw rest = x.callDiags r site n sp aw rest := by
    intros
    unfold callDiags
    simp only [hp]
    rfl
  have hw : ∀ (steps : List RefStep) (site : RefSite) (sp : Span) (n : String),
      runeDiags.walk (roleCtx ρ x) (mapRef ρ r) site sp n steps = runeDiags.walk x r site sp n steps := by
    intro steps site sp
    induction steps with
    | nil => intro n; simp only [runeDiags.walk]
    | cons s rest ih =>
      intro n
      cases s <;> simp only [runeDiags.walk, hc, ih]
  unfold runeDiags
  exact hw _ _ _ _

theorem runeRefs_role (x : Ctx) : (roleCtx ρ x).runeRefs = x.runeRefs.map (mapRef ρ) := by
  unfold runeRefs
  show (if x.runes then _ else _) = _
  split
  · exact filter_role (fun _ => rfl) x.refs
  · rfl

theorem checkRunes_role (x : Ctx) : (roleCtx ρ x).checkRunes = x.checkRunes := by
  have hc : ∀ ru, (x.runeRefs.map (mapRef ρ)).filter ((roleCtx ρ x).callsRune ru) =
      (x.runeRefs.filter (x.callsRune ru)).map (mapRef ρ) :=
    fun ru => (filter_role (p := (roleCtx ρ x).callsRune ru) (fun r => by cases ru <;> rfl) _).trans
      (congrArg _ (congrArg (List.filter · _) (funext fun r => by cases ru <;> rfl)))
  have hd : ∀ ru, (roleCtx ρ x).laterCalls (x.runeRefs.map (mapRef ρ)) ru =
      (x.laterCalls x.runeRefs ru).map (mapRef ρ) := by
    intro ru
    unfold laterCalls
    simp only [hc, List.any_map, List.filter_map]
    rfl
  unfold checkRunes
  simp only [runeRefs_role, hd, List.map_map, List.flatMap_map, runeDiags_role]
  rfl

theorem checkProps_role (x : Ctx) : (roleCtx ρ x).checkProps = x.checkProps := by
  unfold checkProps
  simp only [roleCtx, List.filterMap_map]
  rfl

theorem checkAssignments_role (x : Ctx) : (roleCtx ρ x).checkAssignments = x.checkAssignments := by
  unfold checkAssignments
  simp only [roleCtx, List.filterMap_map]
  rfl

theorem checkNonReactive_role (h : KindMap ρ) (x : Ctx) :
    (roleCtx ρ x).checkNonReactive = x.checkNonReactive := by
  have hr : ∀ (o : FragOcc), (match (mapFrag ρ o).role with
      | .directive .bind "this" => !o.ancestors.any (fun | .block k => k != BlockKind.snippet | _ => false)
      | _ => false) = (match o.role with
      | .directive .bind "this" => !o.ancestors.any (fun | .block k => k != BlockKind.snippet | _ => false)
      | _ => false) := by
    rintro ⟨js, env, place, role, anc⟩
    cases role with
    | directive k n =>
      by_cases hk : IsMotion k
      · dsimp only [mapFrag, mapRole]
        rcases h.1 k hk with ((h | h | h) | h) | h <;> rw [h] <;>
          rcases hk with (rfl | rfl | rfl) | rfl <;> rfl
      · dsimp only [mapFrag, mapRole]; rw [h.2 k hk]
    | _ => rfl
  unfold checkNonReactive
  simp only [reassigned_role]
  simp only [roleCtx, List.any_map]
  refine congrArg (fun l => if (!x.runes) = true then [] else l) ?_
  refine congrArg (List.filterMap · _) (funext fun b => ?_)
  refine congrArg (fun q : Bool => if (_ && q) = true then _ else _) ?_
  refine congrArg (List.any _) (funext fun r => ?_)
  exact congrArg (fun q : Bool => _ && !q) (hr r.occ)

theorem checkLegacy_role (x : Ctx) : (roleCtx ρ x).checkLegacy = x.checkLegacy := by
  have hs : ∀ code, (roleCtx ρ x).stmtRefs code = (x.stmtRefs code).map (mapRef ρ) :=
    fun code => filter_role (fun _ => rfl) x.refs
  have hd : ∀ code, (roleCtx ρ x).dependencies code = x.dependencies code := by
    intro code
    unfold dependencies
    rw [hs, filter_role (fun _ => rfl), List.map_map]
    rfl
  have ha : ∀ code, (roleCtx ρ x).assignments code = x.assignments code := by
    intro code
    unfold assignments
    rw [hs]
    simp only [List.find?_map]
    refine congrArg (fun l => (List.map _ l).eraseDups) (congrArg (List.filter · _) (funext fun i => ?_))
    show (match ((x.stmtRefs code).find? (fun r => r.ref.span == i.span)).map (mapRef ρ) with
      | some r => r.binding.isSome || r.isDollar | none => true) = _
    cases (x.stmtRefs code).find? (fun r => r.ref.span == i.span) <;> rfl
  have he : (roleCtx ρ x).reactiveEdges = x.reactiveEdges := by
    unfold reactiveEdges; simp only [hd, ha]; rfl
  unfold checkLegacy
  simp only [he, hs, reassigned_role, List.filterMap_map]
  simp only [roleCtx, List.any_map, List.flatMap_map]
  rfl

/-- **The rules do not tell a transition or animate directive from a `use:` directive by the role of
    its parameters expression** (transition.await, animate.await, sec-template-expressions). -/
theorem base_role (h : KindMap ρ) (x : Ctx) : (roleCtx ρ x).base = x.base := by
  unfold base
  rw [checkDuplicates_role, checkDollarNames_role, checkGlobalRefs_role, checkArguments_role,
    checkStores_role, checkDollarSnippets_role, checkImportsExports_role, checkMode_role,
    checkBinds_role, checkAwait_role h, checkRunes_role, checkProps_role, checkAssignments_role,
    checkNonReactive_role h, checkLegacy_role]
  rfl

theorem checkClassNames_role (h : KindMap ρ) (x : Ctx) :
    (roleCtx ρ x).checkClassNames = x.checkClassNames := by
  unfold checkClassNames
  simp only [roleCtx, List.flatMap_map]
  refine congrArg (List.flatMap · x.classRefs) (funext fun r => ?_)
  have hw : (roleCtx ρ x).withRef (mapRef ρ r) = roleCtx ρ (x.withRef r) := by
    simp only [withRef, roleCtx, List.map_append, List.map_cons, List.map_nil]
    rfl
  exact (congrArg (classNameDiags · (mapRef ρ r)) ((congrArg base hw).trans (base_role h _)))

end

end SvelteStatic.Pkg13Transitions02
