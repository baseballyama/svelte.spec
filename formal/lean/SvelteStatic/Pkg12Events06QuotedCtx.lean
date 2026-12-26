/-
  Annex D.3 (SvelteStatic), work package 12-events-06: the context of `check` for a component whose
  attributes with an `on` name are rewritten (`mkCtx_map`).
-/
import SvelteStatic.Pkg12Events06QuotedMap

namespace SvelteStatic.Pkg12Events06.Quoted

open SvelteCore

section
variable {f : Attribute → Attribute}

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

theorem nodeFrags_map (hk : Keeps f) (st : JsStatic) (env : Env) (anc : List Anc) (n : Node) :
    nodeFrags st env anc (mapNode f n) = nodeFrags st env anc n := by
  cases n with
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    refine flatMap_inv (g := attrFrags env anc) (item_inv (fun a ha => ?_)) attrs
    simp only [attrFrags, hk.exprs a ha]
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
    rfl
  | awaitBlock b =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    rcases th with _ | ⟨p1, b1, i1, s1⟩ <;> rcases ca with _ | ⟨p2, b2, i2, s2⟩ <;>
      simp only [mapNode, mapAwait, mapClause, nodeFrags, Option.elim_some,
        Option.elim_none] <;> rfl
  | snippetBlock b =>
    cases b; rfl
  | keyBlock b => cases b; rfl
  | _ => rfl

theorem fragOccs_map (hk : Keeps f) (st : JsStatic) (c : Component) :
    fragOccs st (mapOn f c) = fragOccs st c := by
  have h1 : instanceEnv st (mapOn f c) = instanceEnv st c := by
    unfold instanceEnv; rw [topSnippetFrame_map, instanceFrame_map]; rfl
  unfold fragOccs
  rw [fragVisits_map hk, h1,
    flatMap_visits (g' := fun v => v.nodes.flatMap (nodeFrags st v.env v.ancestors))
      (fun v => flatMap_nodes (nodeFrags_map hk st v.env v.ancestors) v.nodes)]
  rfl

theorem nameRefs_map (v : FragVisit) :
    nameRefs (mapVisit f v) = nameRefs v := by
  unfold nameRefs
  refine flatMap_nodes (fun n => ?_) v.nodes
  cases n with
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    simp only [mapNode, mapElement]
    congr 1
    exact flatMap_inv (f := f) (item_inv (fun _ _ => rfl)) attrs
  | _ => rfl

theorem rootSnippets_map (c : Component) :
    rootSnippets (mapOn f c) = (rootSnippets c).map (mapSnippet f) := by
  unfold rootSnippets
  simp only [mapOn, mapNodes_eq, List.filterMap_map, List.map_filterMap]
  congr 1
  funext n
  cases n <;> rfl

theorem mapSnippet_name (s : SnippetBlock) : (mapSnippet f s).name = s.name := by cases s; rfl

theorem mapSnippet_span (s : SnippetBlock) : (mapSnippet f s).span = s.span := by cases s; rfl

theorem isExportableSnippet_map (refs : List RefOcc) (roots : List SnippetBlock) :
    ∀ (n : Nat) (vis : List String) (s : SnippetBlock),
      isExportableSnippet refs (roots.map (mapSnippet f)) n vis (mapSnippet f s) =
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
    simp only [isExportableSnippet, mapSnippet_span, hf]
    congr 1
    funext r
    cases r.binding with
    | none => rfl
    | some b =>
      simp only
      cases roots.find? (fun t => t.name.name == b.name) with
      | none => rfl
      | some s' => simp only [Option.map_some, ih]

theorem templateRefOccs_map (hk : Keeps f) (syn : JsSyntax) (st : JsStatic) (c : Component) :
    templateRefOccs syn st (mapOn f c) = templateRefOccs syn st c := by
  unfold templateRefOccs
  rw [fragOccs_map hk, fragVisits_map hk, flatMap_visits (nameRefs_map)]

theorem moduleSnippetFrame_map (hk : Keeps f) (syn : JsSyntax) (st : JsStatic)
    (c : Component) : moduleSnippetFrame syn st (mapOn f c) = moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame
  rw [rootSnippets_map, List.filterMap_map]
  congr 2
  funext s
  have h : snippetExportable syn st (mapOn f c) (mapSnippet f s) =
      snippetExportable syn st c s := by
    simp only [snippetExportable, templateRefOccs_map hk, rootSnippets_map, List.length_map,
      isExportableSnippet_map]
  simp only [Function.comp, mapSnippet_name, h]
  rfl

theorem refOccs_map (hk : Keeps f) (syn : JsSyntax) (st : JsStatic) (c : Component) :
    refOccs syn st (mapOn f c) = refOccs syn st c := by
  unfold refOccs
  rw [fragOccs_map hk, fragVisits_map hk, flatMap_visits (nameRefs_map),
    moduleSnippetFrame_map hk]

theorem classRefOccs_map (hk : Keeps f) (syn : JsSyntax) (st : JsStatic) (c : Component) :
    classRefOccs syn st (mapOn f c) = classRefOccs syn st c := by
  unfold classRefOccs
  rw [fragOccs_map hk, moduleSnippetFrame_map hk]

theorem effectiveRunes_map (hk : Keeps f) (syn : JsSyntax) (o : CheckOptions) (c : Component) :
    effectiveRunes syn o (mapOn f c) = effectiveRunes syn o c := by
  simp only [effectiveRunes, mapOn, List.head?_map]
  cases c.options.head? with
  | none => rfl
  | some e =>
    cases e
    simp only [Option.map_some, Option.bind_some, mapElement]
    rw [findSome_inv (f := f) (item_inv (fun a h => by
      simp only [hk.name a h, on_ne h (n := "runes") (by decide), Bool.false_eq_true, ite_false]))]

theorem isStoreSubscription_map (hk : Keeps f) (syn : JsSyntax) (st : JsStatic)
    (o : CheckOptions) (c : Component) (n : String) :
    isStoreSubscription syn st o (mapOn f c) n = isStoreSubscription syn st o c n := by
  unfold isStoreSubscription instanceScopeEnv
  rw [effectiveRunes_map hk, instanceFrame_map]
  rfl

theorem isStoreCandidate_map (syn : JsSyntax) (st : JsStatic) (c : Component) (n : String) :
    isStoreCandidate syn st (mapOn f c) n = isStoreCandidate syn st c n := by
  unfold isStoreCandidate
  rw [instanceFrame_map]
  rfl

theorem isFreeRune_map (syn : JsSyntax) (st : JsStatic) (c : Component) (r : RefOcc) :
    r.isFreeRune syn st (mapOn f c) = r.isFreeRune syn st c := by
  simp only [RefOcc.isFreeRune, isStoreCandidate_map]

theorem determineMode_map (hk : Keeps f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : determineMode syn st o (mapOn f c) = determineMode syn st o c := by
  unfold determineMode hasTopLevelAwait
  simp only [effectiveRunes_map hk, fragOccs_map hk, refOccs_map hk, isFreeRune_map]
  rfl

theorem isUnmarked_map (hk : Keeps f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : isUnmarked syn st o (mapOn f c) = isUnmarked syn st o c := by
  unfold isUnmarked
  simp only [effectiveRunes_map hk, refOccs_map hk]
  rfl

/-- The context of `check` with the event attributes of the component and of the walk rewritten. -/
def mapCtx (f : Attribute → Attribute) (x : Ctx) : Ctx :=
  { x with c := mapOn f x.c, visits := x.visits.map (mapVisit f) }

/-- **What `check` computes once is the same** (sec-mode-determination,
    sec-identifier-resolution): the mode, the JavaScript fragments, the references and the names of
    class expressions do not change; the walk visits the rewritten nodes. -/
theorem mkCtx_map (hk : Keeps f) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : mkCtx syn st o (mapOn f c) = mapCtx f (mkCtx syn st o c) := by
  simp only [mkCtx, mapCtx, determineMode_map hk, fragOccs_map hk, refOccs_map hk,
    fragVisits_map hk, classRefOccs_map hk]

end

end SvelteStatic.Pkg12Events06.Quoted
