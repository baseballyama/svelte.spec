/-
  Annex D.3 (SvelteStatic), package 01-source-text-06: the mode of a component does not depend on its
  comments (sec-determinecomponentmode).

  `checkIgnores` takes the warnings of the rules from the component without its comments (`mute`,
  Pkg02Markup05Mute.lean). `rulesCtx_mode`: that component has the same mode, so
  source.script.context-deprecated can be stated with the mode of the component itself.
-/
import SvelteStatic.Pkg01SourceText06

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05

/-- The static oracle with other answers about comments (sec-svelte-ignore-scope). -/
def noIgn (st : JsStatic) (g : Span → List String) : JsStatic := { st with ignores := g }

variable (st : JsStatic) (g : Span → List String)

theorem nodeDecls_mute (s : ScopeKind) (n : Node) : nodeDecls (noIgn st g) s (muteNode n) = nodeDecls st s n := by
  cases n with
  | snippetBlock b => cases b; rfl
  | _ => rfl

theorem fragDecls_mute (s : ScopeKind) (ns : List Node) :
    fragDecls (noIgn st g) s (muteNodes ns) = fragDecls st s ns := by
  unfold fragDecls
  rw [muteNodes_eq, List.flatMap_map]
  exact congrArg (List.flatMap · ns) (funext fun n => nodeDecls_mute st g s n)

theorem plainFrame_mute (s : ScopeKind) (ex : List Binding) (ns : List Node) :
    plainFrame (noIgn st g) s ex (muteNodes ns) = plainFrame st s ex ns := by
  unfold plainFrame; rw [fragDecls_mute]

theorem contentFrame_mute (f : ElementForm) (as : List AttrItem) (ns : List Node) :
    contentFrame (noIgn st g) f as (muteNodes ns) = contentFrame st f as ns := by
  unfold contentFrame; rw [plainFrame_mute, fragDecls_mute]; rfl

/-- What the references of a visit depend on (sec-identifier-resolution). -/
def seen (v : FragVisit) : List Node × Env × List Anc := (v.nodes, v.env, v.ancestors)

/-- `seen` with the comments of the nodes emptied. -/
def seenMute (v : FragVisit) : List Node × Env × List Anc := (muteNodes v.nodes, v.env, v.ancestors)

/-- The walk over a component without its comments visits the same fragments in the same scopes. -/
abbrev Same (l l' : List FragVisit) : Prop := l'.map seen = l.map seenMute

theorem same_append {a a' b b' : List FragVisit} (h : Same a a') (h' : Same b b') : Same (a ++ b) (a' ++ b') := by
  unfold Same at *; rw [List.map_append, List.map_append, h, h']

theorem same_cons {v v' : FragVisit} {b b' : List FragVisit} (h : seen v' = seenMute v) (h' : Same b b') :
    Same (v :: b) (v' :: b') := by
  unfold Same at *; rw [List.map_cons, List.map_cons, h, h']

mutual

theorem walk_node (env : Env) (anc : List Anc) (i i' : List String) : ∀ n : Node,
    Same (visitNode st env anc i n) (visitNode (noIgn st g) env anc i' (muteNode n))
  | .element e => by simp only [visitNode, muteNode]; exact walk_element env anc i i' e
  | .ifBlock b => by simp only [visitNode, muteNode]; exact walk_if env anc i i' b
  | .eachBlock b => by simp only [visitNode, muteNode]; exact walk_each env anc i i' b
  | .awaitBlock b => by simp only [visitNode, muteNode]; exact walk_await env anc i i' b
  | .keyBlock b => by simp only [visitNode, muteNode]; exact walk_key env anc i i' b
  | .snippetBlock b => by simp only [visitNode, muteNode]; exact walk_snippet env anc i i' b
  | .text _ | .comment _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _ | .debugTag _
  | .declarationTag _ => by simp only [visitNode, muteNode]; rfl

theorem walk_nodes (env : Env) (anc : List Anc) (i i' p p' : List String) : ∀ ns : List Node,
    Same (visitNodes st env anc i p ns) (visitNodes (noIgn st g) env anc i' p' (muteNodes ns))
  | [] => by simp only [visitNodes, muteNodes]; rfl
  | n :: ns => by
    have hn := fun a b => walk_node env anc a b n
    have hs := fun p p' => walk_nodes env anc i i' p p' ns
    rw [muteNodes]
    cases n with
    | comment cm => simp only [visitNodes, muteNode]; exact hs _ _
    | text t => simp only [visitNodes, muteNode]; exact hs _ _
    | _ => simp only [visitNodes, muteNode] at hn ⊢; exact same_append (hn _ _) (hs _ _)

theorem walk_element (env : Env) (anc : List Anc) (i i' : List String) : ∀ e : Element,
    Same (visitElement st env anc i e) (visitElement (noIgn st g) env anc i' (muteElement e))
  | ⟨form, name, _, attrs, children, _, _⟩ => by
    simp only [visitElement, muteElement, contentFrame_mute]
    exact same_cons rfl (walk_nodes _ _ _ _ _ _ children)

theorem walk_if (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : IfBlock,
    Same (visitIf st env anc i b) (visitIf (noIgn st g) env anc i' (muteIf b))
  | ⟨branches, alternate, _⟩ => by
    simp only [visitIf, muteIf]
    exact same_append (walk_branches _ _ _ _ branches) (walk_else _ _ _ _ alternate)

theorem walk_branches (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : List IfBranch,
    Same (visitBranches st env anc i b) (visitBranches (noIgn st g) env anc i' (muteBranches b))
  | [] => by simp only [visitBranches, muteBranches]; rfl
  | b :: bs => by
    simp only [visitBranches, muteBranches]
    exact same_append (walk_branch _ _ _ _ b) (walk_branches _ _ _ _ bs)

theorem walk_branch (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : IfBranch,
    Same (visitBranch st env anc i b) (visitBranch (noIgn st g) env anc i' (muteBranch b))
  | ⟨_, body, _⟩ => by
    simp only [visitBranch, muteBranch, plainFrame_mute]
    exact same_cons rfl (walk_nodes _ _ _ _ _ _ body)

theorem walk_else (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : Option (List Node),
    Same (visitElse st env anc i b) (visitElse (noIgn st g) env anc i' (muteOpt b))
  | none => by simp only [visitElse, muteOpt]; rfl
  | some body => by
    simp only [visitElse, muteOpt, plainFrame_mute]
    exact same_cons rfl (walk_nodes _ _ _ _ _ _ body)

theorem walk_each (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : EachBlock,
    Same (visitEach st env anc i b) (visitEach (noIgn st g) env anc i' (muteEach b))
  | ⟨expr, ctx, idx, key, body, fallback, sp⟩ => by
    have he : eachFrame (noIgn st g) ⟨expr, ctx, idx, key, muteNodes body, muteOpt fallback, sp⟩ =
        eachFrame st ⟨expr, ctx, idx, key, body, fallback, sp⟩ := by
      simp only [eachFrame, fragDecls_mute]; rfl
    simp only [visitEach, muteEach, he]
    exact same_append (same_cons rfl (walk_nodes _ _ _ _ _ _ body)) (walk_eachElse _ _ _ _ _ _ _ _ fallback)

theorem walk_eachElse (env : Env) (anc : List Anc) (i i' : List String) (k k' : Bool) (n n' : Nat) :
    ∀ b : Option (List Node),
    Same (visitEachElse st env anc i k n b) (visitEachElse (noIgn st g) env anc i' k' n' (muteOpt b))
  | none => by simp only [visitEachElse, muteOpt]; rfl
  | some body => by
    simp only [visitEachElse, muteOpt, plainFrame_mute]
    exact same_cons rfl (walk_nodes _ _ _ _ _ _ body)

theorem walk_await (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : AwaitBlock,
    Same (visitAwait st env anc i b) (visitAwait (noIgn st g) env anc i' (muteAwait b))
  | ⟨_, pending, th, ca, _⟩ => by
    simp only [visitAwait, muteAwait]
    exact same_append (same_append (walk_pending _ _ _ _ pending) (walk_clause _ _ _ _ _ _ th))
      (walk_clause _ _ _ _ _ _ ca)

theorem walk_pending (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : Option (List Node),
    Same (visitPending st env anc i b) (visitPending (noIgn st g) env anc i' (muteOpt b))
  | none => by simp only [visitPending, muteOpt]; rfl
  | some body => by
    simp only [visitPending, muteOpt, plainFrame_mute]
    exact same_cons rfl (walk_nodes _ _ _ _ _ _ body)

theorem walk_clause (env : Env) (anc : List Anc) (i i' : List String) (f : BindingForm) (k : FragKind) :
    ∀ b : Option AwaitClause,
    Same (visitClause st env anc i f k b) (visitClause (noIgn st g) env anc i' f k (muteClause b))
  | none => by simp only [visitClause, muteClause]; rfl
  | some ⟨pat, body, inOpen, sp⟩ => by
    have he : awaitFrame (noIgn st g) f ⟨pat, muteNodes body, inOpen, sp⟩ = awaitFrame st f ⟨pat, body, inOpen, sp⟩ := by
      simp only [awaitFrame, fragDecls_mute]; rfl
    simp only [visitClause, muteClause, he]
    exact same_cons rfl (walk_nodes _ _ _ _ _ _ body)

theorem walk_key (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : KeyBlock,
    Same (visitKey st env anc i b) (visitKey (noIgn st g) env anc i' (muteKey b))
  | ⟨_, body, _⟩ => by
    simp only [visitKey, muteKey, plainFrame_mute]
    exact same_cons rfl (walk_nodes _ _ _ _ _ _ body)

theorem walk_snippet (env : Env) (anc : List Anc) (i i' : List String) : ∀ b : SnippetBlock,
    Same (visitSnippet st env anc i b) (visitSnippet (noIgn st g) env anc i' (muteSnippet b))
  | ⟨name, tps, params, body, sp⟩ => by
    have he : snippetFrame (noIgn st g) ⟨name, tps, params, muteNodes body, sp⟩ = snippetFrame st ⟨name, tps, params, body, sp⟩ := by
      simp only [snippetFrame, fragDecls_mute]; rfl
    simp only [visitSnippet, muteSnippet, he]
    exact same_cons rfl (walk_nodes _ _ _ _ _ _ body)

end

variable (syn : JsSyntax) (o : CheckOptions) (c : Component)

theorem rootEnv_mute : rootEnv (noIgn st g) (mute c) = rootEnv st c := by
  unfold rootEnv rootFrame
  rw [show (mute c).fragment = muteNodes c.fragment from rfl, plainFrame_mute]
  rfl

theorem fragVisits_mute : Same (fragVisits st c) (fragVisits (noIgn st g) (mute c)) := by
  unfold fragVisits
  simp only [rootEnv_mute]
  exact same_cons rfl (walk_nodes st g _ _ _ _ _ _ c.fragment)

/-- A list that is computed from what `seen` keeps is the same without the comments. -/
theorem flatMap_same {α : Type} {l l' : List FragVisit} (h : Same l l') (F : FragVisit → List α)
    (G G' : List Node × Env × List Anc → List α) (hF : ∀ v, F v = G (seen v))
    (F' : FragVisit → List α) (hF' : ∀ v, F' v = G' (seen v))
    (hG : ∀ v, G' (seenMute v) = G (seen v)) : l'.flatMap F' = l.flatMap F := by
  rw [show F' = G' ∘ seen from funext hF', show F = G ∘ seen from funext hF,
    show G ∘ seen = G' ∘ seenMute from funext fun v => (hG v).symm]
  have e : ∀ (k : FragVisit → List Node × Env × List Anc) (m : List FragVisit),
      m.flatMap (G' ∘ k) = (m.map k).flatMap G' := fun k m => by rw [List.flatMap_map]; rfl
  rw [e, e, h]

theorem nodeFrags_mute (env : Env) (anc : List Anc) (n : Node) :
    nodeFrags (noIgn st g) env anc (muteNode n) = nodeFrags st env anc n := by
  cases n with
  | element e => cases e; rfl
  | ifBlock b =>
    obtain ⟨bs, alt, sp⟩ := b
    simp only [muteNode, muteIf, nodeFrags, muteBranches_eq, List.map_map]
    exact congrArg (List.map · bs) (funext fun b => by cases b; rfl)
  | eachBlock b =>
    cases b
    simp only [muteNode, muteEach, nodeFrags, eachFrame, fragDecls_mute]
    rfl
  | awaitBlock b =>
    obtain ⟨ex, p, th, ca, sp⟩ := b
    simp only [muteNode, muteAwait, nodeFrags]
    refine congr (congrArg _ (congrArg _ ?_)) ?_
    · rcases th with _ | ⟨_, _, _, _⟩ <;> rfl
    · rcases ca with _ | ⟨_, _, _, _⟩ <;> rfl
  | keyBlock b => cases b; rfl
  | snippetBlock b => cases b; rfl
  | _ => rfl

theorem topSnippetFrame_mute : topSnippetFrame (mute c) = topSnippetFrame c := by
  unfold topSnippetFrame
  rw [show (mute c).fragment = muteNodes c.fragment from rfl, muteNodes_eq, List.filterMap_map]
  refine congrArg _ (congrArg (List.filterMap · _) (funext fun n => ?_))
  cases n with
  | snippetBlock b => cases b; rfl
  | _ => rfl

theorem fragOccs_mute : fragOccs (noIgn st g) (mute c) = fragOccs st c := by
  unfold fragOccs
  rw [flatMap_same (fragVisits_mute st g c) (fun v => v.nodes.flatMap (nodeFrags st v.env v.ancestors))
    (fun p => p.1.flatMap (nodeFrags st p.2.1 p.2.2)) (fun p => p.1.flatMap (nodeFrags (noIgn st g) p.2.1 p.2.2))
    (fun _ => rfl) (fun v => v.nodes.flatMap (nodeFrags (noIgn st g) v.env v.ancestors)) (fun _ => rfl) (fun v => by
      simp only [seen, seenMute, muteNodes_eq, List.flatMap_map, nodeFrags_mute])]
  rw [show instanceEnv (noIgn st g) (mute c) = instanceEnv st c by
    unfold instanceEnv; rw [topSnippetFrame_mute]; rfl]
  rfl

theorem nameRefs_mute : (fragVisits (noIgn st g) (mute c)).flatMap nameRefs = (fragVisits st c).flatMap nameRefs := by
  let G : List Node × Env × List Anc → List RefOcc := fun p => nameRefs ⟨.root, p.1, p.2.1, p.2.2, []⟩
  refine flatMap_same (fragVisits_mute st g c) _ G G (fun _ => rfl) _ (fun _ => rfl) (fun v => ?_)
  simp only [G, seen, seenMute, nameRefs, muteNodes_eq, List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun n => ?_)
  cases n with
  | element e => cases e; rfl
  | _ => rfl

theorem templateRefOccs_mute : templateRefOccs syn (noIgn st g) (mute c) = templateRefOccs syn st c := by
  unfold templateRefOccs; rw [fragOccs_mute, nameRefs_mute]

theorem rootSnippets_mute : rootSnippets (mute c) = (rootSnippets c).map muteSnippet := by
  unfold rootSnippets
  rw [show (mute c).fragment = muteNodes c.fragment from rfl, muteNodes_eq, List.filterMap_map, List.map_filterMap]
  refine congrArg (List.filterMap · _) (funext fun n => ?_)
  cases n <;> rfl

theorem muteSnippet_keeps (s : SnippetBlock) : (muteSnippet s).span = s.span ∧ (muteSnippet s).name = s.name := by
  cases s; exact ⟨rfl, rfl⟩

theorem exportable_mute (refs : List RefOcc) (roots : List SnippetBlock) : ∀ (n : Nat) (vis : List String)
    (s : SnippetBlock), isExportableSnippet refs (roots.map muteSnippet) n vis (muteSnippet s) =
      isExportableSnippet refs roots n vis s
  | 0, _, _ => rfl
  | n + 1, vis, s => by
    have ih := exportable_mute refs roots n
    unfold isExportableSnippet
    rw [(muteSnippet_keeps s).1]
    refine congrArg (List.all _ ·) (funext fun r => ?_)
    cases r.binding with
    | none => rfl
    | some b =>
      dsimp only
      rw [List.find?_map, show ((fun x : SnippetBlock => x.name.name == b.name) ∘ muteSnippet) =
        fun x => x.name.name == b.name from funext fun x => by simp [Function.comp, (muteSnippet_keeps x).2]]
      cases roots.find? (fun x => x.name.name == b.name) with
      | none => rfl
      | some s' => simp only [Option.map_some, ih]

theorem moduleSnippetFrame_mute : moduleSnippetFrame syn (noIgn st g) (mute c) = moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame snippetExportable
  rw [rootSnippets_mute, List.filterMap_map, templateRefOccs_mute]
  refine congrArg _ (congrArg (List.filterMap · _) (funext fun s => ?_))
  simp only [Function.comp, List.length_map, exportable_mute, (muteSnippet_keeps s).2]
  rfl

theorem refOccs_mute : refOccs syn (noIgn st g) (mute c) = refOccs syn st c := by
  unfold refOccs; rw [moduleSnippetFrame_mute, fragOccs_mute, nameRefs_mute]

/-- **The mode does not depend on the comments** (sec-determinecomponentmode). -/
theorem determineMode_mute : determineMode syn (noIgn st g) o (mute c) = determineMode syn st o c := by
  unfold determineMode hasTopLevelAwait
  rw [refOccs_mute, fragOccs_mute]
  rfl

/-- The mode of the component that the rules of `checkIgnores` read is that of the component. -/
theorem rulesCtx_mode (u : UInput) (c : Component) : (rulesCtx u c).mode = (u.ctx c).mode :=
  determineMode_mute (uSt u.groups u.syntax u.static) (fun _ => []) (uSyn u.groups u.syntax)
    (CheckOptions.ofCompile u.compileOptions) c

theorem rulesCtx_runes (u : UInput) (c : Component) : (rulesCtx u c).runes = (u.ctx c).runes := by
  unfold Ctx.runes; rw [rulesCtx_mode]

end SvelteStatic.Pkg01SourceText06
