/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: the component without its `svelte-ignore`
  comments.

  `mute c` is the component `c` in which the data of every comment, at any depth of the template, is
  empty; nothing else changes. No comment of `mute c` is a `svelte-ignore` comment, so the walk of the
  model gives no ignored codes to any node of it (`mute_visits`) or to any script
  (`mute_script`). The check of this package takes the warnings that the rules give for a component
  from `mute c`, and decides with the comments of `c` which of them are suppressed.
-/
import SvelteStatic.Pkg91AnnexBLegacy02Walk

namespace SvelteStatic.Pkg02Markup05

open SvelteCore
open SvelteStatic.Pkg16SpecialElements01 (subFragments)
open SvelteStatic.Pkg91AnnexBLegacy02 (Step FragAt IgnoreData fragVisits_place)

mutual

/-- The nodes of a fragment with the data of every comment emptied (sec-comments-syntax). -/
def muteNodes : List Node → List Node
  | [] => []
  | n :: ns => muteNode n :: muteNodes ns

/-- A node with the data of every comment emptied, at any depth. -/
def muteNode : Node → Node
  | .comment cm => .comment ⟨"", cm.span⟩
  | .element e => .element (muteElement e)
  | .ifBlock b => .ifBlock (muteIf b)
  | .eachBlock b => .eachBlock (muteEach b)
  | .awaitBlock b => .awaitBlock (muteAwait b)
  | .keyBlock b => .keyBlock (muteKey b)
  | .snippetBlock b => .snippetBlock (muteSnippet b)
  | .text t => .text t
  | .expressionTag t => .expressionTag t
  | .htmlTag t => .htmlTag t
  | .renderTag t => .renderTag t
  | .constTag t => .constTag t
  | .debugTag t => .debugTag t
  | .declarationTag t => .declarationTag t

/-- An element with the comments of its content emptied. -/
def muteElement : Element → Element
  | ⟨form, name, nsp, attrs, children, ending, sp⟩ =>
    ⟨form, name, nsp, attrs, muteNodes children, ending, sp⟩

/-- An if block with its comments emptied. -/
def muteIf : IfBlock → IfBlock
  | ⟨branches, alternate, sp⟩ => ⟨muteBranches branches, muteOpt alternate, sp⟩

/-- The branches of an if block with their comments emptied. -/
def muteBranches : List IfBranch → List IfBranch
  | [] => []
  | b :: bs => muteBranch b :: muteBranches bs

/-- A branch of an if block with its comments emptied. -/
def muteBranch : IfBranch → IfBranch
  | ⟨test, body, sp⟩ => ⟨test, muteNodes body, sp⟩

/-- An optional fragment with its comments emptied. -/
def muteOpt : Option (List Node) → Option (List Node)
  | none => none
  | some ns => some (muteNodes ns)

/-- An each block with its comments emptied. -/
def muteEach : EachBlock → EachBlock
  | ⟨expr, ctx, idx, key, body, fallback, sp⟩ => ⟨expr, ctx, idx, key, muteNodes body, muteOpt fallback, sp⟩

/-- An await block with its comments emptied. -/
def muteAwait : AwaitBlock → AwaitBlock
  | ⟨expr, pending, th, ca, sp⟩ => ⟨expr, muteOpt pending, muteClause th, muteClause ca, sp⟩

/-- An optional clause of an await block with its comments emptied. -/
def muteClause : Option AwaitClause → Option AwaitClause
  | none => none
  | some ⟨pat, body, inOpen, sp⟩ => some ⟨pat, muteNodes body, inOpen, sp⟩

/-- A key block with its comments emptied. -/
def muteKey : KeyBlock → KeyBlock
  | ⟨expr, body, sp⟩ => ⟨expr, muteNodes body, sp⟩

/-- A snippet block with its comments emptied. -/
def muteSnippet : SnippetBlock → SnippetBlock
  | ⟨name, tps, params, body, sp⟩ => ⟨name, tps, params, muteNodes body, sp⟩

end

/-- The component with the data of every comment of the template emptied. -/
def mute (c : Component) : Component := { c with fragment := muteNodes c.fragment }

theorem muteNodes_eq (ns : List Node) : muteNodes ns = ns.map muteNode := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [muteNodes, ih]

theorem muteBranches_eq (bs : List IfBranch) : muteBranches bs = bs.map muteBranch := by
  induction bs with
  | nil => rfl
  | cons n ns ih => simp [muteBranches, ih]

theorem muteOpt_eq (o : Option (List Node)) : muteOpt o = o.map muteNodes := by
  cases o <;> rfl

theorem muteClause_body (o : Option AwaitClause) :
    (muteClause o).map (·.body) = (o.map (·.body)).map muteNodes := by
  rcases o with _ | ⟨_, _, _, _⟩ <;> rfl

theorem toList_map {α β : Type} (f : α → β) (o : Option α) : (o.map f).toList = o.toList.map f := by
  cases o <;> rfl

/-- The fragments nested in a node, with their comments emptied, are those of the node with its
    comments emptied. -/
theorem subFragments_mute (n : Node) : subFragments (muteNode n) = (subFragments n).map muteNodes := by
  cases n with
  | element e => cases e; rfl
  | ifBlock b =>
    obtain ⟨bs, alt, sp⟩ := b
    have : (fun b : IfBranch => (muteBranch b).body) = fun b => muteNodes b.body := by
      funext b; cases b; rfl
    simp [muteNode, muteIf, subFragments, muteBranches_eq, muteOpt_eq, toList_map, this,
      Function.comp_def]
  | eachBlock b => cases b; simp [muteNode, muteEach, subFragments, muteOpt_eq, toList_map]
  | awaitBlock b =>
    cases b
    simp [muteNode, muteAwait, subFragments, muteOpt_eq, muteClause_body, toList_map]
  | keyBlock b => cases b; rfl
  | snippetBlock b => cases b; rfl
  | _ => rfl

/-- A step with the comments emptied. -/
def muteStep (s : Step) : Step := ⟨muteNodes s.before, muteNode s.node⟩

/-- Every fragment of `c` is a fragment of `mute c`, with its comments emptied. -/
theorem fragAt_mute {c : Component} {up : List Step} {ns : List Node} (h : FragAt c up ns) :
    FragAt (mute c) (up.map muteStep) (muteNodes ns) := by
  induction h with
  | root => exact .root
  | @nested up l r ms n _ hm ih =>
    rw [muteNodes_eq, List.map_append, List.map_cons, ← muteNodes_eq, ← muteNodes_eq] at ih
    exact .nested ih (by rw [subFragments_mute]; exact List.mem_map_of_mem hm)

/-- Every fragment of `mute c` is a fragment of `c` with its comments emptied. -/
theorem fragAt_of_mute {c : Component} {up : List Step} {ns : List Node} (h : FragAt (mute c) up ns) :
    ∃ up' ns', FragAt c up' ns' ∧ ns = muteNodes ns' ∧ up = up'.map muteStep := by
  induction h with
  | root => exact ⟨[], _, .root, rfl, rfl⟩
  | @nested up l r ms n _ hm ih =>
    obtain ⟨up', ns', h, he, rfl⟩ := ih
    rw [muteNodes_eq] at he
    obtain ⟨l', r', rfl, rfl, hr⟩ := List.map_eq_append_iff.mp he.symm
    obtain ⟨n', r'', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hr
    rw [subFragments_mute] at hm
    obtain ⟨ms', hm', rfl⟩ := List.mem_map.mp hm
    exact ⟨⟨l', n'⟩ :: up', ms', .nested h hm', rfl, by simp [muteStep, muteNodes_eq]⟩

theorem not_ignore_empty : isIgnoreComment "" = false := by decide +kernel

/-- A comment with its data emptied is no `svelte-ignore` comment. -/
theorem mute_comment {ns : List Node} {cm : Comment} (h : Node.comment cm ∈ muteNodes ns) :
    isIgnoreComment cm.data = false := by
  rw [muteNodes_eq] at h
  obtain ⟨n, _, hn⟩ := List.mem_map.mp h
  cases n <;> cases hn
  exact not_ignore_empty

/-- **No node of `mute c` has ignored or inherited codes**: the walk of the model records no
    `svelte-ignore` comment for any fragment, and none before any node (sec-svelte-ignore-scope). -/
theorem mute_visits {st : JsStatic} {c : Component} {v : FragVisit} (h : v ∈ fragVisits st (mute c)) :
    v.ignores = [] ∧ (∀ cm, Node.comment cm ∈ v.nodes → isIgnoreComment cm.data = false) ∧
      ∀ (x : Ctx) i, x.nodeIgnores v i = [] := by
  obtain ⟨up, hp, hk⟩ := fragVisits_place h
  obtain ⟨up', ns', _, hns, rfl⟩ := fragAt_of_mute hp
  have hc : ∀ cm, Node.comment cm ∈ v.nodes → isIgnoreComment cm.data = false := fun cm hm =>
    mute_comment (ns := ns') (by rw [← hns]; exact hm)
  have h0 : v.ignores = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨s, hs, a, cm, b, hb, _, hi, _⟩ := (hk.ignores x).mp hx
    obtain ⟨s', _, rfl⟩ := List.mem_map.mp hs
    have := mute_comment (ns := s'.before) (cm := cm) (by
      show _ ∈ (muteStep s').before
      rw [hb]; simp)
    rw [this] at hi; cases hi
  refine ⟨h0, hc, fun x i => ?_⟩
  unfold Ctx.nodeIgnores
  dsimp only
  rw [h0, List.nil_append]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨d, hd, _⟩ := List.mem_flatMap.mp hy
  obtain ⟨n, hn, hs⟩ := List.mem_filterMap.mp hd
  have hn' : n ∈ v.nodes := List.mem_of_mem_take (List.mem_reverse.mp
    ((List.takeWhile_sublist _).subset hn))
  cases n <;> simp only [reduceCtorEq] at hs
  rename_i cm
  rw [hc cm hn'] at hs; cases hs

theorem back_mute {d : String} : ∀ ns : List Node, scriptIgnoreComment.back ns = some d →
    (∀ cm, Node.comment cm ∈ ns → isIgnoreComment cm.data = false) → isIgnoreComment d = false
  | [], h, _ => by cases h
  | n :: ns, h, hc => by
    unfold scriptIgnoreComment.back at h
    split at h
    · cases h
    · rename_i cm _ he; cases he; cases h; exact hc _ List.mem_cons_self
    · rename_i he; cases he
      split at h
      · exact back_mute ns h (fun cm hm => hc cm (List.mem_cons_of_mem _ hm))
      · cases h
    · cases h

/-- **No comment before a script of `mute c` is a `svelte-ignore` comment** (sec-scriptignorecomment). -/
theorem mute_script {c : Component} {s : Script} {d : String}
    (h : scriptIgnoreComment (mute c) s = some d) : isIgnoreComment d = false := by
  unfold scriptIgnoreComment at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · refine back_mute _ h (fun cm hm => ?_)
      have := List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp (List.mem_reverse.mp hm))
      rcases List.mem_append.mp this.1 with h | h
      · exact mute_comment (ns := c.fragment) h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h

/-- With no JavaScript comment that applies to a node, no `svelte-ignore` comment suppresses a
    warning in the scripts of `mute c` (`Ctx.scriptIgnoreCodes`). -/
theorem mute_scriptCodes {x : Ctx} {c : Component} (hc : x.c = mute c) (hi : ∀ sp, x.st.ignores sp = [])
    (sp : Span) : x.scriptIgnoreCodes sp = [] := by
  unfold Ctx.scriptIgnoreCodes
  dsimp only
  rw [hi, hc, List.flatMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro s _
  cases h : scriptIgnoreComment (mute c) s with
  | none => rfl
  | some d => simp [mute_script h]

end SvelteStatic.Pkg02Markup05
