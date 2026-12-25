/-
  Annex D.5 (SvelteStatic), package 06-props-03: the references that the theorems of the package are
  about. `Denotes` is the hypothesis of the theorems on members, assignments and reads; here it
  follows from the syntax trees and the declared names only, for a component: an identifier with the
  name of a props binding, anywhere in the instance script or in the template, denotes that binding
  when the program has no other declaration of the name (`component_denotes`). The local name of an
  export specifier is not a read (`export_specifier_silent`).
-/
import SvelteStatic.Pkg06Props03Warn
import SvelteStatic.Pkg04State02Free

namespace SvelteStatic.Pkg06Props03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding isFunc

variable {y : XCtx} {keys : List KeyEntry} {p : Prog} {f g : Frag} {n m : String} {s b : Span}
  {t : Es} {i anc rest : List Es} {ds : List UDiag} {k : VarKind} {vk : BindKind}

/-! ## The scopes of the fragments of a component -/

section Scopes
variable (tree : Js → List Es)

/-- The scopes of `ch` are scopes of the fragment `f` (sec-scope-tree). -/
def InScopes (ch : List ScopeId) (f : Frag) : Prop := ∀ x ∈ ch, x ∈ f.ctx.chain

theorem InScopes.push {ch : List ScopeId} {a : ScopeId} (h : InScopes (a :: ch) f) : InScopes ch f :=
  fun x hx => h x (.tail _ hx)

theorem jsFrags_scopes {r : Pkg05DerivedEffects01.Role} {ch : List ScopeId} {j : Js} (h : f ∈ jsFrags tree r ch j) :
    InScopes ch f := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
  exact fun _ h => h

theorem optFrags_scopes {r : Pkg05DerivedEffects01.Role} {ch : List ScopeId} {j : Option Js}
    (h : f ∈ optFrags tree r ch j) : InScopes ch f := by
  cases j with
  | none => cases h
  | some j => exact jsFrags_scopes tree h

theorem valueFrags_scopes {ch : List ScopeId} {v : AttrValue} (h : f ∈ valueFrags tree ch v) :
    InScopes ch f := by
  obtain ⟨c, _, h⟩ := List.mem_flatMap.mp h
  cases c with
  | expression e _ => exact jsFrags_scopes tree h
  | text => cases h

theorem bindFrags_scopes {ch : List ScopeId} {d : Directive} (h : f ∈ bindFrags tree ch d) :
    InScopes ch f := by
  unfold bindFrags at h
  split at h
  · simp only [List.mem_singleton] at h; subst h; exact fun _ h => h
  · split at h
    · exact jsFrags_scopes tree h
    · cases h

theorem itemFrags_scopes {ch : List ScopeId} {a : AttrItem} (h : f ∈ itemFrags tree ch a) :
    InScopes ch f := by
  unfold itemFrags at h
  split at h
  · exact valueFrags_scopes tree h
  · exact jsFrags_scopes tree h
  · exact jsFrags_scopes tree h
  · split at h
    · exact bindFrags_scopes tree h
    · cases h
    · split at h
      · exact valueFrags_scopes tree h
      · cases h

theorem letFrags_scopes {ch : List ScopeId} {a : AttrItem} (h : f ∈ letFrags tree ch a) :
    InScopes ch f := by
  unfold letFrags at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h; subst h; exact fun _ h => h
    · split at h
      · exact jsFrags_scopes tree h
      · cases h
    · cases h
  · cases h

theorem ownFrags_scopes {ch : List ScopeId} {nd : Node} (h : f ∈ ownFrags tree ch nd) :
    InScopes ch f := by
  cases nd <;> simp only [ownFrags, List.mem_append, List.mem_cons, List.not_mem_nil,
    List.mem_flatMap, List.mem_map] at h
  case expressionTag => exact jsFrags_scopes tree h
  case htmlTag => exact jsFrags_scopes tree h
  case renderTag => exact jsFrags_scopes tree h
  case debugTag => exact optFrags_scopes tree h
  case constTag => rcases h with h | h <;> exact jsFrags_scopes tree h
  case declarationTag => exact jsFrags_scopes tree h
  case element =>
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact itemFrags_scopes tree h
    · exact (letFrags_scopes tree h).push
  case ifBlock => obtain ⟨_, _, h⟩ := h; exact jsFrags_scopes tree h
  case eachBlock =>
    rcases h with ((h | h) | ⟨_, _, rfl⟩) | h
    · exact jsFrags_scopes tree h
    · exact (optFrags_scopes tree h).push
    · exact fun _ h => .tail _ h
    · exact (optFrags_scopes tree h).push
  case awaitBlock =>
    rcases h with (h | h) | h
    · exact jsFrags_scopes tree h
    · exact (optFrags_scopes tree h).push
    · exact (optFrags_scopes tree h).push
  case keyBlock => exact jsFrags_scopes tree h
  case snippetBlock =>
    rcases h with rfl | h
    · exact fun _ h => h
    · exact (jsFrags_scopes tree h).push

mutual

theorem nodeFrags_scopes : ∀ (ch : List ScopeId) (nd : Node), f ∈ Pkg05DerivedEffects01.nodeFrags tree ch nd → InScopes ch f
  | ch, .element e, h => by
    rcases List.mem_append.mp (by simpa only [Pkg05DerivedEffects01.nodeFrags] using h) with h | h
    · exact ownFrags_scopes tree h
    · exact elementFrags_scopes ch e h
  | ch, .ifBlock e, h => by
    rcases List.mem_append.mp (by simpa only [Pkg05DerivedEffects01.nodeFrags] using h) with h | h
    · exact ownFrags_scopes tree h
    · exact ifFrags_scopes ch e h
  | ch, .eachBlock e, h => by
    rcases List.mem_append.mp (by simpa only [Pkg05DerivedEffects01.nodeFrags] using h) with h | h
    · exact ownFrags_scopes tree h
    · exact eachFrags_scopes ch e h
  | ch, .awaitBlock e, h => by
    rcases List.mem_append.mp (by simpa only [Pkg05DerivedEffects01.nodeFrags] using h) with h | h
    · exact ownFrags_scopes tree h
    · exact awaitFrags_scopes ch e h
  | ch, .keyBlock e, h => by
    rcases List.mem_append.mp (by simpa only [Pkg05DerivedEffects01.nodeFrags] using h) with h | h
    · exact ownFrags_scopes tree h
    · exact keyFrags_scopes ch e h
  | ch, .snippetBlock e, h => by
    rcases List.mem_append.mp (by simpa only [Pkg05DerivedEffects01.nodeFrags] using h) with h | h
    · exact ownFrags_scopes tree h
    · exact snippetFrags_scopes ch e h
  | ch, .text _, h | ch, .comment _, h | ch, .expressionTag _, h | ch, .htmlTag _, h
  | ch, .renderTag _, h | ch, .constTag _, h | ch, .debugTag _, h | ch, .declarationTag _, h =>
    ownFrags_scopes tree (by simpa only [Pkg05DerivedEffects01.nodeFrags] using h)

theorem nodesFrags_scopes : ∀ (ch : List ScopeId) (ns : List Node), f ∈ nodesFrags tree ch ns →
    InScopes ch f
  | _, [], h => by simp [nodesFrags] at h
  | ch, nd :: ns, h => by
    rcases List.mem_append.mp (by simpa only [nodesFrags] using h) with h | h
    · exact nodeFrags_scopes ch nd h
    · exact nodesFrags_scopes ch ns h

theorem elementFrags_scopes : ∀ (ch : List ScopeId) (e : Element), f ∈ elementFrags tree ch e →
    InScopes ch f
  | ch, ⟨_, _, _, _, chn, _, _⟩, h =>
    (nodesFrags_scopes _ chn (by simpa only [elementFrags] using h)).push.push

theorem ifFrags_scopes : ∀ (ch : List ScopeId) (e : IfBlock), f ∈ ifFrags tree ch e → InScopes ch f
  | ch, ⟨branches, alternate, _⟩, h => by
    rcases List.mem_append.mp (by simpa only [ifFrags] using h) with h | h
    · exact branchesFrags_scopes ch _ _ branches h
    · exact (optNodesFrags_scopes _ alternate h).push

theorem branchesFrags_scopes : ∀ (ch : List ScopeId) (a j : Nat) (bs : List IfBranch),
    f ∈ branchesFrags tree ch a j bs → InScopes ch f
  | _, _, _, [], h => by simp [branchesFrags] at h
  | ch, a, j, br :: bs, h => by
    rcases List.mem_append.mp (by simpa only [branchesFrags] using h) with h | h
    · exact (branchFrags_scopes _ br h).push
    · exact branchesFrags_scopes ch a (j + 1) bs h

theorem branchFrags_scopes : ∀ (ch : List ScopeId) (e : IfBranch), f ∈ branchFrags tree ch e →
    InScopes ch f
  | ch, ⟨_, body, _⟩, h => nodesFrags_scopes ch body (by simpa only [branchFrags] using h)

theorem optNodesFrags_scopes : ∀ (ch : List ScopeId) (e : Option (List Node)),
    f ∈ optNodesFrags tree ch e → InScopes ch f
  | _, none, h => by simp [optNodesFrags] at h
  | ch, some ns, h => nodesFrags_scopes ch ns (by simpa only [optNodesFrags] using h)

theorem eachFrags_scopes : ∀ (ch : List ScopeId) (e : EachBlock), f ∈ eachFrags tree ch e →
    InScopes ch f
  | ch, ⟨_, _, _, _, body, fallback, _⟩, h => by
    rcases List.mem_append.mp (by simpa only [eachFrags] using h) with h | h
    · exact (nodesFrags_scopes _ body h).push.push
    · exact (optNodesFrags_scopes _ fallback h).push

theorem clauseFrags_scopes : ∀ (ch : List ScopeId) (e : Option AwaitClause),
    f ∈ clauseFrags tree ch e → InScopes ch f
  | _, none, h => by simp [clauseFrags] at h
  | ch, some ⟨_, body, _, _⟩, h => nodesFrags_scopes ch body (by simpa only [clauseFrags] using h)

theorem awaitFrags_scopes : ∀ (ch : List ScopeId) (e : AwaitBlock), f ∈ awaitFrags tree ch e →
    InScopes ch f
  | ch, ⟨_, pending, th, ca, _⟩, h => by
    rcases List.mem_append.mp (by simpa only [awaitFrags] using h) with h | h
    · rcases List.mem_append.mp h with h | h
      · exact (optNodesFrags_scopes _ pending h).push
      · exact (clauseFrags_scopes _ th h).push.push
    · exact (clauseFrags_scopes _ ca h).push.push

theorem keyFrags_scopes : ∀ (ch : List ScopeId) (e : KeyBlock), f ∈ keyFrags tree ch e →
    InScopes ch f
  | ch, ⟨_, body, _⟩, h => (nodesFrags_scopes _ body (by simpa only [keyFrags] using h)).push

theorem snippetFrags_scopes : ∀ (ch : List ScopeId) (e : SnippetBlock), f ∈ snippetFrags tree ch e →
    InScopes ch f
  | ch, ⟨_, _, _, body, _⟩, h =>
    (nodesFrags_scopes _ body (by simpa only [snippetFrags] using h)).push.push

end

end Scopes

/-- **Where the instance scope is visible** (sec-scope-tree): every fragment of a component, except
    the statements of the module script and import declarations, is inside the instance scope. So the
    whole template is, at any depth of elements and blocks. -/
theorem frag_instance_scope {tree : Js → List Es} {opt : Option Bool} {c : Component}
    (h : f ∈ (componentProg tree opt c).erase.frags) (hm : f.place ≠ .moduleScript)
    (hi : ∀ src specs ty sp, f.root ≠ .importDecl src specs ty sp) : instanceScope ∈ f.ctx.chain := by
  obtain ⟨f', h', rfl⟩ := List.mem_map.mp h
  dsimp only at hm hi ⊢
  have h : f' ∈ moduleFrags tree c ++ instanceFrags tree c ++
    nodesFrags tree [templateScope, instanceScope, moduleScope] c.fragment := h'
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · unfold moduleFrags at h
      split at h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact absurd rfl hm
      · cases h
    · unfold instanceFrags at h
      split at h
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
        show instanceScope ∈ stmtChain e
        unfold stmtChain
        split
        · exact absurd (by simp only [erase]; rfl) (hi _ _ _ _)
        · exact .head _
      · cases h
  · exact nodesFrags_scopes tree _ _ h _ (.tail _ (.head _))

/-! ## What an identifier denotes -/

/-- A name with one declaration resolves to it from every scope inside the scope of the declaration
    (sec-resolvebinding). -/
theorem resolveIn_sole {dl : List Decl} {d : Decl} (hd : d ∈ dl)
    (hu : ∀ d' ∈ dl, d'.name = d.name → d' = d) :
    ∀ {ch : List ScopeId}, d.scope ∈ ch → resolveIn dl ch d.name = some d
  | a :: l, h => by
    simp only [resolveIn]
    split
    · rename_i d' hd'
      have h1 := List.mem_of_find?_eq_some hd'
      have h2 := List.find?_some hd'
      simp only [frameOf, List.mem_filter] at h1
      rw [hu d' h1.1 (by simpa using h2)]
    · rename_i hn
      rcases List.mem_cons.mp h with h | h
      · have := List.find?_eq_none.mp hn d (by simp [frameOf, hd, h])
        simp at this
      · exact resolveIn_sole hd hu h

/-- **What a reference to a props binding denotes** (sec-resolvebinding), from the syntax trees and the
    declared names only: when the declaration of `n` at `b` is in a variable declaration that is a
    statement of the instance script, and no other declaration of the program has the name `n`, every
    identifier `n` inside the instance scope that is not a binding position nor the local name of an
    export specifier, at any depth of functions, blocks and classes, denotes it. -/
theorem denotes_sole (hw : p.ok = true) (h : Occ p f (.ident n s) anc) (hn : NotSpec anc)
    (hb : ¬BindPos (f.role.isPattern = true) (.ident n s) anc) (hsc : instanceScope ∈ f.ctx.chain)
    (hg : g ∈ p.frags) (hr : g.role = .stmt) (hc : g.ctx.chain = [instanceScope, moduleScope])
    {dcls : List Es} {vsp dsp : Span} (he : g.root = .varDecl k dcls vsp)
    (hd : .declarator t i dsp ∈ dcls) (ht : (n, b) ∈ boundIds t)
    (hu : ∀ d ∈ p.decls, d.name = n → d.sp = b) : Denotes p s b := by
  -- the declaration
  obtain ⟨c', hm, hc', _⟩ := walk_bound t (Es.varForm k) i g.ctx n b ht
  have hmem : (⟨n, b, Es.varForm k, c', i⟩ : Decl) ∈ p.decls := by
    refine List.mem_filterMap.mpr ⟨.decl n b (Es.varForm k) c' i, List.mem_flatMap.mpr ⟨g, hg, ?_⟩, rfl⟩
    have : g.items = walkDecls k g.ctx dcls := by simp [Frag.items, he, hr, Role.wmode, walk]
    rw [this]
    refine sub_walkDecls hd ⟨_, _, _, rfl⟩ ?_
    simp only [walkDecls, List.append_nil]
    exact List.mem_append_left _ hm
  have hscope : (⟨n, b, Es.varForm k, c', i⟩ : Decl).scope = instanceScope := by
    simp only [Decl.scope, declScopeOf, hc', hc]
    cases k <;> decide
  -- the reference
  obtain ⟨Q, hQ, hs, hi⟩ := reach hw h (.inl hn)
  cases Q with
  | decl k c e => obtain ⟨_, _, _, h1⟩ := hi.2.2.2; simp_all [PPos.e]
  | node m st par c e =>
    simp only [PPos.e] at hQ
    subst hQ
    have hm : m ≠ .decl := fun h => hb (hi.2.2.1 h)
    have hsite : (⟨n, s, c, st, par⟩ : SiteRef) ∈ f.sites := hs (by
      cases m <;> first | exact absurd rfl hm | simp [PPos.sites, sw])
    obtain ⟨l, hl⟩ := Pkg04State02.site_chain hsite
    refine ⟨_, mem_sites.mpr ⟨f, h.1, hsite⟩, rfl, ⟨n, b, Es.varForm k, c', i⟩, ?_, rfl⟩
    refine resolveIn_sole (d := ⟨n, b, Es.varForm k, c', i⟩) hmem
      (fun d' h1 h2 => decl_unique hw h1 hmem (hu d' h1 h2)) ?_
    rw [hscope]
    show instanceScope ∈ c.chain
    rw [show c.chain = l ++ f.ctx.chain from hl]
    exact List.mem_append_right _ hsc

/-- **`denotes_sole` for a component**: the props declaration is a statement of the instance script,
    and the identifier is anywhere in the template or in the instance script. With this theorem the
    hypothesis `Denotes` of `illegal_name_iff`, `props_id_constant_iff` and
    `props_referenced_locally_iff` holds for every use of a name that is declared once: no such use
    escapes the rules. -/
theorem component_denotes {tree : Js → List Es} {opt : Option Bool} {c : Component} {sc : Script}
    {e : Es} {dcls : List Es} {vsp dsp : Span} (hw : (componentProg tree opt c).erase.ok = true)
    (h : Occ (componentProg tree opt c).erase f (.ident n s) anc) (hn : NotSpec anc)
    (hb : ¬BindPos (f.role.isPattern = true) (.ident n s) anc) (hm : f.place ≠ .moduleScript)
    (hsc : instanceScript c = some sc) (he : e ∈ tree sc.content)
    (hx : erase e = .varDecl k dcls vsp) (hd : .declarator t i dsp ∈ dcls) (ht : (n, b) ∈ boundIds t)
    (hu : ∀ d ∈ (componentProg tree opt c).erase.decls, d.name = n → d.sp = b) :
    Denotes (componentProg tree opt c).erase s b := by
  have hf := erase_frag ((script_frag (opt := opt) he).2 hsc)
  have hch : stmtChain e = [instanceScope, moduleScope] := by
    unfold stmtChain; split
    · simp [erase] at hx
    · rfl
  refine denotes_sole hw h hn hb (frag_instance_scope h.1 hm ?_) hf rfl hch hx hd ht hu
  intro src specs ty sp hr
  have := h.2
  rw [hr] at this
  cases this with
  | kid hy _ => simp [Es.children] at hy

/-! ## Export specifiers -/

/-- The walk of the references goes from a node to nodes inside it (sec-getrunename). -/
theorem kids_sub_node (q : Pos) : ∀ x ∈ q.kids, Unified.Sub x.e q.e := by
  obtain ⟨m, st, par, c, e⟩ := q
  have list : ∀ {m' par' c'} {es : List Es}, (∀ z ∈ es, z ∈ Unified.children e) →
      ∀ x ∈ listPos m' par' c' es, Unified.Sub x.e e := by
    intro _ _ _ es h x hx
    obtain ⟨z, hz, rfl⟩ := mem_listPos_iff.mp hx
    exact .child (h z hz) (.refl _)
  have stmts : ∀ {ct ft c'} {es : List Es}, (∀ z ∈ es, z ∈ Unified.children e) →
      ∀ x ∈ stmtPos ct ft c' es, Unified.Sub x.e e := by
    intro _ ft _ es h x hx
    obtain ⟨z, _, hz, rfl, _⟩ := mem_stmtPos_iff es ft hx
    exact .child (h z hz) (.refl _)
  have dcls : ∀ {k tp c'} {es : List Es}, (∀ z ∈ es, z ∈ Unified.children e) →
      ∀ x ∈ declPos k tp c' es, Unified.Sub x.e e := by
    intro _ _ _ es h x hx
    rcases mem_declPos_iff es hx with ⟨t, i, dsp, hd, rfl | ⟨z, hz, rfl⟩⟩ | ⟨z, hz, rfl⟩
    · exact .child (h _ hd) (.child (by simp [Unified.children]) (.refl _))
    · exact .child (h _ hd) (.child (by simp [Unified.children, hz]) (.refl _))
    · exact .child (h z hz) (.refl _)
  intro x hx
  cases e <;> cases m <;> simp only [Pos.kids, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  all_goals try contradiction
  all_goals
    repeat' first
      | (rcases hx with hx | hx)
      | (split at hx)
  all_goals first
    | exact list (by simp +contextual [Unified.children]) x hx
    | exact stmts (by simp +contextual [Unified.children]) x hx
    | exact dcls (by simp +contextual [Unified.children]) x hx
    | exact .child (by simp [Unified.children]) (.refl _)
    | (subst hx; exact .child (by simp [Unified.children]) (.refl _))

theorem site_sub : ∀ (a : Nat) (q : Pos), sizeOf q.e < a → ∀ r ∈ q.sw, Unified.Sub (.ident r.name r.sp) q.e
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | a + 1, q, h => by
    intro r hr
    rw [sw_eq] at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨m, st, par, c, e⟩ := q
      cases e <;> cases m <;> simp only [Pos.own, List.mem_singleton, List.not_mem_nil] at hr <;>
        (subst hr; exact .refl _)
    · obtain ⟨x, hx, hr⟩ := List.mem_flatMap.mp hr
      have h1 := (Pkg04State02.kids_below q x hx).1
      exact sub_trans (site_sub a x (by omega) r hr) (kids_sub_node q x hx)

/-- Every reference that the check reads is an identifier of its fragment (sec-identifier-resolution). -/
theorem site_ident {r : SiteRef} (h : r ∈ f.sites) : r.sp ∈ idents f.root :=
  mem_idents.mpr ⟨r.name,
    site_sub _ ⟨f.role.smode, [], .other, f.ctx, f.root⟩ (Nat.lt_succ_self _) r h⟩

/-- **An export specifier is not a read** (props.warn.referenced-locally,
    state.warn.referenced-locally): `export { n }` and `export { n as e }` never cause
    `state_referenced_locally`, whatever `n` denotes. The theorems about references exclude these
    names with the hypothesis `NotSpec`. -/
theorem export_specifier_silent (hok : check y keys p = .ok ds) (hf : f ∈ p.frags)
    (hr : f.role = .stmt) {ls : List Es} {esp : Span} (he : f.root = .exportNamed ls esp)
    (hl : .ident n s ∈ ls) : ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  rw [warn_mem hok]
  rintro ⟨r, h, rfl, _⟩
  obtain ⟨g, hg, h⟩ := mem_sites.mp h
  have h1 : r.sp ∈ idents f.root :=
    mem_idents.mpr ⟨n, .child (by rw [he]; simpa [Unified.children] using hl) (.refl _)⟩
  obtain rfl := flatMap_eq (ok_idents (ok_of_check hok).1) hf hg h1 (site_ident h)
  simp [Frag.sites, hr, he, sw, Role.smode] at h

end SvelteStatic.Pkg06Props03
