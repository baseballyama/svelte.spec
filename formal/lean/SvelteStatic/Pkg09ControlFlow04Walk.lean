/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: the places of the template with their scopes
  and with the `svelte-ignore` comments that apply to them (block.empty, each.bind-rest).

  `Place st c up env ns`: `ns` is a fragment of the template of `c`; `up` lists the nodes that
  contain it, innermost first, each with the nodes before it in its own fragment, and `env` is the
  scope of the fragment. It is defined on the structure of the template with the relation `Opens`
  of Pkg03Scoping01Tree.lean, and does not mention the walk of the model. `visit_place` and
  `place_visit` prove that the walk of the model (`fragVisits`) visits exactly these places, and
  knows of each whether it is the clause fragment of a block and which comments apply to it.
-/
import SvelteStatic.Pkg91AnnexBLegacy02Walk
import SvelteStatic.Pkg03Scoping01Blocks

namespace SvelteStatic.Pkg09ControlFlow04

open SvelteCore
open SvelteStatic.Pkg03Scoping01 (Opens)
open SvelteStatic.Pkg91AnnexBLegacy02 (Step IgnoreData ignoreData_nil opened enter visitNode_eq
  visitNodes_spec IgnFor)

/-- A fragment of the template with the nodes around it and its scope chain (sec-fragments,
    sec-template-declarations). -/
inductive Place (st : JsStatic) (c : Component) : List Step → Env → List Node → Prop
  /-- The root fragment of the component, in the template scope. -/
  | root : Place st c [] (rootEnv st c) c.fragment
  /-- A fragment that a node of a fragment of the template contains, with a scope of its own. -/
  | nested {up : List Step} {env : Env} {l r ms : List Node} {n : Node} {fr : Frame} :
      Place st c up env (l ++ n :: r) → Opens st n fr ms → Place st c (⟨l, n⟩ :: up) (fr :: env) ms

/-- The fragment at a place is a **clause fragment** (sec-blocks-warnings): it is nested directly in
    a block (an `{#if}`, `{#each}`, `{#await}`, `{#key}` or `{#snippet}` block), not in an
    element or a component, and it is not the root fragment. -/
def Clause (up : List Step) : Prop := ∃ s rest, up = s :: rest ∧ ∀ e, s.node ≠ .element e

/-- The same relation from the outside to the inside. -/
inductive Inside (st : JsStatic) : List Step → Env → List Node → List Step → Env → List Node → Prop
  | refl (up : List Step) (env : Env) (ns : List Node) : Inside st up env ns up env ns
  | step {up up' : List Step} {env env' : Env} {l r ms ks : List Node} {n : Node} {fr : Frame} :
      Opens st n fr ms → Inside st (⟨l, n⟩ :: up) (fr :: env) ms up' env' ks →
      Inside st up env (l ++ n :: r) up' env' ks

section
variable {st : JsStatic} {c : Component}

theorem Inside.snoc {up up' : List Step} {env env' : Env} {ns l r ms : List Node} {n : Node}
    {fr : Frame} (h : Inside st up env ns up' env' (l ++ n :: r)) (hm : Opens st n fr ms) :
    Inside st up env ns (⟨l, n⟩ :: up') (fr :: env') ms := by
  generalize hk : l ++ n :: r = ks at h
  induction h with
  | refl => subst hk; exact .step hm (.refl _ _ _)
  | step h1 _ ih => exact .step h1 (ih hk)

theorem place_iff {up : List Step} {env : Env} {ns : List Node} :
    Place st c up env ns ↔ Inside st [] (rootEnv st c) c.fragment up env ns := by
  constructor
  · intro h
    induction h with
    | root => exact .refl _ _ _
    | nested _ hm ih => exact ih.snoc hm
  · intro h
    have key : ∀ {up env ns up' env' ms}, Inside st up env ns up' env' ms → Place st c up env ns →
        Place st c up' env' ms := by
      intro up env ns up' env' ms h
      induction h with
      | refl => exact id
      | step hm _ ih => exact fun h => ih (.nested h hm)
    exact key h .root

/-- The fragments that a node opens, in the structure and as the walk gives them, with the kind of
    the fragment: a clause of a block exactly when the node is not an element. -/
theorem opened_iff {n : Node} {fr : Frame} {ms : List Node} :
    Opens st n fr ms ↔ ∃ k, (k, fr, ms) ∈ opened st n := by
  constructor
  · intro h
    cases h with
    | element | key | snippet | eachBody => exact ⟨_, List.mem_cons_self⟩
    | eachElse _ _ h =>
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, Option.mem_toList.mpr h, rfl⟩)⟩
    | ifBranch _ _ h => exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)⟩
    | ifElse _ _ h =>
      exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, Option.mem_toList.mpr h, rfl⟩)⟩
    | awaitPending _ _ h =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, Option.mem_toList.mpr h, rfl⟩))⟩
    | awaitThen _ _ h =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, Option.mem_toList.mpr h, rfl⟩))⟩
    | awaitCatch _ _ h =>
      exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, Option.mem_toList.mpr h, rfl⟩)⟩
  · rintro ⟨k, h⟩
    cases n <;> simp only [opened, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false, Option.mem_toList, Prod.mk.injEq] at h
    case element => obtain ⟨_, rfl, rfl⟩ := h; constructor
    case snippetBlock => obtain ⟨_, rfl, rfl⟩ := h; constructor
    case keyBlock => obtain ⟨_, rfl, rfl⟩ := h; constructor
    case ifBlock =>
      rcases h with ⟨_, h, _, rfl, rfl⟩ | ⟨_, h, _, rfl, rfl⟩
      · exact .ifBranch _ _ h
      · exact .ifElse _ _ h
    case eachBlock =>
      rcases h with ⟨_, rfl, rfl⟩ | ⟨_, h, _, rfl, rfl⟩
      · constructor
      · exact .eachElse _ _ h
    case awaitBlock =>
      rcases h with (⟨_, h, _, rfl, rfl⟩ | ⟨_, h, _, rfl, rfl⟩) | ⟨_, h, _, rfl, rfl⟩
      · exact .awaitPending _ _ h
      · exact .awaitThen _ _ h
      · exact .awaitCatch _ _ h

theorem opened_clause {n : Node} {x : FragKind × Frame × List Node} (h : x ∈ opened st n) :
    x.1.isClause = true ↔ ∀ e, n ≠ .element e := by
  cases n <;> simp only [opened, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h
  case element => subst h; simp [FragKind.isClause]
  case snippetBlock => subst h; simp [FragKind.isClause]
  case keyBlock => subst h; simp [FragKind.isClause]
  case ifBlock => rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [FragKind.isClause]
  case eachBlock => rcases h with rfl | ⟨_, _, rfl⟩ <;> simp [FragKind.isClause]
  case awaitBlock =>
    rcases h with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [FragKind.isClause]

/-- What the walk knows about the place `up` of the fragment that it visits as `v`: whether the
    fragment is a clause fragment, and the `svelte-ignore` comments that apply to a node around it. -/
structure Known (up : List Step) (v : FragVisit) : Prop where
  clause : v.kind.isClause = true ↔ Clause up
  ignores : ∀ x, x ∈ v.ignores ↔ ∃ s ∈ up, IgnoreData s.before x

theorem known_step {up : List Step} {l : List Node} {n : Node} {x : FragKind × Frame × List Node}
    {env : Env} {anc : List Anc} {ign ign' : List String}
    (hi : ∀ x, x ∈ ign ↔ ∃ s ∈ up, IgnoreData s.before x) (hi' : IgnFor ign l ign')
    (hx : x ∈ opened st n) :
    Known (⟨l, n⟩ :: up)
      { kind := x.1, nodes := x.2.2, env, ancestors := anc, ignores := ign' } where
  clause := by
    rw [opened_clause hx]
    constructor
    · exact fun h => ⟨_, _, rfl, h⟩
    · rintro ⟨_, _, h, h'⟩; cases h; exact h'
  ignores y := by rw [hi' y, hi y]; simp [or_comm]

theorem opens_lt {n : Node} {fr : Frame} {ms : List Node} (h : Opens st n fr ms) :
    sizeOf ms < sizeOf n := by
  obtain ⟨k, h⟩ := opened_iff.mp h
  exact Pkg91AnnexBLegacy02.sub_lt ((Pkg91AnnexBLegacy02.opened_nodes st n ms).mpr ⟨_, h, rfl⟩)

/-- Every fragment that the walk visits below a fragment is inside it. -/
theorem visit_inside (N : Nat) : ∀ (ns : List Node), sizeOf ns < N →
    ∀ (env : Env) (up : List Step) (anc : List Anc) (ign : List String),
    (∀ x, x ∈ ign ↔ ∃ s ∈ up, IgnoreData s.before x) →
    ∀ v ∈ visitNodes st env anc ign [] ns, ∃ up', Inside st up env ns up' v.env v.nodes ∧ Known up' v := by
  induction N with
  | zero => intro ns h; omega
  | succ N ih =>
    intro ns hN env up anc ign hi v hv
    obtain ⟨a, n, b, ign', rfl, hi', hv⟩ :=
      (visitNodes_spec st env anc ign ns [] [] (fun x => by simp [ignoreData_nil])).1 v hv
    rw [visitNode_eq, List.mem_flatMap] at hv
    obtain ⟨⟨k, fr, ms⟩, hx, hv⟩ := hv
    have hm : Opens st n fr ms := opened_iff.mpr ⟨k, hx⟩
    have hk := fun env anc => known_step (l := a) (env := env) (anc := anc) hi hi' hx
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_, .step hm (.refl _ _ _), hk _ _⟩
    · have h1 := opens_lt hm
      have h2 : sizeOf n < sizeOf (a ++ n :: b) := List.sizeOf_lt_of_mem (by simp)
      obtain ⟨up', h, h'⟩ := ih ms (by omega) (fr :: env) (⟨a, n⟩ :: up) _ ign' (hk env anc).ignores v hv
      exact ⟨up', .step hm h, h'⟩

/-- Every fragment inside a fragment is visited by the walk of it. -/
theorem inside_visit {up up' : List Step} {env env' : Env} {ns ms : List Node}
    (h : Inside st up env ns up' env' ms) : ∀ (anc : List Anc) (ign : List String),
    (∀ x, x ∈ ign ↔ ∃ s ∈ up, IgnoreData s.before x) →
    (up' = up ∧ env' = env ∧ ms = ns) ∨ ∃ v ∈ visitNodes st env anc ign [] ns,
      v.env = env' ∧ v.nodes = ms ∧ Known up' v := by
  induction h with
  | refl => intros; exact .inl ⟨rfl, rfl, rfl⟩
  | @step up up' env env' l r ks js n fr hm _ ih =>
    intro anc ign hi
    obtain ⟨ign', hi', hsub⟩ := (visitNodes_spec st env anc ign (l ++ n :: r) [] []
      (fun x => by simp [ignoreData_nil])).2 l n r rfl
    obtain ⟨k, hx⟩ := opened_iff.mp hm
    have hk := fun env anc => known_step (l := l) (env := env) (anc := anc) hi hi' hx
    have hin : ∀ v ∈ enter st env anc ign' n (k, fr, ks),
        v ∈ visitNodes st env anc ign [] (l ++ n :: r) := fun v hv =>
      hsub v (by rw [visitNode_eq]; exact List.mem_flatMap.mpr ⟨_, hx, hv⟩)
    rcases ih (Pkg91AnnexBLegacy02.ancOf n :: anc) ign' (hk env anc).ignores with
      ⟨rfl, rfl, rfl⟩ | ⟨v, hv, h⟩
    · exact .inr ⟨_, hin _ List.mem_cons_self, rfl, rfl, hk _ _⟩
    · exact .inr ⟨v, hin _ (List.mem_cons_of_mem _ hv), h⟩

/-- Every fragment that the walk visits is a fragment of the template with its scope, at a place that
    the walk knows (sec-fragments). -/
theorem visit_place {v : FragVisit} (h : v ∈ fragVisits st c) :
    ∃ up, Place st c up v.env v.nodes ∧ Known up v := by
  simp only [fragVisits, List.mem_cons] at h
  rcases h with rfl | h
  · refine ⟨[], .root, ?_, by simp⟩
    simp only [FragKind.isClause, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, h, _⟩; cases h
  · obtain ⟨up, h1, h2⟩ := visit_inside _ _ (Nat.lt_succ_self _) _ [] _ _ (by simp) v h
    exact ⟨up, place_iff.mpr h1, h2⟩

/-- The walk visits every fragment of the template (sec-fragments). -/
theorem place_visit {up : List Step} {env : Env} {ns : List Node} (h : Place st c up env ns) :
    ∃ v ∈ fragVisits st c, v.env = env ∧ v.nodes = ns ∧ Known up v := by
  simp only [fragVisits]
  rcases inside_visit (place_iff.mp h) [] [] (by simp) with ⟨rfl, rfl, rfl⟩ | ⟨v, hv, h⟩
  · refine ⟨_, List.mem_cons_self, rfl, rfl, ?_, by simp⟩
    simp only [FragKind.isClause, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, h, _⟩; cases h
  · exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- A node occurs in the template, at any depth (sec-fragments). -/
def Occurs (st : JsStatic) (c : Component) (n : Node) : Prop :=
  ∃ up env ns, Place st c up env ns ∧ n ∈ ns

theorem occurs_iff {n : Node} : (∃ v ∈ fragVisits st c, n ∈ v.nodes) ↔ Occurs st c n := by
  constructor
  · rintro ⟨v, hv, hn⟩
    obtain ⟨up, hp, _⟩ := visit_place hv
    exact ⟨up, _, _, hp, hn⟩
  · rintro ⟨up, env, ns, hp, hn⟩
    obtain ⟨v, hv, _, rfl, _⟩ := place_visit hp
    exact ⟨v, hv, hn⟩

/-- The fragments with their scopes are those of Pkg03Scoping01Tree.lean. -/
theorem place_inTemplate {up : List Step} {env : Env} {ns : List Node} (h : Place st c up env ns) :
    Pkg03Scoping01.InTemplate st c ⟨env, ns⟩ := by
  obtain ⟨v, hv, rfl, rfl, _⟩ := place_visit h
  exact (Pkg03Scoping01.fragVisits_iff st c _).mp ⟨v, hv, rfl⟩

theorem inTemplate_place {F : Pkg03Scoping01.Scoped} (h : Pkg03Scoping01.InTemplate st c F) :
    ∃ up, Place st c up F.env F.nodes := by
  obtain ⟨v, hv, rfl⟩ := (Pkg03Scoping01.fragVisits_iff st c _).mpr h
  obtain ⟨up, hp, _⟩ := visit_place hv
  exact ⟨up, hp⟩

end

end SvelteStatic.Pkg09ControlFlow04
