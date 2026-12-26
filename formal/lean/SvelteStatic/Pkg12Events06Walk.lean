/-
  Annex D.3 (SvelteStatic), work package 12-events-06: the places of the elements of a template
  with their scopes (sec-scope-tree, sec-fragments).

  `PlaceAt st c up ns env` says that `ns` is a fragment of the template of `c`, nested in the nodes
  `up`, and that `env` is its chain of scopes. It is defined on the structure of the template and
  does not mention the walk of the model; it is `FragAt` (Pkg91AnnexBLegacy02Walk.lean) with the
  scopes. `visits_place` and `place_visits` prove that the walk of `check` visits exactly these
  places, with these scopes, ancestors and `svelte-ignore` comments.
-/
import SvelteStatic.Pkg91AnnexBLegacy02Walk

namespace SvelteStatic.Pkg12Events06

open SvelteCore
open SvelteStatic.Pkg16SpecialElements01 (subFragments)
open SvelteStatic.Pkg91AnnexBLegacy02

/-- `ns` is a fragment of the template of `c` in the nodes `up`, and `env` is its chain of scopes:
    the root fragment with the template, instance and module scope, or a fragment that a node opens
    (`opened`: its frame has the bindings of the construct, sec-template-declarations), whose scope
    has the scope of the node's fragment as its parent (scope.fragment). -/
inductive PlaceAt (st : JsStatic) (c : Component) : List Step → List Node → Env → Prop
  | root : PlaceAt st c [] c.fragment (rootEnv st c)
  | nested {up : List Step} {l r : List Node} {n : Node} {env : Env}
      {x : FragKind × Frame × List Node} : PlaceAt st c up (l ++ n :: r) env → x ∈ opened st n →
      PlaceAt st c (⟨l, n⟩ :: up) x.2.2 (x.2.1 :: env)

/-- `PlaceAt` from the outside to the inside. -/
inductive PlaceIn (st : JsStatic) : List Step → List Node → Env → List Step → List Node → Env → Prop
  | refl (up : List Step) (ns : List Node) (env : Env) : PlaceIn st up ns env up ns env
  | step {up up' : List Step} {l r ks : List Node} {n : Node} {env env' : Env}
      {x : FragKind × Frame × List Node} : x ∈ opened st n →
      PlaceIn st (⟨l, n⟩ :: up) x.2.2 (x.2.1 :: env) up' ks env' →
      PlaceIn st up (l ++ n :: r) env up' ks env'

variable {st : JsStatic} {c : Component}

theorem PlaceIn.snoc {up up' : List Step} {ns l r : List Node} {n : Node} {env env' : Env}
    {x : FragKind × Frame × List Node} (h : PlaceIn st up ns env up' (l ++ n :: r) env')
    (hx : x ∈ opened st n) : PlaceIn st up ns env (⟨l, n⟩ :: up') x.2.2 (x.2.1 :: env') := by
  generalize hk : l ++ n :: r = ks at h
  induction h with
  | refl => subst hk; exact .step hx (.refl _ _ _)
  | step h1 _ ih => exact .step h1 (ih hk)

theorem placeAt_iff {up : List Step} {ns : List Node} {env : Env} :
    PlaceAt st c up ns env ↔ PlaceIn st [] c.fragment (rootEnv st c) up ns env := by
  constructor
  · intro h
    induction h with
    | root => exact .refl _ _ _
    | nested _ hm ih => exact ih.snoc hm
  · intro h
    have key : ∀ {up ns env up' ms env'}, PlaceIn st up ns env up' ms env' →
        PlaceAt st c up ns env → PlaceAt st c up' ms env' := by
      intro up ns env up' ms env' h
      induction h with
      | refl => exact id
      | step hm _ ih => exact fun h => ih (.nested h hm)
    exact key h .root

/-- A place with its scopes is a place (`FragAt`). -/
theorem PlaceAt.frag {up : List Step} {ns : List Node} {env : Env} (h : PlaceAt st c up ns env) :
    FragAt c up ns := by
  induction h with
  | root => exact .root
  | nested _ hx ih => exact .nested ih ((opened_nodes st _ _).mpr ⟨_, hx, rfl⟩)

/-- Every place has a chain of scopes. -/
theorem place_of_frag {up : List Step} {ns : List Node} (h : FragAt c up ns) :
    ∃ env, PlaceAt st c up ns env := by
  induction h with
  | root => exact ⟨_, .root⟩
  | nested _ hm ih =>
    obtain ⟨env, ih⟩ := ih
    obtain ⟨x, hx, rfl⟩ := (opened_nodes st _ _).mp hm
    exact ⟨_, .nested ih hx⟩

/-- Every fragment that the walk visits below a fragment is nested in it, with its scopes. -/
theorem visit_in (st : JsStatic) (N : Nat) : ∀ (ns : List Node), sizeOf ns < N →
    ∀ (env : Env) (up : List Step) (ign : List String),
    (∀ x, x ∈ ign ↔ ∃ s ∈ up, IgnoreData s.before x) →
    ∀ v ∈ visitNodes st env ((nodesOf up).map ancOf) ign [] ns,
      ∃ up', PlaceIn st up ns env up' v.nodes v.env ∧ Knows up' v := by
  induction N with
  | zero => intro ns h; omega
  | succ N ih =>
    intro ns hN env up ign hi v hv
    obtain ⟨a, n, b, ign', rfl, hi', hv⟩ :=
      (visitNodes_spec st env _ ign ns [] [] (fun x => by simp [ignoreData_nil])).1 v hv
    rw [visitNode_eq, List.mem_flatMap] at hv
    obtain ⟨⟨k, fr, ms⟩, hx, hv⟩ := hv
    have hm : ms ∈ subFragments n := (opened_nodes st n ms).mpr ⟨_, hx, rfl⟩
    have hk := knows_step (l := a) (env := fr :: env) (ms := ms) hi hi' (opened_kind hx)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_, .step hx (.refl _ _ _), hk⟩
    · have h1 := sub_lt hm
      have h2 : sizeOf n < sizeOf (a ++ n :: b) := List.sizeOf_lt_of_mem (by simp)
      obtain ⟨up', h, h'⟩ := ih ms (by omega) (fr :: env) (⟨a, n⟩ :: up) ign' hk.ignores v hv
      exact ⟨up', .step hx h, h'⟩

/-- Every fragment nested in a fragment is visited by the walk of it, with its scopes. -/
theorem in_visit {up up' : List Step} {ns ms : List Node} {env env' : Env}
    (h : PlaceIn st up ns env up' ms env') : ∀ (ign : List String),
    (∀ x, x ∈ ign ↔ ∃ s ∈ up, IgnoreData s.before x) →
    (up' = up ∧ ms = ns ∧ env' = env) ∨
      ∃ v ∈ visitNodes st env ((nodesOf up).map ancOf) ign [] ns,
        v.nodes = ms ∧ v.env = env' ∧ Knows up' v := by
  induction h with
  | refl => intros; exact .inl ⟨rfl, rfl, rfl⟩
  | @step up up' l r js n env env' x hx _ ih =>
    intro ign hi
    obtain ⟨ign', hi', hsub⟩ := (visitNodes_spec st env ((nodesOf up).map ancOf) ign (l ++ n :: r) [] []
      (fun x => by simp [ignoreData_nil])).2 l n r rfl
    obtain ⟨k, fr, ms'⟩ := x
    have hk := knows_step (l := l) (env := fr :: env) (ms := ms') hi hi' (opened_kind hx)
    have hin : ∀ v ∈ enter st env ((nodesOf up).map ancOf) ign' n (k, fr, ms'),
        v ∈ visitNodes st env ((nodesOf up).map ancOf) ign [] (l ++ n :: r) := fun v hv =>
      hsub v (by rw [visitNode_eq]; exact List.mem_flatMap.mpr ⟨_, hx, hv⟩)
    rcases ih ign' hk.ignores with ⟨rfl, rfl, rfl⟩ | ⟨v, hv, h⟩
    · exact .inr ⟨_, hin _ List.mem_cons_self, rfl, rfl, hk⟩
    · exact .inr ⟨v, hin _ (List.mem_cons_of_mem _ hv), h⟩

/-- **Every fragment that the walk visits is at a place of the template**, which the walk knows,
    and has the scopes of that place (sec-fragments, scope.fragment). -/
theorem visits_place {v : FragVisit} (h : v ∈ fragVisits st c) :
    ∃ up, PlaceAt st c up v.nodes v.env ∧ Knows up v := by
  simp only [fragVisits, List.mem_cons] at h
  rcases h with rfl | h
  · exact ⟨[], .root, rfl, rfl, by simp⟩
  · obtain ⟨up, h1, h2⟩ := visit_in st _ _ (Nat.lt_succ_self _) _ [] [] (by simp) v h
    exact ⟨up, placeAt_iff.mpr h1, h2⟩

/-- **The walk visits every place of the template with its scopes** (sec-fragments,
    scope.fragment). -/
theorem place_visits {up : List Step} {ns : List Node} {env : Env}
    (h : PlaceAt st c up ns env) : ∃ v ∈ fragVisits st c, v.nodes = ns ∧ v.env = env ∧ Knows up v := by
  simp only [fragVisits]
  rcases in_visit (placeAt_iff.mp h) [] (by simp) with ⟨rfl, rfl, rfl⟩ | ⟨v, hv, h⟩
  · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, by simp⟩
  · exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

end SvelteStatic.Pkg12Events06
