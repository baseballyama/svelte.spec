/-
  Annex D.3 (SvelteStatic), package 16-special-elements-01: the positions of a template and the
  elements at them (sec-fragments), independent of the walk of the model.

  "A component contains more than one `svelte:window` element" (svelte-window.duplicate) speaks
  about occurrences, not about elements as values: two occurrences can be equal as abstract
  syntax. A **position** is the path from the root fragment to a node: the index of a node in its
  fragment, then the number of a fragment nested in that node, then the index of a node in it, and
  so on. `ElemAt ns p e` says that the element `e` is at the position `p` of the fragment `ns`; the
  root fragment ("the top level") consists of the positions of length 1.

  `rep_fragVisits` proves that the walk of the model (`fragVisits`) meets every position exactly
  once: the list of its elements is a list of the elements of the template with one entry for each
  position. This is what makes counting in that list (`Ctx.checkComponentWide`) the same as counting
  the elements of the component.
-/
import SvelteStatic.Checks

namespace SvelteStatic.Pkg16SpecialElements01

open SvelteCore

/-! ## Positions -/

/-- The fragments nested directly in a node (sec-fragments, sec-blocks-syntax): the content of an
    element; the branches and the else fragment of an if block; the body and the else fragment of
    an each block; the pending, then and catch fragments of an await block; the content of a key
    block and of a snippet block. The other nodes have none. -/
def subFragments : Node → List (List Node)
  | .element e => [e.children]
  | .ifBlock b => b.branches.map (·.body) ++ b.alternate.toList
  | .eachBlock b => [b.body] ++ b.fallback.toList
  | .awaitBlock b => b.pending.toList ++ (b.thenClause.map (·.body)).toList ++
      (b.catchClause.map (·.body)).toList
  | .keyBlock b => [b.body]
  | .snippetBlock b => [b.body]
  | _ => []

/-- The element `e` is at the position `p` of the fragment `ns` (sec-fragments): at `[i]` if it is
    the node number `i` of the fragment, and at `i :: k :: p` if it is at `p` in the fragment number
    `k` nested in the node number `i`. -/
inductive ElemAt : List Node → List Nat → Element → Prop where
  | here {ns : List Node} {i : Nat} {e : Element} : ns[i]? = some (.element e) → ElemAt ns [i] e
  | nested {ns : List Node} {i : Nat} {n : Node} {k : Nat} {fs : List Node} {p : List Nat}
      {e : Element} : ns[i]? = some n → (subFragments n)[k]? = some fs → ElemAt fs p e →
      ElemAt ns (i :: k :: p) e

/-- The element at position `q` of a list of fragments: the number of the fragment, then the
    position in it. -/
def SubAt (fss : List (List Node)) (q : List Nat) (e : Element) : Prop :=
  ∃ k fs p, q = k :: p ∧ fss[k]? = some fs ∧ ElemAt fs p e

/-- An element that is a node of the fragment itself (for the root fragment, "at the top level",
    svelte-window.placement). -/
def OwnAt (ns : List Node) (p : List Nat) (e : Element) : Prop :=
  ∃ i, p = [i] ∧ ns[i]? = some (.element e)

/-- An element that is inside another node of the fragment (for the root fragment: "inside an
    element, a component, a block, a snippet block or a `svelte:boundary`",
    svelte-window.placement). -/
def NestedAt (ns : List Node) (p : List Nat) (e : Element) : Prop :=
  ∃ i n q, p = i :: q ∧ ns[i]? = some n ∧ SubAt (subFragments n) q e

theorem elemAt_iff {ns : List Node} {p : List Nat} {e : Element} :
    ElemAt ns p e ↔ OwnAt ns p e ∨ NestedAt ns p e := by
  constructor
  · intro h
    cases h with
    | here h => exact .inl ⟨_, rfl, h⟩
    | nested h1 h2 h3 => exact .inr ⟨_, _, _, rfl, h1, _, _, _, rfl, h2, h3⟩
  · rintro (⟨i, rfl, h⟩ | ⟨i, n, q, rfl, h1, k, fs, p, rfl, h2, h3⟩)
    · exact .here h
    · exact .nested h1 h2 h3

theorem ElemAt.pos_ne_nil {ns : List Node} {p : List Nat} {e : Element} (h : ElemAt ns p e) :
    p ≠ [] := by cases h <;> simp

/-- An element is inside another node exactly when its position is longer than 1. -/
theorem nestedAt_iff {ns : List Node} {p : List Nat} {e : Element} :
    NestedAt ns p e ↔ ElemAt ns p e ∧ 1 < p.length := by
  constructor
  · intro h
    refine ⟨elemAt_iff.mpr (.inr h), ?_⟩
    obtain ⟨i, n, q, rfl, _, k, fs, p, rfl, _, h3⟩ := h
    simp
  · rintro ⟨h, hl⟩
    rcases elemAt_iff.mp h with ⟨i, rfl, _⟩ | h
    · simp at hl
    · exact h

theorem ownAt_iff {ns : List Node} {p : List Nat} {e : Element} :
    OwnAt ns p e ↔ ElemAt ns p e ∧ p.length = 1 := by
  constructor
  · rintro ⟨i, rfl, h⟩; exact ⟨.here h, rfl⟩
  · rintro ⟨h, hl⟩
    rcases elemAt_iff.mp h with h | h
    · exact h
    · have := (nestedAt_iff.mp h).2; omega

/-- There is one element at a position. -/
theorem ElemAt.unique {ns : List Node} {p : List Nat} {e e' : Element} (h : ElemAt ns p e) :
    ElemAt ns p e' → e = e' := by
  induction h with
  | here h =>
    intro h'
    cases h' with
    | here h' => rw [h] at h'; cases h'; rfl
  | nested h1 h2 h3 ih =>
    intro h'
    cases h' with
    | nested h1' h2' h3' =>
      rw [h1] at h1'; cases h1'
      rw [h2] at h2'; cases h2'
      exact ih h3'

/-- The nodes that have nested fragments are the elements and the blocks (including snippet
    blocks): a misplaced element is inside one of them (svelte-window.placement). -/
theorem subFragments_ne_nil {n : Node} {fs : List Node} (h : fs ∈ subFragments n) :
    (∃ e, n = .element e) ∨ (∃ b, n = .ifBlock b) ∨ (∃ b, n = .eachBlock b) ∨
      (∃ b, n = .awaitBlock b) ∨ (∃ b, n = .keyBlock b) ∨ ∃ b, n = .snippetBlock b := by
  cases n <;> simp_all [subFragments]

/-! ## Lists with one entry for each position -/

/-- The list `l` has exactly one entry for each position `p` at which `M` has an element, and that
    element is the entry. -/
def Rep {ι : Type} (M : ι → Element → Prop) (l : List Element) : Prop :=
  ∃ P : List (ι × Element), P.map (·.2) = l ∧ (P.map (·.1)).Nodup ∧ ∀ p e, (p, e) ∈ P ↔ M p e

theorem Rep.nil {ι : Type} {M : ι → Element → Prop} (h : ∀ p e, ¬ M p e) : Rep M [] :=
  ⟨[], rfl, by simp, fun p e => by simp [h p e]⟩

theorem Rep.congr {ι : Type} {M M' : ι → Element → Prop} {l : List Element} (h : Rep M l)
    (hm : ∀ p e, M p e ↔ M' p e) : Rep M' l := by
  obtain ⟨P, h1, h2, h3⟩ := h
  exact ⟨P, h1, h2, fun p e => (h3 p e).trans (hm p e)⟩

theorem Rep.append {ι : Type} {M M' : ι → Element → Prop} {l l' : List Element} (h : Rep M l)
    (h' : Rep M' l') (hd : ∀ p e e', M p e → ¬ M' p e') :
    Rep (fun p e => M p e ∨ M' p e) (l ++ l') := by
  obtain ⟨P, rfl, h2, h3⟩ := h
  obtain ⟨P', rfl, h2', h3'⟩ := h'
  refine ⟨P ++ P', by simp, ?_, fun p e => by simp [h3, h3']⟩
  rw [List.map_append, List.nodup_append]
  refine ⟨h2, h2', ?_⟩
  intro a ha b hb hab
  subst hab
  obtain ⟨⟨p, e⟩, hp, rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨p', e'⟩, hp', h⟩ := List.mem_map.mp hb
  simp only at h
  subst h
  exact hd _ _ _ ((h3 _ _).mp hp) ((h3' _ _).mp hp')

theorem Rep.map {ι κ : Type} {M : ι → Element → Prop} {l : List Element} (h : Rep M l)
    (f : ι → κ) (hf : ∀ a b, f a = f b → a = b) : Rep (fun q e => ∃ p, q = f p ∧ M p e) l := by
  obtain ⟨P, rfl, h2, h3⟩ := h
  refine ⟨P.map (fun x => (f x.1, x.2)), by simp [Function.comp_def], ?_, ?_⟩
  · have : (P.map (fun x => (f x.1, x.2))).map (·.1) = (P.map (·.1)).map f := by
      simp [Function.comp_def]
    rw [this]
    exact List.Pairwise.map f (fun a b hab h => hab (hf a b h)) h2
  · intro q e
    simp only [List.mem_map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨p, e', hp, rfl, rfl⟩; exact ⟨p, rfl, (h3 _ _).mp hp⟩
    · rintro ⟨p, rfl, hp⟩; exact ⟨p, e, (h3 _ _).mpr hp, rfl, rfl⟩

theorem Rep.mem {ι : Type} {M : ι → Element → Prop} {l : List Element} (h : Rep M l)
    {e : Element} : e ∈ l ↔ ∃ p, M p e := by
  obtain ⟨P, rfl, _, h3⟩ := h
  simp only [List.mem_map, Prod.exists, h3]
  constructor
  · rintro ⟨p, e', h, rfl⟩; exact ⟨p, h⟩
  · rintro ⟨p, h⟩; exact ⟨p, e, h, rfl⟩

/-- The entries of `Rep` that satisfy a test, with their positions. -/
theorem Rep.filter {ι : Type} {M : ι → Element → Prop} {l : List Element} (h : Rep M l)
    (t : Element → Bool) : Rep (fun p e => M p e ∧ t e = true) (l.filter t) := by
  obtain ⟨P, rfl, h2, h3⟩ := h
  refine ⟨P.filter (fun x => t x.2), by rw [List.filter_map]; rfl, ?_, ?_⟩
  · exact h2.sublist (List.filter_sublist.map _)
  · intro p e; simp [h3]

/-- Two different positions give two entries: one of the two elements is not the first entry. -/
theorem Rep.two {ι : Type} {M : ι → Element → Prop} {l : List Element} (h : Rep M l) {p q : ι}
    {e e' : Element} (hp : M p e) (hq : M q e') (hne : p ≠ q) : e ∈ l.drop 1 ∨ e' ∈ l.drop 1 := by
  obtain ⟨P, rfl, h2, h3⟩ := h
  replace hp := (h3 _ _).mpr hp
  replace hq := (h3 _ _).mpr hq
  cases P with
  | nil => cases hp
  | cons a P =>
    simp only [List.map_cons, List.drop_succ_cons, List.drop_zero]
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases List.mem_cons.mp hq with h | hq
      · cases h; exact absurd rfl hne
      · exact .inr (List.mem_map.mpr ⟨_, hq, rfl⟩)
    · exact .inl (List.mem_map.mpr ⟨_, hp, rfl⟩)

/-- An entry after the first is an element at a position, and there is an element at another
    position. -/
theorem Rep.of_drop {ι : Type} {M : ι → Element → Prop} {l : List Element} (h : Rep M l)
    {e : Element} (he : e ∈ l.drop 1) : ∃ p q e', p ≠ q ∧ M p e ∧ M q e' := by
  obtain ⟨P, rfl, h2, h3⟩ := h
  cases P with
  | nil => cases he
  | cons a P =>
    simp only [List.map_cons, List.drop_succ_cons, List.drop_zero] at he
    obtain ⟨⟨p, e1⟩, hp, rfl⟩ := List.mem_map.mp he
    refine ⟨p, a.1, a.2, ?_, (h3 _ _).mp (List.mem_cons_of_mem _ hp),
      (h3 _ _).mp List.mem_cons_self⟩
    rintro rfl
    simp only [List.map_cons, List.nodup_cons] at h2
    exact h2.1 (List.mem_map.mpr ⟨_, hp, rfl⟩)

/-! ## The walk of the model -/

/-- The element nodes of a fragment, in order. -/
def ownElems (ns : List Node) : List Element :=
  ns.filterMap (fun | .element e => some e | _ => none)

/-- The element nodes of the fragments of a list of visits, as `Ctx.checkComponentWide` collects
    them. -/
def elemsOf (vs : List FragVisit) : List Element := vs.flatMap (fun v => ownElems v.nodes)

theorem elemsOf_append (a b : List FragVisit) : elemsOf (a ++ b) = elemsOf a ++ elemsOf b := by
  simp [elemsOf]

theorem elemsOf_cons (v : FragVisit) (vs : List FragVisit) :
    elemsOf (v :: vs) = ownElems v.nodes ++ elemsOf vs := by simp [elemsOf]

theorem mem_ownElems {ns : List Node} {e : Element} : e ∈ ownElems ns ↔ .element e ∈ ns := by
  simp only [ownElems, List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    split at h
    · cases h; exact hn
    · cases h
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_elemsOf {vs : List FragVisit} {e : Element} :
    e ∈ elemsOf vs ↔ ∃ v ∈ vs, .element e ∈ v.nodes := by
  simp [elemsOf, List.mem_flatMap, mem_ownElems]

/-- What the walk gives for a part of the template: one entry for each position, and no fragment
    that is marked as the root fragment. -/
def RepV (M : List Nat → Element → Prop) (vs : List FragVisit) : Prop :=
  Rep M (elemsOf vs) ∧ ∀ v ∈ vs, v.kind ≠ .root

theorem RepV.congr {M M' : List Nat → Element → Prop} {vs : List FragVisit} (h : RepV M vs)
    (hm : ∀ p e, M p e ↔ M' p e) : RepV M' vs := ⟨h.1.congr hm, h.2⟩

theorem repV_nil {M : List Nat → Element → Prop} (h : ∀ p e, ¬ M p e) : RepV M [] :=
  ⟨Rep.nil h, by simp⟩

theorem rep_own : ∀ ns : List Node, Rep (OwnAt ns) (ownElems ns)
  | [] => Rep.nil (by rintro p e ⟨i, -, h⟩; simp at h)
  | n :: ns => by
    have ih := (rep_own ns).map (List.map Nat.succ) (fun a b h => by
      exact List.map_inj_right (fun _ _ h => Nat.succ.inj h) |>.mp h)
    have tail : ∀ p e, (∃ q, p = List.map Nat.succ q ∧ OwnAt ns q e) ↔
        ∃ i, p = [i + 1] ∧ ns[i]? = some (.element e) := by
      intro p e
      constructor
      · rintro ⟨q, rfl, i, rfl, h⟩; exact ⟨i, rfl, h⟩
      · rintro ⟨i, rfl, h⟩; exact ⟨[i], rfl, i, rfl, h⟩
    replace ih := ih.congr tail
    have split : ∀ p e, OwnAt (n :: ns) p e ↔ (p = [0] ∧ n = .element e) ∨
        ∃ i, p = [i + 1] ∧ ns[i]? = some (.element e) := by
      intro p e
      constructor
      · rintro ⟨i, rfl, h⟩
        cases i with
        | zero => exact .inl ⟨rfl, by simpa using h⟩
        | succ i => exact .inr ⟨i, rfl, by simpa using h⟩
      · rintro (⟨rfl, rfl⟩ | ⟨i, rfl, h⟩)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨i + 1, rfl, by simpa using h⟩
    by_cases hn : ∃ e, n = .element e
    · obtain ⟨e, rfl⟩ := hn
      have h0 : Rep (fun p e' => p = [0] ∧ Node.element e = .element e') [e] :=
        ⟨[([0], e)], rfl, by simp, by simp [eq_comm]⟩
      exact (h0.append ih (by rintro p e e' ⟨rfl, _⟩ ⟨i, h, _⟩; simp at h)).congr
        (fun p e' => (split p e').symm)
    · have : ownElems (n :: ns) = ownElems ns := by
        cases n <;> first | rfl | exact absurd ⟨_, rfl⟩ hn
      rw [this]
      refine ih.congr (fun p e => ?_)
      rw [split]
      exact ⟨.inr, fun h => h.resolve_left (fun h => hn ⟨e, h.2⟩)⟩

/-- A fragment of a node: its own elements, and those nested in it. -/
theorem repV_single {ns : List Node} {hd : FragVisit} {vs : List FragVisit}
    (hn : hd.nodes = ns) (hk : hd.kind ≠ .root) (h : RepV (NestedAt ns) vs) :
    RepV (SubAt [ns]) (hd :: vs) := by
  subst hn
  constructor
  · rw [elemsOf_cons]
    have h' := (rep_own hd.nodes).append h.1 (by
      intro p e e' h1 h2
      have := (ownAt_iff.mp h1).2
      have := (nestedAt_iff.mp h2).2
      omega)
    refine (h'.map (List.cons 0) (fun a b h => by simpa using h)).congr (fun q e => ?_)
    simp only [← elemAt_iff]
    constructor
    · rintro ⟨p, rfl, h⟩; exact ⟨0, _, p, rfl, rfl, h⟩
    · rintro ⟨k, fs, p, rfl, h1, h2⟩
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1; exact ⟨p, rfl, h2⟩
      | succ k => simp at h1
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hk
    · exact h.2 v hv

theorem repV_sub_nil : RepV (SubAt []) [] := repV_nil (by rintro p e ⟨k, fs, p, -, h, -⟩; simp at h)

/-- The fragments of two parts of a node. -/
theorem repV_sub_append {a b : List (List Node)} {vs vs' : List FragVisit} (h : RepV (SubAt a) vs)
    (h' : RepV (SubAt b) vs') : RepV (SubAt (a ++ b)) (vs ++ vs') := by
  constructor
  · rw [elemsOf_append]
    let f : List Nat → List Nat := fun q => match q with | [] => [] | k :: p => (a.length + k) :: p
    have hf : ∀ x y, f x = f y → x = y := by
      intro x y h
      cases x <;> cases y <;> simp_all [f]
    refine (h.1.append (h'.1.map f hf) ?_).congr (fun q e => ?_)
    · rintro p e e' ⟨k, fs, p, rfl, h1, -⟩ ⟨q, h2, k', fs', p', rfl, -, -⟩
      have := (List.getElem?_eq_some_iff.mp h1).1
      simp only [f, List.cons.injEq] at h2
      omega
    · constructor
      · rintro (⟨k, fs, p, rfl, h1, h2⟩ | ⟨q, rfl, k, fs, p, rfl, h1, h2⟩)
        · exact ⟨k, fs, p, rfl, by
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1, h2⟩
        · exact ⟨a.length + k, fs, p, rfl, by
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact h1, h2⟩
      · rintro ⟨k, fs, p, rfl, h1, h2⟩
        by_cases hk : k < a.length
        · rw [List.getElem?_append_left hk] at h1
          exact .inl ⟨k, fs, p, rfl, h1, h2⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at h1
          refine .inr ⟨(k - a.length) :: p, ?_, _, fs, p, rfl, h1, h2⟩
          simp only [f, List.cons.injEq, and_true]
          omega
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.2 v hv
    · exact h'.2 v hv

/-- The first node of a list and the nodes after it. -/
theorem repV_nested_cons {n : Node} {ns : List Node} {vs vs' : List FragVisit}
    (h : RepV (SubAt (subFragments n)) vs) (h' : RepV (NestedAt ns) vs') :
    RepV (NestedAt (n :: ns)) (vs ++ vs') := by
  constructor
  · rw [elemsOf_append]
    let f : List Nat → List Nat := fun q => match q with | [] => [] | k :: p => (k + 1) :: p
    have hf : ∀ x y, f x = f y → x = y := by
      intro x y h
      cases x <;> cases y <;> simp_all [f]
    refine ((h.1.map (List.cons 0) (fun a b h => by simpa using h)).append (h'.1.map f hf) ?_).congr
      (fun q e => ?_)
    · rintro p e e' ⟨q, rfl, -⟩ ⟨q', h2, i, n', q'', rfl, -, -⟩
      simp [f] at h2
    · constructor
      · rintro (⟨q, rfl, h⟩ | ⟨q, rfl, i, n', q', rfl, h1, h2⟩)
        · exact ⟨0, n, q, rfl, rfl, h⟩
        · exact ⟨i + 1, n', q', rfl, by simpa using h1, h2⟩
      · rintro ⟨i, n', q, rfl, h1, h2⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
          subst h1; exact .inl ⟨q, rfl, h2⟩
        | succ i =>
          exact .inr ⟨i :: q, rfl, i, n', q, rfl, by simpa using h1, h2⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.2 v hv
    · exact h'.2 v hv

/-- **The walk meets every position below a fragment exactly once** (sec-fragments,
    scope.fragment). -/
theorem repV_visitNodes (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String)
    (ns : List Node) : RepV (NestedAt ns) (visitNodes st env anc ign pend ns) := by
  refine visitNodes.induct st
    (motive_1 := fun env anc ign n => RepV (SubAt (subFragments n)) (visitNode st env anc ign n))
    (motive_2 := fun env anc ign b => RepV (SubAt [b.body]) (visitSnippet st env anc ign b))
    (motive_3 := fun env anc ign pend ns => RepV (NestedAt ns) (visitNodes st env anc ign pend ns))
    (motive_4 := fun env anc ign b => RepV (SubAt [b.body]) (visitKey st env anc ign b))
    (motive_5 := fun env anc ign b =>
      RepV (SubAt (subFragments (.awaitBlock b))) (visitAwait st env anc ign b))
    (motive_6 := fun env anc ign form kind cl => kind ≠ .root →
      RepV (SubAt (cl.map (·.body)).toList) (visitClause st env anc ign form kind cl))
    (motive_7 := fun env anc ign p => RepV (SubAt p.toList) (visitPending st env anc ign p))
    (motive_8 := fun env anc ign b =>
      RepV (SubAt (subFragments (.eachBlock b))) (visitEach st env anc ign b))
    (motive_9 := fun env anc ign keyed size p =>
      RepV (SubAt p.toList) (visitEachElse st env anc ign keyed size p))
    (motive_10 := fun env anc ign b =>
      RepV (SubAt (subFragments (.ifBlock b))) (visitIf st env anc ign b))
    (motive_11 := fun env anc ign p => RepV (SubAt p.toList) (visitElse st env anc ign p))
    (motive_12 := fun env anc ign bs =>
      RepV (SubAt (bs.map (·.body))) (visitBranches st env anc ign bs))
    (motive_13 := fun env anc ign br => RepV (SubAt [br.body]) (visitBranch st env anc ign br))
    (motive_14 := fun env anc ign e => RepV (SubAt [e.children]) (visitElement st env anc ign e))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    env anc ign pend ns
  -- visitNode, one case per constructor that has fragments
  · intros; rename_i ih; simp only [visitNode]; exact ih
  · intros; rename_i ih; simp only [visitNode]; exact ih
  · intros; rename_i ih; simp only [visitNode]; exact ih
  · intros; rename_i ih; simp only [visitNode]; exact ih
  · intros; rename_i ih; simp only [visitNode]; exact ih
  · intros; rename_i ih; simp only [visitNode]; exact ih
  · intro t env anc ign h1 h2 h3 h4 h5 h6
    cases t <;> first
      | exact repV_sub_nil
      | simp_all
  -- visitElement
  · intros; rename_i ih
    simp only [visitElement]
    exact repV_single rfl (by simp) ih
  -- visitBranch
  · intros; rename_i ih
    simp only [visitBranch]
    exact repV_single rfl (by simp) ih
  -- visitIf
  · intro env anc ign branches alternate sp ih1 ih2
    simp only [visitIf]
    exact repV_sub_append ih1 ih2
  -- visitEach
  · intros; rename_i ih1 ih2
    simp only [visitEach]
    exact repV_sub_append (repV_single rfl (by simp) ih1) ih2
  -- visitAwait
  · intros; rename_i ih1 ih2 ih3
    simp only [visitAwait]
    exact repV_sub_append (repV_sub_append ih1 (ih2 (by simp))) (ih3 (by simp))
  -- visitKey
  · intros; rename_i ih
    simp only [visitKey]
    exact repV_single rfl (by simp) ih
  -- visitSnippet
  · intros; rename_i ih
    simp only [visitSnippet]
    exact repV_single rfl (by simp) ih
  -- visitNodes
  · intro env anc ign pend
    simp only [visitNodes]
    exact repV_nil (by rintro p e ⟨i, n, q, -, h, -⟩; simp at h)
  · intro env anc ign pend ns cm ih
    simp only [visitNodes]
    exact repV_nested_cons (n := .comment cm) (vs := []) repV_sub_nil ih
  · intro env anc ign pend ns t ih
    simp only [visitNodes]
    exact repV_nested_cons (n := .text t) (vs := []) repV_sub_nil ih
  · intro env anc ign pend n ns h1 h2 ih1 ih2
    have : visitNodes st env anc ign pend (n :: ns) =
        visitNode st env anc (ign ++ pend) n ++ visitNodes st env anc ign [] ns := by
      cases n with
      | comment cm => exact (h1 cm rfl).elim
      | text t => exact (h2 t rfl).elim
      | _ => simp only [visitNodes]
    rw [this]
    exact repV_nested_cons ih1 ih2
  -- visitBranches
  · intros; simp only [visitBranches]; exact repV_sub_nil
  · intro env anc ign br brs ih1 ih2
    simp only [visitBranches]
    exact repV_sub_append (a := [br.body]) ih1 ih2
  -- visitPending
  · intros; simp only [visitPending]; exact repV_sub_nil
  · intros; rename_i ih; simp only [visitPending]; exact repV_single rfl (by simp) ih
  -- visitEachElse
  · intros; simp only [visitEachElse]; exact repV_sub_nil
  · intros; rename_i ih; simp only [visitEachElse]; exact repV_single rfl (by simp) ih
  -- visitElse
  · intros; simp only [visitElse]; exact repV_sub_nil
  · intros; rename_i ih; simp only [visitElse]; exact repV_single rfl (by simp) ih
  -- visitClause
  · intros; simp only [visitClause]; exact repV_sub_nil
  · intros; rename_i ih hk; simp only [visitClause]; exact repV_single rfl hk ih

/-- **The walk meets every position of the template exactly once** (sec-fragments): the elements of
    the fragments of `fragVisits`, in its order, have one entry for each position of the
    template. -/
theorem rep_fragVisits (st : JsStatic) (c : Component) :
    Rep (ElemAt c.fragment) (elemsOf (fragVisits st c)) := by
  simp only [fragVisits, elemsOf_cons]
  refine ((rep_own c.fragment).append (repV_visitNodes st _ _ _ _ _).1 ?_).congr
    (fun p e => elemAt_iff.symm)
  intro p e e' h1 h2
  have := (ownAt_iff.mp h1).2
  have := (nestedAt_iff.mp h2).2
  omega

/-- **The visits that are not the root fragment hold exactly the nested elements**
    (svelte-window.placement). -/
theorem nested_iff_visit (st : JsStatic) (c : Component) (e : Element) :
    (∃ v ∈ fragVisits st c, v.kind ≠ .root ∧ .element e ∈ v.nodes) ↔
      ∃ p, ElemAt c.fragment p e ∧ 1 < p.length := by
  have h := repV_visitNodes st (rootEnv st c) [] [] [] c.fragment
  simp only [← nestedAt_iff, ← h.1.mem, mem_elemsOf, fragVisits, List.mem_cons]
  constructor
  · rintro ⟨v, rfl | hv, hk, he⟩
    · exact absurd rfl hk
    · exact ⟨v, hv, he⟩
  · rintro ⟨v, hv, he⟩; exact ⟨v, .inr hv, h.2 v hv, he⟩

end SvelteStatic.Pkg16SpecialElements01
