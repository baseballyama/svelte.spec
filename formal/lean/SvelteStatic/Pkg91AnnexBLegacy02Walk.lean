/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-02: the places of the nodes of a template,
  defined on its structure (sec-fragments), and the proof that the walk of the model (`fragVisits`)
  visits exactly these places.

  The rules of sec-slot-element-early-errors, sec-slot-attribute-early-errors,
  sec-legacy-svelte-fragment and sec-legacy-dynamic-components speak about the parent, the ancestors
  and the siblings of an element. A **place** is given by the list of the nodes around a fragment,
  innermost first, each with the nodes before it in its own fragment (`Step`). `FragAt c up ns`
  says that `ns` is a fragment of the template of `c` at the place `up`. It does not mention the walk.

  * `fragVisits_place`: every fragment of the walk is at a place, and the walk knows its ancestors,
    its parent and the `svelte-ignore` comments that apply to it.
  * `place_fragVisits`: the walk visits the fragment of every place.
-/
import SvelteStatic.Pkg16SpecialElements01Pos

namespace SvelteStatic.Pkg91AnnexBLegacy02

open SvelteCore
open SvelteStatic.Pkg16SpecialElements01 (subFragments)

/-! ## Places -/

/-- A node with the nodes before it in its fragment (sec-fragments). -/
structure Step where
  before : List Node
  node : Node

/-- `ns` is a fragment of the template of `c`: the root fragment, or a fragment nested directly in a
    node `n` of a fragment of the template. `up` lists the nodes that contain it, innermost first,
    each with its preceding siblings (sec-fragments, sec-blocks-syntax). -/
inductive FragAt (c : Component) : List Step → List Node → Prop
  | root : FragAt c [] c.fragment
  | nested {up : List Step} {l r ms : List Node} {n : Node} : FragAt c up (l ++ n :: r) →
      ms ∈ subFragments n → FragAt c (⟨l, n⟩ :: up) ms

/-- The element `e` occurs in the template of `c`, in the nodes `up` (innermost first), after the
    nodes `l` of its fragment (sec-fragments). -/
def Occurs (c : Component) (up : List Step) (l : List Node) (e : Element) : Prop :=
  ∃ r, FragAt c up (l ++ .element e :: r)

/-- The nodes that contain a fragment: its **parent** first, then the other ancestors
    (sec-slot-attribute-early-errors). -/
def nodesOf (up : List Step) : List Node := up.map (·.node)

/-- `FragIn up ns up' ms`: the fragment `ms` at the place `up'` is `ns` (at the place `up`) or nested
    in it. The same relation as `FragAt`, from the outside to the inside (`fragAt_iff`). -/
inductive FragIn : List Step → List Node → List Step → List Node → Prop
  | refl (up : List Step) (ns : List Node) : FragIn up ns up ns
  | step {up up' : List Step} {l r ms ks : List Node} {n : Node} : ms ∈ subFragments n →
      FragIn (⟨l, n⟩ :: up) ms up' ks → FragIn up (l ++ n :: r) up' ks

theorem FragIn.snoc {up up' : List Step} {ns l r ms : List Node} {n : Node}
    (h : FragIn up ns up' (l ++ n :: r)) (hm : ms ∈ subFragments n) :
    FragIn up ns (⟨l, n⟩ :: up') ms := by
  generalize hk : l ++ n :: r = ks at h
  induction h with
  | refl => subst hk; exact .step hm (.refl _ _)
  | step h1 _ ih => exact .step h1 (ih hk)

theorem fragAt_iff {c : Component} {up : List Step} {ns : List Node} :
    FragAt c up ns ↔ FragIn [] c.fragment up ns := by
  constructor
  · intro h
    induction h with
    | root => exact .refl _ _
    | nested _ hm ih => exact ih.snoc hm
  · intro h
    have key : ∀ {up ns up' ms}, FragIn up ns up' ms → FragAt c up ns → FragAt c up' ms := by
      intro up ns up' ms h
      induction h with
      | refl => exact id
      | step hm _ ih => exact fun h => ih (.nested h hm)
    exact key h .root

/-! ## `svelte-ignore` comments -/

/-- A comment or a text node: what may stand between a `svelte-ignore` comment and the node that it
    applies to (sec-svelte-ignore-scope). -/
def Trivia (n : Node) : Prop := (∃ c, n = .comment c) ∨ ∃ t, n = .text t

/-- `x` is the data of a `svelte-ignore` comment that applies to a node after the siblings `l`: only
    comments and text nodes stand between the comment and the node (sec-svelte-ignore-scope). -/
def IgnoreData (l : List Node) (x : String) : Prop :=
  ∃ a cm b, l = a ++ .comment cm :: b ∧ (∀ n ∈ b, Trivia n) ∧ isIgnoreComment cm.data = true ∧
    cm.data = x

theorem ignoreData_nil (x : String) : ¬ IgnoreData [] x := by
  rintro ⟨a, cm, b, h, _⟩; simp at h

theorem snoc_split {l a b : List Node} {n m : Node} (h : l ++ [n] = a ++ m :: b) :
    (b = [] ∧ a = l ∧ m = n) ∨ ∃ b', b = b' ++ [n] ∧ l = a ++ m :: b' := by
  rcases List.eq_nil_or_concat b with rfl | ⟨b', y, rfl⟩
  · have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact .inl ⟨rfl, this.1.symm, this.2.symm⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨h1, rfl⟩ := this
    exact .inr ⟨b', by simp, h1⟩

theorem ignoreData_comment (l : List Node) (cm : Comment) (x : String) :
    IgnoreData (l ++ [.comment cm]) x ↔
      IgnoreData l x ∨ isIgnoreComment cm.data = true ∧ cm.data = x := by
  constructor
  · rintro ⟨a, cm', b, h, h1, h2, h3⟩
    rcases snoc_split h with ⟨_, _, h4⟩ | ⟨b', rfl, rfl⟩
    · cases h4; exact .inr ⟨h2, h3⟩
    · exact .inl ⟨a, cm', b', rfl, fun n hn => h1 n (List.mem_append_left _ hn), h2, h3⟩
  · rintro (⟨a, cm', b, rfl, h1, h2, h3⟩ | ⟨h2, h3⟩)
    · refine ⟨a, cm', b ++ [.comment cm], by simp, ?_, h2, h3⟩
      intro n hn
      rcases List.mem_append.mp hn with hn | hn
      · exact h1 n hn
      · exact .inl ⟨cm, List.mem_singleton.mp hn⟩
    · exact ⟨l, cm, [], rfl, by simp, h2, h3⟩

theorem ignoreData_text (l : List Node) (t : Text) (x : String) :
    IgnoreData (l ++ [.text t]) x ↔ IgnoreData l x := by
  constructor
  · rintro ⟨a, cm', b, h, h1, h2, h3⟩
    rcases snoc_split h with ⟨_, _, h4⟩ | ⟨b', rfl, rfl⟩
    · cases h4
    · exact ⟨a, cm', b', rfl, fun n hn => h1 n (List.mem_append_left _ hn), h2, h3⟩
  · rintro ⟨a, cm', b, rfl, h1, h2, h3⟩
    refine ⟨a, cm', b ++ [.text t], by simp, ?_, h2, h3⟩
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact h1 n hn
    · exact .inr ⟨t, List.mem_singleton.mp hn⟩

theorem ignoreData_other (l : List Node) {n : Node} (hn : ¬ Trivia n) (x : String) :
    ¬ IgnoreData (l ++ [n]) x := by
  rintro ⟨a, cm', b, h, h1, _⟩
  rcases snoc_split h with ⟨_, _, h4⟩ | ⟨b', rfl, rfl⟩
  · exact hn (.inl ⟨cm', h4.symm⟩)
  · exact hn (h1 n (by simp))

/-- `Ctx.nodeIgnores` collects the comments that `IgnoreData` describes. -/
theorem own_ignores (l : List Node) (x : String) :
    x ∈ (l.reverse.takeWhile (fun | .comment _ | .text _ => true | _ => false)).filterMap
        (fun | .comment cm => if isIgnoreComment cm.data then some cm.data else none
             | _ => none) ↔ IgnoreData l x := by
  generalize hk : l.reverse = k
  induction k generalizing l with
  | nil =>
    obtain rfl := List.reverse_eq_nil_iff.mp hk
    simp [ignoreData_nil]
  | cons n k ih =>
    have hl : l = k.reverse ++ [n] := by rw [← List.reverse_reverse l, hk]; simp
    subst hl
    have ih := ih k.reverse (by simp)
    cases n with
    | comment cm =>
      rw [ignoreData_comment, ← ih, List.takeWhile_cons_of_pos (by rfl), List.filterMap_cons]
      by_cases hi : isIgnoreComment cm.data = true
      · simp only [hi, ↓reduceIte, List.mem_cons, true_and, eq_comm (a := x), or_comm]
      · simp only [hi, Bool.false_eq_true, ↓reduceIte, false_and, or_false]
    | text t =>
      rw [ignoreData_text, ← ih, List.takeWhile_cons_of_pos (by rfl), List.filterMap_cons]
    | _ =>
      rw [List.takeWhile_cons_of_neg (by simp)]
      simp only [List.filterMap_nil, List.not_mem_nil, false_iff]
      exact ignoreData_other _ (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h) _

/-! ## One step of the walk -/

/-- What the walk records about a node that contains a fragment (`Anc`). The nodes that have no
    nested fragments never contain one. -/
def ancOf : Node → Anc
  | .element e => .element e.form e.name (attrNames e.attributes)
  | .ifBlock _ => .block .if_
  | .eachBlock _ => .block .each
  | .awaitBlock _ => .block .await
  | .snippetBlock _ => .block .snippet
  | _ => .block .key

/-- What the kind of a fragment says about its parent `n`: the content of an element, the body of a
    snippet block, or another block clause (sec-fragments). -/
def KindOf : Node → FragKind → Prop
  | .element e, k => k = .children e.form e.name (hasSlotAttr e.attributes)
  | .snippetBlock _, k => k = .snippetBody
  | _, k => (∀ f n s, k ≠ .children f n s) ∧ k ≠ .snippetBody

/-- The fragments nested in a node, with their kinds and scopes, as the walk gives them. -/
def opened (st : JsStatic) : Node → List (FragKind × Frame × List Node)
  | .element e => [(.children e.form e.name (hasSlotAttr e.attributes),
      contentFrame st e.form e.attributes e.children, e.children)]
  | .ifBlock b =>
    b.branches.map (fun br => (.ifBranch, plainFrame st .fragment [] br.body, br.body)) ++
      b.alternate.toList.map (fun ns => (.ifElse, plainFrame st .fragment [] ns, ns))
  | .eachBlock b =>
    (.eachBody b.key.isSome (b.body.filter nodeSignificant).length, eachFrame st b, b.body) ::
      b.fallback.toList.map (fun ns =>
        (.eachElse b.key.isSome (b.body.filter nodeSignificant).length,
          plainFrame st .fragment [] ns, ns))
  | .awaitBlock b =>
    b.pending.toList.map (fun ns => (.awaitPending, plainFrame st .fragment [] ns, ns)) ++
      b.thenClause.toList.map (fun cl => (.awaitThen, awaitFrame st .thenValue cl, cl.body)) ++
      b.catchClause.toList.map (fun cl => (.awaitCatch, awaitFrame st .catchError cl, cl.body))
  | .keyBlock b => [(.keyBody, plainFrame st .fragment [] b.body, b.body)]
  | .snippetBlock b => [(.snippetBody, snippetFrame st b, b.body)]
  | _ => []

/-- The visit of one nested fragment, followed by the visits of the fragments nested in it. -/
def enter (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) (n : Node)
    (x : FragKind × Frame × List Node) : List FragVisit :=
  { kind := x.1, nodes := x.2.2, env := x.2.1 :: env, ancestors := ancOf n :: anc, ignores := ign } ::
    visitNodes st (x.2.1 :: env) (ancOf n :: anc) ign [] x.2.2

theorem opened_nodes (st : JsStatic) (n : Node) (ms : List Node) :
    ms ∈ subFragments n ↔ ∃ x ∈ opened st n, x.2.2 = ms := by
  have h : (opened st n).map (·.2.2) = subFragments n := by
    cases n with
    | ifBlock b => simp [opened, subFragments, Function.comp_def]
    | eachBlock b => simp [opened, subFragments, Function.comp_def]
    | awaitBlock b =>
      cases b with | mk a p t k sp => cases t <;> cases k <;> simp [opened, subFragments, Function.comp_def]
    | _ => simp [opened, subFragments]
  rw [← h, List.mem_map]

theorem opened_kind {st : JsStatic} {n : Node} {x : FragKind × Frame × List Node}
    (h : x ∈ opened st n) : KindOf n x.1 := by
  cases n <;> simp only [opened, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h
  case element => subst h; rfl
  case snippetBlock => subst h; rfl
  case keyBlock => subst h; exact ⟨by simp, by simp⟩
  case ifBlock =>
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨by simp, by simp⟩
  case eachBlock =>
    rcases h with rfl | ⟨_, _, rfl⟩ <;> exact ⟨by simp, by simp⟩
  case awaitBlock =>
    rcases h with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
      exact ⟨by simp, by simp⟩

theorem visitBranches_eq (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    ∀ bs : List IfBranch, visitBranches st env anc ign bs = bs.flatMap (visitBranch st env anc ign)
  | [] => by simp [visitBranches]
  | b :: bs => by simp [visitBranches, visitBranches_eq st env anc ign bs]

/-- The visit of a node is the visit of each of its nested fragments. -/
theorem visitNode_eq (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) (n : Node) :
    visitNode st env anc ign n = (opened st n).flatMap (enter st env anc ign n) := by
  cases n with
  | element e => obtain ⟨f, nm, ns, as, cs, en, sp⟩ := e; simp [visitNode, visitElement, opened, enter, ancOf]
  | ifBlock b =>
    obtain ⟨bs, alt, sp⟩ := b
    have h : visitBranch st env (Anc.block .if_ :: anc) ign = fun br =>
        enter st env anc ign (.ifBlock ⟨bs, alt, sp⟩)
          (.ifBranch, plainFrame st .fragment [] br.body, br.body) := by
      funext br; obtain ⟨t, body, s⟩ := br; simp [visitBranch, enter, ancOf]
    cases alt <;>
      simp [visitNode, visitIf, visitBranches_eq, h, opened, List.flatMap_append, List.flatMap_map,
        visitElse, enter, ancOf]
  | eachBlock b =>
    obtain ⟨a, b, c, d, e, fb, sp⟩ := b
    cases fb <;> simp [visitNode, visitEach, visitEachElse, opened, enter, ancOf]
  | awaitBlock b =>
    obtain ⟨a, p, t, k, sp⟩ := b
    rcases p with _ | p <;> rcases t with _ | ⟨_, _, _, _⟩ <;> rcases k with _ | ⟨_, _, _, _⟩ <;>
      simp [visitNode, visitAwait, visitPending, visitClause, opened, enter, ancOf]
  | keyBlock b => obtain ⟨a, b, sp⟩ := b; simp [visitNode, visitKey, opened, enter, ancOf]
  | snippetBlock b => obtain ⟨a, b, c, d, sp⟩ := b; simp [visitNode, visitSnippet, opened, enter, ancOf]
  | _ => simp [visitNode, opened]

/-- The ignored codes that the walk gives to a node: those of the fragment, and the comments before
    the node. -/
def IgnFor (ign : List String) (l : List Node) (ign' : List String) : Prop :=
  ∀ x, x ∈ ign' ↔ x ∈ ign ∨ IgnoreData l x

/-- The visit of a list of nodes, after the nodes `l`, is the visits of its nodes. -/
theorem visitNodes_spec (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    ∀ (ns l : List Node) (pend : List String), (∀ x, x ∈ pend ↔ IgnoreData l x) →
    (∀ v ∈ visitNodes st env anc ign pend ns, ∃ a n b ign', ns = a ++ n :: b ∧
      IgnFor ign (l ++ a) ign' ∧ v ∈ visitNode st env anc ign' n) ∧
    (∀ a n b, ns = a ++ n :: b → ∃ ign', IgnFor ign (l ++ a) ign' ∧
      ∀ v ∈ visitNode st env anc ign' n, v ∈ visitNodes st env anc ign pend ns) := by
  intro ns
  induction ns with
  | nil => intro l pend _; exact ⟨by simp [visitNodes], by simp⟩
  | cons m ns ih =>
    intro l pend hp
    -- the nodes after `m`
    have main : ∀ pend', (∀ x, x ∈ pend' ↔ IgnoreData (l ++ [m]) x) →
        visitNodes st env anc ign pend (m :: ns) =
          visitNode st env anc (ign ++ pend) m ++ visitNodes st env anc ign pend' ns →
        (∀ v ∈ visitNodes st env anc ign pend (m :: ns), ∃ a n b ign', m :: ns = a ++ n :: b ∧
          IgnFor ign (l ++ a) ign' ∧ v ∈ visitNode st env anc ign' n) ∧
        (∀ a n b, m :: ns = a ++ n :: b → ∃ ign', IgnFor ign (l ++ a) ign' ∧
          ∀ v ∈ visitNode st env anc ign' n, v ∈ visitNodes st env anc ign pend (m :: ns)) := by
      intro pend' hp' heq
      obtain ⟨ih1, ih2⟩ := ih _ _ hp'
      rw [heq]
      constructor
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact ⟨[], m, ns, ign ++ pend, rfl, by intro x; simp [hp], hv⟩
        · obtain ⟨a, n, b, i, rfl, hi, hv⟩ := ih1 v hv
          exact ⟨m :: a, n, b, i, rfl, by simpa using hi, hv⟩
      · intro a n b h
        cases a with
        | nil =>
          cases h
          exact ⟨ign ++ pend, by intro x; simp [hp], fun v hv => List.mem_append_left _ hv⟩
        | cons m' a =>
          cases h
          obtain ⟨i, hi, hv⟩ := ih2 a n b rfl
          exact ⟨i, by simpa using hi, fun v h => List.mem_append_right _ (hv v h)⟩
    by_cases hc : ∃ cm, m = .comment cm
    · obtain ⟨cm, rfl⟩ := hc
      refine main (if isIgnoreComment cm.data then pend ++ [cm.data] else pend) ?_ (by rw [visitNodes]; simp only [visitNode, List.nil_append])
      intro x
      rw [ignoreData_comment]
      split
      · rename_i h; simp [hp, h, eq_comm]
      · rename_i h; simp [hp, h]
    by_cases ht : ∃ t, m = .text t
    · obtain ⟨t, rfl⟩ := ht
      exact main pend (fun x => by rw [ignoreData_text, hp])
        (by rw [visitNodes]; simp only [visitNode, List.nil_append])
    have hm : ¬ Trivia m := fun h => h.elim hc ht
    refine main [] (fun x => by simp [ignoreData_other l hm]) ?_
    cases m <;> first
      | exact absurd ⟨_, rfl⟩ hc
      | exact absurd ⟨_, rfl⟩ ht
      | simp only [visitNodes]

/-! ## The walk visits exactly the places -/

/-- What the walk knows about the place `up` of the fragment that it visits as `v`: the ancestors,
    the parent, and the `svelte-ignore` comments that apply to a node around the fragment. -/
structure Knows (up : List Step) (v : FragVisit) : Prop where
  ancestors : v.ancestors = (nodesOf up).map ancOf
  parent : match nodesOf up with | [] => v.kind = .root | n :: _ => KindOf n v.kind
  ignores : ∀ x, x ∈ v.ignores ↔ ∃ s ∈ up, IgnoreData s.before x

theorem sub_lt {n : Node} {ms : List Node} (h : ms ∈ subFragments n) : sizeOf ms < sizeOf n := by
  cases n with
  | element e => cases e; simp only [subFragments, List.mem_singleton] at h; subst h; simp; omega
  | ifBlock b =>
    obtain ⟨bs, alt, sp⟩ := b
    simp only [subFragments, List.mem_append, List.mem_map, Option.mem_toList] at h
    rcases h with ⟨br, hb, rfl⟩ | h
    · have := List.sizeOf_lt_of_mem hb
      cases br; simp at this ⊢; omega
    · subst h; simp; omega
  | eachBlock b =>
    obtain ⟨a, b, c, d, e, fb, sp⟩ := b
    simp only [subFragments, List.mem_append, List.mem_singleton, Option.mem_toList] at h
    rcases h with rfl | h
    · simp; omega
    · subst h; simp; omega
  | awaitBlock b =>
    obtain ⟨a, p, t, k, sp⟩ := b
    simp only [subFragments, List.mem_append, Option.mem_toList,
      Option.map_eq_some_iff] at h
    rcases h with (h | ⟨cl, h, rfl⟩) | ⟨cl, h, rfl⟩ <;> subst h <;> (try cases cl) <;> simp <;> omega
  | keyBlock b => cases b; simp only [subFragments, List.mem_singleton] at h; subst h; simp; omega
  | snippetBlock b => cases b; simp only [subFragments, List.mem_singleton] at h; subst h; simp; omega
  | _ => simp [subFragments] at h

theorem knows_step {up : List Step} {l : List Node} {n : Node} {k : FragKind} {env : Env}
    {ms : List Node} {ign ign' : List String} (hi : ∀ x, x ∈ ign ↔ ∃ s ∈ up, IgnoreData s.before x)
    (hi' : IgnFor ign l ign') (hk : KindOf n k) :
    Knows (⟨l, n⟩ :: up) { kind := k, nodes := ms, env, ancestors := ancOf n :: (nodesOf up).map ancOf, ignores := ign' } where
  ancestors := rfl
  parent := hk
  ignores x := by rw [hi' x, hi x]; simp [or_comm]

/-- Every fragment that the walk visits below a fragment is nested in it. -/
theorem visit_place (st : JsStatic) (N : Nat) : ∀ (ns : List Node), sizeOf ns < N →
    ∀ (env : Env) (up : List Step) (ign : List String),
    (∀ x, x ∈ ign ↔ ∃ s ∈ up, IgnoreData s.before x) →
    ∀ v ∈ visitNodes st env ((nodesOf up).map ancOf) ign [] ns,
      ∃ up', FragIn up ns up' v.nodes ∧ Knows up' v := by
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
    · exact ⟨_, .step hm (.refl _ _), hk⟩
    · have h1 := sub_lt hm
      have h2 : sizeOf n < sizeOf (a ++ n :: b) := List.sizeOf_lt_of_mem (by simp)
      obtain ⟨up', h, h'⟩ := ih ms (by omega) (fr :: env) (⟨a, n⟩ :: up) ign' hk.ignores v hv
      exact ⟨up', .step hm h, h'⟩

/-- Every fragment nested in a fragment is visited by the walk of it. -/
theorem place_visit (st : JsStatic) {up up' : List Step} {ns ms : List Node}
    (h : FragIn up ns up' ms) : ∀ (env : Env) (ign : List String),
    (∀ x, x ∈ ign ↔ ∃ s ∈ up, IgnoreData s.before x) →
    (up' = up ∧ ms = ns) ∨ ∃ v ∈ visitNodes st env ((nodesOf up).map ancOf) ign [] ns,
      v.nodes = ms ∧ Knows up' v := by
  induction h with
  | refl => intros; exact .inl ⟨rfl, rfl⟩
  | @step up up' l r ks js n hm _ ih =>
    intro env ign hi
    obtain ⟨ign', hi', hsub⟩ := (visitNodes_spec st env ((nodesOf up).map ancOf) ign (l ++ n :: r) [] []
      (fun x => by simp [ignoreData_nil])).2 l n r rfl
    obtain ⟨⟨k, fr, ms'⟩, hx, rfl⟩ := (opened_nodes st n ks).mp hm
    have hk := knows_step (l := l) (env := fr :: env) (ms := ms') hi hi' (opened_kind hx)
    have hin : ∀ v ∈ enter st env ((nodesOf up).map ancOf) ign' n (k, fr, ms'),
        v ∈ visitNodes st env ((nodesOf up).map ancOf) ign [] (l ++ n :: r) := fun v hv =>
      hsub v (by rw [visitNode_eq]; exact List.mem_flatMap.mpr ⟨_, hx, hv⟩)
    rcases ih (fr :: env) ign' hk.ignores with ⟨rfl, rfl⟩ | ⟨v, hv, h⟩
    · exact .inr ⟨_, hin _ List.mem_cons_self, rfl, hk⟩
    · exact .inr ⟨v, hin _ (List.mem_cons_of_mem _ hv), h⟩

/-- Every fragment that the walk visits is a fragment of the template, at a place that the walk
    knows (sec-fragments). -/
theorem fragVisits_place {st : JsStatic} {c : Component} {v : FragVisit} (h : v ∈ fragVisits st c) :
    ∃ up, FragAt c up v.nodes ∧ Knows up v := by
  simp only [fragVisits, List.mem_cons] at h
  rcases h with rfl | h
  · exact ⟨[], .root, rfl, rfl, by simp⟩
  · obtain ⟨up, h1, h2⟩ := visit_place st _ _ (Nat.lt_succ_self _) _ [] [] (by simp) v h
    exact ⟨up, fragAt_iff.mpr h1, h2⟩

/-- The walk visits every fragment of the template (sec-fragments). -/
theorem place_fragVisits (st : JsStatic) {c : Component} {up : List Step} {ns : List Node}
    (h : FragAt c up ns) : ∃ v ∈ fragVisits st c, v.nodes = ns ∧ Knows up v := by
  simp only [fragVisits]
  rcases place_visit st (fragAt_iff.mp h) (rootEnv st c) [] (by simp) with ⟨rfl, rfl⟩ | ⟨v, hv, h⟩
  · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, by simp⟩
  · exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

end SvelteStatic.Pkg91AnnexBLegacy02
