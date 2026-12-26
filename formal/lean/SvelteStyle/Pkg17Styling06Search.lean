/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: what the searches of
  `Pkg17Styling06Template.lean` find. `Below` says which nodes a template has; `Up` which elements are
  ancestors of a node, through blocks, components and render sites (sec-ancestorelements); `Found` and
  `Beyond` which nodes the search for siblings finds inside and around a node
  (sec-possibleelementsiblings). Each is a set of rules without the parameter `seen`, and the theorems
  say that the functions find exactly these nodes (`elements_iff`, `ancestors_iff`, `siblings_iff`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Template

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle

/-! ## The nodes of a template -/

/-- The nodes in a node `n0` with the path `c0` (sec-css-analysis-template): the node itself, and every
    node of every fragment of a node inside it, whatever kind of node owns the fragment. -/
inductive Below (n0 : Node) (c0 : List Fr) : At → Prop where
  | self : Below n0 c0 ⟨n0, c0⟩
  | kid {o m : Node} {c : List Fr} {i j : Nat} {ns : List Node} : Below n0 c0 ⟨o, c⟩ →
      o.frags[i]? = some (some ns) → ns[j]? = some m → Below n0 c0 ⟨m, ⟨o, i, j⟩ :: c⟩

theorem Below.trans {n0 n1 : Node} {c0 c1 : List Fr} {a : At} (h : Below n1 c1 a) (h0 : Below n0 c0 ⟨n1, c1⟩) :
    Below n0 c0 a := by
  induction h with
  | self => exact h0
  | kid _ h1 h2 ih => exact .kid ih h1 h2

theorem nodeAll_eq (c : List Fr) (n : Node) : nodeAll c n = ⟨n, c⟩ :: fragsAll n c 0 n.frags := by
  cases n <;> simp [nodeAll, Node.frags, fragsAll, optAll]

theorem kid_size {n m : Node} {i j : Nat} {ns : List Node} (h1 : n.frags[i]? = some (some ns)) (h2 : ns[j]? = some m) :
    sizeOf m < sizeOf n := by
  have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? h2)
  have hf := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1)
  cases n with
  | cond _ fs => simp only [Node.frags] at hf; simp at hf ⊢; omega
  | each _ b a =>
    have := List.mem_of_getElem? h1
    simp only [Node.frags, List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at this
    rcases this with h | h <;> subst h <;> simp <;> omega
  | text => simp [Node.frags] at h1
  | _ =>
    have := List.mem_of_getElem? h1
    simp only [Node.frags, List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at this
    subst this; simp; omega

theorem listAll_mem (o : Node) (fi : Nat) (c : List Fr) (a : At) : ∀ (ms : List Node) (j : Nat), a ∈ listAll o fi c j ms →
    ∃ k m, ms[k]? = some m ∧ a ∈ nodeAll (⟨o, fi, j + k⟩ :: c) m
  | [], _, h => by simp [listAll] at h
  | x :: ms, j, h => by
    rw [listAll, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, x, rfl, h⟩
    · obtain ⟨k, m, h1, h2⟩ := listAll_mem o fi c a ms (j + 1) h
      exact ⟨k + 1, m, by simpa using h1, by rwa [show j + 1 + k = j + (k + 1) by omega] at h2⟩

theorem fragsAll_mem (n : Node) (c : List Fr) (a : At) : ∀ (fs : List (Option (List Node))) (i : Nat), a ∈ fragsAll n c i fs →
    ∃ k f, fs[k]? = some (some f) ∧ a ∈ listAll n (i + k) c 0 f
  | [], _, h => by simp [fragsAll] at h
  | x :: fs, i, h => by
    rw [fragsAll, List.mem_append] at h
    rcases h with h | h
    · cases x with
      | none => simp [optAll] at h
      | some f => exact ⟨0, f, rfl, by simpa [optAll] using h⟩
    · obtain ⟨k, m, h1, h2⟩ := fragsAll_mem n c a fs (i + 1) h
      exact ⟨k + 1, m, by simpa using h1, by rwa [show i + 1 + k = i + (k + 1) by omega] at h2⟩

theorem nodeAll_below (n : Node) (c : List Fr) (a : At) (h : a ∈ nodeAll c n) : Below n c a := by
  rw [nodeAll_eq, List.mem_cons] at h
  rcases h with rfl | h
  · exact .self
  · obtain ⟨i, ns, h1, h⟩ := fragsAll_mem n c a _ _ h
    obtain ⟨j, m, h2, h⟩ := listAll_mem n _ c a _ _ h
    have := kid_size h1 h2
    simp only [Nat.zero_add] at h
    exact (nodeAll_below m _ a h).trans (.kid .self h1 h2)
termination_by sizeOf n

theorem listAll_get (o : Node) (fi : Nat) (c : List Fr) (m : Node) (a : At) : ∀ (ms : List Node) (j k : Nat),
    ms[k]? = some m → a ∈ nodeAll (⟨o, fi, j + k⟩ :: c) m → a ∈ listAll o fi c j ms
  | [], _, _, h, _ => by simp at h
  | x :: ms, j, 0, h, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; rw [listAll]; exact List.mem_append_left _ (by simpa using ha)
  | x :: ms, j, k + 1, h, ha => by
    rw [listAll]
    exact List.mem_append_right _ (listAll_get o fi c m a ms (j + 1) k (by simpa using h) (by rwa [show j + 1 + k = j + (k + 1) by omega]))

theorem fragsAll_get (n : Node) (c : List Fr) (f : List Node) (a : At) : ∀ (fs : List (Option (List Node))) (i k : Nat),
    fs[k]? = some (some f) → a ∈ listAll n (i + k) c 0 f → a ∈ fragsAll n c i fs
  | [], _, _, h, _ => by simp at h
  | x :: fs, i, 0, h, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; rw [fragsAll, optAll]; exact List.mem_append_left _ (by simpa using ha)
  | x :: fs, i, k + 1, h, ha => by
    rw [fragsAll]
    exact List.mem_append_right _ (fragsAll_get n c f a fs (i + 1) k (by simpa using h) (by rwa [show i + 1 + k = i + (k + 1) by omega]))

/-- A child of a node, with its path. -/
theorem nodeAll_kid (n : Node) (c : List Fr) {i j : Nat} {ns : List Node} {m : Node} (h1 : n.frags[i]? = some (some ns))
    (h2 : ns[j]? = some m) {a : At} (ha : a ∈ nodeAll (⟨n, i, j⟩ :: c) m) : a ∈ nodeAll c n := by
  rw [nodeAll_eq]
  exact List.mem_cons_of_mem _ (fragsAll_get n c ns a _ 0 i h1 (by
    simpa using listAll_get n i c m a ns 0 j h2 (by simpa using ha)))

theorem below_nodeAll {n0 : Node} {c0 : List Fr} {a : At} (h : Below n0 c0 a) :
    ∀ b ∈ nodeAll a.ctx a.node, b ∈ nodeAll c0 n0 := by
  induction h with
  | self => exact fun _ h => h
  | kid _ h1 h2 ih => exact fun b hb => ih b (nodeAll_kid _ _ h1 h2 hb)

theorem nodeAll_iff (n : Node) (c : List Fr) (a : At) : a ∈ nodeAll c n ↔ Below n c a :=
  ⟨nodeAll_below n c a, fun h => below_nodeAll h a (by rw [nodeAll_eq]; exact List.mem_cons_self)⟩

/-- The node is a node of the template `t` (or its root fragment), with its path
    (sec-css-analysis-template). -/
def InT (t : List Node) (a : At) : Prop := Below (.root t) [] a

theorem allNodes_iff (t : List Node) (a : At) : a ∈ allNodes t ↔ InT t a := nodeAll_iff _ _ _

/-- **The analyzed elements** (sec-css-analysis-template) are exactly the regular elements and
    `svelte:element` nodes at any position of the template: in the fragments of any node, a snippet
    block, a component or a `svelte:head` like any other. -/
theorem elements_iff (t : List Node) (a : At) : a ∈ elements t ↔ InT t a ∧ a.node.isElement = true := by
  unfold elements; rw [List.mem_filter, allNodes_iff]

theorem subjects_iff (t : List Node) (a : At) :
    a ∈ subjects t ↔ InT t a ∧ a.node.isElement = true ∧ inHead a.ctx = false := by
  unfold subjects; rw [List.mem_filter, elements_iff]; simp [and_assoc]

/-- The node that owns a level of the path of a node of the template is one too, with the rest of the
    path. -/
theorem InT.owner {t : List Node} {n : Node} {f : Fr} {rest : List Fr} (h : InT t ⟨n, f :: rest⟩) :
    InT t ⟨f.owner, rest⟩ ∧ ∃ ns, f.owner.frags[f.fi]? = some (some ns) ∧ ns[f.idx]? = some n := by
  unfold InT at h
  generalize ha : (⟨n, f :: rest⟩ : At) = a at h
  cases h with
  | self => simp at ha
  | kid h h1 h2 =>
    simp only [At.mk.injEq, List.cons.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    exact ⟨h, _, h1, h2⟩

theorem frag_of {n : Node} {i : Nat} {ns : List Node} (h : n.frags[i]? = some (some ns)) : n.frag i = ns := by
  simp [Node.frag, h]

/-! ## Visiting snippets once -/

/-- The places that are reached from `l` (sec-ancestorelements: the calls with a new `seen`). -/
inductive Reach (ids : List Key) (step : Key → List Hit) (l : List Key) : Key → Prop where
  | start {k : Key} : k ∈ l → k ∈ ids → Reach ids step l k
  | go {k k' : Key} : Reach ids step l k → k' ∈ gos (step k) → k' ∈ ids → Reach ids step l k'

theorem Reach.mem {ids : List Key} {step : Key → List Hit} {l : List Key} {k : Key} (h : Reach ids step l k) : k ∈ ids := by
  cases h <;> assumption

theorem Reach.lift {ids : List Key} {step : Key → List Hit} {l l' : List Key} {k : Key} (h : Reach ids step l k)
    (hl : ∀ x ∈ l, x ∈ ids → Reach ids step l' x) : Reach ids step l' k := by
  induction h with
  | start h1 h2 => exact hl _ h1 h2
  | go _ h1 h2 ih => exact .go ih h1 h2

theorem closure_sound (ids : List Key) (step : Key → List Hit) (todo seen : List Key) (h : Hit) :
    h ∈ closure ids step todo seen → ∃ k, Reach ids step todo k ∧ h ∈ step k := by
  induction todo, seen using closure.induct ids step with
  | case1 seen => intro hh; rw [closure] at hh; simp at hh
  | case2 seen k ks hk ih =>
    intro hh; rw [closure] at hh; simp only [hk, ↓reduceDIte] at hh
    obtain ⟨k', h1, h2⟩ := ih hh
    exact ⟨k', h1.lift fun x hx hi => .start (List.mem_cons_of_mem _ hx) hi, h2⟩
  | case3 seen k ks hk hi ih =>
    intro hh; rw [closure] at hh; simp only [hk, hi] at hh
    replace hh := List.mem_append.mp hh
    have hi' : k ∈ ids := List.contains_iff_mem.mp hi
    have hself : Reach ids step (k :: ks) k := .start List.mem_cons_self hi'
    rcases hh with hh | hh
    · exact ⟨k, hself, hh⟩
    · obtain ⟨k', h1, h2⟩ := ih hh
      refine ⟨k', h1.lift fun x hx hxi => ?_, h2⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact .go hself hx hxi
      · exact .start (List.mem_cons_of_mem _ hx) hxi
  | case4 seen k ks hk hi ih =>
    intro hh; rw [closure] at hh; simp only [hk, hi] at hh
    obtain ⟨k', h1, h2⟩ := ih hh
    exact ⟨k', h1.lift fun x hx hi => .start (List.mem_cons_of_mem _ hx) hi, h2⟩

theorem closure_complete (ids : List Key) (step : Key → List Hit) (todo seen : List Key) :
    (∀ s ∈ seen, ∀ s' ∈ gos (step s), s' ∈ ids → s' ∈ seen ∨ s' ∈ todo) →
    ∀ k, Reach ids step (todo ++ seen) k → k ∈ seen ∨ ∀ h ∈ step k, h ∈ closure ids step todo seen := by
  induction todo, seen using closure.induct ids step with
  | case1 seen =>
    intro H k hk
    left
    induction hk with
    | start h _ => simpa using h
    | go _ h1 h2 ih => simpa using H _ ih _ h1 h2
  | case2 seen k ks hk ih =>
    intro H k' hk'
    have hk0 : k ∈ seen := List.contains_iff_mem.mp hk
    rw [closure]; simp only [hk, ↓reduceDIte]
    refine ih (fun s hs s' h1 h2 => ?_) k' (hk'.lift fun x hx hi => ?_)
    · rcases H s hs s' h1 h2 with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl hk0
        · exact .inr h
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .start (List.mem_append_right _ hk0) hi
        · exact .start (List.mem_append_left _ hx) hi
      · exact .start (List.mem_append_right _ hx) hi
  | case3 seen k ks hk hi ih =>
    intro H k' hk'
    rw [closure]; simp only [hk, hi]
    have := ih (fun s hs s' h1 h2 => ?_) k' (hk'.lift fun x hx hxi => ?_)
    · rcases this with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr fun h hh => List.mem_append_left _ hh
        · exact .inl h
      · exact .inr fun x hx => List.mem_append_right _ (h x hx)
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact .inr (List.mem_append_left _ h1)
      · rcases H s hs s' h1 h2 with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl List.mem_cons_self
          · exact .inr (List.mem_append_right _ h)
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .start (List.mem_append_right _ List.mem_cons_self) hxi
        · exact .start (List.mem_append_left _ (List.mem_append_right _ hx)) hxi
      · exact .start (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hxi
  | case4 seen k ks hk hi ih =>
    intro H k' hk'
    rw [closure]; simp only [hk, hi]
    have hn : k ∉ ids := fun h => hi (List.contains_iff_mem.mpr h)
    refine ih (fun s hs s' h1 h2 => ?_) k' (hk'.lift fun x hx hxi => ?_)
    · rcases H s hs s' h1 h2 with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd h2 hn
        · exact .inr h
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hxi hn
        · exact .start (List.mem_append_left _ hx) hxi
      · exact .start (List.mem_append_right _ hx) hxi

/-- `closure` gives the hits of exactly the places that are reached: visiting each place once loses
    nothing, whatever snippets render each other or themselves (the parameter `seen` of
    sec-ancestorelements and sec-possibleelementsiblings). -/
theorem closure_iff (ids : List Key) (step : Key → List Hit) (l : List Key) (h : Hit) :
    h ∈ closure ids step l [] ↔ ∃ k, Reach ids step l k ∧ h ∈ step k := by
  refine ⟨closure_sound ids step l [] h, fun ⟨k, hk, hh⟩ => ?_⟩
  rcases closure_complete ids step l [] (by simp) k (by simpa using hk) with h1 | h1
  · simp at h1
  · exact h1 h hh

/-- The hit is the result `x`: an element, or a node with unknown content (`none`)
    (sec-possibleelementsiblings). -/
def Hit.Is (h : Hit) (x : Option At) : Prop :=
  match h with
  | .el e => x = some e
  | .unk => x = none
  | .go _ => False

theorem mem_outs (l : List Hit) (x : Option At) : x ∈ outs l ↔ ∃ h ∈ l, h.Is x := by
  unfold outs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨h, hl, hx⟩
    refine ⟨h, hl, ?_⟩
    cases h <;> simp at hx <;> simp [Hit.Is, hx]
  · rintro ⟨h, hl, hx⟩
    refine ⟨h, hl, ?_⟩
    cases h <;> simp [Hit.Is] at hx <;> simp [hx]

theorem mem_gos (l : List Hit) (k : Key) : k ∈ gos l ↔ Hit.go k ∈ l := by
  unfold gos
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨h, hl, hx⟩; cases h <;> simp at hx; subst hx; exact hl
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_follow (t : List Node) (step : Key → List Hit) (l : List Hit) (x : Option At) :
    x ∈ follow t step l ↔ (∃ h ∈ l, h.Is x) ∨ ∃ k, Reach (keys t) step (gos l) k ∧ ∃ h ∈ step k, h.Is x := by
  unfold follow
  rw [mem_outs]
  constructor
  · rintro ⟨h, hl, hx⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact .inl ⟨h, hl, hx⟩
    · obtain ⟨k, h1, h2⟩ := (closure_iff _ _ _ _).mp hl
      exact .inr ⟨k, h1, h, h2, hx⟩
  · rintro (⟨h, hl, hx⟩ | ⟨k, h1, h, h2, hx⟩)
    · exact ⟨h, List.mem_append_left _ hl, hx⟩
    · exact ⟨h, List.mem_append_right _ ((closure_iff _ _ _ _).mpr ⟨k, h1, h2⟩), hx⟩

theorem mem_decls (t : List Node) (s : Nat) (a : At) :
    a ∈ decls t s ↔ InT t a ∧ ∃ nm k, a.node = .snippet s nm k := by
  unfold decls
  rw [List.mem_filter, allNodes_iff]
  refine and_congr_right fun _ => ?_
  cases h : a.node <;> simp [Node.isSnip]

theorem mem_sites (t : List Node) (s : Nat) (a : At) : a ∈ sites t s ↔ InT t a ∧ s ∈ mayRender t a.node := by
  unfold sites; rw [List.mem_filter, allNodes_iff]; simp

theorem snip_ids {t : List Node} {s : Nat} {nm : String} {k : List Node} {c : List Fr} (h : InT t ⟨.snippet s nm k, c⟩) :
    s ∈ snippetIds t := by
  unfold snippetIds
  exact List.mem_filterMap.mpr ⟨_, (allNodes_iff t _).mpr h, rfl⟩

theorem mem_keys (t : List Node) (s : Nat) (h : s ∈ snippetIds t) : Key.body s ∈ keys t ∧ Key.outer s ∈ keys t := by
  unfold keys
  constructor <;> exact List.mem_flatMap.mpr ⟨s, h, by simp⟩

/-! ## AncestorElements -/

/-- The node looks through: it is neither an element nor a snippet block (sec-ancestorelements). -/
def Node.through : Node → Bool
  | .el .. | .dyn .. | .snippet .. => false
  | _ => true

/-- The element `p` is an ancestor of a node with the path `c` (sec-ancestorelements,
    css.analysis.descendant), and the nearest one on its way if `adj`: the element that owns the
    innermost level; an ancestor of that element; an ancestor of the block, component or other node that
    owns the level; or an ancestor of a render site of the snippet block that owns the level. -/
inductive Up (t : List Node) (adj : Bool) : List Fr → At → Prop where
  | here {f : Fr} {rest : List Fr} : f.owner.isElement = true → Up t adj (f :: rest) ⟨f.owner, rest⟩
  | past {f : Fr} {rest : List Fr} {p : At} : f.owner.isElement = true → adj = false → Up t adj rest p →
      Up t adj (f :: rest) p
  | through {f : Fr} {rest : List Fr} {p : At} : f.owner.through = true → Up t adj rest p → Up t adj (f :: rest) p
  | site {f : Fr} {rest : List Fr} {p a : At} {s : Nat} {nm : String} {k : List Node} : f.owner = .snippet s nm k →
      a ∈ sites t s → Up t adj a.ctx p → Up t adj (f :: rest) p

theorem up_sound (t : List Node) (adj : Bool) : ∀ (c : List Fr) (h : Hit), h ∈ up adj c →
    (∀ p, h.Is (some p) → Up t adj c p) ∧ ¬ h.Is none ∧
    ∀ k, h = .go k → ∃ s, k = .outer s ∧ ∀ a ∈ sites t s, ∀ p, Up t adj a.ctx p → Up t adj c p
  | [], h, hh => by simp [up] at hh
  | f :: rest, h, hh => by
    have ih := up_sound t adj rest h
    have thr : f.owner.through = true → h ∈ up adj rest → (∀ p, h.Is (some p) → Up t adj (f :: rest) p) ∧ ¬ h.Is none ∧
        ∀ k, h = .go k → ∃ s, k = .outer s ∧ ∀ a ∈ sites t s, ∀ p, Up t adj a.ctx p → Up t adj (f :: rest) p := by
      intro h1 h2
      obtain ⟨i1, i2, i3⟩ := ih h2
      refine ⟨fun p hp => .through h1 (i1 p hp), i2, fun k hk => ?_⟩
      obtain ⟨s, h3, h4⟩ := i3 k hk
      exact ⟨s, h3, fun a ha p hp => .through h1 (h4 a ha p hp)⟩
    have elc : f.owner.isElement = true → h ∈ Hit.el ⟨f.owner, rest⟩ :: (if adj then [] else up adj rest) →
        (∀ p, h.Is (some p) → Up t adj (f :: rest) p) ∧ ¬ h.Is none ∧
        ∀ k, h = .go k → ∃ s, k = .outer s ∧ ∀ a ∈ sites t s, ∀ p, Up t adj a.ctx p → Up t adj (f :: rest) p := by
      intro h1 h2
      rcases List.mem_cons.mp h2 with rfl | h2
      · refine ⟨fun p hp => ?_, by simp [Hit.Is], by simp⟩
        simp only [Hit.Is, Option.some.injEq] at hp
        subst hp; exact .here h1
      · cases adj with
        | true => simp at h2
        | false =>
          obtain ⟨i1, i2, i3⟩ := ih (by simpa using h2)
          refine ⟨fun p hp => .past h1 rfl (i1 p hp), i2, fun k hk => ?_⟩
          obtain ⟨s, h3, h4⟩ := i3 k hk
          exact ⟨s, h3, fun a ha p hp => .past h1 rfl (h4 a ha p hp)⟩
    rw [up] at hh
    cases ho : f.owner with
    | snippet s nm k =>
      simp only [ho, List.mem_singleton] at hh
      subst hh
      refine ⟨by simp [Hit.Is], by simp [Hit.Is], fun k' hk => ?_⟩
      simp only [Hit.go.injEq] at hk
      exact ⟨s, hk.symm, fun a ha p hp => .site ho ha hp⟩
    | el i tg as k => simp only [ho] at hh; exact elc (by rw [ho]; rfl) (by rw [ho]; exact hh)
    | dyn i as k => simp only [ho] at hh; exact elc (by rw [ho]; rfl) (by rw [ho]; exact hh)
    | _ => simp only [ho] at hh; exact thr (by rw [ho]; rfl) hh

theorem up_complete {t : List Node} {adj : Bool} {c : List Fr} {p : At} (h : Up t adj c p) :
    ∀ (n : Node), InT t ⟨n, c⟩ → ∀ l0, (∀ k ∈ gos (up adj c), k ∈ keys t → Reach (keys t) (upStep t adj) l0 k) →
      Hit.el p ∈ up adj c ∨ ∃ k, Reach (keys t) (upStep t adj) l0 k ∧ Hit.el p ∈ upStep t adj k := by
  induction h with
  | @here f rest h =>
    intro n hn l0 _
    left
    rw [up]
    cases ho : f.owner <;> simp [ho, Node.isElement] at h ⊢
  | @past f rest p h hadj _ ih =>
    intro n hn l0 hl
    have hup : up adj (f :: rest) = .el ⟨f.owner, rest⟩ :: up adj rest := by
      rw [up]; cases ho : f.owner <;> simp [ho, Node.isElement] at h ⊢ <;> simp [hadj]
    rw [hup] at hl ⊢
    rcases ih _ hn.owner.1 l0 (fun k hk hi => hl k ((mem_gos _ _).mpr (List.mem_cons_of_mem _ ((mem_gos _ _).mp hk))) hi) with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact .inr h
  | @through f rest p h _ ih =>
    intro n hn l0 hl
    have hup : up adj (f :: rest) = up adj rest := by
      rw [up]; cases ho : f.owner <;> simp [ho, Node.through] at h ⊢
    rw [hup] at hl ⊢
    exact ih _ hn.owner.1 l0 hl
  | @site f rest p a s nm k ho ha _ ih =>
    intro n hn l0 hl
    have hup : up adj (f :: rest) = [.go (.outer s)] := by rw [up]; simp [ho]
    rw [hup] at hl
    have hs : Key.outer s ∈ keys t := (mem_keys t s (snip_ids (by have := hn.owner.1; rwa [ho] at this))).2
    have hr := hl (.outer s) (by simp [gos]) hs
    have hsub : ∀ h ∈ up adj a.ctx, h ∈ upStep t adj (.outer s) := fun h hh => by
      rw [upStep]; exact List.mem_flatMap.mpr ⟨a, ha, hh⟩
    right
    rcases ih _ ((mem_sites t s a).mp ha).1 l0 (fun k hk hi => .go hr ((mem_gos _ _).mpr (hsub _ ((mem_gos _ _).mp hk))) hi) with h | h
    · exact ⟨_, hr, hsub _ h⟩
    · exact h

/-- **css.analysis.descendant.** AncestorElements finds exactly the ancestors `Up`: the element
    ancestors of a node of the template, through blocks and components, and from a snippet block on those
    of each of its render sites. -/
theorem ancestors_iff (t : List Node) (adj : Bool) {n : Node} {c : List Fr} (hn : InT t ⟨n, c⟩) (p : At) :
    p ∈ ancestorElements t c adj ↔ Up t adj c p := by
  unfold ancestorElements
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    simp only [id] at h
    subst h
    rcases (mem_follow _ _ _ _).mp hx with ⟨h, h1, h2⟩ | ⟨k, hk, h, h1, h2⟩
    · exact (up_sound t adj c h h1).1 p h2
    · have key : ∀ k, Reach (keys t) (upStep t adj) (gos (up adj c)) k →
          ∃ s, k = .outer s ∧ ∀ a ∈ sites t s, ∀ p, Up t adj a.ctx p → Up t adj c p := by
        intro k hk
        induction hk with
        | start h1 _ => exact (up_sound t adj c _ ((mem_gos _ _).mp h1)).2.2 _ rfl
        | @go k k' _ h1 _ ih =>
          obtain ⟨s, rfl, hs⟩ := ih
          have h1 := (mem_gos _ _).mp h1
          rw [upStep, List.mem_flatMap] at h1
          obtain ⟨a, ha, h1⟩ := h1
          obtain ⟨s', rfl, hs'⟩ := (up_sound t adj a.ctx _ h1).2.2 _ rfl
          exact ⟨s', rfl, fun b hb p hp => hs a ha p (hs' b hb p hp)⟩
      obtain ⟨s, rfl, hs⟩ := key k hk
      rw [upStep, List.mem_flatMap] at h1
      obtain ⟨a, ha, h1⟩ := h1
      exact hs a ha p ((up_sound t adj a.ctx h h1).1 p h2)
  · intro h
    refine ⟨some p, (mem_follow _ _ _ _).mpr ?_, rfl⟩
    rcases up_complete h n hn (gos (up adj c)) (fun k h1 h2 => .start h1 h2) with h | ⟨k, h1, h2⟩
    · exact .inl ⟨_, h, rfl⟩
    · exact .inr ⟨k, h1, _, h2, rfl⟩

end SvelteStyle.Pkg17Styling06
