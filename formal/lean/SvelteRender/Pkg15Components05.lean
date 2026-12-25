/-
  Annex D.6, package 15-components-05 (sec-annex-d-render-pkg-15-components-05): the snippet table
  that the lowering of a template builds, as far as the props of component elements need it.

  The lowering (`SvelteRender/UnifyLower.lean`) numbers the snippet blocks and the contents of
  component elements and registers their bodies in a table. `render` finds a snippet by its number,
  so a statement about a prop whose value is a snippet needs that the number of a prop finds the
  body of its own block. This file proves it for every template:

  * `Ext`: a run of the lowering only appends to the table, and only under numbers that the run
    allocates (`frag_keeps`, `node_keeps`, ...);
  * `decls_lookup`: after the declarations of a list of nodes, the number of each snippet block
    finds the lowered body of this block.

  Requirements: component.props.snippets, component.props.children. See
  spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.UnifyLower

namespace SvelteRender.Pkg15Components05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower

/-! ## Runs of the lowering -/

section
variable {α β : Type}

theorem bind_ok {m : LM α} {k : α → LM β} {s : LState} {b : β} {s' : LState} :
    (m >>= k) s = .ok (b, s') ↔ ∃ a s1, m s = .ok (a, s1) ∧ k a s1 = .ok (b, s') := by
  change (StateT.bind m k) s = _ ↔ _
  simp only [StateT.bind]
  cases hm : m s with
  | error e => constructor
               · intro h; cases h
               · rintro ⟨_, _, h, _⟩; cases h
  | ok p =>
    obtain ⟨a, s1⟩ := p
    constructor
    · intro h; exact ⟨a, s1, rfl, h⟩
    · rintro ⟨_, _, h, hk⟩; cases h; exact hk

theorem pure_ok {a b : α} {s s' : LState} :
    (pure a : LM α) s = .ok (b, s') ↔ a = b ∧ s = s' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem throw_ok {e : String} {b : α} {s s' : LState} : ¬ (throw e : LM α) s = .ok (b, s') := by
  intro h; cases h

theorem lift_ok {x : Except String α} {b : α} {s s' : LState} :
    (liftM x : LM α) s = .ok (b, s') ↔ x = .ok b ∧ s = s' := by
  cases x with
  | error e => constructor
               · intro h; cases h
               · rintro ⟨h, _⟩; cases h
  | ok a => constructor
            · intro h; cases h; exact ⟨rfl, rfl⟩
            · rintro ⟨h, rfl⟩; cases h; rfl

theorem alloc_ok {s s' : LState} {k : Nat} :
    alloc s = .ok (k, s') ↔ k = s.next ∧ s' = { s with next := s.next + 1 } := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem register_ok {s s' : LState} {k : Nat} {d : SnipDef} {u : Unit} :
    register k d s = .ok (u, s') ↔ s' = { s with snippets := s.snippets ++ [(k, d)] } := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

end

/-! ## Numbers of snippets -/

/-- The snippet blocks among a list of nodes, in order (sec-createcomponentprops step 4). -/
def blocksOf (ns : List Node) : List SnippetBlock :=
  ns.filterMap fun nd => match nd with
    | .snippetBlock b => some b
    | _ => none

/-- The names of the snippet blocks among a list of nodes, in order (component.props.snippets). -/
def snippetNames (ns : List Node) : List String := (blocksOf ns).map (·.name.name)

/-- A list of names with consecutive numbers (sec-annex-d-render-core). -/
def numbered : Nat → List String → List (String × Nat)
  | _, [] => []
  | k, n :: ns => (n, k) :: numbered (k + 1) ns

theorem numbered_names (k : Nat) (ns : List String) : (numbered k ns).map (·.1) = ns := by
  induction ns generalizing k with
  | nil => rfl
  | cons n ns ih => simp [numbered, ih]

theorem numbered_range {k : Nat} {ns : List String} {p : String × Nat} (h : p ∈ numbered k ns) :
    k ≤ p.2 ∧ p.2 < k + ns.length := by
  induction ns generalizing k with
  | nil => cases h
  | cons n ns ih =>
    simp only [numbered, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih h; simp only [List.length_cons]; omega

theorem numbered_lookup {k : Nat} {ns : List String} {n : String} (h : n ∈ ns) :
    ∃ i, (numbered k ns).lookup n = some i ∧ k ≤ i ∧ i < k + ns.length ∧
      (n, i) ∈ numbered k ns := by
  induction ns generalizing k with
  | nil => cases h
  | cons m ns ih =>
    simp only [numbered, List.lookup_cons]
    by_cases hm : n = m
    · subst hm; exact ⟨k, by simp, Nat.le_refl _, by simp, by simp⟩
    · have hm' : (n == m) = false := by simpa using hm
      obtain ⟨i, h1, h2, h3, h4⟩ := ih (k := k + 1) (by simpa [hm] using h)
      refine ⟨i, by simp [hm', h1], by omega, by simp only [List.length_cons]; omega, by simp [h4]⟩

/-- Two names of a list have the same number only if they are the same name. -/
theorem numbered_inj {k : Nat} {ns : List String} {n m : String} {i : Nat}
    (hn : (n, i) ∈ numbered k ns) (hm : (m, i) ∈ numbered k ns) : n = m := by
  induction ns generalizing k with
  | nil => cases hn
  | cons a ns ih =>
    simp only [numbered, List.mem_cons, Prod.mk.injEq] at hn hm
    rcases hn with ⟨rfl, rfl⟩ | hn <;> rcases hm with ⟨rfl, h⟩ | hm
    · rfl
    · have := (numbered_range hm).1; simp at this; omega
    · subst h; have := (numbered_range hn).1; simp at this; omega
    · exact ih hn hm

/-- The loop that numbers the snippet blocks of a fragment or of a component element. -/
theorem group_ok (bs : List SnippetBlock) (g0 : List (String × Nat)) (s : LState) :
    (forIn bs g0 (fun b g => do
      let sid ← alloc
      pure (ForInStep.yield (g ++ [(b.name.name, sid)]))) : LM (List (String × Nat))) s =
      .ok (g0 ++ numbered s.next (bs.map (·.name.name)), { s with next := s.next + bs.length }) := by
  induction bs generalizing g0 s with
  | nil => simp [numbered]; rfl
  | cons b bs ih =>
    rw [List.forIn_cons]
    refine bind_ok.mpr ⟨.yield (g0 ++ [(b.name.name, s.next)]), { s with next := s.next + 1 },
      bind_ok.mpr ⟨s.next, _, alloc_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩, ?_⟩
    simp only
    rw [ih]
    simp [numbered]; omega

/-! ## The table only grows, under new numbers -/

/-- `s'` extends `s` (sec-annex-d-render-core): the table of `s'` is that of `s` with further
    snippets, whose numbers were allocated after `s`. -/
def Ext (s s' : LState) : Prop :=
  s.next ≤ s'.next ∧ ∃ added, s'.snippets = s.snippets ++ added ∧
    ∀ p ∈ added, s.next ≤ p.1 ∧ p.1 < s'.next

theorem Ext.refl (s : LState) : Ext s s := ⟨Nat.le_refl _, [], by simp, by simp⟩

theorem Ext.trans {a b c : LState} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨n1, l1, e1, r1⟩ := h1
  obtain ⟨n2, l2, e2, r2⟩ := h2
  refine ⟨by omega, l1 ++ l2, by rw [e2, e1, List.append_assoc], fun p hp => ?_⟩
  rcases List.mem_append.mp hp with h | h
  · have := r1 p h; omega
  · have := r2 p h; omega

theorem Ext.prefix {s s' : LState} (h : Ext s s') : s.snippets <+: s'.snippets := by
  obtain ⟨_, l, e, _⟩ := h
  exact ⟨l, e.symm⟩

/-- Every number of the table was allocated (sec-annex-d-render-core). -/
def Fresh (s : LState) : Prop := ∀ p ∈ s.snippets, p.1 < s.next

theorem fresh_init : Fresh {} := by intro p hp; cases hp

theorem Ext.fresh {s s' : LState} (h : Ext s s') (hf : Fresh s) : Fresh s' := by
  obtain ⟨n, l, e, r⟩ := h
  intro p hp
  rw [e] at hp
  rcases List.mem_append.mp hp with hp | hp
  · have := hf p hp; omega
  · exact (r p hp).2

/-- Every successful run of `m` extends the state. -/
def Keeps {α : Type} (m : LM α) : Prop := ∀ s a s', m s = .ok (a, s') → Ext s s'

section
variable {α β : Type}

theorem keeps_bind {m : LM α} {k : α → LM β} (h1 : Keeps m) (h2 : ∀ a, Keeps (k a)) :
    Keeps (m >>= k) := by
  intro s b s' h
  obtain ⟨a, s1, hm, hk⟩ := bind_ok.mp h
  exact (h1 _ _ _ hm).trans (h2 _ _ _ _ hk)

theorem keeps_pure (a : α) : Keeps (pure a) := by
  intro s b s' h
  obtain ⟨_, rfl⟩ := pure_ok.mp h
  exact .refl _

theorem keeps_throw (e : String) : Keeps (throw e : LM α) := fun _ _ _ h => (throw_ok h).elim

theorem keeps_lift (x : Except String α) : Keeps (liftM x : LM α) := by
  intro s b s' h
  obtain ⟨_, rfl⟩ := lift_ok.mp h
  exact .refl _

theorem keeps_foldrM (g : β → α → LM α) (hg : ∀ b a, Keeps (g b a)) :
    ∀ (l : List β) (init : α), Keeps (l.foldrM g init)
  | [], init => keeps_pure init
  | b :: l, init => by
    rw [List.foldrM_cons]
    exact keeps_bind (keeps_foldrM g hg l init) (fun a => hg b a)

/-- Allocate a number, lower a body, and register the body under the number. -/
theorem keeps_reg {m : LM (List RNode)} {k : Nat → List RNode → SnipDef}
    {r : Nat → List RNode → LM β} (hm : Keeps m) (hr : ∀ a b, Keeps (r a b)) :
    Keeps (do let sid ← alloc; let body ← m; register sid (k sid body); r sid body) := by
  intro s b s' h
  obtain ⟨sid, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨body, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := alloc_ok.mp h1
  obtain rfl := register_ok.mp h3
  refine Ext.trans ?_ (hr _ _ _ _ _ h)
  obtain ⟨n, l, e, hl⟩ := hm _ _ _ h2
  simp only at n e hl
  refine ⟨by simp only; omega, l ++ [(s.next, k s.next body)], by simp [e], fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · have := hl p hp; simp only; omega
  · simp only [List.mem_singleton] at hp; subst hp; simp only; omega

end

/-- What `lowerDeclsU` does to the table: the new numbers are allocated by the run, or are those of
    the snippet blocks of the nodes (sec-annex-d-render-core). -/
def DeclExt (group : List (String × Nat)) (nodes : List Node) (s s' : LState) : Prop :=
  s.next ≤ s'.next ∧ ∃ added, s'.snippets = s.snippets ++ added ∧
    ∀ p ∈ added, (s.next ≤ p.1 ∧ p.1 < s'.next) ∨
      ∃ b ∈ blocksOf nodes, p.1 = (group.lookup b.name.name).getD 0

/-- Number the blocks, then lower the declarations: the numbers of the group are new. -/
theorem group_decls {bs nodes : List Node} {s s' : LState}
    (hb : bs = nodes)
    (h : DeclExt (numbered s.next (snippetNames bs)) nodes
      { s with next := s.next + (blocksOf bs).length } s') : Ext s s' := by
  subst hb
  obtain ⟨n, l, e, hl⟩ := h
  simp only at n e hl
  refine ⟨by omega, l, e, fun p hp => ?_⟩
  rcases hl p hp with h | ⟨b, hbm, h⟩
  · omega
  · obtain ⟨i, h1, h2, h3, _⟩ := numbered_lookup (k := s.next) (ns := snippetNames bs)
      (n := b.name.name) (List.mem_map_of_mem hbm)
    rw [h, h1]
    simp only [Option.getD_some, snippetNames, List.length_map] at h3 ⊢
    omega

section
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))

/-- The five functions of the lowering at one bound extend the state. -/
structure AllKeep (n : Nat) : Prop where
  frag : ∀ f p nodes, Keeps (lowerFragU comps rc n f p nodes)
  spec : ∀ f nodes, Keeps (lowerSpecialsU comps rc n f nodes)
  decls : ∀ f group nodes s a s', lowerDeclsU comps rc n f group nodes s = .ok (a, s') →
    DeclExt group nodes s s'
  runs : ∀ f fns nodes, Keeps (lowerRunsU comps rc n f fns nodes)
  node : ∀ f fns nd, Keeps (lowerNodeU comps rc n f fns nd)

variable {comps rc}

/-- The start of a fragment, of a component element and of a boundary: number the snippet blocks,
    then lower them. -/
theorem keeps_group {β : Type} {n : Nat} (h : AllKeep comps rc n) (f : FCtx) (nodes : List Node)
    {k : List (String × Nat) → List RNode → LM β} (hk : ∀ g d, Keeps (k g d)) :
    Keeps (do
      let g ← (forIn (blocksOf nodes) [] (fun b g => do
        let sid ← alloc
        pure (ForInStep.yield (g ++ [(b.name.name, sid)]))) : LM (List (String × Nat)))
      let d ← lowerDeclsU comps rc n f g nodes
      k g d) := by
  intro s b s' hr
  obtain ⟨g, s1, h1, hr1⟩ := bind_ok.mp hr
  obtain ⟨d, s2, h2, hr2⟩ := bind_ok.mp hr1
  rw [group_ok] at h1
  simp only [List.nil_append, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact (group_decls (s := s) rfl (h.decls _ _ _ _ _ _ h2)).trans (hk _ _ _ _ _ hr2)

theorem keep_frag {n : Nat} (h : AllKeep comps rc n) (f : FCtx) (p : PKind) (nodes : List Node) :
    Keeps (lowerFragU comps rc (n + 1) f p nodes) := by
  simp only [lowerFragU]
  exact keeps_group h _ nodes fun g d => keeps_bind (h.spec _ _) fun _ =>
    keeps_bind (h.runs _ _ _) fun _ => keeps_pure _

theorem keep_spec {n : Nat} (h : AllKeep comps rc n) (f : FCtx) (nodes : List Node) :
    Keeps (lowerSpecialsU comps rc (n + 1) f nodes) := by
  cases nodes with
  | nil => simp only [lowerSpecialsU]; exact keeps_pure _
  | cons nd rest =>
    simp only [lowerSpecialsU]
    refine keeps_bind (h.spec _ _) fun tail => ?_
    split
    · split
      · exact keeps_bind (keeps_lift _) fun _ => keeps_pure _
      · exact keeps_bind (keeps_lift _) fun _ => keeps_pure _
      · exact keeps_bind (keeps_lift _) fun _ => keeps_pure _
      · exact keeps_bind (h.frag _ _ _) fun _ => keeps_bind (h.runs _ _ _) fun _ => keeps_pure _
      · exact keeps_pure _
    · exact keeps_pure _

theorem keep_runs {n : Nat} (h : AllKeep comps rc n) (f : FCtx) (fns : Ns) (nodes : List Node) :
    Keeps (lowerRunsU comps rc (n + 1) f fns nodes) := by
  cases nodes with
  | nil => simp only [lowerRunsU]; exact keeps_pure _
  | cons nd rest =>
    simp only [lowerRunsU]
    split
    · exact keeps_bind (h.runs _ _ _) fun _ => keeps_pure _
    · exact keeps_bind (h.runs _ _ _) fun _ => keeps_pure _
    · exact keeps_bind (h.node _ _ _) fun _ => keeps_bind (h.runs _ _ _) fun _ => keeps_pure _

theorem DeclExt.cons_other {group : List (String × Nat)} {nd : Node} {rest : List Node}
    {s s' : LState} (h : DeclExt group rest s s') : DeclExt group (nd :: rest) s s' := by
  obtain ⟨n, l, e, hl⟩ := h
  refine ⟨n, l, e, fun p hp => (hl p hp).imp id ?_⟩
  rintro ⟨b, hb, he⟩
  refine ⟨b, ?_, he⟩
  unfold blocksOf at hb ⊢
  rw [List.filterMap_cons]
  split
  · exact hb
  · exact List.mem_cons_of_mem _ hb

theorem keep_decls {n : Nat} (h : AllKeep comps rc n) (f : FCtx) (group : List (String × Nat))
    (nodes : List Node) (s : LState) (a : List RNode) (s' : LState)
    (hr : lowerDeclsU comps rc (n + 1) f group nodes s = .ok (a, s')) :
    DeclExt group nodes s s' := by
  cases nodes with
  | nil =>
    simp only [lowerDeclsU] at hr
    obtain ⟨_, rfl⟩ := pure_ok.mp hr
    exact ⟨Nat.le_refl _, [], by simp, by simp⟩
  | cons nd rest =>
    simp only [lowerDeclsU] at hr
    obtain ⟨tail, s1, h1, hr1⟩ := bind_ok.mp hr
    have ht := h.decls _ _ _ _ _ _ h1
    clear hr
    split at hr1
    · obtain ⟨_, rfl⟩ := pure_ok.mp hr1
      exact ht.cons_other
    · rename_i b
      obtain ⟨body, s2, h2, hr2⟩ := bind_ok.mp hr1
      obtain ⟨_, s3, h3, hr3⟩ := bind_ok.mp hr2
      obtain ⟨_, rfl⟩ := pure_ok.mp hr3
      obtain rfl := register_ok.mp h3
      obtain ⟨n1, l1, e1, r1⟩ := ht.cons_other (nd := .snippetBlock b)
      obtain ⟨n2, l2, e2, r2⟩ := h.frag _ _ _ _ _ _ h2
      refine ⟨by simp only; omega, l1 ++ l2 ++ [((group.lookup b.name.name).getD 0, _)],
        by simp only [e2, e1, List.append_assoc]; rfl, fun p hp => ?_⟩
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | hp | rfl
      · exact (r1 p hp).imp (fun h => by simp only; omega) id
      · have := r2 p hp; exact .inl (by simp only; omega)
      · exact .inr ⟨b, by simp [blocksOf], rfl⟩
    · obtain ⟨_, rfl⟩ := pure_ok.mp hr1
      exact ht.cons_other

theorem keep_node {n : Nat} (h : AllKeep comps rc n) (f : FCtx) (fns : Ns) (nd : Node) :
    Keeps (lowerNodeU comps rc (n + 1) f fns nd) := by
  cases nd with
  | htmlTag t => simp only [lowerNodeU]; exact keeps_pure _
  | renderTag t =>
    simp only [lowerNodeU]
    split
    · exact keeps_pure _
    · split
      · exact keeps_pure _
      · exact keeps_throw _
    · exact keeps_throw _
  | ifBlock b =>
    simp only [lowerNodeU]
    split
    · refine keeps_bind (h.frag _ _ _) fun alt => ?_
      exact keeps_foldrM _ (fun _ _ => keeps_bind (h.frag _ _ _) fun _ => keeps_pure _) _ _
    · refine keeps_bind (keeps_pure _) fun alt => ?_
      exact keeps_foldrM _ (fun _ _ => keeps_bind (h.frag _ _ _) fun _ => keeps_pure _) _ _
  | eachBlock b =>
    simp only [lowerNodeU]
    refine keeps_bind (h.frag _ _ _) fun _ => ?_
    split
    · exact keeps_bind (h.frag _ _ _) fun _ => keeps_pure _
    · exact keeps_bind (keeps_pure _) fun _ => keeps_pure _
  | keyBlock b =>
    simp only [lowerNodeU]
    exact keeps_bind (h.frag _ _ _) fun _ => keeps_pure _
  | awaitBlock b =>
    simp only [lowerNodeU]
    repeat' first
      | exact h.frag _ _ _
      | exact keeps_pure _
      | exact keeps_lift _
      | exact keeps_throw _
      | refine keeps_bind ?_ (fun _ => ?_)
      | split
  | element e =>
    simp only [lowerNodeU]
    split
    · refine keeps_bind (keeps_lift _) fun _ => keeps_bind (keeps_lift _) fun _ => ?_
      exact keeps_bind (h.frag _ _ _) fun _ => keeps_pure _
    · refine keeps_bind (keeps_lift _) fun _ => keeps_bind (keeps_lift _) fun _ => ?_
      refine keeps_group h _ e.children fun g d => ?_
      split
      · exact keeps_reg (h.frag _ _ _) fun _ _ => keeps_pure _
      · exact keeps_pure _
    · repeat' first
      | exact h.frag _ _ _
      | exact keeps_pure _
      | exact keeps_lift _
      | exact keeps_throw _
      | refine keeps_bind ?_ (fun _ => ?_)
      | split
    · split
      · exact keeps_throw _
      · exact keeps_group h _ e.children fun g d =>
          keeps_bind (h.frag _ _ _) fun _ => keeps_pure _
    · exact keeps_throw _
  | _ => simp only [lowerNodeU]; exact keeps_throw _

theorem keep_all : ∀ n, AllKeep comps rc n
  | 0 =>
    ⟨fun _ _ _ => by simp only [lowerFragU]; exact keeps_throw _,
      fun _ _ => by simp only [lowerSpecialsU]; exact keeps_throw _,
      fun _ _ _ _ _ _ h => by simp only [lowerDeclsU] at h; exact (throw_ok h).elim,
      fun _ _ _ => by simp only [lowerRunsU]; exact keeps_throw _,
      fun _ _ _ => by simp only [lowerNodeU]; exact keeps_throw _⟩
  | n + 1 =>
    let h := keep_all n
    ⟨keep_frag h, keep_spec h, keep_decls h, keep_runs h, keep_node h⟩

/-! ## The number of a snippet block finds its body -/

/-- The entry of the table for a snippet with the given parameters, nodes and sibling snippets: its
    body is what the lowering makes of the nodes as a fragment in the context `f`
    (sec-annex-d-render-core). -/
def Entry (comps : List String) (rc : Js → Option (String × List Js × Bool)) (f : FCtx)
    (params : Option Js) (group : List (String × Nat)) (nodes : List Node) (d : SnipDef) : Prop :=
  d.params = params ∧ d.group = group ∧
    ∃ n s s', lowerFragU comps rc n f .rootLike nodes s = .ok (d.body, s')

theorem lookup_none_of {l : List (Nat × SnipDef)} {k : Nat} (h : ∀ p ∈ l, p.1 ≠ k) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, d⟩ := p
    have ha : (k == a) = false := by
      have := h (a, d) (by simp); simp only [ne_eq] at this; simpa using fun e : k = a => this e.symm
    rw [List.lookup_cons, ha]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem lookup_prefix {l l' : List (Nat × SnipDef)} (h : l <+: l') {k : Nat} {d : SnipDef}
    (hk : l.lookup k = some d) : l'.lookup k = some d := by
  obtain ⟨r, rfl⟩ := h
  rw [List.lookup_append, hk]; rfl

/-- After the declarations of a list of nodes with distinct snippet names, the number of each
    snippet block finds the body of this block (snippet.props.named, component.props.snippets). -/
theorem decls_lookup {f : FCtx} {group : List (String × Nat)}
    (hinj : ∀ n m i, (n, i) ∈ group → (m, i) ∈ group → n = m) :
    ∀ (nodes : List Node) (n : Nat) (s : LState) (a : List RNode) (s' : LState),
      lowerDeclsU comps rc n f group nodes s = .ok (a, s') → Fresh s →
      (snippetNames nodes).Nodup →
      (∀ m ∈ snippetNames nodes, ∃ i, group.lookup m = some i ∧ (m, i) ∈ group) →
      (∀ p ∈ group, p.2 < s.next ∧ ∀ q ∈ s.snippets, q.1 ≠ p.2) →
      ∀ b ∈ blocksOf nodes, ∃ i d, (b.name.name, i) ∈ group ∧ group.lookup b.name.name = some i ∧
        s'.snippets.lookup i = some d ∧
        Entry comps rc f (paramsOf b.parameters) group b.body d := by
  intro nodes
  induction nodes with
  | nil => intro _ _ _ _ _ _ _ _ _ b hb; cases hb
  | cons nd rest ih =>
    intro n s a s' h hf hnd hg hnew
    cases n with
    | zero => simp only [lowerDeclsU] at h; exact (throw_ok h).elim
    | succ n =>
      simp only [lowerDeclsU] at h
      obtain ⟨tail, s1, h1, h⟩ := bind_ok.mp h
      by_cases hsn : ∃ b0, nd = .snippetBlock b0
      · obtain ⟨b0, rfl⟩ := hsn
        have hbl : blocksOf (.snippetBlock b0 :: rest) = b0 :: blocksOf rest := rfl
        have hnm : snippetNames (.snippetBlock b0 :: rest) = b0.name.name :: snippetNames rest := rfl
        rw [hnm, List.nodup_cons] at hnd
        simp only at h
        obtain ⟨body, s2, h2, h⟩ := bind_ok.mp h
        obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
        obtain ⟨_, rfl⟩ := pure_ok.mp h
        obtain rfl := register_ok.mp h3
        have hrest := ih n s tail s1 h1 hf hnd.2
          (fun m hm => hg m (by rw [hnm]; exact List.mem_cons_of_mem _ hm)) hnew
        have hx := (keep_all (comps := comps) (rc := rc) n).frag _ _ _ _ _ _ h2
        intro b hb
        rw [hbl] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · obtain ⟨i, hi, him⟩ := hg b.name.name (by rw [hnm]; exact List.mem_cons_self)
          refine ⟨i, { params := paramsOf b.parameters, body := body, group := group }, him, hi, ?_,
            rfl, rfl, n, s1, s2, h2⟩
          simp only [hi, Option.getD_some]
          rw [List.lookup_append, lookup_none_of, Option.none_or]
          · simp
          · intro q hq
            obtain ⟨n1, l1, e1, r1⟩ := (keep_all (comps := comps) (rc := rc) n).decls _ _ _ _ _ _ h1
            obtain ⟨n2, l2, e2, r2⟩ := hx
            rw [e2, e1] at hq
            have hii := hnew _ him
            simp only at hii
            rcases List.mem_append.mp hq with hq | hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact hii.2 q hq
              · rcases r1 q hq with hq | ⟨b', hb', hq⟩
                · omega
                · obtain ⟨j, hj, hjm⟩ := hg b'.name.name
                    (by rw [hnm]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hb'))
                  rw [hj] at hq
                  simp only [Option.getD_some] at hq
                  intro he
                  have : j = i := hq.symm.trans he
                  subst this
                  have := hinj _ _ _ hjm him
                  exact hnd.1 (this ▸ List.mem_map_of_mem hb')
            · have := r2 q hq; omega
        · obtain ⟨i, d, h4, h5, h6, h7⟩ := hrest b hb
          exact ⟨i, d, h4, h5, lookup_prefix (hx.prefix.trans ⟨_, rfl⟩) h6, h7⟩
      · have hbl : blocksOf (nd :: rest) = blocksOf rest := by
          unfold blocksOf
          rw [List.filterMap_cons]
          cases nd <;> first | rfl | exact absurd ⟨_, rfl⟩ hsn
        have hs : s1 = s' := by
          cases nd <;> first
            | exact absurd ⟨_, rfl⟩ hsn
            | (simp only at h; exact (pure_ok.mp h).2)
        subst hs
        unfold snippetNames at hnd hg
        rw [hbl] at hnd hg ⊢
        exact ih n s tail s1 h1 hf hnd hg hnew

end

end SvelteRender.Pkg15Components05
