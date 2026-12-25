/-
  Annex D.6 (SvelteRender), package 10-template-tags-04: the value of an exported snippet at run
  time (snippet.export.valid, sec-exporting-snippets).

  The named exports of the module of a component come from the static model (`componentExports`,
  SvelteStatic): `moduleExports` gives them their values, where a snippet is the binding that the
  root fragment of the component creates for its snippet block, closing over the module scope. An
  importer binds them to local names (`importScope`), and renders one with a render tag. The
  template of the exporter is lowered by `Unify.lowerComponent`, the lowering of `render`, and the
  rendering is `mount` and `update` of the core semantics. The subcommand `exported-snippet`
  evaluates these definitions.

  `export_rendered` joins them: the export is the binding of the snippet block, whose entry in the
  snippet table is the lowering of the parameters and of the body of that block, and a render tag
  of another component shows exactly this body with the parameters bound to the arguments.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Rows1016Head
import SvelteRender.UpdateProofs
import SvelteStatic.Pkg10TemplateTags04Exports

namespace SvelteRender.Pkg10TemplateTags04

open SvelteCore SvelteRender.Lower SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteStatic.Pkg01SourceText03 (ExportTarget)

/-! ## Exports and imports -/

section Values
variable {V : Type}

/-- The value of one named export of the module of a component (sec-component-module-exports), where
    `m` is the module scope and `ns` the lowered template: a snippet of the root fragment closes
    over the module scope (sec-exporting-snippets). -/
def exportEntry (m : Scope V) (ns : List RNode) : String × ExportTarget → Option (String × Bind V)
  | (x, .binding b) =>
    ((if b.form == .snippet then snippetBinds m ns else m).lookup b.name).map (x, ·)
  | _ => none

/-- The named exports of the module of a component with their values
    (sec-component-module-exports). -/
def moduleExports (m : Scope V) (ns : List RNode) (es : List (String × ExportTarget)) : Scope V :=
  es.filterMap (exportEntry m ns)

/-- The scope that the imports `{ x as l }` of another component create: each local name has the
    value of the export (ECMA-262, sec-imports). -/
def importScope (ex : Scope V) (links : List (String × String)) : Scope V :=
  links.filterMap (fun (x, l) => (ex.lookup x).map (l, ·))

theorem filterMap_lookup {α : Type} (f : α → Option (String × Bind V)) (key : α → String)
    (hf : ∀ a e, f a = some e → e.1 = key a) : ∀ (l : List α) (a : α) (v : Bind V),
    (l.map key).Nodup → a ∈ l → f a = some (key a, v) → (l.filterMap f).lookup (key a) = some v
  | [], _, _, _, h, _ => by cases h
  | x :: l, a, v, hn, h, hv => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp [hv]
    · have ih := filterMap_lookup f key hf l a v hn.2 h hv
      have hne : (key a == key x) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact hn.1 a h
      cases hx : f x with
      | none => simpa [List.filterMap_cons, hx] using ih
      | some e =>
        obtain ⟨k, w⟩ := e
        have : k = key x := hf x _ hx
        subst this
        simp [hx, List.lookup_cons, hne, ih]

end Values

/-! ## The lowering of a snippet block -/

/-- The lowering never drops an entry of the snippet table. -/
def Keeps {α : Type} (x : LM α) : Prop :=
  ∀ s a s', x s = .ok (a, s') → ∀ e ∈ s.snippets, e ∈ s'.snippets

theorem keeps_pure {α : Type} (a : α) : Keeps (pure a) := fun _ _ _ h e he => by
  obtain ⟨_, rfl⟩ := spure_ok h; exact he

theorem keeps_bind {α β : Type} {x : LM α} {g : α → LM β} (hx : Keeps x) (hg : ∀ a, Keeps (g a)) :
    Keeps (x >>= g) := fun s b s' h e he => by
  obtain ⟨a, s1, h1, h2⟩ := sbind_ok h
  exact hg a s1 b s' h2 e (hx s a s1 h1 e he)

theorem keeps_throw {α : Type} (m : String) : Keeps (throw m : LM α) := fun _ _ _ h => by cases h

theorem keeps_lift {α : Type} (x : Except String α) : Keeps (liftM x : LM α) := by
  intro s a s' h e he
  cases x with
  | error m => cases h
  | ok v => cases h; exact he

theorem keeps_alloc : Keeps alloc := fun _ _ _ h e he => by cases h; exact he

theorem keeps_register (sid : Nat) (d : SnipDef) : Keeps (register sid d) := fun _ _ _ h e he => by
  cases h; exact List.mem_append_left _ he

theorem keeps_forIn {α β : Type} (f : α → β → LM (ForInStep β)) (hf : ∀ a b, Keeps (f a b)) :
    ∀ (l : List α) (b : β), Keeps (forIn l b f)
  | [], b => by simpa using keeps_pure b
  | x :: l, b => by
    rw [List.forIn_cons]
    refine keeps_bind (hf x b) (fun r => ?_)
    cases r with
    | done b => exact keeps_pure b
    | yield b => exact keeps_forIn f hf l b

theorem keeps_foldrM {α β : Type} (f : α → β → LM β) (hf : ∀ a b, Keeps (f a b)) :
    ∀ (l : List α) (b : β), Keeps (l.foldrM f b)
  | [], b => by simpa using keeps_pure b
  | x :: l, b => by
    rw [List.foldrM_cons]
    exact keeps_bind (keeps_foldrM f hf l b) (fun r => hf x r)

theorem keeps_filterMapM {α β : Type} (f : α → LM (Option β)) (hf : ∀ a, Keeps (f a)) :
    ∀ (l : List α), Keeps (l.filterMapM f)
  | [] => by simpa using keeps_pure []
  | x :: l => by
    rw [List.filterMapM_cons]
    refine keeps_bind (hf x) (fun r => ?_)
    cases r with
    | none => exact keeps_filterMapM f hf l
    | some b => exact keeps_bind (keeps_filterMapM f hf l) (fun r => keeps_pure _)

/-- One step of a proof of `Keeps` for a program of the lowering. -/
macro "keeps_step" : tactic => `(tactic| first
  | assumption
  | exact keeps_pure _
  | exact keeps_throw _
  | exact keeps_lift _
  | exact keeps_alloc
  | exact keeps_register _ _
  | refine keeps_bind ?_ (fun _ => ?_)
  | refine keeps_forIn _ (fun _ _ => ?_) _ _
  | refine keeps_foldrM _ (fun _ _ => ?_) _ _
  | refine keeps_filterMapM _ (fun _ => ?_) _
  | split
  | intro _
  | dsimp only)

section
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))

theorem lower_keeps : ∀ n,
    (∀ f p l, Keeps (lowerFragU comps rc n f p l)) ∧ (∀ f l, Keeps (lowerSpecialsU comps rc n f l)) ∧
    (∀ f g l, Keeps (lowerDeclsU comps rc n f g l)) ∧
    (∀ f ns l, Keeps (lowerRunsU comps rc n f ns l)) ∧
    (∀ f ns nd, Keeps (lowerNodeU comps rc n f ns nd)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
      simp only [lowerFragU, lowerSpecialsU, lowerDeclsU, lowerRunsU, lowerNodeU] <;>
      exact keeps_throw _
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun f p l => ?_, fun f l => ?_, fun f g l => ?_, fun f ns l => ?_, fun f ns nd => ?_⟩
    · simp only [lowerFragU]
      repeat first | exact i1 _ _ _ | exact i2 _ _ | exact i3 _ _ _ | exact i4 _ _ _ | keeps_step
    · cases l <;> simp only [lowerSpecialsU] <;>
      repeat first | exact i1 _ _ _ | exact i2 _ _ | exact i3 _ _ _ | exact i4 _ _ _ | keeps_step
    · cases l <;> simp only [lowerDeclsU] <;>
      repeat first | exact i1 _ _ _ | exact i2 _ _ | exact i3 _ _ _ | exact i4 _ _ _ | keeps_step
    · cases l <;> simp only [lowerRunsU] <;>
      repeat first | exact i1 _ _ _ | exact i2 _ _ | exact i3 _ _ _ | exact i4 _ _ _ | exact i5 _ _ _ | keeps_step
    · simp only [lowerNodeU]
      repeat first | exact i1 _ _ _ | exact i2 _ _ | exact i3 _ _ _ | exact i4 _ _ _ | keeps_step

/-- The definition `d` in the snippet table is the lowering of the snippet block `b`: its parameters,
    and the lowering of its body (sec-snippet-block). -/
def LoweredFrom (b : SnippetBlock) (d : SnipDef) : Prop :=
  d.params = paramsOf b.parameters ∧
    ∃ k f s s', lowerFragU comps rc k f .rootLike b.body s = .ok (d.body, s')

/-- The lowering of the declarations of a fragment (sec-snippet-block): every snippet node has the
    id that the group gives to its name, and for every snippet block of the fragment there is a
    snippet node with its name whose entry in the snippet table is the lowering of the block. -/
theorem decls_snippet : ∀ (n : Nat) (f : FCtx) (group : List (String × Nat)) (nodes : List Node)
    (s : LState) (out : List RNode) (s' : LState),
    lowerDeclsU comps rc n f group nodes s = .ok (out, s') →
    (∀ nm sid, .snippet nm sid ∈ out → sid = (group.lookup nm).getD 0 ∧
      ∃ b, Node.snippetBlock b ∈ nodes ∧ b.name.name = nm) ∧
    ∀ b, Node.snippetBlock b ∈ nodes →
      .snippet b.name.name ((group.lookup b.name.name).getD 0) ∈ out ∧
      ∃ d, ((group.lookup b.name.name).getD 0, d) ∈ s'.snippets ∧ LoweredFrom comps rc b d ∧
        d.group = group
  | 0, _, _, _, _, _, _, h => by simp only [lowerDeclsU] at h; cases h
  | _ + 1, _, _, [], _, out, _, h => by
    simp only [lowerDeclsU] at h
    obtain ⟨rfl, _⟩ := spure_ok h
    exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | n + 1, f, group, nd :: rest, s, out, s', h => by
    simp only [lowerDeclsU] at h
    obtain ⟨tail, s1, ht, h1⟩ := sbind_ok h
    obtain ⟨ih1, ih2⟩ := decls_snippet n f group rest s tail s1 ht
    have ih1' : ∀ nm sid, .snippet nm sid ∈ tail → sid = (group.lookup nm).getD 0 ∧
        ∃ b, Node.snippetBlock b ∈ nd :: rest ∧ b.name.name = nm := fun nm sid hm =>
      ⟨(ih1 nm sid hm).1, let ⟨b, h2, h3⟩ := (ih1 nm sid hm).2; ⟨b, .tail _ h2, h3⟩⟩
    split at h1
    · obtain ⟨rfl, rfl⟩ := spure_ok h1
      refine ⟨fun nm sid hm => ?_, fun b hb => ?_⟩
      · rcases List.mem_cons.mp hm with h | h
        · cases h
        · exact ih1' nm sid h
      · rcases List.mem_cons.mp hb with h | h
        · cases h
        · exact ⟨.tail _ (ih2 b h).1, (ih2 b h).2⟩
    · rename_i b0
      obtain ⟨body, s2, h2, h3⟩ := sbind_ok h1
      obtain ⟨_, s3, h4, h5⟩ := sbind_ok h3
      obtain ⟨rfl, rfl⟩ := spure_ok h5
      have k1 := (lower_keeps comps rc n).1 _ _ _ _ _ _ h2
      have k2 := keeps_register _ _ _ _ _ h4
      refine ⟨fun nm sid hm => ?_, fun b hb => ?_⟩
      · rcases List.mem_cons.mp hm with h | h
        · cases h; exact ⟨rfl, b0, .head _, rfl⟩
        · exact ih1' nm sid h
      · rcases List.mem_cons.mp hb with h | h
        · cases h
          refine ⟨.head _, ⟨paramsOf b0.parameters, body, group⟩, ?_, ⟨rfl, n, f, s1, s2, h2⟩, rfl⟩
          cases h4
          exact List.mem_append_right _ (.head _)
        · obtain ⟨h6, d, h7, h8⟩ := ih2 b h
          exact ⟨.tail _ h6, d, k2 _ (k1 _ h7), h8⟩
    · obtain ⟨rfl, rfl⟩ := spure_ok h1
      refine ⟨ih1', fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with h | h
      · subst h
        exact (‹∀ b', Node.snippetBlock b = Node.snippetBlock b' → False› b rfl).elim
      · exact ih2 b h

theorem forIn_keys {α : Type} (key : α → String)
    (f : α → List (String × Nat) → LM (ForInStep (List (String × Nat))))
    (hf : ∀ a g s r s', f a g s = .ok (r, s') → ∃ sid, r = .yield (g ++ [(key a, sid)])) :
    ∀ (l : List α) (g : List (String × Nat)) (s : LState) (g' : List (String × Nat)) (s' : LState),
      forIn l g f s = .ok (g', s') → g'.map (·.1) = g.map (·.1) ++ l.map key
  | [], g, s, g', s', h => by
    rw [List.forIn_nil] at h
    obtain ⟨rfl, _⟩ := spure_ok h; simp
  | x :: l, g, s, g', s', h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, s1, h1, h2⟩ := sbind_ok h
    obtain ⟨sid, rfl⟩ := hf _ _ _ _ _ h1
    have := forIn_keys key f hf l _ _ _ _ h2
    simpa using this

theorem lookup_isSome {β : Type} : ∀ (l : List (String × β)) (n : String), n ∈ l.map (·.1) →
    ∃ v, l.lookup n = some v
  | [], _, h => by cases h
  | (k, v) :: l, n, h => by
    rw [List.lookup_cons]
    cases hk : n == k with
    | true => exact ⟨v, rfl⟩
    | false =>
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · simp [h] at hk
      · exact lookup_isSome l n h

theorem lookup_mem {β : Type} : ∀ (l : List (String × β)) (n : String) (v : β),
    l.lookup n = some v → (n, v) ∈ l
  | [], _, _, h => by cases h
  | (k, w) :: l, n, v, h => by
    rw [List.lookup_cons] at h
    cases hk : n == k with
    | true => rw [hk] at h; cases h; rw [beq_iff_eq] at hk; subst hk; exact .head _
    | false => rw [hk] at h; exact .tail _ (lookup_mem l n v h)

theorem table_lookup {β : Type} : ∀ (l : List (Nat × β)) (n : Nat) (v : β),
    (l.map (·.1)).Nodup → (n, v) ∈ l → l.lookup n = some v
  | [], _, _, _, h => by cases h
  | (k, w) :: l, n, v, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have : (n == k) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact hn.1 _ h
      rw [this]; exact table_lookup l n v hn.2 h

theorem snippetBinds_append {V : Type} (m : Scope V) : ∀ a b : List RNode,
    snippetBinds m (a ++ b) = snippetBinds m a ++ snippetBinds m b
  | [], _ => rfl
  | x :: a, b => by cases x <;> simp [snippetBinds, snippetBinds_append m a b]

theorem lookup_append {β : Type} {n : String} {v : β} : ∀ {a b : List (String × β)},
    a.lookup n = some v → (a ++ b).lookup n = some v
  | [], _, h => by cases h
  | (k, w) :: a, b, h => by
    rw [List.cons_append, List.lookup_cons]
    rw [List.lookup_cons] at h
    cases hk : n == k with
    | true => rw [hk] at h; exact h
    | false => rw [hk] at h; exact lookup_append h

theorem lookup_append_none {β : Type} {n : String} {v : β} : ∀ {a b : List (String × β)},
    a.lookup n = none → b.lookup n = some v → (a ++ b).lookup n = some v
  | [], _, _, h => h
  | (k, w) :: a, b, h, h' => by
    rw [List.cons_append, List.lookup_cons]
    rw [List.lookup_cons] at h
    cases hk : n == k with
    | true => rw [hk] at h; cases h
    | false => rw [hk] at h; exact lookup_append_none h h'

/-- The snippet bindings of a fragment, when equal names have equal ids. -/
theorem snippetBinds_lookup {V : Type} (m : Scope V) (id : String → Nat) (n : String) :
    ∀ ns : List RNode, (∀ nm sid, .snippet nm sid ∈ ns → sid = id nm) →
      (.snippet n (id n) ∈ ns → (snippetBinds m ns).lookup n = some (.snip (id n) m)) ∧
      ((∀ sid, .snippet n sid ∉ ns) → (snippetBinds m ns).lookup n = none)
  | [], _ => ⟨(fun h => by cases h), fun _ => rfl⟩
  | x :: ns, h => by
    obtain ⟨i1, i2⟩ := snippetBinds_lookup m id n ns (fun nm sid hm => h nm sid (.tail _ hm))
    cases x with
    | snippet nm sid =>
      have hs := h nm sid (.head _)
      subst hs
      simp only [snippetBinds, List.lookup_cons]
      cases hk : n == nm with
      | true =>
        rw [beq_iff_eq] at hk; subst hk
        exact ⟨fun _ => rfl, fun h' => absurd (List.Mem.head _) (h' _)⟩
      | false =>
        refine ⟨fun h' => i1 ?_, fun h' => i2 (fun sid hm => h' sid (.tail _ hm))⟩
        rcases List.mem_cons.mp h' with h' | h'
        · cases h'; simp at hk
        · exact h'
    | _ =>
      refine ⟨fun h' => i1 ?_, fun h' => i2 (fun sid hm => h' sid (.tail _ hm))⟩
      rcases List.mem_cons.mp h' with h' | h'
      · cases h'
      · exact h'

/-! ## The exported snippet, rendered by another component -/

/-- The snippets of a snippet table entry's group, closing over `m`, as `snippetScope` binds
    them. -/
def groupBinds {V : Type} (m : Scope V) (d : SnipDef) : Scope V :=
  d.group.map (fun (n, s) => (n, Bind.snip s m))

theorem groupBinds_lookup {V : Type} (m : Scope V) (n : String) : ∀ g : List (String × Nat),
    (g.map (fun (n, s) => (n, Bind.snip s m))).lookup n = (g.lookup n).map (fun s => .snip s m)
  | [] => rfl
  | (k, s) :: g => by
    simp only [List.map_cons, List.lookup_cons]
    cases n == k with
    | true => rfl
    | false => exact groupBinds_lookup m n g

variable {V : Type}

/-- **The snippet blocks of a lowered component** (sec-snippet-block, sec-exporting-snippets): with
    distinct ids in the snippet table, the root fragment binds the name of every one of its
    snippet blocks `b` to a snippet whose definition is the lowering of `b`, and which sees the
    snippet blocks of the root fragment, and only these, as the root fragment binds them. -/
theorem root_snippet {F : List Node} {s0 s1 : LState} {ns : List RNode}
    (hl : Unify.lowerComponent comps rc F s0 = .ok (ns, s1)) {P : Prog}
    (hP : ∀ e ∈ s1.snippets, e ∈ P.snippets) (hd : (P.snippets.map (·.1)).Nodup)
    (m : Scope V) {b : SnippetBlock} (hb : Node.snippetBlock b ∈ F) :
    ∃ sid d, (snippetBinds m ns).lookup b.name.name = some (.snip sid m) ∧ P.snip sid = some d ∧
      LoweredFrom comps rc b d ∧
      (∀ b', Node.snippetBlock b' ∈ F →
        (groupBinds m d).lookup b'.name.name = (snippetBinds m ns).lookup b'.name.name) ∧
      ∀ n, (∀ b', Node.snippetBlock b' ∈ F → b'.name.name ≠ n) →
        (groupBinds m d).lookup n = none := by
  unfold Unify.lowerComponent at hl
  simp only [lowerFragU] at hl
  obtain ⟨group, s2, hg, h1⟩ := sbind_ok hl
  obtain ⟨decls, s3, h2, h3⟩ := sbind_ok h1
  obtain ⟨specials, s4, h4, h5⟩ := sbind_ok h3
  obtain ⟨body, s5, h6, h7⟩ := sbind_ok h5
  obtain ⟨rfl, rfl⟩ := spure_ok h7
  have hkeys := forIn_keys (fun b : SnippetBlock => b.name.name) _ (by
    intro a g s r s' h
    obtain ⟨sid, s1, _, h⟩ := sbind_ok h
    obtain ⟨rfl, _⟩ := spure_ok h
    exact ⟨sid, rfl⟩) _ _ _ _ _ hg
  obtain ⟨d1, d2⟩ := decls_snippet comps rc _ _ _ _ _ _ _ h2
  obtain ⟨h8, d, h9, h10, h11⟩ := d2 b hb
  have hbind : ∀ b', Node.snippetBlock b' ∈ F →
      (snippetBinds m (decls ++ specials ++ body)).lookup b'.name.name =
        some (.snip ((group.lookup b'.name.name).getD 0) m) := fun b' hb' => by
    rw [List.append_assoc, snippetBinds_append]
    exact lookup_append ((snippetBinds_lookup m (fun nm => (group.lookup nm).getD 0) _ decls
      (fun nm sid h => (d1 nm sid h).1)).1 (d2 b' hb').1)
  have k4 := (lower_keeps comps rc _).2.1 _ _ _ _ _ h4 _ h9
  have k6 := (lower_keeps comps rc _).2.2.2.1 _ _ _ _ _ _ h6 _ k4
  refine ⟨_, d, hbind b hb, table_lookup _ _ _ hd (hP _ k6), h10, fun b' hb' => ?_, fun n hn => ?_⟩
  · have hk : b'.name.name ∈ group.map (·.1) := by
      rw [hkeys]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨b', ?_, rfl⟩)
      exact List.mem_filterMap.mpr ⟨_, hb', rfl⟩
    obtain ⟨v, hv⟩ := lookup_isSome _ _ hk
    rw [groupBinds, groupBinds_lookup, h11, hbind b' hb', hv]
    rfl
  · rw [groupBinds, groupBinds_lookup, h11]
    cases hg' : group.lookup n with
    | none => rfl
    | some v =>
      have : n ∈ group.map (·.1) := List.mem_map.mpr ⟨_, lookup_mem _ _ _ hg', rfl⟩
      rw [hkeys] at this
      simp only [List.map_nil, List.nil_append, List.mem_map, List.mem_filterMap] at this
      obtain ⟨b', ⟨nd, h12, h13⟩, h14⟩ := this
      split at h13
      · cases h13; exact (hn _ h12 h14).elim
      · cases h13

/-- The rendering of a render tag alone whose callee is a snippet value (sec-render-tag). -/
theorem render_snippet (P : Prog) (C : RCtx V) (k : Nat) {sc m : Scope V} {l : String} {sid : Nat}
    {d : SnipDef} (hv : sc.lookup l = some (.snip sid m)) (hs : P.snip sid = some d)
    (args : List Js) (opt : Bool) {vs : List V} (ha : args.mapM (C.eval sc) = .ok vs) :
    render P C (k + 1) sc [.render l args opt] =
      (snippetScope C m d vs).bind (fun s => render P C k s d.body) := by
  simp only [render, fragScope, constBinds, snippetBinds, rList, rNode, List.nil_append, bind,
    pure, Except.bind, Except.pure, hv, hs, ha]
  cases h : snippetScope C m d vs with
  | error e => rfl
  | ok s => cases h' : render P C k s d.body <;> simp [h']

end

/-! ## The requirement -/

section
variable {V : Type}

open SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg01SourceText03
open SvelteStatic.Pkg03Scoping01 (Accepted binds)

/-- **[snippet.export.valid]**, the value of the export and its rendering by another component. Let
    `c` be the exporter, `s` an export specifier of its module script (without a `from` clause) that
    names the snippet block `b` at the top level of its root fragment, with
    IsExportableSnippet(`b`), under the hypotheses of
    `SvelteStatic.Pkg10TemplateTags04.export_valid`, which proves that the specifier is accepted.
    Let `ns` be its lowered template, `P` a program with its snippets, and `m` its module scope.

    1. Among the named exports of its module, the exported name has the snippet value of `b`: the
       same value `snip sid m` that the root fragment of `c` binds to the name of `b`, closing
       over the module scope. In the snippet table, `sid` is the lowering of the parameters and of
       the body of `b`, and it sees the other snippet blocks of the root fragment.
    2. In every component whose import `{ s.exported as l }` gives `l` this value, for any bindings
       `rest` around the imports and any bindings `pre` of the scopes inside them (of the instance
       script, of each blocks, of snippets) that do not declare `l` again, a render tag `{@render l(args)}` renders what the body of `b`
       renders with its parameters bound to the values of the arguments, over the module scope of
       `c`: at the mount, and after every update of an instance of the tag, in any scope. -/
theorem export_rendered (u : UInput) (c : Component) {s : ExportSpecifier}
    (hs : ModuleSpecifier c s) {b : SnippetBlock} (hb : Node.snippetBlock b ∈ c.fragment)
    (hn : b.name.name = s.localName) (hdl : s.localName.startsWith "$" = false)
    (hm : (moduleFrame c).lookup s.localName = none)
    (hx : snippetExportable (u.ctx c).syn (u.ctx c).st c b = true)
    {o : CheckOptions} (hacc : Accepted (u.ctx c).syn (u.ctx c).st o c)
    (h2 : ∀ s', ModuleSpecifier c s' → s'.span = s.span → s' = s)
    (h3 : ((componentExports (u.ctx c).syn (u.ctx c).st c).map (·.1)).Nodup)
    {comps : List String} {rc : Js → Option (String × List Js × Bool)} {s0 s1 : LState}
    {ns : List RNode} (hl : Unify.lowerComponent comps rc c.fragment s0 = .ok (ns, s1)) {P : Prog}
    (hP : ∀ e ∈ s1.snippets, e ∈ P.snippets) (hd : (P.snippets.map (·.1)).Nodup)
    (C : RCtx V) (m : Scope V) :
    ∃ sid d, (moduleExports m ns (componentExports (u.ctx c).syn (u.ctx c).st c)).lookup s.exported =
        some (.snip sid m) ∧
      (snippetBinds m ns).lookup b.name.name = some (.snip sid m) ∧
      P.snip sid = some d ∧ LoweredFrom comps rc b d ∧
      (∀ b', Node.snippetBlock b' ∈ c.fragment →
        (groupBinds m d).lookup b'.name.name = (snippetBinds m ns).lookup b'.name.name) ∧
      ∀ (links : List (String × String)) (l : String), (links.map (·.2)).Nodup →
        (s.exported, l) ∈ links → ∀ (pre rest : Scope V), pre.lookup l = none →
        let sc := pre ++ importScope (moduleExports m ns
          (componentExports (u.ctx c).syn (u.ctx c).st c)) links ++ rest
        ∀ (args : List Js) (opt : Bool) (vs : List V), args.mapM (C.eval sc) = .ok vs →
          ∀ (g k : Nat) (p : List Nat),
          (mount P C g (k + 1) p sc [.render l args opt]).map Inst.viewL =
              (snippetScope C m d vs).bind (fun s => render P C k s d.body) ∧
            ∀ is, WFs P [.render l args opt] is → Inst.healthyL is = true →
              (update P C g (k + 1) p sc [.render l args opt] is).map Inst.viewL =
                (snippetScope C m d vs).bind (fun s => render P C k s d.body) := by
  obtain ⟨sid, d, h4, h5, h6, h7, _⟩ := root_snippet comps rc hl hP hd m hb
  have hexp : (s.exported, ExportTarget.binding (binds .snippet .module b.name)) ∈
      componentExports (u.ctx c).syn (u.ctx c).st c :=
    ((SvelteStatic.Pkg10TemplateTags04.export_valid u c hs hb hn hdl hm hx hacc h2 h3).2.2 _).mpr rfl
  have h8 : (moduleExports m ns (componentExports (u.ctx c).syn (u.ctx c).st c)).lookup s.exported =
      some (.snip sid m) :=
    filterMap_lookup (exportEntry m ns) (·.1) (by
      intro a e he
      obtain ⟨x, t⟩ := a
      cases t <;> simp only [exportEntry, Option.map_eq_some_iff, reduceCtorEq] at he
      obtain ⟨_, _, rfl⟩ := he; rfl) _ _ _ h3 hexp (by
      simp only [exportEntry, binds, beq_self_eq_true, ite_true, h4, Option.map_some])
  refine ⟨sid, d, h8, h4, h5, h6, h7, fun links l hnd hlk pre rest hpre => ?_⟩
  intro sc args opt vs ha g k p
  have h9 : sc.lookup l = some (.snip sid m) := lookup_append (lookup_append_none hpre
    (filterMap_lookup _ (·.2) (by
      intro a e he
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨_, _, rfl⟩ := he; rfl) links (s.exported, l) _ hnd hlk (by simp only [h8]; rfl)))
  have h10 := render_snippet P C k h9 h5 args opt ha
  exact ⟨by rw [mount_view, h10], fun is hw hh => by rw [update_view P C g (k + 1) p sc _ is hw hh, h10]⟩

end

end SvelteRender.Pkg10TemplateTags04
