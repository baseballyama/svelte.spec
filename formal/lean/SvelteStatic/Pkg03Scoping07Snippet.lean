/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the snippets of the root fragment in the instance
  script (scope.top-level-snippet).

  The static half says what the instance script sees and what a store subscription does not see; the
  run-time half says that `setup`, after which `instantiate` runs the instance script, has given the
  snippets their values.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Assign
import SvelteStatic.Pkg03Scoping04Diags

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore
open SvelteStatic.Pkg03Scoping01 (binds Accepted InTemplate accepted_lookup accepted_namespace topSnippet_found
  topSnippet_lookup)
open SvelteStatic.Pkg03Scoping04 (storeName topDecl TopDeclared topDecl_some RunesOff LowerGlobal Named scoped_error
  global_error isStoreSub_iff)

section
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component} {s : SnippetBlock}

/-! ## Scopes -/

/-- **scope.top-level-snippet: visible in the instance script**, as if it were declared at its top level: a
    reference of the instance script with the name of a snippet block of the root fragment that does
    not start with `$` denotes this snippet. No statement of the script declares the name too. -/
theorem snippet_visible (hacc : Accepted syn st o c) (hs : Node.snippetBlock s ∈ c.fragment)
    (hd : s.name.name.startsWith "$" = false) :
    resolve (instanceEnv st c) s.name.name = some (binds .snippet .instance s.name) ∧
      (instanceFrame st c).lookup s.name.name = none := by
  refine ⟨?_, accepted_namespace hacc hs⟩
  simp only [instanceEnv, resolve, topSnippet_found hacc hs hd]

/-- A name that starts with `$` never denotes a snippet in the instance script. -/
theorem dollar_snippet_invisible {n : String} (hd : n.startsWith "$" = true) :
    resolve (instanceEnv st c) n = resolve (instanceScopeEnv st c) n := by
  simp only [instanceEnv, instanceScopeEnv, resolve]
  cases h : (topSnippetFrame c).lookup n with
  | none => rfl
  | some b =>
    obtain ⟨_, _, _, h1, _⟩ := topSnippet_lookup h
    rw [hd] at h1; cases h1

/-- **scope.top-level-snippet: not for store subscriptions.** What ClassifyDollarReferences finds for a store
    name that is the name of a snippet of the root fragment is never the snippet: it is a declaration of
    the module script, which the snippet shadows, or nothing. -/
theorem snippet_not_store (hacc : Accepted syn st o c) (hs : Node.snippetBlock s ∈ c.fragment) {n : String}
    (hn : storeName n = s.name.name) :
    topDecl st c n = (moduleFrame c).lookup s.name.name ∧
      ∀ b, topDecl st c n = some b → TopDeclared st c b ∧ b.scope = .module := by
  have h1 : topDecl st c n = (moduleFrame c).lookup s.name.name := by
    unfold topDecl
    rw [hn]
    simp only [instanceScopeEnv, resolve, accepted_namespace hacc hs]
    cases (moduleFrame c).lookup s.name.name <;> rfl
  refine ⟨h1, fun b hb => ⟨(topDecl_some hb).1, ?_⟩⟩
  rw [h1] at hb
  exact (Pkg03Scoping01.script_scopes (st := st)).2 b (List.mem_of_find?_eq_some hb)

/-- In the template, the name of a snippet of the root fragment denotes it, wherever no scope of the template
    in between declares the name. -/
theorem snippet_in_template (hacc : Accepted syn st o c) (hs : Node.snippetBlock s ∈ c.fragment)
    {pre : Env} (hp : ∀ fr ∈ pre, fr.lookup s.name.name = none) :
    resolve (pre ++ rootEnv st c) s.name.name = some (binds .snippet .template s.name) := by
  have h1 : (rootFrame st c).lookup s.name.name = some (binds .snippet .template s.name) :=
    accepted_lookup hacc (F := Pkg03Scoping01.rootScoped st c) (.refl _) (fr := rootFrame st c)
      (env := [instanceFrame st c, moduleFrame c]) rfl (d := binds .snippet .template s.name)
      (List.mem_flatMap.mpr ⟨_, hs, List.mem_singleton.mpr rfl⟩) rfl
  rw [resolve_append_of_none hp]
  simp only [rootEnv, resolve, h1]

/-- **scope.top-level-snippet, `$name` in the template**: a dollar reference that is not a rune name (or any
    dollar reference when the runes option is `false`), whose store name denotes, at its place, a
    snippet of the root fragment, is rejected with `store_invalid_scoped_subscription`. -/
theorem snippet_store_template {r : RefOcc} (hr : r ∈ refOccs syn st c) (hd : r.isDollar = true)
    (hrune : RunesOff syn o c ∨ isBaseRuneName r.name = false)
    (hb : resolve r.occ.env (storeName r.name) = some (binds .snippet .template s.name)) :
    diag .store_invalid_scoped_subscription r.ref.span ∈ check syn st o c :=
  scoped_error (x := mkCtx syn st o c) hr (isStoreSub_iff.mpr ⟨hd, hrune.imp id .inl⟩)
    (.inr ⟨_, hb, by simp [binds], by simp [binds]⟩)

/-- **scope.top-level-snippet, `$name` in the instance script**: when no declaration of the module script has
    the name of the snippet, a reference `$name` is one whose store name is not declared; when the runes
    option is not `false`, and the name starts with a lowercase letter and `$name` is no rune name,
    the component is rejected with `global_reference_invalid` at the first reference `$name`, unless one of
    these references is an error of store.sub.scoped, with which it is rejected then (store.sub.global). -/
theorem snippet_store_script (hacc : Accepted syn st o c) (hs : Node.snippetBlock s ∈ c.fragment)
    (hm : (moduleFrame c).lookup s.name.name = none) {r : RefOcc} (hr : r ∈ refOccs syn st c)
    (hd : r.isDollar = true) (hn : storeName r.name = s.name.name) :
    topDecl st c r.name = none ∧
    (¬RunesOff syn o c → isBaseRuneName r.name = false →
      (∃ ch, s.name.name.toList.head? = some ch ∧ isAsciiLower ch = true) →
      ((∀ r' ∈ refOccs syn st c, r'.name = r.name → ¬Pkg03Scoping04.Scoped (mkCtx syn st o c) r') →
        ∃ r' ∈ refOccs syn st c, r'.name = r.name ∧ diag .global_reference_invalid r'.ref.span ∈ check syn st o c) ∧
      ∃ d ∈ check syn st o c, d.severity = .error ∧
        (d.code = .global_reference_invalid ∨ d.code = .store_invalid_scoped_subscription)) := by
  have h1 : topDecl st c r.name = none := by rw [(snippet_not_store hacc hs hn).1, hm]
  refine ⟨h1, fun h2 h3 h4 => ?_⟩
  exact global_error (x := mkCtx syn st o c) hr hd (.inr ⟨h3, h2, h1, by rw [hn]; exact h4⟩)

/-! ## Values -/

theorem two_members {α : Type} {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    x = y ∨ (∃ a b, l = a ++ x :: b ∧ y ∈ a) ∨ ∃ a b, l = a ++ y :: b ∧ x ∈ a := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    rcases List.mem_cons.mp hx with hx' | hx' <;> rcases List.mem_cons.mp hy with hy' | hy'
    · exact .inl (hx'.trans hy'.symm)
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hy'
      exact .inr (.inr ⟨z :: a, b, rfl, by rw [hx']; exact List.mem_cons_self⟩)
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hx'
      exact .inr (.inl ⟨z :: a, b, rfl, by rw [hy']; exact List.mem_cons_self⟩)
    · rcases ih hx' hy' with h | ⟨a, b, rfl, h⟩ | ⟨a, b, rfl, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨z :: a, b, rfl, List.mem_cons_of_mem _ h⟩)
      · exact .inr (.inr ⟨z :: a, b, rfl, List.mem_cons_of_mem _ h⟩)

/-- In an accepted component, two snippet blocks of the root fragment have different names. -/
theorem snippet_unique (hacc : Accepted syn st o c) {s' : SnippetBlock} (hs : Node.snippetBlock s ∈ c.fragment)
    (hs' : Node.snippetBlock s' ∈ c.fragment) (hn : s.name.name = s'.name.name) : s = s' := by
  have key : ∀ {s s' : SnippetBlock} {a b : List Node}, c.fragment = a ++ .snippetBlock s :: b →
      Node.snippetBlock s' ∈ a → s.name.name ≠ s'.name.name := by
    intro s s' a b he ha hn
    refine hacc s.name.span (Pkg03Scoping01.check_scope_duplicate syn st o c
      (F := Pkg03Scoping01.rootScoped st c) (.refl _) (fr := rootFrame st c)
      (env := [instanceFrame st c, moduleFrame c]) rfl (l₁ := fragDecls st .template a)
      (l₂ := fragDecls st .template b) (a := binds .snippet .template s'.name)
      (b := binds .snippet .template s.name) ?_ (List.mem_flatMap.mpr ⟨_, ha, List.mem_singleton.mpr rfl⟩)
      hn.symm rfl)
    simp only [rootFrame, plainFrame, fragDecls, he, List.flatMap_append, List.flatMap_cons, List.nil_append]
    rfl
  rcases two_members hs hs' with h | ⟨a, b, h1, h2⟩ | ⟨a, b, h1, h2⟩
  · exact Node.snippetBlock.inj h
  · exact absurd hn (key h1 h2)
  · exact absurd hn.symm (key h1 h2)

end

theorem bind_ok {α β : Type} {x : M α} {f : α → M β} {b : β} {σ σ' : St} (h : M.bind x f σ = (.ok b, σ')) :
    ∃ a σ₁, x σ = (.ok a, σ₁) ∧ f a σ₁ = (.ok b, σ') := by
  unfold M.bind at h
  cases hr : x σ with
  | mk r σ₁ =>
    rw [hr] at h
    cases r with
    | ok a => exact ⟨a, σ₁, rfl, h⟩
    | err e => cases h

/-- The snippets of a fragment have their values after `defSnippets`. -/
theorem defSnippets_values {ctx : Ctx} {a : Act} : ∀ {ns : List Node} {σ σ' : St},
    (∀ s s' l, Node.snippetBlock s ∈ ns → Node.snippetBlock s' ∈ ns → a.cellAt s.name = some l →
      a.cellAt s'.name = some l → s = s') →
    defSnippets ctx a ns σ = (.ok (), σ') →
    σ'.heap.length = σ.heap.length ∧
    (∀ s, Node.snippetBlock s ∈ ns → ∃ l, a.cellAt s.name = some l ∧
      ∀ cl, σ'.heap[l]? = some cl → cl.val = some (.snip ctx s)) ∧
    ∀ l, (∀ s, Node.snippetBlock s ∈ ns → a.cellAt s.name ≠ some l) → σ'.heap[l]? = σ.heap[l]?
  | [], σ, σ', _, h => by cases h; exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl⟩
  | nd :: ns, σ, σ', hi, h => by
    obtain ⟨_, σ₁, h1, h2⟩ := bind_ok h
    obtain ⟨k1, k2, k3⟩ := defSnippets_values
      (fun s s' l hs hs' => hi s s' l (List.mem_cons_of_mem _ hs) (List.mem_cons_of_mem _ hs')) h2
    cases nd with
    | snippetBlock t =>
      simp only [setIdent] at h1
      cases hc : a.cellAt t.name with
      | none => rw [hc] at h1; cases h1
      | some l =>
        rw [hc] at h1
        cases h1
        refine ⟨by rw [k1]; simp, fun s hs => ?_, fun l' hl' => ?_⟩
        · by_cases hsn : Node.snippetBlock s ∈ ns
          · exact k2 s hsn
          · have : s = t := by
              rcases List.mem_cons.mp hs with h | h
              · exact Node.snippetBlock.inj h
              · exact absurd h hsn
            subst this
            refine ⟨l, hc, fun cl hcl => ?_⟩
            rw [k3 l fun s' hs' he => hsn (by
              rw [hi s s' l List.mem_cons_self (List.mem_cons_of_mem _ hs') hc he]; exact hs')] at hcl
            simp only [List.getElem?_modify, ite_true, Option.map_eq_map, Option.map_eq_some_iff] at hcl
            obtain ⟨_, _, rfl⟩ := hcl
            rfl
        · rw [k3 l' fun s' hs' => hl' s' (List.mem_cons_of_mem _ hs')]
          have : l ≠ l' := by rintro rfl; exact hl' t List.mem_cons_self hc
          simp [this]
    | _ =>
      cases h1
      refine ⟨k1, fun s hs => ?_, fun l hl => k3 l fun s hs => hl s (List.mem_cons_of_mem _ hs)⟩
      rcases List.mem_cons.mp hs with h | h
      · cases h
      · exact k2 s h

section
variable {p : Program} {σ : St} {G : Gen}

/-- `instantiate` runs the instance script from the state in which `setup` ends. -/
theorem instantiate_new (f m : Nat) :
    instantiate G p (f + 1) m none = M.bind (orFail .crash p[m]?) fun u => M.bind get fun _ =>
      M.bind (setup G u m) fun (i, x, mod) =>
      M.bind (runScript G f u (scriptCtx u.comp i x mod) (itemsOf (instanceScript u.comp))) fun _ =>
      M.bind (runTags G f u (rootCtx i x mod) x.root true u.comp.fragment) fun _ =>
      M.bind (renderNodes G p f u (rootCtx i x mod) u.comp.fragment []) fun ts =>
      M.pure (.node .group i "instance" ts) := by
  unfold instantiate
  rfl

/-- **scope.top-level-snippet: the value of a snippet is available before any statement of the instance script
    runs.** When the instance script of a new instance starts (`setup`, `instantiate_new`), the name of every
    snippet block of the root fragment that does not start with `$` evaluates, in every statement `it` of the
    instance script that contains the name, to the snippet of this block of this instance. -/
theorem snippet_before_script (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {m : Nat} (hu : p[m]? = some u)
    {syn : JsSyntax} {o : CheckOptions} (hacc : Accepted syn u.st o u.comp)
    {i : Nat} {x : Instance} {mod : Act} {σ' : St} (h : setup G u m σ = (.ok (i, x, mod), σ'))
    {s : SnippetBlock} (hs : Node.snippetBlock s ∈ u.comp.fragment) (hd : s.name.name.startsWith "$" = false)
    {it : TopLevelItem} (hit : it ∈ itemsOf (instanceScript u.comp)) (hn : s.name.name ∈ u.codes.names (itemJs it))
    (f : Nat) : (eval G (f + 1) ((scriptCtx u.comp i x mod).env (itemJs it)) (.ref s.name.name) σ').1 = .ok (.snip (rootCtx i x mod) s) := by
  obtain ⟨_, g', _, hq⟩ := tri_setup hG g hu
  rw [h] at g' hq
  obtain ⟨h1, h2, h3, _⟩ := hq _ rfl
  simp only at g' h1 h2 h3
  have hx := g'.insts _ _ h1
  have hsite : SiteOk p σ' ((scriptCtx u.comp i x mod).at (itemJs it)) :=
    script_site g' h1 (by rw [h3]; exact h2) (by rw [h3]; exact hu) hit
  -- the run of `defSnippets` in `setup`
  obtain ⟨σ₄, h4⟩ : ∃ σ₄, defSnippets (rootCtx i x mod) x.root u.comp.fragment σ₄ = (.ok (), σ') := by
    unfold setup at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨_, _, _, h⟩ := bind_ok h
      obtain ⟨_, _, h5, h⟩ := bind_ok h
      cases h
      exact ⟨_, h5⟩
    · cases h
  have hcell : ∀ {i : Ident} {l : Loc}, x.root.cellAt i = some l → ∃ c, σ'.heap[l]? = some c ∧ c.var.name = i.name := by
    intro i l hl
    unfold Act.cellAt at hl
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨c, h1, _, _, h2, _⟩ := hx.root.2 y (List.mem_of_find?_eq_some hy)
    have := List.find?_some hy
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨c, h1, h2.trans this.1⟩
  obtain ⟨_, h5, _⟩ := defSnippets_values (fun s s' l hs hs' hl hl' => by
    obtain ⟨c, h1, h2⟩ := hcell hl
    obtain ⟨c', h1', h2'⟩ := hcell hl'
    rw [h1] at h1'; cases h1'
    exact snippet_unique hacc hs hs' (h2.symm.trans h2')) h4
  obtain ⟨l, h6, h7⟩ := h5 s hs
  obtain ⟨c, h8, _⟩ := hcell h6
  have hval := h7 c h8
  have hlk : look G ((scriptCtx u.comp i x mod).env (itemJs it)) s.name.name = .cell l := by
    rw [look_user hG g' (env := (scriptCtx u.comp i x mod).env (itemJs it)) (site_env hsite) (fun u' hu' n hn' => by
      have hm : p[x.m]? = some u' := hu'
      rw [h3, hu] at hm; cases hm
      rw [List.mem_singleton] at hn'; subst hn'; exact hn)]
    have := look_view (r := x.root) (topSnippet_found hacc hs hd) [x.script, mod]
    have h9 : x.root.cellAt (Binding.ident (binds .snippet .instance s.name)) = some l := h6
    rw [h9] at this
    exact this
  simp only [eval, readRef, hlk, M.bind, cellVal, h8, Option.bind_some, hval, record, M.pure]

end

end SvelteStatic.Pkg03Scoping07
