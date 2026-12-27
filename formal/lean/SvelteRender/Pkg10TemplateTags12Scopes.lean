/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: the bindings of declaration tags in nested fragments, the
  lifetime of the instances, and the temporal dead zone through deriveds.

  * decl.before-use: `nodes_use`, `nested_use`: every node of the fragment, at every position and at every depth, sees the
    bindings of its tags, unless a fragment or an each block in between declares the name;
  * decl.evaluate-once, decl.state: `instance_kept_or_new`: a click keeps the scope of every instance that stays, and an
    instance that it creates has new cells;
  * decl.tdz: `tdz_through`: an initializer that comes to a binding of a later declarator, directly or through any number of
    deriveds, throws.
-/
import SvelteRender.Pkg10TemplateTags12Reqs

namespace SvelteRender.Pkg10TemplateTags12

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Pat referenceError)

set_option autoImplicit false

/-! ## decl.before-use -/

theorem scope_undeclared {y : String} {env : Scope} : ∀ (ds : List Dcl) (c : Nat), (∀ d ∈ ds, y ∉ d.names) →
    (scopeOf c ds ++ env).lookup y = env.lookup y
  | [], _, _ => rfl
  | d :: ds, c, h => by
    simp only [scopeOf, List.append_assoc, lookup_append, lookup_names, h d (by simp), ite_false, Option.none_or]
    rw [← lookup_append]
    exact scope_undeclared ds (c + 1) fun d' h' => h d' (List.mem_cons_of_mem _ h')

/-- The fragment `ms` has an instance with the scope `env'` and the nodes `ks` in the instance `x` of the fragment `ns`, as
    in `Sub`, and nothing between them declares the name `y`: no tag of `ms` or of a fragment around it, except those of
    `ns`, and no each block. -/
inductive SubV (C : Cfg) (y : String) : List Nd → In → List Nd → Scope → List In → Prop
  | here {ns : List Nd} {env : Scope} {ks : List In} : SubV C y ns (.frag env ks) ns env ks
  | el {ns kids ms : List Nd} {env env' : Scope} {xs ks : List In} {i : Nat} {t : String} {f : In} :
      ns[i]? = some (.el t kids) → xs[i]? = some (.el f) → (∀ d ∈ C.dcls (tagsOf kids), y ∉ d.names) →
      SubV C y kids f ms env' ks → SubV C y ns (.frag env xs) ms env' ks
  | ifb {ns a b ms : List Nd} {env env' : Scope} {xs ks : List In} {i : Nat} {e : TE} {ds : List Dep} {v : Bool} {f : In} :
      ns[i]? = some (.ifb e a b) → xs[i]? = some (.ifb ds v f) →
      (∀ d ∈ C.dcls (tagsOf (if v then a else b)), y ∉ d.names) → SubV C y (if v then a else b) f ms env' ks →
      SubV C y ns (.frag env xs) ms env' ks
  | each {ns body ms : List Nd} {env env' env'' : Scope} {xs ks fs : List In} {i j : Nat} {e : TE} {p : Pat}
      {idx : Option String} {ds : List Dep} {f : In} : ns[i]? = some (.each e p idx body) →
      xs[i]? = some (.each ds fs) → fs[j]? = some (.item env'' f) → (∀ d ∈ itemDcls e p idx j, y ∉ d.names) →
      (∀ d ∈ C.dcls (tagsOf body), y ∉ d.names) → SubV C y body f ms env' ks → SubV C y ns (.frag env xs) ms env' ks

theorem SubV.sub {C : Cfg} {y : String} {ns ms : List Nd} {x : In} {env : Scope} {ks : List In}
    (h : SubV C y ns x ms env ks) : Sub ns x ms env ks := by
  induction h with
  | here => exact .here
  | el h1 h2 _ _ ih => exact .el h1 h2 ih
  | ifb h1 h2 _ _ ih => exact .ifb h1 h2 ih
  | each h1 h2 h3 _ _ _ ih => exact .each h1 h2 h3 ih

/-- The name refers in the nested fragment to what it refers to in the fragment around it. -/
theorem subV_lookup {C : Cfg} {fr : Bool} {s : Store} {y : String} {ns ms : List Nd} {x : In} {env' : Scope} {ks : List In}
    (h : SubV C y ns x ms env' ks) : ∀ {env env0 : Scope} {xs : List In}, OkF C fr s ns env x → x = .frag env0 xs →
    env'.lookup y = env0.lookup y := by
  induction h with
  | here => intro env env0 xs _ e; cases e; rfl
  | el h1 h2 h3 _ ih =>
    rintro env env0 xs ⟨c, _, _, k1, _, _, k4⟩ e
    cases e; cases k1
    obtain ⟨x, q1, q2⟩ := okL_get k4 h1
    rw [h2] at q1; cases q1
    unfold OkN at q2
    obtain ⟨f, e, q⟩ := q2
    cases e
    have q' := q
    obtain ⟨c1, env1, ks1, rfl, rfl, _⟩ := q'
    rw [ih q rfl, scope_undeclared _ _ h3]
  | @ifb _ _ _ _ _ _ _ _ _ _ _ v _ h1 h2 h3 _ ih =>
    rintro env env0 xs ⟨c, _, _, k1, _, _, k4⟩ e
    cases e; cases k1
    obtain ⟨x, q1, q2⟩ := okL_get k4 h1
    rw [h2] at q1; cases q1
    unfold OkN at q2
    obtain ⟨ds, v', f, e, _, q3, q4⟩ := q2
    cases e
    cases v with
    | true =>
      have q := q3 rfl
      have q' := q
      obtain ⟨c1, env1, ks1, rfl, rfl, _⟩ := q'
      rw [ih q rfl]; exact scope_undeclared _ _ h3
    | false =>
      have q := q4 rfl
      have q' := q
      obtain ⟨c1, env1, ks1, rfl, rfl, _⟩ := q'
      rw [ih q rfl]; exact scope_undeclared _ _ h3
  | each h1 h2 h3 h4 h5 _ ih =>
    rintro env env0 xs ⟨c, _, _, k1, _, _, k4⟩ e
    cases e; cases k1
    obtain ⟨x, q1, q2⟩ := okL_get k4 h1
    rw [h2] at q1; cases q1
    unfold OkN at q2
    obtain ⟨ds, fs, e, _, q3⟩ := q2
    cases e
    obtain ⟨c1, env1, g, e1, e2, _, q⟩ := q3 _ _ h3
    cases e1
    have q' := q
    obtain ⟨c2, env2, ks2, rfl, rfl, _⟩ := q'
    rw [ih q rfl, scope_undeclared _ _ h5, e2, scope_undeclared _ _ h4]

/-- What every node of an instance of a fragment with the scope `env` shows: a text, an if block and an each block show the
    text, the branch and the number of items that their expressions give in this scope for the current values, and the
    handler of a button has this scope. -/
def NodesCurrent (s : Store) (ms : List Nd) (env : Scope) (ks : List In) : Prop :=
  (∀ (p : Nat) (e : TE), ms[p]? = some (.text e) → ∃ ds t, ks[p]? = some (.text ds t) ∧ Gives s env (textP e) t) ∧
  (∀ (p : Nat) (e : TE) (a b : List Nd), ms[p]? = some (.ifb e a b) →
    ∃ ds v f, ks[p]? = some (.ifb ds v f) ∧ Gives s env (testP e) v) ∧
  (∀ (p : Nat) (e : TE) (pat : Pat) (idx : Option String) (body : List Nd), ms[p]? = some (.each e pat idx body) →
    ∃ ds fs, ks[p]? = some (.each ds fs) ∧ Gives s env (countP e) fs.length) ∧
  ∀ (p : Nat) (name : String) (acts : List (String × TE)), ms[p]? = some (.btn name acts) → ks[p]? = some (.btn env)

theorem nodes_current {C : Cfg} {s : Store} (g : Good s) {ms : List Nd} {env : Scope} {ks : List In}
    (h : OkL C true s ms env ks) : NodesCurrent s ms env ks := by
  refine ⟨fun p e hp => texts_ok g h hp, fun p e a b hp => ?_, fun p e pat idx body hp => ?_, fun p n acts hp => ?_⟩
  · obtain ⟨x, h1, h2⟩ := okL_get h hp
    unfold OkN at h2
    obtain ⟨ds, v, f, rfl, k, _⟩ := h2
    exact ⟨ds, v, f, h1, k.gives g⟩
  · obtain ⟨x, h1, h2⟩ := okL_get h hp
    unfold OkN at h2
    obtain ⟨ds, fs, rfl, k, _⟩ := h2
    exact ⟨ds, fs, h1, k.gives g⟩
  · obtain ⟨x, h1, h2⟩ := okL_get h hp
    unfold OkN at h2
    rw [h1, h2]

/-- **decl.before-use** for every node: in every state of a component, all nodes of an instance of a fragment, at every
    position, so also before the tags, are evaluated in the scope that has the bindings of all its tags, and show the
    current values. -/
theorem nodes_use {C : Cfg} {ns ms : List Nd} {σ : Vals} {x : In} {s : Store} {env : Scope} {ks : List In}
    (h : Reach C ns σ x s) (hs : Sub ns x ms env ks) :
    (∃ c outer, env = scopeOf c (C.dcls (tagsOf ms)) ++ outer) ∧ NodesCurrent s ms env ks := by
  obtain ⟨g, c, outer, h1, _, h3⟩ := sub_good h hs
  exact ⟨⟨c, outer, h1⟩, nodes_current g h3⟩

/-- **decl.before-use** at every depth: a name `y` that a tag of a fragment declares refers to the binding of this tag (the
    cell `c + i`) also in the elements, the branches and the items in the fragment, at every position, unless something in
    between declares the name; and a text there that reads `y` shows its current value. -/
theorem nested_use {C : Cfg} {ns ms : List Nd} {σ : Vals} {x : In} {s : Store} {env : Scope} {ks : List In}
    (h : Reach C ns σ x s) (hs : Sub ns x ms env ks) : ∃ c outer, env = scopeOf c (C.dcls (tagsOf ms)) ++ outer ∧
      ∀ y, (∃ d ∈ C.dcls (tagsOf ms), y ∈ d.names) → ∃ i d, (C.dcls (tagsOf ms))[i]? = some d ∧ y ∈ d.names ∧
        ∀ (ms' : List Nd) (env' : Scope) (ks' : List In), SubV C y ms (.frag env ks) ms' env' ks' →
          env'.lookup y = some (c + i) ∧ NodesCurrent s ms' env' ks' ∧
          ∀ (p : Nat), ms'[p]? = some (.text (.var y)) → ∃ ds v, ks'[p]? = some (.text ds (textOf v)) ∧
            (¬ Assigned s (c + i) y → Now s (c + i) y v) := by
  obtain ⟨g, c, outer, h1, h2, h3⟩ := sub_good h hs
  refine ⟨c, outer, h1, fun y hy => ?_⟩
  obtain ⟨i, d, k1, k2, k3, _⟩ := scope_declared (outer := outer) (C.dcls (tagsOf ms)) c hy
  rw [← h1] at k3
  refine ⟨i, d, k1, k2, fun ms' env' ks' hv => ?_⟩
  have ok : OkF C true s ms outer (.frag env ks) := ⟨c, env, ks, rfl, h1, h2, h3⟩
  have hl : env'.lookup y = some (c + i) := (subV_lookup hv ok rfl).trans k3
  obtain ⟨_, _, _, _, h3'⟩ := sub_ok hv.sub ok
  refine ⟨hl, nodes_current g h3', fun p hp => ?_⟩
  obtain ⟨ds, t, q1, q2⟩ := texts_ok g h3' hp
  obtain ⟨c', v, m1, rfl, m3⟩ := text_gives q2
  rw [hl] at m1; cases m1
  exact ⟨ds, v, q1, m3⟩

/-! ## decl.evaluate-once, decl.state: the lifetime of the instances -/

/-- A step from a fragment to one in it: the content of the element number `i`, the branch `v` of the if block number `i`,
    or the item number `j` of the each block number `i`. -/
inductive Stp where
  | el (i : Nat)
  | ifb (i : Nat) (v : Bool)
  | each (i j : Nat)

/-- `Sub` with the place of the instance. -/
inductive SubP : List Nd → In → List Stp → List Nd → Scope → List In → Prop
  | here {ns : List Nd} {env : Scope} {ks : List In} : SubP ns (.frag env ks) [] ns env ks
  | el {ns kids ms : List Nd} {env env' : Scope} {xs ks : List In} {i : Nat} {t : String} {f : In} {P : List Stp} :
      ns[i]? = some (.el t kids) → xs[i]? = some (.el f) → SubP kids f P ms env' ks →
      SubP ns (.frag env xs) (.el i :: P) ms env' ks
  | ifb {ns a b ms : List Nd} {env env' : Scope} {xs ks : List In} {i : Nat} {e : TE} {ds : List Dep} {v : Bool} {f : In}
      {P : List Stp} : ns[i]? = some (.ifb e a b) → xs[i]? = some (.ifb ds v f) →
      SubP (if v then a else b) f P ms env' ks → SubP ns (.frag env xs) (.ifb i v :: P) ms env' ks
  | each {ns body ms : List Nd} {env env' env'' : Scope} {xs ks fs : List In} {i j : Nat} {e : TE} {p : Pat}
      {idx : Option String} {ds : List Dep} {f : In} {P : List Stp} : ns[i]? = some (.each e p idx body) →
      xs[i]? = some (.each ds fs) → fs[j]? = some (.item env'' f) → SubP body f P ms env' ks →
      SubP ns (.frag env xs) (.each i j :: P) ms env' ks

/-- Every instance has a place. -/
theorem Sub.place {ns ms : List Nd} {x : In} {env : Scope} {ks : List In} (h : Sub ns x ms env ks) :
    ∃ P, SubP ns x P ms env ks := by
  induction h with
  | here => exact ⟨_, .here⟩
  | el h1 h2 _ ih => exact ⟨_, .el h1 h2 ih.choose_spec⟩
  | ifb h1 h2 _ ih => exact ⟨_, .ifb h1 h2 ih.choose_spec⟩
  | each h1 h2 h3 _ ih => exact ⟨_, .each h1 h2 h3 ih.choose_spec⟩

/-- The scope of an instance whose declarators have cells from `n` on. -/
def New (C : Cfg) (n : Nat) (ms : List Nd) (env : Scope) : Prop :=
  ∃ c outer, env = scopeOf c (C.dcls (tagsOf ms)) ++ outer ∧ n ≤ c

/-- Every instance of a fragment in `f` has the scope that the instance at its place in `old` has, or, if there is no
    instance at this place, new cells. -/
def KeepF (C : Cfg) (ns : List Nd) (old : Option In) (n : Nat) (f : In) : Prop :=
  ∀ P ms env' ks', SubP ns f P ms env' ks' → (∃ o ks, old = some o ∧ SubP ns o P ms env' ks) ∨
    ((∀ o env ks, old = some o → ¬ SubP ns o P ms env ks) ∧ New C n ms env')

/-- The old content of an item. -/
def oldItem : Option In → Option In
  | some (.item _ f) => some f
  | _ => none

/-- `KeepF` for the fragments of a node. -/
def KeepN (C : Cfg) (old : Option In) (n : Nat) (x : In) : Nd → Prop
  | .el _ kids => ∀ f, x = .el f → KeepF C kids (oldEl old) n f
  | .ifb _ a b => ∀ ds v f, x = .ifb ds v f → KeepF C (if v then a else b) (oldIf v old) n f
  | .each _ _ _ body => ∀ (ds : List Dep) (fs : List In) (j : Nat) (env : Scope) (f : In), x = .each ds fs → fs[j]? = some (.item env f) →
      KeepF C body (oldItem (oldItems old)[j]?) n f
  | _ => True

theorem KeepF.mono {C : Cfg} {ns : List Nd} {old : Option In} {n m : Nat} {f : In} (h : KeepF C ns old m f) (hn : n ≤ m) :
    KeepF C ns old n f := fun P ms env ks k => (h P ms env ks k).imp id
  fun ⟨q, c, o, e, hc⟩ => ⟨q, c, o, e, Nat.le_trans hn hc⟩

theorem KeepN.mono {C : Cfg} {old : Option In} {n m : Nat} {x : In} (hn : n ≤ m) : ∀ {nd : Nd}, KeepN C old m x nd →
    KeepN C old n x nd
  | .el _ _, h => fun f e => (h f e).mono hn
  | .ifb _ _ _, h => fun ds v f e => (h ds v f e).mono hn
  | .each _ _ _ _, h => fun ds fs j env f e e' => (h ds fs j env f e e').mono hn
  | .text _, _ => trivial
  | .btn _ _, _ => trivial
  | .tag _, _ => trivial

/-- A fragment whose old instance has the nodes `olds` (none for a new instance), from its nodes. `hh` is about the
    fragment itself. -/
theorem keep_frag {C : Cfg} {ns : List Nd} {old : Option In} {olds xs : List In} {n : Nat} {env : Scope}
    (ho : ∀ o env0 ks, o = .frag env0 ks → old = some o → ks = olds) (hn : olds = [] ∨ ∃ env0, old = some (.frag env0 olds))
    (hh : (∃ o ks, old = some o ∧ SubP ns o [] ns env ks) ∨ ((∀ o env ks, old = some o → ¬ SubP ns o [] ns env ks) ∧ New C n ns env))
    (h : ∀ (i : Nat) (nd : Nd) (x : In), ns[i]? = some nd → xs[i]? = some x → KeepN C olds[i]? n x nd) :
    KeepF C ns old n (.frag env xs) := by
  intro P ms env' ks' k
  cases k with
  | here => exact hh
  | @el _ kids _ _ _ _ _ i t f P h1 h2 h3 =>
    rcases h i _ _ h1 h2 f rfl P ms env' ks' h3 with ⟨o, ks, e, q⟩ | ⟨q, m⟩
    · left
      cases hx : olds[i]? with
      | none => rw [hx] at e; cases e
      | some a =>
        rw [hx] at e
        cases a <;> cases e
        rcases hn with rfl | ⟨env0, hn⟩
        · simp at hx
        · exact ⟨_, ks, hn, .el h1 hx q⟩
    · refine .inr ⟨fun o env ks e k => ?_, m⟩
      cases k with
      | el m1 m2 m3 =>
        rw [h1] at m1; cases m1
        have := ho _ _ _ rfl e
        subst this
        exact q _ _ _ (by rw [m2]; rfl) m3
  | @ifb _ a b _ _ _ _ _ i t ds v f P h1 h2 h3 =>
    rcases h i _ _ h1 h2 ds v f rfl P ms env' ks' h3 with ⟨o, ks, e, q⟩ | ⟨q, m⟩
    · left
      cases hx : olds[i]? with
      | none => rw [hx] at e; cases e
      | some a =>
        rw [hx] at e
        cases a with
        | ifb ds' v' f' =>
          simp only [oldIf] at e
          split at e
          · next hv =>
            cases e; subst hv
            rcases hn with rfl | ⟨env0, hn⟩
            · simp at hx
            · exact ⟨_, ks, hn, .ifb h1 hx q⟩
          · cases e
        | _ => cases e
    · refine .inr ⟨fun o env ks e k => ?_, m⟩
      cases k with
      | ifb m1 m2 m3 =>
        rw [h1] at m1; cases m1
        have := ho _ _ _ rfl e
        subst this
        exact q _ _ _ (by rw [m2]; simp [oldIf]) m3
  | @each _ body _ _ _ env'' _ _ fs i j t p idx ds f P h1 h2 h3 h4 =>
    rcases h i _ _ h1 h2 ds fs j env'' f rfl h3 P ms env' ks' h4 with ⟨o, ks, e, q⟩ | ⟨q, m⟩
    · left
      cases hx : olds[i]? with
      | none => rw [hx] at e; simp [oldItems, oldItem] at e
      | some a =>
        rw [hx] at e
        cases a with
        | each ds' fs' =>
          simp only [oldItems] at e
          cases hy : fs'[j]? with
          | none => rw [hy] at e; cases e
          | some b =>
            rw [hy] at e
            cases b <;> cases e
            rcases hn with rfl | ⟨env0, hn⟩
            · simp at hx
            · exact ⟨_, ks, hn, .each h1 hx hy q⟩
        | _ => simp [oldItems, oldItem] at e
    · refine .inr ⟨fun o env ks e k => ?_, m⟩
      cases k with
      | each m1 m2 m3 m4 =>
        rw [h1] at m1; cases m1
        have := ho _ _ _ rfl e
        subst this
        exact q _ _ _ (by rw [m2]; simp [oldItems, m3, oldItem]) m4

theorem andThen_ok {α β : Type} {r : Res α} {f : α → Store → Res β} {b : β} {t : Store} (h : r.andThen f = (.ok b, t)) :
    ∃ a s1, r = (.ok a, s1) ∧ f a s1 = (.ok b, t) := by
  obtain ⟨r, s1⟩ := r
  cases r with
  | error e => cases h
  | ok a => exact ⟨a, s1, rfl, h⟩

theorem evo_len {s t : Store} (h : Evo s t) : s.cells.length ≤ t.cells.length := by
  refine Nat.le_of_not_lt fun q => ?_
  obtain ⟨a, h1, _⟩ := h _ _ (List.getElem?_eq_getElem q)
  have := lt_of_get h1
  omega

theorem effect_len {α : Type} {C : Cfg} {env : Scope} {p : P α} {old : Option (List Dep × α)} {s t : Store}
    {r : List Dep × α} (h : effect C env p old s = (.ok r, t)) : s.cells.length ≤ t.cells.length := by
  have go : ∀ {s : Store} {r : List Dep × α}, ((C.run env p s).andThen fun r s => (.ok (r.2, r.1), s)) = (.ok r, t) →
      s.cells.length ≤ t.cells.length := by
    intro s r h
    obtain ⟨a, s1, h1, h2⟩ := andThen_ok h
    cases h2
    have := evo_len (run_spec C env p s).1.ex.evo
    rw [h1] at this; exact this
  unfold effect at h
  split at h
  · exact go h
  · next o =>
    obtain ⟨a, s1, h1, h2⟩ := andThen_ok h
    have := evo_len (check_spec (get_spec C.depth []) o.1 s).1.ex.evo
    rw [h1] at this
    refine Nat.le_trans this ?_
    split at h2
    · cases h2; exact Nat.le_refl _
    · exact go h2

/-- What the creation or the update of the nodes of a fragment does. -/
def KeepsL (C : Cfg) (ns : List Nd) (olds : List In) (s : Store) (xs : List In) (t : Store) : Prop :=
  s.cells.length ≤ t.cells.length ∧
    ∀ (i : Nat) (nd : Nd) (x : In), ns[i]? = some nd → xs[i]? = some x → KeepN C olds[i]? s.cells.length x nd

theorem frag_keeps {C : Cfg} {ns : List Nd} {env : Scope} {old : Option In} {s t : Store} {f : In}
    (ih : ∀ {env olds s xs t}, upL C ns env olds s = (.ok xs, t) → KeepsL C ns olds s xs t)
    (h : frag C (tagsOf ns) env (upL C ns) old s = (.ok f, t)) :
    s.cells.length ≤ t.cells.length ∧ KeepF C ns old s.cells.length f := by
  have new : (∀ env0 ks, old ≠ some (.frag env0 ks)) → ((declare C (tagsOf ns) env s).andThen fun env' s =>
      (upL C ns env' [] s).andThen fun ks s => (.ok (.frag env' ks), s)) = (.ok f, t) →
      s.cells.length ≤ t.cells.length ∧ KeepF C ns old s.cells.length f := by
    intro hne h
    obtain ⟨env1, s1, h1, h2⟩ := andThen_ok h
    obtain ⟨xs, s2, h3, h4⟩ := andThen_ok h2
    cases h4
    have k := declare_spec C (tagsOf ns) env s
    rw [h1] at k
    have l1 := evo_len k.1.evo
    obtain ⟨l2, l3⟩ := ih h3
    refine ⟨Nat.le_trans l1 l2, keep_frag (olds := []) (fun o env0 ks e e' => absurd (e' ▸ congrArg some e) (hne env0 ks))
      (.inl rfl) (.inr ⟨fun o env ks e k => ?_, _, env, (k.2 env1 rfl).1, Nat.le_refl _⟩) fun i nd x hn hx => (l3 i nd x hn hx).mono l1⟩
    cases k; exact hne _ _ e
  unfold frag at h
  split at h
  · next env' kids =>
    obtain ⟨xs, s1, h1, h2⟩ := andThen_ok h
    cases h2
    obtain ⟨l2, l3⟩ := ih h1
    exact ⟨l2, keep_frag (olds := kids) (fun o env0 ks e e' => by cases e; cases e'; rfl) (.inr ⟨env', rfl⟩)
      (.inl ⟨_, kids, rfl, .here⟩) l3⟩
  · next hne => exact new (fun env0 ks e => hne env0 ks e) h

theorem loop_each {f : Nat → Option In → Store → Res In}
    (hf : ∀ {i old s x t}, f i old s = (.ok x, t) → s.cells.length ≤ t.cells.length) :
    ∀ (n i : Nat) (olds : List In) {s t : Store} {xs : List In}, loop f i n olds s = (.ok xs, t) →
      s.cells.length ≤ t.cells.length ∧ ∀ (j : Nat) (x : In), xs[j]? = some x →
        ∃ s1 t1, f (i + j) olds[j]? s1 = (.ok x, t1) ∧ s.cells.length ≤ s1.cells.length
  | 0, i, olds, s, t, xs, h => by cases h; exact ⟨Nat.le_refl _, fun j x h => by simp at h⟩
  | n + 1, i, olds, s, t, xs, h => by
    unfold loop at h
    obtain ⟨x, s1, h1, h2⟩ := andThen_ok h
    obtain ⟨ys, s2, h3, h4⟩ := andThen_ok h2
    cases h4
    have l1 := hf h1
    obtain ⟨l2, l3⟩ := loop_each hf n (i + 1) olds.tail h3
    refine ⟨Nat.le_trans l1 l2, fun j y hj => ?_⟩
    cases j with
    | zero => cases hj; exact ⟨s, s1, by rw [← List.head?_eq_getElem?]; exact h1, Nat.le_refl _⟩
    | succ j =>
      obtain ⟨s3, t3, k1, k2⟩ := l3 j y hj
      refine ⟨s3, t3, ?_, Nat.le_trans l1 k2⟩
      rw [List.getElem?_tail] at k1
      rw [show i + (j + 1) = i + 1 + j by omega]; exact k1

theorem item_keeps {C : Cfg} {body : List Nd} {ds : List Dcl} {env : Scope} {old : Option In} {s t : Store} {x : In}
    (ih : ∀ {env olds s xs t}, upL C body env olds s = (.ok xs, t) → KeepsL C body olds s xs t)
    (h : item ds env (fun env' => frag C (tagsOf body) env' (upL C body)) old s = (.ok x, t)) :
    s.cells.length ≤ t.cells.length ∧ ∀ env1 f, x = .item env1 f → KeepF C body (oldItem old) s.cells.length f := by
  have new : ∀ env', oldItem old = none → ((frag C (tagsOf body) env' (upL C body) none (s.derive env ds)).andThen
      fun f s => (.ok (.item env' f), s)) = (.ok x, t) → s.cells.length ≤ t.cells.length ∧ ∀ env1 f, x = .item env1 f →
      KeepF C body (oldItem old) s.cells.length f := by
    intro env' hne h
    obtain ⟨f, s1, h1, h2⟩ := andThen_ok h
    cases h2
    obtain ⟨l1, l2⟩ := frag_keeps ih h1
    have l0 : s.cells.length ≤ (s.derive env ds).cells.length := by simp [Store.derive]
    refine ⟨Nat.le_trans l0 l1, fun env1 f e => ?_⟩
    cases e; rw [hne]; exact l2.mono l0
  unfold item at h
  split at h
  · next env' f0 =>
    obtain ⟨f, s1, h1, h2⟩ := andThen_ok h
    cases h2
    obtain ⟨l1, l2⟩ := frag_keeps ih h1
    exact ⟨l1, fun env1 f e => by cases e; exact l2⟩
  · next hne =>
    have he : oldItem old = none := by
      unfold oldItem
      split
      · next e f => exact absurd rfl (hne e f)
      · rfl
    exact new _ he h

mutual
theorem upN_keeps {C : Cfg} : ∀ (nd : Nd) {env : Scope} {old : Option In} {s t : Store} {x : In},
    upN C nd env old s = (.ok x, t) → s.cells.length ≤ t.cells.length ∧ KeepN C old s.cells.length x nd
  | .text e, env, old, s, t, x, h => by
    unfold upN at h
    obtain ⟨r, s1, h1, h2⟩ := andThen_ok h
    cases h2; exact ⟨effect_len h1, trivial⟩
  | .el n kids, env, old, s, t, x, h => by
    unfold upN at h
    obtain ⟨f, s1, h1, h2⟩ := andThen_ok h
    cases h2
    obtain ⟨l1, l2⟩ := frag_keeps (fun h => upL_keeps kids h) h1
    exact ⟨l1, fun f e => by cases e; exact l2⟩
  | .btn _ _, env, old, s, t, x, h => by unfold upN at h; cases h; exact ⟨Nat.le_refl _, trivial⟩
  | .tag _, env, old, s, t, x, h => by unfold upN at h; cases h; exact ⟨Nat.le_refl _, trivial⟩
  | .ifb e a b, env, old, s, t, x, h => by
    unfold upN at h
    obtain ⟨r, s1, h1, h2⟩ := andThen_ok h
    obtain ⟨f, s2, h3, h4⟩ := andThen_ok h2
    cases h4
    have l0 := effect_len h1
    obtain ⟨rd, v⟩ := r
    cases v with
    | true =>
      obtain ⟨l1, l2⟩ := frag_keeps (fun h => upL_keeps a h) h3
      exact ⟨Nat.le_trans l0 l1, fun ds v f e => by cases e; exact l2.mono l0⟩
    | false =>
      obtain ⟨l1, l2⟩ := frag_keeps (fun h => upL_keeps b h) h3
      exact ⟨Nat.le_trans l0 l1, fun ds v f e => by cases e; exact l2.mono l0⟩
  | .each coll pat idx body, env, old, s, t, x, h => by
    unfold upN at h
    obtain ⟨r, s1, h1, h2⟩ := andThen_ok h
    obtain ⟨fs, s2, h3, h4⟩ := andThen_ok h2
    cases h4
    have l0 := effect_len h1
    obtain ⟨l1, l2⟩ := loop_each (fun h => (item_keeps (fun h => upL_keeps body h) h).1) _ _ _ h3
    refine ⟨Nat.le_trans l0 l1, fun ds fs' j env1 f e hj => ?_⟩
    cases e
    obtain ⟨s3, t3, k1, k2⟩ := l2 j _ hj
    exact ((item_keeps (fun h => upL_keeps body h) k1).2 env1 f rfl).mono (Nat.le_trans l0 k2)
theorem upL_keeps {C : Cfg} : ∀ (ns : List Nd) {env : Scope} {olds : List In} {s t : Store} {xs : List In},
    upL C ns env olds s = (.ok xs, t) → KeepsL C ns olds s xs t
  | [], env, olds, s, t, xs, h => by
    unfold upL at h; cases h; exact ⟨Nat.le_refl _, fun i nd x h => by simp at h⟩
  | nd :: ns, env, olds, s, t, xs, h => by
    unfold upL at h
    obtain ⟨x, s1, h1, h2⟩ := andThen_ok h
    obtain ⟨ys, s2, h3, h4⟩ := andThen_ok h2
    cases h4
    obtain ⟨l1, l2⟩ := upN_keeps nd h1
    obtain ⟨l3, l4⟩ := upL_keeps ns h3
    refine ⟨Nat.le_trans l1 l3, fun i nd' x' hn hx => ?_⟩
    cases i with
    | zero => cases hn; cases hx; rw [← List.head?_eq_getElem?]; exact l2
    | succ i =>
      have := l4 i nd' x' hn hx
      rw [List.getElem?_tail] at this
      exact this.mono l1
end

/-- **decl.evaluate-once**, **decl.state**: the lifetime of the bindings. Let `P` be the place of an instance of a fragment
    after a click. Either there was an instance at this place before the click, and it has the same scope: its bindings are
    the same cells, and nothing was initialized again; or there was none, for example since the test of the if block has
    changed, or the each block has a new item: then its declarators have cells `c`, `c + 1`, ... that did not exist before,
    and none of their initializers had run. With `evaluate_once`, they have run once after the click. -/
theorem instance_kept_or_new {C : Cfg} {ns ms : List Nd} {σ : Vals} {x x' : In} {s s' : Store} (h : Reach C ns σ x s)
    {k : Nat} (hk : click C ns (scriptScope σ) k x s = (.ok x', s')) {P : List Stp} {env : Scope} {ks : List In}
    (hP : SubP ns x' P ms env ks) : (∃ ks0, SubP ns x P ms env ks0) ∨
      ((¬ ∃ env0 ks0, SubP ns x P ms env0 ks0) ∧ ∃ c outer, env = scopeOf c (C.dcls (tagsOf ms)) ++ outer ∧
        ∀ i, s.cells[c + i]? = none ∧ runs (c + i) s.log = 0) := by
  unfold click at hk
  split at hk
  · next b _ =>
    have l := evo_len (assigns_acts C b.1 b.2 s).evo
    have g := (session_inv h).good
    rcases (frag_keeps (fun h => upL_keeps ns h) hk).2 P ms env ks hP with ⟨o, ks0, e, q⟩ | ⟨q, c, outer, e, hc⟩
    · cases e; exact .inl ⟨ks0, q⟩
    · refine .inr ⟨fun ⟨env0, ks0, m⟩ => q x env0 ks0 rfl m, c, outer, e, fun i => ?_⟩
      have hn : s.cells[c + i]? = none := List.getElem?_eq_none (by omega)
      refine ⟨hn, runs_zero fun e he h => ?_⟩
      obtain ⟨a, k1, _⟩ := g.log e he
      rw [h, hn] at k1; cases k1
  · cases hk; exact .inl ⟨ks, hP⟩

/-! ## decl.tdz -/

/-- The read of the name `y` in the store `s`, where the deriveds `b` are running, comes to a binding in its temporal dead
    zone, in the store `s'`: `y` is a binding that is not initialized, or a derived that has not run, and the evaluation of
    whose initializer comes to such a read. -/
inductive Dead : Nat → List Nat → Scope → String → Store → Store → Prop
  | here {n : Nat} {b : List Nat} {env : Scope} {y : String} {c : Nat} {s : Store} : env.lookup y = some c → c ∉ b →
      s.cells[c]? = some .uninit → Dead (n + 1) b env y s s
  | derived {n : Nat} {b : List Nat} {env env0 : Scope} {x y : String} {c : Nat} {d : Dcl} {sl : Slots} {s s1 s2 : Store} :
      env.lookup x = some c → c ∉ b → s.cells[c]? = some (.comp d env0 sl none) →
      Comes (look (get n (c :: b)) env0) d.prog s y s1 → Dead n (c :: b) env0 y s1 s2 → Dead (n + 1) b env x s s2

theorem dead_throws {n : Nat} {b : List Nat} {env : Scope} {y : String} {s s' : Store} (h : Dead n b env y s s') :
    look (get n b) env y s = (.error referenceError, s') := by
  induction h with
  | here hl hb hu =>
    unfold look
    rw [hl]
    simp only [get, hb, ite_false, hu, Store.rd, Cell.slots, Slots.empty, List.lookup_nil, Res.andThen]
  | derived hl hb hc hy _ ih =>
    unfold look
    rw [hl]
    unfold get
    have hr := comes_throws hy ih
    simp only [hb, ite_false, hc, rerun, hr, Res.andThen]

/-- **decl.tdz**, also through deriveds: let `pre` be the declarators that are evaluated before `d`, without an exception. If
    the evaluation of `d` comes to the read of a binding in its temporal dead zone, or of a derived whose evaluation comes
    to one, at any depth (`Dead`), then the creation of the instance throws a ReferenceError. -/
theorem tdz_through {C : Cfg} {tags : List Tg} {env : Scope} {s s1 s2 s3 : Store} {pre post : List Dcl} {d : Dcl}
    (hs : C.dcls tags = pre ++ d :: post) (he : C.eager d = true)
    (hpre : declareL C (scopeOf s.cells.length (C.dcls tags) ++ env) s.cells.length pre (s.reserve (C.dcls tags).length)
      = (.ok (), s1)) {y : String}
    (hy : Comes (look (get C.depth []) (scopeOf s.cells.length (C.dcls tags) ++ env)) d.prog s1 y s2)
    (hd : Dead C.depth [] (scopeOf s.cells.length (C.dcls tags) ++ env) y s2 s3) :
    declare C tags env s = (.error referenceError, s3) := by
  have h1 : declare1 C (s.cells.length + pre.length) d (scopeOf s.cells.length (C.dcls tags) ++ env) s1 =
      (.error referenceError, s3) := by
    unfold declare1
    rw [ite_eq_left he]
    unfold Cfg.run
    rw [comes_throws hy (dead_throws hd)]; rfl
  unfold declare
  have : declareL C (scopeOf s.cells.length (C.dcls tags) ++ env) s.cells.length (C.dcls tags)
      (s.reserve (C.dcls tags).length) = (.error referenceError, s3) := by
    conv => lhs; arg 4; rw [hs]
    rw [declareL_append, hpre]
    simp only [Res.andThen, declareL, h1]
  simp only [this, Res.andThen]

end SvelteRender.Pkg10TemplateTags12
