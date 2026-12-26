/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: what the names in the body of a snippet denote.

  * `look_congr`: reading a name uses only the state cells that are visible in the scope (`envCells`);
  * `openF_spec`: the scope of an instance of a fragment, the state cells it creates, and its snippets;
  * `snippet_read`: a snippet of a fragment is read in the whole fragment, whatever its position
    (snippet.scope.hoisting);
  * `param_read`, `ident_read`: what a parameter is bound to (snippet.params.values);
  * `outer_read`, `closure_read`: every other name has the value of the scope around the snippet block
    (snippet.scope.closure).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06

namespace SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

variable {V : Type} (O : Ops V)

/-! ## Visible state cells -/

mutual
/-- The state cells that a binding can read, directly or through other bindings. -/
def bndCells : Bnd V → List Nat
  | .cell n => [n]
  | .snip _ => []
  | .thunk _ _ env => envCells env
/-- The state cells that are visible in a scope. -/
def envCells : List (String × Bnd V) → List Nat
  | [] => []
  | (_, b) :: env => bndCells b ++ envCells env
end

theorem envCells_append : ∀ a b : Env V, envCells (a ++ b) = envCells a ++ envCells b
  | [], _ => rfl
  | (_, x) :: a, b => by simp [envCells, envCells_append a b]

mutual
theorem bnd_congr {σ σ' : List V} : ∀ b : Bnd V, (∀ c ∈ bndCells b, σ[c]? = σ'[c]?) →
    bndVal O σ b = bndVal O σ' b
  | .cell n, h => by simp only [bndVal, h n (by simp [bndCells])]
  | .snip _, _ => rfl
  | .thunk m e env, h => by
    have : envLook O σ env = envLook O σ' env := funext (look_congr env (by simpa [bndCells] using h))
    simp only [bndVal, this]
/-- Reading a name depends only on the values of the visible state cells (sec-get). -/
theorem look_congr {σ σ' : List V} : ∀ env : List (String × Bnd V),
    (∀ c ∈ envCells env, σ[c]? = σ'[c]?) → ∀ x, envLook O σ env x = envLook O σ' env x
  | [], _, _ => rfl
  | (y, b) :: env, h, x => by
    simp only [envLook, bnd_congr b (fun c hc => h c (by simp [envCells, hc])),
      look_congr env (fun c hc => h c (by simp [envCells, hc])) x]
end

theorem eval_congr {α : Type} {σ σ' : List V} {env : Env V}
    (h : ∀ c ∈ envCells env, σ[c]? = σ'[c]?) (e : Rd V α) : eval O σ env e = eval O σ' env e := by
  unfold eval; rw [funext (look_congr O env h)]

/-! ## Lookups -/

theorem look_append {σ : List V} : ∀ (a b : Env V) (x : String), x ∉ a.map (·.1) →
    envLook O σ (a ++ b) x = envLook O σ b x
  | [], _, _, _ => rfl
  | (y, _) :: a, b, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hy : y ≠ x := fun e => h.1 e.symm
    simp only [List.cons_append, envLook, ite_eq_right hy, look_append a b x h.2]

/-- The names of the const tags and declaration tags of a fragment. -/
def declNames : List (Nd V) → List String
  | [] => []
  | .const x _ :: ns | .state x _ :: ns => x :: declNames ns
  | _ :: ns => declNames ns

/-- The names of the snippet blocks of a fragment. -/
def snipNames (ns : List (Nd V)) : List String := (snipsOf ns).map (·.1)

theorem groupBinds_names : ∀ (i : Nat) (l : List (String × List (Param V) × List (Nd V))),
    (groupBinds i l).map (·.1) = l.map (·.1)
  | _, [] => rfl
  | i, (x, y) :: l => by simp [groupBinds, groupBinds_names (i + 1) l]

theorem groupBinds_cells : ∀ (i : Nat) (l : List (String × List (Param V) × List (Nd V))),
    envCells (groupBinds i l) = []
  | _, [] => rfl
  | i, (x, y) :: l => by simp [groupBinds, envCells, bndCells, groupBinds_cells (i + 1) l]

theorem group_read (σ : List V) : ∀ (i j : Nat) (l : List (String × List (Param V) × List (Nd V)))
    (env : Env V) (x : String) (d : List (Param V) × List (Nd V)), (l.map (·.1)).Nodup →
    l[j]? = some (x, d) → envLook O σ (groupBinds i l ++ env) x = ([], .ok (O.ofSnip (i + j)))
  | _, _, [], _, _, _, _, h => by simp at h
  | i, 0, (y, e) :: l, env, x, d, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    simp [groupBinds, envLook, bndVal, h.1]
  | i, j + 1, (y, e) :: l, env, x, d, hn, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, List.nodup_cons] at hn
    have hy : y ≠ x := fun he => hn.1 (he ▸ List.mem_map.mpr ⟨_, List.mem_of_getElem? h, rfl⟩)
    simp only [groupBinds, List.cons_append, envLook, ite_eq_right hy]
    rw [group_read σ (i + 1) j l env x d hn.2 h]
    simp only [Prod.mk.injEq, Except.ok.injEq, true_and]
    congr 1; omega

/-! ## The scope of a fragment -/

/-- What the declarations of a fragment add to the scope: bindings of their names; new state cells
    after the ones that exist; and no state cell is visible but those of the scope around and the
    new ones. -/
theorem declare_spec : ∀ (ns : List (Nd V)) (env : Env V) (σ : List V) (env' : Env V) (σ' : List V),
    declare O env ns σ = .ok (env', σ') →
    (∃ ds, env' = ds ++ env ∧ (∀ x, x ∈ ds.map (·.1) ↔ x ∈ declNames ns)) ∧
      (∃ vs, σ' = σ ++ vs) ∧
      ∀ c ∈ envCells env', c ∈ envCells env ∨ (σ.length ≤ c ∧ c < σ'.length)
  | [], env, σ, env', σ', h => by
    simp only [declare, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨[], rfl, by simp [declNames]⟩, ⟨[], by simp⟩, fun _ h => .inl h⟩
  | nd :: ns, env, σ, env', σ', h => by
    cases nd with
    | const x e =>
      simp only [declare] at h
      obtain ⟨⟨ds, h1, h2⟩, h3, h4⟩ := declare_spec ns _ _ _ _ h
      refine ⟨⟨ds ++ [(x, .thunk true e env)], by simp [h1], fun y => ?_⟩, h3, fun c hc => ?_⟩
      · simp only [List.map_append, List.mem_append, h2, declNames]; simp [or_comm]
      · rcases h4 c hc with h | h
        · simp only [envCells, bndCells, List.mem_append, or_self] at h; exact .inl h
        · exact .inr h
    | state x e =>
      simp only [declare] at h
      split at h
      · rename_i v hv
        obtain ⟨⟨ds, h1, h2⟩, ⟨vs, h3⟩, h4⟩ := declare_spec ns _ _ _ _ h
        have hl : σ'.length = σ.length + 1 + vs.length := by simp [h3]; omega
        refine ⟨⟨ds ++ [(x, .cell σ.length)], by simp [h1], fun y => ?_⟩, ⟨v :: vs, by simp [h3]⟩,
          fun c hc => ?_⟩
        · simp only [List.map_append, List.mem_append, h2, declNames]; simp [or_comm]
        · rcases h4 c hc with h | h
          · simp only [envCells, bndCells, List.mem_append, List.mem_singleton] at h
            rcases h with h | h
            · right; omega
            · exact .inl h
          · right; simp only [List.length_append, List.length_singleton] at h; omega
      · cases h
    | _ => simp only [declare] at h; simpa only [declNames] using declare_spec ns _ _ _ _ h

/-- The scope `env'` of an instance of the fragment `ns` in the scope `env`, with the state cells `own`
    of its declaration tags, in the store `h` (sec-instantiatefragment, sec-scopes-runtime): the
    declarations of the fragment, then its snippet blocks, whose snippets have the parameters and the
    body of the block and close over `env'` itself, then `env`. -/
structure Opened (env : Env V) (ns : List (Nd V)) (env' : Env V) (own : List Nat) (h : Hp V) : Prop where
  shape : ∃ ds base, env' = ds ++ (groupBinds base (snipsOf ns) ++ env) ∧
    (∀ x, x ∈ ds.map (·.1) ↔ x ∈ declNames ns) ∧
    ∀ (j : Nat) (x : String) (ps : List (Param V)) (b : List (Nd V)), (snipsOf ns)[j]? = some (x, ps, b) →
      h.snips[base + j]? = some ⟨ps, b, env'⟩
  cells : ∀ c ∈ envCells env', c ∈ envCells env ∨ c ∈ own
  own_lt : ∀ c ∈ own, c < h.cells.length

/-- One store is a later one of the other: state cells and snippets are only added. -/
structure Ext (h h' : Hp V) : Prop where
  cells : ∃ vs, h'.cells = h.cells ++ vs
  snips : ∃ l, h'.snips = h.snips ++ l

theorem Ext.refl (h : Hp V) : Ext h h := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
theorem Ext.trans {a b c : Hp V} (h : Ext a b) (h' : Ext b c) : Ext a c := by
  obtain ⟨⟨v, h1⟩, ⟨l, h2⟩⟩ := h
  obtain ⟨⟨v', h3⟩, ⟨l', h4⟩⟩ := h'
  exact ⟨⟨v ++ v', by simp [h3, h1]⟩, ⟨l ++ l', by simp [h4, h2]⟩⟩
theorem Ext.le {a b : Hp V} (h : Ext a b) : a.cells.length ≤ b.cells.length := by
  obtain ⟨⟨v, h1⟩, _⟩ := h; simp [h1]
theorem Ext.cell {a b : Hp V} (h : Ext a b) {c : Nat} (hc : c < a.cells.length) :
    a.cells[c]? = b.cells[c]? := by
  obtain ⟨⟨v, h1⟩, _⟩ := h; rw [h1, List.getElem?_append_left hc]
theorem Ext.snip {a b : Hp V} (h : Ext a b) {i : Nat} {s : Sn V} (hs : a.snips[i]? = some s) :
    b.snips[i]? = some s := by
  obtain ⟨_, ⟨l, h1⟩⟩ := h
  rw [h1, List.getElem?_append_left]
  · exact hs
  · exact (List.getElem?_eq_some_iff.mp hs).1

/-- Every state cell that is visible in the scope exists. -/
def Below (h : Hp V) (env : Env V) : Prop := ∀ c ∈ envCells env, c < h.cells.length

/-- Every state cell that is visible in the scope of a snippet exists. -/
def Wf (h : Hp V) : Prop := ∀ s ∈ h.snips, Below h s.env

theorem Below.ext {h h' : Hp V} {env : Env V} (hb : Below h env) (he : Ext h h') : Below h' env :=
  fun c hc => Nat.lt_of_lt_of_le (hb c hc) he.le

/-- **The scope of a new fragment** (sec-instantiatefragment step 1): `Opened`, with new state cells,
    pairwise different, in an extended store. -/
theorem openF_spec {env : Env V} {ns : List (Nd V)} {h : Hp V} {env' : Env V} {own : List Nat}
    {h' : Hp V} (ho : openF O env ns h = .ok (env', own, h')) :
    Opened env ns env' own h' ∧ Ext h h' ∧ own = List.range' h.cells.length own.length ∧
      h'.cells.length = h.cells.length + own.length ∧
      h'.snips = h.snips ++ (snipsOf ns).map (fun (_, ps, b) => ⟨ps, b, env'⟩) := by
  unfold openF at ho
  obtain ⟨⟨e1, σ1⟩, h1, h2⟩ := E.bind_ok ho
  have h2 := E.pure_ok h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  obtain ⟨⟨ds, h3, h4⟩, ⟨vs, h5⟩, h6⟩ := declare_spec O _ _ _ _ _ h1
  have hl : σ1.length = h.cells.length + vs.length := by simp [h5]
  refine ⟨⟨⟨ds, h.snips.length, h3, h4, fun j x ps b hj => ?_⟩, fun c hc => ?_, fun c hc => ?_⟩,
    ⟨⟨vs, h5⟩, ⟨_, rfl⟩⟩, by simp, by simp only [List.length_range']; omega, rfl⟩
  · simp [List.getElem?_append_right, hj]
  · rcases h6 c hc with h7 | h7
    · rw [envCells_append, groupBinds_cells, List.nil_append] at h7; exact .inl h7
    · right; rw [List.mem_range']; exact ⟨c - h.cells.length, by omega, by omega⟩
  · rw [List.mem_range'] at hc
    obtain ⟨i, h7, h8⟩ := hc
    show c < σ1.length; omega

theorem Opened.below {env env' : Env V} {ns : List (Nd V)} {own : List Nat} {h : Hp V}
    (ho : Opened env ns env' own h) (hb : Below h env) : Below h env' := fun c hc =>
  (ho.cells c hc).elim (hb c) (ho.own_lt c)

theorem Opened.ext {env env' : Env V} {ns : List (Nd V)} {own : List Nat} {h h' : Hp V}
    (ho : Opened env ns env' own h) (he : Ext h h') : Opened env ns env' own h' := by
  obtain ⟨⟨ds, base, h1, h2, h3⟩, h4, h5⟩ := ho
  exact ⟨⟨ds, base, h1, h2, fun j x ps b hj => he.snip (h3 j x ps b hj)⟩, h4,
    fun c hc => Nat.lt_of_lt_of_le (h5 c hc) he.le⟩

theorem openF_wf {env : Env V} {ns : List (Nd V)} {h : Hp V} {env' : Env V} {own : List Nat}
    {h' : Hp V} (ho : openF O env ns h = .ok (env', own, h')) (hw : Wf h) (hb : Below h env) :
    Wf h' ∧ Below h' env' := by
  obtain ⟨h1, h2, _, _, h3⟩ := openF_spec O ho
  have h4 := h1.below (hb.ext h2)
  refine ⟨fun s hs => ?_, h4⟩
  rw [h3, List.mem_append] at hs
  rcases hs with hs | hs
  · exact (hw s hs).ext h2
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact h4

/-- **A snippet is read in its whole fragment** (snippet.scope.hoisting): in the scope of a fragment, the
    name of each of its snippet blocks, at any position, reads as a snippet with the parameters and
    the body of the block that closes over this same scope. The names are not declared twice
    (snippet.duplicate). -/
theorem snippet_read {env env' : Env V} {ns : List (Nd V)} {own : List Nat} {h : Hp V}
    (ho : Opened env ns env' own h) (hn : (snipNames ns).Nodup) {x : String} {ps : List (Param V)}
    {b : List (Nd V)} (hm : Nd.snippet x ps b ∈ ns) (hd : x ∉ declNames ns) :
    ∃ i, (∀ σ, envLook O σ env' x = ([], .ok (O.ofSnip i))) ∧ h.snips[i]? = some ⟨ps, b, env'⟩ := by
  have hmem : ∀ (ns : List (Nd V)), Nd.snippet x ps b ∈ ns → (x, ps, b) ∈ snipsOf ns := by
    clear hm hn hd ho
    intro ns hm
    induction ns with
    | nil => cases hm
    | cons nd ns ih =>
      rcases List.mem_cons.mp hm with h' | h'
      · subst h'; exact .head _
      · cases nd with
        | snippet => exact .tail _ (ih h')
        | _ => exact ih h'
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (hmem ns hm)
  obtain ⟨⟨ds, base, h1, h2, h3⟩, _, _⟩ := ho
  refine ⟨base + j, fun σ => ?_, h3 j x ps b hj⟩
  rw [h1, look_append O _ _ _ (by rw [h2]; exact hd)]
  exact group_read O σ base j _ env x (ps, b) hn hj

/-- **Names of the scopes around** (sec-resolvebinding): a name that a fragment does not declare reads as
    in the scope around the fragment. -/
theorem outer_read {env env' : Env V} {ns : List (Nd V)} {own : List Nat} {h : Hp V}
    (ho : Opened env ns env' own h) {x : String} (hs : x ∉ snipNames ns) (hd : x ∉ declNames ns)
    (σ : List V) : envLook O σ env' x = envLook O σ env x := by
  obtain ⟨⟨ds, base, h1, h2, _⟩, _, _⟩ := ho
  rw [h1, look_append O _ _ _ (by rw [h2]; exact hd),
    look_append O _ _ _ (by rw [groupBinds_names]; exact hs)]

/-! ## The snippet scope -/

/-- The names that the parameters bind. -/
def paramNames (ps : List (Param V)) : List String := ps.flatMap (·.map (·.1))

/-- **The free names of a snippet body** (snippet.scope.closure): in the scope of a rendered snippet, a
    name that is not a parameter reads as in the scope that the snippet closes over, with the values
    that the state cells have at the time of the read. -/
theorem closure_read (σ : List V) (tag : Env V) {x : String} : ∀ (ps : List (Param V))
    (args : List (Rd V V)) (clo : Env V), x ∉ paramNames ps →
    envLook O σ (paramScope O tag ps args clo) x = envLook O σ clo x
  | [], _, _, _ => rfl
  | p :: ps, args, clo, h => by
    simp only [paramNames, List.flatMap_cons, List.mem_append, not_or] at h
    simp only [paramScope]
    rw [closure_read σ tag ps args.tail _ h.2, look_append O _ _ _ (by
      rw [List.map_map]; exact h.1)]

theorem names_read {σ : List V} (env clo : Env V) (x : String) (sel : Rd V V) : ∀ (p : Param V),
    p.lookup x = some sel →
    envLook O σ (p.map (fun (y, s) => (y, .thunk false s env)) ++ clo) x = eval O σ env sel
  | [], h => by cases h
  | (y, s) :: p, h => by
    rw [List.lookup_cons] at h
    simp only [List.map_cons, List.cons_append, envLook]
    by_cases he : y = x
    · subst he
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [bndVal, eval]
    · have : (x == y) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => he e.symm
      rw [this] at h
      simp only [ite_eq_right he]
      exact names_read env clo x sel p h

/-- The argument of the parameter number `i`: `undefined` without one. -/
def argOf (args : List (Rd V V)) (i : Nat) : Rd V V := (args[i]?).getD (.ret O.undef)

/-- **The value of a parameter** (snippet.params.values, snippet.params.reactive, sec-rendersnippet
    step 3.b): in the scope of a rendered snippet, a name `x` of the parameter number `i` (and of no
    later one) reads as the evaluation of the expression of the name in a scope in which the
    argument is a reactive read of the argument number `i`, evaluated in the scope of the render tag,
    or `undefined` when the tag has no such argument; this scope has the parameters before `i` too. -/
theorem param_read (σ : List V) (tag : Env V) {x : String} {sel : Rd V V} : ∀ (ps : List (Param V))
    (args : List (Rd V V)) (clo : Env V) (i : Nat) (p : Param V), ps[i]? = some p →
    p.lookup x = some sel → x ∉ paramNames (ps.drop (i + 1)) →
    envLook O σ (paramScope O tag ps args clo) x =
      eval O σ (("", .thunk false (argOf O args i) tag) :: paramScope O tag (ps.take i) args clo) sel
  | [], _, _, _, _, h, _, _ => by simp at h
  | q :: ps, args, clo, 0, p, h, hl, hn => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.drop_succ_cons, List.drop_zero] at hn
    simp only [paramScope, List.take_zero]
    rw [closure_read O σ tag ps args.tail _ hn, names_read O _ _ _ _ _ hl]
    cases args <;> rfl
  | q :: ps, args, clo, i + 1, p, h, hl, hn => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.drop_succ_cons] at hn
    simp only [paramScope, List.take_succ_cons]
    rw [param_read σ tag ps args.tail _ i p h hl hn]
    cases args <;> simp [argOf]

/-- **An identifier parameter** (snippet.params.values): it reads as its argument evaluated in the scope
    of the render tag with the current values, and as `undefined` without an argument. -/
theorem ident_read (σ : List V) (tag : Env V) {x : String} {ps : List (Param V)} {args : List (Rd V V)}
    {clo : Env V} {i : Nat} (hp : ps[i]? = some (ident x)) (hn : x ∉ paramNames (ps.drop (i + 1))) :
    envLook O σ (paramScope O tag ps args clo) x =
      match args[i]? with
      | some a => eval O σ tag a
      | none => ([], .ok O.undef) := by
  rw [param_read O σ tag (sel := .read "" .ret) ps args clo i (ident x) hp (by simp [ident]) hn]
  cases h : args[i]? with
  | none => simp [argOf, h, eval, Rd.run, envLook, bndVal]
  | some a =>
    simp only [argOf, h, Option.getD_some, eval, Rd.run, envLook, bndVal, ite_true, Bool.false_eq_true,
      ite_false]
    generalize a.run (envLook O σ tag) = r
    obtain ⟨t, r | r⟩ := r <;> simp

theorem paramScope_cells (tag : Env V) : ∀ (ps : List (Param V)) (args : List (Rd V V)) (clo : Env V),
    ∀ c ∈ envCells (paramScope O tag ps args clo), c ∈ envCells tag ∨ c ∈ envCells clo
  | [], _, _, _, h => .inr h
  | p :: ps, args, clo, c, h => by
    simp only [paramScope] at h
    rcases paramScope_cells tag ps args.tail _ c h with h | h
    · exact .inl h
    · rw [envCells_append, List.mem_append] at h
      rcases h with h | h
      · have : ∀ (env : Env V) (p : Param V), c ∈ envCells (p.map (fun (x, sel) => (x, .thunk false sel env))) →
            c ∈ envCells env := by
          intro env p h
          induction p with
          | nil => cases h
          | cons a p ih =>
            simp only [List.map_cons, envCells, bndCells, List.mem_append] at h
            exact h.elim id ih
        have := this _ _ h
        simpa [envCells, bndCells] using this
      · exact .inr h

theorem itemEnvs_cells {env : Env V} {coll : Rd V V} {ctx : String} {idx : Option String} {n : Nat}
    {e : Env V} (he : e ∈ itemEnvs O env coll ctx idx n) : ∀ c ∈ envCells e, c ∈ envCells env := by
  intro c hc
  simp only [itemEnvs, List.mem_map] at he
  obtain ⟨i, _, rfl⟩ := he
  cases idx <;> simpa [envCells, bndCells] using hc

end SvelteRender.Pkg10TemplateTags06
