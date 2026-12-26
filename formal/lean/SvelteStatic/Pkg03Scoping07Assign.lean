/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: assignments (scope.assign.template-runtime).

  `assign_sets` says what an assignment does: the variable of the binding that ResolveBinding gives
  for the target gets the value, and nothing else changes. `template_assignment` compares it with the
  same code in the instance script: `Par x y` says that two computations give the same result and the
  same state, but for the recorded events, which contain the place of the reference.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Reqs
import SvelteStatic.Pkg03Scoping01Scripts

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore
open SvelteStatic.Pkg03Scoping01 (binds)

section
variable {p : Program} {σ : St} {G : Gen}

/-! ## The effect of an assignment -/

/-- **scope.assign.template-runtime: an assignment assigns the binding denoted by its target**, wherever it
    is evaluated: if ResolveBinding gives the binding `b` for `n` from the scope of the fragment and the
    value of `e` is `v`, then `n = e` stores `v` in the variable of `b`, so that every later read of the
    variable gives `v`, and changes no other variable and no global property. Before the initialization of
    the variable it throws a ReferenceError and changes nothing. -/
theorem assign_sets (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String} {e : Expr}
    (hn : NamesOk p env.site (n :: e.names)) (hl : env.locals.lookup n = none) {b : Binding}
    (hb : resolve (frames env.site.chain) n = some b) {f : Nat} {v : Value} {σ' : St}
    (he : eval G f env e σ = (.ok v, σ')) :
    ∃ l c, σ'.heap[l]? = some c ∧ IsVar σ' env.site.m b l ∧
      match c.val with
      | none => eval G (f + 1) env (.assign n e) σ = (.err (.js "ReferenceError"), σ')
      | some _ => ∃ σ'', eval G (f + 1) env (.assign n e) σ = (.ok v, σ'') ∧
          σ''.heap[l]? = some { c with val := some v } ∧ (∀ l', l' ≠ l → σ''.heap[l']? = σ'.heap[l']?) ∧
          σ''.globals = σ'.globals ∧ (eval G (f + 1) env (.ref n) σ'').1 = .ok v := by
  have ht := (tri_eval hG f).1 σ env e g h (hn.sub fun n hn => List.mem_cons_of_mem _ hn)
  obtain ⟨_, g', e', _⟩ := ht
  rw [he] at g' e'
  have hn1 : NamesOk p env.site [n] := hn.sub fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self
  obtain ⟨l, c, h1, h2, h3, _⟩ := resolved_reference hG g' (h.mono e') hn1 hl hb 0
  refine ⟨l, c, h1, h2, ?_⟩
  cases hv : c.val with
  | none =>
    simp only [eval, M.bind, he, writeRef, h3, cellVal, h1, Option.bind_some, hv]
  | some w =>
    have hget : ∀ l', (σ'.heap.modify l (fun c => { c with val := some v }))[l']? =
        if l = l' then some { c with val := some v } else σ'.heap[l']? := by
      intro l'
      rw [List.getElem?_modify]
      split
      · rename_i h; subst h; simp [h1]
      · simp
    refine ⟨(put l v σ').2, ?_, ?_, fun l' hl' => ?_, rfl, ?_⟩
    · simp only [eval, M.bind, he, writeRef, h3, cellVal, h1, Option.bind_some, hv, put, M.pure]
    · simp only [put, hget, ite_true]
    · simp only [put, hget, ite_eq_right (Ne.symm hl')]
    · simp only [eval, readRef, h3, M.bind, cellVal, put, hget, ite_true, Option.bind_some, record, M.pure]

/-! ## Computations that differ in the recorded events only -/

/-- `x` and `y` give the same result and the same state, but for the recorded events, from states that are
    the same but for the recorded events. -/
def Par {α : Type} (x y : M α) : Prop :=
  ∀ (σ : St) (t : List Event), ∃ t', y { σ with trace := t } = ((x σ).1, { (x σ).2 with trace := t' })

theorem Par.pure {α : Type} (a : α) : Par (M.pure a) (M.pure a) := fun _ t => ⟨t, rfl⟩

theorem Par.fail {α : Type} (e : Err) : Par (α := α) (fail e) (fail e) := fun _ t => ⟨t, rfl⟩

theorem Par.bind {α β : Type} {x y : M α} {f h : α → M β} (hx : Par x y) (hf : ∀ a, Par (f a) (h a)) :
    Par (M.bind x f) (M.bind y h) := by
  intro σ t
  obtain ⟨t', h1⟩ := hx σ t
  unfold M.bind
  rw [h1]
  cases hr : x σ with
  | mk r σ' =>
    cases r with
    | err e => exact ⟨t', rfl⟩
    | ok a => exact hf a σ' t'

theorem Par.orFail {α : Type} (e : Err) (o : Option α) : Par (orFail e o) (orFail e o) := by
  cases o with
  | none => exact .fail e
  | some a => exact .pure a

theorem Par.forEach {α : Type} {f : α → M Unit} (h : ∀ a, Par (f a) (f a)) : ∀ l, Par (forEach l f) (forEach l f)
  | [] => .pure ()
  | a :: l => .bind (h a) fun _ => Par.forEach h l

theorem par_cellVal (l : Loc) : Par (cellVal l) (cellVal l) := by
  intro σ t
  refine ⟨t, ?_⟩
  unfold cellVal
  simp only
  cases (σ.heap[l]?).bind (·.val) <;> rfl

theorem par_put (l : Loc) (v : Value) : Par (put l v) (put l v) := fun _ t => ⟨.write l v :: t, rfl⟩

theorem par_record (e e' : Event) : Par (record e) (record e') := fun _ t => ⟨e' :: t, rfl⟩

theorem par_say (v : Value) : Par (say v) (say v) := fun _ t => ⟨t, rfl⟩

theorem par_newCells (m : Nat) (i : Option Nat) (ids : List Ident) : Par (newCells m i ids) (newCells m i ids) :=
  fun _ t => ⟨t, rfl⟩

theorem par_attempt {α : Type} {a : α} {x y : M α} (h : Par x y) : Par (attempt a x) (attempt a y) := by
  intro σ t
  obtain ⟨t', h1⟩ := h σ t
  unfold attempt
  rw [h1]
  cases hr : x σ with
  | mk r σ' =>
    cases r with
    | ok _ => exact ⟨t', rfl⟩
    | err e => cases e <;> exact ⟨t', rfl⟩

variable {env env' : REnv} {n : String}

theorem par_readRef (h : look G env n = look G env' n) (b : Bool) : Par (readRef G env n b) (readRef G env' n b) := by
  unfold readRef
  rw [← h]
  cases look G env n with
  | «local» l => exact par_cellVal l
  | cell l => exact .bind (par_cellVal l) fun v => .bind (par_record _ _) fun _ => .pure v
  | gen k => exact .fail _
  | unresolved =>
    intro σ t
    simp only [M.bind, get, record]
    cases σ.globals.lookup n with
    | some v => exact ⟨_, rfl⟩
    | none => cases b <;> exact ⟨_, rfl⟩

theorem par_writeRef (h : look G env n = look G env' n) (v : Value) : Par (writeRef G env n v) (writeRef G env' n v) := by
  unfold writeRef
  rw [← h]
  cases look G env n with
  | «local» l => exact .bind (par_cellVal l) fun _ => par_put l v
  | cell l => exact .bind (par_cellVal l) fun _ => par_put l v
  | gen k => exact .fail _
  | unresolved =>
    intro σ t
    simp only
    cases σ.globals.lookup n <;> exact ⟨t, rfl⟩

theorem par_initRef (env : REnv) (n : String) (v : Value) : Par (initRef G env n v) (initRef G env n v) := by
  unfold initRef
  cases look G env n with
  | «local» l => exact par_put l v
  | cell l => exact par_put l v
  | gen k => exact .fail _
  | unresolved => exact .fail _

/-- An expression without a function in it: a function value contains the place of its code. -/
def plainExpr : Expr → Bool
  | .lit _ | .list _ | .ref _ | .typeof_ _ | .update .. => true
  | .assign _ e | .compound _ e | .call0 e | .log e => plainExpr e
  | .add a b | .eq a b | .seq a b | .call1 a b => plainExpr a && plainExpr b
  | .cond c a b => plainExpr c && (plainExpr a && plainExpr b)
  | .arrow .. => false

/-- The names of `e` denote the same variables in both environments. -/
def Alike (G : Gen) (env env' : REnv) (e : Expr) : Prop :=
  env = env' ∨ plainExpr e = true ∧ ∀ n ∈ e.names, look G env n = look G env' n

theorem Alike.sub {e e₁ : Expr} (h : Alike G env env' e) (hp : plainExpr e = true → plainExpr e₁ = true)
    (hs : ∀ n ∈ e₁.names, n ∈ e.names) : Alike G env env' e₁ :=
  h.imp id fun h => ⟨hp h.1, fun n hn => h.2 n (hs n hn)⟩

theorem Alike.look {e : Expr} (h : Alike G env env' e) {n : String} (hn : n ∈ e.names) :
    look G env n = look G env' n := by
  rcases h with rfl | h
  · rfl
  · exact h.2 n hn

/-- Evaluation depends on the environment through what its names denote, and not on the recorded events. -/
theorem par_eval (G : Gen) : ∀ (f : Nat),
    (∀ (env env' : REnv) (e : Expr), Alike G env env' e → Par (eval G f env e) (eval G f env' e)) ∧
    (∀ (env : REnv) (s : Stmt), Par (exec G f env s) (exec G f env s)) ∧
    (∀ (v : Value) (arg : Option Value), Par (call G f v arg) (call G f v arg))
  | 0 => ⟨fun _ _ _ _ => .fail _, fun _ _ => .fail _, fun _ _ => .fail _⟩
  | f + 1 => by
    obtain ⟨ihe, ihs, ihc⟩ := par_eval G f
    refine ⟨fun env env' e h => ?_, fun env s => ?_, fun v arg => ?_⟩
    · cases e with
      | lit | list => exact .pure _
      | ref n => exact par_readRef (h.look (by simp [Expr.names])) _
      | typeof_ n => exact .bind (par_readRef (h.look (by simp [Expr.names])) _) fun _ => .pure _
      | assign n e =>
        exact .bind (ihe _ _ _ (h.sub (by simp [plainExpr]) (by simp +contextual [Expr.names]))) fun v =>
          .bind (par_writeRef (h.look (by simp [Expr.names])) v) fun _ => .pure _
      | compound n e =>
        exact .bind (par_readRef (h.look (by simp [Expr.names])) _) fun _ =>
          .bind (ihe _ _ _ (h.sub (by simp [plainExpr]) (by simp +contextual [Expr.names]))) fun _ =>
          .bind (.orFail _ _) fun w => .bind (par_writeRef (h.look (by simp [Expr.names])) w) fun _ => .pure _
      | update n d pre =>
        refine .bind (par_readRef (h.look (by simp [Expr.names])) _) fun old => ?_
        split
        · exact .bind (par_writeRef (h.look (by simp [Expr.names])) _) fun _ => .pure _
        · exact .fail _
      | add a b =>
        exact .bind (ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))) fun _ =>
          .bind (ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))) fun _ => .orFail _ _
      | eq a b =>
        exact .bind (ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))) fun _ =>
          .bind (ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))) fun _ => .orFail _ _
      | cond c a b =>
        refine .bind (ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))) fun v => ?_
        split
        · exact ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))
        · exact ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))
      | seq a b =>
        exact .bind (ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))) fun _ =>
          ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))
      | arrow ps b =>
        rcases h with rfl | h
        · exact .pure _
        · cases h.1
      | call0 e =>
        exact .bind (ihe _ _ _ (h.sub (by simp [plainExpr]) (by simp [Expr.names]))) fun v => ihc v none
      | call1 a b =>
        exact .bind (ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))) fun v =>
          .bind (ihe _ _ _ (h.sub (by simp +contextual [plainExpr]) (by simp +contextual [Expr.names]))) fun w => ihc v (some w)
      | log e =>
        exact .bind (ihe _ _ _ (h.sub (by simp [plainExpr]) (by simp [Expr.names]))) fun v =>
          .bind (par_say v) fun _ => .pure _
    · cases s with
      | skip | func => exact .pure _
      | seq a b =>
        refine .bind (ihs _ _) fun r => ?_
        cases r with
        | some v => exact .pure _
        | none => exact ihs _ _
      | expr e => exact .bind (ihe _ _ _ (.inl rfl)) fun _ => .pure _
      | decl v n e => exact .bind (ihe _ _ _ (.inl rfl)) fun _ => .bind (par_initRef _ _ _) fun _ => .pure _
      | ret e => exact .bind (ihe _ _ _ (.inl rfl)) fun _ => .pure _
      | attempt s => exact par_attempt (ihs _ _)
    · cases v with
      | clo env ps body =>
        refine .bind ?_ fun env' => ?_
        · unfold enterFunction
          refine .bind (par_newCells _ _ _) fun ls => .bind (.forEach (fun _ => par_put _ _) _) fun _ =>
            .bind (.forEach (fun x => ?_) _) fun _ => .pure _
          obtain ⟨l, _, d⟩ := x
          cases d
          · exact .pure _
          · exact par_put _ _
        · split
          · exact .bind (.forEach (fun _ => par_initRef _ _ _) _) fun _ => .bind (ihs _ _) fun _ => .pure _
          · exact .fail _
      | _ => exact .fail _

/-! ## The template and the instance script -/

theorem find?_narrow {α : Type} {q r : α → Bool} (hqr : ∀ x, r x = true → q x = true) {l : List α} {x : α}
    (h : l.find? q = some x) (hx : r x = true) : l.find? r = some x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.find?_cons] at h ⊢
    cases hq : q a with
    | true => rw [hq] at h; cases h; rw [hx]
    | false =>
      rw [hq] at h
      have : r a = false := by
        cases hr : r a with
        | false => rfl
        | true => rw [hqr a hr] at hq; cases hq
      rw [this]; exact ih h

/-- What a name denotes that an activation declares. -/
theorem chainLook_own {a : Act} (hl : a.cells.length = a.frame.bindings.length) {n : String} {b : Binding}
    (h : a.frame.lookup n = some b) (ch : List Act) :
    ∃ l, chainLook noGen (a :: ch) n = .cell l ∧ (b, l) ∈ a.slots ∧ a.cellAt (Binding.ident b) = some l := by
  have h1 : (a.slots.find? (fun x => x.1.name == n)).map (·.1) = some b := (find_slot hl n).symm.trans h
  obtain ⟨⟨b', l⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h1
  cases h3
  have hn : b'.name = n := by simpa using List.find?_some h2
  refine ⟨l, ?_, List.mem_of_find?_eq_some h2, ?_⟩
  · simp only [chainLook, noGen, List.not_mem_nil, ite_false, h2]
  · unfold Act.cellAt
    rw [find?_narrow (fun x hx => ?_) h2 (by simp [Binding.ident])]
    · rfl
    · simp only [Binding.ident, Bool.and_eq_true] at hx
      rw [← hn]; exact hx.1

/-- An activation that does not declare a name is skipped. -/
theorem chainLook_skip {a : Act} (hl : a.cells.length = a.frame.bindings.length) {n : String}
    (h : a.frame.lookup n = none) (ch : List Act) : chainLook noGen (a :: ch) n = chainLook noGen ch n := by
  have h1 : (a.slots.find? (fun x => x.1.name == n)).map (·.1) = none := (find_slot hl n).symm.trans h
  have h2 := Option.map_eq_none_iff.mp h1
  simp only [chainLook, noGen, List.not_mem_nil, ite_false, h2]

theorem view_length (c : Component) (r : Act) :
    (snippetView c r).cells.length = (snippetView c r).frame.bindings.length := by simp [snippetView]

/-- What the instance script finds for a snippet of the root fragment: the variable of the template scope. -/
theorem look_view {c : Component} {r : Act} {n : String} {b : Binding} (h : (topSnippetFrame c).lookup n = some b)
    (ch : List Act) : chainLook noGen (snippetView c r :: ch) n = .cell ((r.cellAt (Binding.ident b)).getD 0) := by
  obtain ⟨l, h1, h2, _⟩ := chainLook_own (view_length c r) (a := snippetView c r) h ch
  rw [h1]
  obtain ⟨k, h3, h4⟩ := slots_get h2
  simp only [snippetView, List.getElem?_map, Option.map_eq_some_iff] at h3 h4
  obtain ⟨b', h5, h6⟩ := h4
  rw [h3] at h5; cases h5
  rw [h6]

theorem topSnippet_none {st : JsStatic} {c : Component} {n : String} (h : (rootFrame st c).lookup n = none) :
    (topSnippetFrame c).lookup n = none := by
  cases h1 : (topSnippetFrame c).lookup n with
  | none => rfl
  | some b =>
    obtain ⟨s, h2, h3, _, _⟩ := Pkg03Scoping01.topSnippet_lookup h1
    exfalso
    have := List.find?_eq_none.mp h (binds .snippet .template s.name)
      (List.mem_flatMap.mpr ⟨_, h2, List.mem_singleton.mpr rfl⟩)
    exact this (by simpa [binds] using h3)

/-- A name that the template scope declares first with a snippet block is that snippet for the instance
    script, unless it starts with `$`. -/
theorem topSnippet_same {st : JsStatic} {c : Component} {n : String} {i : Ident} (hd : n.startsWith "$" = false)
    (h : (rootFrame st c).lookup n = some (binds .snippet .template i)) :
    (topSnippetFrame c).lookup n = some (binds .snippet .instance i) := by
  unfold Frame.lookup rootFrame plainFrame fragDecls at h
  unfold Frame.lookup topSnippetFrame
  simp only [List.nil_append] at h
  generalize c.fragment = ns at h
  induction ns with
  | nil => cases h
  | cons nd ns ih =>
    rw [List.flatMap_cons, List.find?_append] at h
    have hids : ∀ (form : BindingForm) (ids : List Ident), form ≠ .snippet →
        (identBindings form .template ids).find? (fun b => b.name == n) ≠ some (binds .snippet .template i) := by
      intro form ids hf he
      obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
      exact hf (congrArg Binding.form hj)
    have hskip : ∀ {o : Option Binding}, o ≠ some (binds .snippet .template i) →
        o.or ((ns.flatMap (nodeDecls st .template)).find? (fun b => b.name == n)) = some (binds .snippet .template i) →
        (ns.flatMap (nodeDecls st .template)).find? (fun b => b.name == n) = some (binds .snippet .template i) := by
      intro o ho h
      cases o with
      | none => simpa using h
      | some b => simp only [Option.some_or] at h; exact absurd h ho
    cases nd with
    | snippetBlock s =>
      simp only [nodeDecls, List.find?_cons, List.find?_nil] at h
      cases hs : (s.name.name == n) with
      | true =>
        have hs' : s.name.name = n := by simpa using hs
        rw [hs] at h
        simp only [Option.some_or, Option.some.injEq] at h
        have hi : s.name.name = i.name ∧ s.name.span = i.span := ⟨congrArg Binding.name h, congrArg Binding.span h⟩
        simp only [List.filterMap_cons, hs', hd, Bool.false_eq_true, ite_false, List.find?_cons, beq_self_eq_true, binds]
        rw [← hi.1, ← hi.2, hs']
      | false =>
        rw [hs] at h
        simp only [Option.none_or] at h
        simp only [List.filterMap_cons]
        split
        · exact ih h
        · rename_i heq
          split at heq
          · cases heq
          · cases heq
            simp only [List.find?_cons, hs]
            exact ih h
    | constTag t => exact ih (hskip (hids _ _ (by simp)) h)
    | declarationTag t => exact ih (hskip (hids _ _ (by unfold declTagForm; split <;> simp)) h)
    | _ => exact ih (by simpa [nodeDecls] using h)

/-- The template and the instance script see the same declaration of `n`: no scope of the template
    between the reference and the root fragment declares it, and the root fragment declares it only
    with a snippet block that the instance script sees (scope.top-level-snippet). Then `n` is
    a declaration of a script, such a snippet, or a global reference. -/
def SharedName (u : CompUnit) (pre : List Act) (n : String) : Prop :=
  (∀ a ∈ pre, a.frame.lookup n = none) ∧
  ((rootFrame u.st u.comp).lookup n = none ∨
    n.startsWith "$" = false ∧ ∃ i, (rootFrame u.st u.comp).lookup n = some (binds .snippet .template i))

theorem shared_look {x : Instance} {mod : Act} {u : CompUnit} (hr : ActOk σ x.root)
    (hf : x.root.frame = rootFrame u.st u.comp) (i : Nat) {pre : List Act} (hp : ∀ a ∈ pre, ActOk σ a) {n : String}
    (h : SharedName u pre n) : chainLook noGen (pre ++ (rootCtx i x mod).chain) n =
      chainLook noGen (scriptCtx u.comp i x mod).chain n := by
  obtain ⟨h1, h2⟩ := h
  induction pre with
  | nil =>
    simp only [List.nil_append, rootCtx, scriptCtx]
    rcases h2 with h2 | ⟨hd, j, h2⟩
    · rw [chainLook_skip hr.1 (by rw [hf]; exact h2), chainLook_skip (view_length _ _) (topSnippet_none h2)]
    · obtain ⟨l, h3, _, h4⟩ := chainLook_own hr.1 (by rw [hf]; exact h2) [x.script, mod]
      rw [h3, look_view (topSnippet_same hd h2)]
      have : Binding.ident (binds .snippet .instance j) = Binding.ident (binds .snippet .template j) := rfl
      rw [this, h4]; rfl
  | cons a pre ih =>
    rw [List.cons_append, chainLook_skip (hp a List.mem_cons_self).1 (h1 a List.mem_cons_self)]
    exact ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) fun b hb => h1 b (List.mem_cons_of_mem _ hb)

/-- **scope.assign.template-runtime: the same effect as in the instance script.** Let `e` be an expression
    without a function in it, such as `n = 1`, `n += m` or `n++`, that occurs in a fragment of the
    template of an instance and in its instance script, directly or in the body of a function (`locals` are
    its variables), and let both places see the same declarations of its names. In any state of a run,
    the evaluation in the template gives the same value or error as the evaluation in the instance
    script, and the same state: variables, global properties, logged values. (`trace`, the record of the
    events, contains the place of the code.) -/
theorem template_assignment (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {i : Nat} {x : Instance} {mod : Act}
    (hu : p[x.m]? = some u) (hx : σ.insts[i]? = some x) {pre : List Act}
    (h : EnvOk p σ env) (h' : EnvOk p σ env') (hc : env.site.chain = pre ++ (rootCtx i x mod).chain)
    (hc' : env'.site.chain = (scriptCtx u.comp i x mod).chain) (hl : env.locals = env'.locals) {e : Expr}
    (hn : NamesOk p env.site e.names) (hn' : NamesOk p env'.site e.names) (he : plainExpr e = true)
    (hs : ∀ n ∈ e.names, (env.locals.lookup n).isSome = true ∨ SharedName u pre n) (f : Nat) :
    (eval G f env e σ).1 = (eval G f env' e σ).1 ∧
      ∃ t, (eval G f env e σ).2 = { (eval G f env' e σ).2 with trace := t } := by
  have hi := g.insts _ _ hx
  obtain ⟨u', hu', hf, _⟩ := hi.frame
  rw [hu] at hu'; cases hu'
  have hlook : ∀ n ∈ e.names, look G env n = look G env' n := by
    intro n hne
    rw [look_user hG g h (hn.sub fun _ h => by rw [List.mem_singleton] at h; subst h; exact hne),
      look_user hG g h' (hn'.sub fun _ h => by rw [List.mem_singleton] at h; subst h; exact hne)]
    unfold look
    rw [← hl]
    rcases hs n hne with h1 | h1
    · obtain ⟨l, h1⟩ := Option.isSome_iff_exists.mp h1
      rw [h1]
    · cases env.locals.lookup n with
      | some l => rfl
      | none =>
        simp only
        rw [hc, hc']
        exact shared_look hi.root hf i (fun a ha => chain_of_env g h a (by rw [hc]; exact List.mem_append_left _ ha)) h1
  obtain ⟨t, ht⟩ := (par_eval G f).1 env' env e (.inr ⟨he, fun n hn => (hlook n hn).symm⟩) σ σ.trace
  have ht : eval G f env e σ = ((eval G f env' e σ).1, { (eval G f env' e σ).2 with trace := t }) := ht
  rw [ht]
  exact ⟨rfl, t, rfl⟩

end

end SvelteStatic.Pkg03Scoping07
