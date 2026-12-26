/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the requirements scope.resolution, scope.global,
  scope.hygiene, scope.hygiene-globals, scope.per-instance and scope.expr.evaluation.

  They are stated twice: for one evaluation, from any state that satisfies the invariant `Good`, and
  for every read that a run of any program records. `Reached p σ` are the states at the end of the
  runs, with the generated names of `emit`.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Run
import SvelteStatic.Pkg03Scoping07Names

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore

/-- `σ` is the state after a run of the emitted code of `p`: for some global object, some operations and
    some fuel. A run stops at the first error, so that these are also the states before an error. -/
def Reached (p : Program) (σ : St) : Prop := ∃ f gs ops, σ = (run (emit p) p f gs ops).2

theorem Reached.good {p : Program} {σ : St} (hn : NoReserved p) (h : Reached p σ) : Good p σ := by
  obtain ⟨f, gs, ops, rfl⟩ := h
  exact (run_both (emit_hygienic hn) f gs ops).2

/-! ## The variable of a binding -/

/-- The cell `l` is the variable of the declaration `b` of the component `m`. -/
def IsVar (σ : St) (m : Nat) (b : Binding) (l : Loc) : Prop :=
  ∃ c, σ.heap[l]? = some c ∧ c.var.m = m ∧ c.var.name = b.name ∧ c.var.span = b.span

section
variable {p : Program} {σ : St} {G : Gen}

theorem find_slot {bs : List Binding} {ls : List Loc} (hl : ls.length = bs.length) (n : String) :
    (bs.find? (fun b => b.name == n)) = ((bs.zip ls).find? (fun x => x.1.name == n)).map (·.1) := by
  induction bs generalizing ls with
  | nil => rfl
  | cons b bs ih =>
    cases ls with
    | nil => cases hl
    | cons l ls =>
      simp only [List.zip_cons_cons, List.find?_cons]
      split
      · rfl
      · exact ih (by simpa using hl)

/-- What the lookup in activations finds is what ResolveBinding finds in their scopes: the activation of
    the scope that declares the binding, and the cell of the binding in it. -/
theorem chainLook_resolve : ∀ {ch : List Act}, (∀ a ∈ ch, ActOk σ a) → ∀ (n : String),
    (∃ pre a post b l, ch = pre ++ a :: post ∧ (∀ x ∈ pre, x.frame.lookup n = none) ∧ a.frame.lookup n = some b ∧
      (b, l) ∈ a.slots ∧ chainLook noGen ch n = .cell l ∧ resolve (frames ch) n = some b) ∨
    (chainLook noGen ch n = .unresolved ∧ resolve (frames ch) n = none)
  | [], _, _ => .inr ⟨rfl, rfl⟩
  | a :: ch, h, n => by
    have hs := find_slot (h a List.mem_cons_self).1 n
    simp only [chainLook, noGen, List.not_mem_nil, ite_false, frames, List.map_cons, resolve]
    cases hf : a.slots.find? (fun x => x.1.name == n) with
    | some x =>
      have hl : a.frame.lookup n = some x.1 := by
        unfold Frame.lookup; rw [hs]; exact congrArg _ hf
      left
      exact ⟨[], a, ch, x.1, x.2, rfl, fun _ h => (List.not_mem_nil h).elim, hl, List.mem_of_find?_eq_some hf, rfl, by rw [hl]⟩
    | none =>
      have hl : a.frame.lookup n = none := by
        unfold Frame.lookup; rw [hs]; exact congrArg _ hf
      rw [hl]
      rcases chainLook_resolve (fun b hb => h b (List.mem_cons_of_mem _ hb)) n with
        ⟨pre, a', post, b, l, rfl, h1, h2⟩ | h1
      · left
        refine ⟨a :: pre, a', post, b, l, rfl, fun x hx => ?_, h2⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl
        · exact h1 x hx
      · exact .inr h1

theorem slot_var {a : Act} (h : ActOk σ a) {b : Binding} {l : Loc} (hs : (b, l) ∈ a.slots) :
    IsVar σ a.key.comp b l := by
  obtain ⟨c, h1, h2, _, h3, h4⟩ := h.2 _ hs
  exact ⟨c, h1, h2, h3, h4⟩

theorem find?_perm {l l' : List Binding} (h : l.Perm l') (hn : (l.map (·.name)).Nodup) (n : String) :
    l.find? (fun b => b.name == n) = l'.find? (fun b => b.name == n) := by
  have key : ∀ {l : List Binding}, (l.map (·.name)).Nodup → ∀ b, l.find? (fun b => b.name == n) = some b ↔
      b ∈ l ∧ b.name = n := by
    intro l hn b
    constructor
    · intro h; exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    · rintro ⟨hb, he⟩
      induction l with
      | nil => cases hb
      | cons a l ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
        rw [List.find?_cons]
        rcases List.mem_cons.mp hb with rfl | hb
        · simp [he]
        · have : (a.name == n) = false := by
            rw [beq_eq_false_iff_ne]; rintro h'; exact hn.1 b hb (he.trans h'.symm)
          rw [this]; exact ih hn.2 hb
  apply Option.ext
  intro b
  rw [key hn, key ((h.map _).nodup_iff.mp hn), h.mem_iff]

/-- **scope.resolution: the order of the declarations is irrelevant.** ResolveBinding gives the same
    binding when the declarations of the scopes, each with distinct names (scope.duplicate), are in any
    other order. Neither `resolve` nor `chainLook` gets the position of the reference. -/
theorem resolution_order (g : Frame → Frame) (n : String) : ∀ (env : Env),
    (∀ fr ∈ env, fr.bindings.Perm (g fr).bindings ∧ (fr.bindings.map (·.name)).Nodup) →
    resolve (env.map g) n = resolve env n
  | [], _ => rfl
  | fr :: env, h => by
    obtain ⟨h1, h2⟩ := h fr List.mem_cons_self
    simp only [List.map_cons, resolve, Frame.lookup, find?_perm h1 h2 n]
    rw [resolution_order g n env fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-! ## One evaluation -/

/-- The value of a variable: a ReferenceError before its initialization. -/
def current (c : Cell) : Res Value :=
  match c.val with
  | some v => .ok v
  | none => .err (.js "ReferenceError")

theorem chain_of_env {env : REnv} (g : Good p σ) (h : EnvOk p σ env) : ∀ a ∈ env.site.chain, ActOk σ a :=
  fun a ha => ((h.1.choose_spec.2.2).mem g a ha).1

/-- **scope.resolution, scope.expr.evaluation: a resolved reference has the current value of the variable of
    its binding.** In any state of a run and any environment in it, let the name `n` not be a variable of
    a function of the fragment; if ResolveBinding gives the binding `b` for `n` from the scope of the
    fragment, then the evaluation of `n` gives the value that the variable of `b` has in this state. The
    generated names `G` have no influence. -/
theorem resolved_reference (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) (hl : env.locals.lookup n = none) {b : Binding}
    (hb : resolve (frames env.site.chain) n = some b) (f : Nat) :
    ∃ l c, σ.heap[l]? = some c ∧ IsVar σ env.site.m b l ∧ look G env n = .cell l ∧
      (eval G (f + 1) env (.ref n) σ).1 = current c := by
  rcases chainLook_resolve (chain_of_env g h) n with ⟨pre, a, post, b', l, he, _, _, hs, hc, hr⟩ | ⟨_, hr⟩
  · rw [hb] at hr; cases hr
    have ha : a ∈ env.site.chain := by rw [he]; simp
    have hv := slot_var (chain_of_env g h a ha) hs
    rw [((h.1.choose_spec.2.2).mem g a ha).2.1] at hv
    have hlk : look G env n = .cell l := by
      rw [look_user hG g h hn]; unfold look; rw [hl]; exact hc
    obtain ⟨c, hc1, _⟩ := id hv
    refine ⟨l, c, hc1, hv, hlk, ?_⟩
    simp only [eval, readRef, hlk, M.bind, cellVal, hc1, Option.bind_some, current]
    cases c.val <;> rfl
  · rw [hb] at hr; cases hr

/-- **scope.global: a global reference is the property of the global object.** If ResolveBinding gives
    nothing for `n`, its evaluation gives the value of the property `n` of the global object, or a
    ReferenceError if there is none, for which `typeof n` is `undefined`. An assignment `n = e` changes
    the property, or throws a ReferenceError if there is none and creates none, after the evaluation of
    `e`; an update expression and a call read `n` first. The generated names `G` have no influence. -/
theorem global_reference (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) (hl : env.locals.lookup n = none)
    (hb : resolve (frames env.site.chain) n = none) (f : Nat) :
    (∀ v, σ.globals.lookup n = some v →
      (eval G (f + 1) env (.ref n) σ).1 = .ok v ∧
      (eval G (f + 1) env (.typeof_ n) σ).1 = .ok (.lit (.str (typeOf v)))) ∧
    (σ.globals.lookup n = none →
      (eval G (f + 1) env (.ref n) σ).1 = .err (.js "ReferenceError") ∧
      (eval G (f + 1) env (.typeof_ n) σ).1 = .ok (.lit (.str "undefined")) ∧
      (eval G (f + 2) env (.call0 (.ref n)) σ).1 = .err (.js "ReferenceError") ∧
      ∀ d pre, (eval G (f + 1) env (.update n d pre) σ).1 = .err (.js "ReferenceError")) ∧
    (∀ (e : Expr) (v : Value) (σ' : St), eval G f env e σ = (.ok v, σ') →
      match σ'.globals.lookup n with
      | some _ => ∃ σ'', eval G (f + 1) env (.assign n e) σ = (.ok v, σ'') ∧ σ''.globals.lookup n = some v ∧
          σ''.heap = σ'.heap ∧ ∀ x, x ≠ n → σ''.globals.lookup x = σ'.globals.lookup x
      | none => eval G (f + 1) env (.assign n e) σ = (.err (.js "ReferenceError"), σ')) := by
  have hlk : look G env n = .unresolved := by
    rw [look_user hG g h hn]; unfold look; rw [hl]
    rcases chainLook_resolve (chain_of_env g h) n with ⟨_, _, _, b, _, _, _, _, _, _, hr⟩ | ⟨hr, _⟩
    · rw [hb] at hr; cases hr
    · exact hr
  refine ⟨fun v hv => ?_, fun hv => ?_, fun e v σ' he => ?_⟩
  · simp [eval, readRef, hlk, M.bind, get, record, hv, M.pure]
  · refine ⟨?_, ?_, ?_, fun d pre => ?_⟩ <;>
      simp [eval, readRef, hlk, M.bind, get, record, hv, M.pure, fail, undef, typeOf]
  · cases hg : σ'.globals.lookup n with
    | some w =>
      refine ⟨{ σ' with globals := (n, v) :: σ'.globals }, ?_, by simp, rfl, fun x hx => ?_⟩
      · simp only [eval, M.bind, he, writeRef, hlk, hg, M.pure]
      · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hx]
    | none => simp only [eval, M.bind, he, writeRef, hlk, hg]

/-! ## Every read of a run -/

theorem trace_event {t : List Event} (h : TraceOk p σ t) {newer older : List Event} {ev : Event}
    (he : t = newer ++ ev :: older) : EvOk p σ older ev := by
  subst he
  induction newer with
  | nil => exact h.1
  | cons a l ih => exact ih h.2

/-- What a site is: a fragment of JavaScript that occurs in the component with the scope chain
    `o.env`, of which the activations are the run-time counterpart. -/
theorem site_occurrence {s : Site} (h : SiteOk p σ s) : ∃ u, p[s.m]? = some u ∧
    ∃ o ∈ occs u.st u.comp, o.js = s.js ∧ o.env = frames s.chain := by
  obtain ⟨u, h1, h2, _⟩ := h; exact ⟨u, h1, h2⟩

/-- **scope.resolution, scope.expr.evaluation for whole runs**: consider any read of a variable of the
    component that a run records, of the name `n`, with the value `v`. The reference occurs in a
    fragment of the scripts or of the template (`o`), which contains the name; ResolveBinding from the
    scope of the fragment gives a binding `b`; what was read is the variable of `b`; and `v` is the value
    that was written to this variable last before the read. -/
theorem run_reads (hn : NoReserved p) (hr : Reached p σ) {newer older : List Event} {s : Site} {n : String} {l : Loc}
    {v : Value} (ht : σ.trace = newer ++ .read s n l v :: older) :
    ∃ u, p[s.m]? = some u ∧ ∃ o ∈ occs u.st u.comp, o.js = s.js ∧ n ∈ u.codes.names o.js ∧
      ∃ b, resolve o.env n = some b ∧ IsVar σ s.m b l ∧ lastWrite older l = some v := by
  have g := hr.good hn
  obtain ⟨h1, h2, h3, h4⟩ := trace_event g.trace ht
  obtain ⟨u, hu, o, ho, hj, he⟩ := site_occurrence h1
  refine ⟨u, hu, o, ho, hj, by rw [hj]; exact h2 u hu n List.mem_cons_self, ?_⟩
  have hch := fun a ha => (h1.choose_spec.2.2).mem g a ha
  rcases chainLook_resolve (fun a ha => (hch a ha).1) n with ⟨pre, a, post, b, l', hc, _, _, hs, hl, hb⟩ | ⟨hl, _⟩
  · rw [h3] at hl; cases hl
    have ha : a ∈ s.chain := by rw [hc]; simp
    have hv := slot_var (hch a ha).1 hs
    rw [(hch a ha).2.1] at hv
    exact ⟨b, by rw [he]; exact hb, hv, h4⟩
  · rw [h3] at hl; cases hl

/-- **scope.global for whole runs**: a name that a run evaluates as a property of the global object is
    one for which ResolveBinding gives nothing from the scope of its fragment. -/
theorem run_globals (hn : NoReserved p) (hr : Reached p σ) {newer older : List Event} {s : Site} {n : String}
    {v : Option Value} (ht : σ.trace = newer ++ .global s n v :: older) :
    ∃ u, p[s.m]? = some u ∧ ∃ o ∈ occs u.st u.comp, o.js = s.js ∧ n ∈ u.codes.names o.js ∧
      resolve o.env n = none := by
  have g := hr.good hn
  obtain ⟨h1, h2, h3⟩ := trace_event g.trace ht
  obtain ⟨u, hu, o, ho, hj, he⟩ := site_occurrence h1
  refine ⟨u, hu, o, ho, hj, by rw [hj]; exact h2 u hu n List.mem_cons_self, ?_⟩
  rcases chainLook_resolve (fun a ha => ((h1.choose_spec.2.2).mem g a ha).1) n with
    ⟨_, _, _, _, _, _, _, _, _, hl, _⟩ | ⟨_, hb⟩
  · rw [h3] at hl; cases hl
  · rw [he]; exact hb

/-- The references of the module script resolve as `refOccs` says, which adds the snippets that
    snippet.export.module-visible makes visible: a component whose module script names such a snippet
    is outside the model (`moduleApart`), so that they are irrelevant for the others. -/
theorem module_reference {u : CompUnit} (syn : JsSyntax) (ha : moduleApart u = true) {it : TopLevelItem}
    (hit : it ∈ itemsOf (moduleScript u.comp)) {n : String} (hn : n ∈ u.codes.names (itemJs it)) :
    resolve (moduleEnv u.comp ++ [moduleSnippetFrame syn u.st u.comp]) n = resolve (moduleEnv u.comp) n := by
  simp only [moduleEnv, List.cons_append, List.nil_append, resolve]
  cases hl : (moduleFrame u.comp).lookup n with
  | some b => rfl
  | none =>
    simp only
    cases hs : (moduleSnippetFrame syn u.st u.comp).lookup n with
    | none => rfl
    | some b =>
      exfalso
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp ha it hit) n hn
      rw [hl] at h1
      simp only [Option.isSome_none, Bool.false_or, List.all_eq_true, bne_iff_ne] at h1
      have h2 := List.mem_of_find?_eq_some hs
      have h3 : b.name = n := by simpa using List.find?_some hs
      simp only [moduleSnippetFrame, List.mem_filterMap] at h2
      obtain ⟨s, h4, h5⟩ := h2
      split at h5
      · cases h5
      · split at h5
        · cases h5; exact h1 s h4 h3
        · cases h5

/-! ## Hygiene -/

/-- **scope.hygiene, scope.hygiene-globals**: a component may declare and reference any name that is not
    reserved. Running the emitted code, in which the implementation declares its own names in the scopes
    of the component and uses them, has the same results as running the component without any
    generated name: the same rendered trees, logged values, errors and final state. -/
theorem hygiene (hn : NoReserved p) (f : Nat) (gs : List (String × Lit)) (ops : List Op) :
    run (emit p) p f gs ops = run noGen p f gs ops :=
  (run_both (emit_hygienic hn) f gs ops).1

/-- **scope.hygiene, for one reference**: in the emitted code, a name of the component denotes the variable of
    the binding that ResolveBinding gives, never a declaration of the implementation. -/
theorem hygiene_reference (hn : NoReserved p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hs : NamesOk p env.site [n]) (hl : env.locals.lookup n = none) :
    (∀ b, resolve (frames env.site.chain) n = some b →
      ∃ l, look (emit p) env n = .cell l ∧ IsVar σ env.site.m b l) ∧
    (resolve (frames env.site.chain) n = none → look (emit p) env n = .unresolved) := by
  rw [look_user (emit_hygienic hn) g h hs]
  unfold look
  rw [hl]
  rcases chainLook_resolve (chain_of_env g h) n with ⟨pre, a, post, b', l, he, _, _, hs, hc, hr⟩ | ⟨hc, hr⟩
  · have ha : a ∈ env.site.chain := by rw [he]; simp
    have hv := slot_var (chain_of_env g h a ha) hs
    rw [((h.1.choose_spec.2.2).mem g a ha).2.1] at hv
    exact ⟨fun b hb => by rw [hr] at hb; cases hb; exact ⟨l, hc, hv⟩, fun hb => by rw [hr] at hb; cases hb⟩
  · exact ⟨fun b hb => (by rw [hr] at hb; cases hb), fun _ => hc⟩

/-- The other half of hygiene: no name of the component hides a generated name where the emitted code
    uses it, in any environment of a run, also inside the functions of the component. -/
theorem hygiene_generated (hn : NoReserved p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {a : Act}
    (ha : a ∈ env.site.chain) {n : String} (hg : n ∈ emit p a.key) : look (emit p) env n = .gen a.key := by
  have := envCheck (emit_hygienic hn) g h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this a ha) n hg)

/-! ## Instances -/

/-- The cells of an activation are variables of its instance. -/
theorem cell_owner {a : Act} (h : ActOk σ a) {l : Loc} (hl : l ∈ a.cells) :
    ∃ c, σ.heap[l]? = some c ∧ c.var.inst = a.inst ∧ c.var.m = a.key.comp := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have hb : k < a.frame.bindings.length := by rw [← h.1]; exact hk
  obtain ⟨c, h1, h2, h3, _⟩ := h.2 (a.frame.bindings[k], a.cells[k])
    (List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hk⟩⟩)
  exact ⟨c, h1, h3, h2⟩

/-- **scope.per-instance: an instantiation creates its variables.** The instance gets a new number, and the
    cells of its template scope and of its instance scope, one for each binding of these scopes, did not
    exist before; the module scope is the activation that existed before. -/
theorem instantiation_fresh (hG : Hygienic G p) (g : Good p σ) {u : CompUnit} {m : Nat} (hu : p[m]? = some u)
    {i : Nat} {x : Instance} {mod : Act} {σ' : St} (h : setup G u m σ = (.ok (i, x, mod), σ')) :
    σ.insts[i]? = none ∧ σ'.insts[i]? = some x ∧ σ.mods[m]? = some mod ∧ σ'.mods[m]? = some mod ∧
      x.root.frame = rootFrame u.st u.comp ∧ x.root.cells.length = x.root.frame.bindings.length ∧
      x.script.frame = instanceFrame u.st u.comp ∧ x.script.cells.length = x.script.frame.bindings.length ∧
      ∀ l ∈ x.root.cells ++ x.script.cells, σ.heap[l]? = none ∧
        ∃ c, σ'.heap[l]? = some c ∧ c.var.inst = some i ∧ c.var.m = m := by
  obtain ⟨_, g', _, hq⟩ := tri_setup hG g hu
  rw [h] at g' hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq _ rfl
  simp only at g' h1 h2 h3 h4 h5 h6
  have hx := g'.insts _ _ h1
  obtain ⟨u', hu', h7, h8⟩ := hx.frame
  rw [h3, hu] at hu'; cases hu'
  refine ⟨List.getElem?_eq_none (by omega), h1, h4, h2, h7, hx.root.1, h8, hx.script.1, fun l hl => ⟨h6 l hl, ?_⟩⟩
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨c, hc, h9, h10⟩ := cell_owner hx.root hl
    exact ⟨c, hc, by rw [h9, hx.rootInst], by rw [h10, hx.rootKey]; exact h3⟩
  · obtain ⟨c, hc, h9, h10⟩ := cell_owner hx.script hl
    exact ⟨c, hc, by rw [h9, hx.scriptInst], by rw [h10, hx.scriptKey]; exact h3⟩

/-- **scope.per-instance: an instantiation of a scope creates its variables**, also for the scopes of the
    template: each activation of a scope, by `openFrag` or by `setup`, has cells that did not exist
    before, one for each binding of the scope. -/
theorem activation_fresh (g : Good p σ) (key : ScopeKey) (inst : Option Nat) (fr : Frame) :
    ∃ a σ', activate key inst fr σ = (.ok a, σ') ∧ a.frame = fr ∧ a.cells.length = fr.bindings.length ∧
      σ'.acts = σ.acts ++ [a] ∧ ∀ l ∈ a.cells, σ.heap[l]? = none ∧ ∃ c, σ'.heap[l]? = some c ∧ c.var.inst = inst := by
  obtain ⟨_, _, _, hq⟩ := tri_activate g key inst fr
  obtain ⟨a, σ', h⟩ : ∃ a σ', activate key inst fr σ = (.ok a, σ') := ⟨_, _, rfl⟩
  rw [h] at hq
  obtain ⟨h1, _, h3, h4, _, _, h7, h8⟩ := hq a rfl
  refine ⟨a, σ', h, h4, by rw [← h4]; exact h1.1, h7, fun l hl => ⟨h8 l hl, ?_⟩⟩
  obtain ⟨c, hc, h9, _⟩ := cell_owner h1 hl
  exact ⟨c, hc, by rw [h9]; exact h3⟩

/-- **scope.per-instance: no two activations of a run share a variable.** -/
theorem activations_apart (hn : NoReserved p) (hr : Reached p σ) {i j : Nat} {a b : Act} (hij : i < j)
    (ha : σ.acts[i]? = some a) (hb : σ.acts[j]? = some b) : ∀ l ∈ a.cells, l ∉ b.cells := by
  have h := (hr.good hn).apart
  intro l h1 h2
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rw [List.Nodup, List.pairwise_flatMap] at h
  exact List.pairwise_iff_getElem.mp h.2 i j hi hj hij l h1 l h2 rfl

/-- The cell of a name that is found outside the module scope belongs to the instance; the cell of a name
    that is found in the module scope is one of the activation of the module. -/
theorem owner_of_look (g : Good p σ) {m : Nat} {inst : Option Nat} {ch : List Act} (hc : ChainOk p σ m inst ch)
    {n : String} {l : Loc} (hl : chainLook noGen ch n = .cell l) :
    ∃ mod c, σ.mods[m]? = some mod ∧ ch.getLast? = some mod ∧ σ.heap[l]? = some c ∧ c.var.m = m ∧
      if (resolve (frames ch.dropLast) n).isSome then inst.isSome ∧ c.var.inst = inst
      else l ∈ mod.cells ∧ c.var.inst = none := by
  have hmem := hc.mem g
  obtain ⟨mod, hm, h2⟩ := hc
  have hmod := g.mods _ _ hm
  -- the chain without the module scope belongs to the instance
  obtain ⟨pre, he, hpre⟩ : ∃ pre, ch = pre ++ [mod] ∧ ∀ a ∈ pre, inst.isSome ∧ a.inst = inst := by
    cases inst with
    | none => exact ⟨[], h2, fun _ h => (List.not_mem_nil h).elim⟩
    | some i =>
      obtain ⟨x, pre, r, h3, h4, h5, h7, h6⟩ := h2
      have hx := g.insts _ _ h3
      refine ⟨pre ++ [r, x.script], by rw [h5]; simp, fun a ha => ⟨rfl, ?_⟩⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl | rfl
      · exact (h6 a ha).2.1
      · rcases h7 with rfl | ⟨_, _, _, rfl⟩
        · exact hx.rootInst
        · exact hx.rootInst
      · exact hx.scriptInst
  subst he
  have hok : ∀ a ∈ pre, ActOk σ a := fun a ha => (hmem a (List.mem_append_left _ ha)).1
  rcases chainLook_resolve (fun a ha => (hmem a ha).1) n with ⟨q, a, post, b, l', h3, h4, h5, h6, h7, _⟩ | ⟨h7, _⟩
  · rw [hl] at h7; cases h7
    obtain ⟨c, h8, h9, h10⟩ := cell_owner (hmem a (by rw [h3]; simp)).1 (List.of_mem_zip h6).2
    rw [(hmem a (by rw [h3]; simp)).2.1] at h10
    refine ⟨mod, c, hm, by simp, h8, h10, ?_⟩
    rw [List.dropLast_concat]
    -- the activation is the last one exactly when nothing before declares the name
    rcases List.eq_nil_or_concat post with rfl | ⟨post', y, rfl⟩
    · have h11 : pre = q ∧ mod = a := by
        have := List.append_inj' (t₁ := [mod]) (t₂ := [a]) h3 rfl
        exact ⟨this.1, by simpa using this.2⟩
      obtain ⟨rfl, rfl⟩ := h11
      have : resolve (frames pre) n = none := by
        rcases chainLook_resolve hok n with ⟨q', a', _, b', _, h12, _, h13, _⟩ | ⟨_, h12⟩
        · rw [h4 a' (by rw [h12]; simp)] at h13; cases h13
        · exact h12
      rw [this]
      exact ⟨(List.of_mem_zip h6).2, by rw [h9]; exact hmod.inst⟩
    · have h11 : pre = q ++ a :: post' := by
        have h3 : pre ++ [mod] = (q ++ a :: post') ++ [y] := by rw [h3]; simp
        exact (List.append_inj' h3 rfl).1
      have : (resolve (frames pre) n).isSome = true := by
        rcases chainLook_resolve hok n with ⟨_, _, _, _, _, _, _, _, _, _, h12⟩ | ⟨h12, _⟩
        · rw [h12]; rfl
        · exfalso
          have h13 : ∀ {ch : List Act}, a ∈ ch → (∀ a ∈ ch, ActOk σ a) → chainLook noGen ch n ≠ .unresolved := by
            intro ch ha hch h
            rcases chainLook_resolve hch n with ⟨_, _, _, _, _, _, _, _, _, h', _⟩ | ⟨_, h'⟩
            · rw [h] at h'; cases h'
            · have : ∀ {env : Env}, a.frame ∈ env → resolve env n ≠ none := by
                intro env
                induction env with
                | nil => intro h; cases h
                | cons fr env ih =>
                  intro h
                  simp only [resolve]
                  cases hf : fr.lookup n with
                  | some _ => simp
                  | none =>
                    rcases List.mem_cons.mp h with h | h
                    · rw [← h, h5] at hf; cases hf
                    · exact ih h
              exact this (List.mem_map.mpr ⟨a, ha, rfl⟩) h'
          exact h13 (by rw [h11]; simp) hok h12
      rw [ite_eq_left this, h9]
      exact hpre a (by rw [h11]; simp)
  · rw [hl] at h7; cases h7

/-- **scope.per-instance for whole runs**: consider any read that a run records in an instance `s.inst` of a
    component. If the binding is found in the instance scope or in a scope of the template (every scope
    but the last of the chain), the variable belongs to this instance and to no other. If it is found
    in the module scope, the variable is one of the single activation of the module of the component,
    whatever the instance. -/
theorem run_owner (hn : NoReserved p) (hr : Reached p σ) {newer older : List Event} {s : Site} {n : String} {l : Loc}
    {v : Value} (ht : σ.trace = newer ++ .read s n l v :: older) :
    ∃ mod c, σ.mods[s.m]? = some mod ∧ σ.heap[l]? = some c ∧ c.var.m = s.m ∧
      if (resolve (frames s.chain.dropLast) n).isSome then s.inst.isSome ∧ c.var.inst = s.inst
      else l ∈ mod.cells ∧ c.var.inst = none := by
  have g := hr.good hn
  obtain ⟨h1, _, h3, _⟩ := trace_event g.trace ht
  obtain ⟨mod, c, h4, _, h5⟩ := owner_of_look g h1.choose_spec.2.2 h3
  exact ⟨mod, c, h4, h5⟩

/-- **scope.per-instance: a change in one instance is not seen in another.** An assignment to a name `n` in
    the instance `i`, whose binding is not in the module scope, changes no variable of another instance and
    no variable of a module. -/
theorem instance_write (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {i : Nat}
    (hi : env.site.inst = some i) {n : String} (hn : NamesOk p env.site [n]) (hl : env.locals.lookup n = none)
    (hb : (resolve (frames env.site.chain.dropLast) n).isSome = true) (v : Value) {l : Loc} {c : Cell}
    (hc : σ.heap[l]? = some c) (hne : c.var.inst ≠ some i) : (writeRef G env n v σ).2.heap[l]? = some c := by
  unfold writeRef
  rw [look_user hG g h hn]
  have hlk : look noGen env n = chainLook noGen env.site.chain n := by unfold look; rw [hl]
  rw [hlk]
  rcases chainLook_resolve (chain_of_env g h) n with ⟨_, _, _, _, l', _, _, _, _, h1, _⟩ | ⟨h1, _⟩
  · rw [h1]
    obtain ⟨_, c', _, _, h2, _, h3⟩ := owner_of_look g h.1.choose_spec.2.2 h1
    rw [ite_eq_left hb, hi] at h3
    have hll : l' ≠ l := by
      rintro rfl
      rw [hc] at h2; cases h2
      exact hne h3.2
    simp only [M.bind, cellVal, h2, Option.bind_some]
    cases c'.val with
    | none => exact hc
    | some _ => simp only [put, List.getElem?_modify, hll, ite_false]; simpa using hc
  · rw [h1]
    simp only
    split <;> exact hc

end

end SvelteStatic.Pkg03Scoping07
