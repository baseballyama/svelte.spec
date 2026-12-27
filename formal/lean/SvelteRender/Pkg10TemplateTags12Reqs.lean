/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: the requirements of declaration tags at run time
  (sec-declaration-tag-runtime), for every template of the model, every scope and every sequence of clicks.

  `Reach C ns σ x s`: `x` is the instance and `s` the store of the component after the mount and some clicks.
  `Sub ns x ms env ks`: the fragment `ms` of the template `ns` has in `x` an instance with the scope `env` and the
  nodes `ks`.

  * decl.const-order: `const_order`, `const_order_runes`, `const_order_legacy`, `legacy_keeps_tags`, `reads_preceding`
  * decl.evaluate-once: `evaluate_once`, `evaluated_at_creation`, `plain_keeps_value`
  * decl.before-use: `before_use`
  * decl.let-plain: `let_plain`, `let_plain_value`
  * decl.state: `state_shown`, `state_assigned`, `state_own`
  * decl.derived: `derived_shown`, `derived_read`, `derived_shown_unique`
  * decl.destructuring: `destructuring`, `destructuring_derived`, `reads_preceding`
  * decl.tdz: `tdz`, `tdz_later`, `tdz_derived`, `no_tdz`
-/
import SvelteRender.Pkg10TemplateTags12Order
import SvelteRender.Pkg10TemplateTags12Events
import SvelteRender.Pkg09ControlFlow06Parts

namespace SvelteRender.Pkg10TemplateTags12

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat Step follow askQ evalE bindP out asks nullish truthy toText
  typeError referenceError strictEq out_bind out_pure ebind_eq_ok)

set_option autoImplicit false

/-! ## The fragments of an instance -/

/-- The fragment `ms` has an instance with the scope `env'` and the nodes `ks` in the instance `x` of the fragment `ns`:
    `x` itself, or in an element, the shown branch of an if block, or an item of an each block. -/
inductive Sub : List Nd → In → List Nd → Scope → List In → Prop
  | here {ns : List Nd} {env : Scope} {ks : List In} : Sub ns (.frag env ks) ns env ks
  | el {ns kids ms : List Nd} {env env' : Scope} {xs ks : List In} {i : Nat} {t : String} {f : In} :
      ns[i]? = some (.el t kids) → xs[i]? = some (.el f) → Sub kids f ms env' ks → Sub ns (.frag env xs) ms env' ks
  | ifb {ns a b ms : List Nd} {env env' : Scope} {xs ks : List In} {i : Nat} {e : TE} {ds : List Dep} {v : Bool} {f : In} :
      ns[i]? = some (.ifb e a b) → xs[i]? = some (.ifb ds v f) → Sub (if v then a else b) f ms env' ks →
      Sub ns (.frag env xs) ms env' ks
  | each {ns body ms : List Nd} {env env' env'' : Scope} {xs ks fs : List In} {i j : Nat} {e : TE} {p : Pat}
      {idx : Option String} {ds : List Dep} {f : In} : ns[i]? = some (.each e p idx body) →
      xs[i]? = some (.each ds fs) → fs[j]? = some (.item env'' f) → Sub body f ms env' ks →
      Sub ns (.frag env xs) ms env' ks

theorem okL_get {C : Cfg} {fr : Bool} {s : Store} : ∀ {ns : List Nd} {env : Scope} {xs : List In},
    OkL C fr s ns env xs → ∀ {i : Nat} {nd : Nd}, ns[i]? = some nd → ∃ x, xs[i]? = some x ∧ OkN C fr s nd env x
  | [], _, _, _, _, _, h => by simp at h
  | nd :: ns, env, xs, h, i, nd', hi => by
    unfold OkL at h
    obtain ⟨x, xs', rfl, h1, h2⟩ := h
    cases i with
    | zero => cases hi; exact ⟨x, rfl, h1⟩
    | succ i => exact okL_get h2 hi

/-- Every fragment of an instance has its declarators in cells of its own, and its nodes are up to date. -/
theorem sub_ok {C : Cfg} {fr : Bool} {s : Store} {ns ms : List Nd} {x : In} {env' : Scope} {ks : List In}
    (h : Sub ns x ms env' ks) : ∀ {env : Scope}, OkF C fr s ns env x →
    ∃ c outer, env' = scopeOf c (C.dcls (tagsOf ms)) ++ outer ∧ Made s (C.dcls (tagsOf ms)) c env' ∧
      OkL C fr s ms env' ks := by
  induction h with
  | here => rintro env ⟨c, env', ks, h1, h2, h3, h4⟩; cases h1; exact ⟨c, env, h2, h3, h4⟩
  | el h1 h2 _ ih =>
    rintro env ⟨c, env', ks, k1, k2, k3, k4⟩
    cases k1
    obtain ⟨x, q1, q2⟩ := okL_get k4 h1
    rw [h2] at q1; cases q1
    unfold OkN at q2
    obtain ⟨f, e, q⟩ := q2
    cases e; exact ih q
  | @ifb _ _ _ _ _ _ _ _ _ _ _ v _ h1 h2 _ ih =>
    rintro env ⟨c, env', ks, k1, k2, k3, k4⟩
    cases k1
    obtain ⟨x, q1, q2⟩ := okL_get k4 h1
    rw [h2] at q1; cases q1
    unfold OkN at q2
    obtain ⟨ds, v', f, e, _, q3, q4⟩ := q2
    cases e
    cases v with
    | true => exact ih (q3 rfl)
    | false => exact ih (q4 rfl)
  | each h1 h2 h3 _ ih =>
    rintro env ⟨c, env', ks, k1, k2, k3, k4⟩
    cases k1
    obtain ⟨x, q1, q2⟩ := okL_get k4 h1
    rw [h2] at q1; cases q1
    unfold OkN at q2
    obtain ⟨ds, fs, e, _, q3⟩ := q2
    cases e
    obtain ⟨c, env1, g, e1, _, _, q4⟩ := q3 _ _ h3
    cases e1; exact ih q4

/-! ## Names -/

theorem lookup_append {β : Type} (x : String) : ∀ (l m : List (String × β)),
    (l ++ m).lookup x = (l.lookup x).or (m.lookup x)
  | [], m => by simp
  | (k, v) :: l, m => by
    simp only [List.cons_append, List.lookup_cons]
    split
    · rfl
    · exact lookup_append x l m

theorem lookup_names (x : String) (c : Nat) : ∀ l : List String,
    (l.map fun y => (y, c)).lookup x = if x ∈ l then some c else none
  | [] => by simp
  | y :: l => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · next h => rw [beq_iff_eq] at h; subst h; simp
    · next h =>
      rw [beq_eq_false_iff_ne] at h
      rw [lookup_names x c l]; simp [h]

/-- A name of the declarators refers to the cell of the first one that declares it; a component declares a name once
    (scope.duplicate). -/
theorem scope_declared {x : String} {outer : Scope} : ∀ (ds : List Dcl) (c : Nat), (∃ d ∈ ds, x ∈ d.names) →
    ∃ i d, ds[i]? = some d ∧ x ∈ d.names ∧ (scopeOf c ds ++ outer).lookup x = some (c + i) ∧
      ∀ j d', j < i → ds[j]? = some d' → x ∉ d'.names
  | [], _, h => by simp at h
  | d :: ds, c, h => by
    by_cases hx : x ∈ d.names
    · exact ⟨0, d, rfl, hx, by simp [scopeOf, lookup_append, lookup_names, hx], fun j d' h => by omega⟩
    · obtain ⟨d1, h1, h2⟩ := h
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact absurd h2 hx
      · obtain ⟨i, d', k1, k2, k3, k4⟩ := scope_declared ds (c + 1) ⟨d1, h1, h2⟩
        refine ⟨i + 1, d', k1, k2, ?_, fun j d2 hj h2 => ?_⟩
        · simp only [scopeOf, List.append_assoc, lookup_append, lookup_names, hx, ite_false]
          rw [lookup_append] at k3
          rw [show c + (i + 1) = c + 1 + i by omega]; simpa using k3
        · cases j with
          | zero => cases h2; exact hx
          | succ j => exact k4 j d2 (by omega) h2

/-! ## decl.destructuring -/

/-- What the evaluation of a declarator gives (decl.destructuring): `v` is the value of the initializer; the names of
    `V` are exactly the names of the pattern, in order; and each has the part of `v` at its path in the pattern
    (`Pat.paths`, `follow`): the property or the element that each enclosing pattern names, the default value where the
    part is undefined, evaluated with the names declared before it, and the rest at a rest element. -/
def Destructured (A : Answers) (d : Dcl) (v : Val) (V : Vals) : Prop :=
  out A (exprP d.init) = .ok v ∧ V.map Prod.fst = d.names ∧
    V.map (fun e => (e.1, (Except.ok e.2 : Except Val Val))) =
      (d.pat.paths [] 0).map (fun q => (q.1, follow A d.names V q.2 v))

/-- The evaluation of a declarator binds the names as the ECMAScript declaration does (decl.destructuring). -/
theorem prog_destructures {A : Answers} {d : Dcl} {V : Vals} (h : out A d.prog = .ok V) :
    ∃ v, Destructured A d v V := by
  have h : out A (exprP d.init >>= fun v => bindP d.names d.pat v []) = .ok V := h
  rw [out_bind] at h
  obtain ⟨v, h1, h2⟩ := ebind_eq_ok h
  obtain ⟨N, e, hn⟩ := Pkg09ControlFlow06.bindP_ext A d.names d.pat v [] V h2
  rw [List.nil_append] at e
  subst e
  exact ⟨v, h1, hn, Pkg09ControlFlow06.bindP_parts A d.names d.pat v v [] V V [] [] h2 (by simp) rfl⟩

theorem lookup_isSome {x : String} : ∀ {V : Vals}, x ∈ V.map Prod.fst → ∃ v, V.lookup x = some v
  | [], h => by simp at h
  | (k, w) :: V, h => by
    simp only [List.lookup_cons]
    split
    · exact ⟨w, rfl⟩
    · next hk =>
      rw [beq_eq_false_iff_ne] at hk
      rcases List.mem_cons.1 h with h | h
      · exact absurd h hk
      · exact lookup_isSome h

/-- **decl.destructuring**, for a variable or a state variable (and a const tag whose initializer runs at once): after the
    evaluation of the tags of a fragment, the cell of each declarator has the values that `Destructured` gives to the
    names of its pattern; every name that its initializer and its default values read has the value that it has in the
    scope of the fragment, also a name of an earlier declarator. -/
theorem destructuring {C : Cfg} {tags : List Tg} {env env' : Scope} {s t : Store}
    (h : declare C tags env s = (.ok env', t)) {i : Nat} {d : Dcl} (hd : (C.dcls tags)[i]? = some d)
    (he : C.eager d = true) : ∃ a v, t.cells[s.cells.length + i]? = some a ∧ Holds d env' a ∧
      Destructured (ans t env') d v a.slots.vals := by
  have k := (declare_spec C tags env s).2 env' (by rw [h])
  rw [h] at k
  obtain ⟨a, ds, h1, h2, _⟩ := k.2.vals i d hd he
  obtain ⟨b, h3, h4⟩ := k.2.made i d hd
  rw [h1] at h3; cases h3
  obtain ⟨v, hv⟩ := prog_destructures h2.out
  exact ⟨a, v, h1, h4, hv⟩

/-- The evaluation of a list of declarators is that of its first part and then of the rest. -/
theorem declareL_append (C : Cfg) (env : Scope) : ∀ (ds es : List Dcl) (c : Nat) (s : Store),
    declareL C env c (ds ++ es) s =
      (declareL C env c ds s).andThen fun _ s => declareL C env (c + ds.length) es s
  | [], es, c, s => rfl
  | d :: ds, es, c, s => by
    simp only [List.cons_append, declareL]
    generalize declare1 C c d env s = r
    obtain ⟨r, s1⟩ := r
    cases r with
    | error e => rfl
    | ok u =>
      simp only [Res.andThen]
      rw [declareL_append C env ds es (c + 1) s1, List.length_cons, show c + (ds.length + 1) = c + 1 + ds.length by omega]
      rfl

theorem evaluated_names {C : Cfg} {s : Store} {env : Scope} {d : Dcl} {c : Nat} (h : Evaluated C s env d c) {x : String}
    (hx : x ∈ d.names) : ∃ a v, s.cells[c]? = some a ∧ a.slots.vals.lookup x = some v := by
  obtain ⟨a, ds, h1, h2, _⟩ := h
  obtain ⟨v, _, h3, _⟩ := prog_destructures h2.out
  obtain ⟨w, hw⟩ := lookup_isSome (V := a.slots.vals) (by rw [h3]; exact hx)
  exact ⟨a, w, h1, hw⟩

/-- **decl.const-order**, **decl.destructuring**: when a declarator or a const tag is evaluated, a read of a variable or of
    a state variable of a declarator that precedes it, in an earlier tag or in the same one, gives the value of the
    variable, and no exception. `s1` is the store at this point. -/
theorem reads_preceding {C : Cfg} (hC : 0 < C.depth) {env' : Scope} {c : Nat} {pre : List Dcl} {s0 s1 : Store}
    (hu : ∀ i, i < pre.length → s0.cells[c + i]? = some .uninit) (h : declareL C env' c pre s0 = (.ok (), s1))
    {i : Nat} {d : Dcl} (hd : pre[i]? = some d) (hk : d.kind = .plain ∨ d.kind = .state) {x : String}
    (hx : x ∈ d.names) (hl : env'.lookup x = some (c + i)) :
    ∃ sl v, s1.cells[c + i]? = some (.var (d.kind = .state) sl) ∧ sl.vals.lookup x = some v ∧
      look (get C.depth []) env' x s1 = (.ok ⟨x, c + i, ⟨d.kind = .state, sl.ver x, v⟩⟩, s1) := by
  have k := (declareL_spec C env' pre c s0 hu).1.2 () (by rw [h])
  rw [h] at k
  have he : C.eager d = true := by unfold Cfg.eager; rcases hk with e | e <;> rw [e]
  obtain ⟨a, v, h1, h2⟩ := evaluated_names (k.vals i d hd he) hx
  obtain ⟨b, h3, h4⟩ := k.made i d hd
  rw [h1] at h3; cases h3
  have : ∃ sl, a = .var (d.kind = .state) sl := by
    unfold Holds at h4
    rcases hk with e | e <;> rw [e] at h4 ⊢ <;> obtain ⟨sl, rfl⟩ := h4 <;> exact ⟨sl, by simp⟩
  obtain ⟨sl, rfl⟩ := this
  refine ⟨sl, v, h1, h2, ?_⟩
  unfold look
  rw [hl]
  obtain ⟨n, hn⟩ : ∃ n, C.depth = n + 1 := ⟨C.depth - 1, by omega⟩
  have h2 : sl.vals.lookup x = some v := h2
  simp only [hn, get, List.not_mem_nil, ite_false, h1, Store.rd, Cell.slots, h2, Cell.sig, Res.andThen]

/-! ## decl.const-order -/

/-- **decl.const-order**: when an instance of a fragment is created, the initializers of its declaration tags, and of its
    const tags where they run at once (on the server and in development mode), run once each, in the order `C.dcls tags`;
    `ran` is the list of these runs, which is a part of the log in this order. The other new entries of the log are runs of
    other cells: of deriveds that these initializers read. -/
theorem const_order {C : Cfg} {tags : List Tg} {env env' : Scope} {s t : Store}
    (h : declare C tags env s = (.ok env', t)) :
    ∃ l, t.log = s.log ++ l ∧ (ran C s.cells.length (C.dcls tags)).Sublist l ∧
      ∀ e ∈ ran C s.cells.length (C.dcls tags), runs e.1 l = 1 := by
  have k := (declare_spec C tags env s).2 env' (by rw [h])
  rw [h] at k
  exact k.2.log

/-- In runes mode the order is the source order: tag by tag, and in a tag declarator by declarator (decl.const-order). -/
theorem const_order_runes {C : Cfg} (h : C.legacy = false) (tags : List Tg) : C.dcls tags = tags.flatMap Tg.dcls := by
  simp only [Cfg.dcls, Cfg.order, h, Bool.false_eq_true, ite_false]

/-- In legacy mode the order is the one that LegacyTagOrder gives (sec-legacytagorder, `VisL`; decl.const-order), which
    exists since const tags without a cycle compile only (const.cycle). It has every tag once. -/
theorem const_order_legacy {C : Cfg} (h : C.legacy = true) {tags : List Tg} (ha : Acyclic tags) :
    ∃ l, VisL tags [] (List.range tags.length) l ∧ C.dcls tags = (l.filterMap (tags[·]?)).flatMap Tg.dcls ∧
      l.Nodup ∧ (∀ i, i ∈ l ↔ i < tags.length) := by
  obtain ⟨l, hl⟩ := legacyOrder_total ha
  have p := vis_perm ha hl
  exact ⟨l, legacyOrder_sound hl, by simp only [Cfg.dcls, Cfg.order, h, ite_true, hl], p.1, p.2⟩

/-- **A const tag can read a declaration tag that precedes it, in both modes** (decl.const-order): in the order of the
    evaluation, the declaration tag number `i` comes before the tag number `j` that follows it in the source; in legacy
    mode, unless `j` is moved, since a const tag before number `i` references it. With `reads_preceding`. -/
theorem legacy_keeps_tags {C : Cfg} {tags : List Tg} (ha : Acyclic tags) {i j : Nat} {ds : List Dcl} {u : Tg}
    (hi : tags[i]? = some (.decl ds)) (hj : tags[j]? = some u) (hij : i < j)
    (hr : C.legacy = true → ∀ k, k < i → ¬ Reaches tags k j) :
    ∃ pre mid post, C.dcls tags = pre ++ ds ++ mid ++ u.dcls ++ post := by
  have split : ∀ (l a b : List Nat), l = a ++ i :: b → j ∈ b →
      ∃ pre mid post, (l.filterMap (tags[·]?)).flatMap Tg.dcls = pre ++ ds ++ mid ++ u.dcls ++ post := by
    rintro l a b rfl hb
    obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hb
    refine ⟨(a.filterMap (tags[·]?)).flatMap Tg.dcls, (b1.filterMap (tags[·]?)).flatMap Tg.dcls,
      (b2.filterMap (tags[·]?)).flatMap Tg.dcls, ?_⟩
    simp [List.filterMap_append, hi, hj, Tg.dcls, List.append_assoc]
  have hlt : j < tags.length := by
    rcases Nat.lt_or_ge j tags.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  cases hm : C.legacy with
  | true =>
    obtain ⟨l, hl⟩ := legacyOrder_total ha
    obtain ⟨a, b, h1, h2, _⟩ := vis_keeps hl ⟨ds, hi⟩ hij hlt (hr hm)
    simp only [Cfg.dcls, Cfg.order, hm, ite_true, hl]
    exact split l a b h1 h2
  | false =>
    rw [const_order_runes hm]
    have e1 : tags = tags.take i ++ .decl ds :: tags.drop (i + 1) := by
      have : tags[i]'(by omega) = .decl ds := by
        rw [List.getElem?_eq_getElem (by omega)] at hi; exact Option.some.inj hi
      rw [← this, List.getElem_cons_drop, List.take_append_drop]
    have hu : u ∈ tags.drop (i + 1) := by
      refine List.mem_of_getElem? (i := j - (i + 1)) ?_
      rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega]; exact hj
    obtain ⟨m1, m2, e2⟩ := List.append_of_mem hu
    refine ⟨(tags.take i).flatMap Tg.dcls, m1.flatMap Tg.dcls, m2.flatMap Tg.dcls, ?_⟩
    conv => lhs; rw [e1, e2]
    simp [Tg.dcls, List.append_assoc]

/-! ## decl.tdz -/

/-- The evaluation of `p` in the store `s` comes to the read of the name `y`, in the store `s'`: the reads before it gave
    values (sec-resolvebinding). -/
inductive Comes (rd : String → Store → Res Dep) {α : Type} : P α → Store → String → Store → Prop
  | here {y : String} {k : Val → P α} {s : Store} : Comes rd (.ask (.glob y) k) s y s
  | step {x y : String} {k : Val → P α} {s s1 s' : Store} {d : Dep} : rd x s = (.ok d, s1) →
      Comes rd (k d.rd.val) s1 y s' → Comes rd (.ask (.glob x) k) s y s'
  | note {i : Nat} {k : P α} {s s' : Store} {y : String} : Comes rd k s y s' → Comes rd (.note i k) s y s'

theorem comes_throws {rd : String → Store → Res Dep} {α : Type} {p : P α} {s s' s2 : Store} {y : String} {e : Val}
    (h : Comes rd p s y s') (hy : rd y s' = (.error e, s2)) : runP rd p s = (.error e, s2) := by
  induction h with
  | here => simp only [runP, hy, Res.andThen]
  | step h1 _ ih => simp only [runP, h1, Res.andThen, ih hy]
  | note _ ih => exact ih hy

/-- A read of a cell that is not initialized throws a ReferenceError (decl.tdz). -/
theorem uninit_throws {n : Nat} {env : Scope} {y : String} {c : Nat} {s : Store}
    (hl : env.lookup y = some c) (hu : s.cells[c]? = some .uninit) :
    look (get (n + 1) []) env y s = (.error referenceError, s) := by
  unfold look
  rw [hl]
  simp only [get, List.not_mem_nil, ite_false, hu, Store.rd, Cell.slots, Slots.empty, List.lookup_nil, Res.andThen]

theorem comes_uninit {C : Cfg} {env : Scope} {α : Type} {p : P α} {s s' : Store} {y : String}
    (h : Comes (look (get C.depth []) env) p s y s') {c : Nat} (hu : s.cells[c]? = some .uninit) :
    s'.cells[c]? = some .uninit := by
  induction h with
  | here => exact hu
  | @step x y k s s1 s' d h1 _ ih =>
    have := (look_spec (get_spec C.depth []) env x s).1.uninit c hu
    rw [h1] at this
    exact ih this
  | note _ ih => exact ih hu

/-- **decl.tdz**: let `d` be a declarator without a rune or of a state variable (or a const tag whose initializer runs at
    once), and `pre` the declarators that are evaluated before it, without an exception. If the evaluation of `d` comes to
    the read of a name `y` that refers to a cell of `d` or of a declarator after it, then the creation of the instance
    throws a ReferenceError. -/
theorem tdz {C : Cfg} (hC : 0 < C.depth) {tags : List Tg} {env : Scope} {s s1 s2 : Store} {pre post : List Dcl} {d : Dcl}
    (hs : C.dcls tags = pre ++ d :: post) (he : C.eager d = true)
    (hpre : declareL C (scopeOf s.cells.length (C.dcls tags) ++ env) s.cells.length pre (s.reserve (C.dcls tags).length)
      = (.ok (), s1)) {y : String}
    (hy : Comes (look (get C.depth []) (scopeOf s.cells.length (C.dcls tags) ++ env)) d.prog s1 y s2) {j : Nat}
    (hj : pre.length ≤ j ∧ j < (C.dcls tags).length)
    (hl : (scopeOf s.cells.length (C.dcls tags) ++ env).lookup y = some (s.cells.length + j)) :
    declare C tags env s = (.error referenceError, s2) := by
  have hlen : (C.dcls tags).length = pre.length + (post.length + 1) := by rw [hs]; simp
  obtain ⟨n, hn⟩ : ∃ n, C.depth = n + 1 := ⟨C.depth - 1, by omega⟩
  -- the cells after `pre` are not touched by the evaluation of `pre`
  have frame : ∀ (ds : List Dcl) (c : Nat) (s s1 : Store) (e : Scope), (∀ i, i < ds.length → s.cells[c + i]? = some .uninit) →
      declareL C e c ds s = (.ok (), s1) → ∀ c', c + ds.length ≤ c' → s.cells[c']? = some .uninit →
      s1.cells[c']? = some .uninit := by
    intro ds
    induction ds with
    | nil => intro c s s1 e _ h c' _ hu; cases h; exact hu
    | cons d ds ih =>
      intro c s s1 e hall h c' hc' hu
      simp only [List.length_cons] at hc'
      have k := declare1_spec C e c d s (hall 0 (by simp))
      unfold declareL at h
      generalize declare1 C c d e s = r at k h
      obtain ⟨r, s3⟩ := r
      cases r with
      | error _ => cases h
      | ok u =>
        refine ih (c + 1) s3 s1 e (fun i hi => ?_) h c' (by omega) (k.2.2.1 c' (by omega) hu)
        refine k.2.2.1 _ (by omega) ?_
        rw [show c + 1 + i = c + (i + 1) by omega]
        exact hall (i + 1) (by simp only [List.length_cons]; omega)
  have hu1 : s1.cells[s.cells.length + j]? = some .uninit :=
    frame pre _ _ _ _ (fun i hi => reserve_get s _ i (by omega)) hpre _ (by omega) (reserve_get s _ j hj.2)
  have hu2 := comes_uninit hy hu1
  have ht : look (get C.depth []) (scopeOf s.cells.length (C.dcls tags) ++ env) y s2 = (.error referenceError, s2) := by
    rw [hn]; exact uninit_throws hl hu2
  have hd : declare1 C (s.cells.length + pre.length) d (scopeOf s.cells.length (C.dcls tags) ++ env) s1 =
      (.error referenceError, s2) := by
    unfold declare1
    rw [ite_eq_left he]
    unfold Cfg.run
    rw [comes_throws hy ht]; rfl
  unfold declare
  have : declareL C (scopeOf s.cells.length (C.dcls tags) ++ env) s.cells.length (C.dcls tags)
      (s.reserve (C.dcls tags).length) = (.error referenceError, s2) := by
    conv => lhs; arg 4; rw [hs]
    rw [declareL_append, hpre]
    simp only [Res.andThen, declareL, hd]
  simp only [this, Res.andThen]

/-- **decl.tdz** in the terms of the source (runes mode): a tag `t` of the tags `before ++ t :: after` has a declarator
    `d` that runs at once, and its evaluation comes to the read of a name `y` that a tag of `after` declares, and no tag
    before; then the creation of the instance throws a ReferenceError. -/
theorem tdz_later {C : Cfg} (hC : 0 < C.depth) (hm : C.legacy = false) {before after : List Tg} {ds es : List Dcl} {t : Tg}
    {d : Dcl} {env : Scope} {s s1 s2 : Store} (ht : t.dcls = ds ++ d :: es) (he : C.eager d = true)
    (hpre : declareL C (scopeOf s.cells.length (C.dcls (before ++ t :: after)) ++ env) s.cells.length
      (before.flatMap Tg.dcls ++ ds) (s.reserve (C.dcls (before ++ t :: after)).length) = (.ok (), s1)) {y : String}
    (hy : Comes (look (get C.depth []) (scopeOf s.cells.length (C.dcls (before ++ t :: after)) ++ env)) d.prog s1 y s2)
    (h1 : ∃ d' ∈ after.flatMap Tg.dcls, y ∈ d'.names) (h2 : ∀ d' ∈ before.flatMap Tg.dcls ++ ds, y ∉ d'.names) :
    declare C (before ++ t :: after) env s = (.error referenceError, s2) := by
  have e : C.dcls (before ++ t :: after) = (before.flatMap Tg.dcls ++ ds) ++ d :: (es ++ after.flatMap Tg.dcls) := by
    rw [const_order_runes hm]; simp [ht, List.append_assoc]
  obtain ⟨d', q1, q2⟩ := h1
  obtain ⟨j, d1, k1, k2, k3, _⟩ := scope_declared (outer := env) (C.dcls (before ++ t :: after)) s.cells.length
    ⟨d', by rw [e]; simp only [List.mem_append, List.mem_cons]; exact .inr (.inr (.inr q1)), q2⟩
  refine tdz hC e he hpre hy (j := j) ⟨?_, ?_⟩ k3
  · rcases Nat.lt_or_ge j (before.flatMap Tg.dcls ++ ds).length with h | h
    · rw [e, List.getElem?_append_left h] at k1
      exact absurd k2 (h2 d1 (List.mem_of_getElem? k1))
    · exact h
  · rcases Nat.lt_or_ge j (C.dcls (before ++ t :: after)).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at k1; cases k1

/-- **decl.tdz** through a derived: the read of a derived that has not run, and whose initializer comes to the read of a
    name that is not initialized, throws the ReferenceError, too; so `tdz` holds for such reads (`comes_throws`). -/
theorem tdz_derived {n : Nat} {env env0 : Scope} {x y : String} {c c' : Nat} {d : Dcl} {sl : Slots} {s s' : Store}
    (hl : env.lookup x = some c) (hc : s.cells[c]? = some (.comp d env0 sl none))
    (hy : Comes (look (get (n + 1) [c]) env0) d.prog s y s') (hl' : env0.lookup y = some c')
    (hu : s'.cells[c']? = some .uninit) (hne : c' ≠ c) :
    look (get (n + 2) []) env x s = (.error referenceError, s') := by
  have ht : look (get (n + 1) [c]) env0 y s' = (.error referenceError, s') := by
    unfold look
    rw [hl']
    simp only [get, List.mem_singleton, hne, ite_false, hu, Store.rd, Cell.slots, Slots.empty, List.lookup_nil,
      Res.andThen]
  have hr : rerun (get (n + 1) [c]) c d env0 s = (.error referenceError, s') := by
    unfold rerun; rw [comes_throws hy ht]; rfl
  unfold look
  rw [hl]
  unfold get
  simp only [List.not_mem_nil, ite_false, hc, hr, Res.andThen]

/-- After the creation of an instance no binding of its tags is in its temporal dead zone (decl.tdz, decl.before-use). -/
theorem no_tdz {C : Cfg} {tags : List Tg} {env env' : Scope} {s t : Store} (h : declare C tags env s = (.ok env', t))
    {i : Nat} (hi : i < (C.dcls tags).length) : ∃ a, t.cells[s.cells.length + i]? = some a ∧ a ≠ .uninit := by
  have k := (declare_spec C tags env s).2 env' (by rw [h])
  rw [h] at k
  obtain ⟨a, h1, h2⟩ := k.2.made i _ (List.getElem?_eq_getElem hi)
  exact ⟨a, h1, h2.init⟩

/-! ## decl.evaluate-once -/

theorem sub_good {C : Cfg} {ns ms : List Nd} {σ : Vals} {x : In} {s : Store} {env : Scope} {ks : List In}
    (h : Reach C ns σ x s) (hs : Sub ns x ms env ks) : Good s ∧ ∃ c outer,
      env = scopeOf c (C.dcls (tagsOf ms)) ++ outer ∧ Made s (C.dcls (tagsOf ms)) c env ∧ OkL C true s ms env ks :=
  ⟨(session_inv h).good, sub_ok hs (session_inv h).ok⟩

/-- **decl.evaluate-once**: in every state of a component, for every instance of a fragment, the initializer of each
    declarator of a declaration tag without a rune (and with `$state`) has run exactly once since the mount: the log has
    one run for the cell of the declarator. `c + i` is this cell. -/
theorem evaluate_once {C : Cfg} {ns ms : List Nd} {σ : Vals} {x : In} {s : Store} {env : Scope} {ks : List In}
    (h : Reach C ns σ x s) (hs : Sub ns x ms env ks) : ∃ c outer, env = scopeOf c (C.dcls (tagsOf ms)) ++ outer ∧
      ∀ i d, (C.dcls (tagsOf ms))[i]? = some d → d.kind = .plain ∨ d.kind = .state →
        (∃ sl, s.cells[c + i]? = some (.var (d.kind = .state) sl)) ∧ runs (c + i) s.log = 1 := by
  obtain ⟨g, c, outer, h1, h2, _⟩ := sub_good h hs
  refine ⟨c, outer, h1, fun i d hd hk => ?_⟩
  obtain ⟨a, h3, h4⟩ := h2 i d hd
  have : ∃ sl, a = .var (d.kind = .state) sl := by
    unfold Holds at h4
    rcases hk with e | e <;> rw [e] at h4 ⊢ <;> obtain ⟨sl, rfl⟩ := h4 <;> exact ⟨sl, by simp⟩
  obtain ⟨sl, rfl⟩ := this
  exact ⟨⟨sl, h3⟩, g.once _ _ _ h3⟩

/-- **decl.evaluate-once**: this run is at the creation of the instance: the new entries of the log at the creation have it,
    and the log had no run for the cell before, since the cell is new. -/
theorem evaluated_at_creation {C : Cfg} {tags : List Tg} {env env' : Scope} {s t : Store} (g : Good s)
    (h : declare C tags env s = (.ok env', t)) {i : Nat} {d : Dcl} (hd : (C.dcls tags)[i]? = some d)
    (he : C.eager d = true) : runs (s.cells.length + i) s.log = 0 ∧ runs (s.cells.length + i) t.log = 1 := by
  obtain ⟨l, h1, _, h3⟩ := const_order h
  have hm : ∀ (ds : List Dcl) (c i : Nat), ds[i]? = some d → (c + i, d.label) ∈ ran C c ds := by
    intro ds
    induction ds with
    | nil => intro c i h; simp at h
    | cons d' ds ih =>
      intro c i h
      cases i with
      | zero => cases h; simp [ran, he]
      | succ i =>
        refine List.mem_append_right _ ?_
        rw [show c + (i + 1) = c + 1 + i by omega]; exact ih (c + 1) i h
  have h0 : runs (s.cells.length + i) s.log = 0 := runs_zero fun e he h => by
    obtain ⟨a, k1, _⟩ := g.log e he
    rw [h, List.getElem?_eq_none (by omega)] at k1; cases k1
  exact ⟨h0, by rw [h1, runs_append, h0, h3 _ (hm _ _ i hd)]⟩

/-- The assignments of a handler change only variables that it names. -/
theorem assigns_keep (C : Cfg) (env : Scope) {c : Nat} {g : Bool} {sl : Slots} : ∀ (as : List (String × TE)) (s : Store),
    (∀ a ∈ as, env.lookup a.1 ≠ some c) → s.cells[c]? = some (.var g sl) →
    (assigns C env as s).2.cells[c]? = some (.var g sl)
  | [], _, _, h => h
  | a :: as, s, ha, h => by
    have k : (assign C env a s).2.cells[c]? = some (.var g sl) := by
      have r1 := (run_spec C env (exprP a.2) s).1.ex.var h
      unfold assign
      generalize C.run env (exprP a.2) s = r at r1
      obtain ⟨r, s1⟩ := r
      cases r with
      | error e => exact r1
      | ok r =>
        simp only [Res.andThen]
        split
        · next c' hc' =>
          rcases write_cases c' a.1 r.1 s1 with e | ⟨g', sl', w, e1, e2, e⟩
          · rw [e]; exact r1
          · rw [e, put_get (lt_of_get e1), ite_eq_right (fun q : c' = c => ha a (by simp) (by rw [hc', q]))]
            exact r1
        · exact r1
    unfold assigns
    generalize assign C env a s = r at k
    obtain ⟨r, s1⟩ := r
    cases r with
    | error e => exact k
    | ok u => exact assigns_keep C env as s1 (fun a h => ha a (List.mem_cons_of_mem _ h)) k

/-- **decl.evaluate-once**: the binding is not reactive. A click whose handler does not assign to the variable itself,
    whatever other state it changes, does not change its value; and no update runs its initializer
    (`evaluate_once`). -/
theorem plain_keeps_value {C : Cfg} {ns : List Nd} {σ : Vals} {x x' : In} {s s' : Store} (h : Reach C ns σ x s) {k : Nat}
    (hk : click C ns (scriptScope σ) k x s = (.ok x', s')) {c : Nat} {g : Bool} {sl : Slots}
    (hc : s.cells[c]? = some (.var g sl))
    (ha : ∀ b, (btnsF ns x)[k]? = some b → ∀ a ∈ b.2, b.1.lookup a.1 ≠ some c) :
    s'.cells[c]? = some (.var g sl) ∧ runs c s'.log = 1 := by
  have i := session_inv h
  have i' := session_inv (h.click hk)
  have : s'.cells[c]? = some (.var g sl) := by
    unfold click at hk
    split at hk
    · next b hb =>
      have q := assigns_keep C b.1 b.2 s (ha b hb) hc
      have u := (upF_spec C ns (scriptScope σ) (some x) (assigns C b.1 b.2 s).2 fun o e => by
        cases e; exact okF_carry ((assigns_acts C b.1 b.2 s).evo.carry (C := C)) i.ok).1.var q
      rw [hk] at u; exact u
    · cases hk; exact hc
  exact ⟨this, i'.good.once _ _ _ this⟩

/-! ## The texts -/

theorem text_gives {s : Store} {env : Scope} {y t : String} (h : Gives s env (textP (.var y)) t) :
    ∃ c v, env.lookup y = some c ∧ t = textOf v ∧ (¬ Assigned s c y → Now s c y v) := by
  obtain ⟨A, h1, h2⟩ := h
  obtain ⟨y', c, w, e, k1, k2, k3⟩ := h2 (.glob y) (by
    show Q.glob y ∈ asks A (.ask (.glob y) _)
    simp [asks])
  cases e
  have h1 : out A (.ask (.glob y) fun v => .ret (textOf v)) = .ok t := h1
  simp only [out, k2] at h1
  cases h1
  exact ⟨c, w, k1, rfl, k3⟩

theorem texts_ok {C : Cfg} {s : Store} (g : Good s) {ms : List Nd} {env : Scope} {ks : List In}
    (h : OkL C true s ms env ks) {p : Nat} {e : TE} (hp : ms[p]? = some (.text e)) :
    ∃ ds t, ks[p]? = some (.text ds t) ∧ Gives s env (textP e) t := by
  obtain ⟨x, h1, h2⟩ := okL_get h hp
  unfold OkN at h2
  obtain ⟨ds, t, rfl, k⟩ := h2
  exact ⟨ds, t, h1, k.gives g⟩

/-- **decl.before-use**: in every state of a component, every text of an instance of a fragment, at every position `p`, so
    also before the tag, shows the value of its expression in the scope that has the bindings of all tags of the fragment;
    and a text that reads a name `y` of a declarator `d` shows the value of this binding (`Now`; for a `let` binding without
    a rune, unless a handler has assigned to it), and not that of an outer binding with this name. -/
theorem before_use {C : Cfg} {ns ms : List Nd} {σ : Vals} {x : In} {s : Store} {env : Scope} {ks : List In}
    (h : Reach C ns σ x s) (hs : Sub ns x ms env ks) : ∃ c outer, env = scopeOf c (C.dcls (tagsOf ms)) ++ outer ∧
      (∀ (p : Nat) (e : TE), ms[p]? = some (.text e) → ∃ ds t, ks[p]? = some (.text ds t) ∧ Gives s env (textP e) t) ∧
      ∀ y, (∃ d ∈ C.dcls (tagsOf ms), y ∈ d.names) → ∃ i d, (C.dcls (tagsOf ms))[i]? = some d ∧ y ∈ d.names ∧
        env.lookup y = some (c + i) ∧ ∀ (p : Nat), ms[p]? = some (.text (.var y)) → ∃ ds v,
          ks[p]? = some (.text ds (textOf v)) ∧ (¬ Assigned s (c + i) y → Now s (c + i) y v) := by
  obtain ⟨g, c, outer, h1, h2, h3⟩ := sub_good h hs
  refine ⟨c, outer, h1, fun p e hp => texts_ok g h3 hp, fun y hy => ?_⟩
  obtain ⟨i, d, k1, k2, k3, _⟩ := scope_declared (outer := outer) (C.dcls (tagsOf ms)) c hy
  rw [← h1] at k3
  refine ⟨i, d, k1, k2, k3, fun p hp => ?_⟩
  obtain ⟨ds, t, q1, q2⟩ := texts_ok g h3 hp
  obtain ⟨c', v, m1, rfl, m3⟩ := text_gives q2
  rw [k3] at m1; cases m1
  exact ⟨ds, v, q1, m3⟩

/-! ## decl.let-plain -/

/-- An assignment to a plain variable changes no clean cell and no version of a signal. -/
theorem plain_clean {s : Store} (g : Good s) {c : Nat} {sl sl' : Slots} (h : s.cells[c]? = some (.var false sl)) :
    ∀ (n c' : Nat), Clean s n c' → Clean (s.put c (.var false sl') []) n c'
  | 0, _, h => h.elim
  | n + 1, c', hc => by
    unfold Clean at hc ⊢
    rw [put_get (lt_of_get h)]
    by_cases hne : c = c'
    · rw [ite_eq_left hne]; trivial
    · rw [ite_eq_right hne]
      split at hc
      · trivial
      · next d env sl0 ds e =>
        intro d' hd' hs'
        obtain ⟨A, _, _, k⟩ := g.memo _ _ _ _ _ e
        obtain ⟨a, q1, q2, q3, _⟩ := (k d' hd').2.2
        have hne' : c ≠ d'.cell := fun e => by
          rw [← e, h] at q1; cases q1
          rw [hs'] at q3; cases q3
        refine ⟨plain_clean g h n _ (hc d' hd' hs').1, ?_⟩
        unfold Store.ver
        rw [put_get (lt_of_get h), ite_eq_right hne']
        exact (hc d' hd' hs').2
      · exact hc.elim

theorem plain_carry {C : Cfg} {s : Store} (g : Good s) {c : Nat} {sl : Slots}
    (h : s.cells[c]? = some (.var false sl)) (y : String) (v : Val) : Carry C true s true (write c y v s).2 := by
  refine ⟨write_evo c y v s, fun α env p ds a e => ⟨e.1.evo (write_evo c y v s), fun _ => ?_⟩⟩
  rcases write_cases c y v s with e' | ⟨g', sl', w, e1, _, e'⟩
  · rw [e']; exact e.2 rfl
  · rw [h] at e1; cases e1
    rw [e']
    intro d hd hs
    obtain ⟨A, _, _, k⟩ := e.1
    obtain ⟨a', q1, _, q3, _⟩ := (k d hd).2.2
    have hne : c ≠ d.cell := fun e => by
      rw [← e, h] at q1; cases q1
      rw [hs] at q3; cases q3
    refine ⟨plain_clean g h _ _ (e.2 rfl d hd hs).1, ?_⟩
    unfold Store.ver
    rw [put_get (lt_of_get h), ite_eq_right hne]
    exact (e.2 rfl d hd hs).2

theorem Carry.trans {C : Cfg} {a b c : Bool} {s t u : Store} (h : Carry C a s b t) (k : Carry C b t c u) :
    Carry C a s c u := ⟨h.1.trans k.1, fun _ _ _ _ _ e => k.2 _ _ _ _ _ (h.2 _ _ _ _ _ e)⟩

theorem plain_assigns {C : Cfg} {env : Scope} : ∀ (as : List (String × TE)) {s : Store}, Good s →
    (∀ a ∈ as, ∃ c sl, env.lookup a.1 = some c ∧ s.cells[c]? = some (.var false sl)) →
    Carry C true s true (assigns C env as s).2
  | [], s, _, _ => (Ex.refl s).carry
  | a :: as, s, g, h => by
    obtain ⟨c, sl, h1, h2⟩ := h a (by simp)
    have k : Carry C true s true (assign C env a s).2 := by
      have r := (run_spec C env (exprP a.2) s).1.ex
      unfold assign
      generalize C.run env (exprP a.2) s = q at r
      obtain ⟨q, s1⟩ := q
      cases q with
      | error e => exact r.carry
      | ok q =>
        simp only [Res.andThen, h1]
        exact r.carry.trans (plain_carry (r.good g) (r.var h2) _ _)
    have ga := (assign_acts C env a s).good g
    unfold assigns
    generalize assign C env a s = q at k ga
    obtain ⟨q, s1⟩ := q
    cases q with
    | error e => exact k
    | ok u =>
      refine k.trans (plain_assigns as ga fun a' h' => ?_)
      obtain ⟨c', sl', q1, q2⟩ := h a' (List.mem_cons_of_mem _ h')
      obtain ⟨b, m1, m2⟩ := k.1 _ _ q2
      have m2 := m2 (by simp)
      obtain ⟨g', sl'', rfl⟩ := m2.var ⟨_, _, rfl⟩
      cases (m2.sig : g' = false)
      exact ⟨c', sl'', q1, m1⟩

/-- **decl.let-plain**: a click whose handler assigns only to `let` bindings without a rune leaves the instance as it is: it
    updates no text and no block, whatever reads the bindings. -/
theorem let_plain {C : Cfg} {ns : List Nd} {σ : Vals} {x : In} {s : Store} (h : Reach C ns σ x s) {k : Nat}
    {b : Scope × List (String × TE)} (hb : (btnsF ns x)[k]? = some b)
    (ha : ∀ a ∈ b.2, ∃ c sl, b.1.lookup a.1 = some c ∧ s.cells[c]? = some (.var false sl)) :
    click C ns (scriptScope σ) k x s = (.ok x, (assigns C b.1 b.2 s).2) := by
  have i := session_inv h
  unfold click
  rw [hb]
  exact upF_idle ((assigns_acts C b.1 b.2 s).good i.good) (okF_carry (plain_assigns b.2 i.good ha) i.ok)

/-- **decl.let-plain**, **decl.state**: the assignment changes the value of the variable: after `y = e`, a read of `y` gives
    the value of `e`. -/
theorem let_plain_value {C : Cfg} (hC : 0 < C.depth) {env : Scope} {y : String} {e : TE} {s s1 : Store} {v w : Val}
    {ds : List Dep} {c : Nat} {g : Bool} {sl : Slots} (hy : env.lookup y = some c)
    (hc : s.cells[c]? = some (.var g sl)) (hw : sl.vals.lookup y = some w)
    (he : C.run env (exprP e) s = (.ok (v, ds), s1)) :
    ∃ s' n, assign C env (y, e) s = (.ok (), s') ∧ look (get C.depth []) env y s' = (.ok ⟨y, c, ⟨g, n, v⟩⟩, s') := by
  have r := (run_spec C env (exprP e) s).1.ex.var hc
  rw [he] at r
  obtain ⟨h1, sl', h2, h3⟩ := write_value (v := v) r hw
  refine ⟨(write c y v s1).2, sl'.ver y, ?_, ?_⟩
  · unfold assign
    simp only [he, Res.andThen, hy]
    rw [← h1]
  · obtain ⟨n, hn⟩ : ∃ n, C.depth = n + 1 := ⟨C.depth - 1, by omega⟩
    unfold look
    rw [hy]
    simp only [hn, get, List.not_mem_nil, ite_false, h2, Store.rd, Cell.slots, h3, Cell.sig, Res.andThen]

/-! ## decl.state -/

theorem now_var {s : Store} {c : Nat} {y : String} {v : Val} {g : Bool} {sl : Slots} (h : s.cells[c]? = some (.var g sl))
    (n : Now s c y v) : sl.vals.lookup y = some v := by
  cases n with
  | var h1 h2 => rw [h] at h1; cases h1; exact h2
  | derived h1 h2 => obtain ⟨_, _, rfl⟩ := h2; rw [h] at h1; cases h1

/-- **decl.state**: in every state of a component, that is, after every assignment and the flush that follows, every text
    that reads a state binding shows the value that the binding has. -/
theorem state_shown {C : Cfg} {ns ms : List Nd} {σ : Vals} {x : In} {s : Store} {env : Scope} {ks : List In}
    (h : Reach C ns σ x s) (hs : Sub ns x ms env ks) {p : Nat} {y : String} (hp : ms[p]? = some (.text (.var y))) {c : Nat}
    {sl : Slots} (hy : env.lookup y = some c) (hc : s.cells[c]? = some (.var true sl)) :
    ∃ ds v, ks[p]? = some (.text ds (textOf v)) ∧ sl.vals.lookup y = some v := by
  obtain ⟨g, _, _, _, _, h3⟩ := sub_good h hs
  obtain ⟨ds, t, q1, q2⟩ := texts_ok g h3 hp
  obtain ⟨c', v, m1, rfl, m3⟩ := text_gives q2
  rw [hy] at m1; cases m1
  refine ⟨ds, v, q1, now_var hc (m3 ?_)⟩
  rintro ⟨sl', e, _⟩
  rw [hc] at e; cases e

/-- **decl.state**: a click whose handler assigns the value `v` to a state binding updates the parts that read it: after the
    flush the binding has the value `v`, and every text of the component that reads it, in every fragment, shows `v`. -/
theorem state_assigned {C : Cfg} {ns : List Nd} {σ : Vals} {x x' : In} {s s' s1 : Store} (h : Reach C ns σ x s) {k : Nat}
    {env0 : Scope} {y : String} {e : TE} (hb : (btnsF ns x)[k]? = some (env0, [(y, e)])) {c : Nat} {sl : Slots} {v w : Val}
    {ds : List Dep} (hy : env0.lookup y = some c) (hc : s.cells[c]? = some (.var true sl))
    (hw : sl.vals.lookup y = some w) (he : C.run env0 (exprP e) s = (.ok (v, ds), s1))
    (hk : click C ns (scriptScope σ) k x s = (.ok x', s')) :
    (∃ sl', s'.cells[c]? = some (.var true sl') ∧ sl'.vals.lookup y = some v) ∧
      ∀ (ms : List Nd) (env : Scope) (ks : List In) (p : Nat), Sub ns x' ms env ks → ms[p]? = some (.text (.var y)) → env.lookup y = some c →
        ∃ ds, ks[p]? = some (.text ds (textOf v)) := by
  have i := session_inv h
  have r := (run_spec C env0 (exprP e) s).1.ex.var hc
  rw [he] at r
  obtain ⟨h1, sl', h2, h3⟩ := write_value (v := v) r hw
  have ha : (assigns C env0 [(y, e)] s).2 = (write c y v s1).2 := by
    have : assign C env0 (y, e) s = (.ok (), (write c y v s1).2) := by
      unfold assign
      simp only [he, Res.andThen, hy]
      rw [← h1]
    simp only [assigns, this, Res.andThen]
  have hs' : s'.cells[c]? = some (.var true sl') := by
    unfold click at hk
    rw [hb] at hk
    have u := (upF_spec C ns (scriptScope σ) (some x) (assigns C env0 [(y, e)] s).2 fun o e' => by
      cases e'; exact okF_carry ((assigns_acts C env0 _ s).evo.carry (C := C)) i.ok).1.var (c := c) (g := true) (sl := sl')
        (by rw [ha]; exact h2)
    simp only at hk
    rw [hk] at u; exact u
  refine ⟨⟨sl', hs', h3⟩, fun ms env ks p hsub hp hl => ?_⟩
  obtain ⟨ds, v', q1, q2⟩ := state_shown (h.click hk) hsub hp hl hs'
  rw [h3] at q2; cases q2
  exact ⟨ds, q1⟩

/-- **decl.state**: each instance has its own state. When an instance of a fragment is created, its declarators get cells that
    did not exist before, so they are not cells of an instance that exists (`Made`); an assignment to a cell changes no other
    cell (`assigns_keep`). The state variables are initialized at the creation, with the values of their
    initializers (`destructuring`). -/
theorem state_own {C : Cfg} {tags tags' : List Tg} {env env' env1 : Scope} {s t : Store} {c1 : Nat}
    (h : declare C tags env s = (.ok env', t)) (hm : Made s (C.dcls tags') c1 env1) :
    env' = scopeOf s.cells.length (C.dcls tags) ++ env ∧ Made t (C.dcls tags) s.cells.length env' ∧
      (∀ i, s.cells[s.cells.length + i]? = none) ∧
      ∀ i j, i < (C.dcls tags).length → j < (C.dcls tags').length → s.cells.length + i ≠ c1 + j := by
  have k := (declare_spec C tags env s).2 env' (by rw [h])
  rw [h] at k
  refine ⟨k.1, k.2.made, fun i => List.getElem?_eq_none (by omega), fun i j _ hj e => ?_⟩
  obtain ⟨a, h1, _⟩ := hm j _ (List.getElem?_eq_getElem hj)
  have := lt_of_get h1
  omega

/-! ## decl.derived -/

/-- **decl.derived**: in every state of a component every text that reads a binding declared with `$derived` (or of a const
    tag) shows its current value: what the evaluation of the initializer gives for the current values of the names that it
    reads (`Now`). -/
theorem derived_shown {C : Cfg} {ns ms : List Nd} {σ : Vals} {x : In} {s : Store} {env env0 : Scope} {ks : List In}
    (h : Reach C ns σ x s) (hs : Sub ns x ms env ks) {p : Nat} {y : String} (hp : ms[p]? = some (.text (.var y))) {c : Nat}
    {a : Cell} {d : Dcl} (hy : env.lookup y = some c) (hc : s.cells[c]? = some a) (ha : a.IsComp d env0) :
    ∃ ds v, ks[p]? = some (.text ds (textOf v)) ∧ Now s c y v := by
  obtain ⟨g, _, _, _, _, h3⟩ := sub_good h hs
  obtain ⟨ds, t, q1, q2⟩ := texts_ok g h3 hp
  obtain ⟨c', v, m1, rfl, m3⟩ := text_gives q2
  rw [hy] at m1; cases m1
  refine ⟨ds, v, q1, m3 ?_⟩
  rintro ⟨sl', e, _⟩
  obtain ⟨_, _, rfl⟩ := ha
  rw [hc] at e; cases e

/-- The same without `Now` as a relation: while no handler has assigned to a variable without a rune, the text shows the one
    value `v` that the current state gives to the derived (decl.derived). -/
theorem derived_shown_unique {C : Cfg} {ns ms : List Nd} {σ : Vals} {x : In} {s : Store} {env env0 : Scope} {ks : List In}
    (h : Reach C ns σ x s) (hs : Sub ns x ms env ks) {p : Nat} {y : String} (hp : ms[p]? = some (.text (.var y))) {c : Nat}
    {a : Cell} {d : Dcl} (hy : env.lookup y = some c) (hc : s.cells[c]? = some a) (ha : a.IsComp d env0)
    (hn : ∀ c x, ¬ Assigned s c x) {v : Val} (hv : Now s c y v) : ∃ ds, ks[p]? = some (.text ds (textOf v)) := by
  obtain ⟨ds, v', q1, q2⟩ := derived_shown h hs hp hy hc ha
  rw [now_unique hn hv q2]
  exact ⟨ds, q1⟩

/-- **decl.derived**: a read of a name gives its current value at any time, for example in a handler after an assignment and
    before the flush: `s` is any store that satisfies the invariant, which handlers preserve (`assigns_acts`). The read
    changes no variable. -/
theorem derived_read {C : Cfg} {env : Scope} {y : String} {s s' : Store} {d : Dep} (g : Good s)
    (h : look (get C.depth []) env y s = (.ok d, s')) : env.lookup y = some d.cell ∧ Now s' d.cell y d.rd.val ∧
      ∀ (c : Nat) (g : Bool) (sl : Slots), s.cells[c]? = some (.var g sl) → s'.cells[c]? = some (.var g sl) := by
  have k := look_spec (get_spec C.depth []) env y s
  rw [h] at k
  obtain ⟨h1, h2⟩ := k.2 d rfl
  subst h1
  refine ⟨h2.bound, now_of_clean (k.1.ex.good g) _ _ h2.clean _ _ ?_, fun c g sl hc => k.1.ex.var hc⟩
  obtain ⟨a, q1, q2, _⟩ := rd_ok h2.is
  unfold Store.slots; rw [q1]; exact q2

/-- **decl.destructuring** for a derived: the current value of a name of the pattern of a `$derived` declarator is the one that
    `Destructured` gives to it, where every name that the evaluation reads has its current value. -/
theorem destructuring_derived {s : Store} {c : Nat} {y : String} {v : Val} {a : Cell} {d : Dcl} {env : Scope}
    (hc : s.cells[c]? = some a) (ha : a.IsComp d env) (h : Now s c y v) :
    ∃ (A : Answers) (u : Val) (V : Vals), Destructured A d u V ∧ V.lookup y = some v ∧
      ∀ z, .glob z ∈ asks A d.prog → ∃ c' w, env.lookup z = some c' ∧ A (.glob z) = .ok w ∧
        (¬ Assigned s c' z → Now s c' z w) := by
  cases h with
  | var h1 _ => obtain ⟨_, _, rfl⟩ := ha; rw [hc] at h1; cases h1
  | @derived _ _ a' d' env' _ V A cf w h1 h2 h3 h4 _ h5 h6 =>
    rw [hc] at h1; cases h1
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, e⟩ := h2
    cases e
    obtain ⟨u, hu⟩ := prog_destructures h3
    exact ⟨A, u, V, hu, h4, fun z hz => ⟨cf z, w z, (h5 z hz).1, (h5 z hz).2, h6 z hz⟩⟩

end SvelteRender.Pkg10TemplateTags12
