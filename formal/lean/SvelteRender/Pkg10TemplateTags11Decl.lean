/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: declaration tags in the content of `svelte:boundary`, and
  the snippets `failed` and `pending` that read them (sec-evaluatedeclarationtag, sec-snippets-children-const).

  * `Item`: a const tag; a declaration with `$state(e)`; a declaration without a rune, each with a pattern. A declaration
    with `$derived(e)` is the derived of a const tag (decl.derived), so it is an `Item.tag`;
  * `openD`: EvaluateConstTags for such a content, in source order;
  * `upB`: the creation and the update of the boundary: `failed` is created in the scope of the content;
  * `decl_bindings`, `decl_initial`, `reachB_scope`, `decl_value`, `failed_declarations`, `pending_declarations`: the
    snippet reads the bindings of the content, with their present values (snippet.props.boundary-const-reference).

  Simplifications: the state variables of a declaration tag have numbers that are given in advance, others for each
  instance of the boundary; an exception of a declaration tag leaves the boundary, and so does one of `pending`. See
  spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags11Reqs

namespace SvelteRender.Pkg10TemplateTags11

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val out)

set_option autoImplicit false

/-- A const tag, or a declaration tag (sec-declaration-tag); `d` is the pattern and the initializer of a declarator:
    `state d k` is `{let p = $state(e)}`, whose names have the state variables from number `k` on, and `value d` is
    `{const p = e}` or `{let p = e}`. A tag with several declarators is a list of items (decl.destructuring). -/
inductive Item where
  | tag (d : Tag)
  | state (d : Tag) (k : Nat)
  | value (d : Tag)

/-- The pattern and the initializer of an item. -/
def Item.decl : Item → Tag
  | .tag d | .state d _ | .value d => d

/-- The names that an item declares. -/
def Item.names (it : Item) : List String := it.decl.names

/-- The names that an item references. -/
def Item.refs (it : Item) : List String := it.decl.refs

/-- The number of the state variable of the name `x` of the pattern. -/
def Tag.num (d : Tag) (k : Nat) (x : String) : Nat := k + d.names.idxOf x

/-- The value of a name of the pattern. -/
def valOf (V : Vals) (x : String) : Val := (V.lookup x).getD .undef

/-- Evaluate an initializer and destructure its value, once (decl.evaluate-once). -/
def evalD (C : Cfg) (env : Scope) (d : Tag) (s : Store) : Res Vals :=
  (runP (getS C env) d.prog s).andThen fun r s => (r.1, s)

/-- EvaluateConstTags with declaration tags, in source order (sec-evaluateconsttags, sec-evaluatedeclarationtag): the
    scope of the content. The initializer of a declaration tag is evaluated once, here. -/
def openD (C : Cfg) (eager : Bool) : List Item → Scope → Store → Res Scope
  | [], env, s => (.ok env, s)
  | .tag d :: r, env, s => (declare C eager [d] env s).andThen (openD C eager r)
  | .state d k :: r, env, s => (evalD C env d s).andThen fun V s =>
      openD C eager r (d.names.map (fun x => (x, .sig (d.num k x))) ++ env)
        (writes C (d.names.map fun x => (d.num k x, valOf V x)) s)
  | .value d :: r, env, s => (evalD C env d s).andThen fun V s =>
      openD C eager r (d.names.map (fun x => (x, .value (valOf V x))) ++ env) s

/-- An instance of such a boundary: its content, or its snippet `x`, which is `failed` or `pending`, with the scope of
    the content. -/
inductive BIn where
  | content (env : Scope) (is : List In)
  | snip (x : String) (env : Scope) (f : In)

/-- The HTML of a boundary. -/
def viewB : BIn → String
  | .content _ is => viewL is
  | .snip _ _ f => view f

/-- Create or update the content; if it throws and the boundary handles it, show `failed`, in the scope of the
    content. -/
def showB (C : Cfg) (kids : List Nd) (env : Scope) (olds : List In) (s : Store) : Res BIn :=
  match upL C kids env olds s with
  | (.ok is, s) => (.ok (.content env is), s)
  | (.error e, s) =>
    if C.catches && hasSnippet "failed" kids then
      (upSnippet C "failed" kids env none s).andThen fun f s => (.ok (.snip "failed" env f), s)
    else (.error e, s)

/-- Create or update a boundary whose content has the const tags and declaration tags `items` and the nodes `kids`. -/
def upB (C : Cfg) (items : List Item) (kids : List Nd) (env : Scope) (old : Option BIn) (s : Store) : Res BIn :=
  match old with
  | none =>
    if C.server && hasSnippet "pending" kids then (openD C false items env s).andThen fun env' s =>
      (upSnippet C "pending" kids env' none s).andThen fun f s => (.ok (.snip "pending" env' f), s)
    else (openD C C.eager items env s).andThen fun env' s => showB C kids env' [] s
  | some (.content env' is) => showB C kids env' is s
  | some (.snip x env' f) => (upSnippet C x kids env' (some f) s).andThen fun f s => (.ok (.snip x env' f), s)

/-- The instances of the boundary: the new one, created in the store `s0`, and those after updates, each after any
    assignments, also to the state variables of the declaration tags. Between them, other parts of the component can
    read and be created (`other`): the boundary can stand anywhere in a component. -/
inductive ReachB (C : Cfg) (items : List Item) (kids : List Nd) (env : Scope) (s0 : Store) : BIn → Store → Prop
  | mount {i : BIn} {s : Store} : upB C items kids env none s0 = (.ok i, s) → ReachB C items kids env s0 i s
  | update {i i' : BIn} {s s' : Store} (ws : List (Nat × Val)) : ReachB C items kids env s0 i s →
      upB C items kids env (some i) (writes C ws s) = (.ok i', s') → ReachB C items kids env s0 i' s'
  | other {i : BIn} {s s' : Store} : ReachB C items kids env s0 i s → Next C s s' → ReachB C items kids env s0 i s'

section
variable {C : Cfg}

/-- The scope of an instance. -/
def BIn.env : BIn → Scope
  | .content env _ | .snip _ env _ => env

/-- What holds for an instance in a store. -/
def OkB (C : Cfg) (kids : List Nd) (s : Store) : BIn → Prop
  | .content env is => Good s env ∧ OkL C (Good s) kids env is
  | .snip x env f => Good s env ∧ OkSnippet C (Good s) x kids env f

theorem order_one (C : Cfg) (d : Tag) : C.order [d] = [d] := by
  unfold Cfg.order
  cases hl : C.legacy with
  | false => rfl
  | true =>
    cases h : legacyOrder [d] with
    | none => rfl
    | some l =>
      have h1 := mem_order (C := C) (tags := [d]) fun _ => legacyOrder_acyclic h
      simp only [Cfg.order, hl, ite_true, h] at h1
      exact List.perm_singleton.mp h1

theorem evalD_spec {env : Scope} {d : Tag} {s : Store} (hi : Inv C s) (hg : Good s env) :
    Ran C s id (evalD C env d s) (out (answers (look C.late s.vals env)) d.prog) (fun _ _ => True) := by
  obtain ⟨h1, h2, h3, _⟩ := runP_spec (getS_spec env s.cells.length) d.prog s hi hg.1
  rw [look_settled hg.2] at h3
  unfold evalD
  revert h1 h2 h3
  generalize runP (getS C env) d.prog s = r
  obtain ⟨r, s1⟩ := r
  intro h1 h2 h3
  cases r with
  | error e => exact ⟨⟨h1, h2.toRel, Nat.le_of_eq h2.length.symm⟩, by rw [← h3]; rfl, fun _ h => by cases h⟩
  | ok a =>
    refine ⟨⟨h1, h2.toRel, Nat.le_of_eq h2.length.symm⟩, ?_, fun _ _ => trivial⟩
    rw [← h3]
    simp only [Res.andThen, ran]
    cases a.1 <;> rfl

/-- Every name of the pattern has a value after a completed run. -/
theorem prog_bound {ρ : PEnv} {d : Tag} {V : Vals} (h : out (answers ρ) d.prog = .ok V) {x : String}
    (hx : x ∈ d.names) : pick V x = .ok (valOf V x) := by
  obtain ⟨v, _, h1⟩ := out_bind_ok h
  obtain ⟨w, h2⟩ := pick_bound hx h1
  unfold pick at h2 ⊢
  unfold valOf
  cases h3 : V.lookup x with
  | none => rw [h3] at h2; cases h2
  | some v => rfl

/-- New bindings that are state variables or values. -/
theorem Good.plain {s : Store} {env : Scope} (h : Good s env) {f : String → Bnd}
    (hf : ∀ x, (∃ n, f x = .sig n) ∨ ∃ v, f x = .value v) (xs : List String) :
    Good s (xs.map (fun x => (x, f x)) ++ env) := by
  refine ⟨wfS_append.mpr ⟨wfS_map (fun x => ?_) xs, h.1⟩, restS_append.mpr ⟨restS_map (fun x => ?_) xs, h.2⟩⟩
  · rcases hf x with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp only [WfB]
  · rcases hf x with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp only [Rest]

theorem openD_good {eager : Bool} : ∀ (items : List Item) {env : Scope} {s : Store}, Inv C s → Good s env →
    Inv C (openD C eager items env s).2 ∧
      ∀ env', (openD C eager items env s).1 = .ok env' → Good (openD C eager items env s).2 env'
  | [], _, _, hi, hg => ⟨hi, fun _ h => by cases h; exact hg⟩
  | .tag d :: r, env, s, hi, hg => by
    obtain ⟨h1, _, _, _, h2, _⟩ := declare_spec (eager := eager) (tags := [d]) hi hg
    simp only [openD]
    generalize declare C eager [d] env s = q at h1 h2
    obtain ⟨q, s1⟩ := q
    cases q with
    | error e => exact ⟨h1, fun _ h => by cases h⟩
    | ok env1 => exact openD_good r h1 (h2 env1 rfl).1
  | .state d k :: r, env, s, hi, hg => by
    have h1 := (evalD_spec (d := d) hi hg).next
    simp only [openD]
    generalize evalD C env d s = q at h1
    obtain ⟨q, s1⟩ := q
    cases q with
    | error e => exact ⟨h1.inv, fun _ h => by cases h⟩
    | ok V =>
      obtain ⟨h2, h3, _⟩ := writes_inv (C := C) (d.names.map fun x => (d.num k x, valOf V x)) h1.inv
      exact openD_good r h2 (((h1.good hg).of_cells h3).plain (f := fun x => .sig (d.num k x))
        (fun _ => .inl ⟨_, rfl⟩) d.names)
  | .value d :: r, env, s, hi, hg => by
    have h1 := (evalD_spec (d := d) hi hg).next
    simp only [openD]
    generalize evalD C env d s = q at h1
    obtain ⟨q, s1⟩ := q
    cases q with
    | error e => exact ⟨h1.inv, fun _ h => by cases h⟩
    | ok V =>
      exact openD_good r h1.inv ((h1.good hg).plain (f := fun x => .value (valOf V x))
        (fun _ => .inr ⟨_, rfl⟩) d.names)

/-- The names of the items. -/
def itemNames (items : List Item) : List String := items.flatMap Item.names

theorem declare_open {eager : Bool} {d : Tag} {env env1 : Scope} {s s1 : Store} (hi : Inv C s) (hg : Good s env)
    (h : declare C eager [d] env s = (.ok env1, s1)) :
    ∀ σ, look C.late σ env1 = scopeP C [d] (look C.late σ env) := by
  obtain ⟨_, _, _, _, h2, _⟩ := declare_spec (eager := eager) (tags := [d]) hi hg
  rw [h] at h2
  obtain ⟨_, c, h3⟩ := h2 env1 rfl
  intro σ
  rw [h3, look_openEnv, order_one]

/-- What the evaluation of one item in the scope `env` does: the scope `env1` and the store `s1` after it. -/
def Step (C : Cfg) (env : Scope) (s : Store) (env1 : Scope) (s1 : Store) : Item → Prop
  | .tag d => s1.vals = s.vals ∧ s1.sigs = s.sigs ∧ ∀ σ, look C.late σ env1 = scopeP C [d] (look C.late σ env)
  | .state d k => ∃ V s2, s2.sigs = s.sigs ∧ out (answers (look C.late s.vals env)) d.prog = .ok V ∧
      s1 = writes C (d.names.map fun x => (d.num k x, valOf V x)) s2 ∧
      ∀ σ, ∀ x ∈ d.names, look C.late σ env1 x = .ok (σ (d.num k x))
  | .value d => s1.vals = s.vals ∧ s1.sigs = s.sigs ∧ ∃ V, out (answers (look C.late s.vals env)) d.prog = .ok V ∧
      ∀ σ, ∀ x ∈ d.names, look C.late σ env1 x = pick V x

/-- The first step of `openD`: the scope and the store after the first item, and what it binds its names to. -/
theorem openD_step {eager : Bool} {it : Item} {r : List Item} {env env' : Scope} {s s' : Store} (hi : Inv C s)
    (hg : Good s env) (h : openD C eager (it :: r) env s = (.ok env', s')) : ∃ env1 s1, Inv C s1 ∧ Good s1 env1 ∧
    openD C eager r env1 s1 = (.ok env', s') ∧
    (∀ σ x, x ∉ it.names → look C.late σ env1 x = look C.late σ env x) ∧
    Step C env s env1 s1 it := by
  cases it with
  | tag d =>
    simp only [openD] at h
    have h0 := declare_spec (eager := eager) (tags := [d]) hi hg
    cases h1 : declare C eager [d] env s with
    | mk q s1 =>
      rw [h1] at h h0
      cases q with
      | error e => cases h
      | ok env1 =>
        have h2 := declare_open hi hg h1
        refine ⟨env1, s1, h0.1, (h0.2.2.2.2.1 env1 rfl).1, h, fun σ x hx => ?_, h0.2.1.vals, h0.2.1.sigs, h2⟩
        rw [h2]
        exact scopeP_other C (by simpa [namesOf, Item.names, Item.decl] using hx) _
  | state d k =>
    simp only [openD] at h
    have h0 := evalD_spec (d := d) hi hg
    cases h1 : evalD C env d s with
    | mk q s2 =>
      rw [h1] at h h0
      cases q with
      | error e => cases h
      | ok V =>
        obtain ⟨h2, h3, _⟩ := writes_inv (C := C) (d.names.map fun x => (d.num k x, valOf V x)) h0.next.inv
        refine ⟨_, _, h2, ((h0.next.good hg).of_cells h3).plain (f := fun x => .sig (d.num k x))
          (fun _ => .inl ⟨_, rfl⟩) d.names, h, fun σ x hx => ?_, V, s2, h0.next.rel.sigs, h0.value.symm, rfl,
          fun σ x hx => ?_⟩
        · rw [look_append_map (f := fun x => .sig (d.num k x)), ite_eq_right (show x ∉ d.names from hx)]
        · rw [look_append_map (f := fun x => .sig (d.num k x)), ite_eq_left hx]; simp only [val]
  | value d =>
    simp only [openD] at h
    have h0 := evalD_spec (d := d) hi hg
    cases h1 : evalD C env d s with
    | mk q s2 =>
      rw [h1] at h h0
      cases q with
      | error e => cases h
      | ok V =>
        refine ⟨_, _, h0.next.inv, (h0.next.good hg).plain (f := fun x => .value (valOf V x))
          (fun _ => .inr ⟨_, rfl⟩) d.names, h, fun σ x hx => ?_, h0.next.rel.vals, h0.next.rel.sigs, V,
          h0.value.symm, fun σ x hx => ?_⟩
        · rw [look_append_map (f := fun x => .value (valOf V x)), ite_eq_right (show x ∉ d.names from hx)]
        · rw [look_append_map (f := fun x => .value (valOf V x)), ite_eq_left hx,
            prog_bound (V := V) h0.value.symm hx]
          simp only [val]

/-- A name keeps its binding while later items are evaluated. -/
theorem openD_other {eager : Bool} : ∀ (items : List Item) {env env' : Scope} {s s' : Store}, Inv C s → Good s env →
    openD C eager items env s = (.ok env', s') → ∀ x, x ∉ itemNames items →
    ∀ σ, look C.late σ env' x = look C.late σ env x
  | [], _, _, _, _, _, _, h, _, _ => by cases h; exact fun _ => rfl
  | it :: r, env, env', s, s', hi, hg, h, x, hx => by
    simp only [itemNames, List.flatMap_cons, List.mem_append, not_or] at hx
    obtain ⟨env1, s1, h1, h2, h3, h4, _⟩ := openD_step hi hg h
    exact fun σ => (openD_other r h1 h2 h3 x hx.2 σ).trans (h4 σ x hx.1)

/-- What the binding of an item in the scope `env` is, for any values `σ` of the state variables: the value of the state
    variable (decl.state); the values that the pattern gives for one evaluation of the initializer, which do not
    change (decl.evaluate-once); or the value of the const tag or derived for these values (const.value,
    decl.derived). -/
def Binds (C : Cfg) (env : Scope) : Item → Prop
  | .state d k => ∀ σ, ∀ x ∈ d.names, look C.late σ env x = .ok (σ (d.num k x))
  | .value d => ∃ V σ0, out (answers (look C.late σ0 env)) d.prog = .ok V ∧
      ∀ σ, ∀ x ∈ d.names, look C.late σ env x = pick V x
  | .tag d => ∀ σ, ∀ x ∈ d.names, look C.late σ env x = tagVal (look C.late σ env) d x

/-- No item references itself or a later one (such reads are the matter of const.forward-reference-runes). -/
def InOrder (items : List Item) : Prop := ∀ pre it post, items = pre ++ it :: post →
  ∀ y ∈ it.refs, y ∉ itemNames (it :: post)

/-- The initializer of the first item reads in the scope of all items what it reads in the scope around them. -/
theorem head_reads {eager : Bool} {it : Item} {r : List Item} {env env' : Scope} {s s' : Store} (hi : Inv C s)
    (hg : Good s env) (h : openD C eager (it :: r) env s = (.ok env', s')) (ho : InOrder (it :: r)) (σ : Nat → Val) :
    out (answers (look C.late σ env')) it.decl.prog = out (answers (look C.late σ env)) it.decl.prog :=
  out_reads fun y hy => openD_other _ hi hg h y (ho [] it r rfl y (reads_only (only_prog _) y hy)) σ

/-- The bindings of the scope of the content (snippet.props.boundary-const-reference, decl.const-order). -/
theorem decl_bindings {eager : Bool} : ∀ (items : List Item) {env env' : Scope} {s s' : Store}, Inv C s → Good s env →
    openD C eager items env s = (.ok env', s') → (itemNames items).Nodup → InOrder items → ∀ it ∈ items, Binds C env' it
  | [], _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | it :: r, env, env', s, s', hi, hg, h, hn, ho => by
    have hn1 : (itemNames r).Nodup := by
      simp only [itemNames, List.flatMap_cons] at hn ⊢; exact (List.nodup_append.mp hn).2.1
    have hnd : ∀ x ∈ it.names, x ∉ itemNames r := fun x hx h => by
      simp only [itemNames, List.flatMap_cons] at hn h; exact (List.nodup_append.mp hn).2.2 x hx x h rfl
    have ho1 : InOrder r := fun pre it' post hr => ho (it :: pre) it' post (by rw [hr]; rfl)
    obtain ⟨env1, s1, h1, h2, h3, h4, h5⟩ := openD_step hi hg h
    have h6 := openD_other r h1 h2 h3
    have h7 := head_reads hi hg h ho
    intro it' hit'
    rcases List.mem_cons.mp hit' with rfl | hit'
    · cases it' with
      | tag d =>
        intro σ x hx
        rw [h6 x (hnd x hx) σ, h5.2.2 σ, tagVal, show out _ d.prog = _ from h7 σ]
        simp only [scopeP, List.foldl_cons, List.foldl_nil, bindTag, ite_eq_left hx, tagVal]
        refine congrArg (pickR · x) (out_reads fun y hy => latesP_other fun hy' => ?_)
        refine ho [] _ r rfl y (reads_only (only_prog d) y hy) ?_
        simp only [itemNames, List.flatMap_cons]
        exact List.mem_append_left _ (show y ∈ d.names by simpa [namesOf] using hy')
      | state d k =>
        obtain ⟨V, s2, _, _, _, h8⟩ := h5
        exact fun σ x hx => (h6 x (hnd x hx) σ).trans (h8 σ x hx)
      | value d =>
        obtain ⟨_, _, V, h8, h9⟩ := h5
        exact ⟨V, s.vals, (h7 _).trans h8, fun σ x hx => (h6 x (hnd x hx) σ).trans (h9 σ x hx)⟩
    · exact decl_bindings r h1 h2 h3 hn1 ho1 it' hit'

/-! ## The initial values of the state variables -/

/-- The numbers of the state variables that an item declares. -/
def Item.nums : Item → List Nat
  | .state d k => d.names.map (d.num k)
  | .tag _ | .value _ => []

/-- The numbers of the state variables of the items. -/
def itemNums (items : List Item) : List Nat := items.flatMap Item.nums

theorem writes_len : ∀ (ws : List (Nat × Val)) (s : Store), (writes C ws s).sigs.length = s.sigs.length
  | [], _ => rfl
  | (n, v) :: ws, s => by
    simp only [writes, writes_len ws]
    unfold write; split
    · rfl
    · exact List.length_set ..

theorem write_other {n i : Nat} (v : Val) (s : Store) (h : i ≠ n) : (write C n v s).vals i = s.vals i := by
  unfold write; split
  · rfl
  · simp only [Store.vals, Store.sig, List.getElem?_set_ne (Ne.symm h)]

theorem writes_other : ∀ (ws : List (Nat × Val)) (s : Store) (i : Nat), i ∉ ws.map (·.1) →
    (writes C ws s).vals i = s.vals i
  | [], _, _, _ => rfl
  | (n, v) :: ws, s, i, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [writes, writes_other ws _ i h.2, write_other v s h.1]

theorem writes_at : ∀ (ws : List (Nat × Val)) (s : Store), (ws.map (·.1)).Nodup →
    (∀ e ∈ ws, e.1 < s.sigs.length) → ∀ e ∈ ws, (writes C ws s).vals e.1 = e.2
  | [], _, _, _, _, h => by cases h
  | (n, v) :: ws, s, hn, hl, e, he => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp he with rfl | he
    · rw [writes, writes_other ws _ _ hn.1, write_vals _ _ _ (hl _ (.head _))]; simp
    · exact writes_at ws _ hn.2 (fun e he => by
        have := writes_len (C := C) [(n, v)] s
        simp only [writes] at this
        rw [this]; exact hl e (.tail _ he)) e he

/-- What `openD` does to the state variables: it changes only those of its declaration tags. -/
theorem openD_vals {eager : Bool} : ∀ (items : List Item) {env env' : Scope} {s s' : Store}, Inv C s → Good s env →
    openD C eager items env s = (.ok env', s') →
    s'.sigs.length = s.sigs.length ∧ ∀ i, i ∉ itemNums items → s'.vals i = s.vals i
  | [], _, _, _, _, _, _, h => by cases h; exact ⟨rfl, fun _ _ => rfl⟩
  | it :: r, env, env', s, s', hi, hg, h => by
    obtain ⟨env1, s1, h1, h2, h3, _, h5⟩ := openD_step hi hg h
    obtain ⟨h6, h7⟩ := openD_vals r h1 h2 h3
    have h8 : s1.sigs.length = s.sigs.length ∧ ∀ i, i ∉ it.nums → s1.vals i = s.vals i := by
      cases it with
      | tag d => exact ⟨by rw [h5.2.1], fun i _ => by rw [h5.1]⟩
      | value d => exact ⟨by rw [h5.2.1], fun i _ => by rw [h5.1]⟩
      | state d k =>
        obtain ⟨V, s2, h8, _, rfl, _⟩ := h5
        refine ⟨by rw [writes_len, h8], fun i hi => ?_⟩
        rw [writes_other _ _ _ (by simpa [Item.nums, List.map_map] using hi)]
        simp only [Store.vals, Store.sig, h8]
    refine ⟨h6.trans h8.1, fun i hi => ?_⟩
    simp only [itemNums, List.flatMap_cons, List.mem_append, not_or] at hi
    exact (h7 i hi.2).trans (h8.2 i hi.1)

/-- **[snippet.props.boundary-const-reference]** When the content of the boundary is created, the names of a declaration
    tag have the values that destructuring the value of its initializer gives: `σ0` are the values of the state
    variables when it was evaluated, which only this and the later declaration tags change. With `decl_value`,
    the snippet shows these values until there is an assignment. -/
theorem decl_initial {eager : Bool} : ∀ (items : List Item) {env env' : Scope} {s s' : Store}, Inv C s → Good s env →
    openD C eager items env s = (.ok env', s') → (itemNames items).Nodup → InOrder items → (itemNums items).Nodup →
    (∀ n ∈ itemNums items, n < s.sigs.length) →
    ∀ pre it post, items = pre ++ it :: post → (∀ d, it ≠ .tag d) → ∃ V σ0,
      out (answers (look C.late σ0 env')) it.decl.prog = .ok V ∧
      (∀ n, n ∉ itemNums (it :: post) → σ0 n = s'.vals n) ∧
      ∀ x ∈ it.names, look C.late s'.vals env' x = pick V x
  | [], _, _, _, _, _, _, _, _, _, _, _ => fun pre _ _ h => by simp at h
  | it :: r, env, env', s, s', hi, hg, h, hn, ho, hm, hl => by
    intro pre it' post he ht
    have hb := decl_bindings _ hi hg h hn ho it' (by rw [he]; simp)
    obtain ⟨env1, s1, h1, h2, h3, h4, h5⟩ := openD_step hi hg h
    obtain ⟨h6, h7⟩ := openD_vals r h1 h2 h3
    obtain ⟨h8, h9⟩ := openD_vals _ hi hg h
    have hm' := hm
    simp only [itemNums, List.flatMap_cons] at hm'
    obtain ⟨hm1, hm2, hm3⟩ := List.nodup_append.mp hm'
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h10 := head_reads hi hg h ho s.vals
      cases it with
      | tag d => exact absurd rfl (ht d)
      | value d =>
        obtain ⟨_, _, V, h11, h12⟩ := h5
        refine ⟨V, s.vals, h10.trans h11, fun n hn => (h9 n hn).symm, fun x hx => ?_⟩
        rw [openD_other r h1 h2 h3 x (fun hx' => ?_)]
        · exact h12 _ x hx
        · simp only [itemNames, List.flatMap_cons] at hn hx'
          exact (List.nodup_append.mp hn).2.2 x hx x hx' rfl
      | state d k =>
        obtain ⟨V, s2, h11, h12, rfl, _⟩ := h5
        refine ⟨V, s.vals, h10.trans h12, fun n hn => (h9 n hn).symm, fun x hx => ?_⟩
        rw [hb _ x hx, prog_bound h12 hx]
        have hx1 : d.num k x ∈ (Item.state d k).nums := List.mem_map.mpr ⟨x, hx, rfl⟩
        rw [h7 _ fun hx' => hm3 _ hx1 _ hx' rfl]
        refine congrArg Except.ok (writes_at (C := C) (d.names.map fun x => (d.num k x, valOf V x)) s2 ?_ ?_
          (d.num k x, valOf V x) (List.mem_map.mpr ⟨x, hx, rfl⟩))
        · rw [List.map_map]; exact hm1
        · intro e he
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
          rw [h11]
          exact hl _ (by
            simp only [itemNums, List.flatMap_cons]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine decl_initial _ h1 h2 h3 ?_ (fun pre it' post hr => ho (it :: pre) it' post (by rw [hr]; rfl)) hm2
        (fun n hn => ?_) pre it' post rfl ht
      · simp only [itemNames, List.flatMap_cons] at hn ⊢; exact (List.nodup_append.mp hn).2.1
      · rw [← h6, h8]
        exact hl n (by simp only [itemNums, List.flatMap_cons]; exact List.mem_append_right _ hn)

theorem showB_ok {kids : List Nd} {env : Scope} {olds : List In} {s : Store} (hi : Inv C s) (hg : Good s env)
    (hw : OkL C (Good s) kids env olds) :
    Inv C (showB C kids env olds s).2 ∧ ∀ i, (showB C kids env olds s).1 = .ok i →
      OkB C kids (showB C kids env olds s).2 i ∧ i.env = env := by
  have h1 := upL_spec kids env olds s hi hg hw
  unfold showB
  generalize upL C kids env olds s = q at h1
  obtain ⟨q, s1⟩ := q
  cases q with
  | ok is => exact ⟨h1.next.inv, fun i h => by cases h; exact ⟨⟨h1.next.good hg, h1.ok is rfl⟩, rfl⟩⟩
  | error e =>
    simp only
    split
    · have h2 := upSnippet_spec kids "failed" env none s1 h1.next.inv (h1.next.good hg) (fun _ h => by cases h)
      generalize upSnippet C "failed" kids env none s1 = q2 at h2
      obtain ⟨q2, s2⟩ := q2
      cases q2 with
      | error e => exact ⟨h2.next.inv, fun _ h => by cases h⟩
      | ok f =>
        refine ⟨h2.next.inv, fun i h => ?_⟩
        cases h
        exact ⟨⟨h2.next.good (h1.next.good hg), h2.ok f rfl⟩, rfl⟩
    · exact ⟨h1.next.inv, fun _ h => by cases h⟩

/-- **[snippet.props.boundary-const-reference]** Every instance of the boundary, whether it shows the content or a
    snippet, has the scope that was opened at its creation: the snippet has the bindings of the content themselves. -/
theorem reachB_scope {items : List Item} {kids : List Nd} {env : Scope} {s0 : Store} (hi : Inv C s0)
    (hg : Good s0 env) {i : BIn} {s : Store} (h : ReachB C items kids env s0 i s) :
    Inv C s ∧ OkB C kids s i ∧ ∃ eager s1, openD C eager items env s0 = (.ok i.env, s1) := by
  induction h with
  | @mount i s h =>
    simp only [upB] at h
    split at h
    · have h1 := openD_good (eager := false) items hi hg
      cases h2 : openD C false items env s0 with
      | mk q s1 =>
        rw [h2] at h h1
        cases q with
        | error e => cases h
        | ok env' =>
          have h3 := upSnippet_spec kids "pending" env' none s1 h1.1 (h1.2 env' rfl) (fun _ h => by cases h)
          simp only [Res.andThen] at h
          generalize upSnippet C "pending" kids env' none s1 = q2 at h h3
          obtain ⟨q2, s2⟩ := q2
          cases q2 with
          | error e => cases h
          | ok f =>
            cases h
            exact ⟨h3.next.inv, ⟨h3.next.good (h1.2 env' rfl), h3.ok f rfl⟩, false, s1, h2⟩
    · have h1 := openD_good (eager := C.eager) items hi hg
      cases h2 : openD C C.eager items env s0 with
      | mk q s1 =>
        rw [h2] at h h1
        cases q with
        | error e => cases h
        | ok env' =>
          have h3 := showB_ok h1.1 (h1.2 env' rfl) (okL_nil _ kids env')
          simp only [Res.andThen] at h
          rw [h] at h3
          obtain ⟨h4, h5⟩ := h3.2 i rfl
          exact ⟨h3.1, h4, C.eager, s1, by rw [h5]; exact h2⟩
  | @other i s s' _ h ih =>
    refine ⟨h.inv, ?_, ih.2.2⟩
    cases i with
    | content env' is => exact ⟨h.good ih.2.1.1, OkL.mono (fun e he => h.good he) kids _ _ ih.2.1.2⟩
    | snip x env' f => exact ⟨h.good ih.2.1.1, OkSnippet.mono (fun e he => h.good he) x kids _ _ ih.2.1.2⟩
  | @update i i' s s' ws _ h ih =>
    obtain ⟨h1, h2, _⟩ := writes_inv (C := C) ws ih.1
    have hgood : ∀ e, Good s e → Good (writes C ws s) e := fun e he => he.of_cells h2
    cases i with
    | content env' is =>
      have h3 := showB_ok h1 (hgood _ ih.2.1.1) (OkL.mono hgood kids _ _ ih.2.1.2)
      simp only [upB] at h
      rw [h] at h3
      obtain ⟨h4, h5⟩ := h3.2 i' rfl
      exact ⟨h3.1, h4, by rw [h5]; exact ih.2.2⟩
    | snip x env' f =>
      have h3 := upSnippet_spec kids x env' (some f) _ h1 (hgood _ ih.2.1.1)
        (fun _ h => by cases h; exact OkSnippet.mono hgood _ kids _ _ ih.2.1.2)
      simp only [upB] at h
      generalize upSnippet C x kids env' (some f) (writes C ws s) = q at h h3
      obtain ⟨q, s1⟩ := q
      cases q with
      | error e => cases h
      | ok f' => cases h; exact ⟨h3.next.inv, ⟨h3.next.good (hgood _ ih.2.1.1), h3.ok f' rfl⟩, ih.2.2⟩

/-- **[snippet.props.boundary-const-reference]** In every instance of the boundary, after any assignments: reading a name
    of a declaration tag or const tag of the content in the scope of the content and of the snippet yields its present
    value: that of the state variable, the value of the declaration without a rune, or the value of the
    initializer of the const tag or `$derived` declaration for the present state. -/
theorem decl_value {items : List Item} {kids : List Nd} {env : Scope} {s0 : Store} (hi : Inv C s0) (hg : Good s0 env)
    (hn : (itemNames items).Nodup) (ho : InOrder items) {i : BIn} {s : Store} (h : ReachB C items kids env s0 i s)
    (ws : List (Nat × Val)) :
    (∀ d k, .state d k ∈ items → ∀ x ∈ d.names,
      (evalS C i.env (.var x) (writes C ws s)).1 = .ok ((writes C ws s).vals (d.num k x))) ∧
    (∀ d, .value d ∈ items → ∃ V, ∀ ws, ∀ x ∈ d.names, (evalS C i.env (.var x) (writes C ws s)).1 = pick V x) ∧
    (∀ d, .tag d ∈ items → ∀ x ∈ d.names, (evalS C i.env (.var x) (writes C ws s)).1 =
      tagVal (look C.late (writes C ws s).vals i.env) d x) := by
  obtain ⟨h1, h2, eager, s1, h3⟩ := reachB_scope hi hg h
  have hb := decl_bindings items hi hg h3 hn ho
  have hg1 : Good s i.env := by cases i <;> exact h2.1
  have hread : ∀ ws x, (evalS C i.env (.var x) (writes C ws s)).1 = look C.late (writes C ws s).vals i.env x :=
    fun ws x => evalS_name (writes_inv ws h1).1 (hg1.of_cells (writes_inv (C := C) ws h1).2.1) x
  refine ⟨fun d k hd x hx => ?_, fun d hd => ?_, fun d hd x hx => ?_⟩
  · rw [hread]; exact hb _ hd _ x hx
  · obtain ⟨V, _, _, h4⟩ := hb _ hd
    exact ⟨V, fun ws x hx => by rw [hread]; exact h4 _ x hx⟩
  · rw [hread]; exact hb _ hd _ x hx

/-- **[snippet.props.boundary-const-reference]** When the content throws, at its creation or in an update, and the boundary
    handles it (on the client, or on the server when `render` has `transformError`), it shows the snippet `failed`, rendered in the scope of the content for the present values of the state variables. -/
theorem failed_declarations {kids body : List Nd} {env : Scope} {olds : List In} {s : Store} (hi : Inv C s)
    (hg : Good s env) (hw : OkL C (Good s) kids env olds) (hc : C.catches = true)
    (hb : bodyOf "failed" kids = some body) (hs : hasSnippet "failed" kids = true) {e : Val}
    (he : (upL C kids env olds s).1 = .error e) :
    (showB C kids env olds s).1.map viewB =
      (puF C body (look C.late s.vals env) none).map viewP := by
  have h1 := upL_spec kids env olds s hi hg hw
  unfold showB
  generalize upL C kids env olds s = q at h1 he
  obtain ⟨q, s1⟩ := q
  simp only at he
  subst he
  have h2 := (upSnippet_spec kids "failed" env none s1 h1.next.inv (h1.next.good hg) (fun _ h => by cases h)).value
  rw [Option.map_none, puSnippet_body hb, show s1.vals = s.vals from h1.next.rel.vals] at h2
  simp only [hc, hs, Bool.and_self, ite_true]
  rw [← h2]
  generalize upSnippet C "failed" kids env none s1 = q2
  obtain ⟨q2, s2⟩ := q2
  cases q2 with
  | error e => rfl
  | ok f => simp only [Res.andThen, Except.map, viewB, viewP_erase]

/-- **[snippet.props.boundary-const-reference]** On the server a boundary with a snippet `pending` shows it, rendered in the
    scope of the const tags and declaration tags of the content. -/
theorem pending_declarations {items : List Item} {kids body : List Nd} {env env' : Scope} {s s1 : Store} (hi : Inv C s)
    (hg : Good s env) (hc : C.server = true) (hb : bodyOf "pending" kids = some body)
    (hs : hasSnippet "pending" kids = true) (ho : openD C false items env s = (.ok env', s1)) :
    (upB C items kids env none s).1.map viewB = (puF C body (look C.late s1.vals env') none).map viewP := by
  have h1 := openD_good (eager := false) items hi hg
  rw [ho] at h1
  have h2 := (upSnippet_spec kids "pending" env' none s1 h1.1 (h1.2 env' rfl) (fun _ h => by cases h)).value
  rw [Option.map_none, puSnippet_body hb] at h2
  simp only [upB, hc, hs, Bool.and_self, ite_true, ho, Res.andThen]
  rw [← h2]
  generalize upSnippet C "pending" kids env' none s1 = q2
  obtain ⟨q2, s2⟩ := q2
  cases q2 with
  | error e => rfl
  | ok f => simp only [Except.map, viewB, viewP_erase]

end

end SvelteRender.Pkg10TemplateTags11
