/-
  Annex D.6 (SvelteRender), work package 11-bindings-07: the binding group of a `bind:group` directive
  (sec-bind-group-identity).

  * `Expr`: a binding expression or the collection expression of an each block, with its key path (`path`) and its
    identifier references (`refs`).
  * `Frame`, `Chain`: the scopes of the template around a directive, innermost first, with the names that each declares; `resolve`
    is ResolveBinding (sec-resolvebinding) in them.
  * `contrib`: the contributing each blocks, computed from the innermost scope outwards; `Contributes` is their definition in the
    clause, and `mem_contrib` proves that they are the same.
  * `Occ`: a group binding that is set up, with its component instance and the item of each each block around it; `Occ.key`: the
    key of its binding group; `SameGroup`: the definition of the clause; `key_eq_iff`: two group bindings have equal
    keys exactly when they are in the same binding group.

  The command `bindings-groups` (`Pkg11Bindings07Command.lean`) runs these definitions.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-07.
-/
import SvelteRender.Pkg11Bindings05Page

namespace SvelteRender.Pkg11Bindings07

/-! ## Expressions -/

/-- A literal: a String, or the source of another literal (a number, `true`, `null`, ...). -/
inductive Lit where
  | str (s : String)
  | other (s : String)
  deriving DecidableEq, Repr

/-- An expression, as far as sec-bind-group-identity looks at it: identifiers, literals, `this`, members with a
    non-computed and with a computed key, an operator with two operands, and an expression without identifiers and literals,
    such as a template literal without substitutions. -/
inductive Expr where
  | id (n : String)
  | lit (l : Lit)
  | this
  | dot (o : Expr) (p : String)
  | idx (o k : Expr)
  | op (s : String) (a b : Expr)
  | raw (s : String)
  deriving DecidableEq, Repr

/-- What an element of a key path names: an identifier, a literal value, or `this`. -/
inductive Atom where
  | name (n : String)
  | lit (l : Lit)
  | this
  deriving DecidableEq, Repr

/-- An element of a key path; `computed` marks an identifier or a literal that is a computed member key. -/
structure Seg where
  computed : Bool
  atom : Atom
  deriving DecidableEq, Repr

/-- The **key path** of an expression (sec-bind-group-identity step 1, bind.group.identity): its identifier names, its literal
    values and `this` in source order, computed member keys marked. -/
def Expr.path : Expr → List Seg
  | .id n => [⟨false, .name n⟩]
  | .lit l => [⟨false, .lit l⟩]
  | .this => [⟨false, .this⟩]
  | .dot o p => o.path ++ [⟨false, .name p⟩]
  | .idx o (.id n) => o.path ++ [⟨true, .name n⟩]
  | .idx o (.lit l) => o.path ++ [⟨true, .lit l⟩]
  | .idx o k => o.path ++ k.path
  | .op _ a b => a.path ++ b.path
  | .raw _ => []

/-- The identifier references of an expression in source order, without non-computed property names
    (sec-bind-group-identity step 1). -/
def Expr.refs : Expr → List String
  | .id n => [n]
  | .lit _ | .this | .raw _ => []
  | .dot o _ => o.refs
  | .idx o k => o.refs ++ k.refs
  | .op _ a b => a.refs ++ b.refs

/-! ## Scopes -/

/-- A scope of the template: an identity, the names that it declares, and, for the scope of an each block (which declares
    its context, its index, and the names of the const and declaration tags that are direct children of its body,
    sec-bind-group-identity step 2), the collection expression of the block. Other scopes are those of snippets, of the
    branches of await blocks, and of fragments with declaration tags. -/
structure Frame where
  id : Nat
  names : List String
  each : Option Expr
  deriving DecidableEq, Repr

/-- The scopes around a place in a template, innermost first. A scope is identified by the chain that starts with it, that is by
    itself and what is around it. The scopes of the component (its scripts) are the empty chain. -/
abbrev Chain := List Frame

/-- ResolveBinding(n) (sec-resolvebinding): the chain of the scope that declares `n`; the empty chain for a name that no scope of
    the template around the place declares, that is a name of the component. -/
def resolve : Chain → String → Chain
  | [], _ => []
  | f :: r, n => if n ∈ f.names then f :: r else resolve r n

/-- The bindings that the identifier references of an expression resolve to, in order: the declaring scope and the name
    (sec-bind-group-identity step 1). -/
def binds (c : Chain) (e : Expr) : List (Chain × String) := e.refs.map (fun n => (resolve c n, n))

/-- The **contributing each blocks** of a place for the identifier references `ns`, from the innermost outwards
    (sec-bind-group-identity step 2, bind.group.each): the scopes are visited from the innermost; an each block that
    declares one of the names contributes, and the references of its collection expression are looked for in the
    scopes around it. -/
def contrib : Chain → List String → List Chain
  | [], _ => []
  | f :: r, ns =>
    let out := ns.filter (fun n => !decide (n ∈ f.names))
    match f.each, ns.any (fun n => decide (n ∈ f.names)) with
    | some e, true => (f :: r) :: contrib r (out ++ e.refs)
    | _, _ => contrib r out

/-- The contributing each blocks as sec-bind-group-identity step 2 defines them: `Contributes c ns s` holds if one of the names `ns`,
    referenced at the place `c`, resolves to a binding of the each block `s`, or if the collection expression of an each
    block that contributes references a binding of `s`. -/
inductive Contributes (c : Chain) (ns : List String) : Chain → Prop where
  | expr {n : String} {f : Frame} {r : Chain} {e : Expr} :
      n ∈ ns → resolve c n = f :: r → f.each = some e → Contributes c ns (f :: r)
  | coll {n : String} {f g : Frame} {r s : Chain} {e e' : Expr} :
      Contributes c ns (f :: r) → f.each = some e → n ∈ e.refs → resolve r n = g :: s → g.each = some e' →
      Contributes c ns (g :: s)

theorem resolve_suffix : ∀ (c : Chain) (n : String), resolve c n <:+ c
  | [], _ => by simp [resolve]
  | f :: r, n => by
    unfold resolve
    split
    · exact List.suffix_refl _
    · exact (resolve_suffix r n).trans (List.suffix_cons f r)

theorem Contributes.lift {c c' : Chain} {ns ns' : List String}
    (h : ∀ n ∈ ns', ∀ g s e, resolve c' n = g :: s → g.each = some e → Contributes c ns (g :: s)) {s : Chain}
    (hs : Contributes c' ns' s) : Contributes c ns s := by
  induction hs with
  | expr hn hr he => exact h _ hn _ _ _ hr he
  | coll _ he hn hr he' ih => exact .coll ih he hn hr he'

theorem Contributes.nonempty {c : Chain} {ns : List String} {s : Chain} (h : Contributes c ns s) :
    ∃ n ∈ ns, ∃ f r e, resolve c n = f :: r ∧ f.each = some e := by
  induction h with
  | expr hn hr he => exact ⟨_, hn, _, _, _, hr, he⟩
  | coll _ _ _ _ _ ih => exact ih

/-- A step of `contrib`. -/
theorem contrib_cons (f : Frame) (r : Chain) (ns : List String) :
    contrib (f :: r) ns = match f.each, ns.any (fun n => decide (n ∈ f.names)) with
      | some e, true => (f :: r) :: contrib r (ns.filter (fun n => !decide (n ∈ f.names)) ++ e.refs)
      | _, _ => contrib r (ns.filter (fun n => !decide (n ∈ f.names))) := by
  rw [contrib]

theorem contrib_sound : ∀ (c : Chain) (ns : List String) (s : Chain), s ∈ contrib c ns → Contributes c ns s
  | [], _, _, h => by simp [contrib] at h
  | f :: r, ns, s, h => by
    have up : ∀ n ∈ ns.filter (fun n => !decide (n ∈ f.names)), ∀ g s' e, resolve r n = g :: s' → g.each = some e →
        Contributes (f :: r) ns (g :: s') := by
      intro n hn g s' e hr he
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hn
      exact .expr hn.1 (by rw [resolve, ite_eq_right hn.2, hr]) he
    rw [contrib_cons] at h
    split at h
    · rename_i e he hany
      obtain ⟨n, hn, hf⟩ := List.any_eq_true.mp hany
      have hhead : Contributes (f :: r) ns (f :: r) := .expr hn (by rw [resolve, ite_eq_left (of_decide_eq_true hf)]) he
      rcases List.mem_cons.mp h with rfl | h
      · exact hhead
      · refine (contrib_sound r _ s h).lift ?_
        intro n hn g s' e' hr he'
        rcases List.mem_append.mp hn with hn | hn
        · exact up n hn g s' e' hr he'
        · exact .coll hhead he hn hr he'
    · exact (contrib_sound r _ s h).lift up

theorem contrib_expr : ∀ (c : Chain) (ns : List String) (n : String) (g : Frame) (s : Chain) (e : Expr),
    n ∈ ns → resolve c n = g :: s → g.each = some e → g :: s ∈ contrib c ns
  | [], _, _, _, _, _, _, hr, _ => by simp [resolve] at hr
  | f :: r, ns, n, g, s, e, hn, hr, he => by
    rw [contrib_cons]
    rw [resolve] at hr
    by_cases hf : n ∈ f.names
    · rw [ite_eq_left hf] at hr
      obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      have : ns.any (fun n => decide (n ∈ f.names)) = true := List.any_eq_true.mpr ⟨n, hn, decide_eq_true hf⟩
      rw [he, this]
      exact List.mem_cons_self
    · rw [ite_eq_right hf] at hr
      have hn' : n ∈ ns.filter (fun n => !decide (n ∈ f.names)) := by simp [hn, hf]
      split
      · exact List.mem_cons_of_mem _ (contrib_expr r _ n g s e (List.mem_append_left _ hn') hr he)
      · exact contrib_expr r _ n g s e hn' hr he

theorem contrib_coll : ∀ (c : Chain) (ns : List String) (f : Frame) (r : Chain) (x : Expr) (n : String) (g : Frame)
    (s : Chain) (e : Expr), f :: r ∈ contrib c ns → f.each = some x → n ∈ x.refs → resolve r n = g :: s → g.each = some e →
    g :: s ∈ contrib c ns
  | [], _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [contrib] at h
  | f' :: r', ns, f, r, x, n, g, s, e, h, hx, hn, hr, he => by
    rw [contrib_cons] at h ⊢
    split at h
    · rename_i e' he' _
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        rw [he'] at hx
        obtain rfl := Option.some.inj hx
        exact List.mem_cons_of_mem _ (contrib_expr r _ n g s e (List.mem_append_right _ hn) hr he)
      · exact List.mem_cons_of_mem _ (contrib_coll r' _ f r x n g s e h hx hn hr he)
    · exact contrib_coll r' _ f r x n g s e h hx hn hr he

/-- **The contributing each blocks** (bind.group.each, sec-bind-group-identity step 2): the blocks that `contrib` finds on its
    way outwards are those that the clause defines. -/
theorem mem_contrib {c : Chain} {ns : List String} {s : Chain} : s ∈ contrib c ns ↔ Contributes c ns s := by
  refine ⟨contrib_sound c ns s, fun h => ?_⟩
  induction h with
  | expr hn hr he => exact contrib_expr c ns _ _ _ _ hn hr he
  | coll _ he hn hr he' ih => exact contrib_coll c ns _ _ _ _ _ _ _ ih he hn hr he'

/-- A contributing each block is an each block around the place. -/
theorem Contributes.encloses {c : Chain} {ns : List String} {s : Chain} (h : Contributes c ns s) :
    s <:+ c ∧ ∃ f r e, s = f :: r ∧ f.each = some e := by
  induction h with
  | @expr n f r e hn hr he => exact ⟨hr ▸ resolve_suffix c n, _, _, _, rfl, he⟩
  | @coll n f g r s e e' _ he hn hr he' ih =>
    exact ⟨((hr ▸ resolve_suffix r n).trans (List.suffix_cons f r)).trans ih.1, _, _, _, rfl, he'⟩

theorem contrib_none (c : Chain) (ns : List String) (h : ∀ n ∈ ns, resolve c n = []) : contrib c ns = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro s hs
  obtain ⟨n, hn, f, r, e, hr, _⟩ := (mem_contrib.mp hs).nonempty
  rw [h n hn] at hr
  cases hr

/-- When no name is declared by the innermost scope, it changes nothing. -/
theorem contrib_skip (f : Frame) (r : Chain) (ns : List String) (h : ∀ n ∈ ns, n ∉ f.names) :
    contrib (f :: r) ns = contrib r ns ∧ ∀ n ∈ ns, resolve (f :: r) n = resolve r n := by
  have ha : ns.any (fun n => decide (n ∈ f.names)) = false := by
    rw [List.any_eq_false]; intro n hn; simpa using h n hn
  have hf : ns.filter (fun n => !decide (n ∈ f.names)) = ns := by
    rw [List.filter_eq_self]; intro n hn; simpa using h n hn
  refine ⟨?_, fun n hn => by rw [resolve, ite_eq_right (h n hn)]⟩
  rw [contrib_cons, ha, hf]
  cases f.each <;> rfl

/-- Two places whose references resolve to the same bindings have the same contributing each blocks: these depend on the static group
    only. -/
theorem contrib_congr (c c' : Chain) (ns : List String) (h : ∀ n ∈ ns, resolve c n = resolve c' n) :
    contrib c ns = contrib c' ns := by
  match c, c' with
  | [], c' => rw [contrib_none c' ns (fun n hn => (h n hn).symm)]; rfl
  | f :: r, [] => rw [contrib_none (f :: r) ns (fun n hn => h n hn)]; rfl
  | f :: r, g :: s =>
    by_cases hf : ∀ n ∈ ns, n ∉ f.names
    · obtain ⟨h1, h2⟩ := contrib_skip f r ns hf
      rw [h1]
      exact contrib_congr r (g :: s) ns (fun n hn => (h2 n hn).symm.trans (h n hn))
    · by_cases hg : ∀ n ∈ ns, n ∉ g.names
      · obtain ⟨h1, h2⟩ := contrib_skip g s ns hg
        rw [h1]
        exact contrib_congr (f :: r) s ns (fun n hn => (h n hn).trans (h2 n hn))
      · simp only [Classical.not_forall, Classical.not_not] at hf hg
        obtain ⟨n, hn, hf⟩ := hf
        obtain ⟨m, hm, hg⟩ := hg
        have e1 : f :: r = resolve (g :: s) n := by rw [← h n hn, resolve, ite_eq_left hf]
        have e2 : g :: s = resolve (f :: r) m := by rw [h m hm, resolve, ite_eq_left hg]
        have s1 : f :: r <:+ g :: s := e1 ▸ resolve_suffix _ _
        have s2 : g :: s <:+ f :: r := by
          have := resolve_suffix (f :: r) m
          rwa [← e2] at this
        rw [s1.eq_of_length_le s2.length_le]
  termination_by c.length + c'.length

/-! ## Group bindings and their groups -/

/-- A group binding that is set up: the element (`uid`), the component instance (`inst`), whether its type is
    `checkbox`, the binding expression, the scopes around the directive with the item of each each block (`ctx`, innermost first;
    the number of another scope has no meaning), the group value, and the place that the binding expression denotes. -/
structure Occ (V : Type) where
  uid : Nat
  inst : Nat
  box : Bool
  expr : Expr
  ctx : List (Frame × Nat)
  gv : V
  loc : Nat

variable {V : Type}

/-- The scopes around the directive. -/
def Occ.chain (o : Occ V) : Chain := o.ctx.map (·.1)

/-- The item of the each block `s` around the element. -/
def Occ.itemOf (o : Occ V) (s : Chain) : Nat :=
  (((o.ctx.drop (o.ctx.length - s.length)).head?).map (·.2)).getD 0

/-- The key of a binding group: the component instance, the static group (the key path and the bindings), and the items of the
    contributing each blocks. -/
structure Key where
  inst : Nat
  path : List Seg
  binds : List (Chain × String)
  items : List (Chain × Nat)
  deriving DecidableEq, Repr

/-- The key of the binding group of a group binding (bind.group.identity, bind.group.per-instance, bind.group.each). -/
def Occ.key (o : Occ V) : Key where
  inst := o.inst
  path := o.expr.path
  binds := Pkg11Bindings07.binds o.chain o.expr
  items := (contrib o.chain o.expr.refs).map (fun s => (s, o.itemOf s))

/-- Two group bindings are in the same **static group** (sec-bind-group-identity step 1): their binding expressions have the same key
    path, and their identifier references resolve to the same bindings in the same order. -/
def SameStatic (a b : Occ V) : Prop :=
  a.expr.path = b.expr.path ∧ binds a.chain a.expr = binds b.chain b.expr

/-- Two group bindings are in the same **binding group** (sec-bind-group-identity): they are in one component instance and
    in one static group, and belong to the same item of every contributing each block. -/
def SameGroup (a b : Occ V) : Prop :=
  a.inst = b.inst ∧ SameStatic a b ∧ ∀ s, Contributes a.chain a.expr.refs s → a.itemOf s = b.itemOf s

theorem refs_of_binds {c c' : Chain} {e e' : Expr} (h : binds c e = binds c' e') :
    e.refs = e'.refs ∧ ∀ n ∈ e.refs, resolve c n = resolve c' n := by
  unfold binds at h
  have hr : e.refs = e'.refs := by
    have := congrArg (List.map Prod.snd) h
    simpa [List.map_map, Function.comp_def] using this
  refine ⟨hr, fun n hn => ?_⟩
  rw [← hr] at h
  exact congrArg Prod.fst (List.map_inj_left.mp h n hn)

/-- The contributing each blocks are the same for the members of a static group. -/
theorem SameStatic.contrib {a b : Occ V} (h : SameStatic a b) :
    Pkg11Bindings07.contrib a.chain a.expr.refs = Pkg11Bindings07.contrib b.chain b.expr.refs := by
  obtain ⟨h1, h2⟩ := refs_of_binds h.2
  rw [← h1]
  exact contrib_congr _ _ _ h2

/-- **The key decides the binding group** (bind.group.identity, bind.group.per-instance, bind.group.each). -/
theorem key_eq_iff (a b : Occ V) : a.key = b.key ↔ SameGroup a b := by
  constructor
  · intro h
    have hs : SameStatic a b := ⟨congrArg Key.path h, congrArg Key.binds h⟩
    refine ⟨congrArg Key.inst h, hs, fun s hc => ?_⟩
    have hi : (Pkg11Bindings07.contrib a.chain a.expr.refs).map (fun s => (s, a.itemOf s)) =
        (Pkg11Bindings07.contrib b.chain b.expr.refs).map (fun s => (s, b.itemOf s)) := congrArg Key.items h
    rw [← hs.contrib] at hi
    exact congrArg Prod.snd (List.map_inj_left.mp hi s (mem_contrib.mpr hc))
  · intro ⟨hi, hs, hit⟩
    have : a.key.items = b.key.items := by
      show List.map _ _ = List.map _ _
      rw [← hs.contrib]
      exact List.map_congr_left (fun s hc => by rw [hit s (mem_contrib.mp hc)])
    unfold Occ.key at this ⊢
    simp only [Key.mk.injEq]
    exact ⟨hi, hs.1, hs.2, this⟩

end SvelteRender.Pkg11Bindings07
