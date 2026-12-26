/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-06): theorems about the static semantics of
  reactive statements: which references are dependencies (legacy.reactive.dependencies), the order
  of the dependencies and of the statements that assign them (legacy.reactive.dependency-order),
  and the implicit declarations (legacy.reactive.implicit-declaration).

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy06

namespace SvelteLegacy.Pkg91AnnexBLegacy06

/-! ## The dependencies of a statement -/

/-- `x` is referenced by an identifier in the expression. The name of a property of `$$props` is not
    a reference, and the body of a called function is not part of the expression. -/
inductive OccE (x : String) : Expr → Prop where
  | var : OccE x (.var x)
  | memObj {k} : OccE x (.mem x k)
  | memKey {o k} : OccE x k → OccE x (.mem o k)
  | prop {n} : x = "$$props" → OccE x (.prop n)
  | rest {n} : x = "$$restProps" → OccE x (.rest n)
  | addL {a b} : OccE x a → OccE x (.add a b)
  | addR {a b} : OccE x b → OccE x (.add a b)
  | call : OccE x (.call x)

/-- `x` is referenced in the expression at a place that is not reached through member expressions
    only: inside an operand of a sum, or as a callee (sec-legacy-reactive-dependencies). -/
inductive DeepE (x : String) : Expr → Prop where
  | memKey {o k} : DeepE x k → DeepE x (.mem o k)
  | addL {a b} : OccE x a → DeepE x (.add a b)
  | addR {a b} : OccE x b → DeepE x (.add a b)
  | call : DeepE x (.call x)

/-- `x` is referenced in a condition. -/
inductive OccC (x : String) : Cond → Prop where
  | truthy {e} : OccE x e → OccC x (.truthy e)
  | ltL {a b} : OccE x a → OccC x (.lt a b)
  | ltR {a b} : OccE x b → OccC x (.lt a b)

/-- `x` is referenced in a target. -/
inductive OccT (x : String) : Tgt → Prop where
  | id : OccT x (.id x)
  | memObj {k} : OccT x (.mem x k)
  | memKey {o k} : OccE x k → OccT x (.mem o k)

/-- `x` has a reference in the statement that makes it a dependency
    (sec-legacy-reactive-dependencies, legacy.reactive.dependencies): any reference, also in a
    function defined in the statement, except the target of an `=` assignment itself and what is
    reached from it through member expressions only (`assignKey`: of the target `o[k]` of `=`, only
    the deep references of `k` count). The target of a compound assignment or of an update
    expression counts, and so do the elements of a destructuring pattern. A name bound by the `const`
    of an enclosing block does not refer to a binding of the component. -/
inductive DepS (x : String) : Stmt → Prop where
  | seqL {a b} : DepS x a → DepS x (.seq a b)
  | seqR {a b} : DepS x b → DepS x (.seq a b)
  | block {s} : DepS x s → DepS x (.block s)
  | assignKey {o k e} : DeepE x k → DepS x (.assign (.mem o k) e)
  | assignVal {t e} : OccE x e → DepS x (.assign t e)
  | compoundT {t e} : OccT x t → DepS x (.compound t e)
  | compoundV {t e} : OccE x e → DepS x (.compound t e)
  | update {t} : OccT x t → DepS x (.update t)
  | destrT {ps t e} : (t, e) ∈ ps → OccT x t → DepS x (.destr ps)
  | destrV {ps t e} : (t, e) ∈ ps → OccE x e → DepS x (.destr ps)
  | log {k e} : OccE x e → DepS x (.log k e)
  | cond {c a b} : OccC x c → DepS x (.ite c a b)
  | iteT {c a b} : DepS x a → DepS x (.ite c a b)
  | iteF {c a b} : DepS x b → DepS x (.ite c a b)
  | constV {y e b} : OccE x e → DepS x (.constIn y e b)
  | constB {y e b} : x ≠ y → DepS x b → DepS x (.constIn y e b)
  | loop {n b} : DepS x b → DepS x (.loop n b)
  | iife {b} : DepS x b → DepS x (.iife b)
  | fn {b} : DepS x b → DepS x (.fn b)
  | call : DepS x (.call x)

theorem refsIn_false {x : String} : ∀ e : Expr, (x, false) ∈ e.refsIn false ↔ OccE x e
  | .lit _ => ⟨fun h => by simp [Expr.refsIn] at h, fun h => by cases h⟩
  | .var y => by
    simp only [Expr.refsIn, List.mem_singleton, Prod.mk.injEq, and_true]
    exact ⟨fun h => h ▸ .var, fun h => by cases h; rfl⟩
  | .mem o k => by
    simp only [Expr.refsIn, List.mem_cons, Prod.mk.injEq, and_true, refsIn_false k]
    constructor
    · rintro (rfl | h)
      · exact .memObj
      · exact .memKey h
    · intro h; cases h
      · exact Or.inl rfl
      · rename_i h; exact Or.inr h
  | .prop _ => by
    simp only [Expr.refsIn, List.mem_singleton, Prod.mk.injEq, and_true]
    exact ⟨.prop, fun h => by cases h; assumption⟩
  | .rest _ => by
    simp only [Expr.refsIn, List.mem_singleton, Prod.mk.injEq, and_true]
    exact ⟨.rest, fun h => by cases h; assumption⟩
  | .add a b => by
    simp only [Expr.refsIn, List.mem_append, refsIn_false a, refsIn_false b]
    constructor
    · rintro (h | h)
      · exact .addL h
      · exact .addR h
    · intro h; cases h
      · rename_i h; exact Or.inl h
      · rename_i h; exact Or.inr h
  | .call y => by
    simp only [Expr.refsIn, List.mem_singleton, Prod.mk.injEq, and_true]
    exact ⟨fun h => h ▸ .call, fun h => by cases h; rfl⟩

theorem refsIn_true {x : String} : ∀ e : Expr, (x, false) ∈ e.refsIn true ↔ DeepE x e
  | .lit _ => ⟨fun h => by simp [Expr.refsIn] at h, fun h => by cases h⟩
  | .var y => ⟨fun h => by simp [Expr.refsIn] at h, fun h => by cases h⟩
  | .mem o k => by
    simp only [Expr.refsIn, List.mem_cons, Prod.mk.injEq, refsIn_true k]
    constructor
    · rintro (h | h)
      · exact absurd h.2 (by decide)
      · exact .memKey h
    · intro h; cases h; rename_i h; exact Or.inr h
  | .prop _ => ⟨fun h => by simp [Expr.refsIn] at h, fun h => by cases h⟩
  | .rest _ => ⟨fun h => by simp [Expr.refsIn] at h, fun h => by cases h⟩
  | .add a b => by
    simp only [Expr.refsIn, List.mem_append, refsIn_false a, refsIn_false b]
    constructor
    · rintro (h | h)
      · exact .addL h
      · exact .addR h
    · intro h; cases h
      · rename_i h; exact Or.inl h
      · rename_i h; exact Or.inr h
  | .call y => by
    simp only [Expr.refsIn, List.mem_singleton, Prod.mk.injEq, and_true]
    exact ⟨fun h => h ▸ .call, fun h => by cases h; rfl⟩

theorem refsT_false {x : String} : ∀ t : Tgt, (x, false) ∈ t.refs false ↔ OccT x t
  | .id y => by
    simp only [Tgt.refs, List.mem_singleton, Prod.mk.injEq, and_true]
    exact ⟨fun h => h ▸ .id, fun h => by cases h; rfl⟩
  | .mem o k => by
    simp only [Tgt.refs, List.mem_cons, Prod.mk.injEq, and_true, refsIn_false k]
    constructor
    · rintro (rfl | h)
      · exact .memObj
      · exact .memKey h
    · intro h; cases h
      · exact Or.inl rfl
      · rename_i h; exact Or.inr h

theorem refsT_true {x : String} : ∀ t : Tgt, (x, false) ∈ t.refs true ↔ ∃ o k, t = .mem o k ∧ DeepE x k
  | .id y => by simp [Tgt.refs]
  | .mem o k => by
    simp only [Tgt.refs, List.mem_cons, Prod.mk.injEq, refsIn_true k]
    constructor
    · rintro (h | h)
      · exact absurd h.2 (by decide)
      · exact ⟨o, k, rfl, h⟩
    · rintro ⟨_, _, h, h'⟩; cases h; exact Or.inr h'

theorem refsC {x : String} : ∀ c : Cond, (x, false) ∈ c.refs ↔ OccC x c
  | .truthy e => by
    simp only [Cond.refs, Expr.refs, refsIn_false]
    exact ⟨.truthy, fun h => by cases h; assumption⟩
  | .lt a b => by
    simp only [Cond.refs, Expr.refs, List.mem_append, refsIn_false]
    constructor
    · rintro (h | h)
      · exact .ltL h
      · exact .ltR h
    · intro h; cases h
      · rename_i h; exact Or.inl h
      · rename_i h; exact Or.inr h

/-- The references that are not excluded are those of `DepS`. -/
theorem refsS {x : String} : ∀ s : Stmt, (x, false) ∈ s.refs ↔ DepS x s
  | .skip => ⟨fun h => by simp [Stmt.refs] at h, fun h => by cases h⟩
  | .brk => ⟨fun h => by simp [Stmt.refs] at h, fun h => by cases h⟩
  | .brkS => ⟨fun h => by simp [Stmt.refs] at h, fun h => by cases h⟩
  | .seq a b => by
    simp only [Stmt.refs, List.mem_append, refsS a, refsS b]
    constructor
    · rintro (h | h)
      · exact .seqL h
      · exact .seqR h
    · intro h; cases h
      · rename_i h; exact Or.inl h
      · rename_i h; exact Or.inr h
  | .block s => by
    simp only [Stmt.refs, refsS s]
    exact ⟨.block, fun h => by cases h; assumption⟩
  | .assign t e => by
    simp only [Stmt.refs, List.mem_append, refsT_true, Expr.refs, refsIn_false]
    constructor
    · rintro (⟨o, k, rfl, h⟩ | h)
      · exact .assignKey h
      · exact .assignVal h
    · intro h; cases h
      · rename_i h; exact Or.inl ⟨_, _, rfl, h⟩
      · rename_i h; exact Or.inr h
  | .compound t e => by
    simp only [Stmt.refs, List.mem_append, refsT_false, Expr.refs, refsIn_false]
    constructor
    · rintro (h | h)
      · exact .compoundT h
      · exact .compoundV h
    · intro h; cases h
      · rename_i h; exact Or.inl h
      · rename_i h; exact Or.inr h
  | .update t => by
    simp only [Stmt.refs, refsT_false]
    exact ⟨.update, fun h => by cases h; assumption⟩
  | .destr ps => by
    simp only [Stmt.refs, List.mem_append, List.mem_flatMap, refsT_false, Expr.refs, refsIn_false]
    constructor
    · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
      · exact .destrT hp h
      · exact .destrV hp h
    · intro h; cases h
      · rename_i h hp; exact Or.inl ⟨_, hp, h⟩
      · rename_i h hp; exact Or.inr ⟨_, hp, h⟩
  | .log k e => by
    simp only [Stmt.refs, Expr.refs, refsIn_false]
    exact ⟨.log, fun h => by cases h; assumption⟩
  | .ite c a b => by
    simp only [Stmt.refs, List.mem_append, refsC, refsS a, refsS b]
    constructor
    · rintro ((h | h) | h)
      · exact .cond h
      · exact .iteT h
      · exact .iteF h
    · intro h; cases h
      · rename_i h; exact Or.inl (Or.inl h)
      · rename_i h; exact Or.inl (Or.inr h)
      · rename_i h; exact Or.inr h
  | .constIn y e b => by
    simp only [Stmt.refs, List.mem_append, List.mem_filter, Expr.refs, refsIn_false, refsS b,
      bne_iff_ne, ne_eq]
    constructor
    · rintro (h | ⟨h, hne⟩)
      · exact .constV h
      · exact .constB hne h
    · intro h; cases h
      · rename_i h; exact Or.inl h
      · rename_i hne h; exact Or.inr ⟨h, hne⟩
  | .loop n b => by
    simp only [Stmt.refs, refsS b]
    exact ⟨.loop, fun h => by cases h; assumption⟩
  | .iife b => by
    simp only [Stmt.refs, refsS b]
    exact ⟨.iife, fun h => by cases h; assumption⟩
  | .fn b => by
    simp only [Stmt.refs, refsS b]
    exact ⟨.fn, fun h => by cases h; assumption⟩
  | .call y => by
    simp only [Stmt.refs, List.mem_singleton, Prod.mk.injEq, and_true]
    exact ⟨fun h => h ▸ .call, fun h => by cases h; rfl⟩

theorem mem_dedup' {x : String} : ∀ l : List String, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | a :: t => by
    simp only [dedup, List.mem_cons, List.mem_filter, mem_dedup' t, bne_iff_ne, ne_eq]
    by_cases h : x = a <;> simp [h]

/-- **The dependencies of a reactive statement** (legacy.reactive.dependencies,
    sec-legacy-reactive-dependencies). A name is a dependency exactly when it resolves to a binding
    of the component and has a reference in the statement other than as the target of `=` (`DepS`):
    references in functions defined in the statement count, those in a function that is only called
    do not. -/
theorem mem_deps_iff (id : Nat) (known : String → Bool) (s : Stmt) (x : String) :
    x ∈ (stmtOf id known s.reactiveRefs).deps ↔ known x = true ∧ DepS x s := by
  simp only [stmtOf, Stmt.reactiveRefs, List.mem_filter, mem_dedup', List.mem_map, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, ← refsS]
  constructor
  · rintro ⟨⟨p, ⟨_, hk⟩, rfl⟩, q, hq, hqe, hqf⟩
    refine ⟨hk, ?_⟩
    rw [← hqe, ← hqf]; exact hq
  · rintro ⟨hk, h⟩
    exact ⟨⟨(x, false), ⟨h, hk⟩, rfl⟩, (x, false), h, rfl, rfl⟩

/-- State that a statement reads only inside a function that is defined elsewhere is not a
    dependency (legacy.reactive.dependencies): `$: console.log(k, g());` depends on `g` only,
    whatever the function `g` reads. -/
theorem called_function_reads (id : Nat) (known : String → Bool) (k : Nat) (g x : String)
    (h : x ∈ (stmtOf id known (Stmt.log k (.call g)).reactiveRefs).deps) : x = g := by
  rw [mem_deps_iff] at h
  cases h.2; rename_i h; cases h; rfl

/-- The target of `=` and the key reached from it are not dependencies
    (legacy.reactive.dependencies): `$: o[k] = v;` with a number `v` has none. -/
theorem assign_target_reads (id : Nat) (known : String → Bool) (o k : String) (v : Int) :
    (stmtOf id known (Stmt.assign (.mem o (.var k)) (.lit v)).reactiveRefs).deps = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x h
  rw [mem_deps_iff] at h
  cases h.2 with
  | assignKey h => cases h
  | assignVal h => cases h

/-! ## The order of the dependencies -/

/-- `x` occurs in `l` before every occurrence of `y`. -/
def FirstBefore {α : Type} (x y : α) (l : List α) : Prop := ∃ A B, l = A ++ x :: B ∧ y ∉ A ∧ y ≠ x

theorem FirstBefore.filter {α : Type} {x y : α} {l : List α} (h : FirstBefore x y l) (p : α → Bool)
    (hp : p x = true) : FirstBefore x y (l.filter p) := by
  obtain ⟨A, B, rfl, hA, hne⟩ := h
  refine ⟨A.filter p, B.filter p, by simp [hp], ?_, hne⟩
  intro h; exact hA (List.mem_filter.mp h).1

theorem FirstBefore.dedup {x y : String} : ∀ {l : List String}, FirstBefore x y l →
    FirstBefore x y (SvelteLegacy.dedup l)
  | [], ⟨A, B, h, _, _⟩ => by simp at h
  | a :: t, ⟨A, B, h, hA, hne⟩ => by
    by_cases hax : a = x
    · subst hax
      exact ⟨[], (SvelteLegacy.dedup t).filter (· != a), rfl, by simp, hne⟩
    · cases A with
      | nil => simp at h; exact absurd h.1 hax
      | cons a' A =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        have hya : y ≠ a := fun e => hA (e ▸ List.mem_cons_self)
        have ih := FirstBefore.dedup (l := t) ⟨A, B, h, fun e => hA (List.mem_cons_of_mem _ e), hne⟩
        obtain ⟨A', B', h', hA', _⟩ := ih.filter (· != a) (by simp [Ne.symm hax])
        refine ⟨a :: A', B', ?_, ?_, hne⟩
        · simp only [SvelteLegacy.dedup, h', List.cons_append]
        · intro e
          rcases List.mem_cons.mp e with e | e
          · exact hya e
          · exact hA' e

/-- **The order of the dependencies** (legacy.reactive.dependency-order,
    sec-legacy-reactive-dependencies). Of two dependencies of a statement, the one that is
    referenced first in the statement comes first, whether that first reference is excluded or
    not. -/
theorem deps_order (id : Nat) (known : String → Bool) (s : Stmt) (x y : String)
    (hx : x ∈ (stmtOf id known s.reactiveRefs).deps)
    (h : FirstBefore x y (s.refs.map Prod.fst)) :
    FirstBefore x y (stmtOf id known s.reactiveRefs).deps := by
  have hk := ((mem_deps_iff id known s x).mp hx).1
  have h1 : FirstBefore x y ((s.refs.filter fun p => known p.1).map Prod.fst) := by
    have := h.filter known hk
    rwa [List.filter_map] at this
  simp only [stmtOf, Stmt.reactiveRefs, List.mem_filter] at hx ⊢
  exact h1.dedup.filter _ hx.2

/-! ## The order of the prerequisites -/

/-- `Via stmts s t2 t`: `t` is `t2`, or `t2` is a transitive prerequisite of `t` through statements
    other than `s` (step 5.b of sec-orderreactivestatements): visiting `t` places `t2`, whether or
    not `s` is visited. -/
inductive Via (stmts : List RStmt) (s t2 : RStmt) : RStmt → Prop where
  | here : Via stmts s t2 t2
  | step {t u : RStmt} : t ≠ s → Prereq stmts t u → Via stmts s t2 u → Via stmts s t2 t

/-- `t1` is placed before `t2`. -/
def Before (t1 t2 : RStmt) (o : List RStmt) : Prop := ∃ A B C, o = A ++ t1 :: B ++ t2 :: C

/-- If `t2` is placed, `t1` is placed before it. -/
def Guarded (t1 t2 : RStmt) (acc : List RStmt) : Prop := t2 ∈ acc → Before t1 t2 acc

theorem Guarded.append {t1 t2 : RStmt} {acc : List RStmt} (h : Guarded t1 t2 acc) (h1 : t1 ∈ acc)
    (l : List RStmt) : Guarded t1 t2 (acc ++ l) := by
  intro h2
  by_cases ha : t2 ∈ acc
  · obtain ⟨A, B, C, rfl⟩ := h ha
    exact ⟨A, B, C ++ l, by simp⟩
  · have hl : t2 ∈ l := by
      rcases List.mem_append.mp h2 with h | h
      · exact absurd h ha
      · exact h
    obtain ⟨A, B, rfl⟩ := List.append_of_mem h1
    obtain ⟨C, D, rfl⟩ := List.append_of_mem hl
    exact ⟨A, B ++ C, D, by simp⟩

theorem Guarded.snoc {t1 t2 : RStmt} {acc : List RStmt} (h : Guarded t1 t2 acc) {r : RStmt}
    (hr : r ≠ t2) : Guarded t1 t2 (acc ++ [r]) := by
  intro h2
  have ha : t2 ∈ acc := by
    rcases List.mem_append.mp h2 with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h).symm hr
  obtain ⟨A, B, C, rfl⟩ := h ha
  exact ⟨A, B, C ++ [r], by simp⟩

theorem foldlM_append_some {α β : Type} (f : β → α → Option β) (L1 L2 : List α) (b c : β)
    (h : (L1 ++ L2).foldlM f b = some c) :
    ∃ m, L1.foldlM f b = some m ∧ L2.foldlM f m = some c := by
  rw [List.foldlM_append] at h
  cases h1 : L1.foldlM f b with
  | none => rw [h1] at h; cases h
  | some m => rw [h1] at h; exact ⟨m, rfl, h⟩

section
variable {stmts : List RStmt}

/-- A fold of visits only appends, and places what it visits. -/
theorem visits_append (hnc : ¬ Cycle (edges stmts)) (n : Nat) (L : List RStmt) (acc acc' : List RStmt)
    (hL : ∀ r ∈ L, r ∈ stmts) (hg : Good stmts acc)
    (h : L.foldlM (fun acc r => visit stmts n r acc) acc = some acc') :
    Good stmts acc' ∧ (∃ l, acc' = acc ++ l) ∧ ∀ r ∈ L, r ∈ acc' := by
  obtain ⟨a, b, c, _⟩ := outer_spec hnc n L acc acc' hL hg h
  exact ⟨a, b, c⟩

theorem visits_guarded {s t1 t2 : RStmt} (n : Nat)
    (ih : ∀ t acc acc', t ∈ stmts → Good stmts acc → ¬ Via stmts s t2 t → Guarded t1 t2 acc →
      visit stmts n t acc = some acc' → Good stmts acc' ∧ Guarded t1 t2 acc') :
    ∀ (L : List RStmt) (acc acc' : List RStmt), (∀ t ∈ L, t ∈ stmts ∧ ¬ Via stmts s t2 t) →
      Good stmts acc → Guarded t1 t2 acc →
      L.foldlM (fun acc r => visit stmts n r acc) acc = some acc' →
      Good stmts acc' ∧ Guarded t1 t2 acc'
  | [], acc, acc', _, hg, h, he => by
    simp only [List.foldlM_nil] at he; cases he; exact ⟨hg, h⟩
  | t :: L, acc, acc', hL, hg, h, he => by
    rw [List.foldlM_cons] at he
    cases h1 : visit stmts n t acc with
    | none => rw [h1] at he; cases he
    | some m =>
      rw [h1] at he
      obtain ⟨hg', h'⟩ := ih t acc m (hL t List.mem_cons_self).1 hg (hL t List.mem_cons_self).2 h h1
      exact visits_guarded n ih L m acc' (fun u hu => hL u (List.mem_cons_of_mem _ hu)) hg' h' he

/-- The visit of `s`, and of every statement that places `t2` only through `s`, places `t1` before
    `t2`. -/
theorem visit_guarded (hnc : ¬ Cycle (edges stmts)) {s t1 t2 : RStmt} {P Q : List RStmt}
    (hs2 : s ≠ t2) (hpre : prereqs stmts s = P ++ t1 :: Q)
    (hP : ∀ t ∈ P ++ [t1], ¬ Via stmts s t2 t) :
    ∀ (n : Nat) (t : RStmt) (acc acc' : List RStmt), t ∈ stmts → Good stmts acc →
      ¬ Via stmts s t2 t → Guarded t1 t2 acc → visit stmts n t acc = some acc' →
      Good stmts acc' ∧ Guarded t1 t2 acc' := by
  intro n
  induction n with
  | zero => intro t acc acc' _ _ _ _ h; simp [visit] at h
  | succ n ih =>
    intro t acc acc' ht hg hv hgu h
    have hgood := (visit_spec hnc (n + 1) t acc acc' hg ht h).1
    refine ⟨hgood, ?_⟩
    unfold visit at h
    split at h
    · cases h; exact hgu
    · split at h
      · rename_i m hm
        cases h
        have htt : t ≠ t2 := fun e => hv (e ▸ .here)
        by_cases hts : t = s
        · subst hts
          rw [hpre, show P ++ t1 :: Q = (P ++ [t1]) ++ Q by simp] at hm
          have hall : ∀ u ∈ (P ++ [t1]) ++ Q, u ∈ stmts := by
            intro u hu
            rw [show (P ++ [t1]) ++ Q = prereqs stmts t by rw [hpre]; simp, mem_prereqs] at hu
            exact hu.choose_spec.2.2.1
          obtain ⟨m1, h1, h2⟩ := foldlM_append_some _ _ _ _ _ hm
          obtain ⟨hg1, hgu1⟩ := visits_guarded n ih (P ++ [t1]) acc m1
            (fun u hu => ⟨hall u (List.mem_append_left _ hu), hP u hu⟩) hg hgu h1
          obtain ⟨_, _, hin⟩ := visits_append hnc n _ _ _
            (fun u hu => hall u (List.mem_append_left _ hu)) hg h1
          have ht1 : t1 ∈ m1 := hin t1 (by simp)
          obtain ⟨_, ⟨l, rfl⟩, _⟩ := visits_append hnc n _ _ _
            (fun u hu => hall u (List.mem_append_right _ hu)) hg1 h2
          have := hgu1.append ht1 (l ++ [t])
          simpa using this
        · refine Guarded.snoc (visits_guarded n ih _ acc m ?_ hg hgu hm).2 htt
          intro u hu
          rw [mem_prereqs] at hu
          exact ⟨hu.choose_spec.2.2.1, fun h => hv (.step hts hu h)⟩
      · cases h

/-- **The order of the statements that assign the dependencies** (legacy.reactive.dependency-order,
    step 5.b of sec-orderreactivestatements). Let `s` depend on `d1` before `d2`, let `t1` assign
    `d1` and `t2` assign `d2`. Then `t1` is placed before `t2`, unless `t2` is placed for another
    reason: no statement before `s` in source order, and no statement that assigns `d1` or a
    dependency of `s` before `d1`, needs `t2` without `s` (`Via`). -/
theorem dependency_order {o X Y D E : List RStmt} {deps1 deps2 : List String} {s t1 t2 : RStmt}
    {d1 d2 : String}
    (h : orderReactiveStatements stmts = .ok o) (hs : stmts = X ++ s :: Y)
    (hd : s.pdeps = deps1 ++ d1 :: deps2) (hd2 : d2 ∈ deps2)
    (ht1 : stmts.filter (fun t => t.assigns.contains d1) = D ++ t1 :: E)
    (ht2 : t2 ∈ stmts) (ha2 : d2 ∈ t2.assigns)
    (hX : ∀ t ∈ X, ¬ Via stmts s t2 t)
    (hP : ∀ t ∈ stmts, ∀ d ∈ deps1 ++ [d1], d ∈ t.assigns → ¬ Via stmts s t2 t) :
    Before t1 t2 o := by
  obtain ⟨hnc, hf⟩ := order_ok_spec h
  have hd2s : d2 ∈ s.pdeps := by rw [hd]; simp [hd2]
  have hs2 : s ≠ t2 := fun e => (mem_pdeps.mp hd2s).2 (e ▸ ha2)
  have hpre : prereqs stmts s =
      ((deps1.flatMap fun d => stmts.filter fun s => s.assigns.contains d) ++ D) ++ t1 ::
        (E ++ deps2.flatMap fun d => stmts.filter fun s => s.assigns.contains d) := by
    unfold prereqs
    rw [hd, List.flatMap_append, List.flatMap_cons, ht1]; simp
  have hP' : ∀ t ∈ ((deps1.flatMap fun d => stmts.filter fun s => s.assigns.contains d) ++ D) ++ [t1],
      ¬ Via stmts s t2 t := by
    intro t ht
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.contains_iff_mem,
      List.mem_singleton] at ht
    have hD : ∀ t, t ∈ D ∨ t = t1 → t ∈ stmts ∧ d1 ∈ t.assigns := by
      intro t ht
      have : t ∈ stmts.filter fun t => t.assigns.contains d1 := by
        rw [ht1]; rcases ht with h | h <;> simp [h]
      simpa using this
    rcases ht with (⟨d, hd, ht, hda⟩ | ht) | ht
    · exact hP t ht d (by simp [hd]) hda
    · obtain ⟨a, b⟩ := hD t (Or.inl ht); exact hP t a d1 (by simp) b
    · obtain ⟨a, b⟩ := hD t (Or.inr ht); exact hP t a d1 (by simp) b
  have hvis := visit_guarded (stmts := stmts) hnc hs2 hpre hP'
  have hin : ∀ {l r : List RStmt}, stmts = l ++ r → (∀ u ∈ l, u ∈ stmts) ∧ ∀ u ∈ r, u ∈ stmts :=
    fun e => ⟨fun u hu => by rw [e]; exact List.mem_append_left _ hu,
      fun u hu => by rw [e]; exact List.mem_append_right _ hu⟩
  have hs' : stmts = (X ++ [s]) ++ Y := by rw [hs]; simp
  have hfold : (X ++ s :: Y).foldlM (fun acc r => visit stmts (reactiveFuel stmts) r acc) [] = some o := by
    rw [← hs]; exact hf
  obtain ⟨m1, h1, h2⟩ := foldlM_append_some _ _ _ _ _ hfold
  obtain ⟨hg1, hgu1⟩ := visits_guarded (stmts := stmts) (s := s) (t1 := t1) (t2 := t2) _ (hvis _) X [] m1
    (fun t ht => ⟨(hin hs).1 t ht, hX t ht⟩) Good.nil (fun h => by simp at h) h1
  rw [List.foldlM_cons] at h2
  cases h3 : visit stmts (reactiveFuel stmts) s m1 with
  | none => rw [h3] at h2; cases h2
  | some m2 =>
    rw [h3] at h2
    have hsin : s ∈ stmts := (hin hs).2 s List.mem_cons_self
    have hvs : ¬ Via stmts s t2 s := by
      intro hv; cases hv with
      | here => exact hs2 rfl
      | step hne _ _ => exact hne rfl
    obtain ⟨hg2, hgu2⟩ := hvis _ s m1 m2 hsin hg1 hvs hgu1 h3
    have hsm : s ∈ m2 := (visit_spec hnc _ s m1 m2 hg1 hsin h3).2.2.1
    have ht1m : t1 ∈ m2 := by
      refine hg2.closed s hsm t1 ?_
      rw [← mem_prereqs, hpre]; simp
    obtain ⟨_, ⟨l, rfl⟩, _⟩ := visits_append hnc _ Y m2 o
      (fun u hu => (hin hs').2 u hu) hg2 h2
    exact hgu2.append ht1m l ((order_perm h).2 t2 |>.mpr ht2)

end

/-- **The dependency order of a component** (legacy.reactive.dependency-order). In a component that
    the compiler accepts, let the reactive statement `s` with the body `b` reference `d1` before
    `d2`, excluded references included, where both are dependencies that it does not assign; let
    `t1` be a statement that assigns `d1` and `t2` one that assigns `d2`. Unless `t2` is needed for
    another reason, `t1` runs before `t2`. -/
theorem component_dependency_order (app : App) (i : Nat) (hok : ∃ o, orderReactiveStatements (app.rstmts i) = .ok o)
    {X Y : List RStmt} {k : Nat} {b : Stmt} {t1 t2 : RStmt} {d1 d2 : String}
    (hs : app.rstmts i = X ++ stmtOf k (app.known i) b.reactiveRefs :: Y)
    (h1 : app.known i d1 = true ∧ DepS d1 b ∧ d1 ∉ b.targets)
    (h2 : app.known i d2 = true ∧ DepS d2 b ∧ d2 ∉ b.targets)
    (hbefore : FirstBefore d1 d2 (b.refs.map Prod.fst))
    (ht1 : t1 ∈ app.rstmts i) (ha1 : d1 ∈ t1.assigns) (ht2 : t2 ∈ app.rstmts i) (ha2 : d2 ∈ t2.assigns)
    (hX : ∀ t ∈ X, ¬ Via (app.rstmts i) (stmtOf k (app.known i) b.reactiveRefs) t2 t)
    (hP : ∀ t ∈ app.rstmts i, ∀ d ∈ (stmtOf k (app.known i) b.reactiveRefs).pdeps,
      ¬ FirstBefore d1 d (stmtOf k (app.known i) b.reactiveRefs).pdeps → d ∈ t.assigns →
      ¬ Via (app.rstmts i) (stmtOf k (app.known i) b.reactiveRefs) t2 t) :
    Before t1 t2 (app.order i) := by
  obtain ⟨o, ho⟩ := hok
  have hord : app.order i = o := by unfold App.order; rw [ho]
  rw [hord]
  generalize hsd : stmtOf k (app.known i) b.reactiveRefs = s at *
  have ha : ∀ d, d ∈ s.assigns ↔ d ∈ b.targets := by
    intro d; rw [← hsd]; exact mem_dedup' _
  have hd1 : d1 ∈ s.deps := by rw [← hsd]; exact (mem_deps_iff _ _ _ _).mpr ⟨h1.1, h1.2.1⟩
  have hd2 : d2 ∈ s.deps := by rw [← hsd]; exact (mem_deps_iff _ _ _ _).mpr ⟨h2.1, h2.2.1⟩
  have hfb : FirstBefore d1 d2 s.pdeps := by
    have := deps_order k (app.known i) b d1 d2 (by rw [hsd]; exact hd1) hbefore
    rw [hsd] at this
    exact this.filter _ (by simp [ha, h1.2.2])
  have hp2 : d2 ∈ s.pdeps := mem_pdeps.mpr ⟨hd2, fun h => h2.2.2 ((ha _).mp h)⟩
  have hfb' := hfb
  obtain ⟨A, B, hAB, hA, hne⟩ := hfb
  -- take the first occurrence of d1
  have hnd : s.pdeps.Nodup := by
    rw [← hsd]
    refine List.Nodup.sublist List.filter_sublist (List.Nodup.sublist List.filter_sublist ?_)
    clear hP hX ht1 ht2 hs hbefore ho hord hsd
    generalize (List.filter (fun p => app.known i p.fst) b.reactiveRefs.refs).map Prod.fst = l
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      refine List.nodup_cons.mpr ⟨by simp, ih.sublist List.filter_sublist⟩
  have hB2 : d2 ∈ B := by
    rw [hAB] at hp2
    rcases List.mem_append.mp hp2 with h | h
    · exact absurd h hA
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h hne
      · exact h
  have hmem : t1 ∈ (app.rstmts i).filter fun t => t.assigns.contains d1 := by simp [ht1, ha1]
  obtain ⟨D, E, hDE⟩ := List.append_of_mem hmem
  refine dependency_order ho hs hAB hB2 hDE ht2 ha2 hX ?_
  intro t ht d hd hda
  refine hP t ht d (by rw [hAB]; simp only [List.mem_append, List.mem_singleton] at hd; rcases hd with h | h <;> simp [h]) ?_ hda
  rintro ⟨A', B', hAB', hA', hne'⟩
  rw [hAB] at hAB' hnd
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | hd
  · -- d is before d1 in a list without repetitions
    have hd1A : d1 ∉ A := fun h => (List.nodup_append.mp hnd).2.2 d1 h d1 List.mem_cons_self rfl
    have : A = A' := by
      have key : ∀ (A A' B B' : List String), A ++ d1 :: B = A' ++ d1 :: B' → d1 ∉ A →
          (A' ++ d1 :: B').Nodup → A = A' := by
        intro A
        induction A with
        | nil =>
          intro A' B B' h _ hn
          cases A' with
          | nil => rfl
          | cons a A' =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h hn
            obtain ⟨rfl, _⟩ := h
            exact absurd (List.mem_append_right _ List.mem_cons_self) (List.nodup_cons.mp hn).1
        | cons a A ih =>
          intro A' B B' h ha hn
          cases A' with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            exact absurd (h.1 ▸ List.mem_cons_self) ha
          | cons a' A' =>
            simp only [List.cons_append, List.cons.injEq] at h hn
            obtain ⟨rfl, h⟩ := h
            rw [ih A' B B' h (fun h => ha (List.mem_cons_of_mem _ h)) (List.nodup_cons.mp hn).2]
      exact key A A' B B' hAB' hd1A (hAB' ▸ hnd)
    exact hA' (this ▸ hd)
  · exact hne' hd

/-! ## Implicit declarations -/

/-- The body of a reactive statement is an assignment expression, with any assignment operator, whose
    left-hand side is, or contains as an element of its pattern, the identifier `x`
    (sec-legacy-reactive-implicit). -/
inductive LhsOf (x : String) : Stmt → Prop where
  | assign {e} : LhsOf x (.assign (.id x) e)
  | compound {e} : LhsOf x (.compound (.id x) e)
  | destr {ps e} : (.id x, e) ∈ ps → LhsOf x (.destr ps)

theorem mem_assigned {x : String} : ∀ t : Tgt, x ∈ t.assigned ↔ t = .id x
  | .id y => by simp only [Tgt.assigned, List.mem_singleton, Tgt.id.injEq]; exact eq_comm
  | .mem o k => by simp [Tgt.assigned]

theorem mem_lhs {x : String} (s : Stmt) : x ∈ s.lhs ↔ LhsOf x s := by
  cases s with
  | assign t e =>
    simp only [Stmt.lhs, mem_assigned]
    exact ⟨fun h => h ▸ .assign, fun h => by cases h; rfl⟩
  | compound t e =>
    simp only [Stmt.lhs, mem_assigned]
    exact ⟨fun h => h ▸ .compound, fun h => by cases h; rfl⟩
  | destr ps =>
    simp only [Stmt.lhs, List.mem_flatMap, mem_assigned]
    constructor
    · rintro ⟨⟨t, e⟩, hp, rfl⟩; exact .destr hp
    · intro h; cases h; rename_i e hp; exact ⟨_, hp, rfl⟩
  | _ => exact ⟨fun h => by simp [Stmt.lhs] at h, fun h => by cases h⟩

theorem mem_bodies {c : Comp} {b : Stmt} : b ∈ c.bodies ↔ (true, b) ∈ c.script := by
  simp only [Comp.bodies, List.mem_filterMap]
  constructor
  · rintro ⟨⟨f, s⟩, hp, h⟩
    cases f <;> simp at h
    subst h; exact hp
  · intro h; exact ⟨_, h, by simp⟩

/-- **Implicit declarations** (legacy.reactive.implicit-declaration, sec-legacy-reactive-implicit).
    A name is implicitly declared exactly when some reactive statement is an assignment expression,
    plain, compound or destructuring, to that identifier (`LhsOf`: a member expression, a block or an
    update expression declares nothing), neither the instance script nor the module script declares
    it, and it does not start with `$`. -/
theorem mem_implicit_iff (c : Comp) (x : String) :
    x ∈ c.implicit ↔
      (∃ b, (true, b) ∈ c.script ∧ LhsOf x b) ∧ c.declared x = false ∧ x.startsWith "$" = false := by
  unfold Comp.implicit implicitDeclarations
  rw [mem_dedup']
  simp only [List.mem_filter, List.mem_flatMap, mem_bodies, mem_lhs, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩

/-- An implicitly declared name is not a prop. -/
theorem implicit_not_prop (c : Comp) (x : String) (h : x ∈ c.implicit) : c.isProp x = false := by
  have h := ((mem_implicit_iff c x).mp h).2.1
  unfold Comp.declared at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq] at h
  unfold Comp.isProp
  simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and, Bool.not_eq_true]
  intro d hd he
  exact absurd he (h.1.1.1 d hd)

/-- An implicitly declared name is not a binding of the module script. -/
theorem implicit_not_module (c : Comp) (x : String) (h : x ∈ c.implicit) :
    c.isModule x = false ∧ c.module.lookup x = none := by
  have h := ((mem_implicit_iff c x).mp h).2.1
  unfold Comp.declared at h
  simp only [Bool.or_eq_false_iff] at h
  refine ⟨by unfold Comp.isModule; simp [h.2], ?_⟩
  have h := h.2
  generalize c.module = l at h
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    have hne : (x == a1) = false := by simpa using Ne.symm h.1
    simp only [List.lookup_cons, hne]
    exact ih h.2

/-- An implicitly declared binding is a source of the instance, and it is undefined when the
    instance is created (sec-legacy-reactive-implicit). -/
theorem implicit_source (app : App) (i : Nat) (x : String) (h : x ∈ (app.comp i).implicit) :
    app.loc i x = .own i x ∧ app.init (app.loc i x) = .sc .undef ∧ app.known i x = true := by
  have hs : isStore x = false := ((mem_implicit_iff _ x).mp h).2.2
  have hd := ((mem_implicit_iff _ x).mp h).2.1
  have hp := implicit_not_prop _ x h
  have hloc : app.loc i x = .own i x := by
    cases i <;> simp [App.loc, hs, hp]
  refine ⟨hloc, ?_, by unfold App.known; simp [h]⟩
  rw [hloc]
  unfold App.init
  have : (app.comp i).decls.find? (·.name == x) = none := by
    unfold Comp.declared at hd
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at hd
    rw [List.find?_eq_none]
    exact hd.1.1.1
  simp only [this, (implicit_not_module _ x h).2, Option.getD_none]

/-- Other statements of the component that reference an implicitly declared binding depend on it
    (legacy.reactive.implicit-declaration: "reactive bindings ... usable in the template and in other
    statements"). -/
theorem implicit_dependency (app : App) (i k : Nat) (x : String) (h : x ∈ (app.comp i).implicit)
    (s : Stmt) (hs : DepS x s) (hne : x ≠ "$$props" ∧ x ≠ "$$restProps") :
    .own i x ∈ app.reads i (stmtOf k (app.known i) s.reactiveRefs) := by
  obtain ⟨hl, _, hk⟩ := implicit_source app i x h
  unfold App.reads
  rw [List.mem_flatMap]
  refine ⟨x, (mem_deps_iff _ _ _ _).mpr ⟨hk, hs⟩, ?_⟩
  unfold App.srcs
  simp [hne.1, hne.2, hl, (implicit_not_module _ x h).1]

end SvelteLegacy.Pkg91AnnexBLegacy06
