/-
  Annex D.1, package 05-derived-effects-02: update expressions on deriveds during server rendering
  (`derived.override.update` with `derived.server`, `derived.server.memo`, `derived.server.error` and
  `derived.server.override`).

  On the server nothing is tracked: a derived is its function, the value memoized by its first evaluation (during
  the render of a component), and the value assigned to it, if any. State is held in ordinary variables. The function
  of a derived is any function of the server state (`fn`), so it may read other deriveds; its own writes and the
  memoization of the deriveds that it reads are not modelled.

  Clause references: sec-derived-runtime-server, sec-derived-override.
-/
import SvelteReactivity.Pkg05DerivedEffects02Writes

namespace SvelteReactivity.Pkg05DerivedEffects02.Server

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02

variable {P : Type}

/-- The server state: the values of the state variables, and for each derived the value of its first evaluation
  (derived.server.memo) and the assigned value (derived.server.override). -/
structure Srv (P : Type) where
  sval : Nat → JV P
  memo : Nat → Option (JV P)
  over : Nat → Option (JV P)

/-- The exception of an operation: the value that the function of a derived threw, or a new TypeError. -/
inductive Exn (P : Type) where
  | user (x : JV P)
  | typeError
  deriving DecidableEq, Repr

/-- A read of derived `d` (derived.server, derived.server.memo, derived.server.error): the assigned value if there is
  one, otherwise the memoized value, otherwise the completion of its function, whose value is memoized if the derived
  was created during a render (`mem d`). -/
def read (fn : Nat → Srv P → Cmp P) (mem : Nat → Bool) (d : Nat) (s : Srv P) : Except (Exn P) (JV P) × Srv P :=
  match s.over d with
  | some v => (.ok v, s)
  | none =>
    match s.memo d with
    | some v => (.ok v, s)
    | none =>
      match fn d s with
      | .ok v => (.ok v, if mem d then { s with memo := fset s.memo d (some v) } else s)
      | .error x => (.error (.user x), s)

/-- An assignment to derived `d` (derived.server.override). -/
def assign (d : Nat) (v : JV P) (s : Srv P) : Srv P := { s with over := fset s.over d (some v) }

/-- `++d`, `d++`, `--d` or `d--` on the server (sec-derived-override): Get, the arithmetic of ECMA-262 on the value
  read, and the assignment. -/
def update (N : Ora P) (fn : Nat → Srv P → Cmp P) (mem : Nat → Bool) (d : Nat) (pre inc : Bool) (s : Srv P) :
    Except (Exn P) (JV P) × Srv P :=
  match read fn mem d s with
  | (.error x, s1) => (.error x, s1)
  | (.ok old, s1) =>
    match updateExpr N pre inc old with
    | none => (.error .typeError, s1)
    | some (res, new) => (.ok res, assign d new s1)

/-- A write to a state variable. -/
def write (i : Nat) (v : JV P) (s : Srv P) : Srv P := { s with sval := fset s.sval i v }

/-- An operation of a server history that does not assign derived `d`: a write to a state variable, a read of any
  derived, an assignment to or an update of another derived. -/
inductive Step (N : Ora P) (fn : Nat → Srv P → Cmp P) (mem : Nat → Bool) (d : Nat) : Srv P → Srv P → Prop
  | refl (s : Srv P) : Step N fn mem d s s
  | write {a b : Srv P} (i : Nat) (v : JV P) : Step N fn mem d a b → Step N fn mem d a (Server.write i v b)
  | read {a b : Srv P} (j : Nat) : Step N fn mem d a b → Step N fn mem d a (Server.read fn mem j b).2
  | assign {a b : Srv P} (j : Nat) (v : JV P) : j ≠ d → Step N fn mem d a b → Step N fn mem d a (Server.assign j v b)
  | update {a b : Srv P} (j : Nat) (pre inc : Bool) : j ≠ d → Step N fn mem d a b →
      Step N fn mem d a (Server.update N fn mem j pre inc b).2

theorem read_over (fn : Nat → Srv P → Cmp P) (mem : Nat → Bool) (j : Nat) (s : Srv P) :
    (read fn mem j s).2.over = s.over := by
  unfold read
  split
  · rfl
  · split
    · rfl
    · split
      · split <;> rfl
      · rfl

theorem step_over {N : Ora P} {fn : Nat → Srv P → Cmp P} {mem : Nat → Bool} {d : Nat} {a b : Srv P}
    (h : Step N fn mem d a b) : b.over d = a.over d := by
  induction h with
  | refl => rfl
  | write _ _ _ ih => exact ih
  | read j _ ih => rw [read_over]; exact ih
  | assign j v hj _ ih => simp only [Server.assign]; rw [fset_ne _ _ (Ne.symm hj)]; exact ih
  | @update b j pre inc hj _ ih =>
    have h1 := read_over fn mem j b
    unfold Server.update
    split
    · rename_i h; rw [h] at h1; rw [h1]; exact ih
    · rename_i h; rw [h] at h1
      split
      · rw [h1]; exact ih
      · simp only [Server.assign]; rw [fset_ne _ _ (Ne.symm hj), h1]; exact ih

/-- **Update expressions on a derived on the server** (derived.override.update, derived.server.override). If the read of
  the derived throws, the expression throws the same value and assigns nothing. If ToNumeric throws for the value read,
  it throws a TypeError and assigns nothing. Otherwise, for a Number or a BigInt `p` that ToNumeric gives (a string,
  `undefined` or a Boolean is converted, not concatenated): a postfix expression completes with `p`, a prefix one with
  the new value, `p` plus or minus `1` or `1n` of the same type; and every later read of the derived returns the new
  value, whatever state is written and whatever other deriveds are read or assigned, until it is assigned again. (For a derived
  created outside a render, the effect of a write to the state on the assigned value is implementation-defined,
  sec-derived-runtime-server; the model keeps the value.) -/
theorem server_update [DecidableEq P] (N : Ora P) (fn : Nat → Srv P → Cmp P) (mem : Nat → Bool) (d : Nat) (pre inc : Bool) (s : Srv P) :
    let r := read fn mem d s
    let u := update N fn mem d pre inc s
    match r.1 with
    | .error x => u = (.error x, r.2)
    | .ok old =>
      match N.toNumeric old with
      | none => u = (.error .typeError, r.2)
      | some (.num p) => u.1 = .ok (.prim (if pre then N.addNum p inc else p)) ∧
          ∀ s', Step N fn mem d u.2 s' → (read fn mem d s').1 = .ok (.prim (N.addNum p inc))
      | some (.big p) => u.1 = .ok (.prim (if pre then N.addBig p inc else p)) ∧
          ∀ s', Step N fn mem d u.2 s' → (read fn mem d s').1 = .ok (.prim (N.addBig p inc)) := by
  intro r u
  have key : ∀ (v : JV P) (s1 s' : Srv P), Step N fn mem d (assign d v s1) s' → (read fn mem d s').1 = .ok v := by
    intro v s1 s' h
    have h1 : s'.over d = some v := (step_over h).trans (by simp [assign])
    simp [read, h1]
  have hu : u = update N fn mem d pre inc s := rfl
  unfold update at hu
  have hr : read fn mem d s = r := rfl
  rw [hr] at hu
  obtain ⟨r1, r2⟩ := r
  cases r1 with
  | error x => exact hu
  | ok old =>
    dsimp only at hu ⊢
    cases hn : N.toNumeric old with
    | none => simp only [updateExpr, hn] at hu; exact hu
    | some n =>
      cases n with
      | num p =>
        rw [updateExpr_num N pre inc old p hn] at hu
        rw [hu]
        exact ⟨by cases pre <;> rfl, fun s' h => key _ _ s' h⟩
      | big p =>
        rw [updateExpr_big N pre inc old p hn] at hu
        rw [hu]
        exact ⟨by cases pre <;> rfl, fun s' h => key _ _ s' h⟩

/-- The function of a derived whose code reads state variables only, as a function of the server state. Other
  operations have the completion `undefined`; the programs of the tests do not use them. -/
def stateCode : Code P → Srv P → Cmp P
  | .ret v, _ => .ok v
  | .throw x, _ => .error x
  | .act (.get _ (.src i)) k, s => stateCode (k (.ok (s.sval i))) s
  | .act _ k, s => stateCode (k (.ok .undef)) s
  | .var _ k, s => stateCode (k 0) s

end SvelteReactivity.Pkg05DerivedEffects02.Server
