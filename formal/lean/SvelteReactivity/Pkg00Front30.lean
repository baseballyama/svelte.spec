/-
  Annex D.1, package 00-front-30: what a machine for whole components needs of the values of ECMAScript
  (conformance.runtime.client, conformance.profile.hydration).

  * `Prg` (`StateExtCore.lean`) is a program over the signals. Signal 0 is the memory cell: it holds the world (the heap, and what the
    host functions keep). Before a program reads a signal it can write its world there, and take it back after the read,
    because the evaluation of a derived in between creates objects too.
  * `Says`: what an evaluation does, for the values of the signals: what it reads, with or without a dependency, its result,
    and the world at its end.
  * `Calm`: the program writes nothing but the world, and reads signals that exist.
  * `Vals`: the values as a structure. Equality is a function, never `DecidableEq`. A conversion (to the text of an expression tag, to
    an attribute, to the items of a list) is a program, because it can read state. The result of an evaluation is `Except`.

  Clause references: sec-reactivity-equality, sec-strictequals, sec-get, sec-untrack, sec-updatederived.
-/
import SvelteReactivity.StateExtCore

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt (Prg)

/-! ## Evaluations -/

/-- What an evaluation read: a signal, and whether it is a dependency (`true`, sec-get) or was read in `untrack` (sec-untrack). -/
abbrev Reads := List (Bool × Nat)

/-- The dependencies, in order. -/
def Reads.tracked (rs : Reads) : List Nat := (rs.filter (·.1)).map (·.2)

/-- No evaluation runs at a read. -/
abbrev Still {C : Type} : Nat → C → C → Prop := fun _ => Eq

/-- `Says gr val p c rs a c'`: started with the world `c`, for the values `val` of the signals, the program `p` reads `rs`, gives `a`, and
    leaves the world `c'`. At the read of the signal `s` the world can change by `gr s`: the evaluation of a derived runs in
    between (sec-updatederived). With `Still` for `gr` every derived is up to date already. -/
inductive Says {C α : Type} (gr : Nat → C → C → Prop) (val : Nat → C) : Prg C α → C → Reads → α → C → Prop
  | ret (a : α) (c : C) : Says gr val (.ret a) c [] a c
  | get {s : Nat} {k : C → Prg C α} {c c1 c2 : C} {rs : Reads} {a : α} : s ≠ 0 → gr s c c1 → Says gr val (k (val s)) c1 rs a c2 →
      Says gr val (.get s k) c ((true, s) :: rs) a c2
  | look {s : Nat} {k : C → Prg C α} {c c1 c2 : C} {rs : Reads} {a : α} : s ≠ 0 → gr s c c1 → Says gr val (k (val s)) c1 rs a c2 →
      Says gr val (.peek s k) c ((false, s) :: rs) a c2
  | world {k : C → Prg C α} {c c2 : C} {rs : Reads} {a : α} : Says gr val (k c) c rs a c2 → Says gr val (.peek 0 k) c rs a c2
  | put {k : Prg C α} {v c c2 : C} {rs : Reads} {a : α} : Says gr val k v rs a c2 → Says gr val (.set 0 v k) c rs a c2

/-- **An evaluation depends on nothing but what it records** (sec-get, sec-untrack): if every signal in the record has the same value,
    the evaluation is the same: the same result, the same reads in the same order, the same world. -/
theorem Says.congr {C α : Type} {gr : Nat → C → C → Prop} {val val' : Nat → C} {p : Prg C α} {c c' : C} {rs : Reads} {a : α}
    (h : Says gr val p c rs a c') : (∀ r ∈ rs, val' r.2 = val r.2) → Says gr val' p c rs a c' := by
  induction h with
  | ret a c => exact fun _ => .ret a c
  | get h0 hg _ ih =>
    intro hv
    have := hv _ List.mem_cons_self
    exact .get h0 hg (by rw [this]; exact ih fun r hr => hv r (List.mem_cons_of_mem _ hr))
  | look h0 hg _ ih =>
    intro hv
    have := hv _ List.mem_cons_self
    exact .look h0 hg (by rw [this]; exact ih fun r hr => hv r (List.mem_cons_of_mem _ hr))
  | world _ ih => exact fun hv => .world (ih hv)
  | put _ ih => exact fun hv => .put (ih hv)

/-- When every derived is up to date, there is one result. -/
theorem Says.det {C α : Type} {val : Nat → C} {p : Prg C α} {c c1 c2 : C} {rs1 rs2 : Reads} {a1 a2 : α}
    (h : Says Still val p c rs1 a1 c1) : Says Still val p c rs2 a2 c2 → rs1 = rs2 ∧ a1 = a2 ∧ c1 = c2 := by
  induction h generalizing rs2 a2 c2 with
  | ret a c => intro k; cases k; exact ⟨rfl, rfl, rfl⟩
  | get h0 hg _ ih => intro k; cases k with | get _ hg' k => subst hg hg'; obtain ⟨rfl, rfl, rfl⟩ := ih k; exact ⟨rfl, rfl, rfl⟩
  | look h0 hg _ ih =>
    intro k
    cases k with
    | look _ hg' k => subst hg hg'; obtain ⟨rfl, rfl, rfl⟩ := ih k; exact ⟨rfl, rfl, rfl⟩
    | world k => exact absurd rfl h0
  | world _ ih => intro k; cases k with | look h0 => exact absurd rfl h0 | world k => exact ih k
  | put _ ih => intro k; cases k with | put k => exact ih k

theorem Says.bind {C α β : Type} {gr : Nat → C → C → Prop} {val : Nat → C} {f : α → Prg C β} : ∀ {p : Prg C α} {c c2 : C} {rs : Reads} {b : β},
    Says gr val (p.bind f) c rs b c2 → ∃ rs1 rs2 a c1, Says gr val p c rs1 a c1 ∧ Says gr val (f a) c1 rs2 b c2 ∧ rs = rs1 ++ rs2
  | .ret a, c, _, rs, _, h => ⟨[], rs, a, c, .ret a c, h, rfl⟩
  | .get s k, _, _, _, _, h => by
    cases h with
    | get h0 hg h => obtain ⟨r1, r2, a, c1, h1, h2, rfl⟩ := Says.bind (p := k (val s)) h; exact ⟨_, r2, a, c1, .get h0 hg h1, h2, rfl⟩
  | .peek s k, c, _, _, _, h => by
    cases h with
    | look h0 hg h => obtain ⟨r1, r2, a, c1, h1, h2, rfl⟩ := Says.bind (p := k (val s)) h; exact ⟨_, r2, a, c1, .look h0 hg h1, h2, rfl⟩
    | world h => obtain ⟨r1, r2, a, c1, h1, h2, rfl⟩ := Says.bind (p := k c) h; exact ⟨_, r2, a, c1, .world h1, h2, rfl⟩
  | .set s v k, _, _, _, _, h => by
    cases h with
    | put h => obtain ⟨r1, r2, a, c1, h1, h2, rfl⟩ := Says.bind (p := k) h; exact ⟨_, r2, a, c1, .put h1, h2, rfl⟩

/-- An evaluation followed by another one. -/
theorem Says.seq {C α β : Type} {gr : Nat → C → C → Prop} {val : Nat → C} {f : α → Prg C β} {p : Prg C α} {c c1 : C} {rs : Reads} {a : α}
    (h : Says gr val p c rs a c1) : ∀ {rs2 : Reads} {b : β} {c2 : C}, Says gr val (f a) c1 rs2 b c2 → Says gr val (p.bind f) c (rs ++ rs2) b c2 := by
  induction h with
  | ret a c => exact fun k => k
  | get h0 hg _ ih => exact fun k => .get h0 hg (ih k)
  | look h0 hg _ ih => exact fun k => .look h0 hg (ih k)
  | world _ ih => exact fun k => .world (ih k)
  | put _ ih => exact fun k => .put (ih k)

theorem tracked_append (a b : Reads) : (a ++ b).tracked = a.tracked ++ b.tracked := by simp [Reads.tracked]

/-! ## Values -/

/-- How worlds change. `grow` is what every program keeps: what exists keeps its number, and a derived keeps its definition.
    `later` is what an evaluation of a derived or of a template expression keeps: it also leaves all objects that existed before as they are. -/
structure Worlds (C : Type) where
  good : C → Prop
  grow : C → C → Prop
  later : C → C → Prop
  /-- The signal exists. -/
  known : C → Nat → Prop
  /-- The function of a derived (sec-createderived), `none` for a source. Its result is what the signal holds. -/
  der : C → Nat → Option (Prg C C)
  grow_refl : ∀ c, grow c c
  grow_trans : ∀ {a b c}, grow a b → grow b c → grow a c
  later_refl : ∀ c, later c c
  later_trans : ∀ {a b c}, later a b → later b c → later a c
  later_grow : ∀ {a b}, later a b → grow a b
  known_ne : ∀ {a s}, known a s → s ≠ 0
  known_grow : ∀ {a b s}, grow a b → known a s → known b s
  der_grow : ∀ {a b s}, grow a b → known a s → der b s = der a s

/-- How the world can change at a read of `s`: by evaluations of deriveds, and not at all if `s` is a source. -/
def Worlds.At {C : Type} (W : Worlds C) (s : Nat) (a b : C) : Prop := W.later a b ∧ W.good b ∧ (W.der a s = none → b = a)

/-- The program writes nothing but the world, which grows; it reads signals that exist; and no object that was there at the
    start (`c0`) has changed, neither in a world that it writes nor at its end. This is what a derived and an expression of a template do (sec-checkmutation), whatever values the signals have. -/
def Calm {C α : Type} (W : Worlds C) (c0 : C) : C → Prg C α → Prop
  | c, .ret _ => W.later c0 c ∧ W.good c
  | c, .get s k => s ≠ 0 ∧ W.known c s ∧ ∀ v c', W.At s c c' → Calm W c0 c' (k v)
  | c, .peek s k => (s = 0 → Calm W c0 c (k c)) ∧ (s ≠ 0 → W.known c s ∧ ∀ v c', W.At s c c' → Calm W c0 c' (k v))
  | c, .set s v k => s = 0 ∧ W.grow c v ∧ W.good v ∧ W.later c0 v ∧ Calm W c0 v k

/-- What a machine for components needs of the values (sec-reactivity-equality).
    * `C` is what a signal holds, `V` a value of an expression, `X` an exception; `hold` is the content of a signal with a value;
    * `same s` is [[Equals]] of the signal `s` (sec-strictequals, sec-safeequals): each signal has its own;
    * `unchanged` tells whether a block with one content keeps it (`{#key}`, key.change), and `keyed` whether two keys of an each
      block are the same (each.key.duplicate: SameValueZero, as in a `Map`);
    * `eval` evaluates a closed expression; `text`, `attr` and `items` are the conversions for an expression tag
      (markup.expression-tag.stringify), an attribute (sec-attribute-runtime-client) and an each block (sec-each-block).
    The laws `near_*` say that two contents that `same` identifies cannot be told apart in a document: a derived whose new value is
    `same` as the old one keeps the old one (sec-setderivedvalue), so `0` stays when the value is `-0`. -/
structure Vals (C : Type) extends Worlds C where
  V : Type
  X : Type
  Code : Type
  hold : V → C
  /-- The equality of the signal: StrictEquals, SafeEquals in legacy mode, or that of a declaration. -/
  same : Nat → C → C → Bool
  truthy : V → Bool
  unchanged : V → V → Bool
  keyed : V → V → Bool
  /-- An evaluation of the signal, in this world, that gave this content ends with an exception that goes to the code that needs the value, also if that is a
      check (step 4.a.i of sec-isdirty): the derived has an owner, and no error boundary takes the exception (sec-handleerror). -/
  raises : C → Nat → C → Bool := fun _ _ _ => false
  eval : Code → Prg C (Except X V)
  text : V → Prg C (Except X String)
  attr : V → Prg C (Except X (Option String))
  items : V → Prg C (Except X (List V))
  der_calm : ∀ {c s p}, good c → der c s = some p → Calm toWorlds c c p
  eval_calm : ∀ {c} e, good c → Calm toWorlds c c (eval e)
  text_calm : ∀ {c} v, good c → Calm toWorlds c c (text v)
  attr_calm : ∀ {c} v, good c → Calm toWorlds c c (attr v)
  items_calm : ∀ {c} v, good c → Calm toWorlds c c (items v)
  near_truthy : ∀ s a b, same s (hold a) (hold b) = true → truthy a = truthy b
  near_text : ∀ s a b, same s (hold a) (hold b) = true → text a = text b
  near_attr : ∀ s a b, same s (hold a) (hold b) = true → attr a = attr b
  near_items : ∀ s a b, same s (hold a) (hold b) = true → items a = items b
  near_key : ∀ s a b, same s (hold a) (hold b) = true → unchanged a b = true ∧ keyed a b = true

/-- The contents are the same, or [[Equals]] says so. -/
def Vals.Near {C : Type} (K : Vals C) (s : Nat) (a b : C) : Prop := a = b ∨ K.same s a b = true

theorem Calm.said {C α : Type} {W : Worlds C} {val : Nat → C} {c0 : C} {p : Prg C α} {c c' : C} {rs : Reads} {a : α}
    (h : Says W.At val p c rs a c') : Calm W c0 c p → W.later c0 c' ∧ W.good c' ∧ ∀ r ∈ rs, r.2 ≠ 0 := by
  induction h with
  | ret a c => exact fun h => ⟨h.1, h.2, by simp⟩
  | get h0 hg _ ih => intro h; obtain ⟨a, b, d⟩ := ih (h.2.2 _ _ hg); exact ⟨a, b, fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ h0) (d r)⟩
  | look h0 hg _ ih => intro h; obtain ⟨a, b, d⟩ := ih ((h.2 h0).2 _ _ hg); exact ⟨a, b, fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ h0) (d r)⟩
  | world _ ih => exact fun h => ih (h.1 rfl)
  | put _ ih => exact fun h => ih h.2.2.2.2

end SvelteReactivity.Pkg00Front30
