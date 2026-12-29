/-
  Annex D.1, package 00-front-35: the hypotheses of the theorems hold together, for a component whose user effect writes what a block reads through a derived; the order of eager blocks; and lists of reactions for deriveds that
  depend on themselves.
-/
import SvelteReactivity.Pkg00Front35Command
import SvelteReactivity.Pkg00Front35Turn
import SvelteReactivity.Pkg00Front33Examples

namespace SvelteReactivity.Pkg00Front35.Examples

open SvelteReactivity.StateExt SvelteReactivity.Pkg00Front30 SvelteReactivity.Pkg00Front33Mean SvelteReactivity.Pkg00Front35

/-! ## A small instance of the values -/

/-- Numbers; the signal 3 is the derived `s1 + s2`, all others are sources. -/
def W : Worlds Nat where
  good := fun _ => True
  grow := fun _ _ => True
  later := fun _ _ => True
  known := fun _ s => s ≠ 0
  der := fun _ s => if s = 3 then some (.get 1 fun a => .get 2 fun b => .ret (a + b)) else none
  grow_refl := fun _ => trivial
  grow_trans := fun _ _ => trivial
  later_refl := fun _ => trivial
  later_trans := fun _ _ => trivial
  later_grow := fun _ => trivial
  known_ne := id
  known_grow := fun _ h => h
  der_grow := fun _ _ => rfl

theorem get_calm {α : Type} {c0 c : Nat} {s : Nat} {f : Nat → α} (h : s ≠ 0) : Calm W c0 c (.get s fun a => .ret (f a)) := ⟨h, h, fun _ _ _ => ⟨trivial, trivial⟩⟩

/-- An expression is the number of a signal that it reads. -/
def K : Vals Nat where
  toWorlds := W
  V := Nat
  X := Empty
  Code := { s : Nat // s ≠ 0 }
  hold := id
  same := fun _ a b => a == b
  truthy := (· != 0)
  unchanged := (· == ·)
  keyed := (· == ·)
  eval := fun s => .get s.1 fun a => .ret (.ok a)
  text := fun a => .ret (.ok (toString a))
  attr := fun a => .ret (.ok (some (toString a)))
  items := fun a => .ret (.ok [a])
  der_calm := fun {_ s _} _ h => by
    simp only [W] at h
    split at h
    · cases h; exact ⟨by decide, (by decide : (1 : Nat) ≠ 0), fun _ _ _ => get_calm (by decide)⟩
    · cases h
  eval_calm := fun e _ => get_calm e.2
  text_calm := fun _ _ => ⟨trivial, trivial⟩
  attr_calm := fun _ _ => ⟨trivial, trivial⟩
  items_calm := fun _ _ => ⟨trivial, trivial⟩
  near_truthy := fun _ a b h => by rw [show a = b from eq_of_beq h]
  near_text := fun _ a b h => by rw [show a = b from eq_of_beq h]
  near_attr := fun _ a b h => by rw [show a = b from eq_of_beq h]
  near_items := fun _ a b h => by rw [show a = b from eq_of_beq h]
  near_key := fun _ _ _ h => ⟨h, h⟩

/-- `{#key s3}`, `{s2}`, and `$effect(() => { s2 = s1; })`. -/
def fx : List (Fx Nat Nat String) :=
  [⟨"key", .blk, .get 3 .ret, some .dirty, none, [], none⟩, ⟨"text", .tpl, .get 2 .ret, some .dirty, none, [], none⟩,
    ⟨"effect", .user, .get 1 fun a => .set 2 a (.ret 0), some .dirty, none, [], none⟩]

/-- `() => { s1 = 7; }`. -/
def hs : List (Prg Nat Nat) := [.set 1 7 (.ret 0)]

/-- `s1` is 5, `s2` is 0. -/
def S : Sto Nat := { val := fun s => if s = 1 then 5 else 0, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false }

theorem wf : Wf K S := ⟨trivial, fun _ => Nat.le_refl _, fun _ _ h => by cases h⟩

theorem set_acts {c s v : Nat} (h : s ≠ 0) : Acts W c (.set s v (.ret 0) : Prg Nat Nat) := ⟨fun e => absurd e h, fun e => ⟨e, fun _ _ => trivial⟩⟩

theorem pr : ∀ f ∈ fx, PrOk K f := by
  intro f hf
  simp only [fx, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨fun _ _ _ => get_calm (f := id) (by decide), fun h => by cases h⟩
  · exact ⟨fun _ _ _ => get_calm (f := id) (by decide), fun h => by cases h⟩
  · exact ⟨fun h => absurd rfl h, fun _ _ _ => ⟨by decide, (by decide : (1 : Nat) ≠ 0), fun _ _ _ => set_acts (by decide)⟩⟩

theorem ha : ∀ p ∈ hs, ∀ c, K.good c → Acts K.toWorlds c p := fun p hp _ _ => by cases List.mem_singleton.mp hp; exact set_acts (by decide)

/-- The run after the event handler. -/
abbrev N : Net Nat Nat String × Bool := runNet K 5 10 fx hs S

theorem ends : N.2 = true ∧ N.1.S.stuck = false := by decide

/-- **All hypotheses of `net_shows` hold for it**, and its conclusion is about these values: the block has `s1 + s2`, 14, and the text 7. -/
example : ∀ f ∈ N.1.fx, f.quiet = true ∧ (f.kind ≠ .user → ∃ v, f.val = some v ∧ Means K N.1.S f.p v) := (net_shows wf pr ha ends.1 ends.2).2.2
example : N.1.fx.map (·.val) = [some 14, some 7, some 0] := by decide
/-- One flush earlier the block had 10. A flush with one batch does not end: the effect wrote what the block reads. -/
example : (runNet K 5 10 fx [] S).1.fx.map (·.val) = [some 10, some 5, some 0] := by decide
example : (runNet K 5 1 fx [] S).2 = false := by decide

/-- `net_effects` for it: the user effect has run as well, and what it read has not changed since. -/
example : ∀ f ∈ N.1.fx, f.val.isSome ∧ Held K N.1.S f.deps := net_effects wf pr ha ends.1 ends.2

theorem uniq : Uniq (shape fx) := by
  have h : ∀ (i : Nat) (a : String × Kind × Prg Nat Nat), (shape fx)[i]? = some a → a.2.1 = .blk → i = 0 := by
    intro i a h hk
    match i with
    | 0 => rfl
    | 1 => cases h; cases hk
    | 2 => cases h; cases hk
    | i + 3 => simp [shape, fx] at h
  intro i j a b h1 h2 h3 h4 _
  rw [h i a h1 h3, h j b h2 h4]

/-- The component after its creation, before the user effect has run: the block has 5. -/
abbrev M : Net Nat Nat String := mount K 5 fx S
example : M.fx.map (·.val) = [some 5, some 0, none] := by decide

/-- **The hypotheses of `turn_now` hold for the turn of the user effect**. It writes `s2`, which the block reads through the derived: the block has 10 at the end of the turn, while the text waits for the next batch. -/
example : ∃ g', (turn K 5 M 2).fx[0]? = some g' ∧ g'.p = .get 3 .ret ∧ Held K (turn K 5 M 2).S g'.deps ∧ ∃ v, g'.val = some v ∧ Means K (turn K 5 M 2).S (.get 3 .ret) v :=
  (turn_now (n := 5) (N := M) (i := 2) (mount_ok wf pr (by decide)).1 (by rw [(mount_ok wf pr (by decide)).2]; exact uniq) (by decide) rfl rfl (by decide) (by decide)).2.1 0 _ rfl rfl
    ⟨(3, 1), by decide, 2, by decide, .der (ds := [(1, 0), (2, 0)]) (d := (2, 0)) (by decide) (by decide) .self⟩
example : (turn K 5 M 2).fx.map (·.val) = [some 10, some 0, some 0] := by decide

/-- The hypotheses of `from_shows`, with the objects of the store at the start. -/
example : ∀ f ∈ N.1.fx, f.quiet = true ∧ (f.kind ≠ .user → ∃ v, f.val = some v ∧ Means (K.from S.world) N.1.S f.p v) :=
  (from_shows (B := S.world) (wf_from wf fun _ => rfl) pr (fun f hf hk _ _ => by
    simp only [fx, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · cases hk
    · cases hk
    · exact ⟨by decide, (by decide : (1 : Nat) ≠ 0), fun _ _ _ => ⟨fun e => absurd e (by decide), fun e => ⟨e, fun _ _ => ⟨trivial, trivial⟩⟩⟩⟩)
    (fun p hp _ _ => by cases List.mem_singleton.mp hp; exact ⟨fun e => absurd e (by decide), fun e => ⟨e, fun _ _ => ⟨trivial, trivial⟩⟩⟩) ends.1 ends.2).2

/-! ## The lists of reactions -/

/-- The derived 3 has read 1 and 2, and the derived 4 has read 3 and 1. -/
def D : Sto Nat := { S with dd := fun s => if s = 3 then some [(1, 0), (2, 0)] else if s = 4 then some [(3, 0), (1, 0)] else none }

/-- `a` read 4 and then 2, `b` read 1. Reconnect goes down before it goes on, and the block comes last. -/
example : needs D 20 (.blk "a") [(4, 0), (2, 0)] = some [(3, .der 4), (1, .der 3), (2, .der 3), (1, .der 4), (4, .blk "a"), (2, .blk "a")] := by decide
/-- A write of 1 finds `a` before `b`, once, although two ways lead to it; in the other order of creation `b` is first. -/
example : (needsL D 20 [(.blk "a", [(4, 0), (2, 0)]), (.blk "b", [(1, 0)])]).map (fun w => eager (sync [] w) [1, 2]) = some ["a", "b"] := by decide
example : (needsL D 20 [(.blk "b", [(1, 0)]), (.blk "a", [(4, 0), (2, 0)])]).map (fun w => eager (sync [] w) [1, 2]) = some ["b", "a"] := by decide
/-- **The order is that of the subscriptions and not that of the tree**: `a` comes first in the tree, but began to read 1 after `b`. -/
example : eager (sync (sync [] [(2, .blk "a"), (1, .blk "b")]) [(2, .blk "a"), (1, .blk "a"), (1, .blk "b")]) [1] = ["b", "a"] := by decide

/-- Deriveds that depend on each other (derived.self-reference): 3 and 4. The lists are finite, and the bound of `eager` is not reached. -/
def Y : Sto Nat := { S with dd := fun s => if s = 3 then some [(4, 0), (1, 0)] else if s = 4 then some [(3, 0)] else none }
example : (needs Y 20 (.blk "a") [(4, 0)]).map (fun w => eager (sync [] w) [1]) = some ["a"] := by decide

/-- A run that wrote what it read, one that read an old version, one that is up to date, and one with a derived that has not run. -/
example : selfNx K 5 S [(1, 0)] [1] = some .dirty ∧ selfNx K 5 S [(1, 1)] [] = some .dirty ∧ selfNx K 5 S [(1, 0)] [2] = none ∧ selfNx K 5 S [(3, 0)] [2] = some .maybe := by decide

/-! ## A component with the values of ECMAScript -/

open SvelteReactivity.Pkg00Front30.Examples (C hostOk)
open SvelteReactivity.Pkg00Front33Examples (ρ)

/-- `let a = $state("x"), b = $state(6)`, `{#key a}`, `{b}`, `$effect(() => { b = a; })`, and the event handler `() => { a = "y"; }`. -/
def js : Net (SV Prim) (Except (Option XV) Out) Nat × Bool :=
  runNet (jsVals C hostOk) 5 10 (partsOf C [(.blk, .sig 0, ρ), (.tpl, .sig 1, ρ), (.user, .asgS false 1 (.sig 0), ρ)]) ([(.asgS false 0 (.lit (.str "y")), ρ)].map (handP C)) Pkg00Front33Examples.S

theorem js_wf : Wf (jsVals C hostOk) Pkg00Front33Examples.S := ⟨⟨_, rfl, Pkg00Front33Examples.neat⟩, fun _ => Nat.le_refl _, fun _ _ h => by cases h⟩

-- the hypotheses of `js_shows` hold: it ends, and no evaluation is stopped
#guard js.2 && !js.1.S.stuck
#guard js.1.fx.map (fun f => match f.val with | some (.ok (.text s)) => s | some (.ok (.val (.prim (.str s)))) => s | _ => "") == ["y", "y", ""]

/-- An exception is a result: the alarm names the block. -/
example : alarm (X := String) [(⟨"b", .blk, .ret (.error "e"), none, none, [], some (.error "e")⟩ : Fx Nat (Except String Nat) String)] = some ("b", "e") := by decide

end SvelteReactivity.Pkg00Front35.Examples
