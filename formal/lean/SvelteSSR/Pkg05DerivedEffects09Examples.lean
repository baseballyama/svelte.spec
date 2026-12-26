/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: runs that satisfy the hypotheses of the theorems.
-/
import SvelteSSR.Pkg05DerivedEffects09Command
import SvelteSSR.Pkg05DerivedEffects09Effects
import SvelteSSR.Pkg05DerivedEffects09Reqs
import SvelteSSR.Pkg05DerivedEffects09Replay
import SvelteSSR.Pkg05DerivedEffects09Calls

namespace SvelteSSR.Pkg05DerivedEffects09.Examples

open Exp

def i (n : Int) : Exp := .lit (.int n)

/-- `n * 2`, and a component that reads the derived `d` of `n`, writes `n`, and reads it again; then it assigns
  `undefined` to `d`, writes `n` and reads `d`. -/
def P : Prog := ⟨Cmd.js, [
  .bin 1 (.var "n") (i 2),
  .letv "n" (i 1) (.letd "d" (.fn 0) (.seq (.log (.var "d")) (.seq (.set "n" (i 5)) (.seq (.log (.var "d"))
    (.seq (.set "d" (.lit .undef)) (.seq (.set "n" (i 6)) (.log (.var "d"))))))))], false⟩

/-- The component rendered. -/
def inside : Exp := .comp (.fn 1) (.lit .undef)
/-- The same code outside a render. -/
def outside : Exp := .call (.fn 1) (.lit .undef)

/-- memo_read, memo_once and override_read: the function runs once, the second read gives the kept value,
  and the third the assigned value. -/
example : (run P 20 inside).2.tr =
    [.log .undef, .rd 1 (.val .undef), .req 1, .wr 0 (.int 6), .asg 1 .undef,
     .log (.int 2), .rd 1 (.val (.int 2)), .req 1, .wr 0 (.int 5),
     .log (.int 2), .rd 1 (.val (.int 2)), .fin 1 (.val (.int 2)), .gt 0 (.int 1), .beg 1, .req 1,
     .new 1 true, .wr 0 (.int 1)] := rfl

/-- outside_read_calls: outside a render, the second read calls the function with the new state. -/
example : (run P 20 outside).2.tr =
    [.log .undef, .rd 1 (.val .undef), .req 1, .wr 0 (.int 6), .asg 1 .undef,
     .log (.int 10), .rd 1 (.val (.int 10)), .fin 1 (.val (.int 10)), .gt 0 (.int 5), .beg 1, .req 1, .wr 0 (.int 5),
     .log (.int 2), .rd 1 (.val (.int 2)), .fin 1 (.val (.int 2)), .gt 0 (.int 1), .beg 1, .req 1,
     .new 1 false, .wr 0 (.int 1)] := rfl

/-! A graph: `a = n * 2`, `b = a + a`, and `t`, which throws `a`. -/

def G (keepExc : Bool) : Prog :=
  ⟨Cmd.js, [.bin 1 (.var "n") (i 2), .bin 0 (.var "a") (.var "a"), .throw (.var "a")], keepExc⟩

def env : Env := [("t", .cell 3), ("b", .cell 2), ("a", .cell 1), ("n", .cell 0)]

/-- The state after the declarations. -/
def decls (keepExc inR : Bool) : St :=
  (eval (G keepExc) 20 inR [] (.letv "n" (i 3) (.letd "a" (.fn 0) (.letd "b" (.fn 1) (.letd "t" (.fn 2) (.lit .undef)))))
    St.init).2

theorem decls_inv (k r : Bool) : Inv (G k) (decls k r) :=
  (eval_inv (G k) 20 r [] _ St.init (init_inv _)).1

/-- read_value, outside_read_value: `b` has the value 12 in this store. -/
example : (eval (G false) 20 false env (.var "b") (decls false false)).1 = .val (.int 12) :=
  outside_read_value (G false) false env "b" 2 8 20 (.val (.int 12)) _ _ none (decls_inv _ _) rfl rfl rfl (by omega)

/-- The part of the store that `t` reads: `n`, `a` and `t`. -/
def h0 (k r : Bool) : Nat → Option Cell := fun c => if c = 2 then none else (decls k r).heap c

theorem h0_settled (k r : Bool) : Settled (G k) (h0 k r) := by
  intro c cell h
  match c with
  | 0 => cases h; exact ⟨⟨5, .val (.int 3), rfl⟩, by simp⟩
  | 1 => cases h; exact ⟨⟨5, .val (.int 6), by cases k <;> cases r <;> rfl⟩, by simp⟩
  | 2 => cases h
  | 3 => cases h; exact ⟨⟨8, .exc (.int 6), by cases k <;> cases r <;> rfl⟩, by simp⟩
  | c + 4 =>
    have : (decls k r).heap (c + 4) = none := (decls_inv k r).bound _ (Nat.le_add_left 4 c)
    simp [h0, this] at h

/-- error_later: a read of `t` throws 6, and so does every read before a change of `n`, for both choices of the
  implementation and in both contexts. -/
example (k r : Bool) : (eval (G k) 20 r env (.var "t") (decls k r)).1 = .exc (.int 6) :=
  (error_later (G k) (h0 k r) r env "t" 3 8 20 (.int 6) (decls k r) (decls_inv k r) rfl
    (by intro d c h; unfold h0 at h; split at h; cases h; exact h) (h0_settled k r)
    (by cases k <;> cases r <;> rfl) (by omega)).1

/-- due_first, due_read_runs: the first read of `t` runs its function, in both contexts. -/
example (k r : Bool) : (eval (G k) 20 r env (.var "t") (decls k r)).2.tr =
    [.rd 3 (.exc (.int 6)), .fin 3 (.exc (.int 6)), .rd 1 (.val (.int 6)), .fin 1 (.val (.int 6)), .gt 0 (.int 3),
      .beg 1, .req 1, .beg 3, .req 3] ++ (decls k r).tr := by
  have ht : (decls k r).tr = [.new 3 r, .new 2 r, .new 1 r, .wr 0 (.int 3)] := rfl
  have hd : IsDer 3 (.clo 2 [("b", .cell 2), ("a", .cell 1), ("n", .cell 0)]) r (decls k r) := ⟨_, _, _, rfl⟩
  refine (due_read_runs (G k) 19 r env "t" 3 _ r _ (decls_inv k r) rfl hd
    (due_first (decls_inv k r) hd (by rw [ht]; rfl) (by rw [ht]; simp))).2.2.2.trans ?_
  cases k <;> cases r <;> rfl

/-- read_same_values: `t` throws 6 because `a` is 6, in every state where `a` has the kept value 6. -/
example (s : St) (hc : s.heap 3 = some (.der (.clo 2 [("a", .cell 1), ("n", .cell 0)]) true false none none))
    (ha : s.heap 1 = some (.der .noop true false none (some (.val (.int 6))))) :
    (eval (G false) 20 true env (.var "t") s).1 = .exc (.int 6) := by
  refine read_same_values (G false) (fun c => if c = 1 then s.heap 1 else none) true env "t" 3 5 5 20 _ true _ s rfl hc
    (by simp [dCall, G, den, dStep, oThen, dRead, lookup, List.lookup, value, ha]) ?_ (by omega)
  intro k _ c o hv
  cases k with
  | zero => simp [value] at hv
  | succ k =>
    rw [show k + 1 + 5 = (k + 5) + 1 by omega]
    unfold value at hv ⊢
    by_cases h : c = 1
    · subst h; simpa [ha] using hv
    · simp [h] at hv

/-- The operators of the command do not look at names of cells. -/
theorem js_ok (ρ : Nat → Nat → Prop) : JsOk Cmd.js ρ where
  bin op a b c d h h' := by
    rcases op with _ | _ | _ | _ | _ | _ | op <;> cases h <;> cases h' <;>
      first
        | exact .inl ⟨_, _, rfl, rfl, by constructor⟩
        | exact .inr ⟨_, _, rfl, rfl, .host⟩
  truthy h := by cases h <;> rfl

/-! error_again: `() => { let x = n; x = x + 1; m = x; throw x; }` creates a variable and writes state. -/

def T : Prog := ⟨Cmd.js, [.letv "x" (.var "n") (.seq (.set "x" (.bin 0 (.var "x") (i 1)))
  (.seq (.set "m" (.var "x")) (.throw (.var "x"))))], false⟩

def tf : Val := .clo 0 [("m", .cell 1), ("n", .cell 0)]

def tEnv : Env := [("d", .cell 2), ("m", .cell 1), ("n", .cell 0)]

/-- The first state, and a later one in which other code has written `m` and created cells. -/
def t1 : St := (eval T 20 true [] (.letv "n" (i 3) (.letv "m" (i 0) (.letd "d" (.fn 0) (.lit .undef)))) St.init).2
def t2 : St := (eval T 20 true tEnv (.seq (.tryc (.var "d") "e" (.lit .undef)) (.seq (.set "m" (i 9))
  (.letv "z" (i 1) (.lit .undef)))) t1).2

example : (∃ w, (eval T 20 true tEnv (.var "d") t2).1 = .exc w ∧ VR (fun _ _ => True) (.int 4) w) ∨
    (eval T 20 true tEnv (.var "d") t2).1 = .oom := by
  refine error_again T _ (js_ok _) 19 19 true true tEnv tEnv "d" "d" 2 tf true t1 t2 (.int 4)
    (.refl (fun _ => trivial) _) rfl rfl rfl rfl rfl ?_
  intro L M hL hM
  have e1 := cancel (L' := [.gt 3 (.int 4), .wr 1 (.int 4), .gt 3 (.int 4), .wr 3 (.int 4), .gt 3 (.int 3),
    .wr 3 (.int 3), .gt 0 (.int 3)]) hL rfl
  have e2 := cancel (L' := [.gt 5 (.int 4), .wr 1 (.int 4), .gt 5 (.int 4), .wr 5 (.int 4), .gt 5 (.int 3),
    .wr 5 (.int 3), .gt 0 (.int 3)]) hM rfl
  subst e1 e2
  intro k a b ha hb
  match k with
  | 0 | 2 | 4 | 6 => cases ha; cases hb; exact .int _
  | 1 | 3 | 5 => cases ha; cases hb; trivial
  | k + 7 => cases ha

/-- run_mapArgs and run_strip: an effect whose argument logs and throws, in a component. -/
def E : Prog := ⟨Cmd.js, [
  .seq (.effect false (.seq (.log (i 1)) (.throw (i 2)))) (.letc "stop" (.root (.log (i 3)))
    (.seq (.log (.call (.var "stop") (.lit .undef))) (.log .tracking)))], false⟩

example : Cmd.output (run E 20 (.comp (.fn 0) (.lit .undef))).2.tr = [.log .undef, .log (.bool false)] := rfl
example : hasRune (strip (.effect false (.log (i 1)))) = false := rfl

end SvelteSSR.Pkg05DerivedEffects09.Examples
