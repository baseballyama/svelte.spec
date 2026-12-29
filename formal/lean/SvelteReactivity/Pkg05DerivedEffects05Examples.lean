/-
  Annex D.1, package 05-derived-effects-05: the hypotheses of the theorems of `Pkg05DerivedEffects05*.lean` are
  satisfiable, and hold in histories of small programs in which something happens.
-/
import SvelteReactivity.Pkg05DerivedEffects05Command
import SvelteReactivity.Pkg05DerivedEffects05Precise
import SvelteReactivity.Pkg05DerivedEffects05Logical

namespace SvelteReactivity.Pkg05DerivedEffects05.Examples

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity SvelteReactivity.Pkg05DerivedEffects05

/-- Completions are compared structurally. -/
instance decCmp : DecidableEq Cmp
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

/-- The arrow functions of the examples: `(x) => x + 1` and `() => n * 2`. -/
def F : Nat → FnDef
  | 0 => ⟨["x"], .add (.var "x") (.lit (.num 1))⟩
  | _ => ⟨[], .mul (.var "n") (.lit (.num 2))⟩

/-- `n` is state 0, `m` state 1; `f` is an ordinary variable. -/
def ρ : Scope := [("n", .src 0), ("m", .src 1), ("f", .cell 0)]

/-- `({ a: n, c: [n, 5] })` -/
def e0 : Expr := .obj [("a", .var "n"), ("c", .arr [.var "n", .lit (.num 5)])] []
/-- The default value `m`. -/
def dm : Code := evalE F 9 (.var "m") ρ .undef
/-- `{ a, b = m, c: [d, ...r] }`: the derived of the expression is 0; `a` is 1, `b` is 2, `d` is 5, `r` is 6. -/
def p0 : Pat := .obj (.cons "a" none (.id "a") (.cons "b" (some dm) (.id "b")
  (.cons "c" none (.arr (.cons none (.id "d") (.rest (.id "r")))) .nil)))

def stmts0 : List Stmt := [.letState 0 (.lit (.num 1)), .letState 1 (.lit (.num 8)), .letDerived true p0 e0 0]
def ops0 : List Op := stmts0.map (fun s => .run (s.code F 9 ρ))
/-- The state after the declarations and the operations `ops`. -/
def after (ops : List Op) : St := (runOps (fun _ => .ret .undef) W.init (ops0 ++ ops)).st
def write (i : Nat) (v : Int) : Op := .run (.set i (.num v) .done)

/-- Every such state satisfies the hypothesis `Inv` of the theorems. -/
example (ops : List Op) : Inv (after ops) := (reach_inv _ _).st

def unchanged (k : Nat) (a b : St) : Bool := (a.d.deps k).all (fun e => b.d.curVer e.sig == a.d.curVer e.sig)
def res (k : Nat) (st : St) : Cmp := (readSt k st).d.cur (.der k)

/-! ### Patterns -/

#guard binds (dTgt p0 (derivedFn F 9 ρ e0) 0) = [("a", 1), ("b", 2), ("d", 5), ("r", 6)]
/-- The numbers of a first declaration are new, so `declare_pattern` and `declaration_is_lazy` apply. -/
example : Installed true (exec upd .none (declare true (dTgt p0 (derivedFn F 9 ρ e0) 0)) St.init []).st (dTgt p0 (derivedFn F 9 ρ e0) 0) :=
  (declare_pattern init_inv true p0 _ 0 (fun _ _ => ⟨rfl, rfl⟩)).2.2.1
/-- The hypothesis `Installed` holds after every later program. -/
example (ops : List Op) : Installed true (after ops) (dTgt p0 (derivedFn F 9 ρ e0) 0) := by
  have h0 : WInv (runOps (fun _ => .ret .undef) W.init ((stmts0.take 2).map (fun s => .run (s.code F 9 ρ)))) := reach_inv _ _
  have h : after ops = (runOps (fun _ => .ret .undef) (runOps (fun _ => .ret .undef) W.init ops0) ops).st := by
    simp only [after, runOps, List.foldl_append]
  rw [h]
  refine Installed.mono ?_ (runOps_ok _ ops (reach_inv _ _)).2
  exact (declare_pattern h0.st true p0 _ 0 (fun _ _ => ⟨rfl, rfl⟩)).2.2.1

/-- The values of the default values. -/
def D0 : Code → Cmp := fun _ => .ok (.num 8)
/-- `IsDefault`: in a state in which `m` is 8, the default value of `p0` is 8. -/
example (st : St) (h : st.d.sval 1 = .num 8) : ∀ c ∈ p0.defs, IsDefault st D0 c := by
  intro c hc a ha w hr
  rw [show p0.defs = [dm] from rfl, List.mem_singleton] at hc
  subst hc
  cases ha
  obtain ⟨host, hr⟩ := hr
  have hr : Poss st.d.cur (Fresh st) (if host.slive 1 then .get true (.src 1) .done else .fail "ReferenceError") (.ok w) := hr
  split at hr
  · have : (.ok w : Cmp) = st.d.cur (.src 1) := poss_done.mp hr.2
    cases this
    exact congrArg Val.erase h.symm
  · cases hr

-- `destructure`, `override_others`: `b` is read after a change of `n`; the state satisfies the hypotheses, and `esPat`
-- binds all the variables
def st1 : St := readSt 2 (after [write 0 3])
#guard st1.bad = false ∧ st1.d.asg 2 = false ∧ st1.d.sval 1 = .num 8 ∧ XM.freshB st1.d (.der 0)
#guard match st1.d.cur (.der 0) with
  | .ok v => (esPat st1.d.cur D0 p0 v).toOption.map (·.map (fun q => (q.1, q.2.erase))) =
      some [("a", .num 3), ("b", .num 8), ("d", .num 3), ("r", .arr 0 (.ofList [.data (.num 5)]))]
  | _ => false
#guard st1.d.cur (.der 2) = .ok (.num 8)
-- `destructure_once`, `destructure_reruns`: four reads evaluate the expression once, and again after a change
#guard (readAll [6, 1, 2, 5] (after [])).d.runs 0 = 1 ∧ (after []).d.runs 0 = 0
#guard let a := readSt 1 (after []); let b := readSt 1 (runOps (fun _ => .ret .undef) ⟨a, fun _ => [], fun _ => false, fun _ => 0⟩ [write 0 3]).st
  XM.freshB a.d (.der 0) ∧ !(unchanged 0 a b) ∧ b.d.runs 0 = 2 ∧ b.d.cur (.der 1) = .ok (.num 3)
-- `destructure_override`, `override_others`: `a = 50`; `d` keeps its value, and nothing is evaluated again
#guard let a := readAll [1, 2, 5, 6] (after []); let b := assignSt 1 (.num 50) a
  a.lets 1 ∧ XM.freshB a.d (.der 0) ∧ a.d.asg 5 = false ∧ b.bad = false ∧ res 1 b = .ok (.num 50) ∧ res 5 b = .ok (.num 1) ∧
    (readAll [1, 2, 5, 6] b).d.runs 0 = 1
-- the default value `m` of `b` is evaluated again when `m` changes, but not the derived expression
#guard let b := readAll [1, 2] (after [write 1 9]); b.d.runs 0 = 1 ∧ b.d.cur (.der 2) = .ok (.num 9)
-- `assign_holds`, `assign_reset`: the assigned value is discarded when `n` changes
#guard let a := assignSt 1 (.num 50) (after []); res 1 a = .ok (.num 50) ∧ res 1 { a with d := XM.setS store 0 (.num 4) a.d } = .ok (.num 4)
/-- A variable of the pattern does not depend on another one, so `assign_frame` applies to `d` and `r` after an assignment to
  `a`: the dependencies of a derived have smaller numbers. -/
example (st : St) (hi : Inv st) : ¬ Reach st 6 5 := fun h => absurd (reach_le hi h) (by omega)

-- `override_siblings`: `d` holds an assigned value, and `a` is assigned; the hypothesis on the dependencies holds
#guard let a := assignSt 5 (.num 70) (readAll [1, 2, 5, 6] (after [])); let b := assignSt 1 (.num 50) a
  XM.freshB a.d (.der 5) ∧ (dTgt p0 (derivedFn F 9 ρ e0) 0).all (fun d => (a.d.deps d.num).all (fun e => match e.sig with
      | .src _ => true
      | .der m => (dTgt p0 (derivedFn F 9 ρ e0) 0).any (fun d' => d'.num == m && d'.name.isNone))) ∧
    res 5 b = .ok (.num 70) ∧ res 1 b = .ok (.num 50) ∧ res 6 b = res 6 a
/-- `{ a = f(1) }`, a default value that calls the function that the ordinary variable `f` holds. -/
def pF : Pat := .obj (.cons "a" (some (evalE F 9 (.call (.var "f") [.lit (.num 1)]) ρ .undef)) (.id "a") .nil)
def stF (e : Expr) : St :=
  let o := exec upd .none ((Stmt.letDerived false pF e 0).code F 9 ρ) (after []) []
  let o := exec upd .none ((Stmt.letDerived false pF e 20).code F 9 ρ) o.st []
  { o.st with host := { o.st.host with cells := fset o.st.host.cells 0 (some (.clo 99 0 ρ .undef)) } }
-- `prop_evaluated`: the read of `a` calls `f`, initialized after the declaration, if the property is undefined
#guard let s := stF (.obj [] []); (readSt 21 s).d.runs 21 = 1 ∧ res 21 s = .ok (.num 2) ∧ (readSt 21 s).bad = false
#guard res 21 (stF (.obj [("a", .lit (.num 7))] [])) = .ok (.num 7)
-- `nullish_throws`
#guard res 21 (stF (.lit .null)) = .error (.err "TypeError") ∧ (readSt 21 (stF (.lit .null))).d.cur (.der 20) = .ok .null

/-! ### Iterables -/

/-- `const [x, y] = $derived(gen())` where `gen()` is a one-shot iterator of 4, 5, 6: the deriveds 0 (expression), 1
  (list), 2 and 3. -/
def pIt : Pat := .arr (.cons none (.id "x") (.cons none (.id "y") .nil))
def eIt : Expr := .gen "it" true [.lit (.num 4), .lit (.num 5), .lit (.num 6)]
def st2 : St := (exec upd .none ((Stmt.letDerived false pIt eIt 0).code F 9 ρ) St.init []).st
-- `iterated_once`, `not_iterated_again`, `element_value`: `y` is read first
#guard (readSt 1 st2).d.runs 1 = 1 ∧ st2.d.runs 1 = 0
#guard match (readSt 1 st2).d.cur (.der 0) with | .ok (.iter _ true "it" _) => true | _ => false
#guard let a := readAll [3, 2, 3] st2
  a.bad = false ∧ a.d.runs 1 = 1 ∧ a.d.cur (.der 3) = .ok (.num 5) ∧ a.d.cur (.der 2) = .ok (.num 4) ∧
    a.host.log = [.str "it open", .str "it next", .str "it next", .str "it return"]
example : st2.fn 1 = listCode 0 2 false ∧ st2.fn 3 = elemCode 1 1 none :=
  have h := (declare_pattern init_inv false pIt (derivedFn F 9 ρ eIt) 0 (fun _ _ => ⟨rfl, rfl⟩)).2.2.1
  ⟨(h ⟨1, listCode 0 2 false, none⟩ (.tail _ (.head _))).2.1, (h ⟨3, elemCode 1 1 none, some "y"⟩ (.tail _ (.tail _ (.tail _ (.head _))))).2.1⟩

/-- `const [x, , [y] = [n], ...r] = $derived(gen())`, where `gen()` is a one-shot iterator of 4, 5, undefined, 6, 7: the
  deriveds 10 (expression), 11 (list), 12 (`x`), 13 and 14 (nested pattern and its list), 15 (`y`), 16 (`r`). -/
def esR : PElems := .cons none (.id "x") (.hole (.cons (some (evalE F 9 (.arr [.var "n"]) ρ .undef)) (.arr (.cons none (.id "y") .nil))
  (.rest (.id "r"))))
def eR : Expr := .gen "it" true [.lit (.num 4), .lit (.num 5), .lit .undef, .lit (.num 6), .lit (.num 7)]
def stR : St := readAll [16, 15, 12] (exec upd .none ((Stmt.letDerived false (.arr esR) eR 10).code F 9 ρ) (after []) []).st
#guard binds (dTgt (.arr esR) (derivedFn F 9 ρ eR) 10) = [("x", 12), ("y", 15), ("r", 16)] ∧ (esR.restAt.map (·.1)) = some 3
-- `iterated_binds`, `tail_value`: the list holds the five values; `esElems` binds all variables, and the deriveds agree
#guard stR.bad = false ∧ stR.d.runs 11 = 1 
#guard match stR.d.cur (.der 11) with | .ok (.arr _ xs) => xs.toList.length == 5 | _ => false
#guard match stR.d.cur (.der 11) with
  | .ok (.arr _ xs) => (esElems stR.d.cur (fun _ => .ok (.arr 0 (.ofList [.data (.num 1)]))) esR xs.toList).toOption.map
      (·.map (fun q => (q.1, q.2.erase))) = some [("x", .num 4), ("y", .num 1), ("r", .arr 0 (.ofList [.data (.num 6), .data (.num 7)]))]
  | _ => false
#guard stR.d.cur (.der 12) = .ok (.num 4) ∧ stR.d.cur (.der 15) = .ok (.num 1) ∧
  (stR.d.cur (.der 16)).toOption.map Val.erase = some (.arr 0 (.ofList [.data (.num 6), .data (.num 7)]))

/-! ### Class fields -/

/-- `class C { n = $state(1); #d = $derived(this.n + k); constructor(k) { this.e = $derived.by(() => ...); } }`; the
  arrow function is `F 1`, which reads the state variable `n` of the module. -/
def C : ClassDef := ⟨["k"], [⟨"n", .state, .lit (.num 1), false⟩, ⟨"#d", .derived, .add (.mem .this "n") (.lit (.num 1)), false⟩,
  ⟨"e", .derivedBy, .lam 1, true⟩]⟩
def st0 : St := (runOps (fun _ => .ret .undef) W.init ((stmts0.take 2).map (fun s => .run (s.code F 9 ρ)))).st
def oC : Out := exec upd .none (construct F 9 C 10 ρ [.num 7]) st0 []
def tC : Val := match oC.res with | .ok t => t | .error _ => .undef
-- `instance_fields`, `class_field`, `class_field_override`: the construction completes, the keys are distinct, and the fields are
-- the deriveds 11 and 12, which were not evaluated
#guard oC.res = .ok tC ∧ tC.nullish = false ∧ slotOf tC "#d" = some (.der 11) ∧ slotOf tC "e" = some (.der 12)
#guard oC.st.lets 11 ∧ oC.st.lets 12 ∧ oC.st.d.runs 11 = 0 ∧ oC.st.bad = false
#guard (exec upd .none (getMem tC "#d") oC.st []).res = .ok (.num 2) ∧ (exec upd .none (getMem tC "e") oC.st []).res = .ok (.num 2)
example : (⟨"#d", .derived, .add (.mem .this "n") (.lit (.num 1)), false⟩ : Member).isDerived := .inl rfl
example : ∀ i' m', i' < 1 → C.members[i']? = some m' → m'.kind = .run ∨ m'.key ≠ "#d" := by
  intro i' m' h h'
  have : i' = 0 := by omega
  subst this; cases h'; exact .inr (by decide)
#guard let a := (exec upd .none (setMem tC "#d" (.num 9)) oC.st []).st
  (exec upd .none (getMem tC "#d") a []).res = .ok (.num 9) ∧
    (exec upd .none ((setMem tC "n" (.num 3)).then (fun _ => getMem tC "#d")) a []).res = .ok (.num 4)

/-! ### Lazy expressions -/

/-- `let d = $derived(f())` with `f` not initialized. -/
def st3 : St := (exec upd .none ((Stmt.letDerived true (.id "d") (.call (.var "f") []) 0).code F 9 ρ) st0 []).st
def setF (i : Nat) (st : St) : St := { st with host := { st.host with cells := fset st.host.cells 0 (some (.clo 99 i ρ .undef)) } }
-- `declaration_is_lazy`, `callee_at_read`: `f` is initialized after the declaration, and set again before the read
#guard st3.host.cells 0 = none ∧ st3.d.runs 0 = 0 ∧ res 0 st3 = .error (.err "ReferenceError")
#guard let b := setF 1 (setF 0 st3); b.d.runs 0 = 0 ∧ res 0 b = .ok (.num 2) ∧ res 0 (setF 0 st3) = .ok .nan
/-- The hypothesis `Grows` of `callee_at_read` holds for the initialization of `f`. -/
example (st : St) (i : Nat) : Grows st (setF i st) :=
  (show Eval 0 st (setF i st) from quiet_eval 0 rfl rfl rfl rfl rfl (fun _ => Nat.le_refl _) _root_.id).toGrows
example : ρ.lookup "f" = some (.cell 0) := rfl

/-! ### Effects -/

/-- An effect that reads `a`. -/
def eff : Nat → Code := fun _ => evalE F 9 (.var "a") [("a", .der 1)] .undef
-- `effect_reruns_iff`: after a change of `m`, which `a` does not read, the effect does not run; after a change of `n` it does
#guard let w := runOps eff W.init (ops0 ++ [.flush 1 9]); w.eran 0 ∧ w.eruns 0 = 1 ∧
  (runOps eff w [write 1 9, .flush 1 9]).eruns 0 = 1 ∧ (runOps eff w [write 0 9, .flush 1 9]).eruns 0 = 2
-- `flush_settled`: the second round of the flush runs no effect
#guard let w := runOps eff W.init (ops0 ++ [.flush 1 9, write 0 9])
  (rounds eff 1 2 w).eruns 0 = (rounds eff 1 1 w).eruns 0 ∧ (rounds eff 1 1 w).eruns 0 ≠ w.eruns 0 ∧
    ((flush eff 1 9 w).edeps 0).map (·.val) = [.ok (.num 9)]

/-! ### Logical assignments -/

/-- `let d = $derived(v)`. -/
def one (v : Val) : St := (exec upd .none ((Stmt.letDerived true (.id "d") (.lit v) 0).code F 9 ρ) st0 []).st
/-- What the operator does: the value, whether `d` got another version by it, and the value of `d` after it. -/
def did (op : LogOp) (v : Val) (right : Code) (m : Mode := .none) : Cmp × Bool × Cmp :=
  let o := exec upd m (logical op 0 right) (one v) []
  (o.res, o.st.d.dver 0 != (readSt 0 (one v)).d.dver 0, o.st.d.cur (.der 0))
-- `logical_short`: the hypotheses hold; `NaN ??= …` notifies, `1 ||= …` and `0 &&= …` do not; the right operand would throw
#guard (one .nan).lets 0 ∧ (one .nan).host.dlive 0 ∧ (readSt 0 (one .nan)).host.dlive 0 ∧ (readSt 0 (one .nan)).d.cur (.der 0) = .ok .nan
#guard did .nullish .nan (.fail "right") = (.ok .nan, true, .ok .nan) ∧ did .or (.num 1) (.fail "right") = (.ok (.num 1), false, .ok (.num 1)) ∧
  did .and (.num 0) (.fail "right") = (.ok (.num 0), false, .ok (.num 0))
example : Inv st0 → Inv (readSt 0 st0) := fun h => (read_ok 0 h).2.1
-- `logical_takes`: the right operand is evaluated, and assigned
#guard did .or (.num 0) (.ret (.num 5)) = (.ok (.num 5), true, .ok (.num 5)) ∧ (did .or (.num 0) (.fail "right")).1 = .error (.err "right")
-- `logical_unsafe`: in another derived the short-circuiting assignment throws too
#guard did .or (.num 1) (.ret .undef) (.derived 1) = (.error (.err "state_unsafe_mutation"), false, .ok (.num 1))

end SvelteReactivity.Pkg05DerivedEffects05.Examples
