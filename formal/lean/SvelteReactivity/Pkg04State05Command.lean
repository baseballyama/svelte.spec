/-
  Annex D.1, package 04-state-05: the subcommand `pkg-04-state-05` of `svelte-model`
  (sec-annex-d-core-executable). It runs programs with state variables (`Ex`, `eval`) on the machine of
  `Theorems.lean`: a setup, effects that are reactions of the model, and event handlers, each
  followed by a flush.

  ECMAScript is an executable instance of the oracles for the fragment that the generated tests use:
  integers, `NaN`, `-0`, strings, Booleans, `null`, objects and arrays that the program creates. The
  theorems do not depend on it.

  Input (JSON):
    { "raw": [name...],          the variables declared with `$state.raw`
      "fns": [E...],             the bodies of the functions, by number
      "inner": [n...],           the functions that are declared in the function that calls them
      "setup": E,                runs first, outside reactions; it declares the variables of the script
      "effects": [E...],         one user effect per expression, created after the setup
      "ops": [E...] }            event handlers, in order, each followed by a flush
    name ::= {"g": n} (a variable of the script) | {"l": n} (a variable of the running function)
    E ::= {"lit": json} | {"nan": true} | {"nzero": true} | {"undef": true} | {"read": name}
        | {"prop": [E, key]} | {"setProp": [E, key, E]} | {"del": [E, key]} | {"push": [E, E]} | {"asg": [name, E]}
        | {"comp": [name, op, E]} | {"logic": [name, "&&" | "||" | "??", E]} | {"upd": [name, "++" | "--", prefix]}
        | {"asgPat": [pattern, E]} | {"decl": [name, E]} | {"decl0": name} | {"declPat": [pattern, E]}
        | {"forOf": [pattern, E, E]} | {"forIn": [pattern, E, E]} | {"seq": [E...]} | {"ite": [E, E, E]}
        | {"bin": [op, E, E]} | {"call": n} | {"print": [E...]} | {"derived": E} | {"untrack": E} | {"attempt": E}
    pattern ::= name | {"obj": [[key, pattern] | [key, pattern, E]...]} | {"arr": [pattern...]}
  The operator "pair" gives the array of its operands; an expression in a pattern is a default.
  Output: {"log": [...]}: the values printed; an operation starts with the entry {"op": n}.
-/
import SvelteCore.Command
import SvelteReactivity.StateExtCommand
import SvelteReactivity.Pkg04State05Programs

namespace SvelteReactivity.Pkg04State05.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

/-- The primitives of the executable: integers, `NaN`, `-0`, strings, Booleans and `null`. -/
inductive PV where
  | num (n : Int)
  | nan
  | nzero
  | str (s : String)
  | bool (b : Bool)
  | null
  deriving DecidableEq, Repr

/-- IsStrictlyEqual (ECMA-262 7.2.14) on the primitives of the executable (state.equality.strict). -/
def strictEq : PV → PV → Bool
  | .nan, _ => false
  | _, .nan => false
  | .nzero, .num n => n == 0
  | .num n, .nzero => n == 0
  | a, b => a == b

/-- ToNumber (ECMA-262 7.1.4) of a primitive, for strings of decimal digits. -/
def toNum : PV → PV
  | .str s => if s.isEmpty then .num 0 else match s.toInt? with | some n => .num n | none => .nan
  | .bool b => .num (if b then 1 else 0)
  | .null => .num 0
  | p => p

/-- The oracle of primitives. -/
def O : POracle PV where
  strictEq := strictEq
  sameValue := fun a b => decide (a = b)
  ofNat := fun n => .num n
  toU32 := fun p => match toNum p with | .num n => (n % 4294967296).toNat | _ => 0
  numIs := fun p n => match toNum p with | .num m => decide (m = n) | .nzero => n == 0 | _ => false
  isSymbol := fun _ => false

/-- No object is outside the runtime: every object of a program is created by it. -/
def T : TOracle PV where
  gop := fun _ _ => none
  has := fun _ _ => false
  inh := fun _ _ => none
  ext := fun _ => true
  keys := fun _ => []
  kind := fun _ => .other
  toJSON := fun _ => none
  entries := fun _ => []
  clone := fun _ => false
  cloneOf := fun a => a
  objProto := 0
  arrProto := 1

/-- The properties of the objects of the programs are writable and configurable, except the `length` of
  an array, which is writable: [[Set]] violates no invariant (ECMA-262 10.5.9). -/
def inv : PInv PV where
  set := fun _ _ => true
  del := fun _ _ => true
  keys := fun _ _ _ => true
  gop := fun _ _ _ => true
  define := fun _ _ _ => true

/-- The environment. -/
def E : Env PV :=
  { O := O, T := T, dev := true, fns := fun _ _ _ => M.pure .undef, toPrim := fun _ => M.throw .typeError, inv := inv }

/-- ToNumeric (ECMA-262 7.1.3) of a value; the objects of the tests have no numeric value. -/
def numOf : XJ PV → PV
  | .prim p => toNum p
  | _ => .nan

/-- Number::add, Number::subtract and Number::multiply (ECMA-262 6.1.6.1) on the primitives. -/
def arith (op : String) (a b : PV) : PV :=
  match a, b with
  | .nan, _ | _, .nan => .nan
  | _, _ =>
    let n (p : PV) : Int := match p with | .num n => n | _ => 0
    let neg (p : PV) : Bool := match p with | .num n => decide (n < 0) | .nzero => true | _ => false
    match op with
    | "+" => if a = .nzero ∧ b = .nzero then .nzero else .num (n a + n b)
    | "-" => if a = .nzero ∧ b = .num 0 then .nzero else .num (n a - n b)
    | "*" => if n a * n b = 0 ∧ neg a ≠ neg b then .nzero else .num (n a * n b)
    | _ => .nan

/-- ToString (ECMA-262 7.1.17) of a primitive. -/
def strOf : XJ PV → String
  | .prim (.num n) => toString n
  | .prim .nan => "NaN"
  | .prim .nzero => "0"
  | .prim (.str s) => s
  | .prim (.bool b) => if b then "true" else "false"
  | .prim .null => "null"
  | .undef => "undefined"
  | _ => "[object Object]"

/-- The binary operators of the tests. -/
def bin (op : String) (a b : XJ PV) : M PV (XJ PV) :=
  match op with
  | "pair" => allocObj (.ord true [(.idx 0, a), (.idx 1, b)] 2)
  | "===" => M.pure (.prim (.bool (xjEq O a b)))
  | "<" => M.pure (.prim (.bool (match numOf a, numOf b with
      | .nan, _ | _, .nan => false
      | x, y => decide ((match x with | .num n => n | _ => 0) < (match y with | .num n => n | _ => 0)))))
  | "+" => match a, b with
    | .prim (.str _), _ | _, .prim (.str _) => M.pure (.prim (.str (strOf a ++ strOf b)))
    | _, _ => M.pure (.prim (arith op (numOf a) (numOf b)))
  | _ => M.pure (.prim (arith op (numOf a) (numOf b)))

/-- A printed value: a primitive, or one string for every object. -/
def show1 : XJ PV → Json
  | .undef => .str "undefined"
  | .prim (.num n) => .num n
  | .prim .nan => .str "NaN"
  | .prim .nzero => .str "-0"
  | .prim (.str s) => .str s
  | .prim (.bool b) => .bool b
  | .prim .null => .null
  | _ => .str "[object]"

/-- Appends a line to the console log (instrumentation). -/
def logLine (s : String) : M PV Unit := fun h => .ret (.ok () { h with log := h.log ++ [s] })

/-- ECMAScript for the executable. -/
def J : JS PV where
  truthy := fun p => match p with
    | .num n => decide (n ≠ 0) | .nan => false | .nzero => false | .str s => !s.isEmpty | .bool b => b | .null => false
  isNull := fun p => decide (p = .null)
  bin := bin
  numeric := fun v => M.pure (.prim (numOf v))
  step := fun inc v => .prim (arith (if inc then "+" else "-") (numOf v) (.num 1))
  print := fun v => logLine (Json.compress (show1 v))
  thrown := fun x => .prim (.str (match x with | .typeError => "TypeError" | .rangeError => "RangeError" | .rt c => c))

/-! ### Programs of the input -/

instance : Inhabited (Pat PV) := ⟨.done⟩
instance : Inhabited (Ex PV) := ⟨.host (M.pure .undef)⟩
instance : Inhabited (M PV (XJ PV)) := ⟨M.pure .undef⟩

/-- A name of the input. -/
def nmOf (j : Json) : Nm :=
  match (j.getObjValAs? Nat "g").toOption with
  | some n => .g n
  | none => .l ((j.getObjValAs? Nat "l").toOption.getD 0)

/-- Allocates the objects of a JSON literal (an object or array literal). -/
partial def allocLit (j : Json) : M PV (XJ PV) :=
  match j with
  | .arr a => do
    let vs ← a.toList.mapM allocLit
    allocObj (.ord true ((List.range vs.length).zip vs |>.map (fun (i, v) => (PKey.idx i, v))) vs.length)
  | .obj kvs => do
    let ps ← kvs.toList.mapM (fun (k, v) => do let x ← allocLit v; pure (StateExt.Cmd.keyOf (.str k), x))
    allocObj (.ord false ps 0)
  | .num n => M.pure (.prim (.num (n.mantissa / (10 ^ n.exponent : Int))))
  | .str s => M.pure (.prim (.str s))
  | .bool b => M.pure (.prim (.bool b))
  | .null => M.pure (.prim .null)

/-- The iteration of `for`-`of` over an array (ECMA-262 23.1.5.1): the length is read before each
  element. -/
def iterOf : Iter PV := fun o => M.pure (fun i => do
  let l ← vGet E o PKey.length
  if i < O.toU32 (match l with | .prim p => p | _ => .num 0) then do let v ← vGet E o (.idx i); pure (some v) else pure none)

/-- The iteration of `for`-`in` over the own enumerable string keys (ECMA-262 14.7.5.9), for bodies that
  do not change the object. -/
def iterIn : Iter PV := fun o => do
  let ks ← vKeys E o
  pure (fun i => pure (ks[i]?.map (fun k => .prim (.str (match k with | .idx n => toString n | .str s => s | .sym _ => "")))))

/-- An expression that a pattern has as a default is a literal. -/
def litOf (j : Json) : M PV (XJ PV) :=
  if (j.getObjVal? "undef").isOk then M.pure .undef
  else if (j.getObjVal? "nan").isOk then M.pure (.prim .nan)
  else if (j.getObjVal? "nzero").isOk then M.pure (.prim .nzero)
  else allocLit ((j.getObjVal? "lit").toOption.getD .null)

/-- A pattern of the input. -/
partial def patOf (j : Json) : Pat PV :=
  match (j.getObjVal? "obj").toOption, (j.getObjVal? "arr").toOption with
  | some ps, _ => (StateExt.Cmd.arrOf ps).foldr (fun p rest => match StateExt.Cmd.arrOf p with
      | [k, q] => .take (fun v => vGet E v (StateExt.Cmd.keyOf k)) (patOf q) rest
      | [k, q, d] => .take (fun v => do
          let x ← vGet E v (StateExt.Cmd.keyOf k)
          if x = .undef then litOf d else pure x) (patOf q) rest
      | _ => rest) .done
  | _, some ps => (StateExt.Cmd.arrOf ps).zipIdx.foldr (fun (q, i) rest => .take (fun v => vGet E v (.idx i)) (patOf q) rest) .done
  | _, _ => .var (nmOf j)

/-- An expression of the input. -/
partial def exOf (j : Json) : Ex PV :=
  let undef : Ex PV := .host (M.pure .undef)
  match j with
  | .obj kvs => match kvs.toList with
    | [(op, a)] =>
      let l := StateExt.Cmd.arrOf a
      let at_ (i : Nat) : Json := l.getD i .null
      let e (i : Nat) : Ex PV := exOf (at_ i)
      match op with
      | "read" => .read (nmOf a)
      | "prop" => .prop (e 0) (StateExt.Cmd.keyOf (at_ 1))
      | "setProp" => .setProp (e 0) (StateExt.Cmd.keyOf (at_ 1)) (e 2)
      | "del" => .delProp (e 0) (StateExt.Cmd.keyOf (at_ 1))
      | "push" => .push (e 0) (e 1)
      | "asg" => .asg (nmOf (at_ 0)) (e 1)
      | "comp" => .comp (nmOf (at_ 0)) ((at_ 1).getStr?.toOption.getD "") (e 2)
      | "logic" => .logic (nmOf (at_ 0)) (match (at_ 1).getStr?.toOption with | some "&&" => .and | some "||" => .or | _ => .nullish) (e 2)
      | "upd" => .upd (nmOf (at_ 0)) ((at_ 1).getStr?.toOption == some "++") ((at_ 2).getBool?.toOption.getD false)
      | "asgPat" => .asgPat (patOf (at_ 0)) (e 1)
      | "decl" => .decl (nmOf (at_ 0)) (e 1)
      | "decl0" => .decl0 (nmOf a)
      | "declPat" => .declPat (patOf (at_ 0)) (e 1)
      | "forOf" => .forHead (patOf (at_ 0)) iterOf (e 1) (e 2)
      | "forIn" => .forHead (patOf (at_ 0)) iterIn (e 1) (e 2)
      | "seq" => match l.reverse with
        | [] => undef
        | x :: xs => xs.foldl (fun r y => .seq (exOf y) r) (exOf x)
      | "ite" => .ite (e 0) (e 1) (e 2)
      | "bin" => .bin ((at_ 0).getStr?.toOption.getD "") (e 1) (e 2)
      | "call" => .call (a.getNat?.toOption.getD 0)
      | "print" => l.foldr (fun y r => .seq (.print (exOf y)) r) undef
      | "derived" => .derived (exOf a)
      | "untrack" => .untrack (exOf a)
      | "attempt" => .attempt (exOf a)
      | _ => .host (litOf j)
    | _ => undef
  | _ => undef

/-- The memory of the memory cell of a state of the machine (sec-annex-d-lean-state-ext). -/
def memOf (st : St (SV PV)) : H PV :=
  match st.src.val cell with
  | .mem h => h
  | _ => ⟨[], [], 1, none, 0, false, [], [], [], []⟩

/-- The program of the input. -/
def progOf (j : Json) : Prog PV :=
  let fns := ((StateExt.Cmd.arrOf ((j.getObjVal? "fns").toOption.getD .null)).map exOf)
  let raws := ((StateExt.Cmd.arrOf ((j.getObjVal? "raw").toOption.getD .null)).map nmOf)
  let inner := (StateExt.Cmd.arrOf ((j.getObjVal? "inner").toOption.getD .null)).filterMap (·.getNat?.toOption)
  { js := J, raw := fun x => raws.contains x, fns := fun f => fns.getD f (.host (M.pure .undef)),
    inner := fun f => inner.contains f, limit := 1000 }

/-- The subcommand: runs the input on the machine and returns the log (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let C := progOf j
  let list (k : String) : List (Ex PV) := (StateExt.Cmd.arrOf ((j.getObjVal? k).toOption.getD .null)).map exOf
  let setup := exOf ((j.getObjVal? "setup").toOption.getD .null)
  let effects := list "effects"
  let h0 : H PV := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
  let eq : Nat → SV PV → SV PV → Bool := fun _ => svEq O
  let σ0 : Nat → SV PV := fun i => if i = cell then .mem h0 else .unset
  -- the bindings after the setup, computed by the same program as the machine runs
  let sl := ((eval E C 8 setup Slots.none h0).exec eq σ0).1.2
  let g : Graph (SV PV) := ⟨fun _ => .pure .missing,
    fun e => react .effect (toM (eval E C 8 (effects.getD e (.host (M.pure .undef)))) sl),
    effects.length, fun _ => none, fun _ => .user, fun _ _ => none, some eq, none, fun _ => false, .spec⟩
  let st0 := topRun g (top (toM (eval E C 8 setup) Slots.none)) (init g σ0)
  let step (st : St (SV PV)) : Except String (St (SV PV)) :=
    match flush g 2000 st with
    | .ok st' => .ok st'
    | _ => .error "the flush did not complete"
  let mark (n : Nat) : M PV Unit := logLine (Json.compress (Json.mkObj [("op", .num n)]))
  let st1 ← step (topRun g (top (mark 0)) st0)
  let (st2, _) ← (list "ops").foldlM (fun (acc : St (SV PV) × Nat) e => do
    let st := topRun g (top (mark acc.2)) acc.1
    let st ← step (topRun g (top (toM (eval E C 8 e) sl)) st)
    pure (st, acc.2 + 1)) (st1, 1)
  pure (Json.mkObj [("log", .arr ((memOf st2).log.map (fun l => (Json.parse l).toOption.getD .null)).toArray)])

/-- The commands of the package (`svelte-model pkg-04-state-05`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-05",
     summary := "run programs with state variables: declarations, assignments, destructuring, for heads, raw state (Annex D.1, package 04-state-05)",
     run := run }]

end SvelteReactivity.Pkg04State05.Cmd
