/-
  Annex D.1, package 06-props-06: the subcommand `pkg-06-props-06` of `svelte-model` (sec-annex-d-core-executable). It runs a parent with variables, a child with one prop,
  optionally a grandchild to which the child passes the prop with `bind:`, effects in each of them that read a property of the prop value, and mutations of the prop value, on the machine of
  `Theorems.lean`. Every operation is followed by a flush. ECMAScript is the executable instance of package 04-state-05 (`Pkg04State05.Cmd`).

  Input (JSON):
    { "vars": [{"kind": "state" | "raw" | "legacy" | "store", "value": json}...],     the variables and stores of the parent
      "attr": "none" | "undefined" | "value" | "getter" | "bind" | "store",            how the parent passes the prop; "value" passes the initial value of the variable
      "var": n, "bindable": b, "fallback": json?,
      "dev": b, "parent": b, "legacy": b,                                              development mode; whether the child has a parent component, and whether that is in legacy mode
      "grand": b,                                                                      whether the child creates a grandchild
      "readers": [["parent" | "child" | "grand", [key...], "keys"?]...],               one user effect each; with "keys" it reads Object.keys of the value
      "ops": [{"who": "child" | "grand", "path": [[form, key]...], "last": [form, key], "assign": json} | {..., "add": n}] }
    form ::= "name" | "literal" | "identifier" | "other"
  Output: {"created": [warning...], "first": [[reader, value]...], "ops": [{"set": n, "warnings": [...], "runs": [[reader, value]...], "error": b, "now": value}...]}: `created` are the warnings when the grandchild is
    created, `set` counts the calls of the setter of the parent's binding, `runs` are the effects that ran after the operation, with the values that they read, and `now` is what the member chain of the first reader gives then, read outside reactions. A value of the input may contain
    `{"$ref": n}`, the value of an earlier variable.
-/
import SvelteReactivity.Pkg04State05Command
import SvelteReactivity.Pkg06Props06

namespace SvelteReactivity.Pkg06Props06.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.Pkg04State05.Cmd (PV E O allocLit logLine show1 numOf arith memOf)
open SvelteReactivity.StateExt.Cmd (arrOf keyOf)

/-- A field of the input. -/
def at_ (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
/-- A Boolean of the input. -/
def flag (j : Json) (k : String) : Bool := (at_ j k).getBool?.toOption.getD false
/-- A string of the input. -/
def str (j : Json) (k : String) : String := (at_ j k).getStr?.toOption.getD ""

/-- What the setup creates: the source and the initial value of each variable, and the fallback value of the prop. -/
structure Setup where
  vars : List (Nat × XJ PV)
  fallback : Option (XJ PV)

/-- Allocates the objects of a JSON value; `{"$ref": n}` is the value of the variable `n`. -/
partial def alloc (vars : List (Nat × XJ PV)) (j : Json) : M PV (XJ PV) :=
  match j with
  | .arr a => do
    let vs ← a.toList.mapM (alloc vars)
    allocObj (.ord true ((List.range vs.length).zip vs |>.map (fun (i, v) => (PKey.idx i, v))) vs.length)
  | .obj kvs => match (j.getObjValAs? Nat "$ref").toOption with
    | some n => getVar (vars.getD n (0, .undef)).1
    | none => do
      let ps ← kvs.toList.mapM (fun (k, v) => do let x ← alloc vars v; pure (keyOf (.str k), x))
      allocObj (.ord false ps 0)
  | _ => allocLit j

/-- The setup: the declarations of the parent (sec-initializestatevariable; a store and a variable of a component in legacy mode hold the value as it is), and the fallback of the prop (sec-propvalue). -/
def setup (j : Json) : M PV Setup := do
  let vars ← (arrOf (at_ j "vars")).foldlM (fun (vars : List (Nat × XJ PV)) v => do
    let x ← alloc vars (at_ v "value")
    let s ← stateVar E (str v "kind" != "state") x
    pure (vars ++ [(s, x)])) []
  let fb ← match (j.getObjVal? "fallback").toOption with
    | none => pure none
    | some f => do
      let x ← allocLit f
      let x ← conv E (!flag j "bindable") x
      pure (some x)
  pure ⟨vars, fb⟩

/-- Whether the source of a variable uses SafeEquals. -/
def safe (j : Json) (n : Nat) : Bool := ["legacy", "store"].contains (str ((arrOf (at_ j "vars")).getD n .null) "kind")

/-- The setter of a binding to a variable: it counts its calls, and assigns the variable (state.decl.write, sec-store-subscription-assignment). -/
def setter (j : Json) (s : Nat) (n : Nat) (v : XJ PV) : M PV Unit := do
  logLine "\"set\""
  if safe j n then setSafe O s v
  else M.bind (setVarX E s (str ((arrOf (at_ j "vars")).getD n .null) "kind" == "raw") v) (fun _ => M.pure ())

/-- The attribute of the child. -/
def args (j : Json) (u : Setup) : Args PV :=
  let n := (at_ j "var").getNat?.toOption.getD 0
  let (s, x) := u.vars.getD n (0, .undef)
  match str j "attr" with
  | "undefined" => [(.str "value", .value .undef)]
  | "value" => [(.str "value", .value x)]
  | "getter" => [(.str "value", .getter (getVar s))]
  | "bind" => [(.str "value", .bind false (getVar s) (setter j s n))]
  | "store" => [(.str "value", .bind true (getVar s) (setter j s n))]
  | _ => []

/-- The property `value = fallback` of the pattern of the child. -/
def field (j : Json) (u : Setup) : Field PV := ⟨.str "value", .str "value", flag j "bindable", u.fallback, none⟩

/-- The child. -/
def child (j : Json) (u : Setup) : Inst PV := ⟨args j u, flag j "dev", true, flag j "parent", flag j "legacy"⟩

/-- The grandchild, whose parent is the child, a component in runes mode. -/
def grand (j : Json) (a : Arg PV) : Inst PV := ⟨[(.str "value", a)], flag j "dev", true, true, false⟩

/-- The property of the pattern of the grandchild. -/
def gfield : Field PV := ⟨.str "value", .str "value", true, none, none⟩

/-- A property of a member chain. -/
def keyEOf (j : Json) : KeyE :=
  let l := arrOf j
  ⟨match (l.getD 0 .null).getStr?.toOption with | some "name" => .name | some "literal" => .literal | some "identifier" => .identifier | _ => .other, keyOf (l.getD 1 .null)⟩

/-- The mutation of an operation; the objects of its right side are allocated first. -/
def opOf (j : Json) (u : Setup) (a : Arg PV) (op : Json) : M PV Unit := do
  let g := str op "who" == "grand"
  let upd ← match (op.getObjVal? "assign").toOption with
    | some v => do let x ← allocLit v; pure (Upd.assign x)
    | none => pure (Upd.update (fun x => M.pure (.prim (arith "+" (numOf x) (.num ((at_ op "add").getInt?.toOption.getD 0))))))
  let m (d : Field PV) : Mutation PV := ⟨.prop d, (arrOf (at_ op "path")).map keyEOf, keyEOf (at_ op "last"), upd, false⟩
  if g then mutate E (grand j a) (m gfield) else mutate E (child j u) (m (field j u))

/-- A property key as text. -/
def keyText : PKey → String
  | .str s => s
  | .idx n => toString n
  | .sym _ => ""

/-- The function of a reader: an effect of the parent, the child or the grandchild that reads a member chain. -/
def reader (j : Json) (u : Setup) (a : Arg PV) (i : Nat) (r : Json) : M PV Unit :=
  let l := arrOf r
  let root := match (l.getD 0 .null).getStr?.toOption with
    | some "child" => readLocal (args j u) (field j u)
    | some "grand" => readLocal (grand j a).args gfield
    | _ => getVar (u.vars.getD ((at_ j "var").getNat?.toOption.getD 0) (0, .undef)).1
  M.bind root (fun o => M.bind (walk E o ((arrOf (l.getD 1 .null)).map keyOf)) (fun v =>
    if (l.getD 2 .null) == .str "keys" then M.bind (vKeys E v) (fun ks => logLine (Json.compress (.arr #[.num i, .str (",".intercalate (ks.map keyText))])))
    else logLine (Json.compress (.arr #[.num i, show1 v]))))

/-- The value that a member chain of the prop has after an operation, read outside reactions: that of the first reader. -/
def now (j : Json) (u : Setup) (a : Arg PV) (r : Json) (h : H PV) (eq : Nat → SV PV → SV PV → Bool) (σ : Nat → SV PV) : Json :=
  match ((reader j u a 0 r (endRun h)).exec eq σ).1 with
  | .ok _ h' => ((h'.log.getLast?.bind (fun l => (Json.parse l).toOption)).map (fun l => (arrOf l).getD 1 .null)).getD .null
  | .err _ _ => .null

/-- The subcommand. -/
def run (j : Json) : Except String Json := do
  let h0 : H PV := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
  let σ0 : Nat → SV PV := fun i => if i = cell then .mem h0 else .unset
  let (r0, _, _) := (setup j h0).exec (fun _ => svEq O) σ0
  let .ok u h1 := r0 | throw "the setup threw an exception"
  let safes := (u.vars.zipIdx.filter (fun (_, n) => safe j n)).map (fun ((s, _), _) => s)
  let eq : Nat → SV PV → SV PV → Bool := fun s => if safes.contains s then safeEq O else svEq O
  let create := bindChild E (child j u) (field j u) false
  let (r1, _, _) := (create h1).exec eq σ0
  let .ok a _ := r1 | throw "the creation of the grandchild threw an exception"
  let readers := arrOf (at_ j "readers")
  let g : Graph (SV PV) := ⟨fun _ => .pure .missing, fun e => react .effect (reader j u a e (readers.getD e .null)), readers.length,
    fun _ => none, fun _ => .user, fun _ _ => none, some eq, none, fun _ => false, .spec⟩
  let step (st : St (SV PV)) : Except String (St (SV PV)) :=
    match flush g 2000 st with
    | .ok st' => .ok st'
    | _ => .error "the flush did not complete"
  let st0 := topRun g (top (M.bind (setup j) (fun _ => M.pure ()))) (init g σ0)
  let st0 := if flag j "grand" then topRun g (top (M.bind create (fun _ => M.pure ()))) st0 else st0
  let st1 ← step st0
  let entries (l : List String) : List Json := l.map (fun x => (Json.parse x).toOption.getD .null)
  let (_, out) ← (arrOf (at_ j "ops")).foldlM (fun (acc : St (SV PV) × List Json) op => do
    let h := memOf acc.1
    let body := opOf j u a op
    let err := match ((body (endRun h)).exec eq acc.1.src.val).1 with | .ok _ _ => false | .err _ _ => true
    let st ← step (topRun g (top body) acc.1)
    let h' := memOf st
    let log := entries (h'.log.drop h.log.length)
    let o := Json.mkObj [("set", .num (log.filter (· == .str "set")).length), ("warnings", .arr ((h'.warns.drop h.warns.length).map Json.str).toArray),
      ("runs", .arr (log.filter (· != .str "set")).toArray), ("error", .bool err), ("now", now j u a (readers.getD 0 .null) (memOf st) eq st.src.val)]
    pure (st, acc.2 ++ [o])) (st1, [])
  let h := memOf st1
  pure (Json.mkObj [("created", .arr (h.warns.map Json.str).toArray), ("first", .arr (entries h.log).toArray), ("ops", .arr out.toArray)])

/-- The commands of the package (`svelte-model pkg-06-props-06`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-06-props-06",
     summary := "mutations of prop values: updates, ownership warnings, and the call of the setter of a binding (Annex D.1, package 06-props-06)",
     run := run }]

end SvelteReactivity.Pkg06Props06.Cmd
