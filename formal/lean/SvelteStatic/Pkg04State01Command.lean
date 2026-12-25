/-
  Annex D.3 (sec-annex-d-core-executable), package 04-state-01: the subcommand
  `pkg-04-state-01` of `svelte-model`, which evaluates an expression with `eval`
  (Pkg04State01Runtime.lean), the function of the theorems about optional rune calls, shadowed rune
  names and the store subscription `$state` of a component with `runes: false`.

  Input (JSON):
    { "lang": "runes" | "legacy" | "js",
      "expr": <Es>,               the expression, as tools/lean-check/es.js writes the tree
      "objs": [<obj>...],         objects outside the runtime (as the subcommand `state-ext`)
      "vars": {name: <val>},      the bindings in scope
      "store": {name: <val>},     the values of the store subscriptions
      "calls": [[a, tag]...],     the callable objects: `ext a` returns the string
                                  `tag(arg,...)`, or `tag@id(arg,...)` when `this` has the property
                                  `id`
      "reaction": bool }          whether a reaction is running: the value of `$effect.tracking()`;
                                  `$effect.pending()` is 0, no async work is pending
  Output: {"value": json} or {"error": name}, with "warnings": the runtime warnings.
-/
import SvelteStatic.Pkg04State01Runtime
import SvelteReactivity.StateExtCommand

namespace SvelteStatic.Pkg04State01.Cmd

open Lean SvelteCore SvelteStatic.Es SvelteReactivity.StateExt SvelteReactivity.StateExt.Cmd

/-- ToString of a value, for the strings that the functions of the tests return
    (sec-annex-d-core-executable). -/
def str : XJ XP → String
  | .undef => "undefined"
  | .prim (.int n) => toString n
  | .prim (.str s) => s
  | .prim (.bool b) => toString b
  | .prim .null => "null"
  | _ => "[object Object]"

/-- The fields of a JSON object (sec-annex-d-core-executable). -/
def fields (j : Json) (k : String) : List (String × Json) :=
  match (j.getObjVal? k).toOption with
  | some (.obj kvs) => kvs.toList
  | _ => []

/-- The world of an input (sec-annex-d-core-executable): the store subscriptions are held in the
    sources `1`, `2`, ... in the order of `store`, and the eager version source is source `0`. -/
def world (j : Json) : World XP :=
  let objs := (arrOf (j.getObjValD "objs")).map objOf
  let E := envN objs [] 4
  let vars := fields j "vars"
  let stores := fields j "store"
  let calls := (arrOf (j.getObjValD "calls")).filterMap (fun p => match arrOf p with
    | [a, t] => match a.getNat?, t.getStr? with
      | .ok a, .ok t => some (a, t)
      | _, _ => none
    | _ => none)
  { E := E
    look := fun n => (vars.lookup n).map valOf
    global := fun _ => M.throw (.rt "ReferenceError")
    store := fun n => (stores.findIdx? (·.1 == n)).map (· + 1)
    eagerVersion := if boolAt j "reaction" false then some 0 else none
    nullish := fun v => decide (v = .undef) || decide (v = .prim .null)
    call := fun f => match f with
      | .ext a => (calls.lookup a).map (fun tag this args => do
          let id ← match this with
            | .undef => pure ""
            | o => do let i ← vGet E o (.str "id"); pure ("@" ++ str i)
          pure (.prim (.str (tag ++ id ++ "(" ++ ",".intercalate (args.map str) ++ ")"))))
      | _ => none
    key := fun s => keyOf (.str s)
    toKey := fun v => match v with
      | .prim (.int n) => if n ≥ 0 then .idx n.toNat else .str (toString n)
      | v => keyOf (.str (str v))
    lit := fun l => match l with
      | .string s => .prim (.str s)
      | .number t => match t.toInt? with
        | some n => .prim (.int n)
        | none => .prim (.str t)
      | .boolean b => .prim (.bool b)
      | .null => .prim .null
      | _ => .undef
    rune := fun r args => match r, args with
      | .effectTracking, [] => pure (.prim (.bool (boolAt j "reaction" false)))
      | .effectPending, [] => pure (.prim (.int 0))
      | _, _ => M.throw (.rt "unsupported rune")
    other := fun _ => M.throw (.rt "unsupported expression") }

/-- The command (sec-annex-d-core-executable): evaluates the expression with `eval` and prints the
    value as JSON; a proxy is printed as `"[proxy]"`. -/
def run (j : Json) : Except String Json := do
  let e : Es ← fromJson? (← j.getObjVal? "expr")
  let lang ← match (j.getObjValAs? String "lang").toOption with
    | some "runes" => pure Lang.runes
    | some "legacy" => pure Lang.legacy
    | some "js" => pure Lang.js
    | _ => throw "unknown lang"
  let objs := (arrOf (j.getObjValD "objs")).map objOf
  let stores := fields j "store"
  let h0 : H XP := ⟨[], [], stores.length + 1, none, 0, false, [], [], [], []⟩
  let σ : Nat → SV XP := fun s => match s with
    | 0 => .ver 0
    | s + 1 => match stores[s]? with
      | some (_, v) => .js (valOf v)
      | none => .unset
  let (r, _, _) := (eval (world j) lang e h0).exec (fun _ => svEq O) σ
  let warns (h : H XP) := ("warnings", Json.arr (h.warns.map Json.str).toArray)
  pure (match r with
    | .ok v h => Json.mkObj [("value", copyJson objs h 16 v), warns h]
    | .err e h => (errJson e).setObjVal! "warnings" (warns h).2)

/-- The commands of the package 04-state-01 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-04-state-01",
     summary := "evaluate an expression with optional rune calls, shadowed rune names or the store subscription $state (Annex D.5, package 04-state-01)",
     run := run }]

end SvelteStatic.Pkg04State01.Cmd
