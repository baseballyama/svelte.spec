/-
  Annex D.6 (SvelteRender), render unification: the subcommand `render-unify` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-render-unify), used by
  `tools/gen-lean-render-unify-tests.js`.

  Input: `{"family": "spread", "element": {"input": bool, "option": bool, "custom": bool},
  "steps": [O, ...]}`, the successive lists of attributes and spread properties of an element
  with a spread attribute, in source order,
      O ::= [[key, V], ...]
      V ::= {"s": string} | {"n": int} | {"b": bool} | null | "undefined" | {"f": int}
  (`{"f": n}` is the function number `n`; SameValue is equality, so two functions are SameValue
  exactly when they have the same number). No key has a property setter (keys such as `data-*`)
  and normalization is the identity: the normalization of step 6.i of an HTML element that is not
  a custom element (ASCII lowercase, then the aliases) is not modelled, nor the lowercasing of
  names by setAttribute and removeAttribute of the DOM on such an element, so the generator uses
  keys that are their own normalization (sec-annex-d-render-unify-simplifications).

  Output: `{"steps": [{"attrs": [[name, string], ...], "events": [key, ...]}, ...]}`: for each
  step, the content attributes of the element after ApplySpreadAttributes (`Spread.apply`), sorted
  by name, with ToString of their values, and the keys whose event handler the step applies.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-unify).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteRender.UnifySpread

namespace SvelteRender.Unify.Cmd

open Lean SvelteRender.Unify.Spread

/-- The values of the executable (sec-annex-d-render-unify): Strings, integers, Booleans, null,
    undefined and functions with an identity. -/
inductive SV where
  | s (x : String)
  | n (x : Int)
  | b (x : Bool)
  | null
  | undef
  | f (id : Nat)
  deriving DecidableEq, Repr

/-- ToString of a value (ECMA-262 ToString) for the attribute value written by setAttribute
    (sec-applyspreadattributes step 6.m; a function is never written there, step 6.m). -/
def SV.str : SV → String
  | .s x => x
  | .n x => toString x
  | .b x => if x then "true" else "false"
  | .null => "null"
  | .undef => "undefined"
  | .f _ => "function"

/-- The oracle of the executable (sec-applyspreadattributes): SameValue is equality. -/
def so : SO SV where
  sameValue a b := decide (a = b)
  nullish v := v == .null || v == .undef
  isUndef v := v == .undef
  isFn v := match v with | .f _ => true | _ => false
  isStr v := match v with | .s _ => true | _ => false
  truthy v := match v with
    | .s x => x != "" | .n x => x != 0 | .b x => x | .null | .undef => false | .f _ => true
  null := .null
  undef := .undef
  empty := .s ""
  false_ := .b false
  classValue v := v

/-- The oracle of the executable satisfies the laws of `Lawful`. -/
theorem so_lawful : Lawful so where
  same_eq a b h := by simpa [so] using h
  null_nullish := by simp [so]
  undef_nullish := by simp [so]
  undef_isUndef := by simp [so]
  isUndef_nullish a h := by simp_all [so]

/-- A value from JSON (sec-annex-d-render-unify). -/
def svOf (j : Json) : Except String SV :=
  match j with
  | .null => pure .null
  | .str "undefined" => pure .undef
  | j => do
    if let .ok x := j.getObjValAs? String "s" then return .s x
    if let .ok x := j.getObjValAs? Int "n" then return .n x
    if let .ok x := j.getObjValAs? Bool "b" then return .b x
    if let .ok x := j.getObjValAs? Nat "f" then return .f x
    throw s!"unknown value {j.compress}"

/-- Insert into a list sorted by name: the content attributes of the output, in the order of the
    canonical DOM of the executable (sec-annex-d-render-unify-executable). -/
def insertByName (p : String × String) : List (String × String) → List (String × String)
  | [] => [p]
  | q :: qs => if p.1 < q.1 then p :: q :: qs else q :: insertByName p qs

/-- The family `spread` (sec-applyspreadattributes). -/
def runSpread (j : Json) : Except String Json := do
  let el ← j.getObjVal? "element"
  let E : EK := { input := (el.getObjValAs? Bool "input").toOption.getD false,
                  option := (el.getObjValAs? Bool "option").toOption.getD false,
                  custom := (el.getObjValAs? Bool "custom").toOption.getD false,
                  hasSetter := fun _ => false, norm := id }
  let steps ← j.getObjValAs? (Array Json) "steps"
  let objs ← steps.toList.mapM fun o => do
    let ps ← (fromJson? o : Except String (Array (String × Json)))
    ps.toList.mapM fun (k, v) => do pure (k, ← svOf v)
  let keys := (objs.flatMap (·.map (·.1))).eraseDups
  let mut st : ElS SV × BindEventsExt.Markup.Obj SV := (ElS.init, [])
  let mut out : Array Json := #[]
  for items in objs do
    let before := st.1.trace.length
    st := apply so E st.1 st.2 items
    let attrs := keys.foldl (fun acc k => match st.1.attrs k with
      | some v => insertByName (k, v.str) acc
      | none => acc) []
    let evs := (st.1.trace.drop before).filterMap fun o => match o.act with
      | .event _ => some o.key
      | _ => none
    out := out.push (Json.mkObj [("attrs", toJson (attrs.map fun (a, b) => [a, b])),
      ("events", toJson evs)])
  pure (Json.mkObj [("steps", Json.arr out)])

/-- The subcommand `render-unify` (sec-annex-d-core-executable, sec-annex-d-render-unify). -/
def run (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "family" with
  | "spread" => runSpread j
  | f => throw s!"unknown family {f}"

/-- A single input object, or an array of them, answered by an array (sec-annex-d-render-unify). -/
def runBatch (j : Json) : Except String Json :=
  match j with
  | .arr items => pure (Json.arr (items.map fun i => match run i with
      | .ok o => o
      | .error e => Json.mkObj [("error", Json.str e)]))
  | j => run j

/-- The subcommand `render-unify` (sec-annex-d-core-executable). -/
def unifyCommand : SvelteCore.Command :=
  { name := "render-unify"
    summary := "render unification: ApplySpreadAttributes on the attributes of an element"
    run := runBatch }

end SvelteRender.Unify.Cmd
