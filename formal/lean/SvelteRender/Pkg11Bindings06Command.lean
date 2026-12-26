/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: the subcommand `bindings-forms` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: `{"dev", "transfer", "vars": [value], "els": [element], "steps": [step]}`. The values and the inputs have the JSON form of
  `bindings-page`; an element also has the number of its `form`. A bound select is `{"select": true, "var", "form", "multiple",
  "size", "default": expression, "options": [option]}`; an option is `{"value": expression, "kids", "disabled", "group", "selected"}`, or
  `{"each": variable, "option": option}`, whose expressions can be `{"item": true}`, or `{"if": variable, "then": [option]}`.
  `transfer` says whether the host has `DataTransfer`.

  Output: `{"states": [state]}`, the state after the mount and after each step: the variables, for each input its value, checkedness
  and files, for each select its options, and the number of warnings.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings05Command
import SvelteRender.Pkg11Bindings06Page

namespace SvelteRender.Pkg11Bindings06.Cmd

open Lean SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (Host Store Env Page El Ctl Kind Edit Tag clientEl)
open SvelteRender.Pkg11Bindings05.Cmd (Val ops host valOf exprOf elOf editOf)

/-- The number of the first object that a binding creates; the objects of a program have smaller numbers. -/
def firstNew : Nat := 1000000

/-- A new array of a binding: its `k`-th object. -/
def newArr (k : Nat) (l : List Val) : Val := .arr (firstNew + k) l

/-- A new empty FileList. -/
def newFiles (k : Nat) : Val := .files (firstNew + k) 0

/-- A FileList after the host has emptied it. -/
def emptied : Val → Val
  | .files i _ => .files i 0
  | v => v

/-- IsArray. -/
def isArr : Val → Bool
  | .arr _ _ => true
  | _ => false

/-- The environment of the generated tests. -/
def env (dev transfer : Bool) (n : Nat) (ctl : Nat → Ctl Val) (sel : Nat → Option (SelCtl Val)) (form : Nat → Option Nat) :
    FEnv Val where
  base := ⟨ops, host [], dev, n, ctl⟩
  sel := sel
  form := form
  isArr := isArr
  isUndef v := v == .undef
  newArr := newArr
  newFiles := if transfer then some newFiles else none
  emptied := emptied

/-! ## JSON -/

/-- An expression of an option: one of `bindings-page`, or the item of the `each` block. -/
def itemExpr (j : Json) : Except String (Store Val → Val → Val) := do
  if (j.getObjVal? "item").isOk then return fun _ x => x
  let f ← exprOf j
  return fun σ _ => f σ

/-- An option of the template, for a state and an item. -/
def optOf (j : Json) : Except String (Store Val → Val → OptT Val) := do
  let flag (k : String) := (j.getObjValAs? Bool k).toOption.getD false
  let value ← match j.getObjVal? "value" with
    | .ok v => some <$> itemExpr v
    | .error _ => pure none
  let kids ← ((j.getObjValAs? (List Json) "kids").toOption.getD []).mapM (fun k => match k with
    | .str s => return fun (_ : Store Val) (_ : Val) => Part.text s
    | _ => do
      let f ← itemExpr k
      return fun σ x => Part.expr (f σ x))
  return fun σ x => ⟨value.map (fun f => f σ x), kids.map (fun f => f σ x), flag "disabled", flag "group", flag "selected"⟩

/-- The options of a select in each state. The key of an option is its item, or its position in the template. -/
def optsOf (js : List Json) : Except String (Store Val → List (Val × OptT Val)) := do
  let parts ← (List.range js.length).mapM (fun n => do
    let j := js.getD n .null
    if let .ok b := j.getObjValAs? Nat "each" then
      let f ← optOf (← j.getObjVal? "option")
      return fun (σ : Store Val) => match σ b with
        | .arr _ xs => xs.map (fun x => (x, f σ x))
        | _ => []
    if let .ok b := j.getObjValAs? Nat "if" then
      let l ← j.getObjValAs? (List Json) "then"
      let fs ← l.mapM optOf
      return fun σ => if ops.toBool (σ b) then
        (List.range fs.length).filterMap (fun m => (fs[m]?).map (fun f => (Val.sym (1000 * (n + 1) + m), f σ .undef))) else []
    let f ← optOf j
    return fun σ => [(.sym n, f σ .undef)])
  return fun σ => parts.flatMap (fun f => f σ)

/-- The options with the first of each key: a keyed `each` block with two equal keys throws, so a `select` never has them. -/
def uniq : List (Val × OptT Val) → List (Val × OptT Val)
  | [] => []
  | x :: xs => x :: (uniq xs).filter (fun y => y.1 != x.1)

theorem uniq_nodup : ∀ l : List (Val × OptT Val), ((uniq l).map (·.1)).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
    · obtain ⟨y, h1, h2⟩ := List.mem_map.mp h
      have h3 : (y.1 != x.1) = true := (List.mem_filter.mp h1).2
      rw [h2] at h3; simp at h3
    · exact (uniq_nodup xs).sublist (List.Sublist.map _ List.filter_sublist)

/-- A bound select. -/
def selOf (j : Json) : Except String (SelCtl Val) := do
  let flag (k : String) := (j.getObjValAs? Bool k).toOption.getD false
  let dflt ← match j.getObjVal? "default" with
    | .ok v => some <$> exprOf v
    | .error _ => pure none
  let opts ← optsOf (← j.getObjValAs? (List Json) "options")
  return ⟨flag "multiple", !flag "size", fun σ => uniq (opts σ), dflt⟩

/-- A step. -/
def stepOf (j : Json) : Except String (Step Val) := do
  if let .ok s := j.getStr? then return if s == "flush" then .flush else .tick
  if let .ok b := j.getObjValAs? Nat "assign" then return .assign b (← valOf (← j.getObjVal? "to"))
  let silent := (j.getObjValAs? Bool "silent").toOption.getD false
  if let .ok ks := j.getObjValAs? (List Nat) "pick" then return .pick (← j.getObjValAs? Nat "el") ks (!silent)
  if let .ok k := j.getObjValAs? Nat "reset" then
    let ls ← ((j.getObjValAs? (List Json) "listeners").toOption.getD []).mapM (fun l => do
      let as ← ((l.getObjValAs? (List Json) "assigns").toOption.getD []).mapM (fun a => do
        return ((← a.getArrVal? 0 >>= fromJson? (α := Nat)), (← valOf (← a.getArrVal? 1))))
      return (⟨(l.getObjValAs? Bool "prevent").toOption.getD false, as⟩ : Lst Val))
    return .reset k ls
  let (i, x) ← editOf j
  return if silent then .silent i x else .user i x

/-- The JSON form of a value, as `Pkg11Bindings05.Cmd.valJ`; a FileList also says whether a binding created it. -/
def valJ : Val → Json
  | .files i n => .mkObj [("files", toJson n), ("new", toJson (decide (firstNew ≤ i)))]
  | v => Pkg11Bindings05.Cmd.valJ v

/-- The JSON form of a page. -/
def stateJ (E : FEnv Val) (nv : Nat) (p : FPage Val) : Json :=
  .mkObj [("vars", .arr ((List.range nv).map (fun i => valJ (p.base.vars i))).toArray),
    ("els", .arr ((List.range E.base.n).map (fun i =>
      match E.sel i with
      | some _ => Json.mkObj [("options", .arr ((p.sels i).opts.map (fun o =>
          Json.arr #[.str o.valueProp, .bool o.sel, .bool o.dflt])).toArray)]
      | none =>
        let e := p.base.els i
        Json.mkObj [("value", e.val E.base.H), ("checked", e.checkedness), ("files", (e.files.map valJ).getD .null)])).toArray),
    ("warnings", toJson p.warns.length),
    ("error", toJson (p.base.error.map Pkg11Bindings05.Err.code)),
    ("rejected", toJson (p.base.rejected.map Pkg11Bindings05.Err.code))]

/-- The run of an input. -/
def runForms (j : Json) : Except String Json := do
  let vars ← (← j.getObjValAs? (List Json) "vars").mapM valOf
  let js ← j.getObjValAs? (List Json) "els"
  let els ← js.mapM (fun j => do
    if (j.getObjVal? "select").isOk then
      return ((⟨.plain, ← j.getObjValAs? Nat "var", .absent, false⟩ : Ctl Val), (⟨"", [], []⟩ : Tag Val), some (← selOf j))
    let (c, t) ← elOf j
    return (c, t, none))
  let forms := js.map (fun j => (j.getObjValAs? Nat "form").toOption)
  let flag (k : String) := (j.getObjValAs? Bool k).toOption.getD false
  let E := env (flag "dev") (flag "transfer") els.length (fun i => ((els[i]?).map (·.1)).getD ⟨.plain, 0, .absent, false⟩)
    (fun i => (els[i]?).bind (·.2.2)) (fun i => (forms[i]?).join)
  let σ : Store Val := fun i => vars.getD i .undef
  let mk (i : Nat) : El Val := match els[i]? with
    | some (_, t, _) => clientEl ops σ (if t.type == "file" then some (.files (500000 + i) 0) else none) t
    | none => El.fresh "" [] (.dom []) none
  let steps ← ((j.getObjValAs? (List Json) "steps").toOption.getD []).mapM stepOf
  let p1 := mount E σ mk
  let (_, out) := steps.foldl (fun (acc : (FPage Val × Bool) × Array Json) s =>
    let q := micro E acc.1 s
    (q, acc.2.push (stateJ E vars.length q.1))) ((p1, false), #[stateJ E vars.length p1])
  return .mkObj [("states", .arr out)]

/-- The subcommand `bindings-forms` (sec-annex-d-render-pkg-11-06). -/
def formsCommand : SvelteCore.Command where
  name := "bindings-forms"
  summary := "run a page of forms with bound inputs and selects: options that change, default values, change events, form resets"
  run := runForms

end SvelteRender.Pkg11Bindings06.Cmd
