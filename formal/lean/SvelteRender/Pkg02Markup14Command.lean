/-
  Annex D.6 (SvelteRender), work package 02-markup-14: the subcommand `form-controls` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: `{"vars": [value], "els": [element], "steps": [step]}`. The values and expressions have the JSON form of `bindings-page`,
  the options that of `bindings-forms`. An element is

  * `{"items": [item], "options": [option], "size": bool, "own": [chunk], "sup": bool}`: a `select`; an item is `{"attr": name, "e": expression}`,
    `{"text": name, "s": text}`, `{"flag": name}` or `{"spread": [[name, expression]], "if": variable}`, whose object is empty while the
    variable is falsy; `own` is the content of a `selectedcontent` element in it, and `sup` whether the host supports it;
  * `{"content": [chunk]}`, `{"value": [chunk]}`, with `"default": expression`: a `textarea`; a chunk is a text or an expression;
  * `{"nodes": [node]}`: content; a node is a text, `{"e": expression}`, `{"tag", "attrs", "kids"}`, `{"block": [node]}` or
    `{"other": [node]}`.

  A step is `{"assign": variable, "to": value}`, `{"el", "pick": [position]}`, `{"el", "edit": text}`, `{"reset": true}`, `"flush"` or
  `"tick"`.

  Output: `{"states": [[state]]}`, the state of each element after the mount and after each step.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg11Bindings06Command
import SvelteRender.Pkg02Markup14Area
import SvelteRender.Pkg02Markup14Rich

namespace SvelteRender.Pkg02Markup14.Cmd

open Lean
open SvelteRender.Pkg11Bindings05 (Host Store exprText htmls DNode)
open SvelteRender.Pkg11Bindings05.Cmd (Val ops host valOf exprOf)
open SvelteRender.Pkg11Bindings06 (SelOps OptT)
open SvelteRender.Pkg11Bindings06.Cmd (isArr optsOf uniq uniq_nodup)

/-- The operations of the executable. -/
def sel : SelOps Val := ⟨ops, isArr, fun v => v == .undef⟩

/-- **The values of the executable satisfy the laws** (`Laws`). -/
theorem sel_laws : Laws sel where
  null_bool := rfl
  null_str _ := by simp [sel, ops]
  null_undef := rfl
  null_nullish := rfl
  undef_one a b ha hb := by
    have h1 : a = .undef := by simpa [sel] using ha
    have h2 : b = .undef := by simpa [sel] using hb
    rw [h1, h2]
  undef_nullish v h := by
    have h1 : v = .undef := by simpa [sel] using h
    rw [h1]; rfl

/-- The normalized name of an attribute (sec-applyattribute step 1). -/
def nameOf (n : String) : String := if n.toLower = "defaultvalue" then "defaultValue" else n.toLower

/-- An item of a start tag. -/
def itemOf (j : Json) : Except String (Item Val) := do
  if let .ok n := j.getObjValAs? String "attr" then return .attr (nameOf n) (← exprOf (← j.getObjVal? "e"))
  if let .ok n := j.getObjValAs? String "text" then return .text (nameOf n) (← j.getObjValAs? String "s")
  if let .ok n := j.getObjValAs? String "flag" then return .flag (nameOf n)
  let ps ← (← j.getObjValAs? (List Json) "spread").mapM (fun p => do
    return (nameOf (← p.getArrVal? 0 >>= Json.getStr?), (← exprOf (← p.getArrVal? 1))))
  let on : Store Val → Bool := match j.getObjValAs? Nat "if" with
    | .ok b => fun σ => ops.toBool (σ b)
    | .error _ => fun _ => true
  return .spread (fun σ => if on σ then ps.map (fun p => (p.1, p.2 σ)) else [])

/-- A chunk. -/
def chunkOf (j : Json) : Except String (Chunk (Store Val → Val)) :=
  match j.getStr? with
  | .ok s => return .text s
  | .error _ => .expr <$> exprOf j

/-- A node of rich content, evaluated in the state `σ`. -/
partial def rnodeOf (σ : Store Val) (j : Json) : Except String RNode := do
  if let .ok s := j.getStr? then return .text s
  if let .ok e := j.getObjVal? "e" then return .expr (exprText ops ((← exprOf e) σ))
  let kids (k : String) : Except String (List RNode) := do (← j.getObjValAs? (List Json) k).mapM (rnodeOf σ)
  if (j.getObjVal? "block").isOk then return .block (← kids "block")
  if (j.getObjVal? "other").isOk then return .other (← kids "other")
  let as ← ((j.getObjValAs? (List Json) "attrs").toOption.getD []).mapM (fun a => do
    return ((← a.getArrVal? 0 >>= Json.getStr?), (← a.getArrVal? 1 >>= Json.getStr?)))
  return .el (← j.getObjValAs? String "tag") as (← kids "kids")

/-- An element of the page. -/
inductive Elem where
  | sel (sup : Bool) (C : SC Val String) (has : Bool)
  | area (T : AreaT Val)
  | nodes (sup : Bool) (ns : List RNode)

/-- An element from its JSON form; the state `σ` of the mount is that of rich content. -/
def elemOf (σ : Store Val) (j : Json) : Except String Elem := do
  let flag (k : String) := (j.getObjValAs? Bool k).toOption.getD false
  if let .ok ns := j.getObjValAs? (List Json) "nodes" then return .nodes (flag "sup") (← ns.mapM (rnodeOf σ))
  let chunks (k : String) : Except String (List (Chunk (Store Val → Val))) := do
    ((j.getObjValAs? (List Json) k).toOption.getD []).mapM chunkOf
  if let .ok is := j.getObjValAs? (List Json) "items" then
    let opts ← optsOf (← j.getObjValAs? (List Json) "options")
    let own ← chunks "own"
    let T : SelT Val := ⟨← is.mapM itemOf, !flag "size", fun σ => uniq (opts σ)⟩
    return .sel (flag "sup") ⟨T, fun σ k => ((T.opts σ).find? (fun kt => kt.1 = k)).elim "" (fun kt => kt.2.text ops),
      fun σ => String.join (own.map (Chunk.at ops σ)), ""⟩ (j.getObjVal? "own").isOk
  let dflt ← match j.getObjVal? "default" with
    | .ok v => some <$> exprOf v
    | .error _ => pure none
  if (j.getObjVal? "value").isOk then return .area ⟨.value (← chunks "value"), dflt⟩
  return .area ⟨.content (← chunks "content"), dflt⟩

/-- A step of the page. -/
inductive PStep where
  | assign (b : Nat) (v : Val)
  | pick (el : Nat) (ks : List Nat)
  | edit (el : Nat) (s : String)
  | reset
  | flush
  | tick

/-- A step. -/
def stepOf (j : Json) : Except String PStep := do
  if let .ok s := j.getStr? then return if s == "flush" then .flush else .tick
  if let .ok b := j.getObjValAs? Nat "assign" then return .assign b (← valOf (← j.getObjVal? "to"))
  if (j.getObjVal? "reset").isOk then return .reset
  let i ← j.getObjValAs? Nat "el"
  if let .ok ks := j.getObjValAs? (List Nat) "pick" then return .pick i ks
  return .edit i (← j.getObjValAs? String "edit")

/-- The step of the element `i`, a `select`. -/
def PStep.sel (i : Nat) : PStep → List (Step Val)
  | .assign b v => [.assign b v]
  | .pick j ks => if i = j then [.pick ks] else []
  | .edit _ _ => []
  | .reset => [.reset]
  | .flush => [.flush]
  | .tick => [.tick]

/-- The step of the element `i`, a `textarea`. -/
def PStep.area (i : Nat) : PStep → List (AStep Val)
  | .assign b v => [.assign b v]
  | .pick _ _ => []
  | .edit j s => if i = j then [.edit s] else []
  | .reset => [.reset]
  | .flush => [.flush]
  | .tick => [.flush]

/-- The state of an element after the steps `l`. -/
def stateJ (σ : Store Val) (i : Nat) (l : List PStep) : Elem → Json
  | .sel sup C has =>
    let q := srun sup Cmd.sel C σ (l.flatMap (PStep.sel i))
    .mkObj ([("options", .arr (q.pg.st.opts.map (fun o => Json.arr #[.str o.valueProp, .bool o.sel, .bool o.dflt])).toArray),
      ("texts", .arr (q.pg.st.opts.map (fun o => Json.str o.text)).toArray),
      ("attrs", .arr ((domAttrs ops q.pg.st.attrs).map (fun a => Json.arr #[.str a.1, .str a.2])).toArray),
      ("warnings", toJson q.pg.warns)] ++ if has then [("selectedcontent", .str q.clone)] else [])
  | .area T =>
    let p := aafter ops (host []) T σ (l.flatMap (PStep.area i))
    .mkObj [("value", .str (p.st.el.val (host []))), ("defaultValue", .str p.st.el.dflt)]
  | .nodes sup ns =>
    .mkObj [("created", .str (htmls (createL sup .body ns))), ("parsed", .str (htmls (parseL sup .body (treeL ns)))),
      ("hydrated", match hydL sup ns (parseL sup .body (treeL ns)) with
        | some (ds, []) => .str (htmls ds)
        | _ => .null)]

/-- The run of an input. -/
def runControls (j : Json) : Except String Json := do
  let vars ← (← j.getObjValAs? (List Json) "vars").mapM valOf
  let σ : Store Val := fun i => vars.getD i .undef
  let els ← (← j.getObjValAs? (List Json) "els").mapM (elemOf σ)
  let steps ← ((j.getObjValAs? (List Json) "steps").toOption.getD []).mapM stepOf
  return .mkObj [("states", .arr ((List.range (steps.length + 1)).map (fun n =>
    Json.arr (els.zipIdx.map (fun e => stateJ σ e.2 (steps.take n) e.1)).toArray)).toArray)]

/-- The subcommand `form-controls` (sec-annex-d-render-pkg-02-14). -/
def controlsCommand : SvelteCore.Command where
  name := "form-controls"
  summary := "run select and textarea elements whose values are attributes, spread attributes or content, and render rich option content"
  run := runControls

end SvelteRender.Pkg02Markup14.Cmd
