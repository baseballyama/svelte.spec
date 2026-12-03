/-
  Annex D.6 (SvelteRender), components: the subcommand `render-components` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-render-components).

  Input (JSON), mode "tree" (the default):
    { "tree": <T>,                       -- the root component
      "steps": [{"0": 0, "1": null}, ...],  -- the keys of the slots (state number -> key or null)
                                         -- at the mount (step 0) and at each later step
      "context": [["a", 1], ...] | null,  -- the `context` option of mount, if any
      "caller": [[["a", 1], ...] | null, ...] } -- the context maps of the component that calls
                                         -- `mount`, from it outwards (null: not created)
    T    ::= {"comp": {"script": [S, ...], "body": [T, ...]}} | {"slot": {"s": n, "alts": [T, ...]}}
    S    ::= ["set", key, int] | ["get", key] | ["has", key] | ["all"] | ["log"] | ["pre"]
           | ["onMount", cleanup] | ["onDestroy"] | ["effect", teardown]
  Output: { "phases": [mount and its flush, each step and its flush, unmount],
            "dom": [the instances whose content is in the document after each phase] }, each
  phase a list of events {"k": "init"|"got"|"had"|"keys"|"run"|"teardown"|"removed", "c": path,
  "r": n, "v": int|null, "b": bool, "ks": [key]}, each element of "dom" a list of paths in
  document order (`instPaths`, empty after `unmount`).

  Mode "head": { "mode": "head", "head": <H> } with
    H ::= {"comp": [H, ...]} | {"head": [["title", s] | ["other", s], ...]} | {"node": [H, ...]}
  Output: { "items": [["title", s] | ["other", s], ...] (in the order of instantiation),
            "title": s | null }.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.ComponentsMisc
import SvelteRender.ComponentsDom
import SvelteCore.Command

namespace SvelteRender.Comp.Cmd

open Lean

/-- The statement of a JSON array (sec-annex-d-render-components). -/
def parseStmt (j : Json) : Except String (Stmt String Int) := do
  let a ← j.getArr?
  let name ← (a[0]?.getD Json.null).getStr?
  let arg (i : Nat) : Json := a[i]?.getD Json.null
  match name with
  | "set" => return .set (← (arg 1).getStr?) (← (arg 2).getInt?)
  | "get" => return .get (← (arg 1).getStr?)
  | "has" => return .has (← (arg 1).getStr?)
  | "all" => return .all
  | "log" => return .log
  | "pre" => return .pre
  | "onMount" => return .onMount (← (arg 1).getBool?)
  | "onDestroy" => return .onDestroy
  | "effect" => return .effect (← (arg 1).getBool?)
  | s => throw s!"unknown statement {s}"

/-- A template from JSON, with a depth bound (sec-annex-d-render-components-executable). -/
def parseTmpl : Nat → Json → Except String (Tmpl String Int)
  | 0, _ => throw "template too deep"
  | n + 1, j =>
    match j.getObjVal? "comp" with
    | .ok c => do
      let script ← (← c.getObjVal? "script").getArr?
      let body ← (← c.getObjVal? "body").getArr?
      let ss ← script.toList.mapM parseStmt
      let bs ← body.toList.mapM (parseTmpl n)
      return .comp ss bs
    | .error _ => do
      let sl ← j.getObjVal? "slot"
      let s ← (← sl.getObjVal? "s").getNat?
      let alts ← (← sl.getObjVal? "alts").getArr?
      let as ← alts.toList.mapM (parseTmpl n)
      return .slot s as

/-- The keys of a step: state number to key, `none` for null or absent (sec-createbranchslot:
    undefined and null select no branch). -/
def parseKeys (j : Json) : Except String (List (Nat × Option Nat)) := do
  let o ← j.getObj?
  o.toList.mapM fun (k, v) => do
    let n ← match k.toNat? with
      | some n => pure n
      | none => throw s!"bad state {k}"
    match v with
    | .null => pure (n, none)
    | _ => pure (n, some (← v.getNat?))

/-- The keys as a function (sec-annex-d-render-components-executable). -/
def keysFn (l : List (Nat × Option Nat)) (s : Nat) : Option Nat :=
  match l.lookup s with
  | some k => k
  | none => none

/-- A path as JSON (sec-annex-d-render-components-executable). -/
def pathJson (c : Path) : Json := Json.arr (c.toArray.map (fun (n : Nat) => toJson n))

/-- An event as JSON (sec-annex-d-render-components-executable). -/
def evJson : Ev String Int → Json
  | .init c r => Json.mkObj [("k", "init"), ("c", pathJson c), ("r", toJson r)]
  | .got c r v => Json.mkObj [("k", "got"), ("c", pathJson c), ("r", toJson r),
      ("v", match v with | some i => toJson i | none => Json.null)]
  | .had c r b => Json.mkObj [("k", "had"), ("c", pathJson c), ("r", toJson r), ("b", Json.bool b)]
  | .keys c r ks => Json.mkObj [("k", "keys"), ("c", pathJson c), ("r", toJson r),
      ("ks", Json.arr (ks.toArray.map Json.str))]
  | .run c r => Json.mkObj [("k", "run"), ("c", pathJson c), ("r", toJson r)]
  | .teardown c r => Json.mkObj [("k", "teardown"), ("c", pathJson c), ("r", toJson r)]
  | .removed c => Json.mkObj [("k", "removed"), ("c", pathJson c)]

/-- The events of a phase as JSON (sec-annex-d-render-components-executable). -/
def evsJson (es : List (Ev String Int)) : Json := Json.arr (es.toArray.map evJson)

/-- The phases of a run (sec-annex-d-render-components): `mount` and the first flush, each later
    step (`step`), then `unmount`. -/
def runSteps (t : Tmpl String Int) (caller : List (Option (CMap String Int)))
    (opt : Option (CMap String Int)) : List (Nat → Option Nat) → List (List (Ev String Int))
  | [] => []
  | σ0 :: rest =>
    let m := mount σ0 caller opt t
    let f := flushL m.2
    let rec go (effs : List (Eff String Int)) : List (Nat → Option Nat) → List (List (Ev String Int))
      | [] => [unmount effs]
      | σ :: more =>
        let x := step σ effs
        x.1 :: go x.2 more
    (m.1 ++ f.1) :: go f.2 rest

/-- A head item from JSON (sec-annex-d-render-components-executable). -/
def parseHItem (j : Json) : Except String HItem := do
  let a ← j.getArr?
  let k ← (a[0]?.getD Json.null).getStr?
  let s ← (a[1]?.getD Json.null).getStr?
  match k with
  | "title" => return .title s
  | _ => return .other s

/-- A head template from JSON, with a depth bound (sec-annex-d-render-components-executable). -/
def parseHNode : Nat → Json → Except String HNode
  | 0, _ => throw "head template too deep"
  | n + 1, j =>
    match j.getObjVal? "comp", j.getObjVal? "head", j.getObjVal? "node" with
    | .ok c, _, _ => do return .comp (← (← c.getArr?).toList.mapM (parseHNode n))
    | _, .ok h, _ => do return .head (← (← h.getArr?).toList.mapM parseHItem)
    | _, _, .ok c => do return .node (← (← c.getArr?).toList.mapM (parseHNode n))
    | _, _, _ => throw "bad head template"

/-- A head item as JSON (sec-annex-d-render-components-executable). -/
def hitemJson : HItem → Json
  | .title s => Json.arr #["title", s]
  | .other s => Json.arr #["other", s]

/-- A context map from JSON: a list of key and integer pairs (sec-getcontextmap). -/
def parseMap (c : Json) : Except String (CMap String Int) := do
  let es ← c.getArr?
  es.toList.mapM fun e => do
    let a ← e.getArr?
    pure ((← (a[0]?.getD Json.null).getStr?), (← (a[1]?.getD Json.null).getInt?))

/-- The command (sec-annex-d-render-components-executable): mode `head` gives the content of
    `document.head` after InstantiateHead runs for the `svelte:head` elements in the order of
    instantiation (`headAfter`, `instHeads`) and the title; mode `tree` gives the phases of a run
    and the instances in the document after each (`instPaths`). -/
def runComponents (j : Json) : Except String Json := do
  let mode := (j.getObjValAs? String "mode").toOption.getD "tree"
  if mode == "head" then
    let h ← parseHNode 64 (← j.getObjVal? "head")
    let items := headAfter [] (instHeads h)
    return Json.mkObj [("items", Json.arr (items.toArray.map hitemJson)),
      ("title", match lastTitle items with | some s => Json.str s | none => Json.null)]
  else
    let t ← parseTmpl 64 (← j.getObjVal? "tree")
    let steps ← (← j.getObjVal? "steps").getArr?
    let ks ← steps.toList.mapM parseKeys
    let opt ← match j.getObjVal? "context" with
      | .ok .null | .error _ => pure none
      | .ok c => some <$> parseMap c
    let caller ← match j.getObjVal? "caller" with
      | .ok .null | .error _ => pure []
      | .ok c => do
        (← c.getArr?).toList.mapM fun m => match m with
          | .null => pure none
          | _ => some <$> parseMap m
    let phases := runSteps t caller opt (ks.map keysFn)
    let dom := (ks.map keysFn).map (fun σ => instPaths σ [] t) ++ [[]]
    return Json.mkObj [("phases", Json.arr (phases.toArray.map evsJson)),
      ("dom", Json.arr (dom.toArray.map (fun l => Json.arr (l.toArray.map pathJson))))]

/-- The subcommand `render-components` (sec-annex-d-core-executable). -/
def componentsCommand : SvelteCore.Command :=
  { name := "render-components"
    summary := "components: context, lifecycle, branch slots and head order of an instance tree"
    run := runComponents }

end SvelteRender.Comp.Cmd
