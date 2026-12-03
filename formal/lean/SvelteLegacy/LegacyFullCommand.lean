/-
  Annex D (SvelteLegacy, legacy-full): the subcommands `legacy-lifecycle`, `legacy-dynamic`,
  `legacy-self`, `legacy-chain`, `legacy-handlers`, `legacy-api`, `legacy-props` and
  `legacy-bubble` of `svelte-model` (sec-annex-d-legacy-full-executable).

  The executable cannot evaluate JavaScript. The callbacks of `legacy-lifecycle` are tiny bodies
  (`TinyWrite`, as for `legacy-reactive`); components are names, and the truthy ones are listed.
-/
import SvelteLegacy.LegacyFullTree
import SvelteLegacy.LegacyFullDynamic
import SvelteLegacy.LegacyFullApi
import SvelteLegacy.LegacyFullProps
import SvelteLegacy.Command

namespace SvelteLegacy.LegacyFull

open Lean (Json FromJson ToJson toJson)

/-! ## legacy-lifecycle -/

/-- The role of a name of the input (sec-annex-d-legacy-full-executable). -/
def roleOf? : String → Option Role
  | "S" => some .script
  | "R" => some .reactive
  | "B" => some .before
  | "T" => some .template
  | "M" => some .mount
  | "A" => some .after
  | _ => none

/-- An instance of the input tree, in preorder, with its number of children. -/
structure CompRow where
  id : Nat
  r : Bool
  b : Bool
  m : Bool
  a : Bool
  n : Nat
deriving FromJson, Inhabited

mutual
/-- The instance tree from its rows in preorder (fuel: the number of rows). -/
def treeOf : Nat → List CompRow → Option (Comp × List CompRow)
  | 0, _ => none
  | _, [] => none
  | f + 1, row :: rest => do
    let (cs, rest') ← treesOf f row.n rest
    pure (.mk row.id row.r row.b row.m row.a cs, rest')
/-- `k` instance trees. -/
def treesOf : Nat → Nat → List CompRow → Option (List Comp × List CompRow)
  | _, 0, rows => some ([], rows)
  | 0, _ + 1, _ => none
  | f + 1, k + 1, rows => do
    let (c, rest) ← treeOf (f + 1) rows
    let (cs, rest') ← treesOf f k rest
    pure (c :: cs, rest')
end

/-- What an entry reads, or the writes of a callback, keyed by instance and role. -/
structure RoleRow where
  id : Nat
  role : String
  sigs : List String := []
  body : List SvelteLegacy.TinyWrite := []
deriving FromJson, Inhabited

/-- The input of `legacy-lifecycle` (sec-annex-d-legacy-full-executable). -/
structure LifecycleInput where
  tree : List CompRow
  rows : List RoleRow
  env : List (String × Int)
  steps : List (List (String × Int))
  fuel : Nat := 50
deriving FromJson

/-- The runs of a segment of the trace as JSON: label and the values read. -/
def runsOut (c : Comp) (seg : List (Nat × List (Option Int))) : Json :=
  Json.arr <| seg.toArray.filterMap fun (i, vals) => ((flatC c)[i]?).map fun (id, role) =>
    Json.mkObj [("id", toJson id), ("role", Json.str role.name),
      ("vals", Json.arr (vals.toArray.map fun v => match v with
        | some x => toJson x
        | none => Json.null))]

/-- `svelte-model legacy-lifecycle` (sec-annex-d-legacy-full-executable): the runs of `mount` and
    of the flush after it, and of the flush after the writes of each step, with the values of the
    sources after each flush and whether a flush ran out of rounds. -/
def legacyLifecycle (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String LifecycleInput)
  let some (c, []) := treeOf (inp.tree.length + 1) inp.tree | throw "invalid tree"
  let reads : Lab → List String := fun (id, role) =>
    match inp.rows.find? (fun r => r.id == id && roleOf? r.role == some role) with
    | some r => r.sigs
    | none => []
  let effs := effsOf reads c
  let body : Nat → (String → Option Int) → List (String × Int) := fun i env =>
    match (flatC c)[i]? with
    | none => []
    | some (id, role) =>
      match inp.rows.find? (fun r => r.id == id && roleOf? r.role == some role) with
      | none => []
      | some r =>
        (r.body.foldl (fun (acc : (String → Int) × List (String × Int)) w =>
          let v := SvelteLegacy.evalWrite acc.1 w
          (fun s => if s = w.target then v else acc.1 s, acc.2 ++ [(w.target, v)]))
          (fun s => (env s).getD 0, [])).2
  let env0 : String → Option Int := fun s => inp.env.lookup s
  let names := inp.env.map Prod.fst
  let snap (st : LState String Int) : Json := Json.mkObj (names.map fun n =>
    (n, match st.env n with | some v => toJson v | none => Json.null))
  let seg (a b : LState String Int) : List (Nat × List (Option Int)) :=
    (b.trace.drop a.trace.length).zip (b.seen.drop a.seen.length)
  let st0 := start env0
  let st1 := flushL effs body inp.fuel (creation effs body st0)
  let initOut := runsOut c (seg st0 st1)
  let (_, outs) := inp.steps.foldl (fun (acc : LState String Int × List (Json × Json × Bool)) ws =>
    let st := flushL effs body inp.fuel (external effs ws acc.1)
    (st, acc.2 ++ [(runsOut c (seg acc.1 st), snap st, pending effs st)])) (st1, [])
  pure <| Json.mkObj [
    ("init", initOut),
    ("creation", toJson ((creation effs body st0).trace.length)),
    ("initEnv", snap st1),
    ("initExceeded", toJson (pending effs st1)),
    ("steps", Json.arr (outs.toArray.map fun (r, _, _) => r)),
    ("envs", Json.arr (outs.toArray.map fun (_, e, _) => e)),
    ("exceeded", Json.arr (outs.toArray.map fun (_, _, x) => toJson x))]

/-! ## legacy-dynamic -/

/-- The input of `legacy-dynamic`: the successive values of the component expression, as names,
    and the names of the truthy values (the components). -/
structure DynInput where
  values : List String
  truthy : List String
deriving FromJson

/-- An action of the block as JSON. -/
def dynActJson : DynAct String → Json
  | .create c n => Json.mkObj [("act", "create"), ("c", Json.str c), ("n", toJson n)]
  | .destroy c n => Json.mkObj [("act", "destroy"), ("c", Json.str c), ("n", toJson n)]

/-- `svelte-model legacy-dynamic` (sec-annex-d-legacy-full-executable): what the block of a
    `svelte:component` element does at its first run and at each later value (`dynInit`,
    `dynStep`, sec-legacy-svelte-component-runtime), and what the server renders. -/
def legacyDynamic (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String DynInput)
  let tb : String → Bool := fun v => inp.truthy.contains v
  let sv : String → String → Bool := (· == ·)
  match inp.values with
  | [] => throw "no values"
  | v0 :: vs =>
    let st0 := dynInit tb v0
    let (_, outs) := vs.foldl (fun (acc : DynState String × List Json) v =>
      let st := dynStep tb sv acc.1 v
      (st, acc.2 ++ [Json.arr ((st.log.drop acc.1.log.length).toArray.map dynActJson)])) (st0, [])
    pure <| Json.mkObj [
      ("init", Json.arr (st0.log.toArray.map dynActJson)),
      ("steps", Json.arr outs.toArray),
      ("server", match dynServer tb v0 with | some c => Json.str c | none => Json.null)]

/-! ## legacy-self -/

mutual
/-- A node of a template from its prefix encoding (sec-annex-d-legacy-full-executable). -/
def nodeOf : Nat → List Json → Option (SNode × List Json)
  | 0, _ => none
  | _, [] => none
  | f + 1, tag :: rest =>
    match tag.getStr?.toOption, rest with
    | some "text", s :: r => do pure (.text (← s.getStr?.toOption), r)
    | some "n", r => some (.showN, r)
    | some "elem", t :: k :: r => do
      let (cs, r') ← nodesOf f (← k.getNat?.toOption) r
      pure (.elem (← t.getStr?.toOption) cs, r')
    | some "if", k :: ny :: r => do
      let (y, r1) ← nodesOf f (← ny.getNat?.toOption) r
      match r1 with
      | nn :: r2 =>
        let (no, r3) ← nodesOf f (← nn.getNat?.toOption) r2
        pure (.ifGt (← k.getInt?.toOption) y no, r3)
      | [] => none
    | some "each", k :: nb :: r => do
      let (b, r') ← nodesOf f (← nb.getNat?.toOption) r
      pure (.each (← k.getNat?.toOption) b, r')
    | some "key", nb :: r => do
      let (b, r') ← nodesOf f (← nb.getNat?.toOption) r
      pure (.key b, r')
    | some "self", d :: r => do pure (.self (← d.getInt?.toOption), r)
    | _, _ => none
/-- `k` nodes. -/
def nodesOf : Nat → Nat → List Json → Option (List SNode × List Json)
  | _, 0, toks => some ([], toks)
  | 0, _ + 1, _ => none
  | f + 1, k + 1, toks => do
    let (c, r) ← nodeOf (f + 1) toks
    let (cs, r') ← nodesOf f k r
    pure (c :: cs, r')
end

/-- The input of `legacy-self`: the template in prefix encoding with its number of top-level
    nodes, the prop values and the bound on nested instances. -/
structure SelfInput where
  count : Nat
  tokens : List Json
  ns : List Int
  fuel : Nat := 20
deriving FromJson

/-- `svelte-model legacy-self` (sec-annex-d-legacy-full-executable): whether the placement of the
    `svelte:self` elements is valid (`placementOk`, legacy.svelte-self.early.placement), whether
    the template is well guarded (`wellGuardedL`), and the HTML of the component for each prop
    value (`renderSelf`, or null when the recursion exceeds the bound). -/
def legacySelf (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String SelfInput)
  let some (tpl, []) := nodesOf (inp.tokens.length + 1) inp.count inp.tokens | throw "invalid template"
  pure <| Json.mkObj [
    ("placement", toJson (placementOk tpl)),
    ("wellGuarded", toJson (wellGuardedL false tpl)),
    ("html", Json.arr (inp.ns.toArray.map fun n => match renderSelf tpl inp.fuel n with
      | some s => Json.str s
      | none => Json.null))]

/-! ## legacy-chain and legacy-handlers -/

/-- A modifier function from its name. -/
def lfnOf? : String → Option LFn
  | "preventDefault" => some .preventDefault
  | "stopPropagation" => some .stopPropagation
  | "stopImmediatePropagation" => some .stopImmediatePropagation
  | "self" => some .self
  | "trusted" => some .trusted
  | "once" => some .once
  | _ => none

/-- The input of `legacy-chain`: the modifier functions, outermost first, and the events. -/
structure ChainInput where
  fns : List String
  events : List Ev
deriving FromJson

/-- `svelte-model legacy-chain` (sec-annex-d-legacy-full-executable): what each call of the
    composed handler does (`chainRuns`, legacy.api.modifiers). -/
def legacyChain (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String ChainInput)
  let some ws := inp.fns.mapM lfnOf? | throw "unknown modifier function"
  pure (toJson (chainRuns ws (chainStart ws) inp.events))

/-- A function of the input of `legacy-handlers`. -/
instance : FromJson HFn where
  fromJson? j := do
    pure { absent := ← j.getObjValAs? Bool "absent", stops := ← j.getObjValAs? Bool "stops",
           throws := ← j.getObjValAs? Bool "throws" }

/-- `svelte-model legacy-handlers` (sec-annex-d-legacy-full-executable): the functions called and
    the exceptions rethrown by one call of the function returned by `handlers` (`handlersCall`,
    legacy.api.handlers). -/
def legacyHandlers (j : Json) : Except String Json := do
  let fns ← (j.getObjValAs? (List Json) "fns")
  let fs ← fns.mapM (fun f => (FromJson.fromJson? f : Except String HFn))
  let (calls, errors) := handlersCall 0 fs
  pure <| Json.mkObj [("calls", toJson calls), ("errors", toJson errors)]

/-! ## legacy-api -/

/-- An operation of `legacy-api`: `set` (`$set` of createClassComponent), `flush`, `assign`
    (an assignment `instance.k = v`), `mountSet` (`$set` of the object returned by `mount` with
    `compatibility.componentApi: 4`), `destroy`. -/
structure ApiOp where
  op : String
  kvs : List (String × Int) := []
deriving FromJson, Inhabited

/-- The input of `legacy-api`. `others` are the keys of the object returned by `mount` that are
    not declared props (its exports, as by `in`), and `exports` the initial values of those that
    the output lists. -/
structure ApiInput where
  declared : List String
  accessors : Bool
  init : List (String × Int)
  ops : List ApiOp
  others : List String := []
  exports : List (String × Int) := []
deriving FromJson

/-- One operation of `legacy-api` (sec-createclasscomponent, sec-legacy-accessors). -/
def apiOp (declared others : List String) (acc : Bool) (st : Inst Int) (o : ApiOp) : Inst Int :=
  match o.op with
  | "set" => apiSet st o.kvs
  | "flush" => apiFlush declared st
  | "assign" => o.kvs.foldl (fun s kv => apiAssign declared acc s kv.1 kv.2) st
  | "mountSet" => mountSet declared others st o.kvs
  | "destroy" => apiDestroy st
  | _ => st

/-- `svelte-model legacy-api` (sec-annex-d-legacy-full-executable): the values of the declared
    props that the DOM shows after creation and after each operation (null: not shown), and the
    values of the listed exports of the object returned by `mount`. -/
def legacyApi (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String ApiInput)
  let shown (st : Inst Int) : Json := Json.arr <| inp.declared.toArray.map fun k =>
    match st.shown k with | some v => toJson v | none => Json.null
  let extra (st : Inst Int) : Json := Json.arr <| inp.exports.toArray.map fun (k, _) =>
    match st.extra k with | some v => toJson v | none => Json.null
  let st0 := { createInst inp.declared inp.init with extra := fun k => inp.exports.lookup k }
  let (_, outs) := inp.ops.foldl (fun (acc : Inst Int × List (Json × Json)) o =>
    let st := apiOp inp.declared inp.others inp.accessors acc.1 o
    (st, acc.2 ++ [(shown st, extra st)])) (st0, [])
  pure <| Json.mkObj [("init", shown st0), ("steps", Json.arr (outs.toArray.map Prod.fst)),
    ("extraInit", extra st0), ("extraSteps", Json.arr (outs.toArray.map Prod.snd))]

/-! ## legacy-props -/

/-- The input of `legacy-props` (sec-annex-d-legacy-full-executable): whether the child is immutable, the parent's operations on the
    object it passes as a prop (`mutate`: a mutation, `replace`: a new object), and the bound on
    batches. -/
structure PropsInput where
  immutable : Bool
  ops : List String
  fuel : Nat := 50
deriving FromJson

/-- InternalSet step 1 for sources holding objects whose StrictEquals is identity (`jsSet_objects`,
    sec-internalset): objects are numbers. -/
def jsSetObj (immutable : Bool) (cur : Nat × Nat) (v : Nat) : Nat × Nat :=
  if immutable && v == cur.1 then cur else (v, cur.2 + 1)

/-- `svelte-model legacy-props` (sec-annex-d-legacy-full-executable): a parent that is not
    immutable (instance 0, whose template reads the source `obj`) with a child (instance 1) that
    has `beforeUpdate`, `onMount` and `afterUpdate` callbacks and receives `obj` as a prop. The
    callbacks of a child that is not immutable read `obj` (its props, read recursively); those of
    an immutable child read the version `ver` (sec-legacy-lifecycle-client). Each operation writes
    `obj` (`jsSetObj` of a parent that is not immutable) and, for an immutable child, the version
    (`verWrite` of `immutableChanged` for the one prop, `immutable_props_run`). The output is the
    roles of the child that run at `mount` and its flush, and at the flush after each
    operation. -/
def legacyProps (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String PropsInput)
  let c : Comp := .mk 0 false false false false [.mk 1 false true true true []]
  let upd : List String := if inp.immutable then ["ver"] else ["obj"]
  let reads : Lab → List String := fun
    | (0, .template) => ["obj"]
    | (1, .before) => upd
    | (1, .after) => upd
    | _ => []
  let effs := effsOf reads c
  let body : Nat → (String → Option (Nat × Nat)) → List (String × (Nat × Nat)) := fun _ _ => []
  let roles (a b : LState String (Nat × Nat)) : Json :=
    Json.arr <| ((b.trace.drop a.trace.length).filterMap fun i => (flatC c)[i]?).toArray.filterMap
      fun (id, role) => if id == 1 && (role == .before || role == .after) then some (Json.str role.name) else none
  let st0 : LState String (Nat × Nat) := start fun s => if s = "obj" ∨ s = "ver" then some (0, 0) else none
  let st1 := flushL effs body inp.fuel (creation effs body st0)
  let (_, _, outs) := inp.ops.foldl
    (fun (acc : LState String (Nat × Nat) × Nat × List Json) op =>
      let (st, fresh, out) := acc
      let cur := (st.env "obj").getD (0, 0)
      let ver := (st.env "ver").getD (0, 0)
      let (id, fresh') := if op == "replace" then (fresh, fresh + 1) else (cur.1, fresh)
      let changed := decide (id ≠ cur.1)
      let ws := [("obj", jsSetObj false cur id)] ++
        (if inp.immutable then [("ver", if changed then (ver.1, ver.2 + 1) else ver)] else [])
      let st' := flushL effs body inp.fuel (external effs ws st)
      (st', fresh', out ++ [roles st st'])) (st1, 1, [])
  pure <| Json.mkObj [("init", roles st0 st1), ("steps", Json.arr outs.toArray)]

/-! ## legacy-bubble -/

/-- `svelte-model legacy-bubble` (sec-annex-d-legacy-full-executable): a sequence of `$on` calls on
    an instance created by `createClassComponent` (`on`, with whether the listener calls
    `preventDefault()`), calls of the remover returned by the `index`-th `$on` (`off`), and calls of
    a handler of `bubble(type)` (`probe`, with whether the event is cancelable and whether
    `preventDefault()` was called on it before), all for one event type; the output is the result
    of each probe (`bubbleResult`, sec-legacy-createbubbler). -/
def legacyBubble (j : Json) : Except String Json := do
  let ops ← (j.getObjValAs? (List Json) "ops")
  let st0 : Inst Int := { props := fun _ => none, shown := fun _ => none, mounted := true, listeners := [] }
  let step (acc : Inst Int × List Bool × List Bool) (o : Json) : Except String (Inst Int × List Bool × List Bool) := do
    let (st, prev, out) := acc
    let op ← o.getObjValAs? String "op"
    match op with
    | "on" =>
      let p ← o.getObjValAs? Bool "prevents"
      pure (apiOn st "x" prev.length, prev ++ [p], out)
    | "off" =>
      let i ← o.getObjValAs? Nat "index"
      pure ({ st with listeners := removeListener st.listeners "x" i }, prev, out)
    | "probe" =>
      let p0 ← o.getObjValAs? Bool "prevented"
      let c ← o.getObjValAs? Bool "cancelable"
      pure (st, prev, out ++ [bubbleResult st.listeners "x" (p0 && c) c (fun n => prev.getD n false)])
    | _ => throw s!"unknown op {op}"
  let (_, _, out) ← ops.foldlM step (st0, [], [])
  pure <| Json.mkObj [("results", toJson out)]

/-- The subcommands of `svelte-model` of this part of the library
    (sec-annex-d-legacy-full-executable). -/
def commandList : List SvelteCore.Command :=
  [{ name := "legacy-lifecycle",
     summary := "runs of the scripts, reactive statements, templates and lifecycle callbacks of a tree of legacy instances (sec-legacy-lifecycle)",
     run := legacyLifecycle },
   { name := "legacy-dynamic",
     summary := "instances created and destroyed by a svelte:component block (sec-legacy-svelte-component-runtime)",
     run := legacyDynamic },
   { name := "legacy-self",
     summary := "placement and rendering of svelte:self (sec-legacy-svelte-self)",
     run := legacySelf },
   { name := "legacy-chain",
     summary := "calls of a handler composed of svelte/legacy modifier functions (sec-legacy-modifier-functions)",
     run := legacyChain },
   { name := "legacy-handlers",
     summary := "calls and rethrown exceptions of svelte/legacy handlers (sec-legacy-handlers)",
     run := legacyHandlers },
   { name := "legacy-api",
     summary := "DOM of a Svelte 4 API instance after $set, flushes, accessors and $destroy (sec-createclasscomponent)",
     run := legacyApi },
   { name := "legacy-props",
     summary := "beforeUpdate/afterUpdate runs of a child, immutable or not, when the parent mutates or replaces an object prop (legacy.lifecycle.immutable-props)",
     run := legacyProps },
   { name := "legacy-bubble",
     summary := "results of a createBubbler handler after $on and its removers (sec-legacy-createbubbler)",
     run := legacyBubble }]

end SvelteLegacy.LegacyFull
