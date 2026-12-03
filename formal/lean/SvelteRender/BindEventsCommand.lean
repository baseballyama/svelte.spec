/-
  Annex D.6 (SvelteRender), bindings and events: the executable of the models of
  `SvelteRender/BindEventsDispatch.lean`, `SvelteRender/BindEventsBindings.lean` and
  `SvelteRender/BindEventsDirectives.lean`, used by `tools/gen-lean-render-bindings-events-tests.js`
  through `tools/lean-render-bindings-events-run.lean`.

  One JSON object in, one JSON object out, selected by the field `family`:

  * `dispatch`: `domDispatch` on an event path given as nodes with listeners, delegated handlers and
    flags, for handlers named by labels; `stops` lists the labels of the handlers that stop
    propagation. Output: the labels of the calls, in order.
  * `bind`: a two-way binding (`text`, `number`, `checkbox`, `open`, `content`, `radio`,
    `checkboxes`, `select`) with the concrete values of `JV`, an initial bound value and a list of
    steps (`{"assign": v}` or `{"user": e}`). Output: the bound value and the element after the
    setup and after each step (`setup`, `step`).
  * `order`: a `DTree` of elements with directives, `svelte:element` and components. Output:
    `applyOrder` and `destroyOrder`.
  * `attach`: ApplyAttachment over the values and re-runs of an attachment (`attachRun`).
  * `action`: ApplyAction over the re-evaluations of its parameter (`actionRun`), with the values
    of `JV` and SafeEquals.
  * `this`: `bind:this` of elements created and destroyed one at a time (`thisRun`,
    `thisDestroy`).
  * `props`: a chain of component prop bindings with a spread property (`propChain`,
    `propValue`).
  * `hydrate`: `bind:value` and `bind:checked` mounted on the client and hydrated after a user
    change (`mountValue`, `hydrateValue`, `mountChecked`, `hydrateChecked`).

  `oracle_laws` proves that the oracle on `JV` satisfies `BLaws`.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events.
-/
import Lean.Data.Json
import SvelteRender.BindEventsDirectives

namespace SvelteRender.BindEvents.Cmd

open Lean

/-! ## Concrete values -/

/-- The JavaScript values of the generated tests (sec-bind-form-controls, sec-bindgroup,
    sec-applyaction): Strings, integers, Booleans, `null`, `undefined`, Arrays and objects. An
    Array or an object carries an identity, so that two distinct ones are never strictly equal
    while each is strictly equal to itself: the Arrays of the input get the identities 1, 2, ...
    in the order in which they are read, the objects their number, and the Arrays that a binding
    creates (`BOracle.arr`) the identity 0. -/
inductive JV where
  | str (s : String)
  | num (n : Int)
  | bool (b : Bool)
  | null
  | undef
  | arr (id : Nat) (xs : List JV)
  | obj (id : Nat)
  deriving Repr, Inhabited

/-- IsStrictlyEqual on `JV` (ECMA-262 IsStrictlyEqual; Arrays and objects by identity). There is
    no NaN and no negative zero among the values of the generated tests, so it is also SameValue
    and SameValueZero (sec-bindgroup, sec-selectoptions). -/
def JV.strictEq : JV → JV → Bool
  | .str a, .str b => a == b
  | .num a, .num b => a == b
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .undef, .undef => true
  | .arr a _, .arr b _ => a == b
  | .obj a, .obj b => a == b
  | _, _ => false

/-- ToBoolean on `JV` (ECMA-262 ToBoolean, used by sec-bindchecked and sec-bindgroup). -/
def JV.toBool : JV → Bool
  | .str s => s != ""
  | .num n => n != 0
  | .bool b => b
  | .null | .undef => false
  | .arr _ _ | .obj _ => true

mutual
/-- ToString on `JV`, as the DOM converts a value assigned to a String property (sec-bindvalue
    step 5.e, ECMA-262 ToString). -/
def JV.toStr : JV → String
  | .str s => s
  | .num n => toString n
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .undef => "undefined"
  | .arr _ xs => ",".intercalate (JV.toStrL xs)
  | .obj _ => "[object Object]"
/-- The elements of an Array joined by `Array.prototype.join`: nullish elements are empty. -/
def JV.toStrL : List JV → List String
  | [] => []
  | .null :: xs => "" :: JV.toStrL xs
  | .undef :: xs => "" :: JV.toStrL xs
  | x :: xs => JV.toStr x :: JV.toStrL xs
end

/-- ToBoundNumber (sec-bindvalue) on the Strings of the generated tests (integers): `null` for the
    empty String. -/
def JV.toBoundNumber (s : String) : JV :=
  if s == "" then .null else match s.toInt? with
    | some n => .num n
    | none => .null

/-- Whether `t` occurs in `s` (`String.prototype.includes`, on code points; sec-bindgroup step
    5.b.ii). -/
def strIncludes (s t : String) : Bool :=
  (List.range (s.toList.length + 1)).any (fun i => t.toList.isPrefixOf (s.toList.drop i))

/-- The checked property of a checkbox of a binding group for the bound value `v` and the group
    value `x` (sec-bindgroup steps 5.b.i and 5.b.ii): false for a falsy value; for an Array, the
    SameValueZero search; for a String, the substring search of ToString of the group value. For
    another truthy value Invoke throws a TypeError, which is not modelled (false here; the
    generated tests do not bind such a value to a checkbox group). -/
def JV.includes (v x : JV) : Bool := match v with
  | .arr _ xs => xs.any (fun y => JV.strictEq y x)
  | .str s => s != "" && strIncludes s (JV.toStr x)
  | _ => false

/-- The oracle of `BOracle` on `JV` (sec-bind-form-controls, sec-bindgroup, sec-bindselectvalue). -/
def oracle : BOracle JV where
  strictEq := JV.strictEq
  same := JV.strictEq
  sameValueZero := JV.strictEq
  nullish := fun v => match v with | .null | .undef => true | _ => false
  toBool := JV.toBool
  str := .str
  bool := .bool
  null := .null
  domString := JV.toStr
  toBoundNumber := JV.toBoundNumber
  arr := .arr 0
  includes := JV.includes

/-- **The executable's values satisfy the laws of the oracle** (sec-annex-d-render-bindings-events):
    the theorems proved under `BLaws` hold for the values of the generated tests. -/
theorem oracle_laws : BLaws oracle where
  strictEq_str _ _ := rfl
  strictEq_bool _ _ := rfl
  nullish_str _ := rfl
  nullish_bool _ := rfl
  domString_str a := by simp [oracle, JV.toStr]
  domString_of_strictEq v a h := by
    cases v <;> simp_all [oracle, JV.strictEq, JV.toStr]
  nullish_not_str v a h := by
    cases v <;> simp_all [oracle, JV.strictEq]
  toBool_bool b := rfl
  strictEq_symm a b := by
    cases a <;> cases b <;> simp [oracle, JV.strictEq, Bool.beq_comm]
  includes_arr _ _ := rfl
  same_refl x := by cases x <;> simp [oracle, JV.strictEq]
  sameValueZero_refl x := by cases x <;> simp [oracle, JV.strictEq]

mutual
/-- The JSON form of a value of the generated tests (sec-annex-d-render-bindings-events-executable). -/
def JV.toJson : JV → Json
  | .str s => Json.str s
  | .num n => Json.num (JsonNumber.fromInt n)
  | .bool b => Json.bool b
  | .null => Json.null
  | .undef => Json.mkObj [("undefined", Json.bool true)]
  | .arr _ xs => Json.arr (JV.toJsonL xs).toArray
  | .obj i => Json.mkObj [("object", Json.num (JsonNumber.fromNat i))]
/-- `toJson` for the elements of an Array (sec-annex-d-render-bindings-events-executable). -/
def JV.toJsonL : List JV → List Json
  | [] => []
  | x :: xs => JV.toJson x :: JV.toJsonL xs
end

/-- The reader of the values of one input: the identity of the next Array
    (sec-annex-d-render-bindings-events-executable). -/
abbrev Rd := StateT Nat (Except String)

/-- A value of the generated tests from its JSON form, up to the nesting depth `fuel`; each Array
    gets a new identity (sec-annex-d-render-bindings-events-executable). -/
def JV.ofJsonF : Nat → Json → Rd JV
  | 0, _ => throw "value nested too deeply"
  | fuel + 1, j => match j with
    | .str s => pure (.str s)
    | .num n => match n.toString.toInt? with
      | some i => pure (.num i)
      | none => throw s!"not an integer: {n.toString}"
    | .bool b => pure (.bool b)
    | .null => pure .null
    | .arr xs => do
      let id ← modifyGet (fun n => (n, n + 1))
      return .arr id (← xs.toList.mapM (JV.ofJsonF fuel))
    | j => match j.getObjVal? "undefined", j.getObjVal? "object" with
      | .ok _, _ => pure .undef
      | _, .ok i => match i.getNat? with
        | .ok n => pure (.obj n)
        | .error e => throw e
      | _, _ => throw s!"not a value: {j.compress}"

/-- A value of the generated tests from its JSON form (sec-annex-d-render-bindings-events-executable). -/
def JV.ofJson (j : Json) : Rd JV := JV.ofJsonF 32 j

/-! ## dispatch -/

/-- A listener (`Lis`, sec-addmanagedlistener, sec-createdelegationroot) from its JSON form
    `[kind, type, capture, label]`. -/
def lisOfJson (j : Json) : Except String (Lis String) := do
  let kind ← j.getArrVal? 0 >>= Json.getStr?
  let type ← j.getArrVal? 1 >>= Json.getStr?
  match kind with
  | "root" => return .root type
  | _ =>
    let cap ← j.getArrVal? 2 >>= Json.getBool?
    let h ← j.getArrVal? 3 >>= Json.getStr?
    match kind with
    | "native" => return .native type cap h
    | "managed" => return .managed type cap h
    | k => throw s!"unknown listener kind {k}"

/-- A node of the event path (`DNode`, sec-dispatchdelegated) from its JSON form. -/
def nodeOfJson (j : Json) : Except String (DNode String) := do
  let ls ← (← j.getObjValAs? (Array Json) "listeners").toList.mapM lisOfJson
  let ds ← (← j.getObjValAs? (Array Json) "dels").toList.mapM (fun d => do
    return ((← d.getArrVal? 0 >>= Json.getStr?), (← d.getArrVal? 1 >>= Json.getStr?)))
  let disabled := (j.getObjValAs? Bool "disabled").toOption.getD false
  let global := (j.getObjValAs? Bool "global").toOption.getD false
  return ⟨ls, ds, disabled, global⟩

/-- The family `dispatch`: the labels of the handlers that `domDispatch` calls, in order
    (sec-event-delegation). -/
def runDispatch (j : Json) : Except String Json := do
  let path ← (← j.getObjValAs? (Array Json) "path").toList.mapM nodeOfJson
  let type ← j.getObjValAs? String "type"
  let bubbles ← j.getObjValAs? Bool "bubbles"
  let stops ← j.getObjValAs? (Array String) "stops"
  let E : DEnv String := ⟨path, type, fun h => stops.contains h⟩
  let st := domDispatch E bubbles
  return Json.mkObj [("log", Json.arr (st.log.map (fun c => Json.str c.h)).toArray)]

/-! ## bind -/

/-- The steps of the family `bind` (`Step`, sec-bind-runtime-two-way) from their JSON form. -/
def stepsOfJson {E : Type} (dec : Json → Except String E) (steps : List Json) :
    Rd (List (Step JV E)) :=
  steps.mapM (fun s => match s.getObjVal? "assign", s.getObjVal? "user" with
    | .ok v, _ => do let v ← JV.ofJson v; pure (Step.assign (fun _ => v))
    | _, .ok e => do pure (Step.user (← liftM (m := Except String) (dec e)))
    | _, _ => throw s!"not a step: {s.compress}")

/-- The bound value and the element of a binding kind after the setup and after each step
    (`setup`, `step`, sec-bind-runtime-two-way), for an assignment binding to one place. -/
def runTwoWay {E : Type} (B : TwoWay JV E) (enc : E → Json) (dec : Json → Except String E)
    (init : JV) (e0 : E) (steps : List Json) (next : Nat) : Except String Json := do
  let A : Accessors JV JV := ⟨id, fun v _ => v⟩
  let (sts, _) ← (stepsOfJson dec steps).run next
  let x0 := setup B A init e0
  let mut out : Array Json := #[Json.mkObj [("value", x0.1.toJson), ("elem", enc x0.2)]]
  let mut x := x0
  for st in sts do
    x := step B A x st
    out := out.push (Json.mkObj [("value", x.1.toJson), ("elem", enc x.2)])
  return Json.arr out

/-- The family `bind`: one two-way binding of the kind `kind` (sec-bindvalue, sec-bindchecked,
    sec-bind-open, sec-bindcontent, sec-bindgroup, sec-bindselectvalue). -/
def runBind (j : Json) : Except String Json := do
  let kind ← j.getObjValAs? String "kind"
  let ((init, gv), next) ← (do
      let init ← JV.ofJson (← liftM (m := Except String) (j.getObjVal? "init"))
      let gv ← match j.getObjValAs? (Array Json) "values" with
        | .ok a => a.toList.mapM JV.ofJson
        | .error _ => pure []
      pure (init, gv) : Rd (JV × List JV)).run 1
  let steps := (← j.getObjValAs? (Array Json) "steps").toList
  let O := oracle
  match kind with
  | "text" => runTwoWay (textValue O) Json.str Json.getStr? init "" steps next
  | "number" => runTwoWay (numberValue O) Json.str Json.getStr? init "" steps next
  | "checkbox" | "open" => runTwoWay (checked O) Json.bool Json.getBool? init false steps next
  | "content" =>
    let e0 ← j.getObjValAs? String "children"
    runTwoWay (content O) Json.str Json.getStr? init e0 steps next
  | "radio" =>
    runTwoWay (radioGroup O gv)
      (fun e => Json.arr (e.2.map Json.bool).toArray)
      (fun e => do
        let k ← e.getObjValAs? Nat "check"
        let cs ← e.getObjValAs? (Array Bool) "checked"
        return (k, cs.toList))
      init (0, gv.map (fun _ => false)) steps next
  | "checkboxes" =>
    runTwoWay (checkboxGroup O gv) (fun e => Json.arr (e.map Json.bool).toArray)
      (fun e => do return (← fromJson? (α := Array Bool) e).toList)
      init (gv.map (fun _ => false)) steps next
  | "select" =>
    runTwoWay (selectSingle O gv)
      (fun e => match e with | some i => Json.num (JsonNumber.fromNat i) | none => Json.num (-1 : Int))
      (fun e => do
        let i ← e.getInt?
        return if i < 0 then none else some i.toNat)
      init none steps next
  | k => throw s!"unknown binding kind {k}"

/-! ## order, attach, action -/

/-- A template of the `order` family from its JSON form, up to the depth `fuel`
    (sec-element-directive-ordering). -/
def dtreeOfJson : Nat → Json → Except String DTree
  | 0, _ => .error "template nested too deeply"
  | fuel + 1, j => do
    let children ← (← j.getObjValAs? (Array Json) "children").toList.mapM (dtreeOfJson fuel)
    match j.getObjValAs? (Array String) "effects" with
    | .ok effs => return .comp children effs.toList
    | .error _ =>
      let dirs ← j.getObjValAs? (Array String) "dirs"
      let dynamic := (j.getObjValAs? Bool "dynamic").toOption.getD false
      return .el dirs.toList dynamic children

/-- The family `order`: `applyOrder` and `destroyOrder` of a template
    (sec-element-directive-ordering). -/
def runOrder (j : Json) : Except String Json := do
  let t ← dtreeOfJson 64 (← j.getObjVal? "tree")
  return Json.mkObj [("apply", toJson (applyOrder t).toArray),
    ("destroy", toJson (destroyOrder t).toArray)]

/-- The JSON form of a lifecycle call of an attachment (sec-applyattachment). -/
def lifeJson : Life String → Json
  | .call f => Json.str f
  | .update v => Json.str s!"update {v}"
  | .cleanup f => Json.str s!"~{f}"

/-- ApplyAttachment (sec-applyattachment) on the attachments of the generated tests: a label is a function, the empty
    String is `null`; labels are strictly equal when equal. -/
def runAttach (j : Json) : Except String Json := do
  let evs ← (← j.getObjValAs? (Array Json) "events").toList.mapM (fun e => do
    match e.getStr? with
    | .ok "rerun" => pure AEv.rerun
    | .ok "destroy" => pure AEv.destroy
    | _ => pure (AEv.value (← e.getObjValAs? String "value")))
  let A : AOracle String := ⟨(· == ·), (· != ""), fun _ => true⟩
  let log := attachRun A ⟨none, none⟩ evs
  return Json.mkObj [("log", Json.arr (log.map lifeJson).toArray)]

/-- SafeEquals (sec-safeequals) on `JV`: objects and Arrays are never equal. -/
def safeEq (a b : JV) : Bool := match a, b with
  | .arr _ _, _ | .obj _, _ => false
  | _, _ => JV.strictEq a b

/-- ApplyAction (sec-applyaction) on the actions of the generated tests: the parameter values `values` in order
    (the first one at mount); a re-evaluation happens when the parameter's state changes, that is
    when the next value is not strictly equal to the previous one (state.equality). -/
def runAction (j : Json) : Except String Json := do
  let vs ← ((← j.getObjValAs? (Array Json) "values").toList.mapM JV.ofJson).run' 1
  let hasUpdate ← j.getObjValAs? Bool "update"
  let U : UOracle JV := ⟨hasUpdate, true, safeEq⟩
  match vs with
  | [] => throw "no value"
  | v0 :: rest =>
    -- the re-evaluations: values different from the previous value of the state
    let (_, re) := rest.foldl (fun (acc : JV × List JV) v =>
      if JV.strictEq acc.1 v then acc else (v, acc.2 ++ [v])) (v0, [])
    let log := actionRun U v0 re
    let show_ : Life JV → Json := fun l => match l with
      | .call _ => Json.str "call"
      | .update v => Json.str s!"update {(JV.toJson v).compress}"
      | .cleanup _ => Json.str "destroy"
    return Json.mkObj [("log", Json.arr (log.map show_).toArray)]

/-! ## this, props, hydrate -/

/-- The JSON form of the value of a `bind:this` place (sec-bindthis): the index of the element, or
    `null`. -/
def thisJson (v : Option Nat) : Json := match v with
  | some k => Json.num (JsonNumber.fromNat k)
  | none => Json.null

/-- The family `this`: the elements `0 … n-1` bind `bind:this` to one place; `init` says which are
    shown at the mount (created in document order), and each step `[k, show]` creates or destroys
    the element `k`. Output: the bound value after the mount and after each step (`thisRun` when an
    element is created, `thisDestroy` when it is destroyed, sec-bindthis, bind.this.element,
    bind.this.destroy). -/
def runThis (j : Json) : Except String Json := do
  let init := (← j.getObjValAs? (Array Bool) "init").toList
  let steps ← (← j.getObjValAs? (Array Json) "steps").toList.mapM (fun s => do
    return ((← s.getArrVal? 0 >>= Json.getNat?), (← s.getArrVal? 1 >>= Json.getBool?)))
  let σ0 : ThisSt Unit := fun _ => none
  let σ1 := (List.range init.length).foldl
    (fun σ k => if init.getD k false then thisRun k () none σ else σ) σ0
  let mut σ := σ1
  let mut out : Array Json := #[thisJson (σ ())]
  for (k, shown) in steps do
    σ := if shown then thisRun k () none σ else thisDestroy k () σ
    out := out.push (thisJson (σ ()))
  return Json.mkObj [("values", Json.arr out)]

/-- The family `props`: a chain of `depth` components, the first bound to a place of the parent
    and each binding the bound prop `value` it received to the next one (sec-component-bindings);
    the first one also receives a spread property `value` (`spreadValue`) before or after the
    binding (`spread`: `before`, `after` or `none`). Each step `[level, v]` assigns `v` to the prop
    in the component at `level` (0 is the parent's assignment of its place). Output: after the setup
    and each step, the value that each level reads (`propChain`, `propValue`, bind.component.get,
    bind.component.set, bind.component.precedence). -/
def runProps (j : Json) : Except String Json := do
  let depth ← j.getObjValAs? Nat "depth"
  let spread := (j.getObjValAs? String "spread").toOption.getD "none"
  let ((init, sv, steps), _) ← (do
      let init ← JV.ofJson (← liftM (m := Except String) (j.getObjVal? "init"))
      let sv ← JV.ofJson (← liftM (m := Except String) (j.getObjVal? "spreadValue"))
      let steps ← (← liftM (m := Except String) (j.getObjValAs? (Array Json) "steps")).toList.mapM
        (fun s => do
          let k ← liftM (m := Except String) (s.getArrVal? 0 >>= Json.getNat?)
          let v ← JV.ofJson (← liftM (m := Except String) (s.getArrVal? 1))
          pure (k, v))
      pure (init, sv, steps) : Rd (JV × JV × List (Nat × JV))).run 1
  let parent : Accessors (Unit → JV) JV := placeAcc ()
  let entries : List (PropEntry (Unit → JV) JV) := match spread with
    | "before" => [.value "value" sv, .bound "value" (propAcc parent)]
    | "after" => [.bound "value" (propAcc parent), .value "value" sv]
    | _ => [.bound "value" (propAcc parent)]
  let read (σ : Unit → JV) (k : Nat) : JV :=
    if k == 0 then parent.get σ
    else if k == 1 then (propValue entries "value" σ).getD .undef
    else (propChain k parent).get σ
  let reads (σ : Unit → JV) : Json :=
    Json.arr ((List.range (depth + 1)).map (fun k => (read σ k).toJson)).toArray
  let mut σ : Unit → JV := fun _ => init
  let mut out : Array Json := #[reads σ]
  for (k, v) in steps do
    σ := (propChain k parent).set v σ
    out := out.push (reads σ)
  return Json.mkObj [("values", Json.arr out)]

/-- The family `hydrate`: `bind:value` of a text input (`text`) or `bind:checked` of a checkbox
    (`checkbox`) with the bound value `init`. Output: the bound value and the property after a client
    mount (`mountValue`, `mountChecked`) and after hydrating the server output once the user typed
    `user` or toggled the checkbox (`toggle`) (`hydrateValue`, `hydrateChecked`, sec-bind-hydration,
    bind.hydrate.user-input). -/
def runHydrate (j : Json) : Except String Json := do
  let kind ← j.getObjValAs? String "kind"
  let (init, _) ← (JV.ofJson (← j.getObjVal? "init")).run 1
  let pair (v : JV) (e : Json) : Json := Json.mkObj [("value", v.toJson), ("elem", e)]
  match kind with
  | "text" =>
    let u := (j.getObjValAs? String "user").toOption
    let m := mountValue oracle init
    let h := hydrateValue oracle init u
    return Json.mkObj [("mount", pair m.1 (Json.str m.2)), ("hydrate", pair h.1 (Json.str h.2))]
  | "checkbox" =>
    let t ← j.getObjValAs? Bool "toggle"
    let m := mountChecked oracle init
    let h := hydrateChecked oracle init t
    return Json.mkObj [("mount", pair m.1 (Json.bool m.2)), ("hydrate", pair h.1 (Json.bool h.2))]
  | k => throw s!"unknown hydration kind {k}"

/-- The command of this model (sec-annex-d-render-bindings-events-executable): the families
    `dispatch`, `bind`, `order`, `attach`, `action`, `this`, `props` and `hydrate`. -/
def run (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "family" with
  | "dispatch" => runDispatch j
  | "bind" => runBind j
  | "order" => runOrder j
  | "attach" => runAttach j
  | "action" => runAction j
  | "this" => runThis j
  | "props" => runProps j
  | "hydrate" => runHydrate j
  | f => throw s!"unknown family {f}"

end SvelteRender.BindEvents.Cmd

namespace SvelteRender.BindEvents.Cmd

/-- The subcommand `bind-events` of `svelte-model` (sec-annex-d-core-executable,
    sec-annex-d-render-bindings-events): `run`. -/
def bindEventsCommand : SvelteCore.Command :=
  ⟨"bind-events", "dispatch of events through native, managed and delegated listeners; two-way bindings; order and lifecycle of actions and attachments (Annex D.6)", run⟩

end SvelteRender.BindEvents.Cmd
