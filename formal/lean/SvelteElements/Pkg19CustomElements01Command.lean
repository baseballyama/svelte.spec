/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": the subcommand
  `elements-pkg-19-custom-elements-01`, which runs `run` of `Pkg19CustomElements01.lean` on a
  program of modules and `createElement` and `eRun` of `Pkg19CustomElements01El.lean` on elements
  of the tags that the program defines. The generated tests of
  `tests/suite/90-formal-pkg-19-custom-elements-01` compare its results with the reference.
-/
import SvelteElements.Pkg19CustomElements01Js
import SvelteElements.Command

namespace SvelteElements.Pkg19CustomElements01

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
  SvelteElements.Concrete SvelteElements.Cmd SvelteElements.Pkg19CustomElements01.Js

/-- A list of pairs `[name, x]`. -/
def pairs {α : Type} (f : Json → Except String α) (l : List Json) :
    Except String (List (String × α)) :=
  l.mapM fun p => match p with
    | .arr #[.str a, x] => do return (a, ← f x)
    | _ => throw "bad pair"

/-- A value code (`Val.ofCode`). -/
def parseVal (j : Json) : Except String Val := do Val.ofCode (← j.getStr?)

/-- The members of a class expression. -/
def parseClass (j : Json) : Except String ClassBody := do
  return { fields := ← pairs parseVal (arrField j "fields"),
           proto := ← pairs (·.getNat?) (arrField j "proto"),
           statics := ← pairs (·.getNat?) (arrField j "statics") }

/-- An expression or statement: `[form, ...]`, with a bound on its depth. -/
def parseEx : Nat → Json → Except String Ex
  | 0, _ => throw "expression too deep"
  | f + 1, j => match j with
    | .arr #[.str "lit", v] => return .lit (← parseVal v)
    | .arr #[.str "name", .str n] => return .name n
    | .arr #[.str "param"] => return .param
    | .arr #[.str "typeof", .str n] => return .typeof n
    | .arr #[.str "obj", .arr es] => do
      let es ← pairs (parseEx f) es.toList
      return es.foldr (fun (k, e) r => .objCons k e r) .objNil
    | .arr #[.str "arrow", .arr body, ret] => do
      let body ← body.toList.mapM (parseEx f)
      let ret ← match ret with
        | .arr #[.str "value", e] => Ret.value <$> parseEx f e
        | .arr #[.str "sub", .arr bs] => Ret.sub <$> bs.toList.mapM parseClass
        | .arr #[.str "html", b] => Ret.html <$> parseClass b
        | _ => throw "bad return"
      return .arrow (body.foldr .seq .skip) ret
    | .arr #[.str "set", .str n, e] => return .set n (← parseEx f e)
    | .arr #[.str "log", e] => return .log (← parseEx f e)
    | .arr #[.str "throw", e] => return .throwE (← parseEx f e)
    | _ => throw s!"bad expression {j.compress}"

/-- An item of a script. -/
def parseItem (j : Json) : Except String (Item Ex) :=
  match j with
  | .arr #[.str "import", .str src, .arr specs] =>
    return .imports src (← pairs (·.getStr?) specs.toList)
  | .arr #[.str "decl", .str n, e] => return .decl [n] (.set n (← parseEx 20 e))
  | .arr #[.str "stmt", e] => return .stmt (← parseEx 20 e)
  | .arr #[.str "defineClass", .str n] => return .defineClass n
  | .arr #[.str "defineElement", .str n, .str src] => return .defineElement n src
  | _ => throw s!"bad item {j.compress}"

/-- The `customElement` attribute. -/
def parseAttr (j : Json) : Except String (CeAttr Ex) :=
  match j with
  | .str "absent" => return .absent
  | .str "null" => return .null
  | .arr #[.str "tag", .str t] => return .tag t
  | j => do
    let shadow ← match j.getObjVal? "shadow" with
      | .error _ | .ok .null => pure ShadowExpr.absent
      | .ok (.str "open") => pure .openStr
      | .ok (.str "none") => pure .none
      | .ok e => ShadowExpr.obj <$> parseEx 20 e
    let extend ← match j.getObjVal? "extend" with
      | .error _ | .ok .null => pure none
      | .ok e => some <$> parseEx 20 e
    return .obj { tag := ← optStr j "tag",
                  props := (arrField j "props").filterMap fun p => match p with
                    | .str n => some { name := n, attr := none, reflect := false, type := none }
                    | _ => none,
                  shadow, extend }

/-- A module. -/
def parseMod (j : Json) : Except String (Mod Val Ex) := do
  return { id := ← j.getObjValAs? String "id", hmr := optBool j "hmr", option := optBool j "option",
           attr := ← parseAttr ((j.getObjVal? "attr").toOption.getD (.str "absent")),
           script := ← (arrField j "script").mapM parseItem,
           inst := ← (arrField j "inst").mapM parseItem,
           declared := ← (arrField j "declared").mapM (·.getStr?) }

/-- How the tests show the exception of a module: the name of an Error or DOMException, or the
    value that was thrown. -/
def exnJson : Option (Exn CV) → Json
  | none => .null
  | some .typeError => "TypeError"
  | some .notSupported => "NotSupportedError"
  | some (.user (.err n)) => Json.str n
  | some (.user v) => Json.str ("thrown " ++ v.show)

/-- The class of a value: its number, the number of classes from it down to the class C it derives
    from and the module of C, and whether its prototype inherits from `HTMLElement.prototype`
    (ce.compile.element); the type of the value when it is not a class. -/
def classJson (w : World CV Val St) (v : CV) : Json :=
  match jsOracle.toClass v with
  | none => Json.mkObj [("value", v.typeOf)]
  | some k => Json.mkObj
    [("class", .num k),
     ("host", match w.host k with
      | some (us, _, c) => Json.arr #[.num us.length, c.owner]
      | none => .null),
     ("html", inheritsHTML w.classes (w.classes.length + 1) k)]

/-- The evaluation of a program, module by module (`run` on one module at a time): the outcome of
    each, its events, its output, and the registry after it. -/
def runMods (names : List String) : World CV Val St → List (Mod Val Ex) →
    List Json × World CV Val St
  | w, [] => ([], w)
  | w, m :: ms =>
    let (w1, os) := run jsOracle w [m]
    let o := os.headD ⟨none, none⟩
    let step := Json.mkObj
      [("threw", exnJson o.threw),
       ("element", match o.element with | none => .null | some v => classJson w1 v),
       ("events", .arr ((w1.trace.drop w.trace.length).filterMap fun e => match e with
          | .item _ => none
          | .config _ .shadow _ => some (Json.str "shadow")
          | .config _ .extend _ => some (Json.str "extend")
          | .callExtend _ c => some (Json.arr #["call", .num c])).toArray),
       ("out", .arr ((w1.st.out.drop w.st.out.length).map Json.str).toArray),
       ("registry", .arr (names.map fun n => match getAttr n w1.registry with
          | some k => (Json.num k)
          | none => .null).toArray)]
    let r := runMods names w1 ms
    (step :: r.1, r.2)

/-- A step on an element. `settle` lets every pending microtask run. -/
def parseEOp (j : Json) : Except String (Host Val → List (EOp Val)) := do
  let nat := j.getObjValAs? Nat "n"
  match ← j.getObjValAs? String "op" with
  | "setAttr" =>
    let n ← j.getObjValAs? String "name"
    let s ← j.getObjValAs? String "value"
    return fun _ => [.host (.setAttribute n s)]
  | "removeAttr" =>
    let n ← j.getObjValAs? String "name"
    return fun _ => [.host (.removeAttribute n)]
  | "setProp" =>
    let n ← j.getObjValAs? String "name"
    let v ← Val.ofCode (← j.getObjValAs? String "value")
    return fun _ => [.host (.setProp n v)]
  | "connect" => return fun _ => [.host .connect]
  | "disconnect" => return fun _ => [.host .disconnect]
  | "settle" => return fun h => List.replicate (2 * h.queue.length + 2) (.host .microtask)
  | "flush" => return fun _ => [.host .flushSync]
  | "append" => let n ← nat; return fun _ => [.append n]
  | "remove" => let n ← nat; return fun _ => [.remove n]
  | o => throw s!"unknown step {o}"

/-- A value as an object that the test compares with the argument of `attachShadow`. -/
def initJson : CV → Json
  | .obj es => .arr (es.map fun (k, v) => Json.arr #[k, v.show]).toArray
  | v => v.show

/-- The mode of a shadow root. -/
def modeJson : Option ShadowMode → Json
  | none => .null
  | some .open => "open"
  | some .closed => "closed"

/-- What a test observes of an element: `element.shadowRoot`, the child nodes in each place, the
    props that the DOM of the instance shows, and the members `names`. -/
def observeEl (names : List String) (el : El CV Val) : Json :=
  let C := el.cls.comp
  let node : Node → Json := fun n => match n with | .light n => .num n | .inst _ => "inst"
  Json.mkObj
    [("shadowRoot", modeJson el.shadowRoot),
     ("element", .arr ((el.kids .element).map node).toArray),
     ("shadow", .arr ((el.kids .shadow).map node).toArray),
     ("other", .arr ((el.kids .other).map node).toArray),
     ("shows", match el.h.inst with
      | none => .null
      | some i => .arr (C.declared.map fun n =>
          Json.str (n ++ "=" ++ ((getAttr n i.shown).getD .undef).show)).toArray),
     ("members", .arr (names.map fun n => Json.arr #[Json.str n, match el.member [] n with
        | some (.own v) => Json.str v.show
        | some (.user i) => Json.str s!"member {i}"
        | some (.prop p) => Json.str (getPropU C oracle el.h p).show
        | some (.export _) | some (.method _) | some (.html _) => "inherited"
        | none => "undefined:undefined"]).toArray)]

/-- An element of a tag: its construction, then the observation after each step. -/
def runEl (w : World CV Val St) (j : Json) : Except String Json := do
  let tag ← j.getObjValAs? String "tag"
  let names ← (arrField j "members").mapM (·.getStr?)
  let statics ← (arrField j "statics").mapM (·.getStr?)
  let ops ← (arrField j "steps").mapM parseEOp
  match createElement jsOracle w tag with
  | none => return .null
  | some el =>
    let rec go : El CV Val → List (Host Val → List (EOp Val)) → List Json
      | _, [] => []
      | el, op :: ops => match eRun oracle el (op el.h) with
        | .ok el' => observeEl names el' :: go el' ops
        | .error e => [Json.mkObj [("error", e.show)]]
    return Json.mkObj
      [("owner", el.cls.owner), ("ctorCalls", .arr (el.ctorCalls.map fun (i, v) =>
          Json.arr #[match i with | some i => .num i | none => .null, initJson v]).toArray),
       ("calls", .arr (el.calls.map fun (i, v) =>
          Json.arr #[match i with | some i => .num i | none => .null, initJson v]).toArray),
       ("attached", modeJson el.attached),
       ("statics", .arr (statics.map fun n => Json.arr #[Json.str n, match staticOf el.users n with
          | some (some i) => .num i
          | _ => .null]).toArray),
       ("first", observeEl names el), ("steps", .arr (go el ops).toArray)]

/-- The JSON front end. -/
def runPkg (j : Json) : Except String Json := do
  let globals ← pairs parseVal (arrField j "globals")
  let mods ← (arrField j "modules").mapM parseMod
  let names ← (arrField j "names").mapM (·.getStr?)
  let w : World CV Val St := { st := { globals := globals.map fun (n, v) => (n, .val v) } }
  let (steps, w') := runMods names w mods
  let els ← (arrField j "elements").mapM (runEl w')
  return Json.mkObj [("modules", .arr steps.toArray), ("elements", .arr els.toArray)]

/-- The subcommand `elements-pkg-19-custom-elements-01`. -/
def command : SvelteCore.Command where
  name := "elements-pkg-19-custom-elements-01"
  summary := "evaluation of client modules of custom element components, the class, extend and the shadow root (SvelteElements/Pkg19CustomElements01.lean), sec-annex-d-elements"
  run := runPkg

end SvelteElements.Pkg19CustomElements01
