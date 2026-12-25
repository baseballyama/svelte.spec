/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": the subcommand
  `elements-pkg-22-custom-renderers-03` of `svelte-model`
  (tools/lean-packages/22-custom-renderers-03.js).

  Input: a component (abstract syntax), the components it uses with the props they declare, the option
  `preserveComments`, the value of an attribute without a value, and the values of the state for each
  step. Output for each step: the calls of `updL` that observe the requirements (creations of elements
  and comments, attribute calls) and the tree of the store after them.

  The configuration `tiny` satisfies the hypotheses of the theorems (`tiny_same`, `tiny_key`,
  `tiny_str`, `tiny_nullish`), and the scopes have only values (`scOf_val`).
-/
import SvelteElements.Pkg22CustomRenderers03Exact
import SvelteRender.Tiny
import SvelteSSR.Exe

namespace SvelteElements.Pkg22CustomRenderers03.Cmd

open Lean SvelteCore SvelteRender SvelteElements
open SvelteRender.Tiny (TV)

/-! ## The configuration -/

/-- The own enumerable properties of a value (sec-applyspreadattributes step 2). -/
def entries : TV → R TV (List (String × TV))
  | .obj kvs => .ok kvs
  | .arr xs => .ok ((List.range xs.length).zip xs |>.map fun (i, x) => (toString i, x))
  | _ => .ok []

/-- The front end gives the parameters of a snippet with their parentheses; `Tiny.parseParams` reads them
    without. -/
def params (j : Js) : Js :=
  { j with text := String.ofList (((j.text.toList.dropWhile (· == '(')).reverse.dropWhile (· == ')')).reverse) }

/-- The configuration of the command: the values of `SvelteRender/Tiny.lean`. -/
def tiny (comps : List (String × CompSrc)) (preserve bareTrue : Bool) : Cfg TV where
  C := { Tiny.ctx with bindParams := fun sc ps vs => Tiny.ctx.bindParams sc (params ps) vs }
  entries := entries
  comps := comps
  renderCall := Tiny.renderCall
  preserveComments := preserve
  bare _ _ := bareTrue
  autofocusRm := false
  rmInit _ := false
  same := Tiny.strictEq
  markData := ""

theorem strictEq_eq (a b : TV) (h : Tiny.strictEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [Tiny.strictEq]

theorem tiny_same (cs : List (String × CompSrc)) (p b : Bool) : SameOK (tiny cs p b) :=
  fun x y h => strictEq_eq x y h

theorem tiny_key (cs : List (String × CompSrc)) (p b : Bool) : KeyLaw (tiny cs p b) where
  symm x y h := by
    have h : Tiny.strictEq x y = true := h
    have e := strictEq_eq x y h
    subst e; exact h
  trans x y z h1 h2 := by
    have e := strictEq_eq x y h1
    subst e; exact h2

/-- Exactly null and undefined are nullish: `false`, 0 and the empty String are not. -/
theorem tiny_nullish (cs : List (String × CompSrc)) (p b : Bool) (v : TV) :
    (tiny cs p b).C.nullish v = true ↔ v = .null ∨ v = .undef := by
  cases v <;> simp [tiny, Tiny.ctx, ctxOf, isNullish, Tiny.oracle, Tiny.typeOf] <;> decide

theorem tiny_str (cs : List (String × CompSrc)) (p b : Bool) : StrLaw (tiny cs p b) :=
  ⟨fun s => by
    simp [tiny, Tiny.ctx, ctxOf, Tiny.oracle, Tiny.typeOf, Tiny.toStr, show (JsType.string == JsType.string) = true from rfl]
    rfl, fun _ => rfl⟩

/-- The scope of a step. -/
def scOf (s : List (String × TV)) : EScope TV := vb s

theorem scOf_val (s : List (String × TV)) : ∀ q ∈ scOf s, ∃ v, q.2 = EBind.val v := by
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨p.2, rfl⟩

/-! ## JSON -/

/-- A value as JSON: `{"$": "undefined"}`, `{"$": "function", "n": n}`, `{"o": [[key, value], …]}` for an
    object, and itself for the others. -/
partial def valJson : TV → Json
  | .undef => Json.mkObj [("$", "undefined")]
  | .null => .null
  | .bool b => .bool b
  | .num n => toJson n
  | .str s => .str s
  | .arr xs => .arr (xs.map valJson).toArray
  | .obj kvs => Json.mkObj [("o", .arr (kvs.map fun (k, v) => .arr #[.str k, valJson v]).toArray)]
  | .host n => Json.mkObj [("$", "function"), ("n", toJson n)]
  | .intr n => Json.mkObj [("$", .str n)]

/-- The value of a JSON (the inverse of `valJson`). -/
partial def jsonVal : Json → Except String TV
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .num n => if n.exponent = 0 then .ok (.num n.mantissa) else .error "not an integer"
  | .str s => .ok (.str s)
  | .arr xs => do return .arr (← xs.toList.mapM jsonVal)
  | j => match j.getObjVal? "$" with
    | .ok (.str "undefined") => .ok .undef
    | .ok (.str "function") => do return .host (← j.getObjValAs? Nat "n")
    | _ => do
      let ps ← j.getObjValAs? (List (String × Json)) "o"
      return .obj (← ps.mapM fun (k, v) => do return (k, ← jsonVal v))

/-- A node of the store as JSON, with its variable `x` if it is an element: a text, `{"c": data}` for a
    comment of the markup, `{"el": name, "x": x, "attrs": …, "kids": …}`. Markers are left out: the
    comments whose variables are in `marks`. -/
partial def nodeJson (st : Store Nat TV) (marks : List Nat) (x : Nat) : List Json :=
  match st x with
  | none => ["missing"]
  | some r => match r.kind with
    | .text s => [.str s]
    | .comment d => if marks.contains x then [] else [Json.mkObj [("c", .str d)]]
    | .element n as => [Json.mkObj [("el", .str n), ("x", toJson x),
        ("attrs", .arr (as.map fun (k, v) => .arr #[.str k, valJson v]).toArray),
        ("kids", .arr (r.children.flatMap (nodeJson st marks)).toArray)]]
    | .fragment => r.children.flatMap (nodeJson st marks)

/-- The variables that a list of calls creates as markers, from the number `n` of variables on. -/
def marksOf : Nat → List (Call TV) → List Nat
  | _, [] => []
  | n, .create m _ :: cs => (if m then [n] else []) ++ marksOf (n + 1) cs
  | n, _ :: cs => marksOf n cs

/-- The calls that are observed: `["el", name]`, `["c", data]`, `["set", x, key, value]`,
    `["rem", x, key]`. -/
def callJson : Call TV → List Json
  | .create false (.element n) => [.arr #["el", .str n]]
  | .create false (.comment d) => [.arr #["c", .str d]]
  | .setAttr x k v => [.arr #["set", toJson x, .str k, valJson v]]
  | .remAttr x k => [.arr #["rem", toJson x, .str k]]
  | _ => []

/-- A store that reads a table first. -/
def look (a : Array (Option (Rec Nat TV))) (st : Store Nat TV) : Store Nat TV :=
  fun x => if h : x < a.size then a[x] else st x

/-- The table of the variables below `n`. -/
def table (n : Nat) (st : Store Nat TV) : Array (Option (Rec Nat TV)) := Array.ofFn (n := n) fun i => st i.val

theorem look_table (n : Nat) (st : Store Nat TV) : look (table n st) st = st := by
  funext x
  unfold look
  by_cases h : x < (table n st).size
  · rw [dite_eq_left h]; simp [table]
  · rw [dite_eq_right h]

/-- `run`, with a table after each call, so that a lookup does not evaluate the chain of the changes again. -/
def runT : List (Call TV) → Store Nat TV → Nat → Option (Store Nat TV × Nat)
  | [], st, len => some (st, len)
  | c :: cs, st, len => match run [c] st len with
    | none => none
    | some (st', len') =>
      let a := table len' st'
      runT cs (look a st') len'

/-- The execution of the command is `run`, the reference semantics of the calls (`execRef_toProg`). -/
theorem runT_eq : ∀ (cs : List (Call TV)) (st : Store Nat TV) (len : Nat), runT cs st len = run cs st len
  | [], st, len => rfl
  | c :: cs, st, len => by
    rw [runT, show c :: cs = [c] ++ cs from rfl, run_append]
    cases run [c] st len with
    | none => rfl
    | some q => simp only [Option.bind]; rw [look_table]; exact runT_eq cs _ _

/-- The run: one update for each step, the first from nothing (the mount), under the fragment 0. The
    calls are executed on the store, as in `run_ref` (`runT_eq`). -/
def steps (cfg : Cfg TV) (root : List Node) :
    List (List (String × TV)) → Store Nat TV → List Nat → List (T TV Nat) → Nat → Except String (List Json)
  | [], _, _, _, _ => .ok []
  | s :: ss, st, marks, lay, len =>
    match evRoot cfg 200 root (scOf s) with
    | .error (.model m) => .error m
    | .error (.js v) => .error s!"exception {(valJson v).compress}"
    | .ok ts =>
      let r := updL cfg 0 lay ts len
      match runT r.calls st len with
      | none => .error "invalid calls"
      | some (st', _) => do
        let marks := marks ++ marksOf len r.calls
        let rest ← steps cfg root ss st' marks r.lay r.len
        return Json.mkObj [("calls", .arr (r.calls.flatMap callJson).toArray),
          ("tree", .arr (nodeJson st' marks 0).toArray)] :: rest

/-- One run of the command. -/
def runOne (j : Json) : Except String Json := do
  let c : Component ← j.getObjValAs? Component "component"
  let kids ← j.getObjValAs? (List Json) "comps"
  let comps ← kids.mapM fun k => do
    let name ← k.getObjValAs? String "name"
    let c : Component ← k.getObjValAs? Component "component"
    let ps ← k.getObjValAs? (List (String × Option String)) "props"
    return (name, ({ body := c.fragment, props := ps.map fun (p, d) =>
      (p, d.map fun t => { kind := .expression, span := ⟨0, 0⟩, text := t }) } : CompSrc))
  let preserve ← j.getObjValAs? Bool "preserveComments"
  let bare ← j.getObjValAs? Bool "bareTrue"
  let ss ← j.getObjValAs? (List (List (String × Json))) "steps"
  let ss ← ss.mapM fun s => s.mapM fun (k, v) => do return (k, ← jsonVal v)
  let out ← steps (tiny comps preserve bare) c.fragment ss (Store.empty.alloc 0 .fragment) [] [] 1
  return Json.arr out.toArray

/-- The subcommand `elements-pkg-22-custom-renderers-03` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-03"
  summary := "nodes, attributes and svelte:element of custom renderer components: the calls and the tree of a mount and its updates (SvelteElements/Pkg22CustomRenderers03*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg22CustomRenderers03.Cmd
