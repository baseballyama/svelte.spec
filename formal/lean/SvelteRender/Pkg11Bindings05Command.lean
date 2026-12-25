/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: the subcommand `bindings-page` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: `{"dev", "hydrate", "vars": [value], "parse": [[string, [node]]], "els": [element], "pre":
  [edit], "steps": [step]}`. The elements are bound to the variables; `parse` is the table of the HTML
  fragment parser; `pre` are the changes of the user before hydration.

  Output: `{"states": [state]}`, the state after the mount (or the hydration) and `flushSync()`, and after
  each step: the variables, for each element its value, default value, checkedness, default checkedness,
  attributes, content and the number of writes of its value, and the errors.

  `jsLaws` and `hostLaws` prove that the values and the host of the executable satisfy the hypotheses of the
  theorems. See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import Lean.Data.Json
import SvelteCore
import SvelteRender.Pkg11Bindings05Page

namespace SvelteRender.Pkg11Bindings05.Cmd

open Lean SvelteRender.BindEvents

/-! ## Values -/

/-- What a method of an object returns: a String, an integer, or an object. -/
inductive MRes where
  | str (s : String)
  | num (n : Int)
  | object
  deriving DecidableEq, Repr, Inhabited

/-- The JavaScript values of the generated tests: Strings, integers, Booleans, `null`, `undefined`, Symbols,
    FileLists, Arrays, and objects with own `valueOf` and `toString` methods, or a `@@toPrimitive` method
    that returns its argument. Arrays, FileLists and objects carry an identity; those that a binding
    creates have the identity 0. -/
inductive Val where
  | str (s : String)
  | num (n : Int)
  | bool (b : Bool)
  | null
  | undef
  | sym (id : Nat)
  | files (id : Nat) (len : Nat)
  | arr (id : Nat) (xs : List Val)
  | obj (id : Nat) (vo ts : Option MRes) (prim : Bool)
  deriving Repr, Inhabited

mutual
/-- Equality of values, by identity and contents. -/
def Val.eqb : Val → Val → Bool
  | .str a, .str b => a == b
  | .num a, .num b => a == b
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .undef, .undef => true
  | .sym a, .sym b => a == b
  | .files a n, .files b m => a == b && n == m
  | .arr a xs, .arr b ys => a == b && Val.eqbs xs ys
  | .obj a v t p, .obj b v' t' p' => a == b && v == v' && t == t' && p == p'
  | _, _ => false
/-- Equality of lists of values. -/
def Val.eqbs : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => Val.eqb x y && Val.eqbs xs ys
  | _, _ => false
end

mutual
theorem Val.eqb_iff : ∀ x y : Val, Val.eqb x y = true ↔ x = y
  | .str a, y => by cases y <;> simp [Val.eqb]
  | .num a, y => by cases y <;> simp [Val.eqb]
  | .bool a, y => by cases y <;> simp [Val.eqb]
  | .null, y => by cases y <;> simp [Val.eqb]
  | .undef, y => by cases y <;> simp [Val.eqb]
  | .sym a, y => by cases y <;> simp [Val.eqb]
  | .files a n, y => by cases y <;> simp [Val.eqb]
  | .arr a xs, y => by cases y <;> simp [Val.eqb, Val.eqbs_iff xs]
  | .obj a v t p, y => by cases y <;> simp [Val.eqb, and_assoc]
theorem Val.eqbs_iff : ∀ x y : List Val, Val.eqbs x y = true ↔ x = y
  | [], y => by cases y <;> simp [Val.eqbs]
  | x :: xs, y => by cases y <;> simp [Val.eqbs, Val.eqb_iff x, Val.eqbs_iff xs]
end

instance : DecidableEq Val := fun x y => decidable_of_iff _ (Val.eqb_iff x y)

mutual
/-- ToString of a value of an Array, as `Array.prototype.join` uses it. -/
def Val.join1 : Val → String
  | .str s => s
  | .num n => toString n
  | .bool b => if b then "true" else "false"
  | .null | .undef | .sym _ => ""
  | .files _ _ | .obj _ _ _ _ => "[object Object]"
  | .arr _ xs => ",".intercalate (Val.joins xs)
/-- The Strings of the elements of an Array. -/
def Val.joins : List Val → List String
  | [] => []
  | x :: xs => Val.join1 x :: Val.joins xs
end

/-- The value that a method returns. -/
def MRes.val : MRes → Val
  | .str s => .str s
  | .num n => .num n
  | .object => .obj 0 none none false

/-- The operations on the values (`JsOps`). Strict equality is equality: two different Arrays or objects have
    different identities. There is no NaN and no negative zero. ToNumber is for the Strings that the host lets
    through: integers. -/
def ops : JsOps Val where
  strictEq a b := a == b
  same a b := a == b
  sameValueZero a b := a == b
  nullish v := match v with | .null | .undef => true | _ => false
  toBool v := match v with
    | .str s => s != ""
    | .num n => n != 0
    | .bool b => b
    | .null | .undef => false
    | _ => true
  str := .str
  bool := .bool
  null := .null
  undef := .undef
  toNumber s := .num (s.toInt?.getD 0)
  arr := .arr 0
  includes v x := match v, x with
    | .arr _ xs, x => xs.any (· == x)
    | .str s, .str t => t == "" || (s.splitOn t).length > 1
    | _, _ => false
  isObject v := match v with | .files _ _ | .arr _ _ | .obj _ _ _ _ => true | _ => false
  exotic v := match v with
    | .obj _ _ _ true => some (fun h => .str (match h with | .default => "default" | .string => "string"))
    | _ => none
  method v m := match v, m with
    | .obj _ (some r) _ _, .valueOf => some r.val
    | .obj _ none _ _, .valueOf => some (.obj 0 none none false)
    | .obj _ _ (some r) _, .toString => some r.val
    | .obj _ _ none _, .toString => some (.str "[object Object]")
    | .arr _ xs, .toString => some (.str (",".intercalate (Val.joins xs)))
    | .files _ _, .toString => some (.str "[object FileList]")
    | _, _ => none
  primString v := match v with
    | .str s => some s
    | .num n => some (toString n)
    | .bool b => some (if b then "true" else "false")
    | .null => some "null"
    | .undef => some "undefined"
    | _ => none

theorem textOf_str (h : Hint) (s : String) : textOf ops h (.str s) = some s := by
  simp [textOf, toPrimitive, ops]

/-- **The values of the executable satisfy the laws** (`JLaws`, bind.content.set, bind.value.property). -/
theorem jsLaws : JLaws ops where
  base := {
    strictEq_str := fun a b => by
      show (Val.str a == Val.str b) = _
      rw [Bool.eq_iff_iff]; simp
    strictEq_bool := fun a b => by
      show (Val.bool a == Val.bool b) = _
      rw [Bool.eq_iff_iff]; simp
    nullish_str := fun _ => rfl
    nullish_bool := fun _ => rfl
    domString_str := fun a => by simp [JsOps.toB]; exact by rw [show ops.str a = .str a from rfl, textOf_str]; rfl
    domString_of_strictEq := fun v a h => by
      have : v = .str a := by simpa [JsOps.toB, ops] using h
      subst this; simp [JsOps.toB, textOf_str]
    nullish_not_str := fun v a h => by
      cases v <;> simp_all [JsOps.toB, ops]
    toBool_bool := fun b => rfl
    strictEq_symm := fun a b => by
      show (a == b) = (b == a)
      exact Bool.beq_comm
    includes_arr := fun l x => rfl
    same_refl := fun x => by simp [JsOps.toB, ops]
    sameValueZero_refl := fun x => by simp [JsOps.toB, ops] }
  textOf_str := textOf_str
  cong_nullish a b h := by have : a = b := by simpa [ops] using h
                           rw [this]
  cong_toBool a b h := by have : a = b := by simpa [ops] using h
                          rw [this]
  cong_eq a b c h := by have : a = b := by simpa [ops] using h
                        rw [this]
  cong_text a b _ h := by have : a = b := by simpa [ops] using h
                          rw [this]
  toNumber_nullish _ := rfl
  null_nullish := rfl

/-! ## The host -/

/-- The newline normalization of the API value of a `textarea` (HTML). -/
def normNl : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: cs => '\n' :: normNl cs
  | '\r' :: cs => '\n' :: normNl cs
  | c :: cs => c :: normNl cs

theorem normNl_noCr : ∀ l, '\r' ∉ normNl l := by
  intro l
  fun_induction normNl l with
  | case1 => simp
  | case2 cs ih => simp [ih]
  | case3 cs _ ih => simp [ih]
  | case4 c cs _ h ih =>
    intro hm
    rcases List.mem_cons.mp hm with h' | h'
    · exact h h'.symm
    · exact ih h'

theorem normNl_id : ∀ l, '\r' ∉ l → normNl l = l := by
  intro l
  fun_induction normNl l with
  | case1 => simp
  | case2 cs ih => intro h; simp at h
  | case3 cs _ ih => intro h; simp at h
  | case4 c cs _ h ih => intro hm; rw [ih (fun h' => hm (List.mem_cons_of_mem _ h'))]

/-- Whether a String is a valid date of the generated tests, `yyyy-mm-dd` with a month up to 12 and a day up to
    28 (HTML, valid date string). -/
def validDate (s : String) : Bool :=
  match s.splitOn "-" with
  | [y, m, d] => y.length == 4 && m.length == 2 && d.length == 2 && y.isNat && y != "0000" &&
      (match m.toNat?, d.toNat? with
        | some m, some d => 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ 28
        | _, _ => false)
  | _ => false

/-- The integers from 0 to 100, as a range input shows them. -/
def rangeValues : List String := (List.range 101).map toString

/-- The value of a range input with the default limits (HTML) for a String that is an integer or not a
    number. -/
def rangeValue (s : String) : String :=
  if s ∈ rangeValues then s else match s.toInt? with
    | some n => toString (min n.toNat 100)
    | none => "50"

/-- The value sanitization algorithm for the types and Strings of the generated tests (HTML). -/
def san (t s : String) : String :=
  if t = "textarea" then String.ofList (normNl s.toList)
  else if t = "number" then (if s.toInt?.isSome then s else "")
  else if t = "range" then rangeValue s
  else if t = "date" then (if validDate s then s else "")
  else String.ofList (s.toList.filter (fun c => c != '\n' && c != '\r'))

theorem rangeValue_mem (s : String) : rangeValue s ∈ rangeValues := by
  unfold rangeValue
  split
  · assumption
  · split
    · rename_i n _
      exact List.mem_map.mpr ⟨min n.toNat 100, by simp only [List.mem_range]; omega, rfl⟩
    · exact List.mem_map.mpr ⟨50, by simp, rfl⟩

theorem san_idem (t s : String) : san t (san t s) = san t s := by
  unfold san
  split
  · rw [String.toList_ofList, normNl_id _ (normNl_noCr _)]
  · split
    · split <;> simp_all
    · split
      · rw [rangeValue]; simp [rangeValue_mem]
      · split
        · split <;> simp_all
        · simp [String.toList_ofList, List.filter_filter]

/-- The host of the generated tests: `san`, the fragment parser as a table, `innerText` without the line
    breaks of a layout (jsdom has no `innerText`; the tests install an accessor on `textContent`). -/
def host (table : List (String × List DNode)) : Host Val where
  san := san
  parse s := (table.lookup s).getD (if s = "" then [] else [.text s])
  innerText := textContents
  textFragment s := if s = "" then [] else [.text s]
  isFileList v := match v with | .files _ _ => true | _ => false

/-- **The host of the executable satisfies the laws** (`HLaws`). -/
theorem hostLaws (table : List (String × List DNode)) : HLaws ops (host table) where
  san_idem := san_idem
  num_self _ _ _ := by simp [ops]

/-! ## JSON -/

/-- A value from its JSON form. -/
partial def valOf (j : Json) : Except String Val := do
  match j with
  | .str s => return .str s
  | .num n => return .num n.mantissa
  | .bool b => return .bool b
  | .null => return .null
  | .arr _ => throw "an Array needs an identity"
  | _ =>
    if (j.getObjVal? "undefined").isOk then return .undef
    if let .ok i := j.getObjValAs? Nat "sym" then return .sym i
    if let .ok i := j.getObjValAs? Nat "files" then return .files i (← j.getObjValAs? Nat "length")
    if let .ok i := j.getObjValAs? Nat "arr" then
      return .arr i (← (← j.getObjValAs? (List Json) "items").mapM valOf)
    let i ← j.getObjValAs? Nat "obj"
    let res (k : String) : Except String (Option MRes) := match j.getObjVal? k with
      | .error _ => .ok none
      | .ok (.str s) => .ok (some (.str s))
      | .ok (.num n) => .ok (some (.num n.mantissa))
      | .ok _ => .ok (some .object)
    return .obj i (← res "valueOf") (← res "toString") ((j.getObjValAs? Bool "prim").toOption.getD false)

/-- The JSON form of a value: objects by their identity. -/
partial def valJ : Val → Json
  | .str s => .str s
  | .num n => .num (JsonNumber.fromInt n)
  | .bool b => .bool b
  | .null => .null
  | .undef => .mkObj [("undefined", .bool true)]
  | .sym i => .mkObj [("sym", toJson i)]
  | .files _ n => .mkObj [("files", toJson n)]
  | .arr _ xs => .arr (xs.map valJ).toArray
  | .obj i _ _ _ => .mkObj [("obj", toJson i)]

/-- An expression of a template: a variable, a constant, whether an expression is equal to a constant, or a
    String concatenation. -/
partial def exprOf (j : Json) : Except String (Store Val → Val) := do
  if let .ok n := j.getObjValAs? Nat "var" then return fun σ => σ n
  if let .ok v := j.getObjVal? "lit" then let v ← valOf v; return fun _ => v
  if let .ok es := j.getObjValAs? (List Json) "cat" then
    let fs ← es.mapM exprOf
    return fun σ => .str (String.join (fs.map (fun f => exprText ops (f σ))))
  let .ok [a, b] := j.getObjValAs? (List Json) "eq" | throw s!"not an expression: {j.compress}"
  let f ← exprOf a
  let g ← exprOf b
  return fun σ => .bool (f σ == g σ)

/-- A template node from its JSON form. -/
partial def tnodeOf (j : Json) : Except String (TNode Val) := do
  if let .ok s := j.getStr? then return .text s
  if let .ok e := j.getObjVal? "expr" then return .expr (← exprOf e)
  let list (k : String) : Except String (List (TNode Val)) := do
    ((j.getObjValAs? (List Json) k).toOption.getD []).mapM tnodeOf
  if let .ok tag := j.getObjValAs? String "tag" then
    let as ← ((j.getObjValAs? (List Json) "attrs").toOption.getD []).mapM (fun a => do
      return ((← a.getArrVal? 0 >>= Json.getStr?), (← exprOf (← a.getArrVal? 1))))
    return .el tag as (← list "kids")
  if let .ok e := j.getObjVal? "if" then
    let f ← exprOf e
    return .block (fun σ => if ops.toBool (f σ) then [(.bool true, 0)] else [(.bool false, 1)])
      [← list "then", ← list "else"]
  if let .ok e := j.getObjVal? "key" then
    let f ← exprOf e
    return .block (fun σ => [(f σ, 0)]) [← list "kids"]
  let f ← exprOf (← j.getObjVal? "each")
  return .block (fun σ => match f σ with
    | .arr _ xs => (List.range xs.length).map (fun (i : Nat) => (.num (i : Int), 0))
    | _ => []) [← list "kids"]

/-- A DOM node from its JSON form. -/
partial def dnodeOf (j : Json) : Except String DNode := do
  if let .ok s := j.getStr? then return .text s
  let as ← ((j.getObjValAs? (List Json) "attrs").toOption.getD []).mapM (fun a => do
    return ((← a.getArrVal? 0 >>= Json.getStr?), (← a.getArrVal? 1 >>= Json.getStr?)))
  return .el (← j.getObjValAs? String "tag") as
    (← ((j.getObjValAs? (List Json) "kids").toOption.getD []).mapM dnodeOf)

/-- An element of the page: its binding and its start tag with its children. -/
def elOf (j : Json) : Except String (Ctl Val × Tag Val) := do
  let str (k : String) := (j.getObjValAs? String k).toOption.getD ""
  let kind : Kind Val ← match str "kind" with
    | "value" => pure .value
    | "checked" => pure .checked
    | "files" => pure .files
    | "group" => do
      pure (.group (← j.getObjValAs? Nat "group") (str "type" == "checkbox")
        (← match j.getObjVal? "gv" with | .ok v => valOf v | .error _ => pure .undef))
    | "innerHTML" => pure (.content .innerHTML)
    | "innerText" => pure (.content .innerText)
    | "textContent" => pure (.content .textContent)
    | "plain" => pure .plain
    | k => throw s!"unknown kind {k}"
  let ce : CE := match j.getObjVal? "contenteditable" with
    | .ok (.str s) => .text s
    | .ok (.bool true) => .valueless
    | _ => .absent
  let attrs ← ((j.getObjValAs? (List Json) "attrs").toOption.getD []).mapM (fun a => do
    return ((← a.getArrVal? 0 >>= Json.getStr?), (← a.getArrVal? 1 >>= Json.getStr?)))
  let kids ← ((j.getObjValAs? (List Json) "kids").toOption.getD []).mapM tnodeOf
  return (⟨kind, (j.getObjValAs? Nat "var").toOption.getD 0, ce,
    (j.getObjValAs? Bool "defaults").toOption.getD false⟩, ⟨str "type", attrs, kids⟩)

/-- An edit of an element. -/
def editOf (j : Json) : Except String (Nat × Edit Val) := do
  let i ← j.getObjValAs? Nat "el"
  if let .ok s := j.getObjValAs? String "value" then return (i, .value s)
  if let .ok s := j.getObjValAs? String "partial" then return (i, .partialDate s)
  if let .ok c := j.getObjValAs? Bool "checked" then return (i, .checked c)
  if let .ok f := j.getObjVal? "choose" then return (i, .files (← valOf f))
  if let .ok d := j.getObjValAs? (List Json) "content" then return (i, .content (← d.mapM dnodeOf))
  return (i, .type (← j.getObjValAs? String "type"))

/-- A step. -/
def stepOf (j : Json) : Except String (Step Val) := do
  if let .ok s := j.getStr? then
    return if s == "flush" then .flush else .tick
  if let .ok b := j.getObjValAs? Nat "assign" then return .assign b (← valOf (← j.getObjVal? "to"))
  let (i, x) ← editOf j
  return if (j.getObjValAs? Bool "silent").toOption.getD false then .silent i x else .user i x

/-- The JSON form of the state of a page. -/
def stateJ (E : Env Val) (nv : Nat) (p : Page Val) : Json :=
  .mkObj [("vars", .arr ((List.range nv).map (fun i => valJ (p.vars i))).toArray),
    ("els", .arr ((List.range E.n).map (fun i =>
      let e := p.els i
      Json.mkObj [("value", e.val E.H), ("dflt", e.dflt), ("checked", e.checkedness),
        ("dfltChecked", e.dfltChecked), ("valueAttr", toJson (e.attr "value")),
        ("checkedAttr", (e.attr "checked").isSome),
        ("html", htmls e.content.nodes), ("files", (e.files.map valJ).getD .null),
        ("entry", e.entry), ("writes", e.writes.length)])).toArray),
    ("error", toJson (p.error.map Err.code)), ("rejected", toJson (p.rejected.map Err.code))]

/-- The run of an input. -/
def runPage (j : Json) : Except String Json := do
  let vars ← (← j.getObjValAs? (List Json) "vars").mapM valOf
  let table ← ((j.getObjValAs? (List Json) "parse").toOption.getD []).mapM (fun r => do
    return ((← r.getArrVal? 0 >>= Json.getStr?),
      (← (← r.getArrVal? 1 >>= fromJson? (α := List Json)).mapM dnodeOf)))
  let els ← (← j.getObjValAs? (List Json) "els").mapM elOf
  let hydrating := (j.getObjValAs? Bool "hydrate").toOption.getD false
  let ctl0 : Ctl Val := ⟨.plain, 0, .absent, false⟩
  let E : Env Val := ⟨ops, host table, (j.getObjValAs? Bool "dev").toOption.getD false, els.length,
    fun i => ((els[i]?).map (·.1)).getD ctl0⟩
  let σ : Store Val := fun i => vars.getD i .undef
  let mk (i : Nat) : El Val := match els[i]? with
    | some (c, t) =>
      let files := if t.type == "file" then some (.files (1000 + i) 0) else none
      if hydrating then serverEl E σ files c t else clientEl ops σ files t
    | none => El.fresh "" [] (.dom []) none
  let pre ← ((j.getObjValAs? (List Json) "pre").toOption.getD []).mapM editOf
  let p0 := pre.foldl (fun p x => memo E.n (edit E.H x.1 p x.2)) (memo E.n (Page.start σ mk))
  let steps ← ((j.getObjValAs? (List Json) "steps").toOption.getD []).mapM stepOf
  let p1 := mount E hydrating p0
  let (_, out) := steps.foldl (fun (acc : Page Val × Array Json) s =>
    let q := step E acc.1 s
    (q, acc.2.push (stateJ E vars.length q))) (p1, #[stateJ E vars.length p1])
  return .mkObj [("states", .arr out)]

end Cmd

/-- The subcommand `bindings-page` (sec-annex-d-render-pkg-11-05). -/
def pageCommand : SvelteCore.Command where
  name := "bindings-page"
  summary := "run a page of elements with bind:value, bind:checked, bind:group, bind:files and content bindings, mounted or hydrated"
  run := Cmd.runPage

end SvelteRender.Pkg11Bindings05
