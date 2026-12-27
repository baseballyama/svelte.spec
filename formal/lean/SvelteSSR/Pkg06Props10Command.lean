/-
  Annex D.7 (SvelteSSR), package 06-props-10: the subcommand `server-props` of `svelte-model`
  (sec-annex-d-core-executable). It runs `render` of `Pkg06Props10.lean` and reads the identifiers back
  from the HTML text with the HTML parser of `Parse.lean`.

  Input: { "comp": comp, "props": [[name, value], ...]?, "prefix": text?, "fnAgain": bool?, "dev": bool? }

    value = null | bool | number | text | { "undefined": true }
    expr  = ["lit", value] | ["var", i] | ["set", i, expr] | ["get", expr, k] | ["put", expr, k, expr]
          | ["new"] | ["ext", expr, k, expr] | ["keys", expr] | ["typeof", expr] | ["same", expr, expr]
          | ["inspect", [expr, ...]] | ["inspectW", [expr, ...], expr, expr]
          | ["log", label, expr] | ["seq", expr, expr] | ["cat", expr, expr] | ["fail", label]
    comp  = { "id": bool?, "decl": decl?, "script": [{ "let": expr } | { "do": expr }, ...]?, "body": [node, ...] }
    decl  = "ident" | { "params": [param, ...], "rest": bool? }
    param = { "key": { "name": text } | { "string": text } | { "number": text }, "fallback": expr?, "bindable": bool? }
    node  = { "text": expr } | { "el": tag, "kids": [node, ...] } | { "if": expr, "then": [node, ...], "else": [node, ...] }
          | { "comp": comp, "args": [arg, ...]?, "content": bool? }
    arg   = { "prop": [name, expr] } | { "spread": expr } | { "bind": [name, binding] }
    binding = { "var": i } | { "mem": [expr, k] } | { "get": expr, "set": expr }

  Output: { "html": text, "log": [label, ...], "ids": [text, ...], "read": [text, ...], "written": n, "renders": n } or
  { "error": code, "log": [...] }: the `body`; what the components logged; the values of `$props.id()` of
  the instances of the output, in document order, and those that the parsed text gives; how often the
  plain form of `$inspect` wrote to the console; the number of renderings of templates.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg06Props10

namespace SvelteSSR.Pkg06Props10.Cmd

open Lean SvelteSSR.Pkg06Props10
open SvelteStatic.Pkg06Props03 (PropKey)

instance : Inhabited Node := ⟨.text .new⟩
instance : Inhabited Comp := ⟨.mk false .none [] .nil⟩

/-- A value. -/
def val : Json → Except String Val
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | .num n => if n.exponent = 0 ∧ 0 ≤ n.mantissa then .ok (.num n.mantissa.toNat) else .error "not a natural number"
  | _ => .ok .undef

/-- The list under a key; none if there is no such key. -/
def arr (j : Json) (k : String) : Except String (List Json) :=
  match (j.getObjVal? k).toOption with
  | none => pure []
  | some l => do pure (← l.getArr?).toList

/-- A flag, false if it is not given. -/
def flag (j : Json) (k : String) : Bool := (j.getObjValAs? Bool k).toOption.getD false

/-- Expressions as a list. -/
def exprs (l : List Expr) : Exprs := l.foldr .cons .nil

/-- An expression. -/
partial def expr (j : Json) : Except String Expr := do
  let l := (← j.getArr?).toList
  match l with
  | [.str "lit", v] => .lit <$> val v
  | [.str "var", i] => .var <$> i.getNat?
  | [.str "set", i, e] => pure (.set (← i.getNat?) (← expr e))
  | [.str "get", e, k] => pure (.get (← expr e) (← k.getStr?))
  | [.str "put", e, k, v] => pure (.put (← expr e) (← k.getStr?) (← expr v))
  | [.str "new"] => pure .new
  | [.str "ext", e, k, v] => pure (.ext (← expr e) (← k.getStr?) (← expr v))
  | [.str "keys", e] => .keys <$> expr e
  | [.str "typeof", e] => .typeof <$> expr e
  | [.str "same", a, b] => pure (.same (← expr a) (← expr b))
  | [.str "log", l, e] => pure (.log (← l.getStr?) (← expr e))
  | [.str "seq", a, b] => pure (.seq (← expr a) (← expr b))
  | [.str "cat", a, b] => pure (.cat (← expr a) (← expr b))
  | [.str "fail", l] => .fail <$> l.getStr?
  | [.str "inspect", .arr es] => pure (.inspect (exprs (← es.toList.mapM expr)))
  | [.str "inspectW", .arr es, a, b] => pure (.inspectW (exprs (← es.toList.mapM expr)) (← expr a) (← expr b))
  | _ => throw s!"not an expression: {j.compress}"

/-- A property of a pattern. -/
def param (j : Json) : Except String Param := do
  let k ← j.getObjVal? "key"
  let key : PropKey ← match (k.getObjValAs? String "name").toOption, (k.getObjValAs? String "string").toOption with
    | some n, _ => pure (.name n)
    | _, some s => pure (.string s)
    | _, _ => .number <$> k.getObjValAs? String "number"
  let fallback ← match (j.getObjVal? "fallback").toOption with
    | some e => some <$> expr e
    | none => pure none
  pure ⟨key, fallback, flag j "bindable"⟩

/-- A props declaration. -/
def decl (j : Json) : Except String Decl := do
  match (j.getObjVal? "decl").toOption with
  | none => pure .none
  | some (.str _) => pure .ident
  | some d => pure (.pattern (← (← arr d "params").mapM param) (flag d "rest"))

/-- A binding expression. -/
def binding (j : Json) : Except String Bnd := do
  match (j.getObjVal? "var").toOption, (j.getObjVal? "mem").toOption with
  | some i, _ => .var <$> i.getNat?
  | _, some m => pure (.mem (← expr (← m.getArrVal? 0)) (← (← m.getArrVal? 1).getStr?))
  | _, _ => pure (.fn (← expr (← j.getObjVal? "get")) (← expr (← j.getObjVal? "set")))

/-- An attribute of a component element. -/
def arg (j : Json) : Except String Arg := do
  match (j.getObjVal? "prop").toOption, (j.getObjVal? "spread").toOption with
  | some p, _ => pure (.prop (← (← p.getArrVal? 0).getStr?) (← expr (← p.getArrVal? 1)))
  | _, some e => .spread <$> expr e
  | _, _ => do
    let b ← j.getObjVal? "bind"
    pure (.bind (← (← b.getArrVal? 0).getStr?) (← binding (← b.getArrVal? 1)))

/-- A statement of an instance script. -/
def stmt (j : Json) : Except String Stmt := do
  match (j.getObjVal? "let").toOption with
  | some e => .letv <$> expr e
  | none => .expr <$> expr (← j.getObjVal? "do")

/-- The nodes as a fragment. -/
def frag (l : List Node) : Frag := l.foldr .cons .nil

mutual
/-- A node of a template. -/
partial def node (j : Json) : Except String Node := do
  if let some e := (j.getObjVal? "text").toOption then return .text (← expr e)
  if let some t := (j.getObjValAs? String "el").toOption then return .el t (frag (← (← arr j "kids").mapM node))
  if let some e := (j.getObjVal? "if").toOption then
    return .ifc (← expr e) (frag (← (← arr j "then").mapM node)) (frag (← (← arr j "else").mapM node))
  return .comp (← (← arr j "args").mapM arg) (flag j "content") (← comp (← j.getObjVal? "comp"))
/-- A component. -/
partial def comp (j : Json) : Except String Comp := do
  pure (.mk (flag j "id") (← decl j) (← (← arr j "script").mapM stmt) (frag (← (← arr j "body").mapM node)))
end

/-- The code of an exception. -/
def Err.code : Err → String
  | .user l => l
  | .typeErr => "TypeError"
  | .refErr => "ReferenceError"
  | .svelte c => c
  | .fuel => "fuel"

/-- Runs the command. -/
def run (j : Json) : Except String Json := do
  let c ← comp (← j.getObjVal? "comp")
  let props ← (← arr j "props").mapM fun p => do pure (← (← p.getArrVal? 0).getStr?, ← val (← p.getArrVal? 1))
  let C : Cfg := { dev := flag j "dev"
                   pre := (j.getObjValAs? String "prefix").toOption.map String.toList
                   fnAgain := (j.getObjValAs? Bool "fnAgain").toOption.getD true }
  let strs (l : List Str) : Json := .arr (l.map fun s => Json.str (String.ofList s)).toArray
  let (r, s) := render C props c
  let log := ("log", Json.arr (s.trace.filterMap fun e => match e with | .log l => some (.str l) | _ => none).toArray)
  match r with
  | .error e => pure (Json.mkObj [("error", .str (Err.code e)), log])
  | .ok o => pure (Json.mkObj [("html", .str (String.ofList (bodyText o))), log, ("ids", strs o.ids),
      ("read", strs (idsInL (parseHtml (bodyText o)))),
      ("written", toJson (s.trace.filter fun e => match e with | .out _ _ => true | _ => false).length),
      ("renders", toJson (s.trace.filter fun e => match e with | .render _ => true | _ => false).length)])

/-- `server-props` (sec-props-rune-server, sec-props-id-server, sec-bindable-rune-server). -/
def commands : List SvelteCore.Command :=
  [{ name := "server-props",
     summary := "render components on the server: the destructuring of $props(), $props.id(), the write-back of bindable props (sec-props-rune-server, sec-props-id-server, sec-bindable-rune-server)",
     run := run }]

end SvelteSSR.Pkg06Props10.Cmd
