/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-01: the subcommand
  `reactive-objects` of `svelte-model` (sec-annex-d-core-executable): it runs `run` of
  Pkg20StdlibReactivity01.lean, the function that the theorems are about, on the realm after the
  evaluation of the modules in a variant. The host's `Date` is given by tables. The URL Standard is
  `urlOracle`, for http and https URLs whose parts are made of ASCII letters, digits, dots and slashes and
  need no normalization; it does not tell an empty query `?` or fragment `#` from none, so programs do not
  use the empty ones. The generated tests check it against the host's `URL` through the programs.

  Input: { "variant": "client" | "server", "own": { "map": [[key, prop], ...], "set": ..., "date": ..., "url": ..., "params": ... },
           "ctor": [[[v, ...], t], ...], "res": [[name, [v, ...], t, v], ...], "write": [[name, [v, ...], t, t, v], ...],
           "ops": [op, ...] }
    key   a String, or "@@iterator", "@@toPrimitive", "@@toStringTag"
    prop  { "method": key } | { "accessor": key, "setter": bool } | "constructor" | { "tag": s }
    t     a time value: an integer, or null for NaN
    v     an integer, a String, a Boolean, null, { "undefined": true }, { "nan": true } or { "ref": i }
    op    { "op": "new", "side": side, "cls": cls, "init": init }: init is a list of pairs (map, params), a list of
            values (set, date), or a String (url)
          { "op": "method" | "get" | "set" | "call" | "callSet" | "query" | "next" | "instanceof" | "tag" | "protoOf" | "own" |
            "names" | "typeof" | "current", ... } with the fields of `Op`
    side  "builtin" | "svelte"
  Output: { "std": bool, "log": [...] }: whether the own properties satisfy `Std` (`stdB`), and the
    results in order (`outJ`).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteStdlib.R20Command
import SvelteStdlib.Pkg20StdlibReactivity01Program

namespace SvelteStdlib
namespace Pkg20StdlibReactivity01

open Lean

/-- A URL record of such a URL; `port`, `query` and `frag` are empty when there is none. -/
structure URec where
  scheme : String
  user : String := ""
  pass : String := ""
  host : String
  port : String := ""
  path : String := "/"
  query : String := ""
  frag : String := ""

def defaultPort (scheme : String) : String := if scheme = "http" then "80" else if scheme = "https" then "443" else ""

/-- The two parts of a String around the first `sep`, the second one empty when there is none. -/
def cut (s sep : String) : String × String :=
  match s.splitOn sep with
  | [] => ("", "")
  | a :: l => (a, sep.intercalate l)

def dropPrefix (p s : String) : String := if s.startsWith p then (s.drop p.length).toString else s

def URec.withPort (u : URec) (p : String) : URec := { u with port := if p = defaultPort u.scheme then "" else p }

def URec.withHost (u : URec) (s : String) : URec :=
  let (h, p) := cut s ":"
  let u := { u with host := h }
  if p = "" then u else u.withPort p

/-- The URL parser on these URLs. -/
def parseURL (s : String) : Option URec :=
  let (scheme, rest) := cut s "://"
  if rest = "" ∨ (scheme ≠ "http" ∧ scheme ≠ "https") then none
  else
    let (rest, frag) := cut rest "#"
    let (rest, query) := cut rest "?"
    let (auth, path) := cut rest "/"
    let (cred, host) := match auth.splitOn "@" with
      | [c, h] => (c, h)
      | _ => ("", auth)
    let (user, pass) := cut cred ":"
    some (({ scheme, user, pass, host := "", path := "/" ++ path, query, frag } : URec).withHost host)

def URec.hostS (u : URec) : String := u.host ++ (if u.port = "" then "" else ":" ++ u.port)

def URec.get (u : URec) : FullURL.Comp → String
  | .protocol => u.scheme ++ ":"
  | .username => u.user
  | .password => u.pass
  | .hostname => u.host
  | .port => u.port
  | .pathname => u.path
  | .hash => if u.frag = "" then "" else "#" ++ u.frag
  | .search => FullURL.searchStr u.query

def URec.href (u : URec) : String :=
  let pass := if u.pass = "" then "" else ":" ++ u.pass
  let cred := if u.user = "" ∧ u.pass = "" then "" else u.user ++ pass ++ "@"
  u.scheme ++ "://" ++ cred ++ u.hostS ++ u.path ++ u.get .search ++ u.get .hash

/-- The setters of `URL.prototype` on these URLs. -/
def URec.set (u : URec) (s : FullURL.Setter) (v : String) : URec :=
  match s with
  | .comp .protocol =>
    let p := (cut v ":").1
    if p = "http" ∨ p = "https" then { u with scheme := p }.withPort u.port else u
  | .comp .username => { u with user := v }
  | .comp .password => { u with pass := v }
  | .comp .hostname => { u with host := v }
  | .comp .port => u.withPort v
  | .comp .pathname => { u with path := "/" ++ dropPrefix "/" v }
  | .comp .hash => { u with frag := dropPrefix "#" v }
  | .comp .search => { u with query := dropPrefix "?" v }
  | .host => u.withHost v
  | .href => (parseURL v).getD u

/-- The URL Standard on these URLs. -/
def urlOracle : FullURL.Oracle URec where
  get := URec.get
  set := URec.set
  host := URec.hostS
  origin u := u.scheme ++ "://" ++ u.hostS
  href := URec.href
  parseQ := R20Cmd.parseQ
  ser := R20Cmd.ser
  sortL := R20Cmd.oracle.sortL

/-- The tables of the host's `Date`. -/
structure Tables where
  own : Cls → List (PKey × HPrp)
  ctor : List (List Val × T)
  res : List (String × List Val × T × Val)
  write : List (String × List Val × T × T × Val)

/-- The host given by tables; a value that a table lacks is the String "missing". -/
def tableHost (tb : Tables) : Host URec where
  own := tb.own
  dateOf args := ((tb.ctor.find? fun p => p.1 = args).map (·.2)).getD none
  dres n args t := ((tb.res.find? fun p => p.1 = n ∧ p.2.1 = args ∧ p.2.2.1 = t).map (·.2.2.2)).getD (.str "missing")
  dset n args t := ((tb.write.find? fun p => p.1 = n ∧ p.2.1 = args ∧ p.2.2.1 = t).map (·.2.2.2)).getD (none, .str "missing")
  url := urlOracle
  parser := { parse := fun s _ => parseURL s }
  u0 := { scheme := "https", host := "a.test" }

def valOfJ (j : Json) : Except String Val :=
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .num _ => .num <$> j.getInt?
  | .obj _ =>
    match j.getObjVal? "undefined", j.getObjVal? "nan", j.getObjVal? "ref" with
    | .ok _, _, _ => pure .undef
    | _, .ok _, _ => pure .nan
    | _, _, .ok i => .ref <$> i.getNat?
    | _, _, _ => throw "bad value"
  | _ => throw "bad value"

def valJ : Val → Json
  | .undef => Json.mkObj [("undefined", .bool true)]
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (JsonNumber.fromInt n)
  | .nan => Json.mkObj [("nan", .bool true)]
  | .str s => .str s
  | .ref i => Json.mkObj [("ref", .num (i : JsonNumber))]

def keyOf (s : String) : PKey :=
  if s = "@@iterator" then .iterator else if s = "@@toPrimitive" then .toPrimitive
  else if s = "@@toStringTag" then .toStringTag else .str s

def keyJ : PKey → Json
  | .str s => .str s
  | .iterator => .str "@@iterator"
  | .toPrimitive => .str "@@toPrimitive"
  | .toStringTag => .str "@@toStringTag"

def clsOf : String → Except String Cls
  | "map" => pure .map | "set" => pure .set | "date" => pure .date | "url" => pure .url | "params" => pure .params
  | s => throw s!"unknown class {s}"

def clsJ : Cls → Json
  | .map => .str "map" | .set => .str "set" | .date => .str "date" | .url => .str "url" | .params => .str "params"

def sideOfJ : String → Except String Side
  | "builtin" => pure .builtin | "svelte" => pure .svelte
  | s => throw s!"unknown side {s}"

def sideJ : Side → Json
  | .builtin => .str "builtin" | .svelte => .str "svelte"

def modOf : String → Except String Mod
  | "reactivity" => pure .reactivity | "window" => pure .window | "store" => pure .store
  | s => throw s!"unknown module {s}"

def prpOf (j : Json) : Except String HPrp :=
  match j with
  | .str "constructor" => pure .constructor
  | _ => match j.getObjValAs? String "method", j.getObjValAs? String "accessor", j.getObjValAs? String "tag" with
    | .ok m, _, _ => pure (.method (keyOf m))
    | _, .ok m, _ => do return .accessor (keyOf m) (← j.getObjValAs? Bool "setter")
    | _, _, .ok s => pure (.tag s)
    | _, _, _ => throw "bad property"

def timeOf (j : Json) : Except String T := match j with
  | .null => pure none
  | j => some <$> j.getInt?

def listOf (j : Json) : Except String (List Json) := do return (← j.getArr?).toList

def valsOf (j : Json) : Except String (List Val) := do (← listOf j).mapM valOfJ

def pairsOf (j : Json) : Except String (List (Val × Val)) := do
  (← listOf j).mapM fun p => do match ← listOf p with
    | [a, b] => return (← valOfJ a, ← valOfJ b)
    | _ => throw "bad pair"

def ownOf (j : Json) (c : String) : Except String (List (PKey × HPrp)) := do
  (← listOf (← j.getObjVal? c)).mapM fun p => do match ← listOf p with
    | [k, q] => return (keyOf (← k.getStr?), ← prpOf q)
    | _ => throw "bad own property"

def tablesOf (j : Json) : Except String Tables := do
  let o ← j.getObjVal? "own"
  let map ← ownOf o "map"
  let set ← ownOf o "set"
  let date ← ownOf o "date"
  let url ← ownOf o "url"
  let params ← ownOf o "params"
  let ctor ← (← listOf (← j.getObjVal? "ctor")).mapM fun p => do match ← listOf p with
    | [a, t] => return (← valsOf a, ← timeOf t)
    | _ => throw "bad ctor row"
  let res ← (← listOf (← j.getObjVal? "res")).mapM fun p => do match ← listOf p with
    | [n, a, t, v] => return (← n.getStr?, ← valsOf a, ← timeOf t, ← valOfJ v)
    | _ => throw "bad res row"
  let write ← (← listOf (← j.getObjVal? "write")).mapM fun p => do match ← listOf p with
    | [n, a, t, t', v] => return (← n.getStr?, ← valsOf a, ← timeOf t, ← timeOf t', ← valOfJ v)
    | _ => throw "bad write row"
  return { own := fun | .map => map | .set => set | .date => date | .url => url | .params => params, ctor, res, write }

def initOf (c : Cls) (j : Json) : Except String Init := do match c with
  | .map => return .map (← pairsOf j)
  | .set => return .set (← valsOf j)
  | .date => return .date (← valsOf j)
  | .url => return .url (← j.getStr?)
  | .params => return .params (← R20Cmd.pairs j)

def opOf (j : Json) : Except String Op := do
  let s (k : String) : Except String String := j.getObjValAs? String k
  let i : Except String Nat := j.getObjValAs? Nat "i"
  let key : Except String PKey := do return keyOf (← s "k")
  let args : Except String (List Val) := do valsOf (← j.getObjVal? "args")
  let v : Except String Val := do valOfJ (← j.getObjVal? "v")
  let cls : Except String Cls := do clsOf (← s "cls")
  let side : Except String Side := do sideOfJ (← s "side")
  match ← s "op" with
  | "new" => return .new (← side) (← initOf (← cls) (← j.getObjVal? "init"))
  | "method" => return .method (← i) (← key) (← args)
  | "get" => return .get (← i) (← key)
  | "set" => return .set (← i) (← key) (← v)
  | "call" => return .call (← side) (← cls) (← key) (← i) (← args)
  | "callSet" => return .callSet (← side) (← cls) (← key) (← i) (← v)
  | "query" => return .query (← i) (← key) (← args)
  | "next" => return .next (← i)
  | "instanceof" => return .instanceof (← i) (← side) (← cls)
  | "tag" => return .tag (← i)
  | "protoOf" => return .protoOf (← i)
  | "own" => return .own (← cls) (← key)
  | "names" => return .names (← modOf (← s "mod"))
  | "typeof" => return .typeof (← modOf (← s "mod")) (← s "name")
  | "current" => return .current (← modOf (← s "mod")) (← s "name")
  | o => throw s!"unknown op {o}"

def fnJ : Fn → Json
  | .host c k => .arr #[.str "host", clsJ c, keyJ k]
  | .hostSet c k => .arr #[.str "hostSet", clsJ c, keyJ k]
  | .ovr c k => .arr #[.str "ovr", clsJ c, keyJ k]
  | .ovrSet c k => .arr #[.str "ovrSet", clsJ c, keyJ k]
  | .ctor s c => .arr #[.str "ctor", clsJ c, sideJ s]

def protoJ : P → Json
  | .proto s c => .arr #[sideJ s, clsJ c]
  | .iter c => .arr #[.str "iterator", clsJ c]
  | .iterator => .str "iterator"
  | .object => .str "object"

/-- A result as JSON: { "val": v }, { "pair": [v, v] }, "done", { "seen": [[k, v], ...] }, { "list": [v, ...] },
    { "throws": "TypeError" }, { "func": f }, { "proto": p }, { "own": [has, same] }, { "names": [s, ...] },
    "unmodelled". -/
def outJ : Out → Json
  | .val v => Json.mkObj [("val", valJ v)]
  | .pair a b => Json.mkObj [("pair", .arr #[valJ a, valJ b])]
  | .done => .str "done"
  | .seen l => Json.mkObj [("seen", .arr (l.map fun p => Json.arr #[valJ p.1, valJ p.2]).toArray)]
  | .list l => Json.mkObj [("list", .arr (l.map valJ).toArray)]
  | .typeError => Json.mkObj [("throws", .str "TypeError")]
  | .func f => Json.mkObj [("func", fnJ f)]
  | .proto p => Json.mkObj [("proto", protoJ p)]
  | .own a b => Json.mkObj [("own", .arr #[.bool a, .bool b])]
  | .names l => Json.mkObj [("names", .arr (l.map Json.str).toArray)]
  | .unmodelled => .str "unmodelled"

/-- The subcommand `reactive-objects` (sec-annex-d-stdlib-executable). -/
def objectsCmd (j : Json) : Except String Json := do
  let tb ← tablesOf j
  let v ← match ← j.getObjValAs? String "variant" with
    | "client" => pure Variant.client
    | "server" => pure Variant.server
    | s => throw s!"unknown variant {s}"
  let ops ← (← listOf (← j.getObjVal? "ops")).mapM opOf
  return Json.mkObj [("std", .bool (stdB tb.own)),
    ("log", .arr ((run (tableHost tb) (World.init v) ops).2.map outJ).toArray)]

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "reactive-objects",
     summary := "run a program over maps, sets, dates, URLs and search params, built-in ones and those of svelte/reactivity in either variant: prototype chains, methods called with any this value, iterators, installed methods, module exports",
     run := objectsCmd }]

end Pkg20StdlibReactivity01
end SvelteStdlib
