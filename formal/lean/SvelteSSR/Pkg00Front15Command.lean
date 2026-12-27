/-
  Annex D.7 (SvelteSSR), work package 00-front-15: the subcommand `ssr-profile` of `svelte-model`, which performs
  `render(component, options)` of `svelte/server` (`render`, conformance.profile.ssr) for a program given as JSON.

  Input: { "comps": [comp, ...], "props": {name: expr}, "mode": "sync" | "async", "transform"?: expr }: the first component
  is the root.

    comp  = { "name": name, "script": [stmt, ...], "body": [node, ...], "css"?: text, "hash"?: text }
    stmt  = ["props", [[name, expr | null, bindable], ...]] | ["state", x, e] | ["let", x, e] | ["run", e] | ["destroy", e]
    node  = ["text", part, ...] | ["html", e] | ["el", tag, [item, ...], [node, ...]] (the tag "svg:name" is in the SVG
            namespace) | ["dyn", e, [item, ...], [node, ...]] | ["if", e, [node, ...], [node, ...]]
          | ["each", e, pattern | null, index | null, key | null, [node, ...], [node, ...]] | ["key", e, [node, ...]]
          | ["await", e, [node, ...], pattern | null, [node, ...]] | ["snippet", name, params, [node, ...]]
          | ["const", pattern, e] | ["decl", x, e] | ["debug", x, ...] | ["render", f, [e, ...], optional]
          | ["comp", e, dynamic, [item, ...], [node, ...], params]: the snippet nodes among the nodes are props, the others are
            the content, whose parameters are `params`
          | ["slot", name, [item, ...], [node, ...]] | ["wrap", namespace, [[name, value], ...], [node, ...]]
          | ["boundary", sprop, sprop, [node, ...]] | ["head", [node, ...]] | ["title", part, ...] | ["silent", [item, ...]]
          | ["comment", text]
    sprop = null | {"snip": name} | {"e": e}
    part  = text | {"e": e};  value = null | [part, ...]
    item  = ["attr", name, value] | ["class", value] | ["style", value] | ["class:", name, e] | ["style:", name, value, important]
          | ["on", type, e] | ["spread", e] | ["bind", name, e] | ["bind", name, getter, setter] | ["quiet", e]

  An expression is one of the tiny language (`SvelteRender/Tiny.lean`) with the functions `log(label, v)`, `boom(v)`,
  `ok(v)`, `bad(v)` and `raw(html)`; or `await e`; or an arrow function `(x, ...) => body` whose body is an expression or
  `(x = e)`.

  Output: { "body": text, "head": text, "logs": [value, ...] } or { "throws": value, "logs": [value, ...] }.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Exe
import SvelteSSR.Pkg00Front15Render

namespace SvelteSSR.Pkg00Front15.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx)

/-! ## Values and the store -/

/-- The values of the command. `cell n` is a state variable, which is only in scopes; `thunk` is an arrow function. -/
inductive W where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List W)
  | obj (kvs : List (String × W))
  | cell (n : Nat)
  | comp (cid : Nat)
  | snip (sid own : Nat) (env : List (String × W))
  | thunk (params : List String) (body : String) (env : List (String × W))
  | raw (html : W)
  | promise (ok : Bool) (v : W)
  | noop
deriving Inhabited

/-- The store: the state variables, what was logged (last first), the `onDestroy` callbacks of the instances whose rendering
    has ended, in the order of their calls, and those of the other instances, the innermost first, each with its number, and
    whether an `await` expression was evaluated in mode sync. -/
structure St where
  cells : List W := []
  logs : List W := []
  destroys : List (Scope W × String) := []
  frames : List (Nat × List (Scope W × String)) := []
  awaited : Bool := false
deriving Inhabited

abbrev C (α : Type) := Mo St W α

instance {α : Type} : Inhabited (C α) := ⟨fun s => (.error (.model "bottom"), s)⟩

/-- A value of the tiny language, for its conversions. -/
partial def down : W → TV
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr (xs.map down)
  | .obj kvs => .obj (kvs.map fun p => (p.1, down p.2))
  | _ => .intr "function"

/-- The value of a value of the tiny language. -/
partial def up : TV → W
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr (xs.map up)
  | .obj kvs => .obj (kvs.map fun p => (p.1, up p.2))
  | _ => .undef

def upR {α : Type} : R TV α → R W α
  | .ok a => .ok a
  | .error (.js v) => .error (.js (up v))
  | .error (.model m) => .error (.model m)

/-- Conversions and tests of values. -/
def ctx : BCtx W where
  eval _ _ := .error (.model "not used")
  text v := upR (SvelteSSR.Cmd.tinyS.text (down v))
  truthy v := Tiny.toBoolean (down v)
  nullish v := match v with
    | .undef | .null => true
    | _ => false
  string? v := match v with
    | .str s => some s
    | _ => none
  list _ := .error (.model "not used")
  bind _ _ _ := .error (.model "not used")
  bindParams _ _ _ := .error (.model "not used")
  sameValueZero a b := Tiny.strictEq (down a) (down b)
  strictEq a b := Tiny.strictEq (down a) (down b)
  isUndefined v := match v with
    | .undef => true
    | _ => false
  classOf b v := upR (SvelteSSR.Cmd.tinyS.classOf b (down v))
  awaitState _ := .error (.model "not used")
  index i := .num i
  ofString := .str
  true_ := .bool true
  undefined := .undef
  duplicateKey := .undef
  reset := .noop
  isThenable v := match v with
    | .promise _ _ => true
    | _ => false
  boolOf? v := match v with
    | .bool b => some b
    | _ => none
  transformError := none
  noop := .noop
  invoke _ _ _ := .error (.model "not used")
  arr? v := match v with
    | .arr xs => some xs
    | _ => none
  includesOther _ _ := throw (.js (.str "TypeError"))
  props v := match v with
    | .obj kvs => pure kvs
    | _ => pure []
  isFn v := match v with
    | .thunk _ _ _ | .snip _ _ _ | .raw _ | .noop | .comp _ => true
    | _ => false

/-! ## Expressions -/

/-- The bindings of a scope. -/
def envOf (sc : Scope W) : List (String × W) :=
  sc.filterMap fun p => match p.2 with
    | .val v => some (p.1, v)
    | _ => none

def getSt : C St := fun s => (.ok s, s)
def modSt (f : St → St) : C Unit := fun s => (.ok (), f s)
def bug {α : Type} (m : String) : C α := fun s => (.error (.model m), s)

/-- A property of a value. -/
def prop (v : W) (k : String) : C W :=
  match v with
  | .undef | .null => throwV (.str "TypeError")
  | .obj kvs => pure ((kvs.lookup k).getD .undef)
  | .arr xs => if k == "length" then pure (.num xs.length) else pure ((k.toNat?.bind (xs[·]?)).getD .undef)
  | .str s => if k == "length" then pure (.num s.length) else pure .undef
  | _ => pure .undef

def log1 (v : W) : C Unit := modSt fun s => { s with logs := v :: s.logs }

variable (names : List String) (mode : Api.Mode)

/-- The value of a variable. -/
def var (sc : Scope W) (n : String) : C W :=
  match sc.lookup n with
  | some (.val (.cell i)) => do pure (((← getSt).cells[i]?).getD .undef)
  | some (.val v) => pure v
  | _ => match names.idxOf? n with
    | some i => pure (.comp i)
    | none => throwV (.str s!"ReferenceError: {n}")

/-- Assign to a variable or to a property of a variable. -/
def assign (sc : Scope W) (place : String) (v : W) : C Unit := do
  let (x, k) := match place.splitOn "." with
    | [x, k] => (x, some k)
    | _ => (place, none)
  match sc.lookup x with
  | some (.val (.cell i)) =>
    let old := ((← getSt).cells[i]?).getD .undef
    let new := match k, old with
      | some k, .obj kvs => .obj (put kvs (k, v))
      | _, _ => v
    modSt fun s => { s with cells := s.cells.set i new }
  | _ => bug s!"assignment to {place}"

/-- The parameters and the body of an arrow function. -/
def arrow? (s : String) : Option (List String × String) :=
  match s.splitOn ") => " with
  | p :: b :: bs =>
    if p.startsWith "(" && (p.drop 1).toString.all (fun c => isIdPart c || c == ',' || c == ' ') then
      some (((p.drop 1).toString.splitOn ",").map (·.trimAscii.toString) |>.filter (· != ""), ") => ".intercalate (b :: bs))
    else none
  | _ => none

mutual
/-- The value of an expression of the tiny language. -/
partial def eval (sc : Scope W) : TE → C W
  | .lit v => pure (up v)
  | .var n => var names sc n
  | .arr es => do pure (.arr (← es.mapM (eval sc)))
  | .obj kvs => do pure (.obj (← kvs.mapM fun p => do pure (p.1, ← eval sc p.2)))
  | .mem e k opt => do
    let v ← eval sc e
    if opt && ctx.nullish v then pure .undef else prop v k
  | .idx e i => do
    let v ← eval sc e
    let k ← eval sc i
    prop v (Tiny.toStr (down k))
  | .un op e => do
    let v ← eval sc e
    pure (if op == "!" then .bool (!ctx.truthy v) else .num (- Tiny.toNum (down v)))
  | .bin op a b => do
    let x ← eval sc a
    if op == "&&" then (if ctx.truthy x then eval sc b else pure x)
    else if op == "||" then (if ctx.truthy x then pure x else eval sc b)
    else if op == "??" then (if ctx.nullish x then eval sc b else pure x)
    else do
      let y ← eval sc b
      pure (up (Tiny.binop op (down x) (down y)))
  | .cond c a b => do
    let x ← eval sc c
    if ctx.truthy x then eval sc a else eval sc b
  | .call f args => do
    let known := match f with
      | .var n => if (sc.lookup n).isNone then some n else none
      | _ => none
    let fv ← match known with
      | some n => if ["log", "boom", "ok", "bad", "raw"].contains n then pure .undef else eval sc f
      | none => eval sc f
    let vs ← args.mapM (eval sc)
    match known, vs with
    | some "log", v :: vs => do
      log1 v
      pure (vs.headD .undef)
    | some "boom", v :: _ => throwV v
    | some "ok", v :: _ => pure (.promise true v)
    | some "bad", v :: _ => pure (.promise false v)
    | some "raw", v :: _ => pure (.raw v)
    | _, _ => call fv vs

/-- The value of an expression given as text. -/
partial def evalText (sc : Scope W) (s : String) : C W :=
  if s.startsWith "await " then do
    match mode with
    | .sync => do
      modSt fun s => { s with awaited := true }
      throwV (.obj [("code", .str "await_invalid")])
    | .async => match ← evalText sc (s.drop 6).toString with
      | .promise true v => pure v
      | .promise false v => throwV v
      | v => pure v
  else match arrow? s with
    | some (ps, b) => pure (.thunk ps b (envOf sc))
    | none => match parseExpr s with
      | some e => eval sc e
      | none => bug s!"expression: {s}"

/-- Call a function. -/
partial def call (f : W) (vs : List W) : C W :=
  match f with
  | .thunk ps b env => do
    let sc := valBinds ((ps.zipIdx).map fun p => (p.1, (vs[p.2]?).getD .undef)) ++ valBinds env
    match (if b.startsWith "(" && b.endsWith ")" then ((b.drop 1).dropEnd 1).toString else "").splitOn " = " with
    | [x, e] => do
      let v ← evalText sc e
      assign sc x v
      pure v
    | _ => evalText sc b
  | .noop => pure .undef
  | _ => throwV (.str "TypeError")
end

/-- Bind patterns to values in order, each in the scope of the names before it. -/
def inTurn {α : Type} (f : Scope W → α → C (List (String × W))) : Scope W → List α → C (List (String × W))
  | _, [] => pure []
  | sc, a :: as => do
    let bs ← f sc a
    let r ← inTurn f (valBinds bs ++ sc) as
    pure (bs ++ r)

/-- BindingInitialization of a pattern. -/
partial def bindTo (sc : Scope W) : TP → W → C (List (String × W))
  | .id x, v => pure [(x, v)]
  | .dflt p e, v => match v with
    | .undef => do bindTo sc p (← eval names mode sc e)
    | _ => bindTo sc p v
  | .arr ps, v => match v with
    | .arr xs => inTurn (fun sc p => bindTo sc p.1 ((xs[p.2]?).getD .undef)) sc ps.zipIdx
    | _ => throwV (.str "TypeError")
  | .obj kvs, v => inTurn (fun sc p => do bindTo sc p.2 (← prop v p.1)) sc kvs

/-! ## Scripts -/

/-- A statement of a script. -/
inductive Stmt where
  | props (ps : List (String × Option String × Bool))
  | state (x e : String)
  | lett (x e : String)
  | run (e : String)
  | destroy (e : String)
deriving Inhabited

/-- Declare a state variable. -/
def cell (sc : Scope W) (x : String) (v : W) : C (Scope W) := do
  let s ← getSt
  modSt fun s => { s with cells := s.cells ++ [v] }
  pure ((x, .val (.cell s.cells.length)) :: sc)

/-- The scope after a script. -/
def script (props : List (String × W)) : Scope W → List Stmt → C (Scope W)
  | sc, [] => pure sc
  | sc, .props ps :: r => do
    let sc ← ps.foldlM (init := sc) fun sc p => do
      let v ← match (props.lookup p.1).getD .undef, p.2.1 with
        | .undef, some e => evalText names mode sc e
        | v, _ => pure v
      cell sc p.1 v
    script props sc r
  | sc, .state x e :: r => do script props (← cell sc x (← evalText names mode sc e)) r
  | sc, .lett x e :: r => do
    let v ← evalText names mode sc e
    script props ((x, .val v) :: sc) r
  | sc, .run e :: r => do
    let _ ← evalText names mode sc e
    script props sc r
  | sc, .destroy e :: r => do
    modSt fun s => { s with frames := match s.frames with
      | (n, cs) :: fs => (n, cs ++ [(sc, e)]) :: fs
      | [] => [] }
    script props sc r

/-- The end of the instance `own`: its callbacks follow those of its descendants (lifecycle.ondestroy.server). -/
def leave (own : Nat) (s : St) : St :=
  let inner := s.frames.takeWhile (·.1 != own)
  let rest := s.frames.drop inner.length
  { s with destroys := s.destroys ++ ((inner ++ rest.take 1).map (·.2)).flatten, frames := rest.drop 1 }

/-- The host of the command. -/
def host (scripts : List (List Stmt)) (transform : Option String) (mode : Api.Mode) : Host W St where
  S := ctx
  ev sc e := evalText names mode sc e.text
  call := call names mode
  pat sc p v := match parsePattern p.text with
    | some p => bindTo names mode sc p v
    | none => bug s!"pattern: {p.text}"
  params sc p vs := match parseParams p.text with
    | some ps => inTurn (fun sc p => bindTo names mode sc p.1 ((vs[p.2]?).getD .undef)) sc ps.zipIdx
    | none => bug s!"parameters: {p.text}"
  list v := match v with
    | .arr xs => pure xs
    | .str s => pure (s.toList.map fun c => .str c.toString)
    | _ => pure []
  decl sc d := match d.text.splitOn " = " with
    | [x, e] => do pure [(x, ← evalText names mode sc e)]
    | _ => bug s!"declaration: {d.text}"
  snip sid own sc := .snip sid own (envOf sc)
  snip? v := match v with
    | .snip sid own env => some (sid, own, valBinds env)
    | _ => none
  raw? v := match v with
    | .raw h => some fun _ => lift (ctx.text h)
    | _ => none
  comp? v := match v with
    | .comp c => some c
    | _ => none
  slotOf sc n := match sc.lookup "$$props" with
    | some (.val (.obj ps)) => match ps.lookup ("slot:" ++ n) with
      | some v => some v
      | none => if n == "default" then ps.lookup "children" else none
    | _ => none
  obj := .obj
  code c := .obj [("code", .str c)]
  notFn _ := .str "TypeError"
  ignore _ := pure ()
  log vs := log1 (.obj [("debug", .arr vs)])
  transform := transform.map fun t v => do
    let f ← evalText names mode [] t
    match ← call names mode f [v], mode with
    -- the wait for a Promise (svelte-boundary.server.transform-promise)
    | .promise _ _, .sync => throwV (.obj [("code", .str "await_invalid")])
    | .promise true u, .async => pure u
    | .promise false u, .async => throwV u
    | u, _ => pure u
  script cid own ps := do
    modSt fun s => { s with frames := (own, []) :: s.frames }
    script names mode ps [("$$props", .val (.obj ps)), ("$$own", .val (.num own))] ((scripts[cid]?).getD [])
  finals cid sc := do
    modSt (leave (match sc.lookup "$$own" with
      | some (.val (.num n)) => n.toNat
      | _ => 0))
    ((scripts[cid]?).getD []).foldlM (init := []) fun fs s => match s with
    | .props ps => ps.foldlM (init := fs) fun fs p => do
      if p.2.2 then pure (fs ++ [(p.1, ← var names sc p.1)]) else pure fs
    | _ => pure fs
  assign sc e v := assign sc e.text v
  plain h := flatL id (parseHtml h)

/-! ## Reading a program -/

/-- What reading a program collects: the snippets. -/
abbrev Rd := StateT (List SnipD) (Except String)

def arr (j : Json) : Except String (List Json) := do pure (← j.getArr?).toList
def js (s : String) : Js := { (default : Js) with text := s }
def opt (j : Json) : Except String (Option Js) := match j with
  | .null => pure none
  | j => do pure (some (js (← j.getStr?)))

def partOf (j : Json) : Except String TPart := match j with
  | .str s => pure (.text s)
  | j => do pure (.expr (js (← j.getObjValAs? String "e")))

def valueOf (j : Json) : Except String AVal := do
  match j with
  | .null => pure .bool
  | j => match ← (← arr j).mapM partOf with
    | [.expr e] => pure (.expr e)
    | [.text s] => pure (.text s)
    | ps => pure (.concat ps)

/-- An item of the start tag of an element, where `c` is the scope class. -/
def itemOf (c : Option String) (j : Json) : Except String Item := do
  match ← arr j with
  | [.str "attr", .str n, v] => pure (.of (.plain (.attr n (← valueOf v))))
  | [.str "class", v] => do
    let v ← valueOf v
    pure (.of (.plain (.classAttr v (match v with
      | .expr _ => true
      | _ => false))))
  | [.str "style", v] => pure (.of (.plain (.styleAttr (← valueOf v))))
  | [.str "class:", .str n, .str e] => pure (.of (.plain (.classDir n (js e))))
  | [.str "style:", .str n, v, .bool i] => pure (.of (.plain (.styleDir n (← valueOf v) i)))
  | [.str "on", .str n, .str e] => pure (.of (.plain (.event n (js e))))
  | [.str "spread", .str e] => pure (.of (.spread (js e)))
  | [.str "bind", .str n, .str e] => pure (.of (.bind n (.place (js e))))
  | [.str "bind", .str n, .str g, .str s] => pure (.of (.bind n (.fn (js g) (js s))))
  | [.str "quiet", .str e] => pure (.quiet (js e))
  | _ => throw s!"unknown item {j.compress} {c.getD ""}"

/-- An item of the start tag of a component element. -/
def citemOf (j : Json) : Except String CItem := do
  match ← arr j with
  | [.str "attr", .str n, v] => pure (.attr n (← valueOf v))
  | [.str "spread", .str e] => pure (.spread (js e))
  | [.str "bind", .str n, .str e] => pure (.bind n (.place (js e)))
  | [.str "bind", .str n, .str g, .str s] => pure (.bind n (.fn (js g) (js s)))
  | [.str "quiet", .str e] => pure (.quiet (js e))
  | _ => throw s!"unknown item {j.compress}"

def snipsOf : List Nd → List (String × Nat)
  | [] => []
  | .snippet n s :: r => (n, s) :: snipsOf r
  | _ :: r => snipsOf r

def notSnippet : Nd → Bool
  | .snippet _ _ => false
  | _ => true

/-- Set the group of the snippets of a fragment. -/
def groups (ns : List Nd) : Rd Unit := do
  let g := snipsOf ns
  modify fun ds => ds.zipIdx.map fun p => if g.any (·.2 == p.2) then { p.1 with group := g } else p.1

mutual
/-- A node, where `hash` is the scope class of the component. -/
partial def nodeOf (hash : Option String) (j : Json) : Rd Nd := do
  let ns := nodesOf hash
  match ← arr j with
  | .str "text" :: ps => .text <$> ps.mapM (partOf ·)
  | [.str "html", .str e] => pure (.html (js e))
  | [.str "el", .str t, is, ks] => do
    let is ← (← arr is).mapM (itemOf hash ·)
    if t.startsWith "math:" then pure (.elem .mathml (t.drop 5).toString is hash (← ns ks))
    else if t.startsWith "svg:" then pure (.elem .svg (t.drop 4).toString is hash (← ns ks)) else pure (.elem .html t is hash (← ns ks))
  | [.str "dyn", .str e, is, ks] => do pure (.dyn .html (js e) (← (← arr is).mapM (itemOf hash ·)) hash (← ns ks))
  | [.str "if", .str e, a, b] => do pure (.ifb (js e) (← ns a) (← ns b))
  | [.str "each", .str e, c, i, k, a, b] => do
    pure (.each (js e) (← opt c) ((← opt i).map (·.text)) (← opt k) (← ns a) (← ns b))
  | [.str "key", .str e, a] => do pure (.key (js e) (← ns a))
  | [.str "await", .str e, a, p, b] => do pure (.await (js e) (← ns a) (← opt p) (← ns b) none [])
  | [.str "snippet", .str n, .str ps, a] => do pure (.snippet n (← snipOf hash ps a))
  | [.str "const", .str p, .str e] => pure (.const (js p) (js e))
  | [.str "decl", .str x, .str e] => pure (.decl (js s!"{x} = {e}"))
  | .str "debug" :: es => do pure (.debug (← es.mapM fun e => do pure (js (← e.getStr?))))
  | [.str "render", .str f, es, .bool o] => do
    pure (.render (js f) (← (← arr es).mapM fun e => do pure (js (← e.getStr?))) o)
  | [.str "comp", .str e, .bool d, is, ks, .str ps] => do
    let all ← ns ks
    let g := snipsOf all
    let rest := all.filter notSnippet
    let kids ← if rest.isEmpty then pure none else do
      let k ← get
      set (k ++ [⟨if ps == "" then none else some (js ps), rest, g⟩])
      pure (some k.length)
    pure (.comp (js e) d (← (← arr is).mapM (citemOf ·)) g kids)
  | [.str "slot", .str n, is, ks] => do pure (.slot n (← (← arr is).mapM (citemOf ·)) (← ns ks))
  | [.str "wrap", .str g, ps, ks] => do
    pure (.wrap (if g == "svg" then .svg else if g == "mathml" then .mathml else .html) (← (← arr ps).mapM fun p => do
      match ← arr p with
      | [.str n, v] => do pure (n, ← valueOf v)
      | _ => throw "a custom property is expected") (← ns ks))
  | [.str "boundary", p, f, ks] => do
    let all ← ns ks
    let g := snipsOf all
    let sp : Json → Rd SProp := fun j => match j with
      | .null => pure .none
      | j => match j.getObjValAs? String "snip" with
        | .ok n => match g.lookup n with
          | some s => pure (.snip s)
          | none => throw s!"no snippet {n}"
        | .error _ => do pure (.attr (js (← j.getObjValAs? String "e")))
    pure (.boundary (← sp p) (← sp f) (all.filter notSnippet))
  | [.str "head", ks] => do pure (.head (← ns ks))
  | .str "title" :: ps => .title <$> ps.mapM (partOf ·)
  | [.str "silent", is] => do pure (.silent (← (← arr is).mapM (itemOf hash ·)))
  | [.str "comment", .str d] => pure (.comment d.toList)
  | _ => throw s!"unknown node {j.compress}"

/-- The snippet with the parameters `ps` and the body `a`. -/
partial def snipOf (hash : Option String) (ps : String) (a : Json) : Rd Nat := do
  let b ← nodesOf hash a
  let k ← get
  set (k ++ [⟨if ps == "" then none else some (js ps), b, []⟩])
  pure k.length

/-- The nodes of a fragment. -/
partial def nodesOf (hash : Option String) (j : Json) : Rd (List Nd) := do
  let ns ← (← arr j).mapM (nodeOf hash)
  groups ns
  pure ns
end

/-- A statement of a script. -/
def stmtOf (j : Json) : Except String Stmt := do
  match ← arr j with
  | [.str "props", ps] => do pure (.props (← (← arr ps).mapM fun p => do
    match ← arr p with
    | [.str n, d, .bool b] => do pure (n, (← opt d).map (·.text), b)
    | _ => throw "a prop is expected"))
  | [.str "state", .str x, .str e] => pure (.state x e)
  | [.str "let", .str x, .str e] => pure (.lett x e)
  | [.str "run", .str e] => pure (.run e)
  | [.str "destroy", .str e] => pure (.destroy e)
  | _ => throw s!"unknown statement {j.compress}"

def str? (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption

/-! ## The subcommand -/

/-- A value as JSON. -/
partial def toJ (v : W) : Json := match v with
  | .undef => Json.mkObj [("undef", .bool true)]
  | .null => .null
  | .bool b => .bool b
  | .num n => toJson n
  | .str s => .str s
  | .arr xs => .arr (xs.map toJ).toArray
  | .obj kvs => Json.mkObj (kvs.map fun p => (p.1, toJ p.2))
  | _ => .str "function"

/-- Call the `onDestroy` callbacks: the exception of each, and the store after them. -/
def destroy (mode : Api.Mode) (s : St) : List (Option W) × St :=
  (s.destroys ++ (s.frames.map (·.2)).flatten).foldl (init := ([], s)) fun r d => match evalText names mode d.1 d.2 r.2 with
    | (.ok _, s) => (r.1 ++ [none], s)
    | (.error (.js v), s) => (r.1 ++ [some v], s)
    | (.error (.model _), s) => (r.1 ++ [none], s)

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let cs ← arr (← j.getObjVal? "comps")
  let names ← cs.mapM fun c => c.getObjValAs? String "name"
  let scripts ← cs.mapM fun c => do (← arr (← c.getObjVal? "script")).mapM stmtOf
  let read : Rd (List CompD) := cs.mapM fun c => do
    pure ⟨← nodesOf (str? c "hash") (← c.getObjVal? "body"), (str? c "css").map String.toList⟩
  let (comps, snips) ← read.run []
  let mode : Api.Mode := if str? j "mode" == some "async" then .async else .sync
  let ps ← match j.getObjVal? "props" with
    | .ok (.obj kvs) => kvs.toList.mapM fun p => do
      match evalText names mode [] (← p.2.getStr?) {} with
      | (.ok v, _) => pure (p.1, v)
      | _ => throw "a prop throws"
    | _ => pure []
  let P : Prog := ⟨comps, snips⟩
  let Hm := host names scripts (str? j "transform")
  let S0 : Start0 W St Unit :=
    { init := {}, callbacks := fun s => (destroy names mode s).1, table := fun _ => (), started := (·.awaited) }
  let Y : Api.Hydr Unit := { serialize := fun _ => .ok none, hash := id }
  let fuel := 2000
  let last := (destroy names mode (content P SvelteSSR.Cmd.modelMarkers Hm S0 fuel 0 ps mode).2.w.st).2
  let logs := ("logs", Json.arr (last.logs.reverse.map toJ).toArray)
  match render P SvelteSSR.Cmd.modelMarkers Hm S0 Y fuel 0 ps {} with
  | .error _ => throw "render"
  | .ok obj => match (match mode with
    | .sync => obj.sync
    | .async => obj.awaited) with
    | .ok r => pure (Json.mkObj [("body", .str r.body), ("head", .str r.head), logs])
    | .error (.user (.js v)) => pure (Json.mkObj [("throws", toJ v), logs])
    | .error (.user (.model m)) => throw m
    | .error (.svelte c) => pure (Json.mkObj [("throws", Json.mkObj [("code", .str c)]), logs])

/-- The subcommand `ssr-profile` (sec-annex-d-core-executable). -/
def ssrProfile : SvelteCore.Command where
  name := "ssr-profile"
  summary := "the head and the body of the render result of a component with any construct of the template language"
  run := run

end SvelteSSR.Pkg00Front15.Cmd
