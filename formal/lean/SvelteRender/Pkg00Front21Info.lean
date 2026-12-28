/-
  Annex D.6 (SvelteRender), package 00-front-21: what the static semantics tells the evaluation and the compilation of
  a Svelte module, and the static functions on `J` that ECMA-262 and this document define (BoundNames,
  VarDeclaredNames, LexicallyDeclaredNames, GetRuneName, the state fields of a class).
-/
import SvelteRender.Pkg00Front21Tree

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es (Key FnKind MethodKind)

/-- The kind of a variable or a private name: one that no rune declares; a state variable or a raw state variable
  (sec-state-variables); a derived variable (sec-derived-variables). -/
inductive Kind where
  | plain | state | raw | derived
deriving Repr, DecidableEq, Inhabited

/-- The answers of the static semantics for one module, and its compile options. Everything is asked by the span of a
  node, so an answer cannot depend on the evaluation.

  * `kind x sp`: the kind of the variable that the reference `x` at `sp` resolves to (sec-resolvebinding);
  * `free sp`: the identifier at `sp` is a rune reference (sec-rune-references), or, for `console`, resolves to no binding;
  * `priv sp`: the kind of the private name in the member access at `sp`;
  * `suspends sp`: the call `$derived(...)` at `sp` contains a suspending await expression, or the `await` at `sp` is one
    (sec-issuspendingawait);
  * `used sp`: in development mode on the client, the assignment at `sp` is to a member, and its value is used
    (state.dev.assignment-value-stale);
  * `ignored sp`: the call of `$state.snapshot` at `sp` is covered by `svelte-ignore state_snapshot_uncloneable`;
  * `quiet sp`: the `await` or `for await` at `sp` is covered by `svelte-ignore await_reactivity_loss`;
  * `dev`, `server`: the options `dev` and `generate`. -/
structure Info where
  kind : String → Span → Kind
  free : Span → Bool
  priv : Span → Kind
  suspends : Span → Bool
  used : Span → Bool
  ignored : Span → Bool
  quiet : Span → Bool
  dev : Bool
  server : Bool

/-- ECMAScript: no variable, no field and no call is special. The output of the compilation is evaluated with it. -/
def Info.js : Info where
  kind := fun _ _ => .plain
  free := fun _ => false
  priv := fun _ => .plain
  suspends := fun _ => false
  used := fun _ => false
  ignored := fun _ => false
  quiet := fun _ => false
  dev := false
  server := false

/-- Whether the module is compiled for development mode on the client. -/
def Info.devClient (κ : Info) : Bool := κ.dev && !κ.server

/-- Whether the runtime is told of the `await` or `for await` at `sp`, which is not suspending, so that it can warn of reads after it
  (async.warn.reactivity-loss, async.warn.reactivity-loss-ignore, async.warn.reactivity-loss-for-await). -/
def Info.tracks (κ : Info) (sp : Span) : Bool := κ.devClient && !κ.quiet sp

/-! ## Names -/

mutual

/-- BoundNames of a pattern (ECMA-262 8.2.1). -/
def boundOf : J → List String
  | .ident x _ => [x]
  | .objPat ps _ => boundL ps
  | .arrPat es _ => boundL es
  | .patProp _ _ t _ => boundOf t
  | .defVal t _ _ => boundOf t
  | .rest t _ => boundOf t
  | _ => []

def boundL : List J → List String
  | [] => []
  | e :: es => boundOf e ++ boundL es

end

/-- BoundNames of a declarator, and of the generated form of a declarator. -/
def declOf : J → List String
  | .declarator _ t _ _ => boundOf t
  | .declare xs _ => xs
  | _ => []

def declL : List J → List String
  | [] => []
  | e :: es => declOf e ++ declL es

mutual

/-- VarDeclaredNames of a statement (ECMA-262 8.2.6). -/
def varOf : J → List String
  | .varDecl k ds _ => if k = .var_ then declL ds else []
  | .block b _ => varL b
  | .ifS _ a b _ => varOf a ++ varL b
  | .forS i _ _ b _ => varL i ++ varOf b
  | .forIn h l _ b _ => headVars h l ++ varOf b
  | .forOf _ h l _ b _ => headVars h l ++ varOf b
  | .whileS _ b _ => varOf b
  | .doWhile b _ _ => varOf b
  | .tryS b _ _ _ h _ _ f _ _ => varL b ++ (varL h ++ varL f)
  | .switch _ cs _ => varL cs
  | .case _ b _ => varL b
  | .labeled _ b _ => varOf b
  | _ => []

def varL : List J → List String
  | [] => []
  | e :: es => varOf e ++ varL es

/-- The variables that the head of a `for`-`in` or `for`-`of` statement declares with `var`. -/
def headVars (h : Option HeadDecl) (l : J) : List String :=
  match h with
  | some d => if d.kind = .var_ then boundOf l else []
  | none => []

end

mutual

/-- LexicallyDeclaredNames of a statement in a block or a function body, and TopLevelLexicallyDeclaredNames with the
  functions, whose bindings a function body makes after its variables (ECMA-262 8.2.4, 8.2.8, 10.2.11). -/
def lexOf : J → List String
  | .varDecl k ds _ => if k = .var_ then [] else declL ds
  | .cls d i _ _ _ _ => if d then (i.map (·.name)).toList else []
  | .func fi _ _ _ => if fi.kind = .declaration then (fi.id.map (·.name)).toList else []
  | .case _ b _ => lexL b
  | _ => []

def lexL : List J → List String
  | [] => []
  | e :: es => lexOf e ++ lexL es

end

/-- The names that the head of a `for`-`in` or `for`-`of` statement declares with `let` or `const`. -/
def headLex (h : Option HeadDecl) (l : J) : List String :=
  match h with
  | some d => if d.kind = .var_ then [] else boundOf l
  | none => []

/-- The statements that a block evaluates when it starts: function declarations, also those in the cases of a `switch`. -/
def hoisted : J → Bool
  | .func fi _ _ _ => fi.kind = .declaration
  | .case _ _ _ => true
  | _ => false

def isSpread : J → Bool | .spread _ _ => true | _ => false
def isHole : J → Bool | .hole _ => true | _ => false
def isCall : J → Bool | .call _ _ _ _ => true | _ => false
def isRest : J → Bool | .rest _ _ => true | _ => false
def isDef : J → Bool | .defVal _ _ _ => true | _ => false
/-- Whether a pattern can be bound to a derived: a name, an object or array pattern, or such a rest element. -/
def isTarget : J → Bool
  | .ident _ _ | .objPat _ _ | .arrPat _ _ => true
  | .rest t _ => isTarget t
  | _ => false
/-- Whether an element of a pattern has a key or a default value. -/
def isElem : J → Bool | .patProp _ _ _ _ | .defVal _ _ _ => true | _ => false
def isDefault : J → Bool | .case t _ _ => t.isEmpty | _ => false

/-! ## Runes -/

/-- GetRuneName (sec-getrunename) for a call with the callee `f`, and the rune with that name. -/
def runeOf (κ : Info) (f : J) : Option Rune :=
  match f with
  | .ident x sp => if κ.free sp then Rune.ofName? x else none
  | .member (.ident x sp) (.name p) [] _ _ => if κ.free sp then Rune.ofName? (x ++ "." ++ p) else none
  | .member (.call (.ident x sp) _ _ _) (.name p) [] _ _ =>
    if κ.free sp && x == "$inspect" && p == "with" then some .inspectWith else none
  | _ => none

/-- The state creation runes that make a signal: on the server, a state variable is an ordinary variable
  (state.server.value). -/
def signalRune (κ : Info) : Option Rune → Option Rune
  | some .state => if κ.server then none else some .state
  | some .stateRaw => if κ.server then none else some .stateRaw
  | some .derived => some .derived
  | some .derivedBy => some .derivedBy
  | _ => none

/-- The state creation rune of an initializer. -/
def initRune (κ : Info) (i : List J) : Option Rune :=
  match i with
  | [.call f _ _ _] => signalRune κ (runeOf κ f)
  | _ => none

/-- The kind of a variable or field that the rune `r` declares. -/
def kindOf : Rune → Kind
  | .state => .state
  | .stateRaw => .raw
  | _ => .derived

/-- Whether a logical assignment to `t` always writes: a state or derived variable (state.decl.logical-assignment). -/
def alwaysPut (κ : Info) (t : J) : Bool :=
  match t with
  | .ident x sp => κ.kind x sp != .plain
  | _ => false

/-- The key of a property of a pattern; a private name does not occur there. -/
def patKey : Key → Key
  | .privateName x => .name x
  | k => k

/-- The method of a console call (sec-state-dev-console) in development mode on the client. -/
def loggedOf (κ : Info) (f : J) : Option String :=
  match f with
  | .member (.ident x sp) (.name p) _ _ _ =>
    if κ.devClient && κ.free sp && x == "console" &&
      ["debug", "dir", "error", "group", "groupCollapsed", "info", "log", "trace", "warn"].contains p then some p else none
  | _ => none

/-- Whether an operator is compiled to a check of state proxies (state.dev.equality-operator). -/
def Info.checksEq (κ : Info) (o : String) : Bool := κ.devClient && ["===", "!==", "==", "!="].contains o

/-! ## State fields -/

/-- The private name that holds the signal of a public state field with the name `x`. No private name of a source
  text contains `%`. -/
def slot (x : String) : String := "#%" ++ x

/-- The private name that holds the signal of a state field: `slot x`, or the name itself of a private field. -/
def storeOf : Key → String
  | .name x | .literal x => slot x
  | .privateName x => x
  | .computed => slot ""

/-- The name of a public field, which has an accessor on the client. -/
def publicOf : Key → Option String
  | .name x | .literal x => some x
  | _ => none

/-- A state field declaration in a constructor (sec-state-field-declarations item 2): the assignment of a state creation
  rune to a member of `this`, with its key and rune. -/
def ctorField (κ : Info) (o : AsgOp) (t v : J) : Option (Key × Rune) :=
  match o, t, v with
  | .eq, .member (.this _) k _ _ _, .call f _ _ _ => (signalRune κ (runeOf κ f)).map fun r => (k, r)
  | _, _, _ => none

/-- The state fields that the statements of a constructor body declare. -/
def ctorStmts (κ : Info) : List J → List (Key × Rune)
  | [] => []
  | s :: ss => match s with
    | .expr (.assign o _ t v _) _ => (ctorField κ o t v).toList ++ ctorStmts κ ss
    | _ => ctorStmts κ ss

/-- The state fields that a class member declares in the constructor. -/
def ctorFields (κ : Info) (m : J) : List (Key × Rune) :=
  match m with
  | .method .constructor _ _ _ (.func _ _ b _) _ => ctorStmts κ b
  | _ => []

/-- The names of the public state fields that the constructor of a class declares. -/
def ctorNames (κ : Info) : List J → List String
  | [] => []
  | m :: ms => ((ctorFields κ m).filterMap fun p => publicOf p.1) ++ ctorNames κ ms

/-- Whether a field without initializer only repeats a state field of the constructor (state.field.predeclared). -/
def repeats (pre : List String) (static : Bool) (k : Key) (ke : List J) (v : List J) : Bool :=
  !static && ke.isEmpty && v.isEmpty && (match publicOf k with | some x => pre.contains x | none => false)

mutual

/-- The private names that a class member declares, with those that hold the signals of public state fields. -/
def privOf (κ : Info) : J → List String
  | .field s k _ v _ _ =>
    if !s && (initRune κ v).isSome then [storeOf k]
    else match k with
      | .privateName x => [x]
      | _ => []
  | .method k s key ke f sp =>
    ((ctorFields κ (.method k s key ke f sp)).filterMap fun p => (publicOf p.1).map slot) ++ (match key with
      | .privateName x => [x]
      | _ => [])
  | .group ms => privL κ ms
  | _ => []

def privL (κ : Info) : List J → List String
  | [] => []
  | m :: ms => privOf κ m ++ privL κ ms

end

end SvelteRender.Pkg00Front21
