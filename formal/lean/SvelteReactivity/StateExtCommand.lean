/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): the subcommand `state-ext` of
  `svelte-model` (sec-annex-d-core-executable). It runs, on the machine of `Theorems.lean`
  (`flush`, `createTop`), effects whose functions are reactions of this model, and writes performed
  outside reactions, each followed by a flush.

  The objects outside the runtime, the user functions and the methods of `Array.prototype` are an
  executable instance of the oracles of the model, written here from ECMA-262 for the fragment that
  the generated tests use; the theorems do not depend on it.

  Input (JSON):
    { "objs": [<obj>...],        the objects outside the runtime, by address (0: %Object.prototype%,
                                 1: %Array.prototype%)
      "fns": [<fn>...],          user functions, by number
      "init": <val>,             `p = $state(init)`
      "touch": [path...]?,       paths read at the top level after `p` is created and before the
                                 effects run (so that the nested proxies are created outside any
                                 reaction, sec-reactivity-agent-state)
      "effects": [<read>...],    one user effect per read
      "writes": [<write>...] }   performed in order outside reactions, each followed by a flush
    <obj> ::= {"kind": k, "proto": a | null, "ext": bool, "props": [[key, <desc>]...],
               "toJSON": f?, "entries": [<val>...]?, "clone": bool?, "cloneOf": a?, "valueOf": f?}
    <desc> ::= {"value": <val>, "w": b, "e": b, "c": b} | {"get": f | null, "set": f | null, "e": b, "c": b}
    <fn> ::= {"getKey": key} | {"setKey": key} | {"ret": <val>} | {"logRet": [label, <val>]}
    <val> ::= number | string | bool | null | {"undef": true} | {"ext": a} | {"sym": n} | {"lit": json}
    key ::= string | number | {"sym": n}
    <read> ::= {"get": path} | {"has": [path, key]} | {"keys": path} | {"ownKeys": path}
             | {"snap": path} | {"desc": [path, key]} | {"same": [path, path]}
    <write> ::= {"set": [path, key, <val>]} | {"del": [path, key]} | {"define": [path, key, <din>]}
              | {"setProto": path} | {"call": [path, name, [<val>...]]}
    <din> ::= {"value": <val>?, "w": b?, "e": b?, "c": b?, "get": bool?}
  Output: {"log": [...]} where each entry is [write index or -1, effect or -1, result]: the runs of
    the effects with what they read, and the exceptions of the writes (`{"error": code}`) and of the
    flushes.
-/
import SvelteCore.Command
import SvelteReactivity.StateExtWF

namespace SvelteReactivity.StateExt.Cmd

open Lean SvelteReactivity

/-- The primitives of the executable model: integers, Strings, Booleans, `null` and Symbols (sec-annex-d-core-executable). -/
inductive XP where
  | int (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | null
  | sym (n : Nat)
  deriving DecidableEq, Repr

/-- The Number of a String, for the Strings of decimal digits (with ASCII white space around them)
  and the empty String (a simplification of StringToNumber) (sec-annex-d-core-executable). -/
def strNum (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  if t.isEmpty then some 0 else if t.all Char.isDigit then t.toNat? else none

/-- The executable oracle of primitives (sec-annex-d-core-executable). -/
def O : POracle XP where
  strictEq := fun a b => decide (a = b)
  sameValue := fun a b => decide (a = b)
  ofNat := fun n => .int n
  toU32 := fun p => match p with
    | .int n => (n % 4294967296).toNat
    | .str s => (strNum s).getD 0 % 4294967296
    | .bool b => if b then 1 else 0
    | _ => 0
  numIs := fun p n => match p with
    | .int m => decide (m = n)
    | .str s => strNum s == some n
    | .bool b => (if b then 1 else 0) == n
    | .null => n == 0
    | .sym _ => false
  isSymbol := fun p => match p with | .sym _ => true | _ => false

/-- An object outside the runtime, as the input describes it (sec-annex-d-core-executable). -/
structure ObjD where
  kind : OKind
  proto : Option Nat
  ext : Bool
  props : List (PKey × Desc XP)
  toJSON : Option Nat
  entries : List (XJ XP)
  clone : Bool
  cloneOf : Nat
  valueOf : Option Nat

/-- A user function (sec-annex-d-core-executable). -/
inductive FnD where
  | getKey (k : PKey)
  | setKey (k : PKey)
  | ret (v : Json)
  | logRet (label : String) (v : XJ XP)

/-- The first value of a key in a list of the input (an own property of an object outside the runtime, sec-annex-d-core-executable). -/
def lookupKey {α : Type} : List (PKey × α) → PKey → Option α
  | [], _ => none
  | (k', a) :: l, k => if k' = k then some a else lookupKey l k

/-- HasProperty and the inherited descriptor along the prototype chain, to the depth `fuel` (sec-annex-d-core-executable). -/
def chain (objs : List ObjD) : Nat → Nat → PKey → Option (Desc XP)
  | 0, _, _ => none
  | fuel + 1, a, k =>
    match objs[a]? with
    | some o => match lookupKey o.props k with
      | some d => some d
      | none => match o.proto with
        | some b => chain objs fuel b k
        | none => none
    | none => none

/-- The oracle of objects of the input (ECMA-262 OrdinaryGetOwnProperty, HasProperty, ...) (sec-annex-d-core-executable). -/
def tOracle (objs : List ObjD) : TOracle XP where
  gop := fun a k => (objs[a]?).bind (fun o => lookupKey o.props k)
  has := fun a k => (chain objs 16 a k).isSome
  inh := fun a k => match objs[a]? with
    | some o => if (lookupKey o.props k).isSome then none else
        match o.proto with | some b => chain objs 16 b k | none => none
    | none => none
  ext := fun a => (objs[a]?).elim true (·.ext)
  keys := fun a => (objs[a]?).elim [] (fun o =>
    (o.props.filter (fun p => match p.1 with | .idx _ => true | _ => false)).map (·.1) ++
    (o.props.filter (fun p => match p.1 with | .str _ => true | _ => false)).map (·.1) ++
    (o.props.filter (fun p => match p.1 with | .sym _ => true | _ => false)).map (·.1))
  kind := fun a => (objs[a]?).elim .other (·.kind)
  toJSON := fun a => (objs[a]?).bind (·.toJSON)
  entries := fun a => (objs[a]?).elim [] (·.entries)
  clone := fun a => (objs[a]?).elim false (·.clone)
  cloneOf := fun a => (objs[a]?).elim a (·.cloneOf)
  objProto := 0
  arrProto := 1

/-- The invariants of Proxy objects (ECMA-262 10.5) for the fragment (an executable instance of
  `PInv`) (sec-annex-d-core-executable). -/
def stdInv : PInv XP where
  set := fun td v => match td with
    | some (.data x false _ false) => decide (v = x)
    | some (.acc _ none _ false) => false
    | _ => true
  del := fun ext td => match td with
    | some (.data _ _ _ false) => false
    | some (.acc _ _ _ false) => false
    | some _ => ext
    | none => true
  keys := fun ext tds res =>
    tds.all (fun kd => match kd.2 with
      | .data _ _ _ false => res.contains kd.1
      | .acc _ _ _ false => res.contains kd.1
      | _ => true) &&
    (ext || (tds.all (fun kd => res.contains kd.1) && res.all (fun k => tds.any (fun kd => kd.1 = k))))
  gop := fun ext td res => match res, td with
    | none, some (.data _ _ _ false) => false
    | none, some (.acc _ _ _ false) => false
    | none, some _ => ext
    | some _, none => ext
    | some (.data v w _ c), some (.data x tw _ false) => !c && (tw || (!w && decide (v = x)))
    | some _, some (.acc _ _ _ false) => false
    | _, _ => true
  define := fun ext td v => match td with
    | none => ext
    | some (.data x false _ false) => decide (v = x)
    | some (.acc _ _ _ false) => false
    | _ => true

/-! ### Values of the input -/

/-- A property key of the input: an index, a String or a Symbol (sec-state-proxy-records). -/
def keyOf (j : Json) : PKey :=
  match j with
  | .num n => if n.exponent = 0 ∧ n.mantissa ≥ 0 then .idx n.mantissa.toNat else .str (toString n)
  | .str s => match s.toNat? with
    | some n => if toString n = s then .idx n else .str s
    | none => .str s
  | .obj _ => match (j.getObjValAs? Nat "sym").toOption with
    | some n => .sym n
    | none => .str ""
  | _ => .str ""

/-- A property key as JSON in the output (sec-state-proxy-records). -/
def keyJson : PKey → Json
  | .idx n => .str (toString n)
  | .str s => .str s
  | .sym n => .str s!"@@{n}"

/-- A JSON value of the input (without `lit`, which allocates) (sec-annex-d-core-executable). -/
def valOf (j : Json) : XJ XP :=
  match j with
  | .num n => .prim (.int (n.mantissa / (10 ^ n.exponent : Int)))
  | .str s => .prim (.str s)
  | .bool b => .prim (.bool b)
  | .null => .prim .null
  | .obj _ =>
    if (j.getObjVal? "undef").isOk then .undef
    else match (j.getObjValAs? Nat "ext").toOption with
      | some a => .ext a
      | none => match (j.getObjValAs? Nat "sym").toOption with
        | some n => .prim (.sym n)
        | none => .undef
  | _ => .undef

/-- A Boolean field of the input, with a default (sec-annex-d-core-executable). -/
def boolAt (j : Json) (k : String) (d : Bool) : Bool := (j.getObjValAs? Bool k).toOption.getD d

/-- A property descriptor of the input (ECMA-262 6.2.6, sec-annex-d-core-executable). -/
def descOf (j : Json) : Desc XP :=
  if (j.getObjVal? "value").isOk then
    .data (valOf ((j.getObjVal? "value").toOption.getD .null)) (boolAt j "w" true) (boolAt j "e" true) (boolAt j "c" true)
  else .acc (j.getObjValAs? Nat "get").toOption (j.getObjValAs? Nat "set").toOption (boolAt j "e" true) (boolAt j "c" true)

/-- The kind of an object outside the runtime, as CreateStateProxy and Clone distinguish it (sec-createstateproxy). -/
def kindOfStr : String → OKind
  | "plain" => .plain
  | "array" => .array
  | "map" => .map
  | "set" => .set
  | "date" => .date
  | "event" => .eventTarget
  | "exports" => .exports
  | _ => .other

/-- The elements of a JSON array of the input (sec-annex-d-core-executable). -/
def arrOf (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList

/-- An object outside the runtime, from the input (sec-annex-d-core-executable). -/
def objOf (j : Json) : ObjD where
  kind := kindOfStr ((j.getObjValAs? String "kind").toOption.getD "other")
  proto := (j.getObjValAs? Nat "proto").toOption
  ext := boolAt j "ext" true
  props := (arrOf ((j.getObjVal? "props").toOption.getD (.arr #[]))).map (fun p =>
    match arrOf p with
    | [k, d] => (keyOf k, descOf d)
    | _ => (.str "", .data .undef true true true))
  toJSON := (j.getObjValAs? Nat "toJSON").toOption
  entries := (arrOf ((j.getObjVal? "entries").toOption.getD (.arr #[]))).map valOf
  clone := boolAt j "clone" false
  cloneOf := (j.getObjValAs? Nat "cloneOf").toOption.getD 0
  valueOf := (j.getObjValAs? Nat "valueOf").toOption

/-- A user function, from the input (sec-annex-d-core-executable). -/
def fnOf (j : Json) : FnD :=
  if (j.getObjVal? "getKey").isOk then .getKey (keyOf ((j.getObjVal? "getKey").toOption.getD .null))
  else if (j.getObjVal? "setKey").isOk then .setKey (keyOf ((j.getObjVal? "setKey").toOption.getD .null))
  else match arrOf ((j.getObjVal? "logRet").toOption.getD .null) with
    | [l, v] => .logRet (l.getStr?.toOption.getD "") (valOf v)
    | _ => .ret ((j.getObjVal? "ret").toOption.getD .null)

/-- Allocates the objects of a JSON literal as ordinary objects of the runtime (an object or array
  literal) (sec-snapshot-clone). -/
def allocLit : Nat → Json → M XP (XJ XP)
  | 0, _ => M.pure .undef
  | fuel + 1, j =>
    match j with
    | .arr a => do
      let vs ← a.toList.mapM (allocLit fuel)
      allocObj (.ord true ((List.range vs.length).zip vs |>.map (fun (i, v) => (PKey.idx i, v))) vs.length)
    | .obj kvs =>
      if (j.getObjVal? "undef").isOk || (j.getObjVal? "ext").isOk || (j.getObjVal? "sym").isOk then M.pure (valOf j)
      else do
        let ps ← kvs.toList.mapM (fun (k, v) => do let x ← allocLit fuel v; pure (keyOf (.str k), x))
        allocObj (.ord false ps 0)
    | _ => M.pure (valOf j)

/-- A value of the input: `{"lit": json}` allocates, any other is `valOf` (sec-annex-d-core-executable). -/
def valIn (j : Json) : M XP (XJ XP) :=
  match (j.getObjVal? "lit").toOption with
  | some l => allocLit 32 l
  | none => M.pure (valOf j)

/-! ### The environment, with user functions to a depth -/

/-- Appends a line to the console log (instrumentation) (sec-annex-d-core-executable). -/
def logLine (s : String) : M XP Unit := fun h => .ret (.ok () { h with log := h.log ++ [s] })

/-- The environment at call depth `n`: user functions call the operations of depth `n - 1` (sec-annex-d-core-executable). -/
def envN (objs : List ObjD) (fns : List FnD) : Nat → Env XP
  | 0 => { O := O, T := tOracle objs, dev := true, fns := fun _ _ _ => M.pure .undef,
           toPrim := fun _ => M.throw .typeError, inv := stdInv }
  | n + 1 =>
    let E := envN objs fns n
    { O := O, T := tOracle objs, dev := true, inv := stdInv
      fns := fun f this args => match fns[f]? with
        | some (.getKey k) => vGet E this k
        | some (.setKey k) => M.bind (vSet E this k (args.headD .undef)) (fun _ => M.pure .undef)
        | some (.ret v) => valIn v
        | some (.logRet l v) => M.bind (logLine l) (fun _ => M.pure v)
        | none => M.pure .undef
      toPrim := fun v => match v with
        | .ext a => match (objs[a]?).bind (·.valueOf) with
          | some f => M.bind (E.fns f v []) (fun r => match r with
              | .prim p => M.pure p
              | _ => M.throw .typeError)
          | none => M.pure (.str "[object Object]")
        | _ => M.pure (.str "[object Object]") }

/-! ### Programs -/

/-- Walks a path of keys from a value (Get of each key) (sec-stateproxyget). -/
def walk (E : Env XP) (v : XJ XP) : List Json → M XP (XJ XP)
  | [] => M.pure v
  | k :: ks => do let x ← vGet E v (keyOf k); walk E x ks

/-- LengthOfArrayLike (ECMA-262 7.3.18), for integer lengths (state.array.methods). -/
def lenOf (E : Env XP) (o : XJ XP) : M XP Nat := do
  let l ← vGet E o PKey.length
  match l with
  | .prim p => pure (O.toU32 p)
  | _ => pure 0

/-- Set(O, ToString(n), v, true) (state.array.methods). -/
def setI (E : Env XP) (o : XJ XP) (n : Nat) (v : XJ XP) : M XP Unit := vSet E o (.idx n) v

/-- Moves index `from` to index `to` (HasProperty, then Get and Set, or DeletePropertyOrThrow), the
  inner step of `shift`, `unshift`, `splice` and `copyWithin` (ECMA-262 23.1.3) (state.array.methods). -/
def moveI (E : Env XP) (o : XJ XP) (fr to : Nat) : M XP Unit := do
  let b ← vHas E o (.idx fr)
  if b then do let v ← vGet E o (.idx fr); setI E o to v
  else vDelete E o (.idx to)

/-- Set(O, "length", n, true), as the methods of Array.prototype perform it (state.array.methods). -/
def setLen (E : Env XP) (o : XJ XP) (n : Nat) : M XP Unit := vSet E o PKey.length (.prim (.int n))

/-- An integer argument of a method of Array.prototype, with a default (state.array.methods). -/
def intArg (args : List (XJ XP)) (i : Nat) (d : Nat) : Nat :=
  match args[i]? with
  | some (.prim (.int n)) => n.toNat
  | _ => d

/-- The ordering of `sort((a, b) => a - b)` on integers; `undefined` sorts last (SortCompare) (state.array.methods). -/
def lessXJ : XJ XP → XJ XP → Bool
  | .prim (.int a), .prim (.int b) => decide (a < b)
  | .undef, _ => false
  | _, .undef => true
  | _, _ => false

/-- Insertion sort (stable, as `Array.prototype.sort` must be) (state.array.methods). -/
def isort : List (XJ XP) → List (XJ XP)
  | [] => []
  | x :: l =>
    let s := isort l
    let rec ins : List (XJ XP) → List (XJ XP)
      | [] => [x]
      | y :: ys => if lessXJ y x then y :: ins ys else x :: y :: ys
    ins s

/-- The methods of `Array.prototype` that the tests call, transcribed from ECMA-262 23.1.3 for
  integer arguments that are not negative (an executable instance of the methods as programs over
  the internal methods, sec-state-proxy-arrays). -/
def callMethod (E : Env XP) (o : XJ XP) (name : String) (args : List (XJ XP)) : M XP Unit := do
  let len ← lenOf E o
  match name with
  | "push" => do
    let _ ← args.foldlM (fun (n : Nat) a => do setI E o n a; pure (n + 1)) len
    setLen E o (len + args.length)
  | "pop" =>
    if len = 0 then setLen E o 0 else do
      let _ ← vGet E o (.idx (len - 1))
      vDelete E o (.idx (len - 1))
      setLen E o (len - 1)
  | "shift" =>
    if len = 0 then setLen E o 0 else do
      let _ ← vGet E o (.idx 0)
      for k in List.range' 1 (len - 1) do moveI E o k (k - 1)
      vDelete E o (.idx (len - 1))
      setLen E o (len - 1)
  | "unshift" => do
    let c := args.length
    if c > 0 then do
      for k in (List.range len).reverse do moveI E o k (k + c)
      let _ ← args.foldlM (fun (j : Nat) a => do setI E o j a; pure (j + 1)) 0
      pure ()
    setLen E o (len + c)
  | "reverse" => do
    for lower in List.range (len / 2) do
      let upper := len - lower - 1
      let le ← vHas E o (.idx lower)
      let lv ← if le then vGet E o (.idx lower) else pure .undef
      let ue ← vHas E o (.idx upper)
      let uv ← if ue then vGet E o (.idx upper) else pure .undef
      if le && ue then do setI E o lower uv; setI E o upper lv
      else if !le && ue then do setI E o lower uv; vDelete E o (.idx upper)
      else if le && !ue then do vDelete E o (.idx lower); setI E o upper lv
      else pure ()
  | "fill" => do
    let s := min (intArg args 1 0) len
    let e := min (intArg args 2 len) len
    for k in List.range' s (e - s) do setI E o k (args.headD .undef)
  | "copyWithin" => do
    let to := min (intArg args 0 0) len
    let fr := min (intArg args 1 0) len
    let fin := min (intArg args 2 len) len
    let count := min (fin - fr) (len - to)
    if fr < to ∧ to < fr + count then
      for i in List.range count do moveI E o (fr + count - 1 - i) (to + count - 1 - i)
    else
      for i in List.range count do moveI E o (fr + i) (to + i)
  | "splice" => do
    let st := min (intArg args 0 0) len
    let dc := min (intArg args 1 (len - st)) (len - st)
    let items := args.drop 2
    let ic := items.length
    for k in List.range dc do
      let b ← vHas E o (.idx (st + k))
      if b then do let _ ← vGet E o (.idx (st + k)); pure () else pure ()
    if ic < dc then do
      for k in List.range' st (len - dc - st) do moveI E o (k + dc) (k + ic)
      for k in (List.range' (len - dc + ic) (dc - ic)).reverse do vDelete E o (.idx k)
    else if ic > dc then do
      for k in (List.range' st (len - dc - st)).reverse do moveI E o (k + dc) (k + ic)
    let _ ← items.foldlM (fun (j : Nat) a => do setI E o (st + j) a; pure (j + 1)) 0
    setLen E o (len - dc + ic)
  | "sort" => do
    let vs ← (List.range len).foldlM (fun (acc : List (XJ XP)) k => do
      let b ← vHas E o (.idx k)
      if b then do let v ← vGet E o (.idx k); pure (acc ++ [v]) else pure acc) []
    let s := isort vs
    let _ ← s.foldlM (fun (j : Nat) a => do setI E o j a; pure (j + 1)) 0
    for k in List.range' s.length (len - s.length) do vDelete E o (.idx k)
  | _ => pure ()

/-! ### Results -/

/-- A primitive as JSON in the output (sec-annex-d-core-executable). -/
def primJson : XP → Json
  | .int n => .num n
  | .str s => .str s
  | .bool b => .bool b
  | .null => .null
  | .sym n => .str s!"@@{n}"

/-- A value read: a primitive, `"undefined"`, or `"[object]"` (sec-annex-d-core-executable). -/
def valJson : XJ XP → Json
  | .undef => .str "undefined"
  | .prim p => primJson p
  | _ => .str "[object]"

/-- A copy made by `$state.snapshot`, as a JSON value with tags for the kinds of objects. -/
def copyJson (objs : List ObjD) (h : H XP) : Nat → XJ XP → Json
  | 0, _ => .null
  | fuel + 1, v =>
    match v with
    | .ho i => match h.objs[i]? with
      | some (.ord true props len) => .arr ((List.range len).map (fun n =>
          match lookupKey props (.idx n) with
          | some x => copyJson objs h fuel x
          | none => .str "<hole>")).toArray
      | some (.ord false props _) => Json.mkObj (props.map (fun (k, x) =>
          (match keyJson k with | .str s => s | _ => "", copyJson objs h fuel x)))
      | some (.mapOf _) => .str "[Map]"
      | some (.setOf _) => .str "[Set]"
      | some (.dateOf _) => .str "[Date]"
      | none => .null
    | .ext a => match objs[a]? with
      | some o => if o.kind = .plain then Json.mkObj (o.props.filterMap (fun (k, d) => match d with
            | .data x _ true _ => some (match keyJson k with | .str s => s | _ => "", copyJson objs h fuel x)
            | _ => none)) else .str "[external]"
      | none => .str "[external]"
    | .prx _ => .str "[proxy]"
    | x => valJson x

/-- An exception as JSON in the output: its kind or the code of the runtime error (sec-reactivity-error-operations). -/
def errJson : Err → Json
  | .typeError => Json.mkObj [("error", .str "TypeError")]
  | .rangeError => Json.mkObj [("error", .str "RangeError")]
  | .rt c => Json.mkObj [("error", .str c)]

/-- Runs a read and logs its result (sec-updatereaction). -/
def doRead (objs : List ObjD) (E : Env XP) (root : XJ XP) (ei : Nat) (r : Json) : M XP Unit := fun h0 =>
  let out (j : Json) : M XP Unit := logLine (Json.compress (.arr #[.num (-2 : Int), .num ei, j]))
  let body : M XP Json :=
    if let some p := (r.getObjVal? "get").toOption then do
      let v ← walk E root (arrOf p); pure (valJson v)
    else if let some p := (r.getObjVal? "has").toOption then
      match arrOf p with
      | [pa, k] => do let v ← walk E root (arrOf pa); let b ← vHas E v (keyOf k); pure (.bool b)
      | _ => pure .null
    else if let some p := (r.getObjVal? "keys").toOption then do
      let v ← walk E root (arrOf p); let ks ← vKeys E v
      pure (.arr (ks.map keyJson).toArray)
    else if let some p := (r.getObjVal? "ownKeys").toOption then do
      let v ← walk E root (arrOf p); let ks ← vOwnKeys E v
      pure (.arr (ks.map keyJson).toArray)
    else if let some p := (r.getObjVal? "snap").toOption then do
      let v ← walk E root (arrOf p); let c ← snapshot E 32 true v; let h ← M.getH
      pure (copyJson objs h 32 c)
    else if let some p := (r.getObjVal? "desc").toOption then
      match arrOf p with
      | [pa, k] => do
        let v ← walk E root (arrOf pa); let d ← vGop E v (keyOf k)
        match d with
        | some (.data x w en c) => pure (Json.mkObj [("value", valJson x), ("writable", .bool w),
            ("enumerable", .bool en), ("configurable", .bool c)])
        | some (.acc _ _ en c) => pure (Json.mkObj [("enumerable", .bool en), ("configurable", .bool c)])
        | none => pure (.str "undefined")
      | _ => pure .null
    else if let some p := (r.getObjVal? "same").toOption then
      match arrOf p with
      | [a, b] => do let x ← walk E root (arrOf a); let y ← walk E root (arrOf b); pure (.bool (decide (x = y)))
      | _ => pure .null
    else pure .null
  M.bind body (fun j => out j) h0 |>.bind (fun res => match res with
    | .ok u h => .ret (.ok u h)
    | .err e h => .ret (.err e { h with log := h.log ++ [Json.compress (.arr #[.num (-2 : Int), .num ei, errJson e])] }))

/-- Runs a write (sec-reactivity-agent-state). -/
def doWrite (E : Env XP) (root : XJ XP) (w : Json) : M XP Unit :=
  if let some p := (w.getObjVal? "set").toOption then
    match arrOf p with
    | [pa, k, v] => do let o ← walk E root (arrOf pa); let x ← valIn v; vSet E o (keyOf k) x
    | _ => pure ()
  else if let some p := (w.getObjVal? "del").toOption then
    match arrOf p with
    | [pa, k] => do let o ← walk E root (arrOf pa); vDelete E o (keyOf k)
    | _ => pure ()
  else if let some p := (w.getObjVal? "define").toOption then
    match arrOf p with
    | [pa, k, d] => do
      let o ← walk E root (arrOf pa)
      let v ← match (d.getObjVal? "value").toOption with
        | some vj => do let x ← valIn vj; pure (some x)
        | none => pure none
      let din : DIn XP := ⟨v, (d.getObjValAs? Bool "w").toOption, (d.getObjValAs? Bool "e").toOption,
        (d.getObjValAs? Bool "c").toOption, boolAt d "get" false⟩
      match proxyOf E o with
      | some i => pdefine E i (keyOf k) din
      | none => pure ()
    | _ => pure ()
  else if let some p := (w.getObjVal? "setProto").toOption then do
    let o ← walk E root (arrOf p)
    match proxyOf E o with
    | some i => psetProto i
    | none => pure ()
  else if let some p := (w.getObjVal? "call").toOption then
    match arrOf p with
    | [pa, n, as] => do
      let o ← walk E root (arrOf pa)
      let xs ← (arrOf as).mapM valIn
      callMethod E o (n.getStr?.toOption.getD "") xs
    | _ => pure ()
  else pure ()

/-- Logs the exception of a write, if any (the test catches it) (sec-reactivity-agent-state). -/
def catchLog (wi : Int) (m : M XP Unit) : M XP Unit := fun h0 =>
  (m h0).bind (fun r => match r with
    | .ok u h => .ret (.ok u h)
    | .err e h => .ret (.ok () { h with log := h.log ++ [Json.compress (.arr #[.num wi, .num (-1 : Int), errJson e])] }))

/-- The memory of the memory cell of a state of the machine (sec-annex-d-lean-state-ext). -/
def memOf (st : St (SV XP)) : H XP :=
  match st.src.val cell with
  | .mem h => h
  | _ => ⟨[], [], 1, none, 0, false, [], [], [], []⟩

/-- Logs a marker (sec-annex-d-core-executable). -/
def mark (wi : Int) : M XP Unit := logLine (Json.compress (.arr #[.num wi]))

/-- The subcommand `state-ext`: runs the input on the machine and returns the log (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let objs := (arrOf ((j.getObjVal? "objs").toOption.getD (.arr #[]))).map objOf
  let fns := (arrOf ((j.getObjVal? "fns").toOption.getD (.arr #[]))).map fnOf
  let E := envN objs fns 8
  let reads := arrOf ((j.getObjVal? "effects").toOption.getD (.arr #[]))
  let writes := arrOf ((j.getObjVal? "writes").toOption.getD (.arr #[]))
  let h0 : H XP := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
  -- `p = $state(init)`: the root value is computed by the same program as the machine runs
  let initProg : M XP (XJ XP) := do
    let v ← valIn ((j.getObjVal? "init").toOption.getD .null)
    proxify E v
  let eq : Nat → SV XP → SV XP → Bool := fun _ => svEq O
  let (r0, _, _) := (initProg h0).exec eq (fun i => if i = cell then .mem h0 else .unset)
  let root := match r0 with | .ok v _ => v | .err _ _ => .undef
  let g : Graph (SV XP) := ⟨fun _ => .pure .missing, fun e => react .effect (doRead objs E root e (reads.getD e .null)),
    reads.length, fun _ => none, fun _ => .user, fun _ _ => none, some eq, none, fun _ => false, .spec⟩
  let st0 := init g (fun i => if i = cell then .mem h0 else .unset)
  let st1 := topRun g (top (M.bind initProg (fun _ => M.pure ()))) st0
  let touches := arrOf ((j.getObjVal? "touch").toOption.getD (.arr #[]))
  let st1 := touches.foldl (fun st p =>
    topRun g (top (M.bind (walk E root (arrOf p)) (fun _ => M.pure ()))) st) st1
  let flushLog (wi : Int) (st : St (SV XP)) : St (SV XP) :=
    match flush g 2000 st with
    | .ok st' => st'
    | .depthExceeded st' => topRun g (top (logLine (Json.compress (.arr #[.num wi, .num (-1 : Int), .str "effect_update_depth_exceeded"])))) st'
    | .error st' => topRun g (top (logLine (Json.compress (.arr #[.num wi, .num (-1 : Int), .str "flush-error"])))) st'
  let st2 := flushLog (-1) st1
  let (st3, _) := writes.foldl (fun (acc : St (SV XP) × Int) w =>
    let (st, wi) := acc
    let st := topRun g (top (M.bind (mark wi) (fun _ => catchLog wi (doWrite E root w)))) st
    (flushLog wi st, wi + 1)) (st2, 0)
  -- the log, with each effect run labelled by the write that preceded it
  let lines := (memOf st3).log
  let (out, _) := lines.foldl (fun (acc : List Json × Int) l =>
    let (out, cur) := acc
    match Json.parse l with
    | .ok (.arr #[.num n]) => (out, n.mantissa)
    | .ok (.arr #[.num n, e, r]) =>
      if n.mantissa = -2 then (out ++ [.arr #[.num cur, e, r]], cur) else (out ++ [.arr #[.num n, e, r]], cur)
    | .ok x => (out ++ [.arr #[.num cur, .num (-1 : Int), x]], cur)
    | .error _ => (out ++ [.arr #[.num cur, .num (-1 : Int), .str l]], cur)) ([], -1)
  pure (Json.mkObj [("log", .arr out.toArray), ("warnings", .arr ((memOf st3).warns.map Json.str).toArray)])

/-- The commands of the state extension (`svelte-model state-ext`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "state-ext",
     summary := "run reactions that read state proxies over targets with descriptors, and writes and array methods (Annex D.1, state extension)",
     run := run }]

end SvelteReactivity.StateExt.Cmd
