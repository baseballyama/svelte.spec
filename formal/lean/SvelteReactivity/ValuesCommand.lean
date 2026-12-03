/-
  Annex D.1, reactivity values: the subcommand `values` of `svelte-model`
  (sec-annex-d-core-executable), which runs programs on a state proxy with the operations of
  `ValuesProxy.lean` and the oracle of `ValuesExamples.lean`.

  Input (JSON):
    { "init": <json>,                          the initial value of `p = $state(init)`
      "reads": [ <read>, ... ],                 one effect per read
      "writes": [ <write>, ... ] }              performed in order, each followed by a flush
    <read>  ::= {"get": path} | {"has": [path, key]} | {"keys": path} | {"len": path}
              | {"snap": path} | {"same": [path, path]}
    <write> ::= {"set": [path, key, <json>]} | {"ref": [path, key, path]} | {"del": [path, key]}
              | {"length": [path, n]} | {"push": [path, <json>]} | {"pop": path}
    A path is a list of keys from `p`; a key is a string or a natural number (an array index).
    <json> values are integers, strings, booleans, null, arrays and objects; an array or object
    is a new ordinary object, which the assignment stores as a state proxy.
  Output: { "runs": [[write index or -1, effect, result], ...] }: the initial run of every
    effect, in order, then, after each write, the run of every effect that depends on a source
    that the write changed (sec-markreactions; Theorems E' and E'' of Annex D.1), in order.
    A result is a JSON value: for `get`, the value (`"[object]"` for an object, `"undefined"`
    for undefined); for `has`, a boolean; for `keys`, the keys joined with `,`; for `len`, the
    length; for `snap`, the snapshot serialized as `JSON.stringify` does; for `same`, whether the
    two values are the same.
-/
import SvelteCore.Command
import SvelteReactivity.ValuesExamples

namespace SvelteReactivity.Values.Cmd

open Lean

/-- The contexts of the executable model (sec-annex-d-lean-values-ext). -/
abbrev C := Ctx Prim

/-- The integer that a JSON number denotes, if it is an integer (`1.0` and `1e1` are, `1.5` is
  not); the primitives of the executable model are integers only (sec-annex-d-lean-values-ext). -/
def intOf? (n : JsonNumber) : Option Int :=
  if n.mantissa % (10 ^ n.exponent : Int) = 0 then some (n.mantissa / (10 ^ n.exponent : Int)) else none

/-- Whether every number of a JSON value is an integer, to the depth `fuel` (sec-annex-d-lean-values-ext). -/
def intsOnly : Nat → Json → Bool
  | 0, _ => true
  | fuel + 1, j =>
    match j with
    | .num n => (intOf? n).isSome
    | .arr a => a.toList.all (intsOnly fuel)
    | .obj kvs => kvs.toList.all (fun kv => intsOnly fuel kv.2)
    | _ => true

/-- Allocates the objects of a JSON value as ordinary objects and arrays of the memory, to the
  depth `fuel` (deeper values are `null`), as an object or array literal does (the targets of
  CreateStateProxy, sec-createstateproxy). Numbers are integers (`run` rejects other inputs). -/
def allocF : Nat → Json → C → JV Prim × C
  | 0, _, c => (.prim .null, c)
  | fuel + 1, j, c =>
  match j with
  | .null => (.prim .null, c)
  | .bool b => (.prim (.bool b), c)
  | .num n => (.prim ((intOf? n).elim .nan .int), c)
  | .str s => (.prim (.str s), c)
  | .arr a =>
    let (vs, c) := a.toList.foldl (fun (acc : List (JV Prim) × C) x =>
      let (vs, c) := acc; let (v, c) := allocF fuel x c; (vs ++ [v], c)) ([], c)
    let (addr, c) := c.alloc (.plain true (vs.zipIdx.map (fun (v, i) => (Key.idx i, v))) vs.length)
    (.obj addr, c)
  | .obj kvs =>
    let (ps, c) := kvs.toList.foldl (fun (acc : List (Key × JV Prim) × C) kv =>
      let (ps, c) := acc; let (v, c) := allocF fuel kv.2 c; (ps ++ [(Key.str kv.1, v)], c)) ([], c)
    let (addr, c) := c.alloc (.plain false ps 0)
    (.obj addr, c)

/-- `allocF` to depth 64 (sec-createstateproxy). -/
def alloc (j : Json) (c : C) : JV Prim × C := allocF 64 j c

/-- The property key of a JSON key (sec-state-proxy-records): a natural number or the canonical
  numeral of one is an array index; any other string is a String key. -/
def key (j : Json) : Key :=
  match j with
  | .num n => match intOf? n with
    | some i => if i ≥ 0 then .idx i.toNat else .str (toString i)
    | none => .str (toString n)
  | .str s => match s.toNat? with
    | some n => if toString n = s then .idx n else .str s
    | none => .str s
  | _ => .str (j.compress)

/-- The String of a key (ToString of an index, sec-state-proxy-records). -/
def keyStr : Key → String
  | .idx n => toString n
  | .str s => s

/-- The value at a path, read with StateProxyGet (sec-stateproxyget). -/
def walk (E : Env Prim) (path : List Json) (v : JV Prim) (c : C) : JV Prim × C :=
  path.foldl (fun (acc : JV Prim × C) k =>
    let (v, c) := acc
    match v with
    | .obj a => pget E a (key k) c
    | _ => (.undef, c)) (v, c)

/-- The JSON of a primitive, as `JSON.stringify` writes it (`NaN` is `null`, `-0` is `0`) (sec-snapshot). -/
def primJson : Prim → Json
  | .int i => .num (JsonNumber.fromInt i)
  | .negZero => .num 0
  | .nan => .null
  | .str s => .str s
  | .bool b => .bool b
  | .null => .null

/-- The serialization of a snapshot by `JSON.stringify` (holes and `undefined` in arrays are
  `null`, properties whose value is `undefined` are left out) (sec-snapshot). -/
def toJsonF (c : C) : Nat → JV Prim → Json
  | 0, _ => .null
  | fuel + 1, v =>
  match v with
  | .undef => .null
  | .prim p => primJson p
  | .obj a =>
    match c.heap[a]? with
    | some (.plain true props len) =>
      .arr ((List.range len).map (fun i => match (props.find? (·.1 == Key.idx i)) with
        | some (_, x) => toJsonF c fuel x
        | none => .null)).toArray
    | some (.plain false props _) =>
      Json.mkObj ((props.filter (fun kv => kv.2 != .undef)).map (fun kv => (keyStr kv.1, toJsonF c fuel kv.2)))
    | _ => .str "[object]"

/-- The serialization of a snapshot (sec-snapshot), to depth 64. -/
def toJson (c : C) (v : JV Prim) : Json := toJsonF c 64 v

/-- The result of a `get` read, as the generated tests encode it (sec-stateproxyget). -/
def getJson : JV Prim → Json
  | .undef => .str "undefined"
  | .prim p => primJson p
  | .obj _ => .str "[object]"

/-- A path of keys from the root proxy (sec-stateproxyget). -/
def pathOf (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList

/-- One read, in a reaction: its result (sec-stateproxyget, sec-stateproxyhas, `Object.keys`
  through sec-stateproxyownkeys and sec-stateproxygetownproperty, sec-snapshot, and
  IsStrictlyEqual of two values, sec-strictequals). -/
def read (E : Env Prim) (root : JV Prim) (r : Json) (c : C) : Json × C :=
  if let .ok p := r.getObjVal? "get" then
    let (v, c) := walk E (pathOf p) root c; (getJson v, c)
  else if let .ok a := r.getObjVal? "has" then
    let a := pathOf a
    let (v, c) := walk E (pathOf (a.getD 0 .null)) root c
    match v with
    | .obj o => let (b, c) := phas E true o (key (a.getD 1 .null)) c; (.bool b, c)
    | _ => (.bool false, c)
  else if let .ok p := r.getObjVal? "keys" then
    let (v, c) := walk E (pathOf p) root c
    match v with
    | .obj o => let (ks, c) := pkeys E true o c; (.str (",".intercalate (ks.map keyStr)), c)
    | _ => (.str "", c)
  else if let .ok p := r.getObjVal? "len" then
    let (v, c) := walk E (pathOf p) root c
    match v with
    | .obj o => let (l, c) := pget E o Key.length c; (getJson l, c)
    | _ => (.null, c)
  else if let .ok p := r.getObjVal? "snap" then
    let (v, c) := walk E (pathOf p) root c
    let ((y, _), c) := snapshot E true false v c
    (toJson c y, c)
  else if let .ok a := r.getObjVal? "same" then
    let a := pathOf a
    let (v1, c) := walk E (pathOf (a.getD 0 .null)) root c
    let (v2, c) := walk E (pathOf (a.getD 1 .null)) root c
    (.bool (v1 == v2), c)
  else (.null, c)

/-- One write, outside any reaction (sec-stateproxyset, sec-stateproxydelete, `push` and `pop`). -/
def write (E : Env Prim) (root : JV Prim) (w : Json) (c : C) : C :=
  let tgt (p : Json) (c : C) : Option Nat × C :=
    let (v, c) := walk E (pathOf p) root c
    match v with
    | .obj o => (some o, c)
    | _ => (none, c)
  if let .ok a := w.getObjVal? "set" then
    let a := pathOf a
    let (o, c) := tgt (a.getD 0 .null) c
    let (v, c) := alloc (a.getD 2 .null) c
    match o with
    | some o => (pset E o (key (a.getD 1 .null)) v c).getD c
    | none => c
  else if let .ok a := w.getObjVal? "ref" then
    let a := pathOf a
    let (o, c) := tgt (a.getD 0 .null) c
    let (v, c) := walk E (pathOf (a.getD 2 .null)) root c
    match o with
    | some o => (pset E o (key (a.getD 1 .null)) v c).getD c
    | none => c
  else if let .ok a := w.getObjVal? "del" then
    let a := pathOf a
    let (o, c) := tgt (a.getD 0 .null) c
    match o with
    | some o => pdelete E o (key (a.getD 1 .null)) c
    | none => c
  else if let .ok a := w.getObjVal? "length" then
    let a := pathOf a
    let (o, c) := tgt (a.getD 0 .null) c
    let (v, c) := alloc (a.getD 1 .null) c
    match o with
    | some o => (pset E o Key.length v c).getD c
    | none => c
  else if let .ok a := w.getObjVal? "push" then
    let a := pathOf a
    let (o, c) := tgt (a.getD 0 .null) c
    let (v, c) := alloc (a.getD 1 .null) c
    match o with
    | some o => (ppush E o v c).getD c
    | none => c
  else if let .ok p := w.getObjVal? "pop" then
    let (o, c) := tgt p c
    match o with
    | some o => (ppop E o c).getD c
    | none => c
  else c

/-- The sources that a list of operations changed (a Set whose value [[Equals]] does not find
  equal to the value of the source at that time, step 1 of sec-internalset). -/
def changed (σ : Nat → Val Prim) : List (Act Prim) → List Nat
  | [] => []
  | a :: l =>
    let rest := changed (stepσ primO σ a) l
    match a with
    | .set i v => if valEq primO v (σ i) then rest else i :: rest
    | _ => rest

/-- The command (sec-annex-d-core-executable): runs the reads in effects and the writes outside
  them, re-running after each write the effects that depend on a source that it changed
  (sec-markreactions, Theorems E' and E'' of Annex D.1). Inputs with a number that is not an
  integer are rejected. -/
def run (j : Json) : Except String Json := do
  if !intsOnly 64 j then throw "values: only integer numbers are supported"
  let init ← j.getObjVal? "init"
  let reads := (j.getObjValD "reads").getArr?.toOption.getD #[]
  let writes := (j.getObjValD "writes").getArr?.toOption.getD #[]
  let E := E0
  let c0 : C := ⟨[], 0, []⟩
  let (v, c) := alloc init c0
  let (root, c) := proxify E v c
  -- the initial runs
  let step (c : C) (i : Nat) (r : Json) : Json × List Nat × C :=
    let n := c.acts.length
    let (res, c) := read E root r c
    let _ := i
    (res, (gets (c.acts.drop n)), c)
  let (runs, deps, c) := reads.toList.zipIdx.foldl (fun (acc : List Json × List (List Nat) × C) (r, i) =>
    let (runs, deps, c) := acc
    let (res, d, c) := step c i r
    (runs ++ [Json.arr #[.num (-1 : Int), .num i, res]], deps ++ [d], c)) ([], [], c)
  let (runs, _, _) := writes.toList.zipIdx.foldl (fun (acc : List Json × List (List Nat) × C) (w, k) =>
    let (runs, deps, c) := acc
    let n := c.acts.length
    let σ := c.val E
    let c := write E root w c
    let ch := changed σ (c.acts.drop n)
    let (runs, deps, c) := (reads.toList.zipIdx.zip deps).foldl
      (fun (acc : List Json × List (List Nat) × C) (x : (Json × Nat) × List Nat) =>
        let ((r, i), d) := x
        let (runs, deps, c) := acc
        if d.any (fun s => ch.contains s) then
          let (res, d', c) := step c i r
          (runs ++ [Json.arr #[.num k, .num i, res]], deps ++ [d'], c)
        else (runs, deps ++ [d], c)) (runs, [], c)
    (runs, deps, c)) (runs, deps, c)
  return Json.mkObj [("runs", Json.arr runs.toArray)]
where
  gets : List (Act Prim) → List Nat
    | [] => []
    | .get i :: l => i :: gets l
    | _ :: l => gets l

/-- The commands of the reactivity values (`svelte-model values`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "values",
     summary := "run effects that read a deeply reactive state proxy and writes to it (Annex D.1, reactivity values)",
     run := run }]

end SvelteReactivity.Values.Cmd
