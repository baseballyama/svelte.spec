/-
  Annex D.1, reactivity values: a concrete oracle of primitives (integers, strings, booleans,
  `null`, `NaN`, `-0`) and executable checks of the operations on state proxies, class
  instances and snapshots (checked at build time with `#guard`).
-/
import SvelteReactivity.ValuesProxy

namespace SvelteReactivity.Values

/-- The primitives of the executable model: integers (Numbers that are integers, `+0` is
  `int 0`), `-0`, `NaN`, strings, booleans and `null` (sec-annex-d-lean-values-ext). -/
inductive Prim where
  | int (i : Int)
  | negZero
  | nan
  | str (s : String)
  | bool (b : Bool)
  | null
  deriving DecidableEq, Repr

/-- IsStrictlyEqual on these primitives (sec-strictequals): `NaN` is equal to nothing, `+0` and
  `-0` are equal, other primitives are equal when they are the same. -/
def primStrictEq : Prim → Prim → Bool
  | .nan, _ => false
  | _, .nan => false
  | .negZero, .int 0 => true
  | .int 0, .negZero => true
  | p, q => decide (p = q)

/-- ToNumber of a String (StringToNumber, ECMA-262) when it is a non-negative integer, for the
  Strings of the executable model: after removing ASCII white space, the empty String is 0 and a
  non-empty run of decimal digits is its value. Other numeric literals (`0x10`, `1e3`, `1.0`,
  `+1`, `Infinity`) and non-ASCII white space are not converted (`none`); the executable model
  never produces them (sec-stateproxyset). -/
def strNat (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  if t.isEmpty then some 0 else if t.all Char.isDigit then t.toNat? else none

/-- The oracle of the executable model (sec-annex-d-lean-values-ext). ToUint32 and ToNumber agree
  on the integers from 0 to 2^32 - 1, on `-0` (0), `null` (0), `false` (0), `true` (1) and on the
  Strings that `strNat` converts; they disagree, or ToNumber is `NaN`, on the other primitives
  of the model (step 5.c of sec-stateproxyset throws). -/
def primO : PrimOracle Prim where
  strictEq := primStrictEq
  ofNat n := .int n
  toLength
    | .int i => if 0 ≤ i ∧ i < 4294967296 then some i.toNat else none
    | .negZero => some 0
    | .null => some 0
    | .bool b => some (if b then 1 else 0)
    | .str s => (strNat s).bind (fun n => if n < 4294967296 then some n else none)
    | .nan => none
  posZero := .int 0
  negZero := .negZero

/-- The laws of signed zero hold for this oracle. -/
theorem primO_signedZero : SignedZeroLaws primO where
  only_zeros := by
    intro p q h
    simp only [primO] at h ⊢
    unfold primStrictEq at h
    split at h <;> simp_all
  pos_neg := by simp [primO, primStrictEq]
  neg_pos := by simp [primO, primStrictEq]
  distinct := by simp [primO]

/-- A context with the given objects and no source (sec-annex-d-lean-values-ext). -/
def ctx0 (heap : List (Obj Prim)) : Ctx Prim := ⟨heap, 0, []⟩

/-- The oracle, with every source initially `~missing~` (sec-state-proxy-records). -/
def E0 : Env Prim := ⟨primO, fun _ => .missing⟩

/-- The Number `n` (sec-annex-d-lean-values-ext). -/
def i (n : Int) : JV Prim := .prim (.int n)

/-- `{ a: 1, b: o, c: o }` with `o = { x: 2 }` (address 1), and `[10, 20, 30]` (address 2), as
  targets of CreateStateProxy (sec-createstateproxy). -/
def heap1 : List (Obj Prim) :=
  [.plain false [(.str "a", i 1), (.str "b", .obj 1), (.str "c", .obj 1)] 0,
   .plain false [(.str "x", i 2)] 0,
   .plain true [(.idx 0, i 10), (.idx 1, i 20), (.idx 2, i 30)] 3]

/-- `p = $state(obj)` (sec-createstateproxy): the proxy is the object at address 3. -/
def c1 : JV Prim × Ctx Prim := proxify E0 (.obj 0) (ctx0 heap1)
#guard c1.1 == .obj 3
-- A proxy is not its target (state.proxy.identity); CreateStateProxy of a proxy is the proxy
-- (state.proxy.idempotent).
#guard (proxify E0 (.obj 3) c1.2).1 == .obj 3
-- Each call creates a new proxy (state.proxy.distinct).
#guard (proxify E0 (.obj 0) c1.2).1 == .obj 4

-- Reading `p.a` creates the source of `a` lazily and reads it: one Get (state.proxy.get-tracking).
#guard (let r := pget E0 3 (.str "a") c1.2; (r.1, r.2.acts.filter (fun a => match a with | .get _ => true | _ => false)))
  == (i 1, [.get 1])
-- `p.b !== p.c` (state.proxy.shared-initial), and `p.b === p.b` (state.proxy.get-deep).
#guard (let (b1, c) := pget E0 3 (.str "b") c1.2
        let (b2, c) := pget E0 3 (.str "b") c
        let (c', _) := pget E0 3 (.str "c") c
        (b1 == b2, b1 == c'))
  == (true, false)
-- Assignment, then read: `p.a = 5; p.a` is 5; a new key bumps the version
-- (state.proxy.set-notify).
#guard (match pset E0 3 (.str "a") (i 5) c1.2 with
  | some c => (pget E0 3 (.str "a") c).1 == i 5
  | none => false)
#guard (match pset E0 3 (.str "z") (i 5) c1.2 with
  | some c => (c.acts.filter (fun a => match a with | .set _ _ => true | _ => false)).length == 2
  | none => false)
-- `-0` written over `+0` is not a change (reactivity.equality.signed-zero).
#guard (match pset E0 3 (.str "a") (i 0) c1.2 with
  | some c => match pset E0 3 (.str "a") (.prim .negZero) c with
    | some c => (pget E0 3 (.str "a") c).1 == i 0
    | none => false
  | none => false)
-- Delete, then `in` and keys (state.proxy.delete, state.proxy.ownkeys-order).
#guard ((pkeys E0 true 3 (pdelete E0 3 (.str "b") c1.2)).1 == [.str "a", .str "c"])
#guard ((phas E0 true 3 (.str "b") (pdelete E0 3 (.str "b") c1.2)).1 == false)
-- Cycles: `p.self = p; p.self === p` (state.proxy.cycle).
#guard (match pset E0 3 (.str "self") (.obj 3) c1.2 with
  | some c => (pget E0 3 (.str "self") c).1 == .obj 3
  | none => false)

/-- `a = $state([10, 20, 30])` (sec-createstateproxy): the proxy is at address 3. -/
def c2 : JV Prim × Ctx Prim := proxify E0 (.obj 2) (ctx0 heap1)
-- push, then length and keys (state.array.methods, state.array.length).
#guard (match ppush E0 3 (i 40) c2.2 with
  | some c => ((pget E0 3 Key.length c).1, (pkeys E0 true 3 c).1.length) == (i 4, 4)
  | none => false)
-- Truncation: `a.length = 1` removes indices 1 and 2 (state.array.truncate).
#guard (match pset E0 3 Key.length (i 1) c2.2 with
  | some c => ((phas E0 true 3 (.idx 1) c).1, (pget E0 3 (.idx 2) c).1, (pkeys E0 true 3 c).1)
      == (false, .undef, [.idx 0])
  | none => false)
-- Assigning a length that is not an array length throws a RangeError (state.array.length-coercion).
#guard (pset E0 3 Key.length (.prim .nan) c2.2).isNone
-- pop.
#guard (match ppop E0 3 c2.2 with
  | some c => ((pget E0 3 Key.length c).1, (phas E0 true 3 (.idx 2) c).1) == (i 2, false)
  | none => false)
-- The conversions of step 5 of sec-stateproxyset: `""`, `null` and `false` are 0, `true` is 1,
-- `" 2 "` is 2 (state.array.length-coercion).
#guard [Prim.str "", .null, .bool false, .bool true, .str " 2 ", .str "0x1", .int (-1)].map primO.toLength
  == [some 0, some 0, some 0, some 1, some 2, none, none]
-- Step 10.a of sec-stateproxyset: only an absent array index at or beyond the length extends it
-- to the index plus one: `a[5] = 1` gives the length 6, while the String keys `"05"`, `""` and
-- `"x"`, which are not array indices, leave 3.
#guard ([Key.idx 5, .str "05", .str "", .str "x"].map (fun k =>
    match pset E0 3 k (i 1) c2.2 with
    | some c => (pget E0 3 Key.length c).1
    | none => .undef)) == [i 6, i 3, i 3, i 3]

-- Snapshot of a cycle (state.snapshot.cycles, step 1.a of sec-snapshot-clone): after
-- `p.self = p`, the copy's `self` is the copy itself.
#guard (match pset E0 3 (.str "self") (.obj 3) c1.2 with
  | some c =>
    let ((y, _), c) := snapshot E0 true true (.obj 3) c
    match y with
    | .obj b => match c.heap[b]? with
      | some (.plain false props _) => propOf props (.str "self") == some (.obj b)
      | _ => false
    | _ => false
  | none => false)
-- Snapshot of a plain object that contains itself: one copy.
#guard (let c := ctx0 [.plain false [(.str "me", .obj 0)] 0]
        let ((y, _), c) := snapshot E0 false false (.obj 0) c
        match y with
        | .obj b => match c.heap[b]? with
          | some (.plain false props _) => props == [(.str "me", .obj b)]
          | _ => false
        | _ => false)
-- A class instance reached twice is structured-cloned twice (step 3 of sec-snapshot-clone): two
-- distinct empty plain objects.
#guard (let c := ctx0 [.plain false [(.str "a", .obj 1), (.str "b", .obj 1)] 0, .inst []]
        let ((y, _), c) := snapshot E0 false false (.obj 0) c
        match y with
        | .obj b => match c.heap[b]? with
          | some (.plain false [(_, .obj x), (_, .obj z)] _) =>
            x != z && (match c.heap[x]?, c.heap[z]? with
              | some (.plain false [] _), some (.plain false [] _) => true
              | _, _ => false)
          | _ => false
        | _ => false)
-- An uncloneable value is returned as is, and counted for the warning (step 4).
#guard (let c := ctx0 [.plain false [(.str "f", .obj 1)] 0, .other false]
        let ((y, w), c) := snapshot E0 false true (.obj 0) c
        match y with
        | .obj b => match c.heap[b]? with
          | some (.plain false props _) => props == [(.str "f", .obj 1)] && w
          | _ => false
        | _ => false)

-- Snapshot: a new plain object, not a proxy, with the current values; the two references to `o`
-- in the target were proxied separately, so the snapshot has two copies.
#guard (let ((y, w), c) := snapshot E0 true true (.obj 3) c1.2
        match y with
        | .obj b => match c.heap[b]? with
          | some (.plain false props _) => (props.map (·.1), w) == ([.str "a", .str "b", .str "c"], false)
          | _ => false
        | _ => false)

end SvelteReactivity.Values
