/-
  Annex D.1, package 04-state-09 (sec-state-proxy-arrays): arrays in state, over the machine with state proxies of `StateExt*.lean` and the writes of
  `Pkg04State08.lean`.

  * `Ops`, `Meth`: the mutating methods of `Array.prototype`, transcribed once from ECMA-262 23.1.3 over the internal methods of the array that they are called on.
    `proxyOps` gives those of a state proxy (`vGet`, `vHas`, `setValY`, `delVal`) and `arrOps` those of an ordinary array (`Arr`): the methods are not replaced, so what a method
    does to a state proxy is the same algorithm over other internal methods (req state.array.methods).
  * `RP`: the programs that only read an array (its length and its elements) and call user functions; `mapR`, `filterR`, `sliceR`, `scanR`, `findR`, `gatherR`, `iterR`, `atR`: the
    methods that do not mutate, as such programs (req state.array.non-mutating).
  * `St9`, `evalS9`: the programs that the command runs.

  Clause references: sec-state-proxy-arrays, sec-stateproxyget, sec-stateproxyset, sec-stateproxyhas, sec-stateproxydelete.
-/
import SvelteReactivity.Pkg04State08More
import SvelteReactivity.Rows46Array

namespace SvelteReactivity.Pkg04State09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08
open SvelteReactivity.Pkg04State05 (delVal)
open SvelteReactivity.StateExt.Rows46 (aLen)

/-! ### The mutating methods -/

/-- What a method of `Array.prototype` uses of the array that it is called on, in a monad `m`: LengthOfArrayLike, [[HasProperty]], [[Get]], [[Set]] and [[Delete]] of an
  index, [[Set]] of `length`, and the comparison of `sort` (`le a b`: `b` need not come before `a`, that is, SortCompare(a, b) ≤ 0 for two values that are not undefined). -/
structure Ops (m : Type → Type) (V : Type) where
  undef : V
  isUndef : V → Bool
  len : m Nat
  has : Nat → m Bool
  get : Nat → m V
  set : Nat → V → m Unit
  del : Nat → m Unit
  setLen : Nat → m Unit
  le : V → V → m Bool

/-- The result of a method: a value, a number, a new ordinary array (with its holes), or the array itself. -/
inductive Out (V : Type) where
  | val (v : V)
  | num (n : Nat)
  | list (l : List (Option V))
  | self

/-- A call of a mutating method with its arguments (req state.array.methods). An argument that is `none` is not given. -/
inductive Meth (V : Type) where
  | push (items : List V)
  | pop
  | shift
  | unshift (items : List V)
  | splice (start del : Option Int) (items : List V)
  | sort
  | reverse
  | fill (v : V) (start : Int) (fin : Option Int)
  | copyWithin (target start : Int) (fin : Option Int)

/-- A relative index (ECMA-262 23.1.3): from the end of the array when it is negative, clamped to the length `n`. -/
def rel (n : Nat) (x : Int) : Nat := if x < 0 then (n + x).toNat else min x.toNat n

/-- A relative end: the length when it is not given. -/
def relEnd (n : Nat) : Option Int → Nat
  | none => n
  | some x => rel n x

section methods
variable {m : Type → Type} [Monad m] {V : Type} (O : Ops m V)

/-- A loop over a list of indices. -/
def each (f : Nat → m Unit) : List Nat → m Unit
  | [] => pure ()
  | n :: ns => do f n; each f ns

/-- The move of one element: if `fr` is present, [[Set]] of `to` with its value, otherwise [[Delete]] of `to`. -/
def move (fr to : Nat) : m Unit := do
  if ← O.has fr then do let x ← O.get fr; O.set to x
  else O.del to

/-- [[Set]] of the indices from `s` with the values of a list. -/
def setAll : Nat → List V → m Unit
  | _, [] => pure ()
  | s, x :: xs => do O.set s x; setAll (s + 1) xs

/-- The elements at the indices of a list: `none` for an index that is not present. -/
def gets : List Nat → m (List (Option V))
  | [] => pure []
  | k :: ks => do
    if ← O.has k then do let x ← O.get k; let r ← gets ks; pure (some x :: r)
    else do let r ← gets ks; pure (none :: r)

/-- Inserts a value before the first one that it need not follow. -/
def insertM (x : V) : List V → m (List V)
  | [] => pure [x]
  | y :: ys => do
    if ← O.le x y then pure (x :: y :: ys)
    else do let r ← insertM x ys; pure (y :: r)

/-- A stable sort of values that are not undefined. The order in which SortIndexedProperties (ECMA-262 23.1.3.30.1) calls the comparison is implementation-defined; the result is not,
  for a comparison that is consistent (`sort_eq`, `isort_sorted`, `isort_stable`). -/
def sortM : List V → m (List V)
  | [] => pure []
  | x :: xs => do let r ← sortM xs; insertM O x r

/-- One step of `reverse` for the lower index `lo` and the upper index `hi`. -/
def revStep (lo hi : Nat) : m Unit := do
  let le ← O.has lo
  let lv ← if le then O.get lo else pure O.undef
  let ue ← O.has hi
  let uv ← if ue then O.get hi else pure O.undef
  if le && ue then do O.set lo uv; O.set hi lv
  else if ue then do O.set lo uv; O.del hi
  else if le then do O.del lo; O.set hi lv
  else pure ()

/-- `push(...items)` (ECMA-262 23.1.3.23). -/
def push (items : List V) : m (Out V) := do
  let n ← O.len
  setAll O n items
  O.setLen (n + items.length)
  pure (.num (n + items.length))

/-- `pop()` (ECMA-262 23.1.3.22). -/
def pop : m (Out V) := do
  let n ← O.len
  if n = 0 then do O.setLen 0; pure (.val O.undef)
  else do
    let x ← O.get (n - 1)
    O.del (n - 1)
    O.setLen (n - 1)
    pure (.val x)

/-- `shift()` (ECMA-262 23.1.3.27). -/
def shift : m (Out V) := do
  let n ← O.len
  if n = 0 then do O.setLen 0; pure (.val O.undef)
  else do
    let x ← O.get 0
    each (fun k => move O (k + 1) k) (List.range (n - 1))
    O.del (n - 1)
    O.setLen (n - 1)
    pure (.val x)

/-- `unshift(...items)` (ECMA-262 23.1.3.34). -/
def unshift (items : List V) : m (Out V) := do
  let n ← O.len
  if items.length = 0 then pure ()
  else do
    each (fun k => move O k (k + items.length)) (List.range n).reverse
    setAll O 0 items
  O.setLen (n + items.length)
  pure (.num (n + items.length))

/-- The number of elements that `splice` removes, for a length `n` and the first index `s` (ECMA-262 23.1.3.31 steps 5 to 7). -/
def spliceCount (start del : Option Int) (n s : Nat) : Nat :=
  match start, del with
  | none, _ => 0
  | some _, none => n - s
  | some _, some d => min d.toNat (n - s)

/-- `splice(start, deleteCount, ...items)` (ECMA-262 23.1.3.31). -/
def splice (start del : Option Int) (items : List V) : m (Out V) := do
  let n ← O.len
  let s := rel n (start.getD 0)
  let dc := spliceCount start del n s
  let c := items.length
  let removed ← gets O (List.range' s dc)
  if c < dc then do
    each (fun k => move O (k + dc) (k + c)) (List.range' s (n - dc - s))
    each O.del (List.range' (n - dc + c) (dc - c)).reverse
  else if dc < c then each (fun k => move O (k + dc) (k + c)) (List.range' s (n - dc - s)).reverse
  else pure ()
  setAll O s items
  O.setLen (n - dc + c)
  pure (.list removed)

/-- `sort(comparefn)` (ECMA-262 23.1.3.30): the elements that are present are sorted, the undefined ones at the end, and the holes follow them. -/
def sort : m (Out V) := do
  let n ← O.len
  let vs ← gets O (List.range n)
  let xs := vs.filterMap id
  let ys ← sortM O (xs.filter (fun x => !O.isUndef x))
  let us := xs.filter O.isUndef
  setAll O 0 (ys ++ us)
  each O.del (List.range' xs.length (n - xs.length))
  pure .self

/-- `reverse()` (ECMA-262 23.1.3.26). -/
def reverse : m (Out V) := do
  let n ← O.len
  each (fun lo => revStep O lo (n - 1 - lo)) (List.range (n / 2))
  pure .self

/-- `fill(value, start, end)` (ECMA-262 23.1.3.7). -/
def fill (v : V) (start : Int) (fin : Option Int) : m (Out V) := do
  let n ← O.len
  each (fun k => O.set k v) (List.range' (rel n start) (relEnd n fin - rel n start))
  pure .self

/-- `copyWithin(target, start, end)` (ECMA-262 23.1.3.4). -/
def copyWithin (target start : Int) (fin : Option Int) : m (Out V) := do
  let n ← O.len
  let to := rel n target
  let fr := rel n start
  let count := min (relEnd n fin - fr) (n - to)
  each (fun j => move O (fr + j) (to + j)) (if fr < to ∧ to < fr + count then (List.range count).reverse else List.range count)
  pure .self

/-- The call of a method. -/
def Meth.run : Meth V → m (Out V)
  | .push items => Pkg04State09.push O items
  | .pop => Pkg04State09.pop O
  | .shift => Pkg04State09.shift O
  | .unshift items => Pkg04State09.unshift O items
  | .splice start del items => Pkg04State09.splice O start del items
  | .sort => Pkg04State09.sort O
  | .reverse => Pkg04State09.reverse O
  | .fill v start fin => Pkg04State09.fill O v start fin
  | .copyWithin target start fin => Pkg04State09.copyWithin O target start fin

end methods

/-! ### Ordinary arrays -/

/-- The contents of an ordinary array: its length, and its elements, `none` at a hole and at or beyond the length. -/
structure Arr (V : Type) where
  len : Nat
  el : Nat → Option V

/-- The operations on an ordinary array; `none` when an index or a length is not one of an array (ECMA-262 6.1.7, 10.4.2). -/
abbrev OM (V α : Type) : Type := Arr V → Option (α × Arr V)

instance (V : Type) : Monad (OM V) where
  pure a := fun A => some (a, A)
  bind m f := fun A => match m A with
    | some (a, A') => f a A'
    | none => none

/-- [[Set]] of an index (ECMA-262 10.4.2.1): the length grows when the index is not below it. -/
def Arr.set {V : Type} (A : Arr V) (n : Nat) (v : V) : Arr V := ⟨max A.len (n + 1), fun k => if k = n then some v else A.el k⟩

/-- [[Delete]] of an index. -/
def Arr.del {V : Type} (A : Arr V) (n : Nat) : Arr V := ⟨A.len, fun k => if k = n then none else A.el k⟩

/-- ArraySetLength (ECMA-262 10.4.2.4): the elements at the indices from `n` are removed. -/
def Arr.setLen {V : Type} (A : Arr V) (n : Nat) : Arr V := ⟨n, fun k => if k < n then A.el k else none⟩

/-- The internal methods of an ordinary array whose elements are data properties, and a comparison without effects. -/
def arrOps {V : Type} (undef : V) (isUndef : V → Bool) (le : V → V → Bool) : Ops (OM V) V where
  undef := undef
  isUndef := isUndef
  len := fun A => some (A.len, A)
  has := fun n A => some ((A.el n).isSome, A)
  get := fun n A => some ((A.el n).getD undef, A)
  set := fun n v A => if n + 1 < 2 ^ 32 then some ((), A.set n v) else none
  del := fun n A => some ((), A.del n)
  setLen := fun n A => if n < 2 ^ 32 then some ((), A.setLen n) else none
  le := fun a b A => some (le a b, A)

variable {P : Type} [DecidableEq P]

/-- Whether a value is `undefined`. -/
def isU : XJ P → Bool
  | .undef => true
  | _ => false

/-- An ordinary array of JavaScript values. -/
abbrev valOps (le : XJ P → XJ P → Bool) : Ops (OM (XJ P)) (XJ P) := arrOps .undef isU le

/-! ### State proxies -/

variable (E : Env P)

/-- The internal methods of the value `o`, a state proxy (sec-state-proxy-internal-methods), with the comparison `cmp`, a user function that may read state. -/
def proxyOps (o : XJ P) (cmp : XJ P → XJ P → M P Bool) : Ops (M P) (XJ P) where
  undef := .undef
  isUndef := isU
  len := aLen E o
  has := fun n => vHas E o (.idx n)
  get := fun n => vGet E o (.idx n)
  set := fun n v => setValY E o (.idx n) v
  del := fun n => delVal E o (.idx n)
  setLen := fun n => setValY E o .length (.prim (E.O.ofNat n))
  le := cmp

/-! ### The methods that do not mutate -/

/-- A program that reads an array: LengthOfArrayLike, [[HasProperty]] and [[Get]] of an index, and the call of a user function (`call`), whose steps are any operation of the
  runtime. -/
inductive RP (P : Type) (α : Type) where
  | ret (a : α)
  | len (k : Nat → RP P α)
  | has (n : Nat) (k : Bool → RP P α)
  | get (n : Nat) (k : XJ P → RP P α)
  | call (f : M P (XJ P)) (k : XJ P → RP P α)

/-- Sequencing. -/
def RP.bind {α β : Type} : RP P α → (α → RP P β) → RP P β
  | .ret a, f => f a
  | .len k, f => .len (fun n => (k n).bind f)
  | .has n k, f => .has n (fun b => (k b).bind f)
  | .get n k, f => .get n (fun x => (k x).bind f)
  | .call g k, f => .call g (fun x => (k x).bind f)

/-- The program performed on the value `o`. -/
def RP.on (o : XJ P) {α : Type} : RP P α → M P α
  | .ret a => M.pure a
  | .len k => M.bind (aLen E o) (fun n => (k n).on o)
  | .has n k => M.bind (vHas E o (.idx n)) (fun b => (k b).on o)
  | .get n k => M.bind (vGet E o (.idx n)) (fun x => (k x).on o)
  | .call f k => M.bind f (fun x => (k x).on o)

/-- `map(f)` (ECMA-262 23.1.3.21), for the indices of a list; `forEach` and `reduce` read the same. -/
def mapGo (f : XJ P → M P (XJ P)) : List Nat → RP P (List (Option (XJ P)))
  | [] => .ret []
  | k :: ks => .has k (fun b =>
      if b then .get k (fun x => .call (f x) (fun y => (mapGo f ks).bind (fun r => .ret (some y :: r)))) else (mapGo f ks).bind (fun r => .ret (none :: r)))
/-- `map(f)` on the whole array. -/
def mapR (f : XJ P → M P (XJ P)) : RP P (List (Option (XJ P))) := .len (fun n => mapGo f (List.range n))

/-- `filter(f)` (ECMA-262 23.1.3.8); `truthy` is ToBoolean. -/
def filterGo (truthy : XJ P → Bool) (f : XJ P → M P (XJ P)) : List Nat → RP P (List (Option (XJ P)))
  | [] => .ret []
  | k :: ks => .has k (fun b =>
      if b then .get k (fun x => .call (f x) (fun y => (filterGo truthy f ks).bind (fun r => .ret (if truthy y then some x :: r else r)))) else filterGo truthy f ks)
/-- `filter(f)` on the whole array. -/
def filterR (truthy : XJ P → Bool) (f : XJ P → M P (XJ P)) : RP P (List (Option (XJ P))) := .len (fun n => filterGo truthy f (List.range n))

/-- `slice(start, end)` (ECMA-262 23.1.3.28). -/
def sliceGo : List Nat → RP P (List (Option (XJ P)))
  | [] => .ret []
  | k :: ks => .has k (fun b =>
      if b then .get k (fun x => (sliceGo ks).bind (fun r => .ret (some x :: r))) else (sliceGo ks).bind (fun r => .ret (none :: r)))
/-- `slice(start, end)` with its relative indices. -/
def sliceR (start : Int) (fin : Option Int) : RP P (List (Option (XJ P))) :=
  .len (fun n => sliceGo (List.range' (rel n start) (relEnd n fin - rel n start)))

/-- The methods that stop at the first element for which `p` holds: `includes`, `find` and `findIndex` (`holes`: they read an index without a test, ECMA-262 23.1.3.16, 23.1.3.9), and
  `indexOf`, `some`, and `every` with the opposite test (they skip holes, 23.1.3.17, 23.1.3.29, 23.1.3.6). The result is the index. -/
def scanGo (holes : Bool) (p : XJ P → Bool) : List Nat → RP P (Option Nat)
  | [] => .ret none
  | k :: ks =>
    if holes then .get k (fun x => if p x then .ret (some k) else scanGo holes p ks)
    else .has k (fun b => if b then .get k (fun x => if p x then .ret (some k) else scanGo holes p ks) else scanGo holes p ks)
/-- The same from a relative index. -/
def scanR (holes : Bool) (p : XJ P → Bool) (start : Int) : RP P (Option Nat) := .len (fun n => scanGo holes p (List.range' (rel n start) (n - rel n start)))

/-- The methods that call a function for each element until it answers what they look for: `find`, `findIndex`, `findLast` and `findLastIndex` (`holes`: they read an index without a test, ECMA-262 23.1.3.9 to
  23.1.3.12), `some`, and `every` with the opposite `stop` (they skip holes, 23.1.3.29, 23.1.3.6); `lastIndexOf` (23.1.3.20) is the search from the end with a function without effects. -/
def findGo (holes : Bool) (stop : XJ P → Bool) (f : XJ P → M P (XJ P)) : List Nat → RP P (Option Nat)
  | [] => .ret none
  | k :: ks =>
    if holes then .get k (fun x => .call (f x) (fun y => if stop y then .ret (some k) else findGo holes stop f ks))
    else .has k (fun b => if b then .get k (fun x => .call (f x) (fun y => if stop y then .ret (some k) else findGo holes stop f ks)) else findGo holes stop f ks)
/-- The order in which such a method visits the indices below `n`: from the start, or from the end (`last`). -/
def visits (last : Bool) (n : Nat) : List Nat := if last then (List.range n).reverse else List.range n
/-- The same on the whole array. -/
def findR (holes last : Bool) (stop : XJ P → Bool) (f : XJ P → M P (XJ P)) : RP P (Option Nat) := .len (fun n => findGo holes stop f (visits last n))

/-- The methods that read every index without a test: `join`, `toReversed`, `toSorted`, `with`, `findLast` of an absent element (ECMA-262 23.1.3.18). -/
def gatherGo : List Nat → RP P (List (XJ P))
  | [] => .ret []
  | k :: ks => .get k (fun x => (gatherGo ks).bind (fun r => .ret (x :: r)))
/-- The same on the whole array. -/
def gatherR : RP P (List (XJ P)) := .len (fun n => gatherGo (List.range n))

/-- Iteration (`for...of`, spread, destructuring to the end; %ArrayIteratorPrototype%.next, ECMA-262 23.1.5.1): the length is read again before each element. The first length bounds the number of steps;
  a program of this type does not change the array. -/
def iterGo : Nat → Nat → Nat → RP P (List (XJ P))
  | 0, _, _ => .ret []
  | fuel + 1, n, k => if k < n then .get k (fun x => .len (fun n' => (iterGo fuel n' (k + 1)).bind (fun r => .ret (x :: r)))) else .ret []
/-- Iteration from the start. -/
def iterR : RP P (List (XJ P)) := .len (fun n => iterGo n n 0)

/-- `at(i)` (ECMA-262 23.1.3.1). -/
def atR (i : Int) : RP P (XJ P) := .len (fun n => if (if i < 0 then n + i else i) < 0 ∨ (n : Int) ≤ (if i < 0 then n + i else i) then .ret .undef else .get (if i < 0 then n + i else i).toNat .ret)

/-! ### Programs -/

/-- What the programs need of ECMAScript beside `Js`: ToBoolean, the comparisons of `sort`, `includes` and `indexOf`, and what is printed for a list. -/
structure Js9 (P : Type) extends Js P where
  truthy : XJ P → Bool
  /-- SortCompare(x, y) ≤ 0 without a comparison function (ToString), or with `(a, b) => a - b`. -/
  leStr : XJ P → XJ P → Bool
  leNum : XJ P → XJ P → Bool
  zero : XJ P → XJ P → Bool
  list : List (Option (XJ P)) → String
  nat : Nat → P

/-- A comparison function of `sort`: none, or `(a, b) => a - b`, or `(a, b) => a[k] - b[k]`; `desc` exchanges the operands. -/
inductive Cmp where
  | str
  | num (desc : Bool)
  | key (k : PKey) (desc : Bool)

/-- A user function of one element: `(x) => x`, `(x) => x[k]`, `(x) => x === c`, `(x) => x > n`. -/
inductive Fn (P : Type) where
  | id
  | key (k : PKey)
  | is (c : XJ P)
  | more (c : XJ P)

/-- A call of a method that does not mutate, or an iteration. -/
inductive RMeth (P : Type) where
  | map (f : Fn P)
  | filter (f : Fn P)
  | slice (start : Int) (fin : Option Int)
  | includes (e : Ex P)
  | indexOf (e : Ex P)
  | find (f : Fn P)
  | findLast (f : Fn P)
  | some (f : Fn P)
  | every (f : Fn P)
  | join
  | iter
  | at (i : Int)

/-- Statements: those of `Pkg04State08`, the call of a mutating method, whose result is printed or bound to a constant, and `print(o.method(...))` for a method that does not mutate. -/
inductive St9 (P : Type) where
  | sm (s : Sm P)
  | call (o : Ex P) (c : Cmp) (f : Meth (Ex P)) (show_ : Bool)
  | bind (x : Nat) (o : Ex P) (f : Meth (Ex P))
  | read (o : Ex P) (f : RMeth P)
  | attempt (s : St9 P)

variable (J : Js9 P)

/-- The comparison of `sort` as an operation: it reads the elements that it is given. -/
def Cmp.op : Cmp → XJ P → XJ P → M P Bool
  | .str, a, b => M.pure (J.leStr a b)
  | .num d, a, b => M.pure (if d then J.leNum b a else J.leNum a b)
  | .key k d, a, b => M.bind (vGet E a k) (fun x => M.bind (vGet E b k) (fun y => M.pure (if d then J.leNum y x else J.leNum x y)))

/-- A user function as an operation. -/
def Fn.op : Fn P → XJ P → M P (XJ P)
  | .id, x => M.pure x
  | .key k, x => vGet E x k
  | .is c, x => M.pure (.prim (J.bool (xjEq E.O x c)))
  | .more c, x => M.pure (.prim (J.bool (!J.leNum x c)))

/-- The evaluation of expressions in order. -/
def evalL (ρ : Env' P) : List (Ex P) → M P (List (XJ P))
  | [] => M.pure []
  | e :: es => M.bind (evalE E J.toJs ρ e) (fun v => M.bind (evalL ρ es) (fun vs => M.pure (v :: vs)))

/-- The evaluation of the arguments of a call. -/
def evalM (ρ : Env' P) : Meth (Ex P) → M P (Meth (XJ P))
  | .push es => M.bind (evalL E J ρ es) (fun vs => M.pure (.push vs))
  | .pop => M.pure .pop
  | .shift => M.pure .shift
  | .unshift es => M.bind (evalL E J ρ es) (fun vs => M.pure (.unshift vs))
  | .splice s d es => M.bind (evalL E J ρ es) (fun vs => M.pure (.splice s d vs))
  | .sort => M.pure .sort
  | .reverse => M.pure .reverse
  | .fill e s f => M.bind (evalE E J.toJs ρ e) (fun v => M.pure (.fill v s f))
  | .copyWithin t s f => M.pure (.copyWithin t s f)

/-- The line of the log for a result; for the array itself, that the result is the value that the method was called on. -/
def Js9.out : Out (XJ P) → String
  | .val v => J.value v
  | .num n => J.value (.prim (J.nat n))
  | .list l => J.list l
  | .self => J.value (.prim (J.bool true))

/-- The call of a method that does not mutate, and the line for its result. -/
def evalR (ρ : Env' P) (o : XJ P) : RMeth P → M P String
  | .map f => M.bind ((mapR (f.op E J)).on E o) (fun l => M.pure (J.list l))
  | .filter f => M.bind ((filterR J.truthy (f.op E J)).on E o) (fun l => M.pure (J.list l))
  | .slice s f => M.bind ((sliceR s f).on E o) (fun l => M.pure (J.list l))
  | .includes e => M.bind (evalE E J.toJs ρ e) (fun v => M.bind ((scanR true (J.zero v) 0).on E o) (fun r => M.pure (J.value (.prim (J.bool r.isSome)))))
  | .indexOf e => M.bind (evalE E J.toJs ρ e) (fun v => M.bind ((scanR false (xjEq E.O v) 0).on E o) (fun r => M.pure (match r with | some n => J.value (.prim (J.nat n)) | none => "-1")))
  | .find f => M.bind ((findR true false J.truthy (f.op E J)).on E o) (found o)
  | .findLast f => M.bind ((findR true true J.truthy (f.op E J)).on E o) (found o)
  | .some f => M.bind ((findR false false J.truthy (f.op E J)).on E o) (fun r => M.pure (J.value (.prim (J.bool r.isSome))))
  | .every f => M.bind ((findR false false (fun y => !J.truthy y) (f.op E J)).on E o) (fun r => M.pure (J.value (.prim (J.bool r.isNone))))
  | .join => M.bind (gatherR.on E o) (fun l => M.pure (J.list (l.map some)))
  | .iter => M.bind (iterR.on E o) (fun l => M.pure (J.list (l.map some)))
  | .at i => M.bind ((atR i).on E o) (fun x => M.pure (J.value x))
where
  /-- The result of `find`: the element that was found. -/
  found (o : XJ P) : Option Nat → M P String
    | some n => M.bind (vGet E o (.idx n)) (fun x => M.pure (J.value x))
    | none => M.pure (J.value .undef)

/-- The evaluation of a statement: the constants after it. -/
def evalS9 (ρ : Env' P) : St9 P → M P (Env' P)
  | .sm s => evalS E J.toJs ρ s
  | .call o c f sh => M.bind (evalE E J.toJs ρ o) (fun w => M.bind (evalM E J ρ f) (fun f => M.bind (f.run (proxyOps E w (c.op E J))) (fun r =>
      M.bind (if sh then printL (J.out r) else M.pure ()) (fun _ => M.pure ρ))))
  | .bind x o f => M.bind (evalE E J.toJs ρ o) (fun w => M.bind (evalM E J ρ f) (fun f => M.bind (f.run (proxyOps E w (Cmp.str.op E J))) (fun r =>
      M.pure (match r with | .val v => (x, v) :: ρ | _ => ρ))))
  | .read o f => M.bind (evalE E J.toJs ρ o) (fun w => M.bind (evalR E J ρ w f) (fun s => M.bind (printL s) (fun _ => M.pure ρ)))
  | .attempt s => fun h => (evalS9 ρ s h).bind (fun r => match r with
      | .ok _ h' => .ret (.ok ρ h')
      | .err x h' => M.bind (printL (J.thrown x)) (fun _ => M.pure ρ) h')

/-- The evaluation of statements in order. -/
def evalP9 : List (St9 P) → Env' P → M P (Env' P)
  | [], ρ => M.pure ρ
  | s :: ss, ρ => M.bind (evalS9 E J ρ s) (evalP9 ss)

/-- An event handler, or the body of a reaction. -/
def body9 (ss : List (St9 P)) (ρ : Env' P) : M P Unit := M.bind (evalP9 E J ss ρ) (fun _ => M.pure ())

end SvelteReactivity.Pkg04State09
