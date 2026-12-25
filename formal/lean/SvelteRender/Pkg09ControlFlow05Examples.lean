/-
  Annex D.6 (SvelteRender): build-time checks of the model of `Pkg09ControlFlow05Values.lean`, and
  examples that satisfy the hypotheses of the theorems about collections and keys.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow05Command

namespace SvelteRender.Pkg09ControlFlow05.Examples

open SvelteCore

/-- An expression fragment (sec-annex-d-render-tiny). -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }
/-- A binding pattern fragment (sec-annex-d-render-tiny). -/
def pat (t : String) : Js := { kind := .pattern, span := ⟨0, 0⟩, text := t }

/-- An environment whose first iterator yields "a" and "b" (each.collection.iterable). -/
def E : Env JV JHeap := envOf { fresh := 100, iters := [.ofList [ofS "a", ofS "b"]] }

/-- A number (sec-annex-d-render-tiny). -/
def n (i : Int) : JV := .num (.fin i)

/-- The texts of the elements of the list of an each block over `v`, or the exception
    (sec-eachcollectiontolist). -/
def texts (v : JV) : Except String (List String) :=
  match (ctxOf oracle E).list v with
  | .ok xs => .ok (xs.map toS)
  | .error (.js e) => .error (toS e)
  | .error (.model m) => .error m

#guard texts (.arr 1 [n 3, .undef]) matches .ok ["3", "undefined"]
#guard texts (.proxy 2 (.arr 1 [n 3, n 4])) matches .ok ["3", "4"]
#guard texts (.arrOwn 1 [n 3, n 4] (some 0)) matches .ok ["3", "4"]
#guard texts (.proxy 2 (.arrOwn 1 [n 3] none)) matches .ok ["3"]
#guard texts (.plain 1 [(.name "length", .big 1)] none) matches .error "TypeError"
#guard texts .null matches .ok []
#guard texts .undef matches .ok []
#guard texts (.set 1 [n 1, n 2]) matches .ok ["1", "2"]
#guard texts (.map 1 [(n 1, ofS "x")]) matches .ok ["1,x"]
#guard texts (.plain 1 [(.name "length", n 5)] (some 0)) matches .ok ["a", "b"]
#guard texts (ofS "a😀") matches .ok ["a", "😀"]
#guard texts (.str [0xD83D, 0x61]) matches .ok ["\uFFFD", "a"]
#guard texts (.plain 1 [(.name "length", n 3), (.idx 0, ofS "p"), (.idx 2, ofS "q")] none) matches
  .ok ["p", "undefined", "q"]
#guard texts (.plain 1 [(.name "length", ofS "2"), (.idx 0, ofS "p")] none) matches
  .ok ["p", "undefined"]
#guard texts (.plain 1 [(.name "length", n (-1))] none) matches .ok []
#guard texts (.plain 1 [(.name "length", .num (.inf false))] none) matches .error "RangeError"
#guard texts (.fn 1 "f" 2) matches .ok ["undefined", "undefined"]
#guard texts (.plain 1 [(.idx 0, ofS "p")] none) matches .ok []
#guard texts (n 5) matches .ok []
#guard texts (.bool true) matches .ok []
#guard texts (.big 3) matches .ok []
#guard texts (.sym 3) matches .ok []

/-! ## The hypotheses can be satisfied -/

/-- `list_iterable` and `list_iterable_throw` apply: a plain object with an iterator, and one whose
    iterator throws after a value (each.collection.iterable). -/
example : isArray (.plain 1 [] (some 0)) = false ∧
    ∃ it, iteratorOf E.heap (.plain 1 [] (some 0)) = some it := ⟨rfl, _, rfl⟩
example : (JIter.ofList [n 1] (some (err "E"))).next 1 = .throw (err "E") ∧
    ∀ j, j < 1 → ((JIter.ofList [n 1] (some (err "E"))).next j).goesOn = true :=
  ⟨rfl, fun j hj => by obtain rfl : j = 0 := by omega
                       rfl⟩

/-- `list_arrayLike` applies to `{ length: 2, 1: 7 }` (each.collection.array-like). -/
example : (2 : Nat) ≤ maxLen ∧ ([(.name "length", .num (.fin (2 : Nat))), (.idx 1, n 7)] :
    List (PKey × JV)).lookup (.name "length") = some (.num (.fin (2 : Nat))) := ⟨by decide, rfl⟩

/-- `list_other` applies to a number and to an object without `length` (each.collection.other). -/
example : (ctxOf oracle E).list (n 5) = .ok [] := list_other E _ rfl rfl (.inl rfl)
example : (ctxOf oracle E).list (.plain 1 [(.idx 0, n 1)] none) = .ok [] :=
  list_other E _ rfl rfl (.inr ⟨rfl, rfl⟩)

/-- The iterator of an Array can differ from its elements, so `list_array_own` is not a consequence of
    the rule for iterables (each.collection.array). -/
example : ∃ it, iteratorOf E.heap (.arrOwn 1 [n 3] (some 0)) = some it ∧
    it.next 0 = .yield (ofS "a") ∧ (ctxOf oracle E).list (.arrOwn 1 [n 3] (some 0)) = .ok [n 3] :=
  ⟨_, rfl, rfl, list_array_own E 1 _ _ (by decide)⟩

/-- `list_arrayLike_throw` applies to `{ length: 1n }` (each.collection.array-like). -/
example : (ctxOf oracle E).list (.plain 1 [(.name "length", .big 1)] none) =
    .error (.js (.intr "TypeError")) := list_arrayLike_throw E rfl rfl rfl rfl

/-- The root scope of the blocks below: `xs` is the array `vs` (each.key.duplicate). -/
def scope (vs : List JV) : Scope JV := [("xs", .val (.arr 1 vs))]
/-- The scope of the item at position `i` of `{#each xs as x, i}` (sec-eachitemkey). -/
def itemS (vs : List JV) (i : Nat) : Scope JV :=
  ("x", .val (vs[i]?.getD .undef)) :: ("i", .val (.num (.fin (i : Nat)))) :: scope vs

theorem eval_xs (dev : Bool) (vs : List JV) :
    (modeCtx oracle E dev).eval (scope vs) (js "xs") = .ok (.arr 1 vs) := by
  cases dev <;> rfl

/-- The hypotheses `Elements` of the theorems about keys hold for `{#each xs as x, i (...)}` over an
    array, in both modes (sec-createeachblock). -/
theorem elements_ok (dev : Bool) (vs : List JV) (h : vs.length ≤ maxLen) :
    Elements (modeCtx oracle E dev) (scope vs) (js "xs") (some (pat "x")) (some "i") vs (itemS vs) where
  list := by
    simp only [eachListOf, eval_xs, bind, Except.bind, list_mode, list_array E 1 vs h]
  scope i x hx := by
    have : itemS vs i = ("x", .val x) :: ("i", .val (.num (.fin (i : Nat)))) :: scope vs := by
      simp [itemS, hx]
    rw [this]
    cases dev <;> rfl

/-- The key `(x)` of each item is its element, in production mode (each.key.duplicate). -/
theorem key_x (vs : List JV) (i : Nat) :
    (ctxOf oracle E).eval (itemS vs i) (js "x") = .ok (vs[i]?.getD .undef) := rfl

/-- In development mode, `(x)` is evaluated twice, with the same value (each.key.volatile). -/
theorem key_x_twice (vs : List JV) (i : Nat) :
    keyTwice oracle E (js "x") (itemS vs i) = .ok (vs[i]?.getD .undef, vs[i]?.getD .undef) := rfl

/-- `{#each xs as x, i (x)}` throws each_key_duplicate in production mode for `[NaN, 1, NaN]`, for
    every content (each.key.duplicate, each.key.equality). -/
theorem nan_nan_duplicate (P : Prog) (g : Nat)
    (callM : List Nat → Scope JV → List RNode → R JV (List (Inst JV))) (p : List Nat)
    (body fb : List RNode) :
    mNode P (ctxOf oracle E) g callM p (scope [.num .nan, n 1, .num .nan])
      (.each (js "xs") (some (pat "x")) (some "i") (some (js "x")) body fb) =
      .error (.js (.intr "each_key_duplicate")) :=
  ((each_key_duplicate P (ctxOf oracle E) g callM (fun _ _ _ _ => .error (.model "")) p _ _ _ _
    body fb [] [] false _ _ (elements_ok false [.num .nan, n 1, .num .nan] (by decide))
    (fun i _ => key_x _ i)).1 ⟨0, 2, by omega, by decide, rfl⟩).1

/-- `{#each xs as x, i (x)}` throws each_key_volatile in development mode for `[1, 1, NaN]`, although
    the first two keys are duplicates and `NaN` is a usable key in production mode
    (each.key.volatile). -/
theorem nan_volatile (P : Prog) (g : Nat)
    (callM : List Nat → Scope JV → List RNode → R JV (List (Inst JV))) (p : List Nat)
    (body fb : List RNode) :
    mNode P (devCtx oracle E) g callM p (scope [n 1, n 1, .num .nan])
      (.each (js "xs") (some (pat "x")) (some "i") (some (markKey (js "x"))) body fb) =
      .error (.js (.intr "each_key_volatile")) :=
  ((each_key_dev oracle E P g callM (fun _ _ _ _ => .error (.model "")) p _ _ _ _
    body fb [] [] false _ _ _ (elements_ok true [n 1, n 1, .num .nan] (by decide))
    (fun i _ => key_x_twice _ i)).1 ⟨2, by decide, rfl⟩).1

/-- A key expression that creates an object, or that calls a function with a counter, is volatile for
    every element (each.key.volatile). -/
theorem object_volatile (vs : List JV) (i : Nat) :
    ∃ a b, keyTwice oracle E (js "[x]") (itemS vs i) = .ok (a, b) ∧ strictEq a b = false :=
  ⟨_, _, rfl, rfl⟩
theorem tick_volatile (vs : List JV) (i : Nat) :
    ∃ a b, keyTwice oracle E (js "tick()") (itemS vs i) = .ok (a, b) ∧ strictEq a b = false :=
  ⟨_, _, rfl, rfl⟩

/-- The hypotheses of `index_key_unkeyed` hold for `{#each xs as x, i (i)}`
    (each.keyed-determination). -/
theorem key_index (vs : List JV) (i : Nat) :
    (ctxOf oracle E).eval (itemS vs i) (js "i") = .ok ((ctxOf oracle E).index i) := rfl

/- Which blocks are keyed (each.keyed-determination): the index, also in parentheses, is no key. -/
#guard !isKeyed tinyName (some (js "i")) (some "i")
#guard !isKeyed tinyName (some (js "((i))")) (some "i")
#guard !isKeyed tinyName none (some "i")
#guard isKeyed tinyName (some (js "i")) none
#guard isKeyed tinyName (some (js "i + 0")) (some "i")
#guard isKeyed tinyName (some (js "i")) (some "j")
#guard isKeyed tinyName (some (js "x.i")) (some "i")

/-- A parser that answers for `(i as number)`: parentheses around a TypeScript wrapper around `i`
    (sec-typescript-erasure). -/
def S : JsSyntax where
  external _ _ _ _ := none
  shape e := match e.text with
    | "(i as number)" => .paren (js "i as number")
    | "i as number" => .tsWrapper (js "i")
    | "i" => .identifier "i"
    | _ => .other
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []
#guard !isKeyed (shapeName S 64) (some (js "(i as number)")) (some "i")
#guard isKeyed (shapeName S 64) (some (js "(i as number)")) (some "j")
#guard isKeyed (shapeName S 64) (some (js "[i]")) (some "i")
example : IsRef S (js "(i as number)") "i" := .paren rfl (.tsWrapper rfl (.ident rfl))

end SvelteRender.Pkg09ControlFlow05.Examples
