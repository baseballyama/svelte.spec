/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-08: the hypotheses of the theorems can be met,
  and their conclusions are not empty. The values are those of the executable (`Cmd.tinyT`).
-/
import SvelteSSR.Pkg09ControlFlow08Command
import SvelteSSR.Pkg09ControlFlow08Lower

namespace SvelteSSR.Pkg09ControlFlow08.Examples

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Cmd

set_option autoImplicit false

def js (s : String) : Js := { kind := .expression, span := default, text := s }
def pat (s : String) : Js := { kind := .pattern, span := default, text := s }

/-- A thenable whose `then` calls nothing, one that calls its second argument, one that calls its
    first, one that throws. -/
def T : TCtx TV := Cmd.tinyT [[], [.callSecond], [.callFirst], [.throws (.str "x")]]

def noProg : Prog := { snippets := [], comps := [] }

def vars : Scope TV :=
  [("zero", .val (.num 0)), ("one", .val (.num 1)), ("nul", .val .null), ("p", .val (.host 0)),
    ("q", .val (.host 1)), ("r", .val (.host 2))]

/-- The log (without start tags) and the texts of a render. -/
def look (ns : List RNode) (sc : Scope TV) : List String × Option (List String) :=
  let r := lRender (L := Unit) noProg T modelMarkers 9 sc ns
  (r.1.filterMap fun
      | .eval e => some e.text
      | .callThen _ .null .noop => some "then(null, noop)"
      | _ => none,
    match r.2 with
    | .ok out => some ((textsL out).map String.ofList)
    | .error _ => none)

def txt (s : String) : RNode := .text [.expr (js s)]

/-- if.server: falsy tests, a truthy one, and tests that are not evaluated. -/
def chain : List RNode :=
  chainOf [(js "zero", [txt "1"]), (js "nul", [txt "2"]), (js "one", [txt "3"]), (js "nul.x", [txt "4"])]
    [txt "5"]

#guard look chain vars = (["zero", "nul", "one", "3"], some ["3"])
#guard look (chainOf [(js "zero", [txt "1"]), (js "nul", [txt "2"])] [txt "5"]) vars =
  (["zero", "nul", "5"], some ["5"])
#guard look (chainOf [(js "zero", [txt "1"]), (js "nul.x", [txt "2"])] [txt "5"]) vars =
  (["zero", "nul.x"], none)

/-- each.server.key, key.server.no-evaluation: keys that would throw. -/
def keyed (k : String) : List RNode :=
  [.key (js k) [.each (js "[1, 1]") (some (pat "x")) none (some (js k)) [txt "x"] []]]

#guard look (keyed "nul.x") vars = (["[1, 1]", "x", "x"], some ["1", "1"])

/-- The hypothesis of `server_ignores_keys` for these two templates. -/
example : noKeysL (keyed "nul.x") = noKeysL (keyed "one") := rfl

/-- The hypotheses of the theorems on await blocks: a thenable that is quiet, a value that is not. -/
example : T.isThenable (.host 1) = true ∧ runThen T .null .noop (T.thenBody (.host 1)) = .ok () ∧
    T.isThenable (.num 5) = false ∧ T.thenBody (.host 2) = List.replicate 0 .callSecond ++ .callFirst :: [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Quiet` holds when no thenable calls its first argument or throws. -/
example : Quiet (Cmd.tinyT [[], [.callSecond], [.callSecond, .callSecond]]) := by
  intro v hv
  cases v with
  | host n =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => simp [Cmd.tinyT] at hv; omega
  | _ => simp [Cmd.tinyT] at hv

def awaits (e : String) : List RNode :=
  [.await (js e) [txt "'pending'"] (some (pat "v")) [txt "v"] (some (pat "e")) [txt "'catch'"] true]

#guard look (awaits "q") vars = (["q", "then(null, noop)", "'pending'"], some ["pending"])
#guard look (awaits "one") vars = (["one", "v"], some ["1"])
#guard look (awaits "r") vars = (["r", "then(null, noop)"], none)

/-- The exceptions of `await_server_expr_throws` and `await_server_pattern_throws`. -/
def objAwait (e : String) : List RNode :=
  [.await (js e) [txt "'pending'"] (some (pat "{ x }")) [txt "x"] none [] false]

#guard look (objAwait "nul.x") vars = (["nul.x"], none)
#guard look (objAwait "nul") vars = (["nul"], none)
#guard look (objAwait "({ x: 5 })") vars = (["({ x: 5 })", "x"], some ["5"])

/-- A source if block without an else fragment and source await blocks without a pending fragment and
    without a then clause: the hypotheses of `if_block_server`, `await_block_pending_none` and
    `await_block_value_none`. -/
def srcTag (s : String) : Node := .expressionTag { expr := js s, span := default }

def srcIf : IfBlock :=
  { branches := [{ test := js "zero", body := [srcTag "1"], span := default },
      { test := js "nul", body := [srcTag "2"], span := default }],
    alternate := none, span := default }

def srcAwait (th : Option AwaitClause) (ca : Option AwaitClause) : AwaitBlock :=
  { expression := js "q", pending := none, thenClause := th, catchClause := ca, span := default }

/-- The log and the texts of a source node, lowered. -/
def lookSrc (n : Node) (sc : Scope TV) : Option (List String × Option (List String)) :=
  match SvelteRender.Lower.lowerNode [] (fun _ => none) 50 .html false n {} with
  | .ok (r, _) => some (look r sc)
  | .error _ => none

def clauseV (p : String) : AwaitClause :=
  { pattern := some (pat p), body := [srcTag p], inOpeningTag := true, span := default }

#guard lookSrc (.ifBlock srcIf) vars = some (["zero", "nul"], some [])
#guard lookSrc (.ifBlock srcIf) (("nul", .val (.num 1)) :: vars) = some (["zero", "nul", "2"], some ["2"])
#guard lookSrc (.awaitBlock (srcAwait (some (clauseV "v")) none)) vars =
  some (["q", "then(null, noop)"], some [])
#guard lookSrc (.awaitBlock (srcAwait none (some (clauseV "e")))) (("q", .val (.num 1)) :: vars) =
  some (["q"], some [])

/-- `Unhandled` is not empty: without the second argument, or without the call, a rejection is
    unhandled (await.server.rejection). -/
example (l : List (Ev TV)) (h : l = [.awaited (.host 0), .callThen (.host 0) .null .null]) :
    Unhandled T (fun _ => .rejected .null) l (.host 0) := by
  subst h
  exact Or.inr ⟨.null, .null, .null, List.mem_cons_self .., rfl⟩

example : Unhandled T (fun _ => .rejected .null) [.awaited (.host 0)] (.host 0) :=
  Or.inl ⟨⟨_, rfl⟩, fun _ _ h => by simp [callsOf] at h⟩

/-- each.hydrate.count: the hypotheses of `each_hydrate_count` for items with a text, an attribute and
    a branch that depends on the item. -/
def items : RNode :=
  .each (js "xs") (some (pat "x")) none (some (js "x"))
    [.element .html "li" [.attr "title" (.expr (js "'t' + x"))]
      [txt "x", .ifb (js "x > 1") [.element .html "b" [] [txt "x"]] [txt "'small'"]]] [txt "'none'"]

#guard neat items && still items

theorem noProg_neat : Neat noProg := Cmd.neatB_sound _ rfl
theorem noProg_still : Still noProg := Cmd.stillB_sound _ rfl

/-- The hydration of the server output for `server` with the list `client`: whether it succeeds, and
    the texts. -/
def count (server client : List Int) : Option (List String × List String) :=
  let sc (l : List Int) : Scope TV := [("xs", .val (.arr (l.map .num)))]
  match mNode noProg T.srv 0 (mount noProg T.srv 0 9) [] (sc client) items,
      sNode (L := Lis TV) noProg T.toSCtx modelMarkers (sRender noProg T.toSCtx modelMarkers 9)
        (sc server) items with
  | .ok x, .ok out => match claimNode modelMarkers x (dStripL out) with
    | .ok (o, [], _) => some ((textsL (stripList o)).map String.ofList,
        (textsL (dStripL (domOfL (Inst.view x)))).map String.ofList)
    | _ => none
  | _, _ => none

#guard count [1, 2, 3] [5] = some (["5", "5"], ["5", "5"])
#guard count [3] [1, 4] = some (["1", "small", "4", "4"], ["1", "small", "4", "4"])
#guard count [1, 2] [2, 1] = some (["2", "2", "1", "small"], ["2", "2", "1", "small"])

/-- `Like` is not the whole relation: a missing item and a different text are excluded. -/
example : ¬ Like [.text ['a']] ([.text ['a'], .text ['b']] : List (DNode Unit)) :=
  fun h => by have := h.texts_eq; simp [textsL, texts] at this

example : ¬ Like [.text ['a']] ([.text ['b']] : List (DNode Unit)) :=
  fun h => by have := h.texts_eq; simp [textsL, texts] at this

end SvelteSSR.Pkg09ControlFlow08.Examples
