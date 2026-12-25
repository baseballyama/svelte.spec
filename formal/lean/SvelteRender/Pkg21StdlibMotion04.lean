/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-04 (sec-transition-slide,
  sec-transition-draw): what the clauses say about `slide` and `draw`, and the run-time state of the
  warning of `slide`.

  The functions themselves are `slideFn` and `drawFn` of Pkg21StdlibMotion03Source.lean, the parsed
  source of the reference; `exec` of Pkg21StdlibMotion03.lean gives their results. This module adds

  - `slideDecls`, `drawDecls` and `drawLength`: the clauses (`drawDuration` is in
    Pkg21StdlibMotion03Proofs.lean);
  - `execD`: `exec` with the statement of the runtime warning, which reads and changes the state
    `Rt` (the flag `slide_warning`, the microtask queue, and the warnings emitted so far);
  - `Ev`, `step`, `runs`: a program as any sequence of calls and microtasks.
-/
import SvelteRender.Pkg21StdlibMotion03Proofs

namespace SvelteRender
namespace Pkg21StdlibMotion04

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03

/-! ### The declarations of `slide` -/

/-- The characters of the attribute of `CSSStyleDeclaration` for a property: a letter after `-` is in upper
    case. (CSSOM, "CSS property to IDL attribute"; sec-stdlib-motion-conventions) -/
def camel : List Char → List Char
  | '-' :: c :: r => c.toUpper :: camel r
  | c :: r => c :: camel r
  | [] => []

/-- The name by which the source reads the computed value of a property, such as `paddingTop` for
    `padding-top`. (sec-stdlib-motion-conventions) -/
def idlName (p : String) : String := String.ofList (camel p.toList)

/-- *v(p)*: ParseFloat of the computed value of a property. (sec-transition-slide) -/
def dimension (W : World) (n : Nat) (p : String) : Dbl := parseFloat (W.style n (idlName p)).toList

/-- The properties of `slide` with the axis `"y"`. (lib.transition.slide.css) -/
def yProps : List String :=
  ["height", "padding-top", "padding-bottom", "margin-top", "margin-bottom", "border-top-width", "border-bottom-width"]

/-- The properties of `slide` with another axis. (lib.transition.slide.axis-x) -/
def xProps : List String :=
  ["width", "padding-left", "padding-right", "margin-left", "margin-right", "border-left-width", "border-right-width"]

/-- The declaration of one property, `p: t * v(p)px`, or none if *v(p)* is NaN.
    (sec-transition-slide, step 3; lib.transition.slide.unresolved) -/
def dimDecl (W : World) (n : Nat) (t : Dbl) (p : String) : List Decl :=
  if dimension W n p = .nan then [] else [(p, [.num (t.mul (dimension W n p)), .text "px"])]

/-- The declarations of `slide` for a list of properties and the name of the last declaration.
    (sec-transition-slide) -/
def slideDecls (J : Js) (W : World) (n : Nat) (props : List String) (last : String) (t : Dbl) : List Decl :=
  ("overflow", [.text "hidden"]) ::
  ("opacity", [.num ((minD (t.mul (.num 20)) (.num 1)).mul (opacityOf J W n))]) ::
  (props.flatMap (dimDecl W n t) ++ [(last, [.text "0"])])

/-- A text starts with a number, as ParseFloat reads it: after white space and an optional sign there
    is a digit, a point and a digit, or `Infinity`. (lib.transition.slide.unresolved) -/
def StartsWithNumber (s : String) : Prop :=
  ∃ w sg r, s.toList = w ++ sg ++ r ∧ (∀ c ∈ w, isWs c = true) ∧ (sg = [] ∨ sg = ['-'] ∨ sg = ['+']) ∧
    ((∃ d r', r = d :: r' ∧ isDig d = true) ∨ (∃ d r', r = '.' :: d :: r' ∧ isDig d = true) ∨
      ∃ r', r = "Infinity".toList ++ r')

/-! ### The length, the duration and the declarations of `draw` -/

/-- DrawLength (sec-transition-draw; lib.transition.draw.length): the length of the node, plus parseInt of its
    computed stroke width unless the computed `stroke-linecap` is `butt`. -/
def drawLength (J : Js) (W : World) (n : Nat) : Dbl :=
  if W.style n (idlName "stroke-linecap") = "butt" then W.length n
  else (W.length n).add (J.parseInt (W.style n (idlName "stroke-width")))

/-- The declarations of `draw`. (sec-transition-draw; lib.transition.draw.css) -/
def drawDecls (len u : Dbl) : List Decl :=
  [("stroke-dasharray", [.num len]), ("stroke-dashoffset", [.num (u.mul len)])]

/-- What ECMA-262 says about `parseInt` of a text that starts with a decimal integer of at most 20
    digits (with more digits the result is approximated): the digits up to the first other character, which
    is not the `x` of a hexadecimal integer. `execJs` satisfies it (Pkg21StdlibMotion04Examples.lean).
    (lib.transition.draw.length) -/
def ParsesInt (J : Js) : Prop :=
  ∀ ip rest : List Char, ip ≠ [] → ip.length ≤ 20 → (∀ c ∈ ip, isDig c = true) →
    (∀ c, rest.head? = some c → isDig c = false ∧ c ≠ 'x' ∧ c ≠ 'X') →
    J.parseInt (String.ofList (ip ++ rest)) = SvelteStdlib.Pkg21StdlibMotion01.toDbl false (natOf ip)

/-- The declarations of the clause by function name, for the subcommand `slide-draw`.
    (sec-transition-slide, sec-transition-draw) -/
def specDecls (J : Js) (W : World) (f : String) (n : Nat) (g : String → Val) (t u : Dbl) : Option (List Decl) :=
  match f with
  | "slide" => some (if eff "slide" g "axis" = .str "y" then slideDecls J W n yProps "min-height" t
      else slideDecls J W n xProps "min-width" t)
  | "draw" => some (drawDecls (drawLength J W n) u)
  | _ => none

/-! ### The runtime warning of `slide` -/

/-- A microtask: the one that sets `slide_warning` to `false`, or one of the program.
    (lib.transition.slide.warning-once) -/
inductive Job where
  | reset
  | user
deriving DecidableEq, Repr

/-- The state outside of a call: the variable `slide_warning` of the module, the microtask queue, and
    the codes of the runtime warnings emitted so far. (sec-transition-slide-warning) -/
structure Rt where
  flag : Bool := false
  queue : List Job := []
  emitted : List String := []
deriving DecidableEq, Repr

/-- The alternatives of `/(contents|inline|table)/`. (lib.transition.slide.warning) -/
def displayWords : List String := ["contents", "inline", "table"]

/-- `RegExp.prototype.test` for an alternation of words: at some position one of them matches.
    (lib.transition.slide.warning) -/
def search (ws : List String) : List Char → Bool
  | [] => ws.any fun w => w.toList.isPrefixOf []
  | c :: cs => (ws.any fun w => w.toList.isPrefixOf (c :: cs)) || search ws cs

/-- The statement of `slide` in the source:
    `if (DEV && !slide_warning && /(contents|inline|table)/.test(style.display)) { slide_warning = true;
    Promise.resolve().then(() => (slide_warning = false)); w.transition_slide_display(style.display); }`.
    (sec-transition-slide-warning) -/
def warnStmt (J : Js) (W : World) (dev : Bool) (s : Env) (r : Rt) : Rt :=
  if dev && !r.flag && search displayWords (toStr J (member W (s.get "style") "display")).toList then
    { flag := true, queue := r.queue ++ [.reset], emitted := r.emitted ++ ["transition_slide_display"] }
  else r

/-- The execution of a body with its effects on the state: `exec`, except that `warnDisplay` is
    `warnStmt`. (sec-transition-slide-warning) -/
def execD (J : Js) (W : World) (dev : Bool) : Bl → Env → Rt → (Env × Option Config) × Rt
  | .done, s, r => ((s, none), r)
  | .let_ x e k, s, r => execD J W dev k ((x, e.eval J W s) :: s) r
  | .split x y e k, s, r =>
    let v := splitCssUnit (e.eval J W s)
    execD J W dev k ((y, .str v.2) :: (x, v.1) :: s) r
  | .set x e k, s, r => execD J W dev k ((x, e.eval J W s) :: s) r
  | .ifs c a b k, s, r =>
    match (if toBool (c.eval J W s) then execD J W dev a s r else execD J W dev b s r) with
    | ((s', some v), r') => ((s', some v), r')
    | ((s', none), r') => execD J W dev k s' r'
  | .warnDisplay k, s, r => execD J W dev k s (warnStmt J W dev s r)
  | .ret ps, s, r => ((s, some (mkConfig J W ps s)), r)

/-- A call of an exported transition function in a state: the configuration, and the state after the
    call. (sec-transition-common, sec-transition-slide-warning) -/
def transitionD (J : Js) (W : World) (dev : Bool) (f : String) (n : Nat) (a : Arg) (r : Rt) : Option Config × Rt :=
  match reference f, a with
  | some fn, .undef => let v := execD J W dev fn.body (bindParams J W (fun _ => .undef) fn.params [("node", .node n)]) r; (v.1.2, v.2)
  | some fn, .obj g => let v := execD J W dev fn.body (bindParams J W g fn.params [("node", .node n)]) r; (v.1.2, v.2)
  | _, _ => (none, r)

/-- One step of a program (lib.transition.slide.warning-once): a call of a function of the module in the world of
    now, a microtask that the program queues, or the run of the oldest microtask. What a microtask of the
    program does is the list of the steps after its `job`. -/
inductive Ev where
  | call (W : World) (f : String) (n : Nat) (a : Arg)
  | queue
  | job

/-- The effect of a step on the state. (sec-transition-slide-warning) -/
def step (J : Js) (dev : Bool) (r : Rt) : Ev → Rt
  | .call W f n a => (transitionD J W dev f n a r).2
  | .queue => { r with queue := r.queue ++ [.user] }
  | .job => match r.queue with
    | [] => r
    | .reset :: q => { r with flag := false, queue := q }
    | .user :: q => { r with queue := q }

/-- The state after a sequence of steps. (sec-transition-slide-warning) -/
def runs (J : Js) (dev : Bool) (r : Rt) (es : List Ev) : Rt := es.foldl (step J dev) r

/-- The state after a sequence of steps from the start of the program. A microtask checkpoint is
    over when the queue is empty. (sec-transition-slide-warning) -/
def after (J : Js) (dev : Bool) (es : List Ev) : Rt := runs J dev {} es

/-- A microtask checkpoint whose microtasks queue no others: as many steps `job` as there are
    microtasks. (sec-transition-slide-warning) -/
def checkpoint (r : Rt) : List Ev := List.replicate r.queue.length .job

/-- The computed `display` of a node contains `contents`, `inline` or `table`.
    (lib.transition.slide.warning) -/
def Warns (W : World) (n : Nat) : Prop :=
  ∃ w ∈ ["contents", "inline", "table"], ∃ a b, W.style n "display" = a ++ w ++ b

/-- A step emits the runtime warning of `slide`, once. (lib.transition.slide.warning) -/
def Emits (J : Js) (dev : Bool) (r : Rt) (e : Ev) : Prop :=
  (step J dev r e).emitted = r.emitted ++ ["transition_slide_display"]

/-- A step emits no runtime warning. (lib.transition.slide.warning) -/
def Silent (J : Js) (dev : Bool) (r : Rt) (e : Ev) : Prop := (step J dev r e).emitted = r.emitted

end Pkg21StdlibMotion04
end SvelteRender
