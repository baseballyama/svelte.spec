/-
  Annex D.6 (SvelteRender), package 02-markup-08: programs that satisfy the hypotheses of the theorems,
  checked by the kernel.
-/
import SvelteRender.Pkg02Markup08Throws
import SvelteRender.Pkg02Markup08Elements
import SvelteRender.Pkg02Markup08Comments
import SvelteRender.Pkg02Markup08Text
import SvelteRender.ReactiveExamples

namespace SvelteRender.Pkg02Markup08.Examples

open SvelteCore SvelteRender.Lower SvelteRender.Unify

/-- Values are Strings; an expression is a name of the scope, or `throw`, which throws the value `boom`. -/
def C : RCtx String where
  eval sc e := match sc.lookup e.text with
    | some (.val v) => .ok v
    | _ => if e.text = "throw" then .error (.js "boom") else .ok e.text
  text s := .ok s
  truthy s := s != ""
  nullish _ := false
  string? s := some s
  list _ := .ok []
  bind _ _ _ := .ok []
  bindParams _ _ _ := .ok []
  sameValueZero a b := a == b
  strictEq a b := a == b
  isUndefined _ := false
  classOf _ s := .ok (some s)
  awaitState s := .ok (.value s)
  index _ := "0"
  ofString s := s
  true_ := "true"
  undefined := "undefined"
  duplicateKey := "each_key_duplicate"
  reset := "reset"

def sp : Span := ⟨0, 0⟩
def js (t : String) : Js := { kind := .expression, span := sp, text := t }
def tx (t : String) : Node := .text ⟨t, t, sp⟩
def ex (t : String) : Node := .expressionTag ⟨js t, sp⟩
def el (name : String) (as : List AttrItem) (cs : List Node) : Node :=
  .element { form := .regular, name := name, nameSpan := sp, attributes := as, children := cs, ending := .endTag, span := sp }
def isA (v : String) : AttrItem :=
  .attribute { name := "is", nameSpan := sp, value := .chunks .double [.text v v sp], span := sp }

mutual
/-- A short text of a DOM node. -/
def show1 : DomNode String → List String
  | .text _ s => ["t:" ++ s]
  | .raw _ s => ["raw:" ++ s]
  | .comment _ s => ["c:" ++ s]
  | .elem _ _ t is d cs ts => ["<" ++ t, "is=" ++ is.getD "none"] ++ d.attrs.map (·.1) ++ showL cs ++ ["contents"] ++
      showL ts ++ [">"]
def showL : List (DomNode String) → List String
  | [] => []
  | x :: xs => show1 x ++ showL xs
end

/-- Every kind of node that the theorems of the package are about. -/
def tmpl : List Node :=
  [tx "a", ex "x", .comment ⟨"note", sp⟩, el "dIV" [isA "x-y"] [tx "b"],
    el "noscript" [isA "z"] [tx "n"], el "command" [] [], el "script" [] [tx " 1 < 2 "],
    el "template" [] [el "p" [] []]]

def cfg (pc : Bool) : Cfg := { preserveComments := pc, server := false, spread := fun _ => none }

/-- The DOM of the first instance of a component. -/
def first (pc : Bool) (ns : List Node) : Option (List String) :=
  match progOf (cfg pc) (fun _ => none) [("Main", [], ns)] with
  | .error _ => none
  | .ok P => match P.comp "Main" with
    | none => none
    | some d => match mount P C 0 9 [] [("x", .val "<i>")] d.body with
      | .ok is => some (showL (domL is))
      | .error _ => none

/-- **The hypotheses of the lowering and mount theorems hold together** (`mount_order`, `text_node`,
    `element_create`, `element_is`, `element_noscript`, `element_script`, `element_template`,
    `command_following`, `run_is_text`): this component is lowered and mounted. With `preserveComments` the
    comment is a node. -/
example : first true tmpl = some ["t:a<i>", "c:note", "<div", "is=x-y", "is", "t:b", "contents", ">",
    "<noscript", "is=none", "contents", ">", "<command", "is=none", "contents", ">",
    "<script", "is=none", "t: 1 < 2 ", "contents", ">",
    "<template", "is=none", "contents", "<p", "is=none", "contents", ">", ">"] := by decide +kernel

/-- The hypotheses of `comments_removed` hold: without `preserveComments` the comment is no node, and the texts
    around it are neighbours. -/
example : first false [tx "a ", .comment ⟨"note", sp⟩, tx " b"] = some ["t:a b"] := by decide +kernel

/-- Without the hypothesis of `comments_removed` the DOM has a comment. -/
example : first true [tx "a ", .comment ⟨"note", sp⟩, tx " b"] = some ["t:a ", "c:note", "t: b"] := by decide +kernel

/-! ## Exceptions -/

/-- `{x}{throw}` -/
def bad : List TPart := [.expr (js "x"), .expr (js "throw")]

theorem bad_throws : RunThrows C [("x", .val "1")] bad "boom" :=
  ⟨[.expr (js "x")], js "throw", [], "1", rfl, rfl, rfl⟩

def P1 : Prog := { snippets := [(7, { params := js "e", body := [.text [.text "failed"]], group := [] })], comps := [] }

/-- The hypotheses of `raises_mount` hold for a run inside an element after a text. -/
example : mount P1 C 0 5 [] [("x", .val "1")] [.text [.text "a"], .element .html "p" [] [.text bad]] =
    .error (.js "boom") :=
  raises_mount (s := [("x", .val "1")]) rfl (.there (x := .text (0, [0]) "a") rfl
    (.here (.element (d := ⟨[], none, none, []⟩) (s := [("x", .val "1")]) rfl rfl (.here (.text bad_throws)))))

/-- The hypotheses of `boundary_mount` hold: the boundary shows its `failed` snippet. -/
example : ∃ c, mNode P1 C 0 (mount P1 C 0 4) [] [("x", .val "1")] (.boundary (some 7) [.text bad]) =
    .ok (.boundary (some "boom") c) :=
  ⟨[.text (0, [0, 1]) "failed"], by
    rw [boundary_mount (s := [("x", .val "1")]) (w := "boom") rfl (.here (.text bad_throws)) rfl]; rfl⟩

/-- The hypotheses of `raises_update` hold: the run throws after a state change. -/
example : update P1 C 1 5 [] [("x", .val "throw")] [.text [.expr (js "throw")]] [.text (0, [0]) "1"] =
    .error (.js "boom") :=
  raises_update (s := [("x", .val "throw")]) rfl (.here (.text ⟨[], js "throw", [], "", rfl, rfl, rfl⟩))

/-- `{#each []}…{:else}{x}{throw}{/each}`: the hypotheses of `Raises.fallback` hold. -/
example : mount P1 C 0 5 [] [("x", .val "1")] [.each (js "x") none none none [] [.text bad]] =
    .error (.js "boom") :=
  raises_mount (s := [("x", .val "1")]) rfl (.here (.fallback (v := "1") (s := [("x", .val "1")]) rfl rfl rfl
    (.here (.text bad_throws))))

/-- A program whose `failed` snippet throws as well. -/
def P2 : Prog := { snippets := [(7, { params := none, body := [.text bad], group := [] })], comps := [] }

/-- The hypotheses of `Raises.failed` hold: an exception of the `failed` snippet propagates from the boundary. -/
example : mount P2 C 0 5 [] [("x", .val "1")] [.boundary (some 7) [.text bad]] = .error (.js "boom") :=
  raises_mount (s := [("x", .val "1")]) rfl (.here (.failed (d := ⟨none, [.text bad], []⟩) (w0 := "boom")
    (s := [("x", .val "1")]) (s1 := [("x", .val "1")]) (s2 := [("x", .val "1")]) rfl (.here (.text bad_throws)) rfl
    rfl rfl (.here (.text bad_throws))))

/-- The hypotheses of `URaises.dynamicChange` hold: the tag goes from `a` to `b`, and the new content throws. -/
example : update P1 C 1 5 [] [("x", .val "b")] [.dynamic .html (js "x") [] [.text [.expr (js "throw")]]]
    [.dyn (some "a") [.elem (0, [0, 0]) .html "a" ⟨[], none, none, []⟩ [.text (0, [0, 0, 0]) "1"]]] =
    .error (.js "boom") :=
  raises_update (s := [("x", .val "b")]) rfl (.here (.dynamicChange (v := "b") (t := "b") (d := ⟨[], none, none, []⟩)
    (s := [("x", .val "b")]) rfl rfl rfl (by decide) rfl rfl (.here (.text ⟨[], js "throw", [], "", rfl, rfl, rfl⟩))))

/-- An element named `sCRIPT` is not a raw text element: its content is a fragment. -/
example : first false [el "sCRIPT" [] [ex "x"]] =
    some ["<script", "is=none", "t:<i>", "contents", ">"] := by decide +kernel

/-! ## The effect of a run -/

open SvelteRender.ReactiveExamples (G readA acyclic std)
open SvelteReactivity (Reachable flush St trueVal)

/-- **The hypotheses of `run_effect` hold** for the run `{a}` of the graph of `ReactiveExamples.lean`, for the
    flush of the mount and every later one that ends: the effect 0 is the effect of the run. -/
example {st st' : St Nat} (hr : Reachable G st) (n : Nat) (hf : flush G n st = .ok st') (hs : served st' 0 = true) :
    (runRd ReactiveExamples.C.text (fun _ => readA) [.expr (js "a")]).eval (SvelteReactivity.oracle (st'.effDeps 0)) =
      textRun (withEval ReactiveExamples.C fun _ _ => readA.eval (trueVal G st'.src)) [] [.expr (js "a")] :=
  run_effect acyclic std _ _ [] _ hr n hf (by decide) rfl hs

/-- The effect is served after the flush of the mount, and the flush after a write runs it again. -/
example : (match flush G 4 (SvelteReactivity.init G (fun _ => 3)) with
    | .ok st => (served st 0, st.log, match flush G 4 (SvelteReactivity.set G st 0 5) with
      | .ok st' => (served st' 0, st'.log)
      | _ => (false, []))
    | _ => (false, [], false, [])) = (true, [0], true, [0, 0]) := by decide +kernel

/-- **The hypotheses of `run_again` hold**: the effect reads the source 0, the write changes its value, and the
    effect is served after both flushes; the log has the second run. -/
example : (match flush G 4 (SvelteReactivity.init G (fun _ => 3)) with
    | .ok st => match flush G 4 (writes G st [(0, 5)]) with
      | .ok st' => (served st 0, served st' 0, (st.effDeps 0).map (fun d => (d.sig, d.val)), st'.src.val 0, st.log, st'.log)
      | _ => (false, false, [], 0, [], [])
    | _ => (false, false, [], 0, [], [])) = (true, true, [(.src 0, 3)], 5, [0], [0, 0]) := by decide +kernel

/-- `run_static` has a graph: one render effect whose run has no reactive value. -/
def G0 : SvelteReactivity.Graph Nat where
  fn := fun _ => .pure 0
  eff := fun _ => (runRd ReactiveExamples.C.text (fun _ => .pure (.ok 1)) [.text "a", .expr (js "k")]).toEff
  nEff := 1
  kind := fun _ => .render

example : G0.Acyclic ∧ G0.Std ∧ G0.eff 0 = .done :=
  ⟨fun _ => trivial, ⟨rfl, fun _ _ _ h _ _ => by simpa [SvelteReactivity.Graph.derEquals, G0] using h⟩,
    runRd_static _ _ _ (fun _ _ => ⟨_, rfl⟩)⟩

end SvelteRender.Pkg02Markup08.Examples
