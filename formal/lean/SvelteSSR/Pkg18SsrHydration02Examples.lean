/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the hypotheses of the theorems of the package are
  satisfiable, and their conclusions are not trivial (evaluated at build time).
-/
import SvelteSSR.Pkg18SsrHydration02HeadOrder
import SvelteSSR.Pkg18SsrHydration02Command

namespace SvelteSSR.Pkg18SsrHydration02.Ex

/-- The configuration of the examples, with a `transformError` that returns what it gets. -/
def cfg (m : Api.Mode) : Cfg := { Z := Cmd.ser, tf := some .ok, mode := m, asyncMode := true }

/-- A fragment. -/
def fr : List Node → Frag
  | [] => .nil
  | n :: ns => .cons n (fr ns)

/-- A text. -/
def s (x : String) : Expr := .lit (.str x)

/-- How a computation ended, for the comparison: the exception, if any. -/
def exn {α : Type} : Except Err α × St → Option Err
  | (.error e, _) => some e
  | _ => none

/-- A child with a callback that throws and `getContext`, and an entry of its own. -/
def child : Comp := .mk [⟨"p", none, false⟩] [.setCtx "own" (.var 0), .onDestroy (.fail (s "d1")), .onDestroy (.fail (s "d2"))]
  (fr [.el "b" [] (fr [.text (.ctx "k"), .text (.ctx "own")])]) none

/-- A root that adds an entry, with a boundary that handles an exception, and an exception at the end when
    its prop `x` is truthy. -/
def root : Comp := .mk [⟨"x", none, false⟩] [.setCtx "own" (s "R"), .onDestroy .aborted]
  (fr [.comp [.prop "p" (s "P")] child, .boundaryF (fr [.text (.fail (s "in"))]) (fr [.text (.var 1)]),
    .ifc (.br (.var 0) (fr [.text (.fail (s "out"))]) (.els (fr [.text (.log "else" (s "ok"))])))]) none

/-- A world with a `context` option and variables of an earlier instance. -/
def world : World := { mods := [.str "m"], cells := [.str "old"], context := [("k", .str "K")] }

/-- The options: the prop `x` and the `context` option. -/
def opts (x : Bool) : Opts := { props := [("x", .bool x)], context := true }

/-- An unhandled exception, after one that a boundary handled (`read_throws`, `await_rejects`). -/
example : (content (cfg .sync) (opts true) root world).1 ≠ .error .fuel ∧
    Unhandled (.str "out") (content (cfg .sync) (opts true) root world).2.trace := by
  have h : exn (content (cfg .sync) (opts true) root world) = some (.user (.str "out")) := by decide +kernel
  have h' : (content (cfg .sync) (opts true) root world).1 = .error (.user (.str "out")) := by
    revert h
    rcases content (cfg .sync) (opts true) root world with ⟨_ | _, _⟩ <;> simp [exn]
  have hf : (content (cfg .sync) (opts true) root world).1 ≠ .error .fuel := by rw [h']; simp
  exact ⟨hf, (content_throws _ _ _ _ _ hf).mp h'⟩

example : exn (content (cfg .async).awaited (opts true) root world) = some (.user (.str "out")) := by decide +kernel

/-- Without it, the content is produced (`content_ok`), and the first exception of a callback is the one of
    the render (`render_callbacks`): three callbacks are called, none with an aborted signal. -/
example : exn (completion (cfg .async) (opts false) root world) = none ∧
    exn (render (cfg .async) (opts false) root world) = some (.user (.str "d1")) ∧
    calls (render (cfg .async) (opts false) root world).2.trace = [(1, false), (2, false), (0, false)] ∧
    regs (content (cfg .async) (opts false) root world).2.trace = [0, 1, 2] := by decide +kernel

/-- A failed render calls the same callbacks and keeps its exception (`render_failed_callbacks`). -/
example : exn (completion (cfg .async) (opts true) root world) = some (.user (.str "out")) ∧
    exn (render (cfg .async) (opts true) root world) = some (.user (.str "out")) ∧
    calls (render (cfg .async) (opts true) root world).2.trace = [(1, false), (2, false), (0, false)] ∧
    calls (render { cfg .async with abortFirst := true } (opts true) root world).2.trace =
      [(1, true), (2, true), (0, true)] := by decide +kernel

/-- The context events of a trace. -/
def ctxEvents (tr : List Ev) : List Ev := tr.filter fun
  | .setCtx .. | .getCtx .. => true
  | _ => false

/-- The child reads the entry of the option (`context_entry`) and the nearest one that was added
    (`context_added`); the `Map` keeps its entries (`context_option_unchanged`).
    Nothing is set between the last `setContext` and the read of `own`, as `context_added` asks. -/
example : ctxEvents (content (cfg .sync) (opts false) root world).2.trace =
      [.setCtx [0] "own" (.str "R"), .setCtx [1, 0] "own" (.str "P"), .getCtx [1, 0] "k" (some (.str "K")),
        .getCtx [1, 0] "own" (some (.str "P"))] ∧
    (render (cfg .sync) (opts false) root world).2.world.context = [("k", .str "K")] := by decide +kernel

/-! ## Rerendering -/

/-- A child whose bindable prop has a fallback. -/
def bound : Comp := .mk [⟨"value", some (s "v"), true⟩] [] (fr [.text (.var 0)]) none

/-- An instance that renders its variable before and after a component element with a binding. -/
def binder : Comp := .mk [] [.letv (.lit .undef)] (fr [.text (.log "a" (.var 0)), .el "i" [] .nil, .comp [.bind "value" 0] bound]) none

/-- The assignments of bindings and the renderings. -/
def wbs (tr : List Ev) : List Ev := tr.filter fun
  | .wb .. | .render .. => true
  | _ => false

/-- The hypothesis of `rComp_rerender`: the instance returns; its first rendering assigns the binding, and
    the output is that of the second, whose first text already shows the value. -/
example : exn (rComp (cfg .sync) [] none false [] [] binder (St.init {} {})) = none ∧
    wbs (rComp (cfg .sync) [] none false [] [] binder (St.init {} {})).2.trace =
      [.render [0], .render [1, 0], .wb [0] 0 (.str "v"), .render [0], .render [2, 0]] ∧
    (match (readKey (cfg .sync) {} binder {} .body).1 with | .ok x => x | _ => "") = "v<i></i>v" := by
  decide +kernel

/-! ## Evaluations -/

/-- An if block whose second condition is true: the third is not evaluated, nor are the other branches
    (`content_single_pass`, `planB_first`, `planB_falsy`). -/
def conds : Comp := .mk [] [] (fr [.text (s "0"), .ifc (.br (s "") (fr [.text (s "1")])
  (.br (s "y") (fr [.text (s "2")]) (.br (s "z") (fr [.text (s "3")]) (.els .nil))))]) none

example : (content (cfg .sync) {} conds {}).2.tmpls.length = 1 ∧
    starts 0 (content (cfg .sync) {} conds {}).2.trace = [[0, 0], [1, 0, 0], [1, 1, 0], [1, 1, 1, 0, 0]] ∧
    vals 0 (content (cfg .sync) {} conds {}).2.trace =
      [([0, 0], .str "0"), ([1, 0, 0], .str ""), ([1, 1, 0], .str "y"), ([1, 1, 1, 0, 0], .str "2")] := by
  decide +kernel

/-- An each block, a snippet and a component element: each item, the body of the snippet and the instance are
    reached once, at the positions of the plan (`content_single_pass`), and each has its event
    (`content_counts`). -/
def parts : Comp := .mk [] [] (fr [.each (.lit (.list ["p", "q"])) (fr [.text (.var 0)]) .nil,
  .render [s "a"] (fr [.text (.var 0), .text (.var 0)]), .comp [.prop "x" (s "c")] (.mk [] [] (fr [.text (s "t")]) none)]) none

example : marks 0 (content (cfg .sync) {} parts {}).2.trace =
      [[0, 0], [0, 2, 0], [0, 2, 1], [1, 0], [1, 1], [2, 0], [2, 1]] ∧
    (content (cfg .sync) {} parts {}).2.tmpls.length = 5 ∧ (content (cfg .sync) {} parts {}).2.nInst = 2 ∧
    (match (readKey (cfg .sync) {} parts {} .body).1 with | .ok x => x | _ => "") = "pqaat" := by decide +kernel

/-! ## The head -/

/-- A component with all four parts of the head. -/
def full : Comp := .mk [] [.hydr "h" (s "x"), .onDestroy (s "")]
  (fr [.head (fr [.el "meta" [.attr "name" (s "n")] .nil, .title (s "one")]), .head (fr [.el "link" [] .nil, .title (s "two & <3")])])
  (some (0, "b{}"))

/-- The hypotheses of `head_order`: a result whose nodes can be parsed back. -/
example : (match (render (cfg .async) {} full {}).1 with
    | .ok r => topList r.head && (parseHtml (L := Unit) (Key.get r .head).toList).map (fun
        | .element _ n _ _ _ => String.ofList n
        | _ => "") == ["script", "meta", "link", "title", "style"]
    | _ => false) = true := by decide +kernel

/-- A `svelte:head` with the content `x`, by a component. -/
def inHead (x : String) : Comp := .mk [] [] (fr [.head (fr [.text (s x), .title (s x)])]) none

/-- `head_string`: the elements of `svelte:head` in the order of the rendering, also in the items of an each block
    and in nested components; with a boundary that handles an exception, what was in it is discarded. -/
example :
    let c : Comp := .mk [] [] (fr [.comp [] (inHead "1"), .each (.lit (.list ["p", "q"])) (fr [.comp [] (inHead "i")]) .nil,
      .el "b" [] (fr [.comp [] (inHead "2")])]) none
    let d : Comp := .mk [] [] (fr [.comp [] (inHead "1"),
      .boundaryF (fr [.comp [] (inHead "gone"), .text (.fail (s "x"))]) (fr [.lit "f"])]) none
    (chunks (content (cfg .sync) {} c {}).2.trace).map (fun x => String.ofList x.1) = ["1", "i", "i", "2"] ∧
    (match (readKey (cfg .sync) {} c {} .head).1 with | .ok x => x | _ => "") = "1ii2<title>2</title>" ∧
    (chunks (content (cfg .sync) {} d {}).2.trace).length = 2 ∧
    (match (readKey (cfg .sync) {} d {} .head).1 with | .ok x => x | _ => "") = "1<title>1</title>" := by decide +kernel

/-- The hypotheses of `head_empty`. -/
example : exn (render (cfg .async) {} binder {}) = none ∧
    ((content (cfg .async) {} binder {}).2.trace.all fun
      | .head _ => false
      | .inst _ b _ => b.isNone
      | _ => true) = true ∧
    (content (cfg .async) {} binder {}).2.hydr.isEmpty = true := by decide +kernel

/-! ## Two renders -/

/-- A component that changes a variable of its module and one of its own. -/
def counter : Comp := .mk [] [.letv (s "i"), .expr (.setMod 0 (.cat (.mod 0) (s "+"))), .expr (.set 0 (.cat (.var 0) (s "!")))]
  (fr [.text (.mod 0), .text (.var 0)]) none

/-- The second render sees the module variable that the first one changed, and an instance variable of its
    own (`render_independent`, `second_render`). -/
example : (match (readKey (cfg .sync) {} counter { mods := [.str "m"] } .body) with
    | (.ok a, t) => (a, match (readKey (cfg .sync) {} counter t.world .body).1 with | .ok b => b | _ => "")
    | _ => ("", "")) = ("m+i!", "m++i!") := by decide +kernel

end SvelteSSR.Pkg18SsrHydration02.Ex
