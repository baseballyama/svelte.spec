/-
  Annex D.7 (SvelteSSR), package 10-template-tags-13: the hypotheses of the theorems are satisfiable, and small runs.
-/
import SvelteSSR.Pkg10TemplateTags13Lower
import SvelteSSR.Pkg10TemplateTags13Reqs
import SvelteSSR.Pkg10TemplateTags13Dom

namespace SvelteSSR.Pkg10TemplateTags13.Examples

open SvelteCore
open SvelteRender (Ns)

set_option autoImplicit false

/-- Values: `undefined` (`none`) and Strings. -/
def vals : JS (Option String) where
  nullish v := v.isNone
  truthy v := v.isSome && v != some ""
  strictEq a b := a == b
  toStr v := .ok (v.getD "undefined")
  str? := id
  empty := some ""

/-- A parser: `<x>` is a `script` element of the namespace of the context, any other String a text. -/
def parse : Parser := fun c s => if s = "" then [] else if s = "<x>" then [.elem c.ns "script" [] [.text "run()"]] else [.text s]

/-- `Laws` is satisfiable. -/
theorem laws : Laws vals parse where
  empty := rfl
  eqEmpty v h := by
    have : v = some "" := by simpa [vals] using h
    subst this; rfl
  parse _ := rfl

/-- `Stable` is satisfiable. -/
theorem stable : Stable vals := fun v w h => by
  have : v = w := by simpa [vals] using h
  rw [this]

/-- `Foreign` is satisfiable, by a parser that gives elements. -/
theorem foreign : Foreign parse := by
  intro c s _ _ ns n as ks h _
  unfold parse at h
  split at h
  · cases h
  · split at h
    · simp at h; exact h.1
    · simp at h

/-- A digest that satisfies the hypotheses of `hydrate_ok`. -/
theorem digest_ok : (∀ a b, "#" ++ a = "#" ++ b → a = b) ∧ ∀ a, "#" ++ a ≠ "" := by
  constructor
  · intro a b h
    have := congrArg String.toList h
    simp only [String.toList_append] at this
    exact String.toList_inj.mp (List.append_cancel_left this)
  · intro a h
    have := congrArg String.toList h
    simp at this

def x (s : String) (n : Nat) : Js := ⟨.expression, ⟨n, n + 1⟩, s⟩
def h : Html := ⟨x "h" 0, false⟩

/-- `a{@html h}<div>{@html h}</div>{#if h}<p>{@html h}b</p>{/if}` -/
def tmpl : List T :=
  [.text [.text "a"], .html h ⟨.html, "template"⟩, .sole .html "div" [] h,
    .ifb (x "h" 1) [.elem .html "p" [] [.html h ⟨.html, "template"⟩, .text [.text "b"]]] []]

def ρ (v : Option String) : Env (Option String) := fun _ => .ok v

/-- `Evals` holds for every value. -/
theorem evals (v : Option String) : Evals vals parse (ρ v) tmpl := by
  cases v with
  | none => exact ⟨_, rfl⟩
  | some s =>
    unfold Evals
    by_cases hs : s = ""
    · subst hs; exact ⟨_, rfl⟩
    · refine ⟨[.text "a"] ++ (parse ⟨.html, "template"⟩ s ++ ([.elem .html "div" [] (parse ⟨.html, "div"⟩ s)] ++
        ([.elem .html "p" [] (parse ⟨.html, "template"⟩ s ++ [.text "b"])] ++ []))), ?_⟩
      have : (some s != some "") = true := by simpa using hs
      simp [tmpl, viewL, viewN, textOf, htmlText, ρ, vals, h, bind, Except.bind, pure, Except.pure, this]

/-- `Active` and `Both`: the tag in the element of the block, between no node and a text. -/
theorem active : Active vals (ρ (some "v")) ([] ++ .html h ⟨.html, "template"⟩ :: [.text [.text "b"]]) tmpl := by
  refine .thenB (v := some "v") ?_ (e := x "h" 1) (a := [.elem .html "p" [] [.html h ⟨.html, "template"⟩, .text [.text "b"]]]) (b := []) (by simp [tmpl]) rfl rfl
  exact .elem (ks := [.html h ⟨.html, "template"⟩, .text [.text "b"]]) (ns := .html) (n := "p") (as := []) (.here [] []) (by simp)

theorem both : Both vals (ρ (some "s")) (ρ (some "c")) [.html h ⟨.html, "template"⟩] tmpl :=
  .here [.text [.text "a"]] [.sole .html "div" [] h,
    .ifb (x "h" 1) [.elem .html "p" [] [.html h ⟨.html, "template"⟩, .text [.text "b"]]] []]

/-- The number of the scripts that ran, and the number of nodes at the top level, after a run. -/
def look (vs : List (Option String)) : Option (Nat × Nat) :=
  match run vals parse tmpl (ρ none) (vs.map fun v => .set (ρ v)) with
  | .ok (xs, w) => some (w.ran.length, (stripL (domL xs)).length)
  | .error _ => none

-- the inserted `script` elements do not run
#guard look [some "<x>"] = some (0, 4)
#guard look [some "<x>", none] = some (0, 2)
#guard (runsL (createL false [.elem .html "script" [] []] 0).1).length = 1

/-- The warnings of a hydration. -/
def warns (t : List T) (s c : Option String) : Option (List String) :=
  match srvL vals true ("#" ++ ·) (ρ s) t with
  | .ok ns => match hydL vals parse true ("#" ++ ·) (ρ c) t ns W0 with
    | .ok r => some r.2.2
    | .error _ => none
  | .error _ => none

#guard warns tmpl (some "a") (some "a") = some []
#guard warns tmpl (some "a") (some "b") = some [changedCode, changedCode, changedCode]
#guard warns [.html { h with ignored := true } ⟨.html, "template"⟩] (some "a") (some "b") = some []

/-! ## The hypotheses about the abstract syntax -/

def sp (n : Nat) : Span := ⟨n, n + 1⟩
def tag : HtmlTag := ⟨x "h" 30, sp 30⟩
def cm : Node := .comment ⟨" svelte-ignore hydration_html_changed ", sp 10⟩
def el (name : String) (kids : List Node) : Element := ⟨.regular, name, sp 1, [], kids, .endTag, sp 1⟩
def ws : Node := .text ⟨" ", " ", sp 20⟩
def K : Cfg := { facts := { suspends := fun e => e.text == "await h" }, comps := [] }

/-- The spans of the nodes before the tag differ from its span (`covered_iff`). -/
example : ∀ m ∈ [cm, ws], SvelteStatic.nodeSpan m ≠ SvelteStatic.nodeSpan (.htmlTag tag) := by decide

#guard covered true false [cm, ws, .htmlTag tag] tag.span
#guard !covered true false [ws, .htmlTag tag] tag.span
#guard !covered true false [cm, .element (el "b" []), .htmlTag tag] tag.span

/-- The kinds of the nodes that the lowering of a fragment gives: the contexts of the HTML tags. -/
def ctxs (ns : Ns) (nodes : List Node) : Option (List (Bool × Ctx)) :=
  let rec go : Nat → List T → List (Bool × Ctx)
    | 0, _ => []
    | n + 1, ts => ts.flatMap fun
      | .html _ c => [(false, c)]
      | .sole ns nm _ _ => [(true, ⟨ns, nm⟩)]
      | .elem _ _ _ ks | .dyn _ _ _ ks => go n ks
      | .ifb _ a b => go n a ++ go n b
      | .text _ => []
  match lowerF K 20 (rootCtx ns) false .rootLike nodes with
  | .ok ts => some (go 20 ts)
  | .error _ => none

-- white space and comments do not keep a tag from being sole; text and an asynchronous expression do
#guard ctxs .html [.element (el "table" [ws, cm, .htmlTag tag])] = some [(true, ⟨.html, "table"⟩)]
#guard ctxs .html [.element (el "table" [.htmlTag tag, .expressionTag ⟨x "e" 40, sp 40⟩])] =
  some [(false, ⟨.html, "template"⟩)]
#guard ctxs .html [.element (el "table" [.htmlTag ⟨x "await h" 30, sp 30⟩])] = some [(false, ⟨.html, "template"⟩)]
#guard ctxs .html [.element (el "svg" [.htmlTag tag, .element (el "g" [.htmlTag tag])])] =
  some [(false, ⟨.svg, "svg"⟩), (true, ⟨.svg, "g"⟩)]
#guard ctxs .html [.element (el "math" [.htmlTag tag, .element (el "mi" [])])] = some [(false, ⟨.mathml, "math"⟩)]
#guard ctxs .svg [.htmlTag tag] = some [(false, ⟨.svg, "svg"⟩)]
#guard ctxs .html [.element (el "svg" [.element (el "foreignObject" [.htmlTag tag, .element (el "p" [])])])] =
  some [(false, ⟨.html, "template"⟩)]

/-- The hypotheses of `fragment_namespace` hold together: the root of a component with `namespace="svg"` and only an HTML
    tag, after a mount and an update with markup that has an element. -/
example : ∃ xs w A G B v s, run vals parse [.html ⟨x "h" 30, false⟩ ⟨.svg, "svg"⟩] (ρ none) [.set (ρ (some "<x>"))] =
      .ok (xs, w) ∧ Below (A ++ G ++ B) (stripL (domL xs)) ∧ ρ (some "<x>") (x "h" 30) = .ok v ∧
      (vals.nullish v = false → vals.toStr v = .ok s) ∧ G = parse ⟨.svg, "svg"⟩ s ∧
      ∀ ns nm as ks, F.elem ns nm as ks ∈ G → nm ∉ breakout → ns = .svg :=
  fragment_namespace vals parse K laws stable foreign 0 (rootCtx .svg) false .rootLike [.htmlTag tag] (n := .svg)
    (a := []) (b := []) (t := tag) rfl (by decide) (root_content _ _ _ (by simp)) rfl _ (ρ none) [ρ (some "<x>")]
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨_, rfl⟩)
    (.here [] [])

end SvelteSSR.Pkg10TemplateTags13.Examples
