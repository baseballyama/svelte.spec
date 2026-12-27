/-
  Annex D.6 (SvelteRender), work package 02-markup-11: elements and values that satisfy the hypotheses of the
  theorems about `class` and `style`, checked by the kernel, and the results of the command for some values.
-/
import SvelteRender.Pkg02Markup11Effect
import SvelteRender.Pkg02Markup11Tiny
import SvelteRender.ReactiveExamples

namespace SvelteRender.Pkg02Markup11.Examples

open SvelteCore Tiny
open SvelteRender.Pkg14ElementDirectives04 (Css tinyCss)
open SvelteRender.BindEventsExt.Markup (lastOf)

/-- The values of the command; an expression is a name of the scope. -/
def C : Vals TV :=
  { tiny with eval := fun sc e => match sc.lookup e.text with
      | some (.val v) => pure v
      | _ => throw (.model "unknown name") }

theorem laws : Laws C :=
  ⟨tiny_laws.1, tiny_laws.2, tiny_laws.3, tiny_laws.4, tiny_laws.5, tiny_laws.6, tiny_laws.7, tiny_laws.8⟩

def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- The attribute `n={t}`, `n="{t}"`, `n="s"`, `n`, and `{...t}`. -/
def expr (n t : String) : AttrItem := .attribute ⟨n, ⟨0, 0⟩, .expression (js t) false ⟨0, 0⟩, ⟨0, 0⟩⟩
def quoted (n t : String) : AttrItem := .attribute ⟨n, ⟨0, 0⟩, .chunks .double [.expression (js t) ⟨0, 0⟩], ⟨0, 0⟩⟩
def text (n s : String) : AttrItem := .attribute ⟨n, ⟨0, 0⟩, .chunks .double [.text s s ⟨0, 0⟩], ⟨0, 0⟩⟩
def bare (n : String) : AttrItem := .attribute ⟨n, ⟨0, 0⟩, .boolean, ⟨0, 0⟩⟩
def spread (t : String) : AttrItem := .spread (js t) ⟨0, 0⟩

/-- The value of `v` in a scope. -/
def sc (v : TV) : Scope TV := [("v", .val v), ("e", .val (.str "")), ("o", .val (.obj [("class", v), ("style", v)]))]

/-- An object and an array with nested values. -/
def ob : TV := .obj [("a", .num 1), ("b", .num 0), ("c", .str "x")]
def ar : TV := .arr [.str "a", .num 0, .arr [.str "", .num 7], ob, .bool true]

/-- CSS without declarations: the hypotheses do not depend on it. -/
def css : Css := ⟨fun _ => [], fun _ => false, fun _ _ => false⟩

def isOk {α : Type} : R TV α → Bool
  | .ok _ => true
  | .error _ => false

theorem ok_of {α : Type} {x : R TV α} (h : isOk x = true) : ∃ a, x = .ok a := by
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | error e => cases h

/-- An element that has a state after its hydration from other server HTML with the value `v` and an update with the
    value `w`. -/
theorem reaches (ns : Ns) (items : List AttrItem) (v w : TV) (a b : Option String)
    (hc : inTemplate "class" items = false) (hs : inTemplate "style" items = false)
    (h1 : isOk (hydrate C css ns (sc v) items a b) = true)
    (h2 : ∀ el, isOk (update C css (sc w) items el) = true) :
    ∃ el el', Reach C css ns items (sc v) el ∧ update C css (sc w) items el = .ok el' ∧
      Reach C css ns items (sc w) el' := by
  obtain ⟨el, h1⟩ := ok_of h1
  obtain ⟨el', h3⟩ := ok_of (h2 el)
  have hr : Reach C css ns items (sc v) el :=
    .hydrate (fun h => by rw [hc] at h; cases h) (fun h => by rw [hs] at h; cases h) h1
  exact ⟨el, el', hr, h3, .update hr h3⟩

/-- `<p class={v} style={v}>`, `<p class="{v}" style={v}>` and `<p {...o}>`. -/
def tag1 : List AttrItem := [expr "class" "v", expr "style" "v"]
def tag2 : List AttrItem := [quoted "class" "v", expr "style" "v"]
def tag3 : List AttrItem := [spread "o"]

/-- `class_removed`, `class_update`, `style_removed`, `style_update`, `class_svg`: an SVG element that is hydrated from
    server HTML with other attributes, and then updated to null. -/
example : ∃ el el', Reach C css .svg tag1 (sc (.str "a")) el ∧ update C css (sc .null) tag1 el = .ok el' ∧
    Reach C css .svg tag1 (sc .null) el' :=
  reaches .svg tag1 _ _ (some "x") none (by decide +kernel) (by decide +kernel) (by decide +kernel) fun _ => rfl

/-- `HasValue` for an unquoted, a quoted and a spread value, and whether the class value is converted. -/
example (v : TV) : HasValue C (sc v) tag1 "class" v ∧ HasValue C (sc v) tag2 "class" v ∧
    HasValue C (sc v) tag3 "class" v ∧ HasValue C (sc v) tag1 "style" v := by
  refine ⟨⟨_, rfl, (fun h => by cases h), rfl⟩, ⟨_, rfl, (fun h => by cases h), rfl⟩, ⟨_, rfl, rfl⟩,
    ⟨_, rfl, (fun h => by cases h), rfl⟩⟩
example : Converted C tag1 = true ∧ Converted C tag2 = false ∧ Converted C tag3 = true := by decide +kernel

/-- `class_string`, `class_nullish`, `class_object`, `class_array`, `class_primitive`, `style_string`: values of each
    kind. -/
example : C.string? (.str "a") = some "a" ∧ C.nullish .undef = true ∧ C.nullish (.num 0) = false ∧
    C.shape ob = .ok (.obj [("a", .num 1), ("b", .num 0), ("c", .str "x")]) ∧
    C.shape (.arr [.num 1]) = .ok (.arr [.num 1]) ∧ C.shape (.bool false) = .ok .prim ∧
    C.shape (.num 0) = .ok .text :=
  ⟨Pkg14ElementDirectives04.tiny_string "a", rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `class_nullish`, `class_removed`: the class String of an array without truthy elements is empty. -/
example : classString C true (.arr [.num 0, .arr []]) = .ok "" := by rfl

/-- `class_static_empty`: the attributes of the template, and a merged object whose last `class` is `class=""` or
    `class`. -/
example : inTemplate "class" [text "class" "", expr "style" "v"] = true ∧ inTemplate "class" [bare "class"] = true ∧
    (∃ el, create C css .html (sc .null) [text "class" ""] = .ok el) ∧
    (∃ ps, merged C (sc ob) [spread "o", text "class" ""] = .ok ps ∧
      lastOf ps "class" = some (C.ofString "")) ∧
    ∃ ps, merged C (sc ob) [spread "o", bare "class"] = .ok ps ∧ lastOf ps "class" = some C.true_ :=
  ⟨by decide +kernel, by decide +kernel, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `writeClass_setClass`: a new element. -/
example : (classFrom .html none).prev = [] := rfl

/-! ## The effects -/

open SvelteRender.ReactiveExamples (G readA acyclic std)
open SvelteReactivity (Reachable flush St trueVal)

/-- Natural numbers as values. -/
def N : Vals Nat :=
  { ReactiveExamples.C with
    shape := fun _ => .ok .text
    str := fun v => .ok (toString v)
    own := fun _ => .ok []
    direct := fun _ => false
    depth := 1 }

/-- **The hypotheses of `class_effect` and `style_effect` hold** for the attribute value `{a}` in the graph of
    `ReactiveExamples.lean`, whose effect 0 reads `a`, for every flush that ends. -/
example {st st' : St Nat} (hr : Reachable G st) (n : Nat) (hf : flush G n st = .ok st') (hs : served st' 0 = true) :
    (classRd N (fun _ => readA) (fun _ => .pure (.ok .text)) (.expression (js "a") false ⟨0, 0⟩)).eval
      (SvelteReactivity.oracle (st'.effDeps 0)) =
        classAttr (inState N (fun _ => readA) (fun _ => .pure (.ok .text)) (trueVal G st'.src)) []
          (.expression (js "a") false ⟨0, 0⟩) :=
  class_effect acyclic std N _ _ [] _ hr n hf (by decide) rfl hs
example {st st' : St Nat} (hr : Reachable G st) (n : Nat) (hf : flush G n st = .ok st') (hs : served st' 0 = true) :
    (styleRd N (fun _ => readA) (.expression (js "a") false ⟨0, 0⟩)).eval
      (SvelteReactivity.oracle (st'.effDeps 0)) =
        styleAttr (inState N (fun _ => readA) (fun _ => .pure (.ok .text)) (trueVal G st'.src)) []
          (.expression (js "a") false ⟨0, 0⟩) :=
  style_effect acyclic std N _ (fun _ => .pure (.ok .text)) [] _ hr n hf (by decide) rfl hs

/-- `class_shown` and `style_shown`: an element that was hydrated and had two runs. -/
example : ClassRuns .svg (writeClass (writeClass (classFrom .svg (some "x")) none) (some "a")) := .run _ (.run _ (.start _))
example : StyleRuns css (Pkg14ElementDirectives04.setStyle css (styleFrom css (some "x")) none []) := .run _ (.start _)
example {st st' : St Nat} (hr : Reachable G st) (n : Nat) (hf : flush G n st = .ok st') (hs : served st' 0 = true)
    {el : Pkg14ElementDirectives03.ClassEl} (hel : ClassRuns .html el) {c : Option String}
    (hc : (classRd N (fun _ => readA) (fun _ => .pure (.ok .text)) (.expression (js "a") false ⟨0, 0⟩)).eval
      (SvelteReactivity.oracle (st'.effDeps 0)) = .ok c) :
    classAttr (inState N (fun _ => readA) (fun _ => .pure (.ok .text)) (trueVal G st'.src)) []
      (.expression (js "a") false ⟨0, 0⟩) = .ok (writeClass el c).attr :=
  class_shown acyclic std N _ _ [] _ hr n hf (by decide) rfl hs hel hc

/-- `converted_object`: `class={v}` and `{...o}` with an object value. -/
example : Converted C tag1 = true ∧ Converted C tag3 = true := by
  have hd : ∀ v e, C.direct e = true → C.eval (sc v) e ≠ .ok v := by
    intro v e hd he
    have hn : ∀ t : String, t ∈ ["v", "e", "o"] → tinyDirect (js t) = false := by decide +kernel
    have hd : tinyDirect (js e.text) = true := hd
    by_cases h1 : e.text = "v"
    · rw [h1, hn "v" (by simp)] at hd; cases hd
    by_cases h2 : e.text = "e"
    · rw [h2, hn "e" (by simp)] at hd; cases hd
    by_cases h3 : e.text = "o"
    · rw [h3, hn "o" (by simp)] at hd; cases hd
    have b : ∀ t : String, e.text ≠ t → (e.text == t) = false := fun t h => by simpa using h
    simp only [C, sc, List.lookup, b _ h1, b _ h2, b _ h3] at he
    cases he
  exact ⟨converted_object laws (sc := sc ob) (w := ob) ⟨_, rfl, (fun h => by cases h), rfl⟩ (.inr ⟨_, rfl⟩)
      (fun _ q e sp h => by cases h) (hd ob),
    converted_object laws (sc := sc ob) (w := ob) ⟨_, rfl, rfl⟩ (.inr ⟨_, rfl⟩) (fun h => by cases h) (hd ob)⟩

/-! ## Results -/

/-- The class attribute after an update from the value `v` to the value `w`. -/
def after (items : List AttrItem) (v w : TV) : Option (Option String) :=
  match (do update C tinyCss (sc w) items (← create C tinyCss .html (sc v) items)) with
  | .ok el => some el.cls.attr
  | .error _ => none

#guard after tag1 .null ob == some (some "a c")
#guard after tag1 ob ar == some (some "a 7 a c")
#guard after tag2 .null (.arr [.str "a", ob]) == some (some "a,[object Object]")
#guard after tag3 .null (.arr [.str "a", ob]) == some (some "a a c")
#guard after tag1 .null (.obj [("", .num 1), ("a", .num 1)]) == some (some "a")
#guard after tag1 .null (.obj [("a", .num 1), ("", .num 1), ("b", .num 1)]) == some (some "a  b")
#guard after [spread "o", bare "class"] .null ob == some (some "true")
#guard after tag1 ob (.bool false) == some (some "false")
#guard after tag1 ob (.num 0) == some (some "0")
#guard after tag1 ob .undef == some none
#guard after tag1 ob (.arr [.num 0, .arr []]) == some none

end SvelteRender.Pkg02Markup11.Examples
