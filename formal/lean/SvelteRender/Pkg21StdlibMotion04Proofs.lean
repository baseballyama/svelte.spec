/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-04: the theorems about the results of
  `slide` and `draw` (sec-transition-slide, sec-transition-draw). They are about `transition`, the
  evaluation of the source of the reference, and `cssText`, a later call of `css`, which
  `svelte-model slide-draw` runs.
-/
import SvelteRender.Pkg21StdlibMotion04

namespace SvelteRender
namespace Pkg21StdlibMotion04

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl run litD table toDbl)
open Pkg21StdlibMotion03

/-- A call with any argument but `null` is the call with the object that the argument stands for.
    (lib.transition.params-default) -/
theorem transition_arg (J : Js) (W : World) (f : String) (n : Nat) {a : Arg} (ha : a ≠ .null) :
    transition J W f n a = transition J W f n (.obj a.get) := by
  cases a with
  | null => exact absurd rfl ha
  | obj g => rfl
  | undef => exact (params_default J W f n).1

/-! ### slide -/

/-- lib.transition.slide.config: for every parameters argument but `null` (omitted included), `delay`,
    `duration` and `easing` are the parameters, or `0`, `400` and a function that gives `cubicOut` for
    every Number. -/
theorem slide_config (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null) :
    (∃ c, transition J W "slide" n a = some c ∧
      c.get "delay" = some (.val (orDefault (a.get "delay") (.num (.zero false)))) ∧
      c.get "duration" = some (.val (orDefault (a.get "duration") (.num (.num 400)))) ∧
      c.get "easing" = some (.val (orDefault (a.get "easing") (.own "cubic_out")))) ∧
    ∀ t, callVal J (.own "cubic_out") [.num t] = .num (run J.math table "cubicOut" t) := by
  refine ⟨?_, fun t => (own_easing J t).2.1⟩
  rw [transition_arg J W _ n ha, ← lit0, ← lit400]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem lit20 : litD 20 0 = .num 20 := by decide +kernel

/-- `css_dimension` as a text. (sec-transition-slide) -/
def dimText (J : Js) (W : World) (n : Nat) (t : Dbl) (p : String) : String :=
  if dimension W n p = .nan then "" else p ++ ": " ++ J.toStr (t.mul (dimension W n p)) ++ "px;"

theorem dim_text (J : Js) (W : World) (n : Nat) (t : Dbl) (p : String) :
    cssDimension J (.str p) (.num (dimension W n p)) (.num t) = .str (dimText J W n t p) := by
  unfold cssDimension dimText
  simp only [toNum, toStr]
  by_cases h : dimension W n p = .nan <;> simp [h]

/-- The text that `css(t)` of `slide` returns. (sec-transition-slide) -/
def slideText (J : Js) (W : World) (n : Nat) (props : List String) (last : String) (t : Dbl) : String :=
  "overflow: hidden;" ++ ("opacity: " ++ J.toStr ((minD (t.mul (litD 20 0)) (litD 1 0)).mul (opacityOf J W n)) ++ ";") ++
    props.foldr (fun p s => dimText J W n t p ++ s) (last ++ ": 0")

/-- The variables of `slide` after its parameters. (sec-transition-slide) -/
theorem slide_run (J : Js) (W : World) (n : Nat) (g : String → Val) :
    transition J W "slide" n (.obj g) = (exec J W slideFn.body [("axis", eff "slide" g "axis"), ("easing", eff "slide" g "easing"),
      ("duration", eff "slide" g "duration"), ("delay", eff "slide" g "delay"), ("node", .node n)]).2 := by
  have run : transition J W "slide" n (.obj g) = (exec J W slideFn.body (bindParams J W g slideFn.params [("node", .node n)])).2 := rfl
  rw [run, bind_eff (f := "slide") rfl]
  rfl

theorem seqV_str (v : Val) (s : String) : seqV v (.str s) = decide (v = .str s) := by cases v <;> rfl

/-- The sum of the seven dimensions as a text. (sec-transition-slide) -/
theorem sum_text (J : Js) (W : World) (n : Nat) (t : Dbl) (a b : String) (z : String) (p1 p2 p3 p4 p5 p6 p7 : String) :
    toStr J (plusV J (plusV J (plusV J (plusV J (plusV J (plusV J (plusV J (plusV J (plusV J (.str a) (.str b))
      (cssDimension J (.str p1) (.num (dimension W n p1)) (.num t))) (cssDimension J (.str p2) (.num (dimension W n p2)) (.num t)))
      (cssDimension J (.str p3) (.num (dimension W n p3)) (.num t))) (cssDimension J (.str p4) (.num (dimension W n p4)) (.num t)))
      (cssDimension J (.str p5) (.num (dimension W n p5)) (.num t))) (cssDimension J (.str p6) (.num (dimension W n p6)) (.num t)))
      (cssDimension J (.str p7) (.num (dimension W n p7)) (.num t))) (.str z)) =
    a ++ b ++ [p1, p2, p3, p4, p5, p6, p7].foldr (fun p s => dimText J W n t p ++ s) z := by
  simp only [dim_text, plusV, toStr, List.foldr_cons, List.foldr_nil, String.append_assoc]

/-- A side dimension as the source reads it. (sec-transition-slide) -/
theorem side_val (J : Js) (W : World) (n : Nat) (l : List String) (pre : String) (i : Nat) (x : String) (s : Env)
    (h1 : s.get "style" = .decl n) (h2 : s.get "capitalized_secondary_properties" = .strs l) (h3 : l[i]? = some x) :
    Ex.eval J W (.parseFloat (.memAt (.var "style") (.cat (.str pre) (.item (.var "capitalized_secondary_properties") i)))) s =
      .num (parseFloat (W.style n (pre ++ x)).toList) ∧
    ∀ post, Ex.eval J W (.parseFloat (.memAt (.var "style") (.cat (.cat (.str pre) (.item (.var "capitalized_secondary_properties") i)) (.str post)))) s =
      .num (parseFloat (W.style n (pre ++ x ++ post)).toList) := by
  simp only [Ex.eval, h1, h2, itemOf, h3, toStr, member, true_and, implies_true]

/-- The two conditions on the axis, and the names with a capital letter. (sec-transition-slide) -/
theorem axis_val (J : Js) (W : World) (ax : Val) (s : Env) (hx : s.get "axis" = ax) :
    (∀ a b, Ex.eval J W (.cond (.seq (.var "axis") (.str "y")) (.str a) (.str b)) s = .str (if ax = .str "y" then a else b)) ∧
    ∀ a b, Ex.eval J W (.cond (.seq (.var "axis") (.str "y")) (.strs a) (.strs b)) s = .strs (if ax = .str "y" then a else b) := by
  have ht : Pkg21StdlibMotion03.toBool (.bool true) = true := rfl
  have hf : Pkg21StdlibMotion03.toBool (.bool false) = false := rfl
  simp only [Ex.eval, hx, seqV_str]
  by_cases h : ax = .str "y" <;> simp [h, ht, hf]

theorem caps_val (J : Js) (W : World) (s : Env) (l : List String) (h : s.get "secondary_properties" = .strs l) :
    Ex.eval J W (.mapS "e" (.cat (.cat (.str "") (.upper (.item (.var "e") 0))) (.slice1 (.var "e"))) (.var "secondary_properties")) s =
      .strs (l.map fun y => toStr J (Ex.eval J W (.cat (.cat (.str "") (.upper (.item (.var "e") 0))) (.slice1 (.var "e"))) [("e", .str y)])) := by
  simp only [Ex.eval, h, Env.get, ite_true]

theorem cap_val (J : Js) (W : World) (c : Char) (r : List Char) :
    toStr J (Ex.eval J W (.cat (.cat (.str "") (.upper (.item (.var "e") 0))) (.slice1 (.var "e"))) [("e", .str (String.ofList (c :: r)))]) =
      String.ofList (c.toUpper :: r) := by
  simp [Ex.eval, Env.get, itemOf, toStr, String.ofList_cons]

theorem map_two {f : String → String} {a b A B : String} (h1 : f a = A) (h2 : f b = B) : [a, b].map f = [A, B] := by
  simp [h1, h2]

theorem caps_y (J : Js) (W : World) : (["top", "bottom"].map fun y =>
    toStr J (Ex.eval J W (.cat (.cat (.str "") (.upper (.item (.var "e") 0))) (.slice1 (.var "e"))) [("e", .str y)])) = ["Top", "Bottom"] :=
  map_two (cap_val J W 't' ['o', 'p']) (cap_val J W 'b' ['o', 't', 't', 'o', 'm'])

theorem caps_x (J : Js) (W : World) : (["left", "right"].map fun y =>
    toStr J (Ex.eval J W (.cat (.cat (.str "") (.upper (.item (.var "e") 0))) (.slice1 (.var "e"))) [("e", .str y)])) = ["Left", "Right"] :=
  map_two (cap_val J W 'l' ['e', 'f', 't']) (cap_val J W 'r' ['i', 'g', 'h', 't'])

/-- The text of `css(t)` of `slide`, for the names of the axis. (sec-transition-slide) -/
theorem slide_core (J : Js) (W : World) (n : Nat) (g : String → Val) (t : Dbl) (u : Val) (P a1 a2 A1 A2 : String)
    (hP : (if eff "slide" g "axis" = .str "y" then "height" else "width") = P)
    (hS : (if eff "slide" g "axis" = .str "y" then ["top", "bottom"] else ["left", "right"]) = [a1, a2])
    (hC : ([a1, a2].map fun y => toStr J (Ex.eval J W (.cat (.cat (.str "") (.upper (.item (.var "e") 0))) (.slice1 (.var "e"))) [("e", .str y)])) = [A1, A2]) :
    ∃ c, transition J W "slide" n (.obj g) = some c ∧ ∀ W', cssText J W' c [.num t, u] = some (
      toStr J (plusV J (plusV J (plusV J (plusV J (plusV J (plusV J (plusV J (plusV J (plusV J (.str "overflow: hidden;")
        (.str ("opacity: " ++ J.toStr ((minD (t.mul (litD 20 0)) (litD 1 0)).mul (opacityOf J W n)) ++ ";")))
        (cssDimension J (.str P) (.num (parseFloat (W.style n P).toList)) (.num t)))
        (cssDimension J (.str ("padding-" ++ a1)) (.num (parseFloat (W.style n ("padding" ++ A1)).toList)) (.num t)))
        (cssDimension J (.str ("padding-" ++ a2)) (.num (parseFloat (W.style n ("padding" ++ A2)).toList)) (.num t)))
        (cssDimension J (.str ("margin-" ++ a1)) (.num (parseFloat (W.style n ("margin" ++ A1)).toList)) (.num t)))
        (cssDimension J (.str ("margin-" ++ a2)) (.num (parseFloat (W.style n ("margin" ++ A2)).toList)) (.num t)))
        (cssDimension J (.str ("border-" ++ a1 ++ "-width")) (.num (parseFloat (W.style n ("border" ++ A1 ++ "Width")).toList)) (.num t)))
        (cssDimension J (.str ("border-" ++ a2 ++ "-width")) (.num (parseFloat (W.style n ("border" ++ A2 ++ "Width")).toList)) (.num t)))
        (.str ("min-" ++ P ++ ": 0")))) := by
  rw [slide_run]
  generalize eff "slide" g "delay" = d
  generalize eff "slide" g "duration" = du
  generalize eff "slide" g "easing" = e
  generalize eff "slide" g "axis" = ax at hP hS ⊢
  simp only [slideFn]
  rw [exec, exec, exec, exec, (axis_val J W ax _ rfl).1, hP, exec]
  rw [exec, (axis_val J W ax _ rfl).2, hS, exec, caps_val J W _ [a1, a2] rfl, hC]
  rw [exec, (side_val J W n [A1, A2] "padding" 0 A1 _ rfl rfl rfl).1]
  rw [exec, (side_val J W n [A1, A2] "padding" 1 A2 _ rfl rfl rfl).1]
  rw [exec, (side_val J W n [A1, A2] "margin" 0 A1 _ rfl rfl rfl).1]
  rw [exec, (side_val J W n [A1, A2] "margin" 1 A2 _ rfl rfl rfl).1]
  rw [exec, (side_val J W n [A1, A2] "border" 0 A1 _ rfl rfl rfl).2 "Width"]
  rw [exec, (side_val J W n [A1, A2] "border" 1 A2 _ rfl rfl rfl).2 "Width"]
  exact ⟨_, rfl, fun W' => rfl⟩

/-- The text of `css(t)` of `slide`, for the axis `"y"` and for any other. (sec-transition-slide) -/
theorem slide_text (J : Js) (W : World) (n : Nat) (g : String → Val) (t : Dbl) (u : Val) :
    ∃ c, transition J W "slide" n (.obj g) = some c ∧ ∀ W',
      cssText J W' c [.num t, u] = some (if eff "slide" g "axis" = .str "y" then slideText J W n yProps "min-height" t
        else slideText J W n xProps "min-width" t) := by
  by_cases h : eff "slide" g "axis" = .str "y"
  · obtain ⟨c, h1, h2⟩ := slide_core J W n g t u "height" "top" "bottom" "Top" "Bottom" (by simp [h]) (by simp [h]) (caps_y J W)
    refine ⟨c, h1, fun W' => ?_⟩
    rw [h2, h]
    exact congrArg some (sum_text J W n t _ _ "min-height: 0" "height" "padding-top" "padding-bottom" "margin-top" "margin-bottom"
      "border-top-width" "border-bottom-width")
  · obtain ⟨c, h1, h2⟩ := slide_core J W n g t u "width" "left" "right" "Left" "Right" (by simp [h]) (by simp [h]) (caps_x J W)
    refine ⟨c, h1, fun W' => ?_⟩
    rw [h2]
    simp only [h, ite_false]
    exact congrArg some (sum_text J W n t _ _ "min-width: 0" "width" "padding-left" "padding-right" "margin-left" "margin-right"
      "border-left-width" "border-right-width")

/-! ### CSS texts -/

/-- A declaration written `p: v;` before the text of the others. (sec-stdlib-motion-conventions) -/
theorem spells_cons {J : Js} {p : String} {v : List Tok} {x : String} (hv : ValueSpells J v x) {r : List Decl} {b : String}
    (hb : Spells J r b) : Spells J ((p, v) :: r) (p ++ ": " ++ x ++ ";" ++ b) := by
  refine ⟨_, ";" ++ b, ⟨"", "", " ", x, "", blank_empty, blank_empty, blank_space, hv, blank_empty, rfl⟩, ?_, .inr ⟨b, rfl, hb⟩⟩
  simp only [String.append_assoc, String.empty_append, show ": " = ":" ++ " " from rfl, String.append_empty]

theorem spells_one {J : Js} (d : Dbl) : ValueSpells J [.num d] (J.toStr d) := ⟨_, "", rfl, rfl, by simp⟩

theorem spells_px {J : Js} (d : Dbl) : ValueSpells J [.num d, .text "px"] (J.toStr d ++ "px") :=
  ⟨_, _, rfl, ⟨_, "", rfl, rfl, rfl⟩, by simp⟩

/-- The dimensions before the text of the other declarations. (sec-transition-slide) -/
theorem spells_dims {J : Js} (W : World) (n : Nat) (t : Dbl) {r : List Decl} {x : String} (h : Spells J r x) :
    ∀ props : List String, Spells J (props.flatMap (dimDecl W n t) ++ r) (props.foldr (fun p s => dimText J W n t p ++ s) x)
  | [] => h
  | p :: ps => by
    have ih := spells_dims W n t h ps
    simp only [List.flatMap_cons, List.foldr_cons]
    by_cases hp : dimension W n p = .nan
    · have h1 : dimText J W n t p = "" := by simp [dimText, hp]
      have h2 : dimDecl W n t p = [] := by simp [dimDecl, hp]
      rw [h1, h2, String.empty_append]; exact ih
    · have h1 : dimText J W n t p = p ++ ": " ++ J.toStr (t.mul (dimension W n p)) ++ "px;" := by simp [dimText, hp]
      have h2 : dimDecl W n t p = [(p, [.num (t.mul (dimension W n p)), .text "px"])] := by simp [dimDecl, hp]
      rw [h1, h2]
      have := spells_cons (p := p) (spells_px (J := J) (t.mul (dimension W n p))) ih
      simpa only [String.append_assoc, show ("px;" : String) = "px" ++ ";" from rfl, List.cons_append, List.nil_append] using this

/-- The text of `slide` is a CSS text of the declarations of the clause. (sec-transition-slide) -/
theorem slide_spells (J : Js) (W : World) (n : Nat) (props : List String) (last : String) (t : Dbl) :
    Spells J (slideDecls J W n props last t) (slideText J W n props last t) := by
  have e : Spells J [(last, [.text "0"])] (last ++ ": 0") := by
    refine ⟨_, "", ⟨"", "", " ", "0", "", blank_empty, blank_empty, blank_space, ⟨_, "", rfl, rfl, rfl⟩, blank_empty, rfl⟩, ?_, .inl ⟨rfl, rfl⟩⟩
    simp only [String.append_assoc, String.empty_append, show ": 0" = ":" ++ (" " ++ "0") from rfl, String.append_empty]
  have h := spells_cons (p := "opacity") (spells_one (J := J) ((minD (t.mul (litD 20 0)) (litD 1 0)).mul (opacityOf J W n)))
    (spells_dims W n t e props)
  have h' := spells_cons (J := J) (p := "overflow") (v := [.text "hidden"]) (x := "hidden") ⟨_, "", rfl, rfl, rfl⟩ h
  rw [lit20, lit1] at h'
  unfold slideDecls slideText
  rw [lit20, lit1]
  simpa only [String.append_assoc, show ("overflow: hidden;" : String) = "overflow" ++ (": " ++ ("hidden" ++ ";")) from rfl,
    show ("opacity: " : String) = "opacity" ++ ": " from rfl] using h'

/-- What a theorem about the `css` of `slide` says: for every parameters argument but `null`, a later call
    `css(t, u)` returns a CSS text of the declarations `l t`. (sec-transition-slide) -/
def SlideCss (J : Js) (W : World) (n : Nat) (a : Arg) (l : Dbl → List Decl) : Prop :=
  ∃ c, transition J W "slide" n a = some c ∧ ∀ t u W', ∃ s, cssText J W' c [.num t, u] = some s ∧ Spells J (l t) s

theorem slide_css_axis (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null) :
    SlideCss J W n a fun t => if eff "slide" a.get "axis" = .str "y" then slideDecls J W n yProps "min-height" t
      else slideDecls J W n xProps "min-width" t := by
  obtain ⟨c, hc, _⟩ := slide_text J W n a.get (.num 1) .undef
  refine ⟨c, by rw [transition_arg J W _ n ha, hc], fun t u W' => ?_⟩
  obtain ⟨c', hc', h⟩ := slide_text J W n a.get t u
  rw [hc] at hc'
  cases hc'
  refine ⟨_, h W', ?_⟩
  split
  · exact slide_spells ..
  · exact slide_spells ..

/-- `p: t * v(p)px` for one property, or nothing. (sec-transition-slide, step 3) -/
theorem dimDecl_eq (W : World) (n : Nat) (t : Dbl) (p q : String) (h : idlName p = q) :
    dimDecl W n t p = if parseFloat (W.style n q).toList = .nan then [] else
      [(p, [.num (t.mul (parseFloat (W.style n q).toList)), .text "px"])] := by subst h; rfl

/-- The declaration `p: t * vpx` with *v* the ParseFloat of a computed value, or nothing if that is
    NaN. (sec-transition-slide, step 3) -/
def side (t : Dbl) (p : String) (computed : String) : List Decl :=
  if parseFloat computed.toList = .nan then [] else [(p, [.num (t.mul (parseFloat computed.toList)), .text "px"])]

/-- lib.transition.slide.css: with `axis` `"y"`, or omitted or `undefined`, a later call `css(t, u)`
    returns a CSS text of these declarations, in this order: `overflow`, `opacity` with
    `Math.min(t * 20, 1) * o`, the seven dimensions of the vertical axis, each `t` times the ParseFloat of its
    computed value at the call of `slide`, in pixels (none if that is NaN), and `min-height: 0`. -/
theorem slide_css (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null)
    (hy : a.get "axis" = .str "y" ∨ a.get "axis" = .undef) :
    SlideCss J W n a fun t =>
      [("overflow", [.text "hidden"]), ("opacity", [.num ((minD (t.mul (.num 20)) (.num 1)).mul (J.toNumber (W.style n "opacity")))])] ++
      side t "height" (W.style n "height") ++
      side t "padding-top" (W.style n "paddingTop") ++ side t "padding-bottom" (W.style n "paddingBottom") ++
      side t "margin-top" (W.style n "marginTop") ++ side t "margin-bottom" (W.style n "marginBottom") ++
      side t "border-top-width" (W.style n "borderTopWidth") ++ side t "border-bottom-width" (W.style n "borderBottomWidth") ++
      [("min-height", [.text "0"])] := by
  have h : eff "slide" a.get "axis" = .str "y" := by unfold eff; rcases hy with h | h <;> rw [h] <;> rfl
  have := slide_css_axis J W n a ha
  simp only [h, ite_true] at this
  simpa only [slideDecls, yProps, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    opacityOf, side, dimDecl_eq W n _ "height" "height" (by decide), dimDecl_eq W n _ "padding-top" "paddingTop" (by decide),
    dimDecl_eq W n _ "padding-bottom" "paddingBottom" (by decide), dimDecl_eq W n _ "margin-top" "marginTop" (by decide),
    dimDecl_eq W n _ "margin-bottom" "marginBottom" (by decide), dimDecl_eq W n _ "border-top-width" "borderTopWidth" (by decide),
    dimDecl_eq W n _ "border-bottom-width" "borderBottomWidth" (by decide)] using this

/-- lib.transition.slide.axis-x: with any other `axis`, `null` and values that are not Strings
    included, the declarations are those of `slide_css` with `width`, `left`, `right` and `min-width`
    in place of `height`, `top`, `bottom` and `min-height`. -/
theorem slide_axis_x (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null)
    (hy : a.get "axis" ≠ .str "y") (hu : a.get "axis" ≠ .undef) :
    SlideCss J W n a fun t =>
      [("overflow", [.text "hidden"]), ("opacity", [.num ((minD (t.mul (.num 20)) (.num 1)).mul (J.toNumber (W.style n "opacity")))])] ++
      side t "width" (W.style n "width") ++
      side t "padding-left" (W.style n "paddingLeft") ++ side t "padding-right" (W.style n "paddingRight") ++
      side t "margin-left" (W.style n "marginLeft") ++ side t "margin-right" (W.style n "marginRight") ++
      side t "border-left-width" (W.style n "borderLeftWidth") ++ side t "border-right-width" (W.style n "borderRightWidth") ++
      [("min-width", [.text "0"])] := by
  have h : eff "slide" a.get "axis" ≠ .str "y" := by
    unfold eff
    generalize a.get "axis" = v at hy hu
    cases v <;> first | exact absurd rfl hu | exact hy
  have := slide_css_axis J W n a ha
  simp only [h, ite_false] at this
  simpa only [slideDecls, xProps, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    opacityOf, side, dimDecl_eq W n _ "width" "width" (by decide), dimDecl_eq W n _ "padding-left" "paddingLeft" (by decide),
    dimDecl_eq W n _ "padding-right" "paddingRight" (by decide), dimDecl_eq W n _ "margin-left" "marginLeft" (by decide),
    dimDecl_eq W n _ "margin-right" "marginRight" (by decide), dimDecl_eq W n _ "border-left-width" "borderLeftWidth" (by decide),
    dimDecl_eq W n _ "border-right-width" "borderRightWidth" (by decide)] using this

/-! ### Unresolved dimensions -/

theorem toDbl_ne_nan (s : Bool) (q : Rat) : toDbl s q ≠ .nan := by
  unfold toDbl; split
  · simp
  · split <;> simp

/-- The part of `parseFloat` after the sign. (sec-transition-slide) -/
def unsignedNaN (r : List Char) : Prop :=
  "Infinity".toList.isPrefixOf r = false ∧ (r.head?.map isDig).getD false = false ∧
    ¬ ∃ d r', r = '.' :: d :: r' ∧ isDig d = true

theorem parseFloat_unsigned (neg : Bool) (r : List Char) :
    (if "Infinity".toList.isPrefixOf r then Dbl.inf neg else
      let ip := r.takeWhile isDig
      let r1 := r.dropWhile isDig
      let fp := if r1.head? == some '.' then (r1.drop 1).takeWhile isDig else []
      let r2 := if r1.head? == some '.' then (r1.drop 1).dropWhile isDig else r1
      if ip.isEmpty && fp.isEmpty then .nan else decimal neg ip fp (expPart r2)) = .nan ↔ unsignedNaN r := by
  unfold unsignedNaN
  cases hI : "Infinity".toList.isPrefixOf r with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_and]
    cases r with
    | nil => simp
    | cons c r =>
      cases hc : isDig c with
      | true => simp [hc, decimal, toDbl_ne_nan]
      | false =>
        simp only [hc, List.takeWhile_cons, List.dropWhile_cons, Bool.false_eq_true, ite_false, List.isEmpty_nil, Bool.true_and,
          List.head?_cons, Option.map_some, Option.getD_some, true_and]
        by_cases hd : c = '.'
        · subst hd
          cases r with
          | nil => simp
          | cons d r =>
            cases h : isDig d with
            | true => simp [h, decimal, toDbl_ne_nan]
            | false => simp [h]
        · simp [hd]

theorem unsigned_not {r : List Char} : ¬ unsignedNaN r ↔
    ((∃ d r', r = d :: r' ∧ isDig d = true) ∨ (∃ d r', r = '.' :: d :: r' ∧ isDig d = true) ∨ ∃ r', r = "Infinity".toList ++ r') := by
  unfold unsignedNaN
  constructor
  · intro h
    cases h1 : "Infinity".toList.isPrefixOf r with
    | true =>
      obtain ⟨r', e⟩ := List.isPrefixOf_iff_prefix.mp h1
      exact .inr (.inr ⟨r', e.symm⟩)
    | false =>
      by_cases h2 : ∃ d r', r = '.' :: d :: r' ∧ isDig d = true
      · exact .inr (.inl h2)
      · left
        cases r with
        | nil => exact absurd ⟨h1, rfl, h2⟩ h
        | cons c r =>
          refine ⟨c, r, rfl, ?_⟩
          cases hc : isDig c with
          | true => rfl
          | false => exact absurd ⟨h1, by simp [hc], h2⟩ h
  · rintro (⟨d, r', rfl, h⟩ | h | ⟨r', rfl⟩) ⟨h1, h2, h3⟩
    · simp [h] at h2
    · exact h3 h
    · have : "Infinity".toList.isPrefixOf ("Infinity".toList ++ r') = true :=
        List.isPrefixOf_iff_prefix.mpr ⟨r', rfl⟩
      rw [this] at h1; cases h1

/-- `parseFloat` is NaN exactly for the texts that do not start with a number.
    (lib.transition.slide.unresolved) -/
theorem parseFloat_nan (s : String) : parseFloat s.toList = .nan ↔ ¬ StartsWithNumber s := by
  -- the first character of a sign or a number is not white space
  have nows : ∀ r : List Char, ¬ unsignedNaN r → ∀ c, r.head? = some c → isWs c = false ∧ c ≠ '-' ∧ c ≠ '+' := by
    intro r h c hc
    rcases unsigned_not.mp h with ⟨d, r', rfl, hd⟩ | ⟨d, r', rfl, _⟩ | ⟨r', rfl⟩
    · cases hc
      exact ⟨isWs_dig hd, ne_minus hd, by rintro rfl; revert hd; decide⟩
    · cases hc; decide
    · cases hc; decide
  have hp : ∀ cs : List Char, parseFloat cs = .nan ↔ unsignedNaN
      (if (cs.dropWhile isWs).head? == some '-' || (cs.dropWhile isWs).head? == some '+' then (cs.dropWhile isWs).drop 1 else cs.dropWhile isWs) :=
    fun cs => parseFloat_unsigned _ _
  rw [hp]
  constructor
  · rintro h ⟨w, sg, r, e, hw, hsg, hr⟩
    have hr := unsigned_not.mpr hr
    have hh := nows r hr
    have hd : s.toList.dropWhile isWs = sg ++ r := by
      rw [e, List.append_assoc]
      refine (takeWhile_all w (sg ++ r) hw fun c hc => ?_).2
      rcases hsg with rfl | rfl | rfl
      · exact (hh c hc).1
      · cases hc; decide
      · cases hc; decide
    rw [hd] at h
    apply hr
    rcases hsg with rfl | rfl | rfl
    · have : ((r.head? == some '-') || (r.head? == some '+')) = false := by
        cases hc : r.head? with
        | none => rfl
        | some c => have := hh c hc; simp [this.2.1, this.2.2]
      simpa [this] using h
    · simpa using h
    · simpa using h
  · intro h
    refine Classical.byContradiction fun hn => h ?_
    have e := (List.takeWhile_append_dropWhile (p := isWs) (l := s.toList)).symm
    have hw : ∀ c ∈ s.toList.takeWhile isWs, isWs c = true := fun c hc => List.all_eq_true.mp List.all_takeWhile c hc
    generalize s.toList.dropWhile isWs = r at hn e
    generalize s.toList.takeWhile isWs = w at hw e
    cases r with
    | nil => exact ⟨w, [], [], by simpa using e, hw, .inl rfl, unsigned_not.mp (by simpa using hn)⟩
    | cons c r =>
      by_cases h1 : c = '-'
      · subst h1; exact ⟨w, ['-'], r, by simpa using e, hw, .inr (.inl rfl), unsigned_not.mp (by simpa using hn)⟩
      · by_cases h2 : c = '+'
        · subst h2; exact ⟨w, ['+'], r, by simpa using e, hw, .inr (.inr rfl), unsigned_not.mp (by simpa using hn)⟩
        · exact ⟨w, [], c :: r, by simpa using e, hw, .inl rfl, unsigned_not.mp (by simpa [h1, h2] using hn)⟩

/-- lib.transition.slide.unresolved: for every parameters argument but `null`, the text of a later
    `css(t, u)` is a CSS text of a declaration list in which, for each of the seven dimensions of the axis, there is
    no declaration of the property if its computed value does not start with a number, and
    the declaration `p: t * v(p)px` otherwise. -/
theorem slide_unresolved (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null) :
    ∃ D : Dbl → List Decl, SlideCss J W n a D ∧
      ∀ t, ∀ p ∈ (if eff "slide" a.get "axis" = .str "y" then yProps else xProps),
        (¬ StartsWithNumber (W.style n (idlName p)) → ∀ d ∈ D t, d.1 ≠ p) ∧
        (StartsWithNumber (W.style n (idlName p)) → (p, [.num (t.mul (dimension W n p)), .text "px"]) ∈ D t) := by
  have key : ∀ (props : List String) (last : String) (t : Dbl), "overflow" ∉ props → "opacity" ∉ props → last ∉ props → ∀ p ∈ props,
      (¬ StartsWithNumber (W.style n (idlName p)) → ∀ d ∈ slideDecls J W n props last t, d.1 ≠ p) ∧
      (StartsWithNumber (W.style n (idlName p)) → (p, [.num (t.mul (dimension W n p)), .text "px"]) ∈ slideDecls J W n props last t) := by
    intro props last t n1 n2 n3 p hp
    refine ⟨fun h d hd e => ?_, fun h => ?_⟩
    · have hv : dimension W n p = .nan := (parseFloat_nan _).mpr h
      simp only [slideDecls, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | ⟨q, _, hq⟩ | rfl
      · exact n1 (by cases e; exact hp)
      · exact n2 (by cases e; exact hp)
      · unfold dimDecl at hq
        split at hq
        · cases hq
        · next hne =>
          simp only [List.mem_singleton] at hq
          subst hq
          cases e
          exact hne hv
      · exact n3 (by cases e; exact hp)
    · have hv : dimension W n p ≠ .nan := fun hn => (parseFloat_nan _).mp hn h
      simp only [slideDecls, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact .inr (.inr (.inl ⟨p, hp, by simp [dimDecl, hv]⟩))
  refine ⟨_, slide_css_axis J W n a ha, fun t => ?_⟩
  by_cases h : eff "slide" a.get "axis" = .str "y"
  · simp only [h, ite_true]; exact key yProps _ t (by decide) (by decide) (by decide)
  · simp only [h, ite_false]; exact key xProps _ t (by decide) (by decide) (by decide)

/-! ### draw -/

theorem lit800 : litD 800 0 = .num 800 := by decide +kernel

/-- The expression of `css` in `draw`. (sec-transition-draw) -/
def drawCss : Ex :=
  .cat (.cat (.cat (.cat (.str "\n\t\t\tstroke-dasharray: ") (.var "len")) (.str ";\n\t\t\tstroke-dashoffset: "))
    (.mul (.var "u") (.var "len"))) (.str ";\n\t\t")

/-- The configuration of `draw`: the duration and the closure `css` have the length of the clause.
    (sec-transition-draw) -/
theorem draw_run (J : Js) (W : World) (n : Nat) (g : String → Val) :
    ∃ s, transition J W "draw" n (.obj g) = some [("delay", .val (eff "draw" g "delay")),
        ("duration", .val (drawDuration J (.num (drawLength J W n)) (g "duration") (g "speed"))),
        ("easing", .val (eff "draw" g "easing")), ("css", .clos s ["_", "u"] drawCss)] ∧
      s.get "len" = .num (drawLength J W n) := by
  have h1 : ∀ v : Val, orDefault v .undef = v := by intro v; cases v <;> rfl
  have run : transition J W "draw" n (.obj g) = (exec J W drawFn.body (bindParams J W g drawFn.params [("node", .node n)])).2 := rfl
  rw [run, bind_eff (f := "draw") rfl]
  simp only [drawFn]
  rw [exec, exec, exec_ifs_set]
  generalize hs : (if (_ : Bool) = true then _ else _ : Env) = s1
  obtain ⟨e1, e2, e3, e4, e5⟩ : s1.get "len" = .num (drawLength J W n) ∧ s1.get "delay" = eff "draw" g "delay" ∧
      s1.get "duration" = g "duration" ∧ s1.get "speed" = g "speed" ∧ s1.get "easing" = eff "draw" g "easing" := by
    have hc : ∀ s : Env, s.get "style" = .decl n → Pkg21StdlibMotion03.toBool (Ex.eval J W (.sne (.mem (.var "style") "strokeLinecap") (.str "butt")) s) =
        !decide (W.style n "strokeLinecap" = "butt") := by
      intro s h
      simp only [Ex.eval, h, member, seqV_str, Pkg21StdlibMotion03.toBool, Val.str.injEq]
    have i1 : idlName "stroke-linecap" = "strokeLinecap" := by decide
    have i2 : idlName "stroke-width" = "strokeWidth" := by decide
    rw [← hs, hc _ rfl]
    unfold drawLength
    rw [i1, i2]
    by_cases hb : W.style n "strokeLinecap" = "butt"
    · simp only [hb, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨rfl, rfl, h1 _, h1 _, rfl⟩
    · simp only [hb, decide_false, Bool.not_false, ite_true, ite_false]
      exact ⟨rfl, rfl, h1 _, h1 _, rfl⟩
  clear hs
  rw [exec_ifs_dur]
  have c1 : Pkg21StdlibMotion03.toBool (Ex.eval J W (.seq (.var "duration") .undef) s1) = decide (g "duration" = .undef) := by
    rw [← e3]; exact seqV_undef _
  have c2 : Pkg21StdlibMotion03.toBool (Ex.eval J W (.seq (.var "speed") .undef) s1) = decide (g "speed" = .undef) := by
    rw [← e4]; exact seqV_undef _
  have c3 : Pkg21StdlibMotion03.toBool (Ex.eval J W (.isFn (.var "duration")) s1) = isFn J (g "duration") := by rw [← e3]; rfl
  rw [c1, c2, c3]
  unfold drawDuration
  by_cases h2 : g "duration" = .undef
  · simp only [h2, decide_true, ite_true]
    by_cases h3 : g "speed" = .undef
    · simp only [h3, decide_true, ite_true, ← e1, ← e2, ← e5]
      exact ⟨_, rfl, rfl⟩
    · simp only [h3, decide_false, Bool.false_eq_true, ite_false]
      simp only [← e1, ← e2, ← e4, ← e5]
      exact ⟨_, rfl, rfl⟩
  · simp only [h2, decide_false, Bool.false_eq_true, ite_false]
    cases h3 : isFn J (g "duration") with
    | true =>
      simp only [ite_true, ← e1, ← e2, ← e3, ← e5]
      exact ⟨_, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, ← e1, ← e2, ← e3, ← e5]
      exact ⟨_, rfl, rfl⟩

/-- lib.transition.draw.config: for every parameters argument but `null`, `delay` and `easing` are the
    parameters, or `0` and a function that gives `cubicInOut` for every Number, and `duration` is
    that of the clause (`drawDuration`, whose cases are in `draw_duration`) for the length of the
    clause. -/
theorem draw_config (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null) :
    (∃ c, transition J W "draw" n a = some c ∧
      c.get "delay" = some (.val (orDefault (a.get "delay") (.num (.zero false)))) ∧
      c.get "easing" = some (.val (orDefault (a.get "easing") (.own "cubic_in_out"))) ∧
      c.get "duration" = some (.val (drawDuration J (.num (drawLength J W n)) (a.get "duration") (a.get "speed")))) ∧
    ∀ t, callVal J (.own "cubic_in_out") [.num t] = .num (run J.math table "cubicInOut" t) := by
  refine ⟨?_, fun t => (own_easing J t).2.2.1⟩
  rw [transition_arg J W _ n ha]
  obtain ⟨s, h, _⟩ := draw_run J W n a.get
  exact ⟨_, h, rfl, rfl, rfl⟩

/-- lib.transition.draw.duration: `duration` is `800` without `duration` and `speed`; the length
    divided by `speed` when only `speed` is given; the result of `duration` called with the length when it
    is a function; and otherwise `duration` as given. In the last two cases `speed` may be anything.
    `len` is the length of the clause. -/
theorem draw_duration (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null) :
    ∃ c v, transition J W "draw" n a = some c ∧ c.get "duration" = some (.val v) ∧
      (a.get "duration" = .undef → a.get "speed" = .undef → v = .num (.num 800)) ∧
      (a.get "duration" = .undef → a.get "speed" ≠ .undef →
        v = .num ((drawLength J W n).div (toNum J (a.get "speed")))) ∧
      (isFn J (a.get "duration") = true → v = callVal J (a.get "duration") [.num (drawLength J W n)]) ∧
      (a.get "duration" ≠ .undef → isFn J (a.get "duration") = false → v = a.get "duration") := by
  rw [transition_arg J W _ n ha]
  obtain ⟨s, h, _⟩ := draw_run J W n a.get
  refine ⟨_, _, h, rfl, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩ <;> unfold drawDuration
  · simp [h1, h2, lit800]
  · simp [h1, h2, toNum]
  · have : a.get "duration" ≠ .undef := by intro e; rw [e] at h1; cases h1
    simp [this, h1]
  · simp [h1, h2]

/-- What a theorem about the `css` of `draw` says: a later call `css(t, u)` returns a CSS text of the
    declarations of the clause with the length `len`. (sec-transition-draw) -/
def DrawCss (J : Js) (W : World) (n : Nat) (a : Arg) (len : Dbl) : Prop :=
  ∃ c, transition J W "draw" n a = some c ∧ ∀ t u W', ∃ s, cssText J W' c [t, .num u] = some s ∧
    Spells J [("stroke-dasharray", [.num len]), ("stroke-dashoffset", [.num (u.mul len)])] s

/-- lib.transition.draw.css: `css(t, u)` returns a CSS text of `stroke-dasharray: len` and
    `stroke-dashoffset: u * len`, with the length of the clause at the time of the call of `draw`. -/
theorem draw_css (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null) : DrawCss J W n a (drawLength J W n) := by
  obtain ⟨s, h, hl⟩ := draw_run J W n a.get
  refine ⟨_, by rw [transition_arg J W _ n ha, h], fun t u W' => ⟨_, rfl, ?_⟩⟩
  have e : toStr J (Ex.eval J W' drawCss ([("_", t), ("u", .num u)] ++ s)) =
      "\n\t\t\tstroke-dasharray: " ++ toStr J (s.get "len") ++ ";\n\t\t\tstroke-dashoffset: " ++
        J.toStr (u.mul (toNum J (s.get "len"))) ++ ";\n\t\t" := rfl
  show Spells J _ (toStr J (Ex.eval J W' drawCss ([("_", t), ("u", .num u)] ++ s)))
  rw [e, hl]
  refine ⟨_, _, ⟨"\n\t\t\t", "", " ", _, "", blank_nl, blank_empty, blank_space, spells_one _, blank_empty, rfl⟩, ?_,
    .inr ⟨_, rfl, _, _, ⟨"\n\t\t\t", "", " ", _, "", blank_nl, blank_empty, blank_space, spells_one _, blank_empty, rfl⟩, rfl,
      .inr ⟨"\n\t\t", rfl, by show Blank _; unfold Blank; decide⟩⟩⟩
  simp only [toStr, toNum, String.append_assoc, String.append_empty,
    show ("\n\t\t\tstroke-dasharray: " : String) = "\n\t\t\t" ++ ("stroke-dasharray" ++ (":" ++ " ")) from rfl,
    show (";\n\t\t\tstroke-dashoffset: " : String) = ";" ++ ("\n\t\t\t" ++ ("stroke-dashoffset" ++ (":" ++ " "))) from rfl,
    show (";\n\t\t" : String) = ";" ++ "\n\t\t" from rfl]

theorem natOf_foldl : ∀ (l : List Char) (n : Nat), l.foldl (fun n c => 10 * n + (c.toNat - 48)) n = n * 10 ^ l.length + natOf l
  | [], n => by simp [natOf]
  | c :: l, n => by
    have h1 := natOf_foldl l (10 * n + (c.toNat - 48))
    have h2 := natOf_foldl l (c.toNat - 48)
    simp only [natOf, List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add] at h1 h2 ⊢
    rw [h1, h2, Nat.pow_succ, Nat.add_mul, Nat.add_assoc, Nat.mul_comm 10 n, Nat.mul_assoc, Nat.mul_comm 10]

theorem natOf_lt : ∀ (l : List Char), (∀ c ∈ l, isDig c = true) → natOf l < 10 ^ l.length
  | [], _ => by simp [natOf]
  | c :: l, h => by
    have ih := natOf_lt l fun x hx => h x (by simp [hx])
    have hc : c.toNat - 48 ≤ 9 := by
      have := h c (by simp)
      simp only [isDig, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at this
      have : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := this
      omega
    have e : natOf (c :: l) = (c.toNat - 48) * 10 ^ l.length + natOf l := by
      have := natOf_foldl l (c.toNat - 48)
      simpa [natOf] using this
    have := Nat.mul_le_mul_right (10 ^ l.length) hc
    rw [e, List.length_cons, Nat.pow_succ]
    omega

/-- The digits before the point are the integer part of a numeral. (lib.transition.draw.length) -/
theorem integer_part (ip fp : List Char) (h : ∀ c ∈ fp, isDig c = true) :
    natOf (ip ++ fp) / 10 ^ fp.length = natOf ip := by
  have e : natOf (ip ++ fp) = natOf ip * 10 ^ fp.length + natOf fp := by
    have := natOf_foldl fp (natOf ip)
    simpa [natOf, List.foldl_append] using this
  have hp : 0 < 10 ^ fp.length := Nat.pow_pos (by decide)
  rw [e, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (natOf_lt fp h), Nat.add_zero]

/-- lib.transition.draw.length: `len` in the declarations of `css`, and in the duration, is
    `getTotalLength()` if the computed `stroke-linecap` is `butt`; otherwise it is the sum of that and
    parseInt of the computed stroke width. If that width is a numeral without a sign, with digits before the
    point (at most 20), and a unit such as `px`, the number added is its integer part, the quotient of its
    digits by 10 for each digit after the point, for every `parseInt` that does what ECMA-262 says. The
    equations for `drawLength` carry this over to the duration, which `draw_duration` gives from it. -/
theorem draw_length (J : Js) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null) :
    (W.style n "strokeLinecap" = "butt" → DrawCss J W n a (W.length n) ∧ drawLength J W n = W.length n) ∧
    (W.style n "strokeLinecap" ≠ "butt" →
      DrawCss J W n a ((W.length n).add (J.parseInt (W.style n "strokeWidth"))) ∧
      drawLength J W n = (W.length n).add (J.parseInt (W.style n "strokeWidth")) ∧
      ∀ (N : Numeral) (u : List Char), ParsesInt J → N.Wf → N.neg = false → N.ip ≠ [] → N.ip.length ≤ 20 →
        (∀ c, u.head? = some c → isDig c = false ∧ c ≠ 'x' ∧ c ≠ 'X') →
        W.style n "strokeWidth" = String.ofList (N.chars ++ u) →
        DrawCss J W n a ((W.length n).add (toDbl false ((natOf (N.ip ++ N.fp) / 10 ^ N.fp.length : Nat) : Rat))) ∧
        drawLength J W n = (W.length n).add (toDbl false ((natOf (N.ip ++ N.fp) / 10 ^ N.fp.length : Nat) : Rat))) := by
  have i1 : idlName "stroke-linecap" = "strokeLinecap" := by decide
  have i2 : idlName "stroke-width" = "strokeWidth" := by decide
  have h := draw_css J W n a ha
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have e : drawLength J W n = W.length n := by simp [drawLength, i1, hb]
    rw [e] at h; exact ⟨h, e⟩
  · have e : drawLength J W n = (W.length n).add (J.parseInt (W.style n "strokeWidth")) := by simp [drawLength, i1, i2, hb]
    rw [e] at h
    refine ⟨h, e, fun N u hJ hN hs hi hl hu hw => ?_⟩
    rw [hw] at h e
    have hr := hJ N.ip ((if N.point then '.' :: N.fp else []) ++ u) hi hl hN.1 (by
      intro c hc
      cases hp : N.point with
      | true => have : '.' = c := by simpa [hp] using hc
                subst this; decide
      | false => exact hu c (by simpa [hp] using hc))
    have ec : N.chars ++ u = N.ip ++ ((if N.point then '.' :: N.fp else []) ++ u) := by
      simp [Numeral.chars, Numeral.mantissa, hs]
    rw [ec, hr, ← integer_part N.ip N.fp hN.2.1] at h e
    exact ⟨h, e⟩

end Pkg21StdlibMotion04
end SvelteRender
