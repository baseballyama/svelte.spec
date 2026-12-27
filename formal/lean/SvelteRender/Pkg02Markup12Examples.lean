/-
  Annex D.6 (SvelteRender), package 02-markup-12: fragments that satisfy the hypotheses of the theorems of
  `SvelteRender.Pkg02Markup12Reqs`, checked by the kernel, and the DOM that the model gives for them.
-/
import SvelteRender.Pkg02Markup12Reqs
import SvelteRender.Pkg02Markup08Examples

namespace SvelteRender.Pkg02Markup12.Examples

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower
open SvelteRender.Pkg02Markup08.Examples (C sp js tx ex el)

/-- The components of an example: one, with the template `tmpl`. -/
def one (tmpl : List Node) : List (String × List (String × Option Js) × List Node) := [("Main", [], tmpl)]

/-- The program of an example. -/
def prog (co : Rows.CompileRun) (tmpl : List Node) : Prog :=
  match progCo co (fun _ => none) (one tmpl) with
  | .ok P => P
  | .error _ => { snippets := [], comps := [] }

/-- Whether the example is lowered. -/
def ok (co : Rows.CompileRun) (tmpl : List Node) : Bool :=
  match progCo co (fun _ => none) (one tmpl) with
  | .ok _ => true
  | .error _ => false

theorem prog_ok {co : Rows.CompileRun} {tmpl : List Node} (h : ok co tmpl = true) :
    progCo co (fun _ => none) (one tmpl) = .ok (prog co tmpl) := by
  unfold ok at h; unfold prog
  split at h
  · next e => rw [e]
  · cases h

theorem frag {co : Rows.CompileRun} {tmpl as : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : ok co tmpl = true) (hb : Below (Rows.rootCtxCo co tmpl) .rootLike tmpl as g q c) :
    Frag co (fun _ => none) (one tmpl) (prog co tmpl) "Main" tmpl as g q c :=
  ⟨prog_ok h, ⟨[], List.mem_cons_self ..⟩, hb⟩

def e (name : String) (cs : List Node) : Element :=
  { form := .regular, name := name, nameSpan := sp, attributes := [], children := cs, ending := .endTag, span := sp }

def b : Node := el "b" [] [tx "k"]

theorem solid_a : Solid ['a'] := ⟨⟨'a', [], rfl, rfl⟩, ⟨[], 'a', rfl, rfl⟩⟩
theorem ws_sp : Ws [' '] := by intro x hx; rw [List.mem_singleton.mp hx]; rfl
theorem ws_nl : Ws ['\n'] := by intro x hx; rw [List.mem_singleton.mp hx]; rfl

/-- `trim_edges`: white space only before the text, and the text before an element. -/
example : ∃ tmpl g q c t post, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl [] g q c ∧
    keeps {} tmpl [] = false ∧ placed c = [tx " "] ++ .text t :: post ∧ [tx " "].all wsOnlyN = true ∧
    t.data.toList = [' '] ++ ['a'] ++ ['\n'] ∧ Ws [' '] ∧ Ws ['\n'] ∧ Solid ['a'] :=
  ⟨[tx " ", tx " a\n", b], _, _, _, _, _, frag (by decide +kernel) (.here ..), by decide +kernel, rfl, by decide +kernel,
    by decide +kernel, ws_sp, ws_nl, solid_a⟩

/-- `collapse_between`: a text between two elements, and white space only between two elements. -/
example : ∃ tmpl g q c t t' , Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl [] g q c ∧
    keeps {} tmpl [] = false ∧ strips [] g q c = false ∧ placed c = [b, .text t, b, .text t', b] ∧ nside b = .other ∧
    t.data.toList = [' '] ++ ['a'] ++ ['\n'] ∧ Ws t'.data.toList ∧ t'.data.toList ≠ [] :=
  ⟨[b, tx " a\n", b, tx "\n", b], _, _, _, _, _, frag (by decide +kernel) (.here ..), by decide +kernel,
    by decide +kernel, rfl, rfl, by decide +kernel, by rw [show ("\n" : String).toList = ['\n'] by decide]; exact ws_nl,
    by decide +kernel⟩

/-- `interior`: a text between two expression tags, and white space only between two of them. -/
example : ∃ tmpl g q c x t t', Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl [] g q c ∧
    keeps {} tmpl [] = false ∧ strips [] g q c = false ∧
    placed c = [.expressionTag x, .text t, .expressionTag x, .text t', .expressionTag x] ∧
    t.data.toList = [' '] ++ ['a'] ++ ['\n'] ∧ Ws t'.data.toList ∧ t'.data.toList ≠ [] :=
  ⟨[ex "x", tx " a\n", ex "x", tx "\n", ex "x"], _, _, _, _, _, _, frag (by decide +kernel) (.here ..), by decide +kernel,
    by decide +kernel, rfl, by decide +kernel, by rw [show ("\n" : String).toList = ['\n'] by decide]; exact ws_nl,
    by decide +kernel⟩

/-- `removable`: in a `tr` element, white space between two elements and between two expression tags. -/
example : ∃ tmpl as g q c t x, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl as g q c ∧
    keeps {} tmpl as = false ∧ strips as g q c = true ∧ placed c = [b, .text t, b, .expressionTag x, .text t, .expressionTag x] ∧
    Ws t.data.toList ∧ t.data.toList ≠ [] ∧ nside b ≠ .expr :=
  ⟨[.element (e "tr" [b, tx " ", b, ex "x", tx " ", ex "x"])], [.element (e "tr" [b, tx " ", b, ex "x", tx " ", ex "x"])],
    _, _, _, _, _,
    frag (by decide +kernel) (.sub (List.mem_cons_self ..) (.regular _ rfl) (.here ..)), by decide +kernel,
    by decide +kernel, rfl, by rw [show (" " : String).toList = [' '] by decide]; exact ws_sp, by decide +kernel,
    by decide⟩

/-- `removable`: the SVG namespace, outside a `text` element. -/
example : ∃ tmpl as g q c, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl as g q c ∧
    keeps {} tmpl as = false ∧ strips as g q c = true ∧ (as.getLast?.map isRemovableEl).getD false = false :=
  ⟨[.element (e "svg" [el "g" [] [], tx " ", el "g" [] []])], [.element (e "svg" [el "g" [] [], tx " ", el "g" [] []])], _, _, _,
    frag (by decide +kernel) (.sub (List.mem_cons_self ..) (.regular _ rfl) (.here ..)), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

def tspan : Node := el "tspan" [] [tx "k"]

/-- `svg_text`: in an `a` element in a `text` element. -/
example : ∃ tmpl as g q c t, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl as g q c ∧
    keeps {} tmpl as = false ∧ as.any isTextEl = true ∧ (as.getLast?.map isRemovableEl).getD false = false ∧
    placed c = [tspan, .text t, tspan] ∧ Ws t.data.toList ∧ t.data.toList ≠ [] :=
  ⟨[.element (e "svg" [.element (e "text" [.element (e "a" [tspan, tx "\n", tspan])])])],
    [.element (e "svg" [.element (e "text" [.element (e "a" [tspan, tx "\n", tspan])])]),
      .element (e "text" [.element (e "a" [tspan, tx "\n", tspan])]), .element (e "a" [tspan, tx "\n", tspan])], _, _, _, _,
    frag (by decide +kernel) (.sub (List.mem_cons_self ..) (.regular _ rfl) (.sub (List.mem_cons_self ..) (.regular _ rfl)
      (.sub (List.mem_cons_self ..) (.regular _ rfl) (.here ..)))), by decide +kernel, by decide +kernel, by decide +kernel,
    rfl, by rw [show ("\n" : String).toList = ['\n'] by decide]; exact ws_nl, by decide +kernel⟩

/-- `pre_kept`: in an element in a `pre` element, a text that starts with a line feed. -/
example : ∃ tmpl as g q c, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl as g q c ∧
    (∃ m ∈ as, isPre m = true) ∧ inPre as = false ∧ placed c = [tx "\n a "] :=
  ⟨[.element (e "pre" [.element (e "b" [tx "\n a "])])],
    [.element (e "pre" [.element (e "b" [tx "\n a "])]), .element (e "b" [tx "\n a "])], _, _, _,
    frag (by decide +kernel) (.sub (List.mem_cons_self ..) (.regular _ rfl) (.sub (List.mem_cons_self ..) (.regular _ rfl) (.here ..))),
    ⟨_, List.mem_cons_self .., by decide +kernel⟩, by decide +kernel, rfl⟩

/-- `pre_newline`: two line feeds at the start of a `pre` element. -/
example : ∃ tmpl as g q c t, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl as g q c ∧
    inPre as = true ∧ placed c = [.text t] ∧ t.data.toList = ['\n'] ++ ['\n', 'a'] :=
  ⟨[.element (e "pre" [tx "\n\na"])], [.element (e "pre" [tx "\n\na"])], _, _, _, _,
    frag (by decide +kernel) (.sub (List.mem_cons_self ..) (.regular _ rfl) (.here ..)), by decide +kernel, rfl,
    by decide +kernel⟩

/-- `pre_newline_value`: a `pre` element whose content starts with an expression tag. -/
example : ∃ tmpl as g q c x, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl as g q c ∧
    (∃ m ∈ as, isPre m = true) ∧ placed c = [.expressionTag x, tx "a"] :=
  ⟨[.element (e "pre" [ex "x", tx "a"])], [.element (e "pre" [ex "x", tx "a"])], _, _, _, _,
    frag (by decide +kernel) (.sub (List.mem_cons_self ..) (.regular _ rfl) (.here ..)),
    ⟨_, List.mem_cons_self .., by decide +kernel⟩, rfl⟩

def keep : Rows.CompileRun := { ns := none, preserveWhitespace := some true }

/-- `preserve_option`: the root of a component compiled with `preserveWhitespace`. -/
example : ∃ tmpl g q c, Frag keep (fun _ => none) (one tmpl) (prog keep tmpl) "Main" tmpl [] g q c ∧
    (Rows.recordOpts tmpl).preserveWhitespace = none ∧ keep.preserveWhitespace = some true ∧ inPre [] = false :=
  ⟨[tx " ", b], _, _, _, frag (by decide +kernel) (.here ..), by decide +kernel, rfl, rfl⟩

mutual
/-- A short text of a DOM tree. -/
def show1 : Tree String → String
  | .text s => "(" ++ s ++ ")"
  | .elem _ t _ cs => t ++ "[" ++ showL cs ++ "]"
  | _ => "?"
def showL : List (Tree String) → String
  | [] => ""
  | x :: xs => show1 x ++ showL xs
end

/-- The DOM of the first instance of an example. -/
def dom (co : Rows.CompileRun) (tmpl : List Node) : Option String :=
  match (prog co tmpl).comp "Main" with
  | none => none
  | some d => match mount (prog co tmpl) C 0 9 [] [("x", .val "\nv")] d.body with
    | .ok is => some (showL (Tree.stripL (Inst.viewL is)))
    | .error _ => none

/-- **The DOM of the examples**: the parentheses are the `Text` nodes. -/
example : dom {} [tx "\n ", tx " a\n", b, tx "\n", b, tx "\tc  d ", ex "x", tx " \n", ex "x", tx " "] =
    some "(a )b[(k)]( )b[(k)]( c  d \nv \n\nv)" := by decide +kernel
example : dom {} [.element (e "tr" [tx " ", b, tx " ", b, tx " a ", b])] = some "tr[b[(k)]b[(k)]( a )b[(k)]]" := by
  decide +kernel
example : dom {} [.element (e "pre" [tx "\n\n a ", b, tx " \n"])] = some "pre[(\n a )b[(k)]( \n)]" := by decide +kernel
example : dom {} [.element (e "pre" [ex "x", tx " "])] = some "pre[(\nv )]" := by decide +kernel
example : dom keep [tx " ", b, tx "\n\n", b] = some "( )b[(k)](\n\n)b[(k)]" := by decide +kernel

end SvelteRender.Pkg02Markup12.Examples
