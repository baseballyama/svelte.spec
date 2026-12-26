/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": build-time checks: the hypotheses of the
  theorems of `Pkg22CustomRenderers06Reqs.lean` hold for concrete programs, and the runs of these programs.
-/
import SvelteElements.Pkg22CustomRenderers06Reqs
import SvelteElements.Pkg22CustomRenderers06Command

namespace SvelteElements.Pkg22CustomRenderers06.Examples

open SvelteElements SvelteElements.Pkg22CustomRenderers06

set_option autoImplicit false

/-- Two custom renderers: `ra` has `embed` and `host`, `rb` has neither. -/
def ra : Rd := .custom 0 true true
def rb : Rd := .custom 1 false false

/-- A program: `App` (DOM) has a component of `ra`, with a snippet of its own as a prop, and a component of `rb`
    in a boundary; the second call of `embed` or `host` throws. -/
def P : Prog where
  comp c := match c with
    | "App" => some ⟨.dom, [.elem "p" [.comp "A" [] [.text "x"]], .boundary (.raw "b" "failed") none [.comp "B" [] []]]⟩
    | "A" => some ⟨ra, [.elem "box" [.render (.var "children") false], .when_ "i" false [.comp "A" [] []]]⟩
    | "B" => some ⟨rb, [.text "b"]⟩
    | _ => none
  conn c := if c.nth = 2 then .error "no" else .ok ⟨if c.nth = 1 then none else some (.element "link"), .fragment⟩
  buf := true

/-- The world of the command, with the anchor of a mount. -/
def w0 : World := (Cmd.start .dom)
def w1 : World := (w0.new cm).app 0 2

theorem w0_wf : w0.WF := by
  intro r n hn
  have hn : 2 ≤ n := hn
  show (if r = .dom then _ else fun _ => none) n = none
  split
  · match n, hn with
    | n + 2, _ => rfl
  · rfl

/-- The hypothesis `At` of the theorems holds at the anchor of a mount. -/
theorem w1_at : At w1 0 2 [1] [] :=
  (end_at (w := w0) w0_wf (b := 0) (kb := .element "main" []) (K := [1]) (pp := none) rfl (by decide)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; decide) cm).1

/-- The runs do not end at a limit of the model: the mount succeeds, with one call for `A` and one for its
    children; the content of the boundary cannot cross, and the raw snippet is shown in the DOM. -/
example : (mount P 20 .dom "App" [] 0 w0).2 = none ∧
    (callsOf (mount P 20 .dom "App" [] 0 w0).1.log).map (fun c => (c.method, c.this, c.nth)) =
      [(.embed, ra, 0), (.host, ra, 1)] := by decide +kernel

/-- An update that renders a crossing: `A` in `A` is in place, and has no children. -/
example : ((show_ P 20 "i" (mount P 20 .dom "App" [] 0 w0).1).2 = some (.user "TypeError")) := by decide +kernel

/-- `connection_error` and `cannot_cross`: the hypotheses hold for content of `ra` where the call 2 comes, and for
    content of `rb`, in the DOM. -/
example : ra ≠ w1.cur ∧ ra.embed? = true ∧ P.conn (theCall { w1 with calls := 2 } ra 2) = .error "no" ∧
    rb ≠ w1.cur ∧ rb.embed? = false ∧ w1.cur.host? = false := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by decide⟩

/-- `crossing`, `cross_no_node` and `custom_in_custom`: content of `rb` in `ra` crosses with `host` of `ra`. -/
example : (run P 5 [] (.content (.comp "B") rb ⟨"B", rb, []⟩ [.text "b"]) 2 { (Cmd.start ra).new cm |>.app 0 2 with cur := ra, calls := 1 }).2 = none ∧
    rb ≠ ra ∧ ra.host? = true := by decide +kernel

/-- `component_in_place` and `each_own_crossing`: a component of the current renderer, and one of another one. -/
example : (run P 9 [] (.node ⟨"B", rb, []⟩ (.comp "B" [] [])) 2 { w1 with cur := rb }).2 = none ∧
    (run P 30 [] (.reps ⟨"App", .dom, []⟩ 2 [.comp "A" [] [.text "x"]]) 2 { w1 with calls := 3 }).2 = none := by
  decide +kernel

/-- `raw_failed`: the content of the boundary throws while a custom renderer is current. -/
example : (run P 9 [] (.node ⟨"A", ra, []⟩ (.boundary (.raw "b" "t") none [.oops "m"])) 2 { w1 with cur := ra }).2 =
    some (.code "invalid_snippet_in_custom_renderer") := by decide +kernel

/-- A boundary with only `onerror` handles the exception of its content and shows nothing; the inner boundary has
    neither and passes it on. -/
example : let r := run P 9 [] (.node ⟨"App", .dom, []⟩ (.boundary .nul (some "f") [.boundary .nul none [.comp "B" [] []]])) 2 w1
    r.2 = none ∧ r.1.kids 0 = [1, 3, 4, 2] ∧
      r.1.log.map (fun e => match e with
        | .handled on e => some (on, e)
        | _ => none) = [some ("f", .code "renderer_cannot_cross")] := by decide +kernel

/-- `raw_failed_update`: the boundary of the next example is in the tree. -/
example : (run P 9 [] (.node ⟨"A", ra, []⟩ (.boundary (.raw "b" "t") none [.when_ "i" false [.oops "m"]])) 2 { (Cmd.start ra).new cm |>.app 0 2 with cur := ra }).1.bounded
    ⟨ra, 3, 4, .raw "b" "t", none⟩ = true := by decide +kernel

/-- `mount_owner`: a mount without props from an empty list of blocks. -/
example : PendOk P w0 ∧ ∀ v ∈ ([] : List (String × Val)), ValOk P v.2 :=
  ⟨(by intro q hq; cases hq), (by intro v hv; cases hv)⟩

end SvelteElements.Pkg22CustomRenderers06.Examples
