/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: the hypotheses of the theorems can hold. The pages use the values
  and the host of the executable (`Cmd.ops`, `Cmd.host`), whose laws are `Cmd.jsLaws` and `Cmd.hostLaws`.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05Command
import SvelteRender.Pkg11Bindings05Content
import SvelteRender.Pkg11Bindings05Group
import SvelteRender.Pkg11Bindings05Textarea
import SvelteRender.Pkg11Bindings05Mount

namespace SvelteRender.Pkg11Bindings05.Examples

open SvelteRender.BindEvents

abbrev Val := Cmd.Val

/-- The laws of the executable. -/
example : JLaws Cmd.ops ∧ HLaws Cmd.ops (Cmd.host []) := ⟨Cmd.jsLaws, Cmd.hostLaws []⟩

/-- A page of the elements `cs`, each bound to its variable. -/
def env (dev : Bool) (cs : List (Ctl Val)) : Env Val :=
  ⟨Cmd.ops, Cmd.host [("<b>x</b>", [.el "b" [] [.text "x"]])], dev, cs.length, fun i => (cs[i]?).getD ⟨.plain, 99, .absent, false⟩⟩

/-- The page before the setups. -/
def page (vs : List Val) (es : List (El Val)) : Page Val :=
  .start (fun i => (vs[i]?).getD .undef) (fun i => (es[i]?).getD (.fresh "" [] (.dom []) none))

/-- An element that the user has not touched. -/
def el (t : String) (as : List (String × String)) : El Val := .fresh t as (.dom []) none

def ctl (k : Kind Val) (b : Nat) : Ctl Val := ⟨k, b, .absent, false⟩

/-! ## bind:value -/

/-- Two inputs, one with a value of its own that the program also changes (`value_property`, `event_assigns`). -/
def inputs : Env Val := env true [ctl .value 0, ctl .value 1]

/-- `value_property`: the page, the steps, and the flush without error. -/
example :
    let p := page [.str "a", .str "z"] [el "text" [], el "search" []]
    let l : List (Step Val) := [.assign 0 (.str "b"), .flush, .user 0 (.value "c"), .tick]
    Base inputs.H (p.els 0).type (p.els 0).attrs (p.els 0) ∧ (∀ s ∈ l, Allowed 0 s) ∧
      (flush inputs (run inputs (mount inputs false p) l)).error = none := by
  refine ⟨⟨by decide, rfl, rfl, fun h => by simp [page, el, Page.start, El.fresh] at h,
    fun _ h => by simp [page, el, Page.start, El.fresh] at h⟩, ?_, by decide +kernel⟩
  simp [Allowed]

/-- `hydrate_value`: a user typed `x` before the hydration. -/
example :
    let p := page [.str "a"] [{ el "text" [("value", "a")] with value := some "x" }]
    let E := env true [ctl .value 0]
    (p.els 0).ownValue = true ∧ (p.els 0).dflt ≠ (p.els 0).val E.H ∧ p.micro = [] ∧ p.resync = [] ∧
      (tick E (mount E true p)).error = none ∧ (tick E (mount E true p)).vars 0 = .str "x" := by
  decide +kernel

/-- `hydrate_checked`: a user checked the box before the hydration. -/
example :
    let p := page [.bool false] [{ el "checkbox" [] with checked := some true }]
    let E := env true [ctl .checked 0]
    (p.els 0).dfltChecked ≠ (p.els 0).checkedness ∧ (tick E (mount E true p)).error = none ∧
      (tick E (mount E true p)).vars 0 = .bool true := by
  decide +kernel

/-- `hydrate_files`: a user chose files before the hydration; a FileList is strictly equal only to itself. -/
example :
    let p := page [.undef] [{ el "file" [] with files := some (.files 1 2) }]
    let E := env true [ctl .files 0]
    (∀ a, E.J.strictEq (.files 1 2) a = true → a = .files 1 2) ∧ (tick E (mount E true p)).error = none ∧
      (tick E (mount E true p)).vars 0 = .files 1 2 :=
  ⟨fun _ h => (beq_iff_eq.mp h).symm, by decide +kernel, by decide +kernel⟩

/-- `mount_nullish`, `hydrate_textarea`, `mount_textarea`: a `textarea` with children, whose bound value is undefined or a
    String. -/
example :
    let E := env true [ctl .value 0]
    let p := page [.undef] [textareaEl [] "text"]
    let p' := page [.str "s"] [textareaEl [] "text"]
    E.H.san "textarea" "text" ≠ "" ∧ (tick E (mount E true p)).error = none ∧ (tick E (mount E false p)).error = none ∧
      (tick E (mount E true p)).vars 0 = .str "text" ∧ (mount E false p').error = none ∧
      E.J.nullish ((mount E false p').vars 0) = false := by
  decide +kernel

/-- `textarea_as_text`: `text` is a text type, and the steps are allowed. -/
example : TextType "text" ∧ Twin "text" (textareaEl [] "a" : El Val) (.fresh "text" [("value", "a")] (.dom []) none) ∧
    ∀ s ∈ ([.user 0 (.value "b\r\nc"), .assign 0 (.str "d"), .user 1 (.checked true), .tick] : List (Step Val)),
      TwinStep "text" 0 s := by
  have h : TextType "text" := by unfold TextType; decide
  exact ⟨h, twin_fresh "text" h [] "a", by simp [TwinStep]⟩

/-- `checkbox_flush`: the type became `checkbox` and the variable has changed. -/
example :
    let E := env true [ctl .value 0]
    let p := assignVar E 0 (.str "b") (edit E.H 0 (mount E false (page [.str "a"] [el "text" []])) (.type "checkbox"))
    (p.els 0).type = "checkbox" ∧ p.dirty 0 = true ∧ p.error = none ∧ (flush E p).error = some .checkbox := by
  decide +kernel

/-- `date_run`: a user has typed a part of a date and the bound value is null. -/
example :
    let E := env true [ctl .value 0]
    let p := page [.null] [{ el "date" [] with value := some "", entry := "20" }]
    (p.els 0).type = "date" ∧ (p.els 0).val E.H = "" ∧ E.J.toBool (p.vars 0) = false ∧ p.micro = [] ∧ p.resync = [] ∧
      (p.els 0).entry = "20" ∧ ((run E p [.assign 0 .undef, .flush, .tick]).els 0).entry = "20" := by
  decide +kernel

/-! ## bind.hydrate.remove-defaults -/

/-- `strip_server`, `strip_spec`: the attributes that the server added. -/
example : (∀ a ∈ [("id", "i")], a.1 ≠ "value" ∧ a.1 ≠ "checked") ∧ (∀ b ∈ [("value", "a")], b.1 = "value" ∨ b.1 = "checked") ∧
    Sane (Cmd.host []) { el "text" [("id", "i"), ("value", "a")] with value := some "x" } := by
  refine ⟨by simp, by simp, fun s h => ?_⟩
  simp at h; subst h; decide +kernel

/-- `hydrate_removes`: a text input and two radio buttons of one group, one of them checked. -/
example :
    let r (v : String) (c : List (String × String)) : El Val := el "radio" ([("name", "g"), ("value", v)] ++ c)
    let p := page [.str "a", .str "y"] [el "text" [("value", "a")], r "x" [], r "y" [("checked", "")]]
    let E := env true [ctl .value 0, ctl (.group 0 false (.str "x")) 1, ctl (.group 0 false (.str "y")) 1]
    let q := mount E true p
    q.error = none ∧ (E.ctl 0).removes (p.els 0).type = true ∧ (q.els 1).checkedness = false ∧ (q.els 2).checkedness = true ∧
      mates (q.els 1) (q.els 2) = true ∧ ((drain E q).els 0).attr "value" = none ∧
      ((drain E q).els 2).attr "checked" = none ∧ ((drain E q).els 2).checkedness = true := by
  decide +kernel

/-! ## bind.hydrate.group -/

/-- A page of two checkboxes of one group, whose second one the user has checked, and a text input. -/
def boxes : Env Val :=
  env true [ctl (.group 0 true (.str "a")) 0, ctl (.group 0 true (.str "b")) 0, ctl .value 1]

def boxesPage : Page Val :=
  page [.arr 1 [.str "a"], .str "t"]
    [el "checkbox" [("checked", "")], { el "checkbox" [] with checked := some true }, el "text" []]

theorem boxes_members : boxes.members 0 = [0, 1] := by decide +kernel

/-- `hydrate_group`: the hypotheses hold and the run has no error. -/
example : GroupPage boxes 0 0 boxesPage ∧ (mount boxes true boxesPage).error = none ∧
    (drain boxes (mount boxes true boxesPage)).vars 0 = .arr 0 [.str "a", .str "b"] := by
  have h3 : ∀ j, j < boxes.n → j = 0 ∨ j = 1 ∨ j = 2 := by
    intro j hj; have : j < 3 := hj; omega
  have hm : ∀ i j, i < boxes.n → mates (boxesPage.els i) (boxesPage.els j) = false := by
    intro i j hi
    unfold mates
    have : ((boxesPage.els i).type == "radio") = false := by rcases h3 i hi with rfl | rfl | rfl <;> decide +kernel
    rw [this]; rfl
  have hmem : ∀ i, i ∈ boxes.members 0 → i < boxes.n := fun i hi => ((mem_members boxes 0 i).mp hi).1
  refine ⟨⟨fun j hj => ?_, fun i j box g hi _ _ h => ?_, fun i j hi _ _ h => ?_, fun i j hi _ _ => hm i j hi⟩,
    by decide +kernel, by decide +kernel⟩
  · rw [boxes_members]; rcases h3 j hj with rfl | rfl | rfl <;> decide +kernel
  · rw [hm i j (hmem i hi)] at h; cases h
  · rw [hm i j (hmem i hi)] at h; cases h

/-- `hydrate_group` for two radio buttons that the host groups, the second of which the user has checked: the user's choice
    stays and is assigned. -/
example :
    let E := env true [ctl (.group 0 false (.str "a")) 0, ctl (.group 0 false (.str "b")) 0]
    let p := page [.str "a"] [{ el "radio" [("name", "r"), ("checked", "")] with checked := some false },
      { el "radio" [("name", "r")] with checked := some true }]
    GroupPage E 0 0 p ∧ (mount E true p).error = none ∧ mates (p.els 0) (p.els 1) = true ∧
      (drain E (mount E true p)).vars 0 = .str "b" := by
  intro E p
  have hmem : E.members 0 = [0, 1] := by decide +kernel
  have h2 : ∀ j, j ∈ E.members 0 → j = 0 ∨ j = 1 := by intro j hj; rw [hmem] at hj; simpa using hj
  have h2' : ∀ j, j < E.n → j = 0 ∨ j = 1 := by intro j hj; have : j < 2 := hj; omega
  refine ⟨⟨fun j hj => ?_, fun i j box g _ hj _ _ hk => ?_, fun i j hi hj hij _ hc => ?_, fun i j hi hn _ => ?_⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [hmem]; rcases h2' j hj with rfl | rfl <;> decide +kernel
  · rcases h2 j hj with rfl | rfl
    · have : (Kind.group 0 false (.str "a") : Kind Val) = .group 0 box g := hk
      cases this; decide +kernel
    · have : (Kind.group 0 false (.str "b") : Kind Val) = .group 0 box g := hk
      cases this; decide +kernel
  · rcases h2 i hi with rfl | rfl <;> rcases h2 j hj with rfl | rfl
    · exact absurd rfl hij
    · exact absurd hc (by decide +kernel)
    · decide +kernel
    · exact absurd rfl hij
  · exfalso; rw [hmem] at hn; rcases h2' i hi with rfl | rfl <;> simp at hn

/-- A member without a `value` attribute, for which the server renders no `checked` although the bound array includes its group
    value: the hydration checks it, and nothing is assigned (`hydrate_group`, `serverEl`). -/
example :
    let c := ctl (.group 0 true .undef) 0
    let E := env true [c]
    let p := page [.arr 1 [.undef]] [serverEl E (fun _ => .arr 1 [.undef]) none c ⟨"checkbox", [], []⟩]
    (p.els 0).dfltChecked = false ∧ ((drain E (mount E true p)).els 0).checkedness = true ∧
      (drain E (mount E true p)).vars 0 = .arr 1 [.undef] ∧ (drain E (mount E true p)).sets = [] := by
  decide +kernel

/-- `derived_radio`: the first checked member decides. -/
example :
    let E := env true [ctl (.group 0 false (.str "a")) 0, ctl (.group 0 false (.str "b")) 0]
    let p := page [.str "a"] [{ el "radio" [("checked", "")] with checked := some false }, { el "radio" [] with checked := some true }]
    E.members 0 = [0] ++ 1 :: [] ∧ (p.els 0).checkedness = false ∧ (p.els 1).checkedness = true ∧
      E.derived p.els 0 = .str "b" := by
  decide +kernel

/-! ## Content bindings -/

/-- `textOf_default`: an object with both methods, whose String is that of `valueOf`. -/
example :
    let v : Val := .obj 1 (some (.str "v")) (some (.str "t")) false
    Cmd.ops.isObject v = true ∧ Cmd.ops.exotic v = none ∧ Cmd.ops.method v .valueOf = some (.str "v") ∧
      textOf Cmd.ops .default v = some "v" ∧ textOf Cmd.ops .string v = some "t" := by
  decide +kernel

/-- The children `n: {x1}`, where the variable 1 is shown. -/
def kids : List (TNode Val) := [.text "n: ", .expr (fun σ => σ 1), .el "i" [("title", fun σ => σ 1)] []]

def editable (q : CProp) : Env Val := env true [⟨.content q, 0, .text "true", false⟩]

def editablePage (v : Val) : Page Val :=
  page [v, .str "1"] [.fresh "" [] (.tmpl (creates Cmd.ops (fun i => ([v, .str "1"][i]?).getD .undef) kids)) none]

/-- `content_mount`, `content_change`: the hypotheses hold, for `innerHTML` and `textContent`. -/
example :
    let E := editable .innerHTML
    let p := editablePage (.str "<b>x</b>")
    E.J.nullish (p.vars 0) = false ∧ (mount E true p).error = none ∧
      ((mount E false p).els 0).writes = ["<b>x</b>"] ∧
      (flush E (assignVar E 0 (.num 5) (mount E false p))).error = none ∧
      E.J.strictEq (.num 5) ((mount E false p).vars 0) = false ∧
      ((flush E (assignVar E 0 (.num 5) (mount E false p))).els 0).writes = ["<b>x</b>", "5"] := by
  decide +kernel

/-- `nullish_mount`, `nullish_change`: the hypotheses hold; the variable takes the text of the children. -/
example :
    let E := editable .textContent
    let p := editablePage .undef
    Steady E 0 .textContent (p.els 0).content ∧ E.J.nullish (p.vars 0) = true ∧ (mount E false p).error = none ∧
      (mount E false p).vars 0 = .str "n: 1" := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact static_text (by decide +kernel) _ (by simp [kids, creates, create, Insts.Plain, Inst.Plain])

/-- `children_static`: a run after which the content is still that of the template; the expression tag shows the old value of
    the variable, and the attribute the new one. -/
example :
    let E := editable .textContent
    let q := flush E (run E (mount E false (editablePage .undef)) [.assign 1 (.str "2"), .tick])
    q.error = none ∧ textContents (q.els 0).content.nodes = "n: 1" ∧
      htmls (q.els 0).content.nodes = "n: 1<i title=\"2\"></i>" := by
  decide +kernel

/-- `children_change`: after a flush no effect is scheduled, and the assigned variable is bound by no content binding; the
    branch that the assignment creates shows the new value, and the expression tag before it the old one. -/
example :
    let E := editable .textContent
    let ts : List (TNode Val) := [.expr (fun σ => σ 1),
      .block (fun σ => if σ 1 = .str "2" then [(.bool true, 0)] else []) [[.expr (fun σ => σ 1)]]]
    let σ : Store Val := fun i => ([.undef, .str "1"][i]?).getD .undef
    let p := mount E false (page [.undef, .str "1"] [.fresh "" [] (.tmpl (creates Cmd.ops σ ts)) none])
    p.dirty 0 = false ∧ (E.ctl 0).var ≠ 1 ∧ E.J.strictEq (.str "2") (p.vars 1) = false ∧
      (flush E (assignVar E 1 (.str "2") p)).error = none ∧
      textContents ((flush E (assignVar E 1 (.str "2") p)).els 0).content.nodes = "12" := by
  decide +kernel

/-! ## The bound value of a `textarea` -/

/-- `mount_replaces`, `mount_bound`: a `textarea` with children, mounted, and with the output of the server, hydrated. -/
example :
    let c := ctl .value 0
    let E := env true [c]
    let σ : Store Val := fun _ => .str "s"
    let t : Tag Val := ⟨"textarea", [], [.text "child"]⟩
    let p := page [.str "s"] [clientEl E.J σ none t]
    let p' := page [.str "s"] [serverEl E σ none c t]
    (p'.els 0).dflt = (p'.els 0).val E.H ∧ E.J.nullish (p.vars 0) = false ∧ textOf E.J .string (p.vars 0) = some "s" ∧
      (tick E (mount E false p)).error = none ∧ (tick E (mount E true p')).error = none ∧
      (p.els 0).val E.H = "child" ∧ ((tick E (mount E false p)).els 0).val E.H = "s" ∧
      ((tick E (mount E true p')).els 0).val E.H = "s" := by
  decide +kernel

end SvelteRender.Pkg11Bindings05.Examples
