/-
  Annex D.6 (SvelteRender), work package 02-markup-14: the hypotheses of the theorems can hold.

  The laws of the values (`Laws`) hold for the values of the executable (`Cmd.sel_laws`). Here are, for the hypotheses about a
  template and about a run, a template and a run that satisfy them, and in which the conclusion says something: the `#guard`s are
  evaluated at build time.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg02Markup14Command
import SvelteRender.Pkg02Markup14Default
import SvelteRender.Pkg02Markup14Kept
import SvelteRender.Pkg02Markup14Rules

namespace SvelteRender.Pkg02Markup14.Examples

open SvelteRender.Pkg11Bindings05 (Store Host)
open SvelteRender.Pkg11Bindings05.Cmd (Val ops host)
open SvelteRender.Pkg11Bindings06
open SvelteRender.Pkg11Bindings06.Cmd (uniq uniq_nodup)
open Cmd (sel)

/-- An option with a `value` attribute, and with its value as its key. -/
def opt (v : Val) (selected : Bool := false) : Val × OptT Val := (v, ⟨some v, [.text "t"], false, false, selected⟩)

/-- The options that the variable 1 has in its array, and an option `s` with the attribute `selected`. -/
def options (σ : Store Val) : List (Val × OptT Val) :=
  uniq ((match σ 1 with | .arr _ xs => xs.map opt | _ => []) ++ [opt (.str "s") true])

/-- `<select value={v0}>`, `<select multiple value={v0}>`, `<select {...{ value: v0, title: v2 }}>`,
    `<select {...{ title: v2 }}>`, `<select defaultValue={v0}>`, `<select multiple defaultValue={v0}>` and
    `<select multiple={v0} title={v2}>`. -/
def plain : SelT Val := ⟨[.attr "value" (· 0)], true, options⟩
@[inherit_doc plain] def multi : SelT Val := ⟨[.flag "multiple", .attr "value" (· 0)], true, options⟩
@[inherit_doc plain] def spread : SelT Val := ⟨[.spread (fun σ => [("value", σ 0), ("title", σ 2)])], true, options⟩
@[inherit_doc plain] def bare : SelT Val := ⟨[.spread (fun σ => [("title", σ 2)])], true, options⟩
@[inherit_doc plain] def dflt : SelT Val := ⟨[.attr "defaultValue" (· 0)], true, options⟩
@[inherit_doc plain] def dfltMulti : SelT Val := ⟨[.flag "multiple", .attr "defaultValue" (· 0)], true, options⟩
@[inherit_doc plain] def dyn : SelT Val := ⟨[.attr "multiple" (· 0), .attr "title" (· 2)], true, options⟩

def ab : Val := .arr 1 [.str "a", .str "b"]
def bc : Val := .arr 2 [.str "b", .str "c"]
/-- The variables: `v`, the array `ab`, and `t`. -/
def σ (v : Val) : Store Val := fun n => if n = 0 then v else if n = 1 then ab else .str "t"

/-- The selectedness and the `selected` attributes of the options after a run. -/
def sels (T : SelT Val) (v : Val) (l : List (Step Val)) : List Bool := (after sel T (σ v) l).st.opts.map (·.sel)
@[inherit_doc sels] def marks (T : SelT Val) (v : Val) (l : List (Step Val)) : List Bool := (after sel T (σ v) l).st.opts.map (·.dflt)

/-- `Keyed`: the options of every template of the executable have keys of their own. -/
theorem keyed (items : List (Item Val)) (s : Bool) : Keyed ⟨items, s, options⟩ := fun _ => uniq_nodup _

example : Keyed plain ∧ Keyed multi ∧ Keyed spread ∧ Keyed bare ∧ Keyed dflt := ⟨keyed _ _, keyed _ _, keyed _ _, keyed _ _, keyed _ _⟩

/-- `live`, and a constant `multiple` attribute (`select_always`). -/
example : plain.live = true ∧ multi.live = true ∧ spread.live = true := by decide
example : (∀ σ, multOf sel.J (plain.attrsOf sel.J σ) = false) ∧ ∀ σ, multOf sel.J (multi.attrsOf sel.J σ) = true := ⟨fun _ => rfl, fun _ => rfl⟩

/-- `NoValue` in both forms, and `NoDefault` (`no_value`, `multiple_later`). -/
example : NoValue sel bare ∧ NoDefault sel bare := ⟨.inl fun _ => rfl, fun _ => rfl⟩
example : NoValue sel ⟨[.spread (fun _ => [("value", .undef)])], true, options⟩ := .inr fun _ => ⟨.undef, rfl, rfl⟩
example : NoValue sel dflt ∧ NoValue sel dfltMulti ∧ NoValue sel dyn ∧ NoDefault sel dyn := ⟨.inl fun _ => rfl, .inl fun _ => rfl, .inl fun _ => rfl, fun _ => rfl⟩

/-- `option_value` and `option_implicit`: options with a value and without, an attribute with undefined. -/
def kinds : SelT Val := ⟨[], true, fun σ =>
  [(.num 0, ⟨some (σ 0), [.text "t"], false, false, false⟩), (.num 1, ⟨none, [.expr (σ 0)], false, false, false⟩)]⟩
#guard (after sel kinds (σ (.num 7)) []).st.opts.map (fun o => (o.ov sel.J, o.valueProp)) = [(.num 7, "7"), (.num 7, "7")]
#guard (after sel kinds (σ .undef) []).st.opts.map (fun o => (o.ov sel.J, o.valueProp)) = [(.undef, ""), (.undef, "")]

/-- `select_initial`, `select_updated`: a match, no match and null, over the `selected` attribute of the last option. -/
example : Settable sel false (.str "b") ∧ Settable sel true ab := ⟨nofun, fun _ => ⟨rfl, rfl⟩⟩
#guard sels plain (.str "b") [] = [false, true, false]
#guard sels plain .null [] = [false, false, false]
#guard sels plain (.str "b") [.assign 0 (.str "a"), .flush] = [true, false, false]
#guard sels multi ab [] = [true, true, false]
#guard sels multi ab [.assign 0 (.arr 3 []), .flush] = [false, false, false]

/- `select_updated`, the second case: another attribute of the spread attribute has changed after a choice of the user. -/
#guard sels spread (.str "b") [.pick [0], .flush] = [true, false, false]
#guard sels spread (.str "b") [.pick [0], .assign 2 (.str "u"), .flush] = [false, true, false]
#guard (after sel spread (σ (.str "b")) [.assign 2 (.str "u")]).st.attrs ≠
  carry sel.J (after sel spread (σ (.str "b")) []).st.attrs (spread.attrsOf sel.J (after sel spread (σ (.str "b")) [.assign 2 (.str "u")]).vars)

/- `select_undefined`: a value that becomes undefined selects none; a value whose property goes away becomes null. -/
#guard sels plain (.str "b") [.assign 0 .undef, .flush] = [false, false, false]
/-- `<select {...(v0 ? { value: v0 } : {})}>`. -/
def gone : SelT Val := ⟨[.spread (fun σ => if ops.toBool (σ 0) then [("value", σ 0)] else [])], true, options⟩
#guard get "value" (gone.attrsOf sel.J (σ .null)) = none
#guard sels gone (.str "b") [.assign 0 .null, .flush] = [false, false, false]

/- `select_options` and `select_always`: options are inserted, moved and removed. -/
#guard sels plain (.str "c") [] = [false, false, false]
#guard sels plain (.str "c") [.assign 1 bc, .tick] = [false, true, false]
#guard sels plain (.str "b") [.pick [0], .assign 1 bc, .tick] = [true, false, false]
example : [Step.assign 1 bc, .flush, .tick].all Step.quiet = true := rfl

/- `multiple_nullish` and `multiple_invalid`: nothing is due after a mount, and the value changes. -/
#guard (after sel multi (σ ab) []).st.pend = false
#guard sels multi ab [.assign 0 .null, .tick] = [true, true, false]
#guard sels multi ab [.assign 0 (.num 5), .tick] = [true, true, false]
#guard (after sel multi (σ ab) [.assign 0 .null, .tick]).warns = 0
#guard (after sel multi (σ ab) [.assign 0 (.num 5), .tick]).warns = 1
#guard sels multi .null [] = [false, false, true]

/- `no_value`: the selection of the `selected` attribute, kept when options change. -/
#guard sels bare .null [] = [false, false, true]
#guard sels bare .null [.pick [1], .assign 2 (.str "u"), .assign 1 bc, .tick] = [true, false, false]

/- `multiple_initial`, `multiple_later`: the attribute comes and goes. -/
#guard sels dyn (.bool true) [.pick [0, 1], .assign 0 (.bool false), .tick] = [false, true, false]
#guard sels dyn (.bool false) [.pick [0], .assign 0 (.bool true), .tick] = [true, false, false]
#guard (after sel dyn (σ (.bool false)) [.pick [0], .assign 0 (.bool true), .tick]).st.mult
#guard (after sel dyn (σ (.bool true)) []).st.opts.map (·.key) = (dyn.opts (σ (.bool true))).map (·.1)

/-! ## The default value -/

example : dfltValid sel false (.str "b") = true ∧ dfltValid sel true ab = true ∧ dfltValid sel true .null = true := by decide

/-- A template whose options have no `selected` attribute (`default_initial`, `default_inserted`). -/
def dplain : SelT Val := { dflt with opts := fun σ => uniq (match σ 1 with | .arr _ xs => xs.map opt | _ => []) }
example : Keyed dplain := fun _ => uniq_nodup _
#guard (dplain.opts (σ (.str "b"))).all (fun kt => !kt.2.selAttr)
#guard (dplain.opts (σ (.str "b"))).any (fun kt => dfltMatch sel false (.str "b") (mkOpt sel.J kt.1 kt.2))
#guard sels dplain (.str "b") [] = [false, true]
#guard marks dplain (.str "b") [.assign 0 (.str "a"), .tick] = [true, false]
#guard marks dfltMulti ab [.tick] = [true, true, false]

/- `default_change` and `default_reset`: the marks move and the selection stays until the reset. -/
#guard sels dplain (.str "b") [.assign 0 (.str "a"), .flush] = [false, true]
#guard sels dplain (.str "b") [.assign 0 (.str "a"), .tick, .reset] = [true, false]
#guard applies sel dplain (after sel dplain (σ (.str "b")) []).st.attrs (dplain.attrsOf sel.J (σ (.str "a"))) = false

/- `default_inserted`: a matching option is inserted, and selected also after a choice of the user; `default_not_inserted`:
    otherwise the choice stays. -/
#guard sels dplain (.str "c") [.pick [1], .assign 1 bc, .tick] = [false, true]
#guard sels dplain (.str "z") [.pick [1], .assign 1 bc, .tick] = [true, false]
#guard sels dfltMulti bc [.pick [0], .assign 1 (.arr 4 [.str "a", .str "c"]), .tick] = [true, true, false]
#guard (after sel dplain (σ (.str "c")) [.pick [1]]).st.pend = false
example : MarksEq sel false (.str "z") (render sel.J (after sel dplain (σ (.str "z")) [.pick [1]]).st.opts (dplain.opts (σ (.str "z")))) := by
  unfold MarksEq; decide +kernel

/-! ## Attributes that occur together -/

/-- `<select multiple value={v0} defaultValue={['b', 'c']}>`: `multiple_nullish_flush` and `multiple_invalid_flush` next to a default value. -/
def both : SelT Val := ⟨[.flag "multiple", .attr "value" (· 0), .attr "defaultValue" (fun _ => bc)], true, options⟩
#guard sels both (.arr 5 [.str "a"]) [.assign 0 .null, .flush] = [true, false, false]
#guard sels both (.arr 5 [.str "a"]) [.assign 0 (.num 5), .flush] = [true, false, false]
#guard (after sel both (σ (.arr 5 [.str "a"])) [.assign 0 (.num 5), .flush]).warns = 1

/- `multiple_change`: the attribute comes and goes next to a default value. -/
def dynDflt : SelT Val := ⟨[.attr "multiple" (· 0), .attr "defaultValue" (fun _ => bc)], true, options⟩
#guard sels dynDflt (.bool false) [.pick [0], .assign 0 (.bool true), .flush] = [true, false, false]
#guard sels dynDflt (.bool true) [.pick [0], .assign 0 (.bool false), .flush] = [true, false, false]
#guard (after sel dynDflt (σ (.bool false)) [.pick [0], .assign 0 (.bool true), .flush]).st.mult

/- `select_options_undefined`: the first option whose value is undefined, or none. -/
#guard sels plain (.str "b") [.assign 0 .undef, .flush, .assign 1 (.arr 6 [.str "a", .undef]), .tick] = [false, true, false]
#guard sels plain (.str "b") [.assign 0 .undef, .flush, .pick [0], .assign 1 bc, .tick] = [false, false, false]

/-- `inserted_selected`: an option `s` with the `selected` attribute is inserted before the others, also before the one that the user
    has chosen. -/
def late : SelT Val := ⟨bare.items, true, fun σ =>
    uniq ((if ops.toBool (σ 0) then [opt (.str "s") true] else []) ++ (match σ 1 with | .arr _ xs => xs.map opt | _ => []))⟩
#guard sels late .null [.pick [1]] = [false, true]
#guard sels late .null [.pick [1], .assign 0 (.bool true), .tick] = [true, false, false]
example : NoValue sel late ∧ NoDefault sel late ∧ Keyed late := ⟨.inl fun _ => rfl, fun _ => rfl, fun _ => uniq_nodup _⟩

/- `default_marks_flush`, `default_initial_single` and `default_initial_multiple`: the option `s` has the `selected` attribute itself and
   loses it. -/
#guard marks dflt (.str "b") [.assign 0 (.str "a"), .flush] = [true, false, false]
#guard (after sel dflt (σ (.str "b")) [.assign 0 (.str "a"), .flush]).st.pend = false
#guard sels dflt (.str "b") [] = [false, true, false] && marks dflt (.str "b") [] = [false, true, false]
#guard sels dflt (.str "s") [] = [false, false, true]
#guard sels dfltMulti ab [] = [true, true, false]

/-! ## The textarea element -/

/-- `area_dynamic_value`: the String of a String is itself, and a String is not undefined or null. -/
theorem str_text (s : String) : propText ops (ops.str s) = s ∧ ops.nullish (ops.str s) = false := ⟨rfl, rfl⟩

/-- The text of a `textarea` after a run. -/
def text (T : AreaT Val) (v : Val) (l : List (AStep Val)) : String := (aafter ops (host []) T (σ v) l).st.el.val (host [])
#guard text ⟨.content [.text "\n\nst"], none⟩ .null [.reset] = "\nst"
#guard text ⟨.content [.text "\na", .expr (· 0)], none⟩ (.num 1) [.assign 0 (.num 2), .flush] = "a2"
#guard text ⟨.value [.expr (· 0)], none⟩ (.str "x") [.edit "typed", .flush] = "typed"
#guard text ⟨.value [.expr (· 0)], none⟩ (.str "x") [.edit "typed", .assign 0 .null, .flush] = ""
#guard text ⟨.content [], some (· 0)⟩ (.str "d") [.assign 0 (.str "e"), .flush] = "e"
/-- `area_value` and `area_nullish`: the default value counts as long as the value has been undefined or null from the start. -/
example : ops.nullish (chunksVal ops (σ (.str "x")) [.expr (· 0)]) = false ∧
    ∀ τ, ops.nullish (chunksVal ops τ [.expr (fun _ => Val.null)]) = true := ⟨rfl, fun _ => rfl⟩
#guard text ⟨.value [.expr (fun _ => .null)], some (· 0)⟩ (.str "d") [.assign 0 (.str "e"), .flush] = "e"
#guard text ⟨.value [.expr (· 0)], some (fun _ => .str "d")⟩ .null [] = "d"
#guard text ⟨.value [.expr (· 0)], some (fun _ => .str "d")⟩ .null [.assign 0 (.str "x"), .flush, .assign 0 .null, .flush] = ""

/-! ## Rich content -/

/-- `<option><b>x</b></option>` in a `select`: a host without support drops the `b` from the HTML (`option_stripped`), and the client
    creates it. -/
def rich : List RNode := [.el "select" [] [.el "option" [] [.el "b" [] [.text "x"]]]]
#guard isRich "option" [.el "b" [] [.text "x"]] && !isRich "option" [.text "x"] && isRich "select" [.text "x"] &&
  isRich "optgroup" [.block [.el "div" [] []]] && !isRich "select" [.block [.el "optgroup" [] []]]
#guard !isRich "select" [.text " \n", .expr "x", .block [.expr "y"]] && !isRich "option" [.expr "x"] && isRich "option" [.other []]
#guard elemsL (parseL false .body (treeL rich)) = 2 && elemsL (parseL true .body (treeL rich)) = 3 && elemsL (createL false .body rich) = 3

/-- `selected_clone` and `selected_plain`: with support, the content follows the selection; without, it is that of the template. -/
def sc : SC Val String := ⟨plain, fun _ k => propText ops k, fun _ => "own", ""⟩
#guard (srun true sel sc (σ (.str "b")) [.assign 0 (.str "a"), .tick]).clone = "a"
#guard (srun false sel sc (σ (.str "b")) [.assign 0 (.str "a"), .tick]).clone = "own"

end SvelteRender.Pkg02Markup14.Examples
