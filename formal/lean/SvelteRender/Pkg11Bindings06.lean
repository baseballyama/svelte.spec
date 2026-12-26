/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: the options of a `select`, the selection algorithms of the host,
  and the steps of `bind:value` on a `select`.

  * `OptT`: an option of the template in one state of the component; `Opt`: an `option` element, with its remembered value,
    its `value` attribute, its text, its `disabled` attribute and that of its `optgroup`, its `selected` attribute, its
    selectedness and its dirtiness (HTML).
  * `Opt.ov`: the option value (sec-bind-select, bind.select.option-text-value).
  * `askReset`, `pick`, `setSelAttr`: the selectedness setting algorithm, the setters of the selection and what a change of
    the `selected` attribute does (HTML).
  * `selectOptions` (sec-selectoptions), `readSel` (ReadSelection of sec-bindselectvalue), `applyDefault`
    (bind.select.default-value, html.select.default-value).
  * `renderOpts`, `touched`: an update of the options, and whether the runtime observes it (bind.select.options-change).

  The page that runs them is `SvelteRender/Pkg11Bindings06Page.lean`.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings05Mount

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents SvelteRender.Pkg11Bindings05

variable {V : Type}

/-! ## Options -/

/-- A part of the content of an option in one state: text, or an expression tag with its value. -/
inductive Part (V : Type) where
  | text (s : String)
  | expr (v : V)

/-- An option of the template in one state of the component: the value of its `value` attribute, if it has one, its content,
    whether it has the `disabled` attribute, whether its `optgroup` has it, and whether the template gives it the `selected`
    attribute. -/
structure OptT (V : Type) where
  value : Option V
  kids : List (Part V)
  disabled : Bool
  grpDisabled : Bool
  selAttr : Bool

/-- An `option` element. `mem` is the value remembered for it (html.option.value, html.option.implicit-value), `attr` its
    `value` attribute, `dflt` whether it has the `selected` attribute, `sel` its selectedness and `dirty` its dirtiness
    (HTML). `key` identifies the element. -/
structure Opt (V : Type) where
  key : V
  mem : Option V
  attr : Option String
  text : String
  disabled : Bool
  grpDisabled : Bool
  dflt : Bool
  sel : Bool
  dirty : Bool

/-- ASCII whitespace (Infra). -/
def isWs (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\x0c' || c = '\r'

/-- Replaces each run of ASCII whitespace by one space; the Boolean says whether a run is pending. -/
def collapse : Bool → List Char → List Char
  | _, [] => []
  | sp, c :: cs => if isWs c then collapse true cs else (if sp then [' ', c] else [c]) ++ collapse false cs

/-- Strip and collapse ASCII whitespace (Infra): the `text` property of an option (HTML). -/
def stripCollapse (s : String) : String := String.ofList (collapse false (s.toList.dropWhile isWs))

/-- The text content of an option (DOM). -/
def OptT.text (J : JsOps V) (t : OptT V) : String :=
  String.join (t.kids.map (fun k => match k with | .text s => s | .expr v => exprText J v))

/-- The value that the runtime remembers for an option: that of its `value` attribute, or of its single expression tag
    (html.option.value, html.option.implicit-value). -/
def OptT.mem (t : OptT V) : Option V :=
  match t.value, t.kids with
  | some v, _ => some v
  | none, [.expr v] => some v
  | none, _ => none

/-- The `value` content attribute that a `value` attribute gives: the empty String for undefined and null
    (html.option.value). -/
def OptT.attr (J : JsOps V) (t : OptT V) : Option String := t.value.map (fun v => (attrText J v).getD "")

/-- The `value` property of an option (HTML): its attribute, or its text. -/
def Opt.valueProp (o : Opt V) : String := o.attr.getD (stripCollapse o.text)

/-- **The option value** (sec-bind-select): the remembered value, or else the `value` property
    (bind.select.option-text-value). -/
def Opt.ov (J : JsOps V) (o : Opt V) : V := o.mem.getD (J.str o.valueProp)

/-- Creates the element of an option (HTML: it is selected if it has the attribute). -/
def mkOpt (J : JsOps V) (k : V) (t : OptT V) : Opt V :=
  ⟨k, t.mem, t.attr J, t.text J, t.disabled, t.grpDisabled, t.selAttr, t.selAttr, false⟩

/-! ## The host: selectedness -/

/-- Deselects an option. -/
def Opt.off (o : Opt V) : Opt V := { o with sel := false }

/-- Keeps only the last selected option (HTML, selectedness setting algorithm step 2). -/
def keepLast : List (Opt V) → List (Opt V)
  | [] => []
  | o :: os => (if os.any (·.sel) then o.off else o) :: keepLast os

/-- Selects the first option that is not disabled, itself or by its `optgroup` (HTML, selectedness setting algorithm step
    1). -/
def selectFirst : List (Opt V) → List (Opt V)
  | [] => []
  | o :: os => if !o.disabled && !o.grpDisabled then { o with sel := true } :: os else o :: selectFirst os

/-- The selectedness setting algorithm (HTML) of a `select`: nothing with the `multiple` attribute; otherwise at most one
    option stays selected, and with a display size of 1 one is selected if there is an enabled one. -/
def askReset (mult size1 : Bool) (os : List (Opt V)) : List (Opt V) :=
  if mult then os else if os.any (·.sel) then keepLast os else if size1 then selectFirst os else os

/-- Selects the first option with the property `q` and deselects the others: the setter of `selected` on an option of a single
    `select`; without such an option it is the setter of `selectedIndex` with -1 (HTML). -/
def choose (q : Opt V → Bool) : List (Opt V) → List (Opt V)
  | [] => []
  | o :: os => if q o then { o with sel := true, dirty := true } :: os.map Opt.off else o.off :: choose q os

/-- Adds or removes the `selected` attribute of the option at `k` (HTML): while its dirtiness is false, its selectedness
    follows, and then the selectedness setting algorithm runs. -/
def setSelAttr (mult size1 : Bool) (k : Nat) (on : Bool) (os : List (Opt V)) : List (Opt V) :=
  match os[k]? with
  | none => os
  | some o =>
    if o.dflt == on then os
    else if o.dirty then os.set k { o with dflt := on }
    else askReset mult size1 ((if on && !mult then os.map Opt.off else os).set k { o with dflt := on, sel := on })

/-- The reset algorithm of a `select` (HTML): each option is selected if it has the `selected` attribute, and is no longer
    dirty; then the selectedness setting algorithm runs. -/
def resetOpts (mult size1 : Bool) (os : List (Opt V)) : List (Opt V) :=
  askReset mult size1 (os.map (fun o => { o with sel := o.dflt, dirty := false }))

/-- What a user (or a program) selects: exactly the options at the positions `ks`; in a single `select` the first position of
    `ks`, or none. -/
def pick (mult : Bool) (ks : List Nat) (os : List (Opt V)) : List (Opt V) :=
  os.mapIdx (fun j o =>
    if mult then { o with sel := ks.contains j, dirty := true }
    else { o with sel := ks.head? == some j, dirty := o.dirty || ks.head? == some j })

/-! ## The runtime -/

/-- The operations that the bindings of a `select` need besides `JsOps`: IsArray, and undefined as a test. -/
structure SelOps (V : Type) where
  J : JsOps V
  isArr : V → Bool
  isUndef : V → Bool

/-- **SelectOptions** (sec-selectoptions): the options after it, and whether it emits the warning
    `select_multiple_invalid_value`. -/
def selectOptions (S : SelOps V) (mult : Bool) (v : V) (mounting : Bool) (os : List (Opt V)) : List (Opt V) × Bool :=
  if mult then
    if S.J.nullish v then (os, false)
    else if !S.isArr v then (os, true)
    else (os.map (fun o => { o with sel := S.J.includes v (o.ov S.J), dirty := true }), false)
  else if os.any (fun o => S.J.same (o.ov S.J) v) || !mounting || !S.isUndef v then
    (choose (fun o => S.J.same (o.ov S.J) v) os, false)
  else (os, false)

/-- **ReadSelection** (sec-bindselectvalue step 2) with the query `q`: a new array of the option values of the options that
    match, in tree order; or, for a single `select`, the option value of the first one, else of the first option without the
    `disabled` attribute, else null. `arr` makes the new array. -/
def readSel (J : JsOps V) (arr : List V → V) (mult : Bool) (q : Opt V → Bool) (os : List (Opt V)) : V :=
  if mult then arr ((os.filter q).map (·.ov J))
  else match os.find? q with
    | some o => o.ov J
    | none => match os.find? (fun o => !o.disabled) with
      | some o => o.ov J
      | none => J.null

/-- Whether an option matches the value `d` of a `defaultValue` attribute (bind.select.default-value): it is the same, or for
    `multiple` it is included in it; undefined and null include nothing. -/
def dfltMatch (S : SelOps V) (mult : Bool) (d : V) (o : Opt V) : Bool :=
  if mult then !S.J.nullish d && S.J.includes d (o.ov S.J) else S.J.same (o.ov S.J) d

/-- Gives the first `k` options the `selected` attribute or removes it, one after the other. -/
def markLoop (S : SelOps V) (mult size1 : Bool) (d : V) (os : List (Opt V)) : Nat → List (Opt V)
  | 0 => os
  | k + 1 =>
    let l := markLoop S mult size1 d os k
    match os[k]? with
    | some o => setSelAttr mult size1 k (dfltMatch S mult d o) l
    | none => l

/-- Restores the selection of `os` on `l`. -/
def restore (l os : List (Opt V)) : List (Opt V) :=
  List.zipWith (fun o o0 => if o.sel == o0.sel then o else { o with sel := o0.sel, dirty := true }) l os

/-- Whether a `defaultValue` marks options: for `multiple` it is an array, undefined or null. -/
def dfltValid (S : SelOps V) (mult : Bool) (d : V) : Bool := !mult || S.J.nullish d || S.isArr d

/-- **The `defaultValue` attribute of a `select`** (bind.select.default-value, html.select.default-value): exactly the options
    that match get the `selected` attribute. With `preserve` the selection is kept. -/
def applyDefault (S : SelOps V) (mult size1 preserve : Bool) (d : V) (os : List (Opt V)) : List (Opt V) :=
  if !dfltValid S mult d then os
  else
    let l := markLoop S mult size1 d os os.length
    if preserve then restore l os else l

/-! ## Updates of the options -/

section
variable [DecidableEq V]

/-- Whether the `value` attribute of a kept option is set by an update (sec-bind-select: the runtime observes it). -/
def attrTouched (J : JsOps V) (t : OptT V) (o : Opt V) : Bool :=
  match t.value, o.mem with
  | some v, some w => !(J.strictEq v w)
  | some _, none => true
  | none, _ => false

/-- Updates a kept option: a value that is strictly equal to the remembered one is not set again. -/
def updOpt (J : JsOps V) (t : OptT V) (o : Opt V) : Opt V :=
  let keep : Bool := match t.mem, o.mem with
    | some v, some w => J.strictEq v w
    | none, none => true
    | _, _ => false
  { o with
    mem := if keep then o.mem else t.mem
    attr := if keep then o.attr else t.attr J
    text := t.text J
    disabled := t.disabled
    grpDisabled := t.grpDisabled }

/-- The option elements for the options `ts` of the template: an element with the key is kept and updated, others are
    created. -/
def renderOpts (J : JsOps V) (old : List (Opt V)) (ts : List (V × OptT V)) : List (Opt V) :=
  ts.map (fun kt => match old.find? (fun o => o.key = kt.1) with
    | some o => updOpt J kt.2 o
    | none => mkOpt J kt.1 kt.2)

/-- Whether an update inserts, removes or moves options. -/
def moved (old : List (Opt V)) (ts : List (V × OptT V)) : Bool := old.map (·.key) != ts.map (·.1)

/-- Whether the runtime observes an update of the options (sec-bind-select): options are inserted, removed or moved, or the
    `value` attribute of an option changes. -/
def touched (J : JsOps V) (old : List (Opt V)) (ts : List (V × OptT V)) : Bool :=
  moved old ts || ts.any (fun kt => match old.find? (fun o => o.key = kt.1) with
    | some o => attrTouched J kt.2 o
    | none => true)

end

/-! ## A bound select -/

/-- A `select` of the template with `bind:value`: whether it has the `multiple` attribute, whether its display size is 1, its
    options with their keys in each state of the component, and its `defaultValue` attribute. -/
structure SelCtl (V : Type) where
  mult : Bool
  size1 : Bool
  opts : Store V → List (V × OptT V)
  dflt : Option (Store V → V)

/-- The state of a bound `select`: its options, the current value that the runtime remembers for it (sec-bindselectvalue steps
    3.c and 5.d), and the default value that it applied last. -/
structure Sel (V : Type) where
  opts : List (Opt V)
  current : Option V
  dfltV : Option V

section
variable [DecidableEq V]

/-- The `select` that a client mount creates: its options, then its default value (bind.select.default-value). -/
def createSel (S : SelOps V) (σ : Store V) (c : SelCtl V) : Sel V :=
  let os := askReset c.mult c.size1 ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2))
  match c.dflt with
  | some f => ⟨applyDefault S c.mult c.size1 false (f σ) os, none, some (f σ)⟩
  | none => ⟨os, none, none⟩

/-- Updates a `select` to the state `σ`: its options, then a default value that has changed, which keeps the selection
    (html.select.default-value). -/
def updateSel (S : SelOps V) (σ : Store V) (c : SelCtl V) (s : Sel V) : Sel V :=
  let os := renderOpts S.J s.opts (c.opts σ)
  let os := if moved s.opts (c.opts σ) then askReset c.mult c.size1 os else os
  match c.dflt with
  | some f =>
    if (match s.dfltV with | some d => S.J.strictEq d (f σ) | none => false) then { s with opts := os }
    else { s with opts := applyDefault S c.mult c.size1 true (f σ) os, dfltV := some (f σ) }
  | none => { s with opts := os }

end

end SvelteRender.Pkg11Bindings06
