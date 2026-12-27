/-
  Annex D.6 (SvelteRender), work package 02-markup-14: a `select` element whose value, default value and `multiple` attribute
  are given by attributes and spread attributes (sec-select-option-value).

  * `Item`, `attrsOf`, `carry`: the items of the start tag, the merged attributes in a state, and the properties that disappear.
  * `SelT`: a `select` of the template. Its options in each state are those of work package 11-bindings-06 (`OptT`), with the
    option elements `Opt`, the host algorithms (`askReset`, `choose`, `setSelAttr`, `resetOpts`, `pick`), SelectOptions
    (`selectOptions`) and the default value (`applyDefault`) of that package.
  * `render`: the option elements after an update; `changed`: whether options were added, removed, moved or given another value.
  * `mountSel`, `updateSel`, `observe`: the creation of the element, an update, and the microtask that follows a change of the options.
  * `Pg`, `Step`, `run`: a page with the element, and the steps of a program and its user.

  The command `form-controls` (`Pkg02Markup14Command.lean`) runs these definitions.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg11Bindings06Default

namespace SvelteRender.Pkg02Markup14

open SvelteRender.Pkg11Bindings05 (JsOps Store)
open SvelteRender.Pkg11Bindings06

variable {V : Type}

/-! ## The attributes -/

/-- An item of the start tag of a `select`: an attribute whose value has an expression, a text-only attribute, an attribute
    without a value, or a spread attribute with the properties of its object (sec-attributes-syntax, sec-spread-attributes). The
    names are `value`, `defaultValue`, `multiple` and those of other attributes in their normalized form. -/
inductive Item (V : Type) where
  | attr (name : String) (f : Store V → V)
  | text (name s : String)
  | flag (name : String)
  | spread (f : Store V → List (String × V))

/-- The attributes that an item gives in the state `σ` (sec-applyspreadattributes step 2). The empty String as value of
    `multiple={...}` is falsy (attr.runtime.boolean); as the text of an attribute and as a spread property it counts as true
    (attr.runtime.static, attr.spread.boolean-string), which `multOf` says. -/
def Item.eval [DecidableEq V] (J : JsOps V) (σ : Store V) : Item V → List (String × V)
  | .attr n f => [(n, if n = "multiple" ∧ f σ = J.str "" then J.bool false else f σ)]
  | .text n s => [(n, J.str s)]
  | .flag n => [(n, J.bool true)]
  | .spread f => f σ

/-- The value of the attribute `n`: that of the last one with this name (sec-spread-attributes). -/
def get (n : String) (l : List (String × V)) : Option V := (l.reverse.find? (fun p => p.1 = n)).map (·.2)

/-- The attributes after an update: those of `next`, and null for each name that only `prev` has (sec-applyspreadattributes
    step 3). -/
def carry (J : JsOps V) (prev next : List (String × V)) : List (String × V) :=
  (prev.filter (fun p => (get p.1 next).isNone)).map (fun p => (p.1, J.null)) ++ next

/-- Whether the `multiple` attribute is present for the attributes `l`. -/
def multOf [DecidableEq V] (J : JsOps V) (l : List (String × V)) : Bool :=
  match get "multiple" l with
  | some v => J.toBool v || decide (v = J.str "")
  | none => false

/-- The names of attributes that a `select` element does not get as DOM attributes (html.select.value,
    html.select.default-value). -/
def notDom (n : String) : Bool := n = "value" || n = "defaultValue"

/-- The DOM attributes of the element (sec-applyattribute steps 10 to 14): each name once, with the String of its value, and none
    for undefined and null; `multiple` is a boolean attribute. -/
def domAttrs [DecidableEq V] (J : JsOps V) (l : List (String × V)) : List (String × String) :=
  ((l.map (·.1)).eraseDups.filter (fun n => !notDom n)).filterMap (fun n =>
    if n = "multiple" then (if multOf J l then some (n, "") else none)
    else ((get n l).bind (Pkg11Bindings05.attrText J)).map (fun s => (n, s)))

/-- A `select` of the template: the items of its start tag, whether its display size is 1 without `multiple`, and its options
    with their keys in each state. -/
structure SelT (V : Type) where
  items : List (Item V)
  size1 : Bool
  opts : Store V → List (V × OptT V)

/-- The merged attributes in the state `σ`. -/
def SelT.attrsOf [DecidableEq V] (J : JsOps V) (T : SelT V) (σ : Store V) : List (String × V) := T.items.flatMap (Item.eval J σ)

def Item.isSpread : Item V → Bool
  | .spread _ => true
  | _ => false

/-- Whether the element has a spread attribute. -/
def SelT.spread (T : SelT V) : Bool := T.items.any Item.isSpread

/-- Whether the value is given by an expression or can be given by a spread attribute. For a text-only `value` it is
    implementation-defined whether the selection follows a change of the options (html.select.value-update, Annex E); here it
    does not. -/
def SelT.live (T : SelT V) : Bool := T.items.any (fun i => match i with
  | .attr n _ => n = "value"
  | .spread _ => true
  | _ => false)

/-! ## The options -/

/-- An option element without what the host and its user change: the `selected` attribute, the selectedness and the
    dirtiness. -/
def fix (o : Opt V) : Opt V := { o with dflt := false, sel := false, dirty := false }

/-- The value of an option of the template for matching (html.option.value, html.option.implicit-value,
    bind.select.option-text-value): that of its `value` attribute, not converted; else that of its single expression tag; else its
    text as a String. -/
def optVal (J : JsOps V) (t : OptT V) : V := (mkOpt J J.null t).ov J

section
variable [DecidableEq V]

/-- The option elements for the options `ts` of the template (each.keyed.reuse): an element with the key is kept, with its
    selectedness and its `selected` attribute, and gets the current value, text and disabledness; others are created. -/
def render (J : JsOps V) (old : List (Opt V)) (ts : List (V × OptT V)) : List (Opt V) :=
  ts.map (fun kt => match old.find? (fun o => o.key = kt.1) with
    | some o => { mkOpt J kt.1 kt.2 with dflt := o.dflt, sel := o.sel, dirty := o.dirty }
    | none => mkOpt J kt.1 kt.2)

/-- Whether options were added, removed or moved, or an option was given another value (html.select.value-update). -/
def changed (J : JsOps V) (old new : List (Opt V)) : Bool :=
  decide (old.map (·.key) ≠ new.map (·.key)) || decide (old.map (·.ov J) ≠ new.map (·.ov J))

/-! ## The element -/

/-- The state of the element: its options, whether it has the `multiple` attribute, its attributes as they were applied last, the
    value that the runtime matches the options with when they change, and whether they have changed since the last such match. -/
structure SelSt (V : Type) where
  opts : List (Opt V)
  mult : Bool
  attrs : List (String × V)
  cur : Option V
  pend : Bool

/-- The value of the element that counts: none without a `value` attribute, or if its value is undefined. -/
def known (S : SelOps V) (l : List (String × V)) : Option V := (get "value" l).filter (fun v => !S.isUndef v)

/-- The options after the `defaultValue` attribute, if there is one, has been applied (html.select.default-value). -/
def withDflt (S : SelOps V) (m size1 preserve : Bool) (l : List (String × V)) (os : List (Opt V)) : List (Opt V) :=
  match get "defaultValue" l with
  | some d => applyDefault S m size1 preserve d os
  | none => os

/-- The options after the value `v`, if there is one, has been applied (html.select.value), and whether
    `select_multiple_invalid_value` is emitted. -/
def withValue (S : SelOps V) (m mounting : Bool) (v : Option V) (os : List (Opt V)) : List (Opt V) × Bool :=
  match v with
  | some v => selectOptions S m v mounting os
  | none => (os, false)

/-- The creation of the element: the options are created and the host selects by their `selected` attributes; then the default
    value is applied, then the value. A value that is undefined is not applied (implementation-defined without `multiple`,
    Annex E). -/
def mountSel (S : SelOps V) (T : SelT V) (σ : Store V) : SelSt V × Bool :=
  let l := T.attrsOf S.J σ
  let m := multOf S.J l
  let os := askReset m T.size1 ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2))
  let r := withValue S m true (known S l) (withDflt S m T.size1 false l os)
  (⟨r.1, m, l, if T.live then known S l else none, false⟩, r.2)

/-- Whether an update applies the value (html.select.value-update, html.select.spread): it has changed, or it is not undefined
    and an attribute of an element with a spread attribute has changed. -/
def applies (S : SelOps V) (T : SelT V) (old new : List (String × V)) : Bool :=
  decide (known S new ≠ known S old) || (T.spread && decide (new ≠ old) && (known S new).isSome)

/-- What the host does when options are inserted (HTML): in a `select` without `multiple`, an option that is selected when it is added
    deselects all others, so if one of the options that are not in `old` is selected, those of `old` no longer are. -/
def arrive (m : Bool) (old os : List (Opt V)) : List (Opt V) :=
  if !m && os.any (fun o => o.sel && !old.any (fun x => x.key = o.key)) then
    os.map (fun o => if old.any (fun x => x.key = o.key) then o.off else o)
  else os

/-- The options after an update of the options and of the `multiple` attribute to `m`: the host runs its algorithm if options were
    added, removed or moved, or if the attribute was changed (it does nothing with the attribute). -/
def listed (S : SelOps V) (T : SelT V) (σ : Store V) (m : Bool) (s : SelSt V) : List (Opt V) :=
  let os := render S.J s.opts (T.opts σ)
  if moved s.opts (T.opts σ) || m != s.mult then askReset m T.size1 (arrive m s.opts os) else os

/-- The options after an update of the default value to that of the attributes `l`: a default value that has changed is applied, and
    keeps the selection (html.select.default-value). -/
def defaulted (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (String × V)) (s : SelSt V) : List (Opt V) :=
  let os := listed S T σ (multOf S.J l) s
  if get "defaultValue" l = get "defaultValue" s.attrs ∧ multOf S.J l = s.mult then os
  else withDflt S (multOf S.J l) T.size1 true l os

/-- An update of the element to the state `σ`: its options and its `multiple` attribute, then the default value, then the value. -/
def updateSel (S : SelOps V) (T : SelT V) (σ : Store V) (s : SelSt V) : SelSt V × Bool :=
  let l := carry S.J s.attrs (T.attrsOf S.J σ)
  let r := if applies S T s.attrs l then withValue S (multOf S.J l) false (get "value" l) (defaulted S T σ l s)
    else (defaulted S T σ l s, false)
  (⟨r.1, multOf S.J l, l, if T.live && applies S T s.attrs l then get "value" l else s.cur,
    s.pend || changed S.J s.opts (render S.J s.opts (T.opts σ))⟩, r.2)

/-- The microtask after the options have changed: the default value is applied to them, then the current value
    (html.select.value-update, html.select.default-value). -/
def observe (S : SelOps V) (T : SelT V) (s : SelSt V) : SelSt V × Bool :=
  if s.pend then
    let r := withValue S s.mult false s.cur (withDflt S s.mult T.size1 false s.attrs s.opts)
    ({ s with opts := r.1, pend := false }, r.2)
  else (s, false)

/-! ## A page -/

/-- A page: the variables, the state of the last update of the element, the element, and the number of
    `select_multiple_invalid_value` warnings. -/
structure Pg (V : Type) where
  vars : Store V
  seen : Store V
  st : SelSt V
  warns : Nat

/-- The page after `mount` and `flushSync()`. -/
def mount (S : SelOps V) (T : SelT V) (σ : Store V) : Pg V :=
  let r := mountSel S T σ
  ⟨σ, σ, r.1, if r.2 then 1 else 0⟩

/-- `flushSync()` (sec-flush). -/
def flush (S : SelOps V) (T : SelT V) (p : Pg V) : Pg V :=
  let r := updateSel S T p.vars p.st
  ⟨p.vars, p.vars, r.1, if r.2 then p.warns + 1 else p.warns⟩

/-- The microtask of the runtime. -/
def micro (S : SelOps V) (T : SelT V) (p : Pg V) : Pg V :=
  let r := observe S T p.st
  { p with st := r.1, warns := if r.2 then p.warns + 1 else p.warns }

/-- `await tick()` (sec-tick), after which the next task runs. -/
def tick (S : SelOps V) (T : SelT V) (p : Pg V) : Pg V := micro S T (flush S T (micro S T p))

/-- A step: an assignment, a choice of the user in the element, a reset of its form (HTML), a flush, or a tick. -/
inductive Step (V : Type) where
  | assign (b : Nat) (v : V)
  | pick (ks : List Nat)
  | reset
  | flush
  | tick

/-- One step. -/
def step (S : SelOps V) (T : SelT V) (p : Pg V) : Step V → Pg V
  | .assign b v => { p with vars := Pkg11Bindings05.upd p.vars b v }
  | .pick ks => { p with st := { p.st with opts := pick p.st.mult ks p.st.opts } }
  | .reset => { p with st := { p.st with opts := resetOpts p.st.mult T.size1 p.st.opts } }
  | .flush => flush S T p
  | .tick => tick S T p

/-- A run. -/
def run (S : SelOps V) (T : SelT V) (p : Pg V) (l : List (Step V)) : Pg V := l.foldl (step S T) p

end

end SvelteRender.Pkg02Markup14
