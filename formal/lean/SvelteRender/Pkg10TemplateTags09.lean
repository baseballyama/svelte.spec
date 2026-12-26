/-
  Annex D.6 (SvelteRender), package 10-template-tags-09: snippet parameters with default values and
  binding patterns (sec-rendersnippet step 3).

  A parameter of a snippet is a binding pattern (`Pat`, with default values, nested patterns, computed keys
  and rest elements) of the values and expressions of package 09-control-flow-06. As the reference compiler
  does, `paramsOf` gives each name of a parameter an expression of its own, which is evaluated when the name is
  read: from the argument of the render tag it follows the path of the name in the pattern (`Pat.paths`,
  `walk`). The machine of package 10-template-tags-06 (`mF`, `uF`, `sF`, `paramScope`) runs with these
  parameters, so the body of a snippet, its instances and its updates are those of that package.

  * `part`: the evaluation of one name of a pattern. In a default value and in a computed key, a name that the
    pattern declares before is evaluated by its own expression; the other names of the pattern and those of
    the later parameters are `late`; every other name is read in the snippet scope, which has the earlier
    parameters and the scope that the snippet closes over.
  * `Late`, `lateOf`: a late name is a ReferenceError on the server and in development mode, and has an
    unspecified value on the client outside development mode (snippet.params.defaults-tdz,
    snippet.params.defaults-tdz.lazy).
  * `ops`: the values as the values of the machine; a snippet is a reference `ref n`.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06Client
import SvelteRender.Pkg10TemplateTags06Core
import SvelteRender.Pkg10TemplateTags06Effects

namespace SvelteRender.Pkg10TemplateTags09

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers askQ evalE evalL evalPs lookE keyP coerceP getP ownP listP
  restObj dropV propOf iterate nullish truthy toText typeError referenceError noSlot Pat Props Elems Step Late
  out asks)
open SvelteRender.Pkg10TemplateTags06 (Rd Nd In Sn Hp St Ops Param paramScope eval envLook)

set_option autoImplicit false

/-- A computation on the values (sec-annex-d-render-javascript). -/
abbrev P := SvelteRender.Pkg09ControlFlow06.Prog

/-! ## The expression of a name -/

/-- The property keys that precede a rest element (ECMA-262 14.3.3.1). `look n` reads a name in an expression
    before which the pattern declares `n` names. -/
def keysP (look : Nat → String → P Val) : List (Nat × Pkg09ControlFlow06.Key) → P (List PKey)
  | [] => pure []
  | (n, k) :: ks => do
    let k' ← keyP (look n) k
    let ks' ← keysP look ks
    pure (k' :: ks')

/-- One step from a value to a part of it (sec-rendersnippet step 3.b, snippet.params.destructuring): a
    property, the object of a rest element, a value of the iterator, the array of a rest element, or the value
    itself with a default value, which is evaluated only when the value is undefined
    (snippet.params.defaults). An object pattern throws for a nullish value before it evaluates a key, and an
    array pattern for a value without an iterator (snippet.params.destructuring-nullish). -/
def stepP (look : Nat → String → P Val) : Step → Val → P Val
  | .prop n k, v => do
    let o ← coerceP v
    let k' ← keyP (look n) k
    getP o k'
  | .rest ks, v => do
    let o ← coerceP v
    let ks' ← keysP look ks
    let c ← ownP o
    pure (restObj c ks')
  | .elem i, v => do
    let l ← listP v
    pure (propOf l (.idx i))
  | .elems i, v => do
    let l ← listP v
    pure (dropV l i)
  | .dflt n e, .undef => evalE (look n) e
  | .dflt _ _, v => .ret v

/-- The steps of a path, in order. -/
def walk (look : Nat → String → P Val) : List Step → Val → P Val
  | [], v => .ret v
  | s :: π, v => do
    let w ← stepP look s v
    walk look π w

/-- Read a name that is not one of the `n` names that the pattern declares before: `late` when the pattern or a
    later parameter declares it (`all`), and otherwise a name of the scope (snippet.params.defaults-tdz). -/
def freeQ (all : List String) (x : String) : P Val := if all.contains x then askQ (.late x) else askQ (.glob x)

/-- The value of the name number `j` of a pattern whose names have the paths `paths` (sec-rendersnippet
    step 3.b): the argument, and then the steps of the path. -/
def part (paths : List (String × List Step)) (all : List String) (j : Nat) : P Val :=
  match paths[j]? with
  | none => .throw noSlot
  | some (_, π) => do
    let v ← askQ .elem
    walk (fun n x => match (paths.take n).findIdx? (fun q => q.1 == x) with
      | some i => if _h : i < j then part paths all i else .throw noSlot
      | none => freeQ all x) π v
termination_by j

/-! ## Parameters of the machine -/

/-- What the evaluation of an expression reads: `elem` is the argument, which `paramScope` binds to the empty
    name; no identifier is empty. The objects of the model are their contents, so there is no heap. -/
def toRd {α : Type} (l : Late) : P α → Rd Val α
  | .ret a => .ret a
  | .throw e => .err e
  | .note _ k => toRd l k
  | .ask .elem k => .read "" (fun v => toRd l (k v))
  | .ask (.glob x) k => if x = "" then .err referenceError else .read x (fun v => toRd l (k v))
  | .ask (.late x) k => match l.answer x with
    | .ok v => toRd l (k v)
    | .error e => .err e
  | .ask (.slot _) _ => .err noSlot
  | .ask (.get _ _) _ => .err (.err "unsupported object")
  | .ask (.own _) _ => .err (.err "unsupported object")

/-- The names of a parameter with their expressions (sec-rendersnippet step 3.b); `later` are the names of the
    parameters after it. -/
def paramOf (l : Late) (later : List String) (p : Pat) : Param Val :=
  (p.paths [] 0).zipIdx.map fun (q, j) => (q.1, toRd l (part (p.paths [] 0) (p.names ++ later) j))

/-- The parameters of a snippet block (sec-rendersnippet step 3). -/
def paramsOf (l : Late) : List Pat → List (Param Val)
  | [] => []
  | p :: ps => paramOf l (ps.flatMap Pat.names) p :: paramsOf l ps

/-- The side that renders: the server or the client (sec-ssr). -/
inductive Side where
  | server
  | client
deriving DecidableEq

/-- What a late name gives (sec-rendersnippet step 3.c): a ReferenceError on the server and in development mode
    (snippet.params.defaults-tdz); on the client outside development mode a value `L x` that the specification
    does not fix (snippet.params.defaults-tdz.lazy, sec-annex-e-10-template-tags-list). -/
def lateOf (side : Side) (dev : Bool) (L : String → Val) : Late := match side, dev with
  | .client, false => .lenient L
  | _, _ => .strict

/-- The operations of the machine on the values (sec-annex-d-render-javascript). -/
def ops : Ops Val where
  undef := .undef
  unbound _ := referenceError
  notSnippet := typeError
  truthy := truthy
  nullish := nullish
  text v := if nullish v then "" else toText v
  list v := (iterate v).getD []
  snip? v := match v with | .ref n => some n | _ => none
  ofSnip := .ref
  index i := .int i

/-- Snippets are values of the machine (sec-snippet-values). -/
theorem ops_lawful : ops.Lawful := fun _ => rfl

instance : DecidableEq Val := fun a b => decidable_of_iff _ (Pkg09ControlFlow06.Val.beq_iff a b)

/-! ## Evaluation -/

/-- What an evaluation reads, in order, and its completion, where `ρ` gives what reading a name reads and yields
    (sec-get). -/
def rn {α : Type} (l : Late) (ρ : String → Pkg10TemplateTags06.Res Val Val) (m : P α) :
    Pkg10TemplateTags06.Res Val α := (toRd l m).run ρ

/-- The answers to the questions of an expression of a parameter: the argument `arg`, and the names in the scope
    `S`. -/
def rhoOf (σ : List Val) (S : Pkg10TemplateTags06.Env Val) (arg : Pkg10TemplateTags06.Res Val Val) :
    String → Pkg10TemplateTags06.Res Val Val :=
  fun x => if x = "" then arg else envLook ops σ S x

/-- The names that are not initialized while the parameter number `i` is evaluated (sec-rendersnippet
    step 3.c): its own ones, unless the pattern has declared them before, and those of the later parameters. -/
def allOf (ps : List Pat) (i : Nat) : List String :=
  ((ps[i]?).map Pat.names).getD [] ++ (ps.drop (i + 1)).flatMap Pat.names

/-- The names that the parameters bind. -/
def boundNames (ps : List Pat) : List String := ps.flatMap Pat.names

/-- The snippet scope (sec-rendersnippet steps 2 and 3): `E` is the scope of the render tag, `clo` the one that
    the snippet closes over. -/
def scopeOf (l : Late) (ps : List Pat) (E : Pkg10TemplateTags06.Env Val) (args : List (Rd Val Val))
    (clo : Pkg10TemplateTags06.Env Val) : Pkg10TemplateTags06.Env Val :=
  paramScope ops E (paramsOf l ps) args clo

/-- What the argument number `i` of the render tag reads and yields in the scope `E` of the tag; `undefined`
    without one (snippet.params.values). -/
def argRes (σ : List Val) (E : Pkg10TemplateTags06.Env Val) (args : List (Rd Val Val)) (i : Nat) :
    Pkg10TemplateTags06.Res Val Val := eval ops σ E (Pkg10TemplateTags06.argOf ops args i)

/-- The evaluation of the default value `e` of the parameter number `i` in the snippet scope
    (snippet.params.defaults): a name that is not initialized is late, and every other name is read as the body
    of the snippet reads it. -/
def dfltRes (l : Late) (σ : List Val) (ps : List Pat) (S : Pkg10TemplateTags06.Env Val) (i : Nat) (e : TE) :
    Pkg10TemplateTags06.Res Val Val :=
  rn l (rhoOf σ S ([], .ok .undef)) (evalE (lookE (allOf ps i) []) e)

end SvelteRender.Pkg10TemplateTags09
