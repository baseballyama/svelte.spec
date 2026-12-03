/-
  Annex D (SvelteStdlib, area "full"): `SvelteURL` (sec-svelteurl) and `SvelteURLSearchParams`
  (sec-svelteurlsearchparams) in the client variant, observed through the versions of their
  sources (as in SvelteStdlib/Sources.lean).

  The URL Standard is an external standard: it is never formalized and never axiomatized. It
  enters as the oracle `Oracle U` (the built-in getters and setters of `URL`, the parser of the
  query and the serializer of `URLSearchParams`) and as the laws `Laws`, hypotheses of the theorems
  that need them, which the URL Standard satisfies (sec-annex-d-stdlib-javascript). The list
  operations of `URLSearchParams` (`append`, `delete`, `has`, `getAll`, `set`) are transcribed
  from the URL Standard, since the algorithms of sec-svelteurlsearchparams-writing decide on their
  results; `sort` is an oracle.
-/
import SvelteStdlib.Sources

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullURL

/-- The component names of sec-svelteurl. -/
inductive Comp where
  | protocol | username | password | hostname | port | pathname | hash | search
  deriving DecidableEq, Repr

/-- All eight component names, in the order of the table of sec-svelteurl. -/
def Comp.all : List Comp :=
  [.protocol, .username, .password, .hostname, .port, .pathname, .hash, .search]

theorem Comp.mem_all (c : Comp) : c ∈ Comp.all := by cases c <;> simp [Comp.all]

/-- The setters of `SvelteURL.prototype` (sec-svelteurl-setters): one per component name, and
    `host` and `href`. -/
inductive Setter where
  | comp (c : Comp)
  | host
  | href
  deriving DecidableEq, Repr

/-- Step 2 of the setters of sec-svelteurl-setters: the component names written by a setter
    (« hostname, port » for host; « protocol, port » for protocol; all eight for href; « c »
    otherwise). -/
def affected : Setter → List Comp
  | .comp .protocol => [.protocol, .port]
  | .comp c => [c]
  | .host => [.hostname, .port]
  | .href => Comp.all

/-- A list of name-value pairs: the list of a `URLSearchParams` object (URL Standard). -/
abbrev PList := List (String × String)

/-- The host's `URL` and `URLSearchParams` (URL Standard), a parameter of the model: `get u c` is
    the built-in getter of component c; `set u s v` the URL record after the built-in setter `s`
    with value v; `host`, `origin` and `href` the built-in getters that combine components;
    `parseQ q` the list of the built-in `searchParams` object of a URL whose `search` getter
    returns q; `ser` the serializer of `URLSearchParams.prototype.toString`; `sortL` the result
    of `URLSearchParams.prototype.sort`. -/
structure Oracle (U : Type) where
  get : U → Comp → String
  set : U → Setter → String → U
  host : U → String
  origin : U → String
  href : U → String
  parseQ : String → PList
  ser : PList → String
  sortL : PList → PList

variable {U : Type}

/-- The list of the built-in `searchParams` object of a URL (URL Standard: the list of the URL's
    query object is the parse of its query). -/
def Oracle.params (O : Oracle U) (u : U) : PList := O.parseQ (O.get u .search)

/-- Step 4 of UpdateURL (sec-svelteurlsearchparams-updateurl): the empty string for an empty
    query, otherwise "?" followed by the query. -/
def searchStr (q : String) : String := if q = "" then "" else "?" ++ q

/-- The properties of the URL Standard that the theorems use (hypotheses, never axioms):
    `frame`: a built-in setter changes no component outside the list of step 2 of
    sec-svelteurl-setters (the spec relies on it: the other component sources are not written);
    `round`: after the `search` setter with "?" and the serialization of a list, the query parses
    to that list (the application/x-www-form-urlencoded serializer and parser are inverse);
    `serInj`: the serializer is injective. -/
structure Laws (O : Oracle U) : Prop where
  frame : ∀ u s v c, c ∉ affected s → O.get (O.set u s v) c = O.get u c
  round : ∀ u L, O.params (O.set u (.comp .search) (searchStr (O.ser L))) = L
  serInj : ∀ L1 L2, O.ser L1 = O.ser L2 → L1 = L2

/-! ### The list operations of URLSearchParams (URL Standard) -/

/-- Whether a pair matches `delete(name, value)` or `has(name, value)`. -/
def pMatch (n : String) (ov : Option String) (p : String × String) : Bool :=
  p.1 == n && (match ov with | none => true | some v => p.2 == v)

/-- `has(name [, value])`. -/
def pHas (L : PList) (n : String) (ov : Option String) : Bool := L.any (pMatch n ov)

/-- `delete(name [, value])`: removes every matching pair. -/
def pDelete (L : PList) (n : String) (ov : Option String) : PList := L.filter (fun p => !pMatch n ov p)

/-- `getAll(name)`. -/
def pGetAll (L : PList) (n : String) : List String := (L.filter (fun p => p.1 == n)).map (·.2)

/-- The loop of `set(name, value)` when a pair has the name: the first such pair takes the value
    and the others are removed (`seen`: the first one has been met). -/
def pSetAux (n v : String) : PList → Bool → PList
  | [], _ => []
  | p :: l, seen =>
    if p.1 = n then (if seen then pSetAux n v l true else (n, v) :: pSetAux n v l true)
    else p :: pSetAux n v l seen

/-- `set(name, value)` (URL Standard): if the list contains a pair whose name is name, set the
    value of the first such pair to value and remove the others; otherwise append the pair. -/
def pSet (L : PList) (n v : String) : PList :=
  if L.any (fun p => p.1 == n) then pSetAux n v L false else L ++ [(n, v)]

/-! ### The state -/

/-- The sources of the model: one component source per component name (sec-svelteurl), and
    [[VersionSource]] of the `searchParams` object (sec-svelteurlsearchparams). -/
inductive Src where
  | comp (c : Comp)
  | params
  deriving DecidableEq, Repr

/-- InternalSet(source, v) (sec-internalset) with [[Equals]] StrictEquals on strings: the version
    changes exactly when the value changes. -/
def cset (c : Cell String) (v : String) : Cell String := if c.val = v then c else ⟨v, c.ver + 1⟩

/-- IncrementSource(source) (sec-incrementsource). -/
def cincr (c : Cell Nat) : Cell Nat := ⟨c.val + 1, c.ver + 1⟩

/-- A `SvelteURL` with its `searchParams` object (sec-svelteurl, sec-svelteurlsearchparams):
    the URL record (`url`), the component sources (`cs`), [[VersionSource]] (`pv`), the list of
    the `SvelteURLSearchParams` (`list`), whether [[URLObject]] is not null (`linked`), and
    [[Updating]]. -/
structure St (U : Type) where
  url : U
  cs : Comp → Cell String
  pv : Cell Nat
  list : PList
  linked : Bool
  updating : Bool

variable (O : Oracle U)

/-- `new SvelteURL(url)` (sec-svelteurl-constructor): component sources holding the built-in
    getters (step 4) and a `SvelteURLSearchParams` linked to the URL, constructed from the
    built-in `searchParams` of the parsed URL (step 6). -/
def create (u : U) : St U :=
  { url := u, cs := fun c => ⟨O.get u c, 0⟩, pv := ⟨0, 0⟩, list := O.params u, linked := true,
    updating := false }

/-- `new SvelteURLSearchParams(init)` (sec-svelteurlsearchparams-constructor) with [[URLObject]]
    null; the URL record is unused. -/
def createParams (u : U) (L : PList) : St U :=
  { url := u, cs := fun c => ⟨O.get u c, 0⟩, pv := ⟨0, 0⟩, list := L, linked := false,
    updating := false }

/-- The version of a source. -/
def ver (σ : St U) : Src → Nat
  | .comp c => (σ.cs c).ver
  | .params => σ.pv.ver

/-- ReplaceParams(params, source) (sec-svelteurlsearchparams-replace). Steps 4 to 7 set
    [[Updating]] around the replacement, which calls nothing; the net effect is the replacement
    and the increment. -/
def replaceParams (σ : St U) (src : PList) : St U :=
  if σ.updating then σ
  else if O.ser src = O.ser σ.list then σ
  else { σ with list := src, pv := cincr σ.pv }

/-- Step 6 of the setters: InternalSet of each affected component source to the built-in getter. -/
def syncComps (σ : St U) (u' : U) (as : List Comp) : Comp → Cell String :=
  fun c => if c ∈ as then cset (σ.cs c) (O.get u' c) else σ.cs c

/-- A setter of `SvelteURL.prototype` (sec-svelteurl-setters): the built-in setter (step 5), the
    component sources (step 6), and ReplaceParams for `href` (step 7) and for `search`.
    CheckMutation is not modelled. -/
def urlSet (σ : St U) (s : Setter) (v : String) : St U :=
  let u' := O.set σ.url s v
  let σ' := { σ with url := u', cs := syncComps O σ u' (affected s) }
  if s = .href ∨ s = .comp .search then replaceParams O σ' (O.params u') else σ'

/-- UpdateURL(params) (sec-svelteurlsearchparams-updateurl): the `search` setter of the URL
    (step 5) while [[Updating]] is true, so that its ReplaceParams returns at step 1. -/
def updateURL (σ : St U) : St U :=
  if !σ.linked || σ.updating then σ
  else
    let σ2 := urlSet O { σ with updating := true } (.comp .search) (searchStr (O.ser σ.list))
    { σ2 with updating := false }

/-- The writing methods of `SvelteURLSearchParams` (sec-svelteurlsearchparams-writing). -/
inductive POp where
  | append (n v : String)
  | delete (n : String) (v : Option String)
  | set (n v : String)
  | sort
  deriving Repr

/-- UpdateURL followed by IncrementSource([[VersionSource]]). -/
def bump (σ : St U) : St U := let σ2 := updateURL O σ; { σ2 with pv := cincr σ2.pv }

/-- `append` (sec-svelteurlsearchparams-append), `delete` (sec-svelteurlsearchparams-delete),
    `set` (sec-svelteurlsearchparams-set) and `sort` (sec-svelteurlsearchparams-sort). -/
def pStep (σ : St U) : POp → St U
  | .append n v => bump O { σ with list := σ.list ++ [(n, v)] }
  | .delete n ov =>
    let σ1 := { σ with list := pDelete σ.list n ov }
    if pHas σ.list n ov then bump O σ1 else σ1
  | .set n v =>
    let σ1 := { σ with list := pSet σ.list n v }
    if pGetAll σ.list n ≠ pGetAll σ1.list n then bump O σ1 else σ1
  | .sort => bump O { σ with list := O.sortL σ.list }

/-- An operation: a setter of the URL or a writing method of its `searchParams`. Reads change
    nothing (sec-svelteurl-getters, sec-svelteurlsearchparams-reading). -/
inductive Op where
  | url (s : Setter) (v : String)
  | params (p : POp)

def step (σ : St U) : Op → St U
  | .url s v => urlSet O σ s v
  | .params p => pStep O σ p

def run (σ : St U) : List Op → St U
  | [] => σ
  | o :: os => run (step O σ o) os

/-- The reads: a component getter (sec-svelteurl-getters), `host`, `origin`, `href` (also
    `toString()` and `toJSON()`), and any reading method of `searchParams`
    (sec-svelteurlsearchparams-reading: `get`, `getAll`, `has`, `keys`, `values`, `entries`,
    `forEach`, `toString`, `size`, iteration; each is a function of the list). -/
inductive Read where
  | comp (c : Comp)
  | host
  | origin
  | href
  | params
  deriving DecidableEq, Repr

/-- The sources a read reads with Get (the table of sec-svelteurl-getters). -/
def srcs : Read → List Src
  | .comp c => [.comp c]
  | .host => [.comp .hostname, .comp .port]
  | .origin => [.comp .protocol, .comp .hostname, .comp .port]
  | .href => Comp.all.map Src.comp
  | .params => [.params]

/-- The result of a read: a string, or the list for a read of `searchParams`. -/
inductive Res where
  | str (s : String)
  | list (L : PList)
  deriving DecidableEq, Repr

/-- The result of a read: the value of the component source for a component getter (step 3 of
    sec-svelteurl-getters), the built-in getter for `host`, `origin` and `href`, and the list for
    `searchParams`. -/
def result (σ : St U) : Read → Res
  | .comp c => .str (σ.cs c).val
  | .host => .str (O.host σ.url)
  | .origin => .str (O.origin σ.url)
  | .href => .str (O.href σ.url)
  | .params => .list σ.list

/-- The dependencies a read records: each source with its version. -/
def deps (σ : St U) (r : Read) : List (Src × Nat) := (srcs r).map (fun s => (s, ver σ s))

/-- A reaction with these dependencies is notified in state σ: a version it recorded changed. -/
def Notified (σ : St U) (D : List (Src × Nat)) : Prop := ∃ d ∈ D, ver σ d.1 ≠ d.2

instance (σ : St U) (D : List (Src × Nat)) : Decidable (Notified σ D) := by
  unfold Notified; infer_instance

/-- What a built-in `URL` (the server variant, lib.reactivity.variants.server-builtins) returns
    for a read. -/
def builtin (σ : St U) : Read → Res
  | .comp c => .str (O.get σ.url c)
  | .host => .str (O.host σ.url)
  | .origin => .str (O.origin σ.url)
  | .href => .str (O.href σ.url)
  | .params => .list (O.params σ.url)

/-- The invariant: [[Updating]] is false between operations; every component source holds the
    built-in getter of its component; the list of a linked `searchParams` is the list of the
    built-in `searchParams` of the URL. -/
structure Sync (σ : St U) : Prop where
  upd : σ.updating = false
  comps : ∀ c, (σ.cs c).val = O.get σ.url c
  params : σ.linked = true → σ.list = O.params σ.url

/-- The later state σ' of σ: no version decreased, and a source whose version did not change kept
    its value (the list, for [[VersionSource]]). -/
def Le (σ σ' : St U) : Prop :=
  (∀ c, (σ.cs c).ver ≤ (σ'.cs c).ver ∧ ((σ.cs c).ver = (σ'.cs c).ver → (σ.cs c).val = (σ'.cs c).val)) ∧
  (σ.pv.ver ≤ σ'.pv.ver ∧ (σ.pv.ver = σ'.pv.ver → σ.list = σ'.list))

end FullURL
end SvelteStdlib
