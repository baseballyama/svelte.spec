/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": the hypotheses of the theorems are
  satisfiable, and build-time checks of the executable on small components.
-/
import SvelteElements.Pkg19CustomElements03Sync
import SvelteElements.Pkg19CustomElements03Conserv
import SvelteElements.Pkg19CustomElements03Command

namespace SvelteElements.Pkg19CustomElements03.Examples

open SvelteElements SvelteElements.CE SvelteElements.CE.Ext SvelteElements.Concrete

/-- A small set of JavaScript values. -/
inductive Toy where
  | undef
  | null
  | bool (b : Bool)
  | str (s : String)
  | obj
deriving DecidableEq

/-- An oracle on `Toy` whose equalities are equality, except that SafeEquals is false for the object. -/
def toy : Oracle Toy where
  undefined := .undef
  null := .null
  bool := .bool
  str := .str
  asBool v := match v with | .bool b => some b | _ => none
  isUndefined v := match v with | .undef => true | _ => false
  isNullish v := match v with | .undef | .null => true | _ => false
  toNumber := .str
  toString _ := .ok ""
  jsonParse s := .ok (.str s)
  jsonStringify _ := .ok (some "")
  sameValue a b := decide (a = b)
  safeEq a b := decide (a = b) && decide (a ≠ .obj)

/-- `BoolLaws` is satisfiable. -/
theorem boolLaws_toy : BoolLaws toy :=
  ⟨fun _ _ h => (of_decide_eq_true h).symm, fun _ _ h => of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1,
    fun _ => rfl, rfl⟩

/-- `DefinedLaws` is satisfiable. -/
theorem definedLaws_toy : DefinedLaws toy :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => by cases h; rfl⟩

/-- `SafeLaws` is satisfiable, with an object that is not SafeEquals to itself. -/
theorem safeLaws_toy : SafeLaws toy := by
  refine ⟨fun a b c h1 h2 => ?_, fun a b h => ?_, rfl⟩
  · simp only [toy, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨h1.1.trans h2.1, h1.2⟩
  · simp only [toy, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]

/-- Values of the executable on which the laws are checked. -/
def sample : List Val :=
  [.undef, .null, .bool true, .bool false, .int 0, .int 7, .nan, .str "", .str "7", .arr [], .arr [.int 7]]

-- `SafeLaws` and `BoolLaws` for the oracle of the executable, on a sample.
#guard sample.all fun a => sample.all fun b =>
  (!oracleA.safeEq a b || oracleA.isUndefined a == oracleA.isUndefined b) &&
    sample.all fun c => !(oracleA.safeEq a b && oracleA.safeEq b c) || oracleA.safeEq a c
#guard sample.all fun c => [true, false].all fun b =>
  (!oracleA.sameValue (.bool b) c || c.show == (Val.bool b).show) &&
    (!oracleA.safeEq c (.bool b) || c.show == (Val.bool b).show)

/-- `let { n = $bindable(), flag = true, s, Äb } = $props()` with the configuration
    `{ n: { type: 'Number', reflect: true }, s: { attribute: 'data-s' }, list: { type: 'Array' } }`. -/
def comp (runes : Bool) : PComp TVal :=
  { defs := propsDefinition
      [{ name := "n", attr := none, reflect := true, type := some .number },
       { name := "s", attr := some "data-s", reflect := false, type := none },
       { name := "list", attr := none, reflect := false, type := some .array }]
      ["n", "flag", "s", "Äb"] (· == "flag"),
    declared := ["n", "flag", "s", "Äb"],
    fallback := fun x => if x == "flag" then some ⟨.bool true, false⟩ else none,
    low := lowOf [("Äb", "äb")], runes, bindable := ["n"], proxy := proxyT }

-- ce.class.observed-attributes
#guard observedL (comp true).low (comp true).defs == ["n", "data-s", "list", "flag", "äb"]
-- ce.compile.no-inference-unlisted
#guard (defOf (comp true).defs "flag").bind (·.type) == none

/-- `AttrOf`, the hypothesis of the theorems on attributes: `data-s` is the attribute of `s`. -/
example : AttrOf (comp true).low (comp true).defs (lower "Data-S")
    { name := "s", attr := some "data-s", reflect := false, type := none } := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `AttrOf` for a prop without configured attribute whose name has a non-ASCII letter. -/
example : AttrOf (comp true).low (comp true).defs (lower "äb")
    { name := "Äb", attr := none, reflect := false, type := none } := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `AttrOf` when two props claim the attribute `k`: it is the attribute of the first record. -/
example : AttrOf lower
    [{ name := "a", attr := some "k", reflect := false, type := none },
     { name := "k", attr := none, reflect := false, type := none }] "k"
    { name := "a", attr := some "k", reflect := false, type := none } := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The hypotheses of `own_name_ignored` for `s`, and of `create_unknown` for `data-x`. -/
example : (∀ e ∈ (comp true).defs, e.name ≠ "s" → observedName (comp true).low e ≠ (comp true).low "s") ∧
    (∀ e ∈ (comp true).defs, e.name = "s" →
      ∃ a, e.attr = some a ∧ (comp true).low a ≠ (comp true).low "s") ∧
    (∀ d ∈ (comp true).defs, d.name ≠ "data-x") ∧
    (∀ d ∈ (comp true).defs, matchesL (comp true).low d "data-x" = false) ∧
    (∀ d ∈ (comp true).defs, observedName (comp true).low d ≠ "data-x") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · intro e he hn
    refine ⟨"data-s", ?_, by decide +kernel⟩
    revert hn; revert e; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

-- A run in which the prop of `setProp_bound` and `boolean_prop_passes` is bound and its record holds
-- the converted value already: the property reads it.
#guard (match runP { comp true with bindable := ["n", "flag"] } (oracleOf (comp true)) PHost.new
      [.setProp "flag" ⟨.bool true, false⟩, .connect, .settle, .setProp "flag" ⟨.bool true, false⟩] with
    | .ok x => x.bound == ["flag"] &&
        (getPropP { comp true with bindable := ["n", "flag"] } (oracleOf (comp true)) x "flag").val.show == "boolean:true"
    | .error _ => false)

-- sec-writepropreference step 3: an array set on the unbound prop `n`, which has `$bindable()`, is read
-- as a state proxy; for the bound prop, and before the creation, it is the array itself.
#guard ([[.connect, .settle, .setProp "n" ⟨.arr [], false⟩],
    [.setProp "n" ⟨.arr [], false⟩],
    [.attr "n" (some "7"), .connect, .settle, .setProp "n" ⟨.arr [], false⟩]].map fun ss =>
      match runP { comp true with defs := (comp true).defs.map ({ · with reflect := false }) }
          (oracleOf (comp true)) PHost.new ss with
      | .ok x => (getPropP (comp true) (oracleOf (comp true)) x "n").proxied
      | .error _ => true) == [true, false, false]

/-- Run a program on a new host and read the prop `n`, its attribute and the bound props. -/
def after (runes : Bool) (ss : List (PStep TVal)) : String :=
  match runP (comp runes) (oracleOf (comp runes)) PHost.new ss with
  | .ok x => (getPropP (comp runes) (oracleOf (comp runes)) x "n").val.show ++ "|" ++
      ((getAttr "n" x.h.attrs).getD "none") ++ "|" ++ ",".intercalate x.bound
  | .error e => "exception " ++ e.val.show

-- ce.prop.record (test attr-same-as-record-bindable): the record has `n`, so the assignment of 8
-- writes it, `008` changes nothing and `007` does.
#guard after true [.attr "n" (some "7"), .connect, .settle, .assign "n" ⟨.int 8, false⟩, .flush,
  .attr "n" (some "008"), .flush] == "number:8|008|n"
#guard after true [.attr "n" (some "7"), .connect, .settle, .assign "n" ⟨.int 8, false⟩, .flush,
  .attr "n" (some "007"), .flush] == "number:7|7|n"
-- ce.prop.record: the record gets `n` only after the creation, so the prop is not bound, the
-- assignment is local, and an attribute that gives the value of the record leaves it.
#guard after true [.connect, .settle, .attr "n" (some "7"), .flush, .assign "n" ⟨.int 8, false⟩, .flush,
  .attr "n" (some "007"), .flush] == "number:8|007|"
-- A legacy component: every declared prop is bindable.
#guard after false [.attr "n" (some "7"), .attr "data-s" (some "q"), .connect, .settle,
  .setProp "n" ⟨.int 8, false⟩, .attr "n" (some "007"), .flush] == "number:7|7|n,s"

/-- The hypotheses of `prop_record` hold for a run, with the prop in the record and without it. -/
def recordHyps (pre ss : List (PStep TVal)) : Bool :=
  match runP (comp true) (oracleOf (comp true)) PHost.new (pre ++ [.connect]) with
  | .ok x0 => x0.h.inst.isNone && x0.h.connected && match createP (comp true) (oracleOf (comp true)) x0 with
    | .ok x1 => match x1.h.inst, runP (comp true) (oracleOf (comp true)) x1 ss with
      | some i1, .ok x => match x.h.inst with
        | some i => i.gen == i1.gen
        | none => false
      | _, _ => false
    | .error _ => false
  | .error _ => false

#guard recordHyps [.attr "n" (some "7")] [.attr "n" (some "9"), .disconnect, .connect, .settle]
#guard recordHyps [] [.attr "n" (some "9"), .settle, .assign "n" ⟨.int 1, false⟩]

end SvelteElements.Pkg19CustomElements03.Examples
