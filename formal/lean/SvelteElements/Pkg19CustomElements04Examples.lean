/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": the hypotheses of the theorems are
  satisfiable, and build-time checks of the theorems' situations on the executable.
-/
import SvelteElements.Pkg19CustomElements04Create
import SvelteElements.Pkg19CustomElements04Command
import SvelteElements.Pkg19CustomElements03Examples

namespace SvelteElements.Pkg19CustomElements04.Examples

open SvelteElements SvelteElements.CE SvelteElements.CE.Ext SvelteElements.Concrete
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements03.Examples

/-- `EqLaws` is satisfiable, with an object that is not SafeEquals to itself. -/
theorem eqLaws_toy : EqLaws toy := by
  refine ⟨safeLaws_toy, fun a b c h1 h2 => ?_⟩
  simp only [toy, decide_eq_true_eq] at h1 h2 ⊢
  exact h1.trans h2

/-- `FreshLaws` is satisfiable. -/
theorem freshLaws_toy : FreshLaws toy := by
  refine ⟨fun a b h => ?_, fun d s v c hv h => ?_⟩
  · simp only [toy, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1.symm, h.1 ▸ h.2⟩
  · simp only [toy, decide_eq_true_eq] at h
    subst h
    have hne : c ≠ .obj := by
      rintro rfl
      unfold toProp at hv
      split at hv
      · cases hv
      · split at hv <;> cases hv
      · split at hv <;> cases hv
      · split at hv <;> cases hv
      · cases s <;> cases hv
    simp [toy, hne]

/-- `MixLaw` is satisfiable. -/
theorem mixLaw_toy : MixLaw toy := by
  intro a b c h1 h2
  simp only [toy, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  exact h1.trans h2.1

-- `EqLaws`, `MixLaw` and `FreshLaws` for the oracles of the executable (runes and legacy), on a sample.
#guard [true, false].all fun runes =>
  let O := oracleOf (comp runes)
  let vs := sample.map fun v => (⟨v, false⟩ : TVal)
  vs.all fun a => vs.all fun b =>
    (!O.safeEq a b || O.safeEq b a) &&
      vs.all fun c => (!(O.sameValue a b && O.sameValue b c) || O.sameValue a c) &&
        (!(O.sameValue a b && O.safeEq b c) || O.sameValue a c)
#guard [true, false].all fun runes =>
  let O := oracleOf (comp runes)
  [none, some PType.number, some .boolean, some .string, some .array, some .object].all fun ty =>
    ["7", "", "null", "[7]", "x"].all fun s =>
      match toProp O (some { name := "n", attr := none, reflect := true, type := ty }) (some s) with
      | .ok v => sample.all fun c => !O.sameValue ⟨c, false⟩ v || O.safeEq ⟨c, false⟩ v
      | .error _ => true

/-- `let { n, on, loose = 7, free } = $props()` with the configuration `{ n: { type: 'Number',
    reflect: true }, on: { type: 'Boolean', reflect: true, attribute: 'data-on' }, loose: { type:
    'Number', reflect: true }, free: {}, extra: {} }`; `loose` is bindable when `b`. -/
def demo (b : Bool) : PComp TVal :=
  { defs := [{ name := "n", attr := none, reflect := true, type := some .number },
      { name := "on", attr := some "data-on", reflect := true, type := some .boolean },
      { name := "loose", attr := none, reflect := true, type := some .number },
      { name := "free", attr := none, reflect := false, type := none },
      { name := "extra", attr := none, reflect := false, type := none }],
    declared := ["n", "on", "loose", "free"],
    fallback := fun x => if x == "loose" then some ⟨.int 7, false⟩ else none,
    low := lower, runes := true, bindable := if b then ["loose"] else [], proxy := proxyT }

/-- `Distinct` is satisfiable. -/
example (b : Bool) : Distinct (demo b) := by
  cases b <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- `AttrOf` for the attributes of `demo`. -/
example (b : Bool) : AttrOf (demo b).low (demo b).defs (lower "data-on")
      { name := "on", attr := some "data-on", reflect := true, type := some .boolean } ∧
    AttrOf (demo b).low (demo b).defs (lower "loose")
      { name := "loose", attr := none, reflect := true, type := some .number } := by
  cases b <;> exact ⟨by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel,
    by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel⟩

/-- A step of `Pkg19CustomElements03.lean`. -/
def o (s : PStep TVal) : LStep TVal := .op s

/-- Run a program on a new element; show what the property `n` reads, its attribute, what the DOM
    shows, whether a flush is pending, whether the prop is bound, and the value last stored. -/
def look (b : Bool) (n a : String) (ss : List (LStep TVal)) : String :=
  match runL (demo b) (oracleOf (demo b)) (PHost.new, []) ss with
  | .ok (x, log) => " ".intercalate [(getPropP (demo b) (oracleOf (demo b)) x n).val.show,
      (getAttr a x.h.attrs).getD "-",
      ((x.h.inst.bind fun i => getAttr n i.shown).map (·.val.show)).getD "-",
      if x.h.queue.contains .flush then "pending" else "idle",
      if x.bound.contains n then "bound" else "local",
      ((lastStored log n).map (·.val.show)).getD "-"]
  | .error e => "exception " ++ e.val.show

/-- A connection and its microtasks. -/
def start : List (LStep TVal) := [o .connect, o .settle]

-- ce.reflect.initial: after the creation microtask alone, before any flush, the fallback is reflected.
#guard look false "loose" "loose" [o .connect, .micro] == "number:7 7 number:7 pending local number:7"
-- ce.reflect.update: the hypotheses of `attr_rewritten` hold for `data-on="false"` (the prop is
-- undefined) and `n="007"` (the prop is 8).
#guard look false "on" "data-on" (start ++ [o (.attr "data-on" (some "false"))]) ==
  "boolean:true false undefined:undefined pending local boolean:true"
#guard look false "on" "data-on" (start ++ [o (.attr "data-on" (some "false")), o .flush]) ==
  "boolean:true  boolean:true idle local boolean:true"
#guard look false "n" "n" ([o (.attr "n" (some "8"))] ++ start ++ [o (.attr "n" (some "007")), o .settle]) ==
  "number:7 7 number:7 idle local number:7"
-- ce.reflect.same-value: `same_value_kept` for an equal entry of the record, and for an equal value
-- of a local prop whose entry is absent.
#guard look false "n" "n" ([o (.attr "n" (some "7"))] ++ start ++ [o (.attr "n" (some "007")), o .settle]) ==
  "number:7 007 number:7 idle local number:7"
#guard look false "loose" "loose" (start ++ [o (.attr "loose" (some "007")), o .settle]) ==
  "number:7 007 number:7 idle local number:7"
-- The hypotheses of `bound_fallback_rewritten`: the record of the bound prop holds undefined.
#guard look true "loose" "loose" ([o (.attr "loose" (some "5"))] ++ start ++
    [o (.assign "loose" ⟨.undef, false⟩), o .flush]) == "number:7 7 number:7 idle bound number:7"
#guard look true "loose" "loose" ([o (.attr "loose" (some "5"))] ++ start ++
    [o (.assign "loose" ⟨.undef, false⟩), o .flush, o (.attr "loose" (some "007")), o .flush]) ==
  "number:7 7 number:7 idle bound number:7"
-- ce.reflect.update: `assign_reflected` for NaN after NaN, which is a change of a local prop.
#guard look false "n" "n" (start ++ [o (.assign "n" ⟨.nan, false⟩), o .flush, o (.attr "n" (some "x")),
    o .flush]) == "number:NaN NaN number:NaN idle local number:NaN"
-- ce.lifecycle.reconnect: the assignment to `free` is lost, the one to `n` is stored and kept.
#guard look false "free" "free" ([o (.setProp "free" ⟨.str "a", false⟩)] ++ start ++
    [o (.assign "free" ⟨.str "b", false⟩), o .settle, o .disconnect, o .settle] ++ start) ==
  "string:a - string:a idle local string:a"
#guard look false "n" "n" ([o (.setProp "n" ⟨.int 1, false⟩)] ++ start ++
    [o (.assign "n" ⟨.int 2, false⟩), o .settle, o .disconnect, o .settle] ++ start) ==
  "number:2 2 number:2 idle local number:2"
-- ce.prop.set-before, between the connection and the creation microtask.
#guard look false "free" "free" [o .connect, o (.setProp "free" ⟨.str "a", false⟩), .micro] ==
  "string:a - string:a pending local string:a"
-- ce.prop.set-undeclared: shown at the flush only.
#guard look false "extra" "extra" (start ++ [o (.setProp "extra" ⟨.str "a", false⟩)]) ==
  "string:a - - pending local string:a"
#guard look false "extra" "extra" (start ++ [o (.setProp "extra" ⟨.str "a", false⟩), o .settle]) ==
  "string:a - string:a idle local string:a"

-- ce.reflect.same-value with another change pending: `same_value_pending` for `n="007"` after the
-- component has assigned `free`, which is not reflected; and the attribute is rewritten when the
-- pending change is one of a reflected prop.
#guard look false "n" "n" ([o (.attr "n" (some "7"))] ++ start ++
    [o (.assign "free" ⟨.int 1, false⟩), o (.attr "n" (some "007")), o .flush]) ==
  "number:7 007 number:7 idle local number:7"
#guard look false "n" "n" ([o (.attr "n" (some "7"))] ++ start ++
    [o (.assign "loose" ⟨.int 1, false⟩), o (.attr "n" (some "007")), o .flush]) ==
  "number:7 7 number:7 idle local number:7"

/-- Run the steps of a scenario; show what the property `n` reads by ce.prop.get. -/
def lookX (n : String) (ss : List XStep) : String :=
  match ss.foldlM (runX (demo false)) (PHost.new, []) with
  | .ok z => (required (demo false) (oracleOf (demo false)) z n).val.show ++ " " ++
      (getPropP (demo false) (oracleOf (demo false)) z.1 n).val.show ++ " " ++
      (if (z.1.h.own.map (·.1)).contains n then "own" else "accessor")
  | .error e => "exception " ++ e.val.show

-- An own property from before the upgrade is stored at the creation, declared or not.
#guard lookX "extra" [.own "extra" ⟨.str "a", false⟩, .prog [o .connect], .create none] ==
  "string:a string:a accessor"
#guard lookX "loose" [.own "loose" ⟨.str "a", false⟩, .prog [o .connect], .create none] ==
  "string:a string:a accessor"

end SvelteElements.Pkg19CustomElements04.Examples
