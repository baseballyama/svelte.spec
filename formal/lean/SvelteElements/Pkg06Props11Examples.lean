/-
  Annex D.12 (SvelteElements), package "06-props-11": the hypotheses of the theorems of
  `Pkg06Props11Reqs.lean` are satisfiable, on states that programs reach on the executable; and the
  host entry of a parent is what the hidden names are about.
-/
import SvelteElements.Pkg06Props11Reqs
import SvelteElements.Pkg06Props11Command

namespace SvelteElements.Pkg06Props11.Examples

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.Concrete SvelteElements.Cmd
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements06

/-- A component that logs `$host()` in its script, an effect and `onDestroy`, with a child that gets
    `{...rest}` and a branch. -/
def demo (shadow : Bool) : XCls :=
  { C := { P := { defs := [], declared := [], fallback := fun _ => none, low := lower, runes := true,
                  bindable := [], proxy := id }
           shadow, body := [], showV := showH, truthy := SvelteElements.Pkg19CustomElements04.truthyT,
           snip := fun _ => [], life := .comp [] [], keys0 := fun _ => none,
           motion := { prog := [], cfgs := [], fns := [], restoreAfterNested := false }, env0 := [],
           fails := fun _ _ => none }
    script := [.log, .effect true, .onDestroy]
    body := [.comp [.spread (.rest [])] [.log] [], .slot 0 [.comp [.spread .dollar] [.log] []]] }

/-- The operations on values of the executable. -/
def orc : Oracle TVal := oracleOf
  { defs := [], declared := [], fallback := fun _ => none, low := lower, runes := true, bindable := [],
    proxy := proxyT }

/-- Whether a program reaches a state with the property `p`. -/
def reaches (ops : List (WOp String Int Rat TVal)) (p : XW → Bool) : Bool :=
  match World.run orc .empty ops with
  | .ok w => p w
  | .error _ => false

/-- What `reaches` gives is a reached state. -/
theorem reached_of {ops : List (WOp String Int Rat TVal)} {p : XW → Bool} (h : reaches ops p = true) :
    ∃ w, Runs orc w ∧ p w = true := by
  unfold reaches at h
  split at h
  next w hw => exact ⟨w, ⟨ops, hw⟩, h⟩
  · cases h

/-- The unit `k`. -/
def unitAt (w : XW) (k : Nat) : Option (U String Int Rat TVal) := w.units[k]?

/-- Whether the unit 0 is an element with an instance. -/
def hosted0 (w : XW) : Bool :=
  match unitAt w 0 with
  | some (.hosted _ _ _ x) => x.p.h.inst.isSome
  | _ => false

/-- `host_value`, `child_host`: an element with an instance, with and without a shadow root, with entries
    of the log of the root instance and of a child. -/
example (s : Bool) : ∃ w : XW, Runs orc w ∧
    (hosted0 w && w.log.any (fun e => e.path == [] && e.unit == 0) &&
      w.log.any (fun e => e.path != [] && e.unit == 0)) = true :=
  reached_of (ops := [.element (demo s) 7 [], .host 0 .connect, .host 0 .micro]) (by cases s <;> decide)

/-- `script_host`: a state before the microtask of a creation that makes an instance. -/
example (s : Bool) : ∃ w : XW, Runs orc w ∧
    (match unitAt w 0 with
      | some (.hosted _ _ _ x) => x.p.h.queue.head? == some .create && x.p.h.connected && x.p.h.inst.isNone &&
          (match w.step orc (.host 0 .micro) with | .ok w' => hosted0 w' | .error _ => false)
      | _ => false) = true :=
  reached_of (ops := [.element (demo s) 7 [], .host 0 .connect]) (by cases s <;> decide)

/-- `regular_host`: an application and a server render, next to an element. -/
example (how : How) (hh : how ∈ [.mount, .hydrate .fits true false, .hydrate .none true false,
      .hydrate (.mismatch 1) true false]) : ∃ w : XW, Runs orc w ∧
    (w.units.length == 3 && (match unitAt w 1 with
      | some (.app _ _ _ _ ms) => (ms.bind (·.root)).isSome && w.log.any (fun e => e.unit == 1)
      | _ => false) && (match unitAt w 2 with
      | some (.server c _) => !(srvLog c).isEmpty
      | _ => false)) = true :=
  reached_of (ops := [.element (demo true) 7 [], .app how (demo true) [], .server (demo false) []])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl <;> decide)

/-- `regular_host`, a creation that fails: the statements of a hydration that failed and of the `mount`
    after it are both in the log, and those of a call of `mount` that threw. -/
example : ∃ w : XW, Runs orc w ∧
    (w.log.map (fun e => (e.unit, e.path, e.stmt)) == [(0, [], 0), (0, [], 0), (0, [0], 0), (1, [], 0), (1, [0], 0)] &&
      (match unitAt w 0, unitAt w 1 with
        | some (.app _ _ _ _ ms), some (.app _ _ _ _ ms') => ms.isSome && ms'.isNone
        | _, _ => false)) = true :=
  let bad : XCls := { demo true with C := { (demo true).C with fails := fun _ _ => some (.template, .js ⟨.undef, false⟩) } }
  reached_of (ops := [.app (.hydrate (.mismatch 1) true false) (demo true) [], .app .mount bad []]) (by decide)

/-- The record of a hosted parent has a host entry, and a child whose props were a plain copy of it
    would see the element: that `$host()` is undefined there depends on the hidden names. -/
example : let r : Rec TVal := [("a", .val (.js ⟨.str "x", false⟩)), ("$$host", .host 7)]
    hostOf r = some 7 ∧ hostOf (r.foldl (fun s p => setAttr p.1 p.2 s) []) = some 7 ∧
      hostOf (build (.js ⟨.undef, false⟩) r [.spread (.rest [])]) = none ∧
      (build (.js ⟨.undef, false⟩) r [.spread (.rest [])]).map (·.1) = ["a"] := by decide

end SvelteElements.Pkg06Props11.Examples
