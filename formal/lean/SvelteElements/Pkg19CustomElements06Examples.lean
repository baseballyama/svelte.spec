/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the hypotheses of the theorems are
  satisfiable, on states that programs reach on the executable.
-/
import SvelteElements.Pkg19CustomElements06Life
import SvelteElements.Pkg19CustomElements06Later
import SvelteElements.Pkg19CustomElements06Command

namespace SvelteElements.Pkg19CustomElements06.Examples

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.Concrete SvelteElements.Cmd
open SvelteElements.Pkg19CustomElements03
open SvelteRender (MotionU.UNode MotionU.Val MotionU.truthy)

/-- `let { children } = $props()` with a default `slot`, a nested component with a cleanup and a
    branch, and an `{#if}` block with intros; the creation throws `n` times. -/
def demo (shadow : Bool) (n : Nat) : XC :=
  let P : PComp TVal :=
    { defs := [{ name := "children", attr := none, reflect := false, type := none }],
      declared := ["children"], fallback := fun _ => none, low := lower, runes := true,
      bindable := [], proxy := proxyT }
  { P := { defs := P.defs, declared := P.declared, fallback := fun _ => none, low := P.low,
           runes := true, bindable := [],
           proxy := fun | .js v => .js (proxyT v) | .slot n => .slot n }
    shadow, body := [.text "x", .slot ⟨"default", []⟩, .children], showV := showH,
    truthy := SvelteElements.Pkg19CustomElements04.truthyT, snip := fun _ => []
    life := .comp [.get "k", .effect true, .onDestroy]
      [.comp [.set "j" 1, .onMount true] [], .slot 0 [.comp [.has "k", .get "j", .effect true] []]]
    keys0 := fun _ => none
    motion := { prog := [.el 1 [⟨true, false, true, 9, none⟩] none none [],
                         .ifb 2 0 [.el 3 [⟨true, false, false, 9, none⟩] none none []]],
                cfgs := [⟨0, 100, id, false, false⟩], fns := [⟨false, false, [0]⟩], restoreAfterNested := false }
    env0 := [(0, []), (9, [0])]
    fails := fun k _ => if k < n then some (if k = 0 then .script else .template, .js ⟨.str "e", false⟩) else none }

/-- The operations on props of the executable. -/
def orc : Oracle TVal := oracleOf
  { defs := [], declared := [], fallback := fun _ => none, low := lower, runes := true, bindable := [],
    proxy := proxyT }

/-- The contexts of the component around the element: it sets `k`. -/
def around : List (Option (SvelteRender.Comp.CMap String Int)) := [some [("k", 7)]]

/-- Whether a program reaches a state with the property `p`. -/
def reaches (C : XC) (ops : List (EOp TVal)) (p : XH → Bool) : Bool :=
  match runE C orc (EHost.new 0 C.shadow around) ops with
  | .ok x => p x
  | .error _ => false

/-- What `reaches` gives is a reached state. -/
theorem reached_of {C : XC} {ops : List (EOp TVal)} {p : XH → Bool} (h : reaches C ops p = true) :
    ∃ x, Reached C orc 0 around x ∧ p x = true := by
  unfold reaches at h
  split at h
  next x hx => exact ⟨x, ⟨ops, by simpa using hx⟩, h⟩
  · cases h

/-- The state is one before a creation that makes an instance (`create_target`, `create_no_flush`,
    `first_flush`, `created_keys`, `hosted_no_intro`), and `q` holds of the states around it. -/
def creates (C : XC) (q : XH → XH → Bool) (x : XH) : Bool :=
  x.p.h.connected && x.p.h.inst.isNone && x.p.h.queue.head? == some .create &&
    match createE C orc x with
    | .ok y => y.p.h.inst.isSome && q x y
    | .error _ => false

/-- `Provided`, decided. -/
def provided (C : XC) (x : XH) : Bool :=
  ((slotEls C.body).map SlotEl.name).contains "default" &&
    (lights x.kids).any (fun c => c.slotName == "default") &&
    match getAttr "children" x.p.h.data with
    | some v => !(childrenOf C.truthy v).truthy
    | none => true

theorem provided_iff (C : XC) (x : XH) (h : provided C x = true) : Provided C x := by
  simp only [provided, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  refine ⟨by simpa using h.1.1, h.1.2, fun v hv => ?_⟩
  have := h.2
  rw [hv] at this
  simpa using this

-- A creation with and without a shadow root, with child nodes: the slot snippet is provided
-- (`children_passed`, `children_rendered`), and the first flush runs effects.
#guard [true, false].all fun s => reaches (demo s 0) [.append .text, .connect]
  (creates (demo s 0) fun x y => provided (demo s 0) x && (y.rendered (demo s 0)).contains (.slot none []) &&
    (flushLive (demo s 0) y).events.any SvelteRender.Upd.isRun)
-- No child node for the default slot (`children_not_provided`).
#guard reaches (demo true 0) [.append (.el (some "n")), .connect]
  (creates (demo true 0) fun x _ => !provided (demo true 0) x && (getAttr "children" x.p.h.data).isNone)
-- A truthy value is stored (`children_truthy_kept`).
#guard reaches (demo true 0) [.append .text, .setProp "children" (.js ⟨.str "v", false⟩), .connect]
  (creates (demo true 0) fun x _ => match getAttr "children" x.p.h.data with
    | some (.js v) => SvelteElements.Pkg19CustomElements04.truthyT v && !orc.isUndefined v
    | _ => false)
-- A stored slot snippet at a later connection, without child nodes (`children_kept`).
#guard reaches (demo false 0) [.append .text, .connect, .micro, .micro, .removeChild 0, .disconnect, .micro, .connect]
  (creates (demo false 0) fun x _ => (match getAttr "children" x.p.h.data with | some (.slot n) => n == "default" | _ => false) && x.kids.isEmpty)

-- A falsy value that stays without a child node for the default slot (`children_stored`), and a program
-- with a later creation that writes no `children` value (`children_later`).
#guard reaches (demo true 0) [.setProp "children" (.js ⟨.str "", false⟩), .append (.el (some "n")), .connect]
  (creates (demo true 0) fun x _ => !provided (demo true 0) x && match getAttr "children" x.p.h.data with
    | some (.js v) => !SvelteElements.Pkg19CustomElements04.truthyT v && !orc.isUndefined v
    | _ => false)
#guard
  let ops : List (EOp TVal) := [.flushSync, .removeChild 0, .disconnect, .micro, .micro, .connect, .micro]
  ops.all keepsChildren && reaches (demo false 0) ([.append .text, .connect, .micro] ++ ops) fun x =>
    x.kids.length == 1 && match x.p.h.inst with
      | some i => i.gen == 1 && (match getAttr "children" i.props with | some (.slot n) => n == "default" | _ => false)
      | none => false

-- Failing evaluations in the script and in the template (`creation_error`), then `retry` from a state
-- without an instance and with an empty queue, failing and succeeding.
#guard reaches (demo true 2) [.connect] fun x =>
  match dataStep (demo true 2) orc (withData x.p (slotsStep (demo true 2) x).2) with
  | .ok hd => [0, 1].all fun k =>
      match evalBody (demo true 2) orc [] (hostedOpts x (slotsStep (demo true 2) x).1 hd.data) k with
      | .error (evs, _) => evs.isEmpty == (k == 0)
      | .ok _ => false
  | .error _ => false
#guard [([.connect, .micro], 2, true), ([.connect, .micro, .disconnect, .connect, .micro, .micro], 2, false)].all
  fun (ops, n, failed) => reaches (demo true 2) ops fun x =>
    x.p.h.queue.isEmpty && x.p.h.inst.isNone && x.tries + (if failed then 1 else 0) == n &&
      match runE (demo true 2) orc x [.disconnect, .connect, .micro, .micro] with
      | .ok z => z.p.h.inst.isNone == failed && z.errs.length == 2
      | .error _ => false

-- Destruction, with teardowns (`destroy_removes`, `destroy_after_flush`, `disconnect_destroys`).
#guard [true, false].all fun s => reaches (demo s 0)
  [.append .text, .connect, .micro, .micro, .key 0 (some 0), .flushSync, .micro] fun x =>
    x.p.h.queue.isEmpty && x.p.h.inst.isSome &&
      match runE (demo s 0) orc x [.disconnect] with
      | .ok y => !y.p.h.connected && y.live.isSome &&
          (destroyE y).events.length == y.events.length + 5
      | .error _ => false

-- Reads of contexts happen, although a component around the element set `k` (`reads_from_empty`,
-- `outer_invisible`).
#guard reaches (demo true 0) [.connect, .micro, .key 0 (some 0), .flushSync] fun x =>
  x.outer == around && (x.events.filter (·.isRead)).length == 3

/-- No component of `demo` sets `k`. -/
theorem not_sets (s : Bool) (n : Nat) : ¬ SetsKey (demo s n).life "k" := by
  rintro ⟨σ, c, A, S, w, hl, hm⟩
  simp only [demo] at hl
  cases hl with
  | here => simp [SvelteRender.Comp.setsOf] at hm
  | comp _ _ _ i t _ A S ht hl =>
    rcases i with _ | _ | i
    · obtain rfl : SvelteRender.Comp.Tmpl.comp _ _ = t := by simpa using ht
      cases hl with
      | here => simp [SvelteRender.Comp.setsOf] at hm
      | comp _ _ _ _ _ _ _ _ ht _ => simp at ht
    · obtain rfl : SvelteRender.Comp.Tmpl.slot _ _ = t := by simpa using ht
      cases hl with
      | slot _ _ _ a t _ _ _ _ ht hl =>
        rcases a with _ | a
        · obtain rfl : SvelteRender.Comp.Tmpl.comp _ _ = t := by simpa using ht
          cases hl with
          | here => simp [SvelteRender.Comp.setsOf] at hm
          | comp _ _ _ _ _ _ _ _ ht _ => simp at ht
        · simp at ht
    · simp at ht

/-- The hypotheses of `no_intro_then_intros`, `later_intros` and `hosted_then_intros`: the block of
    `demo` shows nothing at the creation, and a write shows an element whose intro plays. -/
example (s : Bool) : noNested (demo s 0).motion.prog = true ∧
    (∃ kids, (demo s 0).motion.prog[1]? = some (.ifb 2 0 kids) ∧
      dueL (begun (SvelteRender.MotionU.mount (demo s 0).motion [(0, []), (9, [0])] false) [(0, [1])]).var (some true) kids ≠ []) ∧
    MotionU.truthy ((start (F := Rat) [(0, []), (9, [0])] false).var 0) = false ∧
    MotionU.truthy ((begun (SvelteRender.MotionU.mount (demo s 0).motion [(0, []), (9, [0])] false) [(0, [1])]).var 0) = true := by
  cases s <;> exact ⟨by simp [noNested, demo], ⟨_, rfl, by simp [dueL, played]⟩, by decide +kernel, by decide +kernel⟩
#guard reaches (demo true 0) [.connect, .micro, .write 0 [1], .flushSync] fun x =>
  match x.live with | some l => !l.mo.failed && l.mo.runs.length == 1 | none => false

/-- `Creates` (`hosted_flush_intros`) for an item that an each block inside an element and a shown
    `{#if}` block adds: its own local directive plays, the local one below a nested block does
    not, the global one does. -/
example :
    let σ : Nat → MotionU.Val := fun v => if v = 0 then [1] else [1, 2]
    let body : List MotionU.UNode := [.el 4 [⟨true, false, false, 9, none⟩] none none
      [.ifb 5 0 [.el 6 [⟨true, false, false, 9, none⟩, ⟨true, false, true, 9, none⟩] none none []]]]
    Creates σ [.el 1 [] none none [.ifb 2 0 [.each 3 1 body]]]
      [.el 0 [] [.slot true [.mk [1] .on none [.slot true [.mk [1] .on none []]]]]]
      (dueL σ (some true) body) ∧
    dueL σ (some true) body = [(4, ⟨true, false, false, 9, none⟩), (6, ⟨true, false, true, 9, none⟩)] := by
  intro σ body
  refine ⟨.inEl (.inIf rfl (List.mem_singleton.mpr rfl) (.newItem (k := 2) ?_ rfl)), by simp [body, σ, dueL, played, MotionU.truthy]⟩
  show 2 ∈ σ 1
  decide

/-- Two instances of a component in one shadow root, one in the document (`css_added`). -/
example :
    let ops : List Css.COp := [.create (.hosted 0 1 false [.node, .shadow 9]), .create (.mounted 0 [.shadow 9]),
      .create (.mounted 0 [.node]), .flush, .create (.hosted 0 2 true [])]
    (Css.run [⟨some "h", false⟩] ops).styles (.shadow 9) = ["h"] ∧
      (Css.run [⟨some "h", false⟩] ops).styles .head = ["h"] ∧
      (Css.run [⟨some "h", false⟩] ops).styles (.shadow 2) = [] ∧ (Css.flushed ops).length = 3 := by
  decide +kernel

end SvelteElements.Pkg19CustomElements06.Examples
