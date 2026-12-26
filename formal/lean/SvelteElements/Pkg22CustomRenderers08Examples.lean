/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": the hypotheses of the theorems of `Shared.lean`,
  `Hydrate.lean` and `Object.lean` hold together in cases that are not trivial.
-/
import SvelteElements.Pkg22CustomRenderers08Cycle
import SvelteElements.Pkg22CustomRenderers08Hydrate
import SvelteElements.Pkg22CustomRenderers08Object

namespace SvelteElements.Pkg22CustomRenderers08.Examples

open SvelteElements

set_option autoImplicit false

/-! ## Shared containers -/

def rA : Rd := .custom 0 true true
def rZ : Rd := .custom 1 true true

/-- `rA` names the container 2, and `rZ`, in content of the container 2, the container 3. -/
def P1 : Answers := fun _ g o => ⟨some (.element "link"), if g = rA ∧ o = none then some 2 else if g = rZ ∧ o = some 2 then some 3 else none⟩

/-- Items that have content of `rZ` in content of `rA`. -/
def rows : Tm (List String) := .each (fun σ => σ.map fun x => (x, [x]))
  (.place rA (.seq (.text fun σ => σ.headD "") (.place rZ (.text fun σ => σ.headD ""))))

theorem named {i : Nat} {g : Rd} {o : Option Nat} {b : Nat} (h : (P1 i g o).box = some b) : o = none ∧ b = 2 ∨ o = some 2 ∧ b = 3 := by
  simp only [P1] at h
  split at h
  · rename_i e; cases h; exact .inl ⟨e.2, rfl⟩
  · split at h
    · rename_i e; cases h; exact .inr ⟨e.2, rfl⟩
    · cases h

/-- The hypotheses of `shared_container`, with the target 0 and the anchor 1. -/
example : Tree cycW.st cycW.next ∧ (∀ b, cycW.reg b = []) ∧ parOf cycW.st 1 = some 0 ∧ Exist P1 cycW.next := by
  refine ⟨cycW_tree, fun _ => rfl, rfl, fun i g o b h => ?_⟩
  rcases named h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

/-- The texts in the containers 2 and 3. -/
def texts (w : World) : List (List String) := [2, 3].map fun b => (kidsOf w.st b).filterMap fun n => match w.st n with
  | some ⟨.text s, _, _⟩ => if s = "" then none else some s
  | _ => none

/-- A run that completes: when user effects see the containers, their contents follow the items, also in the container of the
    crossings that are in content of the other container. Without the synchronization, they are in the order of the creation. -/
example : ((mount P1 rows .dom ["a", "b"] 1 cycW).steps P1 .dom 3 [.microtask, .flush ["b", "c", "a"]]).map (fun m => m.seen.map texts) =
    some [[["a", "b"], ["a", "b"]], [["b", "c", "a"], ["b", "c", "a"]]] := by decide +kernel

example : texts ((mount P1 rows .dom ["a", "b"] 1 cycW).before P1 .dom (.flush ["b", "c", "a"])).1 = [["a", "b", "c"], ["a", "b", "c"]] := by
  decide +kernel

/-- What `shared_container_order` says about the crossings of this run is not empty: after the update the instance has six crossings, three in each container, and
    the host nodes of two crossings of the container 3, which are in content of the container 2, are in this order. -/
example : ((mount P1 rows .dom ["a", "b"] 1 cycW).steps P1 .dom 3 [.microtask, .flush ["b", "c", "a"]]).map (fun m =>
    ((crossings m.i).map fun q => (q.1.box, q.2.length), (crossings m.i).all fun q => (crossings m.i).all fun r =>
      decide (q.1.box = r.1.box → q.1.node = r.1.node ∨ m.w.lt q.1 r.1 = true ∨ m.w.lt r.1 q.1 = true))) =
    some ([(2, 2), (3, 1), (2, 2), (3, 1), (2, 2), (3, 1)], true) := by decide +kernel

theorem cycW_par {n p : Nat} (h : parOf cycW.st n = some p) : n = 1 ∧ p = 0 := by
  match n with
  | 0 | 2 | 3 | _ + 4 => simp [cycW, parOf] at h
  | 1 => simp [cycW, parOf] at h; exact ⟨rfl, h.symm⟩

/-- The hypotheses of `shared_container_ends` about the nesting: the container 3 is only in content of 2, and neither has a
    parent. -/
example : Ordered P1 ∧ (∀ b b', Names P1 b → Names P1 b' → Below cycW.st b' b → b' = b) ∧ (∀ b, Names P1 b → ¬ Below cycW.st b 0) ∧
    Names P1 2 ∧ Names P1 3 := by
  have hb : ∀ b, Names P1 b → b = 2 ∨ b = 3 := fun b ⟨i, g, o, h⟩ => (named h).imp (·.2) (·.2)
  refine ⟨?_, fun b b' h _ hl => ?_, fun b h hl => ?_, ⟨0, rA, none, rfl⟩, ⟨0, rZ, some 2, rfl⟩⟩
  · refine ⟨fun b => b, fun i g b b' h _ => ?_⟩
    rcases named h with ⟨e, _⟩ | ⟨e, rfl⟩
    · cases e
    · cases e; decide
  · rcases hl with _ | ⟨_, p, e, _⟩
    · rfl
    · have := (cycW_par e).1; have := hb b h; omega
  · have := hb b h
    rcases hl with _ | ⟨_, p, e, _⟩
    · omega
    · have := (cycW_par e).1; omega

/-! ## Hydration -/

namespace Hyd
open SvelteElements.Pkg22CustomRenderers07 Hydrate

/-- The target of a hydration: the node 0 with the marker 1. -/
def w0 : Pkg22CustomRenderers07.World where
  st := fun q => if q = .dom then fun n => match n with
    | 0 => some ⟨.element "main" [], [1], none⟩
    | 1 => some ⟨.comment "", [], some 0⟩
    | _ => none else fun _ => none
  next := 2
  log := []
  calls := 0

def P0 : Pkg22CustomRenderers07.Answers := fun _ => .ok ⟨some (.element "link"), .fragment, [.text "x"], true⟩

/-- A custom renderer component between two DOM elements, with DOM content in it, and another one in a boundary that handles exceptions. -/
def page : Pkg22CustomRenderers07.Tm Nat :=
  .seq (.elem "p" (.text fun _ => .ok "a")) (.seq (.place rA (fun n => n) (.elem "s" (.place .dom (fun n => n) (.elem "i" .nil)))) (.seq (.elem "q" .nil)
    (.bnd ⟨true, true, false⟩ (fun _ n => n) .nil .nil (.place rA (fun n => n) (.text fun _ => .ok "b")))))

/-- The hypotheses of `hydrate_custom`, and a hydration without an exception that opens three crossings, while the server rendered
    two elements and the marker of the boundary. -/
example : Calm P0 page ∧ Ready w0 .dom 0 ([] ++ 1 :: []) ∧
    let srv := Pkg22CustomRenderers07.mk P0 (strip page) .dom 0 1 w0
    srv.err = none ∧ srv.w.log.length = 0 ∧ (Pkg22CustomRenderers07.tops srv.i).length = 3 ∧
    let o := hyd P0 page 0 (Pkg22CustomRenderers07.tops srv.i ++ [1]) srv.w
    o.err = none ∧ o.w.log.length = 3 ∧ (Pkg22CustomRenderers07.tops o.i).length = 5 := by
  refine ⟨⟨trivial, fun h => absurd h (by decide), trivial, rfl, fun _ _ _ _ => rfl, fun h => absurd h (by decide)⟩, ⟨⟨_, _, rfl⟩, fun n hn => ?_, by decide, by decide⟩, ?_⟩
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn; exact ⟨_, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Hyd

/-! ## Renderer objects -/

namespace Obj
open SvelteElements.Ext SvelteElements.Ext.Blk Object

/-- An element with an attribute, a listener and a text; and after an update another element before it. -/
def first : List INode := [.elem (0, [0]) "p" [("a", "1")] [("click", false, 0)] [.text (0, [1]) "x"]]
def next : List INode := [.elem (0, [2]) "q" [] [] [], .elem (0, [0]) "p" [] [("click", false, 0)] [.text (0, [1]) "y"]]

/-- The run on the object of the DOM as a renderer, whose `embed` and `host` are undefined. -/
def run : ORes ((Store Nat String × Nat) × List (Reg Nat)) Nat String Empty :=
  execO (ofR domX fun _ => none) .embed (koOf (domXLawful (E := Empty))) (life .fragment first [next] true) ((Store.empty, 0), []) []

/-- The hypothesis of `usable` that the reference completes with the outcomes of the renderer; the run binds four nodes, and it reads
    nine methods. -/
example : (execRefX (life .fragment first [next] true) (Store.empty, []) 0 run.1.tr).map (fun q => (q.2.1, q.2.2.1.isNone, q.2.2.2.length)) =
    some (4, true, 0) ∧ run.2.eraseDups = ["createFragment", "createElement", "setAttribute", "addEventListener", "createText", "insert",
      "removeAttribute", "setText", "remove"] := by
  decide +kernel

/-- The start of `usable`. -/
example : (domXLawful (V := String) (E := Empty)).inv ((Store.empty, 0), []) ∧ (domXLawful (V := String) (E := Empty)).labs ((Store.empty, 0), []) = [] := by
  exact ⟨fun _ _ => rfl, rfl⟩

/-- A program with a connection reads `embed`, and without one the object needs none: the hypothesis of `reads_listed`. -/
example : ¬ NoConnect (.connect none 0 fun _ => .done : XProg String Empty) := fun h => h

/-- Two objects that differ in a property that is not a method of the table (`unlisted_irrelevant`). -/
example : let O : Object.Obj String Unit Nat Empty := fun _ => none
    let O' : Object.Obj String Unit Nat Empty := fun q => if q = "name" then some fun _ s => .ok (.undef, s) else none
    (∀ q ∈ listed, O q = O' q) ∧ (O "name").isSome ≠ (O' "name").isSome := by
  refine ⟨fun q hq => ?_, by decide⟩
  dsimp only
  split
  · rename_i e; subst e; exact absurd hq (by decide)
  · rfl

end Obj

end SvelteElements.Pkg22CustomRenderers08.Examples
