/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": the hypotheses of the theorems of `Reqs.lean` hold together
  in cases that are not trivial.
-/
import SvelteElements.Pkg22CustomRenderers09Reqs

namespace SvelteElements.Pkg22CustomRenderers09.Examples

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Conn Answers Err At Ready Connects)

set_option autoImplicit false

/-- A custom renderer with `embed` and `host`, and one with neither. -/
def rA : Rd := .custom 0 true true
def rZ : Rd := .custom 1 false false

/-- A target of the renderer `q`, the node 0, with the children 1 and 2, and a `Map` with an entry. -/
def s0 (q : Rd) : St where
  w := {
    st := fun r => if r = q then fun n => match n with
      | 0 => some ⟨.fragment, [1, 2], none⟩
      | 1 => some ⟨.text "old", [], some 0⟩
      | 2 => some ⟨.text "after", [], some 0⟩
      | _ => none else fun _ => none
    next := 3
    log := []
    calls := 0 }
  p := { maps := [[("theme", some "dark")]] }

theorem ready (q : Rd) : Ready (s0 q).w q 0 ([1] ++ 2 :: []) where
  ex := ⟨.fragment, none, by simp [s0]⟩
  par n hn := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨.text "old", [], by simp [s0]⟩
    · exact ⟨.text "after", [], by simp [s0]⟩
  diff := by decide
  lt := by show ∀ n ∈ _, n < 3; decide

/-- A mount with the anchor 2, and one without anchor. -/
example (q : Rd) : At (s0 q).w q 0 [1] (some 2) [] ∧ At (s0 q).w q 0 [1, 2] none [] := ⟨ready q, ready q, rfl⟩

/-- Every call of `embed` and `host` gives a container; no renderer throws. -/
def P0 : Answers := fun _ => .ok ⟨none, .fragment, [.text "x"], true⟩
def F0 : Refuses := fun _ _ => none

theorem connects : Connects P0 := fun _ => ⟨_, rfl⟩

/-- A child that reads the context and shows it. -/
def child (g : Rd) : Tpl := .comp g [.get "t" "theme", .log (.var "t")] [] (.text (.var "t"))

/-- A component of `g` with a prop, state, a context, an effect, exports, an if block, and a child of `h`. -/
def comp (g h : Rd) : Comp where
  g := g
  ps := ["n"]
  sc := [.state "c" (.str "0"), .get "t" "theme", .set "theme" (.cat (.var "t") (.str "er")), .effect (.var "n"), .exSet "up" "c" (.str "1"), .exGet "now" (.var "c")]
  k := .seq (.text (.cat (.var "n") (.var "c"))) (.seq (.cond (.var "n") (child h)) (child h))

def opts (r : Option Rd) (a : Option Nat) : Opts := { target := 0, anchor := a, props := [("n", some "a")], context := some 0, renderer := r }

/-- The options of a context: the state is sound. -/
example (q : Rd) (r : Option Rd) (a : Option Nat) : Sound (s0 q) (opts r a) where
  wf i m h := by simp [s0] at h
  ctx i h := by simp [s0] at h
  given m h := by cases h; show 0 < 1; decide

/-- `Works`: the DOM, `rA` around a DOM child, and a mount with another renderer than that of the component. -/
example : Works P0 F0 .dom (comp rA .dom) (opts none (some 2)) (s0 .dom) := ⟨connects, by simp [Comp.tpl, comp, child, Linked]; decide, rfl, fun _ _ _ => rfl⟩
example : Works P0 F0 rA (comp rA .dom) (opts none none) (s0 rA) := ⟨connects, by simp [Comp.tpl, comp, child, Linked]; decide, rfl, fun _ _ _ => rfl⟩

def ok (m : St × Except Err Root) : Bool := match m.2 with
  | .ok _ => true
  | _ => false

/-- What instances show and log after new props, an export and flushes, with the exceptions. -/
def used : List Op := [.set [("n", none)], .flush, .call "up", .call "now", .set [("n", some "b")], .flush]

def run (m : St × Except Err Root) : Option (List String × Bool × Option Err) := match m with
  | (s, .ok R) => let o := ops P0 F0 used s R; some (o.1.p.out, o.2.1.live, o.2.2)
  | _ => none

/-- A mount with every kind of host, and the constructors, give an instance, and the uses throw nothing. -/
example : ok (mount P0 F0 (comp rA .dom) (opts none (some 2)) (s0 .dom)) = true ∧ ok (mount P0 F0 (comp .dom rA) (opts (some rA) none) (s0 rA)) = true ∧
    ok (mount P0 F0 (comp rA rA) (opts (some (.custom 7 true true)) none) (s0 (.custom 7 true true))) = true ∧
    ok (createClass P0 F0 (comp rA rA) (opts none none) (s0 .dom)) = true ∧ ok (newClass P0 F0 (comp rA rA) (opts none (some 2)) (s0 rA)) = true ∧
    ok (hostCE P0 F0 (comp rA rA) none 0 [] (s0 .dom)) = true := by decide

example : run (createClass P0 F0 (comp rA .dom) (opts none none) (s0 .dom)) = some (["darker", "darker", "a", "undefined", "now gives 1", "darker", "b"], true, none) := by decide
example : run (newClass P0 F0 (comp rA .dom) (opts none none) (s0 rA)) = run (createClass P0 F0 (comp rA .dom) (opts none none) (s0 .dom)) := by decide

/-- Components of one renderer only, and of two. -/
example : Uni (comp rA rA).g (comp rA rA).k ∧ ¬ Uni (comp rA .dom).g (comp rA .dom).k := by simp [comp, child, Uni]; decide

/-- A renderer that throws for a DOM node, here the node 0 or 2. -/
def F1 : Refuses := fun r n => if r = rA ∧ n < 3 then some "foreign" else none

example : ok (newClass P0 F1 (comp rA rA) (opts none none) (s0 .dom)) = false ∧ ok (newClass P0 F1 (comp rA rA) (opts none (some 2)) (s0 .dom)) = false ∧
    ok (createClass P0 F1 (comp rA rA) (opts none none) (s0 .dom)) = true := by decide

/-- With an anchor that the renderer refuses the constructor returns only when there is no content. -/
example : ok (newClass P0 F1 ⟨rA, [], [], .nil⟩ (opts none (some 2)) (s0 .dom)) = true := by decide

/-- Renderers without the methods for a crossing. -/
example : rZ ≠ .dom ∧ rZ.embed? = false ∧ rZ.host? = false ∧ ok (mount P0 F0 (comp rZ rZ) (opts none none) (s0 .dom)) = false ∧
    ok (mount P0 F0 (comp .dom .dom) (opts (some rZ) none) (s0 rZ)) = false := by decide

/-- A context that is set on one side of a crossing and read on the other (`cross_context`). -/
example : (match (mount P0 F0 (comp rA .dom) (opts none none) (s0 .dom)).2 with
    | .ok R => (parts R.i).map fun x => (x.1.isSome, x.2.1.tr, (nested x.2.2).map fun y => (y.1.isSome, y.2.1.tr))
    | _ => []) =
  [(true, [.get "theme" (some "dark"), .set "theme" (some "darker")], [(true, [.get "theme" (some "darker")]), (true, [.get "theme" (some "darker")])]),
    (true, [.get "theme" (some "darker")], []), (true, [.get "theme" (some "darker")], [])] := by decide

/-- `Sees` through a snippet of another renderer: a component of `rA` that sets a key, a DOM snippet in it, and a child of `rA` in the snippet, each
    across a crossing; the child reads the entry of the component and an entry of the option (`cross_context_deep`, `mount_context_given`). -/
def deep : Comp := ⟨rA, [], [.set "k" (.str "v")], .comp .dom [] [] (.elem "p" (.comp rA [.get "k" "k", .get "t" "theme"] [] (.text (.var "k"))))⟩

example : match (mount P0 F0 deep (opts none none) (s0 .dom)).2 with
    | .ok R => ∃ x cx c, x ∈ parts R.i ∧ x.2.1.tr = [.set "k" (some "v")] ∧ Sees "k" x.2.2 (some c, cx, .text 21 "v" (.val (some "v"))) ∧
        Sees "theme" R.i (some c, cx, .text 21 "v" (.val (some "v"))) ∧ cx.tr = [.get "k" (some "v"), .get "theme" (some "dark")]
    | _ => False :=
  ⟨_, _, _, List.mem_cons_self, rfl, .under List.mem_cons_self (by simp [enter, script]) (.here List.mem_cons_self),
    .under List.mem_cons_self (by intro u; show CEv.set "theme" u ∉ [CEv.set "k" (some "v")]; simp) (.under List.mem_cons_self (by simp [enter, script]) (.here List.mem_cons_self)), rfl⟩

end SvelteElements.Pkg22CustomRenderers09.Examples
