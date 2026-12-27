/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": the hypotheses of the theorems of `Reqs.lean` and `Async.lean` hold together in cases
  that are not trivial.
-/
import SvelteElements.Pkg22CustomRenderers10Reqs
import SvelteElements.Pkg22CustomRenderers10Late

namespace SvelteElements.Pkg22CustomRenderers10.Examples

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Conn At Ready)

set_option autoImplicit false

/-- A custom renderer. -/
def rA : Rd := .custom 0 true true

/-- A target of the renderer `q`, the node 0, with the children 1 and 2. -/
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

theorem ready (q : Rd) : Ready (s0 q).w q 0 ([1] ++ 2 :: []) where
  ex := ⟨.fragment, none, by simp [s0]⟩
  par n hn := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨.text "old", [], by simp [s0]⟩
    · exact ⟨.text "after", [], by simp [s0]⟩
  diff := by decide
  lt := by show ∀ n ∈ _, n < 3; decide

/-- A mount with the anchor 2, and one without anchor; no attribute was set before. -/
example (q : Rd) : At (s0 q).w q 0 [1] (some 2) [] ∧ At (s0 q).w q 0 [1, 2] none [] ∧ ∀ c ∈ (s0 q).atts, c.2.1 < (s0 q).w.next :=
  ⟨ready q, ⟨ready q, rfl⟩, fun _ h => (List.not_mem_nil h).elim⟩

def P0 : Conns := fun _ => ⟨none, .fragment, [.text "x"], true⟩

/-- Such renderers connect (`async_as_dom`). -/
example : Pkg22CustomRenderers07.Connects P0.ans := fun _ => ⟨_, rfl⟩

/-- A child of the renderer `g` with a bound prop `w`, a function that assigns it, an action, an effect, a default slot and a named slot. -/
def child (g : Rd) (content : Src) : Src :=
  .comp g [("w", "d")] [.exSet "send" "w" (.cat (.var "w") (.str "*")), .user "fx" (.var "w")] [("w", .bind "s")] (some (.bind "ref")) content
    (.elem "x-child" [("title", .var "w")] [(true, "act", .var "w"), (false, "att", .var "w")] (.seq (.slot "default" [("item", .var "w")] .nil) (.slot "side" [] (.text (.str "none")))))

/-- A component of the renderer `g` with the child of `h`, content for its default slot with a `let:` directive, and an element with a `slot` attribute. -/
def root (g h : Rd) : Src :=
  .comp g [] [.state "s" (.str "S"), .state "ref" (.str ""), .exCall "go" "ref" "send", .exGet "now" (.var "s"), .mount "root"] [] none .nil
    (.seq (.elem "a-root" [("slot", .var "s")] [] (.text (.var "s")))
      (child h (.fill "default" [("item", "i")] (.elem "a-slot" [("title", .var "i")] [] (.text (.var "s"))))))

/-- The names that say which component contains an element: `x-` for the child, `a-` for the root. -/
def own (g h : Rd) (name : String) : Rd := if name = "x-child" then h else g

theorem owned (g h : Rd) : (root g h).Own (own g h) .dom := by simp [root, child, Src.Own, own]

example : ∃ g ps sc ats this content k, root rA .dom = .comp g ps sc ats this content k := ⟨_, _, _, _, _, _, _, rfl⟩

theorem linked : Linked .dom (root rA .dom).tpl ∧ Linked rA (root rA .dom).tpl ∧ Linked .dom (root .dom rA).tpl := by
  simp [root, child, Src.tpl, elab', Linked, rA]; decide

/-- Calls of a function that assigns the bound prop through `bind:this`, and flushes that end. -/
def used : List Op := [.flush, .call "go", .call "now"]

def seen (g h r : Rd) : Bool × List String × List (Bool × Bool) :=
  let L := life P0 9 r (root g h).tpl 0 (some 2) (used ++ [.flush]) (s0 r)
  (L.2.2, L.1.p.out, (crossings L.2.1.r L.2.1.i).map fun x => (x.1 == rA, x.2.guest == rA))

example : .destroy ∉ used := by decide

/-- The root in place, the child across a crossing, and the slot content across one back. -/
example : seen rA .dom rA = (true, ["act on x-child S", "att on x-child S", "fx S", "root mount", "go gives undefined", "now gives S*", "act update S*", "att off S", "att on x-child S*", "fx off S", "fx S*"],
    [(true, false), (false, true)]) := by decide

/-- The bindings as function bindings; the setter of `w` adds a text. -/
def functions (g h : Rd) : Src :=
  .comp g [] [.state "s" (.str "S"), .state "ref" (.str ""), .exCall "go" "ref" "send", .exGet "now" (.cat (.var "s") (.has (.var "ref")))] [] none .nil
    (.comp h [("w", "d")] [.exSet "send" "w" (.cat (.var "w") (.str "*")), .gone "child"] [("w", .fn (.cat (.str "<") (.var "s")) "s" (.cat (.var "v") (.str "!")))]
      (some (.fn (.var "ref") "ref" (.var "v"))) .nil (.text (.var "w")))

/-- The getter and the setter are used, `bind:this` ends with null, and the teardown of `unmount` runs. -/
example : (life P0 9 rA (functions rA .dom).tpl 0 (some 2) (used ++ [.flush, .destroy, .call "now"]) (s0 rA)).1.p.out =
    ["go gives undefined", "now gives <S*!y", "child gone", "now gives <S*!n"] := by decide +kernel

example : (Arg.fn (.var "ref") "ref" (.var "v")).entry [("ref", some (1, .arg), .cell 1)] = (some (1, .arg), .cell 1) := by decide

/-- After `unmount` every teardown ran, from the inside out, and the target has its old children. -/
example :
    let L := life P0 9 rA (root rA .dom).tpl 0 (some 2) [.flush, .destroy] (s0 rA)
    (L.1.p.out.drop 4, (L.1.w.st rA 0).map (·.children)) = (["act destroy", "att off S", "fx off S", "root unmount"], some [1, 2]) := by decide +kernel

example : (seen .dom .dom .dom).2.1 = (seen rA .dom rA).2.1 ∧ (seen .dom .dom .dom).2.2 = [] := by decide

/-- A bound prop: the parent has the signal 0 for `s`, and the child does not declare `w`. -/
example : IsState [("s", some (0, .arg), .cell 0)] "s" 0 ∧ ([("w", .bind "s")] : Atts).lookup "w" = some (.bind "s") ∧
    ¬declares [.exSet "send" "w" (.var "w")] "w" ∧ "w" ∈ ([("w", "d")] : List (String × String)).map (·.1) :=
  ⟨rfl, rfl, fun ⟨_, h⟩ => by simp at h, by decide⟩

/-- A slot with content of another renderer, which can be crossed. -/
example : (elab' (.fill "default" [] (.text (.str "x"))) rA fun _ => none).2 "default" = some ⟨rA, [], .text (.str "x")⟩ ∧ place .dom rA ≠ .cannotCross := by
  refine ⟨rfl, by decide⟩

/-- An `await` expression that exists while the source 0 is not 0, with the source 1 as its request. -/
def gated : Async.Late Nat := { init := fun _ => 0, n := 1, on := fun _ σ => σ 0 != 0, req := fun _ σ => σ 1, nodes := [.inl 0, .inr 0] }

/-- The update waits for the new expression; its result is shown with it, until the content is destroyed. -/
example :
    let views := fun es => (Async.late gated).dom ((Async.late gated).exec (Async.late gated).init es)
    views [] = some [some 0, none] ∧ views [.update [(0, 1), (1, 5)]] = some [some 0, none] ∧
      views [.update [(0, 1), (1, 5)], .resolve 0 7] = some [some 1, some 7] ∧ views [.update [(0, 1)], .resolve 0 7, .update [(0, 0)]] = some [some 0, none] := by
  decide +kernel

/-- The number of a renderer, and the renderer of a number. -/
def enc : Rd → Nat
  | .dom => 0
  | .custom n e h => 4 * n + (if e then 2 else 0) + (if h then 1 else 0) + 1

def dec : Nat → Rd
  | 0 => .dom
  | n + 1 => .custom (n / 4) (n % 4 / 2 == 1) (n % 2 == 1)

theorem dec_enc (g : Rd) : dec (enc g) = g := by
  cases g with
  | dom => rfl
  | custom n e h => cases e <;> cases h <;> simp [enc, dec] <;> omega

/-- A name with as many letters `a` in front of a hyphen as the number of the renderer says. -/
def tag (g : Rd) (name : String) : String := String.ofList (List.replicate (enc g) 'a' ++ '-' :: name.toList)

def untag (name : String) : Rd := dec (name.toList.takeWhile (· == 'a')).length

/-- **Every program, with any renderers, gets names that say where an element is written** (the hypothesis `Own` of `slot_content`). -/
theorem every_program (s : Src) : (s.label tag .dom).Own untag .dom := by
  refine label_own (fun g x => ?_) s .dom
  have h : ∀ (n : Nat) (l : List Char), ((List.replicate n 'a' ++ '-' :: l).takeWhile (· == 'a')).length = n := by
    intro n l
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ]
  simp only [untag, tag, String.toList_ofList, h, dec_enc]

end SvelteElements.Pkg22CustomRenderers10.Examples
