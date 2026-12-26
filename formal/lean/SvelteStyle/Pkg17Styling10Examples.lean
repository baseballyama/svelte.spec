/-
  Annex D.8 (SvelteStyle), work package 17-styling-10: applications of the theorems with every hypothesis discharged, on one
  page, `#guard` checks of the model, and the hash of the reference implementation, which is not injective.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling10History

namespace SvelteStyle.Pkg17Styling10

open SvelteStyle SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07 SvelteStyle.Pkg17Styling08

/-- `p { order: 1 }` and `@keyframes k`. -/
def exSheet : List Item :=
  [.at "keyframes" "k" (some []), .rule [⟨1, [⟨2, none, [.type "p" none]⟩]⟩] [.decl "order" "1", .decl "animation-name" "k"]]

/-- Two components with the same text and different `filename` options, both injected, and an external one. -/
def exA : Comp := { filename := some "A.svelte", injected := true, sheet := exSheet, template := [.el 0 "p" [] []] }
def exB : Comp := { exA with filename := some "B.svelte" }
def exX : Comp := { exA with filename := some "X.svelte", injected := false }
def exComps : List Comp := [exA, exB, exX]

/-- A page: a document with its head and body (0 to 2), another document (3 to 5), an element that is not connected (6), and
    a shadow root (7) on the body. -/
def exPage : St := { nodes := [⟨.doc, none, 0, none⟩, ⟨.head, some 0, 0, none⟩, ⟨.el "body" [] none, some 0, 0, none⟩,
  ⟨.doc, none, 3, none⟩, ⟨.head, some 3, 3, none⟩, ⟨.el "body" [] none, some 3, 3, none⟩, ⟨.el "div" [] none, none, 0, none⟩, ⟨.shadow 2, none, 0, none⟩] }

/-- An instance of `exA` that contains one of `exB` and one of `exX`. -/
def exBody : List Out := [.el "p" [] 0 [], .inst 1 [.el "p" [] 0 []], .inst 2 [.el "p" [] 0 []]]

theorem exFree : Free exPage.nodes := by
  intro d hd _
  simp only [exPage, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem exRoot2 : RootIs exPage.nodes 2 0 := ⟨1, _, 0, rfl, rfl, rfl, _, rfl, rfl⟩
theorem exRoot5 : RootIs exPage.nodes 5 3 := ⟨1, _, 3, rfl, rfl, rfl, _, rfl, rfl⟩
theorem exRoot6 : RootIs exPage.nodes 6 6 := ⟨0, rfl, _, rfl, rfl⟩
theorem exRoot7 : RootIs exPage.nodes 7 7 := ⟨0, rfl, _, rfl, rfl⟩

theorem exGood : Good exPage := by
  refine ⟨⟨fun i hi => ?_, fun d hd host hk => ?_⟩, fun q hq => by simp [exPage] at hq⟩
  · match i, hi with
    | 0, _ => exact ⟨0, 0, rfl, _, rfl, rfl⟩
    | 1, _ => exact ⟨0, 1, _, 0, rfl, rfl, rfl, _, rfl, rfl⟩
    | 2, _ => exact ⟨0, exRoot2⟩
    | 3, _ => exact ⟨3, 0, rfl, _, rfl, rfl⟩
    | 4, _ => exact ⟨3, 1, _, 3, rfl, rfl, rfl, _, rfl, rfl⟩
    | 5, _ => exact ⟨3, exRoot5⟩
    | 6, _ => exact ⟨6, exRoot6⟩
    | 7, _ => exact ⟨7, exRoot7⟩
    | n + 8, hi => exact absurd hi (by simp [exPage])
  · simp only [exPage, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases hk

theorem exKf : (false, "k") ∈ kfRules false exSheet := by
  have h : isKeyframes "keyframes" = true := by decide +kernel
  simp [exSheet, kfRules, h]

-- css.scope.per-component, css.keyframes.per-component: identical style sheets
example : exA.content.scope ≠ exB.content.scope := scope_ne (a := exA) (b := exB) rfl rfl (by decide)
example := scope_per_component (comps := exComps) (i := 0) (j := 1) (a := exA) (b := exB) rfl rfl rfl rfl (by decide)
example := keyframes_per_component (a := exA) (b := exB) rfl rfl (by decide) (p1 := "k") (p2 := "k")
  exKf (by decide +kernel) exKf (by decide +kernel)
example (t : Tree Own) := view_own (comps := [exA, exB]) (i := 0) (a := exA) rfl rfl (by
  intro j b hj hn
  match j, hj, hn with
  | 0, _, hn => exact absurd rfl hn
  | 1, hj, _ => simp at hj; subst hj; exact ⟨rfl, by decide⟩
  | n + 2, hj, _ => simp at hj) t

-- the requirements on injected style sheets
example := injected_client (comps := exComps) (t := 2) exFree rfl exRoot2 rfl rfl (h := 1) rfl 0 exBody 1 exB (by simp [exBody, instsL, instsO]) rfl (Or.inl rfl)
example := injected_shadow (comps := exComps) (t := 7) exFree rfl exRoot7 rfl rfl 0 exBody
example := injected_detached (comps := exComps) (t := 6) (h := 1) rfl exRoot6 rfl (by simp) (by simp) rfl ⟨rfl, rfl⟩ rfl 0 exBody
example := injected_other_document (comps := exComps) (t := 5) (h := 4) rfl exRoot5 rfl rfl rfl 0 exBody
example := (injected_per_component (comps := exComps) (t := 2) (v := 1) rfl exRoot2 rfl 0 exBody (c1 := 0) (c2 := 1) (by simp) (by simp [exBody, instsL, instsO])
  rfl rfl (Or.inl rfl) (Or.inl rfl)).2.2 rfl rfl (by decide)
example := injected_kept (comps := exComps) (t := 2) (v := 1) exFree rfl exRoot2 rfl 0 exBody rfl (Or.inl rfl) [.destroy 0]
example := external_client (comps := exComps) (s := exPage) exFree rfl [.mount 2 2 [.el "p" [] 0 []], .flush, .destroy 0] (by
  intro c hc k hk
  simp [created, instsL, instsO] at hc
  subst hc
  cases hk
  exact ⟨rfl, rfl⟩)
example := hydrate_server (comps := exComps) (t := 2) (h := 1) rfl exRoot2 rfl rfl rfl 0 exBody ["title"] (by
  intro c hc k hk
  match c, hk with
  | 0, hk | 1, hk | 2, hk => cases hk; rfl
  | n + 3, hk => simp [exComps] at hk)

-- at any time: the element with the mount moves into the shadow tree while another mount waits
example := injected_history (comps := exComps) exGood 6 0 exBody [.mount 2 1 [], .move 6 7, .destroy 1]
  (valid_first (n := 8) _ _ (by simp [Op.ok]) (Nat.le_refl _)) (by simp [Waits, exPage]) (c' := 1) (k := exB) (by simp [exBody, instsL, instsO]) rfl (Or.inl rfl)
example := (injected_any_state (comps := exComps) (t := 6) (v := 1) exGood (by simp [exPage]) rfl 0 exBody).1 0 exA (by simp) rfl (Or.inl rfl)

-- css.output.external: the rule for `p` is kept (computed by the interpreter)
#guard !(usedOf exX.marks.used [⟨1, [⟨2, none, [.type "p" none]⟩]⟩]).isEmpty
example (h : (usedOf exX.marks.used [⟨1, [⟨2, none, [.type "p" none]⟩]⟩]).isEmpty = false) := ((external_applies (k := exX)).2 rfl rfl).2 (rc := []) (sel := [⟨1, [⟨2, none, [.type "p" none]⟩]⟩]) (block := [.decl "order" "1", .decl "animation-name" "k"])
  (.here (by simp [exX, exA, exSheet, rulesIn])) h (by decide +kernel)

/-- The numbers of style elements of the nodes of the page after some operations. -/
def exCounts (ops : List Op) : List Nat :=
  let s := run (exComps.map compile) exPage ops
  (List.range 8).map fun u => (stylesIn s.nodes u).length

-- the head of the document of the target, the shadow root, and the head of the node document of an element that is not connected
#guard exCounts [.mount 2 0 exBody, .flush] == [0, 2, 0, 0, 0, 0, 0, 0]
#guard exCounts [.mount 5 0 exBody, .flush] == [0, 0, 0, 0, 2, 0, 0, 0]
#guard exCounts [.mount 6 0 exBody, .flush] == [0, 2, 0, 0, 0, 0, 0, 0]
#guard exCounts [.mount 7 0 exBody, .flush] == [0, 0, 0, 0, 0, 0, 0, 2]
-- several instances, and destruction
#guard exCounts [.mount 2 0 exBody, .mount 2 1 [], .flush, .destroy 0, .destroy 1, .mount 6 0 [], .flush] == [0, 2, 0, 0, 0, 0, 0, 0]
-- the target is chosen when the effects run: the element moved to the other document and out of it again
#guard exCounts [.mount 6 0 exBody, .move 6 7, .flush] == [0, 0, 0, 0, 0, 0, 0, 2]
#guard exCounts [.mount 6 0 exBody, .move 6 5, .remove 6, .flush] == [0, 0, 0, 0, 2, 0, 0, 0]
-- elements of the component that passes them as children create no instance; an instance among them does
#guard exCounts [.mount 2 0 [.inst 2 [.snip 0 [.el "p" [] 0 [], .inst 1 []]]], .flush] == [0, 2, 0, 0, 0, 0, 0, 0]
-- several mounts wait
#guard exCounts [.mount 6 0 [], .mount 2 1 [], .move 6 7, .mount 5 1 [], .destroy 2, .flush] == [0, 1, 0, 0, 0, 0, 0, 1]
-- an instance that is destroyed before its effects run, and an external one
#guard exCounts [.mount 2 0 exBody, .destroy 0, .flush] == [0, 0, 0, 0, 0, 0, 0, 0]
#guard exCounts [.mount 2 2 [], .flush] == [0, 0, 0, 0, 0, 0, 0, 0]

/-- The hash of the reference implementation (`hash` in `utils.js`), of 32 bits, for a text without `\r` of code points below U+10000: a number,
    which is written in base 36. The default `cssHash` applies it to the `filename`, relative to `rootDir`. -/
def refHash (s : String) : UInt32 := s.toList.reverse.foldl (fun h c => ((h <<< 5) - h) ^^^ c.val) 5381

-- **The reference gives two different `filename` options the same scope**, against css.scope.per-component: the hash is not injective
#guard refHash "src/Aaoy.svelte" == refHash "src/Aapx.svelte" && "src/Aaoy.svelte" != "src/Aapx.svelte"

end SvelteStyle.Pkg17Styling10
