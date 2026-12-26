/-
  Annex D.7 (SvelteSSR), package 08-async-10: examples, checked when the library is built. The hypotheses of the theorems of
  `Pkg08Async10Thm.lean` are satisfiable, and a hydration at a wrong position is a mismatch in this model.
-/
import SvelteSSR.Pkg08Async10Thm

namespace SvelteSSR.Pkg08Async10.Examples

open SvelteRender.Pkg16SpecialElements06 (Val)
open Pkg16SpecialElements07 (DN D erL idsF)

/-- The values of the server. -/
def E : Out := fun a => if a = "c" then .bool true else if a = "none" then .null else .str a

/-- An element with an async attribute and text, an async if block with an async text in it, and an async text that is empty. -/
def content : List Node :=
  [.el "div".toList [("title".toList, [.tag (.wait "t")])] [.text [.txt "a ".toList, .tag (.wait "x")]],
   .block (.wait "c") fun v => if v = .bool true then [.el "b".toList [] [.text [.tag (.wait "y")]]] else [],
   .text [.tag (.wait "none")]]

/-- A boundary whose content is `content` and whose snippet has an element, between two elements. -/
def around : List Node :=
  [.el "i".toList [] [.text [.tag (.wait "x")]], .boundary [.el "u".toList [] [.text [.txt "wait".toList]]] content, .el "s".toList [] []]

/-- The settlements of `content`, in an order in which the inner expression comes last. -/
def evs : List Ev := [.micro, .settle "none" .null, .settle "c" (.bool true), .settle "x" (.str "x"), .settle "t" (.str "t"), .settle "y" (.str "y"), .micro]

example : plainL E content = true := by decide
example : wfList .html (outOf E content) = true := by decide
example : wfList .html (outOf E around) = true := by decide

/-- `Page` holds for both templates. -/
example : ∃ D n pre X post r q, Page E content D n pre X post r q := ⟨_, _, _, _, _, _, page_html E content (by decide) |>.choose_spec.choose_spec⟩
example : ∃ D n pre X post r q, Page E around D n pre X post r q := ⟨_, _, _, _, _, _, page_html E around (by decide) |>.choose_spec.choose_spec⟩

/-- `Same` holds for the events, and they settle everything. -/
example : Same E evs := by intro a v h; simp only [evs, List.mem_cons, reduceCtorEq, false_or, Ev.settle.injEq, List.not_mem_nil, or_false] at h; grind [E]
example : ((hydrate content (target E content).1 (target E content).2).run evs).runs = [] := by decide +kernel
example : ((hydrate around (target E around).1 (target E around).2).run evs).runs = [] := by decide +kernel

/-- Before the last settlement, the boundary shows its snippet. -/
example : ((hydrate around (target E around).1 (target E around).2).run (evs.take 5 ++ [.micro])).runs = ["y"] := by decide +kernel

/-- `Each` holds for the settlements of pending runs. -/
example : Each (hydrate content (target E content).1 (target E content).2) evs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

/-- A page among other nodes. -/
example : Page E [.text [.tag (.wait "x")]] [.el 0 "nav".toList [] [], .com 1 rO, .com 2 tO, .text 3 "x".toList, .com 4 bC, .com 5 rO] 6
    [.el 0 "nav".toList [] []] [.com 2 tO, .text 3 "x".toList] [.com 5 rO] 1 4 :=
  ⟨rfl, rfl, by simp, by decide, by decide⟩

/-- Another value on the client than on the server selects another branch: its content does not fit the range, and this is a mismatch. -/
example : ((hydrate content (target E content).1 (target E content).2).run [.settle "c" (.bool false)]).ok = false := by decide +kernel

/-- `Shows` and `Now` are not true of a snippet that stays after the async work of the content has settled. -/
example (H : Name → Prop) (ds : List D) : ¬ Shows E H (fun _ => False) [.boundary [.el ['u'] [] []] []] (.comment pO :: .element .html ['u'] [] [] [] :: ds) := by
  intro h
  generalize hd : (DNode.comment pO :: .element .html ['u'] [] [] [] :: ds : List D) = l at h
  cases h with
  | pending h => obtain ⟨_, h, _⟩ := h; exact h
  | content _ h => cases h; simp at hd

end SvelteSSR.Pkg08Async10.Examples
