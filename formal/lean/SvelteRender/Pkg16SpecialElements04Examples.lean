/-
  Annex D.6 (SvelteRender), work package 16-special-elements-04: the hypotheses of the theorems of the
  package can be satisfied. Every example applies a theorem of the package to one page: an instance with

    <svelte:window onkeydown={h} onfoocapture={() => 5} class:c={g()} />
    <svelte:document use:h={p} bind:this={d} />
    <svelte:body {@attach h} bind:this={b} onmouseenter={h} style:color={h} />

  where the variable `h` is 0, `p` is 1, `d` is 2 and `b` is 3. A call of the function `u` returns the cleanup
  function `u + 100`.
-/
import SvelteRender.Pkg12Events03Command
import SvelteRender.Pkg16SpecialElements04Reqs

namespace SvelteRender.Pkg16SpecialElements04.Examples

open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02 SvelteRender.Pkg12Events03
open SvelteRender.Pkg12Events03.Cmd

def ret (u : Nat) (_ : List (JS Nat)) : Option Nat := some (u + 100)

/-- The document with `html` (2) and `body` (3), and the function 1 as the value of `h`. -/
def W : World Nat := steps ret World.init
  [.page .create, .page (.insert 2 0), .page .create, .page (.insert 3 2), .body 3, .set 0 (.fn 1),
    .set 1 (.str "p")]

def windowItems : List (SpItem Nat) :=
  [.event "onkeydown" (.expr 0), .event "onfoocapture" (.func 5), .classDir "c" (.call 9)]
def documentItems : List (SpItem Nat) := [.action 0 (some 1), .bindThis 2]
def bodyItems : List (SpItem Nat) :=
  [.attach (.expr 0), .bindThis 3, .event "onmouseenter" (.expr 0), .styleDir "color" (.value (.expr 0))]
def els : List (Host × List (SpItem Nat)) :=
  [(.window, windowItems), (.document, documentItems), (.body, bodyItems)]

theorem reach : Reach ret W := ⟨_, rfl⟩
theorem body_is : W.body = 3 := by decide +kernel
theorem insts_nil : W.insts = [] := rfl

/-- An event without effects of the handlers. -/
def ev (type : String) (bubbles : Bool) (target : Nat) : Ev Nat :=
  ⟨⟨fun _ => {}, fun _ => false⟩, [2, 3], type, false, bubbles, false, target⟩

/-- After the mount: a flush, and a second instance. -/
def os : List (Op Nat) := [.flush, .mount els]
theorem os_ok : ∀ o ∈ os, o ≠ .destroy W.insts.length := by
  intro o ho; simp only [os, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> intro h <;> cases h

theorem on_keydown : startsWithOn "onkeydown" = true := by decide +kernel
theorem on_mouseenter : startsWithOn "onmouseenter" = true := by decide +kernel

/-- `calm_called` (svelte-window.event): `keydown` on the window calls the function 1 with the event. -/
example : ∃ o ∈ ((steps ret (step ret W (.mount els)) os).fire (ev "keydown" false 1)).calls,
    o.fn = 1 ∧ o.args = [.event] ∧ o.at_ = 1 := by
  obtain ⟨o, ho, hk, -⟩ := calm_called (ret := ret) (ev := ev "keydown" false 1) (u := 1) reach (els := els)
    (t := .window) (items := windowItems) (by simp [els]) (n := "onkeydown") (e := .expr 0)
    (by simp [windowItems]) on_keydown os_ok (by decide +kernel) (by decide +kernel)
    (reaches_target (by decide +kernel) (ev "keydown" false 1) _) (by decide +kernel)
  simp only [UCall.key, Prod.mk.injEq] at hk
  exact ⟨o, ho, hk.2.1, hk.2.2.2.1, hk.2.2.2.2.2.1⟩

/-- `body_non_bubbling`: `mouseenter` on the body, which does not bubble. -/
example : ∃ o ∈ ((steps ret (step ret W (.mount els)) os).fire (ev "mouseenter" false 3)).calls,
    o.fn = 1 ∧ o.this = .node 3 := by
  obtain ⟨o, ho, hk, -⟩ := body_non_bubbling (ret := ret) (ev := ev "mouseenter" false 3) (u := 1) reach
    (els := els) (items := bodyItems) (by simp [els]) (n := "onmouseenter") (e := .expr 0)
    (by simp [bodyItems]) on_mouseenter os_ok rfl body_is.symm (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  simp only [UCall.key, Prod.mk.injEq] at hk
  exact ⟨o, ho, hk.2.1, by rw [hk.2.2.1, body_is]⟩

/-- `reaches_bubbling`: an event on the body that bubbles reaches the document and the window. -/
example : W.es.Reaches (ev "click" true 3) 0 false ∧ W.es.Reaches (ev "click" true 3) 1 false :=
  ⟨reaches_bubbling (by decide +kernel) rfl _, reaches_bubbling (by decide +kernel) rfl _⟩

/-- `current_handler`: the variable gets the function 7 and keeps it. -/
example : ∃ k, ∀ e : Ev Nat, ∀ c ∈ (steps ret (step ret (steps ret (step ret W (.mount els)) os)
    (.set 0 (.fn 7))) [.set 1 .null, .flush]).callsOf e k, c.2.1 = 7 := by
  obtain ⟨k, hk⟩ := current_handler (ret := ret) reach (els := els) (t := .window) (items := windowItems)
    (by simp [els]) (n := "onkeydown") (x := 0) (by simp [windowItems]) on_keydown os_ok
    (os2 := [.set 1 .null, .flush]) (by
      intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> intro h <;> cases h) 7 (by decide +kernel)
  exact ⟨k, fun e => (hk e).1⟩

/-- The hypothesis of `nullish_ignored`: the variable of the handler is null. -/
example : evalJ (steps ret (step ret W (.mount els)) [.set 0 .null]).vals (.expr 0) = .null := by
  decide +kernel

/-- The first mount binds only the variables 2 and 3. -/
theorem free {x : Nat} (h2 : x ≠ 2) (h3 : x ≠ 3) : Free (step ret W (.mount els)) x := by
  intro i j e he hd
  rcases mount_eff_cases els he with he | ⟨-, he⟩
  · unfold World.eff at he; rw [insts_nil] at he; cases he
  · obtain ⟨q, hq, hx, -⟩ := effsOf_binds he hd
    simp only [els, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp [windowItems, documentItems, bodyItems, h2, h3] at hx

/-- `action_called` (svelte-document.action): the action is called with the document and the parameter, and
    its cleanup function when the instance is destroyed. -/
example (os3 : List (Op Nat)) :
    (steps ret (step ret (steps ret (step ret (step ret W (.mount els)) .flush) os) (.destroy 0)) os3).trace 0 0 =
      [.called 1 [.node 0, .str "p"], .cleaned 101] :=
  (action_called (ret := ret) reach (els := els) (j := 0) (t := .document) (a := 0) (arg := some 1) rfl
    (os1 := []) (os2 := os) (by simp) os_ok (u := 1) (free (by decide) (by decide))
    (fun b hb => by cases hb; exact free (by decide) (by decide)) (by decide +kernel)).2 os3

/-- `window_capture_handler` (svelte-window.event.capture): `foo` on the body calls the function 5 in the
    capture phase of the window. -/
example : ∃ o ∈ ((steps ret (step ret W (.mount els)) os).fire (ev "foo" false 3)).calls,
    o.fn = 5 ∧ o.at_ = 1 ∧ o.capture = true := by
  obtain ⟨k, hk⟩ := window_capture_handler (ret := ret) reach (els := els) (items := windowItems)
    (by simp [els]) (t := "foo") (e := .func 5) (by simp [windowItems]) (by decide) (by decide) os_ok
  obtain ⟨A, B, h1, -, -, ⟨o, ho, ho', -⟩ | ⟨-, h⟩⟩ := hk (ev "foo" false 3) 5 rfl (by decide +kernel) rfl
  · simp only [UCall.key, Prod.mk.injEq] at ho'
    exact ⟨o, by rw [h1]; exact List.mem_append_left _ ho, ho'.2.1, ho'.2.2.2.2.2.1, ho'.2.2.2.2.2.2⟩
  · exact absurd h (not_stopped (by decide +kernel) 1 true)

/-- `attachment_called` (svelte-body.action): the attachment is called with the body. -/
example : (step ret (step ret W (.mount els)) .flush).trace 0 2 = [.called 1 [.node W.body]] :=
  (attachment_called (ret := ret) reach (els := els) (j := 2) (t := .body) (f := .expr 0) rfl (os := [])
    (by simp) (u := 1) (by decide +kernel)).2 (by simp)

/-- `directive_cleaned`: the attachment gets another value, and then the instance is destroyed. -/
example : (steps ret W [.mount els, .flush, .set 0 (.fn 7), .flush, .destroy 0]).trace 0 2 =
    [.called 1 [.node 3], .cleaned 101, .called 7 [.node 3], .cleaned 107] := by decide +kernel

/-- `bind_this` (svelte-body.bind-this): the variable has the body, and null after the destruction. -/
example :
    (step ret (step ret W (.mount els)) .flush).vals 3 = .node W.body ∧
      (step ret (step ret (step ret W (.mount els)) .flush) (.destroy 0)).vals 3 = .null :=
  bind_this (ret := ret) (W := W) (els := els) (t := .body) (items := bodyItems) (by simp [els]) (x := 3)
    (by simp [bodyItems]) (fun i j e he => by unfold World.eff at he; rw [insts_nil] at he; cases he)
    (by
      intro q hq hx
      simp only [els, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp [windowItems, documentItems] at hx ⊢)
    (os1 := []) (os2 := []) (by simp) (by simp)

/-- `Leaves` allows assignments of other variables, further flushes and the destruction of other instances. -/
example : ∀ o ∈ ([.set 0 .null, .flush, .destroy 1] : List (Op Nat)), Leaves 0 3 o := by
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> simp [Leaves]

end SvelteRender.Pkg16SpecialElements04.Examples
