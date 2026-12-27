/-
  Annex D.7 (SvelteSSR), package 15-components-11: the hypotheses of the theorems can be satisfied, and the
  executions that they speak about contain the events in question.
  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg15Components11Frame
import SvelteSSR.Pkg15Components11Server

namespace SvelteSSR.Pkg15Components11.Examples

open SvelteRender.Pkg15Components06

/-- A component that reads the key `true` in its script, in an effect and in a child. -/
def reader : Code :=
  .comp (.seq (.get 1 (.bool true)) (.reg .effect 2 (.get 3 (.bool true))))
    (.elem none (.comp (.get 4 (.bool true)) (.live .prop) none) (.lit 7)) none

/-- A state outside of all components, and one in a component whose ancestor has set the key `false`. -/
def top : St := {}
def inside : St := (run false (.set (.bool false) .null) (.lit 0) (openI top)).2

theorem good_top : Good top.x := ⟨fun i r h => by simp [top] at h, by simp [top]⟩

theorem good_inside : Good inside.x :=
  (view_set (m := []) (good_enter good_top _ good_top.lt _) rfl _ _).1

example : view top.x = none ∧ view inside.x = some [(.bool false, .null)] := ⟨rfl, rfl⟩

/-- `depends_on_visible`: different contexts, the same entries. -/
example : ∃ s s' : St, Good s.x ∧ Good s'.x ∧ view s.x = view s'.x ∧ s.x.recs.length ≠ s'.x.recs.length :=
  ⟨inside, openI inside, good_inside, good_enter good_inside _ good_inside.lt _, rfl, by decide⟩

/-- `option_as_ancestor`: a call in a component, and an ancestor outside of all components. -/
example : Good inside.x ∧ Good top.x ∧ top.x.cur = none ∧ inside.x.cur ≠ none := ⟨good_inside, good_top, rfl, by decide⟩

/-- `option_only`, `given_map_unchanged`: with the option only its entries are seen, without it those of the caller. -/
example : (life 2 (.api 0 .mount false (.comp (.all 1) .skip none) (.lit 0) (some [(.bool true, .null)])) (.lit 0) inside []).log =
      [.all 1 (.map [(.bool true, .null)]), .ret 0 none] ∧
    (life 2 (.api 0 .mount false (.comp (.all 1) .skip none) (.lit 0) none) (.lit 0) inside []).log =
      [.all 1 (.map [(.bool false, .null)]), .ret 0 none] := ⟨rfl, rfl⟩

/-- `wrapper_context`, `wrapper_context_life`: a component that reads the key and does not set it. -/
theorem fits_reader (v : Val) : reader.Fits (keyFrame (.bool true) v) := ⟨⟨trivial, trivial⟩, trivial, trivial⟩

example : (Code.set (.bool false) .null).Fits (keyFrame (Lit.bool true).val Val.null) := by
  show svz (Val.bool false) (Val.bool true) = false
  rfl

example : (life 2 (.api 0 .hydrate false (.wrap (.seq (.set (.bool true) .null) .skip) reader) (.lit 0) none) (.lit 0) top
    [.flush]).log = [.got 1 (.bool true) (.val (.bool true)) (.val .null), .got 4 (.bool true) (.val (.bool true)) (.val .null),
      .ret 0 none, .called .effect 2, .got 3 (.bool true) (.val (.bool true)) (.val .null)] := rfl

/-- The wrapper function of `wrapper_context` may also throw before it calls the component. -/
example : (run true (.api 0 .mount false reader (.lit 0) none) (.lit 0) inside.alone).1 = some unavailable := rfl

/-- `server_api_fails`: a call without `try` in a child of the root. -/
example : (Code.comp .skip (.elem none (.comp (.api 0 .hydrate false reader (.lit 0) none) .skip none) (.lit 0)) none).must = true :=
  rfl

/-- `render_fails`: the call is in an `onDestroy` callback of the component of a dynamic component element. -/
example : (Code.comp .skip (.dyn 1 1 (fun _ => .comp (.reg .onDestroy 2 (.api 3 .unmount false reader (.lit 0) none)) .skip none)
    (.lit 0)) none).Reaches := .inr fun _ => .inl ⟨rfl, rfl⟩

/-- `wrapper_as_ancestor`: a state in a component, and a component that sets the key itself. -/
example : view inside.x = some [(.bool false, .null)] := rfl

/-- `dynamic_server`: both cases. -/
example : ∃ cs : Nat → Code, (cs 0).nullish = true ∧ (cs 1).nullish = false :=
  ⟨fun n => if n = 0 then .undef else reader, rfl, rfl⟩

end SvelteSSR.Pkg15Components11.Examples
