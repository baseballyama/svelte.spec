/-
  Annex D.7 (SvelteSSR), package 00-front-33: the hypotheses of the theorems of `Pkg00Front33See.lean` hold together, for the values of the machine and for those
  of ECMAScript.
-/
import SvelteSSR.Pkg00Front33See
import SvelteReactivity.Pkg00Front33Examples

namespace SvelteSSR.Pkg00Front33Examples

open SvelteSSR SvelteSSR.Pkg00Front33See
open SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22
open SvelteSSR.Pkg00Front30 (Closed Shows oldVals)
open SvelteReactivity.Pkg00Front30 (Vals Rc RcOk newRc rec_new jsVals XV)
open SvelteReactivity.Pkg00Front33Mean (Means Right means_ok)

/-! ## The values of the machine: `{a ? 'yes' : 'no'}` with a state variable -/

def a : CE := .get ([], 0)
def ns : List CE := [a]
theorem closed : Closed ns := fun c hc h => by cases List.mem_singleton.mp hc; cases h

/-- The store of the machine, and the state with the same values. -/
def S' : Pkg00Front22.Sto := { val := fun _ => ⟨.str "x", none⟩, ver := fun _ => 0, dd := fun _ => none, now := 0, ed := [] }
def S : StoK V := { val := fun _ => ⟨.str "x", none⟩, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false }

theorem shows : Shows ns S.val S' := fun _ _ => rfl
theorem known : ∀ d ∈ SvelteSSR.Pkg00Front30.leaves a, d ∈ ns := fun _ h => h
theorem oldOk : OldOk ns closed S S' a := fun c hc => by cases List.mem_singleton.mp hc; exact .src rfl

/-- `{a}` shows the text that `seeA` gives. -/
example : (seeK (oldVals ns closed) Spec (List CAct) S).text (leaf a) (codeO ns closed a known) ⟨((seeA S').text a).dom, [], ((seeA S').text a).hands⟩ := old_text (e := a) shows trivial known oldOk

/-- `{#if a}` shows the first branch. -/
example : (seeK (oldVals ns closed) Spec (List CAct) S).ifb (codeO ns closed a known) (fun x => x = .none) (fun _ => False) .none :=
  (old_ifb (x := fun x => x = .none) (y := fun _ => False) (a := (seeA S').nil) (b := (seeA S').nil) (u := .none) (e := a) shows trivial known oldOk rfl (by split <;> rfl) (by split <;> rfl)).1

/-! ## The values of ECMAScript: `{a}` after its first run -/

open SvelteReactivity.Pkg00Front30.Examples (C hostOk wf_start)
open SvelteReactivity.Pkg00Front33Examples (h ρ neat)

abbrev K : Vals (SvelteReactivity.StateExt.SV SvelteReactivity.Pkg00Front30.Prim) := jsVals C hostOk
def e : K.Code := ((.sig 0 : SvelteReactivity.Pkg00Front30.Ex), ρ)
def T : StoK (SvelteReactivity.StateExt.SV SvelteReactivity.Pkg00Front30.Prim) := SvelteReactivity.Pkg00Front33Examples.S

/-- **All hypotheses of `text_shows` together**: a new effect of a tag, whose text the template shows. -/
example : (seeK K Unit Unit (newRc K 1 (textK K e) T).1).text (fun t => [.text t.toList]) e ⟨[.text "x".toList], [], fun _ => []⟩ :=
  text_shows ((rec_new (wf_start hostOk neat _) (textK_calm e _ ⟨h, rfl, neat⟩) ⟨rfl, rfl⟩).1.wf (wf_start hostOk neat _)) (rec_new (wf_start hostOk neat _) (textK_calm e _ ⟨h, rfl, neat⟩) ⟨rfl, rfl⟩).2 rfl rfl

/-- The hypothesis of `Both.same`: a state agrees with itself. -/
example : ((bothK K Unit Unit T T).text (fun t => [.text t.toList]) e).ok := fun _ => .rfl

/-- `Uniq`: the keys of an each block. -/
example : Uniq K.keyed [(.prim (.str "a") : XV), .prim (.str "b")] :=
  ⟨fun w hw => by cases List.mem_singleton.mp hw; rfl, fun w hw => (by cases hw), trivial⟩

/-! ## The objects of the component: `{o[a]}` with `const o = { [a]: 'x' }` -/

open SvelteReactivity.Pkg00Front33Examples (hO ρO pO SO neatO lateO wfO)

/-- The values of a component whose objects are those of the memory after its script. -/
abbrev KO : Vals (SvelteReactivity.StateExt.SV SvelteReactivity.Pkg00Front30.Prim) := K.from (.mem hO)
def eO : K.Code := ((.get (.var 0) (.lit (.sym 0)) : SvelteReactivity.Pkg00Front30.Ex), ρO)

/-- The hypotheses of `text_shows` hold for them too: the text is `x`. -/
example : (seeK KO Unit Unit (newRc KO 1 (textK KO eO) SO).1).text (fun t => [.text t.toList]) eO ⟨[.text "x".toList], [], fun _ => []⟩ :=
  text_shows (K := KO) ((rec_new (K := KO) wfO (textK_calm (K := KO) eO _ wfO.good) ⟨rfl, rfl⟩).1.wf wfO) (rec_new (K := KO) wfO (textK_calm (K := KO) eO _ wfO.good) ⟨rfl, rfl⟩).2 rfl rfl

/-- With `K` alone the template could show nothing for the same state, so a theorem about a component has to use `Vals.from` (`weak`, `strong`). -/
example : (seeK K Unit Unit SO).text (fun t => [.text t.toList]) eO ⟨[.text []], [], fun _ => []⟩ := by
  refine ⟨"", ⟨SO.val, .mem SvelteReactivity.Pkg00Front30.mem0, .mem SvelteReactivity.Pkg00Front30.mem0, [], .world (.put (.world (.put (.ret _ _)))), ⟨_, rfl, SvelteReactivity.Pkg00Front30.Examples.neat0⟩, fun a e => ?_, fun s hs => by cases hs⟩, rfl⟩
  cases e
  exact ⟨hO, rfl, ⟨fun i r h => by simp [SvelteReactivity.Pkg00Front30.mem0] at h, by decide, by decide, fun _ _ => rfl⟩⟩

end SvelteSSR.Pkg00Front33Examples
