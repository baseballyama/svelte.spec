/-
  Annex D.7 (SvelteSSR), package 00-front-36: the hypotheses of the theorems of `Pkg00Front36.lean` hold together: `<X />` with `let X = $state(...)`, where a String stands for the
  component (which function a value is does not matter for `Tmpl`).
-/
import SvelteSSR.Pkg00Front36
import SvelteSSR.Pkg00Front33Examples

namespace SvelteSSR.Pkg00Front36Examples

open SvelteSSR SvelteSSR.Pkg00Front33See SvelteSSR.Pkg00Front36
open SvelteSSR.Pkg00Front33Examples (K e T)
open SvelteReactivity.Pkg00Front30 (Vals Rc RcOk newRc rec_new XV)
open SvelteReactivity.Pkg00Front30.Examples (hostOk wf_start)
open SvelteReactivity.Pkg00Front33Examples (h neat)

/-- What a component shows: one text. -/
def doc (s : String) : Shown Unit Unit := ⟨[.text s.toList], [], fun _ => []⟩

/-- Two components: the values `"x"` and `"y"`; every other value is none. -/
def f : Tmpl K (Shown Unit Unit → Prop)
  | .prim (.str "x") => some fun d => d = doc "one"
  | .prim (.str "y") => some fun d => d = doc "two"
  | _ => none

theorem wf : SvelteReactivity.Pkg00Front30.Wf K T := wf_start hostOk neat _

/-- **All hypotheses of `dyn_shows`**: a new block effect whose value is the first component. -/
example : dynK K (newRc K 1 (K.eval e) T).1 e f (doc "one") :=
  dyn_shows ((rec_new wf (K.eval_calm e wf.good) ⟨rfl, rfl⟩).1.wf wf) (rec_new wf (K.eval_calm e wf.good) ⟨rfl, rfl⟩).2 rfl (v := .prim (.str "x")) rfl ⟨_, rfl, rfl⟩

/-- `dyn_cond_static` with `js_const`: `<svelte:component this={X ? A : B}>` for two components that are never assigned, in the scope of the state variable `X`. -/
def ρ2 : SvelteReactivity.Pkg00Front30.Scope := (.idx 7, .prim (.str "x")) :: (.idx 8, .prim (.str "y")) :: SvelteReactivity.Pkg00Front33Examples.ρ
def A : K.Code := (.var 7, ρ2)
def B : K.Code := (.var 8, ρ2)
theorem constA : Const K A (.prim (.str "x")) := js_const (m := SvelteReactivity.Pkg00Front30.Examples.C.deep - 1) rfl rfl
theorem constB : Const K B (.prim (.str "y")) := js_const (m := SvelteReactivity.Pkg00Front30.Examples.C.deep - 1) rfl rfl
example (x : Shown Unit Unit) : dynP K T (condP K e A B) f x ↔ (seeK K Unit Unit T).ifb e (dynK K T A f) (dynK K T B f) x := dyn_cond_static constA constB f x

/-- `dyn_static`: the static component `A` shows `one`. -/
example (x : Shown Unit Unit) : dynK K T A f x ↔ x = doc "one" := dyn_static (r := fun d => d = doc "one") (constA.means wf.good) rfl x

/-- Equal keys are the same value, or two Numbers: `f` does not tell them apart. -/
theorem respects : ∀ u w : XV, SvelteReactivity.Pkg00Front30.keyEq u w = true → f u = f w := fun u w h => by
  unfold SvelteReactivity.Pkg00Front30.keyEq at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [of_decide_eq_true h]
  · rcases SvelteReactivity.Pkg00Front30.strictV_iff h with rfl | ⟨p, q, rfl, rfl, h⟩
    · rfl
    · rcases SvelteReactivity.Pkg00Front30.strictEq_num h with rfl | ⟨m, n, rfl, rfl⟩ <;> rfl

/-- `next_shows`: the block had the other component, so it makes the content. -/
example : dynK K (newRc K 1 (K.eval e) T).1 e f ((⟨.prim (.str "y"), doc "two"⟩ : Slot K _).next (.prim (.str "x")) fun _ => doc "one").body :=
  next_shows ((rec_new wf (K.eval_calm e wf.good) ⟨rfl, rfl⟩).1.wf wf) respects
    (rec_new wf (K.eval_calm e wf.good) ⟨rfl, rfl⟩).2 rfl rfl (fun h => by cases (show false = true from h)) fun _ => ⟨_, rfl, rfl⟩

/-- The same value keeps the content. -/
example (d : Shown Unit Unit) : (⟨.prim (.str "x"), d⟩ : Slot K _).next (.prim (.str "x")) (fun _ => doc "one") = ⟨.prim (.str "x"), d⟩ := next_keeps _ _ _ rfl

/-- The hypothesis of `Both.same`: a state agrees with itself. -/
example : (dynB K T T e fun _ => some (⟨fun d => d = doc "one", fun d => d = doc "one", True, fun _ _ => .rfl⟩ : Both Unit Unit)).ok := ⟨fun _ => .rfl, fun _ _ r h => by cases h; trivial⟩

end SvelteSSR.Pkg00Front36Examples
