/-
  Annex D.1, package 00-front-36: the hypotheses of the theorems of `Pkg00Front36.lean` hold together (`05-derived-effects/derived-error-dependency-caught`):

    let s = $state(0); const bad = $derived.by(() => { if (s) throw 'x'; return s; }); const calm = $derived.by(() => { try { return bad; } catch (x) { return 'caught'; } });

  A handler writes `s`, and then the template reads `calm`: it gets the exception, and the next read evaluates the function.
-/
import SvelteReactivity.Pkg00Front36
import SvelteReactivity.Pkg00Front30Command

namespace SvelteReactivity.Pkg00Front36Examples

open SvelteReactivity.StateExt SvelteReactivity.Pkg00Front30 SvelteReactivity.Pkg00Front36

def str (s : String) : Ex := .lit (.str s)

def C : Cx where
  fns := fun f => ⟨[], none, if f = 0 then .cond (.sig 0) (.thr (str "x")) (.ret (.sig 0)) else .try_ (.ret (.der 1)) 9 (.ret (str "caught")), true⟩
  cls := fun _ => { fields := [], meths := [], ctor := none }
  lib := fun _ => none
  host := fun _ vs => M.pure (.prim (.nat vs.length))
  base := none
  deep := 20

theorem hostOk : HostOk C := fun _ _ _ _ => U.pure _
abbrev K : Vals (SV Prim) := jsVals C hostOk

/-- The source 1, and the functions of the two deriveds, which have an owner. -/
def ρ : Scope := [(.idx 0, sigV 1), (.idx 1, sigV 0), (.idx 2, sigV 1)]
def owned : List (PKey × XV) := (ownK, .prim (.bool true)) :: ρ
def h : HH := { mem0 with nsrc := 2, inits := [(1, .js (.prim (.str "")))], objs := [(⟨.fn, 0, owned⟩ : Pkg00Front30.Rec).enc, (⟨.fn, 1, owned⟩ : Pkg00Front30.Rec).enc] }
theorem neat : Neat h := ⟨by decide, fun i r h => by cases h⟩

/-- Before the first run of the template, after it, and after the write. -/
def S0 : Sto (SV Prim) := { val := fun s => if s = 0 then .mem h else .unset, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false }
def S1 : Sto (SV Prim) := (run K 5 (exprP C (.der 2) ρ) S0).1
def S2 : Sto (SV Prim) := S1.asg (src 1) (.js (.prim (.str "y")))
def h2 : HH := match S2.world with | .mem h => h | _ => h

/-- The first run gives the value of `bad`. -/
example : (run K 5 (exprP C (.der 2) ρ) S0).2.1 = .ok (.prim (.str "")) := rfl

theorem wf2 : Wf K S2 := by
  have h0 : Wf K S0 := ⟨⟨h, rfl, neat⟩, fun _ => Nat.le_refl _, fun _ _ e => by cases e⟩
  have h1 : Wf K S1 := (js_reads hostOk (n := 5) (.der 2) ρ h0 ⟨rfl, rfl⟩).ev.step.wf h0
  exact (put_step h1 (by decide) _).wf h1

/-- **The template reads `calm` and gets the exception of `bad`**, which the function of `calm` would have caught. -/
example : ∃ x, (run K 5 (exprP C (.try_ (.der 2) 9 (.var 9)) ρ) S2).2.1 = .ok x := by
  cases e : (bring K 5 (derS 1) (begun S2 h2)).fail with
  | none => exact absurd (show (bring K 5 (derS 1) (begun S2 h2)).fail.isSome = true from rfl) (by rw [e]; exact fun h => by cases h)
  | some v =>
    obtain ⟨x, -, hx⟩ := js_catch (hH := hostOk) (C := C) (m := 18) (i := 9) (k := 2) (ρ := ρ) rfl wf2 (h := h2) rfl (a := 1) rfl rfl e
    exact ⟨x, hx⟩

/-- `bring_ends`: the check of `calm` evaluates `bad`, which throws. -/
example : ∃ v, (bring K 5 (derS 1) S2).fail = some v :=
  ⟨_, bring_ends (K := K) (n := 4) (pre := []) (d := (derS 0, 1)) (post := []) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl⟩

/-- It is `x`, and the read after it evaluates the function of `calm`. -/
example : (run K 5 (exprP C (.try_ (.der 2) 9 (.var 9)) ρ) S2).2.1 = .ok (.prim (.str "x")) := rfl
example : (run K 5 (exprP C (.seq (.try_ (.der 2) 9 (.var 9)) (.der 2)) ρ) S2).2.1 = .ok (.prim (.str "caught")) := rfl

/-- `clean_keeps`: a derived that caught an exception of a check, in a component that shows it. -/
def T : Sto Nat := { val := fun _ => 0, ver := fun _ => 0, dd := fun s => if s = 1 then some [(2, 0)] else none, over := fun _ => false, now := 0, busy := [], stuck := false, lost := fun s => s = 1, conn := fun s => s = 1, clean := fun s => s = 1 }
example : (T.asg 2 5).clean 1 = false := clean_ends ⟨2, List.mem_cons_self, .der (d := (2, 0)) (ds := [(2, 0)]) rfl List.mem_cons_self .self⟩
example : (T.asg 4 5).clean 1 = true := clean_stays (by decide)

end SvelteReactivity.Pkg00Front36Examples
