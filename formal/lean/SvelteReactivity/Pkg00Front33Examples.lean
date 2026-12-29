/-
  Annex D.1, package 00-front-33: the hypotheses of the theorems of `Pkg00Front33Mean.lean` are satisfiable, and hold together after a write that marks nothing;
  and why a meaning needs the objects of the component (`weak`, `strong`).
-/
import SvelteReactivity.Pkg00Front33Mean
import SvelteReactivity.Pkg00Front30Examples

namespace SvelteReactivity.Pkg00Front33Examples

open SvelteReactivity.StateExt SvelteReactivity.Pkg00Front30 SvelteReactivity.Pkg00Front33Mean
open SvelteReactivity.Pkg00Front30.Examples (C hostOk hostSame neat0)
open SvelteReactivity.Pkg04State06 (newRun)

/-- The memory after `let a = $state("x"), b = $state(6)`: the sources 1 and 2. -/
def h : HH := { mem0 with nsrc := 3, inits := [(1, .js (.prim (.str "x"))), (2, .js (.prim (.nat 6)))] }

/-- `a` in the template. -/
def ρ : Scope := [(.idx 0, sigV 1), (.idx 1, sigV 2)]
def p : Prg (SV Prim) (Except (Option XV) String) := tagP C (.sig 0) ρ

/-- The store before and after `b = 7`: another version, and `a` keeps its own. -/
def S : Sto (SV Prim) := { val := fun s => if s = 0 then .mem h else .unset, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false }
def S' : Sto (SV Prim) := S.asg (src 2) (.js (.prim (.nat 7)))

def r : Rc (Except (Option XV) String) := ⟨.ok "x", [(src 1, 0)], true⟩

theorem neat : Neat h := ⟨by decide, fun i r h => by cases h⟩

theorem at1 : grF C (fun _ => .unset) (src 1) (.mem h) (.mem h) :=
  ⟨⟨fun a e => ⟨a, e, by cases e; exact .refl _, fun _ _ => rfl⟩, ⟨_, rfl, neat⟩, fun _ => rfl⟩, fun a h e => by simp only [src, derS] at e; omega⟩

theorem says : Says (grF C fun _ => .unset) (fun _ => .unset) p (.mem h) [(true, src 1)] (.ok "x") (.mem h) :=
  .world (.get (C := SV Prim) (s := src 1) (c1 := .mem h) (by decide) at1 (.put (.ret _ _)))

theorem kept (τ : Nat → SV Prim) (R : Nat → Prop) (vs : List XV) : Kept h h h (fun _ => .unset) τ R vs :=
  ⟨fun i r k s e => by (cases e), fun a _ ha => absurd ha (Nat.not_lt_zero _), fun _ _ => rfl, fun i r e => by (cases e)⟩

/-- **The record of `{a}` in the state after its run**: all conditions of `Ran` hold. -/
theorem ran : Ran C S p r (ρ.map (·.2)) (fun _ => .unset) h h [(true, src 1)] where
  says := says
  reads := rfl
  deps := by decide
  neat := neat
  firm := ⟨fun i r e => by (cases e), fun a arr ps n e => by (cases e), fun s v hs e => by
    have hs : s < 3 := hs
    match s, hs with
    | 0, _ => cases e
    | 1, _ | 2, _ => cases e; trivial⟩
  vals := fun v hv => by simp only [ρ, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> trivial
  grow := (worlds C).grow_refl _
  vers := fun d hd => by cases List.mem_singleton.mp hd; exact ⟨by decide, Nat.le_refl _, fun _ => rfl⟩
  kept := fun G e => by cases (show SV.mem h = .mem G from e); exact kept _ _ _

/-- The write of `b`: the hypotheses of `ran_mark` hold, and nothing marks the record. -/
theorem ran' : Ran C S' p (r.mark 5 S [src 2]) (ρ.map (·.2)) (fun _ => .unset) h h [(true, src 1)] :=
  ran_mark (hH := hostOk) 5 ran (have g := put_grow (K := jsVals C hostOk) (S := S) (fun _ => Nat.le_refl _) (s := src 2) (by decide) (.js (.prim (.nat 7))); ⟨g.ver, g.val, g.now, g.world⟩)
    fun G e => by cases (show SV.mem h = .mem G from e); exact kept _ _ _

/-- The conditions of `mark_away` for it. -/
example : (r.mark 5 S [src 2]) = r := mark_away (P := fun s => s = src 1) (rk := fun _ => 0) (fun _ _ _ e => by cases e) (by decide) (by decide)

/-- **All hypotheses of `ran_tag` together**: after the write of `b` the document still shows what an evaluation of `{a}` gives. -/
example : ∃ rs G, Says Still S'.val p S'.world rs (.ok "x") G ∧ rs.tracked = [src 1] := ran_tag hostOk hostSame ran' (by decide) rfl

/-- `means_new` and `means_ok`: a run of the store gives a value that the program means. -/
example : Means (jsVals C hostOk) (run (jsVals C hostOk) 1 p S).1 p (.ok "x") :=
  means_new (Pkg00Front30.Examples.wf_start hostOk neat _) (tagP_calm hostOk _ _ ⟨h, rfl, neat⟩) ⟨rfl, rfl⟩

/-! ## A meaning with and without the objects of the component

`const o = { [a]: 'x' }` with a Symbol `a`, and `{o[a]}` in the template. -/

/-- The memory after the script: the object 0. -/
def hO : HH := { mem0 with objs := [.ord false [(symK 0, .prim (.str "x"))] 0] }
def ρO : Scope := [(.idx 0, .ho 0)]
def pO : Prg (SV Prim) (Except (Option XV) String) := tagP C (.get (.var 0) (.lit (.sym 0))) ρO
def SO : Sto (SV Prim) := { val := fun s => if s = 0 then .mem hO else .unset, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false }

theorem neatO : Neat hO := ⟨by simp [hO, mem0], fun i r h => by simp [hO, mem0] at h⟩
theorem lateO : (worlds C).later (.mem hO) (.mem hO) := (worlds C).later_refl _

/-- **`Means` alone is too weak**: it also has the empty text, from a memory in which the object does not exist. A reader that never sees the object agrees with it. -/
theorem weak : Means (jsVals C hostOk) SO pO (.ok "") := by
  refine ⟨SO.val, .mem mem0, .mem mem0, [], .world (.put (.ret _ _)), ⟨_, rfl, neat0⟩, fun a e => ?_, fun s hs => by cases hs⟩
  cases e
  exact ⟨hO, rfl, ⟨fun i r h => by simp [mem0] at h, by decide, by decide, fun _ _ => rfl⟩⟩

/-- **With the objects of the component the text is the right one**, and no other. -/
theorem strong {t : String} (h : Means ((jsVals C hostOk).from (.mem hO)) SO pO (.ok t)) : t = "x" := by
  obtain ⟨σ, c0, c1, rs, h1, ⟨-, h2⟩, -⟩ := h
  obtain ⟨m, rfl, -, h3⟩ := h2 _ rfl
  have h4 : m.objs[0]? = some (.ord false [(symK 0, .prim (.str "x"))] 0) := h3 0 (by decide)
  obtain ⟨prx, objs, n, u, r, b, i1, i2, i3, i4⟩ := m
  cases objs with
  | nil => cases h4
  | cons o os =>
    cases h4
    cases h1 with
    | look h => exact absurd rfl h
    | world h =>
      -- the evaluation reads the object, whatever the rest of the memory is
      obtain ⟨p, hp, w, e⟩ : ∃ p : Prg (SV Prim) (Except (Option XV) String), Says _ σ p _ rs (.ok t) c1 ∧ ∃ w, p = .set 0 w (.ret (.ok "x")) := ⟨_, h, _, rfl⟩
      subst e
      cases hp with | put h => cases h; rfl

theorem wfO : Wf ((jsVals C hostOk).from (.mem hO)) SO := ⟨⟨⟨_, rfl, neatO⟩, lateO⟩, fun _ => Nat.le_refl _, fun _ ds e => nomatch (show none = some ds from e)⟩

/-- The hypotheses of `strong` hold after a run (`means_new` for these values). -/
example : Means ((jsVals C hostOk).from (.mem hO)) (run ((jsVals C hostOk).from (.mem hO)) 1 pO SO).1 pO (.ok "x") :=
  means_new (n := 1) (p := pO) wfO (calm_from lateO (tagP_calm hostOk _ _ ⟨_, rfl, neatO⟩)) ⟨rfl, rfl⟩

end SvelteReactivity.Pkg00Front33Examples
