/-
  Annex D.1, package 21-stdlib-motion-14: the hypotheses of the theorems can hold together. The page is built
  with the functions of the command, over its values: the attachment expression is `v1 ? a0 : a1`; `a0` is
  `fromAction(f0, f1)`, where `f1` returns the derived `v0 % 5` and `f0` an object with `update` and
  `destroy`; `a1` is `fromAction(f0b)`, whose action returns null.
-/
import SvelteReactivity.Pkg21StdlibMotion14Settled
import SvelteReactivity.Pkg21StdlibMotion14Command

namespace SvelteReactivity.Pkg21StdlibMotion14.Examples

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg14ElementDirectives06
open SvelteReactivity.Pkg21StdlibMotion14.Cmd (Val truthy nullish modV)

/-- Reads a signal with Get. -/
def rd (s : Sig) (k : Val → Code Val String) : Code Val String :=
  .get s (fun r => match r with | .ok v => k v | .error x => .throw x)

/-- The derived 0 is `v0 % 5`. -/
def g : XGraph Val String Unit where
  fn := fun i => if i = 0 then .read (.src 0) (fun r => match r with | .ok v => .ret (modV 5 v) | .error x => .throw x) else .ret .undef
  strictEq := fun a b => decide (a = b)
  stale := ()
  isError := fun _ => true

theorem acyclic : g.Acyclic := by
  intro k
  by_cases h : k = 0
  · subst h
    simp only [g, ↓reduceIte, XProg.Below]
    refine ⟨fun j h => (by cases h), fun r => ?_⟩
    cases r <;> trivial
  · simp only [g, h, ↓reduceIte, XProg.Below]

/-- The host of the command, with the functions of the page. -/
def E : Env Val String :=
  { Cmd.envOf [] [(.fn 2, .fn 3)] [(.fn 0, .fn 1), (.fn 4, .undef)] with
    call := fun f _ _ => match f with
      | .fn 0 => rd (.src 0) (fun _ => .effect (rd (.src 2) (fun _ => .ret .undef)) (.ret (.obj 0)))
      | .fn 1 => rd (.der 0) .ret
      | .fn 4 => .ret .null
      | _ => .ret .undef }

/-- `v1 ? a0 : a1`. -/
def expr : Code Val String := rd (.src 1) (fun v => .ret (if truthy v then .att 0 else .att 1))
def start : Page Val String Unit := mount g E (fun _ => .num 1) expr false
def wr (i : Nat) (n : Int) : Op Val String := .handler (.set i (.num n) (.ret .undef))
def after (ops : List (Op Val String)) : Page Val String Unit := start.runOps g E (.flush 5 :: ops)

theorem rdy (ops : List (Op Val String)) (ha : (after ops).alive = true) : Ready g E (after ops) :=
  Pkg21StdlibMotion14.ready E acyclic _ _ _ _ ha

/-- The attachment of a page, applied. -/
def ap (p : Page Val String Unit) : Ap Val String :=
  match p.t.kid with
  | some (.conv _ _ (some a)) => a
  | _ => ⟨[], [], none, none⟩
def upd (p : Page Val String Unit) : Upd Val String := (ap p).upd.getD ⟨.undef, [], []⟩

/-- Whether the attachment of a page is `fromAction(a, fn)`, applied, and whether it has a render effect. -/
def isAp (p : Page Val String Unit) (a : Val) (fn : Option Val) (u : Bool) : Bool :=
  match p.t.kid with
  | some (.conv a' fn' (some x)) => decide (a' = a) && decide (fn' = fn) && x.upd.isSome == u
  | _ => false

theorem kidOf {p : Page Val String Unit} {a : Val} {fn : Option Val} {u : Bool} (h : isAp p a fn u = true) :
    p.t.kid = some (.conv a fn (some (ap p))) ∧ (u = true → (ap p).upd = some (upd p)) ∧ (u = false → (ap p).upd = none) := by
  unfold isAp at h
  split at h
  · rename_i a' fn' x hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
    have : ap p = x := by unfold ap; rw [hk]
    refine ⟨by rw [this]; exact hk, fun hu => ?_, fun hu => ?_⟩
    · unfold upd; rw [this]; rw [hu] at h3; cases hx : x.upd <;> simp_all
    · rw [this]; rw [hu] at h3; cases hx : x.upd <;> simp_all
  · cases h

/-- `Ready` with an applied attachment that has `update` and `destroy`: the hypotheses of
  `from_action_not_reapplied`, `from_action_one_call`, `update_reads` and `from_action_destroy`. -/
theorem kid1 : (after []).t.kid = some (.conv (.fn 0) (some (.fn 1)) (some (ap (after [])))) := (kidOf (u := true) (by decide +kernel)).1
example : (ap (after [])).upd.map Upd.f = some (.fn 2) ∧ (ap (after [])).destroy = some (.fn 3) ∧
    (after []).alive = true ∧ (after []).t.cur = .att 0 := by decide +kernel

/-- `from_action_not_reapplied`: `v0`, which the action read, and `v2`, which its effect read, have changed; `v1`,
  which the expression read, has not. -/
def quiet : List (Op Val String) := [wr 0 2, wr 2 7, .flush 5]
example : ((after []).runOps g E quiet).alive = true := by decide +kernel
example : Pkg14ElementDirectives06.Same ((after []).runOps g E quiet).w.m.ds (after []).t.deps := by
  unfold Pkg14ElementDirectives06.Same; decide +kernel

/-- The number of calls in a role. -/
def calls (r : Role) (p : Page Val String Unit) : Nat := p.w.log.countP (CEv.calls r)

/-- After it the action has been called once; when `v1` changes, `destroy` is called. -/
example : calls .action ((after []).runOps g E quiet) = 1 ∧ calls .update ((after []).runOps g E quiet) = 1 ∧
    calls .destroy (after [wr 1 0, .flush 5]) = 1 ∧ calls .action (after [wr 1 0, .flush 5]) = 2 ∧
    calls .destroy (after [.remove]) = 1 := by decide +kernel

/-! `from_action_update_settled`: the derived that `fn` read was 1, and is 2 at the end of a flush that settles. -/

def isSettled {X : Type} : Status X → Bool
  | .settled => true
  | _ => false
theorem settledOf {X : Type} {r : Status X} (h : isSettled r = true) : r = .settled := by cases r <;> first | rfl | cases h

theorem kid2 : isAp (after [wr 0 2]) (.fn 0) (some (.fn 1)) true = true := by decide +kernel
theorem settled2 : ((after [wr 0 2]).flush g E 5).2 = .settled := settledOf (by decide +kernel)

def ne : Except String Val → Except String Val → Bool
  | .ok a, .ok b => decide (a ≠ b)
  | _, _ => false
theorem differsOf {d : DS Val String Unit} {l : List (Dep (Except String Val))} (hl : l.any (fun x => ne (XM.get g x.sig d).2 x.val) = true) :
    Differs g d l := by
  obtain ⟨x, hx, hn⟩ := List.any_eq_true.mp hl
  refine ⟨x, hx, fun he => ?_⟩
  rw [he] at hn
  cases hv : x.val <;> simp [hv, ne] at hn

example : (∃ r l, Rerun E (some (.fn 1)) (upd (after [wr 0 2])).f r ∧
      own ((after [wr 0 2]).flush g E 5).1.w.log = own (after [wr 0 2]).w.log ++ (r ++ l)) ∨
    ∃ c l, Ending E (ap (after [wr 0 2])).destroy c ∧
      own ((after [wr 0 2]).flush g E 5).1.w.log = own (after [wr 0 2]).w.log ++ (c ++ l) :=
  from_action_update_settled E acyclic (rdy _ (by decide +kernel)) (kidOf kid2).1 ((kidOf kid2).2.1 rfl) settled2
    (differsOf (by decide +kernel))

/-! `from_action_update`: a source that `fn` read has another version. The page has `fn` read `v0` itself. -/

def E' : Env Val String := { E with call := fun f t as => match f with | .fn 1 => rd (.src 0) .ret | f => E.call f t as }
def moved : Page Val String Unit := (mount g E' (fun _ => .num 1) expr false).runOps g E' [.flush 5, wr 0 2]
theorem ready3 : Ready g E' moved := Pkg21StdlibMotion14.ready E' acyclic _ _ _ _ (by decide +kernel)
theorem kid3 : isAp moved (.fn 0) (some (.fn 1)) true = true := by decide +kernel
example : (∃ r l, Rerun E' (some (.fn 1)) (upd moved).f r ∧ own (moved.flush g E' 3).1.w.log = own moved.w.log ++ (r ++ l)) ∨
    ∃ c l, Ending E' (ap moved).destroy c ∧ own (moved.flush g E' 3).1.w.log = own moved.w.log ++ (c ++ l) :=
  from_action_update E' acyclic ready3 (kidOf kid3).1 ((kidOf kid3).2.1 rfl) (by decide +kernel) (by decide +kernel) 2

/-! `from_action_no_update`, `from_action_result_nothing`: the attachment `a1`, whose action returned null. -/

theorem kid4 : isAp (after [wr 1 0, .flush 5]) (.fn 4) none false = true := by decide +kernel
example : (ap (after [wr 1 0, .flush 5])).destroy = none := by decide +kernel
example (ops : List (Op Val String)) :
    own ((after [wr 1 0, .flush 5]).runOps g E ops).w.log = own (after [wr 1 0, .flush 5]).w.log ∨
      ∃ l, own ((after [wr 1 0, .flush 5]).runOps g E ops).w.log = own (after [wr 1 0, .flush 5]).w.log ++ .gone :: l :=
  from_action_result_nothing E acyclic (rdy _ (by decide +kernel)) (kidOf kid4).1 ((kidOf kid4).2.2 rfl) (by decide +kernel) ops

/-- The hypotheses of `from_action_not_method`, and `from_action_expr_runs`: `v1` has another version. -/
example : E.h.nullish E.h.undef = true ∧ E.h.nullish E.tdThis = true ∧
    (∃ x ∈ (after [wr 1 0]).t.deps, (after [wr 1 0]).w.m.ds.curVer x.sig ≠ x.ver) := by decide +kernel

/-! `from_action_destroy_settled`: the expression `d0 ? a0 : a1` reads the derived `v0 % 5`. After `v0 = 6` the derived has
  an equal value, and after `v0 = 5` it is 0. At the start of the flush it has no other version yet. -/

def exprD : Code Val String := rd (.der 0) (fun v => .ret (if truthy v then .att 0 else .att 1))
def afterD (ops : List (Op Val String)) : Page Val String Unit := (mount g E (fun _ => .num 1) exprD false).runOps g E (.flush 5 :: ops)
theorem readyD : Ready g E (afterD [wr 0 5]) := Pkg21StdlibMotion14.ready E acyclic _ _ _ _ (by decide +kernel)
theorem kidD : isAp (afterD [wr 0 5]) (.fn 0) (some (.fn 1)) true = true := by decide +kernel
theorem settledD : ((afterD [wr 0 5]).flush g E 5).2 = .settled := settledOf (by decide +kernel)
example : ∀ x ∈ (afterD [wr 0 5]).t.deps, (afterD [wr 0 5]).w.m.ds.curVer x.sig = x.ver := by decide +kernel
example := from_action_destroy_settled E acyclic readyD (seen E acyclic _ _ _ _) (kidOf kidD).1 (d := .fn 3) (by decide +kernel) (by decide +kernel) settledD

/-- `from_action_stays`: after `v0 = 6` the attachment stays, and `update` is called; after `v0 = 5` it is cleaned up. -/
example : calls .destroy (afterD [wr 0 6, .flush 5]) = 0 ∧ calls .action (afterD [wr 0 6, .flush 5]) = 1 ∧
    calls .destroy (afterD [wr 0 5, .flush 5]) = 1 ∧ calls .action (afterD [wr 0 5, .flush 5]) = 2 := by decide +kernel

/-- `update_current`: the page after a flush that settles still has the attachment. -/
theorem kidU : isAp ((after [wr 0 2]).flush g E 5).1 (.fn 0) (some (.fn 1)) true = true := by decide +kernel
example := update_current E acyclic (rdy [wr 0 2] (by decide +kernel)) settled2 (kidOf kidU).1 ((kidOf kidU).2.1 rfl)

end SvelteReactivity.Pkg21StdlibMotion14.Examples
