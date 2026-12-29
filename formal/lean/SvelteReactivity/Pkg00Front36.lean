/-
  Annex D.1, package 00-front-36: the exception of a dependency that a check evaluates, for the values of ECMAScript (conformance.runtime.client;
  derived.read.current, step 4.a.i of sec-isdirty).

  The rules are in `Pkg00Front30Store.lean` for any `Vals` (`chk`, `chkQ`, `bring`, `got`, `Sto.fail`, `Sto.trip`, `Sto.lost`, `Sto.clean`), with the theorems `bring_raised`,
  `get_raises` and `next_evaluates`. This module says what a program sees.

  * `raises_thr`, `js_bring_raised`: what ends a check is an exception that another derived holds, and the derived that was read keeps its value and its dependencies.
  * `bring_ends`: when this happens: the first dependency with a change is a derived whose evaluation for the check throws.
  * `js_catch`: `try { d } catch (x) { x }` in the template gives this exception, although the function of `d` would have caught it.
  * `clean_keeps`, `clean_ends`, `clean_stays`: a connected derived whose function caught such an exception keeps its value until a write reaches it (step 1 of sec-isdirty), and `hit` tells what a write reaches.

  Clause references: derived.read.current, sec-isdirty, sec-get, sec-handleerror, reactivity.derived.maybe-dirty-check.
-/
import SvelteReactivity.Pkg00Front30Inst

namespace SvelteReactivity.Pkg00Front36

open SvelteReactivity.StateExt SvelteReactivity.Pkg00Front30
open SvelteReactivity.Pkg04State06 (beginRun backTo)

variable {C : Cx} {hH : HostOk C}

/-- What ends a check is an exception. -/
theorem raises_thr {w v : SV Prim} {s : Nat} (h : raisesV w s v = true) : ∃ x, fromSV v = .error (.thr x) := by
  cases w <;> cases v <;> simp only [raisesV, Bool.false_eq_true] at h
  exact ⟨_, rfl⟩

/-- **The check of a derived ends with the exception of another one** (step 4.a.i of sec-isdirty): `e` was evaluated for it and holds the exception, and the derived that was to be read
    was not evaluated. -/
theorem js_bring_raised {n s : Nat} {S : Sto (SV Prim)} {v : SV Prim} (hw : Wf (jsVals C hH) S) (hk : s ≠ 0) (hf : S.fail = none) (hs : (bring (jsVals C hH) n s S).stuck = false)
    (h : (bring (jsVals C hH) n s S).fail = some v) : ∃ x, fromSV v = .error (.thr x) ∧ (∃ e, S.ver e < (bring (jsVals C hH) n s S).ver e ∧ (bring (jsVals C hH) n s S).val e = v) ∧
      (bring (jsVals C hH) n s S).dd s = S.dd s ∧ (bring (jsVals C hH) n s S).ver s = S.ver s ∧ (bring (jsVals C hH) n s S).val s = S.val s := by
  obtain ⟨⟨e, h1, h2, w, h3⟩, h4⟩ := bring_raised hw hk hf hs h
  obtain ⟨x, hx⟩ := raises_thr h3
  exact ⟨x, hx, ⟨e, h1, h2⟩, h4⟩

/-- **When a check ends with an exception** (step 4.a.i of sec-isdirty; the converse of `js_bring_raised`), for any values: the dependencies `pre` have not changed, and `d` is evaluated
    for the check and gives an exception that the code that needs it gets. No source among the dependencies has another version, or the derived is not connected (step 3). -/
theorem bring_ends {D : Type} {K : Vals D} {n s : Nat} {S : Sto D} {p : Prg D D} {pre post : Deps} {d : Nat × Nat} (hp : K.der S.world s = some p) (hd : S.dd s = some (pre ++ d :: post))
    (hl : (S.lost s && (S.clean s && S.conn s)) = false) (hb : S.busy.contains s = false)
    (hq : (S.conn s && (pre ++ d :: post).any fun d => (K.der S.world d.1).isNone && decide (S.ver d.1 ≠ d.2)) = false) :
    let S0 := { S with busy := s :: S.busy, trip := false }
    let S1 := (chk K (bring K n) pre S0).1
    let S2 := bring K n d.1 S1
    S1.fail = none → (chk K (bring K n) pre S0).2 = false → S2.fail = none → S2.ver d.1 ≠ S1.ver d.1 → K.raises S2.world d.1 (S2.val d.1) = true →
      (bring K (n + 1) s S).fail = some (S2.val d.1) := by
  intro S0 S1 S2 h1 h2 h3 h4 h5
  have hc : chkQ K (bring K n) (S.conn s) (pre ++ d :: post) S0 = ({ S2 with fail := some (S2.val d.1) }, false) := by
    unfold chkQ
    rw [show (S.conn s && (pre ++ d :: post).any fun d => (K.der S0.world d.1).isNone && decide (S0.ver d.1 ≠ d.2)) = false from hq]
    simp only [Bool.false_eq_true, ite_false]
    rw [chk_append h1 h2]
    simp only [chk]
    rw [show (bring K n d.1 (chk K (bring K n) pre S0).1).fail = none from h3]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [ite_eq_left ⟨h4, h5⟩]
  have hp' : K.der (S.val 0) s = some p := hp
  simp only [bring, hp', hl, hb, hd, Bool.false_eq_true, ite_false]
  rw [show chkQ K (bring K n) (S.conn s) (pre ++ d :: post) { S with busy := s :: S.busy, trip := false } = _ from hc]
  simp only [Option.isSome_some, ite_true]

/-- The store in which an expression of the template reads its first signal. -/
def begun (S : Sto (SV Prim)) (h : HH) : Sto (SV Prim) := Sto.move { S with fail := none, trip := false } (.mem (beginRun .effect h))

/-- **The code that reads the derived gets the exception** (derived.read.current, sec-get): `try { d } catch (x) { x }` in the template gives the exception that the dependency
    of `d` holds, whatever the function of `d` does with an exception. -/
theorem js_catch {n m a i : Nat} {S : Sto (SV Prim)} {v : SV Prim} {h : HH} {ρ : Scope} {k : Nat} (hd : C.deep = m + 2) (hw : Wf (jsVals C hH) S) (hS : S.world = .mem h)
    (hv : numOf (propOf ρ (.idx k)) = some a) (hs : (bring (jsVals C hH) n (derS a) (begun S h)).stuck = false) (hf : (bring (jsVals C hH) n (derS a) (begun S h)).fail = some v) :
    ∃ x, fromSV v = .error (.thr x) ∧ (run (jsVals C hH) n (exprP C (.try_ (.der k) i (.var i)) ρ) S).2.1 = .ok x := by
  have hg : (jsVals C hH).good (begun S h).world := by
    obtain ⟨h', e, hn⟩ := hw.good
    rw [hS] at e; cases e
    exact ⟨_, rfl, (up_flags (ro := true) (n := 0) (h' := beginRun .effect h) hn rfl rfl rfl rfl).2.1⟩
  have hw1 : Wf (jsVals C hH) (begun S h) := by
    have h1 := (start_step (K := jsVals C hH) S).wf hw
    obtain ⟨h', e, hn⟩ := hw.good
    rw [hS] at e; cases e
    refine (move_step (S := { S with fail := none, trip := false }) (fun a e => ?_) hg).wf h1
    cases (show S.world = .mem a from e).symm.trans hS
    exact ⟨_, rfl, (up_flags (ro := true) (n := 0) (h' := beginRun .effect h) hn rfl rfl rfl rfl).1.toLow⟩
  have hk : derS a ≠ 0 := by unfold derS; omega
  obtain ⟨x, hx, -⟩ := js_bring_raised hw1 hk rfl hs hf
  refine ⟨x, hx, ?_⟩
  obtain ⟨⟨h1, hb, -⟩, -⟩ : (jsVals C hH).good (bring (jsVals C hH) n (derS a) (begun S h)).world ∧ True :=
    ⟨((bring_ok n).ok (derS a) _ hw1 hk rfl hs).1.step.wf hw1 |>.good, trivial⟩
  have hcell : S.val 0 = .mem h := hS
  have hb' : (bring (jsVals C hH) n (derS a) (begun S h)).val 0 = .mem h1 := hb
  have hn : (beginRun RK.effect h).untrack = false := rfl
  simp only [run, exprP, inCell, ev, cell, hcell, ite_true]
  simp only [hd, evalN, tryJ, withDer, hv, readD, bind_rest, cell, Prg.bind, ev, ite_true, hn, Bool.false_eq_true, ite_false]
  have hq : got (bring (jsVals C hH) n) (derS a) (begun S h) = ({ bring (jsVals C hH) n (derS a) (begun S h) with fail := none, trip := true }, v, true) := by simp only [got, hf]
  change (ev _ _ (((match (got (bring (jsVals C hH) n) (derS a) (begun S h)).1.val 0 with
    | .mem h' => Prg.ret (Res.ok (fromSV (got (bring (jsVals C hH) n) (derS a) (begun S h)).2.1) (Pkg00Front30.resume (beginRun RK.effect h) h'))
    | _ => _ : Prg (SV Prim) (Res Prim (Except Ab XV))).bind _).bind _) _).2.1 = _
  rw [hq]
  simp only [hb', hx, Prg.bind, rest, propOf, okJ, M.pure, outcome, ev, ite_true]

/-! ## A derived that caught such an exception -/

section
variable {D : Type} {K : Vals D} {S : Sto D} {s : Nat}

/-- **A connected derived that nothing has reached is clean** (step 1 of sec-isdirty): it keeps its value, and no dependency is checked, also if the value comes from an exception that its
    function caught and that no evaluation gives now. -/
theorem clean_keeps (n : Nat) (hl : S.lost s = true) (hc : S.clean s = true) (hn : S.conn s = true) : bring K (n + 1) s S = S := by
  simp only [bring, hl, hc, hn, Bool.and_self, ite_true]
  split <;> rfl

/-- **A write that reaches it ends this** (sec-markreactions): the next read checks its dependencies. -/
theorem clean_ends {w : Nat} {v : D} (h : Hit S [w] s) : (S.asg w v).clean s = false := by simp [Sto.asg, hit_ok 200 h]

/-- A write that does not reach it changes nothing. -/
theorem clean_stays {w : Nat} {v : D} (h : hit S [w] 200 s = false) : (S.asg w v).clean s = S.clean s := by simp [Sto.asg, h]

end

end SvelteReactivity.Pkg00Front36
