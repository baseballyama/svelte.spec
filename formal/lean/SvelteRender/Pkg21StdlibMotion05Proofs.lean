/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-05 (sec-transition-crossfade): the
  requirements on `crossfade`, about `crossfade`, `callT` and `callDeferred` (the evaluation of the
  source of the reference), which `svelte-model crossfade-flip` runs.
-/
import SvelteRender.Pkg21StdlibMotion05

namespace SvelteRender
namespace Pkg21StdlibMotion05

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl run litD table IsDbl)
open Pkg21StdlibMotion03

/-! ### Keys and maps -/

/-- Two Numbers are one key if and only if they are equal or both NaN: `normKey` is SameValueZero.
    (sec-transition-crossfade, step 3) -/
theorem normKey_num {a b : Dbl} (ha : IsDbl a) (hb : IsDbl b) :
    normKey (.num a) = normKey (.num b) ↔ a.seq b = true ∨ (a = .nan ∧ b = .nan) := by
  cases a <;> cases b <;> simp only [IsDbl] at ha hb <;> simp [normKey, Dbl.seq, Dbl.val]
  · exact decide_eq_false fun h => hb.1 h.symm
  · exact decide_eq_false ha.1
  · exact (decide_eq_true_iff (p := _ = _)).symm

/-- Any other value is a key equal to itself only. (sec-transition-crossfade, step 3) -/
theorem normKey_other {a b : Val} (ha : ∀ d, a ≠ .num d) : normKey a = normKey b ↔ a = b := by
  cases a with
  | num d => exact absurd rfl (ha d)
  | _ => cases b with
    | num d => cases d <;> simp [normKey]
    | _ => simp [normKey]

theorem at_put (st : St) (w w' : Bool) (k k' : Val) (v : Option Nat) :
    (st.put w k v).at w' k' = if w' = w ∧ normKey k' = normKey k then v else st.at w' k' := by
  cases w <;> cases w' <;> simp [St.put, St.at, St.map, Motion.setK]

/-- The functions of the Array, as the clause numbers them. (sec-transition-crossfade, steps 4 to 6) -/
theorem transOf_eq (r : Bool) : transOf r = some ⟨r, !r, r⟩ := by cases r <;> rfl

/-- The key of a parameters object, at one time. (sec-makecrossfadetransition, step 1.a) -/
def keyOf (H : Nat → Obj) (p : Nat) : Val := (H p).get "key"

/-- What is left of the maps when only the entry of one key in one map changed.
    (sec-makecrossfadetransition) -/
def Only (st st' : St) (which : Bool) (k : Val) (v : Option Nat) : Prop :=
  st'.at which k = v ∧ ∀ w' k', ¬ (w' = which ∧ normKey k' = normKey k) → st'.at w' k' = st.at w' k'

theorem only_put (st : St) (w : Bool) (k : Val) (v : Option Nat) : Only st (st.put w k v) w k v := by
  refine ⟨by simp [at_put], fun w' k' h => ?_⟩
  rw [at_put, ite_eq_right_of_eq_false]
  exact eq_false h

/-! ### send and receive -/

/-- lib.transition.crossfade.pair: the Array has two functions, `send` (`r` false) and `receive`
    (`r` true). A call of either with a node and a parameters object, in any state of the maps,
    records the node under the key in its own map, and changes no other entry; it returns a deferred
    configuration, a function; and it has no event: no rectangle and no style of any element is read,
    and no function of the user is called. -/
theorem crossfade_pair (J : Js) (W : World) (H : Nat → Obj) (C : Factory) (n p : Nat) (st : St) :
    pairTerm.length = 2 ∧ ∀ r : Bool, ∃ st' c, callT J W H C r n p st = (st', [], some (.deferred c)) ∧
      Only st st' r (keyOf H p) (some n) := by
  refine ⟨rfl, fun r => ⟨st.put r (keyOf H p) (some n),
    ⟨⟨r, !r, r⟩, n, p, .ifHas .counterparts (.get "other_node" .counterparts (.del .counterparts (.config "other_node")))
      (.del .items .fallback)⟩, ?_, only_put _ _ _ _⟩⟩
  unfold callT
  rw [transOf_eq]; rfl

/-- The closure that a call returns. (sec-makecrossfadetransition, step 1.c) -/
theorem deferred_eq {J : Js} {W : World} {H : Nat → Obj} {C : Factory} {r : Bool} {n p : Nat} {st st' : St} {e : List Ev} {c : Closure}
    (h : callT J W H C r n p st = (st', e, some (.deferred c))) :
    c = ⟨⟨r, !r, r⟩, n, p, .ifHas .counterparts (.get "other_node" .counterparts (.del .counterparts (.config "other_node")))
      (.del .items .fallback)⟩ := by
  unfold callT at h
  rw [transOf_eq] at h
  have h := congrArg (fun x : St × List Ev × Option Res => x.2.2) h
  simp only [makeTerm, runProg, Option.some.injEq, Res.deferred.injEq] at h
  exact h.symm

/-- What a deferred configuration `c` does without any hypothesis on the key: it uses the key that the
    parameters object has now (`keyOf H p`), whatever it was when `send` or `receive` was called. With a node
    of the other function under that key, the result is the configuration for it, and that entry is
    removed; without one, the own entry under that key is removed, no rectangle or style is read, and the
    result is no configuration for a counterpart. The clause reads the key once (step 1.a), so it says the same
    if and only if the key is unchanged up to `normKey`; the theorems below assume that.
    (lib.transition.crossfade.counterpart, lib.transition.crossfade.fallback) -/
theorem crossfade_key_now (J : Js) (W0 W : World) (H0 H : Nat → Obj) (C : Factory) (r : Bool) (n p : Nat)
    (st0 st0' st : St) (e : List Ev) (c : Closure) (hc : callT J W0 H0 C r n p st0 = (st0', e, some (.deferred c))) :
    (∀ o, st.at (!r) (keyOf H p) = some o → ∃ cfg, crossfadeConfiguration J W o n C.defaults (H p).forIn = some cfg ∧
      (callDeferred J W H C c st).2.2 = some (.config cfg) ∧ Only st (callDeferred J W H C c st).1 (!r) (keyOf H p) none) ∧
    (st.at (!r) (keyOf H p) = none → Only st (callDeferred J W H C c st).1 r (keyOf H p) none ∧
      (∀ cfg, (callDeferred J W H C c st).2.2 ≠ some (.config cfg)) ∧
      ∀ ev ∈ (callDeferred J W H C c st).2.1, ev = .call C.fallback [.node n, .obj p, .bool r]) := by
  rw [deferred_eq hc]
  unfold callDeferred
  constructor
  · intro o ho
    obtain ⟨cfg, hcfg, _⟩ := crossfade_returns J W o n C.defaults (H p).forIn
    refine ⟨cfg, hcfg, ?_⟩
    simp only [keyOf] at ho
    simp only [runProg, Trans.side, ho, Option.isSome_some, ite_true, List.lookup, BEq.rfl, hcfg]
    exact ⟨trivial, only_put _ _ _ _⟩
  · intro ho
    simp only [keyOf] at ho
    simp only [runProg, Trans.side, ho, Option.isSome_none, Bool.false_eq_true, ite_false]
    split
    · split
      · exact ⟨only_put _ _ _ _, by simp, by simp⟩
      · exact ⟨only_put _ _ _ _, by simp, by simp⟩
    · exact ⟨only_put _ _ _ _, by simp, by simp⟩

/-- lib.transition.crossfade.counterpart: let `c` be the deferred configuration of node `n`, returned
    by `send` or `receive` (`r`) at any earlier time (`W0`, `H0`, `st0`), and let the key of the parameters
    object be the same now. If a node `o` is recorded under it by the other function, then `c()`
    returns CrossfadeConfiguration of `o` (the `fromNode`) and `n`, with the parameters given to
    `crossfade` and those given to `send` or `receive`; the entry of `o` is removed, and no other entry
    changes. The function `fallback` is not called: the events are those of the configuration
    (`crossfade_events`). -/
theorem crossfade_counterpart (J : Js) (W0 W : World) (H0 H : Nat → Obj) (C : Factory) (r : Bool) (n p : Nat)
    (st0 st0' st : St) (e : List Ev) (c : Closure) (hc : callT J W0 H0 C r n p st0 = (st0', e, some (.deferred c)))
    (hk : keyOf H p = keyOf H0 p) (o : Nat) (ho : st.at (!r) (keyOf H0 p) = some o) :
    ∃ st' cfg, crossfadeConfiguration J W o n C.defaults (H p).forIn = some cfg ∧
      callDeferred J W H C c st = (st',
        callEvs J W crossfadeFn [("node", .node n), ("from_node", .node o)] (getP (assign (assign [] C.defaults) (H p).forIn)),
        some (.config cfg)) ∧
      Only st st' (!r) (keyOf H0 p) none := by
  obtain ⟨cfg, hcfg, _⟩ := crossfade_returns J W o n C.defaults (H p).forIn
  refine ⟨st.put (!r) (keyOf H0 p) none, cfg, hcfg, ?_, only_put _ _ _ _⟩
  rw [deferred_eq hc, ← hk] at *
  unfold callDeferred
  simp only [keyOf] at ho
  simp only [runProg, Trans.side, ho, Option.isSome_some, ite_true, List.lookup, BEq.rfl, hcfg, keyOf]

/-- lib.transition.crossfade.fallback: if no node is recorded under the key by the other function and
    `fallback` is a function, the deferred configuration of node `n` removes the entry of its own function
    under the key and no other, calls `fallback` once, with the node, the parameters object that `send`
    or `receive` was given (the object `p` itself, not a merged one) and `false` for `send`, `true` for
    `receive`, does nothing else, and returns the result of that call. -/
theorem crossfade_fallback (J : Js) (W0 W : World) (H0 H : Nat → Obj) (C : Factory) (r : Bool) (n p : Nat)
    (st0 st0' st : St) (e : List Ev) (c : Closure) (hc : callT J W0 H0 C r n p st0 = (st0', e, some (.deferred c)))
    (hk : keyOf H p = keyOf H0 p) (ho : st.at (!r) (keyOf H0 p) = none)
    (hf : isFn J C.fallback = true) :
    ∃ st', callDeferred J W H C c st = (st', [.call C.fallback [.node n, .obj p, .bool r]],
        some (.value (callVal J C.fallback [.node n, .obj p, .bool r]))) ∧
      Only st st' r (keyOf H0 p) none := by
  refine ⟨st.put r (keyOf H0 p) none, ?_, only_put _ _ _ _⟩
  have ht : Pkg21StdlibMotion03.toBool C.fallback = true := by
    revert hf; cases C.fallback <;> simp [isFn, Pkg21StdlibMotion03.toBool]
  rw [deferred_eq hc, ← hk] at *
  unfold callDeferred
  simp only [keyOf] at ho
  simp only [runProg, Trans.side, ho, Option.isSome_none, Bool.false_eq_true, ite_false, ht, hf, ite_true, keyOf]

/-- lib.transition.crossfade.no-fallback, for a given but falsy `fallback` (`null`, `false`, a zero, the
    empty String, NaN, `undefined`): without a counterpart, the deferred configuration returns this very
    value and calls nothing; and if the argument of `crossfade` has no property `fallback`, neither its own nor
    an inherited one, that value is `undefined`. The own entry is removed all the same. -/
theorem crossfade_no_fallback (J : Js) (W0 W : World) (H0 H : Nat → Obj) (arg : Obj) (r : Bool) (n p : Nat)
    (st0 st0' st : St) (e : List Ev) (c : Closure) (hc : callT J W0 H0 (crossfade arg) r n p st0 = (st0', e, some (.deferred c)))
    (hk : keyOf H p = keyOf H0 p) (ho : st.at (!r) (keyOf H0 p) = none)
    (hf : Pkg21StdlibMotion03.toBool (arg.get "fallback") = false) :
    (∃ st', callDeferred J W H (crossfade arg) c st = (st', [], some (.value (arg.get "fallback"))) ∧
      Only st st' r (keyOf H0 p) none) ∧
    (arg.find "fallback" = none → arg.get "fallback" = .undef) := by
  refine ⟨⟨st.put r (keyOf H0 p) none, ?_, only_put _ _ _ _⟩, fun h => by simp [Obj.get, h]⟩
  have hf' : Pkg21StdlibMotion03.toBool (crossfade arg).fallback = false := hf
  rw [deferred_eq hc, ← hk] at *
  unfold callDeferred
  simp only [keyOf] at ho
  simp only [runProg, Trans.side, ho, Option.isSome_none, Bool.false_eq_true, ite_false, hf', keyOf]
  rfl

/-- An object without a property has no enumerable one of that name either; for a call of `crossfade({})`
    and the like the hypothesis of `crossfade_no_fallback` holds. (lib.transition.crossfade.no-fallback) -/
theorem no_fallback_falsy (arg : Obj) (h : arg.find "fallback" = none) : Pkg21StdlibMotion03.toBool (arg.get "fallback") = false := by
  simp [Obj.get, h, Pkg21StdlibMotion03.toBool]

/-- lib.transition.crossfade.counterpart, for a whole flush: in any state, `send` records `a` and
    `receive` records `b` under one key (which their parameters objects keep); then the two deferred
    configurations run, in either order (`sendFirst`), and `a` is animated from `b` and `b` from `a`, and no
    entry is left under the key in either map. -/
theorem crossfade_flush (J : Js) (W0 W : World) (H0 H : Nat → Obj) (C : Factory) (a b p q : Nat) (st : St)
    (hk : normKey (keyOf H0 p) = normKey (keyOf H0 q)) (hp : keyOf H p = keyOf H0 p) (hq : keyOf H q = keyOf H0 q)
    (sendFirst : Bool) :
    ∃ s1 s2 s3 s4 ca cb ea eb fa fb, callT J W0 H0 C false a p st = (s1, [], some (.deferred ca)) ∧
      callT J W0 H0 C true b q s1 = (s2, [], some (.deferred cb)) ∧
      crossfadeConfiguration J W b a C.defaults (H p).forIn = some fa ∧
      crossfadeConfiguration J W a b C.defaults (H q).forIn = some fb ∧
      (if sendFirst then callDeferred J W H C ca s2 = (s3, ea, some (.config fa)) ∧ callDeferred J W H C cb s3 = (s4, eb, some (.config fb))
       else callDeferred J W H C cb s2 = (s3, eb, some (.config fb)) ∧ callDeferred J W H C ca s3 = (s4, ea, some (.config fa))) ∧
      s4.at false (keyOf H0 p) = none ∧ s4.at true (keyOf H0 p) = none := by
  obtain ⟨s1, ca, h1, o1⟩ := (crossfade_pair J W0 H0 C a p st).2 false
  obtain ⟨s2, cb, h2, o2⟩ := (crossfade_pair J W0 H0 C b q s1).2 true
  have na : s2.at false (keyOf H0 q) = some a := by
    rw [o2.2 _ _ (by simp)]
    have := o1.1
    simpa only [St.at, hk] using this
  have nb : s2.at true (keyOf H0 p) = some b := by
    have := o2.1
    simpa only [St.at, hk] using this
  cases sendFirst with
  | true =>
    obtain ⟨s3, fa, hfa, h3, o3⟩ := crossfade_counterpart J W0 W H0 H C false a p st s1 s2 [] ca h1 hp b nb
    have na' : s3.at false (keyOf H0 q) = some a := by rw [o3.2 _ _ (by simp)]; exact na
    obtain ⟨s4, fb, hfb, h4, o4⟩ := crossfade_counterpart J W0 W H0 H C true b q s1 s2 s3 [] cb h2 hq a na'
    refine ⟨s1, s2, s3, s4, ca, cb, _, _, fa, fb, h1, h2, hfa, hfb, ⟨h3, h4⟩, ?_, ?_⟩
    · have := o4.1
      simpa only [St.at, hk, Bool.not_true] using this
    · rw [o4.2 _ _ (by simp)]; exact o3.1
  | false =>
    obtain ⟨s3, fb, hfb, h3, o3⟩ := crossfade_counterpart J W0 W H0 H C true b q s1 s2 s2 [] cb h2 hq a na
    have nb' : s3.at true (keyOf H0 p) = some b := by rw [o3.2 _ _ (by simp)]; exact nb
    obtain ⟨s4, fa, hfa, h4, o4⟩ := crossfade_counterpart J W0 W H0 H C false a p st s1 s3 [] ca h1 hp b nb'
    refine ⟨s1, s2, s3, s4, ca, cb, _, _, fa, fb, h1, h2, hfa, hfb, ⟨h3, h4⟩, ?_, o4.1⟩
    rw [o4.2 _ _ (by simp)]
    have := o3.1
    simpa only [St.at, hk, Bool.not_true] using this

/-! ### Parameters -/

/-- The value of a name after a walk of for-in has been assigned to an object, for the names that
    `q` keeps. (sec-crossfadeconfiguration, step 1) -/
theorem getP_walk (q : String → Bool) (k : String) : ∀ (l : List Prp) (vis : List String) (tar : List (String × Val)),
    getP (assign tar ((walk vis l).filter fun p => q p.1)) k =
      if k ∈ vis ∨ q k = false then getP tar k
      else match l.find? fun p => p.name = k with
        | some p => if p.enum then p.val else getP tar k
        | none => getP tar k
  | [], vis, tar => by simp [walk, assign]
  | p :: l, vis, tar => by
    have asg : ∀ (x : String × Val) xs t, assign t (x :: xs) = assign (x :: t) xs := fun _ _ _ => rfl
    simp only [walk]
    by_cases hv : p.name ∈ vis
    · simp only [hv, ite_true, getP_walk q k l vis tar]
      by_cases hk : k ∈ vis
      · simp [hk]
      · have : p.name ≠ k := fun h => hk (h ▸ hv)
        simp [hk, this]
    · simp only [hv, ite_false]
      by_cases he : p.enum = true
      · simp only [he, ite_true, List.filter_cons]
        by_cases hq : q p.name = true
        · simp only [hq, ite_true, asg, getP_walk q k l (p.name :: vis)]
          by_cases hn : p.name = k
          · subst hn; simp [hv, hq, he, getP]
          · simp [hn, Ne.symm hn, getP]
        · simp only [hq, Bool.false_eq_true, ite_false, getP_walk q k l (p.name :: vis)]
          by_cases hn : p.name = k
          · subst hn; simp [hq]
          · simp [hn, Ne.symm hn]
      · simp only [he, Bool.false_eq_true, ite_false, getP_walk q k l (p.name :: vis)]
        by_cases hn : p.name = k
        · subst hn; simp [hv, he]
        · simp [hn, Ne.symm hn]

/-- lib.transition.crossfade.params, the merged parameters: for every argument `arg` of `crossfade` and
    every parameters object `ps` of `send` or `receive`, with any prototype chains, the value of the
    parameter `k` is
    - the one of `ps` if `ps` has an enumerable property `k`, own or inherited (also if it is `undefined`);
    - otherwise the one of `arg` if `arg` has an own enumerable property `k` other than `fallback`;
    - otherwise `undefined`; so a property that `arg` inherits is ignored, and so is `fallback`. -/
theorem crossfade_merge (arg ps : Obj) (k : String) :
    getP (assign (assign [] (crossfade arg).defaults) ps.forIn) k =
      match ps.enumerable k with
      | some v => v
      | none => if k = "fallback" then .undef else (arg.own.enumerable k).getD .undef := by
  have h1 := getP_walk (fun _ => true) k ps.flatten [] (assign [] (crossfade arg).defaults)
  have h2 := getP_walk (fun x => !["fallback"].contains x) k arg.own.flatten [] []
  have e1 : (walk [] ps.flatten).filter (fun p => (fun _ => true) p.1) = ps.forIn := List.filter_eq_self.2 fun _ _ => rfl
  rw [e1] at h1
  have e2 : (crossfade arg).defaults = (walk [] arg.own.flatten).filter fun p => !["fallback"].contains p.1 := rfl
  rw [h1, e2, h2]
  simp only [List.not_mem_nil, false_or, Bool.true_eq_false, ite_false, Obj.enumerable, Obj.find, getP]
  have e3 : ((!["fallback"].contains k) = false) = (k = "fallback") := by simp
  simp only [e3]
  cases ps.flatten.find? (fun p => decide (p.name = k)) with
  | some p =>
    cases hp : p.enum with
    | true => simp [hp]
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false]
      split
      · rfl
      · cases arg.own.flatten.find? (fun p => decide (p.name = k)) with
        | some a => cases ha : a.enum <;> simp [ha]
        | none => rfl
  | none =>
    simp only
    split
    · rfl
    · cases arg.own.flatten.find? (fun p => decide (p.name = k)) with
      | some a => cases ha : a.enum <;> simp [ha]
      | none => rfl

/-- The parameters that CrossfadeConfiguration uses after the merge, before the defaults.
    (sec-crossfadeconfiguration, step 1) -/
def merged (d p : List (String × Val)) : String → Val := getP (assign (assign [] d) p)

/-! ### The configuration of a counterpart -/

theorem eff_x (g : String → Val) :
    eff "crossfade" g "delay" = orDefault (g "delay") (.num (litD 0 0)) ∧
    eff "crossfade" g "easing" = orDefault (g "easing") (.own "cubic_out") ∧
    eff "crossfade" g "duration" = orDefault (g "duration") (.own "crossfade_duration") := by
  rw [lit0]; exact ⟨rfl, rfl, rfl⟩

/-- The variables when the object is returned: the parameters after their defaults.
    (sec-crossfadeconfiguration, step 2) -/
theorem orDefault_own (J : Js) (v : Val) (x : Dbl) (f : String) :
    (if Pkg21StdlibMotion03.toBool (.bool (isFn J (orDefault v (.own f)))) then callVal J (orDefault v (.own f)) [.num x] else orDefault v (.own f)) =
      if v = .undef then callVal J (.own f) [.num x] else if isFn J v then callVal J v [.num x] else v := by
  cases v with
  | obj i => cases h : J.isFn i <;> simp [orDefault, isFn, Pkg21StdlibMotion03.toBool, h]
  | _ => simp [orDefault, isFn, Pkg21StdlibMotion03.toBool]

/-- lib.transition.crossfade.css: for a counterpart `other` and a node `n`, with the merged parameters
    `g`: the configuration has the properties `delay`, `duration`, `easing` and `css`; `delay` is the
    parameter or 0; `easing` the parameter or a function that returns `cubicOut` for every Number;
    `duration` is `Math.sqrt(d) * 30` for the distance `d` by default, the result of a given function
    called with `d`, or the given value; and a later call `css(t, u)`, whatever the page is then,
    returns a CSS text of the three declarations of step 8. -/
theorem crossfade_css (J : Js) (W : World) (other n : Nat) (d p : List (String × Val)) :
    ∃ c, crossfadeConfiguration J W other n d p = some c ∧
      Shape c (orDefault (merged d p "delay") (.num (.zero false)))
        (durationOf J (merged d p "duration") ((J.math.sqrt (hypot J (xDx W other n) (xDy W other n))).mul (.num 30))
          (hypot J (xDx W other n) (xDy W other n)))
        (orDefault (merged d p "easing") (.own "cubic_out")) ∧
      (∀ t, callVal J (.own "cubic_out") [.num t] = .num (run J.math table "cubicOut" t)) ∧
      ∀ W' t u, ∃ s, cssText J W' c [.num t, .num u] = some s ∧ Spells J (xDecls J W other n t u) s := by
  refine ⟨_, rfl, ?_, fun t => (own_easing J t).2.1, fun W' t u => ⟨_, rfl, ?_⟩⟩
  · have e := orDefault_own J (merged d p "duration") (hypot J (xDx W other n) (xDy W other n)) "crossfade_duration"
    rw [(own_easing J _).2.2.2] at e
    unfold durationOf
    rw [← e, ← lit0]
    exact ⟨_, _, _, rfl⟩
  · simp only [xDecls]
    rw [← lit1]
    show Spells J _ ("\n\t\t\t   opacity: " ++ J.toStr (t.mul (opacityOf J W n)) ++ ";\n\t\t\t   transform-origin: top left;\n\t\t\t   transform: " ++
      toStr J (if Pkg21StdlibMotion03.toBool (.bool (seqV (.str (W.style n "transform")) (.str "none"))) then .str "" else .str (W.style n "transform")) ++
      " translate(" ++ J.toStr (u.mul (xDx W other n)) ++ "px," ++ J.toStr (u.mul (xDy W other n)) ++ "px) scale(" ++
      J.toStr (t.add (((litD 1 0).sub t).mul (xDw W other n))) ++ ", " ++ J.toStr (t.add (((litD 1 0).sub t).mul (xDh W other n))) ++ ");\n\t\t   ")
    rw [base_val]
    have b3 : Blank "\n\t\t\t   " := by unfold Blank; decide
    have b2 : Blank "\n\t\t   " := by unfold Blank; decide
    refine ⟨_, _, ⟨"\n\t\t\t   ", "", " ", _, "", b3, blank_empty, blank_space, ⟨_, "", rfl, rfl, rfl⟩, blank_empty, rfl⟩, ?_,
      .inr ⟨_, rfl, _, _, ⟨"\n\t\t\t   ", "", " ", _, "", b3, blank_empty, blank_space, ⟨_, "", rfl, rfl, rfl⟩, blank_empty, rfl⟩, rfl,
      .inr ⟨_, rfl, _, _, ⟨"\n\t\t\t   ", "", " ", _, "", b3, blank_empty, blank_space,
        ⟨_, _, spells_base J _, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, ⟨"", blank_empty, rfl⟩, ⟨_, _, rfl, ⟨_, _, rfl,
          ⟨_, _, rfl, ⟨_, _, spells_comma J, ⟨_, _, rfl, ⟨_, "", rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
        blank_empty, rfl⟩, rfl, .inr ⟨"\n\t\t   ", rfl, b2⟩⟩⟩⟩
    simp only [String.append_assoc, String.append_empty,
      show ("\n\t\t\t   opacity: " : String) = "\n\t\t\t   " ++ ("opacity" ++ (":" ++ " ")) from rfl,
      show (";\n\t\t\t   transform-origin: top left;\n\t\t\t   transform: " : String) = ";" ++ ("\n\t\t\t   " ++ ("transform-origin" ++ (":" ++ (" " ++
        ("top left" ++ (";" ++ ("\n\t\t\t   " ++ ("transform" ++ (":" ++ " "))))))))) from rfl,
      show (" translate(" : String) = " " ++ "translate(" from rfl, show ("px," : String) = "px" ++ "," from rfl,
      show (");\n\t\t   " : String) = ")" ++ (";" ++ "\n\t\t   ") from rfl]

/-- lib.transition.crossfade.params, the calls: the configuration of a counterpart reads the rectangle
    of the other node, then the rectangle and the computed style of the node, and, if the merged
    `duration` is a function, calls it exactly once, with the distance `d` alone. -/
theorem crossfade_events (J : Js) (W : World) (other n : Nat) (g : String → Val) :
    callEvs J W crossfadeFn [("node", .node n), ("from_node", .node other)] g =
      [.rect other, .rect n, .style n] ++
        if isFn J (orDefault (g "duration") (.own "crossfade_duration")) then
          [.call (orDefault (g "duration") (.own "crossfade_duration")) [.num (hypot J (xDx W other n) (xDy W other n))]] else [] := by
  have h : callEvs J W crossfadeFn [("node", .node n), ("from_node", .node other)] g =
      [.rect other, .rect n, .style n] ++
        ((if Pkg21StdlibMotion03.toBool (.bool (seqV (.str (W.style n "transform")) (.str "none"))) then [] else []) ++
          ((if Pkg21StdlibMotion03.toBool (.bool (isFn J (orDefault (g "duration") (.own "crossfade_duration")))) then
            [.call (orDefault (g "duration") (.own "crossfade_duration")) [.num (hypot J (xDx W other n) (xDy W other n))]] else []) ++ [])) := rfl
  rw [h, ite_self, List.nil_append, List.append_nil]; rfl

/-- lib.transition.crossfade.params: `crossfade_merge` for the parameters that a call `c()` with a
    counterpart uses, and `fallback`, which is read with Get: the property of the argument that is
    nearest on its prototype chain, enumerable or not. -/
theorem crossfade_params (arg : Obj) (ps : Obj) (k : String) :
    (∀ v, ps.enumerable k = some v → merged (crossfade arg).defaults ps.forIn k = v) ∧
    (∀ v, ps.enumerable k = none → k ≠ "fallback" → arg.own.enumerable k = some v → merged (crossfade arg).defaults ps.forIn k = v) ∧
    (ps.enumerable k = none → k = "fallback" ∨ arg.own.enumerable k = none → merged (crossfade arg).defaults ps.forIn k = .undef) ∧
    (crossfade arg).fallback = arg.get "fallback" := by
  unfold merged
  simp only [crossfade_merge]
  refine ⟨fun v h => by simp [h], fun v h hk ha => by simp [h, hk, ha], fun h hk => ?_, rfl⟩
  rcases hk with hk | hk
  · subst hk; simp [h]
  · simp [h, hk]

end Pkg21StdlibMotion05
end SvelteRender
