/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: the requirements on ApplyAttachment
  about the whole life of a page: cleanups (attach.cleanup, attach.return.ignored), falsy values
  (attach.falsy, attach.to-falsy) and re-evaluations to the same value (attach.same). See
  `Pkg14ElementDirectives07Reqs.lean`.
-/
import SvelteRender.Pkg14ElementDirectives07Reqs

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)

variable {V H : Type} {O : JsOracle V H} {b : Bool} {T : Tmpl V} {el : V} {exprs : List Js} {sc : Scope V}
  {h : H} {i : Nat}

/-! ## attach.cleanup and attach.return.ignored -/

/-- **attach.cleanup and attach.return.ignored, one call**: when the attachment returns `r`, the run of its
    effect ends without an exception, whatever `r` is; `r` becomes the cleanup if it is callable, and is
    ignored otherwise. -/
theorem attach_result (hst : JsHost (HM V H) V H) {a : Att V} {f r : V} {due : Bool} {h0 h2 : H}
    (ha : a.child = some ⟨f, none, due⟩) (hc : O.isCallable h0 f = true)
    (hk : (O.call hst f O.undefined [el] : HM V H V) h0 = (.ok r, h2)) :
    runTag O hst el a h0 = ⟨{ a with child := some ⟨f, if O.isCallable h2 r then some r else none, false⟩ }, h2,
      [.call f O.undefined [el], .ret r (O.isCallable h2 r)], none⟩ := by
  unfold runTag
  simp only [ha, callClean, hc, ite_true, hk, List.nil_append]

/-- **attach.cleanup**: in the whole life of a page, after a call that returned the function `g`
    (`ret g true`) the next event of the attach tag, other than evaluations of its expression, is the
    call of `g` without arguments (and with null as this value): so it comes before the attachment, or
    another one, is called again. It can only be missing at the end, while the element has not been
    destroyed, or if an operation threw an exception (that of an earlier cleanup which no boundary
    handled, reactivity.error.teardown-no-boundary). And a function is called as a cleanup only once for
    each call that returned it. -/
theorem attach_cleanup (hi : i < exprs.length) (ops : List (Op V)) :
    let r := run O b T el exprs sc h ops
    (∀ x g y, evsOf i r.1.log = x ++ .ret g true :: y →
      (∃ e y', Evals e ∧ y = e ++ .clean g O.null [] :: y') ∨
        (Evals y ∧ (r.1.phase = .gone → ∃ o ∈ r.2, o ≠ none))) ∧
    (∀ x g t as y, evsOf i r.1.log = x ++ .clean g t as :: y →
      t = O.null ∧ as = [] ∧ ∃ x' e, Evals e ∧ x = x' ++ .ret g true :: e) := by
  obtain ⟨a, ha, hr⟩ := run_at (runs_rules (O := O) (el := el)) b T hi sc h ops
  dsimp only
  refine ⟨fun x g y hx => ?_, fun x g t as y hx => ?_⟩
  · rw [hx] at hr
    obtain ⟨m, _, h2⟩ := hr.split
    cases h2 with
    | ret _ _ h2 =>
      rcases h2.open_next with ⟨h3, h4⟩ | ⟨e, y', h3, h4⟩
      · refine .inr ⟨h3, fun hg => Classical.byContradiction fun hno => ?_⟩
        have h5 := run_closed T exprs sc h ops
          (fun o ho => Classical.byContradiction fun hne => hno ⟨o, ho, hne⟩) hg i a ha
        rw [h5] at h4; cases h4
      · exact .inl ⟨e, y', h3, h4⟩
  · rw [hx] at hr
    obtain ⟨m, h1, h2⟩ := hr.split
    cases h2 with
    | clean _ h2 =>
      refine ⟨rfl, rfl, ?_⟩
      rcases h1.open_last with ⟨h3, _⟩ | ⟨x', e, h3, h4⟩
      · cases h3
      · exact ⟨x', e, h4, h3⟩

/-- **attach.cleanup, "when the host element is destroyed (after its removal from the document)"**: in any
    page whose element is in the document, when the last call of the attachment returned the function `g`,
    the removal of the element by its block (`live` is `b`) or with its component (`live` is false) adds
    exactly one event of the tag, the call of `g`, when the element is not in the document any more; unless
    an exception of an earlier cleanup leaves the operation. -/
theorem attach_cleanup_destroy (hi : i < exprs.length) (ops : List (Op V))
    (hs : (run O b T el exprs sc h ops).1.phase = .shown) {live : Bool}
    (hn : (remove O live (run O b T el exprs sc h ops).1).2 = none) {x e : List (Ev V)} {g : V}
    (hx : evsOf i (run O b T el exprs sc h ops).1.log = x ++ .ret g true :: e) (he : Evals e) :
    proj i (remove O live (run O b T el exprs sc h ops).1).1.log =
      proj i (run O b T el exprs sc h ops).1.log ++
        [⟨i, .clean g O.null [], false, Inst.viewL (run O b T el exprs sc h ops).1.inst⟩] := by
  obtain ⟨a, ha, hr⟩ := run_at (runs_rules (O := O) (el := el)) b T hi sc h ops
  rw [hx] at hr
  obtain ⟨m, _, h2⟩ := hr.split
  have hg : a.cleanup? = some g := by
    cases h2 with
    | ret _ _ h2 =>
      rcases h2.open_next with ⟨_, h4⟩ | ⟨e', y', _, h4⟩
      · exact h4
      · obtain ⟨v, hv⟩ := he (.clean g O.null []) (by rw [h4]; simp)
        cases hv
  rw [(remove_exact (shown_ne hs) hn ha).2, hg]
  rfl

/-- The operations that destroy the element are `remove`. -/
theorem destroy_steps (p : Page V H) :
    step O b T el p .remove = remove O b p ∧ step O b T el p .unmount = remove O false p := ⟨rfl, rfl⟩

/-- **attach.cleanup, an exception of the cleanup before a new call**: when `g` throws `x`, both the re-run
    of the attachment and the replacement of the attachment by another value end with `x`, after the call
    of `g` and without calling the attachment again or the new one; and `g` is not a cleanup any more.
    `pass_err` and `fail_spec` say who gets `x`, and `attach_cleanup_throws_boundary` that the replacement
    is not called after a boundary has handled it. -/
theorem attach_cleanup_throws (hst : JsHost (HM V H) V H) {a : Att V} {g : V} (ha : a.cleanup? = some g) {h1 : H}
    {x : Err V} (hx : ((O.call hst g O.null [] : HM V H V) h1).1 = .error x) :
    ((runTag O hst el a h1).evs = [.clean g O.null []] ∧ (runTag O hst el a h1).err = some x ∧
      (runTag O hst el a h1).att.cleanup? = none) ∧
    ∀ h0 v, (O.evaluate hst a.expr : HM V H V) h0 = (.ok v, h1) → O.isStrictlyEqual v a.cur = false →
      (evalTag O hst a h0).evs = [.eval v, .clean g O.null []] ∧ (evalTag O hst a h0).err = some x ∧
        (evalTag O hst a h0).att.child = none := by
  have hcl : callClean O hst (some g) h1 =
      (((O.call hst g O.null [] : HM V H V) h1).2, [.clean g O.null []], some x) := by
    unfold callClean; dsimp only; rw [hx]
  constructor
  · unfold Att.cleanup? at ha
    cases hc : a.child with
    | none => rw [hc] at ha; cases ha
    | some c =>
      rw [hc] at ha
      have hg : c.cleanup = some g := ha
      unfold runTag
      simp only [hc, hg, hcl]
      exact ⟨trivial, trivial, rfl⟩
  · intro h0 v he hs
    unfold evalTag
    simp only [he, hs, Bool.false_eq_true, ite_false, ha, hcl]
    exact ⟨trivial, trivial, trivial⟩

/-- An exception of an effect of the tag at the head of a pass ends the pass (sec-handleerror); see
    `fail_spec`. -/
theorem pass_err {f : JsHost (HM V H) V H → Att V → H → TR V H} {sel : Nat → Att V → Bool} {is : List Nat}
    {p : Page V H} {a : Att V} (ha : p.atts[i]? = some a) (hs : sel i a = true) {x : Err V}
    (hx : (f (hostH p.sc) a p.heap).err = some x) :
    pass O f sel b (i :: is) p = fail O b (p.add i (f (hostH p.sc) a p.heap)) x := by
  rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) i is p with
    ⟨h0, _⟩ | ⟨a', h0, ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, e, h, h'⟩⟩ <;> (rw [ha] at h0; cases h0)
  · rw [hs] at h; cases h
  · rw [hx] at h; cases h
  · rw [hx] at h; cases h; exact h'

/-- **attach.cleanup, "handled as an error thrown by a teardown function"**, when another value `v` takes
    the place of the attachment and a live error boundary handles the exception `x` of the cleanup `g`: the
    boundary has destroyed the element and with it the `block` effect of the attach tag, `g` has been called
    once, and nothing more happens: `v` is not called, also when it is truthy (step 3.d of
    sec-applyattachment). (`hm`: no error of the model.) -/
theorem attach_cleanup_throws_boundary {p : Page V H} {a : Att V} (ha : p.atts[i]? = some a) {g v x : V} {h1 : H}
    {re : Nat → Bool} (hre : re i = true) (hg : a.cleanup? = some g)
    (he : (O.evaluate (hostH p.sc) a.expr : HM V H V) p.heap = (.ok v, h1)) (hs : O.isStrictlyEqual v a.cur = false)
    (hx : ((O.call (hostH p.sc) g O.null [] : HM V H V) h1).1 = .error (.js x)) (is : List Nat)
    (hm : (fail O true (p.add i (evalTag O (hostH p.sc) a p.heap)) (.js x)).2 = none) :
    ∃ q : Page V H, pass O (evalTag O) (fun i _ => re i) true (i :: is) p = (q, none) ∧ q.phase = .gone ∧
      (∃ hs, q.handled = hs ++ [x]) ∧ evsOf i q.log = evsOf i p.log ++ [.eval v, .clean g O.null []] := by
  have hev : (evalTag O (hostH p.sc) a p.heap).evs = [.eval v, .clean g O.null []] ∧
      (evalTag O (hostH p.sc) a p.heap).err = some (.js x) ∧ (evalTag O (hostH p.sc) a p.heap).att.child = none := by
    unfold evalTag callClean
    simp only [he, hs, hg, hx, Bool.false_eq_true, ite_false, and_self]
  refine ⟨(fail O true (p.add i (evalTag O (hostH p.sc) a p.heap)) (.js x)).1, ?_, fail_phase hm, ⟨_, rfl⟩, ?_⟩
  · rw [pass_err (O := O) (b := true) (is := is) (f := evalTag O) (sel := fun i _ => re i) ha hre hev.2.1, ← hm]
  · rw [(fail_keep (O := O) hev.2.2 true (add_atts_same ha (evalTag O (hostH p.sc) a p.heap)) (.js x)).2]
    show evsOf i (p.log ++ p.mark i _) = _
    rw [evsOf_append, evsOf_mark_same, hev.1]

/-- **attach.cleanup, "handled as an error thrown by a teardown function"**, in a destruction: when the
    cleanup `g` of the next tag throws `v`, a live error boundary handles `v` and the remaining cleanups
    run (reactivity.error.teardown); without one the operation throws `v` and they do not
    (reactivity.error.teardown-no-boundary). -/
theorem attach_cleanup_throws_destroy {p : Page V H} {a : Att V} (ha : p.atts[i]? = some a) {g v : V}
    (hg : a.cleanup? = some g) (hx : ((O.call (hostH p.sc) g O.null [] : HM V H V) p.heap).1 = .error (.js v))
    (is : List Nat) :
    let p' := p.add i (tearTag O (hostH p.sc) a p.heap)
    p'.log = p.log ++ p.mark i [.clean g O.null []] ∧
    tearAll O true (i :: is) p = tearAll O true is { p' with handled := p.handled ++ [v] } ∧
      tearAll O false (i :: is) p = (p', some (.js v)) := by
  have he : (tearTag O (hostH p.sc) a p.heap).err = some (.js v) := by
    unfold tearTag callClean; simp only [hg, hx]
  refine ⟨?_, ?_, ?_⟩
  · show p.log ++ p.mark i (callClean O (hostH p.sc) a.cleanup? p.heap).2.1 = _
    rw [hg]; rfl
  · conv => lhs; unfold tearAll
    simp only [ha, he, ite_true]
  · conv => lhs; unfold tearAll
    simp only [ha, he, Bool.false_eq_true, ite_false]

/-- **attach.return.ignored**: in the whole life of a page, after a call that returned a value which is not
    callable (`ret r false`), the next event of the tag, other than evaluations, is not a cleanup; and if
    no call returned a callable value, there is no cleanup at all. (`attach_result`: such a value causes
    no exception.) -/
theorem attach_return_ignored (hi : i < exprs.length) (ops : List (Op V)) :
    let L := evsOf i (run O b T el exprs sc h ops).1.log
    (∀ x r y, L = x ++ .ret r false :: y → ∀ e y' g t as, Evals e → y ≠ e ++ .clean g t as :: y') ∧
    ((∀ r k, .ret r k ∈ L → k = false) → ∀ g t as, .clean g t as ∉ L) := by
  dsimp only
  refine ⟨fun x r y hx e y' g t as he hy => ?_, fun hr g t as hm => ?_⟩
  · obtain ⟨a, _, hr⟩ := run_at (runs_rules (O := O) (el := el)) b T hi sc h ops
    rw [hx] at hr
    obtain ⟨m, _, h2⟩ := hr.split
    cases h2 with
    | ret _ _ h2 => exact Runs.closed_next he (hy ▸ h2)
  · obtain ⟨x, y, hx⟩ := List.append_of_mem hm
    obtain ⟨_, _, x', e, _, h2⟩ := (attach_cleanup (b := b) (T := T) (el := el) (sc := sc) (h := h) hi ops).2 x g t as y hx
    have := hr g true (by rw [hx, h2]; simp)
    cases this

/-! ## The value of the last evaluation -/

/-- The value of an evaluation. -/
def evalV : Ev V → Option V
  | .eval v => some v
  | _ => none

variable (O) in
/-- The value of the last evaluation of the attachment expression in a list of events, and undefined
    before the first one (step 1 of sec-applyattachment). -/
def lastEval (L : List (Ev V)) : V := (L.filterMap evalV).getLast?.getD O.undefined

theorem lastEval_append (L D : List (Ev V)) (h : D.filterMap evalV = []) : lastEval O (L ++ D) = lastEval O L := by
  unfold lastEval; rw [List.filterMap_append, h, List.append_nil]

theorem lastEval_eval (L D : List (Ev V)) (v : V) (h : D.filterMap evalV = []) :
    lastEval O (L ++ .eval v :: D) = v := by
  unfold lastEval
  rw [List.filterMap_append, List.filterMap_cons]
  show (_ ++ v :: D.filterMap evalV).getLast?.getD _ = _
  rw [h]; simp

theorem cleanEvs_evals (g : Option V) : (cleanEvs O g).filterMap evalV = [] := by cases g <;> rfl

/-- The value of an evaluation in a later part of a list. -/
theorem lastEval_mem (L D : List (Ev V)) : lastEval O (L ++ D) = lastEval O L ∨ .eval (lastEval O (L ++ D)) ∈ D := by
  cases hD : (D.filterMap evalV).getLast? with
  | none => exact .inl (lastEval_append _ _ (List.getLast?_eq_none_iff.mp hD))
  | some v =>
    right
    have h1 : lastEval O (L ++ D) = v := by
      unfold lastEval
      rw [List.filterMap_append, List.getLast?_append, hD]; rfl
    rw [h1]
    obtain ⟨e, he, hv⟩ := List.mem_filterMap.mp (List.mem_of_getLast? hD)
    cases e with
    | eval w => cases hv; exact he
    | call => cases hv
    | ret => cases hv
    | clean => cases hv

/-- What is known of an attach tag after the events `L`: `current` is strictly equal to the same values as
    the value of the last evaluation; there is no child effect after a falsy value; a new value is
    followed at once by the cleanup of the previous attachment; and after a falsy value nothing is called
    until the expression has a truthy value. -/
structure Known (O : JsOracle V H) (el : V) (L : List (Ev V)) (a : Att V) : Prop where
  runs : Runs O el none L a.cleanup?
  cur : ∀ w, O.isStrictlyEqual w a.cur = O.isStrictlyEqual w (lastEval O L)
  child : O.toBoolean (lastEval O L) = false → a.child = none
  replaced : ∀ x v y g, L = x ++ .eval v :: y → O.isStrictlyEqual v (lastEval O x) = false →
    Runs O el none x (some g) → ∃ y', y = .clean g O.null [] :: y'
  quiet : ∀ x y z, L = x ++ (y ++ z) → O.toBoolean (lastEval O x) = false →
    (∀ w, .eval w ∈ y → O.toBoolean w = false) → ∀ f t as, .call f t as ∉ y

/-- The two parts of `Known` about positions, after more events `D` whose first one is the only
    evaluation. -/
theorem Known.extend {L D : List (Ev V)} {a : Att V} (hk : Known O el L a)
    (hD : ∀ x v y, D = x ++ .eval v :: y → x = [] ∧ (O.isStrictlyEqual v (lastEval O L) = false →
      ∀ g, a.cleanup? = some g → ∃ y', y = .clean g O.null [] :: y'))
    (hC : ∀ f t as, .call f t as ∈ D → D.filterMap evalV = [] ∧ a.child ≠ none) :
    (∀ x v y g, L ++ D = x ++ .eval v :: y → O.isStrictlyEqual v (lastEval O x) = false →
      Runs O el none x (some g) → ∃ y', y = .clean g O.null [] :: y') ∧
    (∀ x y z, L ++ D = x ++ (y ++ z) → O.toBoolean (lastEval O x) = false →
      (∀ w, .eval w ∈ y → O.toBoolean w = false) → ∀ f t as, .call f t as ∉ y) := by
  constructor
  · intro x v y g he hv hx
    rcases List.append_eq_append_iff.mp he with ⟨c, rfl, h2⟩ | ⟨c, rfl, h2⟩
    · obtain ⟨rfl, h3⟩ := hD c v y h2
      rw [List.append_nil] at hv hx
      exact h3 hv g (hk.runs.det hx)
    · cases c with
      | nil =>
        obtain ⟨_, h3⟩ := hD [] v y h2.symm
        refine h3 (by rw [List.append_nil]; exact hv) g (hk.runs.det (by rw [List.append_nil]; exact hx))
      | cons e c =>
        injection h2 with h3 h4
        subst h3
        obtain ⟨y', h5⟩ := hk.replaced x v c g rfl hv hx
        exact ⟨y' ++ D, by rw [h4, h5]; rfl⟩
  · intro x y z he hx hy f t as hm
    -- a call in the new events needs a child effect, so the last value before them is truthy
    have key : ∀ c, L = x ++ c → (∀ w, .eval w ∈ c → O.toBoolean w = false) → (.call f t as : Ev V) ∈ D → False := by
      intro c hc hcv hm
      refine (hC f t as hm).2 (hk.child ?_)
      rw [hc]
      rcases lastEval_mem (O := O) x c with h | h
      · rw [h]; exact hx
      · exact hcv _ h
    rcases List.append_eq_append_iff.mp he with ⟨c, rfl, h2⟩ | ⟨c, rfl, h2⟩
    · have hmD : (.call f t as : Ev V) ∈ D := by
        rw [h2]; exact List.mem_append_right _ (List.mem_append_left _ hm)
      obtain ⟨h3, h4⟩ := hC f t as hmD
      refine h4 (hk.child ?_)
      rw [h2, List.filterMap_append] at h3
      rw [← lastEval_append (O := O) L c (List.append_eq_nil_iff.mp h3).1]; exact hx
    · rcases List.append_eq_append_iff.mp h2 with ⟨d, rfl, _⟩ | ⟨d, rfl, h4⟩
      · exact hk.quiet x y d rfl hx hy f t as hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact hk.quiet x c [] (by rw [List.append_nil]) hx (fun w hw => hy w (List.mem_append_left _ hw)) f t as hm
        · exact key c rfl (fun w hw => hy w (List.mem_append_left _ hw)) (by rw [h4]; exact List.mem_append_left _ hm)

theorem no_eval_split {D x y : List (Ev V)} {v : V} (h : D.filterMap evalV = []) : D ≠ x ++ .eval v :: y := by
  intro he
  have : v ∈ D.filterMap evalV := List.mem_filterMap.mpr ⟨.eval v, by rw [he]; simp, rfl⟩
  rw [h] at this; cases this

theorem no_call_clean (g : Option V) (f t : V) (as : List V) : (.call f t as : Ev V) ∉ cleanEvs O g := by
  cases g with
  | none => intro h; cases h
  | some g => intro h; cases List.mem_singleton.mp h

theorem known_rules (hl : Laws O) : Rules O (H := H) el (Known O el) where
  init e := by
    refine ⟨.nil _, fun w => rfl, fun _ => rfl, fun x v y g he => ?_, fun x y z he _ _ f t as hm => ?_⟩
    · cases x <;> cases he
    · rw [(List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he.symm).2).1] at hm; cases hm
  eval := by
    intro L a t hL ht
    have hr : Runs O el none (L ++ t.evs) t.att.cleanup? := (runs_rules (O := O) (el := el)).eval hL.runs ht
    -- a new value: the evaluation, and the cleanup of the previous attachment
    have new : ∀ v, O.isStrictlyEqual v a.cur = false →
        (∀ x w y, (.eval v :: cleanEvs O a.cleanup? : List (Ev V)) = x ++ .eval w :: y → x = [] ∧
          (O.isStrictlyEqual w (lastEval O L) = false → ∀ g, a.cleanup? = some g →
            ∃ y', y = .clean g O.null [] :: y')) := by
      intro v _ x w y he
      cases x with
      | nil => injection he with _ he; exact ⟨rfl, fun _ g hg => ⟨[], by rw [← he, hg]; rfl⟩⟩
      | cons e x => injection he with _ he; exact absurd he (no_eval_split (cleanEvs_evals _))
    have nocall : ∀ v f t as, (.call f t as : Ev V) ∉ (.eval v :: cleanEvs O a.cleanup? : List (Ev V)) := by
      intro v f t as hm
      rcases List.mem_cons.mp hm with h | h
      · cases h
      · exact no_call_clean _ f t as h
    cases ht with
    | threw h e => rw [show L ++ (⟨a, h, [], some e⟩ : TR V H).evs = L from List.append_nil _]; exact hL
    | same h v hs =>
      obtain ⟨h1, h2⟩ := hL.extend (D := [.eval v])
        (fun x w y he => by
          cases x with
          | nil =>
            injection he with he _; cases he
            exact ⟨rfl, fun hn => by rw [← hL.cur, hs] at hn; cases hn⟩
          | cons e x => injection he with _ he; cases x <;> cases he)
        (fun f t as hm => by cases List.mem_singleton.mp hm)
      have hv := hL.cur v
      rw [hs] at hv
      refine ⟨hr, fun w => ?_, fun hf => ?_, h1, h2⟩
      · rw [lastEval_eval L [] v rfl]
        cases hw : O.isStrictlyEqual w v with
        | true => exact hl.strict_trans _ _ _ hw hs
        | false =>
          cases hc : O.isStrictlyEqual w a.cur with
          | false => rfl
          | true => rw [hl.strict_trans _ _ _ hc (hl.strict_symm _ _ hs)] at hw; cases hw
      · rw [lastEval_eval L [] v rfl] at hf
        exact hL.child ((hl.strict_truthy _ _ hv.symm).symm.trans hf)
    | failed h v g e hs hg =>
      obtain ⟨h1, h2⟩ := hL.extend (new v hs) (fun f t as hm => absurd hm (nocall v f t as))
      exact ⟨hr, fun w => by rw [lastEval_eval L _ v (cleanEvs_evals _)], fun _ => rfl, h1, h2⟩
    | changed h v hs =>
      obtain ⟨h1, h2⟩ := hL.extend (new v hs) (fun f t as hm => absurd hm (nocall v f t as))
      refine ⟨hr, fun w => by rw [lastEval_eval L _ v (cleanEvs_evals _)], fun hf => ?_, h1, h2⟩
      rw [lastEval_eval L _ v (cleanEvs_evals _)] at hf
      show (if O.toBoolean v then _ else none) = none
      rw [hf]; rfl
  run := by
    intro L a t hL ht
    have hr : Runs O el none (L ++ t.evs) t.att.cleanup? := (runs_rules (O := O) (el := el)).run hL.runs ht
    have key : ∀ (c : Child V) (tl : List (Ev V)) (a' : Att V), a.child = some c → tl.filterMap evalV = [] →
        a'.cur = a.cur → Runs O el none (L ++ (cleanEvs O c.cleanup ++ tl)) a'.cleanup? →
        Known O el (L ++ (cleanEvs O c.cleanup ++ tl)) a' := by
      intro c tl a' hc htl hcur hr
      have hno : (cleanEvs O c.cleanup ++ tl).filterMap evalV = [] := by
        rw [List.filterMap_append, cleanEvs_evals, htl]; rfl
      have hch : a.child ≠ none := by rw [hc]; intro h; cases h
      obtain ⟨h1, h2⟩ := hL.extend (D := cleanEvs O c.cleanup ++ tl)
        (fun x v y he => absurd he (no_eval_split hno)) (fun _ _ _ _ => ⟨hno, hch⟩)
      refine ⟨hr, fun w => by rw [lastEval_append _ _ hno, hcur]; exact hL.cur w, fun hf => ?_, h1, h2⟩
      rw [lastEval_append _ _ hno] at hf
      exact absurd (hL.child hf) hch
    cases ht with
    | idle h hc => rw [show L ++ (⟨a, h, [], none⟩ : TR V H).evs = L from List.append_nil _]; exact hL
    | failed h c g e hc hg =>
      have := key c [] { a with child := some ⟨c.fn, none, false⟩ } hc rfl rfl (by rw [List.append_nil]; exact hr)
      rw [List.append_nil] at this; exact this
    | notCallable h c hc =>
      have := key c [] { a with child := some ⟨c.fn, none, false⟩ } hc rfl rfl (by rw [List.append_nil]; exact hr)
      rw [List.append_nil] at this; exact this
    | threw h c e hc => exact key c _ _ hc rfl rfl hr
    | called h c r k hc => exact key c _ _ hc rfl rfl hr
  tear := by
    intro L a hL
    obtain ⟨h1, h2⟩ := hL.extend (D := cleanEvs O a.cleanup?)
      (fun x v y he => absurd he (no_eval_split (cleanEvs_evals _)))
      (fun f t as hm => absurd hm (no_call_clean _ f t as))
    exact ⟨(runs_rules (O := O) (el := el)).tear hL.runs,
      fun w => by rw [lastEval_append _ _ (cleanEvs_evals _)]; exact hL.cur w, fun _ => rfl, h1, h2⟩
  drop := by
    intro L a hL
    refine ⟨(runs_rules (O := O) (el := el)).drop hL.runs, hL.cur, fun hf => ?_, hL.replaced, hL.quiet⟩
    show a.child.map _ = none
    rw [hL.child hf]; rfl

/-! ## attach.falsy and attach.to-falsy -/

/-- Something is returned only by a call. -/
def RetAfterCall (l : List (Ev V)) (_ : Att V) : Prop := ∀ r k, .ret r k ∈ l → ∃ f t as, .call f t as ∈ l

theorem retAfterCall_rules : Rules O (H := H) el RetAfterCall := by
  have ext : ∀ {L D : List (Ev V)} {a a' : Att V}, RetAfterCall L a →
      (∀ r k, .ret r k ∈ D → ∃ f t as, .call f t as ∈ D) → RetAfterCall (L ++ D) a' := by
    intro L D a a' hL hD r k hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨f, t, as, h⟩ := hL r k hm; exact ⟨f, t, as, List.mem_append_left _ h⟩
    · obtain ⟨f, t, as, h⟩ := hD r k hm; exact ⟨f, t, as, List.mem_append_right _ h⟩
  have cl : ∀ (g : Option V) r k, (.ret r k : Ev V) ∉ cleanEvs O g := by
    intro g r k hm
    cases g with
    | none => cases hm
    | some g => cases List.mem_singleton.mp hm
  have cl' : ∀ (g : Option V) v r k, (.ret r k : Ev V) ∉ (.eval v :: cleanEvs O g : List (Ev V)) := by
    intro g v r k hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
    · exact cl g r k hm
  refine ⟨fun e _ _ hm => (by cases hm), ?_, ?_, fun hL => ext hL (fun r k hm => absurd hm (cl _ r k)), id⟩
  · intro L a t hL ht
    refine ext hL (fun r k hm => ?_)
    cases ht with
    | threw => cases hm
    | same => cases List.mem_singleton.mp hm
    | failed _ v => exact absurd hm (cl' _ v r k)
    | changed _ v => exact absurd hm (cl' _ v r k)
  · intro L a t hL ht
    refine ext hL (fun r k hm => ?_)
    cases ht with
    | idle => cases hm
    | failed => exact absurd hm (cl _ r k)
    | notCallable => exact absurd hm (cl _ r k)
    | threw _ c => exact ⟨c.fn, O.undefined, [el], by simp⟩
    | called _ c => exact ⟨c.fn, O.undefined, [el], by simp⟩

/-- **attach.falsy, "no attachment is applied"**: in the whole life of a page, while every value of the
    attachment expression is falsy, the evaluations are the only events of the attach tag: nothing is
    called. -/
theorem attach_falsy (hl : Laws O) (hi : i < exprs.length) (ops : List (Op V))
    (hf : ∀ v, .eval v ∈ evsOf i (run O b T el exprs sc h ops).1.log → O.toBoolean v = false) :
    Evals (evsOf i (run O b T el exprs sc h ops).1.log) := by
  obtain ⟨a, _, hk⟩ := run_at (known_rules (el := el) hl) b T hi sc h ops
  have hq := hk.quiet [] _ [] (List.append_nil _).symm hl.undefined_falsy hf
  -- without a call nothing is returned and there is no cleanup
  obtain ⟨_, _, hra⟩ := run_at (retAfterCall_rules (O := O) (el := el)) b T hi sc h ops
  intro e he
  cases e with
  | eval v => exact ⟨v, rfl⟩
  | call f t as => exact absurd he (hq f t as)
  | ret r k => obtain ⟨f, t, as, hm⟩ := hra r k he; exact absurd hm (hq f t as)
  | clean g t as =>
    obtain ⟨x, y, hx⟩ := List.append_of_mem he
    obtain ⟨_, _, x', e', _, h2⟩ :=
      (attach_cleanup (b := b) (T := T) (el := el) (sc := sc) (h := h) hi ops).2 x g t as y hx
    obtain ⟨f, t, as, hm⟩ := hra g true (by rw [hx, h2]; simp)
    exact absurd hm (hq f t as)

/-- **attach.falsy, "no error is thrown"**: when the expression of the next tag evaluates to a falsy value
    `v`, and there is no cleanup to call (always so on mount), its effect ends without an exception, the
    pass goes on, and no `user` effect exists afterwards (`a'.child`); so the flush passes over the tag. -/
theorem attach_falsy_no_error {p : Page V H} {a : Att V} (ha : p.atts[i]? = some a) (hg : a.cleanup? = none)
    {re : Nat → Bool} (hre : re i = true) {v : V} {h1 : H}
    (he : (O.evaluate (hostH p.sc) a.expr : HM V H V) p.heap = (.ok v, h1)) (hv : O.toBoolean v = false)
    (hc : O.isStrictlyEqual v a.cur = true → a.child = none) (is : List Nat) :
    ∃ p' a', pass O (evalTag O) (fun i _ => re i) b (i :: is) p = pass O (evalTag O) (fun i _ => re i) b is p' ∧
      proj i p'.log = proj i p.log ++ p.mark i [.eval v] ∧ p'.atts[i]? = some a' ∧ a'.child = none ∧
      ∀ (q : Page V H) (rr : Nat → Bool), q.atts[i]? = some a' →
        pass O (fun hst => runTag O hst el) (fun i a => a.child.any (fun c => c.due || rr i)) b (i :: is) q =
          pass O (fun hst => runTag O hst el) (fun i a => a.child.any (fun c => c.due || rr i)) b is q := by
  have hev : (evalTag O (hostH p.sc) a p.heap).evs = [.eval v] ∧ (evalTag O (hostH p.sc) a p.heap).err = none ∧
      (evalTag O (hostH p.sc) a p.heap).att.child = none := by
    unfold evalTag
    simp only [he]
    split
    · rename_i hs; exact ⟨rfl, rfl, hc hs⟩
    · simp only [hg, callClean, hv, Bool.false_eq_true, ite_false, and_self]
  refine ⟨p.add i (evalTag O (hostH p.sc) a p.heap), (evalTag O (hostH p.sc) a p.heap).att, ?_,
    by rw [add_proj_same, hev.1], add_atts_same ha _, hev.2.2, fun q rr hq => ?_⟩
  · rcases pass_cons (O := O) (f := evalTag O) (sel := fun i _ => re i) (b := b) i is p with
      ⟨h0, _⟩ | ⟨a', h0, ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, e, h, _⟩⟩ <;> (rw [ha] at h0; cases h0)
    · rw [hre] at h; cases h
    · exact h
    · rw [hev.2.1] at h; cases h
  · rcases pass_cons (O := O) (f := fun hst => runTag O hst el)
        (sel := fun i a => a.child.any (fun c => c.due || rr i)) (b := b) i is q with
      ⟨h0, _⟩ | ⟨a', h0, ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _⟩⟩ <;> (rw [hq] at h0; cases h0)
    · exact h
    · rw [hev.2.2] at h; cases h
    · rw [hev.2.2] at h; cases h

/-- **attach.to-falsy**: in the whole life of a page, when the attachment expression evaluates to a falsy
    value `v` that is not strictly equal to the previous value, and `g` is the function that the last call
    returned (not called yet), the next event of the tag is the call of `g`; and after a falsy value
    nothing is called as long as (`y`) the values of the expression are falsy, whatever else happens. -/
theorem attach_to_falsy (hl : Laws O) (hi : i < exprs.length) (ops : List (Op V)) {x z : List (Ev V)} {v : V}
    (hv : O.toBoolean v = false) (hx : evsOf i (run O b T el exprs sc h ops).1.log = x ++ .eval v :: z) :
    (∀ x' g e, O.isStrictlyEqual v (lastEval O x) = false → x = x' ++ .ret g true :: e → Evals e →
      ∃ z', z = .clean g O.null [] :: z') ∧
    ∀ y z', z = y ++ z' → (∀ w, .eval w ∈ y → O.toBoolean w = false) → ∀ f t as, .call f t as ∉ y := by
  obtain ⟨a, _, hk⟩ := run_at (known_rules (el := el) hl) b T hi sc h ops
  constructor
  · intro x' g e hs hx' he
    refine hk.replaced x v z g hx hs ?_
    have hr := hk.runs
    rw [hx] at hr
    obtain ⟨m, h1, _⟩ := hr.split
    have h1' := h1
    rw [hx'] at h1'
    obtain ⟨m', _, h2⟩ := h1'.split
    cases h2 with
    | ret _ _ h2 =>
      rcases h2.open_next with ⟨_, h4⟩ | ⟨e', y', _, h4⟩
      · rw [h4] at h1; exact h1
      · obtain ⟨w, hw⟩ := he (.clean g O.null []) (by rw [h4]; simp)
        cases hw
  · intro y z' hz hy
    exact hk.quiet (x ++ [.eval v]) y z' (by rw [hx, hz]; simp) (by rw [lastEval_eval x [] v rfl]; exact hv) hy

/-! ## attach.same -/

/-- **attach.same**: in a page whose element is in the document, let a change evaluate the attachment
    expression of a tag to a value `v` that is strictly equal to the previous value (`e.ev = .eval v`:
    `e` is the first event that the change adds to the tag), and let it change nothing that the
    attachment itself read (`rr i = false`; attach.tracking is about that). Then this evaluation is the
    only event of the tag: there is no cleanup and no call, except for the cleanup when an exception makes
    the error boundary destroy the element in the same flush. -/
theorem attach_same (hl : Laws O) (hi : i < exprs.length) (ops : List (Op V))
    (hs : (run O b T el exprs sc h ops).1.phase = .shown) {sc' : Scope V} {re rr : Nat → Bool} (hrr : rr i = false)
    {e : Entry V} {t : List (Entry V)} {v : V}
    (ht : proj i (step O b T el (run O b T el exprs sc h ops).1 (.change sc' re rr)).1.log =
      proj i (run O b T el exprs sc h ops).1.log ++ e :: t) (hv : e.ev = .eval v)
    (he : O.isStrictlyEqual v (lastEval O (evsOf i (run O b T el exprs sc h ops).1.log)) = true) :
    LateIn O (step O b T el (run O b T el exprs sc h ops).1 (.change sc' re rr)).1 t := by
  obtain ⟨a, ha, hk⟩ := run_at (known_rules (el := el) hl) b T hi sc h ops
  have hset := run_settled T exprs sc h ops (shown_ne hs) i a
  generalize run O b T el exprs sc h ops = r at *
  obtain ⟨p, outs⟩ := r
  dsimp only at *
  rw [← hk.cur] at he
  have noEval : ∀ {q : Page V H} {l : List (Entry V)}, LateIn O q l → e ∉ l := by
    intro q l hl' hm
    obtain ⟨_, g, hg⟩ := hl'.1 e hm
    rw [hv] at hg; cases hg
  -- what the run of the `block` effect adds, when it adds the event `e`
  have evalEvs : ∀ (q : Page V H) h0 (l rest : List (Entry V)),
      q.mark i (evalTag O (hostH q.sc) a h0).evs ++ l = e :: rest → e ∉ l → rest = l ∧
        (evalTag O (hostH q.sc) a h0).att = a := by
    intro q h0 l rest hq hn
    have hsp := evalTag_spec O (hostH q.sc) a h0
    revert hq
    generalize evalTag O (hostH q.sc) a h0 = t at hsp
    intro hq
    have first : ∀ (w : V) tl, t.evs = .eval w :: tl → w = v := by
      intro w tl h
      rw [h] at hq
      injection hq with h1 _
      rw [← h1] at hv; cases hv; rfl
    cases hsp with
    | threw => exact absurd (by rw [show l = e :: rest from hq]; simp) hn
    | same h w _ => injection hq with _ h2; exact ⟨h2.symm, rfl⟩
    | failed h w g e' hw _ => rw [first w _ rfl, he] at hw; cases hw
    | changed h w hw => rw [first w _ rfl, he] at hw; cases hw
  cases hu : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc' [T.node] p.inst with
  | error x =>
    have heq : step O b T el p (.change sc' re rr) = fail O b { p with sc := sc', gen := p.gen + 1 } x := by
      unfold step; simp only [hs, ite_true, hu]
    rw [heq] at ht
    obtain ⟨l, h1, h2⟩ := fail_late (i := i) (O := O) (b := b) { p with sc := sc', gen := p.gen + 1 } x
    have : e :: t = l := List.append_cancel_left (ht.symm.trans h1)
    exact absurd (by rw [← this]; simp) (noEval h2)
  | ok is =>
    obtain ⟨p1, hp1⟩ : ∃ p1 : Page V H, p1 = { p with sc := sc', gen := p.gen + 1, inst := is } := ⟨_, rfl⟩
    have ha1 : p1.atts[i]? = some a := by rw [hp1]; exact ha
    have hl1 : proj i p1.log = proj i p.log := by rw [hp1]
    by_cases hf : Fine (evalAll O b re p1)
    · have hq := change_flush (el := el) (rr := rr) hs hu (by rw [← hp1]; exact hf)
      rw [← hp1] at hq
      rw [hq] at ht ⊢
      have h1 := pass_fine _ _ (all_nodup p1) hf (mem_all ha1) ha1
      -- the `user` effect is not selected: it has run before, and nothing that it read has changed
      have quiet : ∀ {q : Page V H}, q.atts[i]? = some a → ∃ l, LateIn O (flush O b el rr q).1 l ∧
          proj i (flush O b el rr q).1.log = proj i q.log ++ l := by
        intro q hq
        obtain ⟨l, h2, h3 | ⟨h3, _⟩⟩ := pass_tag (O := O) (b := b) (f := fun hst => runTag O hst el)
          (sel := fun i a => a.child.any (fun c => c.due || rr i)) q.all q (all_nodup q) hq
        · exact ⟨l, h2, h3⟩
        · cases hc : a.child with
          | none => rw [hc] at h3; cases h3
          | some c =>
            rw [hc] at h3
            have h3 : (c.due || rr i) = true := h3
            rw [hset c ha hc, hrr] at h3; cases h3
      split at h1
      · obtain ⟨h0, herr, h2, h3⟩ := h1
        have h2 : (evalAll O b re p1).1.atts[i]? = _ := h2
        have h3 : proj i (evalAll O b re p1).1.log = _ := h3
        -- the entries that the evaluation adds, and those of the flush
        have hlog : ∃ l', proj i (flush O b el rr (evalAll O b re p1).1).1.log = proj i (evalAll O b re p1).1.log ++ l' := by
          obtain ⟨l, _, h4 | ⟨_, h', h4⟩⟩ := pass_tag (O := O) (b := b) (f := fun hst => runTag O hst el)
            (sel := fun i a => a.child.any (fun c => c.due || rr i)) (evalAll O b re p1).1.all _ (all_nodup _) h2
          · exact ⟨l, h4⟩
          · exact ⟨_, h4⟩
        obtain ⟨l', hl'⟩ := hlog
        rw [hl', h3, hl1, List.append_assoc] at ht
        have ht := List.append_cancel_left ht
        -- the evaluation gave `v`: either it is the first event, or it threw, and then it is not `Fine`
        have hatt : (evalTag O (hostH p1.sc) a h0).att = a := by
          have hsp := evalTag_spec O (hostH p1.sc) a h0
          revert ht herr
          generalize evalTag O (hostH p1.sc) a h0 = t1 at hsp
          intro herr ht
          cases hsp with
          | threw => cases herr
          | same => rfl
          | failed => cases herr
          | changed h w hw =>
            injection ht with h8 _
            rw [← h8] at hv; cases hv
            rw [he] at hw; cases hw
        rw [hatt] at h2
        obtain ⟨l, h5, h6⟩ := quiet h2
        rw [h6] at hl'
        have := List.append_cancel_left hl'
        subst this
        obtain ⟨h7, _⟩ := evalEvs p1 h0 l t ht (noEval h5)
        rw [h7]; exact h5
      · obtain ⟨l, h5, h6⟩ := quiet h1.1
        have h6 : proj i (flush O b el rr (evalAll O b re p1).1).1.log = _ := h6
        rw [h6, h1.2, hl1] at ht
        have := List.append_cancel_left ht
        exact absurd (by rw [this]; simp) (noEval h5)
    · have hq := change_failed (el := el) (rr := rr) hs hu (by rw [← hp1]; exact hf)
      rw [← hp1] at hq
      rw [hq] at ht ⊢
      obtain ⟨l, h2, h3 | ⟨_, h0, h3⟩⟩ := pass_tag (O := O) (b := b) (f := evalTag O) (sel := fun i _ => re i)
        p1.all p1 (all_nodup p1) ha1
      · have h3 : proj i (evalAll O b re p1).1.log = _ := h3
        rw [h3, hl1] at ht
        have := List.append_cancel_left ht
        exact absurd (by rw [this]; simp) (noEval h2)
      · have h3 : proj i (evalAll O b re p1).1.log = _ := h3
        rw [h3, hl1] at ht
        obtain ⟨h7, _⟩ := evalEvs p1 h0 l t (List.append_cancel_left ht) (noEval h2)
        rw [h7]; exact h2

end SvelteRender.Pkg14ElementDirectives07
