/-
  Annex D.6 (SvelteRender), package 13-transitions-10: ApplyAnimation (sec-applyanimation) for the items of
  one update, step 7 of AnimateEachUpdate (sec-animateeachupdate): which calls of the animation function it
  makes, and the document in which each `to` rectangle is measured (animate.run, animate.abort).
-/
import SvelteRender.Pkg13Transitions10Runs

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Pkg13Transitions10

open Lean.Grind
open Motion (Config Timing startTiming Rect)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {P : Prog F} {H : Host F}

/-- A call of the animation function: the clock time, the element, the function, its parameters and
    `{ from, to }`. -/
structure Call (F : Type) where
  time : F
  el : Nat
  fn : Nat
  par : Option Nat
  fromR : Rect F
  toR : Rect F

/-- The calls of the animation function in a log. -/
def calls (l : List (F × Log F)) : List (Call F) :=
  l.filterMap (fun e => match e.2 with
    | .anim _ el f p a b => some ⟨e.1, el, f, p, a, b⟩
    | _ => none)

theorem calls_append (a b : List (F × Log F)) : calls (a ++ b) = calls a ++ calls b := by
  simp only [calls, List.filterMap_append]

theorem calls_none {l : List (F × Log F)} (h : ∀ e ∈ l, e.2.isAnim = false) : calls l = [] := by
  simp only [calls, List.filterMap_eq_nil_iff]
  intro e he
  have := h e he
  revert this
  cases e.2 <;> simp [Log.isAnim]

theorem calls_ext {a b L : List (F × Log F)} (e : b = a ++ L) (h : ∀ e ∈ L, e.2.isAnim = false) :
    calls b = calls a := by
  rw [e, calls_append, calls_none h, List.append_nil]

/-- The start of ApplyAnimation (sec-applyanimation step 1): the run of the record is aborted. -/
def dropAnim (S : St F) (el : Nat) : St F := (abortOpt S (S.anims el)).setAnim el none

theorem dropAnim_inv {S : St F} (i : Inv P S) (el : Nat) : Inv P (dropAnim S el) ∧
    ∀ (r : Nat) (x : Run F), (dropAnim S el).runs[r]? = some x → x.dir = none → x.el = el → x.aborted = true := by
  have key : Inv P (abortOpt S (S.anims el)) ∧ ∀ (r : Nat) (x : Run F),
      (abortOpt S (S.anims el)).runs[r]? = some x → x.dir = none → x.el = el → x.aborted = true := by
    cases ha : S.anims el with
    | none =>
      refine ⟨i, fun r x e d h => ?_⟩
      cases hb : x.aborted with
      | true => rfl
      | false => rw [← h, i.recd r x e d hb] at ha; cases ha
    | some q =>
      refine ⟨inv_abortRun i q, fun r x e d h => ?_⟩
      cases hb : x.aborted with
      | true => rfl
      | false =>
        have hr := (inv_abortRun i q).recd r x e d hb
        have hr : S.anims x.el = some r := hr
        rw [h, ha] at hr; cases hr
        simp only [abortOpt, abortRun, getElem?_setRun] at e
        cases hq : S.runs[q]? with
        | none => rw [hq] at e; cases e
        | some z => rw [hq] at e; simp only [Option.map_some, ite_true, Option.some.injEq] at e; rw [← e] at hb; cases hb
  exact ⟨inv_setAnim_none key.1 el key.2, key.2⟩

/-- The fields that ApplyAnimation does not change. -/
structure Rest (S S' : St F) : Prop where
  now : S'.now = S.now
  env : S'.env = S.env
  order : S'.order = S.order
  items : S'.items = S.items
  next : S'.next = S.next
  inline : S'.inline = S.inline
  saved : S'.saved = S.saved
  user : S'.user = S.user

theorem Rest.refl (S : St F) : Rest S S := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Rest.trans {S S' S'' : St F} (h : Rest S S') (k : Rest S' S'') : Rest S S'' :=
  ⟨k.now.trans h.now, k.env.trans h.env, k.order.trans h.order, k.items.trans h.items, k.next.trans h.next,
    k.inline.trans h.inline, k.saved.trans h.saved, k.user.trans h.user⟩

theorem dropAnim_rest (S : St F) (el : Nat) : Rest S (dropAnim S el) ∧ (dropAnim S el).log = S.log ∧
    Grow S.runs (dropAnim S el).runs ∧ (dropAnim S el).runs.length = S.runs.length := by
  simp only [dropAnim]
  cases S.anims el with
  | none => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Grow.refl _, rfl⟩
  | some q => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, grow_setRun S q _ (fun x _ => later_abort x), by
      simp [abortOpt, abortRun, St.setRun, St.setAnim]⟩

/-- The call of the animation function in ApplyAnimation, and the run that it starts. -/
def launch (D : St F) (el : Nat) (x : Run F) (e : Log F) (L : List (F × Log F)) : St F :=
  { D with runs := D.runs ++ [x], log := D.log ++ ((D.now, e) :: L)
           anims := fun j => if j = el then some D.runs.length else D.anims j }

theorem modify_last (l : List (Run F)) (x : Run F) (f : Run F → Run F) :
    (l ++ [x]).modify l.length f = l ++ [f x] := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_modify]
  by_cases c : i < l.length
  · rw [List.getElem?_append_left c, List.getElem?_append_left c]
    have : l.length ≠ i := by omega
    simp [this]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    by_cases d : i = l.length
    · subst d; simp
    · have : i - l.length ≠ 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero this
      simp [hk]

/-- What ApplyAnimation does when the rectangle has changed: one call with the state, the key and the
    rectangles, and one new run with the configuration that it returned. -/
theorem applyAnim_launch (hP : P.Timed) (S : St F) (m : Nat × Nat × Rect F)
    (hs : m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) = false) :
    ∃ (x : Run F) (L : List (F × Log F)), applyAnim P H S m = launch (dropAnim S m.1) m.1 x
        (.anim (dropAnim S m.1).runs.length m.1 (P.fn (dropAnim S m.1).env)
          (P.par.map (fun g => g (dropAnim S m.1).env m.2.1)) m.2.2
          (H.rect (dom (dropAnim S m.1)) m.1)) L ∧
      x.el = m.1 ∧ x.dir = none ∧ x.req = (dropAnim S m.1).now ∧
      x.cfg = P.anim (P.fn (dropAnim S m.1).env) m.2.2 (H.rect (dom (dropAnim S m.1)) m.1)
        (P.par.map (fun g => g (dropAnim S m.1).env m.2.1)) ∧
      RunOK (dropAnim S m.1).now x ∧ effectOf (dropAnim S m.1).now x = none ∧
      (∀ e ∈ L, e.1 = (dropAnim S m.1).now ∧ ∃ t, e.2 = .tick (dropAnim S m.1).runs.length m.1 t ∧
        ∃ tm, x.tm = some tm ∧ t = tm.progress e.1 ∧ tm.start ≤ e.1) ∧
      x.begun = x.cfg.immediate ∧ (x.cfg.immediate = false → x.aborted = false) ∧
      (x.cfg.immediate = true → x.phase = .fin (startTiming x.cfg 1 0 (dropAnim S m.1).now) (dropAnim S m.1).now ∧
        x.aborted = true ∧
        (x.cfg.tick = true → ((dropAnim S m.1).now, .tick (dropAnim S m.1).runs.length m.1 1) ∈ L)) := by
  have e0 : applyAnim P H S m = (if m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) then dropAnim S m.1 else
      ((request ((dropAnim S m.1).add (.anim (dropAnim S m.1).runs.length m.1 (P.fn (dropAnim S m.1).env)
          (P.par.map (fun g => g (dropAnim S m.1).env m.2.1)) m.2.2
          (H.rect (dom (dropAnim S m.1)) m.1))) m.1 none
        (P.anim (P.fn (dropAnim S m.1).env) m.2.2 (H.rect (dom (dropAnim S m.1)) m.1)
          (P.par.map (fun g => g (dropAnim S m.1).env m.2.1))) true none).1.setAnim m.1
        (some (dropAnim S m.1).runs.length))) := rfl
  rw [e0, hs]
  simp only [Bool.false_eq_true, ite_false]
  generalize dropAnim S m.1 = D
  generalize H.rect (dom D) m.1 = toR
  generalize P.par.map (fun g => g D.env m.2.1) = p
  have hc := hP (P.fn D.env) m.2.2 toR p
  generalize P.anim (P.fn D.env) m.2.2 toR p = c at hc ⊢
  generalize Log.anim D.runs.length m.1 (P.fn D.env) p m.2.2 toR = e
  simp only [request, deactivate]
  cases him : c.immediate with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨⟨m.1, none, true, c, none, D.now, .wait (D.now + c.delay), false, true, false, false⟩, [], rfl,
      rfl, rfl, rfl, rfl, ?_, rfl, by simp, him.symm, fun _ => rfl,
      fun h => by change c.immediate = true at h; rw [him] at h; cases h⟩
    refine ⟨rfl, rfl, rfl, hc.1, hc.2, by change D.now ≤ D.now; grind, fun _ e => (by cases e; rfl),
      fun _ e => (by cases e), fun _ _ e => (by cases e), fun e => (by cases e), fun _ e => (by cases e),
      fun _ _ => rfl⟩
  | true =>
    have him' := him
    simp only [ite_true]
    simp only [Config.immediate, Bool.and_eq_true, beq_iff_eq] at him
    have hx : ({ D.add e with runs := (D.add e).runs ++ [(⟨m.1, none, true, c, none, (D.add e).now,
        .wait ((D.add e).now + c.delay), true, true, false, false⟩ : Run F)] } : St F).runs[(D.add e).runs.length]? =
        some ⟨m.1, none, true, c, none, (D.add e).now, .wait ((D.add e).now + c.delay), true, true, false, false⟩ := by
      simp
    rw [startRun_anim hx rfl rfl rfl rfl]
    simp only [him.1, ite_true]
    have hend : (startTiming c 1 0 D.now).endsAt ≤ D.now := by rw [endsAt_eq, him.1]; grind
    refine ⟨finX (startTiming c 1 0 D.now) D.now ⟨m.1, none, true, c, none, D.now, .wait (D.now + c.delay),
        true, true, false, false⟩,
      if c.tick then [(D.now, .tick D.runs.length m.1 1)] else [], ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
      him'.symm, fun h => (by change c.immediate = false at h; rw [him'] at h; cases h),
      fun _ => ⟨rfl, rfl, fun ht => by change c.tick = true at ht; simp [ht]⟩⟩
    · simp only [finA, St.setRun, St.add, St.setAnim, launch, modify_last]
      cases c.tick <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_assoc,
        List.cons_append, List.nil_append] <;> congr 1 <;> funext j <;> split <;> rfl
    · refine ⟨rfl, rfl, rfl, hc.1, hc.2, by change D.now ≤ D.now; grind, fun _ e => (by cases e), ?_, ?_,
        fun _ => rfl, fun e => (by cases e), fun e => (by cases e)⟩
      · intro t e; cases e; exact ⟨D.now, rfl, by change D.now + c.delay ≤ D.now; rw [him.2]; grind, by grind⟩
      · intro t a e; cases e; exact ⟨rfl, hend, by grind⟩
    · simp [effectOf, finX]
    · intro q hq
      cases ht : c.tick with
      | false => rw [ht] at hq; simp at hq
      | true =>
        rw [ht] at hq
        simp only [ite_true, List.mem_singleton] at hq
        subst hq
        exact ⟨rfl, 1, rfl, _, rfl, by rw [Motion.progress_end _ _ hend]; rfl, by change D.now ≤ D.now; grind⟩

theorem inv_launch {D : St F} (i : Inv P D) {el : Nat} {x : Run F} {f : Nat} {p : Option Nat} {a b : Rect F}
    {L : List (F × Log F)}
    (hd : ∀ (r : Nat) (x : Run F), D.runs[r]? = some x → x.dir = none → x.el = el → x.aborted = true)
    (h1 : x.el = el) (h2 : x.dir = none) (h3 : x.req = D.now) (h4 : x.cfg = P.anim f a b p) (h5 : RunOK D.now x)
    (hs : a.same b = false)
    (hL : ∀ e ∈ L, e.1 = D.now ∧ ∃ t, e.2 = .tick D.runs.length el t ∧
        ∃ tm, x.tm = some tm ∧ t = tm.progress e.1 ∧ tm.start ≤ e.1) :
    Inv P (launch D el x (.anim D.runs.length el f p a b) L) := by
  have g : Grow D.runs (D.runs ++ [x]) := grow_push D.runs x
  have back : ∀ (q : Nat) (y : Run F), (D.runs ++ [x])[q]? = some y →
      D.runs[q]? = some y ∨ (y = x ∧ q = D.runs.length) := by
    intro q y e
    by_cases c : q < D.runs.length
    · rw [List.getElem?_append_left c] at e; exact .inl e
    · have hl := (List.getElem?_eq_some_iff.1 e).1
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      have : q = D.runs.length := by omega
      subst this
      simp only [List.getElem?_concat_length, Option.some.injEq] at e
      exact .inr ⟨e.symm, rfl⟩
  have hx : (D.runs ++ [x])[D.runs.length]? = some x := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q y e d
    rcases back q y e with h | ⟨rfl, _⟩
    · exact i.run q y h d
    · exact h5
  · intro q y p e hp
    rcases back q y e with h | ⟨rfl, _⟩
    · obtain ⟨z, hz, hd⟩ := i.cpT q y p h hp
      obtain ⟨w, hw, m⟩ := g p z hz
      exact ⟨w, hw, by rw [m.dir]; exact hd⟩
    · rw [h5.cp] at hp; cases hp
  · intro e d b q h
    obtain ⟨z, hz, hd⟩ := i.latT e d b q h
    obtain ⟨w, hw, m⟩ := g q z hz
    exact ⟨w, hw, by rw [m.dir]; exact hd⟩
  · intro q y e d ha
    simp only [launch]
    rcases back q y e with h | ⟨rfl, rfl⟩
    · have : y.el ≠ el := fun c => by rw [hd q y h d c] at ha; cases ha
      simp only [this, ite_false]; exact i.recd q y h d ha
    · simp only [h1, ite_true]
  · intro e q h
    simp only [launch] at h
    split at h
    · cases h; rename_i c; exact ⟨x, hx, h2, by rw [h1, c]⟩
    · obtain ⟨z, hz, hd, he⟩ := i.recT e q h
      obtain ⟨w, hw, m⟩ := g q z hz
      exact ⟨w, hw, m.dir.trans hd, m.el.trans he⟩
  · intro T e he
    rcases List.mem_append.1 he with he | he
    · exact (i.log T e he).grow g
    · rcases List.mem_cons.1 he with he | he
      · cases he; exact ⟨x, hx, h2, h1, h4, h3, hs⟩
      · obtain ⟨_, t, h7, h8⟩ := hL _ he
        simp only at h7; subst h7
        exact ⟨x, hx, fun _ => ⟨h1, .inr h8⟩⟩

/-! ## The items of one update -/

/-- The document in which ApplyAnimation measures the last of the elements `els`, when it is performed for
    them one after the other in the state `U`: the runs of their animation records have been aborted. -/
def measured (U : St F) (els : List Nat) : Dom F := dom (els.foldl dropAnim U)

theorem foldl_dropAnim_inv : ∀ (els : List Nat) (S : St F), Inv P S → Inv P (els.foldl dropAnim S)
  | [], _, i => i
  | e :: els, _, i => foldl_dropAnim_inv els _ (dropAnim_inv i e).1

theorem foldl_dropAnim_rest : ∀ (els : List Nat) (S : St F), Rest S (els.foldl dropAnim S)
  | [], S => Rest.refl S
  | e :: els, S => (dropAnim_rest S e).1.trans (foldl_dropAnim_rest els _)

theorem filterMap_filter {α β : Type} (f g : α → Option β) (p : β → Bool) :
    ∀ (l l' : List α), l'.length = l.length → (∀ (i : Nat) (x y : α), l[i]? = some x → l'[i]? = some y →
      g y = (f x).filter p) → l'.filterMap g = (l.filterMap f).filter p
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h, k => by
    have ih := filterMap_filter f g p l l' (by simpa using h) (fun i x y => k (i + 1) x y)
    have h0 := k 0 a b rfl rfl
    rw [List.filterMap_cons, List.filterMap_cons, h0, ih]
    cases f a with
    | none => rfl
    | some z => cases hz : p z <;> simp [Option.filter, hz]

/-- After step 1 of ApplyAnimation no animation of the record applies to the element any more, and all other
    Web Animations stay (animate.abort). -/
theorem dropAnim_effects {S : St F} (i : Inv P S) (el : Nat) : (dom (dropAnim S el)).effects =
    (dom S).effects.filter (fun e => !(e.dir.isNone && e.el == el)) := by
  have hn := (dropAnim_rest S el).1.now
  simp only [dom, hn]
  refine filterMap_filter _ _ _ _ _ (dropAnim_rest S el).2.2.2 ?_
  intro q x y hx hy
  obtain ⟨z, hz, l⟩ := (dropAnim_rest S el).2.2.1 q x hx
  rw [hy] at hz; cases hz
  by_cases c : x.dir = none ∧ x.el = el
  · have := (dropAnim_inv i el).2 q y hy (l.dir.trans c.1) (l.el.trans c.2)
    simp only [effectOf, this, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
    split <;> simp [Option.filter, c.1, c.2]
  · have e : y = x := by
      cases ha : S.anims el with
      | none =>
        have : (dropAnim S el).runs = S.runs := by simp only [dropAnim, ha, abortOpt]; rfl
        rw [this, hx] at hy; cases hy; rfl
      | some r =>
        have hr : (dropAnim S el).runs = (abortRun S r).runs := by simp only [dropAnim, ha, abortOpt]; rfl
        rw [hr, abortRun, getElem?_setRun, hx] at hy
        simp only [Option.map_some, Option.some.injEq] at hy
        by_cases d : r = q
        · subst d
          obtain ⟨w, hw, h1, h2⟩ := i.recT el r ha
          rw [hx] at hw; cases hw; exact absurd ⟨h1, h2⟩ c
        · simp only [d, ite_false] at hy; exact hy.symm
    subst e
    simp only [effectOf]
    split
    · simp only [Option.filter]
      cases hd : y.dir with
      | some d => simp
      | none =>
        have : y.el ≠ el := fun h => c ⟨hd, h⟩
        simp [this]
    · rfl

theorem measured_effects {S : St F} (i : Inv P S) : ∀ (els : List Nat), (measured S els).effects =
    (dom S).effects.filter (fun e => !(e.dir.isNone && els.contains e.el)) := by
  intro els
  simp only [measured]
  induction els generalizing S with
  | nil => exact (List.filter_eq_self.2 (by simp)).symm
  | cons a els ih =>
    rw [List.foldl_cons, ih (dropAnim_inv i a).1, dropAnim_effects i, List.filter_filter]
    congr 1; funext e
    simp only [List.contains_cons]
    cases e.dir.isNone <;> cases (e.el == a) <;> cases els.contains e.el <;> rfl

/-- The calls of the animation function for the items `mv` (element, key and from rectangle), in order. -/
def expected (P : Prog F) (H : Host F) : St F → List (Nat × Nat × Rect F) → List (Call F)
  | _, [] => []
  | D, m :: ms =>
    let D' := dropAnim D m.1
    let toR := H.rect (dom D') m.1
    (if m.2.2.same toR then [] else
      [⟨D.now, m.1, P.fn D.env, P.par.map (fun g => g D.env m.2.1), m.2.2, toR⟩]) ++ expected P H D' ms

/-- `S` is `D` with more runs, whose Web Animations do not exist yet; the records differ only for the
    elements `seen`. -/
structure Sim (S D : St F) (seen : List Nat) : Prop where
  rest : Rest D S
  runs : ∃ X, S.runs = D.runs ++ X ∧ ∀ x ∈ X, effectOf D.now x = none
  anims : ∀ e, e ∉ seen → S.anims e = D.anims e

theorem Sim.dom {S D : St F} {seen : List Nat} (h : Sim S D seen) : dom S = dom D := by
  obtain ⟨X, hX, hn⟩ := h.runs
  have h0 : X.filterMap (effectOf D.now) = [] := List.filterMap_eq_nil_iff.2 hn
  simp only [Pkg13Transitions10.dom, h.rest.now, h.rest.items, h.rest.order, h.rest.inline, hX,
    List.filterMap_append, h0, List.append_nil]

theorem modify_append_lt (a b : List (Run F)) (q : Nat) (f : Run F → Run F) (h : q < a.length) :
    (a ++ b).modify q f = a.modify q f ++ b := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_modify]
  by_cases c : i < a.length
  · rw [List.getElem?_append_left c, List.getElem?_append_left (by simpa using c), List.getElem?_modify]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
    have : q ≠ i := by omega
    simp [this]

theorem Sim.drop {S D : St F} {seen : List Nat} (h : Sim S D seen) (i : Inv P D) (el : Nat) (n : el ∉ seen) :
    Sim (dropAnim S el) (dropAnim D el) seen := by
  have ha := h.anims el n
  obtain ⟨X, hX, hn⟩ := h.runs
  refine ⟨?_, ⟨X, ?_, by rw [(dropAnim_rest D el).1.now]; exact hn⟩, ?_⟩
  · have a := (dropAnim_rest S el).1
    have b := (dropAnim_rest D el).1
    have r := h.rest
    exact ⟨by rw [a.now, b.now, r.now], by rw [a.env, b.env, r.env], by rw [a.order, b.order, r.order],
      by rw [a.items, b.items, r.items], by rw [a.next, b.next, r.next], by rw [a.inline, b.inline, r.inline],
      by rw [a.saved, b.saved, r.saved], by rw [a.user, b.user, r.user]⟩
  · simp only [dropAnim, ha]
    cases hd : D.anims el with
    | none => exact hX
    | some q =>
      obtain ⟨y, hy, _⟩ := i.recT el q hd
      simp only [abortOpt, abortRun, St.setRun, St.setAnim, hX]
      exact modify_append_lt _ _ _ _ (List.getElem?_eq_some_iff.1 hy).1
  · intro e he
    simp only [dropAnim, St.setAnim]
    split
    · rfl
    · rw [ha]
      cases D.anims el <;> exact h.anims e he

theorem applyAnim_same (S : St F) (m : Nat × Nat × Rect F)
    (hs : m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) = true) : applyAnim P H S m = dropAnim S m.1 := by
  have e0 : applyAnim P H S m = (if m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) then dropAnim S m.1 else
      ((request ((dropAnim S m.1).add (.anim (dropAnim S m.1).runs.length m.1 (P.fn (dropAnim S m.1).env)
          (P.par.map (fun g => g (dropAnim S m.1).env m.2.1)) m.2.2
          (H.rect (dom (dropAnim S m.1)) m.1))) m.1 none
        (P.anim (P.fn (dropAnim S m.1).env) m.2.2 (H.rect (dom (dropAnim S m.1)) m.1)
          (P.par.map (fun g => g (dropAnim S m.1).env m.2.1))) true none).1.setAnim m.1
        (some (dropAnim S m.1).runs.length))) := rfl
  rw [e0, hs]; rfl

/-- **ApplyAnimation for the items of an update** (sec-animateeachupdate step 7): the calls of the animation
    function are exactly the expected ones, in order; the run that an element had is aborted; and the
    invariant holds. -/
theorem fold_apply (hP : P.Timed) : ∀ (mv : List (Nat × Nat × Rect F)) (S D : St F) (seen : List Nat),
    Inv P S → Inv P D → Sim S D seen → (mv.map (·.1)).Nodup → (∀ m ∈ mv, m.1 ∉ seen) →
    Inv P (mv.foldl (applyAnim P H) S) ∧ Rest S (mv.foldl (applyAnim P H) S) ∧
    Grow S.runs (mv.foldl (applyAnim P H) S).runs ∧
    calls (mv.foldl (applyAnim P H) S).log = calls S.log ++ expected P H D mv ∧
    ∀ m ∈ mv, ∀ (r : Nat) (x : Run F), S.runs[r]? = some x → x.dir = none → x.el = m.1 →
      ∃ y : Run F, (mv.foldl (applyAnim P H) S).runs[r]? = some y ∧ y.aborted = true
  | [], S, D, _, i, _, _, _, _ => ⟨i, Rest.refl S, Grow.refl _, by simp [expected], by simp⟩
  | m :: ms, S, D, seen, i, j, h, nd, hn => by
    rw [List.map_cons, List.nodup_cons] at nd
    have s1 := h.drop j m.1 (hn m (List.mem_cons_self ..))
    obtain ⟨i1, a1⟩ := dropAnim_inv i m.1
    have j1 := (dropAnim_inv j m.1).1
    obtain ⟨r1, l1, g1, _⟩ := dropAnim_rest S m.1
    have rD := (dropAnim_rest D m.1).1
    have hdom := s1.dom
    have hnow : (dropAnim S m.1).now = D.now := by rw [s1.rest.now, rD.now]
    have henv : (dropAnim S m.1).env = D.env := by rw [s1.rest.env, rD.env]
    have hn' : ∀ k ∈ ms, k.1 ∉ m.1 :: seen := fun k hk hc => by
      rcases List.mem_cons.1 hc with c | c
      · exact nd.1 (c ▸ List.mem_map_of_mem hk)
      · exact hn k (List.mem_cons_of_mem _ hk) c
    have step : Inv P (applyAnim P H S m) ∧ Rest S (applyAnim P H S m) ∧
        Grow (dropAnim S m.1).runs (applyAnim P H S m).runs ∧ Sim (applyAnim P H S m) (dropAnim D m.1) (m.1 :: seen) ∧
        calls (applyAnim P H S m).log = calls S.log ++ (if m.2.2.same (H.rect (dom (dropAnim D m.1)) m.1) then [] else
          [⟨D.now, m.1, P.fn D.env, P.par.map (fun g => g D.env m.2.1), m.2.2,
            H.rect (dom (dropAnim D m.1)) m.1⟩]) := by
      cases hs : m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) with
      | true =>
        rw [applyAnim_same S m hs]
        rw [hdom] at hs
        exact ⟨i1, r1, Grow.refl _, ⟨s1.rest, s1.runs, fun e he => s1.anims e (fun c => he (List.mem_cons_of_mem _ c))⟩,
          by simp [hs, l1]⟩
      | false =>
        obtain ⟨x, L, e, h1, h2, h3, h4, h5, h6, h7, _⟩ := applyAnim_launch hP S m hs
        rw [e]
        rw [hdom] at hs
        refine ⟨inv_launch i1 a1 h1 h2 h3 h4 h5 (by rw [hdom]; exact hs) h7,
          ⟨r1.now, r1.env, r1.order, r1.items, r1.next, r1.inline, r1.saved, r1.user⟩, grow_push _ x, ?_, ?_⟩
        · obtain ⟨X, hX, hnX⟩ := s1.runs
          have q := s1.rest
          refine ⟨⟨q.now, q.env, q.order, q.items, q.next, q.inline, q.saved, q.user⟩,
            ⟨X ++ [x], by simp only [launch, hX, List.append_assoc], ?_⟩, ?_⟩
          · intro y hy
            rcases List.mem_append.1 hy with hy | hy
            · exact hnX y hy
            · simp only [List.mem_singleton] at hy; subst hy; rw [← q.now]; exact h6
          · intro k hk
            have h8 : k ≠ m.1 := fun c => hk (c ▸ List.mem_cons_self ..)
            simp only [launch, h8, ite_false]; exact s1.anims k (fun c => hk (List.mem_cons_of_mem _ c))
        · simp only [launch, calls_append, l1, hs, Bool.false_eq_true, ite_false]
          congr 1
          have nL : calls L = [] := calls_none (fun e he => by
            obtain ⟨_, t, h, _⟩ := h7 e he; rw [h]; rfl)
          have : calls (((dropAnim S m.1).now, Log.anim (dropAnim S m.1).runs.length m.1
              (P.fn (dropAnim S m.1).env) (P.par.map fun g => g (dropAnim S m.1).env m.2.1) m.2.2
              (H.rect (dom (dropAnim S m.1)) m.1)) :: L) =
              ⟨(dropAnim S m.1).now, m.1, P.fn (dropAnim S m.1).env,
                P.par.map fun g => g (dropAnim S m.1).env m.2.1, m.2.2,
                H.rect (dom (dropAnim S m.1)) m.1⟩ :: calls L := rfl
          rw [this, nL, hdom, hnow, henv]
    obtain ⟨i2, r2, g2, s2, c2⟩ := step
    obtain ⟨i3, r3, g3, c3, a3⟩ := fold_apply hP ms _ _ _ i2 j1 s2 nd.2 hn'
    rw [List.foldl_cons]
    refine ⟨i3, r2.trans r3, g1.trans (g2.trans g3), ?_, ?_⟩
    · rw [c3, c2, List.append_assoc]; rfl
    · intro k hk r x hx hd he
      obtain ⟨y, hy, ly⟩ := (g1.trans g2) r x hx
      rcases List.mem_cons.1 hk with rfl | hk
      · obtain ⟨y1, hy1, ly1⟩ := g1 r x hx
        have ab := a1 r y1 hy1 (ly1.dir.trans hd) (ly1.el.trans he)
        obtain ⟨z, hz, lz⟩ := (g2.trans g3) r y1 hy1
        exact ⟨z, hz, lz.ab ab⟩
      · exact a3 k hk r y hy (ly.dir.trans hd) (ly.el.trans he)

/-- ApplyAnimation keeps the invariant. -/
theorem inv_applyAnim (hP : P.Timed) {S : St F} (i : Inv P S) (m : Nat × Nat × Rect F) :
    Inv P (applyAnim P H S m) := by
  obtain ⟨i1, a1⟩ := dropAnim_inv i m.1
  cases hs : m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) with
  | true => rw [applyAnim_same S m hs]; exact i1
  | false =>
    obtain ⟨x, L, e, h1, h2, h3, h4, h5, _, h7, _⟩ := applyAnim_launch hP S m hs
    rw [e]; exact inv_launch i1 a1 h1 h2 h3 h4 h5 hs h7

/-- ApplyAnimation does not change the animations of other elements. -/
theorem applyAnim_other (hP : P.Timed) {S : St F} (i : Inv P S) (m : Nat × Nat × Rect F) {r : Nat} {x : Run F}
    (hx : S.runs[r]? = some x) (n : x.el ≠ m.1) : (applyAnim P H S m).runs[r]? = some x := by
  have hd : (dropAnim S m.1).runs[r]? = some x := by
    simp only [dropAnim]
    cases ha : S.anims m.1 with
    | none => exact hx
    | some q =>
      obtain ⟨y, hy, _, he⟩ := i.recT m.1 q ha
      have : q ≠ r := fun c => by subst c; rw [hx] at hy; cases hy; exact n he
      change (S.setRun q _).runs[r]? = _
      rw [getElem?_setRun, hx]; simp [this]
  cases hs : m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) with
  | true => rw [applyAnim_same S m hs]; exact hd
  | false =>
    obtain ⟨y, L, e, _⟩ := applyAnim_launch hP S m hs
    rw [e]
    change ((dropAnim S m.1).runs ++ [y])[r]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1]; exact hd

theorem fold_other (hP : P.Timed) : ∀ (mv : List (Nat × Nat × Rect F)) {S : St F}, Inv P S → ∀ {r : Nat}
    {x : Run F}, S.runs[r]? = some x → x.el ∉ mv.map (·.1) →
    (mv.foldl (applyAnim P H) S).runs[r]? = some x
  | [], _, _, _, _, h, _ => h
  | m :: ms, S, i, r, x, h, n => by
    simp only [List.map_cons, List.mem_cons] at n
    rw [List.foldl_cons]
    exact fold_other hP ms (inv_applyAnim hP i m)
      (applyAnim_other hP i m h (fun c => n (.inl c))) (fun c => n (.inr c))

/-- Each new call of the animation function has its run, whose task has not run yet unless the run has
    neither a delay nor a duration. -/
theorem fold_new (hP : P.Timed) : ∀ (mv : List (Nat × Nat × Rect F)) {S : St F}, Inv P S →
    (mv.map (·.1)).Nodup → ∀ (T : F) (r el f : Nat) (p : Option Nat) (a b : Rect F),
    (T, .anim r el f p a b) ∈ (mv.foldl (applyAnim P H) S).log → (T, .anim r el f p a b) ∈ S.log ∨
      ∃ x : Run F, (mv.foldl (applyAnim P H) S).runs[r]? = some x ∧ x.dir = none ∧ x.el = el ∧
        x.cfg = P.anim f a b p ∧ (x.cfg.immediate = false → x.begun = false ∧ x.aborted = false)
  | [], _, _, _, _, _, _, _, _, _, _, h => .inl h
  | m :: ms, S, i, nd, T, r, el, f, p, a, b, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.foldl_cons] at h ⊢
    rcases fold_new hP ms (inv_applyAnim hP i m) nd.2 T r el f p a b h with h | h
    · have hl := (dropAnim_rest S m.1).2.1
      cases hs : m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) with
      | true => rw [applyAnim_same S m hs, hl] at h; exact .inl h
      | false =>
        obtain ⟨x, L, e, h1, h2, h3, h4, h5, _, h7, h8, h9⟩ := applyAnim_launch hP S m hs
        have h' := h
        rw [e] at h'
        simp only [launch, hl, List.mem_append, List.mem_cons] at h'
        rcases h' with h' | h' | h'
        · exact .inl h'
        · cases h'
          have hx : (applyAnim P H S m).runs[(dropAnim S m.1).runs.length]? = some x := by
            rw [e]; simp [launch]
          exact .inr ⟨x, fold_other hP ms (inv_applyAnim hP i m) hx (by rw [h1]; exact nd.1), h2, h1, h4,
            fun him => ⟨by rw [h8]; exact him, h9.1 him⟩⟩
        · obtain ⟨_, t, ht, _⟩ := h7 _ h'
          cases ht
    · exact .inr h

/-- The expected calls, for each item: its `to` rectangle is measured when the animations of the items up to
    it have been aborted. -/
theorem mem_expected (c : Call F) : ∀ (mv : List (Nat × Nat × Rect F)) (D : St F), c ∈ expected P H D mv ↔
    ∃ a m b, mv = a ++ m :: b ∧ m.2.2.same (H.rect (measured D (a.map (·.1) ++ [m.1])) m.1) = false ∧
      c = ⟨D.now, m.1, P.fn D.env, P.par.map (fun g => g D.env m.2.1), m.2.2,
        H.rect (measured D (a.map (·.1) ++ [m.1])) m.1⟩
  | [], D => by simp [expected]
  | m :: ms, D => by
    have hr := (dropAnim_rest D m.1).1
    simp only [expected, List.mem_append, mem_expected c ms, hr.now, hr.env]
    constructor
    · rintro (h | ⟨a, n, b, rfl, h1, h2⟩)
      · cases hs : m.2.2.same (H.rect (dom (dropAnim D m.1)) m.1) with
        | true => rw [hs] at h; simp at h
        | false =>
          rw [hs] at h
          simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at h
          exact ⟨[], m, ms, rfl, hs, h⟩
      · exact ⟨m :: a, n, b, rfl, h1, h2⟩
    · rintro ⟨a, n, b, e, h1, h2⟩
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have h1' : m.2.2.same (H.rect (dom (dropAnim D m.1)) m.1) = false := h1
        left; rw [h1']; simp only [Bool.false_eq_true, ite_false, List.mem_singleton]; exact h2
      | cons m' a =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact .inr ⟨a, n, b, rfl, h1, h2⟩

theorem expected_sublist : ∀ (mv : List (Nat × Nat × Rect F)) (D : St F),
    ((expected P H D mv).map (·.el)).Sublist (mv.map (·.1))
  | [], _ => by simp [expected]
  | m :: ms, D => by
    simp only [expected, List.map_append, List.map_cons]
    split
    · exact (expected_sublist ms _).cons _
    · exact (expected_sublist ms _).cons_cons _

end Pkg13Transitions10
end SvelteRender
