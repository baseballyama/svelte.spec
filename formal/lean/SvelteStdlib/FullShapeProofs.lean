/-
  Annex D (SvelteStdlib, area "full"): the theorems on `Spring` and `Tween` with values of any type
  (SvelteStdlib/FullShape.lean).
-/
import SvelteStdlib.FullShape
import SvelteStdlib.FullInterpProofs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullShape

open Lean.Grind Motion FullInterp FullInterp.JV

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

theorem map_ok {α β : Type} (x : Except Fail α) (f : α → β) (b : β) (h : x.map f = .ok b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => simp [Except.map] at h
  | ok a => simp only [Except.map, Except.ok.injEq] at h; exact ⟨a, rfl, h⟩

theorem leaf_settle (ctx : SCtx F) (last cur tgt : JV F) (v : JV F)
    (h : leaf ctx last cur tgt = .ok (v, true)) : v = tgt := by
  unfold leaf at h
  split at h
  all_goals try (simp at h; done)
  all_goals
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [h2, ite_true] at h1; exact h1.symm
    · simp at h

mutual
/-- lib.motion.spring.settle and lib.motion.spring.compound: a step in which every component
    settles returns the target, at any depth, with the array elements and object properties that
    the current value does not have, and without those that the target does not have. -/
theorem stepV_settle (ctx : SCtx F) (last cur tgt : JV F) (v : JV F)
    (h : stepV ctx last cur tgt = .ok (v, true)) : v = tgt := by
  match tgt, h with
  | .arr bs, h =>
    simp only [stepV] at h
    split at h
    · obtain ⟨⟨r1, r2⟩, hr, he⟩ := map_ok _ _ _ h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [stepArr_settle ctx last _ 0 bs r1 hr]
    · exact leaf_settle _ _ _ _ _ h
  | .obj kvs, h =>
    simp only [stepV] at h
    split at h
    · obtain ⟨⟨r1, r2⟩, hr, he⟩ := map_ok _ _ _ h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [stepObj_settle ctx last _ kvs r1 hr]
    · exact leaf_settle _ _ _ _ _ h
  | .undef, h | .null, h | .nan, h | .num _, h | .date _, h | .str _, h | .bool _, h =>
    simp only [stepV] at h
    exact leaf_settle _ _ _ _ _ h
termination_by sizeOf tgt
theorem stepArr_settle (ctx : SCtx F) (last cur : JV F) (i : Nat) (bs vs : List (JV F))
    (h : stepArr ctx last cur i bs = .ok (vs, true)) : vs = bs := by
  match bs, h with
  | [], h => simp [stepArr] at h; exact h
  | b :: bs, h =>
    simp only [stepArr] at h
    split at h
    · obtain ⟨⟨r1, r2⟩, hr, he⟩ := map_ok _ _ _ h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [stepArr_settle ctx last cur (i + 1) bs r1 hr]
    · rename_i c _
      split at h
      · simp at h
      · rename_i v hv
        obtain ⟨⟨r1, r2⟩, hr, he⟩ := map_ok _ _ _ h
        obtain ⟨v1, v2⟩ := v
        simp only [Prod.mk.injEq, Bool.and_eq_true] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        rw [stepArr_settle ctx last cur (i + 1) bs r1 hr, stepV_settle ctx _ c b v1 hv]
termination_by sizeOf bs
theorem stepObj_settle (ctx : SCtx F) (last cur : JV F) (kvs vs : List (String × JV F))
    (h : stepObj ctx last cur kvs = .ok (vs, true)) : vs = kvs := by
  match kvs, h with
  | [], h => simp [stepObj] at h; exact h
  | (k, b) :: kvs, h =>
    simp only [stepObj] at h
    split at h
    · obtain ⟨⟨r1, r2⟩, hr, he⟩ := map_ok _ _ _ h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [stepObj_settle ctx last cur kvs r1 hr]
    · rename_i c _
      split at h
      · simp at h
      · rename_i v hv
        obtain ⟨⟨r1, r2⟩, hr, he⟩ := map_ok _ _ _ h
        obtain ⟨v1, v2⟩ := v
        simp only [Prod.mk.injEq, Bool.and_eq_true] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        rw [stepObj_settle ctx last cur kvs r1 hr, stepV_settle ctx _ c b v1 hv]
termination_by sizeOf kvs
end

/-- lib.motion.spring.shape and lib.motion.spring.compound for arrays: after a step, the value has
    as many elements as the target; an element that the current value does not have is the element
    of the target, and any other element is the step of that element, from the element of the
    value before the last frame (from the current one, when that value did not have it). -/
theorem stepArr_get (ctx : SCtx F) (last cur : JV F) (i : Nat) (bs : List (JV F)) (r : List (JV F) × Bool)
    (h : stepArr ctx last cur i bs = .ok r) :
    r.1.length = bs.length ∧ ∀ j b, bs[j]? = some b →
      (idx? cur (i + j) = none → r.1[j]? = some b) ∧
      (∀ c, idx? cur (i + j) = some c → ∃ v, stepV ctx ((idx? last (i + j)).getD c) c b = .ok v ∧
        r.1[j]? = some v.1 ∧ (r.2 = true → v.2 = true)) := by
  induction bs generalizing i r with
  | nil => simp [stepArr] at h; subst h; simp
  | cons b bs ih =>
    have key : ∃ (v : JV F) (s : Bool) (r' : List (JV F) × Bool), stepArr ctx last cur (i + 1) bs = .ok r' ∧
        r = (v :: r'.1, s && r'.2) ∧ (idx? cur i = none → v = b) ∧
        (∀ c, idx? cur i = some c → stepV ctx ((idx? last i).getD c) c b = .ok (v, s)) := by
      simp only [stepArr] at h
      split at h
      · rename_i hc
        obtain ⟨r', hr, he⟩ := map_ok _ _ _ h
        exact ⟨b, true, r', hr, by simp [← he], fun _ => rfl, fun c h' => by simp [hc] at h'⟩
      · rename_i c hc
        split at h
        · simp at h
        · rename_i v hv
          obtain ⟨r', hr, he⟩ := map_ok _ _ _ h
          exact ⟨v.1, v.2, r', hr, he.symm, fun h' => by simp [hc] at h', fun c' h' => by
            rw [hc] at h'; cases h'; exact hv⟩
    obtain ⟨v, s, r', hr, rfl, h1, h2⟩ := key
    obtain ⟨hl, hg⟩ := ih (i + 1) r' hr
    refine ⟨by simp [hl], fun j b' hj => ?_⟩
    cases j with
    | zero =>
      simp at hj; subst hj
      exact ⟨fun hn => by simp [h1 hn], fun c hc => ⟨(v, s), h2 c hc, rfl, fun hs => by simp at hs; exact hs.1⟩⟩
    | succ j =>
      have := hg j b' (by simpa using hj)
      rw [show i + (j + 1) = i + 1 + j by omega]
      refine ⟨fun hn => by simpa using this.1 hn, fun c hc => ?_⟩
      obtain ⟨w, a, b, c⟩ := this.2 c hc
      exact ⟨w, a, by simpa using b, fun hs => c (by simp at hs; exact hs.2)⟩

theorem stepObj_get (ctx : SCtx F) (last cur : JV F) (kvs : List (String × JV F)) (r : List (String × JV F) × Bool)
    (h : stepObj ctx last cur kvs = .ok r) :
    r.1.map Prod.fst = kvs.map Prod.fst ∧ ∀ (j : Nat) (k : String) (b : JV F), kvs[j]? = some (k, b) →
      (key? cur k = none → r.1[j]? = some (k, b)) ∧
      (∀ c, key? cur k = some c → ∃ v, stepV ctx ((key? last k).getD c) c b = .ok v ∧
        r.1[j]? = some (k, v.1) ∧ (r.2 = true → v.2 = true)) := by
  induction kvs generalizing r with
  | nil => simp [stepObj] at h; subst h; simp
  | cons p kvs ih =>
    obtain ⟨k, b⟩ := p
    have key : ∃ (v : JV F) (s : Bool) (r' : List (String × JV F) × Bool), stepObj ctx last cur kvs = .ok r' ∧
        r = ((k, v) :: r'.1, s && r'.2) ∧ (key? cur k = none → v = b) ∧
        (∀ c, key? cur k = some c → stepV ctx ((key? last k).getD c) c b = .ok (v, s)) := by
      simp only [stepObj] at h
      split at h
      · rename_i hc
        obtain ⟨r', hr, he⟩ := map_ok _ _ _ h
        exact ⟨b, true, r', hr, by simp [← he], fun _ => rfl, fun c h' => by simp [hc] at h'⟩
      · rename_i c hc
        split at h
        · simp at h
        · rename_i v hv
          obtain ⟨r', hr, he⟩ := map_ok _ _ _ h
          exact ⟨v.1, v.2, r', hr, he.symm, fun h' => by simp [hc] at h', fun c' h' => by
            rw [hc] at h'; cases h'; exact hv⟩
    obtain ⟨v, s, r', hr, rfl, h1, h2⟩ := key
    obtain ⟨hl, hg⟩ := ih r' hr
    refine ⟨by simp [hl], fun j k' b' hj => ?_⟩
    cases j with
    | zero =>
      simp at hj; obtain ⟨rfl, rfl⟩ := hj
      exact ⟨fun hn => by simp [h1 hn], fun c hc => ⟨(v, s), h2 c hc, rfl, fun hs => by simp at hs; exact hs.1⟩⟩
    | succ j =>
      have := hg j k' b' (by simpa using hj)
      refine ⟨fun hn => by simpa using this.1 hn, fun c hc => ?_⟩
      obtain ⟨w, a, b, c⟩ := this.2 c hc
      exact ⟨w, a, by simpa using b, fun hs => c (by simp at hs; exact hs.2)⟩

/-- lib.motion.spring.shape for a frame of a moving `Spring` whose current value and target are
    arrays: `current` becomes an array with as many elements as the target, in which an element that
    it did not have is the target element, and the others are the steps of SpringStep with the
    context of the frame. -/
theorem vframe_arr (σ : VSt F) (now : F) (cs bs : List (JV F)) (hc : σ.cur = .arr cs) (ht : σ.tgt = .arr bs)
    (hm : σ.task = true) (σ' : VSt F) (h : vframe σ now = .ok σ') :
    ∃ vs, σ'.cur = .arr vs ∧ vs.length = bs.length ∧ ∀ (i : Nat) (b : JV F), bs[i]? = some b →
      (cs[i]? = none → vs[i]? = some b) ∧
      (∀ c, cs[i]? = some c → ∃ v, stepV (vctx σ now) ((idx? (σ.last.getD σ.cur) i).getD c) c b = .ok v ∧
        vs[i]? = some v.1) := by
  simp only [vframe, hm, Bool.not_true, Bool.false_eq_true, ite_false] at h
  obtain ⟨r, hr, rfl⟩ := map_ok _ _ _ h
  rw [hc, ht] at hr
  simp only [stepV] at hr
  obtain ⟨q, hq, rfl⟩ := map_ok _ _ _ hr
  obtain ⟨hl, hg⟩ := stepArr_get _ _ _ 0 bs q hq
  refine ⟨q.1, rfl, hl, fun i b hb => ?_⟩
  have := hg i b hb
  simp only [idx?, Nat.zero_add] at this
  refine ⟨this.1, fun c hc' => ?_⟩
  obtain ⟨v, h1, h2, _⟩ := this.2 c hc'
  exact ⟨v, by rw [hc]; simpa [idx?] using h1, h2⟩

/-- lib.motion.spring.shape for a frame of a moving `Spring` whose current value and target are
    plain objects: `current` becomes an object with the keys of the target, in order, in which a
    property that it did not have is the target property, and the others are the steps of SpringStep
    with the context of the frame. -/
theorem vframe_obj (σ : VSt F) (now : F) (cs kvs : List (String × JV F)) (hc : σ.cur = .obj cs) (ht : σ.tgt = .obj kvs)
    (hm : σ.task = true) (σ' : VSt F) (h : vframe σ now = .ok σ') :
    ∃ vs, σ'.cur = .obj vs ∧ vs.map Prod.fst = kvs.map Prod.fst ∧
      ∀ (i : Nat) (k : String) (b : JV F), kvs[i]? = some (k, b) →
        (key? σ.cur k = none → vs[i]? = some (k, b)) ∧
        (∀ c, key? σ.cur k = some c → ∃ v, stepV (vctx σ now) ((key? (σ.last.getD σ.cur) k).getD c) c b = .ok v ∧
          vs[i]? = some (k, v.1)) := by
  simp only [vframe, hm, Bool.not_true, Bool.false_eq_true, ite_false] at h
  obtain ⟨r, hr, rfl⟩ := map_ok _ _ _ h
  rw [ht] at hr
  rw [hc] at hr ⊢
  simp only [stepV] at hr
  obtain ⟨q, hq, rfl⟩ := map_ok _ _ _ hr
  obtain ⟨hl, hg⟩ := stepObj_get _ _ _ kvs q hq
  refine ⟨q.1, rfl, hl, fun i k b hb => ?_⟩
  have := hg i k b hb
  refine ⟨this.1, fun c hc' => ?_⟩
  obtain ⟨v, h1, h2, _⟩ := this.2 c hc'
  exact ⟨v, h1, h2⟩

/-- lib.motion.spring.settle for values of any type: when a frame ends the animation, `current` has
    the value of the target, whatever the shape of the value before. -/
theorem vframe_settle (σ : VSt F) (now : F) (hm : σ.task = true) (σ' : VSt F)
    (h : vframe σ now = .ok σ') (hs : σ'.task = false) : σ'.cur = σ.tgt := by
  simp only [vframe, hm, Bool.not_true, Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨v, s⟩, hr, rfl⟩ := map_ok _ _ _ h
  simp only [Bool.not_eq_false'] at hs
  subst hs
  exact stepV_settle _ _ _ _ _ hr

/-- lib.motion.spring.invalid-type: a frame of a moving `Spring` whose current value is a String or
    a Boolean throws an Error. -/
theorem vframe_invalid (σ : VSt F) (now : F) (hm : σ.task = true)
    (hc : (∃ s, σ.cur = .str s) ∨ ∃ b, σ.cur = .bool b) : vframe σ now = .error .throws := by
  have key : ∀ (ctx : SCtx F) (last : JV F), stepV ctx last σ.cur σ.tgt = .error .throws := by
    intro ctx last
    rcases hc with ⟨s, hc⟩ | ⟨b, hc⟩ <;> rw [hc] <;> cases σ.tgt <;> simp [stepV, leaf]
  simp [vframe, hm, key, Except.map]

/-- lib.motion.spring.undefined-current: when `current` is `undefined`, `set` behaves as an instant
    set, whatever its options. -/
theorem vset_undefined (σ : VSt F) (now : F) (v : JV F) (i : Bool) (mo : Option F) (hc : σ.cur = .undef) :
    vset σ now v i mo = vset σ now v true mo := by
  simp [vset, hc]

/-- On numbers, the class with values of any type is the class of SvelteStdlib/FullSpring.lean
    (sec-springupdate, sec-springframe), so its theorems (the momentum and the convergence) hold for
    numbers here. -/
theorem embed_step (σ : FullSpring.St F) (now v : F) (i : Bool) (mo : Option F) :
    vset (embed σ) now (.num v) i mo = embed (FullSpring.set σ now v i mo) ∧
      vframe (embed σ) now = .ok (embed (FullSpring.frame σ now)) := by
  constructor
  · cases i
    · cases mo <;> cases h : σ.task <;> simp [vset, embed, FullSpring.set, h]
    · simp [vset, embed, FullSpring.set]
  · cases h : σ.task
    · simp [vframe, embed, FullSpring.frame, h]
    · have hl : numOf (((σ.last.map JV.num).getD (.num σ.cur)) : JV F) = some (σ.last.getD σ.cur) := by
        cases σ.last <;> rfl
      simp only [vframe, embed, FullSpring.frame, h, Bool.not_true, Bool.false_eq_true, ite_false, stepV, leaf, hl]
      simp only [numOf, Except.map, vctx, Option.map_some, Except.ok.injEq, VSt.mk.injEq, true_and, and_true]
      generalize ha : springStep (F := F) _ _ _ _ = r
      by_cases hs : r.2 = true
      · have h1 : r.1 = σ.tgt := by rw [← ha]; exact spring_settle _ _ _ _ (by rw [ha]; exact hs)
        rw [ite_eq_left hs, h1]
      · simp only [hs, Bool.false_eq_true, ite_false]

/-! ### Tween -/

/-- lib.motion.tween.nullish-current: when `current` is `undefined` or `null` and no `interpolate`
    option is in effect, `set` behaves as for a duration of 0: `current` and `target` are the
    value at once, every movement stops, and no later frame changes `current` or throws. -/
theorem tset_nullish (σ : TV F) (now : F) (v : JV F) (delay dur : F) (ease : F → F) (ts : List F)
    (hc : isNullish σ.cur = true) :
    tset σ now v delay dur ease none = tset σ now v delay 0 ease none ∧
      (tset σ now v delay dur ease none).cur = v ∧ (tset σ now v delay dur ease none).tgt = v ∧
      tframes (tset σ now v delay dur ease none) ts = some (tset σ now v delay dur ease none) := by
  have e : tset σ now v delay dur ease none = ⟨v, v, []⟩ := by simp [tset, hc]
  refine ⟨by simp [tset, hc], by rw [e], by rw [e], ?_⟩
  rw [e]
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [tframes, tframe, trunTasks] using ih

/-- lib.motion.tween.set-target: with a duration that is not 0, `set` changes `target` and not
    `current`, unless `current` is `undefined` or `null` and no `interpolate` option is in effect. -/
theorem tset_target (σ : TV F) (now : F) (v : JV F) (delay dur : F) (ease : F → F) (ip : Option (Interp F))
    (hd : dur ≠ 0) (hn : isNullish σ.cur = false ∨ ip.isSome = true) :
    (tset σ now v delay dur ease ip).tgt = v ∧ (tset σ now v delay dur ease ip).cur = σ.cur := by
  have : ¬ (dur = 0 ∨ (isNullish σ.cur = true ∧ ip.isNone = true)) := by
    rintro (h | ⟨h1, h2⟩)
    · exact hd h
    · rcases hn with hn | hn
      · simp [hn] at h1
      · cases ip <;> simp_all
  simp only [tset, this, ite_false, and_self]

/-- lib.motion.tween.nullish-current, second sentence, with lib.motion.tween.interpolate-option:
    with an `interpolate` option the movement runs as usual from a current value that is
    `undefined` or `null` (or any other): the first frame from the start time to its end calls the
    option with that value and the target, and `current` is the value of the returned function at
    the eased time fraction. -/
theorem tset_custom (v0 v : JV F) (now delay dur : F) (ease : F → F) (ip : Interp F) (g : F → JV F)
    (t : F) (hd : dur ≠ 0) (hg : ip v0 v = some g) (h1 : now + delay ≤ t) (h2 : t - (now + delay) ≤ dur) :
    (tframe (tset (tinit v0) now v delay dur ease (some ip)) t).map TV.cur =
      some (g (ease ((t - (now + delay)) / dur))) := by
  have n1 : ¬ t < now + delay := by grind
  have n2 : ¬ dur < t - (now + delay) := by grind
  simp [tset, tinit, hd, tframe, trunTasks, trunTask, n1, n2, hg]

end FullShape
end SvelteStdlib
