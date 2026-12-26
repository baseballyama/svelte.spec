/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: what a run of the machine does: it makes only the
  changes of `Step` (`run_steps`), so that the invariant holds after it, and its result does not depend on the bound of the depth.
-/
import SvelteStdlib.Pkg20StdlibReactivity09Keep

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)
open Pkg20StdlibReactivity08.Objects (toBool)
open Store (upd)

variable {H : Nat → List Val → List Ev → Code} {b n k : Nat} {w w' : World} {r : Res}

theorem andThen_some {x : Out} {f : Val → World → Out} (h : x.andThen f = some (r, w')) :
    (∃ e, x = some (.err e, w') ∧ r = .err e) ∨ ∃ v w1, x = some (.ok v, w1) ∧ f v w1 = some (r, w') := by
  unfold Out.andThen at h
  split at h
  · cases h
  · cases h; exact .inl ⟨_, rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, h⟩

theorem finish_some {y : Why} {x : Out} (h : finish y x = some (r, w')) :
    (∃ v, r = .ok v ∧ x = some (.ok v, w')) ∨ ∃ e w1, r = .err e ∧ x = some (.err e, w1) ∧ w' = w1.note (.threw y) := by
  unfold finish at h
  split at h
  · next e w1 => cases h; exact .inr ⟨e, w1, rfl, rfl, rfl⟩
  · next h' => cases r with
    | ok v => exact .inl ⟨v, rfl, h⟩
    | err e => exact absurd h (h' e w')

/-- The result of a run is not changed by a greater bound of the depth. -/
theorem run_mono {k k' : Nat} (hk : k ≤ k') {task : Task} (h : run H k task w = some (r, w')) : run H k' task w = some (r, w') := by
  have S : ∀ (go go' : Task → World → Out), (∀ t w r w', go t w = some (r, w') → go' t w = some (r, w')) → ∀ t w r w', step H go t w = some (r, w') → step H go' t w = some (r, w') := by
    intro go go' hg t w r w' h
    have A : ∀ (x x' : Out) (f f' : Val → World → Out), (∀ r w, x = some (r, w) → x' = some (r, w)) → (∀ v w r w', f v w = some (r, w') → f' v w = some (r, w')) →
        ∀ r w', x.andThen f = some (r, w') → x'.andThen f' = some (r, w') := by
      intro x x' f f' h1 h2 r w' h
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
      · rw [h1 _ _ e1]; rfl
      · rw [h1 _ _ e1]; exact h2 _ _ _ _ e2
    cases t with
    | call y f args =>
      simp only [step] at h ⊢
      split at h
      · exact h
      · next g e =>
        rcases finish_some h with ⟨v, rfl, h9⟩ | ⟨e, w1, rfl, h9, rfl⟩ <;> rw [hg _ _ _ _ h9] <;> rfl
    | body g args =>
      cases g <;> simp only [step] at h ⊢
      case noop => exact h
      case update => exact A _ _ _ _ (fun _ _ h => hg _ _ _ _ h) (fun _ _ _ _ h => hg _ _ _ _ h) _ _ h
      all_goals exact hg _ _ _ _ h
    | code c =>
      cases c <;> simp only [step] at h ⊢
      case ret => exact h
      case throw => exact h
      case call f args c =>
        split at h
        · cases h
        · next e => rw [hg _ _ _ _ e]; exact hg _ _ _ _ h
      all_goals exact hg _ _ _ _ h
    | set s v =>
      simp only [step] at h ⊢
      split at h
      · next e => rw [ite_eq_left e]; exact h
      · next e =>
        rw [ite_eq_right e]
        split at h
        · next e => rw [ite_eq_left e]; exact h
        · next e =>
          rw [ite_eq_right e]
          refine A _ _ _ _ (fun _ _ h => hg _ _ _ _ h) (fun _ _ _ _ h => ?_) _ _ h
          split at h
          · next e => rw [ite_eq_left e]; exact hg _ _ _ _ h
          · next e => rw [ite_eq_right e]; exact h
    | visit s t last =>
      simp only [step] at h ⊢
      split at h
      · exact h
      · exact A _ _ _ _ (fun _ _ h => hg _ _ _ _ h) (fun _ _ _ _ h => hg _ _ _ _ h) _ _ h
    | drain i =>
      simp only [step] at h ⊢
      split at h
      · exact h
      · exact A _ _ _ _ (fun _ _ h => hg _ _ _ _ h) (fun _ _ _ _ h => hg _ _ _ _ h) _ _ h
    | sub s r i =>
      simp only [step] at h ⊢
      generalize (if i = .undef then noopFn else i) = i at h ⊢
      refine A _ _ _ _ (fun _ _ h => ?_) (fun _ _ _ _ h => ?_) _ _ h
      · rename_i h
        split at h
        · next e => rw [ite_eq_left e]; exact A _ _ _ _ (fun _ _ h => hg _ _ _ _ h) (fun _ _ _ _ h => h) _ _ h
        · next e => rw [ite_eq_right e]; exact h
      · exact A _ _ _ _ (fun _ _ h => hg _ _ _ _ h) (fun _ _ _ _ h => h) _ _ h
    | unsub s sid =>
      simp only [step] at h ⊢
      split at h
      · next e =>
        rw [ite_eq_left e]
        split at h
        · exact h
        · exact A _ _ _ _ (fun _ _ h => hg _ _ _ _ h) (fun _ _ _ _ h => h) _ _ h
      · next e => rw [ite_eq_right e]; exact h
  have One : ∀ k t w r w', run H k t w = some (r, w') → run H (k + 1) t w = some (r, w') := by
    intro k
    induction k with
    | zero => intro t w r w' h; cases h
    | succ k ih => exact fun t w r w' h => S _ _ ih t w r w' h
  induction hk with
  | refl => exact h
  | step _ ih => exact One _ _ _ _ _ ih

/-- A program has one result. -/
theorem run_det {k k' : Nat} {task : Task} {r' : Res} {w2 : World} (h : run H k task w = some (r, w')) (h' : run H k' task w = some (r', w2)) : r = r' ∧ w' = w2 := by
  rcases Nat.le_total k k' with hk | hk
  · have := run_mono hk h; rw [h'] at this; cases this; exact ⟨rfl, rfl⟩
  · have := run_mono hk h'; rw [h] at this; cases this; exact ⟨rfl, rfl⟩

/-- A call: the event, then the steps of the function; a value that is no function gives a `TypeError`. -/
theorem call_inv {y : Why} {f : Val} {args : List Val} (h : run H k (.call y f args) w = some (r, w')) :
    ∃ j w1, k = j + 1 ∧ ((w.fnOf f = none ∧ r = .err .typeError ∧ w1 = w.note (.call y f args)) ∨ ∃ g, w.fnOf f = some g ∧ run H j (.body g args) (w.note (.call y f args)) = some (r, w1)) ∧
      ((∃ v, r = .ok v ∧ w' = w1) ∨ ∃ e, r = .err e ∧ w' = w1.note (.threw y)) := by
  cases k with
  | zero => cases h
  | succ j =>
    simp only [run, step] at h
    refine ⟨j, ?_⟩
    split at h
    · next e =>
      rcases finish_some h with ⟨v, rfl, h9⟩ | ⟨e', w1, rfl, h9, rfl⟩
      · cases h9
      · cases h9; exact ⟨_, rfl, .inl ⟨e, rfl, rfl⟩, .inr ⟨_, rfl, rfl⟩⟩
    · next g e =>
      rcases finish_some h with ⟨v, rfl, h9⟩ | ⟨e', w1, rfl, h9, rfl⟩
      · exact ⟨w', rfl, .inr ⟨g, e, h9⟩, .inl ⟨v, rfl, rfl⟩⟩
      · exact ⟨w1, rfl, .inr ⟨g, e, h9⟩, .inr ⟨e', rfl, rfl⟩⟩

/-! ## Decomposition of the tasks -/

theorem set_inv {s : Nat} {v : Val} (h : run H k (.set s v) w = some (r, w')) :
    (safeEq (w.store s).value v = true ∧ r = .ok .undef ∧ w' = w) ∨ (safeEq (w.store s).value v = false ∧
      (((w.store s).stop = none ∧ r = .ok .undef ∧ w' = w.write s v) ∨ ((w.store s).stop ≠ none ∧ ∃ j, j < k ∧
        ((∃ e, run H j (.visit s w.log.length none) (w.write s v) = some (.err e, w') ∧ r = .err e) ∨
         ∃ x w1, run H j (.visit s w.log.length none) (w.write s v) = some (.ok x, w1) ∧
          ((w.queue = [] ∧ run H j (.drain 0) w1 = some (r, w')) ∨ (w.queue ≠ [] ∧ r = .ok .undef ∧ w' = w1)))))) := by
  cases k with
  | zero => cases h
  | succ j =>
    simp only [run, step] at h
    split at h
    · next e => cases h; exact .inl ⟨e, rfl, rfl⟩
    · next e =>
      refine .inr ⟨by simpa using e, ?_⟩
      have st : ((w.write s v).store s).stop = (w.store s).stop := by simp [World.write]
      have q : (w.write s v).queue = w.queue := rfl
      rw [st, q] at h
      split at h
      · next e => cases h; exact .inl ⟨e, rfl, rfl⟩
      · next e =>
        refine .inr ⟨e, j, Nat.lt_succ_self _, ?_⟩
        rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨x, w1, e1, e2⟩
        · exact .inl ⟨e, e1, rfl⟩
        · refine .inr ⟨x, w1, e1, ?_⟩
          split at e2
          · next e => exact .inl ⟨by simpa using e, e2⟩
          · next e => cases e2; exact .inr ⟨by simpa using e, rfl, rfl⟩

theorem visit_inv {s t : Nat} {last : Option Nat} (h : run H k (.visit s t last) w = some (r, w')) :
    (nextSub (w.store s).subs last = none ∧ r = .ok .undef ∧ w' = w) ∨ ∃ sid j, nextSub (w.store s).subs last = some sid ∧ j < k ∧
      ((∃ e, run H j (.call (.inv t sid) (w.sub sid).inv []) w = some (.err e, w') ∧ r = .err e) ∨
       ∃ x w1, run H j (.call (.inv t sid) (w.sub sid).inv []) w = some (.ok x, w1) ∧
        run H j (.visit s t (some sid)) (w1.push t sid (w1.store s).value) = some (r, w')) := by
  cases k with
  | zero => cases h
  | succ j =>
    simp only [run, step] at h
    split at h
    · next e => cases h; exact .inl ⟨e, rfl, rfl⟩
    · next sid e =>
      refine .inr ⟨sid, j, e, Nat.lt_succ_self _, ?_⟩
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨x, w1, e1, e2⟩
      · exact .inl ⟨e, e1, rfl⟩
      · exact .inr ⟨x, w1, e1, e2⟩

theorem drain_inv {i : Nat} (h : run H k (.drain i) w = some (r, w')) :
    (w.queue[i]? = none ∧ r = .ok .undef ∧ w' = { w with queue := [] }) ∨ ∃ t sid v j, w.queue[i]? = some (t, sid, v) ∧ j < k ∧
      ((∃ e, run H j (.call (.deliver t sid) (w.sub sid).run [v]) w = some (.err e, w') ∧ r = .err e) ∨
       ∃ x w1, run H j (.call (.deliver t sid) (w.sub sid).run [v]) w = some (.ok x, w1) ∧ run H j (.drain (i + 1)) w1 = some (r, w')) := by
  cases k with
  | zero => cases h
  | succ j =>
    simp only [run, step] at h
    split at h
    · next e => cases h; exact .inl ⟨e, rfl, rfl⟩
    · next t sid v e =>
      refine .inr ⟨t, sid, v, j, e, Nat.lt_succ_self _, ?_⟩
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨x, w1, e1, e2⟩
      · exact .inl ⟨e, e1, rfl⟩
      · exact .inr ⟨x, w1, e1, e2⟩

/-- The invalidate argument, or a function that does nothing (step 1 of StoreSubscribe). -/
def invOr (i : Val) : Val := if i = .undef then noopFn else i

/-- The result of the start function, or a function that does nothing (step 4.b of StoreSubscribe). -/
def stopOr (f : Val) : Val := if toBool f then f else noopFn

/-- StoreSubscribe: the start function threw; or the state `w1` after step 4, and the call of step 5 with the value that the store has then. -/
theorem sub_inv {s : Nat} {f i : Val} (h : run H k (.sub s f i) w = some (r, w')) :
    ((w.store s).subs = [] ∧ ∃ e j, j < k ∧
      run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f (invOr i)) = some (.err e, w') ∧ r = .err e) ∨
    ∃ w1 j, j < k ∧ (((w.store s).subs = [] ∧ ∃ x w0,
        run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f (invOr i)) = some (.ok x, w0) ∧ w1 = w0.begin s w.nsub (stopOr x)) ∨
        ((w.store s).subs ≠ [] ∧ w1 = w.join s f (invOr i))) ∧
      ((∃ e, run H j (.call (.first w.nsub) f [(w1.store s).value]) w1 = some (.err e, w') ∧ r = .err e) ∨
       ∃ x w2, run H j (.call (.first w.nsub) f [(w1.store s).value]) w1 = some (.ok x, w2) ∧ r = .ok (.obj w2.next) ∧ w' = w2.alloc ⟨[], some (.unsub s w.nsub)⟩) := by
  cases k with
  | zero => cases h
  | succ j =>
    simp only [run, step] at h
    have e1 : ((w.join s f (if i = .undef then noopFn else i)).store s).subs.length = 1 ↔ (w.store s).subs = [] := by
      simp [World.join]
    have e2 : ((w.join s f (if i = .undef then noopFn else i)).store s).start = (w.store s).start ∧ ((w.join s f (if i = .undef then noopFn else i)).store s).setFn = (w.store s).setFn ∧
        ((w.join s f (if i = .undef then noopFn else i)).store s).updFn = (w.store s).updFn := by simp [World.join]
    rw [e2.1, e2.2.1, e2.2.2] at h
    simp only [e1] at h
    rcases andThen_some h with ⟨e, h1, rfl⟩ | ⟨x, w1, h1, h2⟩
    · split at h1
      · next e0 =>
        rcases andThen_some h1 with ⟨e, h1, e3⟩ | ⟨x, w1, h1, h2⟩
        · cases e3; exact .inl ⟨e0, e, j, Nat.lt_succ_self _, h1, rfl⟩
        · cases h2
      · cases h1
    · refine .inr ⟨w1, j, Nat.lt_succ_self _, ?_, ?_⟩
      · split at h1
        · next e0 =>
          rcases andThen_some h1 with ⟨e, h9, e3⟩ | ⟨x, w0, h9, h8⟩
          · cases e3
          · cases h8; exact .inl ⟨e0, x, w0, h9, rfl⟩
        · next e0 => cases h1; exact .inr ⟨e0, rfl⟩
      · rcases andThen_some h2 with ⟨e, e1, rfl⟩ | ⟨x, w2, e1, e2⟩
        · exact .inl ⟨e, e1, rfl⟩
        · cases e2; exact .inr ⟨x, w2, e1, rfl, rfl⟩

theorem unsub_inv {s sid : Nat} (h : run H k (.unsub s sid) w = some (r, w')) :
    (((w.leave s sid).store s).subs ≠ [] ∧ r = .ok .undef ∧ w' = w.leave s sid) ∨ (((w.leave s sid).store s).subs = [] ∧
      (((w.store s).stop = none ∧ r = .ok .undef ∧ w' = w.leave s sid) ∨ ∃ f j, (w.store s).stop = some f ∧ j < k ∧
        ((∃ e, run H j (.call (.stop s) f []) (w.leave s sid) = some (.err e, w') ∧ r = .err e) ∨
          ∃ x w1, run H j (.call (.stop s) f []) (w.leave s sid) = some (.ok x, w1) ∧ r = .ok .undef ∧ w' = w1.halt s))) := by
  cases k with
  | zero => cases h
  | succ j =>
    simp only [run, step] at h
    have st : ((w.leave s sid).store s).stop = (w.store s).stop := by unfold World.leave; split <;> simp
    rw [st] at h
    split at h
    · next e =>
      refine .inr ⟨e, ?_⟩
      split at h
      · next e => cases h; exact .inl ⟨e, rfl, rfl⟩
      · next f e =>
        refine .inr ⟨f, j, e, Nat.lt_succ_self _, ?_⟩
        rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨x, w1, e1, e2⟩
        · exact .inl ⟨e, e1, rfl⟩
        · cases e2; exact .inr ⟨x, w1, e1, rfl, rfl⟩
    · next e => cases h; exact .inl ⟨e, rfl, rfl⟩

theorem nextSub_some {l : List Nat} {last : Option Nat} {x : Nat} (hs : l.Pairwise (· < ·)) (h : nextSub l last = some x) :
    x ∈ l ∧ (∀ y, last = some y → y < x) ∧ ∀ z ∈ l, (∀ y, last = some y → y < z) → x ≤ z := by
  unfold nextSub at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  refine ⟨h1, fun y e => by subst e; simpa using h2, fun z hz hy => ?_⟩
  obtain ⟨_, l1, l2, e, h3⟩ := List.find?_eq_some_iff_append.1 h
  subst e
  rw [List.pairwise_append] at hs
  rcases List.mem_append.1 hz with h | h
  · have := h3 z h
    cases last with
    | none => simp at this
    | some y => simp at this; exact absurd (hy y rfl) (Nat.not_lt.2 this)
  · rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.1 hs.2.1).1 z h)

theorem nextSub_none {l : List Nat} {last : Option Nat} (h : nextSub l last = none) : ∀ z ∈ l, ∃ y, last = some y ∧ z ≤ y := by
  intro z hz
  unfold nextSub at h
  have := List.find?_eq_none.1 h z hz
  cases last with
  | none => simp at this
  | some y => simp at this; exact ⟨y, rfl, this⟩

/-! ## A run makes only the changes of `Step` -/

/-- The conditions under which the algorithms perform a task. -/
def Pre (b n : Nat) (w : World) : Task → Prop
  | .call y f args => Can b n w y f args
  | .body g _ => FnOK w g
  | .code _ => True
  | .set s _ | .sub s _ _ => s < w.nstore
  | .unsub s sid => FnOK w (.unsub s sid)
  | .drain _ => True
  | .visit s t last => b ≤ t ∧ (∃ v, w.log[t]? = some (.wrote s v)) ∧ (look (w.log.take t) s).stop ≠ none ∧
      ∀ sid f x, Ev.call (.inv t sid) f x ∈ w.log → ∃ l, last = some l ∧ sid ≤ l

theorem log_get (g : Grow w w') {t : Nat} {e : Ev} (h : w.log[t]? = some e) : w'.log[t]? = some e ∧ w'.log.take t = w.log.take t := by
  obtain ⟨l, hl⟩ := g.log
  have := (List.getElem?_eq_some_iff.1 h).1
  rw [hl]
  exact ⟨by rw [List.getElem?_append_left this]; exact h, by rw [List.take_append_of_le_length (Nat.le_of_lt this)]⟩

theorem Grow.len (g : Grow w w') : w.log.length ≤ w'.log.length := by
  obtain ⟨l, hl⟩ := g.log; rw [hl]; simp

/-- `run_steps` for the depth `j`. -/
def StepsAt (H : Nat → List Val → List Ev → Code) (j : Nat) : Prop :=
  ∀ {b n : Nat} {w w' : World} {r : Res} (task : Task), Inv w → b ≤ w.log.length → n ≤ w.nsub → Pre b n w task → run H j task w = some (r, w') → Steps b n w w'

/-- The changes that a call makes after its event. -/
theorem call_steps {j : Nat} (ih : ∀ m, m < j → StepsAt H m) {y : Why} {f : Val} {args : List Val} (I : Inv (w.note (.call y f args))) (hb : b ≤ w.log.length + 1) (hn : n ≤ w.nsub)
    (h : run H j (.call y f args) w = some (r, w')) : Steps b n (w.note (.call y f args)) w' := by
  obtain ⟨j, w2, rfl, h1, h2⟩ := call_inv h
  have st : Steps b n (w.note (.call y f args)) w2 := by
    rcases h1 with ⟨_, _, rfl⟩ | ⟨g, hg, h1⟩
    · exact .refl
    · exact ih j (Nat.lt_succ_self _) (.body g args) I (by simpa [World.note] using hb) hn (I.fns f g hg) h1
  rcases h2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact st
  · exact st.tail (.threw y)

/-- One round of step 6 of StoreSet. -/
theorem visit_next {j s t sid : Nat} {last : Option Nat} (ih : ∀ m, m < j → StepsAt H m) (I : Inv w) (hb : b ≤ w.log.length) (hn : n ≤ w.nsub) (hp : Pre b n w (.visit s t last))
    (ns : nextSub (w.store s).subs last = some sid) {w1 : World} (h : run H j (.call (.inv t sid) (w.sub sid).inv []) w = some (r, w1)) :
    Steps b n w w1 ∧ Step b n w1 (w1.push t sid (w1.store s).value) ∧ Pre b n (w1.push t sid (w1.store s).value) (.visit s t (some sid)) ∧
      ∃ l, w1.log = w.log ++ .call (.inv t sid) (w.sub sid).inv [] :: l ∧ ∀ e ∈ l, New (t + 1) 0 e := by
  obtain ⟨p1, ⟨v, p2⟩, p3, p4⟩ := hp
  obtain ⟨m1, m2, m3⟩ := nextSub_some (I.sorted s) ns
  obtain ⟨m4, m5⟩ := I.mem s sid m1
  have can : Can t n w (.inv t sid) (w.sub sid).inv [] := by
    refine ⟨Nat.le_refl _, rfl, rfl, by rw [m5]; exact m1, m4, ⟨v, by rw [m5]; exact p2⟩, by rw [m5]; exact p3, fun sid' f' x hm => ?_⟩
    obtain ⟨l, rfl, hl⟩ := p4 _ _ _ hm
    exact Nat.lt_of_le_of_lt hl (m2 l rfl)
  have tl : t < w.log.length := (List.getElem?_eq_some_iff.1 p2).1
  have c1 : Step b n w (w.note (.call (.inv t sid) (w.sub sid).inv [])) := .call _ _ _ (can.mono p1 (Nat.le_refl _))
  have I1 := c1.inv I
  have C1 : Steps b n w w1 := (Steps.one c1).trans (call_steps ih I1 (by omega) hn h)
  obtain ⟨l, h1, h2⟩ := (call_steps (b := t + 1) (n := 0) ih I1 (by omega) (Nat.zero_le _) h).seg
  have h1 : w1.log = w.log ++ .call (.inv t sid) (w.sub sid).inv [] :: l := by rw [h1]; simp [World.note]
  have e1 : w1.sub sid = w.sub sid := C1.grow.sub sid m4
  have nw : ∀ e ∈ w1.log, e ∈ w.log ∨ e = .call (.inv t sid) (w.sub sid).inv [] ∨ New (t + 1) 0 e := by
    intro e he; rw [h1] at he; simp only [List.mem_append, List.mem_cons] at he
    exact he.imp_right (Or.imp_right (h2 e))
  have pst : Step b n w1 (w1.push t sid (w1.store s).value) := by
    have := Step.push (b := b) (n := n) (w := w1) t sid p1 (Nat.lt_of_lt_of_le m4 C1.grow.nsub) (by rw [e1, h1]; simp) (fun sid' x hm => by
      rcases nw _ hm with h | h | h
      · obtain ⟨a, c, e⟩ := List.append_of_mem h
        obtain ⟨_, _, _, _, h3, _⟩ := I.legal _ _ _ e
        exact can.2.2.2.2.2.2.2 _ _ _ (by rw [e]; exact List.mem_append_left _ h3)
      · cases h
      · exact absurd h (Nat.not_succ_le_self _))
    rwa [e1, m5] at this
  refine ⟨C1, pst, ?_, l, h1, h2⟩
  have lg := log_get (C1.tail pst).grow p2
  refine ⟨p1, ⟨v, lg.1⟩, by rw [lg.2]; exact p3, fun sid' f x hm => ⟨sid, rfl, ?_⟩⟩
  simp only [World.push, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | hm
  · rcases nw _ hm with h | h | h
    · obtain ⟨l, rfl, hl⟩ := p4 _ _ _ h
      exact Nat.le_trans hl (Nat.le_of_lt (m2 l rfl))
    · cases h; exact Nat.le_refl _
    · exact absurd h (Nat.not_succ_le_self _)
  · cases hm

/-- The start of step 6 of StoreSet. -/
theorem visit_pre (I : Inv w) {s : Nat} {v : Val} (hb : b ≤ w.log.length) (st : (w.store s).stop ≠ none) : Pre b n (w.write s v) (.visit s w.log.length none) := by
  refine ⟨hb, ⟨v, by simp [World.write]⟩, by simpa [World.write, (I.view s).2.2] using st, fun sid f x hm => ?_⟩
  exfalso
  simp only [World.write, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | hm
  · obtain ⟨a, c, e⟩ := List.append_of_mem hm
    obtain ⟨_, _, _, _, _, _, h3, _⟩ := I.legal _ _ _ e
    have := (List.getElem?_eq_some_iff.1 h3).1
    rw [e] at this; simp at this; omega
  · cases hm

/-- The start function of StoreSubscribe: the changes of its call, in which no event `first` or `started` of an earlier record occurs. -/
theorem start_steps {j s : Nat} {f i : Val} {w0 : World} (ih : ∀ m, m < j → StepsAt H m) (I : Inv w) (hs : s < w.nstore) (h0 : (w.store s).subs = [])
    (h : run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f i) = some (r, w0)) :
    Step b n w ((w.join s f i).note (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn])) ∧
    Steps w.log.length (w.nsub + 1) ((w.join s f i).note (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn])) w0 := by
  have s1 : ∀ {b n}, Step b n w ((w.join s f i).note (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn])) := .join1 s f i hs h0
  exact ⟨s1, call_steps ih ((s1 (b := 0) (n := 0)).inv I) (by simp [World.join]; omega) (Nat.le_refl _) h⟩

theorem run_steps (k : Nat) : StepsAt H k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b n w w' r task I hb hn hp h
    have len : ∀ {a c : World}, Grow a c → a.log.length ≤ c.log.length := fun g => g.len
    -- a call, with its event
    have E : ∀ {b n : Nat} {w w' : World} {r : Res} {y : Why} {f : Val} {args : List Val} (j : Nat), j ≤ k → Step b n w (w.note (.call y f args)) → Inv w → b ≤ w.log.length → n ≤ w.nsub →
        run H j (.call y f args) w = some (r, w') → Steps b n w w' := by
      intro b n w w' r y f args j hj st I0 hb hn h
      exact (Steps.one st).trans (call_steps (fun m hm => ih m (by omega)) (st.inv I0) (by omega) hn h)
    cases task with
    | call y f args => exact E k (Nat.le_refl _) (.call y f args hp) I hb hn h
    | body g args =>
      cases k with
      | zero => cases h
      | succ j =>
        have ih := fun {b n w w' r} => @ih j (Nat.lt_succ_self _) b n w w' r
        cases g <;> simp only [run, step] at h
        case noop => cases h; exact .refl
        case user => exact ih (.code _) I hb hn trivial h
        case set s => exact ih (.set s _) I hb hn hp h
        case subscribe s => exact ih (.sub s _ _) I hb hn hp h
        case unsub s sid => exact ih (.unsub s sid) I hb hn hp h
        case update s =>
          have s1 := fun {r w1} h => ih (b := b) (n := n) (r := r) (w' := w1) (.call (.upd s) (arg args 0) [(w.store s).value]) I hb hn rfl h
          rcases andThen_some h with ⟨e, h1, rfl⟩ | ⟨x, w1, h1, h2⟩
          · exact s1 h1
          · have s1 := s1 h1
            exact s1.trans (ih (.set s x) (s1.inv I) (Nat.le_trans hb (len s1.grow)) (Nat.le_trans hn s1.grow.nsub) (Nat.lt_of_lt_of_le hp s1.grow.nstore) h2)
    | code c =>
      cases k with
      | zero => cases h
      | succ j =>
        have ih := @ih j (Nat.lt_succ_self _)
        have next : ∀ {w1 : World} {c : Code}, Steps b n w w1 → run H j (.code c) w1 = some (r, w') → Steps b n w w' := fun s1 h =>
          s1.trans (ih (.code _) (s1.inv I) (Nat.le_trans hb (len s1.grow)) (Nat.le_trans hn s1.grow.nsub) trivial h)
        have W : ∀ v start, Steps b n w (w.writable v start).2 := fun v start =>
          (Steps.one (.make v start)).tail (.alloc _ (by simp))
        cases c <;> simp only [run, step] at h
        case ret => cases h; exact .refl
        case throw => cases h; exact .refl
        case call f args c =>
          split at h
          · cases h
          · next r1 w1 e => exact next (ih (.call .user f args) I hb hn trivial e) h
        case writable v start c => exact next (W v start) h
        case readable v start c => exact next ((W v start).tail (.alloc _ (by simp))) h
        case get => exact next .refl h
        case own => exact next .refl h
        case isFn => exact next .refl h
        case fn => exact next (.one (.alloc _ (by simp [FnOK]))) h
        case object => exact next (.one (.alloc _ (by simp))) h
    | set s v =>
      rcases set_inv h with ⟨_, _, rfl⟩ | ⟨ne, ⟨_, _, rfl⟩ | ⟨st, j, hj, h⟩⟩
      · exact .refl
      · exact .one (.write s v hp ne)
      · have s1 : Steps b n w (w.write s v) := .one (.write s v hp ne)
        have pre : Pre b n (w.write s v) (.visit s w.log.length none) := visit_pre I hb st
        have V := fun {r w1} h => s1.trans (ih j hj (r := r) (w' := w1) (.visit s w.log.length none) (s1.inv I) (Nat.le_trans hb (len s1.grow)) (Nat.le_trans hn s1.grow.nsub) pre h)
        rcases h with ⟨e, h, _⟩ | ⟨x, w1, h, h2⟩
        · exact V h
        · have V := V h
          rcases h2 with ⟨_, h2⟩ | ⟨_, _, rfl⟩
          · exact V.trans (ih j hj (.drain 0) (V.inv I) (Nat.le_trans hb (len V.grow)) (Nat.le_trans hn V.grow.nsub) trivial h2)
          · exact V
    | visit s t last =>
      rcases visit_inv h with ⟨_, _, rfl⟩ | ⟨sid, j, ns, hj, h⟩
      · exact .refl
      · have V := fun {r w1} h => visit_next (j := j) (r := r) (w1 := w1) (fun m hm => ih m (by omega)) I hb hn hp ns h
        rcases h with ⟨e, h, _⟩ | ⟨x, w1, h, h2⟩
        · exact (V h).1
        · obtain ⟨a, p, pre, _⟩ := V h
          have P := a.tail p
          exact P.trans (ih j hj (.visit s t (some sid)) (P.inv I) (Nat.le_trans hb (len P.grow)) (Nat.le_trans hn P.grow.nsub) pre h2)
    | drain i =>
      rcases drain_inv h with ⟨_, _, rfl⟩ | ⟨t, sid, v, j, q, hj, h⟩
      · exact .one .clear
      · have c1 : Step b n w (w.note (.call (.deliver t sid) (w.sub sid).run [v])) := .call _ _ _ ⟨v, rfl, List.mem_of_getElem? q, rfl⟩
        have C := fun {r w1} h => E (r := r) (w' := w1) j (Nat.le_of_lt hj) c1 I hb hn h
        rcases h with ⟨e, h, _⟩ | ⟨x, w1, h, h2⟩
        · exact C h
        · have C := C h
          exact C.trans (ih j hj (.drain (i + 1)) (C.inv I) (Nat.le_trans hb (len C.grow)) (Nat.le_trans hn C.grow.nsub) trivial h2)
    | sub s f i =>
      have ⟨w1, h1, h2⟩ : ∃ w1, (((w.store s).subs = [] ∧ ∃ j, j < k ∧
          ((∃ e, run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f (invOr i)) = some (.err e, w') ∧ r = .err e ∧ w1 = w') ∨
           ∃ x w0, run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f (invOr i)) = some (.ok x, w0) ∧ w1 = w0.begin s w.nsub (stopOr x))) ∨
          ((w.store s).subs ≠ [] ∧ w1 = w.join s f (invOr i))) ∧
          ((∃ e, r = .err e ∧ w1 = w') ∨ ∃ j, j < k ∧
            ((∃ e, run H j (.call (.first w.nsub) f [(w1.store s).value]) w1 = some (.err e, w') ∧ r = .err e) ∨
             ∃ x w2, run H j (.call (.first w.nsub) f [(w1.store s).value]) w1 = some (.ok x, w2) ∧ r = .ok (.obj w2.next) ∧ w' = w2.alloc ⟨[], some (.unsub s w.nsub)⟩)) := by
        rcases sub_inv h with ⟨h0, e, j, hj, h1, rfl⟩ | ⟨w1, j, hj, h1, h2⟩
        · exact ⟨w', .inl ⟨h0, j, hj, .inl ⟨e, h1, rfl, rfl⟩⟩, .inl ⟨e, rfl, rfl⟩⟩
        · refine ⟨w1, ?_, .inr ⟨j, hj, h2⟩⟩
          rcases h1 with ⟨h0, h1⟩ | h1
          · exact .inl ⟨h0, j, hj, .inr h1⟩
          · exact .inr h1
      have hp : s < w.nstore := hp
      -- after step 4, the record is there and its run callback was not called
      have A : Steps b n w w1 ∧ (r = .err .typeError ∨ ¬(∃ e, r = .err e ∧ w1 = w') → w.nsub < w1.nsub ∧ w1.sub w.nsub = ⟨s, f, invOr i⟩ ∧ ∀ f x, Ev.call (.first w.nsub) f x ∉ w1.log) := by
        have nf : ∀ f x, Ev.call (.first w.nsub) f x ∉ w.log := fun f x hm => Nat.lt_irrefl _ (I.firstLt _ _ _ hm)
        rcases h1 with ⟨h0, j, hj, h1⟩ | ⟨h0, rfl⟩
        · have C := fun {r w1} h => (Steps.one (start_steps (j := j) (f := f) (i := invOr i) (r := r) (w0 := w1) (b := b) (n := n) (fun m hm => ih m (by omega)) I hp h0 h).1).trans
            ((start_steps (j := j) (f := f) (i := invOr i) (b := b) (n := n) (fun m hm => ih m (by omega)) I hp h0 h).2.mono hb (Nat.le_succ_of_le hn))
          have key : ∀ {r0 w0}, run H j (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) (w.join s f (invOr i)) = some (r0, w0) →
              w.nsub < w0.nsub ∧ w0.sub w.nsub = ⟨s, f, invOr i⟩ ∧ (∀ f x, Ev.call (.first w.nsub) f x ∉ w0.log) ∧ ∃ l, w0.log = w.log ++ .join s w.nsub f (invOr i) :: l := by
            intro r0 w0 h
            have st2 := (start_steps (b := b) (n := n) (fun m hm => ih m (by omega)) I hp h0 h).2
            refine ⟨st2.grow.nsub, ?_, fun f x hm => ?_, ?_⟩
            · rw [st2.grow.sub w.nsub (Nat.lt_succ_self _)]; simp [World.note, World.join]
            · rcases st2.new _ hm with h | h
              · simp [World.note, World.join] at h; exact nf _ _ h
              · exact absurd h (Nat.not_succ_le_self _)
            · obtain ⟨l, hl⟩ := st2.grow.log
              exact ⟨_, by rw [hl]; simp only [World.note, World.join, List.append_assoc]; rfl⟩
          rcases h1 with ⟨e, h1, rfl, rfl⟩ | ⟨x, w0, h1, rfl⟩
          · have := key h1; exact ⟨C h1, fun _ => ⟨this.1, this.2.1, this.2.2.1⟩⟩
          · have C := C h1
            have k1 := key h1
            have I0 := C.inv I
            have mem := I0.present _ k1.1 k1.2.2.1
            rw [k1.2.1] at mem
            refine ⟨C.tail (.begin s w.nsub _ (Nat.lt_of_lt_of_le hp C.grow.nstore) (List.ne_nil_of_mem mem) hn ?_), fun _ => ⟨k1.1, k1.2.1, fun f x hm => ?_⟩⟩
            · obtain ⟨l, hl⟩ := k1.2.2.2
              exact ⟨_, _, _, _, hl, by rw [(I.view s).2.1]; exact h0⟩
            · simp [World.begin] at hm; exact k1.2.2.1 _ _ hm
        · refine ⟨.one (.join s f _ hp h0), fun _ => ⟨Nat.lt_succ_self _, by simp [World.join], fun f x hm => ?_⟩⟩
          simp [World.join] at hm; exact nf _ _ hm
      obtain ⟨A, B⟩ := A
      by_cases hr : ∃ e, r = .err e ∧ w1 = w'
      · obtain ⟨_, _, rfl⟩ := hr; exact A
      · obtain ⟨B1, B2, B3⟩ := B (.inr hr)
        rcases h2 with h2 | ⟨j, hj, h2⟩
        · exact absurd h2 hr
        · have IA := A.inv I
          have can : Can b n w1 (.first w.nsub) f [(w1.store s).value] := ⟨hn, B1, by rw [B2], by rw [B2], B3⟩
          have C := fun {r w2} h => A.trans (ih j hj (r := r) (w' := w2) (.call (.first w.nsub) f [(w1.store s).value]) IA (Nat.le_trans hb (len A.grow)) (Nat.le_trans hn A.grow.nsub) can h)
          rcases h2 with ⟨e, h2, _⟩ | ⟨x, w2, h2, _, rfl⟩
          · exact C h2
          · have C0 := C h2
            have gA : Grow w1 w2 := (ih j hj (b := b) (n := n) (.call (.first w.nsub) f [(w1.store s).value]) IA (Nat.le_trans hb (len A.grow)) (Nat.le_trans hn A.grow.nsub) can h2).grow
            refine C0.tail (.alloc _ ?_)
            intro g hg; cases hg
            refine ⟨Nat.lt_of_lt_of_le B1 gA.nsub, by rw [gA.sub _ B1, B2], f, [(w1.store s).value], ?_⟩
            have s0 : Step b n w1 (w1.note (.call (.first w.nsub) f [(w1.store s).value])) := .call _ _ _ can
            exact (call_steps (b := 0) (n := 0) (fun m hm => ih m (by omega)) (s0.inv IA) (Nat.zero_le _) (Nat.zero_le _) h2).grow.mem (by simp [World.note])
    | unsub s sid =>
      obtain ⟨p1, p2, f0, x0, p3⟩ := hp
      have L : ((w.leave s sid).store s).subs ≠ [] ∨ (w.store s).stop = none → Steps b n w (w.leave s sid) := by
        intro h
        by_cases m : sid ∈ (w.store s).subs
        · refine .one (.leave s sid m ⟨_, _, p3⟩ ?_)
          simpa [World.leave, m] using h
        · simp only [World.leave, m, ite_false]; exact .refl
      rcases unsub_inv h with ⟨h0, _, rfl⟩ | ⟨h0, ⟨h1, _, rfl⟩ | ⟨f, j, h1, hj, h2⟩⟩
      · exact L (.inl h0)
      · exact L (.inr h1)
      · have c1 : Step b n w ((w.leave s sid).note (.call (.stop s) f [])) := by
          by_cases m : sid ∈ (w.store s).subs
          · exact .leaveLast s sid f m ⟨_, _, p3⟩ (by simpa [World.leave, m] using h0) h1
          · simp only [World.leave, m, ite_false] at h0 ⊢
            exact .call _ _ _ ⟨rfl, h0, h1⟩
        have q : (w.leave s sid).nsub = w.nsub ∧ w.log.length ≤ (w.leave s sid).log.length := by
          unfold World.leave; split
          · exact ⟨rfl, by simp⟩
          · exact ⟨rfl, Nat.le_refl _⟩
        have C := fun {r w1} h => (Steps.one c1).trans (call_steps (j := j) (r := r) (w' := w1) (b := b) (n := n) (fun m hm => ih m (by omega)) (c1.inv I) (by omega) (by omega) h)
        rcases h2 with ⟨e, h2, _⟩ | ⟨x, w1, h2, _, rfl⟩
        · exact C h2
        · exact (C h2).tail (.halt s)

end Pkg20StdlibReactivity09
end SvelteStdlib
