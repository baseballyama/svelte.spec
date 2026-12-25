/-
  Annex D.6 (SvelteRender), work package 12-events-04: the run of one handler function in a dispatch.

  * `path_nodup`: the event path of a bubbling event has every element once.
  * `CalledAt`: a dispatch runs the listeners before `(y, l)`, then `l`, once, then the others; an exception is
    reported and does not prevent the others.
  * `evalH`: the evaluation of the handler expression at the start of a handler function; `hnd_listens`: the
    rest of the handler function (`finishH`).
-/
import SvelteRender.Pkg12Events04Inv

namespace SvelteRender.Pkg12Events04

open SvelteRender.Pkg12Events02 (eventAttributeTarget isDelegatedEventType)
open SvelteRender.Unify.Spread (evKey ElS)

variable {P : Pr}

/-! ## The event path -/

theorem path_le {els : Nat → Option El} (hp : ∀ x el, els x = some el → ∀ p, el.parent = some p → p < x) :
    ∀ (n x y : Nat), y ∈ path els n x → y ≤ x
  | 0, x, y, h => by cases h
  | n + 1, x, y, h => by
    unfold path at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · split at h
      · rename_i p hq
        have := path_le hp n p y h
        cases he : els x with
        | none => rw [he] at hq; cases hq
        | some el =>
          rw [he] at hq
          exact Nat.le_of_lt (Nat.lt_of_le_of_lt this (hp x el he p hq))
      · cases h

theorem path_nodup {els : Nat → Option El} (hp : ∀ x el, els x = some el → ∀ p, el.parent = some p → p < x) :
    ∀ (n x : Nat), (path els n x).Nodup
  | 0, _ => List.nodup_nil
  | n + 1, x => by
    unfold path
    refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
    · split at h
      · rename_i p hq
        have := path_le hp n p x h
        cases he : els x with
        | none => rw [he] at hq; cases hq
        | some el =>
          rw [he] at hq
          exact absurd (hp x el he p hq) (Nat.not_lt.mpr this)
      · cases h
    · split
      · exact path_nodup hp n _
      · exact List.nodup_nil

/-- The path of an event on an element starts with it. -/
theorem mem_path_self {els : Nat → Option El} {n x : Nat} (h : x < n) : x ∈ path els n x := by
  cases n with
  | zero => omega
  | succ n => exact List.mem_cons_self ..

theorem flatMap_one {α β : Type} {g : α → List β} {y : α} : ∀ {ps : List α}, ps.Nodup → y ∈ ps →
    (∀ z, z ≠ y → g z = []) → ps.flatMap g = g y
  | [], _, h, _ => by cases h
  | p :: ps, hn, hm, hz => by
    simp only [List.nodup_cons] at hn
    rw [List.flatMap_cons]
    by_cases e : p = y
    · subst e
      have : ps.flatMap g = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro q hq
        exact hz q fun e => hn.1 (e ▸ hq)
      rw [this, List.append_nil]
    · rw [hz p e, List.nil_append]
      rcases List.mem_cons.mp hm with h | h
      · exact absurd h.symm e
      · exact flatMap_one hn.2 h hz

theorem lisAt_filter {s : St} {y : Nat} {k : String} {el : El} (he : s.els y = some el) (q : Lis → Bool)
    {l : Lis} (hl : el.lis.filter (·.key == k) = [l]) (z : Nat) :
    (lisAt s q z).filter (fun p => p.1 == y && p.2.key == k) = if z = y then (if q l then [(y, l)] else []) else [] := by
  split
  · rename_i e; subst e
    unfold lisAt
    simp only [he, List.filter_map, List.filter_filter]
    have : (el.lis.filter fun a => ((fun p : Nat × Lis => p.1 == z && p.2.key == k) ∘ fun l => (z, l)) a && q a) =
        (el.lis.filter (·.key == k)).filter q := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      simp [Function.comp, Bool.and_comm]
    rw [this, hl]
    cases hq : q l <;> simp [hq]
  · rename_i e
    rw [List.filter_eq_nil_iff]
    intro p hp
    unfold lisAt at hp
    split at hp
    · obtain ⟨l', _, rfl⟩ := List.mem_map.mp hp
      simp [e]
    · cases hp

/-- **A listener on the event path is called once** (sec-dispatchdelegated): the listeners that a dispatch of
    the type of `l` calls are some others, `l`, and some others, if the element `y` is on the event path and `l`
    is its only listener with that key. -/
theorem handlersAt_split {s : St} (hp : ∀ x el, s.els x = some el → ∀ p, el.parent = some p → p < x) {x y : Nat}
    (hy : y ∈ path s.els s.ne x) {k : String} {el : El} (he : s.els y = some el) {l : Lis}
    (hl : el.lis.filter (·.key == k) = [l]) :
    ∃ pre post, handlersAt s x l.type = pre ++ (y, l) :: post ∧
      ∀ q ∈ pre ++ post, ¬ (q.1 = y ∧ q.2.key = k) := by
  have hn := path_nodup hp s.ne x
  have key : ∀ (q : Lis → Bool) (ps : List Nat), ps.Nodup → y ∈ ps →
      (ps.flatMap (lisAt s q)).filter (fun p => p.1 == y && p.2.key == k) = if q l then [(y, l)] else [] := by
    intro q ps h1 h2
    rw [List.filter_flatMap, flatMap_one h1 h2 (fun z hz => by rw [lisAt_filter he q hl]; simp [hz]),
      lisAt_filter he q hl]
    simp
  have hf : (handlersAt s x l.type).filter (fun p => p.1 == y && p.2.key == k) = [(y, l)] := by
    unfold handlersAt
    simp only [List.filter_append]
    rw [key _ _ (List.pairwise_reverse.mpr (hn.imp Ne.symm)) (List.mem_reverse.mpr hy), key _ _ hn hy, key _ _ hn hy]
    cases l.capture <;> cases l.managed <;> simp
  obtain ⟨pre, post, e, h1, h2, h3⟩ := List.filter_eq_cons_iff.mp hf
  refine ⟨pre, post, e, fun q hq hc => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact h1 q hq (by simp [hc.1, hc.2])
  · exact absurd ((List.filter_eq_nil_iff.mp h3) q hq) (by simp [hc.1, hc.2])

/-! ## The run of a dispatch -/

/-- A dispatch runs the listeners in order. -/
theorem disp_append : ∀ (n : Nat) (a b : List (Nat × Lis)) (s : St), (go P n (.disp (a ++ b)) s).1.oof = false →
    ∃ s0, Runs P (.disp a) s (s0, .ok .undef) ∧ Runs P (.disp b) s0 (go P n (.disp (a ++ b)) s)
  | n, [], b, s, h => ⟨s, ⟨1, rfl, oof_before h⟩, n, rfl, h⟩
  | 0, p :: a, b, s, h => by simp [go] at h
  | n + 1, (x, l) :: a, b, s, h => by
    have e : go P (n + 1) (.disp ((x, l) :: a ++ b)) s = go P n (.disp (a ++ b)) (report (go P n (.hnd x l) s)) := rfl
    rw [e] at h ⊢
    obtain ⟨s0, ⟨m, h1, h2⟩, h3⟩ := disp_append n a b _ h
    refine ⟨s0, ⟨max n m + 1, ?_, h2⟩, h3⟩
    have ho : (go P n (.hnd x l) s).1.oof = false := by
      have := oof_before (t := .disp (a ++ b)) h
      unfold report at this; split at this <;> exact this
    show go P (max n m) (.disp a) (report (go P (max n m) (.hnd x l) s)) = _
    rw [go_mono (Nat.le_max_left n m) ho, go_mono (Nat.le_max_right n m) (by rw [h1]; exact h2), h1]

/-- In the dispatch of an event of type `t` on the element `x` from the state `s`, with the result `r`, the
    listener `l` of the element `y` is called once, in the state `s0`, with the result `r0`; an exception is
    reported (`report`) and the other listeners are called. -/
def CalledAt (P : Pr) (s : St) (x : Nat) (t : String) (y : Nat) (l : Lis) (s0 : St) (r0 r : R) : Prop :=
  ∃ pre post, handlersAt s x t = pre ++ (y, l) :: post ∧
    (∀ q ∈ pre ++ post, ¬ (q.1 = y ∧ q.2.key = l.key)) ∧
    Runs P (.disp pre) s (s0, .ok .undef) ∧ Runs P (.hnd y l) s0 r0 ∧ Runs P (.disp post) (report r0) r

theorem called_once {s : St} (hp : ∀ x el, s.els x = some el → ∀ p, el.parent = some p → p < x) {x y : Nat}
    (hy : y ∈ path s.els s.ne x) {k : String} {el : El} (he : s.els y = some el) {l : Lis} (hk : l.key = k)
    (hl : el.lis.filter (·.key == k) = [l]) {r : R} (hr : Runs P (.disp (handlersAt s x l.type)) s r) :
    ∃ s0 r0, CalledAt P s x l.type y l s0 r0 r := by
  obtain ⟨pre, post, e, h1⟩ := handlersAt_split hp hy he hl
  obtain ⟨n, rfl, ho⟩ := hr
  rw [e] at ho ⊢
  obtain ⟨s0, h2, m, h3, h4⟩ := disp_append n pre ((y, l) :: post) s ho
  cases m with
  | zero => rw [← h3] at h4; simp [go] at h4
  | succ m =>
    have e2 : go P (m + 1) (.disp ((y, l) :: post)) s0 = go P m (.disp post) (report (go P m (.hnd y l) s0)) := rfl
    have ho2 : (go P m (.disp post) (report (go P m (.hnd y l) s0))).1.oof = false := by rw [← e2, h3]; exact h4
    have ho3 : (go P m (.hnd y l) s0).1.oof = false := by
      have := oof_before ho2
      unfold report at this; split at this <;> exact this
    exact ⟨s0, _, pre, post, e, by rw [hk]; exact h1, h2, ⟨m, rfl, ho3⟩, m, e2.symm.trans h3, h4⟩

theorem CalledAt.before {s : St} {x y : Nat} {t : String} {l : Lis} {s0 : St} {r0 r : R}
    (h : CalledAt P s x t y l s0 r0 r) : Ev P s s0 ∧ Le P s s0 ∧ s0.oof = false := by
  obtain ⟨pre, post, e, _, ⟨n, h1, h2⟩, _⟩ := h
  have ho : (go P n (.disp pre) s).1.oof = false := by rw [h1]; exact h2
  have := ev_disp (P := P) (n := n) (x := x) (t := t) (hs := pre) (s := s)
    (fun p hp => by rw [e]; exact List.mem_append_left _ hp) ho
  rw [h1] at this
  have l := go_le (P := P) n (.disp pre) s
  rw [h1] at l
  exact ⟨this, l, h2⟩

/-! ## The handler function -/

/-- The evaluation of the handler expression at the start of a handler function `h` (sec-createhandlerfunction
    steps 4 and 5.a): a value; the evaluation of the expression; Get of the memo. -/
def evalH (P : Pr) (n : Nat) (h : HFn) (s : St) : R := match h with
  | .value v => (s, .ok v)
  | .reread e => go P n (.ex .undef e) s
  | .memo m _ => go P n (.get (.d (.memo m))) s
  | _ => (s, .ok .undef)

/-- The state in which the handler function of the attribute `name` of `x` starts: no reaction runs. -/
def St.start (s : St) (x : Nat) (name : String) : St := s.quiet.obs [.run x name]

/-- A handler function of an element without a merged object evaluates its handler expression, with the result
    `q`, and continues with steps 5.b to 5.e of sec-createhandlerfunction. -/
theorem hnd_listens {s1 s0 : St} {x : Nat} {name : String} {e : Ex} {h : HFn} (hk : HOK P s1 x name e h) {r0 : R}
    (hr : Runs P (.hnd x (lisOf name h)) s0 r0) : ∃ n, (evalH P n h (s0.start x name)).1.oof = false ∧
      r0 = restore s0 (finishH P (go P n) x name e (evalH P n h (s0.start x name))) := by
  obtain ⟨n, rfl, ho⟩ := hr
  cases n with
  | zero => simp [go] at ho
  | succ n =>
    have e1 : go P (n + 1) (.hnd x (lisOf name h)) s0 = restore s0 (finishH P (go P n) x name e
        (evalH P n h (s0.start x name))) := by
      show restore s0 (runH P (go P n) x (lisOf name h) _ (s0.start x name)) = _
      cases hk with
      | func hc h => simp [runH, lisOf, evalH, finishH, warns, Val.callable, Val.nullish]
      | reread hf hc => rfl
      | memo hf hc hp hm h => rfl
    rw [e1] at ho ⊢
    exact ⟨n, (le_finishH (go_le n) x name e _).oof ho, rfl⟩

end SvelteRender.Pkg12Events04
