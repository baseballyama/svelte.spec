/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: programs for which the hypotheses of the theorems hold, and the examples of the requirements.
-/
import SvelteStdlib.Pkg20StdlibReactivity10Glitch

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10
namespace Examples

open Store (upd)

/-- A number. -/
def n (i : Int) : Value := .data (.num i)

def plus (i : Int) : Value → Value
  | .data (.num j) => n (j + i)
  | _ => .undef

/-- The functions: 1 and 2 return the argument plus 1 and plus 2; 3 returns its argument; 4 calls `set(2)` of the store 0 when it gets 1; 5 does nothing; 6 calls the unsubscriber of the record 1 when it gets 1; 7 is a manual callback that returns the function 8, which calls `set(5)` of the store 1; 9 is a manual callback that does nothing; 10 is the manual callback `(v, set) => set(v + 1)`; 11 is the manual callback `([v, c], set) => { set(v + 2); return` 5 `; }`. -/
def H : User where
  params := fun i => if i = 7 ∨ i = 9 ∨ i = 10 ∨ i = 11 then [.plain, .plain] else [.plain]
  code := fun i args _ => match i with
    | 1 => .ret (plus 1 (arg args 0))
    | 2 => .ret (plus 2 (arg args 0))
    | 3 => .ret (arg args 0)
    | 4 => if arg args 0 = n 1 then .call (.fn (.set 0)) [n 2] fun _ _ => .ret .undef else .ret .undef
    | 6 => if arg args 0 = n 1 then .call (.fn (.unsub 1)) [] fun _ _ => .ret .undef else .ret .undef
    | 7 => .ret (.fn (.user 8))
    | 8 => .call (.fn (.set 1)) [n 5] fun _ _ => .ret .undef
    | 10 => .call (arg args 1) [plus 1 (arg args 0)] fun _ _ => .ret .undef
    | 11 => .read (arg args 0) fun l => .call (arg args 1) [plus 2 (((l[0]?).getD none).getD .undef)] fun _ _ => .ret (.fn (.user 5))
    | _ => .ret .undef

def fn (i : Nat) : Value := .fn (.user i)

/-- `derived` with an automatic callback returns the store, whatever the rest is. -/
def der (s : Stores) (f : Value) (k : Code) : Code := .derived s f .undef fun _ => k
def subs (s : Nat) (f : Value) (k : Code) : Code := .subscribe (.store s) f fun _ _ => k
def done : Code := .ret .undef

/-- The state after a program. -/
@[irreducible] def after (c : Code) : World := ((runMain H 60 c).getD (.ok .undef, init)).2

theorem after_reach (c : Code) (h : (runMain H 60 c).isSome = true) : Reach (after c) := by
  unfold after
  cases e : runMain H 60 c with
  | none => rw [e] at h; cases h
  | some x => exact main_reach (r := x.1) (w := x.2) e

/-- The functions that write no store. -/
def M (i : Nat) : Prop := i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 9

theorem mute (T : Bool) : ∀ i, M i → (T = true → i = 9) → ∀ args l, Mute M T (H.code i args l) := by
  intro i hi hT args l
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> refine .ret _ fun h => ?_
  all_goals first | (have := hT h; contradiction) | exact fun g h => (nomatch h)

theorem mute_one {M : Nat → Prop} {s : Nat} {c : Code} (h : Mute M true c) : OneSet M s c := by
  induction h with
  | ret v h => exact .ret v (h rfl)
  | throw e => exact .throw e
  | call f args k h _ ih => exact .call f args k h ih
  | read v k _ ih => exact .read v k ih

/-- The manual callbacks 9, 10 and 11 call `set` of their store at most once. -/
theorem one_set {s i : Nat} (hi : i ∈ [9, 10, 11]) (args : List Value) (l : List Ev) (h : args[1]? = some (.fn (.set s))) : OneSet M s (H.code i args l) := by
  have e : arg args 1 = .fn (.set s) := by simp [arg, h]
  have u : Tame M .undef := fun g h => (nomatch h)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact .ret _ u
  · show OneSet M s (.call (arg args 1) _ _)
    rw [e]; exact .set _ _ fun _ _ => .ret _ fun _ => u
  · refine .read _ _ fun x => ?_
    show OneSet M s (.call (arg args 1) _ _)
    rw [e]; exact .set _ _ fun _ _ => .ret _ fun _ g h => by cases h; exact ⟨5, rfl, by simp [M]⟩

/-- A check of `Missed`. -/
def missed (s p i : Nat) : List Ev → Bool
  | [] => false
  | e :: l => (match e with | .recv q j _ => decide (q = p ∧ j = i) && (l.any fun | .wrote t _ false => decide (t = s) | _ => false) | _ => false) || missed s p i l

theorem missed_ok {l : List Ev} {s p i : Nat} (h : missed s p i l = false) : ¬ Missed l s p i := by
  rintro ⟨a, v, c, x, rfl, hr⟩
  induction a with
  | nil => cases hr
  | cons e a ih =>
    simp only [List.cons_append, missed, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.1 hr with rfl | hr
    · simp at h
    · exact ih hr h.2

/-- A check of what the hypotheses `Quiet`, `Settled` and `¬ Messy` need. -/
def check (w : World) : Bool :=
  let good : Value → Bool := fun v => match v with | .fn (.user i) => i ∈ [1, 2, 3, 5, 9] | .fn _ => false | _ => true
  (w.log.all fun | .again _ | .halted _ true => false | _ => true) &&
  ((List.range w.nper).all fun p => (!(w.per p).started || (w.store (w.per p).store).stop == some (.period p)) && ((w.per p).cleanup == none || (w.per p).cleanup == some (fn 5))) &&
  ((List.range w.nsub).all fun x => match (w.sub x).tgt with | .user f => good f | _ => true) &&
  (List.range w.nstore).all fun s => match (w.store s).kind with | .derived _ _ f a => if a then good f else f == fn 9 || f == fn 10 || f == fn 11 | _ => true

theorem check_ok {w : World} (h : Reach w) (hc : check w = true) : ¬ Messy w.log ∧ Settled w ∧ Quiet H M w := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have B := h.inv.shape.blank
  have good : ∀ v, (match v with | .fn (.user i) => decide (i ∈ [1, 2, 3, 5, 9]) | .fn _ => false | _ => true) = true → Tame M v := by
    intro v hv g e; subst e
    cases g with
    | user i => refine ⟨i, rfl, ?_⟩; simpa [M] using hv
    | _ => cases hv
  refine ⟨?_, fun p hp => ?_, ⟨fun i hi => mute false i hi (fun h => (nomatch h)), fun x hx f hf => ?_, fun s hs ds sg f hk => ?_, fun s hs ds sg f hk g hg => ?_, fun p c hc => ?_⟩⟩
  · rintro ⟨s, h | h⟩ <;> have := h1 _ h <;> cases this
  · by_cases hl : p < w.nper
    · have := (h2 p hl).1; rw [hp] at this; simpa using this
    · rw [(B p (by omega)).2.2.2.2] at hp; cases hp
  · have := h3 x hx; rw [hf] at this; exact good f this
  · have := h4 s hs; rw [hk] at this; exact good f this
  · have := h4 s hs; rw [hk] at this
    simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, beq_iff_eq] at this
    subst hg
    rcases this with (h | h) | h <;> cases h
    · exact ⟨9, rfl, one_set (by simp)⟩
    · exact ⟨10, rfl, one_set (by simp)⟩
    · exact ⟨11, rfl, one_set (by simp)⟩
  · by_cases hl : p < w.nper
    · have := (h2 p hl).2
      rw [hc] at this
      have : c = fn 5 := by simpa using this
      subst this; intro g h; cases h; exact ⟨5, rfl, by simp [M]⟩
    · rw [(B p (by omega)).2.2.2.1] at hc; cases hc

/-- The state after a task. -/
@[irreducible] def res (t : Task) (w : World) : World := ((run H 60 t w).getD (.ok .undef, init)).2

theorem res_eq {t : Task} {w : World} (h : ((run H 60 t w).any fun x => decide (x.1 = .ok .undef)) = true) : run H 60 t w = some (.ok .undef, res t w) := by
  unfold res
  cases e : run H 60 t w with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; obtain ⟨r, w'⟩ := x; have : r = .ok .undef := of_decide_eq_true h; subst this; rfl

/-! ## Glitch-free -/

/-- `a = writable(0)`, `x = derived(a, 1)`, `y = derived(a, 2)`, `d = derived([x, y, x], 3)` with a subscriber: the hypotheses of `once` hold, and `a.set(5)` calls the callback of `d` once, with `[6, 7, 6]`. -/
@[irreducible] def diamond : World := after (.writable (n 0) .undef fun _ => der (.one (.store 0)) (fn 1) (der (.one (.store 0)) (fn 2) (der (.array [.store 1, .store 2, .store 1]) (fn 3) (subs 3 (fn 5) done))))

theorem running {w : World} {s p : Nat} (h : ((w.store s).stop == some (.period p) && (w.per p).started && !w.log.contains (.closing p)) = true) : Running w s p := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem root {w : World} {s : Nat} {st : Value} (h : (w.store s).kind = .writable st) : Root w s := fun _ _ _ _ h' => by rw [h] at h'; cases h'

theorem direct {w : World} {a q : Nat} {U : Nat → Prop} (h : w.deps q = [.store a]) : Direct w U a q := by
  refine ⟨0, by rw [h]; rfl, fun i c h1 h2 => ?_⟩
  rw [h] at h1
  cases i with
  | zero => exact absurd rfl h2
  | succ i => simp at h1

theorem once_example : ∃ w', run H 60 (.call .user (.fn (.set 0)) [n 5]) diamond = some (.ok .undef, w') ∧
    (∃ l, w'.log = diamond.log ++ l ∧ (∀ q, (diamond.per q).store = 3 → q ≠ 0 → fnCalls l q = []) ∧
      ((fnCalls l 0 = [] ∧ ∀ d, d ∈ [1, 2, 1] → (w'.store d).value = (diamond.store d).value) ∨ fnCalls l 0 = [[1, 2, 1].map fun d => some (w'.store d).value])) ∧
    fnCalls (w'.log.drop diamond.log.length) 0 = [[some (n 6), some (n 7), some (n 6)]] := by
  have hR : Reach diamond := by unfold diamond; exact after_reach _ (by decide +kernel)
  obtain ⟨h1, h2, h3⟩ := check_ok hR (by decide +kernel)
  obtain ⟨w', hr, he⟩ : ∃ w', run H 60 (.call .user (.fn (.set 0)) [n 5]) diamond = some (.ok .undef, w') ∧ w' = res (.call .user (.fn (.set 0)) [n 5]) diamond := ⟨_, res_eq (by decide +kernel), rfl⟩
  have hroot : Root diamond 0 := root (st := .undef) (by decide +kernel)
  have hdir : ∀ d q, diamond.deps q = [.store 0] → Running diamond d q → ∃ q, Running diamond d q ∧ Direct diamond (fun _ => False) 0 q := fun d q h1 h2 => ⟨q, h2, direct h1⟩
  refine ⟨w', hr, once hR h1 h2 h3 (by decide +kernel) (a := 0) hroot (U := fun _ => False) ⟨id, fun _ h => h.elim⟩ (D := 3) (P := 0) (δ := [1, 2, 1]) (sg := false) (f := fn 3) (au := true) (by decide +kernel) (running (by decide +kernel)) (fun d hd => ?_) (fun i d hi => ?_) hr, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨by decide, .inr (hdir 1 1 (by decide +kernel) (running (by decide +kernel)))⟩
    · exact ⟨by decide, .inr (hdir 2 2 (by decide +kernel) (running (by decide +kernel)))⟩
    · exact ⟨by decide, .inr (hdir 1 1 (by decide +kernel) (running (by decide +kernel)))⟩
  · match i, hi with
    | 0, hi => cases hi; exact missed_ok (by decide +kernel)
    | 1, hi => cases hi; exact missed_ok (by decide +kernel)
    | 2, hi => cases hi; exact missed_ok (by decide +kernel)
  · subst he; decide +kernel

/-- `a = writable(0)`, `c = writable(3)`, `u = derived(c, 1)`, `x = derived(a, (v, set) => set(v + 1))`, `y = derived([a, u], ([v], set) => { set(v + 2); return` 5 `; })`, `z = derived(a, 1)`, `d = derived([x, c, y, z], 3)` with a subscriber: manual callbacks, one with a cleanup function, and dependencies on stores that do not depend on `a`. -/
@[irreducible] def mixed : World := after (.writable (n 0) .undef fun _ => .writable (n 3) .undef fun _ => der (.one (.store 1)) (fn 1) (der (.one (.store 0)) (fn 10) (der (.array [.store 0, .store 2]) (fn 11) (der (.one (.store 0)) (fn 1)
  (der (.array [.store 3, .store 1, .store 4, .store 5]) (fn 3) (subs 6 (fn 5) done))))))

/-- The hypotheses of `once` hold for `mixed` too, and `a.set(5)` calls the callback of `d` once, with `[6, 3, 7, 6]`. -/
theorem once_mixed_example : ∃ w', run H 60 (.call .user (.fn (.set 0)) [n 5]) mixed = some (.ok .undef, w') ∧
    (∃ l, w'.log = mixed.log ++ l ∧ (∀ q, (mixed.per q).store = 6 → q ≠ 0 → fnCalls l q = []) ∧
      ((fnCalls l 0 = [] ∧ ∀ d, d ∈ [3, 1, 4, 5] → (w'.store d).value = (mixed.store d).value) ∨ fnCalls l 0 = [[3, 1, 4, 5].map fun d => some (w'.store d).value])) ∧
    fnCalls (w'.log.drop mixed.log.length) 0 = [[some (n 6), some (n 3), some (n 7), some (n 6)]] := by
  have hR : Reach mixed := by unfold mixed; exact after_reach _ (by decide +kernel)
  obtain ⟨h1, h2, h3⟩ := check_ok hR (by decide +kernel)
  obtain ⟨w', hr, he⟩ : ∃ w', run H 60 (.call .user (.fn (.set 0)) [n 5]) mixed = some (.ok .undef, w') ∧ w' = res (.call .user (.fn (.set 0)) [n 5]) mixed := ⟨_, res_eq (by decide +kernel), rfl⟩
  have r0 : Root mixed 0 := root (st := .undef) (by decide +kernel)
  have hU : Aside mixed 0 (fun s => s = 1 ∨ s = 2) := by
    refine ⟨by decide, fun s hs ds sg f au e c hc => ?_⟩
    rcases hs with rfl | rfl
    · exact absurd e (root (w := mixed) (s := 1) (st := .undef) (by decide +kernel) ds sg f au)
    · rw [show (mixed.store 2).kind = .derived [.store 1] true (fn 1) true by decide +kernel] at e
      cases e; simp at hc; exact .inl hc
  have hy : mixed.deps 2 = [.store 0, .store 2] := by decide +kernel
  have dy : Direct mixed (fun s => s = 1 ∨ s = 2) 0 2 := by
    refine ⟨0, by rw [hy]; rfl, fun i c h1 h2 => ?_⟩
    rw [hy] at h1
    match i, h1, h2 with
    | 0, _, h2 => exact absurd rfl h2
    | 1, h1, _ => cases h1; exact .inr rfl
    | i + 2, h1, _ => simp at h1
  refine ⟨w', hr, once hR h1 h2 h3 (by decide +kernel) (a := 0) r0 hU (D := 6) (P := 0) (δ := [3, 1, 4, 5]) (sg := false) (f := fn 3) (au := true) (by decide +kernel) (running (by decide +kernel)) (fun d hd => ?_) (fun i d hi => ?_) hr, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨by decide, .inr ⟨1, running (by decide +kernel), direct (by decide +kernel)⟩⟩
    · exact ⟨by decide, .inl (.inl rfl)⟩
    · exact ⟨by decide, .inr ⟨2, running (by decide +kernel), dy⟩⟩
    · exact ⟨by decide, .inr ⟨4, running (by decide +kernel), direct (by decide +kernel)⟩⟩
  · match i, hi with
    | 0, hi => cases hi; exact missed_ok (by decide +kernel)
    | 1, hi => cases hi; exact missed_ok (by decide +kernel)
    | 2, hi => cases hi; exact missed_ok (by decide +kernel)
    | 3, hi => cases hi; exact missed_ok (by decide +kernel)
  · subst he; decide +kernel

/-! ## Unequal paths -/

/-- `a = writable(0)`, `b = derived(a, 1)`, `d = derived([a, b], 3)` with a subscriber, as in lib.store.derived.unequal-paths. -/
@[irreducible] def long : World := after (.writable (n 0) .undef fun _ => der (.one (.store 0)) (fn 1) (der (.array [.store 0, .store 1]) (fn 3) (subs 2 (fn 5) done)))

/-- The hypotheses of `twice` hold, and `a.set(5)` calls the callback of `d` twice, with `[5, 1]` and `[5, 6]`. -/
theorem twice_example : ∃ w', run H 60 (.call .user (.fn (.set 0)) [n 5]) long = some (.ok .undef, w') ∧
    (∃ l, w'.log = long.log ++ l ∧ (fnCalls l 0 = [[some (n 5), some (long.store 1).value]] ∧ (w'.store 1).value = (long.store 1).value ∨ fnCalls l 0 = [[some (n 5), some (long.store 1).value], [some (n 5), some (w'.store 1).value]])) ∧
    fnCalls (w'.log.drop long.log.length) 0 = [[some (n 5), some (n 1)], [some (n 5), some (n 6)]] := by
  have hR : Reach long := by unfold long; exact after_reach _ (by decide +kernel)
  obtain ⟨h1, h2, h3⟩ := check_ok hR (by decide +kernel)
  obtain ⟨w', hr, he⟩ : ∃ w', run H 60 (.call .user (.fn (.set 0)) [n 5]) long = some (.ok .undef, w') ∧ w' = res (.call .user (.fn (.set 0)) [n 5]) long := ⟨_, res_eq (by decide +kernel), rfl⟩
  refine ⟨w', hr, twice hR h1 h2 h3 (by decide +kernel) (a := 0) (b := 1) (D := 2) (P := 0) (q := 1) (ρ := 1) (σ := 3) (st := .undef) (sg := false) (sg' := true) (f := fn 3) (g := fn 1) (au := true) (au' := true) (by decide +kernel) (by decide +kernel) (by decide +kernel) (running (by decide +kernel)) (by decide +kernel) (running (by decide +kernel)) (missed_ok (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) hr, ?_⟩
  subst he; decide +kernel

/-- If `b` had a subscriber before `d`, it is recomputed before `d` gets the value of `a`, and the callback of `d` is called once, with the new values. -/
theorem once_after_example : fnCalls (after (.writable (n 0) .undef fun _ => der (.one (.store 0)) (fn 1) (der (.array [.store 0, .store 1]) (fn 3) (subs 1 (fn 5) (subs 2 (fn 5) (.call (.fn (.set 0)) [n 5] fun _ _ => done)))))).log 1 =
    [[some (n 0), some (n 1)], [some (n 5), some (n 6)]] := by decide +kernel

/-! ## Reentrant writes -/

/-- The calls of a function of user code. -/
def callsOf (i : Nat) (l : List Ev) : List (List Value) := l.filterMap fun | .call _ f args => if f = fn i then some args else none | _ => none

/-- The example of lib.store.derived.reentrant-write: `d = derived(a, 3)`; a subscriber of `a` that came before `d` calls `a.set(2)` when it receives 1; after `a.set(1)`, the callback was called with 1 and then with 2 (after the first call with 0), and the subscriber of `d` received 1 and then 2. -/
theorem reentrant_example : let w := after (.writable (n 0) .undef fun _ => der (.one (.store 0)) (fn 3) (subs 0 (fn 4) (subs 1 (fn 5) (.call (.fn (.set 0)) [n 1] fun _ _ => done))))
    fnCalls w.log 0 = [[some (n 0)], [some (n 1)], [some (n 2)]] ∧ callsOf 5 w.log = [[n 0], [n 1], [n 2]] ∧ (w.store 0).value = n 2 := by decide +kernel

/-- `a = writable(0)`, `d = derived(a, 3)` with a subscriber. -/
@[irreducible] def one : World := after (.writable (n 0) .undef fun _ => der (.one (.store 0)) (fn 3) (subs 1 (fn 5) done))

/-- `a` was written twice, with 1 and 2, and nothing was delivered yet: two notifications for `d` are queued. -/
@[irreducible] def queued : World := (((one.note (.call .user (.fn (.set 0)) [n 1])).publish 0 (n 1)).note (.call .user (.fn (.set 0)) [n 2])).publish 0 (n 2)

theorem queued_reach : Reach queued := by
  have h1 : Reach one := by unfold one; exact after_reach _ (by decide +kernel)
  have h2 : Reach (one.note (.call .user (.fn (.set 0)) [n 1])) := .tail h1 (.note _ _ trivial)
  have h3 : Reach ((one.note (.call .user (.fn (.set 0)) [n 1])).publish 0 (n 1)) := .tail h2 (.publish _ _ _ (by decide +kernel) (.inl ⟨.user, [n 1], (by decide +kernel), rfl⟩))
  unfold queued
  exact .tail (.tail h3 (.note _ (.call .user (.fn (.set 0)) [n 2]) trivial)) (.publish _ _ _ (by decide +kernel) (.inl ⟨.user, [n 2], (by decide +kernel), rfl⟩))

/-- The hypotheses of `in_order` and `reentrant_write` hold: the store has the value 2, and the callback is called with 1 first. -/
theorem in_order_example : (queued.store 0).value = n 2 ∧ ∃ w', run H 60 .drain queued = some (.ok .undef, w') ∧ (∃ l, w'.log = queued.log ++ l ∧ fnCalls l 0 = [[some (n 1)], [some (n 2)]]) ∧
    ∃ vs args l, w'.log = queued.log ++ .recv 0 0 (n 1) :: .sync 0 :: .call (.fn 0 vs) (fn 3) args :: l ∧ vs.length = 1 ∧ vs[0]? = some (some (n 1)) := by
  obtain ⟨w', hr, he⟩ : ∃ w', run H 60 .drain queued = some (.ok .undef, w') ∧ w' = res .drain queued := ⟨_, res_eq (by decide +kernel), rfl⟩
  refine ⟨(by decide +kernel), w', hr, (in_order queued_reach (check_ok queued_reach (by decide +kernel)).2.2 (a := 0) (P := 0) (ρ := 1) (st := .undef) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr).imp fun l h => ⟨h.1, h.2.trans (by decide +kernel)⟩, ?_⟩
  clear he
  have hc : (queued.per 0).cleanup = none := by decide +kernel
  rcases reentrant_write (H := H) queued_reach (sid := 1) (i := 0) (v := n 1) (p := 0) (f := fn 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun j hj hne => absurd hj (by have : (queued.deps 0).length = 1 := (by decide +kernel); omega)) (ds := [.store 0]) (sg := true) (au := true) (by decide +kernel) hr with
    ⟨g, _, _, h1, _⟩ | ⟨c, vs, args, l, h1, rfl | ⟨g, _, _, h2, _⟩, h3, h4, _⟩
  · rw [hc] at h1; cases h1
  · exact ⟨vs, args, l, by simpa using h1, h3, h4⟩
  · rw [hc] at h2; cases h2

/-! ## Stopped stores -/

theorem reach_run {H : User} {k : Nat} {t : Task} {w w' : World} {r : Res} (h : Reach w) (hp : Pre 0 w t) (hr : run H k t w = some (r, w')) : Reach w' :=
  Steps.trans h (run_steps k t h.inv (Nat.zero_le _) (Nat.zero_le _) hp hr).1

/-- The last subscriber of `d` leaves while the notifications are queued: the hypotheses of `lazy_unsubscribe` and of `stopped` hold; the delivery calls nothing. -/
theorem stopped_example : ∃ w1 w2, run H 60 (.unsub 0) queued = some (.ok .undef, w1) ∧ .over 0 ∈ w1.log ∧ w1.queue[w1.idx]? = some (1, n 1) ∧ run H 60 .drain w1 = some (.ok .undef, w2) ∧ run H 59 .drain (w1.pop.recv 0 0 (n 1)) = some (.ok .undef, w2) ∧
    w2.log = w1.log ++ [.recv 0 0 (n 1), .recv 0 0 (n 2)] := by
  have h1 : run H 60 (.unsub 0) queued = some (.ok .undef, res (.unsub 0) queued) := res_eq (by decide +kernel)
  have hR := reach_run queued_reach (t := .unsub 0) ⟨by decide +kernel, .inl (by decide +kernel)⟩ h1
  have ho := (lazy_unsubscribe (p := 0) queued_reach (sid := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h1).1
  have hq : (res (.unsub 0) queued).queue[(res (.unsub 0) queued).idx]? = some (1, n 1) := by decide +kernel
  have h2 : run H 60 .drain (res (.unsub 0) queued) = some (.ok .undef, res .drain (res (.unsub 0) queued)) := res_eq (by decide +kernel)
  exact ⟨_, _, h1, ho, hq, h2, (stopped (k := 58) hR ho hq (by decide +kernel) h2).1, by decide +kernel⟩

/-! ## Restart -/

/-- `d = derived(a, 9)` with a manual callback: `d.set(7)` while it has a subscriber; it stops, and starts again: the new subscriber receives 7. The subscriber before received initialValue, and then 7. -/
theorem restart_example : let w := after (.writable (n 0) .undef fun _ => .derived (.one (.store 0)) (fn 9) (n 3) fun _ => subs 1 (fn 5) (.call (.fn (.set 1)) [n 7] fun _ _ => .call (.fn (.unsub 0)) [] fun _ _ => subs 1 (fn 5) done))
    callsOf 5 w.log = [[n 3], [n 7], [n 7]] ∧ .over 0 ∈ w.log ∧ .opened 1 1 1 ∈ w.log := by decide +kernel

/-! ## A cleanup function that writes a dependency -/

/-- The exception of `glitch_free`: `d = derived([a, b], 7)`, whose cleanup function calls `b.set(5)`. After `a.set(1)`, sync finds nothing pending and calls the cleanup function; `b` marks its index, and the callback is then called while it is pending, with the old value of `b`; it is called again when the
    notification of `b` is delivered. -/
theorem cleanup_example : let w := after (.writable (n 0) .undef fun _ => .writable (n 0) .undef fun _ => der (.array [.store 0, .store 1]) (fn 7) (subs 2 (fn 5) (.call (.fn (.set 0)) [n 1] fun _ _ => done)))
    fnCalls w.log 0 = [[some (n 0), some (n 0)], [some (n 1), some (n 0)], [some (n 1), some (n 5)]] ∧
    (w.log.zipIdx.filterMap fun (e, i) => match e with | .call (.fn 0 _) _ _ => some (pendingAt (w.log.take i) 0 1) | _ => none) = [false, true, false] := by decide +kernel

end Examples
end Pkg20StdlibReactivity10
end SvelteStdlib
