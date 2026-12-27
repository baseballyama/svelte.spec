/-
  Annex D.9 (SvelteAsync), package 04-state-12: the hypotheses of the theorems of `Pkg04State12Thm.lean` hold in runs, checked at build
  time, and what the reactions show there.
-/
import SvelteAsync.Pkg04State12Thm

namespace SvelteAsync.Pkg04State12.Examples

open SvelteReactivity (Sig)

/-- One source with the value 1, and `{await f(s0)}`. -/
def A : App Int :=
  { g := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }, init := fun _ => 1, nA := 1,
    areq := fun _ => .read (.src 0) .pure, nodes := [.aexp 0] }

/-- `s0`, throwing when it is negative. -/
def need : Arg Int := .read (.src 0) (fun v => if v < 0 then .throw v else .ret v)

/-- `{$state.eager(need(s0))}`, `{s0}`, `{s0 + $state.eager(s0)}`, and `{#if s0 > 0}{$state.eager(need(s0))}{/if}`. -/
def T : Nat → Rx Int
  | 0 => ⟨fun _ => true, .eager need .ret⟩
  | 1 => ⟨fun _ => true, .read (.src 0) .ret⟩
  | 2 => ⟨fun _ => true, .read (.src 0) (fun a => .eager (.read (.src 0) .ret) (fun b => .ret (a + b)))⟩
  | _ => ⟨fun o => decide (o (.src 0) > 0), .eager need .ret⟩

/-- After mounting and the fulfillment of the first promise. -/
def es1 : ESt Int := estep A T (einit A T) (.resolve ⟨0, 0, 0⟩ 100)
/-- `s0 = 2`: the batch waits for the promise of `f(2)`. -/
def es2 : ESt Int := estep A T es1 (.update 1 [(0, 2)])
/-- `s0 = -1` instead. -/
def es3 : ESt Int := estep A T es1 (.update 1 [(0, -1)])
/-- The promise of `f(2)` fulfills. -/
def es4 : ESt Int := estep A T es2 (.resolve ⟨1, 0, 0⟩ 200)

/-- What the reactions show, and how often they have run. -/
def look (es : ESt Int) : List (Option (Option Int × Nat)) :=
  (List.range 4).map (fun i => (es.rs i).map (fun r => (r.last.out.toOption, r.runs)))

theorem reach1 : EReach A T es1 := .step _ .init

example : look (einit A T) = [none, none, none, none] := by decide +kernel
example : look es1 = [some (some 1, 1), some (some 1, 1), some (some 2, 1), some (some 1, 1)] := by decide +kernel
/-- While the batch waits, `$state.eager` shows 2 and the plain read 1. -/
example : look es2 = [some (some 2, 2), some (some 1, 1), some (some 3, 2), some (some 2, 2)] := by decide +kernel
/-- The evaluation with -1 throws, and the content stays as it is. -/
example : look es3 = [some (some 1, 2), some (some 1, 1), some (some 0, 2), some (some 1, 2)] := by decide +kernel
/-- The batch is committed. -/
example : look es4 = [some (some 2, 2), some (some 2, 2), some (some 4, 3), some (some 2, 2)] := by decide +kernel

theorem waits_of {st : St Int} {t : Nat} (h : (st.bs.any (fun b => !b.fork && b.ids.contains t)) = true) : Waits st t := by
  obtain ⟨b, h1, h2⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h2
  exact ⟨b, h1, h2.1, h2.2⟩

theorem some_of {α β : Type} {f : α → β} {o : Option α} {y : β} (h : o.map f = some y) : ∃ r, o = some r ∧ f r = y :=
  Option.map_eq_some_iff.mp h

/-- The hypotheses of `no_pending`, `pending_shows`, `pending_until`, `failed_read` and `failed_unchanged`. -/
example : (∀ b ∈ es1.st.bs, b.fork = true) ∧ es1.st.clock ≤ 1 ∧ Waits es2.st 1 ∧ Waits es3.st 1 :=
  ⟨by decide +kernel, by decide +kernel, waits_of (by decide +kernel), waits_of (by decide +kernel)⟩

/-- `failed_unchanged` on the content of the block, whose condition does not hold with the latest value. -/
example : ∃ r', es3.rs 3 = some r' ∧ r'.last.out.toOption = some 1 := by
  obtain ⟨r, hr, ho⟩ : ∃ r, es1.rs 3 = some r ∧ r.last.out.toOption = some 1 := some_of (by decide +kernel)
  have hx : ∃ x, need.eval (lat A (estep A T es1 (.update 1 [(0, -1)])).st) = .error x := by
    cases h : need.eval (lat A (estep A T es1 (.update 1 [(0, -1)])).st) with
    | error x => exact ⟨x, rfl⟩
    | ok v =>
      have : (need.eval (lat A (estep A T es1 (.update 1 [(0, -1)])).st)).toOption = none := by decide +kernel
      rw [h] at this; cases this
  obtain ⟨x, hx⟩ := hx
  obtain ⟨r', h1, h2⟩ := failed_unchanged A rfl T reach1 (by decide +kernel) (t := 1) (by decide +kernel) [(0, -1)]
    (waits_of (by decide +kernel)) hr (j := 3) rfl hx
  exact ⟨r', h1, by rw [h2, ho]⟩

/-- Two sources and no async work: an update is committed at once. -/
def B : App Int := { A with nA := 0, nodes := [] }
def fs1 : ESt Int := estep B T (einit B T) (.update 1 [(0, 2)])

/-- The hypotheses of `once`, and what it says: one run, which reads 2 twice. -/
example : (einit B T).st.clock ≤ 1 ∧ ¬ Waits fs1.st 1 ∧ (0, (2 : Int)) ∈ dedup [(0, (2 : Int))] ∧ sigma B (einit B T).st 0 ≠ 2 ∧
    ((einit B T).rs 2).map (fun r => (decide ((Sig.src 0, 1) ∈ r.last.deps), r.runs)) = some (true, 1) ∧
    (fs1.rs 2).map (fun r => (r.runs, r.last.out.toOption)) = some (2, some 4) :=
  ⟨by decide +kernel, (fun ⟨b, h, _⟩ => by
    have : fs1.st.bs.length = 0 := by decide +kernel
    rw [List.length_eq_zero_iff.mp this] at h; cases h), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `no_pending_updated`: without a pending batch, `$state.eager(need(s0))` shows the value written. -/
example : (∀ b ∈ fs1.st.bs, b.fork = true) ∧ (fs1.rs 0).map (fun r => r.last.out.toOption) = some (some 2) := ⟨by decide +kernel, by decide +kernel⟩

/-- A handler that reads after its own write: `s0 = 5; log($state.eager(s0)); s0 = $state.eager(s0) + 1`. -/
def handler : List (Stm Int) :=
  [.set 0 (.ret 5), .log (.eager (.read (.src 0) .ret) .ret), .set 0 (.eager (.read (.src 0) .ret) (fun v => .ret (v + 1)))]

example : (hstep A T es1 1 handler).2.log = [5] ∧ (hstep A T es1 1 handler).2.ws = [(0, 5), (0, 6)] ∧
    look (hstep A T es1 1 handler).1 = [some (some 6, 2), some (some 1, 1), some (some 7, 2), some (some 6, 2)] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `every_position` and `pending_position` for the third reaction, `s0 + $state.eager(s0)`, while the batch waits: the code that it amounts to
  is `s0 + 2`, which gives 3 in the view of before. -/
example : (((T 2).code.known (lat A es2.st)).run true (cur A es2.st) (fun _ => 0)).out.toOption = some 3 := by decide +kernel
/-- And with -1, for which `need(s0)` throws, the first reaction amounts to `need(s0)`. -/
example : (((T 0).code.known (lat A es3.st)).run true (cur A es3.st) (fun _ => 0)).deps = [(.src 0, 1)] := by decide +kernel

/-- The hypotheses of `once_signal`. -/
example : cur B fs1.st (.src 0) ≠ cur B (einit B T).st (.src 0) := by decide +kernel

/-- `Code.Plain` and `queued` have both cases. -/
example : (T 1).code.Plain ∧ ¬ (T 0).code.Plain := ⟨fun _ => trivial, id⟩

end SvelteAsync.Pkg04State12.Examples
