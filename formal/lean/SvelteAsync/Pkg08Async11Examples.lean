/-
  Annex D.9 (SvelteAsync), work package 08-async-11: examples. The hypotheses of the theorems hold in reachable
  states of two small components, and each of the conditions that the theorems name does occur.

  `exP`: `let x = $derived(await q(a)); let d = $derived((getAbortSignal(), x + 1));`, `{await r(d)}`, `{await t(a)}`, an
  effect that calls `getAbortSignal()` and reads `x`, and `{#if x === 7}` with an effect that calls it.
  `exU`: a synchronous derived with a signal, read by an effect while `a` is 0.
-/
import SvelteAsync.Pkg08Async11Abort

namespace SvelteAsync.Pkg08Async11.Examples

def exP : Prog Nat where
  nS := 1
  init := fun _ => 0
  n := 6
  kind := fun
    | 0 => .asy
    | 1 => .sync
    | 2 => .asy
    | 3 => .asy
    | _ => .eff
  body := fun
    | 0 => .src 0 .ret
    | 1 => .sig (.nod 0 fun x => .ret (x + 1))
    | 2 => .nod 1 .ret
    | 3 => .src 0 .ret
    | 4 => .sig (.nod 0 .ret)
    | _ => .sig (.ret 0)
  par := fun
    | 5 => some (0, 7)
    | _ => none

def go (P : Prog Nat) (l : List (Input Nat)) (st : St Nat) : St Nat := l.foldl (step P) st

theorem go_reach {P : Prog Nat} : ∀ (l : List (Input Nat)) {st : St Nat}, Reach P st → Reach P (go P l st)
  | [], _, h => h
  | x :: l, _, h => go_reach l (.step x h)

/-- The mounted component: `x` is 5. -/
def m : St Nat := go exP [.settle 1 5, .settle 2 0, .settle 4 0] (mount exP)
theorem m_reach : Reach exP m := go_reach _ .mount

/-- `a = 1` (batch 6); `x` is 7 there, `d` and `r` are evaluated, and `t` is pending. -/
def u : St Nat := go exP [.update [(0, 1)], .settle 7 7] m
theorem u_reach : Reach exP u := go_reach _ m_reach

/-- `a = 2` (batch 11, whose view includes batch 6); `x` and `t` are pending. -/
def w : St Nat := go exP [.update [(0, 2)]] u
theorem w_reach : Reach exP w := go_reach _ u_reach

/-! ## async.derived.equal -/

theorem dep1 : DependsOnly exP 1 0 :=
  dependsOnly_of_reads (.sig (.nod (.inl rfl) fun _ => .ret _))

/-- `DependsOnly` is satisfiable, through a synchronous derived. -/
theorem dep2 : DependsOnly exP 2 0 :=
  dependsOnly_of_reads (.nod (.inr ⟨by decide, dep1⟩) fun _ => .ret _)

/-- The hypotheses of `derived_equal` hold together in a reachable state in which the current value of the derived is
    that of an open batch: `x` is 7 in batch 6, which the view of batch 11 includes, and 5 in the real world. -/
theorem equal_example : ∃ b ∈ w.bs, exP.kind 0 = .asy ∧ owner exP w 12 = some (b.id, 0) ∧
    (viewW exP w b).val 0 = some 7 ∧ b.w.val 0 = none ∧ w.com.val 0 = some 5 ∧
    ∃ s0 ∈ w.log, s0.node = 2 ∧ den exP s0.view 0 = some 7 ∧ cur (ctxOf exP w b) (accOf w b) 2 = some s0.ev := by
  decide +kernel

/-- Another value starts a new evaluation: the theorem is not true because nothing ever starts. -/
theorem unequal_example : ∃ s ∈ (step exP w (.settle 12 8)).log, (∀ t ∈ w.log, t.ev.id ≠ s.ev.id) ∧ s.node = 2 ∧ s.old.isSome = true := by
  decide +kernel

/-- The hypotheses of `derived_equal_input` hold after `a = 1`, before `x` settles with its committed value 5. -/
theorem equal_input_example : (∀ x, (go exP [.update [(0, 1)]] m).com.val 0 = some x → x = 5) ∧
    (∀ b ∈ (go exP [.update [(0, 1)]] m).bs, ∀ x, b.w.val 0 = some x → x = 5) ∧
    owner exP (go exP [.update [(0, 1)]] m) 7 = some (6, 0) ∧
    ∃ s0 ∈ (go exP [.update [(0, 1)]] m).log, s0.node = 2 ∧ den exP s0.view 0 = some 5 := by
  refine ⟨fun x h => ?_, fun b hb x h => ?_, by decide +kernel, by decide +kernel⟩
  · have h1 : (go exP [.update [(0, 1)]] m).com.val 0 = some 5 := by decide +kernel
    rw [h1] at h; exact (Option.some.inj h).symm
  · have h1 : ∀ b ∈ (go exP [.update [(0, 1)]] m).bs, b.w.val 0 = none := by decide +kernel
    rw [h1 b hb] at h; cases h

/-- `rerun_changed` speaks about evaluations that replace others: there are such. -/
theorem rerun_example : ∃ s ∈ u.log, s.node = 2 ∧ ∃ s0 ∈ u.log, s.old = some s0.ev := by decide +kernel

/-! ## async.abort.effect -/

/-- Signals of a synchronous derived across batches (`aborted_iff`): the committed evaluation 3 of `d` is aborted since
    batch 6 has evaluated `d` again, and the evaluation 9 of batch 6 is not. When `x` settles with 8 in batch 11, `d` is
    evaluated again in its view, 9 is aborted, and the two batches are merged. -/
theorem signal_example :
    (∃ s ∈ w.log, s.node = 1 ∧ s.ev.sig = true ∧ s.ev.id = 3 ∧ w.com.ev 1 = some s.ev) ∧ 3 ∈ w.ab ∧
    (∃ b ∈ w.bs, (b.w.ev 1).map (·.id) = some 9) ∧ 9 ∉ w.ab ∧ w.bs.length = 2 ∧
    9 ∈ (step exP w (.settle 12 8)).ab ∧ (step exP w (.settle 12 8)).bs.length = 1 := by decide +kernel

/-- A fork with `a = 3`, in whose view `x` is 9 and `d` has been evaluated again. -/
def f : St Nat := go exP [.fork [(0, 3)], .settle 7 9] m
theorem f_reach : Reach exP f := go_reach _ m_reach

/-- The fork has aborted nothing; its discard aborts its own evaluation of `d`, and its commit the replaced one. -/
theorem fork_example : (∃ b ∈ f.bs, b.fork = true ∧ ∃ e, b.w.ev 1 = some e ∧ e.sig = true ∧ e.id = 9) ∧ f.ab = [] ∧
    (step exP f (.discard 6)).ab = [9] ∧
    3 ∈ (go exP [.commit 6, .settle 8 0, .settle 10 0] f).ab ∧ (go exP [.commit 6, .settle 8 0, .settle 10 0] f).bs = [] := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · have h : ∃ b ∈ f.bs, b.fork = true ∧ ∃ e ∈ (b.w.ev 1).toList, e.sig = true ∧ e.id = 9 := by decide +kernel
    obtain ⟨b, hb, h1, e, he, h2⟩ := h
    exact ⟨b, hb, h1, e, by simpa using he, h2⟩
  · have h : (go exP [.commit 6, .settle 8 0, .settle 10 0] f).bs.length = 0 := by decide +kernel
    exact List.eq_nil_of_length_eq_zero h

/-- The commit of batch 6 runs the effect again and aborts the signal of its last run: the hypotheses of
    `effects_aborts` hold in a reachable state, and its second case occurs. -/
theorem effects_example : ∃ b ∈ (begin exP (go exP [.settle 8 0] u) (.settle 10 0)).bs,
    (∀ c ∈ (begin exP (go exP [.settle 8 0] u) (.settle 10 0)).bs, c.mrg = []) ∧
    ready exP (begin exP (go exP [.settle 8 0] u) (.settle 10 0)) b = true ∧
    ∃ i ∈ (commit exP (begin exP (go exP [.settle 8 0] u) (.settle 10 0)) b).ab,
      i ∉ (beforeEffects exP (begin exP (go exP [.settle 8 0] u) (.settle 10 0)) b).ab ∧
      i < (beforeEffects exP (begin exP (go exP [.settle 8 0] u) (.settle 10 0)) b).next := by decide +kernel

/-- The commit of `x = 7` shows the content of the block and runs its effect; the commit of `x = 8` destroys it. -/
def c7 : St Nat := go exP [.settle 8 0, .settle 10 0] u
def c8 : St Nat := go exP [.update [(0, 2)], .settle 14 8, .settle 15 0, .settle 17 0] c7
theorem c8_reach : Reach exP c8 := go_reach _ (go_reach _ u_reach)

/-- The hypotheses of `dead_aborted` hold in a reachable state. -/
theorem dead_example : ∃ s ∈ c8.log, s.ev.sig = true ∧ s.node = 5 ∧ ¬Lives exP c8 5 ∧ s.ev.id ∉ c7.ab := by
  have h : (∃ s ∈ c8.log, s.ev.sig = true ∧ s.node = 5 ∧ s.ev.id ∉ c7.ab) ∧ alive exP (c8.com.view exP) 5 = false ∧
      ∀ b ∈ c8.bs, alive exP ((viewW exP c8 b).view exP) 5 = false := by decide +kernel
  obtain ⟨⟨s, hs, h1, h2, h3⟩, h4, h5⟩ := h
  refine ⟨s, hs, h1, h2, ?_, h3⟩
  rintro (h | ⟨b, hb, h⟩)
  · rw [h4] at h; cases h
  · rw [h5 b hb] at h; cases h

def exU : Prog Nat where
  nS := 1
  init := fun _ => 0
  n := 2
  kind := fun | 0 => .sync | _ => .eff
  body := fun
    | 0 => .sig (.ret 0)
    | _ => .src 0 fun x => if x = 0 then .nod 0 .ret else .ret 1
  par := fun _ => none

/-- The hypotheses of `unread_aborted` hold after `a = 1`: the effect does not read the derived any more. -/
theorem unread_example : Reach exU (step exU (mount exU) (.update [(0, 1)])) ∧
    (∃ s ∈ (step exU (mount exU) (.update [(0, 1)])).log, s.node = 0 ∧ s.ev.sig = true) ∧
    ¬Read exU (step exU (mount exU) (.update [(0, 1)])) 0 ∧ (mount exU).ab = [] := by
  refine ⟨.step _ .mount, by decide +kernel, ?_, by decide +kernel⟩
  have h : isRead exU (step exU (mount exU) (.update [(0, 1)])) 0 = false := by decide +kernel
  rintro ⟨k, hk, e, he, q, hq, h1⟩
  have h2 : isRead exU (step exU (mount exU) (.update [(0, 1)])) 0 = true := by
    simp only [isRead, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨k, hk, e, he, q, hq, h1⟩
  rw [h] at h2; cases h2

end SvelteAsync.Pkg08Async11.Examples
