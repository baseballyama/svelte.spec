/-
  Annex D.1, package 07-reactivity-09: the hypotheses of the theorems are satisfiable. Each example applies a theorem to a
  program and a state that the machine computes.
-/
import SvelteReactivity.Pkg07Reactivity09Reqs

namespace SvelteReactivity.Pkg07Reactivity09.Examples

open SvelteReactivity SvelteReactivity.Pkg07Reactivity09

abbrev c : Cfg Nat := { undef := 0, eqv := fun a b => decide (a = b), truthy := fun v => decide (v ≠ 0) }

/-- An uncaught exception. -/
def thr : Except (Err Nat) Nat → Prog Nat := fun r => match r with | .ok v => .ret v | .error x => .throw x

/-- `let x = $state(0)` outside every reaction. -/
def s0 : St Nat := steps c 20 [.handler (.mkSrc 0 (fun _ => .ret 0))] (init c)

theorem s0_inv : Inv s0 := reachable_inv (cf := c) (n := 20) (t := .flush) (m := 0) |>.1

/-- A write of `x`, which the function did not create. -/
def bad : Prog Nat := .write false 0 1 thr

/-- `{#if (x = 1)}` throws at its mount: the hypotheses of `site_unsafe`. -/
example : (go c (2 + 3) (.exec ((Site.ifs [bad]).mount c false)) s0).2 = .error .unsafeMutation :=
  site_unsafe (n := 2) (m := 0) (i := 0) (v := 1) (st' := beginE s0.ne (newEff .block (conds c [bad]) s0)) s0_inv rfl (fun e h => by cases h) .here
    (by decide) rfl

/-- The same in a derived: `<p>{f()}</p>`, the hypotheses of `memo_unsafe`. -/
example : (go c (2 + 8) (.exec ((Site.tag bad).mount c true)) s0).2 = .error .unsafeMutation :=
  memo_unsafe (n := 2) (m := 0) (i := 0) (v := 1) (k := thr) s0_inv rfl rfl .here (by decide) rfl

/-- `{:else if}`: the hypotheses of `conds_next` hold for a condition that reads `x`. -/
example : Arrives c 3 (conds c [.read false (.src 0) thr, bad]) s0 2 (conds c [bad]) (record false (.src 0) s0) :=
  conds_next (v := 0) (.step rfl .here) rfl

/-- `$inspect(x).with(() => { y = 1 })`: two sources, and an eager effect that writes the second one if the first is not 0. -/
def s1 : St Nat := steps c 20 [.handler (.mkSrc 0 (fun _ => .mkSrc 0 (fun _ =>
  .mkEff .eager (.read false (.src 0) (fun r => match r with | .ok 0 => .ret 0 | _ => .write true 1 1 thr)) (fun _ => .ret 0))))] (init c)

theorem s1_inv : Inv s1 := reachable_inv (cf := c) (n := 20) (t := .flush) (m := 0) |>.1

/-- `x = 1` throws, and `x` is 1: the hypotheses of `eager_unsafe`. -/
example : Inv (wr 0 1 s1) ∧ (wr 0 1 s1).sval 0 = 1 ∧ ∃ s3, next c (go c 7) (.write false 0 1 thr) s1 = some (thr (.error .unsafeMutation), s3) :=
  eager_unsafe (n := 7) (l := 4) (m := 1) (e := 0) (es := []) (s1 := wr 0 1 s1) (u' := true) (j := 1) (w := 1) (k' := thr)
    (s2 := record false (.src 0) (beginE 0 (wr 0 1 s1))) s1_inv rfl (by decide) rfl .here
    ((Step.one (cf := c) (fl := false) (.wr 0 1 (by decide))).inv s1_inv) rfl rfl rfl (.step rfl .here) (by decide) rfl

/-- An effect that creates a source, reads it, writes it and reads it again: `let y = $state(0); y; y = 1; y`. -/
def own1 : Prog Nat := .mkSrc 0 (fun y => .read false (.src y) (fun _ => .write false y 1 (fun _ => .read false (.src y) thr)))

/-- A new effect with that function. -/
def s2 : St Nat := newEff .pre own1 s0

theorem s2_inv : Inv s2 := (Step.one (cf := c) (fl := false) (.newEff _ _)).inv s0_inv

/-- The events of its run. -/
def l2 : List (Ev Nat) := (go c 9 (.runE false 0) s2).1.log.drop s2.log.length

/-- The run writes only what it created, and leaves the effect clean: the hypotheses of `owned_writes_quiet`. -/
example : ((go c 9 (.runE false 0) s2).1.effs 0).status = .clean ∧ 0 ∉ (go c 9 (.runE false 0) s2).1.sched ∧ 0 ∉ (go c 9 (.runE false 0) s2).1.coll ∧
    ((go c 9 (.runE false 0) s2).1.effs 0).last = some s2.nr := by
  have hl : l2 = [.start 0 (.eff 0), .own 0 (.src 1), .read 0 (.src 1) false, .wrote (some 0) 1 1, .read 0 (.src 1) false] := rfl
  refine owned_writes_quiet (cf := c) (fl := false) (n := 8) (o := .unit) (l := l2) s2_inv rfl (.inr rfl) (by decide) rfl rfl ?_
  intro a i v h
  rw [hl] at h
  simp only [List.mem_cons, reduceCtorEq, Ev.wrote.injEq, false_or, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  decide

/-- `d = $derived(t ? y : 0)` and the effect `if (t) { let y = $state(0); d; $effect.pre(() => { y = 1 }); d } else d`, where source 0
  is `t` and `y` is source 1, the one that the second run creates. -/
def own2 : St Nat := steps c 40 [.handler (.mkSrc 0 (fun _ =>
    .mkDer (.read false (.src 0) (fun r => match r with | .ok 0 => .ret 0 | _ => .read false (.src 1) thr)) (fun _ =>
      .mkEff .pre (.read false (.src 0) (fun r => match r with
        | .ok 0 => readDer 0
        | _ => .mkSrc 0 (fun y => .read false (.der 0) (fun _ =>
            .mkEff .pre (.write false y 1 thr) (fun _ => readDer 0))))) (fun _ => .ret 0)))),
  .handler (.write false 0 1 thr)] (init c)

theorem own2_inv : Inv own2 := reachable_inv (cf := c) (n := 40) (t := .flush) (m := 0) |>.1

def l3 : List (Ev Nat) := (go c 30 (.runE true 0) own2).1.log.drop own2.log.length

/-- The second run of the effect: a child effect writes the source that the run created, which reaches the effect through a
  derived that its previous run read. The hypotheses of `owned_writes_quiet` hold, with dependencies of a previous run. -/
example : (own2.effs 0).deps ≠ [] ∧ (∃ v, Ev.wrote (some 1) 1 v ∈ l3) ∧ ((go c 30 (.runE true 0) own2).1.effs 0).status = .clean := by
  have hl : l3 = [.start 2 (.eff 0), .read 2 (.src 0) false, .own 2 (.src 1), .start 3 (.der 0), .read 3 (.src 0) false,
    .read 3 (.src 1) false, .read 2 (.der 0) false, .start 4 (.eff 1), .wrote (some 1) 1 1, .start 5 (.der 0),
    .read 5 (.src 0) false, .read 5 (.src 1) false, .read 2 (.der 0) false] := rfl
  refine ⟨by decide, ⟨1, by rw [hl]; simp⟩, (owned_writes_quiet (cf := c) (fl := true) (n := 29) (o := .unit) (l := l3) own2_inv rfl (.inl rfl)
    (by decide) rfl rfl ?_).1⟩
  intro a i v h
  rw [hl] at h
  simp only [List.mem_cons, reduceCtorEq, Ev.wrote.injEq, false_or, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  decide

/-- An effect that creates a source and a child effect that reads it. -/
def par : Prog Nat := .mkSrc 0 (fun y => .mkEff .pre (.read false (.src y) thr) (fun _ => .ret 0))

def s3 : St Nat := steps c 30 [.handler (.mkEff .pre par (fun _ => .ret 0))] (init c)

theorem s3_inv : Inv s3 := reachable_inv (cf := c) (n := 30) (t := .flush) (m := 0) |>.1

/-- After the source changes and a flush, the child has run again: the hypotheses of `child_reruns` and of `written_reruns`. -/
example : ∃ l, (go c 30 .flush (wr 0 1 s3)).1.log = (wr 0 1 s3).log ++ l ∧
    ((∃ r, Ev.start r (.eff 1) ∈ l) ∨ ((go c 30 .flush (wr 0 1 s3)).1.effs 1).dead = true ∨ Ev.fail 1 ∈ l) :=
  child_reruns (cf := c) (n := 30) (o := .unit) (r := 0) (r' := 1) s3_inv (by decide) rfl (by decide) (by decide) rfl (by decide) rfl rfl .refl rfl rfl

/-- The hypotheses of `flushed_current` hold for the child. -/
example : ((go c 30 .flush (wr 0 1 s3)).1.effs 1).status = .clean :=
  (flushed_current (cf := c) (n := 30) (o := .unit) ((Step.one (cf := c) (fl := false) (.wr 0 1 (by decide))).inv s3_inv) rfl rfl (c := 1) rfl (by decide) rfl).1

/-- The hypotheses of `write_schedules` hold for the child. -/
example : 1 ∈ (wr 0 1 s3).sched ∨ 1 ∈ (wr 0 1 s3).coll := (write_schedules (x := 1) s3_inv (by decide) rfl (by decide) rfl).2

/-- A derived that creates a source and reads it: the hypotheses of `owned_derived`. -/
example : ∃ F rest, (record false (.src 1) (newSrc 0 (beginD 0 (newDer own1 s0)))).runs = F :: rest ∧ F.id = 0 ∧ hasSig F.acc (.src 1) = false := by
  have hI : Inv (newDer own1 s0) := (Step.one (cf := c) (fl := false) (.newDer _)).inv s0_inv
  obtain ⟨⟨F, rest, h1, h2, h3, _⟩, _⟩ := owned_derived (cf := c) (n := 5) (m := 3) (p := own1) (d := 0) hI
    (.step rfl (.step rfl .here)) (s := .src 1) (by decide)
  exact ⟨F, rest, h1, h2, h3⟩

end SvelteReactivity.Pkg07Reactivity09.Examples
