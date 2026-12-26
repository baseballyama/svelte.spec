/-
  Annex D.1, package 06-props-09: the hypotheses of the theorems can hold together, and the theorems say something
  about programs in which `$inspect` and labels run. The memory is that of `Pkg06Props08Examples.lean`: a state proxy
  and a state variable (source 2) that holds 1.

  Clause references: sec-inspect-rune-client, sec-inspect-trace-runtime, sec-destroyeffect.
-/
import SvelteReactivity.Pkg06Props09TraceReqs
import SvelteReactivity.Pkg06Props08Examples

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props09.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08
open SvelteReactivity.StateExt.Cmd (XP)
open SvelteReactivity.Pkg06Props08.Examples (C w0 Ix setX hp σ0)

/-- `$inspect(x).with(cb)` in the function number 0 of an effect; the other functions are empty. -/
def B (b : Nat) : Pg XP := if b = 0 then .inspect Ix (fun _ => .done (.ok .undef)) else .done (.ok .undef)
def U0 (m : Mode) : U XP := ⟨C, m, B, fun _ => none, fun _ _ _ => []⟩
def dev : Mode := ⟨true, false⟩
def s0 : S XP := ⟨w0, [], [], 0, []⟩

/-- `mount` of a component with `$inspect(x).with(cb)`; `x = n` in an event handler; `unmount`. -/
def mountIt : Task XP := .code (.scope true (.inspect Ix (fun _ => .done (.ok .undef))) (fun _ => .done (.ok .undef)))
def write (n : Int) : Task XP := .code (.op (setX n) (fun _ => .done (.ok .undef)))
def unmount : Task XP := .code (.destroy 0 (fun _ => .done (.ok .undef)))

/-! ### `inspect_under`, `inspect_destroy`, `destroy_then` -/

/-- The state at the start of the instance script: the effect 0 of the component is active. -/
def sIn : S XP := ⟨w0, [⟨.root, none, false, none⟩], [], 0, []⟩
def s1 : S XP := (evalI (U0 dev) ⟨some 0, false⟩ Ix sIn).2

theorem evaluated : ∃ v, (evalI (U0 dev) ⟨some 0, false⟩ Ix sIn).1 = .ok v := by
  have h : isOk (evalI (U0 dev) ⟨some 0, false⟩ Ix sIn).1 = true := by decide +kernel
  revert h
  cases (evalI (U0 dev) ⟨some 0, false⟩ Ix sIn).1 with
  | ok v => exact fun _ => ⟨v, rfl⟩
  | error e => exact fun h => by cases h

theorem below : Under s1 0 0 := by
  obtain ⟨v, hv⟩ := evaluated
  exact inspect_under (U0 dev) rfl ⟨some 0, false⟩ Ix sIn (nd := ⟨.root, none, false, none⟩) rfl rfl rfl hv

/-- While the component exists, `x = 2` causes events of the `$inspect`; after `unmount`, `x = 3` causes none. -/
example : (history (U0 dev) 4 [write 2] s1).w.trace.length = s1.w.trace.length + 3 := by decide +kernel
theorem unmounted : (history (U0 dev) 4 [write 2, unmount] s1).isDead 0 = true := by decide +kernel
example : ∃ l, (history (U0 dev) 4 ([write 2, unmount] ++ [write 3, .flush]) s1).w.trace = (history (U0 dev) 4 [write 2, unmount] s1).w.trace ++ l ∧
    ∀ e ∈ l, ¬ e.of 0 := inspect_destroy (U0 dev) 4 [write 2, unmount] [write 3, .flush] s1 below unmounted
example : ((lowN (U0 dev) 4).destroy 0 .top s1).1 = none := by decide +kernel

/-! ### `callback_destroy`, `inspect_lifetime` -/

/-- Two effect roots with `$inspect(x).with(cb)`, whose callback destroys both roots at an update. -/
def UK : U XP := ⟨C, dev, B, fun _ => none, fun _ initial _ => if initial then [] else [0, 2]⟩
def both : Task XP := .code (.scope true (.inspect Ix (fun _ => .done (.ok .undef))) (fun _ =>
  .scope true (.inspect Ix (fun _ => .done (.ok .undef))) (fun _ => .done (.ok .undef))))
/-- The first write calls one callback, not two; the second write calls none. -/
example : (history UK 4 [both] s0).w.trace.length = 6 := by decide +kernel
example : (history UK 4 [both, write 2] s0).w.trace.length = 9 := by decide +kernel
example : (history UK 4 [both, write 2, write 3] s0).w.trace.length = 9 := by decide +kernel
example : (history (U0 dev) 4 [both, write 2] s0).w.trace.length = 12 := by decide +kernel
/-- Both roots are destroyed after the first write. -/
example : (history UK 4 [both, write 2] s0).isDead 0 = true ∧ (history UK 4 [both, write 2] s0).isDead 2 = true := by decide +kernel
/-- The state in which the first of the two callbacks runs satisfies the hypotheses of `callback_destroy` for the
  `$inspect` number 1, which is dirty and is not evaluated. -/
def sK : S XP := let s := history UK 4 [both] s0; { s with w := after C.E (setX 2) s.w }
example : (sK.w.insps[0]?).any (fun x => needs C.E sK.w x.rcd && decide (2 ∈ stops UK 0 x sK.w (runInsp C 0 x sK.w).2.h) && (runInsp C 0 x sK.w).1.isNone &&
    (stopAll (lowN UK 4).destroy (stops UK 0 x sK.w (runInsp C 0 x sK.w).2.h) ⟨some 1, false⟩ { sK with w := (runInsp C 0 x sK.w).2 }).1.isNone) = true ∧
    (sK.w.insps[1]?).any (fun y => needs C.E sK.w y.rcd) = true := by decide +kernel
example : ∃ l, (history (U0 dev) 4 [write 3, .flush] (history (U0 dev) 4 [write 2, unmount] s1)).w.trace =
    (history (U0 dev) 4 [write 2, unmount] s1).w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of 0 := by
  obtain ⟨v, hv⟩ := evaluated
  exact inspect_lifetime (U0 dev) rfl 4 ⟨some 0, false⟩ Ix sIn (nd := ⟨.root, none, false, none⟩) rfl rfl rfl hv (.tasks _ (.refl _)) unmounted (.tasks _ (.refl _))

/-- The hypothesis of `inspect_lifetime` that the effect is not destroyed when `$inspect` is evaluated is necessary: an
  effect function that destroys its root and then evaluates `$inspect(x).with(cb)`. The algorithms leave the new
  effect alive below a destroyed one (step 6 of sec-createeffect), and a later write calls the callback. -/
def US : U XP := ⟨C, dev, fun _ => .destroy 0 (fun _ => .inspect Ix (fun _ => .done (.ok .undef))), fun _ => none, fun _ _ _ => []⟩
def late : Task XP := .code (.scope true (.effect 0 (fun _ => .done (.ok .undef))) (fun _ => .done (.ok .undef)))
example : (history US 4 [late, .flush] s0).isDead 0 = true ∧ (history US 4 [late, .flush] s0).isDead 1 = true := by decide +kernel
example : (history US 4 [late, .flush, write 2] s0).w.trace.length = (history US 4 [late, .flush] s0).w.trace.length + 3 := by decide +kernel

/-! ### `rerun_silent` -/

/-- A user effect 0 whose function evaluated a component, the effect 1, with `$inspect`, the effect 2. -/
def s2 : S XP := { s1 with
  w := { s1.w with effs := [⟨0, ⟨[2], w0.cur, false⟩⟩] }
  nodes := [⟨.user 0, none, false, none⟩, ⟨.comp, some 0, false, none⟩, ⟨.insp 0, some 1, false, none⟩] }

theorem below2 : Under s2 1 0 :=
  .step (nb := ⟨.insp 0, some 1, false, none⟩) (b := 2) (na := ⟨.comp, some 0, false, none⟩) rfl rfl rfl rfl rfl (by decide)
    (.here (nd := ⟨.insp 0, some 1, false, none⟩) rfl rfl rfl (by decide +kernel))
example : (killAll (lowN (U0 dev) 4).destroy (s2.kids 0) ⟨some 0, false⟩ s2).1 = none := by decide +kernel
/-- The new run evaluates `$inspect` again: events are added, but none of the old `$inspect` number 0. -/
example : (runE (U0 dev) (lowN (U0 dev) 4) 0 0 ⟨0, ⟨[2], w0.cur, false⟩⟩ s2).2.w.trace.length = s2.w.trace.length + 4 := by decide +kernel

/-! ### `inspect_orphan`, `inspect_valid`, `init_valid` -/

example : Cur.top.ae = none ∧ s0.free.w.h.rx = none := ⟨rfl, rfl⟩
/-- The handler that evaluates `$inspect(x).with(cb)` directly shows the exception, and there is no other event. -/
example : ((history (U0 dev) 4 [.code (.inspect Ix (fun r => match r with
    | .error (.rt c) => .say [.prim (.str c)] (.done (.ok .undef))
    | _ => .done (.ok .undef)))] s0).w.trace.map (fun e => match e with | .say vs _ => vs | _ => [])) = [[.prim (.str "effect_orphan")]] := by decide +kernel
example : (history (U0 dev) 4 [mountIt] s0).w.trace.length = 3 := by decide +kernel

/-! ### `production`, `inspect_value_anywhere` -/

example : (history (U0 ⟨false, false⟩) 4 [mountIt, write 2] s0).w.trace.length = 0 := by decide +kernel
example : (U0 ⟨false, false⟩).mode.dev = false ∧ s0.w.ders = [] := ⟨rfl, rfl⟩

/-! ### Labels -/

/-- The label expression `(console.log(x), 'f')`: it reads the state variable `x` and writes to the console. -/
def label : Pg XP := .op (getVar 2) (fun r => match r with
  | .ok v => .say [v] (.done (.ok (.prim (.str "f"))))
  | .error _ => .say [] (.done (.ok .undef)))

theorem label_obeys : Obeys label :=
  ⟨fun h hu => (quiet_getVar 2 h hu).1, fun r => by cases r <;> trivial⟩

/-- Only lines on the console. -/
def Says (l : List (Ev XP)) : Prop := ∀ e ∈ l, ∃ vs h, e = .say vs h

theorem mark_nil {r : Pkg06Props08.Rec XP} : r.mark [] = r := by
  obtain ⟨d, f, b⟩ := r
  simp [Pkg06Props08.Rec.mark]

/-- A read of a variable in `untrack` changes nothing (sec-untrack, sec-get). -/
theorem read_untracked (m : Mode) (L : Low XP) (x : Nat) (c : Cur) (s : S XP) (hu : s.w.h.untrack = true) (hd : s.w.ders = []) :
    (opS (U0 m) L (getVar x) c s).2 = s := by
  have hm : getVar x s.w.h = .peek x (fun v => .ret (.ok (decode (M.resolve s.w.h x v)) s.w.h)) := by
    show M.bind (M.getS x) (fun v => M.pure (decode v)) s.w.h = _
    unfold M.bind M.getS
    rw [ite_eq_left (Or.inl hu)]
    rfl
  have ha : after C.E (getVar x) s.w = s.w := by
    unfold after
    rw [hm]
    obtain ⟨⟨h, σ, ders, insps, effs, d, n, reads, t⟩, _, _, _, _⟩ := s
    dsimp only at hd
    subst hd
    simp [Prg.exec, changes, derive, Prg.Act.tracked, mark_nil, Res.mem]
  unfold opS
  dsimp only
  rw [ite_eq_left (Or.inl (by rw [hm]; rfl)), show (U0 m).C = C from rfl, ha]
  clear ha hm
  obtain ⟨⟨h0, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := s
  cases h0
  rfl

theorem label_neutral (m : Mode) : Neutral (U0 m) Says label := by
  intro n c s hu hd
  have h := read_untracked m (lowN (U0 m) n) 2 c s hu hd
  unfold label
  unfold runPg
  dsimp only
  rw [h]
  generalize (opS (U0 m) (lowN (U0 m) n) (getVar 2) c s).1 = r
  cases r with
  | ok v => exact ⟨_, [.say [v] _], _, _, rfl, fun e he => ⟨_, _, List.mem_singleton.mp he⟩⟩
  | error e => exact ⟨_, [.say [] _], _, _, rfl, fun e he => ⟨_, _, List.mem_singleton.mp he⟩⟩

/-- A traced function that reads `x`, called in an event handler: the label is evaluated once, one line is added in
  development mode, and none in production mode or without `$inspect.trace`. -/
def callIt : Task XP := .code (.traced (.op (getVar 2) (fun _ => .done (.ok .undef))) label .done)
theorem callIt_labels (m : Mode) : ∀ t ∈ [callIt], t.Labels (Neutral (U0 m) Says) := by
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact ⟨label_neutral m, fun _ => trivial, ⟨fun r => by cases r <;> trivial, fun _ => trivial⟩⟩
theorem B_labels (m : Mode) : ∀ b, Labels (Neutral (U0 m) Says) ((U0 m).B b) := by
  intro b
  show Labels _ (B b)
  unfold B
  split
  · exact fun _ => trivial
  · trivial
example : (history (U0 dev) 4 [callIt] s0).w.trace.length = 1 ∧ (history (U0 ⟨false, false⟩) 4 [callIt] s0).w.trace.length = 0 ∧
    (history ((U0 dev).map strip) 4 [callIt.map strip] s0).w.trace.length = 0 := by decide +kernel
example : (history (U0 dev) 4 [callIt] s0).tl = [.call 0, .body 0 true, .label 0, .out 0] := by decide +kernel
example : (history (U0 ⟨false, false⟩) 4 [callIt] s0).tl = [.call 0, .body 0 true] := by decide +kernel
example : (history (U0 ⟨true, true⟩) 4 [callIt] s0).tl = [.call 0, .body 0 true] := by decide +kernel
/-- A body that throws: the label is not evaluated. -/
example : (history (U0 dev) 4 [.code (.traced (.done (.error .typeError)) label .done)] s0).tl = [.call 0, .body 0 false] := by decide +kernel

/-- The body of an `async` function that awaits and then writes to the console. -/
def asyncBody : Pg XP := .later (.say [] (.done (.ok .undef))) (.done (.ok (.prim (.str "promise"))))
example : Returns asyncBody := rfl
example : (history (U0 dev) 4 [.code (.traced asyncBody label .done), .micro] s0).tl = [.call 0, .body 0 true, .label 0, .out 0] := by decide +kernel

end SvelteReactivity.Pkg06Props09.Examples
