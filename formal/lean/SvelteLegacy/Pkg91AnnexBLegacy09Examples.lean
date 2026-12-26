/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-09): a program and states that satisfy the hypotheses of the
  theorems of `Pkg91AnnexBLegacy09Reqs`, so that these are not vacuous, and cases in which a hypothesis
  fails and the conclusion with it.
-/
import SvelteLegacy.Pkg91AnnexBLegacy09Reqs

namespace SvelteLegacy.Pkg91AnnexBLegacy09.Examples

open SvelteLegacy.Pkg91AnnexBLegacy09

/-- An input with `on:` directives around a binding and an action, in a `div` with a capture listener; a
    `video`; `svelte:window` with listeners for `wheel` with and without `nonpassive`, and a `trusted` one. The
    user agent has passive defaults for `wheel` on the Window. Function 0 reads the variable 1, function 1
    cancels the event, function 2 assigns the variable 0. -/
def P : Prog :=
  { runes := true, isState := fun x => x != 2
    fns := fun u => match u with
      | 0 => [.read 1]
      | 1 => [.preventDefault]
      | 2 => [.set 0 (.fn 0)]
      | _ => []
    units := [
      { specials := [(.window, [.on "wheel" [.nonpassive] (.fn 1), .on "ping" [.trusted, .trusted] (.fn 0)])],
        els := [⟨"div", none, [.on "input" [.capture] (.fn 0)]⟩,
          ⟨"input", some 0, [.on "input" [] (.fn 0), .use, .bind "input" 1, .on "input" [] (.var 0)]⟩] },
      { specials := [], els := [⟨"video", none, [.on "play" [] (.fn 0), .on "wheel" [.passive] (.fn 1)]⟩] },
      { specials := [(.window, [.on "wheel" [] (.fn 1)])],
        els := [⟨"p", none, [.on "ping" [] (.var 2)]⟩] }]
    impl := ⟨false, false, fun ty t => ty == "wheel" && t == .window⟩ }

/-- The variables: 0 is the function 0, 1 the String `old`. -/
def vars : Nat → Val
  | 0 => .fn 0
  | 1 => .str "old"
  | _ => .null

/-- The state after the units 0 and 1 are instantiated. -/
def st : St := steps P (St.init vars) [.create 0, .create 1]

theorem reachSt : Reach P st := ⟨vars, _, rfl⟩

/-- The user typed `new` into the input element. -/
def typed : Event := ⟨"input", .el 0 1, true, false, false, fun _ => .str "new"⟩

def ev (ty : String) (t : Tgt) (trusted : Bool) : Event := ⟨ty, t, true, true, trusted, fun _ => .undef⟩

/-- The hypotheses about a directive of an element (`on_element`, `on_before_binding`, `on_after_binding`,
    `on_multiple`). -/
theorem hostInput : ∃ ds, HostOf P st 0 (.el 1) vars (.el 0 1) false ds ∧
    ds[0]? = some (.on "input" [] (.fn 0)) ∧ ds[2]? = some (.bind "input" 1) ∧
    ds[3]? = some (.on "input" [] (.var 0)) := ⟨_, ⟨_, 0, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The listeners of the element are in source order although it has an action. -/
example : (st.lis.filter fun l => decide (l.tgt = .el 0 1)).map (·.id) =
    [.dir 0 (.el 1) 0, .dir 0 (.el 1) 2, .dir 0 (.el 1) 3] := by decide +kernel

/-- The capture listener of the parent, then the handler before the binding, which sees `old`, then the one after
    it, which sees `new`: also what `on_before_binding`, `on_after_binding`, `on_multiple` and
    `capture_first` say. -/
example : (step P st (.fire typed)).log =
    [.call (.dir 0 (.el 0) 0) 0 (.el 0 0) [.event] 1, .read 1 (.str "old"),
      .call (.dir 0 (.el 1) 0) 0 (.el 0 1) [.event] 2, .read 1 (.str "old"),
      .call (.dir 0 (.el 1) 3) 0 (.el 0 1) [.event] 2, .read 1 (.str "new"), .done false] := by
  decide +kernel

/-- `NotStopped` holds for every turn of a dispatch in which nothing stops the event. -/
theorem notStopped_of {P : Prog} {st : St} {ev : Event} {l : Lis} {before same later after : List Lis}
    (ht : Turn P st ev l before same later after)
    (h : ((plan P st ev).foldl (run P ev) (start st)).stop = false) : NotStopped P st ev before same := by
  have e : plan P st ev = (before ++ same) ++ (l :: later ++ after) := by rw [ht.plan]; simp
  rw [e, List.foldl_append] at h
  have h1 : ((before ++ same).foldl (run P ev) (start st)).stop = false := by
    cases x : ((before ++ same).foldl (run P ev) (start st)).stop with
    | false => rfl
    | true => rw [runs_stop P ev _ _ x] at h; cases h
  constructor
  · cases x : (before.foldl (run P ev) (start st)).stop with
    | false => rfl
    | true => rw [List.foldl_append, runs_stop P ev _ _ x] at h1; cases h1
  · unfold turnSt
    cases x : ((before ++ same).foldl (run P ev) (start st)).imm with
    | false => rfl
    | true => rw [runs_wf P ev _ (start st) (by simp [start]) x] at h1; cases h1

example : ((plan P st typed).foldl (run P typed) (start st)).stop = false := by decide +kernel

/-- `Keeps`: no function of the program assigns the variable 1. -/
example (ls : List Lis) (h : ∀ l ∈ ls, ∀ y, l.body = .bind y → y ≠ 1) : Keeps P typed 1 ls :=
  keeps_of (fun u v h => by simp only [P] at h; split at h <;> simp at h) ls h

/-- `handler_current`: `on:input={x0}` calls the function assigned last. -/
example : P.fresh (.var 0) = true ∧
    callsOf (.dir 0 (.el 1) 3) (steps P st [.assign 0 (.fn 3), .fire typed]).log =
      [.call (.dir 0 (.el 1) 3) 3 (.el 0 1) [.event] 2] := by decide +kernel

/-- `media_removed`: the video calls its handler while it exists, and not after its destruction. -/
example : st.insts[1]?.map (fun i => (i.unit, i.live)) = some (1, true) ∧
    callsOf (.dir 1 (.el 0) 0) (step P st (.fire (ev "play" (.el 1 0) false))).log ≠ [] ∧
    callsOf (.dir 1 (.el 0) 0) (steps P st [.destroy 1, .fire (ev "play" (.el 1 0) false)]).log = [] := by
  decide +kernel

/-- Without `removes`, the listeners of another element stay: legacy.on.teardown-media is about media elements
    only. -/
example : callsOf (.dir 0 (.el 1) 0) (steps P st [.destroy 0, .fire typed]).log ≠ [] := by decide +kernel

/-- `special_called`, `special_removed`, `trusted_only`, `trusted_accepts`: an event that bubbles to the Window. -/
example : callsOf (.dir 0 (.special 0) 1) (step P st (.fire (ev "ping" (.el 1 0) true))).log =
      [.call (.dir 0 (.special 0) 1) 0 .window [.event] 3] ∧
    callsOf (.dir 0 (.special 0) 1) (step P st (.fire (ev "ping" (.el 1 0) false))).log = [] ∧
    callsOf (.dir 0 (.special 0) 1) (steps P st [.destroy 0, .fire (ev "ping" .window true)]).log = [] := by
  decide +kernel

/-- `nonpassive_option`, `nonpassive_prevents`: a listener for `wheel` on the Window can cancel the event with
    `nonpassive`, and cannot without it when the user agent has passive defaults. -/
example : (step P st (.fire (ev "wheel" .window false))).log.getLast? = some (.done true) ∧
    (steps P (St.init vars) [.create 2, .fire (ev "wheel" .window false)]).log.getLast? =
      some (.done false) := by decide +kernel

/-- `passive_dispatch`: the only listener that the event reaches is passive. -/
example : (plan P (steps P (St.init vars) [.create 1]) (ev "wheel" (.el 0 0) false)).map
      (Lis.isPassive P) = [true] ∧
    (steps P (St.init vars) [.create 1, .fire (ev "wheel" (.el 0 0) false)]).log.getLast? =
      some (.done false) := by decide +kernel

/-- `capture_first`: an event that does not bubble. -/
example : ((plan P st { typed with bubbles := false }).map (·.id)).head? = some (.dir 0 (.el 0) 0) := by
  decide +kernel

/-- `duplicate_once` changes this program: `trusted` is given twice. -/
example : (P.units.map (Unt.mapDirs (Dir.mapMods List.eraseDups))).map (·.specials) ≠
    P.units.map (·.specials) := by decide +kernel

/-- `runes_same` applies to the program with the units 0 and 1, whose only identifier is state. -/
example : ∀ u ∈ P.units.take 2, ∀ ty mods he, Dir.on ty mods he ∈ u.dirs →
    P.impl.rereads = true ∨ he.steady P.isState P.inModule = true := by
  intro u hu ty mods he h
  simp only [P, List.take, List.mem_cons, List.not_mem_nil, or_false] at hu
  right
  rcases hu with rfl | rfl <;> simp [Unt.dirs] at h
  · rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  · rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide

/-- `HE.steady` for a call that reads state, and not for one that reads the variable 2. -/
example : (HE.call (.var 0)).steady P.isState P.inModule = true ∧
    (HE.cond 0 (.call (.var 2)) .null).steady P.isState P.inModule = false ∧
    (HE.cond 0 (.var 2) .null).steady P.isState P.inModule = true := by decide +kernel

/-- Its hypothesis is needed: an identifier of a variable that is not state in runes mode, for an
    implementation that reads it when the element is created (Annex E). -/
example : callsOf (.dir 0 (.el 0) 0)
      (steps P (St.init vars) [.create 2, .assign 2 (.fn 0), .fire (ev "ping" (.el 0 0) false)]).log = [] ∧
    callsOf (.dir 0 (.el 0) 0) (steps { P with runes := false } (St.init vars)
      [.create 2, .assign 2 (.fn 0), .fire (ev "ping" (.el 0 0) false)]).log ≠ [] := by decide +kernel

end SvelteLegacy.Pkg91AnnexBLegacy09.Examples
