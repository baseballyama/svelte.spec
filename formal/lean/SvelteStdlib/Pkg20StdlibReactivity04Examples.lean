/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-04: programs that satisfy the hypotheses of
  the theorems of Pkg20StdlibReactivity04Proofs.lean, and `written_nested`: the algorithm of
  sec-createinstancesource as it is printed (`Rule.written`) breaks lib.reactivity.owned.effect.
-/
import SvelteStdlib.Pkg20StdlibReactivity04Proofs

set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity04

/-- A small host. The programs below use maps and search params, whose contents do not come from the host
    (the serializer gives one string, so only the methods of search params themselves are of interest). -/
def exEnv (rule : Rule) : Env Unit where
  url := { get := fun _ _ => "", set := fun _ _ _ => (), host := fun _ => "", origin := fun _ => "", href := fun _ => "",
           parseQ := fun _ => [], ser := fun _ => "", sortL := id }
  dres _ _ t := t.val
  dset _ _ t := (t, .undef)
  async := false
  bump := false
  rule := rule

/-- The code after a constructor: `f` gets the number of the instance. -/
def Code.withNew (i : Init Unit) (f : Nat → Code Unit) : Code Unit :=
  .new i fun | .ok (.val (.ref n)) => f n | _ => .ret .undef

/-- The calls in order. -/
def Code.calls (o : Nat) : List Call → Code Unit
  | [] => .ret .undef
  | a :: l => .call o a fun _ => Code.calls o l

def exMap : Init Unit := .map [(.num 1, .num 10)]

/-- `$effect(() => { const m = new SvelteMap([[1, 10]]); $derived(m.get(1)) is read; m.get(1); m.set(1, 20) })`. -/
def exNested : Stmt Unit := .effect .user true fun _ => Code.withNew exMap fun o =>
  .run .derived true (Code.calls o [.read (.get (.num 1))]) fun _ => Code.calls o [.read (.get (.num 1)), .set (.num 1) (.num 20)]

def exRun (rule : Rule) (p : List (Stmt Unit)) : Sys Unit := Sys.run (exEnv rule) Sys.init p

/-- **The printed rule breaks lib.reactivity.owned.effect.** The effect creates a map, a derived reads a key
    of it first, then the effect reads the key and writes it. With the owner of
    sec-createinstancesource as printed, a write of the run on its own map schedules it again, in every one of the
    passes of the flush, which does not end; with the corrected rule it runs once. -/
theorem written_nested :
    (Sys.init.step (exEnv .written) exNested).1 = false ∧
    (Sys.init.step (exEnv .written) exNested).2.rs.map (·.runs) = [20] ∧
    (∃ r, .ended r ∈ (exRun .written [exNested]).s.tr ∧ ∃ s ∈ r.causes (exEnv .written), r.fin.cre s.obj = some r.id) ∧
    (Sys.init.step (exEnv .fixed) exNested).1 = true ∧
    (Sys.init.step (exEnv .fixed) exNested).2.rs.map (fun x => (x.runs, x.again)) = [(1, false)] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have h : ((exRun .written [exNested]).s.tr.any fun
      | .ended r => (r.causes (exEnv .written)).any fun s => r.fin.cre s.obj = some r.id
      | _ => false) = true := by decide +kernel
  obtain ⟨e, h1, h2⟩ := List.any_eq_true.mp h
  cases e with
  | ended r =>
    obtain ⟨s, h3, h4⟩ := List.any_eq_true.mp h2
    exact ⟨r, h1, s, h3, by simpa using h4⟩
  | _ => cases h2

/-- The runs that ended, with what `q` tells of each. -/
def endedAll {α : Type} (rule : Rule) (p : List (Stmt Unit)) (q : Ended Unit → α) : List α :=
  (exRun rule p).s.tr.filterMap fun | .ended r => some (q r) | _ => none

/-- An effect creates a map, a derived reads a key first, and the effect writes the key without reading it itself. -/
def exThrough : Stmt Unit := .effect .user true fun _ => Code.withNew exMap fun o =>
  .run .derived true (Code.calls o [.read (.get (.num 1))]) fun _ => Code.calls o [.set (.num 1) (.num 20)]

/-- **The same defect through a derived.** If the derived was created elsewhere, the effect depends on it, and
    ReachSelfInvalidation finds the effect from the key source. With the printed rule the source has no owner, so the write
    on the own map schedules the effect; with the corrected rule no path does (`owned_effect_any_path`, whose premises
    hold here: the run wrote, and wrote only its own map). The list has the derived and then the effect. -/
theorem written_through :
    endedAll .written [exThrough] (fun r => (decide (r.kind = .user), r.writes.length, r.writes.all fun w => r.fin.cre w.obj = some r.id,
      r.selfInvalidates (exEnv .written) fun s => s.role = .key (.num 1) 0)) = [(false, 0, true, false), (true, 1, true, true)] ∧
    endedAll .fixed [exThrough] (fun r => (decide (r.kind = .user), r.writes.length, r.writes.all fun w => r.fin.cre w.obj = some r.id,
      r.selfInvalidates (exEnv .fixed) fun _ => true)) = [(false, 0, true, false), (true, 1, true, false)] := by decide +kernel

/-- The condition of `owned_effect` on the mode is needed: with experimental async mode on, the run of an effect does
    not own the sources that it creates (step 3 of sec-createsource), and an effect that creates a map, reads
    it and then writes it is scheduled again; its second run does nothing here. -/
theorem owned_effect_async :
    (Sys.init.step { exEnv .fixed with async := true } (.effect .user true fun n =>
      if n = 0 then Code.withNew exMap fun o => Code.calls o [.read (.get (.num 1)), .set (.num 1) (.num 20)]
      else .ret .undef)).2.rs.map (·.runs) = [2] := by decide +kernel

/-- Whether a program makes a call for which `q` holds. -/
def hasCall (rule : Rule) (p : List (Stmt Unit)) (q : Core Unit → Nat → Call → Except Err Out → Bool) : Bool :=
  (exRun rule p).s.tr.any fun | .call pre o a res _ => q pre o a res | _ => false

theorem hasCall_spec {rule : Rule} {p : List (Stmt Unit)} {q : Core Unit → Nat → Call → Except Err Out → Bool} (h : hasCall rule p q = true) :
    ∃ pre o a res post, .call pre o a res post ∈ (exRun rule p).s.tr ∧ q pre o a res = true := by
  obtain ⟨e, h1, h2⟩ := List.any_eq_true.mp h
  cases e with
  | call pre o a res post => exact ⟨pre, o, a, res, post, h1, h2⟩
  | _ => cases h2

/-- The top frame satisfies `q`. -/
def Core.topIs (c : Core Unit) (q : Frame → Bool) : Bool := match c.frames with | f :: _ => q f | [] => false

def setCall : Call := .set (.num 1) (.num 20)
def isSet : Call → Bool | .set _ _ => true | _ => false

/-- The result is `state_unsafe_mutation`. -/
def isUnsafe : Except Err Out → Bool | .error .unsafeMutation => true | _ => false
/-- The result is the first instance. -/
def isRef0 : Except Err Out → Bool | .ok (.val (.ref 0)) => true | _ => false

/-- The premises of `untracked` hold for a read outside every reaction and for one in `untrack`. -/
example : hasCall .fixed [.act (Code.withNew exMap fun o => Code.calls o [.read (.get (.num 1))])]
    (fun pre _ a _ => a.reads && !pre.tracking && pre.frames.isEmpty) = true ∧
  hasCall .fixed [.effect .user true fun _ => Code.withNew exMap fun o => .untrack (Code.calls o [.read (.get (.num 1))]) fun _ => .ret .undef]
    (fun pre _ a _ => a.reads && !pre.tracking && !pre.frames.isEmpty) = true := by decide +kernel

/-- Those of `unsafe_mutation`, for the three kinds: a map created outside the reaction. -/
example : ∀ κ ∈ [Kind.derived, .block, .async],
    hasCall .fixed [.act (Code.withNew exMap fun _ => .ret .undef), .effect κ true fun _ => Code.calls 0 [setCall]]
      (fun pre o a res => pre.topIs (fun f => f.runes && f.kind = κ && pre.cre o ≠ some f.id) && !pre.untracking && isSet a &&
        isUnsafe res) = true := by decide +kernel

/-- Those of `legacy_block`: the same call with a runes flag that is false. -/
example : hasCall .fixed [.act (Code.withNew exMap fun _ => .ret .undef), .effect .block false fun _ => Code.calls 0 [setCall]]
    (fun pre o a res => pre.topIs (fun f => !f.runes && f.kind = .block) && isSet a && isRef0 res) = true := by decide +kernel

/-- Those of `owned_derived`: a map that the derived creates. -/
example : hasCall .fixed [.effect .derived true fun _ => Code.withNew exMap fun o => Code.calls o [setCall]]
    (fun pre o a res => pre.topIs (fun f => f.kind = .derived && pre.cre o = some f.id) && isSet a && isRef0 res) = true := by
  decide +kernel

/-- The state of `computed_blocked`: a derived in progress, and a map from outside. -/
def exInside (κ : Kind) : St Unit :=
  let s := (exRun .fixed [.act (Code.withNew exMap fun _ => .ret .undef)]).s
  ⟨s.c.enter κ true, s.tr ++ [.began s.c.nextRun κ]⟩

theorem exInside_ok (κ : Kind) : SOK (exEnv .fixed) (exInside κ) := enter_sok (run_ok _) κ true

/-- The callback returns 7: it would be called if the write were allowed, and it is not. -/
example : computed (exEnv .fixed) 0 (.num 5) (fun _ => exec (exEnv .fixed) (.ret (.num 7))) (exInside .derived) =
    (.error .unsafeMutation, exInside .derived) :=
  computed_blocked (exInside_ok _) _ _ (i := ⟨none, .map ⟨[(.num 1, .num 10)], []⟩⟩) (m := ⟨[(.num 1, .num 10)], []⟩) rfl rfl
    (by decide +kernel) rfl rfl rfl rfl (by simp)

/-- In an eager effect the write is not allowed, not even in `untrack` (`computed_not_allowed`). -/
example : computed (exEnv .fixed) 0 (.num 5) (fun _ => exec (exEnv .fixed) (.ret (.num 7)))
      { exInside .eager with c := { (exInside .eager).c with untracking := true } } =
    (.error .unsafeMutation, { exInside .eager with c := { (exInside .eager).c with untracking := true } }) :=
  computed_not_allowed _ _ _ (i := ⟨none, .map ⟨[(.num 1, .num 10)], []⟩⟩) (m := ⟨[(.num 1, .num 10)], []⟩) rfl rfl
    (by decide +kernel) rfl

/-- In an effect the write is allowed, and `computed_absent` applies. -/
example : (computed (exEnv .fixed) 0 (.num 5) (fun _ => exec (exEnv .fixed) (.ret (.num 7))) (exInside .user)).1 = .ok (.val (.num 7)) :=
  ((computed_absent (E := exEnv .fixed) (exInside_ok .user) _ (fun _ => exec_good _) (.num 5) (i := ⟨none, .map ⟨[(.num 1, .num 10)], []⟩⟩)
    (m := ⟨[(.num 1, .num 10)], []⟩) rfl rfl (by decide +kernel) (by decide +kernel)).2 _ _ rfl).1

/-- An effect that only writes search params: it has a run that ended, with no dependency; with a read, it has
    one. The premises of `write_no_dependency` hold for the first. -/
def exParams (l : List Call) : List (Stmt Unit) :=
  [.act (Code.withNew (.params []) fun _ => .ret .undef), .effect .user true fun _ => Code.calls 0 l]

def endedReads (p : List (Stmt Unit)) : List (List Sig) :=
  (exRun .fixed p).s.tr.filterMap fun | .ended r => some (r.reads.map (·.1)) | _ => none

example : endedReads (exParams [.parWrite (.append "a" "1"), .parWrite (.set "a" "2"), .parWrite (.delete "a" none), .parWrite .sort]) = [[]] ∧
    endedReads (exParams [.parRead .size]) = [[⟨0, .ver⟩]] := by decide +kernel

/-- The premises of `owned_effect_not_scheduled`. -/
example : (exEnv .fixed).rule = .fixed ∧ (exEnv .fixed).async = false ∧ SOK (exEnv .fixed) (Sys.init : Sys Unit).s := ⟨rfl, rfl, init_ok⟩

end Pkg20StdlibReactivity04
end SvelteStdlib
