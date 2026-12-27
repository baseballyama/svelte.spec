/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-07): the hypotheses of the theorems of
  `Pkg91AnnexBLegacy07Reqs` and `Pkg91AnnexBLegacy07Defaults` are satisfiable: concrete programs that
  meet them, with what the machine logs. Each example applies the theorem to a program.
-/
import SvelteLegacy.Pkg91AnnexBLegacy07Defaults
import SvelteLegacy.Pkg91AnnexBLegacy07Command

namespace SvelteLegacy.Pkg91AnnexBLegacy07

/-- A parent with one binding `x0`, which reads `x0` in a reactive statement, and a child with one
    prop, which reads it in a reactive statement. -/
def exProg (passed : SynPassed) (fallback : Option Val) (child : Child) (x0 : Val) : Prog :=
  SynProg.toProg
    { parentImmutable := false, child, boundDerived := true, env := [x0]
      heap := [[("n", .num 1)], [("n", .obj 0)]]
      props := [(passed, fallback)]
      before := [⟨false, .reactive, [(0, ["n"])]⟩]
      after := [⟨true, .reactive, [(0, ["n"])]⟩, ⟨true, .user, [(0, [])]⟩] }

/-- `<Child p={x0} />` with `x0` an object. -/
def exObj : Prog := exProg (.expr (.path 0 none)) none (.legacy false) (.obj 0)
/-- `<Child bind:p={x0} />` with `x0` an object. -/
def exBind : Prog := exProg (.bind 0 none) none (.legacy false) (.obj 0)
/-- `<Child bind:p={x0.n} />` with `x0.n` an object. -/
def exBindKey : Prog := exProg (.bind 0 (some "n")) none (.legacy false) (.obj 1)
/-- The same as `exObj` with an immutable child. -/
def exImm : Prog := exProg (.expr (.path 0 none)) none (.legacy true) (.obj 0)
/-- `<Child bind:p={x0} />` with a runes-mode child. -/
def exRunes : Prog := exProg (.bind 0 none) none .runes (.obj 0)
/-- `<Child p={x0} />` with `x0` undefined and `export let p = 7`. -/
def exDefault : Prog := exProg (.expr (.path 0 none)) (some (.num 7)) (.legacy false) .undef
/-- `<Child bind:p={x0} />` with `x0` undefined and `export let p = 7`. -/
def exBindDefault : Prog := exProg (.bind 0 none) (some (.num 7)) (.legacy false) .undef

/-- `prop_update`: the parent passes another object. -/
example : Runs exObj (writeSrc exObj (mount exObj) 0 [] (.obj 1)) 1 ⟨true, .reactive, [(0, ["n"])]⟩ :=
  (prop_update (mount exObj) (exec_quiet exObj []).1 0 [] (.obj 1) 0 (by decide) (.inl rfl)).2.2 1 _
    rfl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩ (by decide)

/-- `equal_not_evaluated`: the prop is `x0.n`, and the parent assigns to `x0` another object with the
    same primitive `n`; the passed expression is evaluated again. -/
example :
    let P := exProg (.expr (.path 0 (some "n"))) none (.legacy false) (.obj 0)
    let st := writeSrc P (mount P) 0 ["n"] (.num 1)
    Reevaluated P (mount P) st 0 ∧ ¬ Runs P st 1 ⟨true, .reactive, [(0, ["n"])]⟩ :=
  ⟨⟨0, by decide, by decide⟩,
    equal_not_evaluated (mount _) (exec_quiet _ []).1 0 ["n"] (.num 1) 1 _ rfl rfl (.inl rfl)
      (by decide) (by decide)⟩

/-- `parent_mutation`: the parent mutates the object that it passes. -/
example : Runs exObj (writeSrc exObj (mount exObj) 0 ["n"] (.num 5)) 1 ⟨true, .reactive, [(0, ["n"])]⟩ :=
  parent_mutation (mount exObj) (exec_quiet exObj []).1 0 "n" [] (.num 5) 0 (by decide) rfl (by decide)
    (by decide) (by decide) 1 _ rfl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩

/-- The hypotheses of `immutable_mutation` hold when the parent mutates the object that it passes; the
    write invalidates the passed expression. -/
example :
    let st1 := writeSrc exImm (mount exImm) 0 ["n"] (.num 5)
    Reevaluated exImm (mount exImm) st1 0 ∧ ¬ Runs exImm st1 1 ⟨true, .reactive, [(0, ["n"])]⟩ ∧
      ¬ Runs exImm st1 2 ⟨true, .user, [(0, [])]⟩ :=
  ⟨⟨0, by decide, by decide⟩,
    immutable_mutation (mount exImm) (exec_quiet exImm []).1 rfl 0 ["n"] (.num 5) 1 _ rfl rfl
      (by decide) (by decide) (by decide) (by decide),
    immutable_mutation (mount exImm) (exec_quiet exImm []).1 rfl 0 ["n"] (.num 5) 2 _ rfl rfl
      (by decide) (by decide) (by decide) (by decide)⟩

/-- `immutable_runs_iff`: another object with the same content runs the entry. -/
example : Runs exImm (writeSrc exImm (mount exImm) 0 [] (.obj 1)) 1 ⟨true, .reactive, [(0, ["n"])]⟩ :=
  (immutable_runs_iff (mount exImm) (exec_quiet exImm []).1 rfl 0 [] (.obj 1) 1 _ rfl rfl (.inl rfl)
    (by decide)).mpr ⟨_, List.mem_singleton.mpr rfl, ⟨0, by decide, by decide⟩, by decide⟩

/-- `local_assignment`: the child assigns the prop and the parent does not change. -/
example : propVal exObj (flush exObj (assignProp exObj (mount exObj) 0 (.num 3))) 0 = .num 3 ∧
    Runs exObj (assignProp exObj (mount exObj) 0 (.num 3)) 1 ⟨true, .reactive, [(0, ["n"])]⟩ := by
  obtain ⟨_, h, _, _, _, h'⟩ := local_assignment (P := exObj) (mount exObj) 0 (.num 3) rfl
  exact ⟨h, (h' (exec_quiet exObj []).1 1 _ rfl).2 ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩ (by decide)⟩

/-- `parent_replaces`: the parent then passes another value. -/
example : propVal exObj (flush exObj (writeSrc exObj
    (flush exObj (assignProp exObj (mount exObj) 0 (.num 3))) 0 [] (.num 4))) 0 = .num 4 :=
  parent_replaces (P := exObj) (mount exObj) 0 (.num 3) rfl true 0 [] (.num 4) (by decide) (.inl rfl) (by decide)

/-- `bound_assignment`: the parent reads the value assigned by the child. -/
example : Runs exBind (assignProp exBind (mount exBind) 0 (.num 3)) 0 ⟨false, .reactive, [(0, ["n"])]⟩ :=
  (bound_assignment (mount exBind) (exec_quiet exBind []).1 0 0 none (.num 3) rfl (.inl rfl)).2.2
    (.inl ⟨rfl, .inl (by decide)⟩) 0 _ rfl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩

/-- `bound_mutation` with `bind:p={x0}`. -/
example : Runs exBind (mutateProp exBind (mount exBind) 0 ["n"] (.num 3)) 0 ⟨false, .reactive, [(0, ["n"])]⟩ :=
  (bound_mutation (mount exBind) (exec_quiet exBind []).1 rfl rfl 0 0 none ["n"] (.num 3) rfl
    (by decide) 0 "n" (by decide)).2.2 0 _ rfl (.inl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩)

/-- `bound_mutation` with `bind:p={x0.n}`. -/
example : Runs exBindKey (mutateProp exBindKey (mount exBindKey) 0 ["n"] (.num 3)) 0
    ⟨false, .reactive, [(0, ["n"])]⟩ :=
  (bound_mutation (mount exBindKey) (exec_quiet exBindKey []).1 rfl rfl 0 0 (some "n") ["n"] (.num 3) rfl
    (by decide) 0 "n" (by decide)).2.2 0 _ rfl (.inl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩)

/-- `unbound_mutation`: the entry of the child runs, the one of the parent does not. -/
example : Runs exObj (mutateProp exObj (mount exObj) 0 ["n"] (.num 3)) 1 ⟨true, .reactive, [(0, ["n"])]⟩ ∧
    ¬ Runs exObj (mutateProp exObj (mount exObj) 0 ["n"] (.num 3)) 0 ⟨false, .reactive, [(0, ["n"])]⟩ := by
  have h := (unbound_mutation (P := exObj) (mount exObj) (exec_quiet exObj []).1 rfl 0 ["n"] (.num 3) rfl
    0 "n" (by decide)).2.2.2
  exact ⟨(h 1 _ rfl).1 ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩, (h 0 _ rfl).2 rfl⟩

/-- `runes_child_mutation` with `bind:`. -/
example : Runs exRunes (mutateProp exRunes (mount exRunes) 0 ["n"] (.num 3)) 0
    ⟨false, .reactive, [(0, ["n"])]⟩ :=
  ((runes_child_mutation (mount exRunes) (exec_quiet exRunes []).1 rfl rfl 0 ["n"] (.num 3) (by decide)
    0 "n" (by decide)).1 0 none rfl).2 0 _ rfl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩

/-- `default_not_restored`: the parent passes 1 in a flush, and then undefined. -/
example :
    let ops : List Op := [.write 0 [] (.num 1), .flush, .write 0 [] .undef]
    EverGives exDefault (mount exDefault) ops 0 ∧
      propVal exDefault (flush exDefault (exec exDefault ops)) 0 = .undef :=
  have h : EverGives exDefault (mount exDefault)
      [.write 0 [] (.num 1), .flush, .write 0 [] .undef] 0 :=
    ⟨[.write 0 [] (.num 1)], .flush, [.write 0 [] .undef], rfl, by decide⟩
  ⟨h, default_not_restored exDefault _ 0 h (by decide) (.inl (by decide))⟩

/-- A value that is replaced by undefined before the flush has not been passed: the prop keeps its
    default value. -/
example : propVal exDefault
    (exec exDefault [.write 0 [] (.num 1), .write 0 [] .undef, .flush]) 0 = .num 7 := by decide

/-- `default_lazy`: one evaluation when the prop is undefined, none when it is not. -/
example : evaluations (exec exDefault [.write 0 [] (.num 1), .flush, .write 0 [] .undef, .flush]) 0 = 1 ∧
    evaluations (exec exObj [.write 0 [] .undef, .flush]) 0 = 0 := by decide

/-- `mount_bind_default`: the reactive statement of the parent has run again with the default value. -/
example : Ev.run 0 (vals exBindDefault (mount exBindDefault) ⟨false, .reactive, [(0, ["n"])]⟩) ∈
    (mount exBindDefault).log :=
  (mount_bind_default exBindDefault 0 0 (by decide) none (.num 7) rfl (.inl rfl) (by decide) rfl
    (by decide)).2 0 _ (by decide) rfl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩

/-- `bound_mutation_direct`: an immutable child whose bound prop is read directly. -/
example : ({ parentImmutable := false, child := .legacy true, boundDerived := false, nsrc := 1, env := fun _ => .obj 0
             heap := fun _ _ => .undef, props := [⟨.bind 0 none, none⟩], before := [], after := [] } : Prog).direct 0 = true := by decide

end SvelteLegacy.Pkg91AnnexBLegacy07
