/-
  Annex D.1, package 04-state-05: the hypotheses of the theorems of `Pkg04State05*.lean` are satisfiable, and
  hold together in a state of a small program in which something happens.
-/
import SvelteReactivity.Pkg04State05Command

namespace SvelteReactivity.Pkg04State05.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg04State05.Cmd

abbrev V := XJ PV
def u : V := .undef
def num (n : Int) : V := .prim (.num n)
def nan : V := .prim .nan
def val0 (v : V) : Ex PV := .host (M.pure v)
def x : Nm := .g 0
def y : Nm := .g 1
def z : Nm := .g 2
def r : Nm := .g 3
def a : Nm := .l 0
def b : Nm := .l 1

/-- An object literal with one property. -/
def obj (k : String) (v : V) : Ex PV := .host (allocObj (.ord false [(.str k, v)] 0))
/-- An array literal. -/
def arr (vs : List V) : Ex PV :=
  .host (allocObj (.ord true ((List.range vs.length).zip vs |>.map (fun (i, v) => (PKey.idx i, v))) vs.length))

/-- `f0 = () => x`, `f1 = () => { print(a); var a = $state(1); return a }`, `f2 = () => { 0; return a }`, and
  `f4 = () => { print(f3()); var b = $state(1); return f3() }` with `f3 = () => b` in it; `r` is raw. -/
def C : Prog PV :=
  { js := J, raw := fun v => v == r, limit := 9, inner := fun f => f == 3
    fns := fun f => match f with
      | 0 => .read x
      | 1 => .seq (.print (.read a)) (.seq (.decl a (val0 (num 1))) (.read a))
      | 3 => .read b
      | 4 => .seq (.print (.call 3)) (.seq (.decl b (val0 (num 1))) (.call 3))
      | _ => .seq (val0 (num 0)) (.read a) }

/-- `let x = $state(NaN), y = $state({ n: 0 }), z = $state(0), r = $state.raw([y])`. -/
def setup : Ex PV :=
  .seq (.decl x (val0 nan)) (.seq (.decl y (obj "n" (num 0))) (.seq (.decl z (val0 (num 0)))
    (.seq (.decl r (arr [u])) (.setProp (.read r) (.idx 0) (.read y)))))

def eq : Nat → SV PV → SV PV → Bool := fun _ => svEq O
def h0 : H PV := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
def σ0 : Nat → SV PV := fun i => if i = cell then .mem h0 else .unset
def sl : Slots := ((eval E C 3 setup Slots.none h0).exec eq σ0).1.2

/-- Effect 0 reads `x`, effect 1 reads `r[0].n`, effect 2 reads `r`. -/
def effs : Nat → Ex PV
  | 0 => .read x
  | 1 => .prop (.prop (.read r) (.idx 0)) (.str "n")
  | _ => .read r
def g : Graph (SV PV) :=
  ⟨fun _ => .pure .missing, fun e => react .effect (toM (eval E C 3 (effs e)) sl), 3, fun _ => none, fun _ => .user,
    fun _ _ => none, some eq, none, fun _ => false, .spec⟩

/-- The state of a flush that completed. -/
def fl (st : St (SV PV)) : St (SV PV) := match flush g 9 st with | .ok st' => st' | _ => st
/-- The state after the setup and the first flush. -/
def st : St (SV PV) := fl (topRun g (top (toM (eval E C 3 setup) Slots.none)) (init g σ0))
def h : H PV := memOf st
def σ : Nat → SV PV := st.src.val
def after (e : Ex PV) : St (SV PV) := topRun g (top (toM (eval E C 3 e) sl)) st

/-! ### The hypotheses about the graph and the state -/

theorem strict : Strict E g.srcEquals := fun _ _ _ => rfl
theorem acyclic : g.Acyclic := fun _ => trivial
theorem std : g.Std := ⟨rfl, fun _ _ _ _ hv hw => by
  obtain ⟨_, rfl⟩ := hv; obtain ⟨_, rfl⟩ := hw; rfl⟩

theorem fl_reachable {s : St (SV PV)} (hr : Reachable g s) : Reachable g (fl s) := by
  unfold fl
  split
  · rename_i st' hf; exact .flushOk 9 hr hf
  · exact hr
theorem reachable : Reachable g st := fl_reachable (topRun_reachable g _ (.init σ0))
/-- `equality_strict_variable` and the other theorems of the machine apply to every state of the program. -/
example (es : List (Ex PV)) : Reachable g (es.foldl (fun s e => fl (topRun g (top (toM (eval E C 3 e) sl)) s)) st) := by
  suffices ∀ s, Reachable g s → Reachable g (es.foldl (fun s e => fl (topRun g (top (toM (eval E C 3 e) sl)) s)) s) from
    this _ reachable
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s hs => ih _ (fl_reachable (topRun_reachable g _ hs))

/-- `length_set`: StrictEquals tells the numbers of lengths apart. -/
example : ∀ a b, E.O.strictEq (E.O.ofNat a) (E.O.ofNat b) = decide (a = b) := by
  intro a b
  show ((PV.num a == PV.num b) : Bool) = _
  by_cases h : a = b
  · subst h; simp
  · have : (a : Int) ≠ b := fun hh => h (Int.ofNat.inj hh)
    simp [h, this]

/-- The source of a name. -/
def src (n : Nm) : Nat := (sl.at n).getD 0
/-- The source of the property `n` of the state proxy 0, and its record. -/
def rec0 : PR PV := h.prx.getD 0 ⟨.undef, [], 0, false, 0⟩
def sn : Nat := (srcOf rec0.sources (.str "n")).getD 0
/-- `EffDependsOn` for the effects of this graph, which has no deriveds. -/
def dep (s e : Nat) : Bool := (st.effDeps e).any (fun d => decide (d.sig = .src s))

theorem dep_sound {s e : Nat} (hd : dep s e = true) : EffDependsOn st (.src s) e := by
  simp only [dep, List.any_eq_true, decide_eq_true_eq] at hd
  obtain ⟨d, h1, h2⟩ := hd
  exact ⟨d, h1, .inl h2⟩
theorem dep_complete {s e : Nat} (h1 : dep s e = false)
    (h2 : (st.effDeps e).all (fun d => match d.sig with | .src _ => true | .der _ => false) = true) :
    ¬ EffDependsOn st (.src s) e := by
  rintro ⟨d, hm, hd | ⟨j, hd, _⟩⟩
  · simp only [dep, List.any_eq_false, decide_eq_true_eq] at h1; exact h1 d hm hd
  · have := List.all_eq_true.mp h2 d hm
    rw [hd] at this; cases this

-- all the hypotheses of `equality_strict_variable` (source of `x`, effect 0), `raw_contains_proxy` and
-- `equality_strict_property` (`r[0].n`, effect 1), and `raw_mutation_not_reactive` (`r`, effects 1 and 2)
#guard ((match st.src.val cell with | .mem _ => true | _ => false) : Bool) ∧ st.sched = [] ∧ st.held = [] ∧
  (List.range 3).all (fun e => st.live e && !dep cell e &&
    (st.effDeps e).all (fun d => match d.sig with | .src _ => true | .der _ => false))
#guard sl.at x = some (src x) ∧ src x < h.nsrc ∧ dep (src x) 0 ∧ !dep (src x) 1 ∧ dep (src r) 1 ∧ dep (src r) 2 ∧ dep sn 1
#guard decide (val h σ (src r) = .ho 1) ∧ decide (cur h σ (src r) = .js (.ho 1)) ∧
  decide (tGop E h.objs (.ho 1) (.idx 0) = some (.data (.prx 0) true true true)) ∧
  (prxAt h 0).isSome ∧ srcOf rec0.sources (.str "n") = some sn ∧ sn ≠ src r ∧ rec0.isArray = false ∧ sn < h.nsrc ∧
  decide (tGop E h.objs rec0.target (.str "n") = some (.data (num 0) true true true))

/-! ### The conclusions in this state -/

-- `equality_strict_variable`: `x = NaN` after the initial value `NaN` is a change; `z = -0` after `+0` is not (`equality_nan`, `equality_zeros`)
#guard (after (.asg x (val0 nan))).sched = [0] ∧ (after (.asg x (val0 (num 1)))).sched = [0]
#guard decide ((after (.asg z (val0 (.prim .nzero)))).src.val (src z) = .unset) ∧ decide ((after (.asg z (val0 (num 1)))).src.val (src z) = .js (num 1))
example : O.strictEq .nan .nan = false ∧ O.strictEq .nzero (.num 0) = true ∧ PV.nzero ≠ .num 0 := by decide
-- `raw_mutation_not_reactive`, `muts_exec`: `r[1] = 5; r.push(6); r = r`, and a change of `r`
def ms : List (Mut PV) := [.set (.idx 1) (num 5), .del (.idx 1), .push (num 6)]
example : ∃ w, Mut.push w ∈ ms := ⟨num 6, by simp [ms]⟩
#guard (after (mutate r (.asg r (.read r)) ms)).sched = [] ∧ (after (.asg r (arr []))).sched = [1, 2]
#guard (match (memOf (after (mutate r (.asg r (.read r)) ms))).objs[1]? with | some (HObj.ord true _ 3) => true | _ => false)
-- `raw_contains_proxy`, `const_property`, `psetX_sets`: `r[0].n = 0` and `r[0].n = 1`, `y.n = 1`
#guard (after (.setProp (.prop (.read r) (.idx 0)) (.str "n") (val0 (num 0)))).sched = [] ∧
  (after (.setProp (.prop (.read r) (.idx 0)) (.str "n") (val0 (num 1)))).sched = [1] ∧
  (after (.setProp (.read y) (.str "n") (val0 (num 1)))).sched = [1]
#guard decide (val h σ (src y) = .prx 0) ∧ src y ≠ sn ∧ decide (cur h σ sn ≠ .missing) ∧ E.inv.set none (num 1)

/-! ### The hypotheses about the evaluation of expressions -/

/-- `MayWrite` holds outside reactions; it does not hold in a derived. -/
example (s : Nat) (h : H PV) : MayWrite s (endRun h) := mayWrite_of _ _ (.inl rfl)
#guard (match checkMutation (P := PV) 1 (startRun .derived h) with | .ret (.err _ _) => true | _ => false)

/-- `Fresh` holds in the first memory. -/
example : Fresh h0 σ0 :=
  { pos := by decide, owned := by simp [h0], inits := by simp [h0]
    unset := fun s hs => by
      have : s ≠ cell := by simp only [h0, cell] at hs ⊢; omega
      simp [σ0, this] }

/-- `Evals` holds for a literal, in every memory. -/
example (sl : Slots) (h : H PV) (σ : Nat → SV PV) (v : V) : Evals E C 3 eq (val0 v) sl h σ v sl h [] σ := rfl

/-- The operators give primitives (`compound_exec`, `update_exec`). -/
example (h : H PV) (σ : Nat → SV PV) : (C.js.bin "+" (num 2) (num 3) h).exec eq σ = (.ok (num 5) h, [], σ) ∧
    (C.js.numeric u h).exec eq σ = (.ok nan h, [], σ) ∧ C.js.step true (num 1) = num 2 := ⟨rfl, rfl, rfl⟩

-- `logic_takes`, `logic_short`: `y` holds a proxy, `z` is `0`, `x` is `NaN`
#guard LOp.takes J .and (val h σ (src y)) ∧ !LOp.takes J .or (val h σ (src y)) ∧ !LOp.takes J .nullish (val h σ (src y)) ∧
  LOp.takes J .or (val h σ (src z)) ∧ !LOp.takes J .and (val h σ (src x)) ∧ LOp.takes J .nullish u
-- a logical assignment that short-circuits on `NaN` is a change
#guard (after (.logic x .and (val0 (num 1)))).sched = [0] ∧ (after (.logic z .and (val0 (num 1)))).sched = []

/-! ### Declarations with `var` -/

/-- `keeps_slot`, `read_before`: no function declares a variable of the script, and `print(f0())` does not declare `x`. -/
theorem fns_ok : C.Undeclared x := by
  intro f _
  match f with
  | 0 => simp [C, Ex.Declares]
  | 1 => simp [C, Ex.Declares, a, x, val0]
  | 2 => simp [C, Ex.Declares, val0]
  | 3 => simp [C, Ex.Declares]
  | 4 => simp [C, Ex.Declares, b, x, val0]
  | _ + 5 => simp [C, Ex.Declares, val0]
/-- The functions declared in the running function (`f3`) do not declare its variables. -/
theorem fns_ok_local (m : Nat) : C.Undeclared (.l m) := by
  intro f hf
  rcases hf with hf | ⟨_, hf⟩
  · obtain rfl : f = 3 := by simpa [C] using hf
    simp [C, Ex.Declares]
  · cases hf
example : ¬ (Ex.print (P := PV) (.call 0)).Declares x := by simp [Ex.Declares]
/-- `read_through_call`, `call_read_before`. -/
example : C.fns 0 = .read (.g 0) ∧ C.fns 2 = .seq (val0 (num 0)) (.read (.l 0)) ∧ ¬ (val0 (num 0)).Declares (.l 0) ∧
    C.inner 2 = false ∧ C.fns 3 = .read b ∧ C.inner 3 = true :=
  ⟨rfl, rfl, by simp [val0, Ex.Declares], rfl, rfl, rfl⟩
def logOf (e : Ex PV) : List String := ((eval E C 3 e Slots.none h0).exec eq σ0).1.1.mem.log
#guard logOf (.seq (.print (.call 0)) (.seq (.decl x (val0 (num 5))) (.print (.call 0)))) = ["\"undefined\"", "5"]
#guard logOf (.seq (.print (.call 1)) (.print (.call 1))) = ["\"undefined\"", "1", "\"undefined\"", "1"]
-- a function that is declared in the function that declares the variable, called before and after the declarator
#guard logOf (.seq (.print (.call 4)) (.print (.call 4))) = ["\"undefined\"", "1", "\"undefined\"", "1"]

/-! ### Patterns and `for` heads -/

/-- `Leaves`: the pattern `{ p: x, q: [y] }` on `{ p: 1, q: [2] }`. -/
def os : List (HObj PV) := [.ord true [(.idx 0, num 2)] 1, .ord false [(.str "p", num 1), (.str "q", .ho 0)] 0]
def pat : Pat PV := .take (fun v => vGet E v (.str "p")) (.var x) (.take (fun v => vGet E v (.str "q"))
  (.take (fun v => vGet E v (.idx 0)) (.var y) .done) .done)
theorem leaves : Leaves os pat (.ho 1) [(x, num 1), (y, num 2)] :=
  .take (l := [(x, num 1)]) (vGet_plain 1 _ os _ (.inl ⟨true, true, true, rfl⟩)) (.var _ _)
    (.take (l := [(y, num 2)]) (l' := []) (vGet_plain 1 _ os _ (.inl ⟨true, true, true, rfl⟩))
      (.take (l := [(y, num 2)]) (l' := []) (vGet_plain 0 _ os _ (.inl ⟨true, true, true, rfl⟩)) (.var _ _) (.done _)) (.done _))
/-- A property that is missing gives `undefined`. -/
example : ∀ h : H PV, h.objs = os → vGet E (.ho 1) (.str "m") h = .ret (.ok .undef h) :=
  vGet_plain 1 _ os _ (.inr ⟨rfl, rfl, rfl⟩)
example : pat.names.Nodup := by decide
-- `destructuring_assignment`: the names have different sources
#guard (pat.names.map sl.at).Nodup ∧ pat.names.all (fun n => (sl.at n).any (· < h.nsrc))

/-- `for_head_values`: an iteration of the list `[1, 2]`, below the bound of the model. -/
example (h : H PV) (o : V) : ∃ (it : Iter PV) (nx : Nat → M PV (Option V)), it o h = .ret (.ok nx h) ∧
    (∀ i h, nx i h = .ret (.ok [num 1, num 2][i]? h)) ∧ [num 1, num 2].length < C.limit :=
  ⟨fun _ => M.pure (fun i => M.pure ([num 1, num 2][i]?)), _, rfl, fun _ _ => rfl, by decide⟩
#guard logOf (.seq (.decl0 x) (.seq (.forHead (.var x) iterOf (arr [num 1, num 2]) (.print (.read x))) (.print (.read x)))) = ["1", "2", "2"]
#guard logOf (.seq (.decl0 x) (.seq (.decl0 y) (.seq (.forHead (.take (fun v => vGet E v (.idx 0)) (.var x) (.take (fun v => vGet E v (.idx 1)) (.var y) .done))
  iterOf (.bin "pair" (arr [num 1, num 2]) (arr [num 3, num 4])) (.print (.read y))) (.print (.read x))))) = ["2", "4", "3"]

/-! ### Programs -/

/-- The hypotheses of `eval_safe`: the environment, and the program `C`. -/
theorem env_op : EnvOp E := ⟨⟨fun _ _ _ => .pure _, fun _ => .throw _⟩, ⟨fun _ _ _ => .pure _, fun _ => .throw _⟩⟩
theorem op_alloc (o : HObj PV) : Op (allocObj o) := ⟨keeps_allocObj o, fresh_allocObj o⟩
theorem op_bin (op : String) (v w : V) : Op (J.bin op v w) := by
  show Op (bin op v w)
  unfold bin
  split
  · exact op_alloc _
  · exact .pure _
  · exact .pure _
  · split <;> exact .pure _
  · exact .pure _
theorem op_print (v : V) : Op (J.print v) := ⟨Keeps.keep (fun h => by simp [J, logLine, Prg.All, Res.mem]),
  FreshOp.keep (fun eq σ h => by simp [J, logLine, Prg.exec, Res.mem])⟩
theorem tame : C.Tame := ⟨op_bin, fun _ => .pure _, op_print, fun f => by
  match f with
  | 0 => trivial
  | 1 => exact ⟨trivial, Op.pure _, trivial⟩
  | 2 => exact ⟨Op.pure _, trivial⟩
  | 3 => trivial
  | 4 => exact ⟨trivial, Op.pure _, trivial⟩
  | _ + 5 => exact ⟨Op.pure _, trivial⟩⟩
theorem setup_tame : setup.Tame := ⟨Op.pure _, op_alloc _, Op.pure _, op_alloc _, trivial, trivial⟩
theorem fresh0 : Fresh h0 σ0 :=
  { pos := by decide, owned := by simp [h0], inits := by simp [h0]
    unset := fun s hs => by
      have : s ≠ cell := by simp only [h0, cell] at hs ⊢; omega
      simp [σ0, this] }
/-- `eval_safe`: the state after the setup is sound, so the theorems on declarations and assignments apply
  to what the program does next. -/
example : Sound sl ((eval E C 3 setup Slots.none h0).exec eq σ0).1.1.mem ((eval E C 3 setup Slots.none h0).exec eq σ0).2.2 :=
  (eval_safe env_op tame 3 setup setup_tame eq σ0 Slots.none h0 (sound_none fresh0)).1
/-- An iteration that reads the elements of an array, as `for`-`of` does (`Iter.Tame`). -/
example : Iter.Tame iterOf := fun o => ⟨.pure _, fun h nx h' hr i => by
  cases hr
  exact .bind (.vGet env_op _ _) (fun l => by
    split <;> split <;> first
      | exact .bind (.vGet env_op _ _) (fun _ => .pure _)
      | exact .pure _)⟩

/-- The reads of the pattern `pat` are quiet (`destructuring_assignment_run`, `destructuring_declaration_run`). -/
theorem pat_quiet : pat.Reads QuietOp :=
  have h : ∀ v k, QuietOp (vGet E v k) := QuietOp.vGet (fun _ _ _ => .pure _)
  ⟨fun v => h v _, trivial, fun v => h v _, ⟨fun v => h v _, trivial, trivial⟩, trivial⟩
/-- A default that creates an object is quiet. -/
example (o : HObj PV) : QuietOp (allocObj o) := .allocObj o
-- a pattern over a state proxy whose properties have no source yet: `y` gets the proxy of the property itself
def src2 : Ex PV := .host (M.bind (allocObj (.ord true [(.idx 0, num 2)] 1)) (fun q => M.bind (allocObj (.ord false [(.str "n", num 1)] 0))
  (fun p => M.bind (allocObj (.ord false [(.str "p", p), (.str "q", q)] 0)) (fun o => proxify E o))))
#guard logOf (.seq (.decl z src2) (.seq (.declPat pat (.read z)) (.seq (.print (.bin "===" (.read x) (.prop (.read z) (.str "p"))))
  (.seq (.setProp (.read x) (.str "n") (val0 (num 7))) (.seq (.print (.prop (.prop (.read z) (.str "p")) (.str "n"))) (.print (.read y))))))) =
  ["true", "7", "2"]

-- `compound_schedules`, `update_schedules`, `logic_short_schedules`: `x` is `NaN`, `z` is `0`
#guard (after (.comp x "+" (val0 (num 1)))).sched = [0] ∧ (after (.upd x true false)).sched = [0] ∧
  (after (.logic x .and (val0 (num 1)))).sched = [0] ∧ (after (.comp z "*" (val0 (num (-1))))).sched = []
example (h : H PV) (σ : Nat → SV PV) : setsOf ((C.js.bin "+" nan (num 1) h).exec eq σ).2.1 = [] ∧
    setsOf ((C.js.numeric nan h).exec eq σ).2.1 = [] := ⟨rfl, rfl⟩

end SvelteReactivity.Pkg04State05.Examples
