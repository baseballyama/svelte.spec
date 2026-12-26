/-
  Annex D.1, package 04-state-06: the hypotheses of the theorems of `Pkg04State06*.lean` are satisfiable, and the
  theorems apply to small programs in which something happens.
-/
import SvelteReactivity.Pkg04State06Command
import SvelteReactivity.Pkg04State06Typed
import SvelteReactivity.Pkg04State06Changes
import SvelteReactivity.Pkg04State06Mine

namespace SvelteReactivity.Pkg04State06.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg04State06
open SvelteReactivity.Pkg04State05.Cmd (PV O T E memOf)
open SvelteReactivity.Pkg04State06.Cmd (J)

/-! ### The hypotheses about the program -/

theorem envOp : EnvOp E := ⟨⟨fun _ _ _ => .pure _, fun _ => .throw _⟩, ⟨fun _ _ _ => .pure _, fun _ => .throw _⟩⟩
theorem envOwn : EnvOwn E := ⟨fun _ _ _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem envQuiet : EnvQuiet E :=
  ⟨fun _ _ _ => quiet_total (Op.pure _).keeps (fun _ => ⟨_, _, rfl⟩),
    fun _ h _ => ⟨.refl h, fun _ he => by cases he⟩⟩
theorem envSrc : EnvSrc E := ⟨fun _ _ _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem envSame : EnvSame E := ⟨fun _ _ _ => .pure _, fun _ => .throw _⟩
theorem envCalm : EnvCalm E :=
  ⟨fun _ _ _ => calm_total (Op.pure _).keeps (fun _ => ⟨_, _, rfl⟩), fun _ h => ⟨.refl h, fun _ he => by cases he⟩⟩
theorem envStays : EnvStays E := ⟨fun _ _ _ h => .refl h, fun _ h => .refl h⟩
/-- The integers of the executable satisfy what `length_reruns` and `push_reruns` need of lengths. -/
theorem lengths : Lengths E.O where
  eq := fun a b => by
    show ((PV.num a == PV.num b) : Bool) = _
    by_cases h : a = b
    · subst h; simp
    · have : (a : Int) ≠ b := fun hh => h (Int.ofNat.inj hh)
      simp [h, this]
  toU32 := fun n hn => by
    show ((n : Int) % 4294967296).toNat = n
    omega
  numIs := fun n _ => by
    show decide ((n : Int) = n) = true
    simp
theorem envPlain : EnvPlain E where
  gop := fun _ _ _ _ _ _ h => by cases h
  inh := fun _ _ _ _ _ _ h => by cases h
  fns := fun _ _ _ _ _ h _ hr => ⟨hr, .refl h, (fun _ he => by cases he), fun _ _ he => by cases he; trivial⟩
  toPrim := fun _ _ _ h _ hr => ⟨hr, .refl h, fun _ he => by cases he⟩

/-! ### A memory: `let count = $state(1); const data = $state({ a: 1 })`, declared by a module -/

def num (n : Int) : Tm PV := .prim (.num n)
def jnum (n : Int) : XJ PV := .prim (.num n)
/-- The source 1 is `count`, the source 2 is the [[Version]] of the proxy, and the source 3 is `data`. -/
def h : H PV := ⟨[⟨.ho 0, [], 2, false, 0⟩], [.ord false [(.str "a", jnum 1)] 0], 4, none, 0, false, [], [], [], []⟩
def σ : Nat → SV PV := fun i => match i with
  | 0 => .mem h | 1 => .js (jnum 1) | 2 => .js (jnum 0) | 3 => .js (.prx 0) | _ => .unset
/-- `count` is the name 0 and `data` the name 1. -/
def ρ : Rho PV := [(0, .ref 1 false), (1, .ref 3 false)]
def eq : Nat → SV PV → SV PV → Bool := fun _ => svEq O

theorem prx_h {i : Nat} {r : PR PV} (hr : prxAt h i = some r) : r = ⟨.ho 0, [], 2, false, 0⟩ := by
  match i with
  | 0 => cases hr; rfl
  | i + 1 => cases hr
theorem versions : Versions h := fun i r hr => by cases prx_h hr; decide
theorem sources : Sources h := fun i r hr ks hk => by cases prx_h hr; cases hk

/-! ### Writes in a template expression -/

/-- `(() => { count; count = 5 })()`: a write that is reached through a call. -/
def writeVar : Tm PV := .app (.lam 9 (.seq (.var 0) (.asg 0 (num 5)))) .undef
/-- `data.a = 5`. -/
def writeProp : Tm PV := .set (.var 1) (.str "a") (num 5)

theorem reaches_var (k : RK) : ∃ h' σ' ρ', Reaches E J false eq 4 (.asg 0 (num 5)) ρ' h' σ' 6 writeVar ρ (beginRun k h) σ ∧
    Foreign E J false eq ρ' h' σ' 4 (.asg 0 (num 5)) :=
  ⟨_, _, _, .call ⟨_, rfl⟩ ⟨_, rfl⟩ (.second rfl rfl ⟨_, rfl⟩ .here), .var rfl ⟨_, rfl⟩ (by intro hm; cases hm)⟩
theorem foreign_prop (k : RK) : Foreign E J false eq ρ (beginRun k h) σ 4 writeProp :=
  .prop ⟨_, rfl⟩ rfl ⟨_, rfl⟩ ⟨_, rfl, by show (0 : Nat) ≠ 1; decide⟩

/-- `template_unsafe` for `{#if (() => { count; count = 5 })()}` and for `{(data.a = 5, ...)}` with a call. -/
example : ∃ h2, ((evalT E J false 6 writeVar ρ (beginRun (kindIn (runesFlag false (some .runes)) Place.blockExpr.kind) h)).exec eq σ).1 =
    .err (.rt "state_unsafe_mutation") h2 := by
  obtain ⟨_, _, _, h1, h2⟩ := reaches_var .block
  exact template_unsafe envOwn (p := .blockExpr) (by decide) (by decide) versions h1 h2
example : ∃ h2, ((evalT E J false 4 writeProp ρ (beginRun (kindIn (runesFlag false (some .runes)) Place.callTag.kind) h)).exec eq σ).1 =
    .err (.rt "state_unsafe_mutation") h2 :=
  template_unsafe envOwn (p := .callTag) (by decide) (by decide) versions .here (foreign_prop .derived)

/-- The same evaluation, for the examples below: whether it ends with `state_unsafe_mutation`. -/
def unsafe_ {α : Type} (p : Prg (SV PV) (Res PV α)) : Bool :=
  match (p.exec eq σ).1 with | .err (.rt c) _ => c == "state_unsafe_mutation" | _ => false
def ok_ {α : Type} (p : Prg (SV PV) (Res PV α)) : Bool := match (p.exec eq σ).1 with | .ok _ _ => true | _ => false

-- the render effect of an expression tag without a call, an effect, a handler and `untrack` may write
#guard [writeVar, writeProp].all (fun t =>
  unsafe_ (evalT E J false 9 t ρ (beginRun .block h)) && unsafe_ (evalT E J false 9 t ρ (beginRun .derived h)) &&
  ok_ (evalT E J false 9 t ρ (beginRun .effect h)) && ok_ (handler E J false 9 t ρ (endRun h)) &&
  ok_ (evalT E J false 9 (.untrack t) ρ (beginRun .derived h)) &&
  unsafe_ (evalT E J false 9 (.seq (.untrack t) t) ρ (beginRun .derived h)))
-- state.unsafe-mutation.mode: the mode of the derived counts, not the other components
#guard [writeVar, writeProp].all (fun t =>
  unsafe_ (evalT E J true 9 (.derived (some .runes) t) ρ (beginRun .effect h)) &&
  unsafe_ (evalT E J false 9 (.derived (some .runes) t) ρ (beginRun .effect h)) &&
  ok_ (evalT E J true 9 (.derived (some .legacy) t) ρ (beginRun .effect h)))

/-- The conditions of `effect_ok`, `handler_ok`, `untrack_ok`, `mode_irrelevant` and `mode_legacy` on the deriveds hold for
  programs without deriveds, and for a derived of the right mode. -/
example (Q : Option Mode → Prop) : writeVar.Der Q ∧ writeProp.Der Q ∧ RhoDer Q ρ := by
  simp [writeVar, writeProp, num, Tm.Der, RhoDer, ρ]
  exact ⟨.ref _ _, .ref _ _⟩
example : (Tm.derived (some .legacy) writeProp).Der (Unchecked true) ∧ (Tm.derived (some .runes) writeProp).Der InRunes := by
  simp [writeProp, num, Tm.Der, Unchecked, InRunes, runesFlag]
/-- A reaction that may not be of the kind of `untrack_ok` exists, and the others do too. -/
example : (beginRun .derived h).rx ≠ some .eager ∧ (beginRun .block h).rx ≠ some .eager := by decide

/-- `const d = $derived.by(() => count)`, read by an effect that then writes `count` and `data`: `effect_ok` leaves the
  program out, because the check applies to `d`, and `effect_write_ok` holds of both writes. -/
def readsDerived : Tm PV := .seq (.derived (some .runes) (.var 0)) (.seq writeProp writeVar)
example : ¬ readsDerived.Der (Unchecked false) := by
  simp [readsDerived, Tm.Der, Unchecked, runesFlag]
theorem reaches_effect : ∃ h' σ', Reaches E J false eq 4 writeProp ρ h' σ' 6 readsDerived ρ (beginRun .effect h) σ ∧
    Write E J false eq ρ h' σ' 4 writeProp :=
  ⟨_, _, .second rfl rfl ⟨_, rfl⟩ (.first rfl .here), .set ⟨_, rfl⟩ ⟨_, rfl⟩⟩
example : ∃ h' σ', NotUnsafe ((evalT E J false 4 writeProp ρ h').exec eq σ').1 := by
  obtain ⟨h', σ', h1, h2⟩ := reaches_effect
  exact ⟨h', σ', effect_write_ok envQuiet envOp.1 envOp.2 envOwn (some .runes) versions h1 h2⟩
#guard ok_ (evalT E J false 9 readsDerived ρ (beginRun .effect h)) && ok_ (handler E J false 9 readsDerived ρ (endRun h)) &&
  ok_ (evalT E J false 9 (.untrack readsDerived) ρ (beginRun .derived h)) && unsafe_ (evalT E J false 9 readsDerived ρ (beginRun .derived h))

/-! ### State of the evaluation -/

/-- `let o = $state({ a: { b: 0 }, l: [] }); const f = () => { o.a.b = 1; o.l.push(count); delete o.a }; f()`, where `count` is
  read from outside and goes through an operator. -/
def writeOwn : Tm PV :=
  .state false 2 (.fld (.fld (.obj false) (.str "a") (.fld (.obj false) (.str "b") (num 0))) (.str "l") (.obj true))
    (.letv 3 (.lam 9 (.seq (.set (.get (.var 2) (.str "a")) (.str "b") (num 1))
      (.seq (.push (.get (.var 2) (.str "l")) (.bin "+" (.var 0) (num 1))) (.del (.var 2) (.str "a")))))
      (.app (.var 3) .undef))

theorem own_typed : Has (outer ρ) writeOwn .own :=
  .state (.fld (.fld (.obj _) (.fld (.obj _) (.prim _))) (.obj _))
    (.letv (S := .fn .own .own)
      (.lam (.seq (.set (.getOwn (.var rfl)) (.prim _))
        (.seq (.push (.getOwn (.var rfl)) (.bin (S := .val) (T := .own) (.var rfl) (.prim _))) (.del (.var rfl)))))
      (.app (.var rfl) .undef))
theorem values : Values ρ := by
  intro q hq
  simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact .inr ⟨_, _, rfl⟩

/-- `Fresh` for the memory. -/
theorem fresh : Fresh h σ :=
  { pos := by decide
    owned := fun s hs => by cases hs
    inits := fun s hs => by cases hs
    unset := fun s hs => by
      have : 4 ≤ s := hs
      match s, this with
      | s + 4, _ => rfl }
example : NotUnsafe ((evalT E J false 20 writeOwn ρ (beginRun .derived h)).exec eq σ).1 :=
  local_ok envPlain 20 values own_typed .derived fresh versions eq
-- the program completes, and a write to `data` in its place throws
#guard ok_ (evalT E J false 20 writeOwn ρ (beginRun .derived h)) &&
  unsafe_ (evalT E J false 20 (.seq writeOwn writeProp) ρ (beginRun .derived h))
/-- The program that writes `data` has no type: the rule for a write needs state of the run. -/
example : ¬ Has (outer ρ) writeProp .own := by
  intro hh
  cases hh with
  | set h1 _ => cases h1 with | var h1 => cases h1
  | setCell h1 _ _ => cases h1 with | var h1 => cases h1

/-- `let l = $state([]); l.push(data)`: the value comes from outside the run, so the program has no type, and
  `local_write_ok` holds of the write. -/
def pushData : Tm PV := .push (.var 2) (.var 1)
def pushOuter : Tm PV := .state false 2 (.obj true) pushData
theorem reaches_mine : ∃ h' σ' ρ', Reaches E J false eq 4 pushData ρ' h' σ' 5 pushOuter ρ (beginRun .derived h) σ ∧
    Mine E J false eq ρ' h' σ' 4 pushData :=
  ⟨_, _, _, .stateBody ⟨_, rfl⟩ rfl .here, .push (i := 1) ⟨_, rfl⟩ rfl ⟨_, rfl⟩ rfl rfl⟩
example : ∃ h' σ' ρ', NotUnsafe ((evalT E J false 4 pushData ρ' h').exec eq σ').1 := by
  obtain ⟨h', σ', ρ', h1, h2⟩ := reaches_mine
  exact ⟨h', σ', ρ', local_write_ok envCalm envOwn .derived versions h1 h2⟩
#guard ok_ (evalT E J false 9 pushOuter ρ (beginRun .derived h)) &&
  unsafe_ (evalT E J false 9 (.seq pushOuter (.push (.get (.var 1) (.str "l")) (num 1))) ρ (beginRun .derived { h with
    objs := [.ord false [(.str "l", .prx 0)] 0] }))

/-! ### Modules -/

/-- `let count = $state(1); const data = $state({ a: count }); const inc = () => count = 2; inc()`. -/
def module : List (Dl PV) :=
  [.state false 0 (num 1), .state false 1 (.fld (.obj false) (.str "a") (.var 0)), .const 2 (.lam 9 (.asg 0 (num 2))),
    .run (.app (.var 2) .undef)]
def empty : H PV := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
def σ0 : Nat → SV PV := fun i => if i = cell then .mem empty else .unset
example : Versions empty := fun _ _ hr => by cases hr
example : RAt false (evalDs E J false 9 module [] (endRun empty)) (evalDs E J false 9 module [] (beginRun .effect empty)) :=
  module_as_component envSame envOwn 9 module [] (fun _ _ hr => by cases hr)
/-- `Sim` holds for the two memories from which the statements start, which differ. -/
example : Sim false (endRun h) (beginRun .effect h) ∧ (endRun h).run ≠ (beginRun .effect h).run := ⟨sim_start versions, by decide⟩
#guard match ((evalDs E J false 9 module [] (endRun empty)).exec eq σ0) with
  | (.ok ρ h', _, σ') => ρ.length == 3 && h'.prx.length == 1 && h'.owned.isEmpty && decide (val h' σ' 1 = jnum 2)
  | _ => false
#guard match ((evalDs E J false 9 module [] (beginRun .effect empty)).exec eq σ0) with
  | (.ok ρ h', _, σ') => ρ.length == 3 && h'.prx.length == 1 && h'.owned.length > 1 && decide (val h' σ' 1 = jnum 2)
  | _ => false

/-! ### Passing state -/

/-- `const get = () => count` and `{ get v() { return count }, count }` with accessors. -/
def ρ1 : Rho PV := (3, .rcd [(.str "v", .acc (.var 0) ρ), (.str "count", .ref 1 false)]) :: (2, .clo 9 (.var 0) ρ) :: ρ
example : Reader 1 (LV.acc (.var 0) ρ) ∧ Reader (P := PV) 1 (.ref 1 false) := ⟨.getter rfl, .cell _⟩
/-- `passing_value` for `f(count)` with `f = (x) => x`. -/
example : (evalT E J false 2 (.lam 9 (.var 9)) ρ h).exec eq σ = (.ok (.clo 9 (.var 9) ρ) h, [], σ) ∧
    val h σ 1 = jnum 1 ∧ find ρ 0 = some (.ref 1 false) := ⟨rfl, rfl, rfl⟩
/-- `Sourced`: `a` is a data property of the target, and `zz` is a property that no object has. -/
example : Sourced E h ⟨.ho 0, [], 2, false, 0⟩ (.str "a") ∧ Sourced E h ⟨.ho 0, [], 2, false, 0⟩ (.str "zz") :=
  ⟨.inr (.inr rfl), .inr (.inl rfl)⟩

/-- Effect 0 calls `get`, effect 1 reads `o.v`, effect 2 reads `o.count`, effect 3 reads `data.a`, and effect 4 is a block that
  writes `count` through a call. -/
def effs : Nat → Place × Tm PV
  | 0 => (.plainTag, .app (.var 2) .undef)
  | 1 => (.blockExpr, .get (.var 3) (.str "v"))
  | 2 => (.callTag, .get (.var 3) (.str "count"))
  | 3 => (.plainTag, .get (.var 1) (.str "a"))
  | _ => (.blockExpr, writeVar)
def g : Graph (SV PV) :=
  ⟨fun _ => .pure .missing, fun e => reaction E J false (some .runes) (effs e).1.kind 6 (effs e).2 ρ1, 4, fun _ => none, fun _ => .user,
    fun _ _ => none, some eq, none, fun _ => false, .spec⟩
def st0 : St (SV PV) := init g σ

theorem acyclic : g.Acyclic := fun _ => trivial
theorem std : g.Std := ⟨rfl, fun _ _ _ _ hv hw => by
  obtain ⟨_, rfl⟩ := hv; obtain ⟨_, rfl⟩ := hw; rfl⟩

/-- `template_reaction_fails` for effect 4. -/
example : (runEff g 4 st0).exc = true ∧ 4 ∈ (runEff g 4 st0).failed :=
  template_reaction_fails envOwn g (c := some .runes) (by decide) (p := .blockExpr) (by decide) (n := 6) (t := writeVar) (ρ := ρ1) rfl
    (st := st0) (h := h) rfl versions
    (.call ⟨_, rfl⟩ ⟨_, rfl⟩ (.second rfl rfl ⟨_, rfl⟩ (.here (n' := 4)))) (.var rfl ⟨_, rfl⟩ (by intro hm; cases hm))
/-- `accessor_depends` for a function (effect 0) and a getter (effect 1), and `cell_depends` for effect 2. -/
example : Sig.src 1 ∈ sigs ((runEff g 0 st0).effDeps 0) :=
  accessor_depends envOwn g rfl (e := 0) (c := some .runes) (k := .effect) (n := 6) (ρ := ρ1) rfl (st := st0) (h := h) rfl versions (by decide)
    (.call ⟨_, rfl⟩ ⟨_, rfl⟩ (.here (n' := 5))) rfl
example : Sig.src 1 ∈ sigs ((runEff g 1 st0).effDeps 1) :=
  accessor_depends envOwn g rfl (e := 1) (c := some .runes) (k := .block) (n := 6) (ρ := ρ1) rfl (st := st0) (h := h) rfl versions (by decide)
    (.getter ⟨_, rfl⟩ rfl (.here (n' := 5))) rfl
example : Sig.src 1 ∈ sigs ((runEff g 2 st0).effDeps 2) :=
  cell_depends envOwn g rfl (e := 2) (c := some .runes) (k := .derived) (n := 6) (ρ := ρ1) rfl (st := st0) (h := h) rfl versions (by decide)
    (.here (n' := 6)) ⟨_, rfl⟩ rfl (.cell _)
/-- `property_depends` for effect 3, whose read creates the source of the property. -/
example : ∃ s r' h2, prxAt h2 0 = some r' ∧ srcOf r'.sources (.str "a") = some s ∧ Sig.src s ∈ sigs ((runEff g 3 st0).effDeps 3) ∧
    ((evalT E J false 6 (.get (.var 1) (.str "a")) ρ1 (beginRun .effect (startRun .effect h))).exec g.srcEquals st0.src.val).1 =
      .ok (.js (val h2 σ s)) h2 :=
  property_depends envSrc envOwn g rfl (e := 3) (c := some .runes) (k := .effect) (n := 6) (n' := 5) (o := .var 1) (ov := .prx 0) (ρ := ρ1) rfl
    (st := st0) (h := h) rfl versions sources (i := 0) rfl .here ⟨_, rfl⟩ rfl rfl (.inr (.inr rfl))

/-! ### Assignments re-run the readers -/

def fl (st : St (SV PV)) : St (SV PV) := match flush g 9 st with | .ok st' => st' | _ => st
/-- The state after the first flush of the effects 0 to 3, reached from the declarations of the module. -/
def st1 : St (SV PV) :=
  fl (topRun g (top (M.bind (evalDs E J false 9 module []) (fun _ => M.pure ()))) (init g σ0))
/-- The state after a handler that evaluates `t`. -/
def after (t : Tm PV) : List Nat := (topRun g (top (handler E J false 9 t ρ1)) st1).sched
def dep (s e : Nat) : Bool := (st1.effDeps e).any (fun d => decide (d.sig = .src s))

theorem reachable : SReach g st1 := by
  unfold st1 fl
  split
  · rename_i st' hf; exact .flushOk 9 (.top _ (.init σ0 empty rfl)) hf
  · exact .top _ (.init σ0 empty rfl)

-- the hypotheses of `accessor_reruns` (effects 0, 1 and 2, the source of `count`) and `property_reruns` (effect 3) in this state
#guard st1.sched = [] ∧ st1.held = [] ∧ (List.range 4).all (fun e => st1.live e) ∧ dep 1 0 ∧ dep 1 1 ∧ dep 1 2 ∧ !dep 1 3
#guard match srcOf ((memOf st1).prx.getD 0 ⟨.undef, [], 0, false, 0⟩).sources (.str "a") with
  | some s => dep s 3 && !dep s 0 && decide (s < (memOf st1).nsrc) && decide (val (memOf st1) st1.src.val s = jnum 1)
  | none => false
-- and the conclusions: `count = 5`, `data.a = 5`; an equal value re-runs nothing
#guard (after writeVar).isPerm [0, 1, 2] ∧ after writeProp = [3] ∧ after (.asg 0 (num 2)) = [] ∧
  after (.set (.var 1) (.str "a") (num 1)) = []

/-- The graph of the effects 0 to 3 and a user effect 4 that calls a function that writes `count`, then writes `data.a`. -/
def gw : Graph (SV PV) :=
  { g with eff := fun e => if e = 4 then reaction E J false (some .runes) .effect 7 (.seq writeVar writeProp) ρ1 else g.eff e, nEff := 5 }
/-- The state in which the effects 0 to 3 have run, and the effect 4 is about to run. -/
def st2 : St (SV PV) :=
  [0, 1, 2, 3].foldl (fun st e => runEff gw e st) (topRun gw (top (M.bind (evalDs E J false 9 module []) (fun _ => M.pure ()))) (init gw σ0))
/-- The invariant that `effect_reruns` needs holds in every reachable state. -/
example {st : St (SV PV)} (hx : SReach g st) : InvR g st st.held := reachable_inv g acyclic std (sreach_base hx)
-- its other hypotheses in this state, and its conclusion for the effects 0 to 2 (`count`) and 3 (`data.a`)
#guard !st2.dead 4 ∧ (List.range 4).all (fun e => st2.live e && decide (st2.effStatus e = .clean)) ∧
  [0, 1, 2].all (fun e => (st2.effDeps e).any (fun d => decide (d.sig = .src 1)))
#guard (List.range 4).all (fun e => decide ((runEff gw 4 st2).effStatus e ≠ .clean) && decide (e ∈ (runEff gw 4 st2).sched))

/-! ### `delete`, `push` and `length` -/

/-- A module with `const list = $state([1, 2])` (the name 0), and effects that read `list.length`, `list[0]`, `list[1]` and
  `list[2]`. -/
def lst : List (Dl PV) := [.state false 0 (.fld (.fld (.obj true) (.idx 0) (num 1)) (.idx 1) (num 2))]
def key : Nat → PKey
  | 0 => .length
  | e + 1 => .idx e
def gl : Graph (SV PV) :=
  ⟨fun _ => .pure .missing, fun e => reaction E J false (some .runes) .effect 6 (.get (.var 0) (key e)) [(0, .ref 3 false)], 4,
    fun _ => none, fun _ => .user, fun _ _ => none, some eq, none, fun _ => false, .spec⟩
def stl : St (SV PV) :=
  match flush gl 9 (topRun gl (top (M.bind (evalDs E J false 9 lst []) (fun _ => M.pure ()))) (init gl σ0)) with
  | .ok st' | .error st' | .depthExceeded st' => st'
def afterl (t : Tm PV) : List Nat := (topRun gl (top (handler E J false 9 t [(0, .ref 3 false)])) stl).sched
#guard stl.sched = [] ∧ (List.range 4).all (fun e => stl.live e)
-- `delete_reruns`, `push_reruns` (`length` and the index 2, which effect 3 read before), `length_reruns` (`length` and the
-- removed index), and a `length` that does not change
#guard afterl (.del (.var 0) (.idx 0)) = [1] ∧ (afterl (.push (.var 0) (num 7))).isPerm [0, 3] ∧
  (afterl (.set (.var 0) PKey.length (num 1))).isPerm [0, 2] ∧ afterl (.set (.var 0) PKey.length (num 2)) = []

end SvelteReactivity.Pkg04State06.Examples
