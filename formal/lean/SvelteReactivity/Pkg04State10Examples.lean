/-
  Annex D.1, package 04-state-10: the hypotheses of the theorems of `Pkg04State10*.lean` are satisfiable, and hold
  together in a state of a small program in which something happens.
-/
import SvelteReactivity.Pkg04State10Machine
import SvelteReactivity.Pkg04State10Command

namespace SvelteReactivity.Pkg04State10.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg04State10 SvelteReactivity.Pkg04State10.Cmd
open SvelteReactivity.Pkg04State05.Cmd (PV O E memOf)

abbrev X := Ex PV
def num (n : Int) : XJ PV := .prim (.num n)
def lit (n : Int) : X := .lit (.num n)
def count : Key := .str "count"
def up : Key := .str "up"
def inc : Key := .str "inc"
def bump : Key := .str "bump"
def size : Key := .str "size"
def pcount : Acc := .priv 0 count

/-- `class A { count = $state(0); #count = $state(10); up = () => this.count++; inc(v) { return this.count++ }
  bump(v) { return v.#count++ } read(v) { return v.#count } }` and `class B extends A { constructor(v) { super(); this.size = $state.raw(v) } }`. -/
def C : Prog PV :=
  { js := J
    fields := [⟨0, false, count, false⟩, ⟨0, true, count, false⟩, ⟨1, false, size, true⟩]
    meths := [⟨0, inc, 1⟩, ⟨0, bump, 2⟩, ⟨0, .str "read", 3⟩]
    cls := fun c => match c with
      | 0 => ⟨none, .undef, [.state 0 (lit 0), .state 1 (lit 10), .own up (.arrow 0)], []⟩
      | 1 => ⟨some 0, .undef, [], [.state 2 .arg]⟩
      | _ => ⟨none, .undef, [], []⟩
    fns := fun f => match f with
      | 0 => .upd .this (.pub count) true false
      | 1 => .upd .this (.pub count) true false
      | 2 => .upd .arg pcount true false
      | _ => .get .arg pcount }

/-! ### The hypotheses about the environment and the program -/

theorem strict : Strict E (graphOf C 9 []).srcEquals := fun _ _ _ => rfl

/-- When no ordinary field has the name of a public state field of the program, none hides one. -/
theorem noHide_of {P : Type} {C : Prog P} (hC : C.Ordered)
    (h : ∀ c k e, .own k e ∈ (C.cls c).elems ++ (C.cls c).ctor → ∀ f ∈ C.fields, f.name ≠ k) : C.NoHide := by
  refine ⟨hC, fun c c' k e _ he d hl => ?_⟩
  unfold Prog.look at hl
  obtain ⟨b, _, hb⟩ := List.exists_of_findSome?_eq_some hl
  unfold Prog.protoOwn at hb
  cases hd : C.decl b false k with
  | none =>
    rw [hd] at hb
    cases hm : C.meths.findIdx? (fun m => decide (m.cls = b ∧ m.name = k)) with
    | none => rw [hm] at hb; cases hb
    | some m => rw [hm] at hb; cases hb
  | some d' =>
    unfold Prog.decl at hd
    rw [List.findIdx?_eq_some_iff_getElem] at hd
    obtain ⟨hlt, h1, _⟩ := hd
    simp only [decide_eq_true_eq] at h1
    exact h c' k e he _ (List.getElem_mem hlt) h1.2.2

theorem ordered : C.Ordered := fun c b h => by
  match c, h with
  | 0, h => cases h
  | 1, h => cases h; decide
  | _ + 2, h => cases h

theorem noHide : C.NoHide := noHide_of ordered (fun c k e he f hf => by
  match c, he with
  | 0, he =>
    simp only [C, List.append_nil, List.mem_cons, reduceCtorEq, Elem.own.injEq, List.not_mem_nil, or_false, false_or] at he
    obtain ⟨rfl, _⟩ := he
    revert f; decide
  | 1, he => simp [C] at he
  | _ + 2, he => simp [C] at he)

/-! ### A module -/

/-- Effect 0 reads `x.count`, effect 1 reads `x.#count` in a method of `x`, effect 2 reads `y.count`, effect 3 reads `y.size`. -/
def effs : List X :=
  [.get (.gvar 0) (.pub count), .callM (.gvar 0) (.str "read") (.gvar 0), .get (.gvar 1) (.pub count), .get (.gvar 1) (.pub size)]
/-- Derived 0 is `x.count`, derived 1 is `y.read(x)`. -/
def ders : List X := [.get (.gvar 0) (.pub count), .callM (.gvar 1) (.str "read") (.gvar 0)]
def g : Graph (SV PV) := graphOf C 9 effs ders
/-- `x = new A(); y = new B(5)`. -/
def setup : X := .seq (.setG 0 (.new 0 .undef)) (.setG 1 (.new 1 (lit 5)))

theorem acyclic : g.Acyclic := fun _ => rder_below _ _ _
theorem std : g.Std := ⟨rfl, fun _ _ _ h _ _ => of_decide_eq_true h⟩
theorem envObj : EnvObj E :=
  ⟨⟨⟨fun _ _ _ => .pure _, fun _ => .throw _⟩, ⟨fun _ _ _ => .pure _, fun _ => .throw _⟩⟩, fun _ _ _ => .pure _, fun _ => .throw _⟩
theorem module : Module C g :=
  ⟨fun _ => ⟨.effect, _, rfl, body_safe envObj ordered _ _⟩, fun _ _ => rfl, fun v w h => svEq_mem O v w h⟩

def fl (st : St (SV PV)) : St (SV PV) := match flush g 9 st with | .ok st' => st' | _ => st
def run (st : St (SV PV)) (e : X) : St (SV PV) := topRun g (top (body E C 9 e)) st
/-- The state after the setup and the first flush. -/
def st : St (SV PV) := fl (run (init g (valsOf C)) setup)

theorem fl_reach {s : St (SV PV)} (hr : FReach C g s) : FReach C g (fl s) := by
  unfold fl
  split
  · rename_i st' hf; exact .flushOk 9 hr hf
  · exact hr
theorem run_reach {s : St (SV PV)} (hr : FReach C g s) (e : X) : FReach C g (run s e) := .top _ (body_safe envObj ordered _ _) hr
theorem reach : FReach C g st := fl_reach (run_reach (.init _ rfl (fun s hs => by
  have : s ≠ cell := by unfold cell; omega
  simp [valsOf, this])) _)

def h : H PV := memOf st
theorem hmem : (∃ h', st.src.val cell = .mem h') → st.src.val cell = .mem h := fun ⟨h', hh⟩ => by unfold h memOf; rw [hh]
/-- `Good` holds for the memory of the state, so the theorems of `Pkg04State10Fields.lean` apply to what any handler does next. -/
example (hm : st.src.val cell = .mem h) : Good C (StateExt.endRun h) st.src.val := (freach_mem module reach hm).endRun

/-- `FieldAt`, computed. -/
def fieldB (h : H PV) (a : Nat) (r : Acc) (d : Nat) : Bool :=
  match r with
  | .pub k => match instAt h a with
    | some (c, els) => (propOf els k.pk).isNone && decide (C.look c k = some (.acc d))
    | none => false
  | .priv c x => decide (C.decl c true x = some d)
theorem fieldB_sound {h : H PV} {a : Nat} {r : Acc} {d : Nat} (hb : fieldB h a r d = true) : FieldAt C h a r d := by
  cases r with
  | pub k =>
    unfold fieldB at hb
    cases hi : instAt h a with
    | none => rw [hi] at hb; cases hb
    | some q =>
      obtain ⟨c, els⟩ := q
      rw [hi] at hb
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hb
      exact ⟨c, els, hi, hb.1, hb.2⟩
  | priv c x => exact of_decide_eq_true (p := C.decl c true x = some d) hb

/-- The addresses of `x` and `y`: the methods and the variables of the module come first. -/
def x : Nat := 4
def y : Nat := (match recAt h 3 with | some r => (match propOf r.els (.idx 1) with | some (.ext a) => a | _ => 0) | none => 0)
def slot (a d : Nat) : Nat := (slotOf h a d).getD 0
def dep (s e : Nat) : Bool := (st.effDeps e).any (fun q => decide (q.sig = .src s))

/-- `Runs` holds for a variable and a literal, from every memory. -/
example (n : Nat) (fr : Frame PV) (h : H PV) (σ : Nat → SV PV) (eq : Nat → SV PV → SV PV → Bool) (k : Int) :
    (∃ v, Runs E C eq n fr (.gvar 0) h σ v h [] σ) ∧ Runs E C eq n fr (lit k) h σ (num k) h [] σ := ⟨⟨_, rfl⟩, rfl⟩
-- the memory cell holds a memory; the fields of the instances, with their sources
#guard ((match st.src.val cell with | .mem _ => true | _ => false) : Bool) ∧ st.sched = [] ∧ st.held = [] ∧ x ≠ y
#guard fieldB h x (.pub count) 0 ∧ fieldB h x pcount 1 ∧ fieldB h y (.pub count) 0 ∧ fieldB h y (.pub size) 2 ∧ !fieldB h x (.pub size) 2
#guard (slotOf h x 0).isSome ∧ (slotOf h x 1).isSome ∧ (slotOf h y 0).isSome ∧ (slotOf h y 1).isSome ∧ (slotOf h y 2).isSome ∧ (slotOf h x 2).isNone
#guard [slot x 0, slot x 1, slot y 0, slot y 1, slot y 2].Nodup

/-! ### The conclusions in this state -/

-- `field_read_depends`: each effect depends on the source of the field and of the instance that it reads
#guard dep (slot x 0) 0 ∧ dep (slot x 1) 1 ∧ dep (slot y 0) 2 ∧ dep (slot y 2) 3 ∧ (List.range 4).all (fun e => (st.effDeps e).length = 1 ∧ st.live e)
/-- The value of a derived in a state. -/
def dval (st : St (SV PV)) (k : Nat) : Option (XJ PV) := match (get g st.src (.der k) st.ds).2 with | .js v => some v | _ => none
-- `derived_reads_fields`: `x.count` and `x.#count`, before and after assignments, without a flush
#guard decide (dval st 0 = some (num 0)) ∧ decide (dval st 1 = some (num 10)) ∧ decide (dval (run st (.upd (.gvar 0) (.pub count) true false)) 0 = some (num 1)) ∧
  decide (dval (run st (.callM (.gvar 0) bump (.gvar 0))) 1 = some (num 11)) ∧ decide (dval (run st (.callM (.gvar 0) bump (.gvar 1))) 1 = some (num 10))
-- `field_write_reruns`, `field_write_quiet`: `x.count = 1`, `x.count = 0`, `y.count++`, `x.bump(x)`, `x.bump(y)`, `y.size = 6`
#guard (run st (.set (.gvar 0) (.pub count) (lit 1))).sched = [0] ∧ (run st (.set (.gvar 0) (.pub count) (lit 0))).sched = []
#guard (run st (.upd (.gvar 1) (.pub count) true false)).sched = [2] ∧ (run st (.callM (.gvar 0) bump (.gvar 0))).sched = [1] ∧
  (run st (.callM (.gvar 0) bump (.gvar 1))).sched = [] ∧ (run st (.set (.gvar 1) (.pub size) (lit 6))).sched = [3]
-- `logic_short`, `logic_takes`: `x.count &&= 1` and `x.count ||= 1`; `x.count` is `0`
#guard LOp.takes C.js.js .or (num 0) ∧ !LOp.takes C.js.js .and (num 0) ∧ !LOp.takes C.js.js .nullish (num 0)
#guard (run st (.logic (.gvar 0) (.pub count) .and (lit 1))).sched = [] ∧ (run st (.logic (.gvar 0) (.pub count) .or (lit 1))).sched = [0]

/-- The result of an expression in this state. -/
def value (e : X) : Option (XJ PV) := match ((eval E C 9 ⟨.undef, .undef⟩ e (StateExt.endRun h)).exec g.srcEquals st.src.val).1 with
  | .ok v _ => some v
  | .err _ _ => none
#guard decide (value (.gvar 0) = some (.ext x)) ∧ decide (value (.gvar 1) = some (.ext y))
-- `logic_short_derived`, `assign_derived_throws`
#guard decide (value (.derived (.logic (.gvar 0) (.pub count) .and (lit 1))) = some (num 0)) ∧
  decide (value (.derived (.logic (.gvar 0) (.pub count) .or (lit 1))) = none) ∧ decide (value (.derived (.set (.gvar 0) (.pub count) (lit 1))) = none)
-- `assignment_value`: `(x.#count = {})` is a state proxy, and `(x.count = {})` is the object
#guard decide (value (.set (.gvar 0) pcount (.obj false [])) = some (.prx 0)) ∧
  ((match value (.set (.gvar 0) (.pub count) (.obj false [])) with | some (.ho _) => true | _ => false) : Bool)
-- `in_and_own`, `enumeration`: `up` is an own property, `count` and `size` are not
#guard decide (value (.inn count (.gvar 1)) = some (.prim (.bool true))) ∧ decide (value (.hasOwn (.gvar 1) count) = some (.prim (.bool false))) ∧
  decide (value (.hasOwn (.gvar 1) up) = some (.prim (.bool true))) ∧ ((match instAt h y with | some (_, els) => ownNames els == [up] | none => false) : Bool)
-- `inherited_accessor`: `count` of `B`
example : C.decl 0 false count = some 0 ∧ C.anc 1 = [1] ++ 0 :: [] ∧ ∀ c ∈ [1], C.protoOwn c count = none := by decide
/-- `public_private_distinct`. -/
example : C.decl 0 false count = some 0 ∧ C.decl 0 true count = some 1 := by decide
/-- `new_fields`: what `B` and its superclass declare. -/
example : C.Declares 0 0 ∧ C.Declares 0 1 ∧ C.Declares 1 2 :=
  ⟨⟨lit 0, by simp [C]⟩, ⟨lit 10, by simp [C]⟩, ⟨.arg, by simp [C]⟩⟩
-- `method_this`, `detached_this`, `arrow_this`: `x.inc()`, `x.inc.call(y)`, `x.up.call(y)`, and `x.inc.call(undefined)`
#guard (run st (.callM (.gvar 0) inc .undef)).sched = [0] ∧ (run st (.callV (.get (.gvar 0) (.pub inc)) (.gvar 1) .undef)).sched = [2] ∧
  (run st (.callV (.get (.gvar 0) (.pub up)) (.gvar 1) .undef)).sched = [0] ∧
  decide (value (.callV (.get (.gvar 0) (.pub inc)) .undef .undef) = none)

/-- `field_declaration`: a new instance has no state field yet. -/
example : propOf (P := PV) [] (slotKey 0) = none := rfl

/-- `Reaches`: the program `x.read(x)` of effect 1 arrives in the method at `v.#count`, which reads the field. -/
example (h : H PV) (σ : Nat → SV PV) (eq : Nat → SV PV → SV PV → Bool) (fr : Frame PV) {ov : XJ PV} {j : Nat} {els : List (PKey × XJ PV)}
    (h1 : Runs E C eq 9 fr (.gvar 0) h σ ov h [] σ) (h2 : (getRef E C ov (.pub (.str "read")) h).exec eq σ = (.ok (.ext j) h, [], σ))
    (h3 : recAt h j = some ⟨.fn, 3, els⟩) :
    Reaches E C eq 8 ⟨(propOf els (.sym 0)).getD ov, ov⟩ (.get .arg pcount) h σ 9 fr (.callM (.gvar 0) (.str "read") (.gvar 0)) h σ ∧
      (Ex.get (P := PV) .arg pcount).reads = some (.arg, pcount) :=
  ⟨.method h1 h2 h1 h3 .here, rfl⟩

/-- `InitAt`: `new B(v)` arrives in the constructor of `B` at the argument of `this.size = $state.raw(v)`. -/
example (i : Nat) (v : XJ PV) (h h1 : H PV) (σ σ1 : Nat → SV PV) (eq : Nat → SV PV → SV PV → Bool) (A : List (Prg.Act (SV PV)))
    (hs : (superPart E C 5 1 i v h).exec eq σ = (.ok () h1, A, σ1)) : InitAt E C eq i 5 ⟨.ext i, v⟩ .arg h1 σ1 6 1 v h σ :=
  .ctor (x := .state 2 .arg) (l1 := []) (l2 := []) hs rfl rfl rfl

/-- `NoSet`: the derived that reads `x.count`. -/
example : ∀ h : H PV, (getG C 0 h).NoSet := fun _ => trivial

/-- `Assigns`: `x.count = 1`. -/
example (h : H PV) (σ : Nat → SV PV) (eq : Nat → SV PV → SV PV → Bool) (fr : Frame PV) {a : Nat} (h1 : Runs E C eq 9 fr (.gvar 0) h σ (.ext a) h [] σ) :
    Assigns E C eq 9 fr h σ a (.pub count) (.set (.gvar 0) (.pub count) (lit 1)) (num 1) h σ := .set (A2 := []) h1 rfl

end SvelteReactivity.Pkg04State10.Examples
