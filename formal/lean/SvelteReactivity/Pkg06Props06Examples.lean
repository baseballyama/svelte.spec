/-
  Annex D.1, package 06-props-06: the hypotheses of the theorems of `Pkg06Props06*.lean` are satisfiable, and hold together in a state of a small program in which something happens:
  a parent with a state variable `{ a: { n: 1 } }` and a plain object, a child, and effects of the parent and of the child that read them.
-/
import SvelteReactivity.Pkg06Props06Command
import SvelteReactivity.Pkg06Props06Readers

namespace SvelteReactivity.Pkg06Props06.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.Pkg04State05.Cmd (PV E O memOf)

abbrev V := XJ PV
def num (n : Int) : V := .prim (.num n)
def key : PKey := .str "value"
def ka : PKey := .str "a"
def kn : PKey := .str "n"

def h0 : H PV := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
def σ0 : Nat → SV PV := fun i => if i = cell then .mem h0 else .unset

/-- `{ a: { n: 1 } }`. -/
def lit : M PV V := M.bind (allocObj (.ord false [(kn, num 1)] 0)) (fun a => allocObj (.ord false [(ka, a)] 0))
/-- `let p = $state({ a: { n: 1 } })`, whose sources are 1 (the version of the proxy) and 2; and the source 3 of a store that holds a plain object. -/
def setup : M PV Unit := M.bind lit (fun v => M.bind (stateVar E false v) (fun _ => M.bind lit (fun w => M.bind (stateVar E true w) (fun _ => M.pure ()))))
def sp : Nat := 2
def ss : Nat := 3

/-- The ways to pass the prop. -/
def byGetter : Args PV := [(key, .getter (getVar sp))]
def byBind : Args PV := [(key, .bind false (getVar sp) (fun v => M.bind (setVarX E sp false v) (fun _ => M.pure ())))]
def byStore : Args PV := [(key, .bind true (getVar ss) (setSafe E.O ss))]
def plainArg : Args PV := [(key, .getter (getVar ss))]
def d : Field PV := ⟨key, .str "v", true, none, none⟩
def inst (A : Args PV) : Inst PV := ⟨A, true, true, true, false⟩
/-- `v.a.n = w` and `v.a.n++`, where `v` is the local binding of the prop `value`. -/
def asg (w : V) : Mutation PV := ⟨.prop d, [⟨.name, ka⟩], ⟨.name, kn⟩, .assign w, false⟩
def inc : Mutation PV := ⟨.prop d, [⟨.name, ka⟩], ⟨.literal, kn⟩, .update (fun _ => M.pure (num 2)), false⟩

/-- Effect 0 is one of the parent, and effect 1 one of the child: both read `p.a.n`; effect 2 reads `$store.a.n`. -/
def eff (rd : M PV V) : M PV Unit := M.bind (M.bind rd (fun o => getMember E o ka)) (fun o => M.bind (getMember E o kn) (fun _ => M.pure ()))
def eq : Nat → SV PV → SV PV → Bool := fun s => if s = ss then safeEq O else svEq O
def g : Graph (SV PV) := ⟨fun _ => .pure .missing, fun e => react .effect (eff (match e with | 0 => getVar sp | 1 => readLocal byGetter d | _ => getVar ss)), 3,
  fun _ => none, fun _ => .user, fun _ _ => none, some eq, none, fun _ => false, .spec⟩
def fl (st : St (SV PV)) : St (SV PV) := match flush g 9 st with | .ok st' => st' | _ => st
def st : St (SV PV) := fl (topRun g (top setup) (init g σ0))
def h : H PV := memOf st
def σ : Nat → SV PV := st.src.val
def after (A : Args PV) (m : Mutation PV) : St (SV PV) := topRun g (top (mutate E (inst A) m)) st

/-! ### The environment and the graph -/

theorem env_keepW : EnvKeepW E := fun _ _ _ => .pure _
theorem env_quiet : EnvQuiet E := fun _ _ _ => .pure _
theorem quiet_getVar (s : Nat) : QuietOp (getVar s : M PV V) := .bind (.getS s) (fun _ => .pure _)
theorem keepW_getVar (s : Nat) : KeepW (getVar s : M PV V) := .bind (.getS s) (fun _ => .pure _)
/-- `hA` of the theorems: the attributes of a parent that passes a variable, with or without `bind:`. -/
theorem quiet_args (a : Arg PV) (ha : QuietOp a.read) (k : PKey) : QuietOp (propGet [(key, a)] k) := by
  unfold propGet argOf argOf; split
  · rename_i h; split at h
    · cases h; exact ha
    · cases h
  · exact .pure _
theorem keepW_args (a : Arg PV) (ha : KeepW a.read) (k : PKey) : KeepW (propGet [(key, a)] k) := by
  unfold propGet argOf argOf; split
  · rename_i h; split at h
    · cases h; exact ha
    · cases h
  · exact .pure _
example (k : PKey) : QuietOp (propGet byGetter k) ∧ QuietOp (propGet byBind k) ∧ QuietOp (propGet byStore k) ∧ KeepW (propGet byGetter k) :=
  ⟨quiet_args (.getter _) (quiet_getVar sp) k, quiet_args (.bind _ _ _) (quiet_getVar sp) k, quiet_args (.bind _ _ _) (quiet_getVar ss) k, keepW_args (.getter _) (keepW_getVar sp) k⟩
example (w : V) : (asg w).upd.Quiet ∧ inc.upd.Quiet := ⟨trivial, fun _ => .pure _⟩
/-- `mutation_bound_none` and `mutation_production_none`: the conversions, the updates and the setters of the program emit no warning. -/
theorem prims : KeepW.Prims E := fun _ => .throw _
example (w : V) : (asg w).upd.KeepW ∧ inc.upd.KeepW := ⟨trivial, fun _ => .pure _⟩
example (v : V) : KeepW (setSafe E.O ss v : M PV Unit) := .setSafe _ _ _
/-- `mutation_bound_none`, with no hypothesis left: a mutation of a prop bound to a store subscription, in every state. -/
example (w : V) (eq : Nat → SV PV → SV PV → Bool) (σ : Nat → SV PV) (h : H PV) : ((mutate E (inst byStore) (asg w) h).exec eq σ).1.mem.warns = h.warns :=
  mutation_bound_none env_keepW prims (keepW_args (.bind _ _ _) (keepW_getVar ss)) (m := asg w) trivial (d := d) rfl (store := true) (get := getVar ss) (set := setSafe E.O ss) rfl (fun _ => .setSafe _ _ _) eq σ h

theorem acyclic : g.Acyclic := fun _ => trivial
theorem std : g.Std := ⟨rfl, fun _ _ _ _ hv hw => by obtain ⟨_, rfl⟩ := hv; obtain ⟨_, rfl⟩ := hw; rfl⟩
theorem sreachable : SReach g st := by
  have h1 : SReach g (topRun g (top setup) (init g σ0)) := .top _ (.init σ0 h0 (by simp [σ0]))
  unfold st fl
  split
  · rename_i st' hf; exact .flushOk 9 h1 hf
  · exact h1
theorem reachable : Reachable g st := sreach_base sreachable
/-- `store_notify_schedules`: the source of the store uses SafeEquals; `Strict` holds for a graph without stores. -/
example : ∀ v w, g.srcEquals ss v w = safeEq E.O v w := fun _ _ => rfl
example : Strict E ({ g with srcEq := some (fun _ => svEq O) } : Graph (SV PV)).srcEquals := fun _ _ _ => rfl

/-! ### The warnings -/

/-- The run of a mutation from the state of the program: its result and its warnings. -/
def warnsOf (I : Inst PV) (m : Mutation PV) : List String := ((mutate E I m (endRun h)).exec g.srcEquals σ).1.mem.warns
def okOf (I : Inst PV) (m : Mutation PV) : Bool := match ((mutate E I m (endRun h)).exec g.srcEquals σ).1 with | .ok _ _ => true | _ => false
-- `mutation_warning_iff`: both runs complete, and the prop, which is renamed, has no local value and no fallback
example (h : H PV) (σ : Nat → SV PV) : NotAssigned d h σ := fun _ hl => by cases hl
#guard okOf (prod (inst byGetter)) (asg (num 5)) ∧ okOf (inst byGetter) (asg (num 5)) ∧ okOf (inst byGetter) inc
#guard warnsOf (inst byGetter) (asg (num 5)) = ["ownership_invalid_mutation"] ∧ warnsOf (inst byGetter) inc = ["ownership_invalid_mutation"]
-- the cases without a warning: bound, plain object, production mode, no parent, absent, a comment, another form of key
#guard warnsOf (inst byBind) (asg (num 5)) = [] ∧ warnsOf (inst plainArg) (asg (num 5)) = [] ∧ warnsOf (prod (inst byGetter)) (asg (num 5)) = [] ∧
  warnsOf { inst byGetter with hasParent := false } (asg (num 5)) = [] ∧ warnsOf (inst byGetter) { asg (num 5) with ignored := true } = [] ∧
  warnsOf (inst byGetter) { asg (num 5) with last := ⟨.other, kn⟩ } = []
#guard ((mutate E (inst []) { asg (num 5) with root := .prop { d with fallback := some (.prx 0) } } (endRun h)).exec g.srcEquals σ).1.mem.warns = []

-- `mutation_undefined`: the parent passes `undefined`, and the fallback is a state proxy
#guard ((mutate E (inst [(key, .value .undef)]) { asg (num 5) with root := .prop { d with fallback := some (.prx 0) } } (endRun h)).exec g.srcEquals σ).1.mem.warns = []

/-- `AllProxies`: the state proxy 0 and its property `a`, the state proxy 1, in a memory. -/
def h1 : H PV := ⟨[⟨.ho 1, [(ka, 3)], 1, false, 0⟩, ⟨.ho 0, [], 2, false, 0⟩], [], 4, none, 0, false, [], [], [], [(3, .js (.prx 1))]⟩
example : AllProxies E eq h1 (fun _ => .unset) (.prx 0) [ka] := .step (w := .prx 1) (h1 := h1) (σ1 := fun _ => .unset) (A := [.get 3]) rfl rfl (.last rfl)
example : ¬ AllProxies E eq h1 (fun _ => .unset) (.ho 0) [] := fun h => by cases h; contradiction
/-- `Warns` holds together: `value.a.n = 5` with the prop value `h1`'s state proxy 0. -/
example : Warns E eq (inst [(key, .value (.prx 0))]) (asg (num 5)) d h1 (fun _ => .unset) where
  dev := rfl
  client := rfl
  notIgnored := rfl
  keys := by intro k hk; simp [asg] at hk; rcases hk with rfl | rfl <;> decide
  parent := rfl
  present := ⟨_, rfl, by simp⟩
  proxies := ⟨.prx 0, h1, [], fun _ => .unset, rfl, .step (w := .prx 1) (h1 := h1) (σ1 := fun _ => .unset) (A := [.get 3]) rfl rfl (.last rfl)⟩
/-- `BindWarns` holds together, for a shorthand prop. -/
example : BindWarns E eq (inst [(key, .value (.prx 0))]) { d with name := key } false h1 (fun _ => .unset) where
  dev := rfl
  client := rfl
  notIgnored := rfl
  parent := rfl
  shorthand := rfl
  present := ⟨_, rfl, by simp⟩
  proxy := ⟨.prx 0, h1, rfl, rfl⟩
def bindWarns (A : Args PV) (d : Field PV) : List String := ((bindChild E (inst A) d false (endRun h)).exec g.srcEquals σ).1.mem.warns
def short : Field PV := { d with name := key }
#guard bindWarns byGetter short = ["ownership_invalid_binding"] ∧ bindWarns byBind short = [] ∧ bindWarns plainArg short = [] ∧ bindWarns [] short = []

/-- `ToStore` holds of a grandchild: the child has a bindable prop that is bound to a store subscription, and passes it on. -/
example (A : Args PV) (get : M PV (XJ PV)) (set : XJ PV → M PV Unit) (hA : argOf A d.key = some (.bind true get set)) :
    ToStore (E := E) set (inst [(d.key, bindAttr E (inst A) d)]) d :=
  .through (I := inst A) (d := d) (.direct hA) rfl (by simp [inst, argOf])

/-! ### The updates -/

def dep (s e : Nat) : Bool := (st.effDeps e).any (fun d => decide (d.sig = .src s))
theorem dep_sound {s e : Nat} (hd : dep s e = true) : EffDependsOn st (.src s) e := by
  simp only [dep, List.any_eq_true, decide_eq_true_eq] at hd
  obtain ⟨d, h1, h2⟩ := hd
  exact ⟨d, h1, .inl h2⟩
/-- The source of `n` in the state proxy 1. -/
def sn : Nat := ((prxAt h 1).bind (fun r => srcOf r.sources kn)).getD 0
-- the hypotheses of `proxy_mutation_schedules`, `reader_depends` and `store_notify_schedules`: the effects are live, not scheduled, not held, and depend on the sources; none depends on the memory cell
#guard ((match st.src.val cell with | .mem _ => true | _ => false) : Bool) ∧ st.sched = [] ∧ st.held = [] ∧ (List.range 3).all (fun e => st.live e && !dep cell e)
#guard dep sn 0 ∧ dep sn 1 ∧ !dep sn 2 ∧ dep ss 2 ∧ sn < h.nsrc ∧ sn ≠ sp ∧ ss < h.nsrc
#guard (match ((receiver E byGetter (asg (num 5)) (endRun h)).exec g.srcEquals σ).1 with | .ok (.prx 1) _ => true | _ => false)
-- `proxy_mutation_schedules`: an effect of the parent and one of the child, for an unbound and for a bound prop; an equal value is no change
#guard (after byGetter (asg (num 5))).sched = [0, 1] ∧ (after byBind (asg (num 5))).sched = [0, 1] ∧ (after byGetter inc).sched = [0, 1] ∧ (after byGetter (asg (num 1))).sched = []
-- `mutation_change_schedules`
#guard decide ((after byGetter (asg (num 5))).src.val sn ≠ st.src.val sn)
-- `proxy_mutation_current`: the flush completes, and the effects are clean and have their values
#guard (match flush g 9 (after byGetter (asg (num 5))) with
  | .ok s => (List.range 3).all (fun e => s.live e && decide (s.effStatus e = .clean)) ∧ s.failed = [] ∧ s.held = [] ∧ (s.effDeps 1).any (fun d => decide (d.val = .js (num 5)))
  | _ => false)
-- `plain_mutation`: the plain object of the store, read without `bind:`; nothing is scheduled, and the object is changed
#guard (after plainArg (asg (num 5))).sched = [] ∧ ((match (memOf (after plainArg (asg (num 5)))).objs[2]? with | some (HObj.ord false ps 0) => decide (propOf ps kn = some (num 5)) | _ => false) : Bool)
example (h : H PV) : PlainFor E h (.ho 2) kn := plainFor_ho h 2 kn (by intro a f e c; simp only [tInh]; split <;> simp [E, Pkg04State05.Cmd.T])
example : notified (inst plainArg) (.prop d) = none := rfl
-- `mutate_notified`, `store_notify_schedules`: the same object through a store subscription; its reader runs
#guard (after byStore (asg (num 5))).sched = [2] ∧ (after byStore (asg (num 1))).sched = [2]
#guard ss ≠ cell ∧ ((match ((readLocal byStore d (endRun h)).exec g.srcEquals σ).1 with | .ok (.ho 3) _ => true | _ => false) : Bool)
/-! An array in state, `$state({ a: [1, 2] })`: effect 0 reads its keys, 1 its `length`, 2 its element 1. -/

theorem lengths : Lengths E where
  strict := fun a b => by
    show (PV.num a == PV.num b) = decide (a = b)
    by_cases h : a = b
    · subst h; simp
    · have : ¬ (a : Int) = b := by omega
      simp [h, this]
  toU32 := fun a ha => by show ((a : Int) % 4294967296).toNat = a; omega

def arrSetup : M PV Unit := M.bind (allocObj (.ord true [(.idx 0, num 1), (.idx 1, num 2)] 2)) (fun a => M.bind (allocObj (.ord false [(ka, a)] 0)) (fun v => M.bind (stateVar E false v) (fun _ => M.pure ())))
def arrEff (e : Nat) : M PV Unit := M.bind (M.bind (readLocal byGetter d) (fun o => getMember E o ka)) (fun o => match e with
  | 0 => M.bind (vKeys E o) (fun _ => M.pure ())
  | 1 => M.bind (getMember E o PKey.length) (fun _ => M.pure ())
  | _ => M.bind (getMember E o (.idx 1)) (fun _ => M.pure ()))
def ga : Graph (SV PV) := ⟨fun _ => .pure .missing, fun e => react .effect (arrEff e), 3, fun _ => none, fun _ => .user, fun _ _ => none, some (fun _ => svEq O), none, fun _ => false, .spec⟩
def sta : St (SV PV) := match flush ga 9 (topRun ga (top arrSetup) (init ga σ0)) with | .ok st' => st' | _ => init ga σ0
def ha : H PV := memOf sta
def arrMut (k : PKey) (w : V) : Mutation PV := ⟨.prop d, [⟨.name, ka⟩], ⟨.name, k⟩, .assign w, false⟩
def afterA (k : PKey) (w : V) : List Nat := (topRun ga (top (mutate E (inst byGetter) (arrMut k w))) sta).sched
def arr : PR PV := (prxAt ha 1).getD ⟨.undef, [], 0, false, 0⟩
def depA (s e : Nat) : Bool := (sta.effDeps e).any (fun d => decide (d.sig = .src s))
def ls : Nat := (srcOf arr.sources PKey.length).getD 0
def s1 : Nat := (srcOf arr.sources (.idx 1)).getD 0
example : Strict E ga.srcEquals ∧ ga.Acyclic := ⟨fun _ _ _ => rfl, fun _ => trivial⟩
-- the hypotheses of `proxy_new_key_schedules`, `proxy_index_length_schedules`, `proxy_length_schedules` and `proxy_removed_schedules`
#guard arr.isArray ∧ (prxAt ha 1).isSome ∧ sta.sched = [] ∧ sta.held = [] ∧ (List.range 3).all (fun e => sta.live e) ∧ depA arr.version 0 ∧ depA ls 1 ∧ depA s1 2 ∧
  arr.version < ha.nsrc ∧ ls < ha.nsrc ∧ s1 < ha.nsrc
#guard srcOf arr.sources (.idx 5) = none ∧ tGop E ha.objs arr.target (.idx 5) = none ∧ inhIgnored E ha.objs arr.target (.idx 5) = false
#guard decide (cur ha sta.src.val ls = .js (num 2)) ∧ decide (cur ha sta.src.val s1 ≠ .missing) ∧ E.O.numIs (.num 1) (E.O.toU32 (.num 1))
#guard (match ((receiver E byGetter (arrMut (.idx 5) (num 5)) (endRun ha)).exec ga.srcEquals sta.src.val).1 with | .ok (.prx 1) _ => true | _ => false)
-- their conclusions: a new index schedules the readers of the keys and of `length`; a smaller length those of `length` and of the removed element, too; an equal length none. (Object.keys also reads the descriptors
-- of the properties, and with them their values, sec-stateproxygetownproperty.)
#guard (afterA (.idx 5) (num 5)).mergeSort = [0, 1] ∧ (afterA PKey.length (num 1)).mergeSort = [0, 1, 2] ∧ afterA PKey.length (num 2) = [] ∧ (afterA PKey.length (num 9)).mergeSort = [0, 1] ∧ (afterA (.idx 1) (num 5)).mergeSort = [0, 2]

/-- `mutate_not_notified`: a binding with another setter. -/
example (f : V → M PV Unit) : SameGet byBind [(key, .bind false (getVar sp) f)] d where
  read := by intro k; unfold propGet byBind argOf argOf; by_cases h : key = k <;> simp [h, Arg.read]
  bound := by simp [setterOf, byBind, argOf, d]

/-- `Sourced` and `pget_records`: a property that the target has, and one that it does not have. -/
example : Sourced E { h1 with objs := [.ord false [(kn, num 1)] 0] } (.ho 0) kn ∧ Sourced E h1 (.ho 0) ka := ⟨.inr ⟨num 1, true, true, rfl⟩, .inl rfl⟩
example : ownAs (startRun .effect h1) 0 = false ∧ ownAs (startRun .effect h1) 1 = true := ⟨rfl, rfl⟩
/-- `setSafe_object`: an object is not equal to itself, and `NaN` is equal to `NaN`. -/
example : safeEq O (.js (.ho 0)) (.js (.ho 0)) = false ∧ safeEq O (.js (.prim .nan)) (.js (.prim .nan)) = true ∧ safeEq O (.js (num 1)) (.js (num 1)) = true := by decide

end SvelteReactivity.Pkg06Props06.Examples
