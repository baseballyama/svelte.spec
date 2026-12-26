/-
  Annex D.1, package 06-props-08: the hypotheses of the theorems can hold together. The state is the state
  proxy of `{ a: { b: 1 } }` and a state variable (source 2) that holds 1; `$inspect(o).with(cb)` and other
  `$inspect` expressions run on it with the functions that the command runs.

  Clause references: sec-evaluateinspect, sec-inspect-rune-client.
-/
import SvelteReactivity.Pkg06Props08Iso
import SvelteReactivity.Pkg06Props08Unsafe
import SvelteReactivity.StateExtCommand

namespace SvelteReactivity.Pkg06Props08.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg14ElementDirectives06
open SvelteReactivity.StateExt.Cmd (XP O tOracle stdInv)

/-- What a run goes through, if it calls the callback (`Completes`). -/
def pathOf {P : Type} [DecidableEq P] (C : Ctx P) (I : Inspect P) (h : H P) (σ : Nat → SV P) : Option (Path P) :=
  match I.withType, ((I.thunk h).exec (eqs C.E) σ).1 with
  | true, .ok vals h1 =>
    match ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).1 with
    | .ok cs h2 =>
      match ((untrack (C.E.fns I.inspector .undef []) h2).exec (eqs C.E) ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).2.2).1 with
      | .ok fv h3 => match I.fnOf fv with
        | some f => some ⟨vals, h1, ((I.thunk h).exec (eqs C.E) σ).2.2, cs, h2, ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).2.2, fv, h3,
            ((untrack (C.E.fns I.inspector .undef []) h2).exec (eqs C.E) ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).2.2).2.2, f⟩
        | none => none
      | .err _ _ => none
    | .err _ _ => none
  | _, _ => none

theorem completes_of {P : Type} [DecidableEq P] {C : Ctx P} {I : Inspect P} {h : H P} {σ : Nat → SV P} (hs : (pathOf C I h σ).isSome = true) :
    ∃ p, Completes C I h σ p := by
  unfold pathOf at hs
  split at hs
  · rename_i vals h1 hw ht
    split at hs
    · rename_i cs h2 hc
      split at hs
      · rename_i fv h3 he
        split at hs
        · rename_i f hf
          exact ⟨⟨vals, h1, _, cs, h2, _, fv, h3, ((untrack (C.E.fns I.inspector .undef []) h2).exec (eqs C.E)
            ((snapC C vals h1).exec (eqs C.E) ((I.thunk h).exec (eqs C.E) σ).2.2).2.2).2.2, f⟩, hw, ⟨ht, rfl⟩, ⟨hc, rfl⟩, ⟨he, rfl⟩, hf⟩
        · cases hs
      · cases hs
    · cases hs
  · cases hs

/-- The functions: 1 is the callback expression, whose value is the function 2, the callback. Every object of
  the oracle can be copied by StructuredClone. -/
def E : Env XP := { O := O, T := { tOracle [] with clone := fun _ => true }, dev := true, fns := fun f _ _ => if f = 1 then M.pure (.ext 2) else M.pure .undef, toPrim := fun _ => M.throw .typeError, inv := stdInv }
def C : Ctx XP := ⟨E, fun _ n => 1000 + n, 4, fun _ _ => []⟩

theorem laws : TLaws E.T := by
  refine ⟨fun a k d hd => ?_, fun a k => ?_, fun a k => ?_⟩ <;> simp_all [E, tOracle, StateExt.Cmd.chain]
theorem fnCase {Q : M XP (XJ XP) → Prop} (h1 : Q (M.pure (.ext 2))) (h2 : Q (M.pure .undef)) (f : Nat) (t : XJ XP) (args : List (XJ XP)) : Q (E.fns f t args) := by
  unfold E; dsimp only; split
  · exact h1
  · exact h2
theorem proxyOf_ext (a : Nat) : proxyOf E (.ext a) = none := by simp [proxyOf, E, tOracle]
theorem envReads : EnvReads E := by
  intro f v args eq σ m ho _
  refine fnCase (Q := fun g => Wp eq σ g m (fun res _ => (Ok E σ res.mem ∧ Later E σ m res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x)) ?_ ?_ f v args
  · exact Wp.pure ⟨⟨ho, Later.refl E σ m⟩, fun x h' he => by cases he; intro i hi; rw [proxyOf_ext] at hi; cases hi⟩
  · exact Wp.pure ⟨⟨ho, Later.refl E σ m⟩, fun x h' he => by cases he; intro i hi; cases hi⟩
theorem envGood : EnvGood E := ⟨fnCase (Q := StateExt.Good E) (StateExt.Good.pure _) (StateExt.Good.pure _), fun _ => StateExt.Good.throw _⟩
theorem envKeeps : EnvKeeps E := ⟨fnCase (Q := Keeps) (Keeps.pure _) (Keeps.pure _), fun _ => Keeps.throw _⟩
theorem envQuiet : EnvQuiet E := ⟨fnCase (Q := Quiet) (Quiet.pure _) (Quiet.pure _), fun _ => Quiet.throw _⟩
theorem notWrapper : ∀ a n i, C.E.T.kind (C.at_ a n) ≠ .wrapper i := by intro a n i; simp [C, E, tOracle]
theorem fresh : ∀ a b m n, C.at_ a m = C.at_ b n → m = n := by intro a b m n h; simp only [C] at h; omega

/-- The memory: the proxy 0 of `{ a: { b: 1 } }`, whose [[Version]] is source 1, and a variable, source 2. -/
def hp : H XP := ⟨[⟨.ho 0, [], 1, false, 0⟩], [.ord false [(.str "a", .ho 1)] 0, .ord false [(.str "b", .prim (.int 1))] 0], 3, none, 0, false, [], [], [],
  [(1, .ver 0), (2, .js (.prim (.int 1)))]⟩
def σ0 : Nat → SV XP := fun _ => .unset
def w0 : W XP := ⟨hp, σ0, [], [], [], false, 0, [], []⟩

/-- `$inspect(o).with(cb)`, `$inspect(x).with(cb)`, `$inspect(f(x)).with(cb)` where `f` throws when `x` is 2. -/
def insp (t : M XP (List (XJ XP))) : Inspect XP := ⟨t, 1, true, fun v => match v with | .ext a => some a | _ => none, .str "init", .str "update"⟩
def I : Inspect XP := insp (M.pure [.prx 0])
def Ix : Inspect XP := insp (M.bind (getVar 2) (fun v => M.pure [v]))
def If : Inspect XP := insp (M.bind (getVar 2) (fun v => if v = .prim (.int 2) then M.throw .typeError else M.pure [v]))

/-- `x = n` and `o.a.b = n`: the proxy of the nested object is the one that the first run created. -/
def setX (n : Int) : M XP Unit := setVar E 2 false (.prim (.int n))
def setB (n : Int) : M XP Unit := proxySet E 1 (.str "b") (.prim (.int n))
def at0 (w : W XP) : Insp XP := (w.insps[0]?).getD ⟨I, true, ⟨[], σ0, false⟩⟩
theorem at0_get {w : W XP} (h : 0 < w.insps.length) : w.insps[0]? = some (at0 w) := by
  unfold at0; rw [List.getElem?_eq_getElem h]; rfl

theorem eval_I (I : Inspect XP) : (at0 (evalInspect C I w0).2).I = I ∧ (evalInspect C I w0).2.deferred = false ∧ 0 < (evalInspect C I w0).2.insps.length := by
  have h1 : (evalInspect C I w0).2 = (runInsp C 0 ⟨I, true, ⟨[], w0.cur, true⟩⟩ { w0 with insps := [⟨I, true, ⟨[], w0.cur, true⟩⟩] }).2 := by
    unfold evalInspect; dsimp only
    split <;> (rename_i heq; exact (congrArg Prod.snd heq).symm)
  rw [h1]
  exact ⟨rfl, rfl, Nat.zero_lt_one⟩

/-- `with_init`: the first run calls the callback. -/
example : ∃ (w' : W XP) (p : Path XP), w'.trace = [.thunk 0, .cbExpr 0, .call 0 p.f (.prim (.str "init") :: p.cs) p.h3] := by
  obtain ⟨p, hp⟩ := completes_of (C := C) (I := I) (h := w0.enter .eager) (σ := w0.σ) (by decide +kernel)
  obtain ⟨_, w', _, h2, _⟩ := with_init C (fun w => (none, w)) I (fun _ => .done (.ok .undef)) w0 p hp
  exact ⟨w', p, h2⟩

/-- The state after `$inspect(o).with(cb)`. -/
def w1 : W XP := (evalInspect C I w0).2
theorem w1_I : (at0 w1).I = I ∧ w1.deferred = false ∧ 0 < w1.insps.length := by
  rw [show w1 = (evalInspect C I w0).2 from rfl]; exact eval_I I

/-- `with_update` and `op_runs`: `o.a.b = 2`, a change two levels deep, calls the callback once more. -/
example : ∃ (l1 l2 : List (Ev XP)) (p : Path XP),
    (opStep C (setB 2) w1).2.trace = w1.trace ++ l1 ++ [.thunk 0, .cbExpr 0, .call 0 p.f (.prim (.str "update") :: p.cs) p.h3] ++ l2 := by
  have hx : w1.insps[0]? = some (at0 w1) := at0_get w1_I.2.2
  have hI : (at0 w1).I = I := w1_I.1
  have ha : Affects C (setB 2) w1 0 (at0 w1) := by
    have : (changes (eqs C.E) w1.σ (setB 2 w1.h)).any (fun s => decide (s ∈ (at0 w1).rcd.deps)) = true := by decide +kernel
    obtain ⟨s, h1, h2⟩ := List.any_eq_true.mp this
    exact Or.inl ⟨s, h1, of_decide_eq_true h2⟩
  obtain ⟨p, hp⟩ := completes_of (C := C) (I := I) (h := ((runDirty C (List.range 0) (after C.E (setB 2) w1)).2).enter .eager)
    (σ := (runDirty C (List.range 0) (after C.E (setB 2) w1)).2.σ) (by decide +kernel)
  obtain ⟨l1, l2, _, h1, _⟩ := with_update C (setB 2) w1 0 (at0 w1) hx w1_I.2.1 ha (by decide +kernel) (by decide +kernel) _ rfl p (by rw [hI]; exact hp)
  rw [hI] at h1
  exact ⟨l1, l2, p, h1⟩

/-- `CalmOthers`: an `$inspect` of a primitive value whose callback does nothing changes no signal. -/
example : Calm C (insp (M.pure [.prim (.int 1)])) := by
  intro i b w
  cases b <;> exact ⟨Nat.le_refl _, fun s _ => rfl⟩

/-- `Ok`: the memory in which the first run reads. -/
theorem ok : Ok E σ0 (w0.enter .eager) where
  rx := rfl
  untrack := rfl
  owned := rfl
  born := fun i _ hr => by
    match i with
    | 0 => cases hr; rfl
    | i + 1 => cases hr
  fresh := fun _ _ => rfl
  inits := by decide +kernel
  srcs := fun i r hr => by
    match i with
    | 0 => cases hr; exact ⟨by decide, fun q hq => by cases hq⟩
    | i + 1 => cases hr
  vals := fun s x hs hv => by
    match s, hs with
    | 0, _ => cases hv
    | 1, _ => cases hv
    | 2, _ => cases hv; intro j hj; cases hj
  objs := fun t k x w e c hx => by
    cases t with
    | ho i =>
      match i with
      | 0 =>
        change (if false = true ∧ k = PKey.length then _ else (if PKey.str "a" = k then some (XJ.ho 1 : XJ XP) else none).map _) = _ at hx
        rw [ite_eq_right (by simp)] at hx
        split at hx
        · cases hx; intro j hj; cases hj
        · cases hx
      | 1 =>
        change (if false = true ∧ k = PKey.length then _ else (if PKey.str "b" = k then some (XJ.prim (XP.int 1)) else none).map _) = _ at hx
        rw [ite_eq_right (by simp)] at hx
        split at hx
        · cases hx; intro j hj; cases hj
        · cases hx
      | i + 2 => cases hx
    | ext a => simp [tGop, E, tOracle] at hx
    | _ => cases hx
  inh := fun t k x w e c hx => by
    cases t with
    | ho i => simp [tInh, E, tOracle] at hx
    | ext a => simp [tInh, E, tOracle] at hx
    | _ => cases hx

theorem here : ∀ v ∈ [(.prx 0 : XJ XP)], Here E (w0.enter .eager) v := by
  intro v hv; rw [List.mem_singleton] at hv; subst hv
  intro i hi; cases hi; exact ⟨_, rfl⟩

theorem wf : WF E (w0.enter .eager) where
  pos := by decide
  prx := fun i r hr => by
    match i with
    | 0 => cases hr; rfl
    | i + 1 => cases hr
  srcs := by decide +kernel
  nodup := by decide +kernel

/-- The result of the copy of `o`. -/
def snap := ((snapC C [.prx 0] (w0.enter .eager)).exec (eqs E) σ0).1
theorem isOk {α : Type} {r : Res XP α} (h : (match r with | .ok _ _ => true | .err _ _ => false) = true) : ∃ a h', r = .ok a h' := by
  cases r with
  | ok a h' => exact ⟨a, h', rfl⟩
  | err e h' => cases h
theorem isErr {α : Type} {r : Res XP α} (h : (match r with | .ok _ _ => true | .err _ _ => false) = false) : ∃ e h', r = .err e h' := by
  cases r with
  | ok a h' => cases h
  | err e h' => exact ⟨e, h', rfl⟩
theorem snapOk : ∃ cs h2, ((snapC C [.prx 0] (w0.enter .eager)).exec (eqs E) σ0).1 = .ok cs h2 := isOk (by decide +kernel)

/-- `inspect_deep`: its hypotheses hold for the first run of `$inspect(o)`. -/
example : ∃ (h' : H XP), ∀ w, Reach E σ0 h' (.prx 0) w → ∀ s, Sig E C.iter σ0 h' w s → s ∈ (inspRun C 0 I true (w0.enter .eager) σ0).deps := by
  obtain ⟨cs, h2, hs⟩ := snapOk
  obtain ⟨h', _, _, _, k⟩ := inspect_deep C laws 0 I true (w0.enter .eager) σ0 (vals := [.prx 0]) (h1 := w0.enter .eager) rfl rfl (gettersRead_of_envReads envReads _) ok here hs
  exact ⟨h', fun w r s hs => (k _ List.mem_cons_self w r).1 s hs⟩

/-- `GettersRead` says nothing about the callback: here it assigns a property of its second argument, so
  the functions of the program do not all only read (`EnvReads` would exclude it), and the theorem
  still applies. No object of the memory has a getter. -/
def Em : Env XP := { E with fns := fun f _ args => if f = 1 then M.pure (.ext 2) else M.bind (putOrd (args.getD 1 .undef) (.str "a") (.prim (.int 9))) (fun _ => M.pure .undef) }
def Cm : Ctx XP := { C with E := Em }
theorem gettersM : GettersRead Em (w0.enter .eager).objs := by
  rintro g ⟨t, k, s, e, c, hh | hh⟩
  · exfalso
    cases t with
    | ho i =>
      change tGop E hp.objs (.ho i) k = _ at hh
      match i with
      | 0 =>
        change (if false = true ∧ k = PKey.length then _ else (if PKey.str "a" = k then some (XJ.ho 1 : XJ XP) else none).map _) = _ at hh
        rw [ite_eq_right (by simp)] at hh
        split at hh <;> cases hh
      | 1 =>
        change (if false = true ∧ k = PKey.length then _ else (if PKey.str "b" = k then some (XJ.prim (XP.int 1)) else none).map _) = _ at hh
        rw [ite_eq_right (by simp)] at hh
        split at hh <;> cases hh
      | i + 2 => cases hh
    | ext a => simp [tGop, Em, E, tOracle] at hh
    | _ => cases hh
  · exfalso
    cases t with
    | ho i => simp [tInh, Em, E, tOracle] at hh
    | ext a => simp [tInh, Em, E, tOracle] at hh
    | _ => cases hh
theorem okM : Ok Em σ0 (w0.enter .eager) :=
  ⟨ok.rx, ok.untrack, ok.owned, ok.born, ok.fresh, ok.inits, ok.srcs, ok.vals, ok.objs, ok.inh⟩
example : ∃ (h' : H XP), ∀ w, Reach Em σ0 h' (.prx 0) w → ∀ s, Sig Em Cm.iter σ0 h' w s → s ∈ (inspRun Cm 0 I true (w0.enter .eager) σ0).deps := by
  obtain ⟨cs, h2, hs⟩ : ∃ cs h2, ((snapC Cm [.prx 0] (w0.enter .eager)).exec (eqs Em) σ0).1 = .ok cs h2 := isOk (by decide +kernel)
  obtain ⟨h', _, _, _, k⟩ := inspect_deep Cm ⟨laws.own_has, laws.inh_iff, laws.keys_iff⟩ 0 I true (w0.enter .eager) σ0 (vals := [.prx 0]) (h1 := w0.enter .eager) rfl rfl
    gettersM okM (fun v hv => here v hv) hs
  exact ⟨h', fun w r s hs => (k _ List.mem_cons_self w r).1 s hs⟩

/-- `Reach` and `Sig`: after the run, `o` reaches the proxy of `o.a`, whose property `b` has the source 5. -/
example : Reach E σ0 w1.h (.prx 0) (.prx 1) ∧ Sig E C.iter σ0 w1.h (.prx 1) 5 := by
  have hr : ∃ r, prxAt w1.h 0 = some r ∧ srcOf r.sources (.str "a") = some 4 ∧ r.target = .ho 0 := ⟨⟨.ho 0, [(.str "a", 4)], 1, false, 0⟩, by decide +kernel, rfl, rfl⟩
  have hr1 : ∃ r, prxAt w1.h 1 = some r ∧ srcOf r.sources (.str "b") = some 5 ∧ r.target = .ho 1 := ⟨⟨.ho 1, [(.str "b", 5)], 3, false, 0⟩, by decide +kernel, rfl, rfl⟩
  have v4 : valOf σ0 w1.h 4 = .js (.prx 1) := by decide +kernel
  have v5 : valOf σ0 w1.h 5 = .js (.prim (.int 1)) := by decide +kernel
  refine ⟨.prop (k := .str "a") .self (by decide +kernel) ?_ ?_, ?_⟩
  · obtain ⟨r, h1, h2, h3⟩ := hr
    refine ⟨r, h1, rfl, ?_⟩
    simp only [h2, v4, h3]
    exact ⟨by simp, by decide +kernel⟩
  · obtain ⟨r, h1, h2, h3⟩ := hr
    exact ⟨r, h1, by simp only [h2]; exact v4⟩
  · obtain ⟨r, h1, h2, h3⟩ := hr1
    exact Or.inr ⟨1, r, rfl, h1, Or.inl ⟨by decide +kernel, Or.inr ⟨.str "b", ⟨rfl, by simp only [h2, v5]; simp⟩, h2⟩⟩⟩

/-- `snapshot_isolated` and `snapshot_copies`: their hypotheses hold for the same run. -/
example : ∃ (cs : List (XJ XP)) (h2 : H XP), ∀ ps : List (Poke XP), ∃ regs os, Poke.run E ps cs h2 = .ret (.ok regs { h2 with objs := os }) ∧
    ∀ n, n < 2 → os[n]? = hp.objs[n]? := by
  obtain ⟨cs, h2, hs⟩ := snapOk
  obtain ⟨_, k⟩ := snapshot_isolated C laws envGood notWrapper (gettersRead_of_envReads envReads _) ok wf here hs
  exact ⟨cs, h2, fun ps => by obtain ⟨r, os, a, _, b⟩ := k ps; exact ⟨r, os, a, b⟩⟩
example : ∃ (cs : List (XJ XP)) (h' h2 : H XP) (R : XJ XP → XJ XP → Prop) (y : XJ XP), cs = [y] ∧ IsCopy E C.at_ σ0 h' h2 R (.prx 0) y := by
  obtain ⟨cs, h2, hs⟩ := snapOk
  obtain ⟨h', _, _, _, hl, R, k1, k2⟩ := snapshot_copies C laws (gettersRead_of_envReads envReads _) ok here hs
  obtain ⟨y, h3, h4⟩ := k1 0 _ rfl
  refine ⟨cs, h', h2, R, y, ?_, k2 _ _ h4⟩
  match cs, hl, h3 with
  | [z], _, h3 => cases h3; rfl

/-- `same_copy`: `$inspect(o, o)`. -/
example : ∃ (cs : List (XJ XP)) (n : Nat), cs[0]? = some (.ho n) ∧ cs[1]? = some (.ho n) := by
  obtain ⟨cs, h2, hs⟩ : ∃ cs h2, ((snapC C [.prx 0, .prx 0] (w0.enter .eager)).exec (eqs E) σ0).1 = .ok cs h2 := isOk (by decide +kernel)
  obtain ⟨n, _, a, b⟩ := same_copy C laws (gettersRead_of_envReads envReads _) ok (fun v hv => here v (by simpa using hv)) hs 0 1 (.prx 0) rfl rfl (Or.inr (by rfl))
  exact ⟨cs, n, a, b⟩

/-- `instance_copy` and `new_copy`: `$inspect(i, i)` for an object of the oracle that StructuredClone copies. -/
theorem instCls : cls E (w0.enter .eager) (.ext 7) = .inst 7 := by
  unfold cls vKind
  rw [proxyOf_ext]; rfl
example : ∃ (cs : List (XJ XP)) (n : Nat) (y y' : XJ XP), cs[1]? = some (.ext (1000 + n)) ∧ cs[1]? = some y ∧ cs[0]? = some y' ∧ y ≠ y' := by
  obtain ⟨cs, h2, hs⟩ : ∃ cs h2, ((snapC C [.ext 7, .ext 7] (w0.enter .eager)).exec (eqs E) σ0).1 = .ok cs h2 := isOk (by decide +kernel)
  have hv : ∀ v ∈ [(.ext 7 : XJ XP), .ext 7], Here E (w0.enter .eager) v := fun v hv i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hv; subst hv; rw [proxyOf_ext] at hi; cases hi
  obtain ⟨n, _, h3⟩ := instance_copy C laws (gettersRead_of_envReads envReads _) ok hv hs 1 (.ext 7) 7 rfl instCls
  obtain ⟨y, y', h4, h5, h6⟩ := new_copy C laws fresh (gettersRead_of_envReads envReads _) ok hv hs 1 0 Nat.zero_lt_one (.ext 7) rfl rfl
    (by unfold Anew; rw [show C.E = E from rfl, instCls]; simp)
  exact ⟨cs, n, y, y', h3, h4, h5, h6⟩

/-- `exception_recovers`: `x = 2` makes the inspected expression throw, and `x = 3` calls the callback again. -/
def w2 : W XP := (evalInspect C If w0).2
theorem w2_I : (at0 w2).I = If ∧ w2.deferred = false ∧ 0 < w2.insps.length := by
  rw [show w2 = (evalInspect C If w0).2 from rfl]; exact eval_I If
theorem affects2 : Affects C (setX 2) w2 0 (at0 w2) := by
  have : (changes (eqs C.E) w2.σ (setX 2 w2.h)).any (fun s => decide (s ∈ (at0 w2).rcd.deps)) = true := by decide +kernel
  obtain ⟨s, h1, h2⟩ := List.any_eq_true.mp this
  exact Or.inl ⟨s, h1, of_decide_eq_true h2⟩
example : ∃ y : Insp XP, OneRun C 0 { y with rcd := y.rcd.mark (changes (eqs C.E) (opStep C (setX 2) w2).2.σ (setX 3 (opStep C (setX 2) w2).2.h)) } none
    (after C.E (setX 3) (opStep C (setX 2) w2).2) (opStep C (setX 3) (opStep C (setX 2) w2).2).2 := by
  have hx : w2.insps[0]? = some (at0 w2) := at0_get w2_I.2.2
  have hthrow : ∃ e h2, (((at0 w2).I.thunk (((runDirty C (List.range 0) (after C.E (setX 2) w2)).2).enter .eager)).exec (eqs C.E) (runDirty C (List.range 0) (after C.E (setX 2) w2)).2.σ).1 = .err e h2 :=
    isErr (by decide +kernel)
  obtain ⟨e, h2, ht⟩ := hthrow
  obtain ⟨_, _, y, hy, _, _, _, k⟩ := exception_recovers C (setX 2) (setX 3) w2 0 (at0 w2) hx w2_I.2.1 affects2 (by decide +kernel) _ rfl e h2 ht
  have hy' : (opStep C (setX 2) w2).2.insps[0]? = some (at0 (opStep C (setX 2) w2).2) := at0_get (by decide +kernel)
  rw [hy'] at hy; cases hy
  refine ⟨_, k ?_ (by decide +kernel)⟩
  have : (changes (eqs C.E) (opStep C (setX 2) w2).2.σ (setX 3 (opStep C (setX 2) w2).2.h)).any (fun s => decide (s ∈ (at0 (opStep C (setX 2) w2).2).rcd.deps)) = true := by decide +kernel
  obtain ⟨s, h1, h2⟩ := List.any_eq_true.mp this
  exact ⟨s, h1, of_decide_eq_true h2⟩

/-- `method_once`: a method that assigns `x` twice, and then throws. -/
def body : Code XP := .op (setX 2) (fun _ => .op (setX 3) (fun _ => .done (.error .typeError)))
def w3 : W XP := (evalInspect C Ix w0).2
theorem w3_I : (at0 w3).I = Ix ∧ w3.deferred = false ∧ 0 < w3.insps.length := by
  rw [show w3 = (evalInspect C Ix w0).2 from rfl]; exact eval_I Ix
example : ∃ (y : Insp XP) (w' : W XP), OneRun C 0 y none { (runCode C (flushN C (fun _ => .done (.ok .undef)) 3) body { w3 with deferred := true }).2 with deferred := false } w' ∧ w'.deferred = false := by
  have hx : w3.insps[0]? = some (at0 w3) := at0_get w3_I.2.2
  obtain ⟨y, w', _, _, h1, h2, _⟩ := method_once C (fun _ => .done (.ok .undef)) 3 body (fun _ => .done (.ok .undef)) w3 w3_I.2.1 0 (at0 w3) hx 2 (by decide +kernel)
    (.here _ _ _ (by decide +kernel)) _ _ rfl (by decide +kernel)
  exact ⟨y, w', h1, h2⟩

/-- `extend_changes`: `list[2] = v` for a state array `list` of length 1, whose `length` has the source 3. -/
example : 3 ∈ changes (eqs E) (fun _ => .js (.prim (.int 1))) (extendLen E ⟨.ho 0, [(PKey.length, 3)], 1, true, 0⟩ (.idx 2) { hp with nsrc := 4 }) :=
  extend_changes E _ _ _ 2 3 rfl (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (fun q hq => by
    cases q with
    | int n => have : (3 : Int) = n := by simpa [E, O] using hq
               subst this; decide +kernel
    | _ => simp [E, O] at hq)

/-- `method_once_derived`: `$inspect(d)` for `d = $derived(x)` (source 3), and the same method. -/
def Id : Inspect XP := insp (M.bind (getVar 3) (fun v => M.pure [v]))
def w4 : W XP := (runCode C (fun w => (none, w)) (.derived (fun cur => cur 2) (fun _ => .inspect Id .done)) w0).2
example : ∃ (y : Insp XP) (w' : W XP), OneRun C 0 y none { (runCode C (flushN C (fun _ => .done (.ok .undef)) 3) body { w4 with deferred := true }).2 with deferred := false } w' ∧ w'.deferred = false := by
  have hx : w4.insps[0]? = some (at0 w4) := at0_get (by decide +kernel)
  obtain ⟨y, w', _, _, h1, h2, _⟩ := method_once_derived C (fun _ => .done (.ok .undef)) 3 body (fun _ => .done (.ok .undef)) w4 (by decide +kernel) 0 (at0 w4) hx 3 (by decide +kernel)
    _ _ rfl (by decide +kernel) (fun j y hj hy => by
      have hl : (runCode C (flushN C (fun _ => .done (.ok .undef)) 3) body { w4 with deferred := true }).2.insps.length = 1 := by decide +kernel
      have h0 : j < (runCode C (flushN C (fun _ => .done (.ok .undef)) 3) body { w4 with deferred := true }).2.insps.length := lt_of_some hy
      rw [hl] at h0
      exact absurd (Nat.lt_one_iff.mp h0) hj) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨y, w', h1, h2⟩

/-- `unsafe_in_thunk`: `$inspect((x = 2, x))`, where the assignment follows a read, inside `untrack`. -/
def Iu : Inspect XP := insp (M.bind (getVar 2) (fun v => M.bind (untrack (setX 2)) (fun _ => M.pure [v])))
example : (inspRun C 0 Iu true (w0.enter .eager) w0.σ).evs = [.thunk 0] :=
  (unsafe_in_thunk C 0 Iu true w0 (op := setX 2) (.var 2 false _ (by decide))
    (.next _ _ _ _ _ _ (by unfold getVar; exact Keeps.bind (Keeps.getS _) (fun _ => Keeps.pure' _)) rfl (.first _ _ _ _ (.untracked _ _ _ .here)))).2.1

/-- `unsafe_in_callback`, `unsafe_init` and `unsafe_update`: the callback assigns `x`. -/
def Ew : Env XP := { E with fns := fun f _ _ => if f = 1 then M.pure (.ext 2) else M.bind (setX 5) (fun _ => M.pure .undef) }
def Cw : Ctx XP := { C with E := Ew }
theorem keepsW : EnvKeeps Ew := by
  refine ⟨fun f t args => ?_, fun _ => Keeps.throw _⟩
  unfold Ew; dsimp only; split
  · exact Keeps.pure _
  · refine Keeps.bind ?_ (fun _ => Keeps.pure _)
    unfold setX setVar
    exact Keeps.bind (keeps_checkMutation _) (fun _ => Keeps.bind (keeps_proxify E _) (fun _ => Keeps.setS _ _))
example : (evalInspect Cw I w0).1 = .error (.rt "state_unsafe_mutation") := by
  obtain ⟨p, hp⟩ := completes_of (C := Cw) (I := I) (h := w0.enter .eager) (σ := w0.σ) (by decide +kernel)
  have hf : p.f = 2 := by
    have h1 := hp.expr.1
    have h2 := hp.fn
    have : ((untrack (Cw.E.fns I.inspector .undef []) p.h2).exec (eqs Cw.E) p.σ2).1 = .ok (.ext 2) { p.h2 with untrack := p.h2.untrack } := rfl
    rw [this] at h1
    injection h1 with h1 _
    rw [← h1] at h2
    exact (Option.some.inj h2).symm
  have q : Performs (eqs Cw.E) (setX 5) { p.h3 with untrack := true } p.σ3 (untrack (Cw.E.fns p.f .undef (typeOf I true :: p.cs))) p.h3 p.σ3 := by
    rw [hf]
    exact .untracked _ _ _ (.first _ _ _ _ .here)
  exact unsafe_init Cw I w0 _ (unsafe_in_callback Cw keepsW 0 I (Keeps.pure _) true w0 p hp (.var 2 false _ (by decide)) q).1

end SvelteReactivity.Pkg06Props08.Examples
