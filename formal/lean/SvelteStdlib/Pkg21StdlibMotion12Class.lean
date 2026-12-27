/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: `set` and the constructors of `Spring` and `Tween` on the machine do what the
  classes of packages 21-stdlib-motion-07 and 21-stdlib-motion-09 do. Clause references: those of `Pkg21StdlibMotion12.lean`.
-/
import SvelteStdlib.Pkg21StdlibMotion12Exec

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09
open Pkg21StdlibMotion01 (Dbl litD)

/-- The cells of an object exist and are distinct. (sec-tween) -/
structure TRef.Ok (T : TRef) (st : St MV) : Prop where
  cur : T.cur < st.ns
  tgt : T.tgt < st.ns
  priv : T.priv < st.ns
  ct : T.cur ≠ T.tgt
  cp : T.cur ≠ T.priv
  tp : T.tgt ≠ T.priv

/-- The sources and the plain slots of an object are distinct cells. (sec-tween) -/
structure TRef.Apart (T : TRef) : Prop where
  ct : T.cur ≠ T.tgt
  cp : T.cur ≠ T.priv
  tp : T.tgt ≠ T.priv

theorem TRef.Ok.apart {T : TRef} {st : St MV} (h : T.Ok st) : T.Apart := ⟨h.ct, h.cp, h.tp⟩

/-- The same for a `Spring`. (sec-spring) -/
structure SRef.Ok (S : SRef) (st : St MV) : Prop extends S.toTRef.Ok st where
  k : S.k < st.ns
  c : S.c < st.ns
  p : S.p < st.ns
  kp : S.k ≠ S.cur ∧ S.k ≠ S.tgt ∧ S.k ≠ S.priv
  cp' : S.c ≠ S.cur ∧ S.c ≠ S.tgt ∧ S.c ≠ S.priv
  pp : S.p ≠ S.cur ∧ S.p ≠ S.tgt ∧ S.p ≠ S.priv

theorem TRef.Ok.of {T : TRef} {a b : St MV} (h : T.Ok a) (hn : a.ns ≤ b.ns) : T.Ok b :=
  ⟨Nat.lt_of_lt_of_le h.cur hn, Nat.lt_of_lt_of_le h.tgt hn, Nat.lt_of_lt_of_le h.priv hn, h.ct, h.cp, h.tp⟩

theorem SRef.Ok.of {S : SRef} {a b : St MV} (h : S.Ok a) (hn : a.ns ≤ b.ns) : S.Ok b :=
  { h.toOk.of hn with
    k := Nat.lt_of_lt_of_le h.k hn, c := Nat.lt_of_lt_of_le h.c hn, p := Nat.lt_of_lt_of_le h.p hn, kp := h.kp, cp' := h.cp', pp := h.pp }

/-- The state of the class that the cells of a `Spring` hold. (sec-spring) -/
def springAt (S : SRef) (st : St MV) : SpringSt :=
  springOf (st.sval S.priv) (st.sval S.cur) (st.sval S.tgt) (st.sval S.k) (st.sval S.c) (st.sval S.p)

/-- The state of the class that the cells of a `Tween` hold. (sec-tween) -/
def tweenAt (T : TRef) (st : St MV) : TweenSt := tweenOf (st.sval T.priv) (st.sval T.cur) (st.sval T.tgt)

/-- What a `set` with the value `v` has done to the cells: [[Target]] holds the value, [[Current]] too if the `set` changes it at once, the plain
    slots are `late`, and no other cell has changed. (sec-spring-set, sec-tween-set) -/
structure SetTo (T : TRef) (v : Val) (now : Bool) (late : MV) (a b : St MV) : Prop where
  tgt : b.sval T.tgt = taken (.js v) (a.sval T.tgt)
  cur : b.sval T.cur = if now then taken (.js v) (a.sval T.cur) else a.sval T.cur
  priv : b.sval T.priv = late
  rest : ∀ j, j ≠ T.tgt → j ≠ T.cur → j ≠ T.priv → b.sval j = a.sval j

/-- The state after `setCode`. -/
def setState (T : TRef) (early : Option MV) (v : Val) (now : Bool) (late : MV) (st : St MV) : St MV :=
  let a := match early with
    | some e => wrote T.priv e st
    | none => st
  let b := wrote T.priv late (wrote T.tgt (.js v) a)
  if now then wrote T.cur (.js v) b else b

theorem setState_wrote (T : TRef) (early : Option MV) (v : Val) (now : Bool) (late : MV) (st : St MV) : Wrote st (setState T early v now late st) := by
  have h : ∀ a, Wrote a (wrote T.priv late (wrote T.tgt (.js v) a)) := fun a => (wrote_rest _ _ _).trans (wrote_rest _ _ _)
  unfold setState
  cases early <;> cases now
  · exact h _
  · exact (h _).trans (wrote_rest _ _ _)
  · exact (wrote_rest _ _ _).trans (h _)
  · exact ((wrote_rest _ _ _).trans (h _)).trans (wrote_rest _ _ _)

/-- The plain slots of an object. (sec-spring, sec-tween) -/
def MV.plain : MV → Bool
  | .springSlots _ => true
  | .tweenSlots _ => true
  | _ => false

theorem taken_plain {a b : MV} (h : a.plain = true) : taken a b = a := by
  cases a <;> first | (cases h; done) | (unfold taken; cases b <;> rfl)

theorem setState_to {T : TRef} {early : Option MV} {v : Val} {now : Bool} {late : MV} {st : St MV} (hT : T.Apart) (hl : late.plain = true) :
    SetTo T v now late st (setState T early v now late st) := by
  have ha : ∀ j, j ≠ T.priv → (match early with | some e => wrote T.priv e st | none => st).sval j = st.sval j := by
    intro j hj; cases early with
    | none => rfl
    | some e => simp only [wrote_sval, hj, ite_false]
  constructor
  · unfold setState; cases now <;> simp only [Bool.false_eq_true, ite_false, ite_true, wrote_sval, hT.tp, Ne.symm hT.ct, ha _ hT.tp]
  · unfold setState; cases now <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, wrote_sval, hT.ct, hT.cp, ha _ hT.cp]
  · unfold setState; cases now <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, wrote_sval, Ne.symm hT.cp, taken_plain hl]
  · intro j h1 h2 h3
    unfold setState; cases now <;> simp only [Bool.false_eq_true, ite_false, ite_true, wrote_sval, h1, h2, h3, ha _ h3]

theorem setState_acc (T : TRef) (early : Option MV) (v : Val) (now : Bool) (late : MV) (st : St MV) : Acc st (setState T early v now late st) := by
  have h : ∀ a, Acc a (wrote T.priv late (wrote T.tgt (.js v) a)) := fun a => (wrote_acc _ _ _).trans (wrote_acc _ _ _)
  unfold setState
  cases early <;> cases now
  · exact h _
  · exact (h _).trans (wrote_acc _ _ _)
  · exact (wrote_acc _ _ _).trans (h _)
  · exact ((wrote_acc _ _ _).trans (h _)).trans (wrote_acc _ _ _)

theorem setState_steps {T : TRef} {early : Option MV} {v : Val} {now : Bool} {late : MV} {st : St MV} (hT : T.Ok st) :
    Steps cfg false st (setState T early v now late st) := by
  have h : ∀ a, a.ns = st.ns → Steps cfg false a (wrote T.priv late (wrote T.tgt (.js v) a)) := fun a e =>
    (wrote_steps (e ▸ hT.tgt)).trans (wrote_steps (by rw [(wrote_rest _ _ _).ns, e]; exact hT.priv))
  have hn : ∀ a : St MV, a.ns = st.ns → (wrote T.priv late (wrote T.tgt (.js v) a)).ns = st.ns := fun a e => by
    rw [(wrote_rest _ _ _).ns, (wrote_rest _ _ _).ns, e]
  have e1 : ∀ e, (wrote T.priv e st).ns = st.ns := fun e => (wrote_rest _ _ _).ns
  unfold setState
  cases early <;> cases now
  · exact h _ rfl
  · exact (h _ rfl).trans (wrote_steps (hn _ rfl ▸ hT.cur))
  · exact (wrote_steps hT.priv).trans (h _ (e1 _))
  · exact ((wrote_steps hT.priv).trans (h _ (e1 _))).trans (wrote_steps (hn _ (e1 _) ▸ hT.cur))

/-- The code that both `set` methods end with, when every write passes CheckMutation. -/
theorem exec_setCode {n : Nat} {u : Bool} {T : TRef} {early : Option MV} {v : Val} {now : Bool} {late : MV} {st : St MV} (hT : T.Ok st)
    (hn : NoInspect st) (h1 : checkMutation u T.tgt st = none) (h2 : checkMutation u T.cur st = none) (h3 : checkMutation true T.priv st = none) :
    go cfg (n + 5 + (if early.isSome then 1 else 0)) (.exec (setCode u T early v now late)) st =
      (setState T early v now late st, .ok (.val undef)) := by
  have rest : ∀ a, Wrote st a → go cfg (n + 5) (.exec (setCode u T none v now late)) a =
      (setState T none v now late a, .ok (.val undef)) := by
    intro a ha
    have w1 := ha.trans (wrote_rest T.tgt (.js v) a)
    have w2 := w1.trans (wrote_rest T.priv late _)
    show go cfg (n + 3 + 2) (.exec (asg u T.tgt _ _)) a = _
    rw [exec_asg (by rw [ha.check]; exact h1) (by rw [ha.ns]; exact hT.tgt) (ha.quiet hn)]
    show go cfg (n + 2 + 2) (.exec (asg true T.priv _ _)) _ = _
    rw [exec_asg (by rw [w1.check]; exact h3) (by rw [w1.ns]; exact hT.priv) (w1.quiet hn)]
    cases now with
    | false => exact exec_ret _ _ _
    | true =>
      show go cfg (n + 1 + 2) (.exec (asg u T.cur _ _)) _ = _
      rw [exec_asg (by rw [w2.check]; exact h2) (by rw [w2.ns]; exact hT.cur) (w2.quiet hn)]
      exact exec_ret _ _ _
  cases early with
  | none => exact rest st (.refl st)
  | some e =>
    show go cfg (n + 4 + 2) (.exec (asg true T.priv _ _)) st = _
    rw [exec_asg h3 hT.priv hn]
    exact rest _ (wrote_rest _ _ _)

/-- `setCode` has completed normally only with this state, and after CheckMutation has accepted the write of [[Target]]. -/
theorem setCode_ok {n : Nat} {u : Bool} {T : TRef} {early : Option MV} {v : Val} {now : Bool} {late : MV} {st st' : St MV} {o : Out MV}
    (hn : NoInspect st) (h : go cfg n (.exec (setCode u T early v now late)) st = (st', .ok o)) :
    checkMutation u T.tgt st = none ∧ st' = setState T early v now late st := by
  have rest : ∀ n a, NoInspect a → go cfg n (.exec (setCode u T none v now late)) a = (st', .ok o) →
      checkMutation u T.tgt a = none ∧ st' = setState T none v now late a := by
    intro n a ha h
    obtain ⟨hc, _, m, _, h⟩ := asg_ok ha h
    have q1 := (wrote_rest T.tgt (.js v) a).quiet ha
    obtain ⟨_, _, m, _, h⟩ := asg_ok q1 h
    have q2 := (wrote_rest T.priv late _).quiet q1
    refine ⟨hc, ?_⟩
    cases now with
    | false =>
      cases m with
      | zero => cases h
      | succ m => have := (exec_ret m undef _).symm.trans h; simp only [Prod.mk.injEq] at this; exact this.1.symm
    | true =>
      obtain ⟨_, _, m, _, h⟩ := asg_ok q2 h
      cases m with
      | zero => cases h
      | succ m => have := (exec_ret m undef _).symm.trans h; simp only [Prod.mk.injEq] at this; exact this.1.symm
  cases early with
  | none => exact rest n st hn h
  | some e =>
    obtain ⟨_, _, m, _, h⟩ := asg_ok hn h
    have w := wrote_rest T.priv e st
    obtain ⟨h1, h2⟩ := rest m _ (w.quiet hn) h
    exact ⟨by rw [← w.check]; exact h1, h2⟩

/-- `setCode` throws if CheckMutation rejects the write of [[Target]], before it has written a source. -/
theorem exec_setCode_unsafe {n : Nat} {u : Bool} {T : TRef} {early : Option MV} {v : Val} {now : Bool} {late : MV} {st : St MV}
    (hn : NoInspect st) (hp : T.priv < st.ns) (h : checkMutation u T.tgt st = some .unsafeMutation) (h3 : checkMutation true T.priv st = none) :
    go cfg (n + 3) (.exec (setCode u T early v now late)) st =
      ((match early with | some e => wrote T.priv e st | none => st), .error .unsafeMutation) := by
  cases early with
  | none => exact exec_asg_unsafe (n := n + 1) h
  | some e =>
    show go cfg (n + 1 + 2) (.exec (asg true T.priv _ _)) st = _
    rw [exec_asg h3 hp hn]
    exact exec_asg_unsafe (by rw [(wrote_rest _ _ _).check]; exact h)

/-! ### The slots are read first -/

/-- The state after the slots of a `Spring` and the time have been read. -/
def loadedS (H : Host) (S : SRef) (st : St MV) : St MV := recordAll true [S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock] st

/-- The state after the slots of a `Tween` and the time have been read. -/
def loadedT (H : Host) (T : TRef) (st : St MV) : St MV := recordAll true [T.priv, T.cur, T.tgt, H.clock] st

theorem springSet_reads (H : Host) (u : Bool) (S : SRef) (v : Val) (o : Pkg21StdlibMotion07.Arg) :
    ∃ F, springSet H u S v o = readAll true [S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock] F ∧ ∀ st : St MV,
      F ([S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock].map st.sval) =
        setCode u S.toTRef (some (.springSlots (earlySpring (springAt S st) o))) v (Pkg21StdlibMotion07.isInstant (springAt S st) o)
          (.springSlots (Pkg21StdlibMotion07.set (springAt S st) (st.sval H.clock).time (toS v) o)) :=
  ⟨fun vs => match vs with
    | [w, a, b, k, c, p, t] => setCode u S.toTRef (some (.springSlots (earlySpring (springOf w a b k c p) o))) v
        (Pkg21StdlibMotion07.isInstant (springOf w a b k c p) o) (.springSlots (Pkg21StdlibMotion07.set (springOf w a b k c p) t.time (toS v) o))
    | _ => .ret undef, rfl, fun _ => rfl⟩

theorem tweenSet_reads (H : Host) (u : Bool) (T : TRef) (v : Val) (o : Pkg21StdlibMotion09.Props) :
    ∃ F, tweenSet H u T v o = readAll true [T.priv, T.cur, T.tgt, H.clock] F ∧ ∀ st : St MV,
      F ([T.priv, T.cur, T.tgt, H.clock].map st.sval) =
        setCode u T none v (Pkg21StdlibMotion09.immediate (Pkg21StdlibMotion09.merge (tweenAt T st).obj.defaults o) (tweenAt T st).obj.cur)
          (.tweenSlots (Pkg21StdlibMotion09.set (tweenAt T st) (st.sval H.clock).time v o)) :=
  ⟨fun vs => match vs with
    | [w, a, b, t] => setCode u T none v
        (Pkg21StdlibMotion09.immediate (Pkg21StdlibMotion09.merge (tweenOf w a b).obj.defaults o) (tweenOf w a b).obj.cur)
        (.tweenSlots (Pkg21StdlibMotion09.set (tweenOf w a b) t.time v o))
    | _ => .ret undef, rfl, fun _ => rfl⟩

/-! ### `set` -/

/-- What a call of `set` of a `Spring` has done: the cells hold what `set` of the class computes from what they held, at the current time;
    nothing else has changed. (sec-spring-set) -/
def SpringSetDone (H : Host) (S : SRef) (v : Val) (o : Pkg21StdlibMotion07.Arg) (a b : St MV) : Prop :=
  SetTo S.toTRef v (Pkg21StdlibMotion07.isInstant (springAt S a) o)
    (.springSlots (Pkg21StdlibMotion07.set (springAt S a) (a.sval H.clock).time (toS v) o)) a b

/-- The same for a `Tween`. (sec-tween-set) -/
def TweenSetDone (H : Host) (T : TRef) (v : Val) (o : Pkg21StdlibMotion09.Props) (a b : St MV) : Prop :=
  SetTo T v (Pkg21StdlibMotion09.immediate (Pkg21StdlibMotion09.merge (tweenAt T a).obj.defaults o) (tweenAt T a).obj.cur)
    (.tweenSlots (Pkg21StdlibMotion09.set (tweenAt T a) (a.sval H.clock).time v o)) a b

theorem SetTo.mem {T : TRef} {v : Val} {now : Bool} {late : MV} {a a' b : St MV} (h : Mem a a') (hs : SetTo T v now late a' b) :
    SetTo T v now late a b := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  rw [h.sval] at h1 h2 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **`set` of a `Spring`, when every write passes CheckMutation** (sec-spring-set): it completes normally, and has done what the class does. -/
theorem springSet_run (n : Nat) {H : Host} {u : Bool} {S : SRef} {v : Val} {o : Pkg21StdlibMotion07.Arg} {st : St MV} (hS : S.Ok st)
    (ht : H.clock < st.ns) (hn : NoInspect st) (h1 : checkMutation u S.tgt st = none) (h2 : checkMutation u S.cur st = none)
    (h3 : checkMutation true S.priv st = none) :
    ∃ st', go cfg (n + 13) (.exec (springSet H u S v o)) st = (st', .ok (.val undef)) ∧ SpringSetDone H S v o st st' ∧ Wrote st st' ∧
      Steps cfg false st st' := by
  obtain ⟨F, e, hF⟩ := springSet_reads H u S v o
  have m : Mem st (loadedS H S st) := recordAll_mem _ _ _
  have hi : ∀ i ∈ [S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock], i < st.ns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact hS.priv | exact hS.cur | exact hS.tgt | exact hS.k | exact hS.c | exact hS.p | exact ht
  have hT : S.toTRef.Ok (loadedS H S st) := hS.toOk.of (Nat.le_of_eq m.ns.symm)
  refine ⟨setState S.toTRef (some (.springSlots (earlySpring (springAt S st) o))) v _ _ (loadedS H S st), ?_, (setState_to hT.apart rfl).mem m, m.wrote.trans (setState_wrote _ _ _ _ _ _), ?_⟩
  · rw [e]
    have := exec_readAll (u := true) (n := n + 5) [S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock] (f := F) hi
    refine this.trans ?_
    rw [hF]
    exact exec_setCode (n := n) (early := some _) hT (m.quiet hn) ((m.check _ _).trans h1) ((m.check _ _).trans h2) ((m.check _ _).trans h3)
  · exact (recordAll_steps _ _ hi).trans (setState_steps hT)
where
  recordAll_steps : ∀ (is : List Nat) (st : St MV), (∀ i ∈ is, i < st.ns) → Steps cfg false st (recordAll true is st)
    | [], _, _ => .refl
    | i :: is, st, h => (record_steps (h i List.mem_cons_self)).trans
        (recordAll_steps is _ (fun j hj => by rw [(record_mem true (.src i) st).ns]; exact h j (List.mem_cons_of_mem _ hj)))

/-- **`set` of a `Tween`, when every write passes CheckMutation** (sec-tween-set). -/
theorem tweenSet_run (n : Nat) {H : Host} {u : Bool} {T : TRef} {v : Val} {o : Pkg21StdlibMotion09.Props} {st : St MV} (hT : T.Ok st)
    (ht : H.clock < st.ns) (hn : NoInspect st) (h1 : checkMutation u T.tgt st = none) (h2 : checkMutation u T.cur st = none)
    (h3 : checkMutation true T.priv st = none) :
    ∃ st', go cfg (n + 13) (.exec (tweenSet H u T v o)) st = (st', .ok (.val undef)) ∧ TweenSetDone H T v o st st' ∧ Wrote st st' ∧
      Steps cfg false st st' := by
  obtain ⟨F, e, hF⟩ := tweenSet_reads H u T v o
  have m : Mem st (loadedT H T st) := recordAll_mem _ _ _
  have hi : ∀ i ∈ [T.priv, T.cur, T.tgt, H.clock], i < st.ns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl) <;> first | exact hT.priv | exact hT.cur | exact hT.tgt | exact ht
  have hT' : T.Ok (loadedT H T st) := hT.of (Nat.le_of_eq m.ns.symm)
  refine ⟨setState T none v _ _ (loadedT H T st), ?_, (setState_to hT'.apart rfl).mem m, m.wrote.trans (setState_wrote _ _ _ _ _ _), ?_⟩
  · rw [e]
    have := exec_readAll (u := true) (n := n + 8) [T.priv, T.cur, T.tgt, H.clock] (f := F) hi
    refine this.trans ?_
    rw [hF]
    exact exec_setCode (n := n + 4) (early := none) hT' (m.quiet hn) ((m.check _ _).trans h1) ((m.check _ _).trans h2) ((m.check _ _).trans h3)
  · exact (springSet_run.recordAll_steps _ _ hi).trans (setState_steps hT')

/-- A call of `set` that completes normally has passed CheckMutation and has done what the class does. (sec-spring-set) -/
theorem springSet_ok {n : Nat} {H : Host} {u : Bool} {S : SRef} {v : Val} {o : Pkg21StdlibMotion07.Arg} {st st' : St MV} {r : Out MV}
    (hS : S.Apart) (hn : NoInspect st) (h : go cfg n (.exec (springSet H u S v o)) st = (st', .ok r)) :
    checkMutation u S.tgt st = none ∧ SpringSetDone H S v o st st' ∧ Wrote st st' ∧ Acc st st' := by
  obtain ⟨F, e, hF⟩ := springSet_reads H u S v o
  have m : Mem st (loadedS H S st) := recordAll_mem _ _ _
  rw [e] at h
  obtain ⟨_, m', _, h⟩ := readAll_ok _ h
  rw [hF] at h
  obtain ⟨h1, h2⟩ := setCode_ok (m.quiet hn) h
  have h1' : checkMutation u S.tgt st = none := by rw [← m.check]; exact h1
  exact ⟨h1', h2 ▸ (setState_to hS rfl).mem m, h2 ▸ m.wrote.trans (setState_wrote _ _ _ _ _ _),
    h2 ▸ (recordAll_acc _ _).trans (setState_acc _ _ _ _ _ _)⟩

/-- The same for a `Tween`. (sec-tween-set) -/
theorem tweenSet_ok {n : Nat} {H : Host} {u : Bool} {T : TRef} {v : Val} {o : Pkg21StdlibMotion09.Props} {st st' : St MV} {r : Out MV}
    (hT : T.Apart) (hn : NoInspect st) (h : go cfg n (.exec (tweenSet H u T v o)) st = (st', .ok r)) :
    checkMutation u T.tgt st = none ∧ TweenSetDone H T v o st st' ∧ Wrote st st' ∧ Acc st st' := by
  obtain ⟨F, e, hF⟩ := tweenSet_reads H u T v o
  have m : Mem st (loadedT H T st) := recordAll_mem _ _ _
  rw [e] at h
  obtain ⟨_, m', _, h⟩ := readAll_ok _ h
  rw [hF] at h
  obtain ⟨h1, h2⟩ := setCode_ok (m.quiet hn) h
  have h1' : checkMutation u T.tgt st = none := by rw [← m.check]; exact h1
  exact ⟨h1', h2 ▸ (setState_to hT rfl).mem m, h2 ▸ m.wrote.trans (setState_wrote _ _ _ _ _ _),
    h2 ▸ (recordAll_acc _ _).trans (setState_acc _ _ _ _ _ _)⟩

/-! ### The state of the class afterwards -/

theorem set_params (w : SpringSt) (t : Dbl) (v : Pkg21StdlibMotion07.Val) (o : Pkg21StdlibMotion07.Arg) :
    (Pkg21StdlibMotion07.set w t v o).k = w.k ∧ (Pkg21StdlibMotion07.set w t v o).c = w.c ∧ (Pkg21StdlibMotion07.set w t v o).p = w.p := by
  unfold Pkg21StdlibMotion07.set Pkg21StdlibMotion07.update Pkg21StdlibMotion07.withMomentum
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- **After `set`, the cells hold the state that `set` of the class computes** from the state that they held, up to the value of a source that
    was already strictly equal to the new one, which Set does not replace. (sec-spring-set, sec-internalset step 1) -/
theorem spring_class {H : Host} {S : SRef} {v : Val} {o : Pkg21StdlibMotion07.Arg} {a b : St MV} (hS : S.Ok a) (h : SpringSetDone H S v o a b) :
    springAt S b = { Pkg21StdlibMotion07.set (springAt S a) (a.sval H.clock).time (toS v) o with
      cur := toS (b.sval S.cur).val, tgt := toS (b.sval S.tgt).val } := by
  obtain ⟨p1, p2, p3⟩ := set_params (springAt S a) (a.sval H.clock).time (toS v) o
  have hk := h.rest S.k hS.kp.2.1 hS.kp.1 hS.kp.2.2
  have hc := h.rest S.c hS.cp'.2.1 hS.cp'.1 hS.cp'.2.2
  have hp := h.rest S.p hS.pp.2.1 hS.pp.1 hS.pp.2.2
  have e : springAt S b = { Pkg21StdlibMotion07.set (springAt S a) (a.sval H.clock).time (toS v) o with
      cur := toS (b.sval S.cur).val, tgt := toS (b.sval S.tgt).val, k := (springAt S a).k, c := (springAt S a).c, p := (springAt S a).p } := by
    show springOf (b.sval S.priv) _ _ _ _ _ = _
    rw [h.priv, hk, hc, hp]; rfl
  rw [e, ← p1, ← p2, ← p3]

/-- The same for a `Tween`. (sec-tween-set) -/
theorem tween_class {H : Host} {T : TRef} {v : Val} {o : Pkg21StdlibMotion09.Props} {a b : St MV} (h : TweenSetDone H T v o a b) :
    tweenAt T b = { Pkg21StdlibMotion09.set (tweenAt T a) (a.sval H.clock).time v o with
      obj := { (Pkg21StdlibMotion09.set (tweenAt T a) (a.sval H.clock).time v o).obj with cur := (b.sval T.cur).val, tgt := (b.sval T.tgt).val } } := by
  show tweenOf (b.sval T.priv) _ _ = _
  rw [h.priv]; rfl

end Pkg21StdlibMotion12
end SvelteStdlib
