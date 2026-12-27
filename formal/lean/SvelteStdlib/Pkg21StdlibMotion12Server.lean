/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: `Spring` and `Tween` objects on the server (lib.motion.unsafe-mutation.server).
  The programs, the objects and the methods are those of `Pkg21StdlibMotion12.lean`; only the machine differs. On the server a state variable is
  an ordinary variable, a derived is a function that the first read calls, whose value a derived created during the render keeps, and no reaction is
  ever active, so CheckMutation has nothing to check: the machine has no CheckMutation at all. It does record which deriveds are being
  evaluated (`stack`), and the theorems hold whatever they are.
  Clause references: sec-checkmutation, sec-spring-set, sec-tween-set, derived.server, derived.server.memo, state.server.value.
-/
import SvelteStdlib.Pkg21StdlibMotion12Class

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09
open Pkg21StdlibMotion01 (Dbl litD)

/-- The state of a server render: the variables and the functions of the deriveds are in the state `m` of the machine of the client, in which no
    reaction is ever active; `stack`: the deriveds that are being evaluated, innermost first; `memo`: the values that deriveds keep.
    (derived.server.memo) -/
structure Srv where
  m : St MV
  stack : List Nat := []
  memo : Nat → Option MV := fun _ => none

/-- A program on the server, with `n` free resources of the host. Effects do not run. (state.server.value, derived.server, derived.server.memo) -/
def srv : Nat → Prog MV → Srv → Srv × Except (Err MV) MV
  | 0, _, s => (s, .error .overflow)
  | _ + 1, .ret v, s => (s, .ok v)
  | _ + 1, .throw x, s => (s, .error x)
  | n + 1, .read _ (.src i) k, s => if i < s.m.ns then srv n (k (.ok (s.m.sval i))) s else srv n (k (.error .missing)) s
  | n + 1, .read _ (.der d) k, s =>
    if d < s.m.nd then
      match s.memo d with
      | some v => srv n (k (.ok v)) s
      | none =>
        let r := srv n (s.m.ders d).fn { s with stack := d :: s.stack }
        match r.2 with
        | .ok v => srv n (k (.ok v)) { r.1 with stack := s.stack, memo := fset r.1.memo d (some v) }
        | .error x => srv n (k (.error x)) { r.1 with stack := s.stack }
    else srv n (k (.error .missing)) s
  | n + 1, .write _ i v k, s =>
    if i < s.m.ns then
      if same v (s.m.sval i) then srv n (k (.ok v)) s
      else srv n (k (.ok v)) { s with m := { s.m with sval := fset s.m.sval i v } }
    else srv n (k (.error .missing)) s
  | n + 1, .mkSrc v k, s => srv n (k s.m.ns) { s with m := newSrc v s.m }
  | n + 1, .mkDer fn k, s => srv n (k s.m.nd) { s with m := newDer fn s.m }
  | n + 1, .mkEff _ _ k, s => srv n (k (.ok s.m.ne)) s
  | n + 1, .say v p, s => srv n p { s with m := s.m.emit (.say v) }

/-- An assignment on the server. (state.server.value) -/
def assigned (i : Nat) (v : MV) (st : St MV) : St MV := if same v (st.sval i) then st else { st with sval := fset st.sval i v }

theorem assigned_ns (i : Nat) (v : MV) (st : St MV) : (assigned i v st).ns = st.ns := by unfold assigned; split <;> rfl

theorem assigned_sval (i : Nat) (v : MV) (st : St MV) (j : Nat) :
    (assigned i v st).sval j = if j = i then taken v (st.sval i) else st.sval j := by
  unfold assigned taken
  by_cases hj : j = i
  · subst hj; split <;> simp_all [fset_same]
  · split
    · simp
    · simp [fset_ne _ _ hj]

theorem srv_rd {n : Nat} {u : Bool} {i : Nat} {k : MV → Prog MV} {s : Srv} (hi : i < s.m.ns) :
    srv (n + 1) (rd u i k) s = srv n (k (s.m.sval i)) s := by
  show (if i < s.m.ns then _ else _) = _
  rw [ite_eq_left hi]; rfl

theorem srv_asg {n : Nat} {u : Bool} {i : Nat} {v : MV} {k : Prog MV} {s : Srv} (hi : i < s.m.ns) :
    srv (n + 1) (asg u i v k) s = srv n k { s with m := assigned i v s.m } := by
  show (if i < s.m.ns then _ else _) = _
  rw [ite_eq_left hi]; unfold assigned; split <;> rfl

theorem srv_readAll {n : Nat} {u : Bool} {s : Srv} : ∀ (is : List Nat) {f : List MV → Prog MV}, (∀ i ∈ is, i < s.m.ns) →
    srv (n + is.length) (readAll u is f) s = srv n (f (is.map s.m.sval)) s
  | [], _, _ => rfl
  | i :: is, f, h => by
    show srv (n + is.length + 1) (rd u i _) s = _
    rw [srv_rd (h i List.mem_cons_self)]
    exact srv_readAll is (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem asg_bind (u : Bool) (i : Nat) (v : MV) (k : Prog MV) (g : MV → Prog MV) : (asg u i v k).bind g = asg u i v (k.bind g) := by
  show Prog.write u i v _ = Prog.write u i v _
  congr 1; funext r; cases r <;> rfl

theorem bind_ret (p : Prog MV) : p.bind .ret = p := by
  induction p with
  | ret v => rfl
  | throw x => rfl
  | read u s k ih => exact congrArg (Prog.read u s) (funext ih)
  | write u i v k ih => exact congrArg (Prog.write u i v) (funext ih)
  | mkSrc v k ih => exact congrArg (Prog.mkSrc v) (funext ih)
  | mkDer fn k _ ih => exact congrArg (Prog.mkDer fn) (funext ih)
  | mkEff kd fn k _ ih => exact congrArg (Prog.mkEff kd fn) (funext ih)
  | say v p ih => exact congrArg (Prog.say v) ih

/-- The assignments of `set` on the server. (sec-spring-set, sec-tween-set) -/
theorem srv_setCode {n : Nat} {u : Bool} {T : TRef} {early : Option MV} {v : Val} {now : Bool} {late : MV} {s : Srv} (g : MV → Prog MV)
    (hT : T.Ok s.m) (hl : late.plain = true) : ∃ m' j, n ≤ j ∧ srv (n + 5) ((setCode u T early v now late).bind g) s = srv j (g undef) { s with m := m' } ∧
      SetTo T v now late s.m m' ∧ m'.ns = s.m.ns := by
  have base : ∀ (k : Nat) (a : St MV), a.ns = s.m.ns → (∀ j, j ≠ T.priv → a.sval j = s.m.sval j) →
      ∃ m' j, k ≤ j ∧ srv (k + 4) ((setCode u T none v now late).bind g) { s with m := a } = srv j (g undef) { s with m := m' } ∧ SetTo T v now late s.m m' ∧ m'.ns = s.m.ns := by
    intro k a hn ha
    have hp : taken late ((assigned T.tgt (.js v) a).sval T.priv) = late := by
      unfold taken
      have : ∀ w, same late w = false := by intro w; cases late <;> first | rfl | cases hl
      rw [this]; rfl
    have e1 : srv (k + 4) ((setCode u T none v now late).bind g) { s with m := a } =
        srv (k + 2) ((if now then asg u T.cur (.js v) (.ret undef) else .ret undef : Prog MV).bind g) { s with m := assigned T.priv late (assigned T.tgt (.js v) a) } := by
      show srv (k + 3 + 1) ((asg u T.tgt _ _).bind g) _ = _
      rw [asg_bind]
      rw [srv_asg (by show T.tgt < a.ns; rw [hn]; exact hT.tgt)]
      show srv (k + 2 + 1) ((asg true T.priv _ _).bind g) _ = _
      rw [asg_bind]
      rw [srv_asg (by show T.priv < (assigned _ _ _).ns; rw [assigned_ns, hn]; exact hT.priv)]
    have t1 : (assigned T.priv late (assigned T.tgt (.js v) a)).sval T.tgt = taken (.js v) (s.m.sval T.tgt) := by
      rw [assigned_sval, ite_eq_right hT.tp, assigned_sval, ite_eq_left rfl, ha _ hT.tp]
    have t2 : (assigned T.priv late (assigned T.tgt (.js v) a)).sval T.cur = s.m.sval T.cur := by
      rw [assigned_sval, ite_eq_right hT.cp, assigned_sval, ite_eq_right hT.ct, ha _ hT.cp]
    have t3 : (assigned T.priv late (assigned T.tgt (.js v) a)).sval T.priv = late := by
      rw [assigned_sval, ite_eq_left rfl]; exact hp
    have t4 : ∀ j, j ≠ T.tgt → j ≠ T.cur → j ≠ T.priv → (assigned T.priv late (assigned T.tgt (.js v) a)).sval j = s.m.sval j := by
      intro j h1 _ h3
      rw [assigned_sval, ite_eq_right h3, assigned_sval, ite_eq_right h1, ha _ h3]
    rw [e1]
    cases now with
    | false => exact ⟨_, k + 2, by omega, rfl, ⟨t1, t2, t3, t4⟩, by rw [assigned_ns, assigned_ns, hn]⟩
    | true =>
      refine ⟨assigned T.cur (.js v) (assigned T.priv late (assigned T.tgt (.js v) a)), k + 1, by omega, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [assigned_ns, assigned_ns, assigned_ns, hn]⟩
      · show srv (k + 1 + 1) ((asg u T.cur _ _).bind g) _ = _
        rw [asg_bind, srv_asg (by show T.cur < (assigned _ _ _).ns; rw [assigned_ns, assigned_ns, hn]; exact hT.cur)]; rfl
      · rw [assigned_sval, ite_eq_right hT.ct.symm]; exact t1
      · rw [assigned_sval, ite_eq_left rfl, t2]; rfl
      · rw [assigned_sval, ite_eq_right hT.cp.symm]; exact t3
      · intro j h1 h2 h3; rw [assigned_sval, ite_eq_right h2]; exact t4 j h1 h2 h3
  cases early with
  | none =>
    obtain ⟨m', j, hj, h⟩ := base (n + 1) s.m rfl (fun _ _ => rfl)
    exact ⟨m', j, by omega, h⟩
  | some e =>
    have : srv (n + 5) ((setCode u T (some e) v now late).bind g) s = srv (n + 4) ((setCode u T none v now late).bind g) { s with m := assigned T.priv e s.m } := by
      show srv (n + 4 + 1) ((asg true T.priv _ _).bind g) _ = _
      rw [asg_bind, srv_asg hT.priv]; rfl
    rw [this]
    exact base n _ (assigned_ns _ _ _) (fun j hj => by rw [assigned_sval, ite_eq_right hj])

/-- `set` of a `Spring` on the server, and the code `g` after it. (sec-spring-set) -/
theorem spring_set_then (n : Nat) {H : Host} {u : Bool} {S : SRef} {v : Val} {o : Pkg21StdlibMotion07.Arg} {s : Srv} (g : MV → Prog MV) (hS : S.Ok s.m)
    (ht : H.clock < s.m.ns) : ∃ m' j, n ≤ j ∧ srv (n + 12) ((springSet H u S v o).bind g) s = srv j (g undef) { s with m := m' } ∧
      SpringSetDone H S v o s.m m' ∧ m'.ns = s.m.ns := by
  obtain ⟨F, e, hF⟩ := springSet_reads H u S v o
  have hi : ∀ i ∈ [S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock], i < s.m.ns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact hS.priv | exact hS.cur | exact hS.tgt | exact hS.k | exact hS.c | exact hS.p | exact ht
  obtain ⟨m', j, hj, h1, h2, h3⟩ := srv_setCode (n := n) (u := u) (early := some (.springSlots (earlySpring (springAt S s.m) o))) (v := v)
    (now := Pkg21StdlibMotion07.isInstant (springAt S s.m) o)
    (late := .springSlots (Pkg21StdlibMotion07.set (springAt S s.m) (s.m.sval H.clock).time (toS v) o)) g hS.toOk rfl
  refine ⟨m', j, hj, ?_, h2, h3⟩
  rw [e, ← h1, ← hF, readAll_bind]
  exact srv_readAll (n := n + 5) [S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock] hi

/-- **`set` of a `Spring` on the server never throws, and does what it does outside every derived** (lib.motion.unsafe-mutation.server): in every state
    `s`, in particular whatever deriveds are being evaluated (`s.stack`) and wherever the object was created, it completes normally, and the
    slots change as by a `set` on the client outside every reaction (`spring_set_outside` has the same `SpringSetDone`). Nothing else changes. -/
theorem spring_set_server (n : Nat) {H : Host} {u : Bool} {S : SRef} {v : Val} {o : Pkg21StdlibMotion07.Arg} {s : Srv} (hS : S.Ok s.m)
    (ht : H.clock < s.m.ns) : ∃ m', srv (n + 13) (springSet H u S v o) s = ({ s with m := m' }, .ok undef) ∧ SpringSetDone H S v o s.m m' ∧
      m'.ns = s.m.ns := by
  obtain ⟨m', j, hj, h1, h2, h3⟩ := spring_set_then (n + 1) (u := u) (v := v) (o := o) .ret hS ht
  rw [bind_ret] at h1
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact ⟨m', h1, h2, h3⟩

/-- **The same for a `Tween`** (lib.motion.unsafe-mutation.server). -/
theorem tween_set_server (n : Nat) {H : Host} {u : Bool} {T : TRef} {v : Val} {o : Pkg21StdlibMotion09.Props} {s : Srv} (hT : T.Ok s.m)
    (ht : H.clock < s.m.ns) : ∃ m', srv (n + 10) (tweenSet H u T v o) s = ({ s with m := m' }, .ok undef) ∧ TweenSetDone H T v o s.m m' ∧
      m'.ns = s.m.ns := by
  obtain ⟨F, e, hF⟩ := tweenSet_reads H u T v o
  have hi : ∀ i ∈ [T.priv, T.cur, T.tgt, H.clock], i < s.m.ns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl) <;> first | exact hT.priv | exact hT.cur | exact hT.tgt | exact ht
  obtain ⟨m', j, hj, h1, h2, h3⟩ := srv_setCode (n := n + 1) (u := u) (early := none) (v := v)
    (now := Pkg21StdlibMotion09.immediate (Pkg21StdlibMotion09.merge (tweenAt T s.m).obj.defaults o) (tweenAt T s.m).obj.cur)
    (late := .tweenSlots (Pkg21StdlibMotion09.set (tweenAt T s.m) (s.m.sval H.clock).time v o)) .ret hT rfl
  rw [bind_ret] at h1
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine ⟨m', ?_, h2, h3⟩
  refine Eq.trans ?_ h1
  rw [e, ← hF]
  exact srv_readAll (n := n + 6) [T.priv, T.cur, T.tgt, H.clock] hi

/-- What an assignment to an accessor property with a setter does outside every derived: `target` calls `set`, the others store the value, `stiffness`
    and `damping` clamped to 0 to 1. (sec-spring-accessors) -/
def SpringAssigned (H : Host) (S : SRef) (a : Pkg21StdlibMotion07.Slot) (v : Val) (x y : St MV) : Prop :=
  match a with
  | .current => False
  | .target => SpringSetDone H S v .undef x y
  | .stiffness => y.sval = fun j => if j = S.k then taken (.js (.num (Pkg21StdlibMotion07.clamp (H.js.num (toS v)) (litD 0 0) (litD 1 0)))) (x.sval S.k) else x.sval j
  | .damping => y.sval = fun j => if j = S.c then taken (.js (.num (Pkg21StdlibMotion07.clamp (H.js.num (toS v)) (litD 0 0) (litD 1 0)))) (x.sval S.c) else x.sval j
  | .precision => y.sval = fun j => if j = S.p then taken (.js v) (x.sval S.p) else x.sval j

/-- **An assignment to `target`, `stiffness`, `damping` or `precision` on the server never throws** (lib.motion.unsafe-mutation.server), whatever deriveds
    are being evaluated, and stores what it stores outside. -/
theorem spring_assign_server (n : Nat) {H : Host} {u : Bool} {S : SRef} {a : Pkg21StdlibMotion07.Slot} {v : Val} {s : Srv} (ha : a ≠ .current)
    (hS : S.Ok s.m) (ht : H.clock < s.m.ns) :
    ∃ m', srv (n + 13) (springAssign H u S a v) s = ({ s with m := m' }, .ok undef) ∧ SpringAssigned H S a v s.m m' := by
  have one : ∀ i w, i < s.m.ns → srv (n + 13) (asg u i w (.ret undef)) s = ({ s with m := assigned i w s.m }, .ok undef) := by
    intro i w hi
    show srv (n + 12 + 1) _ _ = _
    rw [srv_asg hi]; rfl
  cases a with
  | current => exact absurd rfl ha
  | target => obtain ⟨m', h1, h2, _⟩ := spring_set_server n (u := u) (v := v) (o := .undef) hS ht; exact ⟨m', h1, h2⟩
  | stiffness => exact ⟨_, one _ _ hS.k, funext fun j => assigned_sval _ _ _ j⟩
  | damping => exact ⟨_, one _ _ hS.c, funext fun j => assigned_sval _ _ _ j⟩
  | precision => exact ⟨_, one _ _ hS.p, funext fun j => assigned_sval _ _ _ j⟩

/-- **An assignment to `target` of a `Tween` on the server never throws** (lib.motion.unsafe-mutation.server). -/
theorem tween_assign_server (n : Nat) {H : Host} {u : Bool} {T : TRef} {v : Val} {s : Srv} (hT : T.Ok s.m) (ht : H.clock < s.m.ns) :
    ∃ m', srv (n + 10) (tweenAssign H u T .target v) s = ({ s with m := m' }, .ok undef) ∧ TweenSetDone H T v [] s.m m' := by
  obtain ⟨m', h1, h2, _⟩ := tween_set_server n (u := u) (v := v) (o := []) hT ht; exact ⟨m', h1, h2⟩

/-- **A derived that sets a `Spring` at once and then reads its `current` gets the new value** (lib.motion.unsafe-mutation.server): `d` is any derived that
    has no value yet and whose function calls `set(v, o)` with a truthy option `instant` on any `Spring` and then returns `current`. The read of
    `d` gives `v` (the old value if it was strictly equal to `v`), `d` keeps this value, and `current` has it for the code after. -/
theorem spring_instant_server (n : Nat) {H : Host} {u u1 u2 : Bool} {S : SRef} {v : Val} {o : Pkg21StdlibMotion07.Arg} {s : Srv} {d : Nat}
    {k : Except (Err MV) MV → Prog MV} (hS : S.Ok s.m) (ht : H.clock < s.m.ns) (hd : d < s.m.nd) (hm : s.memo d = none)
    (hfn : (s.m.ders d).fn = (springSet H u S v o).bind fun _ => springGet u1 S .current .ret) (hi : Pkg21StdlibMotion07.isInstant (springAt S s.m) o = true) :
    ∃ m', srv (n + 15) (.read u2 (.der d) k) s =
        srv (n + 14) (k (.ok (taken (.js v) (s.m.sval S.cur)))) { s with m := m', memo := fset s.memo d (some (taken (.js v) (s.m.sval S.cur))) } ∧
      SpringSetDone H S v o s.m m' ∧ m'.sval S.cur = taken (.js v) (s.m.sval S.cur) := by
  obtain ⟨m', j, hj, h1, h2, h3⟩ := spring_set_then (n + 2) (H := H) (u := u) (v := v) (o := o) (s := { s with stack := d :: s.stack })
    (fun _ => springGet u1 S .current .ret) hS ht
  have hc : m'.sval S.cur = taken (.js v) (s.m.sval S.cur) := by rw [h2.cur]; exact ite_eq_left hi
  refine ⟨m', ?_, h2, hc⟩
  show (if d < s.m.nd then _ else _) = _
  rw [ite_eq_left hd, hm]
  have : srv (n + 14) (s.m.ders d).fn { s with stack := d :: s.stack } = ({ s with m := m', stack := d :: s.stack }, .ok (taken (.js v) (s.m.sval S.cur))) := by
    rw [hfn]
    refine h1.trans ?_
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    show srv (j' + 1 + 1) (rd u1 S.cur .ret) _ = _
    rw [srv_rd (by rw [h3]; exact hS.cur), ← hc]; rfl
  dsimp only
  rw [this]

end Pkg21StdlibMotion12
end SvelteStdlib
