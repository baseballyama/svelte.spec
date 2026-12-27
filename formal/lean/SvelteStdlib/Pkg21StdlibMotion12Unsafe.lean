/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: `set` and the setters of `Spring` and `Tween` while a derived is evaluated on the
  client (lib.motion.unsafe-mutation, lib.motion.unsafe-mutation.accessors).

  The derived is any derived, its function any program, and the call is at any point that the function reaches: after branches, reads,
  evaluations of other deriveds and other writes. Clause references: those of `Pkg21StdlibMotion12.lean`, sec-state-unsafe-mutation.
-/
import SvelteStdlib.Pkg21StdlibMotion12Class

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09
open Pkg21StdlibMotion01 (Dbl litD)

/-! ### Who created an object -/

/-- The run `r` created the `Tween` (or the part of the `Spring` that both classes have): the log has the creation of its cells. (sec-tween-constructor) -/
structure TRef.By (T : TRef) (r : Nat) (st : St MV) : Prop where
  cur : Ev.own r (.src T.cur) ∈ st.log
  tgt : Ev.own r (.src T.tgt) ∈ st.log
  priv : Ev.own r (.src T.priv) ∈ st.log

/-- The run `r` created the `Spring`. (sec-spring-constructor) -/
structure SRef.By (S : SRef) (r : Nat) (st : St MV) : Prop extends S.toTRef.By r st where
  k : Ev.own r (.src S.k) ∈ st.log
  c : Ev.own r (.src S.c) ∈ st.log
  p : Ev.own r (.src S.p) ∈ st.log

theorem steps_log {fl : Bool} {a b : St MV} (h : Steps cfg fl a b) : ∀ e ∈ a.log, e ∈ b.log := by
  induction h with
  | refl => exact fun _ h => h
  | snoc _ s ih => intro x hx; obtain ⟨l, e⟩ := step_log s; rw [e]; exact List.mem_append_left _ (ih x hx)

theorem steps_ns {fl : Bool} {a b : St MV} (h : Steps cfg fl a b) : a.ns ≤ b.ns := by
  have S : ∀ {a b : St MV}, Step cfg fl a b → a.ns ≤ b.ns := by
    intro a b h
    cases h <;> simp only [St.emit, newSrc, newDer, newEff, attach, record, wr, put, noteWrite, mark, beginD, beginE, endD, endE, endErr,
      kill, drop, settle, prune, takeUsers, ownS, St.setE] <;> (repeat' split) <;> simp
  induction h with
  | refl => exact Nat.le_refl _
  | snoc _ s ih => exact Nat.le_trans ih (S s)

theorem TRef.By.later {fl : Bool} {T : TRef} {r : Nat} {a b : St MV} (h : T.By r a) (s : Steps cfg fl a b) : T.By r b :=
  ⟨steps_log s _ h.cur, steps_log s _ h.tgt, steps_log s _ h.priv⟩

theorem SRef.By.later {fl : Bool} {S : SRef} {r : Nat} {a b : St MV} (h : S.By r a) (s : Steps cfg fl a b) : S.By r b :=
  { h.toBy.later s with k := steps_log s _ h.k, c := steps_log s _ h.c, p := steps_log s _ h.p }

/-! ### CheckMutation in the evaluation of a derived -/

variable {H : Host} {n m d : Nat} {p q : Prog MV} {st st' : St MV}

theorem beginD_inv (h : Inv st) : Inv (beginD d st) := (Step.one (cf := cfg) (fl := false) (.beginD d)).inv h

theorem foreign_check (h : Inv st) (ha : Arrives cfg n p (beginD d st) m q st') {i : Nat} (ho : Ev.own st.nr (.src i) ∉ st'.log) :
    checkMutation false i st' = some .unsafeMutation := by
  obtain ⟨G, rest', h1, _, h3, h4⟩ := arrive_run rfl ha (beginD_inv h)
  exact (check_iff h1 _ i).mpr ⟨by rw [h3]; rfl, fun hm => ho ((h4 _).mp hm), .inl rfl⟩

theorem own_check (h : Inv st) (ha : Arrives cfg n p (beginD d st) m q st') {u : Bool} {i : Nat} (ho : Ev.own st.nr (.src i) ∈ st'.log) :
    checkMutation u i st' = none :=
  owned_passes (beginD_inv h) rfl ha ho

/-- An exception that the function of a derived does not catch is the value of the derived, which every reader receives. (sec-executederived) -/
theorem eval_error {x : Err MV} {s : St MV} (hr : st.runningRx (.der d) = false)
    (h : go cfg n (.exec (st.ders d).fn) (beginD d st) = (s, .error x)) :
    ((go cfg (n + 1) (.evalD d) st).1.ders d).val = some (.error x) := by
  have hs := go_shape cfg n (.exec (st.ders d).fn) (beginD d st)
  rw [h] at hs
  obtain ⟨G, rest, hg, hk, _⟩ := hs.cons (F := { id := st.nr, rx := .der d, ae := (st.ders d).owner, start := st.wv }) (rest := st.runs) rfl
  obtain ⟨id, rx, ae, s0, acc, own, ws⟩ := G
  simp only [Run.key, Prod.mk.injEq] at hk
  obtain ⟨_, h2, _⟩ := hk
  subst h2
  have : go cfg (n + 1) (.evalD d) st = (endD cfg (.error x) s, .ok .unit) := by
    show body cfg _ _ _ = _
    simp only [body, hr, Bool.false_eq_true, ite_false, h, asVal]
  rw [this]
  unfold endD
  rw [hg]
  dsimp only
  have : sameVal cfg (s.ders d).val (.error x) = false := by unfold sameVal; split <;> first | rfl | (rename_i h; cases h)
  simp [this]

/-- The read that evaluates the derived throws. (sec-get steps 3 and 5) -/
theorem read_error {x : Err MV} {s : St MV} {u : Bool} (hr : st.runningRx (.der d) = false) (hd : d < st.nd) (hv : (st.ders d).val = none)
    (h : go cfg n (.exec (st.ders d).fn) (beginD d st) = (s, .error x)) :
    (go cfg (n + 3) (.get u (.der d)) st).2 = .error x := by
  have e1 := eval_error hr h
  have e2 : go cfg (n + 2) (.update d) st = go cfg (n + 1) (.evalD d) st := by
    show body cfg _ _ _ = _
    simp only [body, hv, Option.isNone_none, ite_true]
  have e3 : (go cfg (n + 1) (.evalD d) st).2 = .ok .unit := by
    show (body cfg _ _ _).2 = _
    simp only [body, hr, Bool.false_eq_true, ite_false]
  show (body cfg _ _ _).2 = _
  simp only [body, St.has, hd, decide_true, ite_true, e2]
  generalize go cfg (n + 1) (.evalD d) st = r at e1 e3
  obtain ⟨a, b⟩ := r
  dsimp only at e1 e3
  subst e3
  simp only [andThen, readVal, e1]

/-! ### `set` on an object that the evaluation did not create -/

/-- A state after a rejected call: only plain slots of the object have changed. (sec-spring-set steps 2 to 4) -/
def OnlyPlain (T : TRef) (a b : St MV) : Prop := ∀ j, j ≠ T.priv → b.sval j = a.sval j

/-- **`set` of a `Spring` throws `state_unsafe_mutation` while a derived is evaluated that did not create the `Spring`** (lib.motion.unsafe-mutation):
    at any point `q` of the function of the derived `d`, for every value, every options and every state, the call throws, no source has
    changed, and, if the function does not catch the exception, it is the result of the evaluation. -/
theorem spring_set_unsafe {S : SRef} {v : Val} {o : Pkg21StdlibMotion07.Arg} {k : MV → Prog MV} (h : Inv st)
    (hr : st.runningRx (.der d) = false)
    (ha : Arrives cfg n (st.ders d).fn (beginD d st) (m + 11) ((springSet H false S v o).bind k) st') (hS : S.Ok st') (ht : H.clock < st'.ns)
    (hn : NoInspect st') (ho : Ev.own st.nr (.src S.tgt) ∉ st'.log) :
    ∃ s, go cfg (m + 11) (.exec (springSet H false S v o)) st' = (s, .error .unsafeMutation) ∧ OnlyPlain S.toTRef st' s ∧
      ((go cfg (n + 1) (.evalD d) st).1.ders d).val = some (.error .unsafeMutation) := by
  obtain ⟨F, e, hF⟩ := springSet_reads H false S v o
  have M : Mem st' (recordAll true [S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock] st') := recordAll_mem _ _ _
  have hi : ∀ i ∈ [S.priv, S.cur, S.tgt, S.k, S.c, S.p, H.clock], i < st'.ns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact hS.priv | exact hS.cur | exact hS.tgt | exact hS.k | exact hS.c | exact hS.p | exact ht
  have run := (exec_readAll (u := true) (n := m + 3) _ (f := F) hi)
  rw [hF] at run
  have run := run.trans (exec_setCode_unsafe (n := m + 1) (early := some _) (M.quiet hn) (by rw [M.ns]; exact hS.priv)
    ((M.check _ _).trans (foreign_check h ha ho)) ((M.check _ _).trans (untracked_passes h ha)))
  rw [← e] at run
  refine ⟨_, run, fun j hj => ?_, eval_error hr ((ha.exec).trans (bind_error _ run))⟩
  show (wrote S.priv _ _).sval j = _
  rw [wrote_sval, M.sval]; simp only [hj, ite_false]

/-- **`set` of a `Tween` throws `state_unsafe_mutation` while a derived is evaluated that did not create the `Tween`** (lib.motion.unsafe-mutation).
    Nothing at all has changed. -/
theorem tween_set_unsafe {T : TRef} {v : Val} {o : Pkg21StdlibMotion09.Props} {k : MV → Prog MV} (h : Inv st)
    (hr : st.runningRx (.der d) = false)
    (ha : Arrives cfg n (st.ders d).fn (beginD d st) (m + 11) ((tweenSet H false T v o).bind k) st') (hT : T.Ok st') (ht : H.clock < st'.ns)
    (hn : NoInspect st') (ho : Ev.own st.nr (.src T.tgt) ∉ st'.log) :
    ∃ s, go cfg (m + 11) (.exec (tweenSet H false T v o)) st' = (s, .error .unsafeMutation) ∧ s.sval = st'.sval ∧
      ((go cfg (n + 1) (.evalD d) st).1.ders d).val = some (.error .unsafeMutation) := by
  obtain ⟨F, e, hF⟩ := tweenSet_reads H false T v o
  have M : Mem st' (recordAll true [T.priv, T.cur, T.tgt, H.clock] st') := recordAll_mem _ _ _
  have hi : ∀ i ∈ [T.priv, T.cur, T.tgt, H.clock], i < st'.ns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl) <;> first | exact hT.priv | exact hT.cur | exact hT.tgt | exact ht
  have run := (exec_readAll (u := true) (n := m + 6) _ (f := F) hi)
  rw [hF] at run
  have run := run.trans (exec_setCode_unsafe (n := m + 4) (early := none) (M.quiet hn) (by rw [M.ns]; exact hT.priv)
    ((M.check _ _).trans (foreign_check h ha ho)) ((M.check _ _).trans (untracked_passes h ha)))
  rw [← e] at run
  exact ⟨_, run, M.sval, eval_error hr ((ha.exec).trans (bind_error _ run))⟩

/-- **The setters `target`, `stiffness`, `damping` and `precision` of a `Spring` throw `state_unsafe_mutation` while a derived is evaluated that did
    not create the `Spring`** (lib.motion.unsafe-mutation.accessors), at any point of its function and for every value; no source has
    changed, and the exception is the result of the evaluation if the function does not catch it. -/
theorem spring_assign_unsafe {S : SRef} {a : Pkg21StdlibMotion07.Slot} {v : Val} {k : MV → Prog MV} (hset : a ≠ .current) (h : Inv st)
    (hr : st.runningRx (.der d) = false)
    (ha : Arrives cfg n (st.ders d).fn (beginD d st) (m + 11) ((springAssign H false S a v).bind k) st') (hS : S.Ok st')
    (ht : H.clock < st'.ns) (hn : NoInspect st') (ho : Ev.own st.nr (.src (S.slot a)) ∉ st'.log) :
    ∃ s, go cfg (m + 11) (.exec (springAssign H false S a v)) st' = (s, .error .unsafeMutation) ∧ OnlyPlain S.toTRef st' s ∧
      ((go cfg (n + 1) (.evalD d) st).1.ders d).val = some (.error .unsafeMutation) := by
  have hc := foreign_check h ha ho
  have one : ∀ {i w r}, springAssign H false S a v = asg false i w r → S.slot a = i →
      ∃ s, go cfg (m + 11) (.exec (springAssign H false S a v)) st' = (s, .error .unsafeMutation) ∧ OnlyPlain S.toTRef st' s ∧
      ((go cfg (n + 1) (.evalD d) st).1.ders d).val = some (.error .unsafeMutation) := by
    intro i w r e hi
    have run : go cfg (m + 11) (.exec (springAssign H false S a v)) st' = (st', .error .unsafeMutation) := by
      rw [e]; exact exec_asg_unsafe (n := m + 9) (hi ▸ hc)
    exact ⟨_, run, fun _ _ => rfl, eval_error hr (ha.exec.trans (bind_error _ run))⟩
  cases a with
  | current => exact absurd rfl hset
  | target => exact spring_set_unsafe h hr ha hS ht hn ho
  | stiffness => exact one rfl rfl
  | damping => exact one rfl rfl
  | precision => exact one rfl rfl

/-- **The setter `target` of a `Tween` throws `state_unsafe_mutation` while a derived is evaluated that did not create the `Tween`**
    (lib.motion.unsafe-mutation.accessors). -/
theorem tween_assign_unsafe {T : TRef} {a : Pkg21StdlibMotion09.Slot} {v : Val} {k : MV → Prog MV} (hset : a ≠ .current) (h : Inv st)
    (hr : st.runningRx (.der d) = false)
    (ha : Arrives cfg n (st.ders d).fn (beginD d st) (m + 11) ((tweenAssign H false T a v).bind k) st') (hT : T.Ok st')
    (ht : H.clock < st'.ns) (hn : NoInspect st') (ho : Ev.own st.nr (.src (T.slot a)) ∉ st'.log) :
    ∃ s, go cfg (m + 11) (.exec (tweenAssign H false T a v)) st' = (s, .error .unsafeMutation) ∧ s.sval = st'.sval ∧
      ((go cfg (n + 1) (.evalD d) st).1.ders d).val = some (.error .unsafeMutation) := by
  cases a with
  | current => exact absurd rfl hset
  | target => exact tween_set_unsafe h hr ha hT ht hn ho

/-! ### Constructors -/

theorem newSrc_facts (v : MV) (st : St MV) : (newSrc v st).ns = st.ns + 1 ∧ (newSrc v st).sval = fset st.sval st.ns v ∧ (newSrc v st).effs = st.effs ∧
    (newSrc v st).ne = st.ne ∧ Shape st (newSrc v st) ∧
    (∀ F rest, st.runs = F :: rest → Ev.own F.id (.src st.ns) ∈ (newSrc v st).log) := by
  refine ⟨?_, ?_, ?_, ?_, ownS_shape _ _, ?_⟩
  all_goals unfold newSrc ownS
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · intro F rest h; simp only [h, St.emit]; simp

/-- `mkSrc` with several values: CreateSource for each. -/
def newSrcs : List MV → St MV → St MV
  | [], st => st
  | v :: vs, st => newSrcs vs (newSrc v st)

theorem newSrcs_facts : ∀ (vs : List MV) (st : St MV), (newSrcs vs st).ns = st.ns + vs.length ∧ (newSrcs vs st).effs = st.effs ∧
    (newSrcs vs st).ne = st.ne ∧ Shape st (newSrcs vs st) ∧ Steps cfg false st (newSrcs vs st) ∧
    (∀ i, i < st.ns → (newSrcs vs st).sval i = st.sval i) ∧ (∀ i v, vs[i]? = some v → (newSrcs vs st).sval (st.ns + i) = v) ∧
    (∀ F rest, st.runs = F :: rest → ∀ i, i < vs.length → Ev.own F.id (.src (st.ns + i)) ∈ (newSrcs vs st).log)
  | [], st => ⟨rfl, rfl, rfl, rfl, .refl, fun _ _ => rfl, fun i v h => by simp at h, fun _ _ _ i h => absurd h (Nat.not_lt_zero _)⟩
  | v :: vs, st => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := newSrc_facts v st
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := newSrcs_facts vs (newSrc v st)
    have s1 : Steps cfg false st (newSrc v st) := (Step.newSrc v).one
    refine ⟨by show (newSrcs vs _).ns = _; rw [b1, a1, List.length_cons]; omega, b2.trans a3, b3.trans a4, a5.trans b4, s1.trans b5, ?_, ?_, ?_⟩
    · intro i hi
      show (newSrcs vs _).sval i = _
      rw [b6 i (by omega), a2, fset_ne _ _ (Nat.ne_of_lt hi)]
    · intro i w h
      show (newSrcs vs _).sval _ = _
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [b6 _ (by omega), a2]; simp [h]
      | succ i => simp only [List.getElem?_cons_succ] at h; rw [show st.ns + (i + 1) = (newSrc v st).ns + i by omega]; exact b7 i w h
    · intro F rest hr i hi
      cases i with
      | zero => exact steps_log b5 _ (a6 F rest hr)
      | succ i =>
        obtain ⟨G, rest', hG, hk, _⟩ := a5.cons hr
        simp only [Run.key, Prod.mk.injEq] at hk
        have := b8 G rest' hG i (by simpa using hi)
        rw [hk.1] at this
        rw [show st.ns + (i + 1) = (newSrc v st).ns + i by omega]; exact this

/-- The `Spring` that a constructor call in the state `st` creates. (sec-spring-constructor) -/
def bornS (st : St MV) : SRef := ⟨⟨st.ns, st.ns + 1, st.ns + 2⟩, st.ns + 3, st.ns + 4, st.ns + 5⟩

/-- The `Tween` that a constructor call in the state `st` creates. (sec-tween-constructor) -/
def bornT (st : St MV) : TRef := ⟨st.ns, st.ns + 1, st.ns + 2⟩

/-- The state after the constructor of `Spring`, when the constructor of the class returns `w`. (sec-spring-constructor) -/
def afterS (v : Val) (w : SpringSt) (st : St MV) : St MV :=
  newSrcs [.js v, .js v, .springSlots w, .js (.num w.k), .js (.num w.c), .js (ofS w.p)] st

/-- The state after the constructor of `Tween`. (sec-tween-constructor) -/
def afterT (v : Val) (o : Pkg21StdlibMotion09.Props) (st : St MV) : St MV :=
  newSrcs [.js v, .js v, .tweenSlots (Pkg21StdlibMotion09.construct v o)] st

/-- **The constructor of `Spring` on the machine** (sec-spring-constructor): if the constructor of the class returns the state `w`, the program goes
    on with a new object whose cells hold `w`, [[Current]] and [[Target]] the value itself; its cells were created by the running reaction. -/
theorem newSpring_run {n : Nat} {v : Val} {o : Pkg21StdlibMotion07.Arg} {f : SRef → Prog MV} {st : St MV} {w : SpringSt}
    (hw : Pkg21StdlibMotion07.construct (toS v) o = some w) :
    let s := afterS v w st
    Arrives cfg (n + 6) (newSpring v o f) st n (f (bornS st)) s ∧ (bornS st).Ok s ∧ s.sval (bornS st).cur = .js v ∧
      s.sval (bornS st).tgt = .js v ∧ s.sval (bornS st).priv = .springSlots w ∧ s.sval (bornS st).k = .js (.num w.k) ∧
      s.sval (bornS st).c = .js (.num w.c) ∧ s.sval (bornS st).p = .js (ofS w.p) ∧ Steps cfg false st s ∧ s.effs = st.effs ∧ s.ne = st.ne ∧
      (∀ i, i < st.ns → s.sval i = st.sval i) ∧ (∀ F rest, st.runs = F :: rest → (bornS st).By F.id s) ∧ s.ns = st.ns + 6 ∧ Shape st s := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := newSrcs_facts [.js v, .js v, .springSlots w, .js (.num w.k), .js (.num w.c), .js (ofS w.p)] st
  have b1 : (afterS v w st).ns = st.ns + 6 := b1
  have nn : ∀ (w : MV) (a : St MV), (newSrc w a).ns = a.ns + 1 := fun w a => (newSrc_facts w a).1
  refine ⟨?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, b7 0 _ rfl, b7 1 _ rfl, b7 2 _ rfl, b7 3 _ rfl, b7 4 _ rfl, b7 5 _ rfl, b5, b2, b3, b6,
    fun F rest hr => ⟨⟨b8 F rest hr 0 (by simp), b8 F rest hr 1 (by simp), b8 F rest hr 2 (by simp)⟩, b8 F rest hr 3 (by simp),
      b8 F rest hr 4 (by simp), b8 F rest hr 5 (by simp)⟩, b1, b4⟩
  · unfold newSpring; rw [hw]
    refine .step rfl (.step rfl (.step rfl (.step rfl (.step rfl (.step rfl ?_)))))
    simp only [nn]
    exact .here
  all_goals simp only [bornS, b1]; omega

/-- **The constructor of `Tween` on the machine** (sec-tween-constructor). -/
theorem newTween_run {n : Nat} {v : Val} {o : Pkg21StdlibMotion09.Props} {f : TRef → Prog MV} {st : St MV} :
    let s := afterT v o st
    Arrives cfg (n + 3) (newTween v o f) st n (f (bornT st)) s ∧ (bornT st).Ok s ∧ s.sval (bornT st).cur = .js v ∧
      s.sval (bornT st).tgt = .js v ∧ s.sval (bornT st).priv = .tweenSlots (Pkg21StdlibMotion09.construct v o) ∧ Steps cfg false st s ∧
      s.effs = st.effs ∧ s.ne = st.ne ∧ (∀ i, i < st.ns → s.sval i = st.sval i) ∧ (∀ F rest, st.runs = F :: rest → (bornT st).By F.id s) ∧
      s.ns = st.ns + 3 ∧ Shape st s := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := newSrcs_facts [.js v, .js v, .tweenSlots (Pkg21StdlibMotion09.construct v o)] st
  have b1 : (afterT v o st).ns = st.ns + 3 := b1
  have nn : ∀ (w : MV) (a : St MV), (newSrc w a).ns = a.ns + 1 := fun w a => (newSrc_facts w a).1
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, b7 0 _ rfl, b7 1 _ rfl, b7 2 _ rfl, b5, b2, b3, b6,
    fun F rest hr => ⟨b8 F rest hr 0 (by simp), b8 F rest hr 1 (by simp), b8 F rest hr 2 (by simp)⟩, b1, b4⟩
  · unfold newTween
    refine .step rfl (.step rfl (.step rfl ?_))
    simp only [nn]
    exact .here
  all_goals simp only [bornT, b1]; omega

/-! ### `set` and the setters on an object that the evaluation created -/

/-- **`set` of a `Spring` that the evaluation of a derived has created does not throw** (lib.motion.unsafe-mutation): the function of the derived `d`
    reaches a call of the constructor, the constructor returns the object `bornS s1`, and at any later point of the function `set` completes
    normally, for every value and options, and has done what it does outside a derived. -/
theorem spring_set_inner {v0 v : Val} {o0 o : Pkg21StdlibMotion07.Arg} {f : SRef → Prog MV} {w : SpringSt} {l : Nat} {u : Bool} {s1 : St MV}
    {k : MV → Prog MV} (h : Inv st) (hw : Pkg21StdlibMotion07.construct (toS v0) o0 = some w)
    (h1 : Arrives cfg n (st.ders d).fn (beginD d st) (l + 6) (newSpring v0 o0 f) s1)
    (h2 : Arrives cfg l (f (bornS s1)) (afterS v0 w s1) (m + 13) ((springSet H u (bornS s1) v o).bind k) st')
    (ht : H.clock < st'.ns) (hn : NoInspect st') :
    ∃ s, go cfg (m + 13) (.exec (springSet H u (bornS s1) v o)) st' = (s, .ok (.val undef)) ∧ SpringSetDone H (bornS s1) v o st' s := by
  obtain ⟨a, ok, _, _, _, _, _, _, _, _, _, _, by', _⟩ := newSpring_run (n := l) (f := f) (st := s1) hw
  have a2 := h2
  have hall := (h1.trans a).trans a2
  obtain ⟨G, rest', g1, g2, _⟩ := arrive_run rfl h1 (beginD_inv h)
  have B := (by' G rest' g1).later a2.steps
  rw [g2] at B
  obtain ⟨s, r1, r2, _⟩ := springSet_run m (H := H) (u := u) (v := v) (o := o) (ok.of (steps_ns a2.steps)) ht hn (own_check h hall B.tgt)
    (own_check h hall B.cur) (own_check h hall B.priv)
  exact ⟨s, r1, r2⟩

/-- **`set` of a `Tween` that the evaluation of a derived has created does not throw** (lib.motion.unsafe-mutation). -/
theorem tween_set_inner {v0 v : Val} {o0 o : Pkg21StdlibMotion09.Props} {f : TRef → Prog MV} {l : Nat} {u : Bool} {s1 : St MV}
    {k : MV → Prog MV} (h : Inv st)
    (h1 : Arrives cfg n (st.ders d).fn (beginD d st) (l + 3) (newTween v0 o0 f) s1)
    (h2 : Arrives cfg l (f (bornT s1)) (afterT v0 o0 s1) (m + 13) ((tweenSet H u (bornT s1) v o).bind k) st')
    (ht : H.clock < st'.ns) (hn : NoInspect st') :
    ∃ s, go cfg (m + 13) (.exec (tweenSet H u (bornT s1) v o)) st' = (s, .ok (.val undef)) ∧ TweenSetDone H (bornT s1) v o st' s := by
  obtain ⟨a, ok, _, _, _, _, _, _, _, by', _⟩ := newTween_run (n := l) (v := v0) (o := o0) (f := f) (st := s1)
  have a2 := h2
  have hall := (h1.trans a).trans a2
  obtain ⟨G, rest', g1, g2, _⟩ := arrive_run rfl h1 (beginD_inv h)
  have B := (by' G rest' g1).later a2.steps
  rw [g2] at B
  obtain ⟨s, r1, r2, _⟩ := tweenSet_run m (H := H) (u := u) (v := v) (o := o) (ok.of (steps_ns a2.steps)) ht hn (own_check h hall B.tgt)
    (own_check h hall B.cur) (own_check h hall B.priv)
  exact ⟨s, r1, r2⟩

/-! ### Effects and event handlers -/

/-- **The restriction is about deriveds**: `set` of any `Spring` completes normally in code outside every reaction, for example in an event handler or in the
    callback of a frame task. (sec-checkmutation) -/
theorem spring_set_outside (n : Nat) {S : SRef} {u : Bool} {v : Val} {o : Pkg21StdlibMotion07.Arg} (hr : st.runs = []) (hS : S.Ok st) (ht : H.clock < st.ns)
    (hn : NoInspect st) : ∃ s, go cfg (n + 13) (.exec (springSet H u S v o)) st = (s, .ok (.val undef)) ∧ SpringSetDone H S v o st s := by
  have c : ∀ u i, checkMutation u i st = none := fun u i => by unfold checkMutation; rw [hr]
  obtain ⟨s, r1, r2, _⟩ := springSet_run n (H := H) (u := u) (v := v) (o := o) hS ht hn (c _ _) (c _ _) (c _ _)
  exact ⟨s, r1, r2⟩

/-- The same for a `Tween`. (sec-checkmutation) -/
theorem tween_set_outside (n : Nat) {T : TRef} {u : Bool} {v : Val} {o : Pkg21StdlibMotion09.Props} (hr : st.runs = []) (hT : T.Ok st) (ht : H.clock < st.ns)
    (hn : NoInspect st) : ∃ s, go cfg (n + 13) (.exec (tweenSet H u T v o)) st = (s, .ok (.val undef)) ∧ TweenSetDone H T v o st s := by
  have c : ∀ u i, checkMutation u i st = none := fun u i => by unfold checkMutation; rw [hr]
  obtain ⟨s, r1, r2, _⟩ := tweenSet_run n (H := H) (u := u) (v := v) (o := o) hT ht hn (c _ _) (c _ _) (c _ _)
  exact ⟨s, r1, r2⟩

end Pkg21StdlibMotion12
end SvelteStdlib
