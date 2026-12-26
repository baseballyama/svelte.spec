/-
  Annex D.1, package 07-reactivity-08: where a recorded dependency comes from. The machine is that of
  `Pkg05DerivedEffects07Machine.lean`: programs that call functions, `untrack`, `$effect.root`, components, teardown
  functions, event handlers, timers and microtasks, with one list of recorded reads.

  `J es st st'` relates the states before and after any operation (`go_j`): the log grows by `es`, and whatever the
  operation adds to the recorded reads, or to the [[Deps]] of a derived or an effect, was read *directly* in the
  function of that run (`ReadAt`, `ReadIn`), and not in an execution inside it: `untrack`, a teardown function, the
  function of another effect or derived, a flush, a callback.

  Clause references: sec-get, sec-adddependency, sec-commitdependencies, sec-updatereaction, sec-untrack,
  sec-runteardown.
-/
import SvelteReactivity.Pkg05DerivedEffects07Rerun

namespace SvelteReactivity.Pkg07Reactivity08

open SvelteReactivity.Pkg05DerivedEffects07

/-- The signals of the machine of `Pkg05DerivedEffects07Machine.lean` (sec-reactivity-signals). -/
abbrev Sig := Pkg05DerivedEffects07.Sig

/-- Its programs: the code of a function (sec-notational-conventions). -/
abbrev Prog := Pkg05DerivedEffects07.Prog

/-- `s` is read directly in the execution whose events are `es`: every execution that started before the read has
  ended (sec-adddependency). -/
def ReadAt (es : List Ev) (s : Sig) : Prop := ∃ a b, es = a ++ .read s :: b ∧ Closed a

/-- `s` is read directly in a run of the function that `f` describes (`Fr.derived d` or `Fr.effect e`). -/
def ReadIn (f : Nat → Fr) (es : List Ev) (s : Sig) : Prop :=
  ∃ a r c l b, es = a ++ .enter (f r) c :: l ++ .read s :: b ∧ Closed l

theorem closed_append {a b : List Ev} (ha : Closed a) (hb : Closed b) : Closed (a ++ b) := by
  induction hb with
  | nil => simpa using ha
  | ev _ he ih => rw [← List.append_assoc]; exact ih.ev he
  | exec _ h' ih _ => rw [← List.append_assoc]; exact ih.exec h'

theorem ReadAt.left {a : List Ev} {s : Sig} (h : ReadAt a s) (b : List Ev) : ReadAt (a ++ b) s := by
  obtain ⟨x, y, h1, h2⟩ := h; exact ⟨x, y ++ b, by rw [h1]; simp, h2⟩
theorem ReadAt.right {a b : List Ev} {s : Sig} (ha : Closed a) (h : ReadAt b s) : ReadAt (a ++ b) s := by
  obtain ⟨x, y, h1, h2⟩ := h; exact ⟨a ++ x, y, by rw [h1]; simp, closed_append ha h2⟩
theorem ReadIn.left {f : Nat → Fr} {a : List Ev} {s : Sig} (h : ReadIn f a s) (b : List Ev) : ReadIn f (a ++ b) s := by
  obtain ⟨x, r, c, l, y, h1, h2⟩ := h; exact ⟨x, r, c, l, y ++ b, by rw [h1]; simp, h2⟩
theorem ReadIn.right {f : Nat → Fr} {b : List Ev} {s : Sig} (h : ReadIn f b s) (a : List Ev) : ReadIn f (a ++ b) s := by
  obtain ⟨x, r, c, l, y, h1, h2⟩ := h; exact ⟨a ++ x, r, c, l, y, by rw [h1]; simp, h2⟩

/-- A read directly in an execution is a read in the run whose function that execution is. -/
theorem ReadAt.enter {f : Nat → Fr} {es : List Ev} {s : Sig} (h : ReadAt es s) (r : Nat) (c : Call) (b : List Ev) :
    ReadIn f (.enter (f r) c :: es ++ b) s := by
  obtain ⟨x, y, h1, h2⟩ := h; exact ⟨[], r, c, x, y ++ b, by rw [h1]; simp, h2⟩

/-- From before an operation to after it, with the events `es`. -/
structure J (es : List Ev) (st st' : St) : Prop where
  log : st'.log = st.log ++ es
  closed : Closed es
  acc : ∀ p ∈ st'.acc, p ∈ st.acc ∨ ReadAt es p.sig
  der : ∀ d, ∀ p ∈ (st'.ders d).deps, p ∈ (st.ders d).deps ∨ ReadIn (.derived d) es p.sig
  eff : ∀ e, ∀ p ∈ (st'.effs e).deps, p ∈ (st.effs e).deps ∨ ReadIn (.effect e) es p.sig

theorem J.trans {x y : List Ev} {a b c : St} (h : J x a b) (h' : J y b c) : J (x ++ y) a c := by
  refine ⟨by rw [h'.log, h.log, List.append_assoc], closed_append h.closed h'.closed, fun p hp => ?_, fun d p hp => ?_,
    fun e p hp => ?_⟩
  · rcases h'.acc p hp with hp | hp
    · rcases h.acc p hp with hp | hp
      · exact .inl hp
      · exact .inr (hp.left _)
    · exact .inr (hp.right h.closed)
  · rcases h'.der d p hp with hp | hp
    · rcases h.der d p hp with hp | hp
      · exact .inl hp
      · exact .inr (hp.left _)
    · exact .inr (hp.right _)
  · rcases h'.eff e p hp with hp | hp
    · rcases h.eff e p hp with hp | hp
      · exact .inl hp
      · exact .inr (hp.left _)
    · exact .inr (hp.right _)

/-- The same without naming the events. -/
def JE (st st' : St) : Prop := ∃ es, J es st st'

theorem JE.trans {a b c : St} (h : JE a b) (h' : JE b c) : JE a c := by
  obtain ⟨x, h⟩ := h; obtain ⟨y, h'⟩ := h'; exact ⟨_, h.trans h'⟩

/-- A change that records nothing. -/
theorem JE.quiet {st st' : St} (es : List Ev) (h : st'.log = st.log ++ es) (hc : Closed es) (h1 : st'.acc = st.acc)
    (h2 : ∀ d, ∀ p ∈ (st'.ders d).deps, p ∈ (st.ders d).deps) (h3 : ∀ e, ∀ p ∈ (st'.effs e).deps, p ∈ (st.effs e).deps) :
    JE st st' :=
  ⟨es, h, hc, fun _ hp => .inl (h1 ▸ hp), fun d p hp => .inl (h2 d p hp), fun e p hp => .inl (h3 e p hp)⟩

/-- A change that the log does not show. -/
theorem JE.same {st st' : St} (h : st'.log = st.log) (h1 : st'.acc = st.acc) (h2 : st'.ders = st.ders)
    (h3 : ∀ e, ∀ p ∈ (st'.effs e).deps, p ∈ (st.effs e).deps) : JE st st' :=
  .quiet [] (by rw [h, List.append_nil]) .nil h1 (fun _ _ hp => h2 ▸ hp) h3

theorem closed_one {ev : Ev} (h : ev.flat = true) : Closed [ev] := Closed.nil.ev h

/-- One event. -/
theorem JE.one {st st' : St} (ev : Ev) (h : st'.log = st.log ++ [ev]) (hf : ev.flat = true) (h1 : st'.acc = st.acc)
    (h2 : st'.ders = st.ders) (h3 : ∀ e, ∀ p ∈ (st'.effs e).deps, p ∈ (st.effs e).deps) : JE st st' :=
  .quiet [ev] h (closed_one hf) h1 (fun _ _ hp => h2 ▸ hp) h3

theorem JE.refl (st : St) : JE st st := .same rfl rfl rfl (fun _ _ h => h)

theorem JE.emit (st : St) (ev : Ev) (hf : ev.flat = true) : JE st (st.emit ev) :=
  .one ev rfl hf rfl rfl (fun _ _ h => h)

theorem deps_setE {st : St} {e : Nat} {r : ER} (h : ∀ p ∈ r.deps, p ∈ (st.effs e).deps) :
    ∀ x, ∀ p ∈ ((st.setE e r).effs x).deps, p ∈ (st.effs x).deps := by
  intro x p hp
  simp only [St.setE, upd] at hp
  split at hp
  · next hh => subst hh; exact h p hp
  · exact hp

theorem j_note (c : Ctx) (s : Sig) (st : St) : JE st (note c s st) := by
  refine ⟨[.read s], rfl, closed_one rfl, fun p hp => ?_, fun _ _ h => .inl h, fun _ _ h => .inl h⟩
  have hp : p ∈ (if records c s st then st.acc ++ [⟨s, st.ver s⟩] else st.acc) := hp
  split at hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact .inl hp
    · rw [List.mem_singleton.mp hp]; exact .inr ⟨[], [], rfl, .nil⟩
  · exact .inl hp

theorem j_newDer (c : Ctx) (fn : Val) (st : St) : JE st (newDer c fn st) := by
  refine .quiet [.made (.der st.nd)] rfl (closed_one rfl) rfl (fun d p hp => ?_) (fun _ _ h => h)
  have hp : p ∈ ((upd st.ders st.nd { fn := fn, owner := c.ae }) d).deps := hp
  simp only [upd] at hp
  split at hp
  · cases hp
  · exact hp

theorem j_newEff (c : Ctx) (kind : EKind) (fn : Val) (st : St) : JE st (newEff c kind fn st) := by
  have h1 : JE st (addEff c kind fn st) := by
    refine .one (.madeE st.ne kind) rfl rfl rfl rfl (fun e p hp => ?_)
    have hp : p ∈ ((upd st.effs st.ne (newER c kind fn st)) e).deps := hp
    simp only [upd] at hp
    split at hp
    · cases hp
    · exact hp
  have h2 : JE (addEff c kind fn st) (addKid c.ae st.ne (addEff c kind fn st)) := by
    unfold addKid
    split
    · exact .same rfl rfl rfl (deps_setE (fun _ h => h))
    · exact .refl _
  have h3 := h1.trans h2
  unfold newEff
  split
  · exact h3.trans (.same rfl rfl rfl (fun _ _ h => h))
  · exact h3

theorem j_startWork (c : Ctx) (st : St) : JE st (startWork c st) := by
  have h : JE st ({ st with nw := st.nw + 1 }.emit (.work st.nw)) := .one _ rfl rfl rfl rfl (fun _ _ h => h)
  unfold startWork
  split
  · exact h.trans (.one (.wrote _) rfl rfl rfl rfl (fun _ _ h => h))
  · exact h

theorem j_endWork (w : Nat) (st : St) : JE st (endWork w st) := by
  unfold endWork
  split
  · next w b _ =>
    exact .quiet [.done w b, .wrote (.cnt b)] (by simp [St.emit, bump]) ((closed_one rfl).ev (l := [.done w b]) rfl) rfl
      (fun _ _ h => h) (fun _ _ h => h)
  · exact .refl _

/-- An execution inside: `st1` is the state in which it starts, `st2` that in which its code ends, `st'` the state after it.
  The reads recorded before it are restored; the reads that it recorded may be stored as dependencies by `hd` and `he`. -/
theorem JE.exec {st st1 st2 st' : St} {f : Fr} {c : Call} {x : Ended} (h : JE st1 st2)
    (h1 : st1.log = st.log ++ [.enter f c]) (h2 : st'.log = st2.log ++ [.leave x]) (ha : st'.acc = st.acc)
    (hd0 : ∀ d, ∀ p ∈ (st1.ders d).deps, p ∈ (st.ders d).deps) (he0 : ∀ e, ∀ p ∈ (st1.effs e).deps, p ∈ (st.effs e).deps)
    (hd : ∀ d, ∀ p ∈ (st'.ders d).deps, p ∈ (st2.ders d).deps ∨ (st1.acc = [] ∧ (∃ r, f = .derived d r) ∧ p ∈ st2.acc))
    (he : ∀ e, ∀ p ∈ (st'.effs e).deps, p ∈ (st2.effs e).deps ∨ (st1.acc = [] ∧ (∃ r, f = .effect e r) ∧ p ∈ st2.acc)) :
    JE st st' := by
  obtain ⟨es, h⟩ := h
  have key : ∀ p ∈ st2.acc, st1.acc = [] → ReadAt es p.sig := fun p hp h0 => by
    rcases h.acc p hp with h3 | h3
    · rw [h0] at h3; cases h3
    · exact h3
  have hin : ∀ {g : Nat → Fr} {s : Sig}, ReadIn g es s → ReadIn g ([] ++ (.enter f c :: es ++ [.leave x])) s :=
    fun h3 => by
      have := (h3.right [.enter f c]).left [.leave x]
      simpa using this
  refine ⟨[] ++ (.enter f c :: es ++ [.leave x]), by rw [h2, h.log, h1]; simp, Closed.nil.exec h.closed,
    fun p hp => .inl (ha ▸ hp), fun d p hp => ?_, fun e p hp => ?_⟩
  · rcases hd d p hp with h3 | ⟨h0, ⟨r, rfl⟩, h3⟩
    · rcases h.der d p h3 with h4 | h4
      · exact .inl (hd0 d p h4)
      · exact .inr (hin h4)
    · exact .inr ((key p h3 h0).enter (f := .derived d) r c [.leave x])
  · rcases he e p hp with h3 | ⟨h0, ⟨r, rfl⟩, h3⟩
    · rcases h.eff e p h3 with h4 | h4
      · exact .inl (he0 e p h4)
      · exact .inr (hin h4)
    · exact .inr ((key p h3 h0).enter (f := .effect e) r c [.leave x])

section
variable {rec : Task → St → Res} (ih : ∀ t st, JE st (rec t st).1)
include ih

omit ih in
theorem j_then {st : St} {r : Res} (h : JE st r.1) {f : Out → St → Res} (hf : ∀ o s, JE s (f o s).1) :
    JE st (andThen r f).1 := by
  rcases r with ⟨s, x | o⟩
  · exact h
  · exact h.trans (hf o s)

theorem evalD_j (c : Ctx) (d : Nat) (st : St) : JE st (evalD rec c d st).1 := by
  unfold evalD
  have h := ih (.exec (ctxD c (st.ders d).owner st.nr) (bodyOf (st.ders d).fn .plain)) (beginD d st)
  refine JE.trans (h.exec (st' := endD d st.acc _ _) (f := .derived d st.nr) (c := .plain) rfl rfl rfl
    (fun _ _ h => h) (fun _ _ h => h) (fun k p hp => ?_) (fun _ _ h => .inl h)) (.same rfl rfl rfl (fun _ _ h => h))
  simp only [endD, St.emit, upd] at hp
  split at hp
  · next hh => subst hh; exact .inr ⟨rfl, ⟨_, rfl⟩, hp⟩
  · exact .inl hp

theorem runF_j (c : Ctx) (e : Nat) (st : St) : JE st (body rec (.runF c e) st).1 := by
  have h := ih (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st)
  have h1 : JE st (endE e st.acc (st.effs e).running
      (rec (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st)).2
      (rec (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st)).1) := by
    refine h.exec (f := .effect e st.nr) (c := .plain) rfl rfl rfl (fun _ _ h => h) (fun x p hp => ?_)
      (fun _ _ h => .inl h) (fun x p hp => ?_)
    · simp only [beginE, St.emit, upd] at hp
      split at hp
      · next hh => subst hh; exact hp
      · exact hp
    · simp only [endE, St.emit, St.setE, upd] at hp
      split at hp
      · next hh =>
        subst hh
        split at hp
        · exact .inl hp
        · exact .inr ⟨rfl, ⟨_, rfl⟩, hp⟩
      · exact .inl hp
  simp only [body]
  split
  · exact h1
  · split
    · exact h1.trans (ih _ _)
    · exact h1

theorem exec_j (hq : ∀ c p st, c.tracks = false → (rec (.exec c p) st).1.acc = st.acc) (c : Ctx) (p : Prog) (st : St) : JE st (body rec (.exec c p) st).1 := by
  cases p with
  | ret v => exact .refl _
  | throw x => exact .refl _
  | say p next => exact (JE.emit st (.say p) rfl).trans (ih _ _)
  | read s k => exact (ih (.get c s) st).trans (ih _ _)
  | write i v k =>
    simp only [body]
    split
    · split
      · split
        · exact ih _ _
        · exact (JE.one (st := st) (st' := setSrc i v st) (.wrote (.src i)) rfl rfl rfl rfl (fun _ _ h => h)).trans (ih _ _)
      · exact ih _ _
    · exact ih _ _
  | mkSrc v k =>
    exact (JE.one (st := st) (st' := newSrc c v st) (.made (.src st.ns)) rfl rfl rfl rfl (fun _ _ h => h)).trans (ih _ _)
  | mkDer fn k => exact (j_newDer c fn st).trans (ih _ _)
  | mkEff kind fn k => exact (ih (.mk c kind fn) st).trans (ih _ _)
  | stop e k =>
    simp only [body]
    split
    · exact (ih (.destroy c e) st).trans (ih _ _)
    · exact ih _ _
  | tracking k => exact (JE.emit st (.tracked c.tracks) rfl).trans (ih _ _)
  | pending k =>
    simp only [body]
    split
    · split
      · exact (JE.emit st (.pend (some 0)) rfl).trans (ih _ _)
      · exact (JE.emit st (.pend none) rfl).trans (ih _ _)
    · split
      · exact (JE.emit st (.pend (some 0)) rfl).trans (ih _ _)
      · next b _ =>
        exact ((j_note c (.cnt b) st).trans (JE.emit _ (.pend (some (st.cval b))) rfl)).trans (ih _ _)
  | call u f cl k =>
    simp only [body]
    split
    · have h := ih (.exec (ctxU c) (bodyOf f cl)) (st.emit (.enter .untrack cl))
      refine JE.trans (h.exec (st := st) (st' := St.emit _ _) (f := .untrack) (c := cl) rfl rfl
        (hq (ctxU c) _ _ (by simp [Ctx.tracks, ctxU])) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => .inl h)
        (fun _ _ h => .inl h)) (ih _ _)
    · exact (ih _ st).trans (ih _ _)
  | await k => exact .same rfl rfl rfl (fun _ _ h => h)
  | micro f k => exact (JE.same (st := st) (st' := { st with jobs := st.jobs ++ [.call f] }) rfl rfl rfl (fun _ _ h => h)).trans (ih _ _)
  | on f k => exact (JE.same (st := st) (st' := { st with cbs := st.cbs ++ [f] }) rfl rfl rfl (fun _ _ h => h)).trans (ih _ _)
  | start k => exact (j_startWork c st).trans (ih _ _)
  | flushSync k => exact (ih (.flush true) st).trans (ih _ _)

/-- Every operation, if the operations that it performs satisfy `JE`, code outside a reaction records nothing (`hq`) and
  a flush keeps the recorded reads (`hl`). -/
theorem body_j (hq : ∀ c p st, c.tracks = false → (rec (.exec c p) st).1.acc = st.acc)
    (hl : ∀ st, (rec .loop st).1.acc = st.acc) (t : Task) (st : St) : JE st (body rec t st).1 := by
  cases t with
  | exec c p => exact exec_j ih hq c p st
  | get c s =>
    cases s with
    | src i =>
      simp only [body]; split
      · exact j_note c _ st
      · exact .refl _
    | der d => exact (ih (.update c d) st).trans (j_note c _ _)
    | cnt _ => exact .refl _
  | update c d =>
    simp only [body]
    split
    · exact .same rfl rfl rfl (fun _ _ h => h)
    · split
      · exact .same rfl rfl rfl (fun _ _ h => h)
      · have h0 : JE st (push d st) := .same rfl rfl rfl (fun _ _ h => h)
        have hr : JE st (if (st.ders d).val.isNone then (push d st, .ok (.dirty true))
            else rec (.check c (st.ders d).deps) (push d st) : Res).1 := by
          split
          · exact h0
          · exact h0.trans (ih _ _)
        generalize (if (st.ders d).val.isNone then (push d st, .ok (.dirty true))
            else rec (.check c (st.ders d).deps) (push d st) : Res) = r at hr ⊢
        split
        · exact hr.trans (.same rfl rfl rfl (fun _ _ h => h))
        · exact hr.trans (evalD_j ih c d _)
        · exact hr.trans (.same rfl rfl rfl (fun _ _ h => h))
  | check c ps =>
    cases ps with
    | nil => exact .refl _
    | cons p ps =>
      simp only [body]
      split
      · next k _ =>
        refine j_then (ih (.update c k) st) (fun _ s => ?_)
        split
        · exact ih _ _
        · exact .refl _
      · split
        · exact ih _ _
        · exact .refl _
  | runE c e =>
    simp only [body]
    have h0 : JE st (clearKids e st) := .same rfl rfl rfl (deps_setE (fun _ h => h))
    refine j_then (h0.trans (ih _ _)) (fun _ s => ?_)
    refine j_then (ih _ _) (fun _ s => ?_)
    split
    · exact .refl _
    · exact ih _ _
  | runF c e => exact runF_j ih c e st
  | mk c kind fn =>
    simp only [body]
    split
    · exact .refl _
    · split
      · exact .refl _
      · split
        · exact j_newEff c kind fn st
        · have h1 := (j_newEff c kind fn st).trans (ih (.runF c st.ne) _)
          split
          · exact h1
          · exact j_then (h1.trans (ih _ _)) (fun _ _ => .refl _)
  | destroy c e =>
    simp only [body]
    split
    · exact .refl _
    · have h0 : JE st (kill e st) := .same rfl rfl rfl (deps_setE nofun)
      exact j_then (h0.trans (ih _ _)) (fun _ _ => ih _ _)
  | destroyL c es =>
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [body]
      split
      · exact ih _ _
      · exact j_then (ih _ _) (fun _ _ => ih _ _)
  | tear c e =>
    simp only [body]
    split
    · exact .refl _
    · next f _ =>
      have h := ih (.exec (ctxT c) (f .teardown)) (beginT e c.ae st)
      exact h.exec (st := st) (st' := St.emit _ _) (f := .teardown e c.ae) (c := .teardown) rfl rfl (hq (ctxT c) _ _ rfl)
        (fun _ _ h => h) (deps_setE (st := st) (r := { st.effs e with td := none }) (fun _ h => h)) (fun _ _ h => .inl h)
        (fun _ _ h => .inl h)
  | visit u es =>
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [body]
      split
      · exact ih _ _
      · split
        · exact j_then (ih _ _) (fun _ _ => ih _ _)
        · refine j_then (ih _ _) (fun o s => ?_)
          split
          · exact j_then (ih _ _) (fun _ _ => ih _ _)
          · exact ih _ _
  | loop =>
    simp only [body]
    refine j_then (ih _ _) (fun _ s => j_then (ih _ _) (fun _ s => ?_))
    split
    · exact .refl _
    · exact ih _ _
  | flush sync =>
    simp only [body]
    have h := ih .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))
    have h1 : ∀ st' : St, st'.log = (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.log ++ [.leave (endOf (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).2)] →
        st'.acc = (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.acc →
        st'.ders = (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.ders →
        st'.effs = (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.effs → JE st st' := by
      intro st' e1 e2 e3 e4
      exact h.exec (st := st) (f := .flush sync) (c := .plain) rfl e1 (e2.trans (hl _))
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => .inl (e3 ▸ h)) (fun _ _ h => .inl (e4 ▸ h))
    split
    · exact h1 _ rfl rfl rfl rfl
    · exact h1 _ rfl rfl rfl rfl

end

/-- Every operation of the machine, with any amount of host resources: what it adds to the recorded reads and to the
  [[Deps]] of deriveds and effects was read directly in the function of the run. -/
theorem go_j : ∀ (n : Nat) (t : Task) (st : St), JE st (go n t st).1
  | 0, _, _ => .same rfl rfl rfl (fun _ _ h => h)
  | n + 1, t, st => body_j (go_j n) (fun c p st ht => (go_live n (.exec c p) st).2.2 ht)
      (fun st => (go_live n .loop st).2.1) t st

theorem hostCall_j (n : Nat) (p : Prog) (st : St) : JE st (hostCall n p st) := by
  have h := go_j n (.exec .top p) (st.emit (.enter .callback .plain))
  exact JE.trans (h.exec (st := st) (st' := St.emit _ (.leave _)) (f := .callback) (c := .plain) rfl rfl
    ((go_live n (.exec .top p) _).2.2 rfl) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ _ h => .inl h))
    (JE.emit _ (.out _) rfl)

/-- Every operation of the host. -/
theorem step_j (n : Nat) (o : Op) (st : St) : JE st (step n o st) := by
  cases o with
  | run p => exact hostCall_j n p st
  | fire i =>
    simp only [step]; split
    · exact hostCall_j n _ st
    · exact .refl _
  | settle w => exact j_endWork w st
  | job =>
    simp only [step]; split
    · exact .refl _
    · next js _ =>
      have h0 : JE st { st with jobs := js, armed := false } := .same rfl rfl rfl (fun _ _ h => h)
      exact (h0.trans (go_j n _ _)).trans (JE.emit _ (.out _) rfl)
    · next f js _ =>
      have h0 : JE st { st with jobs := js } := .same rfl rfl rfl (fun _ _ h => h)
      exact h0.trans (hostCall_j n _ _)

/-- From the initial state to any reachable state. -/
theorem reach_j {n : Nat} {st : St} (h : Reach n st) : JE init st :=
  reach_ind (P := JE init) (.refl _) (fun o st h => h.trans (step_j n o st)) h

end SvelteReactivity.Pkg07Reactivity08
