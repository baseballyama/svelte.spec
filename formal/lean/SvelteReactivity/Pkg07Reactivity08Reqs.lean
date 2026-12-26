/-
  Annex D.1, package 07-reactivity-08: the requirements reactivity.get.no-reaction, untrack.reads, untrack.returns,
  untrack.nested, untrack.throws and untrack.inv.untracked, for every program, every history of host operations and every
  amount of host resources of the machine of `Pkg05DerivedEffects07Machine.lean`; and `untrack` on the machine whose
  memory has the variable Untracking (`StateExt.untrack`), for functions with any result.

  Clause references: sec-get, sec-adddependency, sec-untrack, sec-reactivity-agent-state, sec-updatederived,
  sec-reactivity-invariants, sec-markreactions.
-/
import SvelteReactivity.Pkg07Reactivity08Frame
import SvelteReactivity.StateExtMore

namespace SvelteReactivity.Pkg07Reactivity08

open SvelteReactivity.Pkg05DerivedEffects07

abbrev St := Pkg05DerivedEffects07.St

/-! ### Reads and the execution in which they are made -/

/-- After the events `l`, the innermost execution is the one of `f` that started after `l1`: everything that started since
  has ended (sec-reactivity-agent-state). -/
def Inner (l l1 : List Ev) (f : Fr) : Prop := ∃ c a, l = l1 ++ .enter f c :: a ∧ Closed a

/-- There is one innermost execution. -/
theorem inner_unique {l l1 l2 : List Ev} {f g : Fr} (h : Inner l l1 f) (h' : Inner l l2 g) : f = g := by
  obtain ⟨c, a, h1, h2⟩ := h
  obtain ⟨c', a', h3, h4⟩ := h'
  obtain ⟨ds, h5⟩ := closed_cur (l1 := l1) f c h2
  obtain ⟨ds', h6⟩ := closed_cur (l1 := l2) g c' h4
  rw [← h1] at h5
  rw [← h3] at h6
  have := congrArg Fm.fr (h5.symm.trans h6)
  simpa [frame_fr] using this

theorem inner_tracking {l l1 : List Ev} {f : Fr} (h : Inner l l1 f) : (view l).tracking = f.isReaction (view l1).kind := by
  obtain ⟨c, a, h1, h2⟩ := h
  obtain ⟨ds, h5⟩ := closed_cur (l1 := l1) f c h2
  rw [← h1] at h5
  rw [← frame_tracking]; simp only [View.tracking, h5]

/-- A read in an execution that is not the function of a reaction leaves no trace in the view of the log: what every run
  in progress has recorded, and the dependencies of every effect, are as if it had not been made. -/
theorem read_invisible {l l1 : List Ev} {f : Fr} (h : Inner l l1 f) (hf : f.isReaction (view l1).kind = false) (s : Sig) (b : List Ev) :
    view (l ++ .read s :: b) = view (l ++ b) := by
  have h1 : view (l ++ [.read s]) = view l := by
    rw [view_snoc]; simp only [vstep, inner_tracking h, hf]; rfl
  have h2 : l ++ .read s :: b = (l ++ [.read s]) ++ b := by simp
  rw [h2, view_append, h1, ← view_append]

/-- **What a dependency is** (reactivity.get.no-reaction, untrack.reads, untrack.inv.untracked). In every reachable state,
  each dependency of an effect that is not destroyed was read when the innermost execution was the function of that
  effect, which is `$effect`, `$effect.pre` or a template expression; and each dependency of a derived was read when the
  innermost execution was the function of that derived. So no other read makes a dependency: not one in a callback (an
  event handler, a timer, a promise reaction, the code after an `await`, the top level of a module), in the function of a
  branch (the script of a component, the content of a block), a boundary or a root, in a teardown function, or in the
  function passed to `untrack`, also when a reaction is running around it (`inner_unique`). -/
theorem dependency_origin {n : Nat} {st : St} (h : Pkg05DerivedEffects07.Reach n st) :
    (∀ e, (st.effs e).dead = false → ∀ p ∈ (st.effs e).deps, ∃ l b l1 r, st.log = l ++ .read p.sig :: b ∧
      Inner l l1 (.effect e r) ∧ ((view l1).kind e).reactive = true) ∧
    (∀ d, ∀ p ∈ (st.ders d).deps, ∃ l b l1 r, st.log = l ++ .read p.sig :: b ∧ Inner l l1 (.derived d r)) := by
  constructor
  · intro e hd p hp
    rcases deps_sync h hd with ⟨h1, -⟩ | ⟨l1, r, c, l2, x, l3, h1, -, -, h4⟩
    · rw [h1] at hp; cases hp
    · obtain ⟨hk, a, b, h5, h6, -, -⟩ := (h4 p.sig p.rd.2).mp (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact ⟨l1 ++ .enter (.effect e r) c :: a, b ++ .leave x :: l3, l1, r, by rw [h1, h5]; simp, ⟨c, a, rfl, h6⟩, hk⟩
  · intro d p hp
    obtain ⟨es, h1⟩ := reach_j h
    rcases h1.der d p hp with h2 | ⟨a, r, c, l, b, h2, h3⟩
    · cases h2
    · exact ⟨a ++ .enter (.derived d r) c :: l, b, a, r, by rw [h1.log, h2]; simp [Pkg05DerivedEffects07.init], ⟨c, l, rfl, h3⟩⟩

/-- **A read outside the function of a reaction records nothing** (reactivity.get.no-reaction; with `f = .untrack`:
  untrack.reads). `f` is the innermost execution at the read. In every state that is reached later, the dependencies of
  every effect are those of the log without the read, and no dependency of a derived comes from it. -/
theorem no_reaction {n : Nat} {st : St} (h : Pkg05DerivedEffects07.Reach n st) {l l1 b : List Ev} {f : Fr} {s : Sig}
    (hl : st.log = l ++ .read s :: b) (hi : Inner l l1 f) (hf : f.isReaction (view l1).kind = false) :
    (∀ e, (st.effs e).dead = false → (st.effs e).deps.map Dp.rd = (view (l ++ b)).last e) ∧
    (∀ d, ∀ p ∈ (st.ders d).deps, ∃ l' b' l1' r, st.log = l' ++ .read p.sig :: b' ∧ l' ≠ l ∧ Inner l' l1' (.derived d r)) := by
  constructor
  · intro e hd
    rw [← read_invisible hi hf s b, ← hl]
    exact ((reach_inv h).1.last e hd).symm
  · intro d p hp
    obtain ⟨l', b', l1', r, h1, h2⟩ := (dependency_origin h).2 d p hp
    refine ⟨l', b', l1', r, h1, fun hh => ?_, h2⟩
    subst hh
    rw [inner_unique hi h2] at hf; cases hf

/-- The executions that are no function of a reaction (reactivity.get.no-reaction): callbacks, flushes, teardown functions,
  the functions of roots, branches and boundaries, and the function passed to `untrack`. -/
theorem not_reaction_iff (kind : Nat → EKind) (f : Fr) : f.isReaction kind = false ↔
    f = .callback ∨ (∃ b, f = .flush b) ∨ (∃ e a, f = .teardown e a) ∨ f = .untrack ∨
    ∃ e r, f = .effect e r ∧ (kind e = .root ∨ kind e = .branch ∨ kind e = .boundary) := by
  cases f with
  | effect e r => cases h : kind e <;> simp [Fr.isReaction, h, EKind.reactive]
  | _ => simp [Fr.isReaction]

/-- The same for the machine: code whose agent state has no active reaction, or Untracking, leaves the reads recorded by
  the runs in progress as they are, whatever it does and whatever functions it calls (sec-get, step 1). -/
theorem untracked_records_nothing (n : Nat) (c : Ctx) (p : Prog) (st : St) (h : c.tracks = false) :
    (go n (.exec c p) st).1.acc = st.acc := (go_live n (.exec c p) st).2.2 h

/-- The agent states without an active reaction: what the host calls; the functions of roots, branches and boundaries;
  teardown functions, whatever the caller is. In them, and in the function passed to `untrack`, no read is tracked. -/
theorem untracked_places (c : Ctx) (e r : Nat) : Ctx.top.tracks = false ∧ (ctxT c).tracks = false ∧ (ctxU c).tracks = false ∧
    ∀ kind, kind.reactive = false → (ctxE c e kind r).tracks = false :=
  ⟨rfl, rfl, by simp [Ctx.tracks, ctxU], fun kind h => by simp [Ctx.tracks, ctxE, h]⟩

/-! ### Reads of deriveds outside reactions -/

/-- **An untracked read of a derived** (untrack.reads, untrack.inv.untracked): unless a flush threw or the read ended with an
  error of the runtime meanwhile (`bad`), the read gives the value (or the error) of the last evaluation of the derived, records
  nothing, and evaluates nothing if the derived was up to date. If moreover nothing was written meanwhile (`Calm`), the
  derived is up to date after the read, so it was evaluated if that was needed: nothing that its last evaluation read, directly or
  through deriveds, has changed since. -/
theorem untracked_derived (n : Nat) (c : Ctx) (d : Nat) (st : St) (h : c.tracks = false)
    (hb : (go n (.get c (.der d)) st).1.bad = false) :
    (go n (.get c (.der d)) st).2 = readVal ((go n (.get c (.der d)) st).1.ders d) ∧
    (go n (.get c (.der d)) st).1.acc = st.acc ∧
    (Fresh st (st.dp d) → (go n (.get c (.der d)) st).1 = st.emit (.read (.der d))) ∧
    (Calm st (go n (.get c (.der d)) st).1 → Fresh (go n (.get c (.der d)) st).1 ((go n (.get c (.der d)) st).1.dp d)) := by
  have hq : (go n (.get c (.der d)) st).1.acc = st.acc := (go_live n (.get c (.der d)) st).2.2 h
  cases n with
  | zero => cases hb
  | succ n =>
    have a := (go_live n (.update c d) st).2
    obtain ⟨-, a2, a3, a4⟩ := a
    have e : go (n + 1) (.get c (.der d)) st = (note c (.der d) (go n (.update c d) st).1,
        match (go n (.update c d) st).2 with | .ok _ => readVal ((go n (.update c d) st).1.ders d) | .error x => .error x) := rfl
    rw [e] at hb hq ⊢
    have hb' : (go n (.update c d) st).1.bad = false := hb
    cases hr : (go n (.update c d) st).2 with
    | error x => have := a2 x hr; rw [hb'] at this; cases this
    | ok o =>
      refine ⟨rfl, hq, fun hf => ?_, fun hc => ?_⟩
      · rcases a4 hf with h1 | h1
        · rw [hb'] at h1; cases h1
        · show note c (.der d) (go n (.update c d) st).1 = _
          rw [h1]; simp [note, records, h]
      · exact fresh_mono (st := (go n (.update c d) st).1) (st' := note c (.der d) (go n (.update c d) st).1) (fun _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ h => h) (Nat.le_refl _) (a3 o hr hc)

/-- **What an evaluation of a derived records** (untrack.reads, reactivity.get.no-reaction), in any state and any context, so also
  for a derived that is read in `untrack`: the new dependencies are signals that this evaluation, and no earlier one, read directly in
  the function of the derived (`Closed`: no execution inside, such as `untrack`, is in progress). `evalD` is the evaluation
  that a read performs (`body`). -/
theorem evaluation_deps (n : Nat) (c : Ctx) (d : Nat) (st : St) :
    ∃ es x, (evalD (go n) c d st).1.log = st.log ++ (.enter (.derived d st.nr) .plain :: es ++ [.leave x]) ∧ Closed es ∧
      ∀ p ∈ ((evalD (go n) c d st).1.ders d).deps, ReadAt es p.sig := by
  obtain ⟨es, h⟩ := go_j n (.exec (ctxD c (st.ders d).owner st.nr) (bodyOf (st.ders d).fn .plain)) (beginD d st)
  refine ⟨es, endOf (go n (.exec (ctxD c (st.ders d).owner st.nr) (bodyOf (st.ders d).fn .plain)) (beginD d st)).2, ?_, h.closed,
    fun p hp => ?_⟩
  · show (go n _ _).1.log ++ [.leave _] = _
    rw [h.log]; simp [beginD, St.emit]
  · have hp : p ∈ (Pkg05DerivedEffects07.upd _ d _ d : DR).deps := hp
    rw [upd_same] at hp
    rcases h.acc p hp with h1 | h1
    · cases h1
    · exact h1

/-! ### untrack -/

/-- `untrack(f)`, exported by `svelte` (sec-untrack), and then `k` with the completion. -/
def untrack (f : Val) (k : Except Err Prim → Prog) : Prog := .call true f .plain k

/-- `untrack(f)` as the whole code: `() => untrack(f)`. -/
def untrackOnly (f : Val) : Prog := untrack f fun r => match r with
  | .ok v => .ret (.prim v)
  | .error x => .throw x

/-- **`untrack(f)` calls `f` exactly once, without arguments, and continues with its completion** (untrack.returns,
  untrack.throws). `r` is the completion of the one execution of `f`, whose events are `es`; nothing else happens before the
  code after `untrack` (`k`) continues with `r`, in the agent state `c` that it had before, whether `f` returned or
  threw. -/
theorem untrack_once (n : Nat) (c : Ctx) (f : Val) (k : Except Err Prim → Prog) (st : St) :
    ∃ es st1 r, go n (.exec (ctxU c) (bodyOf f ⟨.undef, []⟩)) (st.emit (.enter .untrack ⟨.undef, []⟩)) = (st1, r) ∧
      (st1.emit (.leave (endOf r))).log = st.log ++ (.enter .untrack ⟨.undef, []⟩ :: es ++ [.leave (endOf r)]) ∧ Closed es ∧
      go (n + 1) (.exec c (untrack f k)) st = go n (.exec c (k (asPrim r))) (st1.emit (.leave (endOf r))) := by
  obtain ⟨es, h⟩ := go_j n (.exec (ctxU c) (bodyOf f ⟨.undef, []⟩)) (st.emit (.enter .untrack ⟨.undef, []⟩))
  refine ⟨es, _, _, rfl, ?_, h.closed, rfl⟩
  show (go n _ _).1.log ++ _ = _
  rw [h.log]; simp [St.emit]

/-- What the function returned, or threw, is the completion of `untrack(f)` (untrack.returns, untrack.throws). The machine
  has no functions as results of calls; `stateExt_untrack` below has any. -/
theorem untrack_result (n : Nat) (c : Ctx) (f : Val) (st : St) {st1 : St} {r : Except Err Out}
    (h : go (n + 1) (.exec (ctxU c) (bodyOf f ⟨.undef, []⟩)) (st.emit (.enter .untrack ⟨.undef, []⟩)) = (st1, r)) :
    (∀ v, r = .ok (.val (.prim v)) → go (n + 2) (.exec c (untrackOnly f)) st = (st1.emit (.leave (.value false)), r)) ∧
    (∀ x, r = .error x → go (n + 2) (.exec c (untrackOnly f)) st = (st1.emit (.leave (.threw x)), r)) := by
  obtain ⟨es, st1', r', h1, -, -, h4⟩ := untrack_once (n + 1) c f (fun r => match r with
    | .ok v => .ret (.prim v)
    | .error x => .throw x) st
  rw [h] at h1; cases h1
  refine ⟨fun v hv => ?_, fun x hx => ?_⟩
  · subst hv; exact h4
  · subst hx; exact h4

/-- **After `untrack(f)`, the tracking state is what it was** (untrack.nested, untrack.throws): whatever `f` did (calls of
  `untrack`, exceptions) and whether it returned or threw, the reads recorded by the runs in progress are those from before
  the call, and in a reaction the next read is recorded: a read of a source that the run did not create is appended. -/
theorem untrack_restores (n m : Nat) (c : Ctx) (f : Val) (st : St) {st1 : St} {r : Except Err Out}
    (h : go n (.exec (ctxU c) (bodyOf f ⟨.undef, []⟩)) (st.emit (.enter .untrack ⟨.undef, []⟩)) = (st1, r)) :
    (st1.emit (.leave (endOf r))).acc = st.acc ∧
    ∀ i, i < st1.ns → c.tracks = true → st1.maker (.src i) ≠ c.ar → st1.isDead c.ae = false →
      (go (m + 1) (.get c (.src i)) (st1.emit (.leave (endOf r)))).1.acc = st.acc ++ [⟨.src i, st1.ver (.src i)⟩] := by
  have h1 : (st1.emit (.leave (endOf r))).acc = st.acc := by
    have := untracked_records_nothing n (ctxU c) (bodyOf f ⟨.undef, []⟩) (st.emit (.enter .untrack ⟨.undef, []⟩))
      (untracked_places c 0 0).2.2.1
    rw [h] at this; exact this
  refine ⟨h1, fun i hi ht hm hd => ?_⟩
  have h2 : (st1.emit (.leave (endOf r))).isDead c.ae = false := by
    cases ha : c.ae with
    | none => rfl
    | some e => rw [ha] at hd; exact hd
  have h3 : records c (.src i) (st1.emit (.leave (endOf r))) = true := by
    simp only [records, ht, h2, Bool.true_and, Bool.not_false, Bool.and_true, decide_eq_true_eq]
    exact hm
  have h4 : go (m + 1) (.get c (.src i)) (st1.emit (.leave (endOf r))) =
      (note c (.src i) (st1.emit (.leave (endOf r))), .ok (.val (.prim (st1.sval i)))) := by
    show body (go m) _ _ = _
    simp only [body]; exact ite_eq_left hi
  rw [h4]
  show (if records c (.src i) (st1.emit (.leave (endOf r))) then (st1.emit (.leave (endOf r))).acc ++ _ else _) = _
  rw [h3, h1]; rfl

/-- **Calls of `untrack` nest** (untrack.nested), in the machine: in `untrack(() => { untrack(g); p })`, the code `p` after the
  inner call runs with Untracking true, so whatever it is and whatever `g` was, it records nothing; and after the
  outer call the recorded reads are those from before it (then `untrack_restores` applies). -/
theorem nested_inner (n : Nat) (c : Ctx) (g : Val) (p : Except Err Prim → Prog) (st : St) :
    ∃ st1 r, st1.acc = st.acc ∧ go (n + 1) (.exec (ctxU c) (untrack g p)) st = go n (.exec (ctxU c) (p r)) st1 ∧
      ∀ m q st2, (go m (.exec (ctxU c) q) st2).1.acc = st2.acc := by
  obtain ⟨es, st1, r, h1, -, -, h4⟩ := untrack_once n (ctxU c) g p st
  refine ⟨_, _, (untrack_restores n 0 (ctxU c) g st h1).1, h4, fun m q st2 => ?_⟩
  exact untracked_records_nothing m (ctxU c) q st2 (untracked_places c 0 0).2.2.1

/-- **The same for the log** (untrack.nested). `k` is the log when run `r` of a reaction (`f`) is the innermost execution; then
  `untrack` is called, and in it, after some events `a`, an inner call of `untrack` starts and ends. A read after
  that (`b`: other events in between) and before the outer call returns leaves no trace; when the outer call has
  returned, a read is tracked again: a signal that the run did not create is added to what the run has read. -/
theorem nested_log {k l1 a a' b : List Ev} {f : Fr} {cl cl' : Call} {x y : Ended} (hi : Inner k l1 f)
    (hf : f.isReaction (view l1).kind = true) (ha : Closed a) (ha' : Closed a') (hb : Closed b) (s : Sig) :
    let inner := k ++ .enter .untrack cl :: (a ++ (.enter .untrack cl' :: a' ++ [.leave x]) ++ b)
    view (inner ++ [.read s]) = view inner ∧
    ((view (inner ++ [.leave y])).maker s ≠ (view (inner ++ [.leave y])).cur.ar →
      (view (inner ++ [.leave y] ++ [.read s])).cur.reads =
        (view (inner ++ [.leave y])).cur.reads ++ [(view (inner ++ [.leave y])).rd s]) := by
  intro inner
  have hc : Closed (a ++ (.enter .untrack cl' :: a' ++ [.leave x]) ++ b) := closed_append (ha.exec ha') hb
  refine ⟨?_, fun hm => ?_⟩
  · have := read_invisible (l := inner) (l1 := k) (f := .untrack) ⟨cl, _, rfl, hc⟩ rfl s []
    simpa using this
  · have h2 : Inner (inner ++ [.leave y]) l1 f := by
      obtain ⟨c, d, h3, h4⟩ := hi
      exact ⟨c, d ++ (.enter .untrack cl :: (a ++ (.enter .untrack cl' :: a' ++ [.leave x]) ++ b) ++ [.leave y]),
        by simp only [inner, h3]; simp, h4.exec hc⟩
    have ht := (inner_tracking h2).trans hf
    have h0 : view (inner ++ [.leave y] ++ [.read s]) = vstep (view (inner ++ [.leave y])) (.read s) := view_snoc _ _
    rw [h0]
    obtain ⟨g, gs, hs⟩ : ∃ g gs, (view (inner ++ [.leave y])).stack = g :: gs := by
      cases hh : (view (inner ++ [.leave y])).stack with
      | nil => simp [View.tracking, View.cur, hh] at ht
      | cons g gs => exact ⟨g, gs, rfl⟩
    have hstep : (vstep (view (inner ++ [.leave y])) (.read s)).stack =
        addR [(view (inner ++ [.leave y])).rd s] (view (inner ++ [.leave y])).stack := by
      simp only [vstep, ht, Bool.true_and, decide_eq_true_eq]; rw [ite_eq_left hm]
    simp only [View.cur, hstep, hs, addR]; rfl

/-! ### `untrack` with a variable Untracking, and any result -/

section stateExt
open SvelteReactivity.StateExt
variable {P : Type} {α β : Type}

/-- The result with the value of Untracking `u`. -/
def withU (u : Bool) : Res P α → Res P α
  | .ok a h => .ok a { h with untrack := u }
  | .err e h => .err e { h with untrack := u }

/-- **`untrack` on the machine with state proxies** (`StateExt.untrack`; untrack.returns, untrack.throws): a run of
  `untrack(m)` is one run of `m`, with the same operations on the sources in the same order and the same writes (a second call would
  double them), with Untracking true. It ends with the value of `m`, which may be any value (a function, an object: `α` is any
  type), or with its exception; in both cases Untracking has the value from before. -/
theorem stateExt_untrack (m : M P α) (h : H P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) :
    (StateExt.untrack m h).exec eq σ =
      (withU h.untrack ((m { h with untrack := true }).exec eq σ).1, ((m { h with untrack := true }).exec eq σ).2) := by
  unfold StateExt.untrack
  rw [Prg.exec_bind]
  generalize (m { h with untrack := true }).exec eq σ = r
  obtain ⟨r1, r2, r3⟩ := r
  cases r1 <;> simp [withU, Prg.exec]

/-- **Nested calls** (untrack.nested): after `untrack(m)`, whether it returned or threw, a read of the source `s` is a Get (a
  tracked read) if Untracking was false before, and records nothing if it was true, that is, when an outer call of `untrack` is still in
  progress. `s` is not an owned source of the run. -/
theorem stateExt_nested (m : M P α) (s : Nat) (h : H P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P)
    (r : Res P α) (hr : ((StateExt.untrack m h).exec eq σ).1 = r) (ho : s ∉ r.mem.owned) (σ' : Nat → SV P) :
    ((M.getS s r.mem).exec eq σ').2.1 = if h.untrack = true then [.peek s] else [.get s] := by
  rw [stateExt_untrack] at hr
  have hu : r.mem.untrack = h.untrack := by
    subst hr; generalize ((m { h with untrack := true }).exec eq σ).1 = q; cases q <;> rfl
  unfold M.getS
  by_cases hh : h.untrack = true
  · simp [hu, hh, Prg.exec]
  · simp [hu, hh, ho, Prg.exec]

end stateExt

/-! ### untrack.inv.untracked: re-runs and later writes -/

/-- Whether a write to source `i` reaches effect `e` (sec-markreactions): a dependency of `e` is the source, or a derived
  that read, in its last evaluation, a signal that depends on it. -/
def Reaches (st : St) (i e : Nat) : Prop := ∃ p ∈ (st.effs e).deps, Uses st i p

theorem not_fresh_after {st : St} {i : Nat} (v : Prim) {p : Dp} (hu : Uses st i p) (hp : Fresh st p) :
    ¬ Fresh (setSrc i v st) p := by
  induction hu with
  | @src p hs =>
    intro h
    have h1 := h.ver
    have h2 := hp.ver
    rw [hs] at h1 h2
    have h3 : (setSrc i v st).ver (.src i) = st.ver (.src i) + 1 := upd_same _ _ _
    omega
  | @der p q d hs hq _ ih =>
    intro h
    obtain ⟨n, hn⟩ := h
    obtain ⟨m, hm⟩ := hp
    cases n with
    | zero => exact hn.elim
    | succ n =>
      cases m with
      | zero => exact hm.elim
      | succ m => exact ih ⟨m, (hm.2 d hs).2.2.2 q hq⟩ ⟨n, (hn.2 d hs).2.2.2 q hq⟩

/-- A write invalidates an effect that was up to date if and only if it reaches it. -/
theorem write_reaches_iff {st : St} {e : Nat} (h : EffFresh st e) (i : Nat) (v : Prim) :
    EffFresh (setSrc i v st) e ↔ ¬ Reaches st i e := by
  constructor
  · rintro ⟨-, h1⟩ ⟨p, hp, hu⟩
    exact not_fresh_after v hu (h.2 p hp) (h1 p hp)
  · intro hn
    refine ⟨h.1, fun p hp => ?_⟩
    obtain ⟨m, hm⟩ := h.2 p hp
    exact ⟨m, fresh_setSrc v (fun hu => hn ⟨p, hp, hu⟩) hm⟩

/-- An effect that was up to date before an operation, that is not destroyed, and that uses no signal that the operation wrote: it
  has nothing to do, it has the same dependencies, and a later write reaches it, and invalidates it, exactly if it would have done so
  without the operation. -/
theorem K.inv {st st' : St} (k : K none st st') (hb : st'.bad = false) {e : Nat} (he : e < st.ne) (hf : EffFresh st e)
    (hk : ∀ p ∈ (st.effs e).deps, Kept st st' p) (hd : (st'.effs e).dead = false) :
    EffFresh st' e ∧ (st'.effs e).deps = (st.effs e).deps ∧
      ∀ i, (Reaches st' i e ↔ Reaches st i e) ∧ ∀ v, EffFresh (setSrc i v st') e ↔ EffFresh (setSrc i v st) e := by
  obtain ⟨h1, h2⟩ : (st'.effs e).pending = false ∧ (st'.effs e).deps = (st.effs e).deps := by
    rcases k.eff hb e he nofun hf hk with h1 | h1
    · rw [hd] at h1; cases h1
    · exact h1
  have hf' : EffFresh st' e := ⟨h1, fun q hq => k.fresh hb (hf.2 q (h2 ▸ hq)) (hk q (h2 ▸ hq))⟩
  have hr : ∀ i, Reaches st' i e ↔ Reaches st i e := by
    intro i
    constructor
    · rintro ⟨q, hq, hu⟩
      rw [h2] at hq
      exact ⟨q, hq, (uses_kept k hb i (hf.2 q hq) (hk q hq)).mp hu⟩
    · rintro ⟨q, hq, hu⟩
      exact ⟨q, h2 ▸ hq, (uses_kept k hb i (hf.2 q hq) (hk q hq)).mpr hu⟩
  exact ⟨hf', h2, fun i => ⟨hr i, fun v => by rw [write_reaches_iff hf' i v, write_reaches_iff hf i v, hr i]⟩⟩

/-- **An untracked read makes no dependency, causes no re-run, and does not change what a later write reaches**
  (untrack.inv.untracked). `p` is any code that runs in `untrack` or without an active reaction, for example a read of a derived
  (`untracked_derived`); it may do anything, also write and create effects. The reads recorded by the runs in progress are the same;
  and for every effect that was up to date, is not destroyed, and uses no signal that `p` wrote (`Kept`; for example `p` wrote nothing,
  or only state that it created, as the function of a derived does): it has nothing to do (so a flush passes over it:
  `fresh_not_run`), it has the same dependencies, and any later write reaches it, and invalidates it, exactly if the write
  would have done so without `p`. -/
theorem untracked_inv (n : Nat) (c : Ctx) (p : Prog) (st : St) (h : c.tracks = false) (hb : (go n (.exec c p) st).1.bad = false) :
    (go n (.exec c p) st).1.acc = st.acc ∧
    ∀ e, e < st.ne → EffFresh st e → (∀ q ∈ (st.effs e).deps, Kept st (go n (.exec c p) st).1 q) →
      ((go n (.exec c p) st).1.effs e).dead = false →
      EffFresh (go n (.exec c p) st).1 e ∧ ((go n (.exec c p) st).1.effs e).deps = (st.effs e).deps ∧
      ∀ i, (Reaches (go n (.exec c p) st).1 i e ↔ Reaches st i e) ∧
        ∀ v, EffFresh (setSrc i v (go n (.exec c p) st).1) e ↔ EffFresh (setSrc i v st) e :=
  ⟨untracked_records_nothing n c p st h, fun _ he hf hk hd => (go_k n (.exec c p) st).inv hb he hf hk hd⟩

/-- The same for deriveds: one that was up to date, and uses no signal that the code wrote, is not evaluated (its record is the same),
  and a later write invalidates it exactly if it would have done so without the code. -/
theorem untracked_inv_derived (n : Nat) (c : Ctx) (p : Prog) (st : St) (hb : (go n (.exec c p) st).1.bad = false) {d : Nat}
    (hf : Fresh st (st.dp d)) (hk : Kept st (go n (.exec c p) st).1 (st.dp d)) :
    (go n (.exec c p) st).1.ders d = st.ders d ∧
    ∀ i v, Fresh (setSrc i v (go n (.exec c p) st).1) (st.dp d) ↔ Fresh (setSrc i v st) (st.dp d) := by
  have k := go_k n (.exec c p) st
  generalize (go n (.exec c p) st).1 = st' at k hb hk ⊢
  have key : ∀ s : St, Fresh s (st.dp d) → ∀ i v, Fresh (setSrc i v s) (st.dp d) ↔ ¬ Uses s i (st.dp d) := fun s hs i v =>
    ⟨fun h1 hu => not_fresh_after v hu hs h1, fun hn => by obtain ⟨m, hm⟩ := hs; exact ⟨m, fresh_setSrc v hn hm⟩⟩
  refine ⟨(k.der hb d hf hk).1, fun i v => ?_⟩
  rw [key st' (k.fresh hb hf hk) i v, key st hf i v, uses_kept k hb i hf hk]

theorem hostCall_k (n : Nat) (p : Prog) (st : St) : K none st (hostCall n p st) :=
  (((K.emit st (.enter .callback .plain)).trans (go_k n (.exec .top p) _)).trans (.emit _ _)).trans (.emit _ _)

/-- For the host: a callback (an event handler, a timer, a promise reaction, the code after an `await`: `later_callback`) leaves every
  effect that was up to date, and that uses no signal that the callback wrote, with nothing to do and with the same
  dependencies, unless it destroys it; and if no effect had anything to do and the callback changes nothing and creates
  no `$effect`, no effect has anything to do after it. -/
theorem callback_no_rerun (n : Nat) (p : Prog) (st : St) (hb : (hostCall n p st).bad = false) :
    (∀ e, e < st.ne → EffFresh st e → (∀ q ∈ (st.effs e).deps, Kept st (hostCall n p st) q) →
      ((hostCall n p st).effs e).dead = false →
      EffFresh (hostCall n p st) e ∧ ((hostCall n p st).effs e).deps = (st.effs e).deps) ∧
    (Settled st → (hostCall n p st).wc = st.wc → Settled (hostCall n p st)) :=
  ⟨fun _ he hf hk hd => let h := (hostCall_k n p st).inv hb he hf hk hd; ⟨h.1, h.2.1⟩,
   fun hs hw e he => (hostCall_l n p st).ok hb hw he (hs e)⟩

/-! ### reactivity.equality.strict: what is scheduled -/

/-- **Writing the value that a source holds schedules nothing** (reactivity.equality.strict), in every agent state in which a write is
  allowed: in an event handler, in an effect, in `untrack` in a derived. The code goes on in the same state: the same microtasks (`jobs`,
  `armed`), versions, dependencies and log. (The values of this machine have no `NaN`: `Pkg07Reactivity08Equality.lean` has.) -/
theorem equal_write (n : Nat) (c : Ctx) (i : Nat) (k : Except Err Unit → Prog) (st : St) (hi : i < st.ns)
    (hm : mayWrite c i st = true) :
    go (n + 1) (.exec c (.write i (st.sval i) k)) st = go n (.exec c (k (.ok ()))) st := by
  show body (go n) _ _ = _
  simp [body, hi, hm]

/-- Any other value gives the source a new version, and a flush is in the queue of microtasks. -/
theorem unequal_write (n : Nat) (c : Ctx) (i : Nat) (v : Prim) (k : Except Err Unit → Prog) (st : St) (hi : i < st.ns)
    (hm : mayWrite c i st = true) (hv : v ≠ st.sval i) (ha : Armed st) :
    go (n + 1) (.exec c (.write i v k)) st = go n (.exec c (k (.ok ()))) (setSrc i v st) ∧
    (setSrc i v st).ver (.src i) = st.ver (.src i) + 1 ∧ Job.flush ∈ (setSrc i v st).jobs := by
  refine ⟨?_, upd_same _ _ _, (l_setSrc i v st).jw ha (Nat.succ_ne_self _)⟩
  show body (go n) _ _ = _
  simp [body, hi, hm, hv]

end SvelteReactivity.Pkg07Reactivity08
