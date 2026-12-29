/-
  Annex D.1, package 00-front-35: marks, batches and eager blocks for effects with any values (conformance.runtime.client).

  `Net` has the store, the [[Reactions]] of all signals, and the block effects, template effects and user effects of a component in tree order. It has what the machine for whole
  components (`Pkg00Front22.lean`, `Pkg00Front26.lean`) does with the records of its tree, for any `Vals`: `Fx.mark` is `Eff.mark`, `visit` is `visR` and the check of `stp`,
  `turn` is `turn` with `eloop`, `batch` and `flush` are the operations with these names. It has no tree: the content of a branch is not created or destroyed here, and there are no `pre`
  effects, no teardown functions and no boundaries. That is the part of the machine, which calls these operations for each record.

  * `flush_ok`: every operation keeps the invariant `Inv`, and after a flush that ends no effect waits.
  * `net_shows`: then each block and each template effect holds a value that its expression means in the present state, whatever the values are, and whatever the user effects wrote.
  * `js_shows`: for all programs with the values of ECMAScript. `js_from`: for the objects that the component has after its script (`Vals.from`).
  * `turn_eager`: the blocks in the list that a user effect hands to RunEagerBlocks are exactly those that its writes invalidate. That they run is `turn_now` (`Pkg00Front35Turn.lean`).

  Clause references: sec-markreactions, sec-scheduleeffect, sec-processbatch, sec-runusereffects, sec-runeagerblocks, sec-flushbatch, reactivity.inv.no-lost-updates.
-/
import SvelteReactivity.Pkg00Front35

namespace SvelteReactivity.Pkg00Front35

open SvelteReactivity.StateExt (Prg)
open SvelteReactivity.Pkg00Front30 SvelteReactivity.Pkg00Front33Mean

set_option autoImplicit false

variable {C α β : Type}

/-! ## Effects -/

/-- The kind of an effect (sec-reactivity-effect-kinds): a block, a template effect, or a user effect. -/
inductive Kind where
  | blk | tpl | user
deriving DecidableEq, Repr

/-- An effect: its program, its [[Status]], the status that the next batch has for it ([[Unprocessed]]), the dependencies of its last run, and the result of that. -/
structure Fx (C α β : Type) where
  name : β
  kind : Kind
  p : Prg C α
  st : Option Mark
  nx : Option Mark := none
  deps : Deps := []
  val : Option α := none

/-- Its name in the lists of reactions. -/
def Fx.rn (f : Fx C α β) : Rn β := if f.kind = .blk then .blk f.name else .eff f.name

/-- Nothing has marked the effect since its last run. -/
def Fx.quiet (f : Fx C α β) : Bool := f.st.isNone && f.nx.isNone

/-- The signals, their [[Reactions]], and the effects in tree order. -/
structure Net (C α β : Type) where
  S : Sto C
  ed : List (Edge β)
  fx : List (Fx C α β)

/-- MarkReactions with ScheduleEffect (sec-markreactions, sec-scheduleeffect) for the writes `ws` to the store `S`. The writes of a user effect (`user`) are made while the batch commits:
    the mark is for the next batch, but an effect that is dirty in this one runs anyway. -/
def Fx.mark (user : Bool) (n : Nat) (S : Sto C) (ws : List Nat) (f : Fx C α β) : Fx C α β :=
  if f.deps.any fun d => hit S ws n d.1 then
    if user then (if f.st = some .dirty then f else { f with nx := some (Mark.up .maybe f.nx) })
    else { f with st := some (Mark.up .maybe f.st) }
  else f

section
variable [DecidableEq β] (K : Vals C) (n : Nat)

/-- The lists of reactions after a step (`sync`). -/
def Net.sync (N : Net C α β) : Net C α β := match needsL N.S n (N.fx.map fun f => (f.rn, f.deps)) with
  | some w => { N with ed := Pkg00Front35.sync N.ed w }
  | none => { N with S := { N.S with stuck := true } }

/-- A run of a block or a template effect. -/
def rerun (f : Fx C α β) (S : Sto C) : Sto C × Fx C α β :=
  let r := runS K n f.p S
  (r.1, { f with st := none, deps := r.2.2.1, val := some r.2.1 })

/-- The visit of an effect by the traversal (step 2.e of sec-traverseeffecttree). User effects are collected and run later. -/
def visit (f : Fx C α β) (S : Sto C) : Sto C × Fx C α β :=
  if f.kind = .user then (S, f) else
    let d := dec K n f.st f.deps S
    if d.2 then rerun K n f d.1 else (d.1, { f with st := none })

/-- TraverseEffectTree: the visits in tree order. -/
def trav : List (Fx C α β) → Sto C → Sto C × List (Fx C α β)
  | [], S => (S, [])
  | f :: fs, S => let x := visit K n f S; let y := trav fs x.1; (y.1, x.2 :: y.2)

/-- RunEagerBlocks (sec-runeagerblocks): each block of the list runs again, whether or not it is dirty. It stays marked for the next batch. -/
def eagers : List β → Net C α β → Net C α β
  | [], N => N
  | b :: bs, N => eagers bs (match N.fx.findIdx? fun f => f.kind = .blk ∧ f.name = b with
    | none => N
    | some i => match N.fx[i]? with
      | none => N
      | some f => let r := rerun K n f N.S; ({ N with S := r.1, fx := N.fx.set i r.2 } : Net C α β).sync n)

/-- The mark for the next batch after the effect's own run: one that is there already stays. -/
def keepNx : Option Mark → Option Mark → Option Mark
  | none, y => y
  | some a, none => some a
  | some a, some b => some (b.up (some a))

/-- The turn of the effect at place `i`, if it is a user effect that was collected (step 1 of sec-runusereffects): it runs if it is dirty now, and then the blocks that it invalidated. -/
def turn (N : Net C α β) (i : Nat) : Net C α β := match N.fx[i]? with
  | none => N
  | some f =>
    if f.kind ≠ .user ∨ f.st = none then N else
    let d := dec K n f.st f.deps N.S
    if d.2 then
      let N1 := ({ N with S := d.1 } : Net C α β).sync n
      let r := runS K n f.p N1.S
      let f' : Fx C α β := { f with st := none, nx := keepNx f.nx (selfNx K n r.1 r.2.2.1 r.2.2.2), deps := r.2.2.1, val := some r.2.1 }
      eagers K n (eager N1.ed r.2.2.2) (({ S := r.1, ed := N1.ed, fx := (N1.fx.map (Fx.mark true n N1.S r.2.2.2)).set i f' } : Net C α β).sync n)
    else { N with S := d.1, fx := N.fx.set i { f with st := none } }

/-- Steps 1 to 3 of ProcessBatch: each effect gets the status that the batch has for it. -/
def Fx.next (f : Fx C α β) : Fx C α β := match f.nx with
  | none => f
  | some s => { f with st := some (s.up f.st), nx := none }

/-- ProcessBatch (sec-processbatch): the traversal, then the user effects. -/
def batch (N : Net C α β) : Net C α β :=
  let t := trav K n (N.fx.map Fx.next) N.S
  (List.range N.fx.length).foldl (turn K n) (({ N with S := t.1, fx := t.2 } : Net C α β).sync n)

/-- FlushBatch (sec-flushbatch): batches until no effect waits, at most `k`; whether they ended. -/
def flush : Nat → Net C α β → Net C α β × Bool
  | 0, N => (N, N.fx.all Fx.quiet)
  | k + 1, N => if N.fx.all Fx.quiet then (N, true) else flush k (batch K n N)

/-- The creation of the effects: blocks and template effects run at once, user effects wait for the flush (sec-createeffect). -/
def mount (fx : List (Fx C α β)) (S : Sto C) : Net C α β :=
  let t := trav K n (fx.map fun f => { f with st := some .dirty, nx := none, deps := [], val := none }) S
  ({ S := t.1, ed := [], fx := t.2 } : Net C α β).sync n

omit [DecidableEq β] in
/-- An event handler (sec-dispatching-delegated-handlers): its writes mark effects and run none. -/
def act (p : Prg C α) (N : Net C α β) : Net C α β :=
  let r := run K n p N.S
  { N with S := r.1, fx := N.fx.map (Fx.mark false n N.S r.2.2.2) }

/-- Event handlers, each followed by a flush with at most `k` batches; whether all flushes ended. -/
def steps (k : Nat) : List (Prg C α) → Net C α β → Net C α β × Bool
  | [], N => (N, true)
  | p :: ps, N => let x := flush K n k (act K n p N); if x.2 then steps k ps x.1 else (x.1, false)

/-- A component: its effects are created, a flush, then the event handlers. -/
def runNet (k : Nat) (fx : List (Fx C α β)) (ps : List (Prg C α)) (S : Sto C) : Net C α β × Bool :=
  let x := flush K n k (mount K n fx S)
  if x.2 then steps K n k ps x.1 else (x.1, false)

end

/-! ## The invariant -/

/-- What the programs of the effects do: blocks and template effects only evaluate, user effects also write (sec-checkmutation). -/
structure PrOk (K : Vals C) (f : Fx C α β) : Prop where
  calm : f.kind ≠ .user → ∀ c, K.good c → Calm K.toWorlds c c f.p
  acts : f.kind = .user → ∀ c, K.good c → Acts K.toWorlds c f.p

/-- What holds of an effect in every state: if nothing has marked it, its dependencies are up to date; and one that is not to run anyway holds an evaluation of its program (`RcOk`). -/
structure FxOk (K : Vals C) (S : Sto C) (f : Fx C α β) : Prop where
  known : ∀ d ∈ f.deps, K.known S.world d.1
  held : f.quiet = true → Held K S f.deps
  shows : f.kind ≠ .user → f.st ≠ some .dirty → ∃ v, f.val = some v ∧ RcOk K S f.p ⟨v, f.deps, f.quiet⟩

/-- The invariant of the operations. -/
structure Inv (K : Vals C) (N : Net C α β) : Prop where
  wf : Wf K N.S
  pr : ∀ f ∈ N.fx, PrOk K f
  ok : ∀ f ∈ N.fx, FxOk K N.S f

variable {K : Vals C}

theorem fx_step {S S' : Sto C} {f : Fx C α β} (k : Step K [] S S') (h : FxOk K S f) : FxOk K S' f :=
  ⟨fun d hd => K.known_grow k.grow.world (h.known d hd), fun q => (h.held q).step k, fun a b => by
    obtain ⟨v, h1, h2⟩ := h.shows a b; exact ⟨v, h1, rec_step k h2⟩⟩

/-- **A mark misses nothing** (reactivity.inv.no-lost-updates). -/
theorem fx_mark {S S' : Sto C} {ws : List Nat} {f : Fx C α β} (u : Bool) (n : Nat) (k : Step K ws S S') (h : FxOk K S f) : FxOk K S' (f.mark u n S ws) := by
  have hk : ∀ d ∈ f.deps, K.known S'.world d.1 := fun d hd => K.known_grow k.grow.world (h.known d hd)
  unfold Fx.mark
  split
  · split
    · split
      · rename_i hd
        have hq : f.quiet = false := by simp [Fx.quiet, hd]
        exact ⟨hk, fun q => (by rw [hq] at q; cases q), fun _ e => absurd hd e⟩
      · have hq : ({ f with nx := some (Mark.up .maybe f.nx) } : Fx C α β).quiet = false := by simp [Fx.quiet]
        refine ⟨hk, fun q => (by rw [hq] at q; cases q), fun a b => ?_⟩
        obtain ⟨v, h1, h2⟩ := h.shows a b
        exact ⟨v, h1, by rw [hq]; exact rec_grow k.grow h2 (q := false) fun q => by cases q⟩
    · have hq : ({ f with st := some (Mark.up .maybe f.st) } : Fx C α β).quiet = false := by simp [Fx.quiet]
      refine ⟨hk, fun q => (by rw [hq] at q; cases q), fun a b => ?_⟩
      have hd : f.st ≠ some .dirty := fun e => b (by simp [Mark.up, e])
      obtain ⟨v, h1, h2⟩ := h.shows a hd
      exact ⟨v, h1, by rw [hq]; exact rec_grow k.grow h2 (q := false) fun q => by cases q⟩
  · rename_i hn
    have hn : (f.deps.any fun d => hit S ws n d.1) = false := by simpa using hn
    exact ⟨hk, fun q => hits_ok n hn k (h.held q), fun a b => by
      obtain ⟨v, h1, h2⟩ := h.shows a b
      exact ⟨v, h1, rec_grow k.grow h2 (q := f.quiet) fun q => hits_ok n hn k (h.held q)⟩⟩

theorem fx_next {S : Sto C} {f : Fx C α β} (h : FxOk K S f) : FxOk K S f.next := by
  unfold Fx.next
  split
  · exact h
  · rename_i s hs
    have hq : ({ f with st := some (s.up f.st), nx := none } : Fx C α β).quiet = false := by simp [Fx.quiet]
    refine ⟨h.known, fun q => (by rw [hq] at q; cases q), fun a b => ?_⟩
    have hd : f.st ≠ some .dirty := fun e => b (by simp [Mark.up, e])
    obtain ⟨v, h1, h2⟩ := h.shows a hd
    exact ⟨v, h1, by rw [hq]; exact rec_grow (.refl S) h2 (q := false) fun q => by cases q⟩

/-- What a program that writes has read exists at its end. -/
theorem acts_known {br : Br C} (hb : BrOk K br) : ∀ {p : Prg C α} {S : Sto C}, Acts K.toWorlds S.world p → Wf K S → S.fail = none → (ev K br p S).1.stuck = false →
    ∀ d ∈ (ev K br p S).2.2.1, K.known (ev K br p S).1.world d.1
  | .ret _, _, _, _, _, _ => by simp [ev]
  | .get s k, S, hc, hw, hf, hs => by
    obtain ⟨h0, hk, hc⟩ := hc
    simp only [ev] at hs ⊢
    have h1 : (got br s S).1.stuck = false := not_true fun e => by rw [ev_stuck hb e] at hs; cases hs
    obtain ⟨a1, a2, a3, -⟩ := got_ok hb hw hk hf h1
    have hw1 := a1.step.wf hw
    have g := (acts_ok hb (p := k (got br s S).2.1) (hc _ _ a2) hw1 a3 hs).1.grow.world
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact K.known_grow g (K.known_grow a1.step.grow.world hk)
    · exact acts_known hb (p := k (got br s S).2.1) (hc _ _ a2) hw1 a3 hs d hd
  | .peek s k, S, hc, hw, hf, hs => by
    by_cases h0 : s = 0
    · subst h0
      simp only [ev, ite_true] at hs ⊢
      exact acts_known hb (p := k (S.val 0)) (hc.1 rfl) hw hf hs
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      have h1 : (got br s S).1.stuck = false := not_true fun e => by rw [ev_stuck hb e] at hs; cases hs
      obtain ⟨a1, a2, a3, -⟩ := got_ok hb hw hk hf h1
      exact acts_known hb (p := k (got br s S).2.1) (hc _ _ a2) (a1.step.wf hw) a3 hs
  | .set s v k, S, hc, hw, hf, hs => by
    by_cases h0 : s = 0
    · subst h0
      obtain ⟨hg, hv, hc⟩ := hc.1 rfl
      simp only [ev, ite_true] at hs ⊢
      exact acts_known hb (p := k) (S := S.move v) (by simpa [Sto.move, Sto.world] using hc) ((move_step (S := S) hg hv).wf hw) hf hs
    · obtain ⟨hk, hc⟩ := hc.2 h0
      simp only [ev, h0, ite_false] at hs ⊢
      obtain ⟨f1, f2, f3, -⟩ := set_flags (K := K) (force br s 1000 S) s v
      have h1 : (force br s 1000 S).stuck = false := not_true fun e => by rw [ev_stuck hb (f1.trans e)] at hs; cases hs
      obtain ⟨a1, a2, a3, -⟩ := force_ok hb hw hk hf h1
      have hw1 := a1.step.wf hw
      have hwd : ((force br s 1000 S).set K s v).1.world = (force br s 1000 S).world := by
        unfold Sto.set; split
        · rfl
        · simp [Sto.asg, Sto.put, Sto.world, Ne.symm h0]
      exact acts_known hb (p := k) (S := ((force br s 1000 S).set K s v).1) (by rw [hwd]; exact hc _ a2) ((set_step hw1 h0 v).wf hw1) (f3.trans a3) hs

/-- What a run of an event handler does (`acts_ok`), and that what it has read exists. -/
theorem run_acts {n : Nat} {p : Prg C α} {S : Sto C} (ha : Acts K.toWorlds S.world p) (hw : Wf K S) (hs : (run K n p S).1.stuck = false) :
    Step K (run K n p S).2.2.2 S (run K n p S).1 ∧ ∀ d ∈ (run K n p S).2.2.1, K.known (run K n p S).1.world d.1 :=
  have hw0 := (start_step (K := K) S).wf hw
  ⟨(start_step S).trans hw (acts_ok (bring_ok n) (S := { S with fail := none, trip := false }) ha hw0 rfl hs).1, acts_known (bring_ok n) (S := { S with fail := none, trip := false }) ha hw0 rfl hs⟩

/-- The same for a user effect. -/
theorem runS_acts {n : Nat} {p : Prg C α} {S : Sto C} (ha : Acts K.toWorlds S.world p) (hw : Wf K S) (hs : (runS K n p S).1.stuck = false) :
    Step K (runS K n p S).2.2.2 S (runS K n p S).1 ∧ ∀ d ∈ (runS K n p S).2.2.1, K.known (runS K n p S).1.world d.1 :=
  have h := run_acts ha hw (finS_ok hs).1
  ⟨by have k := h.1.trans hw (finS_step K _); rw [List.append_nil] at k; exact k, h.2⟩

/-! ## The operations keep it -/

theorem run_stick {n : Nat} {p : Prg C α} {S : Sto C} (h : S.stuck = true) : (run K n p S).1.stuck = true := ev_stuck (bring_ok n) (S := { S with fail := none, trip := false }) h
theorem runS_stick {n : Nat} {p : Prg C α} {S : Sto C} (h : S.stuck = true) : (runS K n p S).1.stuck = true := finS_stick (run_stick h)

/-- A state before one that is not stuck is not stuck. -/
theorem unstuck {S S' : Sto C} (h : S.stuck = true → S'.stuck = true) (hs : S'.stuck = false) : S.stuck = false := by
  cases h' : S.stuck with
  | false => rfl
  | true => rw [h h'] at hs; cases hs

theorem rerun_ok {n : Nat} {f : Fx C α β} {S : Sto C} (hw : Wf K S) (hp : PrOk K f) (hk : f.kind ≠ .user) (hs : (rerun K n f S).1.stuck = false) :
    Step K [] S (rerun K n f S).1 ∧ FxOk K (rerun K n f S).1 (rerun K n f S).2 := by
  obtain ⟨s1, s2, -⟩ := finS_ok hs
  obtain ⟨h1, h2⟩ := rec_new (n := n) (p := f.p) hw (hp.calm hk _ hw.good) ⟨s1, s2⟩
  have h2 := rec_step (finS_step K _) h2
  refine ⟨h1.trans hw (finS_step K _), fun d hd => ?_, fun _ => h2.held rfl, fun _ _ => ⟨_, rfl, rec_grow (.refl _) h2 fun _ => h2.held rfl⟩⟩
  obtain ⟨_, _, _, _, -, -, -, -, h⟩ := h2.hist
  exact (h d hd).1

theorem visit_stick {n : Nat} {f : Fx C α β} {S : Sto C} (h : S.stuck = true) : (visit K n f S).1.stuck = true := by
  unfold visit
  split
  · exact h
  · dsimp only
    split
    · exact runS_stick (dec_stick h)
    · exact dec_stick h

theorem visit_ok {n : Nat} {f : Fx C α β} {S : Sto C} (hw : Wf K S) (hp : PrOk K f) (hf : FxOk K S f) (hs : (visit K n f S).1.stuck = false) :
    Step K [] S (visit K n f S).1 ∧ FxOk K (visit K n f S).1 (visit K n f S).2 := by
  unfold visit at hs ⊢
  split
  · exact ⟨.refl S, hf⟩
  · rename_i hk
    rw [ite_eq_right hk] at hs
    dsimp only at hs ⊢
    split
    · rename_i hd
      rw [ite_eq_left hd] at hs
      obtain ⟨h1, -, -⟩ := dec_ok hw hf.known (unstuck runS_stick hs)
      obtain ⟨h2, h3⟩ := rerun_ok (h1.wf hw) hp hk hs
      exact ⟨h1.trans hw h2, h3⟩
    · rename_i hd
      rw [ite_eq_right hd] at hs
      obtain ⟨h1, h2, -⟩ := dec_ok hw hf.known hs
      refine ⟨h1, ?_⟩
      have h := fx_step h1 hf
      cases hst : f.st with
      | none => have : ({ f with st := none } : Fx C α β) = f := by rw [← hst]
                rw [this, ← hst]; exact h
      | some s =>
        have hh := h2 (by simpa using hd) (by rw [hst]; simp)
        have hnd : f.st ≠ some .dirty := fun e => hd (by rw [e]; rfl)
        rw [hst] at hh h
        refine ⟨h.known, fun _ => hh, fun a _ => ?_⟩
        obtain ⟨v, h3, h4⟩ := h.shows a hnd
        exact ⟨v, h3, rec_grow (.refl _) h4 fun _ => hh⟩

/-- An operation keeps the programs of the effects. -/
def shape (fx : List (Fx C α β)) : List (β × Kind × Prg C α) := fx.map fun f => (f.name, f.kind, f.p)

theorem visit_shape {n : Nat} {f : Fx C α β} {S : Sto C} : (visit K n f S).2.name = f.name ∧ (visit K n f S).2.kind = f.kind ∧ (visit K n f S).2.p = f.p := by
  unfold visit rerun; split
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem PrOk.of {f g : Fx C α β} (h : PrOk K f) (hk : g.kind = f.kind) (hp : g.p = f.p) : PrOk K g := ⟨by rw [hk, hp]; exact h.calm, by rw [hk, hp]; exact h.acts⟩

theorem trav_stick {n : Nat} : ∀ {fs : List (Fx C α β)} {S : Sto C}, S.stuck = true → (trav K n fs S).1.stuck = true
  | [], _, h => h
  | _ :: fs, _, h => trav_stick (fs := fs) (visit_stick h)

theorem trav_shape {n : Nat} : ∀ {fs : List (Fx C α β)} {S : Sto C}, shape (trav K n fs S).2 = shape fs
  | [], _ => rfl
  | f :: fs, S => by
    obtain ⟨h1, h2, h3⟩ := visit_shape (K := K) (n := n) (f := f) (S := S)
    have := trav_shape (n := n) (fs := fs) (S := (visit K n f S).1)
    simp only [shape, trav, List.map_cons, h1, h2, h3] at this ⊢
    rw [this]

theorem trav_ok {n : Nat} : ∀ {fs : List (Fx C α β)} {S : Sto C}, Wf K S → (∀ f ∈ fs, PrOk K f ∧ FxOk K S f) → (trav K n fs S).1.stuck = false →
    Step K [] S (trav K n fs S).1 ∧ ∀ f ∈ (trav K n fs S).2, PrOk K f ∧ FxOk K (trav K n fs S).1 f
  | [], S, _, _, _ => ⟨.refl S, fun _ h => by cases h⟩
  | f :: fs, S, hw, h, hs => by
    simp only [trav] at hs ⊢
    obtain ⟨h1, h2⟩ := visit_ok hw (h f (.head _)).1 (h f (.head _)).2 (unstuck trav_stick hs)
    obtain ⟨h3, h4⟩ := trav_ok (h1.wf hw) (fun g hg => ⟨(h g (.tail _ hg)).1, fx_step h1 (h g (.tail _ hg)).2⟩) hs
    refine ⟨h1.trans hw h3, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨(h f (.head _)).1.of visit_shape.2.1 visit_shape.2.2, fx_step h3 h2⟩
    · exact h4 g hg

/-- An operation on the whole state that never leaves `stuck`, keeps the programs, and keeps the invariant if it finishes. -/
structure Keeps (K : Vals C) (N N' : Net C α β) : Prop where
  stick : N.S.stuck = true → N'.S.stuck = true
  shape : shape N'.fx = shape N.fx
  inv : N'.S.stuck = false → Inv K N → Inv K N'

theorem Keeps.refl (N : Net C α β) : Keeps K N N := ⟨id, rfl, fun _ => id⟩

theorem Keeps.trans {N N1 N2 : Net C α β} (h : Keeps K N N1) (k : Keeps K N1 N2) : Keeps K N N2 :=
  ⟨k.stick ∘ h.stick, k.shape.trans h.shape, fun hs hi => k.inv hs (h.inv (unstuck k.stick hs) hi)⟩

/-- Another state of the store and other lists of reactions, after deriveds were evaluated. -/
theorem Inv.step {N : Net C α β} {S' : Sto C} {ed : List (Edge β)} (h : Inv K N) (k : Step K [] N.S S') : Inv K ⟨S', ed, N.fx⟩ :=
  ⟨k.wf h.wf, h.pr, fun f hf => fx_step k (h.ok f hf)⟩

theorem shape_set {fx : List (Fx C α β)} {i : Nat} {f g : Fx C α β} (h : fx[i]? = some f) (h1 : g.name = f.name) (h2 : g.kind = f.kind) (h3 : g.p = f.p) : shape (fx.set i g) = shape fx := by
  unfold shape
  rw [List.map_set, h1, h2, h3]
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_set]
  split
  · rename_i e; subst e; split
    · simp [h]
    · rename_i hl; simp [List.getElem?_eq_none (Nat.le_of_not_lt (by simpa using hl))]
  · rfl

theorem shape_mark {fx : List (Fx C α β)} {u : Bool} {n : Nat} {S : Sto C} {ws : List Nat} : shape (fx.map (Fx.mark u n S ws)) = shape fx := by
  simp only [shape, List.map_map]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp, Fx.mark]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem mark_pr {f : Fx C α β} {u : Bool} {n : Nat} {S : Sto C} {ws : List Nat} (h : PrOk K f) : PrOk K (f.mark u n S ws) := by
  refine h.of ?_ ?_ <;> (unfold Fx.mark; split)
  · split
    · split <;> rfl
    · rfl
  · rfl
  · split
    · split <;> rfl
    · rfl
  · rfl

section
variable [DecidableEq β]

theorem sync_keeps (n : Nat) (N : Net C α β) : Keeps K N (N.sync n) := by
  unfold Net.sync
  split
  · exact ⟨id, rfl, fun _ h => ⟨h.wf, h.pr, h.ok⟩⟩
  · exact ⟨fun _ => rfl, rfl, fun h => by cases h⟩

theorem eager_keeps (n : Nat) : ∀ (bs : List β) (N : Net C α β), Keeps K N (eagers K n bs N)
  | [], N => .refl N
  | b :: bs, N => by
    refine Keeps.trans ?_ (eager_keeps n bs _)
    split
    · exact .refl N
    · rename_i i hi
      split
      · exact .refl N
      · rename_i f hf
        refine Keeps.trans (N1 := { N with S := (rerun K n f N.S).1, fx := N.fx.set i (rerun K n f N.S).2 }) ?_ (sync_keeps n _)
        refine ⟨runS_stick, shape_set hf rfl rfl rfl, fun hs h => ?_⟩
        have hm := List.mem_of_getElem? hf
        have hk : f.kind ≠ .user := by
          obtain ⟨hl, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
          have e : N.fx[i] = f := by rw [List.getElem?_eq_getElem hl] at hf; exact Option.some.inj hf
          rw [e] at h1
          have h1 := (of_decide_eq_true h1).1
          rw [h1]; simp
        obtain ⟨h1, h2⟩ := rerun_ok (n := n) h.wf (h.pr f hm) hk hs
        refine ⟨h1.wf h.wf, fun g hg => ?_, fun g hg => ?_⟩
        · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
          · exact h.pr g hg
          · exact (h.pr f hm).of rfl rfl
        · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
          · exact fx_step h1 (h.ok g hg)
          · exact h2

theorem turn_keeps (n : Nat) (N : Net C α β) (i : Nat) : Keeps K N (turn K n N i) := by
  unfold turn
  split
  · exact .refl N
  · rename_i f hf
    have hm := List.mem_of_getElem? hf
    split
    · exact .refl N
    · rename_i hc
      have hk : f.kind = .user := Decidable.byContradiction fun h => hc (.inl h)
      have hst : f.st ≠ none := fun h => hc (.inr h)
      dsimp only
      split
      · -- the effect runs
        let N0 : Net C α β := { N with S := (dec K n f.st f.deps N.S).1 }
        refine Keeps.trans (N1 := N0) ⟨dec_stick, rfl, fun hs h => h.step (dec_ok h.wf (h.ok f hm).known hs).1⟩ ?_
        refine Keeps.trans (N1 := N0.sync n) (sync_keeps n N0) ?_
        have hfx : (N0.sync n).fx = N.fx := by unfold Net.sync; split <;> rfl
        refine Keeps.trans ?_ (eager_keeps n _ _)
        refine Keeps.trans ?_ (sync_keeps n _)
        refine ⟨runS_stick, ?_, fun hs h => ?_⟩
        · exact (shape_set (f := f.mark true n (N0.sync n).S (runS K n f.p (N0.sync n).S).2.2.2) (by rw [hfx, List.getElem?_map, hf]; rfl)
            (by unfold Fx.mark; split
                · split
                  · split <;> rfl
                  · rfl
                · rfl)
            (by unfold Fx.mark; split
                · split
                  · split <;> rfl
                  · rfl
                · rfl)
            (by unfold Fx.mark; split
                · split
                  · split <;> rfl
                  · rfl
                · rfl)).trans shape_mark
        · have hm1 : f ∈ (N0.sync n).fx := by rw [hfx]; exact hm
          have ha := (h.pr f hm1).acts hk _ h.wf.good
          obtain ⟨h1, h2⟩ := runS_acts ha h.wf hs
          have hw' := h1.wf h.wf
          refine ⟨hw', fun g hg => ?_, fun g hg => ?_⟩
          · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
            · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact mark_pr (h.pr g' hg')
            · exact (h.pr f hm1).of rfl rfl
          · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
            · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact fx_mark true n h1 (h.ok g' hg')
            · refine ⟨h2, fun hq => ?_, fun e => absurd hk e⟩
              have hq : keepNx f.nx (selfNx K n (runS K n f.p (N0.sync n).S).1 (runS K n f.p (N0.sync n).S).2.2.1 (runS K n f.p (N0.sync n).S).2.2.2) = none := by
                simpa [Fx.quiet] using hq
              refine (self_none hw' h2 (n := n) (ws := (runS K n f.p (N0.sync n).S).2.2.2) ?_).1
              unfold keepNx at hq
              split at hq
              · exact hq
              · cases hq
              · cases hq
      · rename_i hd
        refine ⟨dec_stick, shape_set hf rfl rfl rfl, fun hs h => ?_⟩
        obtain ⟨h1, h2, -⟩ := dec_ok h.wf (h.ok f hm).known hs
        refine ⟨h1.wf h.wf, fun g hg => ?_, fun g hg => ?_⟩
        · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
          · exact h.pr g hg
          · exact (h.pr f hm).of rfl rfl
        · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
          · exact fx_step h1 (h.ok g hg)
          · exact ⟨(fx_step h1 (h.ok f hm)).known, fun _ => h2 (by simpa using hd) hst, fun e => absurd hk e⟩

theorem turns_keeps (n : Nat) : ∀ (is : List Nat) (N : Net C α β), Keeps K N (is.foldl (turn K n) N)
  | [], N => .refl N
  | i :: is, N => (turn_keeps n N i).trans (turns_keeps n is _)

omit [DecidableEq β] in
theorem shape_next {fx : List (Fx C α β)} : shape (fx.map Fx.next) = shape fx := by
  simp only [shape, List.map_map]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp, Fx.next]; split <;> rfl

theorem batch_keeps (n : Nat) (N : Net C α β) : Keeps K N (batch K n N) := by
  refine Keeps.trans (N1 := { N with S := (trav K n (N.fx.map Fx.next) N.S).1, fx := (trav K n (N.fx.map Fx.next) N.S).2 }) ?_ ((sync_keeps n _).trans (turns_keeps n _ _))
  refine ⟨trav_stick, trav_shape.trans shape_next, fun hs h => ?_⟩
  obtain ⟨h1, h2⟩ := trav_ok (n := n) (fs := N.fx.map Fx.next) h.wf (fun g hg => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact ⟨(h.pr f hf).of (by unfold Fx.next; split <;> rfl) (by unfold Fx.next; split <;> rfl), fx_next (h.ok f hf)⟩) hs
  exact ⟨h1.wf h.wf, fun f hf => (h2 f hf).1, fun f hf => (h2 f hf).2⟩

/-- **A flush keeps the invariant, and after one that ends no effect waits** (sec-flushbatch). -/
theorem flush_ok (n : Nat) : ∀ (k : Nat) (N : Net C α β), Keeps K N (flush K n k N).1 ∧ ((flush K n k N).2 = true → ∀ f ∈ (flush K n k N).1.fx, f.quiet = true)
  | 0, N => ⟨.refl N, fun h => List.all_eq_true.mp h⟩
  | k + 1, N => by
    unfold flush
    split
    · rename_i h; exact ⟨.refl N, fun _ => List.all_eq_true.mp h⟩
    · obtain ⟨h1, h2⟩ := flush_ok n k (batch K n N)
      exact ⟨(batch_keeps n N).trans h1, h2⟩

omit [DecidableEq β] in
/-- An event handler keeps the invariant. -/
theorem act_ok {n : Nat} {p : Prg C α} {N : Net C α β} (hp : ∀ c, K.good c → Acts K.toWorlds c p) : Keeps K N (act K n p N) := by
  refine ⟨run_stick, shape_mark, fun hs h => ?_⟩
  have h1 := (run_acts (hp _ h.wf.good) h.wf hs).1
  refine ⟨h1.wf h.wf, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact mark_pr (h.pr f hf)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact fx_mark false n h1 (h.ok f hf)

theorem mount_ok {n : Nat} {fx : List (Fx C α β)} {S : Sto C} (hw : Wf K S) (hp : ∀ f ∈ fx, PrOk K f) (hs : (mount K n fx S).S.stuck = false) :
    Inv K (mount K n fx S) ∧ shape (mount K n fx S).fx = shape fx := by
  let fs : List (Fx C α β) := fx.map fun f => { f with st := some .dirty, nx := none, deps := [], val := none }
  have hk := sync_keeps (K := K) n (⟨(trav K n fs S).1, [], (trav K n fs S).2⟩ : Net C α β)
  have hsh : shape fs = shape fx := by simp only [shape, fs, List.map_map]; rfl
  obtain ⟨h1, h2⟩ := trav_ok (n := n) (fs := fs) hw (fun g hg => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hp f hf).of rfl rfl, by simp, fun q => (by cases q), fun _ e => absurd rfl e⟩) (unstuck hk.stick hs)
  exact ⟨hk.inv hs ⟨h1.wf hw, fun f hf => (h2 f hf).1, fun f hf => (h2 f hf).2⟩, hk.shape.trans (trav_shape.trans hsh)⟩

theorem steps_ok {n k : Nat} : ∀ {ps : List (Prg C α)} {N : Net C α β}, (∀ p ∈ ps, ∀ c, K.good c → Acts K.toWorlds c p) → (∀ f ∈ N.fx, f.quiet = true) →
    Keeps K N (steps K n k ps N).1 ∧ ((steps K n k ps N).2 = true → ∀ f ∈ (steps K n k ps N).1.fx, f.quiet = true)
  | [], N, _, hq => ⟨.refl N, fun _ => hq⟩
  | p :: ps, N, hp, _ => by
    obtain ⟨h1, h2⟩ := flush_ok (K := K) n k (act K n p N)
    have h0 := (act_ok (n := n) (N := N) (hp p (.head _))).trans h1
    unfold steps
    dsimp only
    split
    · rename_i h
      obtain ⟨h3, h4⟩ := steps_ok (n := n) (k := k) (ps := ps) (fun q hq => hp q (.tail _ hq)) (h2 h)
      exact ⟨h0.trans h3, h4⟩
    · exact ⟨h0, fun h => by cases h⟩

omit [DecidableEq β] in
/-- What an effect that nothing marked holds is a value of its program in the present state. -/
theorem quiet_shows {N : Net C α β} (h : Inv K N) {f : Fx C α β} (hf : f ∈ N.fx) (hk : f.kind ≠ .user) (hq : f.quiet = true) : ∃ v, f.val = some v ∧ Means K N.S f.p v := by
  obtain ⟨v, h1, h2⟩ := (h.ok f hf).shows hk fun e => by simp [Fx.quiet, e] at hq
  exact ⟨v, h1, means_ok h.wf h2 hq⟩

/-- **After every step the blocks and the template show the present state** (conformance.runtime.client, reactivity.inv.no-lost-updates), for any values: a component has effects with the programs `fx`, and
    event handlers `ps` run, each followed by a flush. If all flushes end and no evaluation is stopped at a bound, then the effects are those of the component, none of them waits, and each block and each template effect holds a
    value that its program means for the values that the signals have now. User effects may write any state, also state that blocks and other effects read. -/
theorem net_shows {n k : Nat} {fx : List (Fx C α β)} {ps : List (Prg C α)} {S : Sto C} (hw : Wf K S) (hp : ∀ f ∈ fx, PrOk K f) (ha : ∀ p ∈ ps, ∀ c, K.good c → Acts K.toWorlds c p)
    (he : (runNet K n k fx ps S).2 = true) (hs : (runNet K n k fx ps S).1.S.stuck = false) :
    shape (runNet K n k fx ps S).1.fx = shape fx ∧ Wf K (runNet K n k fx ps S).1.S ∧
      ∀ f ∈ (runNet K n k fx ps S).1.fx, f.quiet = true ∧ (f.kind ≠ .user → ∃ v, f.val = some v ∧ Means K (runNet K n k fx ps S).1.S f.p v) := by
  obtain ⟨h1, h2⟩ := flush_ok (K := K) n k (mount K n fx S)
  unfold runNet at he hs ⊢
  dsimp only at he hs ⊢
  split at he
  · rename_i hf
    rw [ite_eq_left hf] at hs ⊢
    obtain ⟨h3, h4⟩ := steps_ok (K := K) (n := n) (k := k) ha (h2 hf)
    have h5 := h1.trans h3
    obtain ⟨h6, h7⟩ := mount_ok hw hp (unstuck h5.stick hs)
    have h8 := h5.inv hs h6
    exact ⟨h5.shape.trans h7, h8.wf, fun f hf => ⟨h4 he f hf, fun hk => quiet_shows h8 hf hk (h4 he f hf)⟩⟩
  · cases he

/-- **The list of eager blocks after a user effect has exactly the blocks that its writes invalidate** (step 1.d.i of sec-markreactions): `turn` gives RunEagerBlocks the blocks of `eager` for the lists of `Net.sync` and the
    writes `ws` of the effect. -/
theorem turn_eager {n : Nat} {N : Net C α β} (h : (N.sync n).S.stuck = false) (ws : List Nat) (b : β) :
    b ∈ eager (N.sync n).ed ws ↔ ∃ f ∈ N.fx, f.kind = .blk ∧ f.name = b ∧ ∃ d ∈ f.deps, Hit N.S ws d.1 := by
  unfold Net.sync at h ⊢
  split at h
  · rename_i w hw
    dsimp only
    rw [eager_iff (fun x hx d => ?_) hw]
    · constructor
      · rintro ⟨ds, h1, h2⟩
        obtain ⟨f, hf, e⟩ := List.mem_map.mp h1
        injection e with e1 e2
        subst e2
        unfold Fx.rn at e1
        split at e1
        · rename_i hk; injection e1 with e1; exact ⟨f, hf, hk, e1, h2⟩
        · cases e1
      · rintro ⟨f, hf, hk, rfl, h2⟩
        exact ⟨f.deps, List.mem_map.mpr ⟨f, hf, by simp [Fx.rn, hk]⟩, h2⟩
    · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
      simp only [Fx.rn]; split <;> simp
  · cases h

/-! ## The objects of the component -/

/-- The operations do not name `good`, so they are the same for the values with the objects of the memory `B`. -/
theorem run_from (B : C) (n k : Nat) (fx : List (Fx C α β)) (ps : List (Prg C α)) (S : Sto C) : runNet (K.from B) n k fx ps S = runNet K n k fx ps S := by
  have hev : ∀ {γ : Type} (br : Br C) (p : Prg C γ) (S : Sto C), ev (K.from B) br p S = ev K br p S := by
    intro γ br p
    induction p with
    | ret _ => intro S; rfl
    | get _ _ ih => intro S; simp only [ev, ih]
    | peek _ _ ih => intro S; simp only [ev, ih]
    | set _ _ _ ih => intro S; simp only [ev, ih]; rfl
  have hch : ∀ (br : Br C) (ds : Deps) (S : Sto C), chk (K.from B) br ds S = chk K br ds S := by
    intro br ds
    induction ds with
    | nil => intro S; rfl
    | cons d ds ih => intro S; simp only [chk, ih]; rfl
  have hq : ∀ (br : Br C) (c : Bool) (ds : Deps) (S : Sto C), chkQ (K.from B) br c ds S = chkQ K br c ds S := by
    intro br c ds S; unfold chkQ; rw [hch]; rfl
  have hb : ∀ n, bring (K.from B) n = bring K n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => funext s S; simp only [bring, ih, hev, hq]; rfl
  have hr : ∀ {γ : Type} (p : Prg C γ) (S : Sto C), run (K.from B) n p S = run K n p S := fun p S => by unfold run; rw [hb, hev]
  have hre : rerun (α := α) (β := β) (K.from B) n = rerun K n := by funext f S; simp only [rerun, runS, hr]
  have hd : dec (K.from B) n = dec K n := by funext st ds S; cases st with
    | none => rfl
    | some s => cases s <;> simp only [dec, hb, hch]
  have hv : visit (α := α) (β := β) (K.from B) n = visit K n := by funext f S; simp only [visit, hre, hd]
  have ht : ∀ (fs : List (Fx C α β)) (S : Sto C), trav (K.from B) n fs S = trav K n fs S := by
    intro fs
    induction fs with
    | nil => intro S; rfl
    | cons f fs ih => intro S; simp only [trav, hv, ih]
  have hf : ∀ n, freshB (K.from B) n = freshB K n := by
    intro S; funext n
    induction n with
    | zero => rfl
    | succ n ih => funext s; simp only [freshB, ih]; rfl
  have hs : selfNx (K.from B) n = selfNx K n := by funext S ds ws; simp only [selfNx, hf]
  have he : ∀ (bs : List β) (N : Net C α β), eagers (K.from B) n bs N = eagers K n bs N := by
    intro bs
    induction bs with
    | nil => intro N; rfl
    | cons b bs ih => intro N; simp only [eagers, ih, hre]
  have htu : turn (α := α) (β := β) (K.from B) n = turn K n := by funext N i; simp only [turn, runS, hd, hr, hs, he]
  have hba : ∀ N : Net C α β, batch (K.from B) n N = batch K n N := by intro N; simp only [batch, ht, htu]
  have hfl : ∀ (k : Nat) (N : Net C α β), flush (K.from B) n k N = flush K n k N := by
    intro k
    induction k with
    | zero => intro N; rfl
    | succ k ih => intro N; simp only [flush, hba, ih]
  have hst : ∀ (ps : List (Prg C α)) (N : Net C α β), steps (K.from B) n k ps N = steps K n k ps N := by
    intro ps
    induction ps with
    | nil => intro N; rfl
    | cons p ps ih => intro N; simp only [steps, act, hr, hfl, ih]; rfl
  simp only [runNet, mount, ht, hfl, hst]; rfl

omit [DecidableEq β] in
/-- The state after a script that has read no derived. -/
theorem wf_from {S : Sto C} (h : Wf K S) (hd : ∀ s, S.dd s = none) : Wf (K.from S.world) S :=
  ⟨⟨h.good, K.later_refl _⟩, h.le, fun s ds e => by rw [hd] at e; cases e⟩

/-- **The document is one for the objects of the component** (`Vals.from`): `net_shows` with a meaning that starts from memories in which the objects of `B` are there and as they were, for example those that the script has made.
    The effects and handlers must not change these objects (`ha`, `hu`); they may write all signals. Without the objects, a template that names one of them would have further meanings (`weak` in `Pkg00Front33Examples.lean`). -/
theorem from_shows {B : C} {n k : Nat} {fx : List (Fx C α β)} {ps : List (Prg C α)} {S : Sto C} (hw : Wf (K.from B) S) (hp : ∀ f ∈ fx, PrOk K f)
    (hu : ∀ f ∈ fx, f.kind = .user → ∀ c, (K.from B).good c → Acts (K.from B).toWorlds c f.p) (ha : ∀ p ∈ ps, ∀ c, (K.from B).good c → Acts (K.from B).toWorlds c p)
    (he : (runNet K n k fx ps S).2 = true) (hs : (runNet K n k fx ps S).1.S.stuck = false) :
    shape (runNet K n k fx ps S).1.fx = shape fx ∧
      ∀ f ∈ (runNet K n k fx ps S).1.fx, f.quiet = true ∧ (f.kind ≠ .user → ∃ v, f.val = some v ∧ Means (K.from B) (runNet K n k fx ps S).1.S f.p v) := by
  have h := net_shows (K := K.from B) (n := n) (k := k) (fx := fx) (ps := ps) (S := S) hw
    (fun f hf => ⟨fun hk c hc => calm_from hc.2 ((hp f hf).calm hk c hc.1), hu f hf⟩) ha (by rw [run_from]; exact he) (by rw [run_from]; exact hs)
  rw [run_from] at h
  exact ⟨h.1, h.2.2⟩

end

/-! ## Exceptions -/

/-- The first block or template effect whose last evaluation ended with an exception (`alarm` of package 00-front-26; step 8 of sec-updatereaction). The machine has guards with
    codes of exceptions as values; here an exception is a result. -/
def alarm {V X : Type} (fx : List (Fx C (Except X V) β)) : Option (β × X) := fx.findSome? fun f => match f.kind, f.val with
  | .user, _ => none
  | _, some (.error x) => some (f.name, x)
  | _, _ => none

/-- **Without an alarm every expression has a value** that it means in the present state, and no exception is lost. -/
theorem alarm_none {V X : Type} {N : Net C (Except X V) β} (h : Inv K N) (hq : ∀ f ∈ N.fx, f.quiet = true) (ha : alarm N.fx = none) :
    ∀ f ∈ N.fx, f.kind ≠ .user → ∃ v, f.val = some (.ok v) ∧ Means K N.S f.p (.ok v) := by
  intro f hf hk
  obtain ⟨v, h1, h2⟩ := quiet_shows h hf hk (hq f hf)
  have := List.findSome?_eq_none_iff.mp ha f hf
  cases v with
  | ok v => exact ⟨v, h1, h2⟩
  | error x => rw [h1] at this; cases hk' : f.kind <;> rw [hk'] at this <;> first | exact absurd hk' hk | cases this

/-- **An alarm is an exception that the program means**: that of an effect of the component. -/
theorem alarm_some {V X : Type} {N : Net C (Except X V) β} (h : Inv K N) (hq : ∀ f ∈ N.fx, f.quiet = true) {b : β} {x : X} (ha : alarm N.fx = some (b, x)) :
    ∃ f ∈ N.fx, f.kind ≠ .user ∧ f.name = b ∧ Means K N.S f.p (.error x) := by
  obtain ⟨f, hf, e⟩ := List.exists_of_findSome?_eq_some ha
  have hk : f.kind ≠ .user := fun hk => by rw [hk] at e; cases e
  obtain ⟨v, h1, h2⟩ := quiet_shows h hf hk (hq f hf)
  rw [h1] at e
  cases v with
  | ok v => cases hk' : f.kind <;> rw [hk'] at e <;> cases e
  | error y => cases hk' : f.kind <;> rw [hk'] at e <;> first | exact absurd hk' hk | (cases e; exact ⟨f, hf, hk, rfl, h2⟩)

end SvelteReactivity.Pkg00Front35
