/-
  Annex D.6 (SvelteRender), package 01-source-text-05: flushes of effects that only read, when effects
  are created and exist or not (sec-flush, sec-createeffect).

  `Pkg15Components03Reads.lean` proves what a completed flush does to a fixed set of effects. Here the
  effects of an instance do not exist before the instance is created: `Calm` says nothing about
  [[Destroyed]], and the results are about the effects that exist.

  * `flush_done`: a flush always completes, and it creates and destroys no effect;
  * `deps_current`, `rerun`, `ran_now`, `output_current`: as in `Pkg15Components03Reads.lean`, for an
    effect that exists;
  * `Gets`: the steps of a script outside any reaction, Get and Set (sec-get, sec-set).
-/
import SvelteRender.Pkg15Components03Reads
import SvelteReactivity.Theorems

namespace SvelteRender.Pkg01SourceText05

open SvelteReactivity (Sig Src St Dep Graph Event trueVal Reachable)
open SvelteRender.Pkg15Components03 (RP Blocks Kept KeptX Recorded Ran step_kept)

set_option linter.unusedSectionVars false

variable {V α : Type} [Inhabited V] [DecidableEq V]

/-- The states between flushes in which no effect has thrown, is inert or was dropped (sec-flush). -/
structure Calm (g : Graph V) (st : St V) : Prop where
  reach : Reachable g st
  exc : st.exc = false
  inert : ∀ e, st.inert e = false
  susp : ∀ e, st.susp e = false
  td : ∀ e, st.td e = none
  failed : st.failed = []
  held : st.held = []

theorem Calm.init (g : Graph V) (vals : Nat → V) : Calm g (SvelteReactivity.init g vals) :=
  ⟨.init vals, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

section
variable {g : Graph V}

theorem Calm.set {st : St V} (h : Calm g st) (i : Nat) (v : V) :
    Calm g (SvelteReactivity.set g st i v) := by
  have hr := Reachable.set (g := g) i v h.reach
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [SvelteReactivity.set_eq_self g st i v hv]; exact h
  · rw [SvelteReactivity.set_ne g st i v hv] at hr ⊢
    exact ⟨hr, h.exc, h.inert, h.susp, h.td, h.failed, h.held⟩

theorem Calm.get {st : St V} (h : Calm g st) (s : Sig) :
    Calm g { st with ds := (SvelteReactivity.get g st.src s st.ds).1 } :=
  ⟨.get s h.reach, h.exc, h.inert, h.susp, h.td, h.failed, h.held⟩

/-! ## Creation and destruction of effects outside a flush -/

/-- The destruction of an effect with no children and no teardown (sec-destroyeffect). -/
theorem destroyTop_flat (hf : g.Flat) {st : St V} (h : Calm g st) (e : Nat) :
    Calm g (SvelteReactivity.destroyTop g e st) ∧
      (SvelteReactivity.destroyTop g e st).src = st.src ∧
      ∀ x, (SvelteReactivity.destroyTop g e st).dead x = (st.dead x || decide (x = e)) := by
  have hr := Reachable.destroy (g := g) e h.reach
  unfold SvelteReactivity.destroyTop at hr ⊢
  split
  · rename_i hd
    refine ⟨h, by simp, fun x => ?_⟩
    by_cases hx : x = e
    · subst hx; simp [hd]
    · simp [hx]
  · rename_i hd
    rw [ite_eq_right hd] at hr
    rw [SvelteReactivity.destroy_eq, SvelteReactivity.destroyKids_flat g hf] at hr ⊢
    unfold SvelteReactivity.destroyTail at hr ⊢
    simp only [SvelteReactivity.runTeardown, h.td e] at hr ⊢
    refine ⟨⟨hr, h.exc, h.inert, h.susp, h.td, h.failed, h.held⟩, trivial, fun x => ?_⟩
    show SvelteReactivity.fset st.dead e true x = _
    rw [SvelteReactivity.fset_apply]
    by_cases hx : x = e <;> simp [hx]

theorem destroyAll (hf : g.Flat) : ∀ (l : List Nat) {st : St V}, Calm g st →
    Calm g (l.foldl (fun st e => SvelteReactivity.destroyTop g e st) st) ∧
      (l.foldl (fun st e => SvelteReactivity.destroyTop g e st) st).src = st.src ∧
      ∀ x, (l.foldl (fun st e => SvelteReactivity.destroyTop g e st) st).dead x =
        (st.dead x || decide (x ∈ l))
  | [], _, h => ⟨h, rfl, fun x => by simp⟩
  | e :: l, st, h => by
    obtain ⟨a, b, c⟩ := destroyTop_flat hf h e
    obtain ⟨a', b', c'⟩ := destroyAll hf l a
    refine ⟨a', b'.trans b, fun x => ?_⟩
    rw [List.foldl_cons, c', c, Bool.or_assoc]
    congr 1
    by_cases hx : x = e <;> simp [hx]

/-- What the creation of an effect that does not exist changes (sec-createeffect). -/
theorem createTop_new (hf : g.Flat) {st : St V} (h : Calm g st) {e : Nat} (he : e < g.nEff)
    (hd : st.dead e = true) :
    Calm g (SvelteReactivity.createTop g e st) ∧ (SvelteReactivity.createTop g e st).src = st.src ∧
      (SvelteReactivity.createTop g e st).dead = SvelteReactivity.fset st.dead e false ∧
      (SvelteReactivity.createTop g e st).effDeps = SvelteReactivity.fset st.effDeps e [] ∧
      (SvelteReactivity.createTop g e st).effRan = SvelteReactivity.fset st.effRan e false := by
  have hr := Reachable.createTop (g := g) e h.reach
  unfold SvelteReactivity.createTop at hr ⊢
  rw [ite_eq_left ⟨hd, hf e, he⟩] at hr ⊢
  refine ⟨⟨hr, h.exc, fun x => ?_, fun x => ?_, fun x => ?_, ?_, h.held⟩, rfl, rfl, rfl, rfl⟩
  · show SvelteReactivity.fset st.inert e false x = false
    rw [SvelteReactivity.fset_apply, h.inert x, ite_self]
  · show SvelteReactivity.fset st.susp e false x = false
    rw [SvelteReactivity.fset_apply, h.susp x, ite_self]
  · show SvelteReactivity.fset st.td e none x = none
    rw [SvelteReactivity.fset_apply, h.td x, ite_self]
  · show st.failed.filter _ = []
    rw [h.failed]; rfl

/-! ## A flush -/

variable {ok : α → Bool} {prog : Nat → RP V α}

/-- An effect that only reads writes nothing and does not throw (sec-set). -/
theorem noWrite (p : RP V α) : (p.toEff (fun _ => true)).NoWrite := by
  induction p with
  | pure a => trivial
  | read s k ih => exact fun v => ih v
  | plain i k ih => exact fun v => ih v

/-- **A completed flush of effects that only read** (sec-flush): it changes no source, creates and
    destroys no effect, an effect that did not run keeps its dependencies, and an effect that ran has
    recorded the signals that it read. -/
theorem flush_runs (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : SvelteReactivity.flush g n st = .ok st') : Calm g st' ∧ Kept prog st st' := by
  have hinv := SvelteReactivity.reachable_inv g hB.acyclic hB.std h.reach
  have h0 : Kept prog st st := ⟨h.exc, rfl, rfl, rfl, rfl, h.td, h.failed, id, [], by simp,
    fun e => ⟨fun _ => ⟨rfl, rfl⟩, fun ⟨t, ht⟩ => by cases ht⟩⟩
  obtain ⟨⟨hk, _⟩, -, -, hx⟩ := SvelteReactivity.flush_ok_props g
    (fun b => KeptX prog st b ∧ SvelteReactivity.InvF g b)
    (fun b hb => ⟨step_kept hB hb.1 hb.2, SvelteReactivity.step_ok g hB.acyclic hB.std b hb.2⟩)
    (fun b x t p hb => ⟨hb.1.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id,
      SvelteReactivity.InvF.view g hb.2 x t p⟩)
    n st st' ⟨.inr (h0.same h.exc.symm rfl rfl rfl rfl rfl rfl rfl rfl rfl id),
      SvelteReactivity.InvF.start g hinv⟩ hf
  have hk := hk.resolve_left (by rw [hx]; simp)
  exact ⟨⟨.flushOk n h.reach hf, hx, fun e => by rw [hk.inert]; exact h.inert e,
    fun e => by rw [hk.susp]; exact h.susp e, hk.td, hk.failed, hk.held h.held⟩, hk⟩

/-- **A flush of effects that only read always completes** (batch.depth-limit): Theorem D' of
    Annex D.1. -/
theorem flush_done {prog : Nat → RP V α} (hB : Blocks g (fun _ => true) prog) {st : St V}
    (h : Calm g st) (n : Nat) : ∃ st', SvelteReactivity.flush g (n + 1) st = .ok st' := by
  obtain ⟨st', h1, -⟩ := SvelteReactivity.flush_terminates_no_writes hB.acyclic hB.std hB.flat
    (fun e => by rw [hB.eff e]; exact noWrite _) (fun e l p hp => by rw [hB.teardown] at hp; cases hp)
    h.reach n
  exact ⟨st', h1⟩

/-- After a completed flush each dependency that an existing effect recorded has the current value
    (reactivity.inv.no-lost-updates). -/
theorem deps_current (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : SvelteReactivity.flush g n st = .ok st') {e : Nat} (he : e < g.nEff)
    (hd : st.dead e = false) :
    st'.effRan e = true ∧ ∀ d ∈ st'.effDeps e, d.val = trueVal g st'.src d.sig := by
  obtain ⟨hc, hk⟩ := flush_runs hB h n hf
  obtain ⟨-, h2, h3, -⟩ := SvelteReactivity.no_lost_updates hB.acyclic hB.std h.reach n hf e he
    (by simp [St.live, hk.dead, hd, hc.inert e]) (by rw [hc.held]; simp) (.inl (hc.susp e))
    (by rw [hc.failed]; simp)
  exact ⟨h2, fun d hd => (h3 d hd).2.1⟩

/-- **A changed signal makes the effect run again** (reactivity.inv.no-lost-updates): when the
    current value of a signal that the last run of the effect read is not the value that it read, the
    effect runs in the next flush. -/
theorem rerun (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : SvelteReactivity.flush g n st = .ok st') {e : Nat} (he : e < g.nEff)
    (hdd : st.dead e = false) {d : Dep V} (hd : d ∈ st.effDeps e)
    (hv : trueVal g st.src d.sig ≠ d.val) {L : List Event} (hL : st'.ev = st.ev ++ L) :
    ∃ t, Event.run e t ∈ L := by
  obtain ⟨-, hk⟩ := flush_runs hB h n hf
  obtain ⟨L', hL', hp⟩ := hk.ev
  have : L = L' := List.append_cancel_left (hL.symm.trans hL')
  subst this
  by_cases hr : ∃ t, Event.run e t ∈ L
  · exact hr
  · have hs := ((hp e).1 (fun t ht => hr ⟨t, ht⟩)).1
    have := (deps_current hB h n hf he hdd).2 d (by rw [hs]; exact hd)
    rw [hk.src] at this
    exact absurd this.symm hv

/-- An effect that ran in a completed flush has recorded every signal that its program reads, with its
    current value (sec-get step 4). -/
theorem ran_now (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : SvelteReactivity.flush g n st = .ok st') {e : Nat} (he : e < g.nEff)
    (hdd : st.dead e = false) (hr : Recorded prog st' e) :
    Ran g (prog e) (st'.effDeps e) st'.src := by
  have hd := (deps_current hB h n hf he hdd).2
  have hs : ∀ s ∈ (prog e).reads (SvelteReactivity.oracle (st'.effDeps e)) st'.src.val,
      ∃ d ∈ st'.effDeps e, d.sig = s ∧ d.val = SvelteReactivity.oracle (st'.effDeps e) s := by
    intro s hs
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hr s hs)
    obtain ⟨d, hd, h1, h2⟩ := SvelteReactivity.lookup_mem hw
    exact ⟨d, hd, h1, by rw [h2, SvelteReactivity.oracle, hw]; rfl⟩
  have hc := RP.run_congr (SvelteReactivity.oracle (st'.effDeps e)) (trueVal g st'.src) st'.src.val
    (prog e) (fun s h => by
      obtain ⟨d, hm, h1, h2⟩ := hs s h
      rw [← h2, hd d hm, h1])
  intro s h
  rw [← hc.2] at h
  obtain ⟨d, hm, h1, -⟩ := hs s h
  exact ⟨d, hm, h1, by rw [hd d hm, h1]⟩

/-- **The result of the last run is current** (reactivity.inv.no-lost-updates): after a completed
    flush, the result that the program had at the last run of the effect is the result for the current
    values of the signals, with the values that the plain variables had at that run. -/
theorem output_current (hB : Blocks g ok prog) {st st' : St V} (h : Calm g st) (n : Nat)
    (hf : SvelteReactivity.flush g n st = .ok st') {e : Nat} (he : e < g.nEff)
    (hdd : st.dead e = false) {σ : Src V} (hr : Ran g (prog e) (st'.effDeps e) σ) :
    (prog e).run (trueVal g σ) σ.val = (prog e).run (trueVal g st'.src) σ.val :=
  (RP.run_congr _ _ _ _ (fun s hs => by
    obtain ⟨d, hm, h1, h2⟩ := hr s hs
    rw [← h2, (deps_current hB h n hf he hdd).2 d hm, h1])).1

/-! ## Get and Set outside any reaction -/

/-- The steps that a script or an event handler makes on the machine: Get and Set
    (sec-reactivity-agent-state). -/
inductive Gets (g : Graph V) : St V → St V → Prop
  | refl (st : St V) : Gets g st st
  | get {st st' : St V} (s : Sig) : Gets g st st' →
      Gets g st { st' with ds := (SvelteReactivity.get g st'.src s st'.ds).1 }
  | set {st st' : St V} (i : Nat) (v : V) : Gets g st st' →
      Gets g st (SvelteReactivity.set g st' i v)

theorem Gets.trans {a b c : St V} (h : Gets g a b) (h' : Gets g b c) : Gets g a c := by
  induction h' with
  | refl => exact h
  | get s _ ih => exact .get s ih
  | set i v _ ih => exact .set i v ih

/-- These steps keep `Calm`, create, destroy and run no effect. -/
theorem Gets.keep {a b : St V} (h : Gets g a b) (hc : Calm g a) :
    Calm g b ∧ b.dead = a.dead ∧ b.effDeps = a.effDeps ∧ b.ev = a.ev ∧
      b.effRan = a.effRan := by
  induction h with
  | refl => exact ⟨hc, rfl, rfl, rfl, rfl⟩
  | get s _ ih => obtain ⟨h1, h2, h3, h4, h5⟩ := ih; exact ⟨h1.get s, h2, h3, h4, h5⟩
  | @set st i v _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hd := (SvelteReactivity.set_ds g st i v).2.2.2.2.2.1
    refine ⟨h1.set i v, ?_, hd.trans h3, ?_, ?_⟩ <;>
    · by_cases hv : g.srcEquals i v (st.src.val i) = true
      · rw [SvelteReactivity.set_eq_self g st i v hv]; assumption
      · rw [SvelteReactivity.set_ne g st i v hv]; assumption

/-- The value that Set leaves in the source, when [[Equals]] is identity (sec-internalset). -/
theorem set_val (hg : g.srcEq = none) (st : St V) (i : Nat) (v : V) :
    (SvelteReactivity.set g st i v).src.val = SvelteReactivity.fset st.src.val i v := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [SvelteReactivity.set_eq_self g st i v hv]
    have hv : v = st.src.val i := by simpa [Graph.srcEquals, hg] using hv
    funext x
    rw [SvelteReactivity.fset_apply]
    split
    · rename_i hx; rw [hx, hv]
    · rfl
  · rw [SvelteReactivity.set_ne g st i v hv]; rfl

end

end SvelteRender.Pkg01SourceText05
