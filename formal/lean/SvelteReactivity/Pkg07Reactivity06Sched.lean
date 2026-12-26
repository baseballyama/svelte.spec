/-
  Annex D.1, package 07-reactivity-06: the runs of one flush, and writes from outside any reaction.

  `no_spurious_reruns` (`Pkg07Reactivity06Reqs.lean`) gives a history of a whole execution. The theorems
  here speak of one visit and of one flush, for every history: `rerun_needs_change` says that a visit does
  not run an effect that has run since it was created and for which no signal of its last run got a new
  version since that run started, and `flush_no_spurious` that a flush has no other reason to run an
  effect again.

  `setOut` is a write by code that runs outside any reaction, with step 4 of ScheduleEffect
  (sec-scheduleeffect), which `set` leaves out: the effects that it schedules become `maybe-dirty`, also
  the direct readers of the source. So the next flush checks them (sec-isdirty), and the check evaluates
  the deriveds that such an effect read before the source. The states of the machine with this write are
  states that `Met` describes (`met_out`), so the theorems of the package hold for them.

  Clause references: sec-scheduleeffect, sec-isdirty, sec-runeffect, sec-traverseeffecttree,
  sec-reactivity-invariant-reruns.
-/
import SvelteReactivity.Pkg07Reactivity06Links

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V] {g : Graph V}

/-! ### The runs of a flush -/

/-- The history without the resumptions: no effect waits to run because its derived was connected again. -/
def Hist.noResume (H : Hist) : Hist :=
  { H with why := fun x => if H.why x = some .resumed then none else H.why x }

/-- What a flush does to the records: the new runs have the cause `created` or `checked`. -/
theorem inFlush_why {L : List (Tr V)} {a b : Hist × St V} (hp : Path g L a b) (hf : InFlush L)
    (h : ∀ x, a.1.why x ≠ some .resumed) :
    (∀ x, b.1.why x ≠ some .resumed) ∧ ∃ new, b.1.runs = a.1.runs ++ new ∧ ∀ r ∈ new, r.why ≠ .resumed := by
  induction hp with
  | nil a => exact ⟨h, [], by simp, fun r hr => by simp at hr⟩
  | @cons l a b c L hm _ ih =>
    have hl := (hf _ (List.mem_cons_self ..)).2
    have h1 : (∀ x, b.1.why x ≠ some .resumed) ∧
        ∃ new, b.1.runs = a.1.runs ++ new ∧ ∀ r ∈ new, r.why ≠ .resumed := by
      cases hm with
      | check H st e =>
        dsimp only
        split
        · refine ⟨fun x => ?_, [], by simp, fun r hr => by simp at hr⟩
          dsimp only; rw [fset_apply]; split
          · simp
          · exact h x
        · exact ⟨h, [], by simp, fun r hr => by simp at hr⟩
      | run H st e w _ hw =>
        refine ⟨fun x => ?_, _, rfl, fun r hr => ?_⟩
        · dsimp only; rw [fset_apply]; split
          · simp
          · exact h x
        · rw [List.mem_singleton] at hr; subst hr
          intro hc; dsimp only at hc; subst hc; exact h e hw
      | create H st e _ _ =>
        refine ⟨fun x => ?_, [], by simp, fun r hr => by simp at hr⟩
        dsimp only; rw [fset_apply]; split
        · simp
        · exact h x
      | resume H st e _ => exact absurd rfl (hl e)
      | _ => exact ⟨h, [], by simp, fun r hr => by simp at hr⟩
    obtain ⟨h1, n1, e1, w1⟩ := h1
    obtain ⟨h2, n2, e2, w2⟩ := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht)) h1
    refine ⟨h2, n1 ++ n2, by rw [e2, e1, List.append_assoc], fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact w1 r hr
    · exact w2 r hr

section
variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

/-- **A visit does not run an effect without a change** (reactivity.inv.no-spurious-reruns). Whatever
  the history that led to the state: if the effect `e` has run since it was created, and no signal that
  its last run read outside `untrack`, once the check has brought it up to date, has a version allocated
  after that run started, then IsDirty answers false and the visit does not run the effect. -/
theorem rerun_needs_change {H : Hist} {st : St V} (h : Met g H st) {e : Nat} (hran : H.ran e = true)
    (hno : ∀ s ∈ H.reads e, curVer (isDirtyEff g st e).2.src (isDirtyEff g st e).2.ds s ≤ H.start e) :
    (isDirtyEff g st e).1 = false ∧ (visit g st e).log = st.log := by
  have h1 : (isDirtyEff g st e).1 = false := by
    cases hb : (isDirtyEff g st e).1
    · rfl
    · rcases (isDirtyEff_known1 hgr hrm (h.good hgr hrm) e).2 hb with h1 | ⟨s, hs, hlt⟩
      · rw [hran] at h1; cases h1
      · have := hno s hs; omega
  refine ⟨h1, ?_⟩
  have hl : (isDirtyEff g st e).2.log = st.log := by
    unfold isDirtyEff; split
    · rfl
    · rfl
    · dsimp only; split <;> rfl
  unfold visit
  split
  · rfl
  · split
    · dsimp only; rw [ite_eq_right (by rw [h1]; simp)]; exact hl
    · rfl

/-- **A flush runs an effect again only because of a change** (reactivity.inv.no-spurious-reruns),
  however it ends. From any state that the machine meets, the runs `new` that the flush adds to the log
  are the first run of an effect since it was created, or a run of an effect that the flush found dirty
  because a signal that the previous run read outside `untrack` had a version allocated after that run
  started. The steps of the flush contain no resumption, and they create the effects that the machine
  creates in the flush (`creates`, by its lifecycle events). -/
theorem flush_no_spurious {H : Hist} {st : St V} (h : Met g H st) (n : Nat) :
    ∃ (L : List (Tr V)) (H' : Hist) (new : List RunRec), Path g L (H.noResume, st) (H', outState (flush g n st)) ∧ InFlush L ∧
      (outState (flush g n st)).log = st.log ++ new.map (·.eff) ∧
      creates (outState (flush g n st)).ev = creates st.ev ++ createdIn L ∧
      ∀ r ∈ new, r.again = true → r.why = .checked ∧ ∃ s ∈ r.reads, r.start < r.seen s := by
  have hg := h.good hgr hrm
  have hg0 : Good1 g H.noResume st := by
    refine ⟨hg.core, hg.known, fun x hx => hg.why x ?_, fun x hx => hg.made x ?_, hg.deps, hg.runs, hg.log⟩ <;>
    · unfold Hist.noResume at hx; dsimp only at hx; split at hx
      · cases hx
      · exact hx
  have h0 : ∀ x, H.noResume.why x ≠ some .resumed := by
    intro x hx; unfold Hist.noResume at hx; dsimp only at hx; split at hx
    · cases hx
    · contradiction
  obtain ⟨L, H', p, hf⟩ := flush_steps g n st H.noResume
  obtain ⟨_, new, e1, w1⟩ := inFlush_why p hf h0
  have hg' := path_good hgr hrm p hg0
  dsimp only at e1 hg'
  refine ⟨L, H', new, p, hf, ?_, path_creates p, fun r hr ha => ?_⟩
  · rw [← hg'.log, e1, List.map_append]
    congr 1
    exact hg.log
  · obtain ⟨h1, h2⟩ := hg'.runs r (by rw [e1]; exact List.mem_append_right _ hr)
    cases hw : r.why with
    | created => rw [h1 hw] at ha; cases ha
    | resumed => exact absurd hw (w1 r hr)
    | checked =>
      refine ⟨rfl, (h2 hw).resolve_left ?_⟩
      rw [ha]; intro h; cases h

end

/-! ### Writes from outside any reaction -/

variable (g)

/-- Set by code that runs outside any reaction (sec-set), with step 4 of ScheduleEffect
  (sec-scheduleeffect): an effect that was not `dirty` before becomes `maybe-dirty`, also if it depends on
  the source directly. -/
def setOut (st : St V) (i : Nat) (v : V) : St V :=
  { set g st i v with effStatus := fun e => if st.effStatus e ≠ .dirty ∧ (set g st i v).effStatus e = .dirty
      then .maybeDirty else (set g st i v).effStatus e }

/-- The states of the machine whose writes are `setOut`. -/
inductive ReachOut : St V → Prop
  | init (vals : Nat → V) : ReachOut (init g vals)
  | set {st : St V} (i : Nat) (v : V) : ReachOut st → ReachOut (setOut g st i v)
  | get {st : St V} (s : Sig) : ReachOut st → ReachOut { st with ds := (SvelteReactivity.get g st.src s st.ds).1 }
  | flush {st : St V} (n : Nat) : ReachOut st → ReachOut (outState (SvelteReactivity.flush g n st))

variable {g}

theorem Met.setOut {H : Hist} {st : St V} (h : Met g H st) (i : Nat) (v : V) : Met g H (setOut g st i v) := by
  refine h.path (.cons (.set H st i v) (.one (.other H _ _ ⟨rfl, rfl, rfl, fun x hx => ?_, rfl, rfl, fun _ h => h, rfl⟩)))
  unfold Pkg07Reactivity06.setOut at hx
  dsimp only at hx
  split at hx
  · cases hx
  · exact hx

/-- **The machine meets every state of the machine with `setOut`**: the theorems about `Met`
  (`maybe_dirty_check`, `check_order`, `equality_cutoff`, `rerun_needs_change`, `flush_no_spurious` and
  the others) hold for it. -/
theorem met_out {st : St V} (h : ReachOut g st) : ∃ H, Met g H st := by
  induction h with
  | init vals => exact ⟨_, vals, [], .nil _⟩
  | set i v _ ih => obtain ⟨H, h⟩ := ih; exact ⟨H, h.setOut i v⟩
  | @get st s _ ih => obtain ⟨H, h⟩ := ih; exact ⟨H, h.path (.one (.get H st s))⟩
  | @flush st n _ ih =>
    obtain ⟨H, h⟩ := ih
    obtain ⟨L, H', p, _⟩ := flush_steps g n st H
    exact ⟨H', h.path p⟩

section
variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

/-- **The direct readers of a source that was written are checked too** (reactivity.derived.check-order,
  sec-scheduleeffect, step 4). Code outside any reaction changes the source `i`, and `e` is an effect that
  was not dirty and depends on `i` directly. Then `e` is `maybe-dirty`; the check finds it dirty (the note of
  sec-scheduleeffect); and on the way it brings up to date the dependencies before the first changed one,
  in the order of the first reads of the last run, and that one, and no other. In particular the deriveds
  that the run read before `i` are evaluated by the check if a source of them changed, also if the run that
  follows does not read them. -/
theorem check_order_direct {H : Hist} {st : St V} (h : Met g H st) {e : Nat} (he : e < g.nEff)
    (hcut : H.cut e = false) (hs : st.effStatus e ≠ .dirty) {i : Nat} {v : V}
    (hv : ¬ g.srcEquals i v (st.src.val i) = true) (hdep : Sig.src i ∈ sigs (st.effDeps e))
    (hlive : st.dead e = false) :
    let b := setOut g st i v
    b.effStatus e = .maybeDirty ∧ sigs (b.effDeps e) = firsts (H.reads e) ∧ (isDirtyEff g b e).1 = true ∧
    ∃ pre d post, b.effDeps e = pre ++ d :: post ∧ (isDirtyEff g b e).2.ds = bring g b.src [] (pre ++ [d]) b.ds ∧
      (∀ p ∈ pre, curVer b.src (isDirtyEff g b e).2.ds p.sig = p.ver) ∧
      curVer b.src (isDirtyEff g b e).2.ds d.sig ≠ d.ver := by
  have hset := set_ne g st i v hv
  obtain ⟨d, hm, hds⟩ := List.mem_map.mp hdep
  have hrx : Rx.eff e ∈ st.ds.rx (.src i) := (h.linked hgr hrm e hlive _ hdep).1
  have hdir : directEff (bump st i v) (.src i) e = true := by
    unfold directEff
    rw [List.any_eq_true]
    exact ⟨d, hm, by simp [hds]; exact hrx⟩
  have haff : affEff (bump st i v) (.src i) e = true := by
    unfold affEff
    rw [List.any_eq_true]
    exact ⟨d, hm, by simp [hds]; exact hrx⟩
  have hst : (set g st i v).effStatus e = .dirty := by
    rw [hset]
    show (if e < g.nEff then markStatus (affEff (bump st i v) (.src i) e)
      (directEff (bump st i v) (.src i) e) (st.effStatus e) else st.effStatus e) = .dirty
    rw [ite_eq_left he, hdir, haff]; rfl
  have hb : (setOut g st i v).effStatus e = .maybeDirty := by
    unfold setOut; dsimp only; rw [ite_eq_left ⟨hs, hst⟩]
  have hdeps : (setOut g st i v).effDeps e = st.effDeps e := by
    show (set g st i v).effDeps e = _
    rw [(set_life g st i v).2.1]
  have hM := h.setOut i v
  have hck : (isDirtyEff g (setOut g st i v) e).1 = true := by
    refine (maybe_dirty_check hgr hrm hM hb).1.mpr ⟨d, by rw [hdeps]; exact hm, ?_⟩
    have h1 := ((h.good hgr hrm).known e).dep d hm
    have h2 := (set_ver (g := g) (st := st) i v hv).1 (.src i)
    rw [hds]
    simp only [curVer, ite_true] at h2 ⊢
    show (set g st i v).src.ver i ≠ d.ver
    rw [h2]; have := h1.1; omega
  obtain ⟨o1, o2⟩ := check_order hgr hrm hM hb hcut
  refine ⟨hb, o1, hck, ?_⟩
  rcases o2 with ⟨_, pre, d', post, r1, r2, r3, r4⟩ | ⟨hf, _⟩
  · exact ⟨pre, d', post, r1, r2, r3, r4⟩
  · dsimp only at hf; rw [hck] at hf; cases hf

end

end SvelteReactivity.Pkg07Reactivity06
